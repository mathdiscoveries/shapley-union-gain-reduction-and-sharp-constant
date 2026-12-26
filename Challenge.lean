/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# When does a union of identical workers gain, in Shapley value?

There are `n` identical workers and a finite set `T` of other players, who may all differ. A coalition
with `k` workers and the set `B` of other players is worth `f k * q B`, where `f` is nondecreasing and
concave on `{0, …, n}` with `f 0 = 0`, and `q` is nonnegative and monotone. Every player is paid the
Shapley value. A union of size `s`, with `2 ≤ s ≤ n`, replaces `s` of the workers by one player who
brings `s` workers. Its gain is its Shapley value minus `s` times the value that one worker had before.

The main theorem is `one_function_union_test`. Suppose that for every set `B` of other players the
losses `q B - q (B \ {i})`, summed over `i ∈ B`, are at most `q B`. Then the union has a nonnegative
gain for every such `f` exactly when it has one for `f k = min k 1`, and exactly when one explicit
integral is nonnegative. If `q` is not zero and `s < n`, this forces `(n - s) * (n - s + 1) ≤ s`. The
hypothesis on `q` holds for all submodular `q`. The bound `q B` in it cannot be relaxed to `κ * q B` for
any `κ > 1`: some `q` with the relaxed bound has a union that gains for `min k 1` and loses for
`min k 2`.

This file states 11 theorems, and they are not 11 independent results. Theorems `union_gain_iff`,
`union_size_bound`, `union_gain_iff_of_submodular` and `constant_one_best_possible` are the four parts of
the main theorem. Two corollaries follow: `full_union_gain_nonneg`, where all workers unite, and
`safe_union_succ`, on larger unions. The other four are examples: `competing_firms_gain` and
`safe_union_competing_firms_iff` for identical competing firms, and the explicit games
`explicit_game_two` and `explicit_game_three_halves` for `κ = 2` and `κ = 3 / 2`. The proofs are left open
in this file.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## The Shapley value -/

/-- The players who arrive before player `i`, when the players of the finite set `N` arrive in the order
`σ`: player `j` is number `σ j`, counted from `0`. -/
def before.{u} {N : Type u} [Fintype N] (σ : N ≃ Fin (Fintype.card N)) (i : N) : Finset N :=
  univ.filter fun j => σ j < σ i

/-- The Shapley value of player `i` in the game `v` on the finite set `N` of players: the marginal
contribution of `i` to the players who arrived earlier, averaged over all orders of arrival. -/
noncomputable def shapley.{u} {N : Type u} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (i : N) : ℝ :=
  (∑ σ : N ≃ Fin (Fintype.card N), (v (insert i (before σ i)) - v (before σ i))) /
    (Fintype.card (N ≃ Fin (Fintype.card N)) : ℝ)

/-! ## Workers, a union and other players -/

/-- The worth of a coalition `S`. The players are those of `L`, of whom `i` brings `w i` workers, and
those of `T`. If the members of `S` from `L` bring `k` workers in all and `B` is the set of members from
`T`, the worth is `f k * q B`. -/
def worth.{u} {L : Type} {T : Type u} (w : L → ℕ) (q : Finset T → ℝ) (f : ℕ → ℝ)
    (S : Finset (L ⊕ T)) : ℝ :=
  f (∑ i ∈ S.toLeft, w i) * q S.toRight

/-- `W(f)`, the Shapley value of one worker in the game of `n` identical workers, each a player of their
own, and the other players `T`. It is taken for worker number `0`; the workers are interchangeable. For
`n = 0` there is no worker and the value is set to `0`. -/
noncomputable def workerValue.{u} {T : Type u} [Fintype T] [DecidableEq T] (n : ℕ) (q : Finset T → ℝ)
    (f : ℕ → ℝ) : ℝ :=
  if h : 0 < n then shapley (worth (fun _ : Fin n => 1) q f) (Sum.inl ⟨0, h⟩) else 0

/-- `U(f)`, the Shapley value of the union in the game after `s` of the `n` workers, `s ≤ n`, have been
replaced by one player, `none`, who brings `s` workers. The `n - s` workers `some j` and the players in
`T` are as before. -/
noncomputable def unionValue.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (q : Finset T → ℝ)
    (f : ℕ → ℝ) : ℝ :=
  shapley (worth (fun x : Option (Fin (n - s)) => x.elim s fun _ => 1) q f) (Sum.inl none)

/-- `Δ(f) = U(f) - s W(f)`, the gain of a union of `s` of the `n` workers, for `s ≤ n`. -/
noncomputable def gain.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (q : Finset T → ℝ)
    (f : ℕ → ℝ) : ℝ :=
  unionValue n s q f - (s : ℝ) * workerValue n q f

/-! ## The functions of the number of workers -/

/-- `f` belongs to `C_n`: `f 0 = 0`, and on `{0, …, n}` the function is nondecreasing and concave, that
is, its increments `f (k + 1) - f k` are nonincreasing. The values of `f` beyond `n` are not restricted,
and they do not enter the games with `n` workers. -/
def IsConcaveTech (n : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ (∀ k, k + 1 ≤ n → f k ≤ f (k + 1)) ∧
    ∀ k, k + 2 ≤ n → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k

/-- `f_m(k) = min(k, m)`. -/
def threshold (m : ℕ) (k : ℕ) : ℝ := ((min k m : ℕ) : ℝ)

/-! ## The functions of the other players -/

/-- `q` has values in `[0, ∞)` and is monotone. -/
def IsNonnegMonotone.{u} {T : Type u} (q : Finset T → ℝ) : Prop :=
  (∀ B, 0 ≤ q B) ∧ ∀ B B', B ⊆ B' → q B ≤ q B'

/-- The marginal-sum bound with constant `κ`: for every set `B`, the losses `q B - q (B \ {i})` from
removing one member `i` of `B`, summed over all members, are at most `κ * q B`. -/
def MarginalSumBound.{u} {T : Type u} [DecidableEq T] (κ : ℝ) (q : Finset T → ℝ) : Prop :=
  ∀ B : Finset T, ∑ i ∈ B, (q B - q (B.erase i)) ≤ κ * q B

/-- `q` is submodular. -/
def IsSubmodular.{u} {T : Type u} [DecidableEq T] (q : Finset T → ℝ) : Prop :=
  ∀ B B' : Finset T, q (B ∪ B') + q (B ∩ B') ≤ q B + q B'

/-- The availability polynomial `p_q(t) = ∑ q(B) t^|B| (1 - t)^(|T| - |B|)`, with the sum over all
subsets `B` of `T`. -/
def availability.{u} {T : Type u} [Fintype T] (q : Finset T → ℝ) (t : ℝ) : ℝ :=
  ∑ B : Finset T, q B * t ^ B.card * (1 - t) ^ (Fintype.card T - B.card)

/-- Condition (c), for `1 ≤ s ≤ n`: the integral over `[0, 1]` of
`p_q(t) ((1 - t)^(n - s) - s (1 - t)^(n - 1))` is nonnegative. The integrand is a polynomial in `t`, so
this is an ordinary integral. -/
def IntegralTest.{u} {T : Type u} [Fintype T] (n s : ℕ) (q : Finset T → ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, availability q t * ((1 - t) ^ (n - s) - (s : ℝ) * (1 - t) ^ (n - 1))

/-- The function `q` of identical competing firms: `1` if at least one player of `T` is present, and `0`
if none is. -/
def anyFirm.{u} {T : Type u} (B : Finset T) : ℝ := if B.card = 0 then 0 else 1

/-! ## The main theorem -/

/-- **The one-function test for union gains.**

(i) Let `q` be nonnegative and monotone and satisfy the marginal-sum bound with constant `1`, and let
`2 ≤ s ≤ n`. The gain of a union of `s` of the `n` workers is nonnegative for every `f` in `C_n` if and
only if it is nonnegative for `f_1(k) = min(k, 1)`, and if and only if the integral test holds. If `q`
is not identically zero and `s < n`, these conditions imply `(n - s) * (n - s + 1) ≤ s`. The two
equivalences hold in particular for every nonnegative, monotone and submodular `q`.

(ii) For every real `κ > 1` there are a finite set, a nonnegative monotone `q` on its subsets that
satisfies the marginal-sum bound with constant `κ`, and `n ≥ 3` and `2 ≤ s ≤ n - 1`, for which the gain
is positive for `f_1` and negative for `f_2(k) = min(k, 2)`. -/
theorem one_function_union_test.{u} :
    (∀ (T : Type u) [Fintype T] [DecidableEq T] (q : Finset T → ℝ),
      IsNonnegMonotone q → MarginalSumBound 1 q → ∀ n s : ℕ, 2 ≤ s → s ≤ n →
        ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
        (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q) ∧
        ((∃ B, q B ≠ 0) → s < n → 0 ≤ gain n s q (threshold 1) → (n - s) * (n - s + 1) ≤ s)) ∧
    (∀ (T : Type u) [Fintype T] [DecidableEq T] (q : Finset T → ℝ),
      IsNonnegMonotone q → IsSubmodular q → ∀ n s : ℕ, 2 ≤ s → s ≤ n →
        ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
        (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q)) ∧
    (∀ κ : ℝ, 1 < κ → ∃ (N : ℕ) (q : Finset (Fin N) → ℝ) (n s : ℕ),
      IsNonnegMonotone q ∧ MarginalSumBound κ q ∧ 3 ≤ n ∧ 2 ≤ s ∧ s + 1 ≤ n ∧
        0 < gain n s q (threshold 1) ∧ gain n s q (threshold 2) < 0) := by
  sorry

/-! ## The parts of the main theorem -/

/-- Part (i), the equivalence of (a), (b) and (c), for a nonnegative monotone `q` that satisfies the
marginal-sum bound with constant `1`, and `2 ≤ s ≤ n`. -/
theorem union_gain_iff.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
      (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q) := by
  sorry

/-- Part (i), the necessary size of the union: if `q` is nonnegative, monotone, not identically zero
and satisfies the marginal-sum bound with constant `1`, if `2 ≤ s < n`, and if the gain for `f_1` is
nonnegative, then `s` is at least `(n - s) * (n - s + 1)`. -/
theorem union_size_bound.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (hq0 : ∃ B, q B ≠ 0) (n s : ℕ) (hs : 2 ≤ s)
    (hsn : s < n) (hgain : 0 ≤ gain n s q (threshold 1)) : (n - s) * (n - s + 1) ≤ s := by
  sorry

/-- Part (i) for submodular functions: a nonnegative, monotone and submodular `q` satisfies the
marginal-sum bound with constant `1`, and (a), (b) and (c) are equivalent for it whenever
`2 ≤ s ≤ n`. -/
theorem union_gain_iff_of_submodular.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hsub : IsSubmodular q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    MarginalSumBound 1 q ∧
      ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
      (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q) := by
  sorry

/-- Part (ii), the constant `1` is best possible: for every real `κ > 1` some nonnegative monotone `q`
satisfies the marginal-sum bound with constant `κ`, and some union of `s` of `n` workers, with `n ≥ 3`
and `2 ≤ s ≤ n - 1`, has a positive gain for `f_1` and a negative gain for `f_2`. -/
theorem constant_one_best_possible (κ : ℝ) (hκ : 1 < κ) :
    ∃ (N : ℕ) (q : Finset (Fin N) → ℝ) (n s : ℕ),
      IsNonnegMonotone q ∧ MarginalSumBound κ q ∧ 3 ≤ n ∧ 2 ≤ s ∧ s + 1 ≤ n ∧
        0 < gain n s q (threshold 1) ∧ gain n s q (threshold 2) < 0 := by
  sorry

/-! ## Corollaries -/

/-- **All workers unite.** Let `q` be nonnegative and monotone; the marginal-sum bound is not assumed. If
all `n ≥ 2` workers form one union, its gain is nonnegative for every `f` in `C_n`. -/
theorem full_union_gain_nonneg.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) (hf : IsConcaveTech n f) :
    0 ≤ gain n n q f := by
  sorry

/-- **Larger unions.** Let `q` be nonnegative and monotone and satisfy the marginal-sum bound with constant
`1`, and let `2 ≤ s < n`. If the gain of a union of `s` of the `n` workers is nonnegative for every `f` in
`C_n`, then the same holds for a union of `s + 1` workers. -/
theorem safe_union_succ.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s < n)
    (hsafe : ∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) :
    ∀ f, IsConcaveTech n f → 0 ≤ gain n (s + 1) q f := by
  sorry

/-! ## Examples -/

/-- **Identical competing firms.** Let `T` consist of `c ≥ 1` firms, and let `q` be `1` if at least one
of them is present and `0` otherwise. This `q` is nonnegative, monotone and submodular, and
`p_q(t) = 1 - (1 - t)^c`. For `2 ≤ s ≤ n` and `r = n - s` the gain for `f_1` is
`c / ((r + 1) (r + c + 1)) - s c / (n (n + c))`. It is zero for `n = r (r + c + 1)` and `s = r (r + c)`,
for every `r ≥ 1`. For `c = 1` that is the case of equality `s = r (r + 1)` in the size bound. -/
theorem competing_firms_gain.{u} {T : Type u} [Fintype T] [DecidableEq T] (hT : 1 ≤ Fintype.card T) :
    IsNonnegMonotone (anyFirm : Finset T → ℝ) ∧ IsSubmodular (anyFirm : Finset T → ℝ) ∧
      (∀ t : ℝ, availability (anyFirm : Finset T → ℝ) t = 1 - (1 - t) ^ Fintype.card T) ∧
      (∀ n s : ℕ, 2 ≤ s → s ≤ n →
        gain n s (anyFirm : Finset T → ℝ) (threshold 1) =
          (Fintype.card T : ℝ) /
              (((n - s : ℕ) + 1 : ℝ) * ((n - s : ℕ) + (Fintype.card T : ℝ) + 1)) -
            (s : ℝ) * (Fintype.card T : ℝ) / ((n : ℝ) * ((n : ℝ) + (Fintype.card T : ℝ)))) ∧
      ∀ r : ℕ, 1 ≤ r →
        gain (r * (r + Fintype.card T + 1)) (r * (r + Fintype.card T)) (anyFirm : Finset T → ℝ)
          (threshold 1) = 0 := by
  sorry

/-- **Safe unions with competing firms.** Let `T` consist of `c ≥ 1` firms, and let `q` be `1` if at least
one of them is present and `0` otherwise. For `2 ≤ s ≤ n` and `r = n - s` the gain is nonnegative for every
`f` in `C_n` if and only if `r (r + c + 1) ≤ n`. -/
theorem safe_union_competing_firms_iff.{u} {T : Type u} [Fintype T] [DecidableEq T]
    (hT : 1 ≤ Fintype.card T) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    (∀ f, IsConcaveTech n f → 0 ≤ gain n s (anyFirm : Finset T → ℝ) f) ↔
      (n - s) * (n - s + Fintype.card T + 1) ≤ n := by
  sorry

/-- **An explicit game for `κ = 2`.** There are `235` other players and `q(B) = min(|B|, 20)^2`, which is
nonnegative and monotone and satisfies the marginal-sum bound with constant `2`. A union of `27` of `30`
workers has a positive gain for `f_1`, within `10⁻⁶` of `0.153216`, and a negative gain for `f_2`, within
`10⁻⁶` of `-2.441295`. -/
theorem explicit_game_two :
    IsNonnegMonotone (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) ∧
      MarginalSumBound 2 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) ∧
      0 < gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 1) ∧
      |gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 1) -
        0.153216| < 1 / 10 ^ 6 ∧
      gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 2) < 0 ∧
      |gain 30 27 (fun B : Finset (Fin 235) => ((min B.card 20 : ℕ) : ℝ) ^ 2) (threshold 2) -
        (-2.441295)| < 1 / 10 ^ 6 := by
  sorry

/-- **An explicit game for `κ = 3 / 2`.** There are `400` other players and `q(B) = min(|B|, 30)^(3/2)`,
which is nonnegative and monotone and satisfies the marginal-sum bound with constant `3 / 2`. A union of
`55` of `60` workers has a gain of at least `0.349402` for `f_1` and of at most `-0.205594` for `f_2`. -/
theorem explicit_game_three_halves :
    IsNonnegMonotone (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ∧
      MarginalSumBound (3 / 2)
        (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ∧
      0.349402 ≤ gain 60 55
        (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) (threshold 1) ∧
      gain 60 55
        (fun B : Finset (Fin 400) => ((min B.card 30 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) (threshold 2) ≤
          -0.205594 := by
  sorry

end ShapleyUnionGainReductionSharpConstant
