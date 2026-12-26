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
# The game, the union and its gain

The definitions of `Challenge.lean`, word for word: arrival orders and the Shapley value, the game of
identical workers and other players, the union of `s` workers and its gain, and the conditions on `f`
and `q`.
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

end ShapleyUnionGainReductionSharpConstant
