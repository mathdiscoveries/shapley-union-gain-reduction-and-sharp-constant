/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Examples
public import ShapleyUnionGainReductionSharpConstant.Reduction
public import ShapleyUnionGainReductionSharpConstant.Sharp

@[expose] public section

/-!
# The compared theorems

The 11 statements of `Challenge.lean`, proved: the four parts of the main theorem, the main theorem
`one_function_union_test`, two corollaries, and four theorems about examples. The lemma
`threshold_isConcaveTech` supports them. It is not a compared theorem.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-- Supporting lemma: `f_m` belongs to `C_n` for `1 ≤ m ≤ n`. -/
theorem threshold_isConcaveTech (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsConcaveTech n (threshold m) := by
  refine ⟨by simp [threshold], fun k _ => ?_, fun k _ => ?_⟩
  · unfold threshold
    exact_mod_cast min_le_min_right m (Nat.le_succ k)
  · have h : min (k + 2) m + min k m ≤ min (k + 1) m + min (k + 1) m := by omega
    have h' : ((min (k + 2) m : ℕ) : ℝ) + ((min k m : ℕ) : ℝ) ≤
        ((min (k + 1) m : ℕ) : ℝ) + ((min (k + 1) m : ℕ) : ℝ) := by exact_mod_cast h
    unfold threshold
    linarith

/-- Part (i), the equivalence of (a), (b) and (c), for a nonnegative monotone `q` that satisfies the
marginal-sum bound with constant `1`, and `2 ≤ s ≤ n`. -/
theorem union_gain_iff.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
      (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q) := by
  refine ⟨⟨fun h => h _ (threshold_isConcaveTech n 1 le_rfl (by omega)), fun h f hf =>
    gain_nonneg_of_threshold_one q hq hq1 n s hs hsn h f hf⟩, ?_⟩
  rw [IntegralTest, gain_threshold_one_eq_integral n s (by omega) hsn]

/-- Part (i), the necessary size of the union: if `q` is nonnegative, monotone, not identically zero
and satisfies the marginal-sum bound with constant `1`, if `2 ≤ s < n`, and if the gain for `f_1` is
nonnegative, then `s` is at least `(n - s) * (n - s + 1)`. -/
theorem union_size_bound.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (hq0 : ∃ B, q B ≠ 0) (n s : ℕ) (hs : 2 ≤ s)
    (hsn : s < n) (hgain : 0 ≤ gain n s q (threshold 1)) : (n - s) * (n - s + 1) ≤ s := by
  exact size_bound_of_gain_nonneg q hq hq1 hq0 n s hs hsn.le hgain

/-- Part (i) for submodular functions: a nonnegative, monotone and submodular `q` satisfies the
marginal-sum bound with constant `1`, and (a), (b) and (c) are equivalent for it whenever
`2 ≤ s ≤ n`. -/
theorem union_gain_iff_of_submodular.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hsub : IsSubmodular q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    MarginalSumBound 1 q ∧
      ((∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) ↔ 0 ≤ gain n s q (threshold 1)) ∧
      (0 ≤ gain n s q (threshold 1) ↔ IntegralTest n s q) := by
  have hq1 := marginalSumBound_of_submodular q hq hsub
  exact ⟨hq1, union_gain_iff q hq hq1 n s hs hsn⟩

/-- Part (ii), the constant `1` is best possible: for every real `κ > 1` some nonnegative monotone `q`
satisfies the marginal-sum bound with constant `κ`, and some union of `s` of `n` workers, with `n ≥ 3`
and `2 ≤ s ≤ n - 1`, has a positive gain for `f_1` and a negative gain for `f_2`. -/
theorem constant_one_best_possible (κ : ℝ) (hκ : 1 < κ) :
    ∃ (N : ℕ) (q : Finset (Fin N) → ℝ) (n s : ℕ),
      IsNonnegMonotone q ∧ MarginalSumBound κ q ∧ 3 ≤ n ∧ 2 ≤ s ∧ s + 1 ≤ n ∧
        0 < gain n s q (threshold 1) ∧ gain n s q (threshold 2) < 0 := by
  exact exists_gain_sign_change κ hκ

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
  refine ⟨fun T _ _ q hq hq1 n s hs hsn => ⟨(union_gain_iff q hq hq1 n s hs hsn).1,
    (union_gain_iff q hq hq1 n s hs hsn).2, fun hq0 hlt hgain =>
      union_size_bound q hq hq1 hq0 n s hs hlt hgain⟩, fun T _ _ q hq hsub n s hs hsn =>
      (union_gain_iff_of_submodular q hq hsub n s hs hsn).2, constant_one_best_possible⟩

/-- **All workers unite.** Let `q` be nonnegative and monotone; the marginal-sum bound is not assumed. If
all `n ≥ 2` workers form one union, its gain is nonnegative for every `f` in `C_n`. -/
theorem full_union_gain_nonneg.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) (hf : IsConcaveTech n f) :
    0 ≤ gain n n q f := by
  have hD := hasDerivAt_availability q
  have hD' := continuous_availabilityDeriv q
  have hstep : ∀ k, n - n ≤ k → k + 1 < n →
      stepGain (availability q) n n (k + 1) ≤ stepGain (availability q) n n k := fun k hk hkn =>
    stepGain_succ_le _ _ hD hD' (fun t => availability_nonneg q hq)
      (fun t => availabilityDeriv_nonneg q hq) n n k hk hkn
  have hsum : ∑ k ∈ range n, stepGain (availability q) n n k = 0 := by
    rw [← gain_threshold_eq_sum n n n (by omega) le_rfl le_rfl, gain_threshold_self n n (by omega) le_rfl]
  have hle : ∀ k, k < n → stepGain (availability q) n n k ≤ stepGain (availability q) n n 0 := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (hstep k (by omega) hk).trans (ih (by omega))
  have h0 : 0 ≤ stepGain (availability q) n n 0 := by
    have h1 := sum_le_sum fun k hk => hle k (mem_range.mp hk)
    rw [hsum, sum_const, card_range, nsmul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast (by omega : 0 < n))
  rw [gain_eq_sum_step n n (by omega) le_rfl]
  refine sum_mul_nonneg_of_antitone _ _ n (fun k hk => sub_nonneg.mpr (hf.2.1 k hk))
    (fun k hk => hf.2.2 k hk) ?_
  exact sum_range_nonneg_of_unimodal _ n 0 h0 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun k _ hkn => hstep k (by omega) hkn) hsum

/-- **Larger unions.** Let `q` be nonnegative and monotone and satisfy the marginal-sum bound with constant
`1`, and let `2 ≤ s < n`. If the gain of a union of `s` of the `n` workers is nonnegative for every `f` in
`C_n`, then the same holds for a union of `s + 1` workers. -/
theorem safe_union_succ.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s < n)
    (hsafe : ∀ f, IsConcaveTech n f → 0 ≤ gain n s q f) :
    ∀ f, IsConcaveTech n f → 0 ≤ gain n (s + 1) q f := by
  refine gain_nonneg_of_threshold_one q hq hq1 n (s + 1) (by omega) hsn ?_
  have h1 := hsafe _ (threshold_isConcaveTech n 1 le_rfl (by omega))
  by_cases hq0 : ∃ B, q B ≠ 0
  · have hsize := size_bound_of_gain_nonneg q hq hq1 hq0 n s hs hsn.le h1
    obtain ⟨r, rfl⟩ : ∃ r, n = s + (r + 1) := ⟨n - s - 1, by omega⟩
    have e1 : s + (r + 1) - s = r + 1 := by omega
    have e2 : s + (r + 1) - (s + 1) = r := by omega
    rw [gain_threshold_one _ _ (by omega) hsn.le, e1] at h1
    rw [e1] at hsize
    rw [gain_threshold_one _ _ (by omega) hsn, e2]
    have hb := moment_zero_pos q hq hq0 (s + (r + 1) - 1)
    have hstep := succ_mul_moment_zero_succ_le q hq r
    have hrs : (r : ℝ) + 1 ≤ s := by
      exact_mod_cast (Nat.le_mul_of_pos_right (r + 1) (by omega : 0 < r + 1 + 1)).trans hsize
    have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    push_cast
    generalize moment (availability q) (s + (r + 1) - 1) 0 = b at *
    generalize moment (availability q) (r + 1) 0 = x at *
    generalize moment (availability q) r 0 = y at *
    refine nonneg_of_mul_nonneg_right (a := (r : ℝ) + 1) ?_ hr
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) hb.le]
  · push Not at hq0
    have hp : availability q = fun _ => 0 := by
      funext t
      simp [availability, hq0]
    rw [gain_eq n (s + 1) (by omega), hp]
    simp [moment]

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
  refine ⟨anyFirm_isNonnegMonotone, anyFirm_isSubmodular, fun t => ?_,
    fun n s hs hsn => gain_anyFirm hT n s hs hsn, fun r hr => ?_⟩
  · rw [anyFirm_eq_constFromTwo, availability_constFromTwo hT]
    ring
  · have h1 : 2 ≤ r * (r + Fintype.card T) := by nlinarith
    have h2 : r * (r + Fintype.card T) + r = r * (r + Fintype.card T + 1) := by ring
    have h3 : r * (r + Fintype.card T + 1) - r * (r + Fintype.card T) = r := by omega
    rw [gain_anyFirm hT _ _ h1 (by omega), h3]
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hc0 : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast hT
    push_cast
    generalize (Fintype.card T : ℝ) = c at hc0 ⊢
    have e : (r : ℝ) * (r + c + 1) + c = (r + 1) * (r + c) := by ring
    rw [e]
    have g1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have g2 : (r : ℝ) + c + 1 ≠ 0 := by positivity
    have g3 : (r : ℝ) + c ≠ 0 := by positivity
    field_simp
    ring

/-- **Safe unions with competing firms.** Let `T` consist of `c ≥ 1` firms, and let `q` be `1` if at least
one of them is present and `0` otherwise. For `2 ≤ s ≤ n` and `r = n - s` the gain is nonnegative for every
`f` in `C_n` if and only if `r (r + c + 1) ≤ n`. -/
theorem safe_union_competing_firms_iff.{u} {T : Type u} [Fintype T] [DecidableEq T]
    (hT : 1 ≤ Fintype.card T) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    (∀ f, IsConcaveTech n f → 0 ≤ gain n s (anyFirm : Finset T → ℝ) f) ↔
      (n - s) * (n - s + Fintype.card T + 1) ≤ n := by
  rw [(union_gain_iff _ anyFirm_isNonnegMonotone anyFirm_marginalSumBound n s hs hsn).1,
    gain_anyFirm hT n s hs hsn]
  obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
  rw [Nat.add_sub_cancel_left, ← Nat.cast_le (α := ℝ)]
  have hc : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast hT
  have hs' : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  push_cast
  generalize (Fintype.card T : ℝ) = c at hc ⊢
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have g1 : (0 : ℝ) < (r + 1) * (r + c + 1) := by positivity
  have g2 : (0 : ℝ) < (s + r) * (s + r + c) := by positivity
  have e : c / (((r : ℝ) + 1) * (r + c + 1)) - s * c / ((s + r) * (s + r + c)) =
      c * (s - 1) / (((r : ℝ) + 1) * (r + c + 1) * ((s + r) * (s + r + c))) *
        (s + r - r * (r + c + 1)) := by
    have h1 := g1.ne'
    have h2 := g2.ne'
    field_simp
    ring
  have hfac : 0 < c * ((s : ℝ) - 1) / (((r : ℝ) + 1) * (r + c + 1) * ((s + r) * (s + r + c))) :=
    div_pos (mul_pos hc (by linarith)) (mul_pos g1 g2)
  rw [e, mul_nonneg_iff_of_pos_left hfac, sub_nonneg]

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
  have h1 := game_two_one
  have h2 := game_two_two
  refine ⟨?_, ?_, ?_, h1, ?_, h2⟩
  · rw [min_sq_eq_rpow]
    exact isNonnegMonotone_min_rpow 20 2 (by norm_num)
  · rw [min_sq_eq_rpow]
    exact marginalSumBound_min_rpow 20 2 (by norm_num)
  · have := (abs_lt.mp h1).1
    norm_num at this ⊢
    linarith
  · have := (abs_lt.mp h2).2
    norm_num at this ⊢
    linarith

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
  exact ⟨isNonnegMonotone_min_rpow 30 (3 / 2) (by norm_num),
    marginalSumBound_min_rpow 30 (3 / 2) (by norm_num), game_three_halves_one, game_three_halves_two⟩

end ShapleyUnionGainReductionSharpConstant
