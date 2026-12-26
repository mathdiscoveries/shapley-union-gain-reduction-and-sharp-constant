/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Availability

@[expose] public section

/-!
# The necessary size of the union

Lemma 4 of the written proof. Let `q` be nonnegative, monotone, not identically zero, and satisfy the
marginal-sum bound with constant `1`, and let `1 < s ≤ n`. If the gain for `f_1` is nonnegative, then
`(n - s) * (n - s + 1) ≤ s`.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-- The expansion of `(1 - t)^r` in the proof of Lemma 4. -/
theorem integral_one_sub_pow_expand (p : ℝ → ℝ) (hp : Continuous p) (u r : ℕ) :
    ∫ t in (0 : ℝ)..1, p t * (1 - t) ^ r = ∑ l ∈ range (u + 1),
      (u.choose l : ℝ) * ∫ t in (0 : ℝ)..1, p t * (t ^ l * (1 - t) ^ (u + r - l)) := by
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  congr 1
  funext t
  have h := add_pow t (1 - t) u
  rw [add_sub_cancel, one_pow] at h
  calc p t * (1 - t) ^ r = p t * (1 - t) ^ r *
        ∑ k ∈ range (u + 1), t ^ k * (1 - t) ^ (u - k) * (u.choose k : ℝ) := by rw [← h, mul_one]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have e : u + r - k = (u - k) + r := by
          have := mem_range.mp hk
          omega
        rw [e, pow_add]
        ring

/-- The comparison with the function `t` in the proof of Lemma 4. -/
theorem moment_zero_le (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h : ∀ t, 0 ≤ t → t ≤ 1 → t * p' t ≤ p t) (u r : ℕ) :
    moment p r 0 ≤ moment p (u + r) 0 *
      (((u : ℝ) + r + 1) * ((u : ℝ) + r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2))) := by
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hle : ∀ l ∈ range (u + 1),
      (u.choose l : ℝ) * ∫ t in (0 : ℝ)..1, p t * (t ^ l * (1 - t) ^ (u + r - l)) ≤
      (u.choose l : ℝ) * (moment p (u + r) 0 * (((u : ℝ) + r + 1) * ((u : ℝ) + r + 2)) *
        ∫ t in (0 : ℝ)..1, t * (t ^ l * (1 - t) ^ (u + r - l))) := by
    intro l hl
    have hl' : l ≤ u + r := by
      have := mem_range.mp hl
      omega
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := moment_le_mul_moment_zero p p' hp hp' h hl'
    have e : ∫ t in (0 : ℝ)..1, t * (t ^ l * (1 - t) ^ (u + r - l)) =
        (((l + 1).factorial * (u + r - l).factorial : ℕ) : ℝ) / ((u + r + 2).factorial : ℝ) := by
      have h2 := integral_pow_mul_one_sub_pow (l + 1) (u + r - l)
      have h3 : l + 1 + (u + r - l) + 1 = u + r + 2 := by omega
      rw [h3] at h2
      rw [← h2]
      congr 1
      funext t
      ring
    have hchoose : ((u + r).choose l : ℝ) * (l.factorial * (u + r - l).factorial : ℕ) =
        ((u + r).factorial : ℝ) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hl']
      push_cast
      ring
    have hcpos : (0 : ℝ) < ((u + r).choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl'
    refine le_of_mul_le_mul_left ?_ hcpos
    rw [e]
    rw [moment] at h1
    refine h1.trans (le_of_eq ?_)
    have hf : ((u + r).factorial : ℝ) ≠ 0 := by positivity
    have e2 : ((u + r + 2).factorial : ℝ) =
        ((u : ℝ) + r + 2) * (((u : ℝ) + r + 1) * ((u + r).factorial : ℝ)) := by
      rw [show u + r + 2 = (u + r + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have e3 : (((l + 1).factorial * (u + r - l).factorial : ℕ) : ℝ) =
        ((l : ℝ) + 1) * (l.factorial * (u + r - l).factorial : ℕ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e2, e3]
    have h5 : (u : ℝ) + r + 2 ≠ 0 := by positivity
    have h6 : (u : ℝ) + r + 1 ≠ 0 := by positivity
    field_simp
    rw [← hchoose]
    ring
  rw [moment_zero, integral_one_sub_pow_expand p hpc u r]
  refine (sum_le_sum hle).trans (le_of_eq ?_)
  have h2 := integral_one_sub_pow_expand (fun t => t) continuous_id u r
  have h3 := integral_pow_mul_one_sub_pow 1 r
  simp only [pow_one] at h3
  rw [h3] at h2
  calc _ = moment p (u + r) 0 * (((u : ℝ) + r + 1) * ((u : ℝ) + r + 2)) *
        ∑ l ∈ range (u + 1), (u.choose l : ℝ) *
          ∫ t in (0 : ℝ)..1, t * (t ^ l * (1 - t) ^ (u + r - l)) := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [← h2]
        have e4 : ((1 + r + 1).factorial : ℝ) = ((r : ℝ) + 2) * (((r : ℝ) + 1) * (r.factorial : ℝ)) := by
          rw [show 1 + r + 1 = (r + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        rw [e4, Nat.factorial_one, one_mul]
        have hf : (r.factorial : ℝ) ≠ 0 := by positivity
        field_simp

theorem moment_zero_pos.{u} {T : Type u} [Fintype T] (q : Finset T → ℝ) (hq : IsNonnegMonotone q)
    (hq0 : ∃ B, q B ≠ 0) (m : ℕ) : 0 < moment (availability q) m 0 := by
  obtain ⟨B, hB⟩ := hq0
  have hBpos : 0 < q B := lt_of_le_of_ne (hq.1 B) (Ne.symm hB)
  have hcont := continuous_availability q
  have hint := integral_pow_mul_one_sub_pow B.card (Fintype.card T - B.card + m)
  have hpos : 0 < ∫ t in (0 : ℝ)..1,
      q B * (t ^ B.card * (1 - t) ^ (Fintype.card T - B.card + m)) := by
    rw [intervalIntegral.integral_const_mul, hint]
    positivity
  rw [moment_zero]
  refine hpos.trans_le (intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_)
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : q B * t ^ B.card * (1 - t) ^ (Fintype.card T - B.card) ≤ availability q t :=
    single_le_sum (f := fun B : Finset T => q B * t ^ B.card * (1 - t) ^ (Fintype.card T - B.card))
      (fun B _ => mul_nonneg (mul_nonneg (hq.1 B) (pow_nonneg ht.1 _)) (pow_nonneg h1 _)) (mem_univ B)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (pow_nonneg h1 m))
  rw [pow_add]
  ring

/-- The integrals `A_m` of `p_q(t) (1 - t)^m` satisfy `(r + 2) A_{r+1} ≤ (r + 1) A_r`. -/
theorem succ_mul_moment_zero_succ_le.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (r : ℕ) :
    ((r : ℝ) + 2) * moment (availability q) (r + 1) 0 ≤ ((r : ℝ) + 1) * moment (availability q) r 0 := by
  have h := moment_le_succ _ _ (hasDerivAt_availability q) (continuous_availabilityDeriv q)
    (fun t => availabilityDeriv_nonneg q hq) (Nat.succ_pos r)
  have hcont := continuous_availability q
  have e : moment (availability q) (r + 1) (0 + 1) =
      ((r : ℝ) + 1) * (moment (availability q) r 0 - moment (availability q) (r + 1) 0) := by
    rw [moment_zero, moment_zero, moment, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), zero_add, Nat.choose_one_right,
      Nat.add_sub_cancel]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e] at h
  linarith

/-- Lemma 4, for every union size `s ≤ n`, including `s = n`. -/
theorem size_bound_of_gain_nonneg.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (hq0 : ∃ B, q B ≠ 0) (n s : ℕ) (hs : 2 ≤ s)
    (hsn : s ≤ n) (hgain : 0 ≤ gain n s q (threshold 1)) : (n - s) * (n - s + 1) ≤ s := by
  obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have e1 : u + 1 + r - (u + 1) = r := by omega
  have e2 : u + 1 + r - 1 = u + r := by omega
  rw [gain_threshold_one _ _ (by omega) hsn, e1, e2] at hgain
  rw [e1]
  have h1 := moment_zero_le _ _ (hasDerivAt_availability q) (continuous_availabilityDeriv q)
    (fun t => mul_availabilityDeriv_le q hq1) u r
  have h2 := moment_zero_pos q hq hq0 (u + r)
  have hr : (0 : ℝ) < ((r : ℝ) + 1) * ((r : ℝ) + 2) := by positivity
  have h3 : ((u + 1 : ℕ) : ℝ) ≤
      ((u : ℝ) + r + 1) * ((u : ℝ) + r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
    refine le_of_mul_le_mul_left ?_ h2
    linarith
  rw [le_div_iff₀ hr] at h3
  have hu : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have h4 : 0 ≤ (u : ℝ) * ((u : ℝ) + 1 - (r : ℝ) * ((r : ℝ) + 1)) := by
    push_cast at h3
    nlinarith
  have h5 : 0 ≤ (u : ℝ) + 1 - (r : ℝ) * ((r : ℝ) + 1) :=
    nonneg_of_mul_nonneg_right h4 (by linarith)
  have h6 : (r : ℝ) * ((r : ℝ) + 1) ≤ (u : ℝ) + 1 := by linarith
  exact_mod_cast h6

end ShapleyUnionGainReductionSharpConstant
