/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Moments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# The gain for `f_2`, and functions of the number of other players

For `2 ≤ s ≤ n - 1` the gains for `f_1` and `f_2` depend on the availability polynomial only through the
integrals `moment p m 0 = ∫ p(t) (1 - t)^m`. If `q(B)` depends only on the number of members of `B`, these
are finite sums (`moment_zero_card`). If `q` is also constant from two members on and there is at least one
other player, they are rational functions of `m` and the number of other players
(`moment_zero_constFromTwo`). The file also proves the marginal-sum
bound with constant `κ ≥ 1` for `q(B) = min(|B|, h)^κ`, where `h` is any natural number, as in Step 3 of
part (ii) of the written proof.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## The gain for `f_2` -/

theorem moment_one (p : ℝ → ℝ) (hp : Continuous p) (m : ℕ) :
    moment p (m + 1) 1 = ((m : ℝ) + 1) * (moment p m 0 - moment p (m + 1) 0) := by
  rw [moment_zero, moment_zero, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), moment, Nat.choose_one_right,
    Nat.add_sub_cancel]
  push_cast
  congr 2
  funext t
  ring

/-- Lemma 1, the gain for `f_2`, in terms of moments. -/
theorem gain_threshold_two.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hs : 2 ≤ s)
    (hsn : s + 1 ≤ n) (q : Finset T → ℝ) :
    gain n s q (threshold 2) =
      2 * moment (availability q) (n - s) 0 + moment (availability q) (n - s) 1 -
        s * (moment (availability q) (n - 1) 0 + moment (availability q) (n - 1) 1) := by
  obtain ⟨r, hr⟩ : ∃ r, n - s = r + 1 := ⟨n - s - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [gain_eq _ s (by omega), hr, sum_range_succ', sum_range_succ', sum_range_succ' _ (m + 1),
    sum_range_succ' _ m]
  have h1 : ∀ j : ℕ, threshold 2 (j + 1 + 1 + s) - threshold 2 (j + 1 + 1) = 0 := fun j => by
    rw [threshold, threshold, min_eq_right (by omega), min_eq_right (by omega), sub_self]
  have h2 : ∀ j : ℕ, threshold 2 (j + 1 + 1 + 1) - threshold 2 (j + 1 + 1) = 0 := fun j => by
    rw [threshold, threshold, min_eq_right (by omega), min_eq_right (by omega), sub_self]
  simp only [h1, h2, zero_mul, sum_const_zero, zero_add]
  have h3 : threshold 2 (1 + s) - threshold 2 1 = 1 := by
    rw [threshold, threshold, min_eq_right (by omega)]
    norm_num
  have h4 : threshold 2 s - threshold 2 0 = 2 := by
    rw [threshold, threshold, min_eq_right hs]
    norm_num
  have h5 : threshold 2 (1 + 1) - threshold 2 1 = 1 := by norm_num [threshold]
  have h6 : threshold 2 1 - threshold 2 0 = 1 := by norm_num [threshold]
  rw [h3, h4, h5, h6]
  ring

/-- Lemma 1, the gain for `f_2`, as the integral in the written proof. -/
theorem gain_threshold_two_eq_integral.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hs : 2 ≤ s)
    (hsn : s + 1 ≤ n) (q : Finset T → ℝ) :
    gain n s q (threshold 2) = ∫ t in (0 : ℝ)..1, availability q t *
      (2 * (1 - t) ^ (n - s) + ((n - s : ℕ) : ℝ) * t * (1 - t) ^ (n - s - 1) -
        (s : ℝ) * (1 - t) ^ (n - 1) - (s : ℝ) * ((n - 1 : ℕ) : ℝ) * t * (1 - t) ^ (n - 2)) := by
  have hcont := continuous_availability q
  have e : n - 1 - 1 = n - 2 := by omega
  rw [gain_threshold_two n s hs hsn, moment, moment, moment, moment, e]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1
  funext t
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero]
  ring

/-- The form of `gain_threshold_two` that is evaluated in the examples. -/
theorem gain_threshold_two_eq.{u} {T : Type u} [Fintype T] [DecidableEq T] (r u : ℕ) (hu : 1 ≤ u)
    (q : Finset T → ℝ) :
    gain (r + u + 2) (u + 1) q (threshold 2) =
      2 * moment (availability q) (r + 1) 0 +
        ((r : ℝ) + 1) * (moment (availability q) r 0 - moment (availability q) (r + 1) 0) -
        ((u : ℝ) + 1) * (moment (availability q) (r + u + 1) 0 +
          ((r : ℝ) + u + 1) *
            (moment (availability q) (r + u) 0 - moment (availability q) (r + u + 1) 0)) := by
  have e1 : r + u + 2 - (u + 1) = r + 1 := by omega
  have e2 : r + u + 2 - 1 = r + u + 1 := by omega
  rw [gain_threshold_two _ _ (by omega) (by omega), e1, e2, moment_one _ (continuous_availability q),
    moment_one _ (continuous_availability q)]
  push_cast
  ring

/-! ## Functions of the number of members -/

theorem availability_card.{u} {T : Type u} [Fintype T] (φ : ℕ → ℝ) (t : ℝ) :
    availability (fun B : Finset T => φ B.card) t = ∑ j ∈ range (Fintype.card T + 1),
      φ j * ((Fintype.card T).choose j * (t ^ j * (1 - t) ^ (Fintype.card T - j))) := by
  rw [availability, ← powerset_univ,
    sum_powerset_apply_card (fun j => φ j * t ^ j * (1 - t) ^ (Fintype.card T - j)), card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- The finite sums behind the two explicit games. -/
theorem moment_zero_card.{u} {T : Type u} [Fintype T] (φ : ℕ → ℝ) (m : ℕ) :
    moment (availability fun B : Finset T => φ B.card) m 0 = ∑ j ∈ range (Fintype.card T + 1),
      φ j * (((Fintype.card T).choose j * (j.factorial * (Fintype.card T - j + m).factorial) : ℕ) /
        ((Fintype.card T + m + 1).factorial : ℝ)) := by
  rw [moment_zero]
  have e : ∀ t : ℝ, availability (fun B : Finset T => φ B.card) t * (1 - t) ^ m =
      ∑ j ∈ range (Fintype.card T + 1),
        φ j * ((Fintype.card T).choose j * (t ^ j * (1 - t) ^ (Fintype.card T - j + m))) := fun t => by
    rw [availability_card, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine sum_congr rfl fun j hj => ?_
  have h : j + (Fintype.card T - j + m) + 1 = Fintype.card T + m + 1 := by
    have := mem_range.mp hj
    omega
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_mul_one_sub_pow, h]
  push_cast
  ring

/-- The function of the number of members with the values `c - a`, `c - b`, `c`, `c`, `c`, …. For
`c = a = 1` and `b = 0` it is `anyFirm`. -/
def constFromTwo.{u} {T : Type u} (a b c : ℝ) (B : Finset T) : ℝ :=
  c - (if B.card = 0 then a else 0) - if B.card = 1 then b else 0

theorem availability_constFromTwo.{u} {T : Type u} [Fintype T] (hT : 1 ≤ Fintype.card T) (a b c t : ℝ) :
    availability (constFromTwo a b c : Finset T → ℝ) t =
      c - a * (1 - t) ^ Fintype.card T -
        b * Fintype.card T * (t * (1 - t) ^ (Fintype.card T - 1)) := by
  have h := availability_card (T := T)
    (fun j => c - (if j = 0 then a else 0) - if j = 1 then b else 0) t
  change availability (constFromTwo a b c : Finset T → ℝ) t = _ at h
  rw [h]
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ← mul_sum]
  have h1 := add_pow t (1 - t) (Fintype.card T)
  rw [add_sub_cancel, one_pow] at h1
  have h2 : ∑ j ∈ range (Fintype.card T + 1),
      ((Fintype.card T).choose j : ℝ) * (t ^ j * (1 - t) ^ (Fintype.card T - j)) = 1 := by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h1.symm
    ring
  rw [h2]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero]
  ring

theorem moment_zero_constFromTwo.{u} {T : Type u} [Fintype T] (hT : 1 ≤ Fintype.card T) (a b c : ℝ)
    (m : ℕ) :
    moment (availability (constFromTwo a b c : Finset T → ℝ)) m 0 =
      c / ((m : ℝ) + 1) - a / ((Fintype.card T : ℝ) + m + 1) -
        b * Fintype.card T / (((Fintype.card T : ℝ) + m) * ((Fintype.card T : ℝ) + m + 1)) := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card T = M + 1 := ⟨Fintype.card T - 1, by omega⟩
  have h0 := integral_pow_mul_one_sub_pow 0 m
  have h1 := integral_pow_mul_one_sub_pow 0 (Fintype.card T + m)
  have h2 := integral_pow_mul_one_sub_pow 1 (M + m)
  simp only [pow_zero, one_mul, pow_one] at h0 h1 h2
  rw [moment_zero]
  have e : ∀ t : ℝ, availability (constFromTwo a b c : Finset T → ℝ) t * (1 - t) ^ m =
      c * (1 - t) ^ m - a * (1 - t) ^ (Fintype.card T + m) -
        b * Fintype.card T * (t * (1 - t) ^ (M + m)) := fun t => by
    rw [availability_constFromTwo hT, hM, Nat.add_sub_cancel]
    ring
  simp only [e]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h0, h1, h2, hM]
  have f1 : ((0 + m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [zero_add, Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((0 + (M + 1 + m) + 1).factorial : ℝ) =
      ((M : ℝ) + 1 + m + 1) * ((M + 1 + m).factorial : ℝ) := by
    rw [zero_add, Nat.factorial_succ]
    push_cast
    ring
  have f3 : ((1 + (M + m) + 1).factorial : ℝ) =
      ((M : ℝ) + 1 + m + 1) * (((M : ℝ) + 1 + m) * ((M + m).factorial : ℝ)) := by
    rw [show 1 + (M + m) + 1 = (M + m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [f1, f2, f3]
  have g1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have g2 : ((M + 1 + m).factorial : ℝ) ≠ 0 := by positivity
  have g3 : ((M + m).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]
  field_simp

/-! ## Powers of the capped number of members -/

/-- Step 3 of part (ii), the marginal-sum bound. -/
theorem marginalSumBound_min_rpow.{u} {T : Type u} [DecidableEq T] (h : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    MarginalSumBound κ (fun B : Finset T => ((min B.card h : ℕ) : ℝ) ^ κ) := by
  intro B
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ ((min k h : ℕ) : ℝ) ^ κ := fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hterm : ∀ i ∈ B, (((min B.card h : ℕ) : ℝ) ^ κ - ((min (B.erase i).card h : ℕ) : ℝ) ^ κ) =
      ((min B.card h : ℕ) : ℝ) ^ κ - ((min (B.card - 1) h : ℕ) : ℝ) ^ κ := fun i hi => by
    rw [card_erase_of_mem hi]
  change ∑ i ∈ B, (((min B.card h : ℕ) : ℝ) ^ κ - ((min (B.erase i).card h : ℕ) : ℝ) ^ κ) ≤
    κ * ((min B.card h : ℕ) : ℝ) ^ κ
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos B.card with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by linarith) (hnn 0)
  rcases Nat.lt_or_ge h B.card with h1 | h1
  · rw [min_eq_right h1.le, min_eq_right (by omega), sub_self, mul_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [min_eq_left h1, min_eq_left (by omega)]
    have hj : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast h0
    have hj1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast h0
    have hs : (-1 : ℝ) ≤ -(1 / (B.card : ℝ)) := by
      have : 1 / (B.card : ℝ) ≤ 1 := by
        rw [div_le_one hj]
        exact hj1
      linarith
    have hB := one_add_mul_self_le_rpow_one_add hs hκ
    have hJ : (0 : ℝ) < (B.card : ℝ) ^ κ := Real.rpow_pos_of_pos hj κ
    have e : ((B.card - 1 : ℕ) : ℝ) ^ κ = (1 + -(1 / (B.card : ℝ))) ^ κ * (B.card : ℝ) ^ κ := by
      rw [← Real.mul_rpow (by linarith) hj.le, Nat.cast_sub h0]
      congr 1
      field_simp
      push_cast
      ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right hB (mul_pos hj hJ).le
    have h3 : (1 + κ * -(1 / (B.card : ℝ))) * ((B.card : ℝ) * (B.card : ℝ) ^ κ) =
        (B.card : ℝ) * (B.card : ℝ) ^ κ - κ * (B.card : ℝ) ^ κ := by
      field_simp
      ring
    rw [h3] at h2
    linarith

theorem isNonnegMonotone_min_rpow.{u} {T : Type u} (h : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    IsNonnegMonotone (fun B : Finset T => ((min B.card h : ℕ) : ℝ) ^ κ) := by
  refine ⟨fun B => Real.rpow_nonneg (Nat.cast_nonneg _) _, fun B B' hB => ?_⟩
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hκ
  exact_mod_cast min_le_min_right h (card_le_card hB)

end ShapleyUnionGainReductionSharpConstant
