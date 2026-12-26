/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Moments

@[expose] public section

/-!
# The availability polynomial and its moments

For a nonnegative monotone `q` that satisfies the marginal-sum bound with constant `1`, the availability
polynomial `p` has `p' ≥ 0` and `t p'(t) ≤ p(t)` on `[0, 1]`. This is Lemma 2 of the written proof.
Integration by parts turns these two inequalities into statements about moments, for `k < d`:
`moment p d k ≤ moment p d (k + 1)` and
`(k + 1) * moment p d (k + 1) ≤ (k + 2) * moment p d k`. This is Lemma 3.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## Lemma 2 -/

/-- Exchanges the sums over `B` and over `i ∈ B`, and writes `B = A ∪ {i}`. -/
theorem sum_sum_mem.{u} {T : Type u} [Fintype T] [DecidableEq T] (Y : Finset T → T → ℝ) :
    ∑ B : Finset T, ∑ i ∈ B, Y B i = ∑ i : T, ∑ A ∈ (univ.erase i).powerset, Y (insert i A) i := by
  rw [sum_comm' (t' := univ) (s' := fun i => univ.filter fun B => i ∈ B) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_nbij' (fun B => B.erase i) (fun A => insert i A) ?_ ?_ ?_ ?_ ?_
  · intro B _
    exact mem_powerset.mpr (erase_subset_erase i (subset_univ B))
  · intro A _
    simp
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2
  · intro A hA
    exact erase_insert fun h => by simpa using mem_powerset.mp hA h
  · intro B hB
    rw [insert_erase (mem_filter.mp hB).2]

/-- Exchanges the sums over `A` and over `i ∉ A`. -/
theorem sum_sum_not_mem.{u} {T : Type u} [Fintype T] [DecidableEq T] (Y : Finset T → T → ℝ) :
    ∑ A : Finset T, ∑ i ∈ univ \ A, Y A i = ∑ i : T, ∑ A ∈ (univ.erase i).powerset, Y A i := by
  refine sum_comm' fun A i => ?_
  simp only [mem_univ, mem_sdiff, true_and, and_true, mem_powerset]
  constructor
  · intro h j hj
    exact mem_erase.mpr ⟨fun e => h (e ▸ hj), mem_univ j⟩
  · intro h hi
    simpa using h hi

/-- The derivative of the availability polynomial, in the form that shows its sign. -/
def availabilityDeriv.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ) (t : ℝ) : ℝ :=
  ∑ i : T, ∑ A ∈ (univ.erase i).powerset,
    (q (insert i A) - q A) * (t ^ A.card * (1 - t) ^ (Fintype.card T - 1 - A.card))

theorem continuous_availabilityDeriv.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ) :
    Continuous (availabilityDeriv q) := by
  unfold availabilityDeriv
  fun_prop

theorem hasDerivAt_availability.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ) (t : ℝ) :
    HasDerivAt (availability q) (availabilityDeriv q t) t := by
  have h1 : HasDerivAt (availability q) (∑ B : Finset T,
      (q B * ((B.card : ℝ) * t ^ (B.card - 1)) * (1 - t) ^ (Fintype.card T - B.card) +
        q B * t ^ B.card *
          (((Fintype.card T - B.card : ℕ) : ℝ) * (1 - t) ^ (Fintype.card T - B.card - 1) * (-1)))) t := by
    unfold availability
    refine HasDerivAt.fun_sum fun B _ => ?_
    exact ((hasDerivAt_pow B.card t).const_mul (q B)).mul
      (((hasDerivAt_id t).const_sub 1).pow (Fintype.card T - B.card))
  refine h1.congr_deriv ?_
  rw [sum_add_distrib]
  have e1 : ∑ B : Finset T, q B * ((B.card : ℝ) * t ^ (B.card - 1)) *
      (1 - t) ^ (Fintype.card T - B.card) =
      ∑ B : Finset T, ∑ i ∈ B, q B * t ^ (B.card - 1) * (1 - t) ^ (Fintype.card T - B.card) := by
    refine sum_congr rfl fun B _ => ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  have e2 : ∑ B : Finset T, q B * t ^ B.card *
      (((Fintype.card T - B.card : ℕ) : ℝ) * (1 - t) ^ (Fintype.card T - B.card - 1) * (-1)) =
      ∑ B : Finset T, ∑ i ∈ univ \ B,
        -(q B * t ^ B.card * (1 - t) ^ (Fintype.card T - B.card - 1)) := by
    refine sum_congr rfl fun B _ => ?_
    rw [sum_const, card_sdiff_of_subset (subset_univ B), card_univ, nsmul_eq_mul]
    ring
  rw [e1, e2, sum_sum_mem, sum_sum_not_mem, ← sum_add_distrib, availabilityDeriv]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  have hi : i ∉ A := fun h => by simpa using mem_powerset.mp hA h
  have h3 : Fintype.card T - (A.card + 1) = Fintype.card T - 1 - A.card := by omega
  have h4 : Fintype.card T - A.card - 1 = Fintype.card T - 1 - A.card := by omega
  rw [card_insert_of_notMem hi, h3, h4, Nat.add_sub_cancel]
  ring

theorem availability_nonneg.{u} {T : Type u} [Fintype T] (q : Finset T → ℝ) (hq : IsNonnegMonotone q)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ availability q t :=
  sum_nonneg fun B _ => mul_nonneg (mul_nonneg (hq.1 B) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Lemma 2, first inequality. -/
theorem availabilityDeriv_nonneg.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ availabilityDeriv q t :=
  sum_nonneg fun i _ => sum_nonneg fun A _ => mul_nonneg
    (sub_nonneg.mpr (hq.2 _ _ (subset_insert i A)))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _))

/-- Lemma 2, second inequality. -/
theorem mul_availabilityDeriv_le.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq1 : MarginalSumBound 1 q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * availabilityDeriv q t ≤ availability q t := by
  have e : t * availabilityDeriv q t = ∑ B : Finset T,
      (∑ i ∈ B, (q B - q (B.erase i))) * (t ^ B.card * (1 - t) ^ (Fintype.card T - B.card)) := by
    simp only [sum_mul]
    rw [sum_sum_mem, availabilityDeriv, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have hi : i ∉ A := fun h => by simpa using mem_powerset.mp hA h
    have h3 : Fintype.card T - (A.card + 1) = Fintype.card T - 1 - A.card := by omega
    rw [card_insert_of_notMem hi, h3, erase_insert hi]
    ring
  rw [e]
  refine sum_le_sum fun B _ => ?_
  have h := hq1 B
  rw [one_mul] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _))

/-! ## Lemma 3 -/

/-- The integration by parts in Lemma 3. -/
theorem integral_deriv_mul (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    {d k : ℕ} (hk : k < d) :
    ∫ t in (0 : ℝ)..1, p' t * (t ^ (k + 1) * (1 - t) ^ (d - k)) =
      ((d : ℝ) - k) * (∫ t in (0 : ℝ)..1, p t * (t ^ (k + 1) * (1 - t) ^ (d - (k + 1)))) -
        ((k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p t * (t ^ k * (1 - t) ^ (d - k)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = k + 1 + e := ⟨d - (k + 1), by omega⟩
  have h1 : k + 1 + e - k = e + 1 := by omega
  have h2 : k + 1 + e - (k + 1) = e := by omega
  rw [h1, h2]
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (e + 1))
      (((k : ℝ) + 1) * (x ^ k * (1 - x) ^ (e + 1)) - ((e : ℝ) + 1) * (x ^ (k + 1) * (1 - x) ^ e)) x :=
    fun x _ => by
      have h := (hasDerivAt_pow (k + 1) x).mul (((hasDerivAt_id x).const_sub 1).pow (e + 1))
      refine HasDerivAt.congr_deriv (f := fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (e + 1)) h ?_
      simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (fun x _ => hp x) hv
    (hp'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have e1 : ∫ t in (0 : ℝ)..1, p t * (((k : ℝ) + 1) * (t ^ k * (1 - t) ^ (e + 1)) -
      ((e : ℝ) + 1) * (t ^ (k + 1) * (1 - t) ^ e)) =
      ((k : ℝ) + 1) * (∫ t in (0 : ℝ)..1, p t * (t ^ k * (1 - t) ^ (e + 1))) -
        ((e : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p t * (t ^ (k + 1) * (1 - t) ^ e) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1
    funext t
    ring
  rw [e1] at h
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, zero_sub] at h
  push_cast
  linarith

/-- Lemma 3, items 1 and 2: one step. -/
theorem moment_le_succ (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ p' t) {d k : ℕ} (hk : k < d) : moment p d k ≤ moment p d (k + 1) := by
  have hI := integral_deriv_mul p p' hp hp' hk
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..1, p' t * (t ^ (k + 1) * (1 - t) ^ (d - k)) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg (h t ht.1 ht.2)
      (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))
  have hc : (d.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (d.choose k : ℝ) * ((d : ℝ) - k) := by
    have := Nat.choose_succ_right_eq d k
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [hI] at hpos
  have hC : (0 : ℝ) ≤ d.choose k := Nat.cast_nonneg _
  rw [moment, moment]
  refine le_of_mul_le_mul_right ?_ hk1
  have h2 := mul_nonneg hC hpos
  calc _ ≤ ((d.choose k : ℝ) * ((d : ℝ) - k)) *
        ∫ t in (0 : ℝ)..1, p t * (t ^ (k + 1) * (1 - t) ^ (d - (k + 1))) := by linarith
    _ = _ := by
        rw [← hc]
        ring

/-- Lemma 3, item 3: one step. -/
theorem moment_succ_le (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h : ∀ t, 0 ≤ t → t ≤ 1 → t * p' t ≤ p t) {d k : ℕ} (hk : k < d) :
    ((k : ℝ) + 1) * moment p d (k + 1) ≤ ((k : ℝ) + 2) * moment p d k := by
  have hI := integral_deriv_mul p p' hp hp' hk
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hle : ∫ t in (0 : ℝ)..1, p' t * (t ^ (k + 1) * (1 - t) ^ (d - k)) ≤
      ∫ t in (0 : ℝ)..1, p t * (t ^ k * (1 - t) ^ (d - k)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_
    have h1 := mul_le_mul_of_nonneg_right (h t ht.1 ht.2)
      (mul_nonneg (pow_nonneg ht.1 k) (pow_nonneg (sub_nonneg.mpr ht.2) (d - k)))
    refine le_trans (le_of_eq ?_) h1
    ring
  have hc : (d.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (d.choose k : ℝ) * ((d : ℝ) - k) := by
    have := Nat.choose_succ_right_eq d k
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast this
  have hC : (0 : ℝ) ≤ d.choose k := Nat.cast_nonneg _
  rw [hI] at hle
  rw [moment, moment]
  have h2 := mul_le_mul_of_nonneg_left hle hC
  calc _ = ((d.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) *
        ∫ t in (0 : ℝ)..1, p t * (t ^ (k + 1) * (1 - t) ^ (d - (k + 1))) := by ring
    _ ≤ _ := by
        rw [hc]
        linarith

theorem moment_nonneg (p : ℝ → ℝ) (h : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ p t) (m k : ℕ) : 0 ≤ moment p m k :=
  mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (h t ht.1 ht.2) (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)))

/-- Lemma 3, item 3, summed up. -/
theorem moment_le_mul_moment_zero (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h : ∀ t, 0 ≤ t → t ≤ 1 → t * p' t ≤ p t) {d k : ℕ} (hk : k ≤ d) :
    moment p d k ≤ ((k : ℝ) + 1) * moment p d 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := moment_succ_le p p' hp hp' h (Nat.lt_of_succ_le hk)
    have h2 := ih (Nat.le_of_succ_le hk)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hk1
    push_cast
    nlinarith

/-- The consequence of Lemma 3 that the reduction uses. -/
theorem moment_succ_sub_le (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h : ∀ t, 0 ≤ t → t ≤ 1 → t * p' t ≤ p t) {d k : ℕ} (hk : k < d) :
    moment p d (k + 1) - moment p d k ≤ moment p d 0 := by
  have h1 := moment_succ_le p p' hp hp' h hk
  have h2 := moment_le_mul_moment_zero p p' hp hp' h hk.le
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hk1
  linarith

end ShapleyUnionGainReductionSharpConstant
