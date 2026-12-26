/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.SizeBound

@[expose] public section

/-!
# From `f_1` to all concave functions

Let `q` be nonnegative and monotone and satisfy the marginal-sum bound with constant `1`, and let
`2 ≤ s ≤ n`. If the gain for `f_1` is nonnegative, then it is nonnegative for every `f` in `C_n`
(`gain_nonneg_of_threshold_one`).

The written proof decomposes `f` into `f_1, …, f_n`. Here `f` is written as a sum of the steps
`x ↦ 1` for `x ≥ k + 1` and `0` otherwise, with the increments of `f` as weights (`gain_eq_sum_step`), and
the gain at `f_m`, `m ≤ n`, is the sum of the first `m` gains of steps. If `q` is not zero and the gain at
`f_1` is nonnegative, the gains of the steps first rise from the gain at `f_1` and then fall. They sum to
zero, so all their partial sums are nonnegative. Summation by
parts against the nonincreasing increments of `f` finishes the proof. The file also shows that nonnegative
monotone submodular functions satisfy the marginal-sum bound with constant `1`.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-! ## Two facts about finite sequences -/

/-- The case distinction at the end of the proof of (b) ⟹ (a). -/
theorem sum_range_nonneg_of_unimodal (D : ℕ → ℝ) (n r : ℕ) (h0 : 0 ≤ D 0)
    (hup : ∀ k, k < r → D k ≤ D (k + 1)) (hdown : ∀ k, r ≤ k → k + 1 < n → D (k + 1) ≤ D k)
    (hsum : ∑ k ∈ range n, D k = 0) (m : ℕ) (hm : m ≤ n) : 0 ≤ ∑ k ∈ range m, D k := by
  have hrise : ∀ k, k ≤ r → 0 ≤ D k := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun hk => (ih (by omega)).trans (hup k (by omega))
  have hfall : ∀ a b, r ≤ a → a ≤ b → b < n → D b ≤ D a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih => exact fun h => (hdown b (by omega) h).trans (ih (by omega))
  by_cases hc : ∀ k ∈ range m, 0 ≤ D k
  · exact sum_nonneg hc
  · push Not at hc
    obtain ⟨j, hj, hneg⟩ := hc
    have hjm := mem_range.mp hj
    have hjr : r ≤ j := by
      by_contra h
      exact absurd (hrise j (by omega)) (not_le.mpr hneg)
    have h1 : ∑ k ∈ range m, D k + ∑ k ∈ Ico m n, D k = 0 := by
      rw [sum_range_add_sum_Ico _ hm, hsum]
    have h2 : ∑ k ∈ Ico m n, D k ≤ 0 := sum_nonpos fun k hk => by
      rw [mem_Ico] at hk
      exact (hfall j k hjr (by omega) hk.2).trans hneg.le
    linarith

/-- Summation by parts, in place of the decomposition of `f` into `f_1, …, f_n`. -/
theorem sum_mul_nonneg_of_antitone (d D : ℕ → ℝ) (n : ℕ) (hd : ∀ k, k < n → 0 ≤ d k)
    (hanti : ∀ k, k + 1 < n → d (k + 1) ≤ d k) (hD : ∀ m, m ≤ n → 0 ≤ ∑ k ∈ range m, D k) :
    0 ≤ ∑ k ∈ range n, d k * D k := by
  have key : ∀ m, m + 1 ≤ n → d m * ∑ k ∈ range (m + 1), D k ≤ ∑ k ∈ range (m + 1), d k * D k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [sum_range_succ (fun k => d k * D k), sum_range_succ D (m + 1), mul_add]
      have h2 := mul_le_mul_of_nonneg_right (hanti m (by omega)) (hD (m + 1) (by omega))
      linarith
  cases n with
  | zero => simp
  | succ m => exact (mul_nonneg (hd m (by omega)) (hD (m + 1) le_rfl)).trans (key m le_rfl)

/-! ## Gains of steps -/

/-- The gain `D_k` of the written proof: the gain for the step function that is `1` from `k + 1` on. -/
noncomputable def stepGain (p : ℝ → ℝ) (n s k : ℕ) : ℝ :=
  ∑ j ∈ range (n - s + 1), (if j ≤ k ∧ k < j + s then moment p (n - s) j else 0) -
    s * moment p (n - 1) k

/-- The increment of a function over `s` steps, as a sum of its single increments. -/
theorem sub_eq_sum_increments (f : ℕ → ℝ) (n s j : ℕ) (h : j + s ≤ n) :
    f (j + s) - f j = ∑ k ∈ range n, if j ≤ k ∧ k < j + s then f (k + 1) - f k else 0 := by
  rw [← sum_filter]
  have e : (range n).filter (fun k => j ≤ k ∧ k < j + s) = Ico j (j + s) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h1 := sum_range_sub (fun i => f (j + i)) s
  simp only [add_zero] at h1
  rw [← h1]
  rfl

theorem gain_eq_sum_step.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hn : 1 ≤ n) (hsn : s ≤ n)
    (q : Finset T → ℝ) (f : ℕ → ℝ) :
    gain n s q f = ∑ k ∈ range n, (f (k + 1) - f k) * stepGain (availability q) n s k := by
  rw [gain_eq n s hn]
  have e : ∑ j ∈ range (n - s + 1), (f (j + s) - f j) * moment (availability q) (n - s) j =
      ∑ k ∈ range n, (f (k + 1) - f k) *
        ∑ j ∈ range (n - s + 1), if j ≤ k ∧ k < j + s then moment (availability q) (n - s) j else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + s ≤ n := by
      have := mem_range.mp hj
      omega
    rw [sub_eq_sum_increments f n s j hj', sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [e, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [stepGain]
  ring

/-- The gain at `f_m` is the sum of the first `m` step gains. -/
theorem gain_threshold_eq_sum.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s m : ℕ) (hn : 1 ≤ n)
    (hsn : s ≤ n) (hmn : m ≤ n) (q : Finset T → ℝ) :
    gain n s q (threshold m) = ∑ k ∈ range m, stepGain (availability q) n s k := by
  rw [gain_eq_sum_step n s hn hsn, ← sum_range_add_sum_Ico _ hmn]
  have h1 : ∀ k ∈ range m, (threshold m (k + 1) - threshold m k) * stepGain (availability q) n s k =
      stepGain (availability q) n s k := fun k hk => by
    have := mem_range.mp hk
    rw [threshold, threshold, min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring
  have h2 : ∀ k ∈ Ico m n, (threshold m (k + 1) - threshold m k) * stepGain (availability q) n s k =
      0 := fun k hk => by
    have := mem_Ico.mp hk
    rw [threshold, threshold, min_eq_right (by omega), min_eq_right (by omega), sub_self, zero_mul]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const_zero, add_zero]

/-- Lemma 1: the gain for the linear function `f_n` is zero. -/
theorem gain_threshold_self.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hn : 1 ≤ n)
    (hsn : s ≤ n) (q : Finset T → ℝ) : gain n s q (threshold n) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gain_eq _ s hn]
  have h1 : ∀ j ∈ range (m + 1 - s + 1), (threshold (m + 1) (j + s) - threshold (m + 1) j) *
      moment (availability q) (m + 1 - s) j = s * moment (availability q) (m + 1 - s) j := fun j hj => by
    have := mem_range.mp hj
    rw [threshold, threshold, min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring
  have h2 : ∀ k ∈ range (m + 1), (threshold (m + 1) (k + 1) - threshold (m + 1) k) *
      moment (availability q) (m + 1 - 1) k = moment (availability q) m k := fun k hk => by
    have := mem_range.mp hk
    rw [threshold, threshold, min_eq_left (by omega), min_eq_left (by omega), Nat.add_sub_cancel]
    push_cast
    ring
  rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, sum_moment _ (continuous_availability q),
    sum_moment _ (continuous_availability q), sub_self]

/-- Case 1 of the first differences `D_{k+1} - D_k`. -/
theorem stepGain_le_succ (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (h0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ p' t) (h1 : ∀ t, 0 ≤ t → t ≤ 1 → t * p' t ≤ p t) (n s k : ℕ)
    (hsn : s ≤ n) (hr : n - s + 1 ≤ s) (hk : k < n - s)
    (hgain : 0 ≤ moment p (n - s) 0 - s * moment p (n - 1) 0) :
    stepGain p n s k ≤ stepGain p n s (k + 1) := by
  have hform : ∀ i, i ≤ n - s →
      ∑ j ∈ range (n - s + 1), (if j ≤ i ∧ i < j + s then moment p (n - s) j else 0) =
        ∑ j ∈ range (i + 1), moment p (n - s) j := by
    intro i hi
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hmono : ∀ i, i ≤ n - s → moment p (n - s) 0 ≤ moment p (n - s) i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (moment_le_succ p p' hp hp' h0 (by omega))
  rw [stepGain, stepGain, hform k (by omega), hform (k + 1) (by omega), sum_range_succ _ (k + 1)]
  have h2 := hmono (k + 1) (by omega)
  have h3 := moment_succ_sub_le p p' hp hp' h1 (show k < n - 1 by omega)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  linarith

/-- Cases 2 and 3 of the first differences `D_{k+1} - D_k`. -/
theorem stepGain_succ_le (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (hpos : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ p t) (h0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ p' t) (n s k : ℕ)
    (hk : n - s ≤ k) (hkn : k + 1 < n) : stepGain p n s (k + 1) ≤ stepGain p n s k := by
  rw [stepGain, stepGain]
  have h1 : ∑ j ∈ range (n - s + 1), (if j ≤ k + 1 ∧ k + 1 < j + s then moment p (n - s) j else 0) ≤
      ∑ j ∈ range (n - s + 1), (if j ≤ k ∧ k < j + s then moment p (n - s) j else 0) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have hm := moment_nonneg p hpos (n - s) j
    split_ifs with h2 h3
    · exact le_rfl
    · omega
    · exact hm
    · exact le_rfl
  have h2 := moment_le_succ p p' hp hp' h0 (show k < n - 1 by omega)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  linarith

/-! ## The implication from (b) to (a) -/

theorem gain_nonneg_of_threshold_one.{u} {T : Type u} [Fintype T] [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hq1 : MarginalSumBound 1 q) (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (hgain : 0 ≤ gain n s q (threshold 1)) (f : ℕ → ℝ) (hf : IsConcaveTech n f) : 0 ≤ gain n s q f := by
  by_cases hq0 : ∃ B, q B ≠ 0
  · have hsize := size_bound_of_gain_nonneg q hq hq1 hq0 n s hs hsn hgain
    have hr : n - s + 1 ≤ s := by
      rcases Nat.eq_zero_or_pos (n - s) with h | h
      · omega
      · exact (Nat.le_mul_of_pos_left _ h).trans hsize
    have hD := hasDerivAt_availability q
    have hD' := continuous_availabilityDeriv q
    have hg1 := gain_threshold_one n s (by omega) hsn q
    have hg1' := gain_threshold_eq_sum n s 1 (by omega) hsn (by omega) q
    rw [sum_range_one] at hg1'
    rw [gain_eq_sum_step n s (by omega) hsn]
    refine sum_mul_nonneg_of_antitone _ _ n (fun k hk => sub_nonneg.mpr (hf.2.1 k hk))
      (fun k hk => hf.2.2 k hk) ?_
    refine sum_range_nonneg_of_unimodal _ n (n - s) (hg1' ▸ hgain) ?_ ?_ ?_
    · intro k hk
      exact stepGain_le_succ _ _ hD hD' (fun t => availabilityDeriv_nonneg q hq)
        (fun t => mul_availabilityDeriv_le q hq1) n s k hsn hr hk (hg1 ▸ hgain)
    · intro k hk hkn
      exact stepGain_succ_le _ _ hD hD' (fun t => availability_nonneg q hq)
        (fun t => availabilityDeriv_nonneg q hq) n s k hk hkn
    · rw [← gain_threshold_eq_sum n s n (by omega) hsn le_rfl, gain_threshold_self n s (by omega) hsn]
  · push Not at hq0
    have hp : availability q = fun _ => 0 := by
      funext t
      simp [availability, hq0]
    rw [gain_eq n s (by omega), hp]
    simp [moment]

/-! ## Submodular functions -/

/-- The telescoping sum in the last step of part (i), for a part `C` of `B`. -/
theorem sum_marginal_le_of_subset.{u} {T : Type u} [DecidableEq T] (q : Finset T → ℝ)
    (hsub : IsSubmodular q) (B C : Finset T) (hC : C ⊆ B) :
    ∑ i ∈ C, (q B - q (B.erase i)) ≤ q C - q ∅ := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert i C hi ih =>
    have hiB : i ∈ B := hC (mem_insert_self i C)
    have hCB : C ⊆ B := (subset_insert i C).trans hC
    have h := hsub (insert i C) (B.erase i)
    have e1 : insert i C ∪ B.erase i = B := by
      ext x
      simp only [mem_union, mem_insert, mem_erase]
      constructor
      · rintro ((rfl | h) | h)
        · exact hiB
        · exact hCB h
        · exact h.2
      · intro hx
        by_cases hxi : x = i
        · exact Or.inl (Or.inl hxi)
        · exact Or.inr ⟨hxi, hx⟩
    have e2 : insert i C ∩ B.erase i = C := by
      ext x
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · exact absurd rfl h2.1
        · exact h
      · intro hx
        exact ⟨Or.inr hx, fun e => hi (e ▸ hx), hCB hx⟩
    rw [e1, e2] at h
    rw [sum_insert hi]
    linarith [ih hCB]

theorem marginalSumBound_of_submodular.{u} {T : Type u} [DecidableEq T] (q : Finset T → ℝ)
    (hq : IsNonnegMonotone q) (hsub : IsSubmodular q) : MarginalSumBound 1 q := fun B => by
  have h := sum_marginal_le_of_subset q hsub B B Subset.rfl
  have h0 := hq.1 ∅
  linarith

end ShapleyUnionGainReductionSharpConstant
