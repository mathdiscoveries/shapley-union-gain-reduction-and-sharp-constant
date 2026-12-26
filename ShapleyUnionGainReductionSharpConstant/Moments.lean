/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Orders
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Values as integrals

The Beta integral `∫ t^a (1 - t)^b = a! b! / (a + b + 1)!` over `[0, 1]`, for natural numbers `a` and `b`,
turns the weights of the Shapley formula into integrals. With
`moment p m k = C(m, k) ∫ p(t) t^k (1 - t)^(m - k)`, the value of one worker and the value of the union are
sums of increments of `f` times moments of the availability polynomial (`workerValue_eq`,
`unionValue_eq`), for every `q`, every `f` and `n ≥ 1`. This is Lemma 1 of the written proof. The file also
has the gain at `f_1`, for `1 ≤ s ≤ n`. The gains at `f_n` and `f_2` are in `Reduction.lean` and
`Symmetric.lean`.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

/-- `C(m, k) ∫ p(t) t^k (1 - t)^(m - k)` over `[0, 1]`, for `k ≤ m`. For `p = p_q` these are the numbers
`b_k` (with `m = n - 1`) and `a_k` (with `m = n - s`) of the written proof. -/
noncomputable def moment (p : ℝ → ℝ) (m k : ℕ) : ℝ :=
  (m.choose k : ℝ) * ∫ t in (0 : ℝ)..1, p t * (t ^ k * (1 - t) ^ (m - k))

/-- The Beta integral used in Lemma 1. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, add_zero, Nat.factorial_succ]
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  | succ b ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1))
        (-((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) x := fun x _ => by
      have h := ((hasDerivAt_id x).const_sub 1).pow (b + 1)
      refine HasDerivAt.congr_deriv (f := fun t : ℝ => (1 - t) ^ (b + 1)) h ?_
      simp only [id, Nat.add_sub_cancel]
      ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
        (x ^ a) x := fun x _ => by
      have h := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
      convert h using 1
      have : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have e1 : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a := by simp only [mul_comm]
    have e2 : ∫ t in (0 : ℝ)..1, -((b + 1 : ℕ) : ℝ) * (1 - t) ^ b * (t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring
    rw [e1, h, e2, ih (a + 1)]
    have e3 : a + (b + 1) + 1 = a + 1 + b + 1 := by ring
    rw [e3]
    have h1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((a + 1 + b + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      zero_mul, zero_div, mul_zero]
    push_cast at h1 ⊢
    field_simp
    ring

theorem continuous_availability.{u} {T : Type u} [Fintype T] (q : Finset T → ℝ) :
    Continuous (availability q) := by
  unfold availability
  fun_prop

theorem shapley_eq_integral.{u} {N : Type u} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (i : N) :
    shapley v i = ∫ t in (0 : ℝ)..1, ∑ S ∈ (univ.erase i).powerset,
      t ^ S.card * (1 - t) ^ (Fintype.card N - 1 - S.card) * (v (insert i S) - v S) := by
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _, shapley_eq_sum_subsets]
  refine sum_congr rfl fun S hS => ?_
  have hc : S.card ≤ Fintype.card N - 1 := by
    have := card_le_card (mem_powerset.mp hS)
    rwa [card_erase_of_mem (mem_univ i), card_univ] at this
  have hN : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨i⟩
  have e : S.card + (Fintype.card N - 1 - S.card) + 1 = Fintype.card N := by omega
  rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow, e]

/-- The two cases of Lemma 1 at once: player `x` brings `w x` workers and every other player on the
workers' side brings one. -/
theorem shapley_worth.{u} {L : Type} {T : Type u} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    (w : L → ℕ) (q : Finset T → ℝ) (f : ℕ → ℝ) (x : L) (hw : ∀ y, y ≠ x → w y = 1) (m : ℕ)
    (hm : Fintype.card L = m + 1) :
    shapley (worth w q f) (Sum.inl x) =
      ∑ k ∈ range (m + 1), (f (k + w x) - f k) * moment (availability q) m k := by
  have hinner : ∀ t : ℝ, ∑ S ∈ (univ.erase (Sum.inl x : L ⊕ T)).powerset,
      t ^ S.card * (1 - t) ^ (Fintype.card (L ⊕ T) - 1 - S.card) *
        (worth w q f (insert (Sum.inl x) S) - worth w q f S) =
      ∑ k ∈ range (m + 1), (f (k + w x) - f k) *
        ((m.choose k : ℝ) * (availability q t * (t ^ k * (1 - t) ^ (m - k)))) := by
    intro t
    have hprod : ∑ S ∈ (univ.erase (Sum.inl x : L ⊕ T)).powerset,
        t ^ S.card * (1 - t) ^ (Fintype.card (L ⊕ T) - 1 - S.card) *
          (worth w q f (insert (Sum.inl x) S) - worth w q f S) =
        ∑ P ∈ (univ.erase x).powerset ×ˢ (univ : Finset (Finset T)),
          (t ^ P.1.card * (1 - t) ^ (m - P.1.card) * (f (P.1.card + w x) - f P.1.card)) *
            (q P.2 * t ^ P.2.card * (1 - t) ^ (Fintype.card T - P.2.card)) := by
      refine sum_nbij' (fun S => (S.toLeft, S.toRight)) (fun P => P.1.disjSum P.2) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_product, mem_powerset]
        refine ⟨fun y hy => mem_erase.mpr ⟨?_, mem_univ y⟩, mem_univ _⟩
        rintro rfl
        simpa using mem_powerset.mp hS (mem_toLeft.mp hy)
      · intro P hP
        rw [mem_product, mem_powerset] at hP
        rw [mem_powerset]
        intro y hy
        rw [mem_erase]
        refine ⟨?_, mem_univ y⟩
        rintro rfl
        simpa using hP.1 (inl_mem_disjSum.mp hy)
      · intro S _
        exact toLeft_disjSum_toRight
      · intro P _
        simp
      · intro S hS
        have hx : x ∉ S.toLeft := fun h => by simpa using mem_powerset.mp hS (mem_toLeft.mp h)
        have h1 : ∑ i ∈ S.toLeft, w i = S.toLeft.card := by
          rw [card_eq_sum_ones]
          exact sum_congr rfl fun y hy => hw y fun h => hx (h ▸ hy)
        have hc1 : S.toLeft.card ≤ m := by
          have h2 : S.toLeft ⊆ univ.erase x := fun y hy =>
            mem_erase.mpr ⟨fun h => hx (h ▸ hy), mem_univ y⟩
          have := card_le_card h2
          rw [card_erase_of_mem (mem_univ x), card_univ, hm] at this
          simpa using this
        have hc2 : S.toRight.card ≤ Fintype.card T := card_le_univ _
        have hc3 : S.card = S.toLeft.card + S.toRight.card := card_toLeft_add_card_toRight.symm
        have hc4 : Fintype.card (L ⊕ T) - 1 - S.card =
            (m - S.toLeft.card) + (Fintype.card T - S.toRight.card) := by
          rw [Fintype.card_sum, hm, hc3]
          omega
        have h3 : (insert (Sum.inl x) S).toLeft = insert x S.toLeft := by
          ext y
          simp
        have h4 : (insert (Sum.inl x) S).toRight = S.toRight := by
          ext y
          simp
        rw [hc4, hc3, worth, worth, h3, h4, sum_insert hx, h1, add_comm (w x)]
        ring
    rw [hprod, sum_product]
    simp only [← mul_sum]
    rw [← sum_mul]
    change (∑ i ∈ (univ.erase x).powerset, _) * availability q t = _
    rw [sum_powerset_apply_card
      (fun k => t ^ k * (1 - t) ^ (m - k) * (f (k + w x) - f k)), card_erase_of_mem (mem_univ x), card_univ,
      hm, Nat.add_sub_cancel, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [nsmul_eq_mul]
    ring
  rw [shapley_eq_integral]
  simp only [hinner]
  have hcont := continuous_availability q
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, moment]

/-- The workers are interchangeable: the choice of worker `0` in `workerValue` does not matter. -/
theorem shapley_worker_eq.{u} {T : Type u} [Fintype T] [DecidableEq T] (n : ℕ) (q : Finset T → ℝ)
    (f : ℕ → ℝ) (i : Fin (n + 1)) :
    shapley (worth (fun _ : Fin (n + 1) => 1) q f) (Sum.inl i) =
      ∑ k ∈ range (n + 1), (f (k + 1) - f k) * moment (availability q) n k :=
  shapley_worth _ q f i (fun _ _ => rfl) n (Fintype.card_fin _)

/-- Lemma 1, the value `W(f)`. -/
theorem workerValue_eq.{u} {T : Type u} [Fintype T] [DecidableEq T] (n : ℕ) (hn : 1 ≤ n) (q : Finset T → ℝ)
    (f : ℕ → ℝ) :
    workerValue n q f = ∑ k ∈ range n, (f (k + 1) - f k) * moment (availability q) (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [workerValue, dite_eq_left (Nat.succ_pos m), shapley_worker_eq]
  rfl

/-- Lemma 1, the value `U(f)`. -/
theorem unionValue_eq.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (q : Finset T → ℝ)
    (f : ℕ → ℝ) :
    unionValue n s q f =
      ∑ j ∈ range (n - s + 1), (f (j + s) - f j) * moment (availability q) (n - s) j := by
  rw [unionValue, shapley_worth _ q f none _ (n - s) (by simp)]
  · rfl
  · intro y hy
    cases y with
    | none => exact absurd rfl hy
    | some j => rfl

theorem gain_eq.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hn : 1 ≤ n) (q : Finset T → ℝ)
    (f : ℕ → ℝ) :
    gain n s q f =
      ∑ j ∈ range (n - s + 1), (f (j + s) - f j) * moment (availability q) (n - s) j -
        s * ∑ k ∈ range n, (f (k + 1) - f k) * moment (availability q) (n - 1) k := by
  rw [gain, unionValue_eq, workerValue_eq n hn]

theorem moment_zero (p : ℝ → ℝ) (m : ℕ) : moment p m 0 = ∫ t in (0 : ℝ)..1, p t * (1 - t) ^ m := by
  simp [moment]

/-- Lemma 1, the gain for `f_1`. -/
theorem gain_threshold_one.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n)
    (q : Finset T → ℝ) :
    gain n s q (threshold 1) =
      moment (availability q) (n - s) 0 - s * moment (availability q) (n - 1) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gain_eq _ s (by omega), sum_range_succ', sum_range_succ' _ m]
  have h1 : ∀ j : ℕ, threshold 1 (j + 1 + s) - threshold 1 (j + 1) = 0 := fun j => by
    rw [threshold, threshold, min_eq_right (by omega), min_eq_right (by omega), sub_self]
  have h2 : ∀ j : ℕ, threshold 1 (j + 1 + 1) - threshold 1 (j + 1) = 0 := fun j => by
    rw [threshold, threshold, min_eq_right (by omega), min_eq_right (by omega), sub_self]
  simp only [h1, h2, zero_mul, sum_const_zero, zero_add]
  have h3 : threshold 1 s - threshold 1 0 = 1 := by
    rw [threshold, threshold, min_eq_right hs]
    norm_num
  have h4 : threshold 1 1 - threshold 1 0 = 1 := by norm_num [threshold]
  rw [h3, h4, one_mul, one_mul]

/-- (b) and (c) are the same condition. -/
theorem gain_threshold_one_eq_integral.{u} {T : Type u} [Fintype T] [DecidableEq T] (n s : ℕ) (hs : 1 ≤ s)
    (hsn : s ≤ n) (q : Finset T → ℝ) :
    gain n s q (threshold 1) =
      ∫ t in (0 : ℝ)..1, availability q t * ((1 - t) ^ (n - s) - (s : ℝ) * (1 - t) ^ (n - 1)) := by
  have hcont := continuous_availability q
  rw [gain_threshold_one n s hs hsn, moment_zero, moment_zero, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1
  funext t
  ring

/-- Used for the gain at `f_n` in Lemma 1. -/
theorem sum_moment (p : ℝ → ℝ) (hp : Continuous p) (m : ℕ) :
    ∑ k ∈ range (m + 1), moment p m k = ∫ t in (0 : ℝ)..1, p t := by
  simp only [moment, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  congr 1
  funext t
  have h := add_pow t (1 - t) m
  rw [add_sub_cancel, one_pow] at h
  calc _ = p t * ∑ k ∈ range (m + 1), t ^ k * (1 - t) ^ (m - k) * (m.choose k : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = p t := by rw [← h, mul_one]

end ShapleyUnionGainReductionSharpConstant
