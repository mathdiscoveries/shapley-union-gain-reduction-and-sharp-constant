/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShapleyUnionGainReductionSharpConstant.Defs
public import Mathlib.Combinatorics.KatonaCircle
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# The Shapley value as a sum over coalitions

Among the orders of arrival of a finite set `N` of players, exactly `|S|! (|N| - 1 - |S|)!` have `S` as
the set of players who arrive before a given player `i ∉ S` (`card_orders_before`). So the average over all
orders that defines `shapley` is the usual weighted sum over the coalitions without `i`
(`shapley_eq_sum_subsets`), the formula from which the written proof starts.
-/

open Finset

namespace ShapleyUnionGainReductionSharpConstant

theorem mem_before.{u} {N : Type u} [Fintype N] (σ : N ≃ Fin (Fintype.card N)) (i j : N) :
    j ∈ before σ i ↔ σ j < σ i := by
  simp [before]

theorem card_before.{u} {N : Type u} [Fintype N] (σ : N ≃ Fin (Fintype.card N)) (i : N) :
    (before σ i).card = (σ i : ℕ) := by
  rw [← Fin.card_Iio (σ i)]
  exact card_equiv σ fun j => by simp [mem_before]

/-- Exchanging two players outside `S` in the order of arrival. Used in `card_orders_before`. -/
theorem card_orders_before_eq.{u} {N : Type u} [Fintype N] [DecidableEq N] (S : Finset N) {i j : N}
    (hi : i ∉ S) (hj : j ∉ S) :
    (univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ i = S).card =
      (univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ j = S).card := by
  have key : ∀ (a b : N), a ∉ S → b ∉ S → ∀ σ : N ≃ Fin (Fintype.card N), before σ a = S →
      before ((Equiv.swap a b).trans σ) b = S := by
    intro a b ha hb σ h
    ext x
    rw [mem_before, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right, ← mem_before σ, h]
    by_cases hxa : x = a
    · subst hxa
      simp [ha, hb]
    by_cases hxb : x = b
    · subst hxb
      simp [ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  refine card_bij' (fun σ _ => (Equiv.swap i j).trans σ) (fun σ _ => (Equiv.swap j i).trans σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact key i j hi hj σ hσ
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact key j i hj hi σ hσ
  · intro σ _
    ext x
    simp [Equiv.swap_comm j i]
  · intro σ _
    ext x
    simp [Equiv.swap_comm j i]

/-- The number of orders behind the weights of the Shapley formula. -/
theorem card_orders_before.{u} {N : Type u} [Fintype N] [DecidableEq N] (S : Finset N) {i : N}
    (hi : i ∉ S) :
    (univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ i = S).card =
      S.card.factorial * (Fintype.card N - 1 - S.card).factorial := by
  have hlt : S.card < Fintype.card N := by
    rw [← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr fun h => hi (h ▸ mem_univ i))
  have hunion : Numbering.prefixed S =
      (univ \ S).biUnion fun j => univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ j = S := by
    ext σ
    simp only [Numbering.mem_prefixed, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · intro h
      refine ⟨σ.symm ⟨S.card, hlt⟩, ?_, ?_⟩
      · rw [h]
        simp
      · ext x
        rw [mem_before, h x, Equiv.apply_symm_apply, Fin.lt_def]
    · rintro ⟨j, _, h⟩ x
      have hc := card_before σ j
      rw [h] at hc
      rw [← h, mem_before, h, hc, Fin.lt_def]
  have hdisj : ∀ a ∈ univ \ S, ∀ b ∈ univ \ S, a ≠ b →
      Disjoint (univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ a = S)
        (univ.filter fun σ : N ≃ Fin (Fintype.card N) => before σ b = S) := by
    intro a _ b _ hab
    rw [disjoint_filter]
    intro σ _ h1 h2
    have e1 := card_before σ a
    have e2 := card_before σ b
    rw [h1] at e1
    rw [h2] at e2
    exact hab (σ.injective (Fin.ext (e1.symm.trans e2)))
  have hcard := Numbering.card_prefixed S
  rw [hunion, card_biUnion hdisj, sum_congr rfl fun j hj =>
    card_orders_before_eq S (mem_sdiff.mp hj).2 hi, sum_const, card_sdiff_of_subset (subset_univ S),
    card_univ, smul_eq_mul] at hcard
  have e : Fintype.card N - S.card = (Fintype.card N - 1 - S.card) + 1 := by omega
  rw [e, Nat.factorial_succ] at hcard
  have hpos : 0 < Fintype.card N - 1 - S.card + 1 := by omega
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hcard]
  ring

/-- The formula from which the proof of Lemma 1 starts. -/
theorem shapley_eq_sum_subsets.{u} {N : Type u} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (i : N) :
    shapley v i = ∑ S ∈ (univ.erase i).powerset,
      ((S.card.factorial * (Fintype.card N - 1 - S.card).factorial : ℕ) : ℝ) /
        ((Fintype.card N).factorial : ℝ) * (v (insert i S) - v S) := by
  have hmaps : ∀ σ ∈ (univ : Finset (N ≃ Fin (Fintype.card N))),
      before σ i ∈ (univ.erase i).powerset := by
    intro σ _
    rw [mem_powerset]
    intro j hj
    rw [mem_erase]
    refine ⟨?_, mem_univ j⟩
    rintro rfl
    exact lt_irrefl _ ((mem_before σ j j).mp hj)
  rw [shapley, Fintype.card_equiv (Fintype.equivFin N), ← sum_fiberwise_of_maps_to hmaps, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => by simpa using mem_powerset.mp hS h
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, card_orders_before S hi,
    nsmul_eq_mul]
  ring

end ShapleyUnionGainReductionSharpConstant
