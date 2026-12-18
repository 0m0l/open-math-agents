import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R1.H2.R1.H1: hypothesis H1 of the reduction
-- First moment argument over all 4-colourings of the finite set of witnesses.

namespace OMAStepColour

open Finset

lemma key {U : Type} [Fintype U] [DecidableEq U] (T : Finset U) (t : U → Fin 4)
    (hT : T.card ≤ 16) :
    Fintype.card (U → Fin 4) ≤
      4^16 * (univ.filter (fun c : U → Fin 4 => ∀ a ∈ T, c a = t a)).card := by
  have heq : (univ.filter (fun c : U → Fin 4 => ∀ a ∈ T, c a = t a)) =
      Fintype.piFinset (fun a => if a ∈ T then ({t a} : Finset (Fin 4)) else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ T
      · simp [ha, h a ha]
      · simp [ha]
    · intro h a ha
      have := h a
      simpa [ha] using this
  have hcard : (Fintype.piFinset
      (fun a => if a ∈ T then ({t a} : Finset (Fin 4)) else univ)).card =
      ∏ a : U, (if a ∈ T then 1 else 4) := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro a _
    split_ifs <;> simp
  have hprod : (∏ a : U, (if a ∈ T then 1 else 4)) * ∏ a : U, (if a ∈ T then 4 else 1) =
      ∏ _a : U, 4 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    split_ifs <;> rfl
  have hT' : (∏ a : U, (if a ∈ T then 4 else 1)) = 4 ^ T.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hall : Fintype.card (U → Fin 4) = ∏ _a : U, 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [heq, hcard, hall, ← hprod, hT', mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hT)

end OMAStepColour

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R1.H1 := by
  intro ι α β F E W h
  classical
  let U : Finset β := F.biUnion (fun e => (E e).biUnion W)
  let ext : (U → Fin 4) → β → Fin 4 := fun c a => if h : a ∈ U then c ⟨a, h⟩ else 0
  let good : (U → Fin 4) → ι → Prop :=
    fun c e => ∀ i : Fin 4, ∃ p ∈ E e, ∀ a ∈ W p, ext c a = i
  have hcount : ∀ e ∈ F, Fintype.card (U → Fin 4) ≤
      4^16 * (univ.filter (fun c : U → Fin 4 => good c e)).card := by
    intro e he
    obtain ⟨h4, hdisj, hW⟩ := h e he
    let f : E e ≃ Fin 4 := (E e).equivFinOfCardEq h4
    have hTe : ((E e).biUnion W).card ≤ 16 := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hW).trans ?_)
      simp [h4]
    let t : U → Fin 4 := fun a =>
      if hx : ∃ p ∈ E e, a.1 ∈ W p then f ⟨hx.choose, hx.choose_spec.1⟩ else 0
    have hk := OMAStepColour.key (((E e).biUnion W).subtype (fun a => a ∈ U)) t
      (by rw [Finset.card_subtype]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hTe)
    refine hk.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    intro i
    refine ⟨(f.symm i).1, (f.symm i).2, ?_⟩
    intro a ha
    have haU : a ∈ U := mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨_, (f.symm i).2, ha⟩⟩
    have hx : ∃ p ∈ E e, a ∈ W p := ⟨_, (f.symm i).2, ha⟩
    have hca : c ⟨a, haU⟩ = t ⟨a, haU⟩ :=
      hc ⟨a, haU⟩ (Finset.mem_subtype.mpr (mem_biUnion.mpr ⟨_, (f.symm i).2, ha⟩))
    have hq : hx.choose = (f.symm i).1 := by
      by_contra hne
      have hd := hdisj (Finset.mem_coe.mpr hx.choose_spec.1)
        (Finset.mem_coe.mpr (f.symm i).2) hne
      exact Finset.disjoint_left.mp hd hx.choose_spec.2 ha
    have hsub : (⟨hx.choose, hx.choose_spec.1⟩ : E e) = f.symm i := Subtype.ext hq
    show (if h : a ∈ U then c ⟨a, h⟩ else 0) = i
    rw [dif_pos haU, hca]
    show (if hx : ∃ p ∈ E e, a ∈ W p then f ⟨hx.choose, hx.choose_spec.1⟩ else 0) = i
    rw [dif_pos hx, hsub, Equiv.apply_symm_apply]
  by_contra hcon
  have hlt : ∀ c : U → Fin 4, 4^16 * (F.filter (good c)).card < F.card := by
    intro c
    by_contra hh
    exact hcon ⟨ext c, F.filter (good c), Finset.filter_subset _ _, not_lt.mp hh,
      fun e he => (mem_filter.mp he).2⟩
  have h1 : ∑ c : U → Fin 4, 4^16 * (F.filter (good c)).card < ∑ _c : U → Fin 4, F.card :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun c _ => hlt c)
  have h2 : ∑ c : U → Fin 4, (F.filter (good c)).card =
      ∑ e ∈ F, (univ.filter (fun c : U → Fin 4 => good c e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ _e ∈ F, Fintype.card (U → Fin 4) ≤
      ∑ e ∈ F, 4^16 * (univ.filter (fun c : U → Fin 4 => good c e)).card :=
    Finset.sum_le_sum hcount
  rw [← Finset.mul_sum, h2] at h1
  rw [← Finset.mul_sum] at h3
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [Finset.sum_const, smul_eq_mul] at h3
  rw [mul_comm] at h3
  exact absurd h1 (not_lt.mpr h3)
