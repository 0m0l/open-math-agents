import OMAStatements.S_mo_339758
import Mathlib
-- Credit: @pankajarm

open scoped Classical

namespace OMA.S_mo_339758.Pf
open OMA.S_mo_339758 Set

lemma icc_form (H : Set ℝ) (hne : H.Nonempty) (hc : IsClosed H) (ho : H.OrdConnected)
    (hs : H ⊆ Icc 0 1) :
    H = Icc (sInf H) (sSup H) ∧ sInf H ∈ Icc (0:ℝ) 1 ∧ sSup H ∈ Icc (0:ℝ) 1 := by
  have hbb : BddBelow H := ⟨0, fun x hx => (hs hx).1⟩
  have hba : BddAbove H := ⟨1, fun x hx => (hs hx).2⟩
  have h1 : sInf H ∈ H := hc.csInf_mem hne hbb
  have h2 : sSup H ∈ H := hc.csSup_mem hne hba
  refine ⟨?_, hs h1, hs h2⟩
  apply Subset.antisymm
  · intro x hx; exact ⟨csInf_le hbb hx, le_csSup hba hx⟩
  · exact ho.out h1 h2

lemma core (m : ℕ) (H : Fin m → Set ℝ) (hc : ∀ j, IsClosed (H j))
    (ho : ∀ j, (H j).OrdConnected) (hs : ∀ j, H j ⊆ Icc 0 1) :
    ∃ S : Finset ℝ, S.card ≤ 4 * m + 3 ∧ (∀ s ∈ S, s ∈ Icc (0:ℝ) 1) ∧
      ∀ t, (∃ j, t ∈ H j) → ∃ s ∈ S, ∀ j, (t ∈ H j ↔ s ∈ H j) := by
  classical
  let E : Finset ℝ := Finset.univ.biUnion
    (fun j => if (H j).Nonempty then ({sInf (H j), sSup (H j)} : Finset ℝ) else ∅)
  let g : ℝ → ℝ := fun e =>
    if h : (E.filter (fun x => e < x)).Nonempty then (e + (E.filter (fun x => e < x)).min' h) / 2
    else e
  let S := E ∪ E.image g
  have hEcard : E.card ≤ 2 * m := by
    calc E.card ≤ ∑ j : Fin m,
          (if (H j).Nonempty then ({sInf (H j), sSup (H j)} : Finset ℝ) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, 2 := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 2 * m := by simp [mul_comm]
  have hEform : ∀ j, (H j).Nonempty → H j = Icc (sInf (H j)) (sSup (H j)) ∧
      sInf (H j) ∈ E ∧ sSup (H j) ∈ E := by
    intro j hj
    refine ⟨(icc_form _ hj (hc j) (ho j) (hs j)).1, ?_, ?_⟩ <;>
    · simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [hj]⟩
  have hE01 : ∀ e ∈ E, e ∈ Icc (0:ℝ) 1 := by
    intro e he
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he
    split_ifs at hj with hn
    · have := icc_form _ hn (hc j) (ho j) (hs j)
      simp at hj
      rcases hj with rfl | rfl
      · exact this.2.1
      · exact this.2.2
    · simp at hj
  refine ⟨S, ?_, ?_, ?_⟩
  · calc S.card ≤ E.card + (E.image g).card := Finset.card_union_le _ _
      _ ≤ E.card + E.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 4 * m + 3 := by omega
  · intro s hs'
    rcases Finset.mem_union.mp hs' with h | h
    · exact hE01 s h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      simp only [g]
      split_ifs with hh
      · have h1 := hE01 e he
        have h2 := hE01 _ (Finset.mem_filter.mp ((E.filter (fun x => e < x)).min'_mem hh)).1
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · exact hE01 e he
  · rintro t ⟨j0, hj0⟩
    by_cases htE : t ∈ E
    · exact ⟨t, Finset.mem_union_left _ htE, fun _ => Iff.rfl⟩
    have hn0 : (H j0).Nonempty := ⟨t, hj0⟩
    obtain ⟨hf0, hα0, hβ0⟩ := hEform j0 hn0
    rw [hf0] at hj0
    have hαt : sInf (H j0) < t := lt_of_le_of_ne hj0.1 (fun h => htE (h ▸ hα0))
    have htβ : t < sSup (H j0) := lt_of_le_of_ne hj0.2 (fun h => htE (h ▸ hβ0))
    have hL : (E.filter (fun x => x < t)).Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hα0, hαt⟩⟩
    set e1 := (E.filter (fun x => x < t)).max' hL with he1
    have he1m := Finset.mem_filter.mp ((E.filter (fun x => x < t)).max'_mem hL)
    have hU : (E.filter (fun x => e1 < x)).Nonempty :=
      ⟨_, Finset.mem_filter.mpr ⟨hβ0, by linarith [he1m.2]⟩⟩
    set e2 := (E.filter (fun x => e1 < x)).min' hU with he2
    have he2m := Finset.mem_filter.mp ((E.filter (fun x => e1 < x)).min'_mem hU)
    have hLmax : ∀ x ∈ E, x < t → x ≤ e1 := fun x hx hxt =>
      (E.filter (fun x => x < t)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxt⟩)
    have hUmin : ∀ x ∈ E, e1 < x → e2 ≤ x := fun x hx hxt =>
      (E.filter (fun x => e1 < x)).min'_le x (Finset.mem_filter.mpr ⟨hx, hxt⟩)
    have hte2 : t < e2 := by
      rcases lt_trichotomy e2 t with h | h | h
      · have := hLmax e2 he2m.1 h; linarith [he2m.2]
      · exact absurd (h ▸ he2m.1) htE
      · exact h
    have hgs : g e1 = (e1 + e2) / 2 := by simp only [g, dif_pos hU, he2]
    refine ⟨(e1 + e2) / 2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e1, he1m.1, hgs⟩), ?_⟩
    have hlo : ∀ x ∈ E, (x ≤ t ↔ x ≤ (e1 + e2) / 2) := by
      intro x hx
      constructor
      · intro h
        have : x < t := lt_of_le_of_ne h (fun h' => htE (h' ▸ hx))
        have := hLmax x hx this
        linarith [he2m.2]
      · intro h
        by_contra hc'
        push Not at hc'
        have := hUmin x hx (by linarith [he1m.2])
        linarith [he2m.2]
    have hhi : ∀ x ∈ E, (t ≤ x ↔ (e1 + e2) / 2 ≤ x) := by
      intro x hx
      constructor
      · intro h
        have := hUmin x hx (by linarith [he1m.2])
        linarith [he2m.2]
      · intro h
        by_contra hc'
        push Not at hc'
        have := hLmax x hx hc'
        linarith [he2m.2]
    intro j
    by_cases hn : (H j).Nonempty
    · obtain ⟨hf, hα, hβ⟩ := hEform j hn
      rw [hf]
      simp only [mem_Icc]
      rw [hlo _ hα, hhi _ hβ]
    · rw [not_nonempty_iff_eq_empty] at hn
      simp [hn]

lemma geom (a b c : Plane) (r : ℝ) :
    IsClosed {t | hit a b c r t} ∧ {t | hit a b c r t}.OrdConnected ∧
      {t | hit a b c r t} ⊆ Icc 0 1 := by
  have he : {t | hit a b c r t} =
      Icc 0 1 ∩ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Plane) ⁻¹' Metric.closedBall c r := by
    ext t; simp [hit]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact isClosed_Icc.inter (Metric.isClosed_closedBall.preimage
      (AffineMap.lineMap_continuous))
  · rw [he]
    apply Set.OrdConnected.inter ordConnected_Icc
    exact ((convex_closedBall c r).affine_preimage (AffineMap.lineMap a b)).ordConnected
  · intro t ht; exact ht.1

lemma main' : ∀ (k m : ℕ) (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ),
    ∃ sample : Fin k → Finset ℝ,
      (∀ i, (sample i).card ≤ 4*m + 3 ∧ ∀ t ∈ sample i, t ∈ Icc (0:ℝ) 1) ∧
      (∀ chosen, preserves a b center r chosen ↔ passes a b center r sample chosen) ∧
      ∃ chosen, passes a b center r sample chosen ∧
        ∀ other, preserves a b center r other → chosen.card ≤ other.card := by
  classical
  intro k m a b center r
  have hcore := fun i : Fin k => core m (fun j => {t | hit (a i) (b i) (center j) (r j) t})
    (fun j => (geom _ _ _ _).1) (fun j => (geom _ _ _ _).2.1) (fun j => (geom _ _ _ _).2.2)
  choose S hS1 hS2 hS3 using hcore
  have hiff : ∀ chosen, preserves a b center r chosen ↔ passes a b center r S chosen := by
    intro chosen
    constructor
    · intro h i t _ ht
      exact h i t ht
    · intro h i t ⟨j0, hj0⟩
      obtain ⟨s, hs, hst⟩ := hS3 i t ⟨j0, hj0⟩
      obtain ⟨j, hj, hjs⟩ := h i s hs ⟨j0, (hst j0).mp hj0⟩
      exact ⟨j, hj, (hst j).mpr hjs⟩
  refine ⟨S, fun i => ⟨hS1 i, hS2 i⟩, hiff, ?_⟩
  have hne : (Finset.univ.filter (fun c : Finset (Fin m) => preserves a b center r c)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i t ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj⟩⟩⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  refine ⟨c, (hiff c).mp (Finset.mem_filter.mp hc).2, fun o ho => hmin o ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩

end OMA.S_mo_339758.Pf

theorem OMA.solution : type_of% @OMA.S_mo_339758.main := OMA.S_mo_339758.Pf.main'
