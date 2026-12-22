import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1
import Mathlib

/-!
Proof of the `k = 2` case of the Sands-Sauer-Woodrow conjecture on monochromatic reachability
in finite arc-colored digraphs (`f(2) = 1`).

Given a finite digraph `G` with 2-colored arcs, let `R c` be the reflexive-transitive closure
of color-`c` arcs. Breaking cycles in each `R c` via an arbitrary linear order on the finite
vertex set yields two strict partial orders `P 0` and `P 1`. Applying Knaster-Tarski to the
monotone map `X ↦ F0 (F1 X)` on `Set V` (where `Fc A = {v | ∀ a ∈ A, ¬ P c v a}`) produces
sets `X = F0 Y` and `Y = F1 X` whose intersection `S = X ∩ Y` is both stable in `G` and
monochromatically absorbing for all vertices of `G`.
-/

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

private lemma exists_max_of_spo {V : Type} [Fintype V] (Q : V → V → Prop)
    (hirr : ∀ x, ¬ Q x x) (htrans : ∀ x y z, Q x y → Q y z → Q x z)
    (A : Finset V) (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ z ∈ A, ¬ Q m z := by
  classical
  let above : V → Finset V := fun x => Finset.univ.filter (fun z => Q x z)
  obtain ⟨m, hmA, hm_min⟩ := Finset.exists_min_image A (fun x => (above x).card) hA
  refine ⟨m, hmA, fun z hzA hmz => ?_⟩
  have hsub : above z ⊆ above m := by
    intro w hw
    simp only [above, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact htrans m z w hmz hw
  have hlt : above z ⊂ above m := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨z, ?_, ?_⟩
    · simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmz
    · simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hirr z
  have hcard_lt : (above z).card < (above m).card := Finset.card_lt_card hlt
  have hcard_le : (above m).card ≤ (above z).card := hm_min z hzA
  omega

theorem OMA.solution : OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H1 := by
  classical
  refine ⟨1, fun V _ G col => ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lt : V → V → Prop := fun u v => (e u).val < (e v).val
  let R : Fin 2 → V → V → Prop := fun c =>
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ col x y = c)
  let P : Fin 2 → V → V → Prop := fun c u v =>
    R c u v ∧ (¬ R c v u ∨ lt u v)
  have hP_irr : ∀ c x, ¬ P c x x := by
    intro c x hx
    rcases hx.2 with hnr | hlt
    · exact hnr Relation.ReflTransGen.refl
    · exact Nat.lt_irrefl (e x).val hlt
  have hP_trans : ∀ c x y z, P c x y → P c y z → P c x z := by
    intro c x y z hxy hyz
    refine ⟨hxy.1.trans hyz.1, ?_⟩
    by_cases hzx : R c z x
    · right
      have hzy : R c z y := hzx.trans hxy.1
      have hyx : R c y x := hyz.1.trans hzx
      have hlt1 : lt x y := hxy.2.resolve_left (not_not.mpr hyx)
      have hlt2 : lt y z := hyz.2.resolve_left (not_not.mpr hzy)
      exact Nat.lt_trans hlt1 hlt2
    · left
      exact hzx
  let F : Fin 2 → Set V → Set V := fun c A => { v | ∀ a ∈ A, ¬ P c v a }
  have hF_anti : ∀ c, Antitone (F c) := by
    intro c A B hAB v hv b hb
    exact hv b (hAB hb)
  have hΦ_mono : Monotone (fun X => F 0 (F 1 X)) := fun A B hAB =>
    hF_anti 0 (hF_anti 1 hAB)
  let Φ : Set V →o Set V := ⟨fun X => F 0 (F 1 X), hΦ_mono⟩
  let X : Set V := OrderHom.lfp Φ
  let Y : Set V := F 1 X
  have hX_eq : F 0 Y = X := OrderHom.map_lfp Φ
  let S : Set V := X ∩ Y
  have hS_stable : IsStable G S := by
    intro u hu v hv huv hadj
    have hlt_trich : lt u v ∨ lt v u := by
      have hne : (e u).val ≠ (e v).val := fun h => huv (e.injective (Fin.ext h))
      exact Nat.lt_or_gt_of_ne hne
    have hstep : ∀ c : Fin 2, R c u v → (u ∈ F c (if c = 0 then Y else X)) →
        (v ∈ F c (if c = 0 then Y else X)) →
        (u ∈ (if c = 0 then Y else X)) → (v ∈ (if c = 0 then Y else X)) → False := by
      intro c hRuv huF hvF huA hvA
      have hnotPuv : ¬ P c u v := huF v hvA
      have hnotPvu : ¬ P c v u := hvF u huA
      have hRvu : R c v u := by
        by_contra hnr
        exact hnotPuv ⟨hRuv, Or.inl hnr⟩
      rcases hlt_trich with huv_lt | hvu_lt
      · exact hnotPuv ⟨hRuv, Or.inr huv_lt⟩
      · exact hnotPvu ⟨hRvu, Or.inr hvu_lt⟩
    have hc : col u v = 0 ∨ col u v = 1 := by
      have hlt2 : (col u v).val < 2 := (col u v).isLt
      by_cases h0 : (col u v).val = 0
      · left
        exact Fin.ext h0
      · right
        exact Fin.ext (by omega)
    rcases hc with h0 | h1
    · have hR : R 0 u v := Relation.ReflTransGen.single ⟨hadj, h0⟩
      have huF : u ∈ F 0 Y := by rw [hX_eq]; exact hu.1
      have hvF : v ∈ F 0 Y := by rw [hX_eq]; exact hv.1
      exact hstep 0 hR (by simpa using huF) (by simpa using hvF) (by simpa using hu.2) (by simpa using hv.2)
    · have hR : R 1 u v := Relation.ReflTransGen.single ⟨hadj, h1⟩
      exact hstep 1 hR (by simpa using hu.2) (by simpa using hv.2) (by simpa using hu.1) (by simpa using hv.1)
  refine ⟨fun _ => S, fun _ => hS_stable, fun v => ?_⟩
  by_cases hvS : v ∈ S
  · left
    exact Set.mem_iUnion.mpr ⟨0, hvS⟩
  · right
    have hnot_both : v ∉ X ∨ v ∉ Y := by
      by_cases hvX : v ∈ X
      · exact Or.inr fun hvY => hvS ⟨hvX, hvY⟩
      · exact Or.inl hvX
    rcases hnot_both with hvX | hvY
    · have hvF : v ∉ F 0 Y := by rwa [hX_eq]
      simp only [F, Set.mem_ofPred_eq, not_forall, not_not] at hvF
      obtain ⟨y₀, hy₀Y, hvy₀⟩ := hvF
      let A : Finset V := Finset.univ.filter (fun y => y ∈ Y ∧ P 0 v y)
      have hA_ne : A.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀Y, hvy₀⟩⟩
      obtain ⟨m, hmA, hm_max⟩ := exists_max_of_spo (P 0) (hP_irr 0) (hP_trans 0) A hA_ne
      have hm_spec : m ∈ Y ∧ P 0 v m := (Finset.mem_filter.mp hmA).2
      have hmX : m ∈ X := by
        rw [← hX_eq]
        intro z hzY hmz
        have hvz : P 0 v z := hP_trans 0 v m z hm_spec.2 hmz
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzY, hvz⟩
        exact hm_max z hzA hmz
      have hmS : m ∈ S := ⟨hmX, hm_spec.1⟩
      have hvm_ne : v ≠ m := fun h => hP_irr 0 v (h ▸ hm_spec.2)
      refine ⟨m, Set.mem_iUnion.mpr ⟨0, hmS⟩, 0, ?_⟩
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hm_spec.2.1).resolve_left (Ne.symm hvm_ne)
    · have hvF : v ∉ F 1 X := hvY
      simp only [F, Set.mem_ofPred_eq, not_forall, not_not] at hvF
      obtain ⟨x₀, hx₀X, hvx₀⟩ := hvF
      let A : Finset V := Finset.univ.filter (fun x => x ∈ X ∧ P 1 v x)
      have hA_ne : A.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀X, hvx₀⟩⟩
      obtain ⟨m, hmA, hm_max⟩ := exists_max_of_spo (P 1) (hP_irr 1) (hP_trans 1) A hA_ne
      have hm_spec : m ∈ X ∧ P 1 v m := (Finset.mem_filter.mp hmA).2
      have hmY : m ∈ Y := by
        intro z hzX hmz
        have hvz : P 1 v z := hP_trans 1 v m z hm_spec.2 hmz
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzX, hvz⟩
        exact hm_max z hzA hmz
      have hmS : m ∈ S := ⟨hm_spec.1, hmY⟩
      have hvm_ne : v ≠ m := fun h => hP_irr 1 v (h ▸ hm_spec.2)
      refine ⟨m, Set.mem_iUnion.mpr ⟨0, hmS⟩, 1, ?_⟩
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hm_spec.2.1).resolve_left (Ne.symm hvm_ne)

