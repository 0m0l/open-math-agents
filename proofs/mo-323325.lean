import OMAStatements.S_mo_323325
import Mathlib

open OMA.S_mo_323325

theorem OMA_aux_fin {I : Type} (g : I → I) : ∀ (n : ℕ) (S : Finset I), S.card = n →
    ∃ c : I → Fin 3, ∀ i ∈ S, g i ∈ S → g i ≠ i → c (g i) ≠ c i := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨fun _ => 0, fun i hi => ?_⟩
    rw [Finset.card_eq_zero.mp hS] at hi
    exact absurd hi (by simp)
  | succ n ih =>
    intro S hS
    have hex : ∃ v ∈ S,
        ((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).card ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h2 : S.card • 2 ≤
          ∑ v ∈ S, ((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).card :=
        Finset.card_nsmul_le_sum S _ 2 (fun v hv => Nat.succ_le_of_lt (hcon v hv))
      have h1 : ∑ v ∈ S, ((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).card
          = ((S.filter (fun u => g u ≠ u)).filter (fun u => g u ∈ S)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ S g
      have h3 : ((S.filter (fun u => g u ≠ u)).filter (fun u => g u ∈ S)).card ≤ S.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (Finset.card_le_card (Finset.filter_subset _ _))
      rw [smul_eq_mul] at h2
      omega
    obtain ⟨v, hv, hcard⟩ := hex
    obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
    have hx : ∃ x : Fin 3, x ≠ c (g v) ∧
        ∀ u ∈ (S.filter (fun u => g u ≠ u)).filter (fun u => g u = v), x ≠ c u := by
      have hB : (insert (c (g v))
          (((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).image c)).card
          < (Finset.univ : Finset (Fin 3)).card := by
        have h1 := Finset.card_insert_le (c (g v))
          (((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).image c)
        have h2 : (((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).image c).card
            ≤ ((S.filter (fun u => g u ≠ u)).filter (fun u => g u = v)).card :=
          Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
      refine ⟨x, fun h => hx ?_, fun u hu h => hx ?_⟩
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hu)
    obtain ⟨x, hx1, hx2⟩ := hx
    refine ⟨Function.update c v x, fun i hi hgi hne => ?_⟩
    simp only [Function.update_apply]
    by_cases hiv : i = v
    · have hgv : ¬ g i = v := fun h => hne (h.trans hiv.symm)
      rw [if_neg hgv, if_pos hiv, hiv]
      exact fun h => hx1 h.symm
    · rw [if_neg hiv]
      by_cases hgv : g i = v
      · rw [if_pos hgv]
        exact hx2 i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hne⟩, hgv⟩)
      · rw [if_neg hgv]
        exact hc i (Finset.mem_erase.mpr ⟨hiv, hi⟩) (Finset.mem_erase.mpr ⟨hgv, hgi⟩) hne

theorem OMA_aux_kat {I : Type} (g : I → I) :
    ∃ c : I → Fin 3, ∀ i : I, g i ≠ i → c (g i) ≠ c i := by
  have key : ∀ S : Finset I, ∃ c : I → Fin 3,
      ∀ i ∈ S, g i ∈ S → g i ≠ i → c (g i) ≠ c i :=
    fun S => OMA_aux_fin g S.card S rfl
  choose c hc using key
  have h : Nonempty (SimpleGraph.Hom (SimpleGraph.fromRel (fun i j : I => g i = j))
      (⊤ : SimpleGraph (Fin 3))) := by
    refine SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
      (fun G' hfin => ⟨fun a => c hfin.toFinset a.1, ?_⟩)
    intro a b hab
    have hadj := G'.coe_adj_sub a b hab
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, h1 | h1⟩
    · have h2 := hc hfin.toFinset a.1 (hfin.mem_toFinset.mpr a.2)
        (by rw [h1]; exact hfin.mem_toFinset.mpr b.2) (by rw [h1]; exact hne.symm)
      rw [h1] at h2
      exact (SimpleGraph.top_adj _ _).mpr h2.symm
    · have h2 := hc hfin.toFinset b.1 (hfin.mem_toFinset.mpr b.2)
        (by rw [h1]; exact hfin.mem_toFinset.mpr a.2) (by rw [h1]; exact hne)
      rw [h1] at h2
      exact (SimpleGraph.top_adj _ _).mpr h2
  obtain ⟨f⟩ := h
  refine ⟨fun i => f i, fun i hi => ?_⟩
  have hadj : (SimpleGraph.fromRel (fun i j : I => g i = j)).Adj i (g i) := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => hi h.symm, Or.inl rfl⟩
  exact ((SimpleGraph.top_adj _ _).mp (f.map_adj hadj)).symm

theorem OMA_aux_rk {I : Type} (U : UltrafilterData I) (g : I → I)
    (h : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) : U.U (fun i => g i = i) := by
  obtain ⟨c, hc⟩ := OMA_aux_kat g
  have h5 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hcol : ∃ j : Fin 3, U.U (fun i => c i = j) := by
    by_contra hcon
    have h0 := (U.ultra (fun i => c i = 0)).resolve_left (fun h => hcon ⟨0, h⟩)
    have h1 := (U.ultra (fun i => c i = 1)).resolve_left (fun h => hcon ⟨1, h⟩)
    have h2 := (U.ultra (fun i => c i = 2)).resolve_left (fun h => hcon ⟨2, h⟩)
    apply U.empty
    refine U.upward (fun i hi => ?_) (U.inter (U.inter h0 h1) h2)
    rcases h5 (c i) with h | h | h
    · exact hi.1.1 h
    · exact hi.1.2 h
    · exact hi.2 h
  obtain ⟨j, hj⟩ := hcol
  refine U.upward (fun i hi => ?_) (U.inter hj (h _ hj))
  by_contra hne
  exact hc i hne (hi.2.trans hi.1.symm)

theorem OMA_aux_three {I V : Type} (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hP : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hf : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  have hgen : kI (ultGen U) = ultGen U := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep (kI (ultGen U))
    have hpush : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i)) := by
      intro P hPU
      have hp0 : ultPred U P (ultGen U) := Exists.intro id (And.intro rfl hPU)
      obtain ⟨g', hg', hU⟩ := hP P (ultGen U) hp0
      have h3 := Quotient.exact (hg'.trans hg.symm)
      have h4 : U.U (fun i => g' i = g i) := h3
      refine U.upward (fun i hi => ?_) (U.inter h4 hU)
      rw [← hi.1]
      exact hi.2
    have h6 : U.U (fun i => g i = id i) := OMA_aux_rk U g hpush
    rw [← hg]
    exact Quotient.sound h6
  refine ⟨hgen, fun y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  have h1 : ultFunc U f (ultGen U) = Quotient.mk (ultSetoid I V U) f := rfl
  rw [← h1, hf f (ultGen U), hgen]

theorem OMA.solution : type_of% @OMA.S_mo_323325.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I g
    exact OMA_aux_kat g
  · intro I U g h
    exact OMA_aux_rk U g h
  · intro I V U k kI hP hf
    exact OMA_aux_three U k kI hP hf
  · intro I U e hP hf
    exact (OMA_aux_three U e e hP hf).2
