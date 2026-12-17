import OMAStatements.S_mo_279072

open OMA.S_mo_279072
open scoped TensorProduct

namespace OMA.P_mo_279072

def sh : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩

lemma hsh (j : Fin 2) : height sh j = 1 := by
  fin_cases j <;> first | rfl | decide

instance uq (j : Fin 2) : Unique (Fin (height sh j)) := by
  rw [hsh j]; infer_instance

abbrev FF := Module.Dual ℚ (ℚ × ℚ)
abbrev GG := ℚ × ℚ

noncomputable def f : Tableau sh FF :=
  fun a => if a.1 = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ

noncomputable def g : Tableau sh GG :=
  fun a => if a.1 = 0 then (1, 0) else (0, 1)

noncomputable abbrev f' : Tableau sh FF := exchange f 0 1 Finset.univ Finset.univ

lemma pos0 (j : Fin 2) (I : Finset (Fin (height sh j))) (i : Fin (height sh j)) :
    position I i = 0 := by
  unfold position
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  rw [Subsingleton.elim k i]
  exact lt_irrefl _

lemma f'_zero (x : Fin (height sh 0)) : f' ⟨0, x⟩ = LinearMap.snd ℚ ℚ ℚ := by
  simp [f', exchange, f, pos0, Subsingleton.elim x default]

lemma f'_one (x : Fin (height sh 1)) : f' ⟨1, x⟩ = LinearMap.fst ℚ ℚ ℚ := by
  simp [f', exchange, f, pos0, Subsingleton.elim x default]

lemma rel : columnTensor ℚ f - columnTensor ℚ f' ∈ relations ℚ sh FF := by
  apply Submodule.subset_span
  refine ⟨f, 0, 1, by decide, Finset.univ, ?_⟩
  have hc : (Finset.univ : Finset (Fin (height sh 1))).card
      = (Finset.univ : Finset (Fin (height sh 0))).card := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hsh, hsh]
  rw [hc, Finset.powersetCard_self, Finset.sum_singleton]

lemma phi_bidet (t : Tableau sh FF) (u : Tableau sh GG) :
    SymmetricAlgebra.lift (contractLeft ℚ (ℚ × ℚ)) (bidet ℚ t u)
      = ∏ j : Fin 2, (t ⟨j, default⟩) (u ⟨j, default⟩) := by
  unfold bidet
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AlgHom.map_det, Matrix.det_unique]
  simp [SymmetricAlgebra.lift_ι_apply, contractLeft_apply]

lemma lex_aux (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 2) :
    ¬ List.Lex (· < ·) [2] l := by
  intro h
  cases h with
  | rel h =>
    rw [List.sum_cons] at hsum
    omega
  | cons h =>
    cases h with
    | nil =>
      rename_i a l'
      have ha := hpos a (by simp)
      rw [List.sum_cons, List.sum_cons] at hsum
      omega

lemma not_before (s : Nat.Partition 2) : ¬ before sh s := by
  unfold before
  have h1 : sh.parts.sort (fun i j => j ≤ i) = [2] := by simp [sh]
  rw [h1]
  apply lex_aux
  · intro x hx
    exact s.parts_pos ((Multiset.mem_sort _).1 hx)
  · have h2 : (s.parts.sort (fun i j => j ≤ i)).sum = s.parts.sum := by
      rw [← Multiset.sum_coe, Multiset.sort_eq]
    rw [h2, s.parts_sum]

lemma filt_bot : filtration ℚ (before sh) FF GG = ⊥ := by
  unfold filtration
  rw [Submodule.span_eq_bot]
  rintro x ⟨s, hs, _⟩
  exact absurd hs (not_before s)

end OMA.P_mo_279072

open OMA.P_mo_279072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279072.main) := by
  intro h
  obtain ⟨e, he⟩ := h ℚ FF GG 2 sh
  obtain ⟨hx1, h1⟩ := he f g
  obtain ⟨hx2, h2⟩ := he f' g
  have hq : (relations ℚ sh FF).mkQ (columnTensor ℚ f)
      = (relations ℚ sh FF).mkQ (columnTensor ℚ f') := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact rel
  rw [hq, h2] at h1
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
    filt_bot, Submodule.mem_bot] at h1
  have h3 : bidet ℚ f' g = bidet ℚ f g := by
    simpa [sub_eq_zero] using h1
  have h4 := congrArg (SymmetricAlgebra.lift (contractLeft ℚ (ℚ × ℚ))) h3
  rw [phi_bidet, phi_bidet] at h4
  simp [Fin.prod_univ_two, f'_zero, f'_one, f, g] at h4
