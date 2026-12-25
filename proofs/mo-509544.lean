import OMAStatements.S_mo_509544

open scoped ContDiff
open OMA.S_mo_509544

namespace OMA.P_mo_509544

private def project {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j = i then 0 else x j

private lemma smooth_project {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (project i) := by
  apply contDiff_pi'
  intro j
  by_cases h : j = i
  · simpa [project, h] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (0 : ℝ)))
  · simpa [project, h] using
      (contDiff_apply ℝ ℝ j : ContDiff ℝ ∞ (fun x : Fin n → ℝ => x j))

private lemma project_fixed {n : ℕ} {i : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ face n i) : project i x = x := by
  funext j
  by_cases h : j = i
  · subst j
    simpa [project] using hx.2.symm
  · simp [project, h]

private lemma project_face {n : ℕ} (i : Fin n) {j : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ face n j) : project i x ∈ face n j := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i
    · simp [project, h]
    · simpa [project, h] using hx.1 k
  · by_cases h : j = i
    · simp [project, h]
    · simpa [project, h] using hx.2

private lemma project_own_face {n : ℕ} (i : Fin n) {j : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ face n j) : project i x ∈ face n i :=
  ⟨(project_face i hx).1, by simp [project]⟩

private lemma closed_face (n : ℕ) (i : Fin n) : IsClosed (face n i) := by
  have h : IsClosed (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) :=
    isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
  convert h.inter (isClosed_eq (continuous_apply i) continuous_const :
    IsClosed {x : Fin n → ℝ | x i = 0}) using 1
  ext x
  simp [face]

private lemma finite_extension {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (U ∩ boundary n : Set (Fin n → ℝ)) → ℝ}
    (hf : ∀ i : Fin n, LocallyExtendsSmoothly f (face n i))
    (x : (U ∩ boundary n : Set (Fin n → ℝ))) (s : Finset (Fin n)) :
    ∃ (V : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
      IsOpen V ∧ x.val ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
        ∀ (y : (U ∩ boundary n : Set (Fin n → ℝ))) (j : Fin n),
          j ∈ s → y.val ∈ V → y.val ∈ face n j → F y.val = f y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ, fun _ => 0, isOpen_univ, Set.mem_univ _, contDiffOn_const, ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨V, F, hV, hxV, hF, hFV⟩ := ih
    by_cases hxi : x.val ∈ face n i
    · obtain ⟨W, G, hW, hxW, hG, hGW⟩ := hf i x hxi
      let P := project i
      have hP : ContDiff ℝ ∞ P := smooth_project i
      have hxP : P x.val = x.val := project_fixed hxi
      let A := V ∩ P ⁻¹' (V ∩ (W ∩ U))
      have hAV : A ⊆ V := fun _ hy => hy.1
      have hPV : Set.MapsTo P A V := fun _ hy => hy.2.1
      have hPW : Set.MapsTo P A W := fun _ hy => hy.2.2.1
      have hPU : Set.MapsTo P A U := fun _ hy => hy.2.2.2
      refine ⟨A, fun z => F z + G (P z) - F (P z),
        hV.inter ((hV.inter (hW.inter hU)).preimage hP.continuous),
        ⟨hxV, ?_⟩, ?_, ?_⟩
      · change P x.val ∈ V ∩ (W ∩ U)
        rw [hxP]
        exact ⟨hxV, hxW, x.property.1⟩
      · exact ((hF.mono hAV).add (hG.comp hP.contDiffOn hPW)).sub
          (hF.comp hP.contDiffOn hPV)
      · intro y j hj hy hyj
        change F y.val + G (P y.val) - F (P y.val) = f y
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have hfix : P y.val = y.val := project_fixed hyj
          have hvalue := hGW y (hfix ▸ hPW hy) hyj
          rw [hfix, hvalue]
          ring
        · have hPi : P y.val ∈ face n i := project_own_face i hyj
          let z : (U ∩ boundary n : Set (Fin n → ℝ)) :=
            ⟨P y.val, hPU hy, ⟨i, hPi⟩⟩
          have hGz := hGW z (hPW hy) hPi
          have hFz := hFV z j hj (hPV hy) (project_face i hyj)
          change G (P y.val) = f z at hGz
          change F (P y.val) = f z at hFz
          rw [hGz, hFz, hFV y j hj (hAV hy) hyj]
          ring
    · refine ⟨V ∩ (face n i)ᶜ, F, hV.inter (closed_face n i).isOpen_compl,
        ⟨hxV, hxi⟩, hF.mono (fun _ hy => hy.1), ?_⟩
      intro y j hj hy hyj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hy.2 hyj).elim
      · exact hFV y j hj hy.1 hyj

end OMA.P_mo_509544

open OMA.P_mo_509544

theorem OMA.solution : type_of% @OMA.S_mo_509544.main := by
  intro n U hU f
  constructor
  · intro hf x _
    obtain ⟨V, F, hV, hxV, hF, hFV⟩ := finite_extension hU hf x Finset.univ
    refine ⟨V, F, hV, hxV, hF, ?_⟩
    intro y hy _
    obtain ⟨j, hj⟩ := y.property.2
    exact hFV y j (Finset.mem_univ _) hy hj
  · intro hf i x _
    obtain ⟨V, F, hV, hxV, hF, hFV⟩ := hf x (Set.mem_univ _)
    exact ⟨V, F, hV, hxV, hF, fun y hy _ => hFV y hy (Set.mem_univ _)⟩
