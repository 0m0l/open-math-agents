import OMAStatements.S_mo_509544

namespace OMA.S_mo_509544

open Set
open scoped ContDiff

private def zeroCoordinate {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

private theorem zeroCoordinate_apply {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    zeroCoordinate i x j = if j = i then 0 else x j := by
  by_cases h : j = i <;> simp [zeroCoordinate, h]

private theorem zeroCoordinate_fixed {n : ℕ} {i : Fin n} {x : Fin n → ℝ} (hx : x i = 0) :
    zeroCoordinate i x = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [zeroCoordinate_apply, hx]
  · simp [zeroCoordinate_apply, h]

private theorem zeroCoordinate_mem_faces {n : ℕ} {i j : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ face n j) : zeroCoordinate i x ∈ face n j ∧ zeroCoordinate i x ∈ face n i := by
  have hnonneg : ∀ k, 0 ≤ zeroCoordinate i x k := by
    intro k
    by_cases h : k = i <;> simp [zeroCoordinate_apply, h, hx.1 k]
  refine ⟨⟨hnonneg, ?_⟩, ⟨hnonneg, by simp [zeroCoordinate_apply]⟩⟩
  simp [zeroCoordinate_apply, hx.2]

private theorem isClosed_face (n : ℕ) (i : Fin n) : IsClosed (face n i) := by
  have hface : face n i = (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) ∩ {x | x i = 0} := by
    ext x
    simp [face]
  rw [hface]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq (continuous_apply i) continuous_const)

private theorem extendFaces {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (U ∩ boundary n : Set (Fin n → ℝ)) → ℝ}
    (hf : ∀ i, LocallyExtendsSmoothly f (face n i))
    (p : (U ∩ boundary n : Set (Fin n → ℝ))) (t : Finset (Fin n))
    (ht : ∀ i ∈ t, p.val ∈ face n i) :
    ∃ (V : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
      IsOpen V ∧ p.val ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ F V ∧
        ∀ i ∈ t, ∀ y : (U ∩ boundary n : Set (Fin n → ℝ)),
          y.val ∈ V → y.val ∈ face n i → F y.val = f y := by
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨U, fun _ => 0, hU, p.property.1, Subset.rfl, contDiffOn_const,
        fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i t hi ih =>
      obtain ⟨V, F, hV, hpV, hVU, hF, hAgreeF⟩ :=
        ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
      have hpi := ht i (Finset.mem_insert_self i t)
      obtain ⟨W, G, hW, hpW, hG, hAgreeG⟩ := hf i p hpi
      let P := zeroCoordinate i
      have hpP : P p.val = p.val := zeroCoordinate_fixed hpi.2
      let X := (V ∩ W) ∩ P ⁻¹' (V ∩ W)
      have hX : IsOpen X := (hV.inter hW).inter ((hV.inter hW).preimage P.continuous)
      have hpX : p.val ∈ X := ⟨⟨hpV, hpW⟩, by
        change P p.val ∈ V ∩ W
        rw [hpP]
        exact ⟨hpV, hpW⟩⟩
      let H : (Fin n → ℝ) → ℝ := fun x => F x + (G (P x) - F (P x))
      have hGP : ContDiffOn ℝ ∞ (G ∘ P) X :=
        hG.comp P.contDiff.contDiffOn (fun _ hx => hx.2.2)
      have hFP : ContDiffOn ℝ ∞ (F ∘ P) X :=
        hF.comp P.contDiff.contDiffOn (fun _ hx => hx.2.1)
      have hH : ContDiffOn ℝ ∞ H X := (hF.mono fun _ hx => hx.1.1).add (hGP.sub hFP)
      refine ⟨X, H, hX, hpX, fun _ hx => hVU hx.1.1, hH, ?_⟩
      intro j hj y hy hyj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hyP : P y.val = y.val := zeroCoordinate_fixed hyj.2
        change F y.val + (G (P y.val) - F (P y.val)) = f y
        rw [hyP]
        calc
          F y.val + (G y.val - F y.val) = G y.val := by ring
          _ = f y := hAgreeG y hy.1.2 hyj
      · obtain ⟨hzj, hzi⟩ := zeroCoordinate_mem_faces (i := i) hyj
        let z : (U ∩ boundary n : Set (Fin n → ℝ)) := ⟨P y.val, hVU hy.2.1, ⟨i, hzi⟩⟩
        have hGz : G (P y.val) = f z := hAgreeG z hy.2.2 hzi
        have hFz : F (P y.val) = f z := hAgreeF j hj z hy.2.1 hzj
        change F y.val + (G (P y.val) - F (P y.val)) = f y
        rw [hGz, hFz, sub_self, add_zero]
        exact hAgreeF j hj y hy.1.1 hyj

end OMA.S_mo_509544

open Set OMA

theorem OMA.solution : type_of% @OMA.S_mo_509544.main := by
  classical
  intro n U hU f
  constructor
  · intro hf p _
    let t := Finset.univ.filter fun i => p.val ∈ S_mo_509544.face n i
    have ht : ∀ i ∈ t, p.val ∈ S_mo_509544.face n i :=
      fun i hi => (Finset.mem_filter.mp hi).2
    obtain ⟨V, F, hV, hpV, _, hF, hAgree⟩ := S_mo_509544.extendFaces hU hf p t ht
    let avoid (i : Fin n) : Set (Fin n → ℝ) :=
      if p.val ∈ S_mo_509544.face n i then Set.univ else (S_mo_509544.face n i)ᶜ
    have hAvoid : ∀ i, IsOpen (avoid i) := by
      intro i
      by_cases hi : p.val ∈ S_mo_509544.face n i
      · simp [avoid, hi]
      · simpa [avoid, hi] using (S_mo_509544.isClosed_face n i).isOpen_compl
    have hpAvoid : p.val ∈ ⋂ i, avoid i := by
      refine Set.mem_iInter.mpr fun i => ?_
      by_cases hi : p.val ∈ S_mo_509544.face n i <;> simp [avoid, hi]
    refine ⟨V ∩ ⋂ i, avoid i, F, hV.inter (isOpen_iInter_of_finite hAvoid),
      ⟨hpV, hpAvoid⟩, hF.mono (fun _ hy => hy.1), ?_⟩
    intro y hy _
    obtain ⟨i, hiy⟩ := y.property.2
    have hip : p.val ∈ S_mo_509544.face n i := by
      by_contra hi
      have hya := Set.mem_iInter.mp hy.2 i
      simp [avoid, hi, hiy] at hya
    exact hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩) y hy.1 hiy
  · intro hf i p _
    obtain ⟨V, F, hV, hpV, hF, hAgree⟩ := hf p (Set.mem_univ p.val)
    exact ⟨V, F, hV, hpV, hF, fun y hy _ => hAgree y hy (Set.mem_univ y.val)⟩
