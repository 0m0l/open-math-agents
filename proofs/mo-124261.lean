import OMAStatements.S_mo_124261

open OMA.S_mo_124261

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  obtain ⟨F, hFdef⟩ : ∃ F : FreeGroup (Fin n) →* FreeGroup (Fin n),
      F = FreeGroup.lift (fun j => FreeGroup.mk (forward j)) := ⟨_, rfl⟩
  have hF : ∀ g, PresentedGroup.mk (rels R) (F g) = φ (PresentedGroup.mk (rels R) g) := by
    intro g
    have : (PresentedGroup.mk (rels R)).comp F =
        (φ.toMonoidHom).comp (PresentedGroup.mk (rels R)) := by
      ext j
      simp only [MonoidHom.comp_apply, hFdef, FreeGroup.lift_apply_of,
        MulEquiv.coe_toMonoidHom]
      rw [← hφ j]
      rfl
    exact DFunLike.congr_fun this g
  have hfacN : ∀ p, factor R p ∈ Subgroup.normalClosure (rels R) := by
    rintro ⟨u, j, b⟩
    unfold factor
    apply (Subgroup.normalClosure_normal).conj_mem
    have hm : FreeGroup.mk (R j) ∈ Subgroup.normalClosure (rels R) :=
      Subgroup.subset_normalClosure ⟨j, rfl⟩
    split_ifs
    · exact hm
    · exact inv_mem hm
  have hprodN : ∀ l : List (Factor n r),
      (l.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
    intro l
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact hfacN p
  have hflip : ∀ p : Factor n r, factor R (p.1, p.2.1, !p.2.2) = (factor R p)⁻¹ := by
    rintro ⟨u, j, b⟩
    cases b <;> simp [factor]
  have hNcert : ∀ x ∈ Subgroup.normalClosure (rels R),
      ∃ l : List (Factor n r), (l.map (factor R)).prod = x := by
    intro x hx
    have hx' : x ∈ Subgroup.closure (Group.conjugatesOfSet (rels R)) := hx
    clear hx
    induction hx' using Subgroup.closure_induction with
    | mem y hy =>
      rw [Group.mem_conjugatesOfSet_iff] at hy
      obtain ⟨a, ⟨j, rfl⟩, hc⟩ := hy
      obtain ⟨c, rfl⟩ := isConj_iff.1 hc
      exact ⟨[(c.toWord, j, true)], by simp [factor, FreeGroup.mk_toWord]⟩
    | one => exact ⟨[], by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨la, rfl⟩ := ha
      obtain ⟨lb, rfl⟩ := hb
      exact ⟨la ++ lb, by simp⟩
    | inv a _ ha =>
      obtain ⟨la, rfl⟩ := ha
      refine ⟨(la.map (fun p => (p.1, p.2.1, !p.2.2))).reverse, ?_⟩
      rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 2
      apply List.map_congr_left
      intro p _
      exact hflip p
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := PresentedGroup.mk_surjective (rels R) (φ.symm (PresentedGroup.of i))
    have hmem : F (FreeGroup.mk g.toWord) * (FreeGroup.of i)⁻¹ ∈
        Subgroup.normalClosure (rels R) := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hF, FreeGroup.mk_toWord, hg,
        MulEquiv.apply_symm_apply]
      exact mul_inv_cancel _
    obtain ⟨cert, hcert⟩ := hNcert _ hmem
    refine ⟨Encodable.encode (g.toWord, cert), ?_⟩
    simp [candidate, Encodable.encodek, ← hFdef, hcert]
  · intro k w hk
    unfold candidate at hk
    cases hdec : (Encodable.decode k : Option (Word n × List (Factor n r))) with
    | none => simp [hdec] at hk
    | some pr =>
      obtain ⟨w', cert⟩ := pr
      simp only [hdec] at hk
      split_ifs at hk with hcond
      cases hk
      rw [← hFdef] at hcond
      have hmem := hprodN cert
      rw [← hcond, ← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hF] at hmem
      apply φ.injective
      rw [MulEquiv.apply_symm_apply]
      exact mul_inv_eq_one.1 hmem
