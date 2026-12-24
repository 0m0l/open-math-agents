import OMAStatements.S_mo_495572

open OMA.S_mo_495572

namespace OMA.P_mo_495572

theorem prime_map_iff {D V : Type} (head : D → V) (iota : D → D)
    (phi : D ≃ D) (psi : V ≃ V)
    (hh : ∀ d, head (phi d) = psi (head d))
    (hc : ∀ d, phi (iota d) = iota (phi d)) (l : List D) :
    IsPrimeCycle head iota l ↔ IsPrimeCycle head iota (l.map phi) := by
  have hinj : Function.Injective (List.map (phi : D → D)) :=
    List.map_injective_iff.mpr phi.injective
  simp only [IsPrimeCycle, IsCycle, ne_eq, List.map_eq_nil_iff, List.length_map,
    List.getElem_map, ← hc, hh, Equiv.apply_eq_iff_eq,
    ← List.map_rotate, hinj.eq_iff]

def cycleEquiv {D V : Type} (head : D → V) (iota : D → D)
    (phi : D ≃ D) (psi : V ≃ V)
    (hh : ∀ d, head (phi d) = psi (head d))
    (hc : ∀ d, phi (iota d) = iota (phi d)) :
    PrimeCycles head iota ≃ PrimeCycles head iota := by
  let e := (Equiv.listEquivOfEquiv phi).subtypeEquiv (prime_map_iff head iota phi psi hh hc)
  refine Quotient.congr e ?_
  intro a b
  change List.IsRotated a.val b.val ↔ List.IsRotated (a.val.map phi) (b.val.map phi)
  constructor
  · intro h
    exact h.map phi
  · rintro ⟨n, hn⟩
    refine ⟨n, List.map_injective_iff.mpr phi.injective ?_⟩
    rwa [List.map_rotate]

theorem len_eq {D V : Type} (head : D → V) (iota : D → D)
    (phi : D ≃ D) (psi : V ≃ V)
    (hh : ∀ d, head (phi d) = psi (head d))
    (hc : ∀ d, phi (iota d) = iota (phi d)) (c : PrimeCycles head iota) :
    cycLen (cycleEquiv head iota phi psi hh hc c) = cycLen c := by
  refine Quotient.inductionOn c ?_
  intro a
  change (a.val.map phi).length = a.val.length
  exact List.length_map phi

theorem hol_eq {D V : Type} (head : D → V) (iota : D → D)
    (phi : D ≃ D) (psi : V ≃ V)
    (hh : ∀ d, head (phi d) = psi (head d))
    (hc : ∀ d, phi (iota d) = iota (phi d))
    (theta : D → Circle) (c : PrimeCycles head iota) :
    holonomy theta (cycleEquiv head iota phi psi hh hc c) = holonomy (theta ∘ phi) c := by
  refine Quotient.inductionOn c ?_
  intro a
  change (((a.val.map phi).map theta).prod : ℂ) =
    (((a.val.map (theta ∘ phi)).prod : Circle) : ℂ)
  rw [List.map_map]

end OMA.P_mo_495572

open OMA.P_mo_495572

theorem OMA.solution : type_of% @OMA.S_mo_495572.main := by
  intro D V _ head iota _ _ phi psi hh hc theta _ N
  let e := cycleEquiv head iota phi psi hh hc
  have hl : ∀ c, cycLen (e c) = cycLen c := len_eq head iota phi psi hh hc
  have ht : ∀ c, holonomy theta (e c) = holonomy (theta ∘ phi) c :=
    hol_eq head iota phi psi hh hc theta
  unfold zetaTrunc
  apply finprod_mem_eq_of_bijOn e
  · refine ⟨?_, e.injective.injOn, ?_⟩
    · intro c h
      simpa only [Set.mem_setOf_eq, hl] using h
    · intro c h
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      change cycLen (e.symm c) ≤ N
      rw [← hl (e.symm c), e.apply_symm_apply]
      exact h
  · intro c _
    rw [hl, ht]
