import OMAStatements.S_mo_495572

open OMA.S_mo_495572

namespace Ihara495572

variable {D V : Type} {head : D → V} {iota : D → D}

lemma isCycle_map (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d)) {l : List D} (hc : IsCycle head iota l) :
    IsCycle head iota (l.map phi) := by
  refine ⟨by simpa using hc.1, ?_⟩
  intro i j hi hj hij
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  have hij' : j = (i + 1) % l.length := by simpa using hij
  obtain ⟨ha, hb⟩ := hc.2 i j hi' hj' hij'
  simp only [List.getElem_map]
  constructor
  · rw [← h2, h1, h1, ha]
  · rw [← h2]
    intro h
    exact hb (phi.injective h)

lemma isPrime_map (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d)) {l : List D} (hc : IsPrimeCycle head iota l) :
    IsPrimeCycle head iota (l.map phi) := by
  refine ⟨isCycle_map phi psi h1 h2 hc.1, ?_⟩
  intro k hk0 hk h
  rw [← List.map_rotate] at h
  have h' := List.map_injective_iff.2 phi.injective h
  exact hc.2 k hk0 (by simpa using hk) h'

/-- The induced map on prime cycle classes. -/
def mapCls (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d)) :
    PrimeCycles head iota → PrimeCycles head iota :=
  Quotient.map (fun a : {l : List D // IsPrimeCycle head iota l} =>
      (⟨a.1.map phi, isPrime_map phi psi h1 h2 a.2⟩ : {l : List D // IsPrimeCycle head iota l}))
    (fun a b h => by
      have h : List.IsRotated a.1 b.1 := h
      exact h.map phi)

lemma mapCls_symm (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d))
    (h1' : ∀ d, head (phi.symm d) = psi.symm (head d))
    (h2' : ∀ d, phi.symm (iota d) = iota (phi.symm d)) (c : PrimeCycles head iota) :
    mapCls phi.symm psi.symm h1' h2' (mapCls phi psi h1 h2 c) = c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    show Quotient.mk _ _ = Quotient.mk _ _
    congr 1
    apply Subtype.ext
    simp [List.map_map]

lemma mapCls_symm' (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d))
    (h1' : ∀ d, head (phi.symm d) = psi.symm (head d))
    (h2' : ∀ d, phi.symm (iota d) = iota (phi.symm d)) (c : PrimeCycles head iota) :
    mapCls phi psi h1 h2 (mapCls phi.symm psi.symm h1' h2' c) = c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    show Quotient.mk _ _ = Quotient.mk _ _
    congr 1
    apply Subtype.ext
    simp [List.map_map]

lemma cycLen_mapCls (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d)) (c : PrimeCycles head iota) :
    cycLen (mapCls phi psi h1 h2 c) = cycLen c := by
  induction c using Quotient.inductionOn with
  | _ a => simp [cycLen, mapCls]

lemma holonomy_mapCls (phi : D ≃ D) (psi : V ≃ V) (h1 : ∀ d, head (phi d) = psi (head d))
    (h2 : ∀ d, phi (iota d) = iota (phi d)) (theta : D → Circle) (c : PrimeCycles head iota) :
    holonomy (theta ∘ phi) c = holonomy theta (mapCls phi psi h1 h2 c) := by
  induction c using Quotient.inductionOn with
  | _ a => simp [holonomy, mapCls, List.map_map]

end Ihara495572

open Ihara495572 in
theorem OMA.solution : type_of% @OMA.S_mo_495572.main := by
  intro D V _ head iota _ _ phi psi h1 h2 theta _ N
  have h1' : ∀ d, head (phi.symm d) = psi.symm (head d) := by
    intro d
    have := h1 (phi.symm d)
    simp at this
    rw [this]; simp
  have h2' : ∀ d, phi.symm (iota d) = iota (phi.symm d) := by
    intro d
    apply phi.injective
    simp [h2]
  unfold zetaTrunc
  apply finprod_mem_eq_of_bijOn (mapCls phi psi h1 h2)
  · refine Set.BijOn.mk ?_ ?_ ?_
    · intro c hc
      simpa [cycLen_mapCls] using hc
    · intro c _ c' _ h
      have := congrArg (mapCls phi.symm psi.symm h1' h2') h
      rwa [mapCls_symm, mapCls_symm] at this
    · intro c hc
      refine ⟨mapCls phi.symm psi.symm h1' h2' c, ?_, mapCls_symm' _ _ _ _ _ _ _⟩
      simpa [cycLen_mapCls] using hc
  · intro c _
    rw [holonomy_mapCls phi psi h1 h2, cycLen_mapCls]
