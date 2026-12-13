import OMAStatements.S_mo_507075

open OMA.S_mo_507075

namespace OMA.P_mo_507075

structure DiscBool where
  val : Bool

structure IndiscBool where
  val : Bool

instance : TopologicalSpace DiscBool := ⊥

instance : TopologicalSpace IndiscBool := ⊤

lemma discBool_finite (s : Set DiscBool) : s.Finite := by
  refine ((Set.finite_singleton (⟨false⟩ : DiscBool)).insert ⟨true⟩).subset ?_
  intro x _
  cases x with
  | mk b => cases b <;> simp

lemma isOpen_discBool (s : Set DiscBool) : IsOpen s := trivial

end OMA.P_mo_507075

theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  constructor
  · intro X Y _ _ f hcont hprop _
    let g : C(X, Set.range f) := ⟨Set.rangeFactorization f, hcont.subtype_mk _⟩
    have hg_surj : Function.Surjective g := Set.rangeFactorization_surjective
    have hg_closed : IsClosedMap g := by
      intro s hs
      have himg : g '' s = Subtype.val ⁻¹' (f '' s) := by
        ext ⟨y, hy⟩
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, hgx⟩
          exact ⟨x, hx, congrArg Subtype.val hgx⟩
        · rintro ⟨x, hx, hfx⟩
          exact ⟨x, hx, Subtype.ext hfx⟩
      rw [himg]
      exact (hprop.isClosedMap s hs).preimage continuous_subtype_val
    have hg_quot : Topology.IsQuotientMap g :=
      hg_closed.isQuotientMap g.continuous hg_surj
    have hker : Setoid.ker f = Setoid.ker g := by
      ext x y
      change f x = f y ↔ g x = g y
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hker]
    exact ⟨hg_quot.homeomorph⟩
  · intro h
    let f : OMA.P_mo_507075.DiscBool → OMA.P_mo_507075.IndiscBool := fun x => ⟨x.val⟩
    have hcont : Continuous f := continuous_def.mpr fun _ _ => OMA.P_mo_507075.isOpen_discBool _
    have hcomp : ∀ K : Set OMA.P_mo_507075.IndiscBool, IsCompact K → IsCompact (f ⁻¹' K) :=
      fun K _ => (OMA.P_mo_507075.discBool_finite _).isCompact
    have hfin : ∀ y : OMA.P_mo_507075.IndiscBool, (f ⁻¹' {y}).Finite :=
      fun _ => OMA.P_mo_507075.discBool_finite _
    obtain ⟨e⟩ := h OMA.P_mo_507075.DiscBool OMA.P_mo_507075.IndiscBool f hcont hcomp hfin
    let a : Set.range f := ⟨⟨true⟩, ⟨true⟩, rfl⟩
    let b : Set.range f := ⟨⟨false⟩, ⟨false⟩, rfl⟩
    have hopen_q : IsOpen ({e.symm a} : Set (Quotient (Setoid.ker f))) :=
      isOpen_coinduced.mpr (OMA.P_mo_507075.isOpen_discBool _)
    have hopen_r : IsOpen (e.symm ⁻¹' {e.symm a}) := hopen_q.preimage e.symm.continuous
    have hpre_eq : e.symm ⁻¹' {e.symm a} = {a} := by
      ext x
      simp [e.symm_apply_eq]
    rw [hpre_eq, isOpen_induced_iff] at hopen_r
    rcases hopen_r with ⟨u, hu, hu_eq⟩
    rw [TopologicalSpace.isOpen_top_iff] at hu
    rcases hu with rfl | rfl
    · have ha : a ∈ ({a} : Set (Set.range f)) := Set.mem_singleton a
      rw [← hu_eq] at ha
      exact ha
    · have hb : b ∈ (Subtype.val ⁻¹' Set.univ : Set (Set.range f)) := trivial
      rw [hu_eq] at hb
      have hval : (b : OMA.P_mo_507075.IndiscBool).val = (a : OMA.P_mo_507075.IndiscBool).val :=
        congrArg (fun z : Set.range f => z.1.val) hb
      cases hval
