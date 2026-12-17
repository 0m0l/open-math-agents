import OMAStatements.S_mo_195794

open CategoryTheory Limits

namespace OMA.S_mo_195794

variable {P : Type} [PartialOrder P]

theorem effective_covers [Primcodable P] :
    PresentsEffectiveCovers (effectiveTopology : GrothendieckTopology P) := by
  intro D hD hDense p
  refine (GrothendieckTopology.mem_sInf _ _).2 ?_
  intro K hK
  exact hK D hD hDense p

theorem effective_least [Primcodable P] (J : GrothendieckTopology P)
    (hJ : PresentsEffectiveCovers J) : effectiveTopology ≤ J :=
  sInf_le hJ

def filterTopology (F : Set P) (hF : DirectedFilter F) : GrothendieckTopology P where
  sieves p := { R | p ∈ F → ∃ (q : P) (f : q ⟶ p), q ∈ F ∧ R f }
  top_mem' p hp := ⟨p, 𝟙 p, hp, Sieve.top_apply _⟩
  pullback_stable' := by
    intro p q R f hR hq
    obtain ⟨r, g, hr, hg⟩ := hR (hF.upward (leOfHom f) hq)
    obtain ⟨t, ht, htq, htr⟩ := hF.lower hq hr
    refine ⟨t, homOfLE htq, ht, ?_⟩
    change R (homOfLE htq ≫ f)
    rw [Subsingleton.elim (homOfLE htq ≫ f) (homOfLE htr ≫ g)]
    exact R.downward_closed hg (homOfLE htr)
  transitive' := by
    intro p S hS R h hp
    obtain ⟨q, f, hq, hf⟩ := hS hp
    obtain ⟨r, g, hr, hg⟩ := h hf hq
    exact ⟨r, g ≫ f, hr, hg⟩

theorem effective_le_filter [Primcodable P] {F : Set P} (hF : EffectiveGeneric F) :
    (effectiveTopology : GrothendieckTopology P) ≤ filterTopology F hF.1 := by
  refine effective_least _ ?_
  intro D hD hDense p hp
  obtain ⟨d, hd, hdD⟩ := hF.2 D hD hDense
  obtain ⟨q, hq, hqp, hqd⟩ := hF.1.lower hp hd
  exact ⟨q, homOfLE hqp, hq, ⟨d, hdD, hqd⟩⟩

def indicator (F : Set P) (hF : DirectedFilter F) : P ⥤ Type where
  obj p := Subtype (fun _ : Unit => p ∈ F)
  map f := ↾fun x => ⟨(), hF.upward (leOfHom f) x.property⟩
  map_id _ := by ext x
  map_comp _ _ := by ext x

instance indicator_obj_subsingleton (F : Set P) (hF : DirectedFilter F) (p : P) :
    Subsingleton ((indicator F hF).obj p) := by
  change Subsingleton (Subtype (fun _ : Unit => p ∈ F))
  infer_instance

theorem indicator_cofiltered (F : Set P) (hF : DirectedFilter F) :
    IsCofiltered (indicator F hF).Elements where
  nonempty := by
    obtain ⟨p, hp⟩ := hF.inhabited
    exact ⟨⟨p, ⟨(), hp⟩⟩⟩
  cone_objs x y := by
    obtain ⟨r, hr, hrx, hry⟩ := hF.lower x.2.2 y.2.2
    let z : (indicator F hF).Elements := ⟨r, ⟨(), hr⟩⟩
    exact ⟨z, ⟨homOfLE hrx, Subsingleton.elim _ _⟩,
      ⟨homOfLE hry, Subsingleton.elim _ _⟩, trivial⟩
  cone_maps := by
    intro x y f g
    have h : f = g := Subtype.ext (Subsingleton.elim _ _)
    exact ⟨x, 𝟙 _, by rw [h]⟩

noncomputable def pointOfFilter [Primcodable P] (F : Set P) (hF : EffectiveGeneric F) :
    (effectiveTopology : GrothendieckTopology P).Point.{0} where
  fiber := indicator F hF.1
  isCofiltered := indicator_cofiltered F hF.1
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective R hR x := by
    obtain ⟨q, f, hq, hf⟩ :=
      (effective_le_filter hF _ hR) x.property
    exact ⟨q, f, hf, ⟨(), hq⟩, Subsingleton.elim _ _⟩

theorem pointOfFilter_support [Primcodable P] (F : Set P) (hF : EffectiveGeneric F) :
    support (pointOfFilter F hF) = F := by
  ext p
  constructor
  · rintro ⟨x⟩
    exact x.property
  · intro hp
    exact ⟨⟨(), hp⟩⟩

theorem support_generic [Primcodable P]
    (x : (effectiveTopology : GrothendieckTopology P).Point.{0}) :
    EffectiveGeneric (support x) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · let ⟨y⟩ := IsCofiltered.nonempty (C := x.fiber.Elements)
    exact ⟨y.1, ⟨y.2⟩⟩
  · intro p q hpq
    rintro ⟨y⟩
    exact ⟨x.fiber.map (homOfLE hpq) y⟩
  · intro p q
    rintro ⟨y⟩ ⟨z⟩
    obtain ⟨w, f, g, _⟩ :=
      IsCofilteredOrEmpty.cone_objs
        (C := x.fiber.Elements) ⟨p, y⟩ ⟨q, z⟩
    exact ⟨w.1, ⟨w.2⟩, leOfHom f.1, leOfHom g.1⟩
  · intro D hD hDense
    let ⟨y⟩ := IsCofiltered.nonempty (C := x.fiber.Elements)
    obtain ⟨q, f, hf, z, _⟩ :=
      x.jointly_surjective (denseSieve D y.1) (effective_covers D hD hDense y.1) y.2
    obtain ⟨d, hd, hqd⟩ := hf
    exact ⟨d, ⟨x.fiber.map (homOfLE hqd) z⟩, hd⟩

theorem fiber_subsingleton {J : GrothendieckTopology P}
    (x : J.Point.{0}) (p : P) : Subsingleton (x.fiber.obj p) := by
  constructor
  intro a b
  obtain ⟨w, f, g, _⟩ :=
    IsCofilteredOrEmpty.cone_objs (C := x.fiber.Elements) ⟨p, a⟩ ⟨p, b⟩
  have h : f.val = g.val := Subsingleton.elim _ _
  exact f.property.symm.trans ((congrArg (fun k => x.fiber.map k w.2) h).trans g.property)

end OMA.S_mo_195794



namespace OMA.S_mo_195794

/-- Each recursively enumerable set is the halting domain of a natural-number program
on encodings of the elements of the given type. -/
private theorem exists_domain_code {P : Type} [Primcodable P] (D : Set P)
    (hD : REPred (· ∈ D)) :
    ∃ c : Nat.Partrec.Code,
      D = {x | (Nat.Partrec.Code.eval c (Encodable.encode x)).Dom} := by
  unfold REPred Partrec at hD
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hD
  refine ⟨c, ?_⟩
  ext x
  change x ∈ D ↔ (Nat.Partrec.Code.eval c (Encodable.encode x)).Dom
  rw [hc]
  change x ∈ D ↔
    ((Part.ofOption (Encodable.decode (α := P) (Encodable.encode x))).bind
      (fun a => (Part.assert (a ∈ D) fun _ => Part.some ()).map Encodable.encode)).Dom
  rw [Encodable.encodek]
  change x ∈ D ↔
    ((Part.some x).bind
      (fun a => (Part.assert (a ∈ D) fun _ => Part.some ()).map Encodable.encode)).Dom
  rw [Part.bind_some]
  change x ∈ D ↔ ∃ _ : x ∈ D, True
  exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

/-- Rasiowa–Sikorski over the countable family of recursively enumerable dense sets. -/
theorem exists_re_generic_filter {P : Type} [Primcodable P] [PartialOrder P] (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsUpperSet G ∧ DirectedOn (fun x y => y ≤ x) G ∧
      ∀ D : Set P, REPred (· ∈ D) → (∀ x, ∃ y ≤ x, y ∈ D) →
        ∃ x : P, x ∈ D ∧ x ∈ G := by
  classical
  let domain (c : Nat.Partrec.Code) : Set Pᵒᵈ :=
    {x | (Nat.Partrec.Code.eval c (Encodable.encode (show P from x))).Dom}
  let family (c : Nat.Partrec.Code) : Order.Cofinal Pᵒᵈ :=
    if h : IsCofinal (domain c) then ⟨domain c, h⟩ else default
  let I : Order.Ideal Pᵒᵈ := Order.idealOfCofinals (show Pᵒᵈ from p) family
  refine ⟨(I : Set Pᵒᵈ), Order.mem_idealOfCofinals (P := Pᵒᵈ) (show Pᵒᵈ from p) family, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact I.lower hxy hx
  · exact I.directed
  · intro D hD hdense
    obtain ⟨c, hc⟩ := exists_domain_code D hD
    have hDC : (show Set Pᵒᵈ from D) = domain c := hc
    have hC : IsCofinal (domain c) := by
      rw [← hDC]
      intro x
      obtain ⟨y, hyx, hy⟩ := hdense x
      exact ⟨y, hy, hyx⟩
    have hcarrier : (family c).carrier = (show Set Pᵒᵈ from D) := by
      simpa only [family, dif_pos hC] using hDC.symm
    obtain ⟨x, hx, hxI⟩ := Order.cofinal_meets_idealOfCofinals (P := Pᵒᵈ)
      (show Pᵒᵈ from p) family c
    change x ∈ (family c).carrier at hx
    rw [hcarrier] at hx
    exact ⟨x, hx, hxI⟩

end OMA.S_mo_195794


namespace OMA.S_mo_195794

open CategoryTheory Limits

variable {P : Type} [PartialOrder P]

noncomputable def fiberIsoOfSupportEq {J : GrothendieckTopology P}
    (x y : J.Point.{0}) (h : support x = support y) : x.fiber ≅ y.fiber := by
  classical
  have hx (p : P) : Subsingleton (x.fiber.obj p) := fiber_subsingleton x p
  have hy (p : P) : Subsingleton (y.fiber.obj p) := fiber_subsingleton y p
  refine NatIso.ofComponents (fun p => Equiv.toIso ?_) ?_
  · exact
      { toFun := fun a => Classical.choice (show p ∈ support y from h ▸ (show p ∈ support x from ⟨a⟩))
        invFun := fun b => Classical.choice (show p ∈ support x from h.symm ▸ (show p ∈ support y from ⟨b⟩))
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  · intro p q f
    ext a
    exact Subsingleton.elim _ _

theorem support_eq_of_fiberIso {J : GrothendieckTopology P}
    (x y : J.Point.{0}) (e : x.fiber ≅ y.fiber) : support x = support y := by
  ext p
  constructor
  · rintro ⟨a⟩
    exact ⟨e.hom.app p a⟩
  · rintro ⟨b⟩
    exact ⟨e.inv.app p b⟩

theorem has_point_above [Primcodable P] (p : P) :
    ∃ x : (effectiveTopology : GrothendieckTopology P).Point.{0}, p ∈ support x := by
  obtain ⟨F, hp, hu, hl, hM⟩ := exists_re_generic_filter p
  have hF : EffectiveGeneric F := by
    refine ⟨⟨⟨p, hp⟩, ?_, ?_⟩, ?_⟩
    · intro u v huv
      exact hu huv
    · intro u v hU hV
      exact hl u hU v hV
    · intro D hD hDense
      obtain ⟨d, hd, hF⟩ := hM D hD (fun u => by
        obtain ⟨v, hv, hvu⟩ := hDense u
        exact ⟨v, hvu, hv⟩)
      exact ⟨d, hF, hd⟩
  exact ⟨pointOfFilter F hF, by rwa [pointOfFilter_support]⟩

end OMA.S_mo_195794

open OMA.S_mo_195794 in
theorem OMA.solution : type_of% @OMA.S_mo_195794.main := by
  intro P _ _
  dsimp only
  refine ⟨⟨effective_covers, effective_least⟩, ?_, ?_, ?_, has_point_above⟩
  · intro F
    constructor
    · intro hF
      exact ⟨pointOfFilter F hF, pointOfFilter_support F hF⟩
    · rintro ⟨x, rfl⟩
      exact support_generic x
  · intro x y
    exact ⟨fun ⟨e⟩ => support_eq_of_fiberIso x y e,
      fun h => ⟨fiberIsoOfSupportEq x y h⟩⟩
  · intro x
    exact ⟨inferInstance, ⟨x.skyscraperSheafAdjunction⟩⟩
