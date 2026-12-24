import OMAStatements.S_mo_195794

open OMA.S_mo_195794 CategoryTheory Limits

namespace OMA.P_mo_195794

variable {P : Type} [PartialOrder P] [Primcodable P]

def filterTopology (F : Set P) (h : DirectedFilter F) : GrothendieckTopology P where
  sieves p := {S | p ∈ F → ∃ q, ∃ f : q ⟶ p, q ∈ F ∧ S f}
  top_mem' p hp := ⟨p, 𝟙 p, hp, trivial⟩
  pullback_stable' := by
    intro X Y S f hs hy
    obtain ⟨q,g,hq,hg⟩ := hs (h.upward (leOfHom f) hy)
    obtain ⟨r,hr,hrq,hry⟩ := h.lower hq hy
    refine ⟨r, homOfLE hry, hr, ?_⟩
    change S (homOfLE hry ≫ f)
    have he : homOfLE hry ≫ f = homOfLE hrq ≫ g := Subsingleton.elim _ _
    rw [he]
    exact S.downward_closed hg _
  transitive' := by
    intro X S hs R hR hx
    obtain ⟨q,g,hq,hg⟩ := hs hx
    obtain ⟨r,f,hr,hf⟩ := hR hg hq
    exact ⟨r, f ≫ g, hr, hf⟩

def filterFiber (F : Set P) (h : DirectedFilter F) : P ⥤ Type where
  obj p := {u : Unit // p ∈ F}
  map f := TypeCat.ofHom fun x => ⟨(), h.upward (leOfHom f) x.2⟩
  map_id p := by ext x
  map_comp f g := by ext x

lemma leastTopology : IsLeast {K : GrothendieckTopology P | PresentsEffectiveCovers K}
    effectiveTopology := by
  refine ⟨?_, ?_⟩
  · intro D hD hd p
    exact (GrothendieckTopology.mem_sInf _ _).2 fun K hk => hk D hD hd p
  · exact fun K hK => sInf_le hK

def pointOf (F : Set P) (h : EffectiveGeneric F) :
    (effectiveTopology : GrothendieckTopology P).Point.{0} where
  fiber := filterFiber F h.1
  isCofiltered := by
    refine { nonempty := ?_, cone_objs := ?_, cone_maps := ?_ }
    · intro X Y
      obtain ⟨r,hr,hX,hY⟩ := h.1.lower X.2.2 Y.2.2
      exact ⟨⟨r,⟨(),hr⟩⟩, ⟨homOfLE hX, by apply Subtype.ext; exact Subsingleton.elim _ _⟩,
        ⟨homOfLE hY, by apply Subtype.ext; exact Subsingleton.elim _ _⟩, trivial⟩
    · intro X Y f g
      refine ⟨X, 𝟙 _, ?_⟩
      apply Subtype.ext
      exact Subsingleton.elim _ _
    · obtain ⟨p,hp⟩ := h.1.inhabited
      exact ⟨⟨p, ⟨(),hp⟩⟩⟩
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective := by
    intro X S hs x
    have ht : PresentsEffectiveCovers (filterTopology F h.1) := by
      intro D hD hd p hp
      obtain ⟨d,hdf,hdD⟩ := h.2 D hD hd
      obtain ⟨r,hr,hrd,hrp⟩ := h.1.lower hdf hp
      exact ⟨r,homOfLE hrp,hr,d,hdD,hrd⟩
    have hm := (GrothendieckTopology.mem_sInf _ _).1 hs _ ht
    obtain ⟨q,f,hq,hf⟩ := hm x.2
    refine ⟨q,f,hf,⟨(),hq⟩,?_⟩
    apply Subtype.ext
    exact Subsingleton.elim _ _

lemma pointSupport (x : (effectiveTopology : GrothendieckTopology P).Point.{0}) :
    EffectiveGeneric (support x) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p⟩ := IsCofiltered.nonempty (C := x.fiber.Elements)
    exact ⟨p.1, ⟨p.2⟩⟩
  · intro p q hp ⟨a⟩
    exact ⟨x.fiber.map (homOfLE hp) a⟩
  · intro p q ⟨a⟩ ⟨b⟩
    obtain ⟨r,f,g,_⟩ := IsCofilteredOrEmpty.cone_objs (C := x.fiber.Elements) ⟨p,a⟩ ⟨q,b⟩
    exact ⟨r.1,⟨r.2⟩,leOfHom f.val,leOfHom g.val⟩
  · intro D hD hd
    obtain ⟨p⟩ := IsCofiltered.nonempty (C := x.fiber.Elements)
    obtain ⟨q,f,hf,b,_⟩ := x.jointly_surjective (denseSieve D p.1)
      (leastTopology.1 D hD hd p.1) p.2
    obtain ⟨d,hdD,hqd⟩ := hf
    exact ⟨d, ⟨x.fiber.map (homOfLE hqd) b⟩, hdD⟩

lemma fiberSubsingleton (x : (effectiveTopology : GrothendieckTopology P).Point.{0}) (p : P) :
    Subsingleton (x.fiber.obj p) := by
  constructor
  intro a b
  obtain ⟨r,f,g,_⟩ := IsCofilteredOrEmpty.cone_objs (C := x.fiber.Elements) ⟨p,a⟩ ⟨p,b⟩
  have he : f.val = g.val := Subsingleton.elim _ _
  exact f.property.symm.trans (he ▸ g.property)

lemma genericThrough (p : P) : ∃ F : Set P, EffectiveGeneric F ∧ p ∈ F := by
  classical
  let D (c : Nat.Partrec.Code) : Set P := {a | (c.eval (Encodable.encode a)).Dom}
  obtain ⟨e,he⟩ := exists_surjective_nat Nat.Partrec.Code
  have stepEx (n : ℕ) (a : P) : ∃ b, b ≤ a ∧ (DenseConditions (D (e n)) → b ∈ D (e n)) := by
    by_cases h : DenseConditions (D (e n))
    · obtain ⟨b,hb,hba⟩ := h a
      exact ⟨b,hba,fun _ => hb⟩
    · exact ⟨a,le_rfl,fun hh => (h hh).elim⟩
  let s : ℕ → P := Nat.rec p (fun n a => (stepEx n a).choose)
  have hs (n : ℕ) : s (n+1) ≤ s n ∧ (DenseConditions (D (e n)) → s (n+1) ∈ D (e n)) :=
    (stepEx n (s n)).choose_spec
  have ha : Antitone s := antitone_nat_of_succ_le fun n => (hs n).1
  let F : Set P := {a | ∃ n, s n ≤ a}
  refine ⟨F, ⟨⟨⟨p,0,le_rfl⟩, ?_, ?_⟩, ?_⟩, ⟨0,le_rfl⟩⟩
  · intro a b hab ⟨n,hn⟩
    exact ⟨n,hn.trans hab⟩
  · intro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨s (max n m),⟨max n m,le_rfl⟩,(ha (le_max_left _ _)).trans hn,
      (ha (le_max_right _ _)).trans hm⟩
  · intro E hE hd
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hE
    have hEq : D c = E := by
      ext a
      change (c.eval (Encodable.encode a)).Dom ↔ a ∈ E
      rw [hc]
      simp [Part.assert]
    obtain ⟨n,hn⟩ := he c
    have hd' : DenseConditions (D (e n)) := by rw [hn,hEq]; exact hd
    exact ⟨s (n+1), ⟨n+1,le_rfl⟩, by simpa only [hn,hEq] using (hs n).2 hd'⟩

end OMA.P_mo_195794

open OMA.P_mo_195794

theorem OMA.solution : type_of% @OMA.S_mo_195794.main := by
  classical
  intro P _ _
  dsimp only
  refine ⟨leastTopology, ?_, ?_, ?_, ?_⟩
  · intro F
    constructor
    · intro h
      exact ⟨pointOf F h, by ext p; exact ⟨fun ⟨x⟩ => x.2,fun hp => ⟨⟨(),hp⟩⟩⟩⟩
    · rintro ⟨x,rfl⟩
      exact pointSupport x
  · intro x y
    constructor
    · rintro ⟨i⟩
      ext p
      exact ⟨fun ⟨a⟩ => ⟨i.hom.app p a⟩,fun ⟨b⟩ => ⟨i.inv.app p b⟩⟩
    · intro h
      letI (p : P) : Subsingleton (x.fiber.obj p) := fiberSubsingleton x p
      letI (p : P) : Subsingleton (y.fiber.obj p) := fiberSubsingleton y p
      have hf (p : P) : Nonempty (x.fiber.obj p) ↔ Nonempty (y.fiber.obj p) :=
        show p ∈ support x ↔ p ∈ support y by rw [h]
      exact ⟨NatIso.ofComponents (fun p => (equivOfSubsingletonOfSubsingleton
        (fun a => ((hf p).mp ⟨a⟩).some) (fun b => ((hf p).mpr ⟨b⟩).some)).toIso)
        (fun f => by ext a; exact Subsingleton.elim _ _)⟩
  · intro x
    exact ⟨inferInstance,⟨x.skyscraperSheafAdjunction⟩⟩
  · intro p
    obtain ⟨F,hF,hp⟩ := genericThrough p
    exact ⟨pointOf F hF, ⟨⟨(),hp⟩⟩⟩
