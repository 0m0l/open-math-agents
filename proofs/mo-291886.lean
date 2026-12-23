import OMAStatements.S_mo_291886

open OMA.S_mo_291886

private theorem sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n) (hf : f ∈ coveringLabelings G) :
    ∃ C : SimpleGraph (Set.range f),
      (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
      IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧
      ¬ Function.Injective f := by
  have hp := (Finset.mem_filter.mp hf).2
  let C : SimpleGraph (Set.range f) :=
    { Adj := fun x y => quotientAdj G f x.val y.val
      symm := ⟨by
        rintro x y ⟨a, b, hab, ha, hb⟩
        exact ⟨b, a, hab.symm, hb, ha⟩⟩
      loopless := ⟨by
        rintro x ⟨a, b, hab, ha, hb⟩
        exact hp.2.1 a b hab (ha.trans hb.symm)⟩ }
  refine ⟨C, fun _ _ => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨y, a, rfl⟩
    exact ⟨a, rfl⟩
  · intro a b hab
    exact ⟨a, b, hab, rfl, rfl⟩
  · intro a y hay
    obtain ⟨w, haw, hw, huniq⟩ := hp.2.2 a y.val hay
    exact ⟨w, haw, Subtype.ext hw, fun t ht hty => huniq t ht (congrArg Subtype.val hty)⟩
  · rcases hp.1 with ⟨a, b, hab, heq⟩
    exact fun h => hab (h heq)

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  refine ⟨sound G, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, _, hcover, hni⟩ := sound G f hf
    refine ⟨Set.range f, C, fun a => ⟨f a, ⟨a, rfl⟩⟩, hcover, ?_⟩
    exact fun h => hni (fun _ _ he => h (Subtype.ext he))
  · rintro ⟨V, C, f, ⟨hfs, hfh, hfl⟩, hni⟩
    let e : V → Fin n := Function.surjInv hfs
    have he : Function.Injective e := Function.injective_surjInv hfs
    let g : Fin n → Fin n := fun a => e (f a)
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp hni
      exact ⟨a, b, hab, congrArg e heq⟩
    · intro a b hab hgab
      have hadj := hfh a b hab
      change e (f a) = e (f b) at hgab
      rw [he hgab] at hadj
      exact C.irrefl hadj
    · rintro a y ⟨u, v, huv, hua, hvy⟩
      have hua' : f u = f a := he hua
      obtain ⟨w, hw, hwv, huniq⟩ := hfl a (f v) (hua' ▸ hfh u v huv)
      refine ⟨w, hw, (congrArg e hwv).trans hvy, fun t hta hty => huniq t hta ?_⟩
      exact he (hty.trans hvy.symm)
