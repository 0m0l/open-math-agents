import OMAStatements.S_mo_397581

open OMA.S_mo_397581

theorem OMA.solution : type_of% @OMA.S_mo_397581.main := by
  intro U T
  obtain ⟨G, _, s, hs, _, f, hf⟩ := T.infinity
  let a : U := (f 0).val
  let b : U := (f 1).val
  have hab : a ≠ b := by
    intro h
    have h' : f 0 = f 1 := Subtype.ext h
    exact Nat.zero_ne_one (hf h')
  have ha : isNode T.arrow a := hs.1 a (f 0).property
  have hb : isNode T.arrow b := hs.1 b (f 1).property
  have sing : ∀ x : U, isNode T.arrow x → isSingleton T.mem x := by
    intro x hx
    obtain ⟨k, y, h | h⟩ := hx
    · exact (T.naturality k x y h).2.1
    · exact (T.naturality k y x h).2.2
  have graph : ∀ x : U, isNode T.arrow x → isGraph T.mem T.arrow x := by
    intro x hx k y z hk harr
    have hkx := (sing x hx k).mp hk
    subst k
    exact (T.dichotomy x hx ⟨y, z, harr⟩).elim
  have cont : ∀ x : U, isNode T.arrow x → isContinuous T.mem T.arrow x := by
    intro x hx
    refine ⟨graph x hx, ?_⟩
    rintro ⟨X, Y, hne, _, hu⟩
    have eqx : ∀ W : U, (∀ z : U, T.mem z W → T.mem z x) → W = x := by
      intro W hW
      obtain ⟨w, hw⟩ := T.atomicity W
      have hwx := (sing x hx w).mp (hW w hw)
      subst w
      apply T.extensionality
      intro z
      refine ⟨hW z, ?_⟩
      intro hz
      have hzx := (sing x hx z).mp hz
      subst z
      exact hw
    exact hne ((eqx X (fun z hz => (hu z).mpr (Or.inl hz))).trans
      (eqx Y (fun z hz => (hu z).mpr (Or.inr hz))).symm)
  have scat : ∀ x : U, isNode T.arrow x → isScatterOf T.mem T.arrow x x := by
    intro x hx
    have h : ∀ z : U, T.mem z x → isNode T.arrow z := by
      intro z hz
      have he := (sing x hx z).mp hz
      simpa [he] using hx
    exact ⟨h, fun z => ⟨fun hz => ⟨hz, h z hz⟩, fun hz => hz.1⟩⟩
  have small : ∀ x : U, isNode T.arrow x → StrictlySubnumerous T.mem x T.nodesSet := by
    intro x hx
    refine ⟨⟨fun z => ⟨z.val, (T.nodesSet_spec z.val).mpr ((scat x hx).1 z.val z.property)⟩, ?_⟩, ?_⟩
    · intro y z h
      exact Subtype.ext (congrArg (fun v : {z : U // T.mem z T.nodesSet} => v.val) h)
    · rintro ⟨g, hg⟩
      let A : {z : U // T.mem z T.nodesSet} := ⟨a, (T.nodesSet_spec a).mpr ha⟩
      let B : {z : U // T.mem z T.nodesSet} := ⟨b, (T.nodesSet_spec b).mpr hb⟩
      have e : g A = g B := Subtype.ext
        (((sing x hx (g A).val).mp (g A).property).trans
          ((sing x hx (g B).val).mp (g B).property).symm)
      exact hab (congrArg (fun v : {z : U // T.mem z T.nodesSet} => v.val) (hg e))
  have iso : isGraphIso T.mem T.arrow a b := by
    refine ⟨a, b, scat a ha, scat b hb, ?_⟩
    let e : {z : U // T.mem z a} ≃ {z : U // T.mem z b} :=
      { toFun := fun _ => ⟨b, (sing b hb b).mpr rfl⟩
        invFun := fun _ => ⟨a, (sing a ha a).mpr rfl⟩
        left_inv := fun z => Subtype.ext ((sing a ha z.val).mp z.property).symm
        right_inv := fun z => Subtype.ext ((sing b hb z.val).mp z.property).symm }
    refine ⟨e, ?_⟩
    intro x y
    constructor
    · rintro ⟨k, hk, harr⟩
      have he := (sing a ha k).mp hk
      subst k
      exact (T.dichotomy a ha ⟨x.val, y.val, harr⟩).elim
    · rintro ⟨k, hk, harr⟩
      have he := (sing b hb k).mp hk
      subst k
      exact (T.dichotomy b hb ⟨(e x).val, (e y).val, harr⟩).elim
  have hS := T.abstraction a b (graph a ha) (graph b hb) iso
  obtain ⟨z, hz⟩ := T.atomicity (T.S a)
  exact T.separateness a b hab (cont a ha) ⟨a, scat a ha, small a ha⟩
    (cont b hb) ⟨b, scat b hb, small b hb⟩ z ⟨hz, hS ▸ hz⟩
