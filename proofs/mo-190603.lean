import OMAStatements.S_mo_190603

open CategoryTheory

open OMA.S_mo_190603

theorem OMA.solution : type_of% @OMA.S_mo_190603.main := by
  intro C _ J G P act hcomm hone hmul hnat htrans hloc hglue hsep
  have key : ∀ (X : C) (F : EquivariantPerm P G X act),
      ∃! g : G.obj (Opposite.op X), ∀ (Y : C) (f : Y ⟶ X) (p : P.obj (Opposite.op Y)),
        F.val Y f p = act Y p (G.map f.op g) := by
    intro X F
    obtain ⟨S, hS, hSp⟩ := hloc X
    have hloc_a : ∀ (Z : C) (r : Z ⟶ X), S r →
        ∃ a : G.obj (Opposite.op Z), ∀ p, F.val Z r p = act Z p a := by
      intro Z r hr
      obtain ⟨p0⟩ := hSp Z r hr
      obtain ⟨a, ha, _⟩ := htrans Z p0 (F.val Z r p0)
      refine ⟨a, fun p => ?_⟩
      obtain ⟨h, hh, _⟩ := htrans Z p0 p
      rw [← hh, F.prop.2 Z r p0 h, ← ha, hmul, hmul, hcomm Z a h]
    let a : ∀ (Z : C) (r : Z ⟶ X), S r → G.obj (Opposite.op Z) :=
      fun Z r hr => Classical.choose (hloc_a Z r hr)
    have ha : ∀ (Z : C) (r : Z ⟶ X) (hr : S r) p, F.val Z r p = act Z p (a Z r hr) :=
      fun Z r hr => Classical.choose_spec (hloc_a Z r hr)
    have hcompat : ∀ (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r) (ht : S (t ≫ r)),
        G.map t.op (a Z r hr) = a W (t ≫ r) ht := by
      intro Z W r t hr ht
      obtain ⟨q⟩ := hSp Z r hr
      have h1 := F.prop.1 Z W r t q
      rw [ha Z r hr q, ha W (t ≫ r) ht, hnat] at h1
      obtain ⟨_, _, hu⟩ := htrans W (P.map t.op q) (act W (P.map t.op q) (a W (t ≫ r) ht))
      have e1 := hu _ rfl
      have e2 := hu (G.map t.op (a Z r hr)) h1
      rw [e2, e1]
    obtain ⟨g, hg, huniq⟩ := hglue X S hS a hcompat
    refine ⟨g, ?_, ?_⟩
    · intro Y f p
      apply hsep Y (S.pullback f) (J.pullback_stable f hS)
      intro Z r hr
      have hr' : S (r ≫ f) := hr
      have h1 := F.prop.1 Y Z f r p
      rw [h1, ha Z (r ≫ f) hr', hnat]
      congr 1
      have := hg (Z) (r ≫ f) hr'
      rw [← this]
      simp
    · intro g' hg'
      apply huniq
      intro Z r hr
      obtain ⟨p0⟩ := hSp Z r hr
      have h1 := hg' Z r p0
      rw [ha Z r hr p0] at h1
      obtain ⟨_, _, hu⟩ := htrans Z p0 (act Z p0 (a Z r hr))
      rw [hu _ rfl, hu _ h1.symm]
  let pm : ∀ (Y : C), G.obj (Opposite.op Y) → Equiv.Perm (P.obj (Opposite.op Y)) := fun Y g =>
    ⟨fun p => act Y p g, fun p => act Y p g⁻¹, fun p => by show act Y (act Y p g) g⁻¹ = p; rw [hmul, mul_inv_cancel, hone],
      fun p => by show act Y (act Y p g⁻¹) g = p; rw [hmul, inv_mul_cancel, hone]⟩
  let T : ∀ X : C, G.obj (Opposite.op X) → EquivariantPerm P G X act := fun X g =>
    ⟨fun Y f => pm Y (G.map f.op g), by
      refine ⟨?_, ?_⟩
      · intro Y Z f r p
        show P.map r.op (act Y p (G.map f.op g)) = act Z (P.map r.op p) (G.map (r ≫ f).op g)
        rw [hnat]
        congr 1
        simp
      · intro Y f p g'
        show act Y (act Y p g') (G.map f.op g) = act Y (act Y p (G.map f.op g)) g'
        rw [hmul, hmul, hcomm]⟩
  have hbij : ∀ X, Function.Bijective (T X) := by
    intro X
    constructor
    · intro g1 g2 h
      obtain ⟨g, _, hu⟩ := key X (T X g1)
      have e1 := hu g1 (fun Y f p => rfl)
      have e2 := hu g2 (fun Y f p => by rw [h]; rfl)
      rw [e1, e2]
    · intro F
      obtain ⟨g, hg, _⟩ := key X F
      refine ⟨g, ?_⟩
      apply Subtype.ext
      funext Y f
      ext p
      exact (hg Y f p).symm
  refine ⟨fun X => Equiv.ofBijective (T X) (hbij X), ?_⟩
  intro X Y r Z f g h p
  refine ⟨rfl, ?_, ?_⟩
  · show act Z p (G.map (f ≫ r).op g) = act Z p (G.map f.op (G.map r.op g))
    simp
  · show act Z p (G.map (f ≫ r).op (g * h)) =
      act Z (act Z p (G.map (f ≫ r).op h)) (G.map (f ≫ r).op g)
    rw [hmul, map_mul, hcomm]
