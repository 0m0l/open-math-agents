import OMAStatements.S_mo_254697

namespace OMA.P_mo_254697

open CategoryTheory OMA.S_mo_254697

private def degreeZero (R : Type) [Ring R] (n : ℤ) : R →ₗ[ℤ] R :=
  if n = 0 then LinearMap.id else 0

private abbrev oneObject (R : Type) [CommRing R] : Dg where
  Obj := Unit
  Hom := fun _ _ => ModuleCat.of ℤ R
  proj := fun _ _ => degreeZero R
  d := fun _ _ => 0
  ident := fun _ => 1
  comp := fun _ _ _ => LinearMap.mul ℤ R
  project := by
    intro X Y n m f
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp_all [degreeZero, eq_comm]
  decompose := fun _ _ f => ⟨{0}, by simp [degreeZero]⟩
  d_sq := by intros; rfl
  d_degree := by intros; simp
  id_degree := by intros; simp [degreeZero]
  id_closed := by intros; rfl
  id_comp := by intros; exact one_mul _
  comp_id := by intros; exact mul_one _
  assoc := by intros; exact mul_assoc _ _ _
  comp_degree := by
    intro X Y Z n m f g hf hg
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · simp [degreeZero, hn, hm]
      · have h : g = 0 := by simpa [degreeZero, hm, eq_comm] using hg
        simp [h]
    · have h : f = 0 := by simpa [degreeZero, hn, eq_comm] using hf
      simp [h]
  leibniz := by intros; simp

private def killed (n : ℕ) (X : Dg) : Prop :=
  ∃ x : X.Obj, X.Boundary 0 (n • X.ident x)

private theorem map_boundary {X Y : Dg} (F : X ⟶ Y) {x y : X.Obj}
    {n : ℤ} {a : X.Hom x y} (ha : X.Boundary n a) :
    Y.Boundary n (F.hom x y a) := by
  obtain ⟨t, ht, hdt⟩ := ha
  refine ⟨F.hom x y t, ?_, ?_⟩
  · rw [← F.map_proj, ht]
  · rw [← F.map_d, hdt]

private theorem killed_map (n : ℕ) {X Y : Dg} (F : X ⟶ Y) :
    killed n X → killed n Y := by
  rintro ⟨x, hx⟩
  refine ⟨F.obj x, ?_⟩
  simpa only [map_nsmul, F.map_id] using map_boundary F hx

private theorem killed_transfer (n : ℕ) {D : Dg} {x y : D.Obj}
    {f : D.Hom x y} {g : D.Hom y x} (hf : D.Cycle 0 f) (hg : D.Cycle 0 g)
    (hfg : D.Boundary 0 (D.comp x y x f g - D.ident x))
    (hy : D.Boundary 0 (n • D.ident y)) : D.Boundary 0 (n • D.ident x) := by
  obtain ⟨s, hs, hds⟩ := hy
  obtain ⟨t, ht, hdt⟩ := hfg
  have hs' : D.proj y y (-1) s = s := hs
  have hfs : D.proj x y (-1) (D.comp x y y f s) = D.comp x y y f s := by
    simpa using D.comp_degree x y y 0 (-1) f s hf.1 hs'
  have hfsd : D.d x y (D.comp x y y f s) = n • f := by
    rw [D.leibniz x y y (-1) f s hs', hf.2, hds]
    simp [D.comp_id]
  let u := D.comp x y x (D.comp x y y f s) g
  have hu : D.proj x x (-1) u = u := by
    simpa [u] using D.comp_degree x y x (-1) 0 (D.comp x y y f s) g hfs hg.1
  have hdu : D.d x x u = n • D.comp x y x f g := by
    dsimp [u]
    rw [D.leibniz x y x 0 _ g hg.1, hg.2, hfsd]
    simp
  refine ⟨u - n • t, ?_, ?_⟩
  · rw [map_sub, map_nsmul, ht]
    exact congrArg (fun a => a - n • t) hu
  · rw [map_sub, map_nsmul, hdu, hdt, nsmul_sub]
    abel

private theorem killed_reflect (n : ℕ) {X Y : Dg} (F : X ⟶ Y)
    (hF : quasiEquiv F) : killed n Y → killed n X := by
  rintro ⟨y, hy⟩
  obtain ⟨x, f, g, hf, hg, hfg, _⟩ := hF.2.2 y
  refine ⟨x, hF.1 x x 0 (n • X.ident x) ?_ ?_⟩
  · exact ⟨by rw [map_nsmul, X.id_degree], by rw [map_nsmul, X.id_closed, nsmul_zero]⟩
  · simpa only [map_nsmul, F.map_id] using killed_transfer n hf hg hfg hy

private def killedFunctor (n : ℕ) : Dg ⥤ Prop where
  obj := killed n
  map F := homOfLE (killed_map n F)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem killedInverts (n : ℕ) : quasiEquiv.IsInvertedBy (killedFunctor n) := by
  intro X Y F hF
  exact homOfLE_isIso_of_eq _ (propext ⟨killed_map n F, killed_reflect n F hF⟩)

private noncomputable def killedLoc (n : ℕ) : Hqe ⥤ Prop :=
  Localization.Construction.lift (killedFunctor n) (killedInverts n)

private theorem killed_hqe (n : ℕ) {X Y : Dg} (F : Q.obj X ⟶ Q.obj Y) :
    killed n X → killed n Y := by
  have fac (Z : Dg) : (killedLoc n).obj (Q.obj Z) = killed n Z :=
    congrArg (fun H : Dg ⥤ Prop => H.obj Z)
      (Localization.Construction.fac (killedFunctor n) (killedInverts n))
  change killed n X ≤ killed n Y
  simpa only [fac] using (leOfHom ((killedLoc n).map F))

private theorem killed_zero (n : ℕ) {T : Type} : killed n (zeroHoms T) ↔ Nonempty T := by
  constructor
  · rintro ⟨x, _⟩
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨x, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem killed_zero_scalar {X : Dg} (h : Nonempty X.Obj) : killed 0 X := by
  obtain ⟨x⟩ := h
  exact ⟨x, 0, map_zero _, by rw [map_zero, zero_nsmul]⟩

private def fromEmpty {X Y : Dg} (hX : ¬ Nonempty X.Obj) : X ⟶ Y where
  obj x := (hX ⟨x⟩).elim
  hom x _ := (hX ⟨x⟩).elim
  map_id x := (hX ⟨x⟩).elim
  map_comp x := (hX ⟨x⟩).elim
  map_d x := (hX ⟨x⟩).elim
  map_proj x := (hX ⟨x⟩).elim

private theorem fromEmpty_eq {X Y : Dg} (hX : ¬ Nonempty X.Obj) (f g : X ⟶ Y) : f = g := by
  have h : f.obj = g.obj := funext fun x => (hX ⟨x⟩).elim
  refine DgMap.ext h ?_
  change DgMap X Y at f g
  cases f
  cases g
  cases h
  exact heq_of_eq (funext fun x => (hX ⟨x⟩).elim)

private noncomputable def emptyNat {X : Dg} (hX : ¬ Nonempty X.Obj) :
    (Functor.const Hqe).obj (Q.obj X) ⟶ 𝟭 Hqe :=
  Localization.Construction.natTransExtension
    { app := fun _ => Q.map (fromEmpty hX)
      naturality := by
        intro Y Z f
        change 𝟙 _ ≫ Q.map (fromEmpty hX) = Q.map (fromEmpty hX) ≫ Q.map f
        rw [Category.id_comp, ← Q.map_comp, fromEmpty_eq hX (fromEmpty hX) (fromEmpty hX ≫ f)] }

private theorem emptyNat_self {X : Dg} (hX : ¬ Nonempty X.Obj) :
    (emptyNat hX).app (Q.obj X) = 𝟙 _ := by
  have h := fromEmpty_eq hX (fromEmpty hX : X ⟶ X) (𝟙 X)
  simp [emptyNat, Localization.Construction.NatTransExtension.app_eq, h]

private theorem emptyHom_unique {X : Dg} (hX : ¬ Nonempty X.Obj) {Y : Hqe}
    (f : Q.obj X ⟶ Y) : (emptyNat hX).app Y = f := by
  simpa [emptyNat_self hX] using (emptyNat hX).naturality f

private theorem tensor_obj (X : Dg) :
    tensorA.obj (Q.obj X) = Q.obj (zeroHoms X.Obj) := by
  rfl

private theorem loc_obj (X : Hqe) : ∃ D : Dg, Q.obj D = X :=
  (Localization.Construction.objEquiv quasiEquiv).surjective X

private theorem repEmpty {B : Dg} (hB : ¬ killed 1 B) :
    IsRHom (Q.obj B) (Q.obj emptyDg) := by
  classical
  have hE (n : ℕ) : ¬ killed n emptyDg := by
    intro h
    obtain ⟨x⟩ := (killed_zero n).mp h
    exact x.elim
  have noToEmpty {D : Dg} (h : Nonempty D.Obj) (f : Q.obj D ⟶ Q.obj emptyDg) : False :=
    hE 0 (killed_hqe 0 f (killed_zero_scalar h))
  have rightSub (X : Hqe) : Subsingleton (X ⟶ Q.obj emptyDg) := by
    obtain ⟨D, rfl⟩ := loc_obj X
    by_cases h : Nonempty D.Obj
    · exact ⟨fun f _ => (noToEmpty h f).elim⟩
    · exact ⟨fun f g => (emptyHom_unique h f).symm.trans (emptyHom_unique h g)⟩
  refine ⟨?_, fun X _ _ _ => (rightSub X).elim _ _⟩
  intro X
  let D := (Localization.Construction.objEquiv quasiEquiv).symm X
  have hD : Q.obj D = X := (Localization.Construction.objEquiv quasiEquiv).apply_symm_apply X
  rw [← hD, tensor_obj]
  by_cases h : Nonempty D.Obj
  · have no (f : Q.obj (zeroHoms D.Obj) ⟶ Q.obj B) : False :=
      hB (killed_hqe 1 f ((killed_zero 1).mpr h))
    letI : Subsingleton (Q.obj (zeroHoms D.Obj) ⟶ Q.obj B) := ⟨fun f _ => (no f).elim⟩
    letI := rightSub (Q.obj D)
    exact equivOfSubsingletonOfSubsingleton (fun f => (no f).elim) (fun f => (noToEmpty h f).elim)
  · have hZero : ¬ Nonempty (zeroHoms D.Obj).Obj := h
    letI : Unique (Q.obj (zeroHoms D.Obj) ⟶ Q.obj B) :=
      ⟨⟨(emptyNat hZero).app _⟩, fun f => (emptyHom_unique hZero f).symm⟩
    letI : Unique (Q.obj D ⟶ Q.obj emptyDg) :=
      ⟨⟨(emptyNat h).app _⟩, fun f => (emptyHom_unique h f).symm⟩
    exact Equiv.ofUnique _ _

private theorem int_not_killed (n : ℕ) (hn : n ≠ 0) : ¬ killed n (oneObject ℤ) := by
  rintro ⟨x, s, _, hs⟩
  change (0 : ℤ) = n • (1 : ℤ) at hs
  exact hn (by exact_mod_cast (by simpa using hs.symm : (n : ℤ) = 0))

private theorem mod_two_not_killed : ¬ killed 1 (oneObject (ZMod 2)) := by
  rintro ⟨x, s, _, hs⟩
  change (0 : ZMod 2) = 1 • (1 : ZMod 2) at hs
  rw [one_nsmul] at hs
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) hs

private theorem mod_two_killed : killed 2 (oneObject (ZMod 2)) := by
  refine ⟨(), 0, map_zero _, ?_⟩
  change (0 : ZMod 2) = 2 • (1 : ZMod 2)
  decide

end OMA.P_mo_254697

open CategoryTheory OMA.S_mo_254697 OMA.P_mo_254697

theorem OMA.solution : type_of% @OMA.S_mo_254697.main := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨x⟩ := (killed_zero 0).mp (killed_hqe 0 e.hom ((killed_zero 0).mpr ⟨()⟩))
    exact x.elim
  · refine ⟨Q.obj (oneObject ℤ), Q.obj (oneObject (ZMod 2)), Q.obj emptyDg, Q.obj emptyDg,
      repEmpty (int_not_killed 1 (by decide)), repEmpty mod_two_not_killed, ⟨Iso.refl _⟩, ?_⟩
    rintro ⟨e⟩
    exact int_not_killed 2 (by decide) (killed_hqe 2 e.inv mod_two_killed)

