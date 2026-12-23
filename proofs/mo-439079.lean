import OMAStatements.S_mo_439079
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_439079.Aux

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

universe u

theorem oneLeft {S : Scheme.{u}} (G : CommGrp (Over S)) (T : Over S) :
    (1 : T ⟶ G.X).left = T.hom ≫ (unitOver G).left := by
  have h : (1 : T ⟶ G.X) = (Over.homMk T.hom : T ⟶ Over.mk (𝟙 S)) ≫ unitOver G := by
    rw [unitOver, MonObj.comp_one]
  rw [h]
  rfl

theorem multPow {S : Scheme.{u}} (G : CommGrp (Over S)) (T : Over S) (x : T ⟶ G.X) (n : ℕ) :
    x ≫ multiplication G n = x ^ n := by
  rw [multiplication, MonObj.comp_pow, Category.comp_id]

theorem ptor {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S)
    (hUI : UniversallyInjective (G.levels.obj 1).X.hom) (m : ℕ) (L : Type u) [Field L]
    (yL : Spec (.of L) ⟶ S) (x : Over.mk yL ⟶ (G.levels.obj m).X) (hx : x ^ p = 1) : x = 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hk := G.killed 0
    rw [pow_zero] at hk
    rw [← Category.comp_id x]
    have : 𝟙 (G.levels.obj 0).X = multiplication (G.levels.obj 0) 1 := by
      rw [multiplication, pow_one]
    rw [this, hk, MonObj.comp_one]
  have hK := G.kernel (n := 1) (m := m) hm
  rw [pow_one] at hK
  have e1 : x.left ≫ (multiplication (G.levels.obj m) p).left =
      (Over.mk yL).hom ≫ (unitOver (G.levels.obj m)).left := by
    rw [← Over.comp_left, multPow, hx, oneLeft]
  have e2 : (1 : Over.mk yL ⟶ (G.levels.obj m).X).left ≫
      (multiplication (G.levels.obj m) p).left =
      (Over.mk yL).hom ≫ (unitOver (G.levels.obj m)).left := by
    rw [← Over.comp_left, multPow, one_pow, oneLeft]
  have hinj' : ∀ (K : Type u) [Field K], Function.Injective
      (fun g : Spec (.of K) ⟶ (G.levels.obj 1).X.left ↦ g ≫ (G.levels.obj 1).X.hom) :=
    ((tfae_universallyInjective (G.levels.obj 1).X.hom).out 0 1).mp hUI
  have hinj := hinj' L
  have hu : hK.lift _ _ e1 = hK.lift _ _ e2 := by
    apply hinj
    exact (hK.lift_snd _ _ e1).trans (hK.lift_snd _ _ e2).symm
  apply Over.OverMorphism.ext
  rw [← hK.lift_fst _ _ e1, ← hK.lift_fst _ _ e2, hu]

theorem torsTriv {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S)
    (hUI : UniversallyInjective (G.levels.obj 1).X.hom) (m : ℕ) (L : Type u) [Field L]
    (yL : Spec (.of L) ⟶ S) (x : Over.mk yL ⟶ (G.levels.obj m).X) : x = 1 := by
  have hk : x ^ (p ^ m) = 1 := by
    rw [← multPow, G.killed, MonObj.comp_one]
  suffices ∀ k : ℕ, ∀ z : Over.mk yL ⟶ (G.levels.obj m).X, z ^ (p ^ k) = 1 → z = 1 from
    this m x hk
  intro k
  induction k with
  | zero => intro z hz; simpa using hz
  | succ k ih =>
    intro z hz
    apply ih
    apply ptor G hUI m L yL
    rw [← pow_mul, ← pow_succ]
    exact hz


theorem fieldRet {A B : Type u} [Field A] [Field B] (r : A →+* B) (φ1 φ2 : B →+* A)
    (h1 : φ1.comp r = RingHom.id A) (h2 : φ2.comp r = RingHom.id A) : φ1 = φ2 := by
  ext b
  have hb : r (φ1 b) = b := by
    apply φ1.injective
    have := congrArg (fun g : A →+* A => g (φ1 b)) h1
    simpa using this
  have e2 := congrArg (fun g : A →+* A => g (φ1 b)) h2
  simp only [RingHom.comp_apply, RingHom.id_apply, hb] at e2
  exact e2.symm

theorem specRet {K : Type u} [Field K] (z : Scheme.{u}) (x : z) (q : z ⟶ Spec (.of K))
    (φ1 φ2 : z.residueField x ⟶ CommRingCat.of K)
    (h1 : (Spec.map φ1 ≫ z.fromSpecResidueField x) ≫ q = 𝟙 _)
    (h2 : (Spec.map φ2 ≫ z.fromSpecResidueField x) ≫ q = 𝟙 _) : φ1 = φ2 := by
  set r := Spec.preimage (z.fromSpecResidueField x ≫ q) with hr
  have hw : z.fromSpecResidueField x ≫ q = Spec.map r := by rw [hr, Spec.map_preimage]
  rw [Category.assoc, hw, ← Spec.map_comp, ← Spec.map_id] at h1 h2
  have h1' := Spec.map_injective h1
  have h2' := Spec.map_injective h2
  have := fieldRet r.hom φ1.hom φ2.hom (by
    rw [← CommRingCat.hom_comp, h1']; rfl) (by rw [← CommRingCat.hom_comp, h2']; rfl)
  exact CommRingCat.hom_ext this


theorem secUnique {K : Type u} [Field K] (Z : Scheme.{u}) (q : Z ⟶ Spec (.of K))
    (s1 s2 : Spec (.of K) ⟶ Z) (h1 : s1 ≫ q = 𝟙 _) (h2 : s2 ≫ q = 𝟙 _)
    (hpt : s1 (IsLocalRing.closedPoint K) = s2 (IsLocalRing.closedPoint K)) : s1 = s2 := by
  obtain ⟨⟨z1, φ1⟩, hs1⟩ := (Z.SpecToEquivOfField K).symm.surjective s1
  obtain ⟨⟨z2, φ2⟩, hs2⟩ := (Z.SpecToEquivOfField K).symm.surjective s2
  have e1 := congrArg Sigma.fst ((Z.SpecToEquivOfField K).apply_symm_apply ⟨z1, φ1⟩)
  have e2 := congrArg Sigma.fst ((Z.SpecToEquivOfField K).apply_symm_apply ⟨z2, φ2⟩)
  simp only [Scheme.SpecToEquivOfField_apply_fst] at e1 e2
  rw [hs1] at e1
  rw [hs2] at e2
  have hz : z1 = z2 := e1.symm.trans (hpt.trans e2)
  subst hz hs1 hs2
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h1 h2 ⊢
  rw [specRet Z z1 q φ1 φ2 h1 h2]

theorem fwd {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S) (hc : G.IsConnected) :
    UniversallyInjective (G.levels.obj 1).X.hom := by
  have hgc := hc 1
  have hfin := G.finite 1
  apply ((tfae_universallyInjective (G.levels.obj 1).X.hom).out 0 1).mpr
  intro K _ g1 g2 hg
  simp only at hg
  set f := (G.levels.obj 1).X.hom with hf
  set y := g2 ≫ f with hy
  have hZ : ConnectedSpace (↥(pullback f y : Scheme.{u})) :=
    hgc.geometrically_connectedSpace y (pullback.fst f y) (pullback.snd f y)
      (IsPullback.of_hasPullback f y)
  have : IsLocallyArtinian (pullback f y : Scheme.{u}) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd f y)
  let s1 : Spec (.of K) ⟶ pullback f y :=
    pullback.lift g1 (𝟙 (Spec (.of K))) (by rw [hg, Category.id_comp])
  let s2 : Spec (.of K) ⟶ pullback f y :=
    pullback.lift g2 (𝟙 (Spec (.of K))) (by rw [hy, Category.id_comp])
  have hs : s1 = s2 := secUnique _ (pullback.snd f y) s1 s2 (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    (PreconnectedSpace.constant (Y := ↥(pullback f y : Scheme.{u})) hZ.toPreconnectedSpace continuous_id)
  calc g1 = s1 ≫ pullback.fst f y := (pullback.lift_fst _ _ _).symm
    _ = s2 ≫ pullback.fst f y := by rw [hs]
    _ = g2 := pullback.lift_fst _ _ _


theorem bwd {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S)
    (hUI : UniversallyInjective (G.levels.obj 1).X.hom) : G.IsConnected := by
  intro n
  constructor
  intro K _ y Z fst snd h
  have hu : (unitOver (G.levels.obj n)).left ≫ (G.levels.obj n).X.hom = 𝟙 S :=
    Over.w (unitOver (G.levels.obj n))
  let e : Spec (.of K) ⟶ Z := h.lift (y ≫ (unitOver (G.levels.obj n)).left) (𝟙 _)
    (by rw [Category.assoc, hu, Category.comp_id, Category.id_comp])
  obtain ⟨b0⟩ : Nonempty ↥(Spec (.of K)) := ⟨IsLocalRing.closedPoint K⟩
  have hall : ∀ z : Z, z = e b0 := by
    intro z
    obtain ⟨a⟩ : Nonempty ↥(Spec (Z.residueField z)) := ⟨IsLocalRing.closedPoint _⟩
    let t := Z.fromSpecResidueField z
    have ht : t = (t ≫ snd) ≫ e := by
      apply h.hom_ext
      · have hx := torsTriv G hUI n (Z.residueField z) (t ≫ snd ≫ y)
          (Over.homMk (t ≫ fst) (by simp [h.w]))
        have hx' := congrArg Over.Hom.left hx
        rw [oneLeft] at hx'
        simp only [Over.homMk_left, Over.mk_hom] at hx'
        rw [hx', Category.assoc, Category.assoc, Category.assoc, Category.assoc, h.lift_fst]
      · rw [Category.assoc, h.lift_snd, Category.comp_id]
    have h1 : t a = z := Scheme.fromSpecResidueField_apply z a
    rw [← h1, ht, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have : Subsingleton Z := ⟨fun a b => (hall a).trans (hall b).symm⟩
  exact { toPreconnectedSpace := inferInstance, toNonempty := ⟨e b0⟩ }

end OMA.S_mo_439079.Aux

theorem OMA.solution : type_of% @OMA.S_mo_439079.main := by
  intro p _ S G
  exact ⟨OMA.S_mo_439079.Aux.fwd G, OMA.S_mo_439079.Aux.bwd G⟩
