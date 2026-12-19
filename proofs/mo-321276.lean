import OMAStatements.S_mo_321276

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped LaurentPolynomial

noncomputable section

/-!
The construction uses Will Sawin's square-zero twist from
https://mathoverflow.net/questions/321276 on the overlap of a Zariski cover.

Glue two copies of `Spec A`, where `A = (𝔽₂[ε]/(ε²))[t,t⁻¹][x]`, along the locus
`x ≠ 0` using the involution `t ↦ t(1 + ε/x)`. The square `t²` glues because
`(1 + ε/x)² = 1`. Every square root of `t²` on a chart differs from `t` by a
multiple of `ε`, and the involution fixes these multiples. Thus the twisted
root has a nonzero coefficient at `x⁻¹`, so it cannot agree with a polynomial
on the other chart.
-/

private abbrev F := ZMod 2
private abbrev D := DualNumber F
private abbrev L := LaurentPolynomial D
private abbrev A := Polynomial L
private abbrev B := LaurentPolynomial L

local instance : CommRing L := inferInstance
local instance : CommRing A := inferInstance
local instance : CommRing B := inferInstance

private def t (R : Type) [CommRing R] (n : ℤ) : (LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T n, LaurentPolynomial.T (-n),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

private lemma t_val (R : Type) [CommRing R] (n : ℤ) :
    (t R n : LaurentPolynomial R) = LaurentPolynomial.T n :=
  rfl

private abbrev eps : D := DualNumber.eps
private def c : D →+* B := LaurentPolynomial.C.comp LaurentPolynomial.C
private abbrev x (n : ℤ) : B := LaurentPolynomial.T n
private abbrev u : B := LaurentPolynomial.C (LaurentPolynomial.T 1)
private abbrev e : B := c eps * x (-1)

private lemma two_zero (R : Type) [CommRing R] [Algebra F R] : (2 : R) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap F R) (show (2 : F) = 0 by decide)

private lemma e_mul_e : e * e = 0 := by
  calc
    e * e = c (eps * eps) * (x (-1) * x (-1)) := by rw [map_mul]; ring
    _ = 0 := by simp

private lemma one_add_e_sq : (1 + e) * (1 + e) = 1 := by
  calc
    _ = 1 + (2 : B) * e + e * e := by ring
    _ = 1 := by rw [two_zero B, e_mul_e]; simp

private def twistUnit : Bˣ :=
  Units.map (LaurentPolynomial.C : L →+* B).toMonoidHom (t D 1) *
    ⟨1 + e, 1 + e, one_add_e_sq, one_add_e_sq⟩

private lemma twistUnit_val : (twistUnit : B) = u * (1 + e) := by
  simp [twistUnit, t_val]

private def twistInner : L →+* B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C) twistUnit

private def twist : B →+* B := LaurentPolynomial.eval₂ twistInner (t L 1)

private lemma eval_T_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Sˣ) : LaurentPolynomial.eval₂ f v (LaurentPolynomial.T 1) = v := by
  simp

private lemma twist_c (d : D) : twist (c d) = c d := by
  simp [twist, twistInner, c]

private lemma twist_x_one : twist (x 1) = x 1 := by
  exact eval_T_one twistInner (t L 1)

private lemma twist_x_neg_one : twist (x (-1)) = x (-1) := by
  rw [twist, show x (-1) = LaurentPolynomial.T (-(1 : ℕ) : ℤ) by rfl,
    LaurentPolynomial.eval₂_T_neg_n, pow_one]
  rfl

private lemma twist_u : twist u = u * (1 + e) := by
  rw [twist, LaurentPolynomial.eval₂_C, twistInner, eval_T_one, twistUnit_val]

private lemma laurent_hom_ext {R S : Type} [CommRing R] [CommRing S]
    {f g : LaurentPolynomial R →+* S}
    (hc : ∀ a, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (ht : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.ringHom_ext <;> simp [LaurentPolynomial.algebraMap_eq_toLaurent, hc, ht]

private lemma twist_involutive : Function.Involutive twist := by
  have hh : twist.comp twist = RingHom.id B := by
    apply laurent_hom_ext
    · intro a
      have h : (twist.comp twist).comp (LaurentPolynomial.C : L →+* B) = LaurentPolynomial.C := by
        apply laurent_hom_ext
        · intro d
          change twist (twist (c d)) = c d
          rw [twist_c, twist_c]
        · change twist (twist u) = u
          rw [twist_u, map_mul, twist_u, map_add, map_one, map_mul, twist_c, twist_x_neg_one,
            mul_assoc, one_add_e_sq, mul_one]
      exact DFunLike.congr_fun h a
    · exact (congrArg twist twist_x_one).trans twist_x_one
  intro a
  exact DFunLike.congr_fun hh a

private def twistEquiv : B ≃+* B :=
  { twist with
    toFun := twist
    invFun := twist
    left_inv := twist_involutive
    right_inv := twist_involutive }

private def root : Aˣ :=
  Units.map (Polynomial.C : L →+* A).toMonoidHom (t D 1)

private lemma root_val : (root : A) = Polynomial.C (LaurentPolynomial.T 1) := by
  exact congrArg Polynomial.C (t_val D 1)

private lemma image_root : Polynomial.toLaurent (root : A) = u := by
  rw [root_val, Polynomial.toLaurent_C]

private lemma twist_image_root_sq :
    twist (Polynomial.toLaurent (root : A)) ^ 2 = Polynomial.toLaurent (root : A) ^ 2 := by
  rw [image_root, twist_u, mul_pow, pow_two (1 + e), one_add_e_sq, mul_one]

private abbrev L₀ := LaurentPolynomial F
private abbrev A₀ := Polynomial L₀

local instance : CommRing L₀ := inferInstance
local instance : CommRing A₀ := inferInstance

private def redL : L →+* L₀ :=
  AddMonoidAlgebra.mapRingHom ℤ (TrivSqZeroExt.fstHom F F F).toRingHom

private def liftL : L₀ →+* L :=
  AddMonoidAlgebra.mapRingHom ℤ (TrivSqZeroExt.inlHom F F)

private def redA : A →+* A₀ := Polynomial.mapRingHom redL
private def liftA : A₀ →+* A := Polynomial.mapRingHom liftL

private lemma redL_monomial (a : D) (n : ℤ) :
    redL (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      LaurentPolynomial.C a.fst * LaurentPolynomial.T n := by
  simp [redL, ← LaurentPolynomial.single_eq_C_mul_T]

private lemma liftL_monomial (a : F) (n : ℤ) :
    liftL (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      LaurentPolynomial.C (TrivSqZeroExt.inl a) * LaurentPolynomial.T n := by
  simp [liftL, ← LaurentPolynomial.single_eq_C_mul_T]

set_option maxRecDepth 1024 in
private lemma splitL (a : L) : ∃ q : L,
    a = liftL (redL a) + LaurentPolynomial.C eps * q := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨q, hq⟩ := ha
    obtain ⟨r, hr⟩ := hb
    refine ⟨q + r, ?_⟩
    rw [map_add, map_add, mul_add]
    nth_rw 1 [hq, hr]
    ring
  | C_mul_T n d =>
    refine ⟨LaurentPolynomial.C (TrivSqZeroExt.inl d.snd) * LaurentPolynomial.T n, ?_⟩
    rw [redL_monomial, liftL_monomial, ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
    congr 2
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        DualNumber.fst_eps, zero_mul, add_zero]
    · simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
        DualNumber.fst_eps, DualNumber.snd_eps, TrivSqZeroExt.fst_inl, mul_zero, one_mul, zero_add]

private abbrev epsA : A := Polynomial.C (LaurentPolynomial.C eps)

private lemma splitA (a : A) : ∃ q : A, a = liftA (redA a) + epsA * q := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨q, hq⟩ := ha
    obtain ⟨r, hr⟩ := hb
    refine ⟨q + r, ?_⟩
    rw [map_add, map_add, mul_add]
    nth_rw 1 [hq, hr]
    ring
  | monomial n d =>
    obtain ⟨q, hq⟩ := splitL d
    refine ⟨Polynomial.monomial n q, ?_⟩
    change _ = ((Polynomial.monomial n d).map redL).map liftL +
      Polynomial.C (LaurentPolynomial.C eps) * Polynomial.monomial n q
    simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial, ← map_add]
    rw [← hq]

-- The involution is the identity modulo ε, so it fixes the ideal generated by ε.
private lemma twist_mul_eps (b : B) : c eps * twist b = c eps * b := by
  let I : Ideal B := Ideal.span {c eps}
  let π := Ideal.Quotient.mk I
  have he : π (c eps) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he' : π e = 0 := by simp [e, he]
  have h : π.comp twist = π := by
    apply laurent_hom_ext
    · intro a
      have hh : (π.comp twist).comp (LaurentPolynomial.C : L →+* B) =
          π.comp LaurentPolynomial.C := by
        apply laurent_hom_ext
        · intro d
          change π (twist (c d)) = π (c d)
          rw [twist_c]
        · change π (twist u) = π u
          rw [twist_u, map_mul, map_add, map_one, he', add_zero, mul_one]
      exact DFunLike.congr_fun hh a
    · exact congrArg π twist_x_one
  have hb : twist b - b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, show π (twist b) = π b from DFunLike.congr_fun h b, sub_self])
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hb
  have hee : c eps * c eps = 0 := by rw [← map_mul]; simp
  have hz : c eps * (twist b - b) = 0 := by rw [hq, ← mul_assoc, hee, zero_mul]
  exact sub_eq_zero.mp (by rwa [mul_sub] at hz)

private lemma polynomial_coeff_neg_one (a : A) : (Polynomial.toLaurent a).coeff (-1) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = -1 at hn
  omega

private lemma twist_root_coeff : (twist (Polynomial.toLaurent (root : A))).coeff (-1) =
    LaurentPolynomial.C eps * LaurentPolynomial.T 1 := by
  rw [image_root, twist_u, mul_add, mul_one]
  rw [show u * e = LaurentPolynomial.C (LaurentPolynomial.C eps * LaurentPolynomial.T 1) * x (-1) by
    rw [mul_comm (LaurentPolynomial.C eps), map_mul, ← mul_assoc]; rfl]
  simp [← LaurentPolynomial.single_eq_C_mul_T, u, x]

set_option maxRecDepth 1024 in
private lemma algebra_obstruction (a b : A) (hb : b ^ 2 = (root : A) ^ 2) :
    Polynomial.toLaurent a ≠ twist (Polynomial.toLaurent b) := by
  have reduce {z : A} (hz : z ^ 2 = (root : A) ^ 2) : redA z = redA (root : A) := by
    let : CharP A₀ 2 := charP_of_injective_algebraMap (algebraMap F A₀).injective 2
    apply (frobenius_inj A₀ 2)
    simpa only [frobenius_def, ← map_pow] using congrArg redA hz
  obtain ⟨q, hq⟩ := splitA b
  obtain ⟨r, hr⟩ := splitA (root : A)
  rw [reduce hb] at hq
  have hdiff : b = (root : A) + epsA * (q - r) := by
    linear_combination hq - hr
  have heA : Polynomial.toLaurent epsA = c eps := Polynomial.toLaurent_C _
  intro hab
  rw [hdiff, map_add, map_mul, heA, map_add, map_mul, twist_c, twist_mul_eps,
    ← heA, ← map_mul] at hab
  have hh := congrArg (fun z : B => z.coeff (-1)) hab
  change (Polynomial.toLaurent a).coeff (-1) =
    (twist (Polynomial.toLaurent (root : A))).coeff (-1) +
      (Polynomial.toLaurent (epsA * (q-r))).coeff (-1) at hh
  rw [polynomial_coeff_neg_one, twist_root_coeff, polynomial_coeff_neg_one, add_zero] at hh
  have hbad : (LaurentPolynomial.C eps * LaurentPolynomial.T 1 : L) ≠ 0 := by
    intro hh'
    have hh'' := congrArg (fun z : L => (z.coeff 1).snd) hh'
    change ((LaurentPolynomial.C eps * LaurentPolynomial.T 1 : L).coeff 1).snd =
      ((0 : L).coeff 1).snd at hh''
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_zero, DualNumber.snd_eps] at hh''
    exact one_ne_zero (show (1 : F) = 0 from hh'')
  exact hbad hh.symm

private abbrev chart : Scheme := Spec (CommRingCat.of A)
private abbrev overlap : Scheme := Spec (CommRingCat.of B)

private def inclRing (i : Bool) : A →+* B :=
  if i then twist.comp Polynomial.toLaurent else Polynomial.toLaurent

private def incl (i : Bool) : overlap ⟶ chart := Spec.map (CommRingCat.ofHom (inclRing i))

private lemma open_twisted {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j : S ≃+* S) (hf : IsOpenImmersion (Spec.map (CommRingCat.ofHom f))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (j.toRingHom.comp f))) := by
  have h := IsOpenImmersion.comp (Spec.map j.toCommRingCatIso.hom)
    (Spec.map (CommRingCat.ofHom f))
  rw [← Spec.map_comp] at h
  exact h

set_option maxHeartbeats 1000000 in
private lemma incl_open (i : Bool) : IsOpenImmersion (incl i) := by
  have h₀ : IsOpenImmersion (incl false) :=
    IsOpenImmersion.of_isLocalization (R := A) (S := B) (Polynomial.X : A)
  cases i
  · exact h₀
  · exact open_twisted (R := A) (S := B) Polynomial.toLaurent twistEquiv h₀

private abbrev diagram : WidePushoutShape Bool ⥤ Scheme :=
  WidePushoutShape.wideSpan overlap (fun _ => chart) incl

private instance diagram_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion (diagram.map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id i => exact (inferInstance : IsOpenImmersion (𝟙 (diagram.obj i)))
  | init i => exact incl_open i

private instance diagram_mono (i : Bool) :
    Mono ((diagram ⋙ Scheme.forget).map (WidePushoutShape.Hom.init i)) := by
  let : IsOpenImmersion (incl i) := incl_open i
  apply (CategoryTheory.mono_iff_injective _).mpr
  exact (incl i).injective

private abbrev glued : Scheme := colimit diagram

private abbrev chartIn (i : Bool) : chart ⟶ glued := colimit.ι diagram (some i)

private lemma glue_condition : incl false ≫ chartIn false = incl true ≫ chartIn true :=
  (WidePushout.arrow_ι incl false).trans (WidePushout.arrow_ι incl true).symm

set_option maxHeartbeats 1000000 in
private lemma jointly_surjective (z : glued) : ∃ (i : Bool) (x : chart), chartIn i x = z := by
  let cover := Scheme.IsLocallyDirected.openCover diagram
  obtain ⟨i, y, hy⟩ := cover.exists_eq z
  change diagram.obj i at y
  change colimit.ι diagram i y = z at hy
  cases i with
  | none =>
    refine ⟨false, incl false y, ?_⟩
    exact (congrArg (fun f : overlap ⟶ glued => f y) (WidePushout.arrow_ι incl false)).trans hy
  | some i => exact ⟨i, y, hy⟩

private def glueMap {Y : Scheme} (f : chart ⟶ Y)
    (h : incl false ≫ f = incl true ≫ f) : glued ⟶ Y :=
  WidePushout.desc (incl false ≫ f) (fun _ => f) (fun i => by cases i; exacts [rfl, h.symm])

private lemma chartIn_glueMap {Y : Scheme} (f : chart ⟶ Y)
    (h : incl false ≫ f = incl true ≫ f) (i : Bool) :
    chartIn i ≫ glueMap f h = f := WidePushout.ι_desc incl _ _ _ i

private def baseChart : chart ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F A))

private lemma base_coherent : incl false ≫ baseChart = incl true ≫ baseChart := by
  rw [incl, incl, baseChart, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact Subsingleton.elim (α := F →+* B) _ _

private def baseGlued : glued ⟶ Spec (CommRingCat.of F) := glueMap baseChart base_coherent

-- The two squares give a global unit by gluing their maps to the multiplicative group.
private abbrev torus : Scheme := Spec (CommRingCat.of (LaurentPolynomial ℤ))

private def squareMap : LaurentPolynomial ℤ →+* A :=
  LaurentPolynomial.eval₂ (Int.castRingHom A) (root ^ 2)

private def squareChart : chart ⟶ torus := Spec.map (CommRingCat.ofHom squareMap)

private lemma square_coherent : incl false ≫ squareChart = incl true ≫ squareChart := by
  rw [incl, incl, squareChart, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change (inclRing false).comp squareMap = (inclRing true).comp squareMap
  apply laurent_hom_ext
  · intro n
    have h : squareMap (LaurentPolynomial.C n) = (n : A) :=
      LaurentPolynomial.eval₂_C _ _ _
    simp only [RingHom.comp_apply, h, map_intCast]
  · have h : squareMap (LaurentPolynomial.T 1) = ((root : A) ^ 2) := eval_T_one _ _
    simp only [RingHom.comp_apply, h, map_pow]
    exact twist_image_root_sq.symm

private def squareGlued : glued ⟶ torus := glueMap squareChart square_coherent

private def readUnit {X Y : Scheme} (f : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

private def affineRead {R : Type} [CommRing R] {X : Scheme}
    (f : Spec (CommRingCat.of R) ⟶ X) : Γ(X, ⊤) →+* R :=
  (f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

private lemma affineRead_SpecMap {R S : Type} [CommRing R] [CommRing S] {Y : Scheme}
    (f : R →+* S) (g : Spec (CommRingCat.of R) ⟶ Y) :
    affineRead (Spec.map (CommRingCat.ofHom f) ≫ g) = f.comp (affineRead g) := by
  rw [affineRead, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  rfl

private def torusUnit : Γ(torus, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv.hom.toMonoidHom (t ℤ 1)

private def globalSquare : Γ(glued, ⊤)ˣ := readUnit squareGlued torusUnit

private def chartRoot : Γ(chart, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toMonoidHom root

private lemma chart_square (i : Bool) : readUnit (chartIn i) globalSquare = chartRoot ^ 2 := by
  apply Units.ext
  change (chartIn i).appTop (squareGlued.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv (LaurentPolynomial.T 1))) =
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (root : A)) ^ 2
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, squareGlued, chartIn_glueMap,
    squareChart, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  let f := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have hs : squareMap (LaurentPolynomial.T 1) = ((root : A) ^ 2) := eval_T_one _ _
  exact (congrArg f hs).trans (map_pow f _ _)

private lemma no_global_root (s : Γ(glued, ⊤)ˣ)
    (hs : readUnit (chartIn true) s ^ 2 = chartRoot ^ 2) : False := by
  have heq : Polynomial.toLaurent (affineRead (chartIn false) (s : Γ(glued, ⊤))) =
      twist (Polynomial.toLaurent (affineRead (chartIn true) (s : Γ(glued, ⊤)))) := by
    have hh := congrArg (fun f : overlap ⟶ glued => affineRead f) glue_condition
    change affineRead (Spec.map (CommRingCat.ofHom (inclRing false)) ≫ chartIn false) =
      affineRead (Spec.map (CommRingCat.ofHom (inclRing true)) ≫ chartIn true) at hh
    rw [affineRead_SpecMap, affineRead_SpecMap] at hh
    exact DFunLike.congr_fun hh _
  apply algebra_obstruction _ _ _ heq
  let f := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
  have hr : f (chartRoot : Γ(chart, ⊤)) = (root : A) := by
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (root : A)) = (root : A)
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  have h := congrArg (fun v : Γ(chart, ⊤)ˣ => f (v : Γ(chart, ⊤))) hs
  change f (((chartIn true).appTop.hom (s : Γ(glued, ⊤))) ^ 2) =
    f ((chartRoot : Γ(chart, ⊤)) ^ 2) at h
  change f ((chartIn true).appTop.hom (s : Γ(glued, ⊤))) ^ 2 = (root : A) ^ 2
  simpa only [map_pow, hr] using h

private abbrev base : Scheme := Spec (CommRingCat.of F)
private abbrev gluedOver : Over base := Over.mk baseGlued
private abbrev chartOver : Over base := Over.mk baseChart

private def chartInOver (i : Bool) : chartOver ⟶ gluedOver :=
  Over.homMk (chartIn i) (chartIn_glueMap baseChart base_coherent i)

set_option maxHeartbeats 1000000 in
private lemma covering :
    Sieve.ofArrows (fun _ : Bool => chartOver) chartInOver ∈
      (Scheme.etaleTopology.over base) gluedOver := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  let cover : glued.Cover (Scheme.precoverage @Etale) :=
    Scheme.Cover.mkOfCovers Bool (fun _ => chart) chartIn jointly_surjective
      (fun i => by
        let : IsOpenImmersion (chartIn i) :=
          (Scheme.IsLocallyDirected.openCover diagram).map_prop (some i)
        infer_instance)
  exact cover.mem_grothendieckTopology

-- Two units have the same class modulo μ₂ exactly when their squares agree.
private lemma classes_eq {R : Type} [CommRing R] (a b : Rˣ) :
    (↑a : Rˣ ⧸ rootsOfUnity 2 R) = ↑b ↔ a ^ 2 = b ^ 2 := by
  rw [QuotientGroup.eq_iff_div_mem, mem_rootsOfUnity, div_pow, div_eq_one]

private lemma readUnit_comp {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : Γ(Z, ⊤)ˣ) : readUnit f (readUnit g s) = readUnit (f ≫ g) s := by
  apply Units.ext
  rfl

private abbrev presheaf := OMA.S_mo_321276.GmModMu F 2

private lemma map_class {X Y : Over base} (f : X ⟶ Y) (s : Γ(Y.left, ⊤)ˣ) :
    presheaf.map f.op (QuotientGroup.mk s) =
      QuotientGroup.mk (readUnit f.left s) := rfl

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321276.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSheaf := h F 2
  have hCharts := hSheaf.isSheafFor (Presieve.ofArrows (fun _ : Bool => chartOver) chartInOver) covering
  have hCompatible : Presieve.Arrows.Compatible presheaf chartInOver
      (fun _ => QuotientGroup.mk chartRoot) := by
    intro i j Z gi gj hcomm
    change presheaf.map gi.op (QuotientGroup.mk chartRoot) =
      presheaf.map gj.op (QuotientGroup.mk chartRoot)
    rw [map_class, map_class]
    apply (classes_eq _ _).mpr
    change readUnit gi.left chartRoot ^ 2 = readUnit gj.left chartRoot ^ 2
    have hh : gi.left ≫ chartIn i = gj.left ≫ chartIn j := congrArg (fun f => f.left) hcomm
    calc
      readUnit gi.left chartRoot ^ 2 = readUnit (gi.left ≫ chartIn i) globalSquare := by
        rw [← map_pow, ← chart_square i, readUnit_comp]
      _ = readUnit (gj.left ≫ chartIn j) globalSquare := by rw [hh]
      _ = readUnit gj.left chartRoot ^ 2 := by rw [← readUnit_comp, chart_square, map_pow]
  obtain ⟨a, ha, -⟩ := (Presieve.isSheafFor_arrows_iff presheaf chartInOver).mp hCharts _ hCompatible
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
  have hs := ha true
  change presheaf.map (chartInOver true).op (QuotientGroup.mk s) =
    QuotientGroup.mk chartRoot at hs
  rw [map_class] at hs
  exact no_global_root s ((classes_eq _ _).mp hs)
