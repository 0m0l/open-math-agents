import OMAStatements.S_mo_172414

/-!
Crux. Let F = F₂, Ω be an algebraic closure of F, and K be an algebraic
closure of Ω(t). For every affine F-scheme V, every K-morphism
f : V_K → P¹_K, and every Ω-point x of V whose base change has constant
value [0:1], there exists a finite-dimensional Ω-subspace W of K with
the following property. For every Ω[ε]/(ε²)-point y of V reducing to x,
evaluate f along y after extending Ω to K. The coordinate X₀/X₁ of the
result is ε w for an element w of W.

The test family [1:b t + c] over A² forces every Ω-curve [s:t-a],
for a in Ω, into its closed stage because it contains the generic
point of each curve. Their common value at s = 0 is [0:1], and the
derivatives there are (t-a)⁻¹. Clearing denominators in a finite
relation and evaluating at each pole proves independence over Ω.
-/

namespace OMA.Weil172414

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

open OMA.S_mo_172414

private abbrev Aff (S : Scheme.{u}) := (affineOver S).FullSubcategory

private noncomputable def stageCocone {S : Scheme.{u}} {J : Type (u + 1)} [Category.{u} J]
    (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) : Cocone (X ⋙ affinePoints S) where
  pt := F
  ι := (colimit.cocone _).ι ≫ (Functor.const _).map e.hom

private noncomputable def stageValue {S : Scheme.{u}} {J : Type (u + 1)} [Category.{u} J]
    (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) {T : Aff S} {i : J}
    (a : T.obj ⟶ X.obj i) : F.obj (op T) :=
  ((stageCocone X e).ι.app i).app (op T) (ULift.up a)

private theorem stageValue_naturality {S : Scheme.{u}} {J : Type (u + 1)} [Category.{u} J]
    (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) {T U : Aff S} {i : J}
    (f : U ⟶ T) (a : T.obj ⟶ X.obj i) :
    F.map f.op (stageValue X e a) = stageValue X e (f.hom ≫ a) := by
  let x : ((X ⋙ affinePoints S).obj i).obj (op T) := ULift.up a
  exact (congrArg (fun g : ((X ⋙ affinePoints S).obj i).obj (op T) ⟶ F.obj (op U) => g x)
    (((stageCocone X e).ι.app i).naturality f.op)).symm

private noncomputable def stageIsColimit {S : Scheme.{u}} {J : Type (u + 1)}
    [Category.{u} J] (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) (T : Aff S) :
    IsColimit (((evaluation _ _).obj (op T)).mapCocone (stageCocone X e)) := by
  let E := (evaluation (Aff S)ᵒᵖ (Type (u + 1))).obj (op T)
  apply isColimitOfPreserves E
  exact IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext e (by simp [stageCocone]))

private theorem stageValue_surjective {S : Scheme.{u}} {J : Type (u + 1)}
    [Category.{u} J] (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) {T : Aff S} (x : F.obj (op T)) :
    ∃ (i : J) (a : T.obj ⟶ X.obj i), stageValue X e a = x := by
  obtain ⟨i, ⟨a⟩, h⟩ := Types.jointly_surjective_of_isColimit (stageIsColimit X e T) x
  exact ⟨i, a, h⟩

private theorem stageValue_eq {S : Scheme.{u}} {J : Type (u + 1)}
    [Category.{u} J] [IsFiltered J] (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) {T : Aff S} {i j : J}
    (a : T.obj ⟶ X.obj i) (b : T.obj ⟶ X.obj j)
    (h : stageValue X e a = stageValue X e b) :
    ∃ (l : J) (f : i ⟶ l) (g : j ⟶ l), a ≫ X.map f = b ≫ X.map g := by
  obtain ⟨l, f, g, w⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _ (stageIsColimit X e T)
      (xi := ULift.up a) (xj := ULift.up b)).mp h
  exact ⟨l, f, g, congrArg ULift.down w⟩

private theorem stageValue_injective {S : Scheme.{u}} {J : Type (u + 1)}
    [Category.{u} J] [IsFiltered J] (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F)
    (closed : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    {T : Aff S} {i : J} (a b : T.obj ⟶ X.obj i)
    (h : stageValue X e a = stageValue X e b) : a = b := by
  obtain ⟨j, f, w⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (stageIsColimit X e T)
      (ULift.up a) (ULift.up b)).mp h
  haveI := closed f
  apply Over.OverMorphism.ext
  apply (cancel_mono (X.map f).left).mp
  exact congrArg (fun z => (ULift.down z).left) w


private theorem stageValue_transition {S : Scheme.{u}} {J : Type (u + 1)} [Category.{u} J]
    (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F) {T : Aff S} {i j : J}
    (a : T.obj ⟶ X.obj i) (f : i ⟶ j) :
    stageValue X e (a ≫ X.map f) = stageValue X e a := by
  let x : ((X ⋙ affinePoints S).obj i).obj (op T) := ULift.up a
  exact congrArg (fun g : ((X ⋙ affinePoints S).obj i).obj (op T) ⟶ F.obj (op T) => g x)
    (NatTrans.congr_app ((stageCocone X e).w f) (op T))

private theorem factor_closed {S : Scheme.{u}} {U T A B : Over S} [IsReduced T.left]
    (d : U ⟶ T) (a : U ⟶ A) (b : T ⟶ B) (m : A ⟶ B)
    [IsClosedImmersion m.left] (hd : DenseRange d.left) (h : a ≫ m = d ≫ b) :
    ∃ c : T ⟶ A, c ≫ m = b := by
  let q := pullback.fst b.left m.left
  let r := pullback.snd b.left m.left
  haveI : IsClosedImmersion q := by dsimp [q]; infer_instance
  have hr : Set.range d.left ⊆ Set.range q := by
    rintro _ ⟨x, rfl⟩
    let l := pullback.lift d.left a.left (congrArg (fun f => f.left) h.symm)
    refine ⟨l x, ?_⟩
    change (l ≫ q) x = d.left x
    exact congrArg (fun f : U.left ⟶ T.left => f x) (pullback.lift_fst ..)
  haveI : Surjective q := by
    rw [surjective_iff]
    have hq := q.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hr
    rw [hd.closure_range] at hq
    exact Set.range_eq_univ.mp (Set.univ_subset_iff.mp hq)
  haveI : IsIso q := isIso_of_isClosedImmersion_of_surjective q
  have hc : inv q ≫ r ≫ m.left = b.left := by
    rw [show r ≫ m.left = q ≫ b.left from (pullback.condition (f := b.left) (g := m.left)).symm]
    simp
  refine ⟨Over.homMk (inv q ≫ r) ?_, Over.OverMorphism.ext ?_⟩
  · calc
      (inv q ≫ r) ≫ A.hom = (inv q ≫ r ≫ m.left) ≫ B.hom := by
        rw [← Over.w m]
        simp only [Category.assoc]
      _ = T.hom := by rw [hc, Over.w b]
  · simpa only [Over.comp_left, Over.homMk_left, Category.assoc] using hc

private theorem stageValue_of_dense {S : Scheme.{u}} {J : Type (u + 1)}
    [Category.{u} J] [IsFiltered J] (X : J ⥤ Over S) {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)}
    (e : colimit (X ⋙ affinePoints S) ≅ F)
    (closed : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsClosedImmersion (X.map f).left)
    {U T V : Aff S} [IsReduced T.obj.left] {i : J}
    (d : U ⟶ T) (g : U ⟶ V) (a : V.obj ⟶ X.obj i)
    (x : F.obj (op T)) (hd : DenseRange d.hom.left)
    (h : F.map d.op x = F.map g.op (stageValue X e a)) :
    ∃ c : T.obj ⟶ X.obj i, stageValue X e c = x := by
  obtain ⟨j, b, rfl⟩ := stageValue_surjective X e x
  rw [stageValue_naturality, stageValue_naturality] at h
  obtain ⟨l, f, g', w⟩ := stageValue_eq X e (g.hom ≫ a) (d.hom ≫ b) h.symm
  haveI := closed f
  obtain ⟨c, hc⟩ := factor_closed d.hom (g.hom ≫ a) (b ≫ X.map g') (X.map f)
    hd (by simpa only [Category.assoc] using w)
  exact ⟨c, (stageValue_transition X e c f).symm.trans
    ((congrArg (stageValue X e) hc).trans (stageValue_transition X e b g'))⟩


private theorem localize_stage_family {S : Scheme.{u}}
    {F : (Aff S)ᵒᵖ ⥤ Type (u + 1)} (hF : isIndScheme F)
    {U T V D P : Aff S} [IsReduced T.obj.left] {I : Type*} (i₀ : I)
    (gen : U ⟶ T) (g : I → (U ⟶ V)) (tan : D ⟶ T) (red : P ⟶ D)
    (hd : DenseRange gen.hom.left) (hs : Function.Surjective red.hom.left)
    [Subsingleton P.obj.left] (p₀ : P.obj.left)
    (a : F.obj (op V)) (b : I → F.obj (op T))
    (agree : ∀ i, F.map gen.op (b i) = F.map (g i).op a)
    (special : ∀ i, F.map (red ≫ tan).op (b i) = F.map (red ≫ tan).op (b i₀)) :
    ∃ (W : Aff S) (w : F.obj (op W)) (d : I → (D ⟶ W)),
      (∀ i, red ≫ d i = red ≫ d i₀) ∧
        ∀ i, F.map (d i).op w = F.map tan.op (b i) := by
  classical
  obtain ⟨J, _, _, X, closed, ⟨e⟩⟩ := hF
  obtain ⟨k, ak, rfl⟩ := stageValue_surjective X e a
  choose bk hb using fun i => stageValue_of_dense X e closed gen (g i) ak (b i) hd (agree i)
  let t (i : I) := tan.hom ≫ bk i
  have ht (i : I) : red.hom ≫ t i = red.hom ≫ t i₀ := by
    apply stageValue_injective X e closed
    rw [← Category.assoc, ← Category.assoc]
    change stageValue X e ((red ≫ tan).hom ≫ bk i) =
      stageValue X e ((red ≫ tan).hom ≫ bk i₀)
    rw [← stageValue_naturality, ← stageValue_naturality, hb, hb]
    exact special i
  let Z := (X.obj k).left
  obtain ⟨j, y, hy⟩ := Z.affineCover.exists_eq ((red.hom ≫ t i₀).left p₀)
  let v := Z.affineCover.f j
  let W : Aff S := ⟨Over.mk (v ≫ (X.obj k).hom), inferInstanceAs (IsAffine (Z.affineCover.X j))⟩
  let m : W.obj ⟶ X.obj k := Over.homMk v rfl
  have hr (i : I) : Set.range (t i).left ⊆ Set.range v := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', rfl⟩ := hs z
    rw [show z' = p₀ from Subsingleton.elim _ _]
    refine ⟨y, hy.trans ?_⟩
    exact congrArg (fun f : P.obj ⟶ X.obj k => f.left p₀) (ht i).symm
  let d (i : I) : D ⟶ W := ObjectProperty.homMk
    (Over.homMk (IsOpenImmersion.lift v (t i).left (hr i)) (by
      change _ ≫ v ≫ (X.obj k).hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w]))
  have hd' (i : I) : (d i).hom ≫ m = t i :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac v (t i).left (hr i))
  refine ⟨W, stageValue X e m, d, ?_, ?_⟩
  · intro i
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_mono v).mp
    change red.hom.left ≫ (d i).hom.left ≫ v = red.hom.left ≫ (d i₀).hom.left ≫ v
    have heq := congrArg (fun f : P.obj ⟶ X.obj k => f.left) (ht i)
    change red.hom.left ≫ (t i).left = red.hom.left ≫ (t i₀).left at heq
    change red.hom.left ≫ IsOpenImmersion.lift v (t i).left (hr i) ≫ v =
      red.hom.left ≫ IsOpenImmersion.lift v (t i₀).left (hr i₀) ≫ v
    simpa only [IsOpenImmersion.lift_fac] using heq
  · intro i
    rw [stageValue_naturality, hd', ← stageValue_naturality, hb]

section PoleIndependence

open scoped BigOperators
open Polynomial

variable {L K : Type u} [Field L] [Field K] [Algebra L K]

private theorem poles_independent {t : K} (ht : Transcendental L t) :
    LinearIndependent L (fun a : L => (t - algebraMap L K a)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg a ha
  have hne (b : L) : t - algebraMap L K b ≠ 0 := by
    intro h
    have hz : aeval t (X - C b) = 0 := by simpa using h
    exact X_sub_C_ne_zero b (transcendental_iff.mp ht _ hz)
  let p : L[X] := ∑ b ∈ s, C (g b) * ∏ c ∈ s.erase b, (X - C c)
  have hp : aeval t p = 0 := by
    simp only [p, map_sum, map_mul, map_prod, map_sub, aeval_X, aeval_C]
    rw [← mul_zero (∏ c ∈ s, (t - algebraMap L K c)), ← hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Algebra.smul_def, ← Finset.prod_erase_mul s (fun c => t - algebraMap L K c) hb]
    field_simp [hne b]
  have hpa : (evalRingHom a) p = 0 := by rw [transcendental_iff.mp ht _ hp, map_zero]
  simp only [p, map_sum, map_mul, map_prod, map_sub] at hpa
  simp only [coe_evalRingHom, eval_X, eval_C] at hpa
  rw [Finset.sum_eq_single a] at hpa
  · refine (mul_eq_zero.mp hpa).resolve_right ?_
    exact Finset.prod_ne_zero_iff.mpr (fun b hb => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_erase.mp hb).1))
  · intro b hb hba
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩) (sub_self a),
      mul_zero]
  · exact fun h => (h ha).elim

private theorem poles_not_bounded [Infinite L] {t : K} (ht : Transcendental L t)
    (W : Submodule L K) [Module.Finite L W] :
    ¬ ∀ a : L, (t - algebraMap L K a)⁻¹ ∈ W := by
  intro h
  let g : L → W := fun a => ⟨_, h a⟩
  have hg : LinearIndependent L g :=
    LinearIndependent.of_comp W.subtype (poles_independent ht)
  exact (@Infinite.not_finite L ‹Infinite L›) hg.finite


end PoleIndependence

section TangentAlgebra
open scoped TensorProduct
open Algebra.TensorProduct TrivSqZeroExt Polynomial


variable {F L K A : Type u} [Field F] [Field L] [Field K] [CommRing A]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K] [Algebra F A]

private theorem finite_tensor_derivatives {I : Type*} (h : I → K ⊗[F] A →+* DualNumber K)
    (ht : ∀ i c a, ∃ d : L, (h i (c ⊗ₜ[F] a)).snd = d • c) (b : K ⊗[F] A) :
    ∃ W : Submodule L K, W.FG ∧ ∀ i, (h i b).snd ∈ W := by
  induction b using TensorProduct.induction_on with
  | zero =>
    exact ⟨⊥, Submodule.fg_bot, fun i => by simp⟩
  | tmul c a =>
    refine ⟨Submodule.span L {c}, Submodule.fg_span_singleton c, fun i => ?_⟩
    obtain ⟨d, hd⟩ := ht i c a
    rw [hd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  | add b c hb hc =>
    obtain ⟨U, hU, hb⟩ := hb
    obtain ⟨V, hV, hc⟩ := hc
    refine ⟨U ⊔ V, hU.sup hV, fun i => ?_⟩
    rw [map_add, snd_add]
    exact Submodule.add_mem _ ((le_sup_left : U ≤ U ⊔ V) (hb i)) ((le_sup_right : V ≤ U ⊔ V) (hc i))

private theorem finite_fraction_derivatives {I : Type*} (h : I → K ⊗[F] A →+* DualNumber K)
    (ht : ∀ i c a, ∃ d : L, (h i (c ⊗ₜ[F] a)).snd = d • c)
    (b g : K ⊗[F] A) (n : ℕ) (z : I → DualNumber K) (c : K)
    (hc : c ≠ 0) (hg : ∀ i, (h i g).fst = c) (hz : ∀ i, (z i).fst = 0)
    (he : ∀ i, h i b = (h i g)^n * z i) :
    ∃ W : Submodule L K, W.FG ∧ ∀ i, (z i).snd ∈ W := by
  obtain ⟨U, hU, hb⟩ := finite_tensor_derivatives h ht b
  let m : K →ₗ[L] K := (Algebra.lmul L K) ((c^n)⁻¹)
  refine ⟨U.map m, hU.map _, fun i => ⟨(h i b).snd, hb i, ?_⟩⟩
  change (c^n)⁻¹ * (h i b).snd = _
  rw [he i, snd_mul, fst_pow, hg i, hz i]
  simp [smul_eq_mul, mul_assoc, hc]

private theorem unit_sub_tensor (t : K) (ht : Transcendental F t)
    (a : L) (ha : IsIntegral F a) :
    IsUnit (includeLeft (R := F) (S := F) (B := L) t -
      includeRight (R := F) (A := K) a) := by
  let l : K →ₐ[F] K ⊗[F] L := includeLeft
  let r : L →ₐ[F] K ⊗[F] L := includeRight
  let p := minpoly F a
  have hp : p ≠ 0 := minpoly.ne_zero ha
  have hp' : aeval t p ≠ 0 := fun h => hp (transcendental_iff.mp ht _ h)
  have hpa : eval a (p.map (algebraMap F L)) = 0 := by
    rw [Polynomial.eval_map, ← aeval_def]
    exact minpoly.aeval F a
  obtain ⟨q, hq⟩ : X - C a ∣ p.map (algebraMap F L) := by
    have hd := (X_sub_C_dvd_sub_C_eval (a := a) (p := p.map (algebraMap F L)))
    simpa [hpa] using hd
  have he := congrArg (eval₂RingHom r.toRingHom (l t)) hq
  simp only [coe_eval₂RingHom, eval₂_map, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at he
  have hl : eval₂ (r.toRingHom.comp (algebraMap F L)) (l t) p = l (aeval t p) := by
    rw [show r.toRingHom.comp (algebraMap F L) = l.toRingHom.comp (algebraMap F K) by
      ext x; simp]
    exact (hom_eval₂ p (algebraMap F K) l.toRingHom t).symm
  rw [hl] at he
  exact isUnit_of_mul_isUnit_left (he ▸ (IsUnit.map l (isUnit_iff_ne_zero.mpr hp')))


end TangentAlgebra

private noncomputable abbrev sp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

open scoped TensorProduct
open TrivSqZeroExt

section LocalCoordinate

variable {F K A B : Type u} [Field F] [Field K] [CommRing A] [CommRing B]
  [Algebra F K] [Algebra F A]

private theorem local_coordinate_fraction {I : Type*} (i₀ : I)
    {X : Scheme.{u}} (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι]
    (f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ X)
    (h : I → K ⊗[F] A →+* DualNumber K) (z : I → B →+* DualNumber K)
    (hh : ∀ i, (fstHom K K K).toRingHom.comp (h i) = (fstHom K K K).toRingHom.comp (h i₀))
    (hz : ∀ i, sp (h i) ≫ f = sp (z i) ≫ ι) (q : B) :
    ∃ (b g : K ⊗[F] A) (n : ℕ) (c : K), c ≠ 0 ∧
      (∀ i, (h i g).fst = c) ∧ ∀ i, h i b = (h i g)^n * z i q := by
  let x : PrimeSpectrum K := ⊥
  let x' := sp (fstHom K K K).toRingHom x
  let y := sp (h i₀) x'
  let V := f ⁻¹ᵁ ι.opensRange
  have hy : y ∈ V := by
    change f (sp (h i₀) x') ∈ ι.opensRange
    rw [← Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, hgy, hgV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy V.2
  let j := sp (algebraMap (K ⊗[F] A) (Localization.Away g))
  have hr : Set.range (j ≫ f) ⊆ Set.range ι := by
    rintro _ ⟨w, rfl⟩
    change j w ∈ V
    apply hgV
    change j w ∈ PrimeSpectrum.basicOpen g
    rw [← Scheme.Hom.opensRange_localizationAway]
    exact ⟨w, rfl⟩
  let k := IsOpenImmersion.lift ι (j ≫ f) hr
  let φ := (Spec.preimage k).hom
  obtain ⟨⟨b, d⟩, he⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) (φ q)
  obtain ⟨n, hn⟩ := d.property
  have hg₀ : (h i₀ g).fst ≠ 0 := by
    change (h i₀ g).fst ∉ (⊥ : Ideal K) at hgy
    simpa using hgy
  have hg' (i : I) : (h i g).fst = (h i₀ g).fst :=
    congrArg (fun m : K ⊗[F] A →+* K => m g) (hh i)
  refine ⟨b, g, n, (h i₀ g).fst, hg₀, hg', fun i => ?_⟩
  have hi : IsUnit (h i g) := isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_ne_zero.mpr (hg' i ▸ hg₀))
  let l := IsLocalization.Away.lift (S := Localization.Away g) g hi
  have hlj : sp l ≫ j = sp (h i) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp g hi
  have hlk : sp l ≫ k = sp (z i) := by
    apply (cancel_mono ι).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, hlj, hz]
  have hφ : l (φ q) = z i q := by
    rw [← Spec.map_preimage k, ← Spec.map_comp] at hlk
    exact congrArg (fun m : CommRingCat.of B ⟶ CommRingCat.of (DualNumber K) => m.hom q)
      (Spec.map_injective hlk)
  have hs := congrArg l (IsLocalization.mk'_spec' (Localization.Away g) b d)
  change IsLocalization.mk' (Localization.Away g) b d = φ q at he
  rw [he] at hs
  simpa only [map_mul, ← hn, map_pow, l, IsLocalization.Away.lift_eq, hφ] using hs.symm


private theorem finite_chart_derivatives {L : Type u} [Field L] [Algebra L K] [Algebra F L] [IsScalarTower F L K]
    {I : Type*} (i₀ : I)
    {X : Scheme.{u}} (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι]
    (f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ X)
    (h : I → K ⊗[F] A →+* DualNumber K) (z : I → B →+* DualNumber K)
    (ht : ∀ i c a, ∃ d : L, (h i (c ⊗ₜ[F] a)).snd = d • c)
    (hh : ∀ i, (fstHom K K K).toRingHom.comp (h i) = (fstHom K K K).toRingHom.comp (h i₀))
    (hz : ∀ i, sp (h i) ≫ f = sp (z i) ≫ ι) (q : B)
    (hq : ∀ i, (z i q).fst = 0) :
    ∃ W : Submodule L K, W.FG ∧ ∀ i, (z i q).snd ∈ W := by
  obtain ⟨b, g, n, c, hc, hg, he⟩ := local_coordinate_fraction i₀ ι f h z hh hz q
  exact finite_fraction_derivatives (F := F) (L := L) h ht b g n (fun i => z i q) c hc hg hq he

end LocalCoordinate

section Charts

open HomogeneousLocalization MvPolynomial

private abbrev G (K : Type u) [Field K] := homogeneousSubmodule (Fin 2) K

private noncomputable instance grading (K : Type u) [Field K] : GradedAlgebra (G K) := MvPolynomial.gradedAlgebra

variable {K R B : Type u} [Field K] [CommRing R] [CommRing B]

private noncomputable def awayEval (r : K →+* R) (v : Fin 2 → R) (f : MvPolynomial (Fin 2) K)
    (h : IsUnit (eval₂Hom r v f)) : Away (G K) f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f h).comp (algebraMap _ _)

private theorem awayEval_spec (r : K →+* R) (v : Fin 2 → R)
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f ∈ G K d)
    (h : IsUnit (eval₂Hom r v f)) (n : ℕ) (a : MvPolynomial (Fin 2) K)
    (ha : a ∈ G K (n • d)) :
    awayEval r v f h (Away.mk (G K) hf n a ha) * (eval₂Hom r v f)^n = eval₂Hom r v a := by
  let l := IsLocalization.Away.lift (S := Localization.Away f) f h
  have e := IsLocalization.mk'_spec (Localization.Away f) a
    (⟨f^n, ⟨n, rfl⟩⟩ : Submonoid.powers f)
  have e' := congrArg l e
  simpa only [awayEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk', map_mul, IsLocalization.Away.lift_eq, map_pow, l] using e'

private theorem awayEval_naturality (r : K →+* R) (v : Fin 2 → R) (m : R →+* B)
    {f : MvPolynomial (Fin 2) K} (h : IsUnit (eval₂Hom r v f))
    (h' : IsUnit (eval₂Hom (m.comp r) (m ∘ v) f)) :
    m.comp (awayEval r v f h) = awayEval (m.comp r) (m ∘ v) f h' := by
  unfold awayEval
  rw [← RingHom.comp_assoc]
  congr 1
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  simp only [RingHom.comp_assoc, IsLocalization.Away.lift_comp]
  ext i
  · simp
  · simp

private theorem eval_scaled (r : K →+* R) (v : Fin 2 → R) (c : R)
    {d : ℕ} {p : MvPolynomial (Fin 2) K} (hp : p.IsHomogeneous d) :
    eval₂Hom r (fun i => c * v i) p = c^d * eval₂Hom r v p := by
  classical
  change eval₂ r (fun i => c * v i) p = c^d * eval₂ r v p
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ b.support, b i = d := by
    simpa [IsHomogeneous, IsWeightedHomogeneous, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul, mul_one] using hp (mem_support_iff.mp hb)
  rw [hd]
  ring

private theorem awayEval_scaled (r : K →+* R) (v : Fin 2 → R) (c : R)
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f ∈ G K d)
    (h : IsUnit (eval₂Hom r v f)) (h' : IsUnit (eval₂Hom r (fun i => c * v i) f))
    (hc : IsUnit c) :
    awayEval r (fun i => c * v i) f h' = awayEval r v f h := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (G K) hf z
  apply (h'.pow n).mul_right_cancel
  rw [awayEval_spec, eval_scaled r v c ha, eval_scaled r v c hf, mul_pow, ← pow_mul]
  rw [show d*n = n • d by simp [mul_comm]]
  rw [mul_left_comm, awayEval_spec]

private theorem awayEval_transition (r : K →+* R) (v : Fin 2 → R)
    {f g : MvPolynomial (Fin 2) K} {d e : ℕ} (hf : f ∈ G K d) (hg : g ∈ G K e)
    (h : IsUnit (eval₂Hom r v f)) (h' : IsUnit (eval₂Hom r v (f*g))) :
    (awayEval r v (f*g) h').comp (awayMap (G K) hg (rfl : f*g = f*g)) =
      awayEval r v f h := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (G K) hf z
  apply (h'.pow n).mul_right_cancel
  simp only [RingHom.comp_apply, awayMap_mk]
  rw [awayEval_spec]
  simp only [map_mul, map_pow, mul_pow, ← mul_assoc, awayEval_spec]

private noncomputable def chart (r : K →+* R) (v : Fin 2 → R)
    (f : MvPolynomial (Fin 2) K) {d : ℕ} (hf : f ∈ G K d) (hp : 0 < d)
    (hu : IsUnit (eval₂Hom r v f)) : Spec (CommRingCat.of R) ⟶ Proj (G K) :=
  Spec.map (CommRingCat.ofHom (awayEval r v f hu)) ≫ Proj.awayι (G K) f hf hp

private theorem chart_transition (r : K →+* R) (v : Fin 2 → R)
    {f g : MvPolynomial (Fin 2) K} {d e : ℕ} (hf : f ∈ G K d) (hg : g ∈ G K e)
    (hd : 0 < d) (he : 0 < e) (h : IsUnit (eval₂Hom r v f))
    (h' : IsUnit (eval₂Hom r v (f*g))) :
    chart r v f hf hd h =
      chart r v (f*g) (SetLike.mul_mem_graded hf hg) (by omega) h' := by
  let t := Proj.SpecMap_awayMap_awayι (𝒜 := G K) hf hd hg (rfl : f*g = f*g)
  unfold chart
  rw [← t, ← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι (G K) f hf hd)
    (awayEval_transition r v hf hg h h').symm

private theorem chart_over (r : K →+* R) (v : Fin 2 → R)
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f ∈ G K d) (hd : 0 < d)
    (h : IsUnit (eval₂Hom r v f)) :
    chart r v f hf hd h ≫ (OMA.S_mo_172414.projectiveLine K).hom =
      Spec.map (CommRingCat.ofHom r) := by
  change _ ≫ (Proj.toSpecZero (G K) ≫ _) = _
  rw [chart, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext k
  change _ = r k
  have hk : C k ∈ G K 0 := isHomogeneous_C _ _
  have e := awayEval_spec r v hf h 0 (C k) (by simpa using hk)
  simp only [pow_zero, mul_one, eval₂Hom_C] at e
  have hk' : (GradedRing.projZeroRingHom' (G K)) (C k) = ⟨C k, hk⟩ :=
    GradedRing.projZeroRingHom'_apply_coe (G K) ⟨C k, hk⟩
  change awayEval r v f h (fromZeroRingHom (G K) _ (GradedRing.projZeroRingHom' (G K) (C k))) = _
  rw [hk']
  exact e

private theorem chart_naturality (r : K →+* R) (v : Fin 2 → R) (m : R →+* B)
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f ∈ G K d) (hd : 0 < d)
    (h : IsUnit (eval₂Hom r v f)) (h' : IsUnit (eval₂Hom (m.comp r) (m ∘ v) f)) :
    Spec.map (CommRingCat.ofHom m) ≫ chart r v f hf hd h =
      chart (m.comp r) (m ∘ v) f hf hd h' := by
  simp only [chart, ← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι (G K) f hf hd)
    (awayEval_naturality r v m h h')

private theorem chart_scaled (r : K →+* R) (v : Fin 2 → R) (c : R)
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f ∈ G K d) (hd : 0 < d)
    (h : IsUnit (eval₂Hom r v f)) (h' : IsUnit (eval₂Hom r (fun i => c * v i) f))
    (hc : IsUnit c) :
    chart r (fun i => c * v i) f hf hd h' = chart r v f hf hd h := by
  simp only [chart]
  rw [awayEval_scaled r v c hf h h' hc]

end Charts

section AffineTests

variable {F K A B : Type u} [CommRing F] [CommRing K] [CommRing A] [CommRing B]
  [Algebra F K] [Algebra F A] [Algebra F B]

private noncomputable abbrev test (F : Type u) (A : Type u) [CommRing F] [CommRing A] [Algebra F A] :
    Aff (Spec (CommRingCat.of F)) :=
  ⟨Over.mk (sp (algebraMap F A)), inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))⟩

private noncomputable def testMap (g : A →ₐ[F] B) : test F B ⟶ test F A :=
  ObjectProperty.homMk (Over.homMk (sp g.toRingHom) (by
    change sp g.toRingHom ≫ sp (algebraMap F A) = sp (algebraMap F B)
    rw [← Spec.map_comp]
    exact congrArg sp (RingHom.ext g.commutes)))

private noncomputable def testBase (F : Type u) (K A : Type u) [CommRing F] [CommRing K]
    [CommRing A] [Algebra F K] [Algebra F A] :
    ((Over.pullback (sp (algebraMap F K))).obj (test F A).obj).left ≅
      Spec (CommRingCat.of (K ⊗[F] A)) :=
  (pullbackSymmetry _ _) ≪≫ pullbackSpecIso F K A

private theorem testBase_inv_snd :
    (testBase F K A).inv ≫
      pullback.snd (test F A).obj.hom (sp (algebraMap F K)) =
      sp (algebraMap K (K ⊗[F] A)) := by
  change (pullbackSpecIso F K A).inv ≫ (pullbackSymmetry _ _).inv ≫ pullback.snd _ _ = _
  rw [pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']

private theorem testBase_inv_fst :
    (testBase F K A).inv ≫
      pullback.fst (test F A).obj.hom (sp (algebraMap F K)) =
      sp (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := A)).toRingHom := by
  change (pullbackSpecIso F K A).inv ≫ (pullbackSymmetry _ _).inv ≫ pullback.fst _ _ = _
  rw [pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl

private theorem testBase_naturality (g : A →ₐ[F] B) :
    (testBase F K B).inv ≫ ((Over.pullback (sp (algebraMap F K))).map (testMap g).hom).left =
      sp (Algebra.TensorProduct.map (AlgHom.id F K) g).toRingHom ≫ (testBase F K A).inv := by
  apply pullback.hom_ext
  · have hfst (C : Type u) [CommRing C] [Algebra F C] :=
      testBase_inv_fst (F := F) (K := K) (A := C)
    change _ ≫ pullback.fst (test F A).obj.hom (sp (algebraMap F K)) = _
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst, hfst]
    rw [← Category.assoc, hfst]
    change sp (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := B)).toRingHom ≫
      sp g.toRingHom = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    simp [Algebra.TensorProduct.includeRight_apply]
  · change _ ≫ pullback.snd (test F A).obj.hom (sp (algebraMap F K)) = _
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd]
    change (testBase F K B).inv ≫ pullback.snd (test F B).obj.hom (sp (algebraMap F K)) =
      sp (Algebra.TensorProduct.map (AlgHom.id F K) g).toRingHom ≫
        (testBase F K A).inv ≫ pullback.snd (test F A).obj.hom (sp (algebraMap F K))
    rw [testBase_inv_snd, show (testBase F K A).inv ≫ pullback.snd (test F A).obj.hom (sp (algebraMap F K)) = sp (algebraMap K (K ⊗[F] A)) from testBase_inv_snd, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    simp [Algebra.TensorProduct.algebraMap_apply]

private noncomputable def point {P : Over (Spec (CommRingCat.of K))}
    (f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ P.left)
    (hf : f ≫ P.hom = sp (algebraMap K (K ⊗[F] A))) :
    (weilRestriction (sp (algebraMap F K)) P).obj (op (test F A)) :=
  ULift.up (Over.homMk ((testBase F K A).hom ≫ f) (by
    rw [Category.assoc, hf, ← testBase_inv_snd, Iso.hom_inv_id_assoc]
    rfl))

private theorem point_naturality {P : Over (Spec (CommRingCat.of K))}
    (f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ P.left)
    (hf : f ≫ P.hom = sp (algebraMap K (K ⊗[F] A)))
    (g : A →ₐ[F] B) :
    ((testBase F K B).inv ≫
      (((weilRestriction (sp (algebraMap F K)) P).map (testMap g).op (point f hf)).down).left) =
    sp (Algebra.TensorProduct.map (AlgHom.id F K) g).toRingHom ≫ f := by
  change (testBase F K B).inv ≫
    ((Over.pullback (sp (algebraMap F K))).map (testMap g).hom).left ≫
    (testBase F K A).hom ≫ f = _
  rw [← Category.assoc, testBase_naturality, Category.assoc, Iso.inv_hom_id_assoc]

private theorem test_point_ext {P : Over (Spec (CommRingCat.of K))}
    {f g : (weilRestriction (sp (algebraMap F K)) P).obj (op (test F A))}
    (h : (testBase F K A).inv ≫ f.down.left = (testBase F K A).inv ≫ g.down.left) :
    f = g := by
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact (cancel_epi (testBase F K A).inv).mp h

end AffineTests


section Families

open Algebra.TensorProduct
open scoped TensorProduct Polynomial

variable {F L K : Type u} [Field F] [Field L] [Field K]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

private abbrev bc {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (g : A →ₐ[F] B) : (K ⊗[F] A) →ₐ[F] (K ⊗[F] B) :=
  Algebra.TensorProduct.map (AlgHom.id F K) g

private abbrev con {A : Type u} [CommRing A] [Algebra F A] : K →+* K ⊗[F] A :=
  algebraMap K _

private abbrev par {A : Type u} [CommRing A] [Algebra F A] : A →ₐ[F] K ⊗[F] A :=
  includeRight

private noncomputable def pair {R : Type u} (x y : R) : Fin 2 → R := ![x, y]

private noncomputable def planeChart (t : K) :
    Spec (CommRingCat.of (K ⊗[F] MvPolynomial (Fin 2) F)) ⟶ (projectiveLine K).left :=
  chart con (pair 1 (con t * par (MvPolynomial.X 0) + par (MvPolynomial.X 1)))
    (MvPolynomial.X 0) (d := 1) (MvPolynomial.isHomogeneous_X _ _) (by decide) (by simp [pair])

private noncomputable def curveChart (t : K) (a : L)
    (hu : IsUnit (con (F := F) (A := L) t - par a)) :
    Spec (CommRingCat.of (K ⊗[F] L[X])) ⟶ (projectiveLine K).left :=
  chart con (pair (par Polynomial.X) (con t - par (Polynomial.C a)))
    (MvPolynomial.X 1) (d := 1) (MvPolynomial.isHomogeneous_X _ _) (by decide) (by
      simpa [pair, bc, con, par, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.includeRight_apply] using
        IsUnit.map (bc (K := K) (IsScalarTower.toAlgHom F L L[X])) hu)

private noncomputable def genMap : L[X] →ₐ[F] RatFunc L :=
  IsScalarTower.toAlgHom F L[X] (RatFunc L)

private noncomputable def genPlaneMap (a : L) : MvPolynomial (Fin 2) F →ₐ[F] RatFunc L :=
  MvPolynomial.aeval (pair (RatFunc.X⁻¹) (-(algebraMap L (RatFunc L) a) * RatFunc.X⁻¹))

private noncomputable def tanMap : L[X] →ₐ[F] DualNumber L :=
  (Polynomial.aeval (DualNumber.eps : DualNumber L)).restrictScalars F

private noncomputable def redMap : DualNumber L →ₐ[F] L := TrivSqZeroExt.fstHom F L L

private noncomputable def extendTangent : DualNumber L →ₐ[F] DualNumber K :=
  DualNumber.lift ⟨(IsScalarTower.toAlgHom F L (DualNumber K), DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩

private noncomputable def contract {A : Type u} [CommRing A] [Algebra F A]
    (q : A →ₐ[F] DualNumber L) : (K ⊗[F] A) →ₐ[F] DualNumber K :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F K (DualNumber K))
    ((extendTangent (F := F)).comp q) (fun _ _ => Commute.all _ _)

private theorem contract_tmul_snd {A : Type u} [CommRing A] [Algebra F A]
    (q : A →ₐ[F] DualNumber L) (c : K) (a : A) :
    (contract q (c ⊗ₜ[F] a)).snd = (q a).snd • c := by
  simp [contract, extendTangent, DualNumber.lift_apply_apply,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, Algebra.smul_def,
    TrivSqZeroExt.algebraMap_eq_inl', MulOpposite.smul_eq_mul_unop, mul_comm]

end Families


section Assembly

open Algebra.TensorProduct HomogeneousLocalization
open scoped Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev F₂ := primeField.{u} 2
private abbrev Ω := AlgebraicClosure F₂.{u}
private abbrev Kₜ := AlgebraicClosure (RatFunc Ω.{u})
private noncomputable def tₜ : Kₜ.{u} := algebraMap (RatFunc Ω.{u}) Kₜ RatFunc.X

private theorem tₜ_trans : Transcendental Ω.{u} tₜ.{u} :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc Ω.{u}) Kₜ).injective).mpr
    RatFunc.transcendental_X

private theorem fieldExtension_eq : fieldExtension 2 Kₜ.{u} = sp (algebraMap F₂.{u} Kₜ.{u}) := by
  apply congrArg sp
  let e : ZMod 2 →+* F₂.{u} := ULift.ringEquiv.symm.toRingHom
  apply RingHom.ext
  intro x
  have h := RingHom.ext_zmod
    (((algebraMap (ZMod 2) Kₜ.{u}).comp ULift.ringEquiv.toRingHom).comp e)
    ((algebraMap F₂.{u} Kₜ.{u}).comp e)
  exact congrArg (fun m : ZMod 2 →+* Kₜ.{u} => m x.down) h

variable {F L K A B : Type u} [Field F] [Field L] [Field K] [CommRing A] [CommRing B]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K] [Algebra F A] [Algebra F B]

private theorem gen_dense :
    DenseRange (testMap (genMap (F := F) (L := L))).hom.left := by
  change DenseRange (PrimeSpectrum.comap (genMap (F := F) (L := L)).toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  change RingHom.ker (algebraMap L[X] (RatFunc L)) ≤ nilradical L[X]
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective L[X] (RatFunc L))]
  exact bot_le

private theorem red_surj :
    Function.Surjective (testMap (redMap (F := F) (L := L))).hom.left := by
  change Function.Surjective (PrimeSpectrum.comap (redMap (F := F) (L := L)).toRingHom)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _]
  · apply Set.eq_univ_of_forall
    intro p
    rw [PrimeSpectrum.mem_zeroLocus]
    intro d hd
    have hd' : d.fst = 0 := hd
    have hs : d ^ 2 = 0 := by
      ext <;> simp [pow_two, fst_mul, snd_mul, hd']
    exact p.isPrime.mem_of_pow_mem 2 (hs ▸ p.asIdeal.zero_mem)
  · exact fun l => ⟨algebraMap L (DualNumber L) l, rfl⟩

private noncomputable def value {P : Over (Spec (CommRingCat.of K))}
    (w : (weilRestriction (sp (algebraMap F K)) P).obj (op (test F A))) :=
  (testBase F K A).inv ≫ w.down.left

private theorem value_point {P : Over (Spec (CommRingCat.of K))}
    (f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ P.left)
    (hf : f ≫ P.hom = sp (algebraMap K (K ⊗[F] A))) :
    value (point f hf) = f := by
  change (testBase F K A).inv ≫ (testBase F K A).hom ≫ f = f
  rw [Iso.inv_hom_id_assoc]

private theorem value_naturality {P : Over (Spec (CommRingCat.of K))}
    (g : A →ₐ[F] B)
    (w : (weilRestriction (sp (algebraMap F K)) P).obj (op (test F A))) :
    value ((weilRestriction (sp (algebraMap F K)) P).map (testMap g).op w) =
      sp (bc (K := K) g).toRingHom ≫ value w := by
  change (testBase F K B).inv ≫
    ((Over.pullback (sp (algebraMap F K))).map (testMap g).hom).left ≫ w.down.left = _
  rw [← Category.assoc, testBase_naturality, Category.assoc]
  rfl

end Assembly


section FamilyIdentities

open HomogeneousLocalization Algebra.TensorProduct
open scoped Polynomial

variable {F L K R S : Type u} [Field F] [Field L] [Field K] [CommRing R] [CommRing S]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

private noncomputable def chartX (r : K →+* R) (v : Fin 2 → R) (i : Fin 2)
    (h : IsUnit (v i)) : Spec (CommRingCat.of R) ⟶ (projectiveLine K).left :=
  chart (d := 1) r v (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _) (by decide)
    (by simpa using h)

private theorem chartX_over (r : K →+* R) (v : Fin 2 → R) (i : Fin 2) (h : IsUnit (v i)) :
    chartX r v i h ≫ (projectiveLine K).hom = sp r :=
  chart_over r v _ _ _

private theorem chartX_map (r : K →+* R) (v : Fin 2 → R) (i : Fin 2) (h : IsUnit (v i))
    (m : R →+* S) :
    sp m ≫ chartX r v i h = chartX (m.comp r) (m ∘ v) i (h.map m) :=
  chart_naturality r v m _ _ _ _

private theorem chartX_scale (r : K →+* R) (v : Fin 2 → R) (i : Fin 2) (h : IsUnit (v i))
    (c : R) (hc : IsUnit c) :
    chartX r (fun j => c * v j) i (hc.mul h) = chartX r v i h :=
  chart_scaled r v c _ _ _ _ hc

private theorem chartX_switch (r : K →+* R) (v : Fin 2 → R)
    (h₀ : IsUnit (v 0)) (h₁ : IsUnit (v 1)) :
    chartX r v 0 h₀ = chartX r v 1 h₁ := by
  have h₀₁ := chart_transition r v (f := MvPolynomial.X 0) (g := MvPolynomial.X 1)
    (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_X _ _)
    (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) (by simpa using h₀)
    (by simpa using h₀.mul h₁)
  have h₁₀ := chart_transition r v (f := MvPolynomial.X 1) (g := MvPolynomial.X 0)
    (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_X _ _)
    (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) (by simpa using h₁)
    (by simpa using h₁.mul h₀)
  have hc {f g : MvPolynomial (Fin 2) K} (e : f = g)
      (hf : f ∈ G K 2) (hg : g ∈ G K 2)
      (uf : IsUnit (MvPolynomial.eval₂Hom r v f))
      (ug : IsUnit (MvPolynomial.eval₂Hom r v g)) :
      chart r v f hf (by decide) uf = chart r v g hg (by decide) ug := by
    subst g
    rfl
  exact h₀₁.trans ((hc (mul_comm _ _) _ _ _ _).trans h₁₀.symm)

private theorem bc_con {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (g : A →ₐ[F] B) : (bc (K := K) g).toRingHom.comp (con (A := A)) = con := by
  ext x
  simp [bc, con, Algebra.TensorProduct.algebraMap_apply]

private theorem bc_par {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (g : A →ₐ[F] B) (a : A) : bc (K := K) g (par a) = par (g a) := by
  simp [bc, par, Algebra.TensorProduct.includeRight_apply]

private theorem pair_map (m : R →+* S) (x y : R) : m ∘ pair x y = pair (m x) (m y) := by
  funext j
  fin_cases j <;> rfl

private theorem pair_scale (c x y : R) : (fun j => c * pair x y j) = pair (c*x) (c*y) := by
  funext j
  fin_cases j <;> rfl

end FamilyIdentities


section AffineCoordinates

variable {F A B : Type u} [CommRing F] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]

private theorem affine_iso_test (W : Aff (Spec (CommRingCat.of F))) :
    ∃ (R : CommRingCat.{u}) (_ : Algebra F R), Nonempty (test F R ≅ W) := by
  let X := W.obj.left
  letI : IsAffine X := W.property
  let R := Γ(X, ⊤)
  let base := X.isoSpec.inv ≫ W.obj.hom
  letI : Algebra F R := (Spec.preimage base).hom.toAlgebra
  refine ⟨R, inferInstance, ⟨ObjectProperty.isoMk (affineOver (Spec (CommRingCat.of F))) (Over.isoMk X.isoSpec.symm ?_)⟩⟩
  exact (Spec.map_preimage base).symm

private theorem testMap_surj (f : test F B ⟶ test F A) : ∃ g : A →ₐ[F] B, testMap g = f := by
  let φ := Spec.preimage f.hom.left
  have eq : sp φ.hom ≫ sp (algebraMap F A) = sp (algebraMap F B) := by
    change Spec.map (Spec.preimage f.hom.left) ≫ _ = _
    rw [Spec.map_preimage]
    exact Over.w f.hom
  rw [← Spec.map_comp] at eq
  refine ⟨{ φ.hom with commutes' := fun r => ?_ }, ?_⟩
  · exact congrArg (fun m : CommRingCat.of F ⟶ CommRingCat.of B => m.hom r)
      (Spec.map_injective eq)
  · apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Spec.map_preimage f.hom.left

private theorem testMap_inj : Function.Injective (testMap (F := F) (A := A) (B := B)) := by
  intro g h eq
  ext a
  exact congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of B => m.hom a)
    (Spec.map_injective (congrArg (fun z : test F B ⟶ test F A => z.hom.left) eq))

private theorem testMap_comp {C : Type u} [CommRing C] [Algebra F C]
    (g : A →ₐ[F] B) (h : B →ₐ[F] C) :
    testMap h ≫ testMap g = testMap (h.comp g) := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact (Spec.map_comp _ _).symm

end AffineCoordinates


section ExplicitFamilies

open HomogeneousLocalization Algebra.TensorProduct
open scoped Polynomial

variable {F L K : Type u} [Field F] [Field L] [Field K]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

private theorem chartX_congr {R : Type u} [CommRing R] (i : Fin 2)
    {r r' : K →+* R} {v v' : Fin 2 → R}
    (er : r = r') (ev : v = v') (h : IsUnit (v i)) (h' : IsUnit (v' i)) :
    chartX r v i h = chartX r' v' i h' := by
  subst r' v'
  rfl

private theorem map_chartX_con {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (m : A →ₐ[F] B) (i : Fin 2)
    (x y : K ⊗[F] A) (x' y' : K ⊗[F] B)
    (ex : bc m x = x') (ey : bc m y = y') (h : IsUnit (pair x y i))
    (h' : IsUnit (pair x' y' i)) :
    sp (bc m).toRingHom ≫ chartX con (pair x y) i h =
      chartX con (pair x' y') i h' := by
  rw [chartX_map]
  refine chartX_congr (K := K) i (bc_con m) ?_ _ _
  rw [pair_map]
  exact congrArg₂ pair ex ey

private theorem bc_con_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (m : A →ₐ[F] B) (x : K) :
    bc m (con x) = con x :=
  DFunLike.congr_fun (bc_con (K := K) m) x

private theorem curveUnit (t : K) (a : L)
    (hu : IsUnit (con (F := F) (A := L) t - par a)) :
    IsUnit (pair (par (F := F) (Polynomial.X : L[X])) (con t - par (Polynomial.C a)) 1) := by
  let m := IsScalarTower.toAlgHom F L L[X]
  have h := IsUnit.map (bc (K := K) m) hu
  rw [map_sub, bc_con_apply (K := K) m, bc_par] at h
  exact h

private theorem gen_overlap (t : K) (a : L) (hu : IsUnit (con (F := F) (A := L) t - par a)) :
    sp (bc (K := K) (genMap (F := F) (L := L))).toRingHom ≫ curveChart t a hu =
      sp (bc (K := K) (genPlaneMap (F := F) a)).toRingHom ≫ planeChart t := by
  let s := par (F := F) (K := K) (RatFunc.X : RatFunc L)
  let w := con (F := F) (A := RatFunc L) t - par (algebraMap L (RatFunc L) a)
  let w' := con (F := F) (A := RatFunc L) t * par (RatFunc.X : RatFunc L)⁻¹ +
    par (-(algebraMap L (RatFunc L) a) * (RatFunc.X : RatFunc L)⁻¹)
  have hs : IsUnit s := IsUnit.map par (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)
  have hw : IsUnit w := by
    let m := IsScalarTower.toAlgHom F L (RatFunc L)
    have h := IsUnit.map (bc (K := K) m) hu
    rw [map_sub, bc_con_apply (K := K) m, bc_par] at h
    exact h
  have hm : s * par (RatFunc.X : RatFunc L)⁻¹ = 1 := by
    change par RatFunc.X * par (RatFunc.X : RatFunc L)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  have hw' : s * w' = w := by
    change s * (con t * par (RatFunc.X : RatFunc L)⁻¹ +
      par (-(algebraMap L (RatFunc L) a) * (RatFunc.X : RatFunc L)⁻¹)) =
        con t - par (algebraMap L (RatFunc L) a)
    rw [map_mul, map_neg]
    calc
      _ = (s * par (RatFunc.X : RatFunc L)⁻¹) *
            (con t - par (algebraMap L (RatFunc L) a)) := by ring
      _ = _ := by rw [hm, one_mul]
  have e₀ : sp (bc (K := K) (genMap (F := F) (L := L))).toRingHom ≫ curveChart t a hu =
        chartX con (pair s w) 1 (by simpa [pair] using hw) := by
    refine map_chartX_con _ 1 _ _ s w ?_ ?_ (curveUnit t a hu) _
    · rw [bc_par]
      exact congrArg par RatFunc.algebraMap_X
    · rw [map_sub, bc_con_apply (K := K), bc_par]
      rfl
  have e₁ : sp (bc (K := K) (genPlaneMap (F := F) a)).toRingHom ≫ planeChart t =
        chartX con (pair 1 w') 0 (by simp [pair]) := by
    refine map_chartX_con _ 0 _ _ 1 w' ?_ ?_ (by simp [pair]) _
    · exact map_one _
    · rw [map_add, map_mul, bc_con_apply (K := K), bc_par, bc_par]
      simp [genPlaneMap, pair, w']
  rw [e₀, e₁]
  refine (chartX_switch con (pair s w) (by simpa [pair] using hs) (by simpa [pair] using hw)).symm.trans ?_
  refine (chartX_congr 0 rfl ?_ _ _).trans
    (chartX_scale con (pair 1 w') 0 (by simp [pair]) s hs)
  rw [pair_scale, mul_one, hw']

end ExplicitFamilies

section SpecialFibers

open HomogeneousLocalization Algebra.TensorProduct
open scoped Polynomial

variable {F L K : Type u} [Field F] [Field L] [Field K]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

private theorem special_curve (t : K) (a : L) (hu : IsUnit (con (F := F) (A := L) t - par a)) :
    sp (bc (K := K) ((redMap (F := F) (L := L)).comp tanMap)).toRingHom ≫ curveChart t a hu =
      chartX con (pair 0 (1 : K ⊗[F] L)) 1 (by simp [pair]) := by
  let m := (redMap (F := F) (L := L)).comp tanMap
  let c := con (F := F) (A := L) t - par a
  have h : sp (bc (K := K) m).toRingHom ≫ curveChart t a hu =
      chartX con (pair 0 c) 1 (by simpa [pair, c] using hu) := by
    refine map_chartX_con m 1 _ _ 0 c ?_ ?_ (curveUnit t a hu) _
    · rw [bc_par]
      simp [m, redMap, tanMap, DualNumber.fst_eps]
    · rw [map_sub, bc_con_apply (K := K), bc_par]
      simp [m, c, redMap, tanMap, algebraMap_eq_inl']
  rw [h]
  refine (chartX_congr 1 rfl ?_ _ _).trans
    (chartX_scale con (pair 0 1) 1 (by simp [pair]) c hu)
  rw [pair_scale, mul_zero, mul_one]

private theorem contract_fst {A : Type u} [CommRing A] [Algebra F A]
    (q : A →ₐ[F] DualNumber L) (c : K) (a : A) :
    (contract q (c ⊗ₜ[F] a)).fst = c * algebraMap L K (q a).fst := by
  simp [contract, extendTangent, DualNumber.lift_apply_apply,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.algebraMap_eq_inl']

private theorem contract_reduction {A : Type u} [CommRing A] [Algebra F A]
    (q q' : A →ₐ[F] DualNumber L) (h : redMap.comp q = redMap.comp q') :
    (fstHom K K K).toRingHom.comp (contract (K := K) q).toRingHom =
      (fstHom K K K).toRingHom.comp (contract (K := K) q').toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul c a =>
    change (contract q (c ⊗ₜ[F] a)).fst = (contract q' (c ⊗ₜ[F] a)).fst
    rw [contract_fst, contract_fst]
    exact congrArg (fun v => c * algebraMap L K v) (DFunLike.congr_fun h a)

private theorem contract_naturality {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (q : B →ₐ[F] DualNumber L) (m : A →ₐ[F] B) :
    (contract (K := K) q).toRingHom.comp (bc (K := K) m).toRingHom =
      (contract (K := K) (q.comp m)).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul c a =>
    simp [bc, contract]

private noncomputable abbrev ratioRing (K : Type u) [Field K] :=
  Away (G K) (MvPolynomial.X 1)

private noncomputable def ratio (K : Type u) [Field K] : ratioRing K :=
  Away.mk (G K) (MvPolynomial.isHomogeneous_X _ _) 1 (MvPolynomial.X 0)
    (by simpa using MvPolynomial.isHomogeneous_X K (0 : Fin 2))

private noncomputable def ratioι (K : Type u) [Field K] :
    Spec (CommRingCat.of (ratioRing K)) ⟶ Proj (G K) :=
  Proj.awayι (G K) _ (MvPolynomial.isHomogeneous_X _ _) (Nat.zero_lt_succ 0)

private instance ratioι_open : IsOpenImmersion (ratioι K) := by
  exact Proj.instIsOpenImmersionAwayι (G K) (MvPolynomial.X 1)
    (MvPolynomial.isHomogeneous_X K (1 : Fin 2)) (Nat.zero_lt_succ 0)

private theorem curve_derivative (t : K) (a : L) (hu : IsUnit (con (F := F) (A := L) t - par a)) :
    ∃ z : ratioRing K →+* DualNumber K,
      sp (contract (K := K) (tanMap (F := F) (L := L))).toRingHom ≫ curveChart t a hu =
        sp z ≫ ratioι K ∧ (z (ratio K)).fst = 0 ∧
        (z (ratio K)).snd = (t - algebraMap L K a)⁻¹ := by
  let m := (contract (K := K) (tanMap (F := F) (L := L))).toRingHom
  let v := pair (par (F := F) (K := K) (Polynomial.X : L[X]))
    (con (F := F) (A := L[X]) t - par (Polynomial.C a))
  let f : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  have hu' : IsUnit (MvPolynomial.eval₂Hom (m.comp con) (m ∘ v) f) := by
    simpa only [f, MvPolynomial.eval₂Hom_X', Function.comp_apply] using
      (curveUnit t a hu).map m
  let z := awayEval (m.comp con) (m ∘ v) f hu'
  refine ⟨z, chart_naturality con v m _ _ _ _, ?_⟩
  have e := awayEval_spec (m.comp con) (m ∘ v) (MvPolynomial.isHomogeneous_X K (1 : Fin 2))
    hu' 1 (MvPolynomial.X 0) (by simpa using MvPolynomial.isHomogeneous_X K (0 : Fin 2))
  have e' : z (ratio K) * algebraMap K (DualNumber K) (t - algebraMap L K a) = DualNumber.eps := by
    simpa [z, ratio, f, v, pair, m, contract, con, par,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
      tanMap, extendTangent, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl',
      IsScalarTower.algebraMap_apply L K (DualNumber K)] using e
  have hne : t - algebraMap L K a ≠ 0 := by
    simpa [f, v, pair, m, contract, con, par, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.includeRight_apply, tanMap, extendTangent,
      DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl',
      IsScalarTower.algebraMap_apply L K (DualNumber K), isUnit_iff_isUnit_fst] using hu'
  refine ⟨?_, ?_⟩
  · have hf := congrArg TrivSqZeroExt.fst e'
    simp only [fst_mul, algebraMap_eq_inl', fst_inl, DualNumber.fst_eps] at hf
    exact (mul_eq_zero.mp hf).resolve_right hne
  · have hs : (z (ratio K)).snd * (t - algebraMap L K a) = 1 := by
      simpa only [snd_mul, algebraMap_eq_inl', fst_inl, snd_inl, smul_zero, zero_add,
        MulOpposite.smul_eq_mul_unop, DualNumber.snd_eps, MulOpposite.unop_op,
        Algebra.algebraMap_self_apply] using congrArg TrivSqZeroExt.snd e'
    rw [← one_div]
    exact (eq_div_iff hne).mpr hs

end SpecialFibers

section Finish

open HomogeneousLocalization Algebra.TensorProduct
open scoped Polynomial

variable {F L K : Type u} [Field F] [Field L] [Field K] [Infinite L]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

private theorem families_contradiction
    (hF : isIndScheme (weilRestriction (sp (algebraMap F K)) (projectiveLine K)))
    (t : K) (ht : Transcendental L t)
    (hu : ∀ a : L, IsUnit (con (F := F) (A := L) t - par a)) : False := by
  let P := projectiveLine K
  let Y := weilRestriction (sp (algebraMap F K)) P
  let a := point (planeChart (F := F) t)
    (chart_over _ _ _ _ _)
  let b (i : L) := point (curveChart t i (hu i)) (chart_over _ _ _ _ _)
  have av : value a = planeChart (F := F) t := value_point _ _
  have bv (i : L) : value (b i) = curveChart t i (hu i) := value_point _ _
  let gen := testMap (genMap (F := F) (L := L))
  let g (i : L) := testMap (genPlaneMap (F := F) i)
  let tan := testMap (tanMap (F := F) (L := L))
  let red := testMap (redMap (F := F) (L := L))
  have agree (i : L) : Y.map gen.op (b i) = Y.map (g i).op a := by
    apply test_point_ext
    change value (Y.map gen.op (b i)) = value (Y.map (g i).op a)
    dsimp only [Y, gen, g, P]
    rw [value_naturality, value_naturality, bv, av]
    exact gen_overlap t i (hu i)
  have special (i : L) : Y.map (red ≫ tan).op (b i) = Y.map (red ≫ tan).op (b 0) := by
    change Y.map (red ≫ tan).op (b i) = Y.map (red ≫ tan).op (b 0)
    rw [show red ≫ tan = testMap (redMap.comp tanMap) from testMap_comp _ _]
    apply test_point_ext
    change value (Y.map (testMap (redMap.comp tanMap)).op (b i)) =
      value (Y.map (testMap (redMap.comp tanMap)).op (b 0))
    dsimp only [Y, P]
    rw [value_naturality, value_naturality, bv i, bv 0]
    exact (special_curve t i (hu i)).trans (special_curve t 0 (hu 0)).symm
  letI : IsReduced (test F L[X]).obj.left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of L[X])))
  letI : Subsingleton (test F L).obj.left := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let p₀ : (test F L).obj.left := (⊥ : PrimeSpectrum L)
  obtain ⟨W, w, d, hd, hw⟩ := localize_stage_family hF 0 gen g tan red
    gen_dense red_surj p₀ a b agree special
  obtain ⟨A, _, ⟨e⟩⟩ := affine_iso_test W
  let w' := Y.map e.hom.op w
  choose q hq using fun i => testMap_surj (d i ≫ e.inv)
  have hd' (i : L) : redMap.comp (q i) = redMap.comp (q 0) := by
    apply testMap_inj
    rw [← testMap_comp, ← testMap_comp, hq, hq, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun k => k ≫ e.inv) (hd i)
  have hw' (i : L) : Y.map (testMap (q i)).op w' = Y.map tan.op (b i) := by
    dsimp [w']
    rw [← Functor.map_comp_apply, ← op_comp, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hw i
  let f : Spec (CommRingCat.of (K ⊗[F] A)) ⟶ Proj (G K) := value w'
  let h (i : L) := (contract (K := K) (q i)).toRingHom
  choose z hzi hzf hzs using fun i => curve_derivative t i (hu i)
  have hz (i : L) : sp (h i) ≫ f = sp (z i) ≫ ratioι K := by
    rw [← hzi]
    have e := congrArg value (hw' i)
    rw [value_naturality, value_naturality, bv i] at e
    let c := (contract (K := K) (AlgHom.id F (DualNumber L))).toRingHom
    have hq' : sp (h i) = sp c ≫ sp (bc (K := K) (q i)).toRingHom := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact (contract_naturality (AlgHom.id F (DualNumber L)) (q i)).symm
    have ht' : sp (contract (K := K) (tanMap (F := F) (L := L))).toRingHom =
        sp c ≫ sp (bc (K := K) (tanMap (F := F) (L := L))).toRingHom := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact (contract_naturality (AlgHom.id F (DualNumber L)) tanMap).symm
    rw [hq', ht', Category.assoc, Category.assoc]
    exact congrArg (fun m : Spec (CommRingCat.of (K ⊗[F] DualNumber L)) ⟶ P.left =>
      sp c ≫ m) e
  obtain ⟨M, hM, hm⟩ := finite_chart_derivatives (L := L) (0 : L) (ratioι K) f h z
    (fun i c a => ⟨(q i a).snd, contract_tmul_snd (q i) c a⟩)
    (fun i => contract_reduction (q i) (q 0) (hd' i)) hz (ratio K) hzf
  letI : Module.Finite L M := Module.Finite.of_fg hM
  exact poles_not_bounded ht M (fun i => hzs i ▸ hm i)

end Finish

end OMA.Weil172414

open OMA.Weil172414 OMA.S_mo_172414

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172414.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF := @h 2 inferInstance Kₜ inferInstance inferInstance inferInstance
  rw [fieldExtension_eq] at hF
  have ht := tₜ_trans
  have ht' : Transcendental F₂ tₜ := ht.of_tower_top F₂
  exact families_contradiction hF tₜ ht
    (fun a => unit_sub_tensor tₜ ht' a (Algebra.IsIntegral.isIntegral a))
