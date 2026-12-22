-- sprint: S143
-- model: gpt-6.2-sol
-- Adapted from factory job fc7540200a6c4a7b8ca267e7ff2c8764.
import OMAStatements.S_mo_140363

open AlgebraicGeometry CategoryTheory
universe u

theorem OMA.mo140363_noPbOfMonoSections {Y X Z W : Scheme.{u}} [Nonempty Z] [Subsingleton Z]
    {i : Y ⟶ X} [Mono i] [Mono i.appTop] (hs : Function.Surjective i)
    (hi : ¬ IsIso i) (x : X ⟶ Z) (j : X ⟶ W) (g : Z ⟶ W) :
    ¬ IsPullback i (i ≫ x) j g := by
  intro hp
  let z : Z := Classical.choice inferInstance
  obtain ⟨V, hV, hz⟩ : ∃ V : W.Opens, IsAffineOpen V ∧ g z ∈ V := by
    have hb : TopologicalSpace.IsTopologicalBasis ((fun U : W.Opens => (U : Set W)) '' W.affineOpens) :=
      W.isBasis_affineOpens
    obtain ⟨_, ⟨V, hV, rfl⟩, hz, _⟩ :=
      hb.exists_subset_of_mem_open (Set.mem_univ (g z)) isOpen_univ
    exact ⟨V, hV, hz⟩
  have hj : Set.range j ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := hs p
    have hc := congrArg (fun h : Y ⟶ W => h q) hp.toCommSq.w
    change j (i q) = g (x (i q)) at hc
    rwa [hc, Subsingleton.elim (x (i q)) z]
  have hx : Set.range (x ≫ g) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨p, rfl⟩
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (x p) z] using (show g z ∈ (V : Set W) from hz)
  let a := IsOpenImmersion.lift V.ι j hj
  let b := IsOpenImmersion.lift V.ι (x ≫ g) hx
  have ha : a ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ V.ι = x ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hc : i ≫ a = i ≫ b := by
    apply (cancel_mono V.ι).mp
    simpa only [Category.assoc, ha, hb] using hp.toCommSq.w
  have happ : a.appTop = b.appTop := by
    apply (cancel_mono i.appTop).mp
    simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop hc
  let : IsAffine V.toScheme := hV
  have hab : a = b := by
    apply (cancel_mono (Scheme.isoSpec V.toScheme).hom).mp
    simp only [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality, happ]
  have hjx : j = x ≫ g := ha.symm.trans (hab ▸ hb)
  have w : 𝟙 X ≫ j = x ≫ g := by simpa only [Category.id_comp] using hjx
  let l := hp.lift (𝟙 X) x w
  have hl : l ≫ i = 𝟙 X := hp.lift_fst (𝟙 X) x w
  apply hi
  exact ⟨⟨l, (cancel_mono i).mp (by simp [Category.assoc, hl]), hl⟩⟩

section
open LaurentPolynomial

theorem mo140363_monomialToLaurent {K : Type u} [CommRing K] (n : ℕ) (a : K) :
    (Polynomial.monomial n a).toLaurent = LaurentPolynomial.C a * T (n : ℤ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp

theorem mo140363_truncPolynomial {K : Type u} [CommRing K] (p : Polynomial K) :
    trunc p.toLaurent = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp [LaurentPolynomial.trunc_C_mul_T]

theorem mo140363_truncTwist {K : Type u} [CommRing K] (p : Polynomial K) :
    trunc (T (-1) * invert p.toLaurent) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq, add_zero]
  | monomial n a =>
    rw [mo140363_monomialToLaurent, map_mul invert, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, mul_left_comm (T (-1)) (LaurentPolynomial.C a),
      ← LaurentPolynomial.T_add, LaurentPolynomial.trunc_C_mul_T, if_neg (by omega)]

theorem mo140363_twistDisjoint {K : Type u} [CommRing K] (p q : Polynomial K)
    (h : p.toLaurent = T (-1) * invert q.toLaurent) : p = 0 ∧ q = 0 := by
  have hp := congrArg trunc h
  rw [mo140363_truncPolynomial, mo140363_truncTwist] at hp
  refine ⟨hp, ?_⟩
  have hq : invert q.toLaurent = 0 := by
    calc
      invert q.toLaurent = T 1 * (T (-1) * invert q.toLaurent) := by
        rw [← mul_assoc, ← LaurentPolynomial.T_add]
        simp
      _ = 0 := by rw [← h, hp, map_zero, mul_zero]
  have hq' := invert.injective (hq.trans (map_zero invert).symm)
  simpa only [mo140363_truncPolynomial, map_zero] using congrArg trunc hq'

end


namespace OMA
open LaurentPolynomial

def thickMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (c : S) :
    TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun x := ⟨f x.fst, c * f x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (by change c * f 0 = 0; simp)
  map_one' := TrivSqZeroExt.ext (map_one f) (by change c * f 0 = 0; simp)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (by
    change c * f (x.snd + y.snd) = c * f x.snd + c * f y.snd
    rw [map_add, mul_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change c * f (x.fst * y.snd + x.snd * y.fst) =
      f x.fst * (c * f y.snd) + (c * f x.snd) * f y.fst
    simp only [map_add, map_mul]
    ring)

theorem thickChartsEq {K : Type u} [CommRing K]
    (x y : TrivSqZeroExt (Polynomial K) (Polynomial K))
    (h : thickMap Polynomial.toLaurent 1 x =
      thickMap (invert.toRingHom.comp Polynomial.toLaurent) (T (-1)) y) :
    x.snd = 0 ∧ y.snd = 0 := by
  apply mo140363_twistDisjoint
  have hh := congrArg TrivSqZeroExt.snd h
  change 1 * x.snd.toLaurent = T (-1) * invert y.snd.toLaurent at hh
  simpa only [one_mul] using hh

end OMA

namespace OMA
open LaurentPolynomial

structure Mo140363TwistedCharts (K : Type u) [CommRing K] {X Y : Scheme.{u}}
    (i : Y ⟶ X) where
  s0 : Γ(X, ⊤) ⟶ CommRingCat.of (TrivSqZeroExt (Polynomial K) (Polynomial K))
  s1 : Γ(X, ⊤) ⟶ CommRingCat.of (TrivSqZeroExt (Polynomial K) (Polynomial K))
  r0 : Γ(Y, ⊤) ⟶ CommRingCat.of (Polynomial K)
  r1 : Γ(Y, ⊤) ⟶ CommRingCat.of (Polynomial K)
  hsep : Function.Injective (fun a : Γ(X, ⊤) => (s0 a, s1 a))
  hcompat : ∀ a : Γ(X, ⊤), thickMap Polynomial.toLaurent 1 (s0 a) =
      thickMap (invert.toRingHom.comp Polynomial.toLaurent) (T (-1)) (s1 a)
  hr0 : ∀ a : Γ(X, ⊤), (s0 a).fst = r0 (i.appTop a)
  hr1 : ∀ a : Γ(X, ⊤), (s1 a).fst = r1 (i.appTop a)

theorem Mo140363TwistedCharts.mono {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    {i : Y ⟶ X} (c : Mo140363TwistedCharts K i) : Mono i.appTop := by
  obtain ⟨s0, s1, r0, r1, hsep, hcompat, hr0, hr1⟩ := c
  apply ConcreteCategory.mono_of_injective
  intro a b hab
  have hz : i.appTop (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨h0, h1⟩ := thickChartsEq _ _ (hcompat (a - b))
  have hs0 : s0 (a - b) = 0 :=
    TrivSqZeroExt.ext (by rw [hr0, hz, map_zero]; rfl) h0
  have hs1 : s1 (a - b) = 0 :=
    TrivSqZeroExt.ext (by rw [hr1, hz, map_zero]; rfl) h1
  apply sub_eq_zero.mp
  apply hsep
  dsimp only
  rw [hs0, hs1, map_zero, map_zero]

end OMA
theorem OMA.mo140363_fieldSpectrum_subsingleton {K : Type u} [Field K] :
    Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstance

namespace OMA

section
variable {A B V : Scheme.{u}} (a : V ⟶ A) (b : V ⟶ B)

def twoChart (A B : Scheme.{u}) (i : ULift.{u} Bool) : Scheme.{u} :=
  if i.down then B else A

def twoLeg (i : ULift.{u} Bool) : V ⟶ twoChart A B i := by
  rcases i with ⟨i⟩
  cases i
  · exact a
  · exact b

instance twoLeg_open [ha : IsOpenImmersion a] [hb : IsOpenImmersion b] (i : ULift.{u} Bool) :
    IsOpenImmersion (twoLeg a b i) := by
  rcases i with ⟨i⟩
  cases i
  · exact ha
  · exact hb

theorem twoNoTriple (i j k : ULift.{u} Bool) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : False := by
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  rcases k with ⟨k⟩
  cases i <;> cases j <;> cases k <;> contradiction

noncomputable abbrev twoPre [IsOpenImmersion a] [IsOpenImmersion b] : GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U := twoChart A B
  V _ _ _ := V
  f i _ _ := twoLeg a b i
  t _ _ _ := 𝟙 V
  t' i j k hij hik hjk := (twoNoTriple i j k hij hik hjk).elim
  t_fac i j k hij hik hjk := (twoNoTriple i j k hij hik hjk).elim
  t_inv _ _ _ := Category.id_comp _
  cocycle i j k hij hik hjk := (twoNoTriple i j k hij hik hjk).elim

noncomputable abbrev twoGluing [IsOpenImmersion a] [IsOpenImmersion b] : Scheme.GlueData.{u} where
  toGlueData := GlueData.ofGlueData' (twoPre a b)
  f_open i j := by
    change IsOpenImmersion ((twoPre a b).f' i j)
    unfold GlueData'.f'
    split
    · infer_instance
    · let : IsOpenImmersion ((twoPre a b).f i j ‹i ≠ j›) := twoLeg_open a b i
      exact IsOpenImmersion.comp _ _

end
end OMA

namespace OMA
open LaurentPolynomial

section
variable (K : Type u) [CommRing K]

abbrev thickA := TrivSqZeroExt (Polynomial K) (Polynomial K)
abbrev thickB := TrivSqZeroExt (LaurentPolynomial K) (LaurentPolynomial K)

noncomputable def thickParam : thickA K := TrivSqZeroExt.inl Polynomial.X

noncomputable def thickFirst : thickA K →+* thickB K := thickMap Polynomial.toLaurent 1

noncomputable instance thickAlgebra : Algebra (thickA K) (thickB K) := (thickFirst K).toAlgebra

theorem thickFirst_param :
    thickFirst K (thickParam K) = TrivSqZeroExt.inl (T 1) := by
  apply TrivSqZeroExt.ext
  · change Polynomial.toLaurent Polynomial.X = T 1
    simp
  · change 1 * Polynomial.toLaurent (0 : Polynomial K) = 0
    simp

theorem thickFirst_inj : Function.Injective (thickFirst K) := by
  intro x y he
  apply TrivSqZeroExt.ext
  · have hh := congrArg TrivSqZeroExt.fst he
    change x.fst.toLaurent = y.fst.toLaurent at hh
    simpa only [mo140363_truncPolynomial] using congrArg trunc hh
  · have hh := congrArg TrivSqZeroExt.snd he
    change 1 * x.snd.toLaurent = 1 * y.snd.toLaurent at hh
    simp only [one_mul] at hh
    simpa only [mo140363_truncPolynomial] using congrArg trunc hh

instance thickAway : IsLocalization.Away (thickParam K) (thickB K) where
  map_units y := by
    obtain ⟨n, hn⟩ := y.2
    change IsUnit (thickFirst K y.1)
    rw [← hn, map_pow, thickFirst_param]
    exact ((LaurentPolynomial.isUnit_T (R := K) 1).map
      (TrivSqZeroExt.inlHom _ _)).pow n
  surj x := by
    obtain ⟨n, p, hp⟩ := exists_T_pow x.fst
    obtain ⟨m, q, hq⟩ := exists_T_pow x.snd
    refine ⟨(⟨p * Polynomial.X ^ m, q * Polynomial.X ^ n⟩,
      ⟨thickParam K ^ (n + m), ⟨n + m, rfl⟩⟩), ?_⟩
    change x * thickFirst K (thickParam K ^ (n + m)) =
      thickFirst K ⟨p * Polynomial.X ^ m, q * Polynomial.X ^ n⟩
    have hpow : (TrivSqZeroExt.inl (T 1) : thickB K) ^ (n + m) =
        TrivSqZeroExt.inl (T 1 ^ (n + m)) :=
      (map_pow (TrivSqZeroExt.inlHom (LaurentPolynomial K) (LaurentPolynomial K)) (T 1) (n + m)).symm
    rw [map_pow, thickFirst_param, hpow]
    apply TrivSqZeroExt.ext
    · change x.fst * T (1 : ℤ) ^ (n + m) = (p * Polynomial.X ^ m).toLaurent
      simp only [map_mul, map_pow, Polynomial.toLaurent_X, hp, pow_add]
      rw [LaurentPolynomial.T_pow, Int.mul_one]
      ac_rfl
    · change x.fst * 0 + x.snd * T (1 : ℤ) ^ (n + m) =
        1 * (q * Polynomial.X ^ n).toLaurent
      simp only [mul_zero, zero_add, one_mul, map_mul, map_pow,
        Polynomial.toLaurent_X, hq, pow_add]
      simp only [LaurentPolynomial.T_pow, Int.mul_one]
      ac_rfl
  exists_of_eq {x y} h := by
    have e : x = y := thickFirst_inj K h
    exact ⟨1, by rw [e]⟩

end
end OMA


namespace OMA
open LaurentPolynomial
section
variable (K : Type u) [CommRing K]

noncomputable def thickTwistHom : thickB K →+* thickB K :=
  thickMap invert.toRingHom (T (-1))

theorem thickTwist_sq : (thickTwistHom K).comp (thickTwistHom K) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · exact LaurentPolynomial.involutive_invert x.fst
  · change T (-1) * invert (T (-1) * invert x.snd) = x.snd
    rw [map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.involutive_invert,
      ← mul_assoc, ← LaurentPolynomial.T_add]
    simp

noncomputable def thickSecond : thickA K →+* thickB K :=
  (thickTwistHom K).comp (thickFirst K)


instance thickFirst_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (thickFirst K))) :=
  IsOpenImmersion.of_isLocalization (thickParam K)

noncomputable def thickTwistIso : CommRingCat.of (thickB K) ≅ CommRingCat.of (thickB K) where
  hom := CommRingCat.ofHom (thickTwistHom K)
  inv := CommRingCat.ofHom (thickTwistHom K)
  hom_inv_id := CommRingCat.hom_ext (thickTwist_sq K)
  inv_hom_id := CommRingCat.hom_ext (thickTwist_sq K)

instance thickSecond_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (thickSecond K))) := by
  change IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (thickFirst K) ≫ (thickTwistIso K).hom))
  rw [Spec.map_comp]
  let : IsIso (Spec.map (thickTwistIso K).hom) := by
    change IsIso (Scheme.Spec.map (thickTwistIso K).hom.op)
    infer_instance
  infer_instance

noncomputable def thickGlue : Scheme.GlueData.{u} :=
  twoGluing (Spec.map (CommRingCat.ofHom (thickFirst K)))
    (Spec.map (CommRingCat.ofHom (thickSecond K)))

noncomputable def thickScheme : Scheme.{u} := (thickGlue K).glued

theorem thickScheme_nonreduced [Nontrivial K] : ¬ AlgebraicGeometry.IsReduced (thickScheme K) := by
  intro h
  have ha : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (thickA K))) :=
    @isReduced_of_isOpenImmersion _ _ ((thickGlue K).ι ⟨false⟩)
      ((thickGlue K).ι_isOpenImmersion _) h
  let : _root_.IsReduced (thickA K) := (affine_isReduced_iff _).mp ha
  have hn : IsNilpotent (TrivSqZeroExt.inr (1 : Polynomial K) : thickA K) :=
    ⟨2, by rw [pow_two]; simp⟩
  have he := hn.eq_zero
  have ho : (1 : Polynomial K) = 0 := congrArg TrivSqZeroExt.snd he
  exact one_ne_zero ho

end
end OMA


open CategoryTheory.Limits
namespace OMA
open LaurentPolynomial

section TwoCharts
variable {A V Y : Scheme.{u}} (a b : V ⟶ A) [IsOpenImmersion a] [IsOpenImmersion b]

lemma twoOverlapObj {i j : ULift.{u} Bool} (h : i ≠ j) : (twoGluing a b).V (i, j) = V := by
  change (GlueData.ofGlueData' (twoPre a b)).V (i, j) = V
  unfold GlueData.ofGlueData'
  dsimp only [twoPre]
  exact if_neg h

lemma twoOverlap_f {i j : ULift.{u} Bool} (h : i ≠ j) :
    (twoGluing a b).f i j = eqToHom (twoOverlapObj a b h) ≫ twoLeg a b i := by
  change (twoPre a b).f' i j = _
  unfold GlueData'.f'
  split
  · contradiction
  · rfl

lemma twoOverlap_t {i j : ULift.{u} Bool} (h : i ≠ j) :
    (twoGluing a b).t i j = eqToHom (twoOverlapObj a b h) ≫ eqToHom (twoOverlapObj a b h.symm).symm := by
  change (GlueData.ofGlueData' (twoPre a b)).t i j = _
  unfold GlueData.ofGlueData'
  dsimp only [twoPre]
  simp only [dif_neg h]
  rw [← Category.assoc, Category.comp_id]
  rfl

lemma cancelOverlapTransport {W₀ W₁ V Z : Scheme.{u}} (p : W₀ = V) (q : W₁ = V) (f : V ⟶ Z) :
    (eqToHom p ≫ eqToHom q.symm) ≫ eqToHom q ≫ f = eqToHom p ≫ f := by
  subst W₀
  subst W₁
  simp

theorem two_overlap : a ≫ (twoGluing a b).ι ⟨false⟩ =
    b ≫ (twoGluing a b).ι ⟨true⟩ := by
  have h : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := by decide
  have e := (twoGluing a b).glue_condition ⟨false⟩ ⟨true⟩
  rw [twoOverlap_t a b h, twoOverlap_f a b h.symm, twoOverlap_f a b h] at e
  let p := twoOverlapObj a b h
  let q := twoOverlapObj a b h.symm
  let i₀ := (twoGluing a b).ι ⟨false⟩
  let i₁ := (twoGluing a b).ι ⟨true⟩
  apply (cancel_epi (eqToHom p)).mp
  calc
    eqToHom p ≫ a ≫ i₀ = (eqToHom p ≫ a) ≫ i₀ := (Category.assoc _ _ _).symm
    _ = (eqToHom p ≫ eqToHom q.symm) ≫ (eqToHom q ≫ b) ≫ i₁ := e.symm
    _ = ((eqToHom p ≫ eqToHom q.symm) ≫ eqToHom q ≫ b) ≫ i₁ := (Category.assoc _ _ _).symm
    _ = (eqToHom p ≫ b) ≫ i₁ := congrArg (fun f => f ≫ i₁) (cancelOverlapTransport p q b)
    _ = eqToHom p ≫ b ≫ i₁ := Category.assoc _ _ _

def twoOut (f₀ f₁ : A ⟶ Y) (i : ULift.{u} Bool) : (twoGluing a b).U i ⟶ Y := by
  rcases i with ⟨i⟩
  cases i
  · exact f₀
  · exact f₁

noncomputable def twoDesc (f₀ f₁ : A ⟶ Y) (h : a ≫ f₀ = b ≫ f₁) :
    (twoGluing a b).glued ⟶ Y := by
  letI : HasMulticoequalizer (twoGluing a b).diagram :=
    Scheme.GlueData.instHasMulticoequalizerDiagram (twoGluing a b)
  exact Multicoequalizer.desc (twoGluing a b).diagram Y (twoOut a b f₀ f₁) (by
    rintro ⟨i, j⟩
    change ULift.{u} Bool at i j
    change (twoGluing a b).f i j ≫ twoOut a b f₀ f₁ i =
      ((twoGluing a b).t i j ≫ (twoGluing a b).f j i) ≫ twoOut a b f₀ f₁ j
    obtain rfl | hij := eq_or_ne i j
    · erw [(twoGluing a b).t_id, Category.id_comp]
    rw [twoOverlap_f a b hij, twoOverlap_t a b hij, twoOverlap_f a b hij.symm]
    have he : twoLeg a b i ≫ twoOut a b f₀ f₁ i = twoLeg a b j ≫ twoOut a b f₀ f₁ j := by
      rcases i with ⟨i⟩
      rcases j with ⟨j⟩
      cases i <;> cases j
      · rfl
      · exact h
      · exact h.symm
      · rfl
    let p := twoOverlapObj a b hij
    let q := twoOverlapObj a b hij.symm
    calc
      (eqToHom p ≫ twoLeg a b i) ≫ twoOut a b f₀ f₁ i = eqToHom p ≫
          twoLeg a b i ≫ twoOut a b f₀ f₁ i := Category.assoc _ _ _
      _ = eqToHom p ≫ twoLeg a b j ≫ twoOut a b f₀ f₁ j := congrArg (fun f => eqToHom p ≫ f) he
      _ = (eqToHom p ≫ twoLeg a b j) ≫ twoOut a b f₀ f₁ j := (Category.assoc _ _ _).symm
      _ = ((eqToHom p ≫ eqToHom q.symm) ≫ eqToHom q ≫ twoLeg a b j) ≫ twoOut a b f₀ f₁ j :=
        congrArg (fun f => f ≫ twoOut a b f₀ f₁ j) (cancelOverlapTransport p q (twoLeg a b j)).symm)


@[simp] theorem twoDesc_ι (f₀ f₁ : A ⟶ Y) (h : a ≫ f₀ = b ≫ f₁)
    (i : ULift.{u} Bool) :
    (twoGluing a b).ι i ≫ twoDesc a b f₀ f₁ h = twoOut a b f₀ f₁ i := by
  letI : HasMulticoequalizer (twoGluing a b).diagram :=
    Scheme.GlueData.instHasMulticoequalizerDiagram (twoGluing a b)
  exact Multicoequalizer.π_desc (twoGluing a b).diagram Y (twoOut a b f₀ f₁) _ i

theorem two_overlap_pb : IsPullback a b ((twoGluing a b).ι ⟨false⟩)
    ((twoGluing a b).ι ⟨true⟩) := by
  have h : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := by decide
  refine ⟨⟨two_overlap a b⟩, ⟨?_⟩⟩
  refine IsLimit.ofIsoLimit ((twoGluing a b).vPullbackConeIsLimit ⟨false⟩ ⟨true⟩)
    (PullbackCone.ext (eqToIso (twoOverlapObj a b h)) ?_ ?_)
  · exact twoOverlap_f a b h
  · change (twoGluing a b).t _ _ ≫ (twoGluing a b).f _ _ = eqToHom (twoOverlapObj a b h) ≫ b
    rw [twoOverlap_t a b h, twoOverlap_f a b h.symm]
    exact cancelOverlapTransport (twoOverlapObj a b h) (twoOverlapObj a b h.symm) b

end TwoCharts

section Reduced
variable (K : Type u) [Field K]

noncomputable def redFirst : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (Polynomial K)) := Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

noncomputable def redTwistIso : CommRingCat.of (LaurentPolynomial K) ≅
    CommRingCat.of (LaurentPolynomial K) where
  hom := CommRingCat.ofHom LaurentPolynomial.invert.toRingHom
  inv := CommRingCat.ofHom LaurentPolynomial.invert.toRingHom
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext LaurentPolynomial.involutive_invert)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext LaurentPolynomial.involutive_invert)

instance redFirst_open : IsOpenImmersion (redFirst K) := by
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial K)

noncomputable def redSecond : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (Polynomial K)) := Spec.map (redTwistIso K).hom ≫ redFirst K

lemma redSecond_eq : redSecond K =
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent)) := by
  rw [redSecond, redFirst, ← Spec.map_comp]
  rfl

instance redTwistMap_iso : IsIso (Spec.map (redTwistIso K).hom) := by
  change IsIso (Scheme.Spec.map (redTwistIso K).hom.op)
  infer_instance

instance redSecond_open : IsOpenImmersion (redSecond K) :=
  IsOpenImmersion.comp (Spec.map (redTwistIso K).hom) (redFirst K)

noncomputable def redGlue : Scheme.GlueData := twoGluing (redFirst K) (redSecond K)
noncomputable def redScheme : Scheme := (redGlue K).glued

noncomputable def chartBase : Spec (CommRingCat.of (Polynomial K)) ⟶
    Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom Polynomial.C)

lemma red_chart_compat : redFirst K ≫ chartBase K = redSecond K ≫ chartBase K := by
  rw [redSecond_eq]
  unfold redFirst chartBase
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext k
  simp [CommRingCat.hom_comp, LaurentPolynomial.invert_C]

noncomputable def redBase : redScheme K ⟶ Spec (CommRingCat.of K) :=
  twoDesc (redFirst K) (redSecond K) (chartBase K) (chartBase K) (red_chart_compat K)

@[simp] theorem redBase_ι (i : ULift.{u} Bool) :
    (redGlue K).ι i ≫ redBase K = twoOut (redFirst K) (redSecond K) (chartBase K) (chartBase K) i :=
  twoDesc_ι _ _ _ _ _ _

instance redReduced : IsReduced (redScheme K) := by
  apply (IsReduced.iff_of_openCover _ (redGlue K).openCover).mpr
  intro i
  rcases i with ⟨i⟩
  cases i <;> exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial K))))

instance redNoetherian : IsNoetherian (redScheme K) := by
  let cov := (redGlue K).openCover
  have : Finite cov.I₀ := inferInstanceAs (Finite (ULift.{u} Bool))
  have (i : cov.I₀) : IsAffine (cov.X i) := by
    rcases i with ⟨i⟩
    cases i <;> exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial K))))
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := cov)).mpr
  intro i
  rcases i with ⟨i⟩
  cases i <;> exact isNoetherianRing_of_ringEquiv (Polynomial K)
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).symm.commRingCatIsoToRingEquiv

instance redSmooth : Smooth (redBase K) := by
  have H : Smooth (chartBase K) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr
    change Polynomial.C.Smooth
    rw [← Polynomial.algebraMap_eq, RingHom.smooth_algebraMap]
    change Algebra.Smooth K (Polynomial K)
    let e := MvPolynomial.uniqueAlgEquiv.{u, 0} K PUnit
    let : Algebra.Smooth K (MvPolynomial PUnit K) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv e
  let cov := (redGlue K).openCover
  have (i : cov.I₀) : IsAffine (cov.X i) := by
    rcases i with ⟨i⟩
    cases i <;> exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial K))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) cov
  intro i
  apply HasRingHomProperty.appTop (P := @Smooth.{u})
  change Smooth ((redGlue K).ι i ≫ redBase K)
  rw [redBase_ι K i]
  rcases i with ⟨i⟩
  cases i <;> exact H

end Reduced
end OMA
namespace OMA
open LaurentPolynomial CategoryTheory.Limits

section Valuative
variable (k : Type u) [Field k]

noncomputable abbrev redChart (b : Bool) : Spec (CommRingCat.of (Polynomial k)) ⟶ redScheme k :=
  match b with
  | false => (redGlue k).ι ⟨false⟩
  | true => (redGlue k).ι ⟨true⟩

instance redChart_open (b : Bool) : IsOpenImmersion (redChart k b) := by
  cases b
  · exact (redGlue k).ι_isOpenImmersion ⟨false⟩
  · exact (redGlue k).ι_isOpenImmersion ⟨true⟩

@[simp] theorem redChart_base (b : Bool) :
    redChart k b ≫ redBase k = chartBase k := by
  cases b
  · exact redBase_ι k ⟨false⟩
  · exact redBase_ι k ⟨true⟩

lemma redChart_cover (x : redScheme k) : ∃ b : Bool, x ∈ (redChart k b).opensRange := by
  obtain ⟨⟨b⟩, p, hp⟩ := (redGlue k).ι_jointly_surjective x
  cases b
  · exact ⟨false, p, hp⟩
  · exact ⟨true, p, hp⟩

lemma spec_poly_ext {R : Type u} [CommRing R] (f g : Polynomial k →+* R)
    (hc : f.comp Polynomial.C = g.comp Polynomial.C) (hX : f Polynomial.X = g Polynomial.X) : f = g := by
  exact Polynomial.ringHom_ext' hc hX

lemma redSwitchFalse {R : Type u} [CommRing R] (c : k →+* R) (a b : R) (hab : a * b = 1)
    : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c a)) ≫ redChart k false =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c b)) ≫ redChart k true := by
  let f : Polynomial k →+* R := Polynomial.eval₂RingHom c a
  have hu : IsUnit (f Polynomial.X) := by
    change IsUnit (Polynomial.eval₂RingHom c a Polynomial.X)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact IsUnit.of_mul_eq_one b hab
  let l : LaurentPolynomial k →+* R := IsLocalization.Away.lift Polynomial.X hu
  have h₀ : l.comp Polynomial.toLaurent = f := by
    apply RingHom.ext
    intro x
    exact IsLocalization.Away.lift_eq _ hu x
  have h₁ : l.comp (invert.toRingHom.comp Polynomial.toLaurent) = Polynomial.eval₂RingHom c b := by
    apply spec_poly_ext
    · rw [Polynomial.eval₂RingHom_comp_C]
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply]
      change l (invert (Polynomial.C x).toLaurent) = c x
      rw [Polynomial.toLaurent_C, invert_C, ← Polynomial.toLaurent_C]
      change (l.comp Polynomial.toLaurent) (Polynomial.C x) = c x
      rw [h₀]; simp [f]
    · change l (invert Polynomial.X.toLaurent) = Polynomial.eval₂RingHom c b Polynomial.X
      rw [Polynomial.toLaurent_X, invert_T, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have ha : l (T 1) = a := by
        rw [← Polynomial.toLaurent_X]
        change (l.comp Polynomial.toLaurent) Polynomial.X = a
        simp [h₀, f]
      have hmul : a * l (T (-1)) = 1 := by
        rw [← ha, ← map_mul, ← T_add]
        simp
      calc
        l (T (-1)) = (b * a) * l (T (-1)) := by rw [mul_comm b, hab, one_mul]
        _ = b := by rw [mul_assoc, hmul, mul_one]
  change Spec.map (CommRingCat.ofHom f) ≫ redChart k false = _
  rw [← h₀, ← h₁, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp]
  simp only [Spec.map_comp, Category.assoc]
  rw [← redSecond_eq k]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom l) ≫ h)
    (two_overlap (redFirst k) (redSecond k))

lemma redSwitch {R : Type u} [CommRing R] (c : k →+* R) (a b : R) (hab : a * b = 1)
    (i : Bool) :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c a)) ≫ redChart k i =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c b)) ≫ redChart k (!i) := by
  cases i
  · exact redSwitchFalse k c a b hab
  · exact (redSwitchFalse k c b a (mul_comm a b ▸ hab)).symm

lemma redChart_val_exists : ValuativeCriterion.Existence (redBase k) := by
  intro S
  let aMap : S.R →+* S.K := algebraMap S.R S.K
  obtain ⟨i, hi⟩ := redChart_cover k (S.i₁ (IsLocalRing.closedPoint S.K))
  have hrange : Set.range S.i₁ ⊆ Set.range (redChart k i) := by
    rintro _ ⟨p, rfl⟩
    obtain rfl := Subsingleton.elim p (IsLocalRing.closedPoint S.K)
    exact hi
  let p := IsOpenImmersion.lift (redChart k i) S.i₁ hrange
  have hp : p ≫ redChart k i = S.i₁ := IsOpenImmersion.lift_fac _ _ _
  let c : k →+* S.R := (Spec.preimage S.i₂).hom
  let pd : Polynomial k →+* S.K := (Spec.preimage p).hom
  let x : S.K := pd Polynomial.X
  have hc : pd.comp Polynomial.C = aMap.comp c := by
    suffices h : CommRingCat.ofHom Polynomial.C ≫ Spec.preimage p =
        Spec.preimage S.i₂ ≫ CommRingCat.ofHom aMap from congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage]
    change p ≫ chartBase k = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂
    rw [← redChart_base k i, ← Category.assoc, hp, S.commSq.w]
  have hpd : pd = Polynomial.eval₂RingHom (aMap.comp c) x := by
    apply spec_poly_ext
    · rw [hc]; ext s; simp
    · simp [x]
  have extend (b : S.R) (j : Bool) (hj :
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (aMap.comp c) (aMap b))) ≫ redChart k j = S.i₁) :
      S.commSq.HasLift := by
    let q := Polynomial.eval₂RingHom c b
    refine ⟨⟨Spec.map (CommRingCat.ofHom q) ≫ redChart k j, ?_, ?_⟩⟩
    · have hq : aMap.comp q = Polynomial.eval₂RingHom (aMap.comp c) (aMap b) := by
        apply spec_poly_ext
        · apply RingHom.ext
          intro s
          simp [q]
        · simp [q]
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom (aMap.comp q)) ≫ redChart k j = S.i₁
      rw [hq]
      exact hj
    · simp only [Category.assoc, redChart_base]
      unfold chartBase
      rw [← Spec.map_comp, ← Spec.map_preimage S.i₂]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext s
      simp [q, c, CommRingCat.hom_comp]
  obtain ⟨b, hb | hb⟩ : ∃ b : S.R, x = aMap b ∨ x⁻¹ = aMap b := by
    rcases Valuation.val_le_one_or_val_inv_le_one (ValuationRing.valuation S.R S.K) x with h | h <;>
      rw [← Valuation.mem_integer_iff, ValuationRing.mem_integer_iff] at h <;>
      obtain ⟨b, hb⟩ := h
    · exact ⟨b, Or.inl hb.symm⟩
    · exact ⟨b, Or.inr hb.symm⟩
  · apply extend b i
    rw [← hb, ← hpd]
    simpa [pd] using hp
  · by_cases hx : x = 0
    · apply extend 0 i
      rw [map_zero, ← hx, ← hpd]
      simpa [pd] using hp
    · apply extend b (!i)
      rw [← hb, ← redSwitch k _ x _ (mul_inv_cancel₀ hx) i, ← hpd]
      simpa [pd] using hp

end Valuative
end OMA
namespace OMA
open LaurentPolynomial CategoryTheory.Limits

section Uniqueness
variable (k : Type u) [Field k]

lemma redSpecFactor {R : Type u} [CommRing R] [IsLocalRing R]
    (f : Spec (CommRingCat.of R) ⟶ redScheme k) :
    ∃ (i : Bool) (p : Polynomial k →+* R), Spec.map (CommRingCat.ofHom p) ≫ redChart k i = f := by
  obtain ⟨i, hi⟩ := redChart_cover k (f (IsLocalRing.closedPoint R))
  have hs : Set.range f ⊆ Set.range (redChart k i) := by
    change Set.range f ⊆ (redChart k i).opensRange
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open (redChart k i).opensRange.isOpen hi
  let g := IsOpenImmersion.lift (redChart k i) f hs
  refine ⟨i, (Spec.preimage g).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

lemma redOpposite_coords {R : Type u} [CommRing R] (p q : Polynomial k →+* R)
    (h : Spec.map (CommRingCat.ofHom p) ≫ redChart k false =
      Spec.map (CommRingCat.ofHom q) ≫ redChart k true) : p Polynomial.X * q Polynomial.X = 1 := by
  have pb := two_overlap_pb (redFirst k) (redSecond k)
  let t := pb.lift (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q)) h
  have hp := pb.lift_fst (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q)) h
  have hq := pb.lift_snd (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q)) h
  change t ≫ redFirst k = _ at hp
  change t ≫ redSecond k = _ at hq
  conv at hp => lhs; rw [← Spec.map_preimage t, redFirst, ← Spec.map_comp]
  conv at hq => lhs; rw [← Spec.map_preimage t, redSecond_eq, ← Spec.map_comp]
  have e₀ := congrArg (fun f : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R => f Polynomial.X)
    (Spec.map_injective hp)
  have e₁ := congrArg (fun f : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R => f Polynomial.X)
    (Spec.map_injective hq)
  change (Spec.preimage t).hom Polynomial.X.toLaurent = p Polynomial.X at e₀
  change (Spec.preimage t).hom (invert Polynomial.X.toLaurent) = q Polynomial.X at e₁
  rw [← e₀, ← e₁, ← map_mul, Polynomial.toLaurent_X, invert_T, ← T_add]
  simp

lemma redChart_val_unique : ValuativeCriterion.Uniqueness (redBase k) := by
  intro S
  let aMap : S.R →+* S.K := algebraMap S.R S.K
  let c : k →+* S.R := (Spec.preimage S.i₂).hom
  let m := Spec.map (CommRingCat.ofHom aMap)
  constructor
  intro L L'
  apply CommSq.LiftStruct.ext
  have hg : m ≫ L.l = m ≫ L'.l := L.fac_left.trans L'.fac_left.symm
  obtain ⟨i, p, hp⟩ := redSpecFactor k L.l
  obtain ⟨j, q, hq⟩ := redSpecFactor k L'.l
  have hconst (j : Bool) (p : Polynomial k →+* S.R) (L : S.commSq.LiftStruct)
      (hp : Spec.map (CommRingCat.ofHom p) ≫ redChart k j = L.l) : p.comp Polynomial.C = c := by
    have H := L.fac_right
    rw [← hp, Category.assoc, redChart_base, chartBase, ← Spec.map_comp,
      ← Spec.map_preimage S.i₂] at H
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  have hc := hconst i p L hp
  have hc' := hconst j q L' hq
  rw [← hp, ← hq] at hg ⊢
  simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, m] at hg
  have hu (b : Bool) (h : Spec.map (CommRingCat.ofHom (aMap.comp p)) ≫ redChart k b =
      Spec.map (CommRingCat.ofHom (aMap.comp q)) ≫ redChart k b) : p = q := by
    have e := Spec.map_injective ((cancel_mono (redChart k b)).mp h)
    apply RingHom.ext
    intro s
    exact IsFractionRing.injective S.R S.K <|
      congrArg (fun h : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of S.K => h s) e
  have hv (h : p Polynomial.X * q Polynomial.X = 1) (b : Bool) :
      Spec.map (CommRingCat.ofHom p) ≫ redChart k b =
      Spec.map (CommRingCat.ofHom q) ≫ redChart k (!b) := by
    have e₀ : p = Polynomial.eval₂RingHom c (p Polynomial.X) := by
      apply spec_poly_ext
      · simpa only [hc] using (show c = (Polynomial.eval₂RingHom c (p Polynomial.X)).comp Polynomial.C by ext s; simp)
      · simp
    have e₁ : q = Polynomial.eval₂RingHom c (q Polynomial.X) := by
      apply spec_poly_ext
      · simpa only [hc'] using (show c = (Polynomial.eval₂RingHom c (q Polynomial.X)).comp Polynomial.C by ext s; simp)
      · simp
    conv_lhs => rw [e₀]
    conv_rhs => rw [e₁]
    exact redSwitch k c _ _ h b
  cases i <;> cases j
  · rw [hu false hg]
  · apply hv _ false
    apply IsFractionRing.injective S.R S.K
    rw [map_mul, map_one]
    exact redOpposite_coords k _ _ hg
  · apply hv _ true
    apply IsFractionRing.injective S.R S.K
    rw [map_mul, map_one, mul_comm]
    exact redOpposite_coords k _ _ hg.symm
  · rw [hu true hg]

instance redProper : IsProper (redBase k) :=
  IsProper.of_valuativeCriterion (redBase k) <| ValuativeCriterion.iff.mpr
    ⟨redChart_val_exists k, redChart_val_unique k⟩

end Uniqueness
end OMA
namespace OMA
open LaurentPolynomial CategoryTheory.Limits

section Thickening
variable (k : Type u) [Field k]

noncomputable abbrev thickFirstMap := Spec.map (CommRingCat.ofHom (thickFirst k))
noncomputable abbrev thickSecondMap := Spec.map (CommRingCat.ofHom (thickSecond k))

noncomputable abbrev thickChart (b : Bool) : Spec (CommRingCat.of (thickA k)) ⟶ thickScheme k :=
  match b with
  | false => (thickGlue k).ι ⟨false⟩
  | true => (thickGlue k).ι ⟨true⟩

instance thickChart_open (b : Bool) : IsOpenImmersion (thickChart k b) := by
  cases b
  · exact (thickGlue k).ι_isOpenImmersion ⟨false⟩
  · exact (thickGlue k).ι_isOpenImmersion ⟨true⟩

lemma thickChart_cover (x : thickScheme k) : ∃ (b : Bool) (p : Spec (CommRingCat.of (thickA k))),
    thickChart k b p = x := by
  obtain ⟨⟨b⟩, p, hp⟩ := (thickGlue k).ι_jointly_surjective x
  cases b
  · exact ⟨false, p, hp⟩
  · exact ⟨true, p, hp⟩

noncomputable abbrev sqZeroEmb (R : Type u) [CommRing R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (TrivSqZeroExt R R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

noncomputable abbrev sqZeroProj (R : Type u) [CommRing R] :
    Spec (CommRingCat.of (TrivSqZeroExt R R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R R))

lemma sqZeroEmb_comp_proj (R : Type u) [CommRing R] : sqZeroEmb R ≫ sqZeroProj R = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

instance sqZeroEmb_closed (R : Type u) [CommRing R] : IsClosedImmersion (sqZeroEmb R) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨TrivSqZeroExt.inl a, rfl⟩

lemma sqZeroEmb_surj (R : Type u) [CommRing R] : Function.Surjective (sqZeroEmb R) := by
  let f : TrivSqZeroExt R R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  have hf : Function.Surjective f := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  change Function.Surjective (PrimeSpectrum.comap f)
  rw [← Set.range_eq_univ, range_comap_of_surjective R f hf]
  apply Set.eq_univ_of_forall
  intro p
  change ∀ x ∈ RingHom.ker (TrivSqZeroExt.fstHom R R R).toRingHom, x ∈ p.asIdeal
  intro x hx
  have hz : x.fst = 0 := hx
  have hn : x ^ 2 = 0 := by
    rw [pow_two]
    exact TrivSqZeroExt.ext (by change x.fst * x.fst = 0; simp [hz])
      (by change x.fst * x.snd + x.snd * x.fst = 0; simp [hz])
  exact p.isPrime.mem_of_pow_mem 2 (hn.symm ▸ p.asIdeal.zero_mem)

lemma redFirst_emb : redFirst k ≫ sqZeroEmb (Polynomial k) =
    sqZeroEmb (LaurentPolynomial k) ≫ thickFirstMap k := by
  unfold redFirst
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

lemma redSecond_emb : redSecond k ≫ sqZeroEmb (Polynomial k) =
    sqZeroEmb (LaurentPolynomial k) ≫ thickSecondMap k := by
  rw [redSecond_eq]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

lemma thickFirst_proj : thickFirstMap k ≫ sqZeroProj (Polynomial k) =
    sqZeroProj (LaurentPolynomial k) ≫ redFirst k := by
  unfold redFirst
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change thickFirst k (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl a.toLaurent
  exact TrivSqZeroExt.ext rfl (by change 1 * Polynomial.toLaurent (0 : Polynomial k) = 0; rw [map_zero, mul_zero])

lemma thickSecond_proj : thickSecondMap k ≫ sqZeroProj (Polynomial k) =
    sqZeroProj (LaurentPolynomial k) ≫ redSecond k := by
  rw [redSecond_eq]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change thickSecond k (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl (invert a.toLaurent)
  exact TrivSqZeroExt.ext rfl (by
    change (T (-1) : LaurentPolynomial k) * invert (1 * Polynomial.toLaurent (0 : Polynomial k)) = 0
    simp)

noncomputable def thickEmbedding : redScheme k ⟶ thickScheme k :=
  twoDesc (redFirst k) (redSecond k) (sqZeroEmb (Polynomial k) ≫ thickChart k false)
    (sqZeroEmb (Polynomial k) ≫ thickChart k true) (by
      rw [← Category.assoc, ← Category.assoc, redFirst_emb, redSecond_emb, Category.assoc, Category.assoc]
      exact congrArg (fun h => sqZeroEmb (LaurentPolynomial k) ≫ h)
        (two_overlap (thickFirstMap k) (thickSecondMap k)))

noncomputable def thickProjection : thickScheme k ⟶ redScheme k :=
  twoDesc (thickFirstMap k) (thickSecondMap k) (sqZeroProj (Polynomial k) ≫ redChart k false)
    (sqZeroProj (Polynomial k) ≫ redChart k true) (by
      rw [← Category.assoc, ← Category.assoc, thickFirst_proj, thickSecond_proj, Category.assoc, Category.assoc]
      exact congrArg (fun h => sqZeroProj (LaurentPolynomial k) ≫ h)
        (two_overlap (redFirst k) (redSecond k)))

@[simp] lemma thickEmbedding_ι (i : Bool) :
    redChart k i ≫ thickEmbedding k = sqZeroEmb (Polynomial k) ≫ thickChart k i := by
  cases i
  · exact twoDesc_ι _ _ _ _ _ ⟨false⟩
  · exact twoDesc_ι _ _ _ _ _ ⟨true⟩

lemma thickEmbedding_ι_assoc (i : Bool) {Y : Scheme.{u}} (f : thickScheme k ⟶ Y) :
    redChart k i ≫ thickEmbedding k ≫ f = sqZeroEmb (Polynomial k) ≫ thickChart k i ≫ f := by
  rw [← Category.assoc, thickEmbedding_ι, Category.assoc]

@[simp] lemma thickProjection_ι (i : Bool) :
    thickChart k i ≫ thickProjection k = sqZeroProj (Polynomial k) ≫ redChart k i := by
  cases i
  · exact twoDesc_ι _ _ _ _ _ ⟨false⟩
  · exact twoDesc_ι _ _ _ _ _ ⟨true⟩

lemma thickEmbedding_proj : thickEmbedding k ≫ thickProjection k = 𝟙 _ := by
  apply (redGlue k).openCover.hom_ext
  rintro ⟨b⟩
  cases b
  · change redChart k false ≫ _ = redChart k false ≫ _
    rw [thickEmbedding_ι_assoc, thickProjection_ι, ← Category.assoc, sqZeroEmb_comp_proj,
      Category.id_comp, Category.comp_id]
  · change redChart k true ≫ _ = redChart k true ≫ _
    rw [thickEmbedding_ι_assoc, thickProjection_ι, ← Category.assoc, sqZeroEmb_comp_proj,
      Category.id_comp, Category.comp_id]

lemma thickEmbedding_surj : Function.Surjective (thickEmbedding k) := by
  intro x
  obtain ⟨b, p, rfl⟩ := thickChart_cover k x
  obtain ⟨y, rfl⟩ := sqZeroEmb_surj (Polynomial k) p
  refine ⟨redChart k b y, ?_⟩
  exact congrArg (fun f : Spec (CommRingCat.of (Polynomial k)) ⟶ thickScheme k => f y)
    (thickEmbedding_ι k b)

instance thickEmbedding_closed : IsClosedImmersion (thickEmbedding k) := by
  have hs : SurjectiveOnStalks (thickEmbedding k) := by
    apply IsZariskiLocalAtSource.of_openCover (P := @SurjectiveOnStalks) (redGlue k).openCover
    rintro ⟨b⟩
    have hb (j : Bool) : SurjectiveOnStalks (redChart k j ≫ thickEmbedding k) := by
      rw [thickEmbedding_ι]
      letI : SurjectiveOnStalks (sqZeroEmb (Polynomial k)) :=
        (sqZeroEmb_closed (Polynomial k)).toSurjectiveOnStalks
      letI : SurjectiveOnStalks (thickChart k j) := by
        letI := thickChart_open k j
        exact SurjectiveOnStalks.mk fun _ => (ConcreteCategory.bijective_of_isIso _).2
      exact SurjectiveOnStalks.comp _ _
    cases b
    · exact hb false
    · exact hb true
  refine { toSurjectiveOnStalks := hs, isClosedEmbedding := ?_ }
  exact (show redScheme k ≃ₜ thickScheme k from
    { toFun := thickEmbedding k
      invFun := thickProjection k
      left_inv := fun y => congrArg (fun f : redScheme k ⟶ redScheme k => f y) (thickEmbedding_proj k)
      right_inv := by
        intro x
        obtain ⟨y, rfl⟩ := thickEmbedding_surj k x
        exact congrArg (thickEmbedding k) <| congrArg (fun f : redScheme k ⟶ redScheme k => f y)
          (thickEmbedding_proj k)
      continuous_toFun := (thickEmbedding k).continuous
      continuous_invFun := (thickProjection k).continuous }).isClosedEmbedding

lemma thickEmbedding_ker : (thickEmbedding k).ker = (thickScheme k).nilradical := by
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.vanishingIdeal_top, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    change (Set.univ : Set (thickScheme k)) ⊆ _
    intro x _
    exact (thickEmbedding k).range_subset_ker_support (thickEmbedding_surj k x)
  · intro U x hx
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hnil : IsNilpotent x := Ideal.mem_radical_iff.mp hx
    exact (hnil.map ((thickEmbedding k).app U.1).hom).eq_zero

noncomputable def thickReduction : redScheme k ≅ (thickScheme k).nilradical.subscheme := by
  let e := IsClosedImmersion.lift (thickScheme k).nilradical.subschemeι (thickEmbedding k)
    (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using (thickEmbedding_ker k).ge)
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq _ _ e
    (IsClosedImmersion.lift_fac _ _ _) (by simp [thickEmbedding_ker])
  exact asIso e

@[simp] lemma thickReduction_hom_ι :
    (thickReduction k).hom ≫ (thickScheme k).nilradical.subschemeι = thickEmbedding k :=
  IsClosedImmersion.lift_fac _ _ _

lemma thickReduction_comp_proj :
    (thickScheme k).nilradical.subschemeι ≫ thickProjection k = (thickReduction k).inv := by
  let e := thickReduction k
  let i := (thickScheme k).nilradical.subschemeι
  apply (cancel_epi e.hom).mp
  calc
    e.hom ≫ (i ≫ thickProjection k) = (e.hom ≫ i) ≫ thickProjection k :=
      (Category.assoc _ _ _).symm
    _ = thickEmbedding k ≫ thickProjection k :=
      congrArg (fun f => f ≫ thickProjection k) (thickReduction_hom_ι k)
    _ = 𝟙 _ := thickEmbedding_proj k
    _ = e.hom ≫ e.inv := e.hom_inv_id.symm

end Thickening
end OMA
namespace OMA
open LaurentPolynomial CategoryTheory.Limits

noncomputable def chartSections {X : Scheme.{u}} {R : CommRingCat.{u}} (f : Spec R ⟶ X) :
    Γ(X, ⊤) ⟶ R := f.appTop ≫ (Scheme.ΓSpecIso R).hom

@[simp] lemma chartSections_precomp {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (f : Spec R ⟶ X) (p : R ⟶ S) : chartSections (Spec.map p ≫ f) = chartSections f ≫ p := by
  simp only [chartSections, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

lemma thickSections_inj (k : Type u) [Field k] : Function.Injective
    (fun s : Γ(thickScheme k, ⊤) => (chartSections (thickChart k false) s,
      chartSections (thickChart k true) s)) := by
  intro a b h
  apply TopCat.Presheaf.section_ext ⟨_, (thickScheme k).IsSheaf⟩
  intro x hx
  obtain ⟨i, p, rfl⟩ := thickChart_cover k x
  let f := thickChart k i
  have hf : chartSections f a = chartSections f b := by
    cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have ha : f.appTop a = f.appTop b :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (thickA k))).hom).1 hf
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap p)).1
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply]
  exact congrArg _ (show (f.app ⊤) a = (f.app ⊤) b from ha)

lemma thickEmbedding_mono_global (k : Type u) [Field k] : Mono (thickEmbedding k).appTop := by
  let s (i : Bool) := chartSections (thickChart k i)
  let r (i : Bool) := chartSections (redChart k i)
  have hcompat (x : Γ(thickScheme k, ⊤)) : thickMap Polynomial.toLaurent 1 (s false x) =
      thickMap (invert.toRingHom.comp Polynomial.toLaurent) (T (-1)) (s true x) := by
    have H := congrArg (fun f => chartSections f x) (two_overlap (thickFirstMap k) (thickSecondMap k))
    change chartSections (Spec.map (CommRingCat.ofHom (thickFirst k)) ≫ thickChart k false) x =
      chartSections (Spec.map (CommRingCat.ofHom (thickSecond k)) ≫ thickChart k true) x at H
    rw [chartSections_precomp, chartSections_precomp, CommRingCat.comp_apply, CommRingCat.comp_apply,
      CommRingCat.ofHom_apply, CommRingCat.ofHom_apply] at H
    refine H.trans ?_
    apply TrivSqZeroExt.ext
    · rfl
    · change T (-1) * invert (1 * (s true x).snd.toLaurent) =
        T (-1) * invert (s true x).snd.toLaurent
      rw [one_mul]
  have he (i : Bool) (x : Γ(thickScheme k, ⊤)) : (s i x).fst = r i ((thickEmbedding k).appTop x) := by
    have H := congrArg (fun f => chartSections f x) (thickEmbedding_ι k i)
    change chartSections (redChart k i ≫ thickEmbedding k) x =
      chartSections (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (Polynomial k) _ _).toRingHom) ≫
        thickChart k i) x at H
    rw [chartSections_precomp, CommRingCat.comp_apply, CommRingCat.ofHom_apply] at H
    change r i ((thickEmbedding k).appTop x) = (s i x).fst at H
    exact H.symm
  exact Mo140363TwistedCharts.mono ⟨s false, s true, r false, r true, thickSections_inj k,
    hcompat, he false, he true⟩

end OMA

open OMA.S_mo_140363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140363.main) := by
  intro h
  let K := ULift ℂ
  let X := OMA.thickScheme K
  let e := OMA.thickReduction K
  let i := X.nilradical.subschemeι
  let x : X ⟶ complexBase := OMA.thickProjection K ≫ OMA.redBase K
  have hn : ¬ IsReduced X := OMA.thickScheme_nonreduced _
  have he : e.hom ≫ i = OMA.thickEmbedding K := OMA.thickReduction_hom_ι _
  have hx : i ≫ x = e.inv ≫ OMA.redBase K := by
    change i ≫ OMA.thickProjection K ≫ OMA.redBase K = _
    rw [← Category.assoc, OMA.thickReduction_comp_proj K]
  have hs : Smooth (i ≫ x) := hx.symm ▸
    HasRingHomProperty.comp_of_isOpenImmersion (@Smooth) e.inv (OMA.redBase K) (OMA.redSmooth K)
  have hp : IsProper (i ≫ x) := hx.symm ▸
    (MorphismProperty.cancel_left_of_respectsIso (@IsProper) e.inv (OMA.redBase K)).mpr (OMA.redProper K)
  have hni : ¬ IsIso i := by
    intro H
    exact hn (isReduced_of_isOpenImmersion (inv (e.hom ≫ i)))
  have hm : Mono (e.hom ≫ i).appTop := he ▸ OMA.thickEmbedding_mono_global K
  rw [Scheme.Hom.comp_appTop] at hm
  let : Mono i.appTop := mono_of_mono i.appTop e.hom.appTop
  obtain ⟨W, j, g, hpb, _⟩ :=
    h X x hn hs complexBase (𝟙 _) (by
      change IsReduced (Spec (CommRingCat.of K))
      infer_instance) (i ≫ x) (Category.comp_id _) hp
  have hi : Function.Surjective i := by
    rw [← Set.range_eq_univ, X.nilradical.range_subschemeι, X.support_nilradical]
    rfl
  have : Nonempty (↥complexBase) := by
    change Nonempty (PrimeSpectrum K)
    infer_instance
  have : Subsingleton (↥complexBase) := OMA.mo140363_fieldSpectrum_subsingleton (K := K)
  exact OMA.mo140363_noPbOfMonoSections hi hni x j g hpb
