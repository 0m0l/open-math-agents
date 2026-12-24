import OMAStatements.S_mo_243634
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace Mo243634

open OMA.S_mo_243634 AlgebraicGeometry CategoryTheory
open scoped BigOperators Classical DirectSum

noncomputable section

instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩

abbrev k : Type := AlgebraicClosure (ZMod 2)

lemma charTwo_add_self (x : k) : x + x = 0 := by
  have h2 : (2 : k) = 0 := by
    change algebraMap (ZMod 2) k (2 : ZMod 2) = 0
    have hz : (2 : ZMod 2) = 0 := rfl
    rw [hz, map_zero]
  rw [← two_mul, h2, zero_mul]

lemma op_smul_fun (c : k) (w : Fin 3 → k) : MulOpposite.op c • w = c • w :=
  funext fun i => mul_comm (w i) c
lemma op_smul_self (c d : k) : MulOpposite.op c • d = c * d := mul_comm d c

abbrev A : Type := MvPolynomial (Fin 2) k

def uA : A := MvPolynomial.X 0
def vA : A := MvPolynomial.X 1

abbrev S : Type := MvPolynomial (Fin 3) A

def hypForms : Fin 3 → S
  | 0 => MvPolynomial.C uA * MvPolynomial.X 0
  | 1 => MvPolynomial.C vA * MvPolynomial.X 1
  | 2 => MvPolynomial.C (uA + vA) * MvPolynomial.X 2

lemma hypForms_homog (j : Fin 3) : (hypForms j).IsHomogeneous 1 := by
  fin_cases j <;> exact (MvPolynomial.isHomogeneous_X A _).C_mul _

abbrev hypIdeal : Ideal S := Ideal.span (Set.range hypForms)

abbrev Q : Type := S ⧸ hypIdeal

abbrev qMk : S →ₐ[A] Q := Ideal.Quotient.mkₐ A hypIdeal

lemma homogComp_mem_hypIdeal {p : S} (hp : p ∈ hypIdeal) :
    ∀ m : ℕ, MvPolynomial.homogeneousComponent m p ∈ hypIdeal := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨j, rfl⟩ m
    rw [MvPolynomial.homogeneousComponent_of_mem (hypForms_homog j)]
    split_ifs
    · exact Ideal.subset_span ⟨j, rfl⟩
    · exact hypIdeal.zero_mem
  · intro m; simp [hypIdeal.zero_mem]
  · intro x y _ _ hx hy m
    rw [map_add]; exact hypIdeal.add_mem (hx m) (hy m)
  · intro a x _ hx m
    have ha : a = ∑ r ∈ Finset.range (a.totalDegree + 1),
        MvPolynomial.homogeneousComponent r a := by
      simpa using (MvPolynomial.sum_homogeneousComponent a).symm
    have hxs : x = ∑ l ∈ Finset.range (x.totalDegree + 1),
        MvPolynomial.homogeneousComponent l x := by
      simpa using (MvPolynomial.sum_homogeneousComponent x).symm
    have hax : a * x =
        (∑ r ∈ Finset.range (a.totalDegree + 1), MvPolynomial.homogeneousComponent r a) *
        (∑ l ∈ Finset.range (x.totalDegree + 1), MvPolynomial.homogeneousComponent l x) :=
      congrArg₂ (· * ·) ha hxs
    change MvPolynomial.homogeneousComponent m (a * x) ∈ hypIdeal
    rw [hax, Finset.sum_mul, map_sum]
    refine hypIdeal.sum_mem fun r _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine hypIdeal.sum_mem fun l _ => ?_
    have hrl : (MvPolynomial.homogeneousComponent r a *
        MvPolynomial.homogeneousComponent l x).IsHomogeneous (r + l) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous r a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous l x)
    rw [MvPolynomial.homogeneousComponent_of_mem hrl]
    split_ifs
    · exact hypIdeal.mul_mem_left _ (hx l)
    · exact hypIdeal.zero_mem

abbrev QGrad : ℕ → Submodule A Q := quotGrading hypForms

def qDecompPoly (p : S) : ⨁ d : ℕ, QGrad d :=
  ∑ d ∈ Finset.range (p.totalDegree + 1),
    DirectSum.of (fun i => QGrad i) d
      ⟨qMk (MvPolynomial.homogeneousComponent d p),
        MvPolynomial.homogeneousComponent d p,
        MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩

lemma qDecompPoly_apply (p : S) (m : ℕ) :
    (qDecompPoly p m : Q) = qMk (MvPolynomial.homogeneousComponent m p) := by
  unfold qDecompPoly
  have hsum : (∑ d ∈ Finset.range (p.totalDegree + 1),
      (DirectSum.of (fun i => QGrad i) d
        ⟨qMk (MvPolynomial.homogeneousComponent d p),
          MvPolynomial.homogeneousComponent d p,
          MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩ m : Q)) =
      qMk (MvPolynomial.homogeneousComponent m p) := by
    by_cases hm : m < p.totalDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm
        rw [DirectSum.of_eq_of_ne d m _ (Ne.symm hdm), ZeroMemClass.coe_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        have hhc : MvPolynomial.homogeneousComponent m p = 0 := by
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with he
          · by_contra hnz
            have hle : e.sum (fun _ n => n) ≤ p.totalDegree :=
              MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
            have hsum : e.sum (fun _ n => n) = m := he
            omega
          · rfl
        rw [hhc, map_zero]
      · intro d hd
        have hdm : m ≠ d := by have := Finset.mem_range.mp hd; omega
        rw [DirectSum.of_eq_of_ne d m _ hdm, ZeroMemClass.coe_zero]
  have hcoe : ((∑ d ∈ Finset.range (p.totalDegree + 1),
      DirectSum.of (fun i => QGrad i) d
        ⟨qMk (MvPolynomial.homogeneousComponent d p),
          MvPolynomial.homogeneousComponent d p,
          MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩) m : Q) =
      ∑ d ∈ Finset.range (p.totalDegree + 1),
        (DirectSum.of (fun i => QGrad i) d
          ⟨qMk (MvPolynomial.homogeneousComponent d p),
            MvPolynomial.homogeneousComponent d p,
            MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩ m : Q) := by
    rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact hcoe.trans hsum

def qDecomp : Q →+ ⨁ d : ℕ, QGrad d where
  toFun := Quotient.lift qDecompPoly fun p₁ p₂ hrel => by
    have hsub : p₁ - p₂ ∈ hypIdeal := by
      have h : -p₁ + p₂ ∈ hypIdeal := QuotientAddGroup.leftRel_apply.mp hrel
      simpa [sub_eq_add_neg, add_comm] using hypIdeal.neg_mem h
    ext m
    rw [qDecompPoly_apply, qDecompPoly_apply]
    change Ideal.Quotient.mk hypIdeal _ = Ideal.Quotient.mk hypIdeal _
    rw [Ideal.Quotient.eq, ← map_sub]
    exact homogComp_mem_hypIdeal hsub m
  map_zero' := by
    ext m
    change (qDecompPoly 0 m : Q) = 0
    rw [qDecompPoly_apply, map_zero, map_zero]
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    ext m
    change (qDecompPoly (p + q) m : Q) = (qDecompPoly p m : Q) + (qDecompPoly q m : Q)
    rw [qDecompPoly_apply, qDecompPoly_apply, qDecompPoly_apply, map_add, map_add]

instance instDecompositionQGrad : DirectSum.Decomposition QGrad where
  decompose' := qDecomp
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change DirectSum.coeAddMonoidHom QGrad (qDecompPoly p) = qMk p
    unfold qDecompPoly
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum]
    exact congrArg qMk (MvPolynomial.sum_homogeneousComponent p)
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => change qDecomp 0 = 0; exact map_zero qDecomp
    | add y₁ y₂ h₁ h₂ =>
      change qDecomp _ = _
      rw [map_add, map_add, h₁, h₂]
    | of d z =>
      rcases z with ⟨_, ⟨p, hp, rfl⟩⟩
      ext m
      rw [DirectSum.coeAddMonoidHom_of]
      change (qDecompPoly p m : Q) = _
      rw [qDecompPoly_apply, MvPolynomial.homogeneousComponent_of_mem hp]
      by_cases hdm : m = d
      · subst hdm; simp
      · rw [if_neg hdm, map_zero, DirectSum.of_eq_of_ne d m _ hdm, ZeroMemClass.coe_zero]

instance instGradedRingQGrad : GradedRing QGrad where
  one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) A, map_one qMk⟩
  mul_mem {i j} _ _ := by
    rintro ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, (map_mul qMk p q).symm⟩

abbrev X : Scheme := Proj QGrad

def xVar (i : Fin 3) : Q := qMk (MvPolynomial.X i)

lemma xVar_mem (i : Fin 3) : xVar i ∈ QGrad 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X A i, rfl⟩

def qLift {R : Type} [CommRing R] (aHom : A →+* R) (vals : Fin 3 → R)
    (h0 : aHom uA * vals 0 = 0) (h1 : aHom vA * vals 1 = 0)
    (h2 : aHom (uA + vA) * vals 2 = 0) : Q →+* R :=
  Ideal.Quotient.lift hypIdeal (MvPolynomial.eval₂Hom aHom vals) fun p hp => by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a b _ hx => by
        change MvPolynomial.eval₂Hom aHom vals (a * b) = 0
        rw [map_mul, hx, mul_zero]) hp
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · simpa [hypForms] using h0
    · simpa [hypForms] using h1
    · simpa [hypForms] using h2

def awayEvalGen {B σ R : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] [CommRing R]
    (g : B →+* R) (u : B) (hu : IsUnit (g u)) :
    HomogeneousLocalization.Away ℬ u →+* R :=
  (IsLocalization.Away.lift u hu).comp
    (algebraMap (HomogeneousLocalization.Away ℬ u) (Localization.Away u))

def chartToGlobalGen {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] (u : B) (hu : u ∈ ℬ 1) :
    Γ(Proj ℬ, ⊤) →+* HomogeneousLocalization.Away ℬ u :=
  ((Proj.basicOpen ℬ u).ι.appTop ≫
    (Proj.basicOpenIsoSpec ℬ u hu Nat.one_pos).inv.appTop ≫
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away ℬ u))).hom).hom

lemma chartToGlobalGen_apply {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] (u : B) (hu : u ∈ ℬ 1) (s : Γ(Proj ℬ, ⊤)) :
    chartToGlobalGen ℬ u hu s =
      ((Proj.basicOpen ℬ u).ι.appTop ≫
        (Proj.basicOpenIsoSpec ℬ u hu Nat.one_pos).inv.appTop ≫
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away ℬ u))).hom).hom s := rfl

lemma chartToGlobalGen_eq_of_appTop {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] (u : B) (hu : u ∈ ℬ 1) {s t : Γ(Proj ℬ, ⊤)}
    (h : (Proj.basicOpen ℬ u).ι.appTop s = (Proj.basicOpen ℬ u).ι.appTop t) :
    chartToGlobalGen ℬ u hu s = chartToGlobalGen ℬ u hu t := by
  change ((Proj.basicOpen ℬ u).ι.appTop ≫
    ((Proj.basicOpenIsoSpec ℬ u hu Nat.one_pos).inv.appTop ≫
      (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away ℬ u))).hom)) s =
    ((Proj.basicOpen ℬ u).ι.appTop ≫
      ((Proj.basicOpenIsoSpec ℬ u hu Nat.one_pos).inv.appTop ≫
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away ℬ u))).hom)) t
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h]; rfl

abbrev awayEval {R : Type} [CommRing R] (g : Q →+* R) (f : Q) (hf : IsUnit (g f)) :
    HomogeneousLocalization.Away QGrad f →+* R :=
  awayEvalGen QGrad g f hf

lemma awayEval_mk_mul {R : Type} [CommRing R] (g : Q →+* R) (f : Q) (hf : IsUnit (g f))
    (d : ℕ) (num : QGrad d) (den : QGrad d) (hden : den.1 ∈ Submonoid.powers f) (r : R)
    (hr : g num.1 = g den.1 * r) :
    awayEval g f hf (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) = r := by
  simp only [awayEval, awayEvalGen, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift]
  exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr hr

lemma awayEval_mk {R : Type} [CommRing R] (g : Q →+* R) (f : Q) (hf : IsUnit (g f))
    (d : ℕ) (num : QGrad d) (den : QGrad d) (hden : den.1 ∈ Submonoid.powers f)
    (hgd : g den.1 = 1) :
    awayEval g f hf (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) = g num.1 :=
  awayEval_mk_mul g f hf d num den hden (g num.1) (by rw [hgd, one_mul])

def chartOpen (i : Fin 3) : X.Opens := Proj.basicOpen QGrad (xVar i)

def chartIso (i : Fin 3) :
    (chartOpen i).toScheme ≅ Spec (.of (HomogeneousLocalization.Away QGrad (xVar i))) :=
  Proj.basicOpenIsoSpec QGrad (xVar i) (xVar_mem i) Nat.one_pos

abbrev chartToGlobal (i : Fin 3) :
    Γ(X, ⊤) →+* HomogeneousLocalization.Away QGrad (xVar i) :=
  chartToGlobalGen QGrad (xVar i) (xVar_mem i)

def chartEval {R : Type} [CommRing R] (i : Fin 3) (g : Q →+* R) (hgi : g (xVar i) = 1) :
    Γ(X, ⊤) →+* R :=
  (awayEval g (xVar i) (hgi ▸ isUnit_one)).comp (chartToGlobal i)

lemma awayLift_mul_mk' {P R : Type} [CommRing P] [CommRing R] (g : P →+* R) (f : P)
    (hf : IsUnit (g f)) (a : P) (s : Submonoid.powers f) :
    g s.1 * IsLocalization.Away.lift f hf (IsLocalization.mk' (Localization.Away f) a s) =
      g a := by
  rw [← IsLocalization.Away.lift_eq (S := Localization.Away f) f hf s.1, ← map_mul,
    IsLocalization.mk'_spec', IsLocalization.Away.lift_eq (S := Localization.Away f)]

lemma awayLift_map_eq {P R : Type} [CommRing P] [CommRing R] (g : P →+* R) (f b x : P)
    (hx : x = f * b) (hgf : IsUnit (g f)) (hgx : IsUnit (g x)) (a : P) (m : ℕ) :
    IsLocalization.Away.lift x hgx
      (IsLocalization.mk' (Localization.Away x) (a * b ^ m)
        (⟨x ^ m, m, rfl⟩ : Submonoid.powers x)) =
    IsLocalization.Away.lift f hgf
      (IsLocalization.mk' (Localization.Away f) a
        (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)) := by
  let sx : Submonoid.powers x := ⟨x ^ m, m, rfl⟩
  let sf : Submonoid.powers f := ⟨f ^ m, m, rfl⟩
  apply (hgx.pow m).mul_left_cancel
  have hl : g x ^ m * IsLocalization.Away.lift x hgx
      (IsLocalization.mk' (Localization.Away x) (a * b ^ m) sx) = g a * g b ^ m := by
    rw [← map_pow]
    exact (awayLift_mul_mk' g x hgx (a * b ^ m) sx).trans (by rw [map_mul, map_pow])
  have hr : g f ^ m * IsLocalization.Away.lift f hgf
      (IsLocalization.mk' (Localization.Away f) a sf) = g a := by
    rw [← map_pow]
    exact awayLift_mul_mk' g f hgf a sf
  rw [hl, hx, map_mul, mul_pow]
  calc g a * g b ^ m = g b ^ m * g a := mul_comm _ _
    _ = g b ^ m * (g f ^ m * _) := by rw [← hr]
    _ = g f ^ m * g b ^ m * _ := by ring

lemma awayEval_comp_awayMap_gen {B σ R : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] [CommRing R] {f b x : B}
    (hb : b ∈ ℬ 1) (hx : x = f * b)
    (g : B →+* R) (hgf : IsUnit (g f)) (hgx : IsUnit (g x)) :
    (awayEvalGen ℬ g x hgx).comp (HomogeneousLocalization.awayMap ℬ hb hx) =
      awayEvalGen ℬ g f hgf := by
  apply RingHom.ext; intro z
  obtain ⟨w, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rcases w with ⟨d, num, den, hden⟩
  have ⟨m, hm⟩ := hden
  have hfm : f ^ m = den.1 := hm
  have hfm_mem : f ^ m ∈ ℬ d := hfm.symm ▸ den.2
  have hpowf : f ^ m ∈ Submonoid.powers f := ⟨m, rfl⟩
  let sx : Submonoid.powers x := ⟨x ^ m, m, rfl⟩
  let sf : Submonoid.powers f := ⟨f ^ m, hpowf⟩
  have hnum_eq : HomogeneousLocalization.mk (𝒜 := ℬ) (x := Submonoid.powers f)
      ⟨d, num, den, hden⟩ =
      HomogeneousLocalization.mk ⟨d, num, ⟨f ^ m, hfm_mem⟩, hpowf⟩ := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    congr 1; exact Subtype.ext hfm.symm
  have hs1 : ((awayEvalGen ℬ g x hgx).comp (HomogeneousLocalization.awayMap ℬ hb hx))
      (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) =
      awayEvalGen ℬ g x hgx (HomogeneousLocalization.awayMap ℬ hb hx
        (HomogeneousLocalization.mk ⟨d, num, ⟨f ^ m, hfm_mem⟩, hpowf⟩)) :=
    congrArg (fun t => awayEvalGen ℬ g x hgx (HomogeneousLocalization.awayMap ℬ hb hx t)) hnum_eq
  have hs2 : awayEvalGen ℬ g x hgx (HomogeneousLocalization.awayMap ℬ hb hx
      (HomogeneousLocalization.mk ⟨d, num, ⟨f ^ m, hfm_mem⟩, hpowf⟩)) =
      IsLocalization.Away.lift x hgx
        (IsLocalization.mk' (Localization.Away x) (num.1 * b ^ m) sx) := by
    unfold awayEvalGen
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_awayMap_mk, Localization.mk_eq_mk']
  have hs3 : IsLocalization.Away.lift x hgx
      (IsLocalization.mk' (Localization.Away x) (num.1 * b ^ m) sx) =
      IsLocalization.Away.lift f hgf
        (IsLocalization.mk' (Localization.Away f) num.1 sf) :=
    awayLift_map_eq g f b x hx hgf hgx num.1 m
  have hs4 : awayEvalGen ℬ g f hgf
      (HomogeneousLocalization.mk ⟨d, num, ⟨f ^ m, hfm_mem⟩, hpowf⟩) =
      IsLocalization.Away.lift f hgf
        (IsLocalization.mk' (Localization.Away f) num.1 sf) := by
    unfold awayEvalGen
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  have hs5 : awayEvalGen ℬ g f hgf
      (HomogeneousLocalization.mk ⟨d, num, ⟨f ^ m, hfm_mem⟩, hpowf⟩) =
      awayEvalGen ℬ g f hgf (HomogeneousLocalization.mk ⟨d, num, den, hden⟩) :=
    congrArg (awayEvalGen ℬ g f hgf) hnum_eq.symm
  exact hs1.trans (hs2.trans (hs3.trans (hs4.symm.trans hs5)))

lemma chartEval_eq_of_overlap_gen {B σ R : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] [CommRing R]
    {fi fj : B} (hfi : fi ∈ ℬ 1) (hfj : fj ∈ ℬ 1)
    (g : B →+* R) (hgi : IsUnit (g fi)) (hgj : IsUnit (g fj)) (s : Γ(Proj ℬ, ⊤)) :
    awayEvalGen ℬ g fi hgi (chartToGlobalGen ℬ fi hfi s) =
      awayEvalGen ℬ g fj hgj (chartToGlobalGen ℬ fj hfj s) := by
  have hgij : IsUnit (g (fi * fj)) := by rw [map_mul]; exact hgi.mul hgj
  have h1 : Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g (fi * fj) hgij)) ≫
      Proj.awayι ℬ (fi * fj) (SetLike.mul_mem_graded hfi hfj) (by norm_num : 0 < 1 + 1) =
      Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g fi hgi)) ≫ Proj.awayι ℬ fi hfi Nat.one_pos := by
    have hsp := Proj.SpecMap_awayMap_awayι ℬ (f := fi) (g := fj)
      (x := fi * fj) (f_deg := hfi) (g_deg := hfj) (hx := rfl) (hm := Nat.one_pos)
    rw [← hsp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι ℬ fi hfi Nat.one_pos)
      (awayEval_comp_awayMap_gen ℬ hfj rfl g hgi hgij)
  have h2 : Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g (fi * fj) hgij)) ≫
      Proj.awayι ℬ (fi * fj) (SetLike.mul_mem_graded hfi hfj) (by norm_num : 0 < 1 + 1) =
      Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g fj hgj)) ≫ Proj.awayι ℬ fj hfj Nat.one_pos := by
    have hcomm : fi * fj = fj * fi := mul_comm fi fj
    have hsp := Proj.SpecMap_awayMap_awayι ℬ (f := fj) (g := fi)
      (x := fi * fj) (f_deg := hfj) (g_deg := hfi) (hx := hcomm) (hm := Nat.one_pos)
    have hai : Proj.awayι ℬ (fi * fj) (hcomm ▸ SetLike.mul_mem_graded hfj hfi)
        (by norm_num : 0 < 1 + 1) =
        Proj.awayι ℬ (fi * fj) (SetLike.mul_mem_graded hfi hfj) (by norm_num : 0 < 1 + 1) :=
      congrArg (fun h => Proj.awayι ℬ (fi * fj) h (by norm_num : 0 < 1 + 1))
        (Subsingleton.elim _ _)
    rw [hai] at hsp
    rw [← hsp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι ℬ fj hfj Nat.one_pos)
      (awayEval_comp_awayMap_gen ℬ hfi hcomm g hgj hgij)
  have hmor := h1.symm.trans h2
  have happ := congrArg (fun m => (m.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom s) hmor
  have hsimp : ∀ (u : B) (hu : u ∈ ℬ 1) (hgu : IsUnit (g u)),
      ((Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g u hgu)) ≫
        Proj.awayι ℬ u hu Nat.one_pos).appTop ≫
        (Scheme.ΓSpecIso (.of R)).hom).hom s = awayEvalGen ℬ g u hgu (chartToGlobalGen ℬ u hu s) := by
    intro u hu hgu
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (awayEvalGen ℬ g u hgu))
    change ((Proj.basicOpen ℬ u).ι.appTop ≫
      (Proj.basicOpenIsoSpec ℬ u hu Nat.one_pos).inv.appTop ≫
      ((Spec.map (CommRingCat.ofHom (awayEvalGen ℬ g u hgu))).appTop ≫
        (Scheme.ΓSpecIso (.of R)).hom)).hom s = _
    rw [hnat]; rfl
  exact (hsimp fi hfi hgi).symm.trans (happ.trans (hsimp fj hfj hgj))

lemma chartEval_eq_of_overlap {R : Type} [CommRing R] (i j : Fin 3)
    (g : Q →+* R) (hgi : IsUnit (g (xVar i))) (hgj : IsUnit (g (xVar j))) (s : Γ(X, ⊤)) :
    awayEval g (xVar i) hgi (chartToGlobal i s) =
      awayEval g (xVar j) hgj (chartToGlobal j s) := by
  have h := chartEval_eq_of_overlap_gen QGrad (xVar_mem i) (xVar_mem j) g hgi hgj s
  exact h

lemma laurent_coeff0_eq (p0 pI : Polynomial k)
    (h : Polynomial.toLaurent p0 =
      Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1)) pI) :
    p0.coeff 0 = pI.coeff 0 := by
  let invL : Polynomial k →+* LaurentPolynomial k :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
  let coeff0 : LaurentPolynomial k →+ k :=
    { toFun := fun f => f.coeff 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : ∀ p : Polynomial k, coeff0 (Polynomial.toLaurent p) = p.coeff 0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
    | monomial r c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul_X_pow,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_apply,
        Polynomial.toFinsupp_monomial, AddMonoidAlgebra.mapDomain_single]
      change (Finsupp.single (r : ℤ) c : ℤ →₀ k) 0 = _
      rw [Finsupp.single_apply]
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg (Ne.symm hr)]
  have h2 : ∀ p : Polynomial k, coeff0 (invL p) = p.coeff 0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
    | monomial r c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul_X_pow]
      have hterm : invL (Polynomial.C c * Polynomial.X ^ r) =
          LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ)) := by
        rw [map_mul, map_pow]
        have hc : invL (Polynomial.C c) = LaurentPolynomial.C c := Polynomial.eval₂_C _ _
        have hx : invL Polynomial.X = LaurentPolynomial.T (-1) := Polynomial.eval₂_X _ _
        rw [hc, hx, LaurentPolynomial.T_pow]; simp
      rw [hterm, ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (-(r : ℤ)) c : ℤ →₀ k) 0 = _
      rw [Finsupp.single_apply]
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg (Ne.symm hr)]
  exact (h1 p0).symm.trans ((congrArg coeff0 h).trans (h2 pI))

abbrev D : Type := TrivSqZeroExt k k

def eps : D := TrivSqZeroExt.inr 1

def fstD : D →+* k where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma fstD_apply (z : D) : fstD z = z.fst := rfl

def aEval : Fin 3 → (A →+* D)
  | 0 => MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom k k) ![0, eps]
  | 1 => MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom k k) ![eps, 0]
  | 2 => MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom k k) ![eps, eps]

def qEval (i : Fin 3) : Q →+* D :=
  qLift (aEval i) (fun j => if j = i then 1 else 0)
    (by fin_cases i <;> simp [aEval, uA])
    (by fin_cases i <;> simp [aEval, vA])
    (by
      fin_cases i <;> simp [aEval, uA, vA, eps]
      rw [← TrivSqZeroExt.inr_add, charTwo_add_self, TrivSqZeroExt.inr_zero])

lemma qEval_xVar_self (i : Fin 3) : qEval i (xVar i) = 1 := by
  simp [qEval, qLift, xVar]

def evalGlobal (i : Fin 3) : Γ(X, ⊤) →+* D :=
  chartEval i (qEval i) (qEval_xVar_self i)

lemma evalGlobal_fst_eq (s : Γ(X, ⊤)) (i : Fin 3) :
    (evalGlobal i s).fst = (evalGlobal 0 s).fst := by
  by_cases hi : i = 0
  · subst hi; rfl
  let aZero : A →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C 0
  let qLine0 : Q →+* Polynomial k :=
    qLift aZero (fun j => if j = 0 then 1 else if j = i then Polynomial.X else 0)
      (by simp [aZero, uA]) (by simp [aZero, vA]) (by simp [aZero, uA, vA])
  let qLineI : Q →+* Polynomial k :=
    qLift aZero (fun j => if j = i then 1 else if j = 0 then Polynomial.X else 0)
      (by simp [aZero, uA]) (by simp [aZero, vA]) (by simp [aZero, uA, vA])
  have h01 : qLine0 (xVar 0) = 1 := by simp [qLine0, qLift, xVar]
  have hi1 : qLineI (xVar i) = 1 := by simp [qLineI, qLift, xVar]
  let p0 : Polynomial k := chartEval 0 qLine0 h01 s
  let pI : Polynomial k := chartEval i qLineI hi1 s
  have hp0_zero : p0.eval 0 = (evalGlobal 0 s).fst := by
    let ev0 : Polynomial k →+* k := Polynomial.evalRingHom 0
    have hq : ev0.comp qLine0 = fstD.comp (qEval 0) := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext c; simp [ev0, fstD_apply, qLine0, qLift, aZero, qEval, aEval]
        · intro b; fin_cases b <;> simp [ev0, fstD_apply, qLine0, qLift, aZero, qEval, aEval, eps]
      · intro j; fin_cases j <;> (simp [ev0, fstD_apply, qLine0, qLift, qEval]; try split_ifs <;> simp)
    have haw : ev0.comp (awayEval qLine0 (xVar 0) (h01 ▸ isUnit_one)) =
        fstD.comp (awayEval (qEval 0) (xVar 0) (qEval_xVar_self 0 ▸ isUnit_one)) := by
      apply RingHom.ext; intro z
      obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
      have ⟨m, hm⟩ := hden
      have hd1 : qLine0 den.1 = 1 := by rw [← hm, map_pow, h01, one_pow]
      have hd2 : qEval 0 den.1 = 1 := by rw [← hm, map_pow, qEval_xVar_self, one_pow]
      rw [RingHom.comp_apply, awayEval_mk qLine0 (xVar 0) (h01 ▸ isUnit_one) d num den hden hd1, RingHom.comp_apply,
        awayEval_mk (qEval 0) (xVar 0) (qEval_xVar_self 0 ▸ isUnit_one) d num den hden hd2]
      exact RingHom.congr_fun hq num.1
    exact RingHom.congr_fun (congrArg (·.comp (chartToGlobal 0)) haw) s
  have hpI_zero : pI.eval 0 = (evalGlobal i s).fst := by
    let ev0 : Polynomial k →+* k := Polynomial.evalRingHom 0
    have hq : ev0.comp qLineI = fstD.comp (qEval i) := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext c; fin_cases i <;> simp [ev0, fstD_apply, qLineI, qLift, aZero, qEval, aEval]
        · intro b; fin_cases b <;> fin_cases i <;>
            simp [ev0, fstD_apply, qLineI, qLift, aZero, qEval, aEval, eps]
      · intro j
        by_cases hji : j = i
        · subst hji; simp [ev0, fstD_apply, qLineI, qLift, qEval]
        · by_cases hj0 : j = 0
          · subst hj0; simp [ev0, fstD_apply, qLineI, qLift, qEval, hji]
          · simp [ev0, fstD_apply, qLineI, qLift, qEval, hji, hj0]
    have haw : ev0.comp (awayEval qLineI (xVar i) (hi1 ▸ isUnit_one)) =
        fstD.comp (awayEval (qEval i) (xVar i) (qEval_xVar_self i ▸ isUnit_one)) := by
      apply RingHom.ext; intro z
      obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
      have ⟨m, hm⟩ := hden
      have hd1 : qLineI den.1 = 1 := by rw [← hm, map_pow, hi1, one_pow]
      have hd2 : qEval i den.1 = 1 := by rw [← hm, map_pow, qEval_xVar_self, one_pow]
      rw [RingHom.comp_apply, awayEval_mk qLineI (xVar i) (hi1 ▸ isUnit_one) d num den hden hd1, RingHom.comp_apply,
        awayEval_mk (qEval i) (xVar i) (qEval_xVar_self i ▸ isUnit_one) d num den hden hd2]
      exact RingHom.congr_fun hq num.1
    exact RingHom.congr_fun (congrArg (·.comp (chartToGlobal i)) haw) s
  let toL : Polynomial k →+* LaurentPolynomial k := Polynomial.toLaurent
  let invL : Polynomial k →+* LaurentPolynomial k :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
  let aZeroL : A →+* LaurentPolynomial k := MvPolynomial.eval₂Hom LaurentPolynomial.C 0
  let qLau : Q →+* LaurentPolynomial k :=
    qLift aZeroL (fun j => if j = 0 then 1 else if j = i then LaurentPolynomial.T 1 else 0)
      (by simp [aZeroL, uA]) (by simp [aZeroL, vA]) (by simp [aZeroL, uA, vA])
  have hL0 : IsUnit (qLau (xVar 0)) := by simp [qLau, qLift, xVar]
  have hLi : IsUnit (qLau (xVar i)) := by
    have hx : qLau (xVar i) = LaurentPolynomial.T 1 := by simp [qLau, qLift, xVar, hi]
    rw [hx]
    exact IsUnit.of_mul_eq_one (LaurentPolynomial.T (-1))
      (by rw [← LaurentPolynomial.T_add]; simp)
  have htoL_eq : toL p0 = awayEval qLau (xVar 0) hL0 (chartToGlobal 0 s) := by
    have hq : toL.comp qLine0 = qLau := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext1 c
          simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, qLine0, qLift,
            Ideal.Quotient.lift_mk, MvPolynomial.eval₂_C, aZero, qLau, aZeroL, toL]
          simp
        · intro b; simp [qLine0, qLift, aZero, qLau, aZeroL]
      · intro j
        by_cases hj0 : j = 0
        · subst hj0; simp [qLine0, qLift, qLau]
        · by_cases hji : j = i
          · subst hji
            simp only [RingHom.comp_apply, qLine0, qLift, Ideal.Quotient.lift_mk,
              MvPolynomial.eval₂Hom_X', if_neg hj0, qLau, toL]
            simp
          · simp [qLine0, qLift, qLau, hj0, hji]
    have haw : toL.comp (awayEval qLine0 (xVar 0) (h01 ▸ isUnit_one)) =
        awayEval qLau (xVar 0) hL0 := by
      apply RingHom.ext; intro z
      obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
      have ⟨m, hm⟩ := hden
      have hd1 : qLine0 den.1 = 1 := by rw [← hm, map_pow, h01, one_pow]
      have hd2 : qLau den.1 = 1 := by
        have ht := RingHom.congr_fun hq den.1
        simp only [RingHom.comp_apply, hd1, map_one] at ht
        exact ht.symm
      rw [RingHom.comp_apply, awayEval_mk qLine0 (xVar 0) (h01 ▸ isUnit_one) d num den hden hd1,
        awayEval_mk qLau (xVar 0) hL0 d num den hden hd2]
      exact RingHom.congr_fun hq num.1
    exact RingHom.congr_fun (congrArg (·.comp (chartToGlobal 0)) haw) s
  have hinvL_eq : invL pI = awayEval qLau (xVar i) hLi (chartToGlobal i s) := by
    have haw : invL.comp (awayEval qLineI (xVar i) (hi1 ▸ isUnit_one)) =
        awayEval qLau (xVar i) hLi := by
      apply RingHom.ext; intro z
      obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
      have ⟨m, hm⟩ := hden
      have hd1 : qLineI den.1 = 1 := by rw [← hm, map_pow, hi1, one_pow]
      rw [RingHom.comp_apply, awayEval_mk qLineI (xVar i) (hi1 ▸ isUnit_one) d num den hden hd1]
      symm
      apply awayEval_mk_mul qLau (xVar i) hLi d num den hden
      have hden_val : qLau den.1 = LaurentPolynomial.T (m : ℤ) := by
        rw [← hm, map_pow]
        have hx : qLau (xVar i) = LaurentPolynomial.T 1 := by simp [qLau, qLift, xVar, hi]
        rw [hx, LaurentPolynomial.T_pow, mul_one]
      have hmd : m = d := by
        by_cases hdz : den.1 = 0
        · exfalso
          have : (1 : Polynomial k) = 0 := by rw [← hd1, hdz, map_zero]
          exact one_ne_zero this
        · have hpow_mem : xVar i ^ m ∈ QGrad m := by
            simpa using SetLike.pow_mem_graded m (xVar_mem i)
          exact DirectSum.degree_eq_of_mem_mem QGrad (hm ▸ hpow_mem) den.2 hdz
      subst hmd
      rw [hden_val]
      rcases num with ⟨_, ⟨p, hp, rfl⟩⟩
      rw [mul_comm (LaurentPolynomial.T (m : ℤ))]
      change qLau (qMk p) = invL (qLineI (qMk p)) * LaurentPolynomial.T (m : ℤ)
      conv_lhs => rw [p.as_sum]
      conv_rhs => rw [p.as_sum]
      simp only [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      have hdeg : ∑ j : Fin 3, e j = m := by
        have h : (e.sum fun _ c => c • 1) = m := hp (MvPolynomial.mem_support_iff.mp he)
        have hf : (e.sum fun _ c => c • 1) = ∑ j : Fin 3, e j := by
          rw [Finsupp.sum_fintype e (fun _ c => c • 1) (fun _ => rfl)]
          exact Finset.sum_congr rfl fun _ _ => mul_one _
        exact hf.symm.trans h
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [map_mul, map_prod, map_pow]
      have hc0 : qLau (qMk (MvPolynomial.C (p.coeff e))) =
          invL (qLineI (qMk (MvPolynomial.C (p.coeff e)))) := by
        have hLc : qLau (qMk (MvPolynomial.C (p.coeff e))) = aZeroL (p.coeff e) :=
          MvPolynomial.eval₂Hom_C _ _ (p.coeff e)
        have hRc : qLineI (qMk (MvPolynomial.C (p.coeff e))) = aZero (p.coeff e) :=
          MvPolynomial.eval₂Hom_C _ _ (p.coeff e)
        rw [hLc, hRc]
        induction (p.coeff e) using MvPolynomial.induction_on with
        | C c => simp [aZeroL, aZero, invL]
        | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X f₁ b _ => simp [aZeroL, aZero]
      rw [hc0, mul_assoc]
      congr 1
      by_cases hother : ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i ∧ e j ≠ 0
      · obtain ⟨j, hj0, hji, hej⟩ := hother
        have hl0 : ∏ a : Fin 3, qLau (xVar a) ^ e a = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [qLau, qLift, xVar, hj0, hji, hej])
        have hr0 : ∏ a : Fin 3, invL (qLineI (xVar a)) ^ e a = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp [qLineI, qLift, xVar, hj0, hji, hej])
        change (∏ a : Fin 3, qLau (xVar a) ^ e a) =
          (∏ a : Fin 3, invL (qLineI (xVar a)) ^ e a) * _
        rw [hl0, hr0, zero_mul]
      · push Not at hother
        have hprodL : ∏ a : Fin 3, qLau (xVar a) ^ e a = LaurentPolynomial.T (e i : ℤ) := by
          have hfn : ∀ a : Fin 3, qLau (xVar a) ^ e a =
              if a = i then LaurentPolynomial.T (e i : ℤ) else 1 := by
            intro a
            by_cases hai : a = i
            · subst hai; simp [qLau, qLift, xVar, hi, LaurentPolynomial.T_pow]
            · by_cases ha0 : a = 0
              · subst ha0; simp [qLau, qLift, xVar, hai]
              · simp [hother a ha0 hai, hai]
          simp [hfn]
        have hprodR : ∏ a : Fin 3, invL (qLineI (xVar a)) ^ e a =
            LaurentPolynomial.T (-(e 0 : ℤ)) := by
          have hfn : ∀ a : Fin 3, invL (qLineI (xVar a)) ^ e a =
              if a = 0 then LaurentPolynomial.T (-(e 0 : ℤ)) else 1 := by
            intro a
            by_cases ha0 : a = 0
            · subst ha0
              simp [qLineI, qLift, xVar, Ne.symm hi, invL, LaurentPolynomial.T_pow]
            · by_cases hai : a = i
              · subst hai; simp [qLineI, qLift, xVar, ha0]
              · simp [hother a ha0 hai, ha0]
          simp [hfn]
        have hsum_ei : (e 0 : ℤ) + (e i : ℤ) = (m : ℤ) := by
          have h2 : ∑ a : Fin 3, e a = e 0 + e i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
            have hrem : ∑ a ∈ (Finset.univ.erase 0).erase i, e a = 0 :=
              Finset.sum_eq_zero fun a ha => by
                simp only [Finset.mem_erase] at ha
                exact hother a ha.2.1 ha.1
            rw [hrem, add_zero]
          exact_mod_cast h2.symm.trans hdeg
        change (∏ a : Fin 3, qLau (xVar a) ^ e a) =
          (∏ a : Fin 3, invL (qLineI (xVar a)) ^ e a) * _
        rw [hprodL, hprodR, ← LaurentPolynomial.T_add]
        congr 1; omega
    exact RingHom.congr_fun (congrArg (·.comp (chartToGlobal i)) haw) s
  have heqL : toL p0 = invL pI := by
    rw [htoL_eq, hinvL_eq]
    exact chartEval_eq_of_overlap 0 i qLau hL0 hLi s
  rw [← hpI_zero, ← hp0_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, (laurent_coeff0_eq p0 pI heqL).symm]

abbrev T : Type := TrivSqZeroExt k (Fin 3 → k)

def jetFun (s : Γ(X, ⊤)) : T :=
  TrivSqZeroExt.inl (evalGlobal 0 s).fst + TrivSqZeroExt.inr (fun i => (evalGlobal i s).snd)

def jetHom : Γ(X, ⊤) →+* T where
  toFun := jetFun
  map_zero' := TrivSqZeroExt.ext (by simp [jetFun]) (funext fun _ => by simp [jetFun])
  map_one' := TrivSqZeroExt.ext (by simp [jetFun]) (funext fun _ => by simp [jetFun])
  map_add' s t := TrivSqZeroExt.ext (by simp [jetFun]) (funext fun _ => by simp [jetFun])
  map_mul' s t := TrivSqZeroExt.ext (by simp [jetFun]) (funext fun i => by
    simp only [jetFun, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, op_smul_fun, op_smul_self,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [evalGlobal_fst_eq s i, evalGlobal_fst_eq t i]
    simp only [Pi.zero_apply, zero_add])

def aToDeg0 : A →+* QGrad 0 where
  toFun a := ⟨algebraMap A Q a, MvPolynomial.C a, MvPolynomial.isHomogeneous_C (Fin 3) a, rfl⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)

def aToGlobal : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫
    (Proj.toSpecZero QGrad ≫ Spec.map (CommRingCat.ofHom aToDeg0)).appTop).hom

lemma toAway_aToGlobal {f : Q} {m : ℕ} (hf : f ∈ QGrad m) (hm : 0 < m) (a : A) :
    (((Proj.basicOpen QGrad f).ι.appTop ≫
      (Proj.basicOpenIsoSpec QGrad f hf hm).inv.appTop ≫
      (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away QGrad f))).hom).hom (aToGlobal a)) =
    HomogeneousLocalization.fromZeroRingHom QGrad (Submonoid.powers f) (aToDeg0 a) := by
  let gHom := (HomogeneousLocalization.fromZeroRingHom QGrad (Submonoid.powers f)).comp aToDeg0
  have hmor : Proj.awayι QGrad f hf hm ≫
      (Proj.toSpecZero QGrad ≫ Spec.map (CommRingCat.ofHom aToDeg0)) =
      Spec.map (CommRingCat.ofHom gHom) := by
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have happ := congrArg (fun g => ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop ≫
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away QGrad f))).hom).hom a) hmor
  have hrhs : ((Scheme.ΓSpecIso (.of A)).inv ≫
      ((Spec.map (CommRingCat.ofHom gHom)).appTop ≫
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away QGrad f))).hom)).hom a =
      gHom a := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]; rfl
  exact happ.trans hrhs

lemma evalGlobal_aToGlobal (i : Fin 3) (a : A) :
    evalGlobal i (aToGlobal a) = aEval i a := by
  have haw : chartToGlobal i (aToGlobal a) =
      HomogeneousLocalization.fromZeroRingHom QGrad (Submonoid.powers (xVar i)) (aToDeg0 a) :=
    (chartToGlobalGen_apply QGrad (xVar i) (xVar_mem i) (aToGlobal a)).trans
      (toAway_aToGlobal (xVar_mem i) Nat.one_pos a)
  dsimp only [evalGlobal, chartEval, RingHom.comp_apply]
  rw [haw]
  have hone : (1 : Q) ∈ Submonoid.powers (xVar i) := one_mem _
  have hmk : HomogeneousLocalization.fromZeroRingHom QGrad (Submonoid.powers (xVar i)) (aToDeg0 a) =
      HomogeneousLocalization.mk ⟨0, aToDeg0 a, ⟨1, SetLike.GradedOne.one_mem⟩, hone⟩ := rfl
  rw [hmk, awayEval_mk (qEval i) (xVar i) (qEval_xVar_self i ▸ isUnit_one) 0
    (aToDeg0 a) ⟨1, SetLike.GradedOne.one_mem⟩ hone (map_one _)]
  change (qEval i) (Ideal.Quotient.mk hypIdeal (MvPolynomial.C a)) = aEval i a
  simp [qEval, qLift]

lemma chartCover_eq_top : (⨆ i : Fin 3, chartOpen i) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall
  push Not at hall
  have hx : ∀ i : Fin 3, xVar i ∈ x.asHomogeneousIdeal := fun i =>
    Classical.not_not.mp (show xVar i ∉ x.asHomogeneousIdeal → False from hall i)
  have hirr : HomogeneousIdeal.irrelevant QGrad ≤ x.asHomogeneousIdeal := by
    intro y hy
    change (DirectSum.decompose QGrad y 0 : Q) = 0 at hy
    rw [← DirectSum.sum_support_decompose QGrad y]
    refine x.asHomogeneousIdeal.toIdeal.sum_mem fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0; rw [hy]; exact x.asHomogeneousIdeal.toIdeal.zero_mem
    · rcases DirectSum.decompose QGrad y d with ⟨_, ⟨p, hp, rfl⟩⟩
      have hpq : qMk p = qMk (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) :=
        congrArg qMk p.as_sum
      change qMk p ∈ x.asHomogeneousIdeal.toIdeal
      rw [hpq, map_sum]
      refine x.asHomogeneousIdeal.toIdeal.sum_mem fun e he => ?_
      have hpos : ∃ i : Fin 3, 0 < e i := by
        by_contra h0; push Not at h0
        have h := hp (MvPolynomial.mem_support_iff.mp he)
        change (e.sum fun i c => c • 1) = d at h
        have he0 : e = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h0 i)
        have hz : (e.sum fun _ c => c • 1) = 0 := by rw [he0]; rfl
        exact hd0 (h.symm.trans hz)
      obtain ⟨i, hi⟩ := hpos
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
      refine x.asHomogeneousIdeal.toIdeal.mul_mem_left _ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine x.asHomogeneousIdeal.toIdeal.mul_mem_right _ ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
      rw [hm, map_pow, pow_succ]
      exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hx i)
  exact x.not_irrelevant_le hirr

lemma vA_zero_on_overlap (j : Fin 3) (hj : j ≠ 0) :
    X.presheaf.map (homOfLE (inf_le_left : chartOpen 0 ⊓ chartOpen j ≤ chartOpen 0)).op
      (X.presheaf.map (homOfLE (le_top : chartOpen 0 ≤ ⊤)).op (aToGlobal vA)) = 0 := by
  let U0j : X.Opens := Proj.basicOpen QGrad (xVar 0 * xVar j)
  have hinf : chartOpen 0 ⊓ chartOpen j = U0j :=
    (ProjectiveSpectrum.basicOpen_mul QGrad (xVar 0) (xVar j)).symm
  have hmem : xVar 0 * xVar j ∈ QGrad 2 := SetLike.GradedMul.mul_mem (xVar_mem 0) (xVar_mem j)
  let iso0j := Proj.basicOpenIsoSpec QGrad (xVar 0 * xVar j) hmem (by norm_num)
  have hzero_away : HomogeneousLocalization.fromZeroRingHom QGrad
      (Submonoid.powers (xVar 0 * xVar j)) (aToDeg0 vA) = 0 := by
    apply HomogeneousLocalization.val_injective
    let oneP : Submonoid.powers (xVar 0 * xVar j) := ⟨1, one_mem _⟩
    have hmk : (HomogeneousLocalization.fromZeroRingHom QGrad
        (Submonoid.powers (xVar 0 * xVar j)) (aToDeg0 vA)).val =
        Localization.mk (algebraMap A Q vA) oneP := rfl
    have hkill : xVar 0 * xVar j * algebraMap A Q vA = 0 := by
      change qMk (MvPolynomial.X 0 * MvPolynomial.X j * MvPolynomial.C vA) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      fin_cases j
      · exact absurd rfl hj
      · have heq : MvPolynomial.X 0 * MvPolynomial.X (1 : Fin 3) * MvPolynomial.C vA =
            MvPolynomial.X 0 * hypForms 1 := by simp [hypForms]; ring
        change MvPolynomial.X 0 * MvPolynomial.X (1 : Fin 3) * MvPolynomial.C vA ∈ hypIdeal
        rw [heq]; exact hypIdeal.mul_mem_left _ (Ideal.subset_span ⟨1, rfl⟩)
      · have heq : MvPolynomial.X 0 * MvPolynomial.X (2 : Fin 3) * MvPolynomial.C vA =
            MvPolynomial.X 0 * hypForms 2 - MvPolynomial.X 2 * hypForms 0 := by
          simp [hypForms, map_add]; ring
        change MvPolynomial.X 0 * MvPolynomial.X (2 : Fin 3) * MvPolynomial.C vA ∈ hypIdeal
        rw [heq]
        exact hypIdeal.sub_mem (hypIdeal.mul_mem_left _ (Ideal.subset_span ⟨2, rfl⟩))
          (hypIdeal.mul_mem_left _ (Ideal.subset_span ⟨0, rfl⟩))
    have hz0 : (0 : HomogeneousLocalization.Away QGrad (xVar 0 * xVar j)).val =
        Localization.mk 0 oneP :=
      HomogeneousLocalization.val_zero.trans
        (@Localization.mk_zero Q _ (Submonoid.powers (xVar 0 * xVar j)) oneP).symm
    rw [hmk, hz0, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨xVar 0 * xVar j, 1, pow_one _⟩, ?_⟩
    change xVar 0 * xVar j * (1 * algebraMap A Q vA) = xVar 0 * xVar j * (1 * 0)
    rw [one_mul, mul_zero, mul_zero, hkill]
  have hU0j_top : U0j.ι.appTop (aToGlobal vA) = 0 := by
    let eIso : Γ(U0j.toScheme, ⊤) ≅
        CommRingCat.of (HomogeneousLocalization.Away QGrad (xVar 0 * xVar j)) :=
      { hom := iso0j.inv.appTop
        inv := iso0j.hom.appTop
        hom_inv_id := by rw [← Scheme.Hom.comp_appTop, iso0j.hom_inv_id, Scheme.Hom.id_appTop]
        inv_hom_id := by rw [← Scheme.Hom.comp_appTop, iso0j.inv_hom_id, Scheme.Hom.id_appTop] }
        ≪≫ Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away QGrad (xVar 0 * xVar j)))
    apply eIso.commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact (toAway_aToGlobal hmem (by norm_num) vA).trans hzero_away
  have hU0j : X.presheaf.map (homOfLE (le_top : U0j ≤ ⊤)).op (aToGlobal vA) = 0 := by
    have hcomp : U0j.ι.appTop ≫ U0j.topIso.hom =
        X.presheaf.map (homOfLE (le_top : U0j ≤ ⊤)).op :=
      (Iso.eq_comp_inv U0j.topIso).mp U0j.ι_appTop
    rw [← hcomp, CommRingCat.comp_apply, hU0j_top, map_zero]
  have hback : X.presheaf.map (homOfLE (inf_le_left : chartOpen 0 ⊓ chartOpen j ≤ chartOpen 0)).op
      (X.presheaf.map (homOfLE (le_top : chartOpen 0 ≤ ⊤)).op (aToGlobal vA)) =
      X.presheaf.map (homOfLE (le_of_eq hinf)).op
        (X.presheaf.map (homOfLE (le_top : U0j ≤ ⊤)).op (aToGlobal vA)) := by
    simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  rw [hback, hU0j, map_zero]

def gluedFamily (i : Fin 3) : Γ(X, chartOpen i) :=
  if i = 0 then X.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op (aToGlobal vA) else 0

lemma gluedFamily_compat (i j : Fin 3) :
    X.presheaf.map (homOfLE (inf_le_left : chartOpen i ⊓ chartOpen j ≤ chartOpen i)).op
      (gluedFamily i) =
    X.presheaf.map (homOfLE (inf_le_right : chartOpen i ⊓ chartOpen j ≤ chartOpen j)).op
      (gluedFamily j) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; rfl
  · subst hi
    simp only [gluedFamily, ↓reduceIte, if_neg hj, map_zero]
    exact vA_zero_on_overlap j hj
  · subst hj
    simp only [gluedFamily, ↓reduceIte, if_neg hi, map_zero]
    symm
    have h := congrArg
      (X.presheaf.map (homOfLE (le_of_eq (inf_comm (chartOpen i) (chartOpen 0)))).op)
      (vA_zero_on_overlap i hi)
    rw [map_zero] at h
    exact (by simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] : X.presheaf.map _ (X.presheaf.map _ _) = _).trans h
  · simp [gluedFamily, hi, hj]

def gluedSection : Γ(X, ⊤) :=
  (X.sheaf.existsUnique_gluing' (fun i : Fin 3 => chartOpen i) ⊤
    (fun _ => homOfLE le_top) (by rw [chartCover_eq_top]) gluedFamily gluedFamily_compat).choose

lemma jetHom_surjective : Function.Surjective jetHom := by
  have hres : ∀ i : Fin 3,
      X.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op gluedSection = gluedFamily i :=
    (X.sheaf.existsUnique_gluing' (fun i : Fin 3 => chartOpen i) ⊤
      (fun _ => homOfLE le_top) (by rw [chartCover_eq_top]) gluedFamily
      gluedFamily_compat).choose_spec.1
  have happTop_eq : ∀ (i : Fin 3) (s : Γ(X, ⊤)),
      (chartOpen i).ι.appTop s =
        (chartOpen i).topIso.inv.hom (X.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op s) := by
    intro i s
    have hcomp : (chartOpen i).ι.appTop =
        X.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op ≫ (chartOpen i).topIso.inv :=
      (chartOpen i).ι_appTop
    rw [hcomp, CommRingCat.comp_apply]
  have heval_glued : ∀ i : Fin 3, evalGlobal i gluedSection = if i = 0 then eps else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have h0 : (chartOpen 0).ι.appTop gluedSection = (chartOpen 0).ι.appTop (aToGlobal vA) := by
        rw [happTop_eq, happTop_eq, hres 0]; simp [gluedFamily]
      have hct : chartToGlobal 0 gluedSection = chartToGlobal 0 (aToGlobal vA) :=
        chartToGlobalGen_eq_of_appTop QGrad (xVar 0) (xVar_mem 0) h0
      rw [if_pos rfl]
      have heq0 : evalGlobal 0 gluedSection = evalGlobal 0 (aToGlobal vA) :=
        congrArg (awayEval (qEval 0) (xVar 0) (qEval_xVar_self 0 ▸ isUnit_one)) hct
      rw [heq0, evalGlobal_aToGlobal]
      simp [aEval, vA]
    · have h0 : (chartOpen i).ι.appTop gluedSection = (chartOpen i).ι.appTop 0 := by
        rw [map_zero, happTop_eq, hres i]; simp [gluedFamily, hi]
      have hct : chartToGlobal i gluedSection = 0 :=
        (chartToGlobalGen_eq_of_appTop QGrad (xVar i) (xVar_mem i) h0).trans (map_zero _)
      rw [if_neg hi]
      change awayEval (qEval i) (xVar i) (qEval_xVar_self i ▸ isUnit_one)
        (chartToGlobal i gluedSection) = 0
      rw [hct, map_zero]
  have hjet_glued : jetHom gluedSection = TrivSqZeroExt.inr ![1, 0, 0] :=
    TrivSqZeroExt.ext (by simp [jetHom, jetFun, heval_glued, eps])
      (funext fun i => by fin_cases i <;> simp [jetHom, jetFun, heval_glued, eps])
  have hjet_c : ∀ c : k, jetHom (aToGlobal (MvPolynomial.C c)) = TrivSqZeroExt.inl c := fun c =>
    TrivSqZeroExt.ext (by simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval])
      (funext fun i => by fin_cases i <;> simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval])
  have hjet_u : jetHom (aToGlobal uA) = TrivSqZeroExt.inr ![0, 1, 1] :=
    TrivSqZeroExt.ext (by simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval, uA, eps])
      (funext fun i => by fin_cases i <;> simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval, uA, eps])
  have hjet_v : jetHom (aToGlobal vA) = TrivSqZeroExt.inr ![1, 0, 1] :=
    TrivSqZeroExt.ext (by simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval, vA, eps])
      (funext fun i => by fin_cases i <;> simp [jetHom, jetFun, evalGlobal_aToGlobal, aEval, vA, eps])
  intro z
  let w := z.snd
  let c0 : k := w 0 + w 1 + w 2
  let c1 : k := w 1
  let c2 : k := w 1 + w 2
  refine ⟨aToGlobal (MvPolynomial.C z.fst + MvPolynomial.C c1 * uA + MvPolynomial.C c2 * vA) +
      aToGlobal (MvPolynomial.C c0) * gluedSection, ?_⟩
  simp only [map_add, map_mul, hjet_c, hjet_u, hjet_v, hjet_glued]
  refine TrivSqZeroExt.ext (by simp) (funext fun i => ?_)
  fin_cases i
  · simp [c0, c1, c2]
    calc w 1 + w 2 + (w 0 + w 1 + w 2) = w 0 + (w 1 + w 1) + (w 2 + w 2) := by ring
      _ = w 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero, add_zero]
  · simp [c0, c1, c2, w]
  · simp [c0, c1, c2]
    calc w 1 + (w 1 + w 2) = (w 1 + w 1) + w 2 := by ring
      _ = w 2 := by rw [charTwo_add_self, zero_add]

lemma no_surjective_hom (φ : A →+* Γ(X, ⊤)) : ¬ Function.Surjective φ := by
  intro hφ
  let ψ : A →+* T := jetHom.comp φ
  have hψ : Function.Surjective ψ := jetHom_surjective.comp hφ
  let m₀ : Fin 3 → k := (ψ uA).snd
  let m₁ : Fin 3 → k := (ψ vA).snd
  let W : Submodule k (Fin 3 → k) := Submodule.span k ({m₀, m₁} : Set (Fin 3 → k))
  let B : Subring T :=
    { carrier := { z : T | z.snd ∈ W }
      zero_mem' := W.zero_mem
      one_mem' := W.zero_mem
      add_mem' := fun {a b} ha hb => W.add_mem ha hb
      neg_mem' := fun {a} ha => W.neg_mem ha
      mul_mem' := fun {a b} ha hb => by
        change a.fst • b.snd + MulOpposite.op b.fst • a.snd ∈ W
        rw [op_smul_fun]
        exact W.add_mem (W.smul_mem a.fst hb) (W.smul_mem b.fst ha) }
  have hmem : ∀ P : A, ψ P ∈ B := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
      change (ψ (MvPolynomial.C (e ^ 2))).snd ∈ W
      rw [sq, map_mul, map_mul, TrivSqZeroExt.snd_mul, op_smul_fun]
      have hz : (ψ (MvPolynomial.C e)).fst • (ψ (MvPolynomial.C e)).snd +
          (ψ (MvPolynomial.C e)).fst • (ψ (MvPolynomial.C e)).snd = 0 :=
        funext fun _ => charTwo_add_self _
      rw [hz]; exact W.zero_mem
    | add P₁ P₂ h₁ h₂ => rw [map_add]; exact B.add_mem h₁ h₂
    | mul_X P₁ b h₁ =>
      rw [map_mul]
      refine B.mul_mem h₁ ?_
      fin_cases b
      · exact Submodule.subset_span (Set.mem_insert m₀ {m₁})
      · exact Submodule.subset_span (Set.mem_insert_of_mem m₀ rfl)
  have hWtop : W = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨P, hP⟩ := hψ (TrivSqZeroExt.inr w)
    have hB : (ψ P).snd ∈ W := hmem P
    rwa [hP, TrivSqZeroExt.snd_inr] at hB
  have hle : Module.finrank k (Fin 3 → k) ≤ 2 := by
    rw [← finrank_top k (Fin 3 → k), ← hWtop]
    exact le_trans (finrank_span_le_card ({m₀, m₁} : Set (Fin 3 → k)))
      (by simpa using Finset.card_insert_le m₀ ({m₁} : Finset (Fin 3 → k)))
  have h3 : Module.finrank k (Fin 3 → k) = 3 := Module.finrank_fin_fun k
  omega

lemma nonempty_X : Nonempty X := by
  let pt : Spec (.of D) ⟶ X :=
    Spec.map (CommRingCat.ofHom (awayEval (qEval 0) (xVar 0) (qEval_xVar_self 0 ▸ isUnit_one))) ≫
      (chartIso 0).inv ≫ (chartOpen 0).ι
  exact Nonempty.map pt inferInstance

theorem disproof : ¬ (type_of% @OMA.S_mo_243634.main) := by
  intro hmain
  obtain ⟨φ, hφ⟩ := @hmain 2 instFactPrime2 A _ _ _ _ 2 3 hypForms hypForms_homog
    instGradedRingQGrad nonempty_X
  exact no_surjective_hom φ hφ

end

end Mo243634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243634.main) :=
  Mo243634.disproof
