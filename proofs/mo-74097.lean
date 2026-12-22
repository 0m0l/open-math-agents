import OMAStatements.S_mo_74097
import Mathlib

-- Problem: mo-74097
-- Upstream: https://mathoverflow.net/questions/74097
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_74097
namespace OMA.Aux_mo_74097
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

omit [IsDomain R] in
lemma divInj (h : ∀ a : R, a ≠ 0 → ∀ x : P, ∃ y : P, a • y = x) :
    Module.Injective R P := by
  apply Module.Baer.injective
  intro I f
  let a := Submodule.IsPrincipal.generator I
  let z : I := ⟨a, Submodule.IsPrincipal.generator_mem I⟩
  have hh : ∃ y : P, a • y = f z := by
    by_cases ha : a = 0
    · have hz : z = 0 := Subtype.ext ha
      exact ⟨0, by rw [hz, map_zero, smul_zero]⟩
    exact h a ha _
  obtain ⟨y, hy⟩ := hh
  refine ⟨LinearMap.id.smulRight y, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
  have he : (⟨x,hx⟩ : I) = s • z := Subtype.ext hs
  change x • y = _
  rw [he, map_smul, ← hy]
  exact (congrArg (fun t : R => t • y) hs).trans (smul_assoc s a y)

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma nz {a : R} (ha : a ≠ 0) : algebraMap R (FractionRing R) a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ha

omit [IsPrincipalIdealRing R] in
lemma divQ (a : R) (ha : a ≠ 0) (x : FractionRing R) :
    ∃ y : FractionRing R, a • y = x :=
  ⟨_, by rw [Algebra.smul_def]; exact mul_inv_cancel_left₀ (nz ha) x⟩

lemma injQ : Module.Injective R (FractionRing R) := divInj divQ
lemma injD : Module.Injective R (QModR R) := by
  apply divInj
  intro a ha x
  obtain ⟨t,rfl⟩ := (rSubQ R).mkQ_surjective x
  obtain ⟨y,hy⟩ := divQ a ha t
  exact ⟨_, (map_smul (rSubQ R).mkQ a y).symm.trans (congrArg _ hy)⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma factor (inj : Module.Injective R P) (d : M →ₗ[R] N) (f : M →ₗ[R] P)
    (hf : ∀ x, d x = 0 → f x = 0) : ∃ g : N →ₗ[R] P, ∀ x, g (d x) = f x := by
  let u := d.ker.liftQ f (fun x hx => hf x hx)
  obtain ⟨g,hg⟩ := inj.out d.range.subtype Subtype.val_injective
    (u.comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨g, fun x => ?_⟩
  have h := hg (d.rangeRestrict x)
  change g (d x) = u (d.quotKerEquivRange.symm ⟨d x,_⟩) at h
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at h
  exact h

omit [IsPrincipalIdealRing R] in
lemma liftD [Module.Free R M] (g : M →ₗ[R] QModR R) :
    ∃ h : M →ₗ[R] FractionRing R, ∀ x, projQ R (h x) = g x := by
  obtain ⟨h,hh⟩ := Module.projective_lifting_property (projQ R) g (rSubQ R).mkQ_surjective
  exact ⟨h, LinearMap.congr_fun hh⟩

omit [IsPrincipalIdealRing R] in
lemma inc : Function.Injective (inclR R) := IsFractionRing.injective R _
omit [IsPrincipalIdealRing R] in
lemma integral (f : M →ₗ[R] FractionRing R) (hf : ∀ x, projQ R (f x) = 0) :
    ∃ g : M →ₗ[R] R, ∀ x, inclR R (g x) = f x := by
  choose g hg using fun x => (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp (hf x)
  exact ⟨{ toFun := g
           map_add' := fun x y => inc (by rw [map_add, hg, hg, hg, map_add])
           map_smul' := fun r x => inc (by simp only [RingHom.id_apply, map_smul, hg]) }, hg⟩

variable {A : CochainComplexR R} {n : ℤ}
abbrev iq (A : CochainComplexR R) (n : ℤ) := (homICoboundaryMap A n).range.mkQ
omit [IsPrincipalIdealRing R] in
lemma ev (c : HomICocycle A n) (z : cocycles A (n+1)) :
    inclR R (evalMap A n (iq A n c) ((coboundaries A n).mkQ z)) = c.val.1 z.val := by
  unfold evalMap
  dsimp only [iq, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hh : ∃ r, inclR R r = c.val.1 z.val := by
    have h := LinearMap.congr_fun (congrArg Prod.snd c.isCocycle) z.val
    change projQ R (c.val.1 z.val) + c.val.2 (A.d (n+1) z.val) = 0 at h
    rw [show A.d (n+1) z.val = 0 from z.property, map_zero, add_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  exact Classical.choose_spec hh

omit [IsPrincipalIdealRing R] in
lemma second (c : HomICocycle A n) (x : A.X (n+1)) :
    projQ R (c.val.1 x) + c.val.2 (A.d (n+1) x) = 0 :=
  LinearMap.congr_fun (congrArg Prod.snd c.isCocycle) x

omit [IsPrincipalIdealRing R] in
lemma same (c b : HomICocycle A n) (h : A.X (n+1+1) →ₗ[R] FractionRing R)
    (k : A.X (n+1+1+1) →ₗ[R] QModR R)
    (h₁ : ∀ x, -h (A.d (n+1) x) = c.val.1 x - b.val.1 x)
    (h₂ : ∀ w, projQ R (h w) + k (A.d (n+1+1) w) = c.val.2 w - b.val.2 w) :
    iq A n c = iq A n b := by
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(h,k), (HomICocycle.mk.injEq _ _ _ _).mpr ?_⟩
  simp only [sub_eq_add_neg] at h₁ h₂
  exact Prod.ext (LinearMap.ext h₁) (LinearMap.ext h₂)

abbrev rq (A : CochainComplexR R) (n : ℤ) := (homRCoboundaryMap A n).range.mkQ
omit [IsPrincipalIdealRing R] in
lemma rep (c : HomRCocycle A n) :
    ∃ b : HomICocycle A n, coaugCohom A n (rq A n c) = iq A n b ∧
      b.val = ((inclR R).comp c.val,0) := by
  unfold coaugCohom
  exact ⟨_,rfl,rfl⟩

omit [IsPrincipalIdealRing R] in
lemma bij (fr : ∀ i, Module.Free R (A.X i)) : Function.Bijective (coaugCohom A n) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    obtain ⟨c,rfl⟩ := (homRCoboundaryMap A n).range.mkQ_surjective q
    obtain ⟨b,hb,hv⟩ := rep c
    change coaugCohom A n (rq A n c) = 0 at hq
    rw [hb] at hq
    obtain ⟨⟨h,k⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    rw [← he] at hv
    obtain ⟨l,hl⟩ := liftD k
    obtain ⟨g,hg⟩ := integral (h + l.comp (A.d (n+1+1))) (by
      intro w
      rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, hl]
      exact LinearMap.congr_fun (congrArg Prod.snd hv) w)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨g, (HomRCocycle.mk.injEq _ _ _ _).mpr (LinearMap.ext fun x => inc ?_)⟩
    change inclR R (-g (A.d (n+1) x)) = _
    rw [map_neg, hg, LinearMap.add_apply, LinearMap.comp_apply, A.d_comp_d, map_zero, add_zero]
    exact LinearMap.congr_fun (congrArg Prod.fst hv) x
  · intro q
    obtain ⟨c,rfl⟩ := (homICoboundaryMap A n).range.mkQ_surjective q
    obtain ⟨h,hh⟩ := liftD c.val.2
    obtain ⟨g,hg⟩ := integral (c.val.1 + h.comp (A.d (n+1))) (by
      intro x
      rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, hh]
      exact second c x)
    have hc : homRDiff A n g = 0 := by
      ext x
      apply inc
      change inclR R (-g (A.d n x)) = inclR R 0
      rw [map_neg, hg, LinearMap.add_apply, LinearMap.comp_apply, A.d_comp_d, map_zero,
        add_zero, map_zero]
      exact LinearMap.congr_fun (congrArg Prod.fst c.isCocycle) x
    obtain ⟨b,hb,hv⟩ := rep (⟨g,hc⟩ : HomRCocycle A n)
    refine ⟨rq A n ⟨g,hc⟩, hb.trans (same c b h 0 ?_ ?_).symm⟩
    · intro x
      rw [hv]
      change _ = _ - inclR R (g x)
      rw [hg, LinearMap.add_apply, LinearMap.comp_apply, sub_add_cancel_left]
    · intro w
      rw [hv, hh, LinearMap.zero_apply, add_zero]
      exact (sub_zero _).symm

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma extend (inj : Module.Injective R P) (S : Submodule R M) (f : S →ₗ[R] P) :
    ∃ g : M →ₗ[R] P, ∀ z : S, g z.val = f z :=
  inj.out S.subtype Subtype.val_injective f

lemma onto : Function.Surjective (evalMap A n) := by
  intro u
  obtain ⟨f,hf⟩ := extend injQ (cocycles A (n+1))
    ((inclR R).comp (u.comp (coboundaries A n).mkQ))
  obtain ⟨g,hg⟩ := factor injD (A.d (n+1)) ((projQ R).comp f) (by
    intro x hx
    change projQ R (f x) = 0
    rw [hf ⟨x,hx⟩]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩)
  have hc : homIDiff A n (f,-g) = 0 := by
    apply Prod.ext
    · ext x
      change -f (A.d n x) = 0
      have hh := hf (coboundaryIntoZ A n x)
      have hz : (coboundaries A n).mkQ (coboundaryIntoZ A n x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
      simp only [LinearMap.comp_apply, hz, map_zero] at hh
      exact neg_eq_zero.mpr hh
    · ext x
      change projQ R (f x) + -g (A.d (n+1) x) = 0
      rw [hg, LinearMap.comp_apply, add_neg_cancel]
  refine ⟨iq A n ⟨(f,-g),hc⟩, LinearMap.ext fun q => ?_⟩
  obtain ⟨z,rfl⟩ := (coboundaries A n).mkQ_surjective q
  exact inc ((ev _ z).trans (hf z))

def pureS (A : CochainComplexR R) (n : ℤ) : Submodule R (HomICocycle A n) where
  carrier := {c | c.val.1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := show a.val.1 + b.val.1 = 0 by rw [show a.val.1 = 0 from ha,
    show b.val.1 = 0 from hb, add_zero]
  smul_mem' r a ha := show r • a.val.1 = 0 by rw [show a.val.1 = 0 from ha, smul_zero]

abbrev K (A : CochainComplexR R) (n : ℤ) := (evalMap A n).ker
abbrev T (A : CochainComplexR R) (n : ℤ) := TorsionCohom A (n+1)
abbrev B (A : CochainComplexR R) (n : ℤ) := coboundaries A (n+1)

def toK (A : CochainComplexR R) (n : ℤ) : pureS A n →ₗ[R] K A n :=
  ((iq A n).comp (pureS A n).subtype).codRestrict _ (by
    intro c
    change evalMap A n (iq A n c.val) = 0
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩ := (coboundaries A n).mkQ_surjective q
    apply inc
    rw [ev, show c.val.val.1 = 0 from c.property, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero])

def descend (c : pureS A n) : Cohom A (n+1) →ₗ[R] QModR R :=
  (B A n).liftQ (c.val.val.2.comp (cocycles A (n+1+1)).subtype) (by
    rintro z ⟨x,rfl⟩
    have h := second c.val x
    rw [show c.val.val.1 = 0 from c.property, LinearMap.zero_apply, map_zero, zero_add] at h
    exact h)

def restrictT (A : CochainComplexR R) (n : ℤ) :
    pureS A n →ₗ[R] (T A n →ₗ[R] QModR R) where
  toFun c := (descend c).comp (T A n).subtype
  map_add' a b := by
    ext ⟨q,hq⟩
    obtain ⟨w,rfl⟩ := (B A n).mkQ_surjective q
    rfl
  map_smul' r a := by
    ext ⟨q,hq⟩
    obtain ⟨w,rfl⟩ := (B A n).mkQ_surjective q
    rfl

lemma normalize (c : HomICocycle A n) (hc : iq A n c ∈ K A n) :
    ∃ (b : pureS A n) (h : A.X (n+1+1) →ₗ[R] FractionRing R),
      toK A n b = ⟨iq A n c,hc⟩ ∧ (∀ x, h (A.d (n+1) x) = c.val.1 x) ∧
      ∀ w, b.val.val.2 w = c.val.2 w + projQ R (h w) := by
  obtain ⟨h,hh⟩ := factor injQ (A.d (n+1)) c.val.1 (by
    intro x hx
    have e := ev c ⟨x,hx⟩
    rw [show evalMap A n (iq A n c) = 0 from hc, LinearMap.zero_apply, map_zero] at e
    exact e.symm)
  let b := c + homICoboundaryMap A n (h,0)
  have hb : b ∈ pureS A n := by
    change b.val.1 = 0
    ext x
    change c.val.1 x + -h (A.d (n+1) x) = 0
    rw [hh, add_neg_cancel]
  refine ⟨⟨b,hb⟩,h,Subtype.ext ?_,hh,fun w => ?_⟩
  · change iq A n (c + _) = iq A n c
    rw [map_add, show iq A n (homICoboundaryMap A n (h,0)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩, add_zero]
  · change c.val.2 w + (projQ R (h w) + 0) = _
    rw [add_zero]

lemma surK : Function.Surjective (toK A n) := by
  rintro ⟨q,hq⟩
  obtain ⟨c,rfl⟩ := (homICoboundaryMap A n).range.mkQ_surjective q
  obtain ⟨b,_,hb,_⟩ := normalize c hq
  exact ⟨b,hb⟩

lemma surT : Function.Surjective (restrictT A n) := by
  intro u
  obtain ⟨v,hv⟩ := extend injD (T A n) u
  obtain ⟨g,hg⟩ := extend injD (cocycles A (n+1+1)) (v.comp (B A n).mkQ)
  have hc : homIDiff A n (0,g) = 0 := by
    apply Prod.ext
    · ext x
      exact neg_zero
    · ext x
      change projQ R 0 + g (A.d (n+1) x) = 0
      have h := hg (coboundaryIntoZ A (n+1) x)
      rw [LinearMap.comp_apply, show (B A n).mkQ (coboundaryIntoZ A (n+1) x) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩, map_zero] at h
      rw [map_zero, zero_add]
      exact h
  refine ⟨⟨⟨(0,g),hc⟩,rfl⟩,LinearMap.ext ?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨w,rfl⟩ := (B A n).mkQ_surjective q
  exact (hg w).trans (hv ⟨_,hq⟩)

omit [IsPrincipalIdealRing R] in
lemma kill (f : M →ₗ[R] FractionRing R) (x : M) (hx : x ∈ Submodule.torsion R M) :
    f x = 0 := by
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have h : (a : R) • x = 0 := ha
  have e := congrArg f h
  rw [map_smul, map_zero, Algebra.smul_def] at e
  exact (mul_eq_zero.mp e).resolve_left (nz (nonZeroDivisors.ne_zero a.property))

omit [IsPrincipalIdealRing R] in
lemma forward : (toK A n).ker ≤ (restrictT A n).ker := by
  intro b hb
  have hz : iq A n b.val = 0 := congrArg Subtype.val (show toK A n b = 0 from hb)
  obtain ⟨⟨h,k⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have hf : ∀ x, h (A.d (n+1) x) = 0 := by
    intro x
    have e : b.val.val.1 = 0 := b.property
    rw [← he] at e
    exact neg_eq_zero.mp (LinearMap.congr_fun e x)
  let f := (B A n).liftQ (h.comp (cocycles A (n+1+1)).subtype)
    (by rintro z ⟨x,rfl⟩; exact hf x)
  change restrictT A n b = 0
  apply LinearMap.ext
  rintro ⟨q,hq⟩
  obtain ⟨w,rfl⟩ := (B A n).mkQ_surjective q
  have hw : h w.val = 0 := kill f _ hq
  change b.val.val.2 w.val = 0
  rw [← he]
  change projQ R (h w.val) + k (A.d (n+1+1) w.val) = 0
  rw [hw, show A.d (n+1+1) w.val = 0 from w.property, map_zero, map_zero, add_zero]

lemma backward [Module.Finite R (Cohom A (n+1))] :
    (restrictT A n).ker ≤ (toK A n).ker := by
  intro b hb
  let S := Submodule.torsion R (Cohom A (n+1))
  have hs : S ≤ (descend b).ker := by
    intro x hx
    exact LinearMap.congr_fun (show restrictT A n b = 0 from hb) ⟨x,hx⟩
  have : Module.Free R (Cohom A (n+1) ⧸ S) := Module.free_of_finite_type_torsion_free'
  obtain ⟨l,hl⟩ := liftD (S.liftQ (descend b) hs)
  obtain ⟨h,hh⟩ := extend injQ (cocycles A (n+1+1))
    (l.comp (S.mkQ.comp (B A n).mkQ))
  obtain ⟨k,hk⟩ := factor injD (A.d (n+1+1)) (b.val.val.2 - (projQ R).comp h) (by
    intro w hw
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hh ⟨w,hw⟩, LinearMap.comp_apply, hl]
    exact sub_self _)
  change toK A n b = 0
  apply Subtype.ext
  change iq A n b.val = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(h,k),(HomICocycle.mk.injEq _ _ _ _).mpr (Prod.ext ?_ ?_)⟩
  · rw [show b.val.val.1 = 0 from b.property]
    ext x
    change -h (A.d (n+1) x) = 0
    have e := hh (coboundaryIntoZ A (n+1) x)
    simp only [LinearMap.comp_apply, show (B A n).mkQ (coboundaryIntoZ A (n+1) x) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩, map_zero] at e
    exact neg_eq_zero.mpr e
  · ext w
    change projQ R (h w) + k (A.d (n+1+1) w) = _
    rw [hk, LinearMap.sub_apply, LinearMap.comp_apply, add_sub_cancel]

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma compareMaps (f : M →ₗ[R] N) (g : M →ₗ[R] P) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (he : f.ker = g.ker) :
    ∃ e : N ≃ₗ[R] P, ∀ x, e (f x) = g x := by
  let l := f.ker.liftQ g he.le
  have hl : Function.Bijective l := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro q hq
      obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero _).mpr (he.ge hq)
    · intro p
      obtain ⟨x,rfl⟩ := hg p
      exact ⟨f.ker.mkQ x,rfl⟩
  refine ⟨(f.quotKerEquivOfSurjective hf).symm.trans (LinearEquiv.ofBijective l hl),fun x => ?_⟩
  change l ((f.quotKerEquivOfSurjective hf).symm (f x)) = _
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk f hf x, LinearEquiv.symm_apply_apply]
  rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma splitMap [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Nonempty (M ≃ₗ[R] N × f.ker) := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have h : ∀ x, f (s x) = x := LinearMap.congr_fun hs
  let l := s.coprod f.ker.subtype
  have hl : Function.Bijective l := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨x,y⟩ he
      change s x + y.val = 0 at he
      have e := congrArg f he
      rw [map_add, h, show f y.val = 0 from y.property, add_zero, map_zero] at e
      subst x
      rw [map_zero, zero_add] at he
      exact Prod.ext rfl (Subtype.ext he)
    · intro x
      refine ⟨(f x,⟨x - s (f x),show f (x - s (f x)) = 0 by rw [map_sub,h,sub_self]⟩),?_⟩
      exact add_sub_cancel _ _
  exact ⟨(LinearEquiv.ofBijective l hl).symm⟩

lemma pairing [Module.Finite R (Cohom A (n+1))] :
    ∃ e : K A n ≃ₗ[R] (T A n →ₗ[R] QModR R), ∀ b, e (toK A n b) = restrictT A n b :=
  compareMaps _ _ surK surT (le_antisymm forward backward)

end
end OMA.Aux_mo_74097

open OMA.Aux_mo_74097

theorem OMA.solution : type_of% @OMA.S_mo_74097.main := by
  intro R _ _ _ A fr n
  have hb := bij (n := n) fr
  have hs := onto (A := A) (n := n)
  refine ⟨hb,hs,?_,?_⟩
  · intro fin
    obtain ⟨e,he⟩ := pairing (A := A) (n := n)
    refine ⟨e,?_⟩
    intro c hc w hw r hr x hx
    obtain ⟨b,h,hb',hh,hg⟩ := normalize c hc
    have eq : h w.val = (algebraMap R (FractionRing R) r)⁻¹ * c.val.1 x := by
      rw [← hh, ← hx, map_smul, Algebra.smul_def, inv_mul_cancel_left₀ (nz hr)]
    change e ⟨iq A n c,hc⟩ _ = _
    rw [← hb', he, ← eq]
    exact hg w.val
  · intro fin fin'
    obtain ⟨e,_⟩ := pairing (A := A) (n := n)
    have : Module.Free R (Cohom A n →ₗ[R] R) := Module.free_of_finite_type_torsion_free'
    obtain ⟨s⟩ := splitMap _ hs
    exact ⟨(LinearEquiv.ofBijective _ hb).trans
      (s.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) e))⟩
