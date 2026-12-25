import OMAStatements.S_mo_165722
import Mathlib

open OMA.S_mo_165722
namespace OMA_Helpers
noncomputable section

open AlgebraicGeometry

abbrev V := PowerSeries ℚ
abbrev K := LaurentSeries ℚ
abbrev Q := K ⧸ LinearMap.range (Algebra.linearMap V K)
abbrev ι := algebraMap V K

inductive I where
  | l | r | t
  deriving DecidableEq
open I

instance : Fintype I := ⟨{l,r,t}, by intro i; cases i <;> simp⟩

def leI : I → I → Prop
  | _, t => True
  | l, l | r, r => True
  | _, _ => False

def joinI : I → I → I
  | l, l => l
  | r, r => r
  | _, _ => t

instance : SemilatticeSup I where
  le := leI
  sup := joinI
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [leI]
  le_antisymm a b := by cases a <;> cases b <;> simp [leI]
  le_sup_left a b := by cases a <;> cases b <;> trivial
  le_sup_right a b := by cases a <;> cases b <;> trivial
  sup_le a b c := by cases a <;> cases b <;> cases c <;> simp [leI, joinI]

def R : I → CommRingCat.{0}
  | l | r => CommRingCat.of V
  | t => CommRingCat.of K

def ρ : ∀ {i j : I}, i ≤ j → R i →+* R j
  | l, l, _ | r, r, _ => RingHom.id V
  | t, t, _ => RingHom.id K
  | l, t, _ | r, t, _ => ι
  | l, r, h | r, l, h | t, l, h | t, r, h => False.elim h

open CategoryTheory in
lemma specId (A : CommRingCat.{0}) :
    Spec.map (CommRingCat.ofHom (RingHom.id A)) = 𝟙 (Spec A) :=
  Spec.map_id A

lemma rangeId (A : CommRingCat.{0}) :
    Set.range (Spec.map (CommRingCat.ofHom (RingHom.id A))).base = Set.univ := by
  rw [specId]
  exact Set.range_id

def X : Cover I where
  ring := R
  res := ρ
  res_id i x := by cases i <;> rfl
  res_comp {i j k} h g x := by
    cases i <;> cases j <;> cases k <;> first | exact False.elim h | exact False.elim g | rfl
  open_res {i j} h := by
    have H : IsOpenImmersion (Spec.map (CommRingCat.ofHom ι)) :=
      IsOpenImmersion.of_isLocalization (S := K) (PowerSeries.X : V)
    have D (A : CommRingCat.{0}) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.id A))) := by
      rw [specId]
      infer_instance
    cases i <;> cases j <;> first | exact False.elim h | exact H | exact D (R l) | exact D (R t)
  inter {k i j} h g := by
    cases k <;> cases i <;> cases j <;> first | exact False.elim h | exact False.elim g | skip
    all_goals first
      | exact (Set.inter_self _).symm
      | exact (show Set.range (Spec.map (CommRingCat.ofHom ι)).base =
          Set.range (Spec.map (CommRingCat.ofHom (RingHom.id V))).base ∩
          Set.range (Spec.map (CommRingCat.ofHom ι)).base by
            rw [rangeId (.of V), Set.univ_inter])
      | exact (show Set.range (Spec.map (CommRingCat.ofHom ι)).base =
          Set.range (Spec.map (CommRingCat.ofHom ι)).base ∩
          Set.range (Spec.map (CommRingCat.ofHom (RingHom.id V))).base by
            rw [rangeId (.of V), Set.inter_univ])

lemma lt' : l ≤ t := trivial
lemma rt' : r ≤ t := trivial

def Extends {M : ModuleCat.{0} V} {N : ModuleCat.{0} K} (a : M →ₛₗ[ι] N) : Prop :=
  ∀ (P : ModuleCat.{0} K) (f : M →ₛₗ[ι] P), ∃! g : N →ₗ[K] P, ∀ x, g (a x) = f x

def stalk (M : ModuleCat.{0} V) (N : ModuleCat.{0} K) : ∀ i, ModuleCat.{0} (X.ring i)
  | l | r => M
  | t => N

variable {M : ModuleCat.{0} V} {N : ModuleCat.{0} K}

def restr (a b : M →ₛₗ[ι] N) : ∀ {i j : I} (h : i ≤ j),
    stalk M N i →ₛₗ[X.res h] stalk M N j
  | l, l, _ | r, r, _ => LinearMap.id
  | t, t, _ => LinearMap.id
  | l, t, _ => a
  | r, t, _ => b
  | l, r, h | r, l, h | t, l, h | t, r, h => False.elim h

def glue (a b : M →ₛₗ[ι] N) (ha : Extends a) (hb : Extends b) : QCoh X where
  obj := stalk M N
  res := restr a b
  res_id i x := by cases i <;> rfl
  res_comp {i j k} h g x := by
    cases i <;> cases j <;> cases k <;> first | exact False.elim h | exact False.elim g | rfl
  extend {i j} h P f := by
    cases i <;> cases j <;> first
      | exact False.elim h
      | exact ha P f
      | exact hb P f
      | exact ⟨f, fun _ => rfl, fun _ hg => LinearMap.ext hg⟩

abbrev L (A : QCoh X) : ModuleCat.{0} V := A.obj l
abbrev U (A : QCoh X) : ModuleCat.{0} V := A.obj r
abbrev T (A : QCoh X) : ModuleCat.{0} K := A.obj t

def mkHom {A B : QCoh X} (u : L A →ₗ[V] L B) (v : U A →ₗ[V] U B)
    (w : T A →ₗ[K] T B)
    (hu : ∀ x, w (A.res lt' x) = B.res lt' (u x))
    (hv : ∀ x, w (A.res rt' x) = B.res rt' (v x)) : Hom A B where
  app i := match i with
    | l => u
    | r => v
    | t => w
  comm {i j} h x := by
    cases i <;> cases j <;> first
      | exact False.elim h
      | exact hu x
      | exact hv x
      | rw [A.res_id, B.res_id]

lemma homExt {J : Type} [SemilatticeSup J] {Y : Cover J} {A B : QCoh Y} {p q : Hom A B}
    (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  have he : p.app = q.app := funext fun i => LinearMap.ext (h i)
  cases p
  cases q
  congr

lemma algInj : Function.Injective ι := IsFractionRing.injective V K

lemma mk_eq_zero (k : K) : (Submodule.Quotient.mk k : Q) = 0 ↔ ∃ v, ι v = k := by
  rw [Submodule.Quotient.mk_eq_zero]; simp [Algebra.linearMap_apply, ι]

lemma divisible (d : V) (hd : d ≠ 0) (q : Q) : ∃ e : Q, d • e = q := by
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hd' : algebraMap V K d ≠ 0 := by rwa [map_ne_zero_iff _ algInj]
  refine ⟨Submodule.Quotient.mk (k / algebraMap V K d), ?_⟩
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_div_cancel₀ _ hd']

lemma baer : Module.Baer V Q := by
  intro I g
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  by_cases h0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    subst h0
    have : x = 0 := by
      rw [hd] at hx; simpa using hx
    subst this
    rw [show (⟨0, hx⟩ : I) = 0 from rfl, map_zero, map_zero]
  · have hdI : d ∈ I := by rw [hd]; exact Submodule.mem_span_singleton_self d
    obtain ⟨e, he⟩ := divisible d h0 (g ⟨d, hdI⟩)
    refine ⟨LinearMap.toSpanSingleton V Q e, fun x hx => ?_⟩
    have hx' := hx
    rw [hd, Submodule.mem_span_singleton] at hx'
    obtain ⟨t, rfl⟩ := hx'
    have : (⟨t • d, hx⟩ : I) = t • ⟨d, hdI⟩ := rfl
    rw [this, g.map_smul, ← he, LinearMap.toSpanSingleton_apply, smul_assoc]

abbrev z : V := PowerSeries.X
abbrev c : K := (ι z)⁻¹
lemma iz : ι z ≠ 0 := (map_ne_zero_iff _ algInj).mpr PowerSeries.X_ne_zero

lemma cout (v : V) : ι v ≠ c := by
  intro hv
  have h : z * v = 1 := algInj (by rw [map_mul, hv, map_one, mul_inv_cancel₀ iz])
  have := congrArg PowerSeries.constantCoeff h
  simp [z] at this

lemma separate (A : ModuleCat.{0} V) (y : A) (hy : y ≠ 0) :
    ∃ f : A →ₗ[V] Q, f y ≠ 0 := by
  let e : Q := Submodule.Quotient.mk c
  let p := LinearMap.toSpanSingleton V A y
  let q := LinearMap.toSpanSingleton V Q e
  have h : LinearMap.ker p ≤ LinearMap.ker q := by
    intro a ha
    change a • y = 0 at ha
    have hnu : ¬ IsUnit a := fun hu => hy ((hu.smul_eq_zero).mp ha)
    have hd : z ∣ a := PowerSeries.X_dvd_iff.mpr (by
      by_contra hn
      exact hnu (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)))
    obtain ⟨b, rfl⟩ := hd
    change (z * b) • (Submodule.Quotient.mk c : Q) = 0
    rw [← Submodule.Quotient.mk_smul, mk_eq_zero, Algebra.smul_def]
    refine ⟨b, ?_⟩
    change ι b = ι (z * b) * (ι z)⁻¹
    rw [map_mul, mul_comm (ι z), mul_assoc, mul_inv_cancel₀ iz, mul_one]
  let g := ((LinearMap.ker p).liftQ q h).comp p.quotKerEquivRange.symm.toLinearMap
  letI : Module.Injective V Q := baer.injective
  obtain ⟨f, hf⟩ := Module.Injective.out (LinearMap.range p).subtype (Submodule.subtype_injective _) g
  refine ⟨f, ?_⟩
  have h1 : p 1 = y := by simp [p]
  rw [← h1]
  rw [show f (p 1) = g ⟨p 1, ⟨1, rfl⟩⟩ from hf ⟨p 1, ⟨1, rfl⟩⟩]
  change ((LinearMap.ker p).liftQ q h) (p.quotKerEquivRange.symm ⟨p 1, _⟩) ≠ 0
  erw [LinearMap.quotKerEquivRange_symm_apply_image p 1, Submodule.liftQ_apply]
  simpa [q, e, mk_eq_zero] using (show ¬ ∃ v, ι v = c from fun ⟨v,hv⟩ => cout v hv)

def proj : (Q × K) →ₛₗ[ι] K where
  toFun x := x.2
  map_add' _ _ := rfl
  map_smul' a x := Algebra.smul_def a x.2

lemma denom (k : K) : ∃ a b : V, ι b ≠ 0 ∧ b • k = ι a := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective V k
  have hn := (map_ne_zero_iff ι algInj).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a,b,hn, by rw [Algebra.smul_def, mul_div_cancel₀ _ hn]⟩

lemma extProj : Extends (M := .of V (Q × K)) (N := .of K K) proj := by
  intro P f
  change (Q × K) →ₛₗ[ι] P at f
  let g := LinearMap.toSpanSingleton K P (f (0,1))
  have hq (q : Q) : f (q,0) = 0 := by
    obtain ⟨k,rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a,b,hb,he⟩ := denom k
    have hh : b • (Submodule.Quotient.mk k : Q) = 0 := by
      rw [← Submodule.Quotient.mk_smul, mk_eq_zero]
      exact ⟨a, he.symm⟩
    apply (smul_right_injective P hb)
    dsimp only
    rw [← f.map_smulₛₗ, Prod.smul_mk, hh, smul_zero, Prod.mk_zero_zero, map_zero, smul_zero]
  have hk (k : K) : g k = f (0,k) := by
    obtain ⟨a,b,hb,he⟩ := denom k
    apply (smul_right_injective P hb)
    dsimp only
    rw [← f.map_smulₛₗ, Prod.smul_mk, smul_zero, he]
    have ha : a • ((0, 1) : Q × K) = (0, ι a) := by
      rw [Prod.smul_mk, smul_zero, Algebra.smul_def, mul_one]
    rw [← ha, f.map_smulₛₗ, ← g.map_smul]
    rw [Algebra.smul_def] at he
    change ι b * k = ι a at he
    change g (ι b * k) = _
    rw [he]
    rfl
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨q,k⟩
    change g k = f (q,k)
    have h : (q,k) = (q,0) + (0,k) := by ext <;> simp
    rw [h, map_add, hq, zero_add, hk]
  · intro u hu
    apply LinearMap.ext
    intro k
    exact (hu (0,k)).trans (hk k).symm

def E := glue (M := .of V (Q × K)) (N := .of K K) proj proj extProj extProj

def pairWith {A : ModuleCat.{0} V} {B : ModuleCat.{0} K}
    (s : A →ₛₗ[ι] B) (u : A →ₗ[V] Q) (w : B →ₗ[K] K) : A →ₗ[V] Q × K where
  toFun x := (u x, w (s x))
  map_add' x y := by simp
  map_smul' a x := by
    change (u (a • x), w (s (a • x))) = (a • u x, a • w (s x))
    rw [map_smul, s.map_smulₛₗ, map_smul, Algebra.smul_def a (w _)]
    rfl

def toE (A : QCoh X) (u : L A →ₗ[V] Q) (v : U A →ₗ[V] Q) (w : T A →ₗ[K] K) : Hom A E :=
  mkHom (pairWith (A := L A) (B := T A) (A.res lt') u w)
    (pairWith (A := U A) (B := T A) (A.res rt') v w) w (fun _ => rfl) (fun _ => rfl)

lemma inj : InjectiveSheaf E := by
  intro A B f hf a
  letI : Module.Injective V Q := baer.injective
  let fl : L A →ₗ[V] L B := f.app l
  let fr : U A →ₗ[V] U B := f.app r
  let ft : T A →ₗ[K] T B := f.app t
  let al : L A →ₗ[V] Q × K := a.app l
  let ar : U A →ₗ[V] Q × K := a.app r
  let at' : T A →ₗ[K] K := a.app t
  obtain ⟨u,hu⟩ := Module.Injective.out fl (hf l)
    ((LinearMap.fst V Q K).comp al)
  obtain ⟨v,hv⟩ := Module.Injective.out fr (hf r)
    ((LinearMap.fst V Q K).comp ar)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective ft
    (LinearMap.ker_eq_bot.mpr (hf t))
  let w := at'.comp g
  have hw (x : A.obj t) : w (f.app t x) = a.app t x :=
    congrArg (a.app t) (LinearMap.congr_fun hg x)
  refine ⟨toE B u v w, ?_⟩
  intro i x
  cases i with
  | l =>
    apply Prod.ext (hu x)
    change w (B.res lt' (f.app l x)) = E.res lt' (a.app l x)
    rw [← f.comm, hw, a.comm]
  | r =>
    apply Prod.ext (hv x)
    change w (B.res rt' (f.app r x)) = E.res rt' (a.app r x)
    rw [← f.comm, hw, a.comm]
  | t => exact hw x

lemma cogen : Cogenerator E := by
  intro A B p q h
  apply homExt
  intro i x
  by_contra hn
  cases i with
  | l =>
    obtain ⟨u,hu⟩ := separate (L B) _ (sub_ne_zero.mpr hn)
    apply hu
    rw [map_sub, sub_eq_zero]
    exact congrArg (Prod.fst : Q × K → Q) (h (toE B u 0 0) l x)
  | r =>
    obtain ⟨v,hv⟩ := separate (U B) _ (sub_ne_zero.mpr hn)
    apply hv
    rw [map_sub, sub_eq_zero]
    exact congrArg (Prod.fst : Q × K → Q) (h (toE B 0 v 0) r x)
  | t =>
    obtain ⟨w,hw⟩ := Module.Projective.exists_dual_ne_zero (V := T B) K
      (show (p.app t x - q.app t x : T B) ≠ 0 from sub_ne_zero.mpr hn)
    apply hw
    rw [map_sub, sub_eq_zero]
    exact h (toE B 0 0 w) t x

section General
variable {J : Type} [SemilatticeSup J] (Y : Cover J)

def O : QCoh Y where
  obj i := ModuleCat.of (Y.ring i) (Y.ring i)
  res h := (Y.res h).toSemilinearMap
  res_id := Y.res_id
  res_comp := Y.res_comp
  extend {i j} h N f := by
    refine ⟨LinearMap.toSpanSingleton (Y.ring j) N (f 1), ?_, ?_⟩
    · intro x
      change Y.res h x • f 1 = f x
      rw [← f.map_smulₛₗ]
      change f (x * 1) = _
      rw [mul_one]
    · intro g hg
      have h1 : g 1 = f 1 := by
        have := hg 1
        change g (Y.res h 1) = f 1 at this
        rwa [map_one] at this
      apply LinearMap.ext
      intro x
      change g x = x • f 1
      rw [← h1, ← map_smul]
      change g x = g (x * 1)
      rw [mul_one]

lemma fpO : FinitelyPresented (O Y) := by
  intro i
  exact inferInstanceAs (Module.FinitePresentation (Y.ring i) (Y.ring i))

variable {Y}

def ident (A : QCoh Y) : Hom A A where
  app _ := LinearMap.id
  comm _ _ := rfl

lemma internal (A : QCoh Y) : IsInternalHom (O Y) A A := by
  let ev : Pairing (O Y) A A := {
    app := fun i => LinearMap.lsmul (Y.ring i) (A.obj i)
    comm := fun h x y => ((A.res h).map_smulₛₗ x y).symm }
  refine ⟨ev, ?_⟩
  intro G p
  let g : Hom G A := {
    app := fun i => p.app i (1 : Y.ring i)
    comm := by
      intro i j h x
      have hh := p.comm h (1 : Y.ring i) x
      change p.app j (Y.res h 1) _ = _ at hh
      rwa [map_one] at hh }
  refine ⟨g, ?_, ?_⟩
  · intro i x y
    change Y.ring i at x
    change (x : Y.ring i) • (p.app i (1 : Y.ring i) y) = p.app i x y
    have hh := LinearMap.congr_fun ((p.app i).map_smul (x : Y.ring i) (1 : Y.ring i)) y
    change p.app i (x * (1 : Y.ring i)) y = _ at hh
    rw [mul_one] at hh
    exact hh.symm
  · intro u hu
    apply homExt
    intro i x
    have hh := hu i (1 : Y.ring i) x
    change (1 : Y.ring i) • u.app i x = g.app i x at hh
    rwa [one_smul] at hh

lemma fpOfInj {A : QCoh Y} (hi : InjectiveSheaf A) : FPInjective A := by
  intro B C f g h P _ p
  obtain ⟨a,ha⟩ := hi A B f (fun i => (h i).1) (ident A)
  change ∀ i x, a.app i (f.app i x) = x at ha
  have uniq (i : J) (x y : B.obj i) (hg : g.app i x = g.app i y)
      (he : a.app i x = a.app i y) : x = y := by
    obtain ⟨z,hz⟩ := ((h i).2.1 (x-y)).mp (by rw [map_sub, hg, sub_self])
    have hz0 : z = 0 := by rw [← ha i z, hz, map_sub, he, sub_self]
    exact sub_eq_zero.mp (by rw [← hz, hz0, map_zero])
  have ex (i : J) (x : P.obj i) :
      ∃ y : B.obj i, g.app i y = p.app i x ∧ a.app i y = 0 := by
    obtain ⟨y,hy⟩ := (h i).2.2 (p.app i x)
    refine ⟨y - f.app i (a.app i y), ?_, ?_⟩
    · rw [map_sub, (h i).2.1.apply_apply_eq_zero, sub_zero, hy]
    · rw [map_sub, ha, sub_self]
  choose s hs ht using ex
  let q : Hom P B := {
    app := fun i => {
      toFun := s i
      map_add' := by
        intro x y
        apply uniq
        · rw [hs, map_add, map_add, hs, hs]
        · rw [ht, map_add, ht, ht, zero_add]
      map_smul' := by
        intro c x
        change s i (c • x) = c • s i x
        apply uniq
        · rw [hs, map_smul, map_smul, hs]
        · rw [ht, map_smul, ht, smul_zero] }
    comm := by
      intro i j h x
      change s j (P.res h x) = B.res h (s i x)
      apply uniq
      · rw [hs, g.comm, hs, p.comm]
      · rw [ht, a.comm, ht, map_zero] }
  exact ⟨q, hs⟩

end General

def twist (d : K) : (V × V) →ₛₗ[ι] (K × K) where
  toFun x := (ι x.1 + d * ι x.2, ι x.2)
  map_add' x y := by
    ext1 <;> simp [mul_add] <;> ring
  map_smul' a x := by
    ext1 <;> simp [smul_eq_mul] <;> ring

lemma extTwist (d : K) :
    Extends (M := .of V (V × V)) (N := .of K (K × K)) (twist d) := by
  intro P f
  change (V × V) →ₛₗ[ι] P at f
  let g : (K × K) →ₗ[K] P :=
    ((LinearMap.fst K K K) - d • (LinearMap.snd K K K)).smulRight (f (1,0)) +
      (LinearMap.snd K K K).smulRight (f (0,1))
  have hg (x y : K) : g (x,y) = (x - d * y) • f (1,0) + y • f (0,1) := rfl
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨x,y⟩
    change g (ι x + d * ι y, ι y) = f (x,y)
    rw [hg, add_sub_cancel_right, ← f.map_smulₛₗ, ← f.map_smulₛₗ, ← map_add]
    simp [Prod.smul_mk]
  · intro u hu
    change (K × K) →ₗ[K] P at u
    have h1 : u (1,0) = f (1,0) := by
      have hh := hu (1,0)
      change u (ι 1 + d * ι 0, ι 0) = _ at hh
      simpa using hh
    have h2 : u (d,1) = f (0,1) := by
      have hh := hu (0,1)
      change u (ι 0 + d * ι 1, ι 1) = _ at hh
      simpa using hh
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change u (x,y) = g (x,y)
    rw [hg, ← h1, ← h2, ← u.map_smul, ← u.map_smul, ← map_add]
    congr 1
    ext1 <;> simp [smul_eq_mul] <;> ring

def B := glue (M := .of V (V × V)) (N := .of K (K × K))
  (twist 0) (twist c) (extTwist 0) (extTwist c)

def inclusion : Hom (O X) B :=
  mkHom (LinearMap.inl V V V) (LinearMap.inl V V V) (LinearMap.inl K K K)
    (by intro x; change (ι x, (0 : K)) = (ι x + 0 * ι 0, ι 0); simp)
    (by intro x; change (ι x, (0 : K)) = (ι x + c * ι 0, ι 0); simp)

def projection : Hom B (O X) :=
  mkHom (LinearMap.snd V V V) (LinearMap.snd V V V) (LinearMap.snd K K K)
    (fun _ => rfl) (fun _ => rfl)

lemma exactProd (A : Type) [CommRing A] :
    Function.Injective (LinearMap.inl A A A) ∧
    Function.Exact (LinearMap.inl A A A) (LinearMap.snd A A A) ∧
    Function.Surjective (LinearMap.snd A A A) := by
  refine ⟨fun x y h => congrArg Prod.fst h, ?_, fun y => ⟨(0,y), rfl⟩⟩
  rintro ⟨x,y⟩
  change y = 0 ↔ ∃ z, (z,(0 : A)) = (x,y)
  simp [eq_comm]

lemma short : ShortExact inclusion projection := by
  intro i
  cases i
  · exact exactProd V
  · exact exactProd V
  · exact exactProd K

lemma notFlat : ¬ CategoricalFlat (O X) := by
  intro flat
  obtain ⟨q,hq⟩ := flat _ _ inclusion projection short (O X) (fpO X) (ident (O X))
  let a : V × V := q.app l (1 : V)
  let b : V × V := q.app r (1 : V)
  have ha : a.2 = 1 := hq l (1 : V)
  have hb : b.2 = 1 := hq r (1 : V)
  have hl := q.comm lt' (1 : V)
  have hr := q.comm rt' (1 : V)
  change q.app t (ι 1) = twist 0 a at hl
  change q.app t (ι 1) = twist c b at hr
  have he := congrArg Prod.fst (hl.symm.trans hr)
  change ι a.1 + 0 * ι a.2 = ι b.1 + c * ι b.2 at he
  rw [ha, hb, map_one, zero_mul, add_zero, mul_one] at he
  apply cout (a.1 - b.1)
  rw [map_sub, he, add_sub_cancel_left]

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165722.main) := by
  intro h
  exact OMA_Helpers.notFlat ((h OMA_Helpers.I OMA_Helpers.X OMA_Helpers.E
    (OMA_Helpers.O OMA_Helpers.X) OMA_Helpers.E OMA_Helpers.inj OMA_Helpers.cogen
    (OMA_Helpers.internal OMA_Helpers.E)).mpr (OMA_Helpers.fpOfInj OMA_Helpers.inj))
