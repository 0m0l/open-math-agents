import OMAStatements.S_mo_314352
import Mathlib

-- Credit: @damred

/-!
# Second syzygies of simples and self-injectivity

A proof of the main question in https://mathoverflow.net/questions/314352.
The variant involving the Nakayama functor is not asserted here.

The public plan of @laurilehtinen on the mo-314352 desk also identifies a
skew Cartan identity as promising. We give a different derivation and endgame:
neither Matlis duality nor Perron–Frobenius is needed.

Write H(U,V) for the R-length of Hom(U,V), and D(U,V) = H(U,V) - H(V,U).
For a simple S take a minimal presentation Q → P → S. Testing a pushout of
this presentation against the given right almost split map gives a pairing
detecting every class of Hom(Q,Y) modulo Hom(P,Y). A length comparison and
a second test against the syzygy inclusion yield, for projective Y,

    D(P,Y) ≥ D(Q,Y) + H(S,Y) - H(Y,S),    S ↪ P.

The last two terms have nonnegative sum when Y is itself a simple's cover.
We then take nonnegative linear combinations of the columns of D on these
covers. If all entries of such a combination are nonnegative, skew symmetry
makes them vanish on its support. The inequality propagates vanishing through
presentations; consequently every entry is zero. Finite separation now gives
a vanishing combination assigning positive mass to any prescribed column.
Thus H(S,Y) = H(Y,S) for all simples and all projectives. Additivity,
left exactness, and Baer's criterion finish the proof.
-/

namespace ArtinAR
open Module LinearMap
noncomputable section
open OMA.S_mo_314352

/-! ## 1. Finite lengths and the two Hom functors -/

section Sizes
variable {B U V W : Type} [Ring B] [AddCommGroup U] [Module B U]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

def size (B U : Type) [Ring B] [AddCommGroup U] [Module B U] : ℝ :=
  ((Module.length B U).toNat : ℝ)

lemma addExact (f : U →ₗ[B] V) (g : V →ₗ[B] W)
    [IsArtinian B U] [IsNoetherian B U] [IsArtinian B W] [IsNoetherian B W]
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (he : Function.Exact f g) : size B V = size B U + size B W := by
  unfold size
  rw [Module.length_eq_add_of_exact f g hi hs he,
    ENat.toNat_add (Module.length_ne_top) (Module.length_ne_top), Nat.cast_add]

lemma sizeInj (f : U →ₗ[B] V) [IsArtinian B V] [IsNoetherian B V]
    (hi : Function.Injective f) : size B U ≤ size B V := by
  unfold size
  exact_mod_cast ENat.toNat_le_toNat (Module.length_le_of_injective f hi) Module.length_ne_top

lemma sizeNN : 0 ≤ size B U := by unfold size; positivity

lemma sizeSub [IsArtinian B U] [IsNoetherian B U] {N : Submodule B U}
    (h : N ≠ ⊤) : size B N < size B U := by
  unfold size
  rw [Nat.cast_lt]
  have e := Submodule.length_lt h
  have a : ((Module.length B N).toNat : ℕ∞) < ((Module.length B U).toNat : ℕ∞) := by
    rwa [ENat.natCast_toNat (ne_top_of_lt e), ENat.natCast_toNat Module.length_ne_top]
  exact_mod_cast a

lemma sizeZero [IsArtinian B U] [IsNoetherian B U] :
    size B U = 0 ↔ Subsingleton U := by
  unfold size
  rw [← Module.length_eq_zero_iff (R := B), Nat.cast_eq_zero, ENat.toNat_eq_zero]
  exact or_iff_left Module.length_ne_top

lemma sizeExact (f : U →ₗ[B] V) (g : V →ₗ[B] W)
    [IsArtinian B U] [IsNoetherian B U] [IsArtinian B W] [IsNoetherian B W]
    (hi : Function.Injective f) (he : Function.Exact f g) :
    size B V = size B U + size B (LinearMap.range g) :=
  addExact f g.rangeRestrict hi (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
    (fun v ↦ by rw [← he v]; exact Subtype.ext_iff)

lemma sizeKer (f : U →ₗ[B] V)
    [IsArtinian B U] [IsNoetherian B U] [IsArtinian B V] [IsNoetherian B V] :
    size B U = size B (ker f) + size B (LinearMap.range f) :=
  sizeExact (ker f).subtype f (ker f).subtype_injective (exact_subtype_ker_map f)

lemma sizeSeq (f : U →ₗ[B] V) (g : V →ₗ[B] W)
    [IsArtinian B U] [IsNoetherian B U] [IsArtinian B W] [IsNoetherian B W]
    (hi : Function.Injective f) (he : Function.Exact f g) :
    size B V ≤ size B U + size B W := by
  rw [sizeExact f g hi he]
  exact add_le_add le_rfl (sizeInj _ (LinearMap.range g).subtype_injective)

lemma sizeQuot (N : Submodule B U) [IsArtinian B U] [IsNoetherian B U] :
    size B U = size B N + size B (U ⧸ N) :=
  addExact _ N.mkQ N.subtype_injective N.mkQ_surjective (by
    rw [LinearMap.exact_iff, N.range_subtype, N.ker_mkQ])

lemma descend (p : U →ₗ[B] V) (hp : Function.Surjective p)
    (f : U →ₗ[B] W) (h : ker p ≤ ker f) : ∃ g : V →ₗ[B] W, g.comp p = f := by
  let e : (U ⧸ ker p) ≃ₗ[B] V := p.quotKerEquivOfSurjective hp
  refine ⟨((ker p).liftQ f h).comp e.symm.toLinearMap, ?_⟩
  ext x
  change (ker p).liftQ f h (e.symm (e ((ker p).mkQ x))) = _
  rw [e.symm_apply_apply]
  rfl

lemma factor (p : U →ₗ[B] V) (hp : Function.Injective p)
    (f : W →ₗ[B] V) (h : LinearMap.range f ≤ LinearMap.range p) :
    ∃ g : W →ₗ[B] U, p.comp g = f := by
  let e := LinearEquiv.ofInjective p hp
  refine ⟨e.symm.toLinearMap.comp (f.codRestrict _ (fun x ↦ h ⟨x,rfl⟩)), ?_⟩
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x,h ⟨x,rfl⟩⟩)

end Sizes

section Scalar
variable (R : Type) [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {U V W T : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup T] [Module A T]

end Scalar

local instance scalarsOnHom (R A U V : Type) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V] :
    Module R (U →ₗ[A] V) := by
  let mV : Module R V := Module.compHom V (algebraMap R A)
  let _ : SMulCommClass A R V := ⟨fun a r v ↦ by
    change a • (algebraMap R A r • v) = algebraMap R A r • (a • v)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  exact inferInstance

section Scalar
variable (R : Type) [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {U V W T : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup T] [Module A T]

def pre (T : Type) [AddCommGroup T] [Module A T] (f : U →ₗ[A] V) :
    (V →ₗ[A] T) →ₗ[R] (U →ₗ[A] T) where
  toFun g := g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def post (T : Type) [AddCommGroup T] [Module A T] (f : U →ₗ[A] V) :
    (T →ₗ[A] U) →ₗ[R] (T →ₗ[A] V) where
  toFun g := f.comp g
  map_add' g h := by ext x; exact map_add f (g x) (h x)
  map_smul' r g := by ext x; exact map_smul f (algebraMap R A r) (g x)

def pair (U V W : Type) [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] :
    (U →ₗ[A] V) →ₗ[R] (V →ₗ[A] W) →ₗ[R] (U →ₗ[A] W) where
  toFun f := pre R W f
  map_add' f g := by ext h x; exact map_add h (f x) (g x)
  map_smul' r f := by ext h x; exact map_smul h (algebraMap R A r) (f x)

end Scalar

local instance homFin {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {U V : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V] [IsNoetherianRing R] [Module.Finite R A]
    [Module.Finite A U] [Module.Finite A V] : Module.Finite R (U →ₗ[A] V) := by
  let mU : Module R U := Module.compHom U (algebraMap R A)
  let mV : Module R V := Module.compHom V (algebraMap R A)
  let sU : IsScalarTower R A U := ⟨fun r a u ↦ by change (r • a) • u = algebraMap R A r • (a • u); rw [Algebra.smul_def, mul_smul]⟩
  let sV : IsScalarTower R A V := ⟨fun r a v ↦ by change (r • a) • v = algebraMap R A r • (a • v); rw [Algebra.smul_def, mul_smul]⟩
  let := Module.Finite.trans (R := R) A U
  let := Module.Finite.trans (R := R) A V
  let f : (U →ₗ[A] V) →ₗ[R] (U →ₗ[R] V) := {
    toFun g := { toFun := g, map_add' := map_add g, map_smul' := fun r x ↦ map_smul g (algebraMap R A r) x }
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact Module.Finite.of_injective f fun x y h ↦ LinearMap.ext (fun t ↦ DFunLike.congr_fun h t)

section Scalar
variable (R : Type) [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {U V W T : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup T] [Module A T]

def H (R A U V : Type) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] := size R (U →ₗ[A] V)

def D (R A U V : Type) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] := H R A U V - H R A V U

lemma preInj (T : Type) [AddCommGroup T] [Module A T]
    (p : U →ₗ[A] V) (hp : Function.Surjective p) : Function.Injective (pre R T p) :=
  fun _ _ e ↦ LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := hp x
    exact DFunLike.congr_fun e y

lemma postInj (T : Type) [AddCommGroup T] [Module A T]
    (i : U →ₗ[A] V) (hi : Function.Injective i) : Function.Injective (post R T i) :=
  fun _ _ e ↦ LinearMap.ext fun x ↦ hi (DFunLike.congr_fun e x)

lemma preEx (T : Type) [AddCommGroup T] [Module A T]
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hg : Function.Surjective g) (he : Function.Exact f g) :
    Function.Exact (pre R T g) (pre R T f) := by
  intro x
  change x.comp f = 0 ↔ ∃ y : W →ₗ[A] T, y.comp g = x
  rw [← LinearMap.range_le_ker_iff, ← LinearMap.exact_iff.mp he]
  exact ⟨descend g hg x, by rintro ⟨y,rfl⟩ z hz; exact (congrArg y hz).trans (map_zero y)⟩

lemma postEx (T : Type) [AddCommGroup T] [Module A T]
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hf : Function.Injective f) (he : Function.Exact f g) :
    Function.Exact (post R T f) (post R T g) := by
  intro x
  change g.comp x = 0 ↔ ∃ y : T →ₗ[A] U, f.comp y = x
  rw [← LinearMap.range_le_ker_iff, LinearMap.exact_iff.mp he]
  exact ⟨factor f hf x, by rintro ⟨y,rfl⟩; rw [LinearMap.range_comp]; exact Submodule.map_mono le_top |>.trans (by simp)⟩

end Scalar

/-! ## 2. A length test for bilinear pairings over an Artinian base -/

section Test
variable {R : Type} [CommRing R] [IsArtinianRing R]
    {U V W : Type} [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W]

lemma simpleDualSize [IsSimpleModule R U] {c : W} (hc : c ≠ 0)
    (h : ∀ N : Submodule R W, N ≠ ⊥ → c ∈ N) :
    size R (U →ₗ[R] W) ≤ size R U := by
  rcases subsingleton_or_nontrivial (U →ₗ[R] W) with hz | hz
  · rw [sizeZero.mpr hz]; exact sizeNN
  obtain ⟨f,hf⟩ := exists_ne (0 : U →ₗ[R] W)
  have := IsSimpleModule.nontrivial R U
  obtain ⟨x,hx⟩ := exists_ne (0 : U)
  have hy (g : U →ₗ[R] W) (hg : g ≠ 0) : ∃ y, g y = c :=
    h (LinearMap.range g) (by rwa [Ne, LinearMap.range_eq_bot])
  have hr (g : U →ₗ[R] W) : g x ∈ LinearMap.range f := by
    by_cases he : g = 0
    · rw [he]; exact Submodule.zero_mem _
    obtain ⟨y,hy'⟩ := hy g he
    have yn : y ≠ 0 := by rintro rfl; simp [hc.symm] at hy'
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span R {y} by rw [IsSimpleModule.span_singleton_eq_top R yn]; trivial)
    rw [map_smul, hy']
    exact Submodule.smul_mem _ r (hy f hf)
  let e : (U →ₗ[R] W) →ₗ[R] W := {
    toFun g := g x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  obtain ⟨t,ht⟩ := factor f (f.injective_or_eq_zero.resolve_right hf)
    e (by rintro _ ⟨g,rfl⟩; exact hr g)
  apply sizeInj t
  intro g k hg
  have w : g x = k x := by change e g = e k; rw [← ht]; exact congrArg f hg
  ext y
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp
    (show y ∈ Submodule.span R {x} by rw [IsSimpleModule.span_singleton_eq_top R hx]; trivial)
  rw [map_smul, map_smul, w]

lemma dualSize {c : W} (hc : c ≠ 0) (h : ∀ N : Submodule R W, N ≠ ⊥ → c ∈ N) :
    size R (U →ₗ[R] W) ≤ size R U := by
  suffices ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V],
      size R V ≤ (n : ℝ) → size R (V →ₗ[R] W) ≤ size R V by
    exact this (Module.length R U).toNat U le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hv
    rcases subsingleton_or_nontrivial V with hz | hz
    · rw [sizeZero.mpr (show Subsingleton (V →ₗ[R] W) from inferInstance)]; exact sizeNN
    obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (α := Submodule R V)
    have hs := isSimpleModule_iff_isCoatom.mpr hN
    have hn := sizeSub hN.1
    have hu := ih (Module.length R N).toNat (by
      exact_mod_cast (show ((Module.length R N).toNat : ℝ) < n from hn.trans_le hv)) N le_rfl
    let a := pre R W N.mkQ
    let b := pre R W N.subtype
    have he : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, N.range_subtype, N.ker_mkQ]
    have k : size R (V →ₗ[R] W) ≤ size R ((V ⧸ N) →ₗ[R] W) + size R (N →ₗ[R] W) :=
      sizeSeq a b (preInj R W _ N.mkQ_surjective) (preEx R W _ _ N.mkQ_surjective he)
    exact k.trans ((add_le_add (simpleDualSize hc h) hu).trans (by
      rw [add_comm, ← sizeQuot N]))

end Test

section Test
variable {R : Type} [CommRing R] [IsArtinianRing R]
    {U V W : Type} [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W]

/-- An elementary substitute for a dualizing module: quotient the target
by a submodule maximal subject to not killing one prescribed value. -/
lemma pairEstimate (b : U →ₗ[R] V →ₗ[R] W) (L : Submodule R U)
    (N : Submodule R W) (c : W) (hc : c ∉ N)
    (h : ∀ x, x ∉ L → ∃ y, b x y - c ∈ N) :
    size R U ≤ size R L + size R V := by
  obtain ⟨P,⟨hP,hcP⟩,hmax⟩ := (wellFounded_gt (α := Submodule R W)).has_min
    {P | N ≤ P ∧ c ∉ P} ⟨N, le_rfl, hc⟩
  have h₁ : P.mkQ c ≠ 0 := by simpa using hcP
  have h₂ : ∀ J : Submodule R (W ⧸ P), J ≠ ⊥ → P.mkQ c ∈ J := by
    intro J hJ
    have hle : P ≤ J.comap P.mkQ := fun x hx ↦ by
      change P.mkQ x ∈ J
      rw [show P.mkQ x = 0 by simpa using hx]
      exact Submodule.zero_mem _
    by_contra hn
    apply hmax (J.comap P.mkQ) ⟨hP.trans hle, hn⟩
    refine lt_of_le_of_ne hle fun e ↦ hJ (eq_bot_iff.mpr ?_)
    intro x hx
    obtain ⟨w,rfl⟩ := P.mkQ_surjective x
    have hw : w ∈ P := by rw [e]; exact hx
    simpa using hw
  let f : U →ₗ[R] V →ₗ[R] (W ⧸ P) := (post R V P.mkQ).comp b
  have hf : ker f ≤ L := by
    intro u hu
    by_contra hul
    obtain ⟨v,hv⟩ := h u hul
    have hf₀ : P.mkQ (b u v) = 0 := DFunLike.congr_fun (show f u = 0 from hu) v
    have hf₁ : P.mkQ (b u v - c) = 0 := by rw [← LinearMap.mem_ker, P.ker_mkQ]; exact hP hv
    rw [map_sub,hf₀,zero_sub,neg_eq_zero] at hf₁
    exact h₁ hf₁
  rw [sizeKer f]
  exact add_le_add (sizeInj _ (Submodule.inclusion_injective hf))
    ((sizeInj _ (LinearMap.range f).subtype_injective).trans (dualSize h₁ h₂))

end Test

section Balance
variable (R : Type) [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {U V W T : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup T] [Module A T]
    [IsArtinianRing R] [Module.Finite R A]
    [Module.Finite A U] [Module.Finite A V] [Module.Finite A W] [Module.Finite A T]

lemma homZero (h : Subsingleton (U →ₗ[A] V)) : H R A U V = 0 :=
  sizeZero.mpr h

omit [Module.Finite A V] in
lemma homSurj (f : U →ₗ[A] V) (g : V →ₗ[A] W) (_hi : Function.Injective f)
    (hs : Function.Surjective g) (he : Function.Exact f g) :
    H R A V T = H R A W T + size R (LinearMap.range (pre R T f)) :=
  sizeExact _ _ (preInj R T g hs) (preEx R T f g hs he)

omit [Module.Finite A V] in
lemma homAdd (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T]
    [Module.Projective A T] (f : U →ₗ[A] V) (g : V →ₗ[A] W)
    (hi : Function.Injective f) (hs : Function.Surjective g) (he : Function.Exact f g) :
    H R A T V = H R A T U + H R A T W :=
  addExact _ _ (postInj R T f hi) (fun x ↦ projective_lifting_property g x hs)
    (postEx R T f g hi he)

omit [Module.Finite A V] in
lemma Dsum (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T] [Module.Projective A T]
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hi : Function.Injective f)
    (hs : Function.Surjective g) (he : Function.Exact f g) :
    D R A T U + D R A T W ≤ D R A T V := by
  have h : H R A V T ≤ H R A W T + H R A U T :=
    sizeSeq _ _ (preInj R T g hs) (preEx R T f g hs he)
  unfold D
  rw [homAdd R T f g hi hs he]
  linarith

lemma Dsplit (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T]
    (g : V →ₗ[A] W) (hs : Function.Surjective g) [Module.Projective A W] [IsNoetherianRing A] :
    D R A V T = D R A (ker g) T + D R A W T := by
  obtain ⟨s,h⟩ := projective_lifting_property g LinearMap.id hs
  let t : V →ₗ[A] ker g := (LinearMap.id - s.comp g).codRestrict _ (fun v ↦ by
    change g (v - s (g v)) = 0
    rw [map_sub, show g (s (g v)) = g v from DFunLike.congr_fun h _, sub_self])
  have hpre : Function.Surjective (pre R T (ker g).subtype) := by
    intro x
    refine ⟨x.comp t, ?_⟩
    change (x.comp t).comp _ = x
    ext y
    apply congrArg x
    apply Subtype.ext
    change (y : V) - s (g y) = y
    rw [show g y = 0 from y.2, map_zero, sub_zero]
  have hp : Function.Surjective (post R T g) := fun u ↦
    ⟨s.comp u,LinearMap.ext fun x ↦ DFunLike.congr_fun h (u x)⟩
  have hpost : H R A T V = H R A T (ker g) + H R A T W :=
    addExact _ _ (postInj R T _ (ker g).subtype_injective) hp
      (postEx R T _ _ (ker g).subtype_injective (exact_subtype_ker_map g))
  have hpre' : H R A V T = H R A W T + H R A (ker g) T :=
    addExact _ _ (preInj R T g hs) hpre (preEx R T _ _ hs (exact_subtype_ker_map g))
  unfold D
  linarith

lemma Dzero (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T] [Subsingleton U] :
    D R A U T = 0 := by
  rw [D, homZero R (show Subsingleton (U →ₗ[A] T) from inferInstance),
    homZero R (show Subsingleton (T →ₗ[A] U) from inferInstance), sub_self]

lemma Deq {f : U →ₗ[A] V} (hf : Function.Bijective f)
    (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T] [Module.Projective A T]
    [Module.Projective A V] [IsNoetherianRing A] : D R A U T = D R A V T := by
  have h : Subsingleton (ker f) := by rw [LinearMap.ker_eq_bot.mpr hf.1]; infer_instance
  rw [Dsplit R T f hf.2, Dzero R T, zero_add]

end Balance

/-! ## 3. Test maps and pushouts -/

section Covers
variable {A : Type} [Ring A]
    {S P Q E Y : Type} [AddCommGroup S] [Module A S] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup E] [Module A E]
    [AddCommGroup Y] [Module A Y]

lemma liftProj [Module.Projective A P] (f : Q →ₗ[A] Y) (g : P →ₗ[A] Y)
    (h : ∀ x, g x ∈ LinearMap.range f) : ∃ u : P →ₗ[A] Q, f.comp u = g := by
  obtain ⟨u,hu⟩ := projective_lifting_property f.rangeRestrict (g.codRestrict _ h)
    (fun ⟨_,x,hx⟩ ↦ ⟨x,Subtype.ext hx⟩)
  exact ⟨u,LinearMap.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hu x)⟩

lemma coverSurj {p : P →ₗ[A] S} (hp : IsProjectiveCover p)
    (u : Q →ₗ[A] P) (hu : Function.Surjective (p.comp u)) : Function.Surjective u := by
  apply LinearMap.range_eq_top.mp
  apply hp.2.2.2
  refine top_unique ?_
  intro x _
  obtain ⟨y,hy⟩ := hu (p x)
  exact Submodule.mem_sup.mpr ⟨u y,⟨y,rfl⟩,x - u y,by
    change p (x - u y) = 0
    rw [map_sub, show p (u y) = p x from hy, sub_self],by abel⟩

lemma killsCover {p : P →ₗ[A] S} (hp : IsProjectiveCover p) (u : P →ₗ[A] Q)
    (hu : ∀ x, ∃ y, p y = 0 ∧ u y = u x) : u = 0 := by
  have h := hp.2.2.2 (ker u) (by
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := hu x
    exact Submodule.mem_sup.mpr ⟨x - y,by
      change u (x - y) = 0; rw [map_sub,he,sub_self],y,hy, sub_add_cancel x y⟩)
  exact LinearMap.ker_eq_top.mp h

/-- Push out the presentation along a test map. If the new map onto S splits,
the test map factors through the differential. Superfluity is essential here. -/
lemma testPushout {p : P →ₗ[A] S} (hp : IsProjectiveCover p)
    {q : Q →ₗ[A] ker p} (hq : IsProjectiveCover q) (a : Q →ₗ[A] Y)
    (ha : ¬ ∃ b : P →ₗ[A] Y, b.comp ((ker p).subtype.comp q) = a)
    {Z : Type} [AddCommGroup Z] [Module A Z] (z : Y × P →ₗ[A] Z)
    (hz : Function.Surjective z)
    (hk : ∀ u v, z (u,v) = 0 ↔ ∃ x, -a x = u ∧ (q x : P) = v)
    (w : Z →ₗ[A] S) (hw : ∀ u v, w (z (u,v)) = p v) : ¬ IsSplitEpi w := by
  rintro ⟨s,hs⟩
  have := hp.1
  let y := z.comp (LinearMap.inl A Y P)
  let t := z.comp (LinearMap.inr A Y P) - s.comp p
  have h : ∀ x, t x ∈ LinearMap.range y := by
    intro x
    obtain ⟨⟨u,v⟩,h⟩ := hz (t x)
    have hv : p v = 0 := by
      rw [← hw u,h]
      change w (z (0,x) - s (p x)) = 0
      rw [map_sub,hw,show w (s (p x)) = p x from DFunLike.congr_fun hs _,sub_self]
    obtain ⟨r,hr⟩ := hq.2.2.1 ⟨v,hv⟩
    refine ⟨u + a r,?_⟩
    change z (u+a r,0) = t x
    rw [← h,← sub_eq_zero,← map_sub]
    exact (hk _ _).mpr ⟨-r,by simp,by simp [hr]⟩
  obtain ⟨b,hb⟩ := liftProj y t h
  let d := (ker p).subtype.comp q
  have e : a - b.comp d = 0 := by
    apply killsCover hq
    intro x
    have hr : z (-b (q x), (q x : P)) = 0 := by
      have hx : z (b (q x),0) = z (0,(q x : P)) - s (p (q x)) := DFunLike.congr_fun hb _
      rw [show p (q x) = 0 from (q x).2, map_zero, sub_zero] at hx
      rw [show (-b (q x),(q x : P)) = ((0,(q x : P)) : Y × P) - (b (q x),0) by simp,
        map_sub,hx,sub_self]
    obtain ⟨r,h₁,h₂⟩ := (hk _ _).mp hr
    have he : q r = q x := Subtype.ext h₂
    refine ⟨x-r,by rw [map_sub,he,sub_self],?_⟩
    change a (x-r) - b (q (x-r)) = a x - b (q x)
    rw [map_sub,map_sub,he,sub_self,show b ((0 : ker p) : P) = 0 from map_zero b,sub_zero,neg_inj.mp h₁]
  exact ha ⟨b,(sub_eq_zero.mp e).symm⟩

end Covers

section RightTest
variable {A : Type} [Ring A]
    {S P Q E Y : Type} [AddCommGroup S] [Module A S] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup E] [Module A E]
    [AddCommGroup Y] [Module A Y]
variable {p : P →ₗ[A] S} {q : Q →ₗ[A] ker p}
    {f : ker q →ₗ[A] E} {g : E →ₗ[A] S}

lemma testPair [Module.Finite A Y] (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    (hfg : IsAlmostSplit f g) {e : P →ₗ[A] E} (he : g.comp e = p)
    {m : Q →ₗ[A] ker q} (hm : f.comp m = e.comp ((ker p).subtype.comp q))
    (a : Q →ₗ[A] Y) (ha : ¬ ∃ b : P →ₗ[A] Y, b.comp ((ker p).subtype.comp q) = a) :
    ∃ j : Y →ₗ[A] ker q, ∃ b : P →ₗ[A] ker q,
      b.comp ((ker p).subtype.comp q) = j.comp a - m := by
  have := hp.2.1
  let d := (ker p).subtype.comp q
  let L := LinearMap.range ((-a).prod d)
  let z := L.mkQ
  obtain ⟨w,hw⟩ := descend z L.mkQ_surjective (p.comp (LinearMap.snd A Y P)) (by
    dsimp [z]
    rw [L.ker_mkQ]
    rintro _ ⟨x,rfl⟩
    exact (q x).2)
  have hk : ∀ u v, z (u,v) = 0 ↔ ∃ x, -a x = u ∧ (q x : P) = v := by
    intro u v
    change (u,v) ∈ ker L.mkQ ↔ _
    rw [L.ker_mkQ]
    exact exists_congr fun x ↦ ⟨fun e ↦ Prod.mk.inj e, fun e ↦ Prod.ext e.1 e.2⟩
  have hw' : ∀ u v, w (z (u,v)) = p v := fun u v ↦ DFunLike.congr_fun hw (u,v)
  obtain ⟨t,ht⟩ := hfg.2.2.2.2.2.2.2 _ w (testPushout hp hq a ha z L.mkQ_surjective hk w hw')
  have ht' : ∀ u v, g (t (z (u,v))) = p v := fun u v ↦
    (DFunLike.congr_fun ht (z (u,v))).trans (hw' u v)
  obtain ⟨j,hj⟩ := factor f hfg.1 ((t.comp z).comp (LinearMap.inl A Y P)) (by
    rw [hfg.2.1]
    rintro _ ⟨y,rfl⟩
    exact (ht' y 0).trans (map_zero p))
  obtain ⟨b,hb⟩ := factor f hfg.1 ((t.comp z).comp (LinearMap.inr A Y P) - e) (by
    rw [hfg.2.1]
    rintro _ ⟨x,rfl⟩
    change g (t (z (0,x)) - e x) = 0
    rw [map_sub, ht', show g (e x) = p x from DFunLike.congr_fun he x, sub_self])
  refine ⟨j,b,?_⟩
  apply LinearMap.ext
  intro x
  apply hfg.1
  change f (b (q x)) = f (j (a x) - m x)
  have hh : z (0,(q x : P)) = z (a x,0) := by
    rw [← sub_eq_zero,← map_sub]
    exact (hk _ _).mpr ⟨x,by simp,by simp⟩
  rw [map_sub, show f (j (a x)) = t (z (a x,0)) from DFunLike.congr_fun hj _,
    show f (m x) = e (q x) from DFunLike.congr_fun hm _,← hh]
  exact DFunLike.congr_fun hb _

end RightTest

section Distinguished
variable {A : Type} [Ring A]
    {S P Q E Y : Type} [AddCommGroup S] [Module A S] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup E] [Module A E]
    [AddCommGroup Y] [Module A Y]
variable {p : P →ₗ[A] S} {q : Q →ₗ[A] ker p}
    {f : ker q →ₗ[A] E} {g : E →ₗ[A] S}

lemma classData (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    (hfg : IsAlmostSplit f g) : ∃ (e : P →ₗ[A] E) (m : Q →ₗ[A] ker q),
    g.comp e = p ∧ f.comp m = e.comp ((ker p).subtype.comp q) ∧
    ¬ ∃ b : P →ₗ[A] ker q, b.comp ((ker p).subtype.comp q) = m := by
  have := hp.1
  obtain ⟨e,he⟩ := projective_lifting_property g p hfg.2.2.1
  let d := (ker p).subtype.comp q
  obtain ⟨m,hm⟩ := factor f hfg.1 (e.comp d) (by
    rw [hfg.2.1]
    rintro _ ⟨x,rfl⟩
    exact (DFunLike.congr_fun he (d x)).trans (q x).2)
  refine ⟨e,m,he,hm,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨s,hs⟩ := descend p hp.2.2.1 (e - f.comp b) (by
    intro x hx
    obtain ⟨y,hy⟩ := hq.2.2.1 ⟨x,hx⟩
    have ed : d y = x := congrArg Subtype.val hy
    change e x - f (b x) = 0
    rw [← ed, show b (d y) = m y from DFunLike.congr_fun hb y,
      show f (m y) = e (d y) from DFunLike.congr_fun hm y, sub_self])
  apply hfg.2.2.2.2.2.2.1
  refine ⟨s, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := hp.2.2.1 x
  change g (s (p y)) = p y
  have ef : g (f (b y)) = 0 := by
    rw [← LinearMap.mem_ker,← hfg.2.1]
    exact ⟨_,rfl⟩
  rw [show s (p y) = e y - f (b y) from DFunLike.congr_fun hs y,
    map_sub,ef,sub_zero]
  exact DFunLike.congr_fun he y

lemma coverEndo [IsNoetherianRing A] (hq : IsProjectiveCover q) (j : Q →ₗ[A] ker q) :
    Function.Bijective (LinearMap.id - j.comp (ker q).subtype : ker q →ₗ[A] ker q) := by
  have := hq.2.1
  let v := (LinearMap.id - (ker q).subtype.comp j : Q →ₗ[A] Q)
  have hv : Function.Surjective v := by
    apply coverSurj hq
    intro x
    obtain ⟨y,rfl⟩ := hq.2.2.1 x
    exact ⟨y,by change q (y - j y) = q y; rw [map_sub,show q (j y)=0 from (j y).2,sub_zero]⟩
  suffices hs : Function.Surjective (LinearMap.id - j.comp (ker q).subtype : ker q →ₗ[A] ker q)
    from ⟨IsNoetherian.injective_of_surjective_endomorphism _ hs,hs⟩
  intro x
  obtain ⟨y,hy⟩ := hv x
  have h : q y = 0 := by
    have hr : q (y - j y) = 0 := (congrArg q hy).trans x.2
    rwa [map_sub,show q (j y) = 0 from (j y).2,sub_zero] at hr
  exact ⟨⟨y,h⟩,Subtype.ext hy⟩

end Distinguished

section Distinguished
variable {A : Type} [Ring A]
    {S P Q E Y : Type} [AddCommGroup S] [Module A S] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup E] [Module A E]
    [AddCommGroup Y] [Module A Y]
variable {p : P →ₗ[A] S} {q : Q →ₗ[A] ker p}
    {f : ker q →ₗ[A] E} {g : E →ₗ[A] S}

/-- Even though only right almost splitting is assumed, testing the inclusion
of the second syzygy produces a monomorphism from the simple into its cover. -/
lemma socle [IsNoetherianRing A] [IsSimpleModule A S] (hp : IsProjectiveCover p)
    (hq : IsProjectiveCover q) (hfg : IsAlmostSplit f g) :
    ∃ i : S →ₗ[A] P, Function.Injective i := by
  obtain ⟨e,m,he,hm,hn⟩ := classData hp hq hfg
  have := hq.2.1
  let d := (ker p).subtype.comp q
  have lifted : ∃ b : P →ₗ[A] Q, b.comp d = (ker q).subtype.comp m := by
    by_contra h
    obtain ⟨j,b,hb⟩ := testPair hp hq hfg he hm _ h
    let w := LinearEquiv.ofBijective _ (coverEndo hq j)
    apply hn
    refine ⟨w.symm.toLinearMap.comp (-b),LinearMap.ext fun x ↦ w.injective ?_⟩
    change w (w.symm (-b (d x))) = w (m x)
    rw [w.apply_symm_apply,
      show b (d x) = j (m x) - m x from DFunLike.congr_fun hb x,neg_sub]
    rfl
  obtain ⟨b,hb⟩ := lifted
  obtain ⟨i,hi⟩ := descend p hp.2.2.1 (q.comp b) (by
    intro x hx
    obtain ⟨y,hy⟩ := hq.2.2.1 ⟨x,hx⟩
    have ed : d y = x := congrArg Subtype.val hy
    change q (b x) = 0
    rw [← ed,show b (d y) = m y from DFunLike.congr_fun hb y]
    exact (m y).2)
  refine ⟨(ker p).subtype.comp i, (ker p).subtype_injective.comp
    (i.injective_or_eq_zero.resolve_right fun h ↦ hn ?_)⟩
  have h₁ (x : P) : b x ∈ ker q := by
    rw [h] at hi
    exact (DFunLike.congr_fun hi x).symm
  exact ⟨b.codRestrict _ h₁, LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hb x)⟩

set_option maxHeartbeats 800000 in
lemma defect (R : Type) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]
    [IsNoetherianRing A] [Module.Finite A S] [Module.Finite A Y] [Module.Projective A Y]
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) (hfg : IsAlmostSplit f g) :
    D R A Q Y + (H R A S Y - H R A Y S) ≤ D R A P Y := by
  obtain ⟨e,m,he,hm,hn⟩ := classData hp hq hfg
  have := hq.2.1
  have := hp.2.1
  let d := (ker p).subtype.comp q
  have h : H R A Q Y ≤ size R (LinearMap.range (pre R Y d)) + H R A Y (ker q) :=
    pairEstimate (pair (A := A) R Q Y (ker q)) _ (LinearMap.range (pre R (ker q) d)) m hn
      (fun x hx ↦ testPair hp hq hfg he hm x hx)
  have hex : Function.Exact d p := by
    rw [LinearMap.exact_iff]
    change _ = LinearMap.range ((ker p).subtype.comp q)
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hq.2.2.1,Submodule.map_top,
      Submodule.range_subtype]
  have h₁ : H R A P Y = H R A S Y + size R (LinearMap.range (pre R Y d)) :=
    sizeExact _ _ (preInj R Y p hp.2.2.1) (preEx R Y d p hp.2.2.1 hex)
  have h₂ := homAdd R Y _ p (ker p).subtype_injective hp.2.2.1 (exact_subtype_ker_map p)
  have h₃ := homAdd R Y _ q (ker q).subtype_injective hq.2.2.1 (exact_subtype_ker_map q)
  unfold D
  linarith

end Distinguished

/-- The two terms in the presentation of a simple, together with just the
two consequences of almost splitting that we will use. -/
structure Ray (R A : Type) [CommRing R] [Ring A] [Algebra R A] where
  S : ModuleCat.{0} A
  P : ModuleCat.{0} A
  Q : ModuleCat.{0} A
  p : P →ₗ[A] S
  hp : IsProjectiveCover p
  q : Q →ₗ[A] ker p
  hq : IsProjectiveCover q
  simple : IsSimpleModule A S
  soc : ∃ i : S →ₗ[A] P, Function.Injective i
  inequality : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    [Module.Projective A Y],
      D R A Q Y + (H R A S Y - H R A Y S) ≤ D R A P Y

/-! ## 4. A finite family of simple covers -/

section Family
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]

lemma Ray.finS (r : Ray R A) : Module.Finite A r.S :=
  have := r.hp.2.1
  Module.Finite.of_surjective r.p r.hp.2.2.1
lemma Ray.finP (r : Ray R A) : Module.Finite A r.P := r.hp.2.1
lemma Ray.finQ (r : Ray R A) : Module.Finite A r.Q := r.hq.2.1
lemma Ray.projP (r : Ray R A) : Module.Projective A r.P := r.hp.1
lemma Ray.projQ (r : Ray R A) : Module.Projective A r.Q := r.hq.1

def Census (L : Finset (Ray R A)) : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Module A T] [IsSimpleModule A T],
    ∃ r ∈ L, Nonempty (r.S ≃ₗ[A] T)

variable [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A]

lemma makeRay (S : ModuleCat.{0} A) [Module.Finite A S] [IsSimpleModule A S]
    (h : Module.Projective A S ∨ OmegaTwoIsTau A S) : ∃ r : Ray R A, r.S = S := by
  rcases h with h|⟨P,Q,E,p,q,f,g,hp,hq,hfg⟩
  · let p := (LinearMap.id : S →ₗ[A] S)
    let q := (LinearMap.id : ker p →ₗ[A] ker p)
    have hq0 : Subsingleton (ker p) := by rw [show ker p = ⊥ from LinearMap.ker_id]; infer_instance
    have hp : IsProjectiveCover p := ⟨h,inferInstance,Function.surjective_id,
      fun N e ↦ by simpa [p] using e⟩
    have hq : IsProjectiveCover q := ⟨Module.Projective.of_split (ker p).subtype 0
      (Subsingleton.elim _ _),inferInstance,Function.surjective_id,
      fun N e ↦ by simpa [q] using e⟩
    refine ⟨⟨S,S,ModuleCat.of A (ker p),p,hp,q,hq,inferInstance,⟨p, Function.injective_id⟩,?_⟩,rfl⟩
    intro Y _ _ _ _
    change D R A (ker p) Y + (H R A S Y - H R A Y S) ≤ D R A S Y
    rw [Dzero R Y,zero_add]
    exact le_rfl
  · exact ⟨⟨S,P,Q,p,hp,q,hq,inferInstance,socle hp hq hfg,
      fun _ _ _ _ _ ↦ defect R hp hq hfg⟩, rfl⟩

end Family
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    Module.Finite A r.S := r.finS
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    Module.Finite A r.P := r.finP
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    Module.Finite A r.Q := r.finQ
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    Module.Projective A r.P := r.projP
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    Module.Projective A r.Q := r.projQ
local instance {R A : Type} [CommRing R] [Ring A] [Algebra R A] (r : Ray R A) :
    IsSimpleModule A r.S := r.simple

section Enumerate
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

lemma finiteRays (h : ∀ S : ModuleCat.{0} A, IsSimpleModule A S →
    Module.Projective A S ∨ OmegaTwoIsTau A S) :
    ∃ L : Finset (Ray R A), Census L := by
  classical
  have aux : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module A V] [Module.Finite A V],
      size A V ≤ (n : ℝ) → ∃ L : Finset (Ray R A),
      ∀ (T : Type) [AddCommGroup T] [Module A T] [IsSimpleModule A T],
        ∀ u : V →ₗ[A] T, u ≠ 0 → ∃ r ∈ L, Nonempty (r.S ≃ₗ[A] T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ _ hv
      rcases subsingleton_or_nontrivial V with hz | hz
      · exact ⟨∅, fun _ _ _ _ _ hu ↦ (hu (Subsingleton.elim _ _)).elim⟩
      obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (α := Submodule A V)
      have hs := isSimpleModule_iff_isCoatom.mpr hN
      have hn := sizeSub hN.1
      obtain ⟨L,hL⟩ := ih (Module.length A N).toNat (by
        exact_mod_cast (show ((Module.length A N).toNat : ℝ) < n from hn.trans_le hv)) N le_rfl
      obtain ⟨r,hr⟩ := makeRay (R := R) (ModuleCat.of A (V ⧸ N)) (h _ hs)
      refine ⟨insert r L, ?_⟩
      intro T _ _ _ u hu
      by_cases e : u.comp N.subtype = 0
      · obtain ⟨v,hv⟩ := descend N.mkQ N.mkQ_surjective u (by
          rw [N.ker_mkQ]
          exact fun x hx ↦ DFunLike.congr_fun e (⟨x,hx⟩ : N))
        have hne : v ≠ 0 := fun he ↦ hu (by rw [← hv, he]; rfl)
        refine ⟨r,Finset.mem_insert_self _ _,?_⟩
        rw [hr]
        exact ⟨LinearEquiv.ofBijective v ⟨v.injective_or_eq_zero.resolve_right hne,
          v.surjective_or_eq_zero.resolve_right hne⟩⟩
      · obtain ⟨z,hz,h'⟩ := hL T _ e
        exact ⟨z,Finset.mem_insert_of_mem hz,h'⟩
  obtain ⟨L,hL⟩ := aux (Module.length A A).toNat A le_rfl
  refine ⟨L,?_⟩
  intro T _ _ _
  have := IsSimpleModule.nontrivial A T
  obtain ⟨t,ht⟩ := exists_ne (0 : T)
  exact hL T (LinearMap.toSpanSingleton A T t) (fun e ↦ ht (by
    simpa using DFunLike.congr_fun e (1:A)))

end Enumerate

section Tops
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {T : Type} [AddCommGroup T] [Module A T] [IsSimpleModule A T]

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma throughTop (r : Ray R A) (f : r.P →ₗ[A] T) :
    ∃ u : r.S →ₗ[A] T, u.comp r.p = f := by
  apply descend r.p r.hp.2.2.1
  rcases (f.comp (ker r.p).subtype).surjective_or_eq_zero with h|h
  · have hk := r.hp.2.2.2 (ker f) (by
      apply top_unique
      intro x _
      obtain ⟨y,hy⟩ := h (f x)
      exact Submodule.mem_sup.mpr ⟨x - y,by
        change f (x - y) = 0
        rw [map_sub,show f y = f x from hy,sub_self], y,y.2,sub_add_cancel x y⟩)
    rw [hk]; exact le_top
  · exact fun x hx ↦ DFunLike.congr_fun h (⟨x,hx⟩ : ker r.p)

omit [IsNoetherianRing A] [IsArtinianRing A] in
lemma socBound (r : Ray R A) [Module.Finite A T] : H R A r.P T ≤ H R A T r.P := by
  by_cases h : ∃ f : r.P →ₗ[A] T, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    obtain ⟨u,hu⟩ := throughTop r f
    have hn : u ≠ 0 := fun e ↦ hf (by rw [← hu,e];rfl)
    let e := LinearEquiv.ofBijective u ⟨u.injective_or_eq_zero.resolve_right hn,
      u.surjective_or_eq_zero.resolve_right hn⟩
    obtain ⟨i,hi⟩ := r.soc
    let l := LinearEquiv.ofBijective _ (show Function.Bijective (pre R T r.p) from
      ⟨preInj R T r.p r.hp.2.2.1, throughTop r⟩)
    let v := (post R r.S (i.comp e.symm.toLinearMap)).comp l.symm.toLinearMap
    exact sizeInj ((pre R r.P e.symm.toLinearMap).comp v)
      ((preInj R r.P _ e.symm.surjective).comp ((postInj R r.S (i.comp e.symm.toLinearMap) (hi.comp e.symm.injective)).comp l.symm.injective))
  · push Not at h
    rw [homZero R (show Subsingleton (r.P →ₗ[A] T) from ⟨fun a b ↦ (h a).trans (h b).symm⟩)]
    exact sizeNN

end Tops

section Splitting
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)}
  {Y : Type} [AddCommGroup Y] [Module A Y] [Module.Finite A Y] [Module.Projective A Y]

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma simpleEpi (h : Census L) (V : Type) [AddCommGroup V] [Module A V] [Module.Finite A V]
    [Nontrivial V] : ∃ r ∈ L, ∃ u : V →ₗ[A] r.S, Function.Surjective u := by
  obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (α := Submodule A V)
  have := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨r,hr,⟨e⟩⟩ := h (V ⧸ N)
  exact ⟨r,hr,e.symm.toLinearMap.comp N.mkQ,e.symm.surjective.comp N.mkQ_surjective⟩

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] [Module.Finite A Y] in
lemma splitProj {r : Ray R A} (u : Y →ₗ[A] r.S) (hu : Function.Surjective u) :
    ∃ v : Y →ₗ[A] r.P, Function.Surjective v ∧ r.p.comp v = u := by
  obtain ⟨v,hv⟩ := projective_lifting_property r.p u r.hp.2.2.1
  exact ⟨v,coverSurj r.hp v (by rw [hv]; exact hu),hv⟩

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] [Module.Finite A Y] in
lemma kerProj {r : Ray R A} (v : Y →ₗ[A] r.P) (hv : Function.Surjective v) :
    Module.Projective A (ker v) ∧ ker v ≠ ⊤ := by
  obtain ⟨s,hs⟩ := projective_lifting_property v LinearMap.id hv
  let t : Y →ₗ[A] ker v := (LinearMap.id - s.comp v).codRestrict _ (fun y ↦ by
    change v (y - s (v y)) = 0
    rw [map_sub, show v (s (v y)) = v y from DFunLike.congr_fun hs _,sub_self])
  constructor
  · refine Module.Projective.of_split (ker v).subtype t (LinearMap.ext fun y ↦ Subtype.ext ?_)
    change (y : Y) - s (v y) = y
    rw [show v y = 0 from y.2, map_zero,sub_zero]
  · intro e
    have := IsSimpleModule.nontrivial A r.S
    obtain ⟨x,hx⟩ := exists_ne (0 : r.S)
    obtain ⟨y,rfl⟩ := (r.hp.2.2.1.comp hv) x
    exact hx (by rw [Function.comp_apply,LinearMap.ker_eq_top.mp e]; exact map_zero r.p)

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma coverIso {r s : Ray R A} (u : r.P →ₗ[A] s.P)
    (hu : Function.Surjective (s.p.comp u)) : Function.Bijective u := by
  have hs := coverSurj s.hp u hu
  obtain ⟨t,ht⟩ := projective_lifting_property u LinearMap.id hs
  obtain ⟨a,ha⟩ := throughTop r (s.p.comp u)
  have he : Function.Surjective (r.p.comp t) := by
    apply (r.p.comp t).surjective_or_eq_zero.resolve_right
    intro hf
    have := IsSimpleModule.nontrivial A s.S
    obtain ⟨x,hx⟩ := exists_ne (0 : s.S)
    obtain ⟨y,rfl⟩ := s.hp.2.2.1 x
    apply hx
    exact calc
      _ = s.p (u (t y)) := congrArg s.p (DFunLike.congr_fun ht y).symm
      _ = a (r.p (t y)) := (DFunLike.congr_fun ha _).symm
      _ = 0 := by rw [show r.p (t y) = 0 from DFunLike.congr_fun hf y,map_zero]
  refine ⟨?_,hs⟩
  intro x y h
  obtain ⟨i,rfl⟩ := coverSurj r.hp t he x
  obtain ⟨j,rfl⟩ := coverSurj r.hp t he y
  exact congrArg t ((DFunLike.congr_fun ht i).symm.trans (h.trans (DFunLike.congr_fun ht j)))

end Splitting

/-! ## 5. Vanishing propagates through a presentation -/

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

def wt (x : L → ℝ) (Y : Type) [AddCommGroup Y] [Module A Y] : ℝ :=
  ∑ i : L, x i * D R A Y i.val.P

omit [IsArtinianRing A] in
lemma wtSplit {Y W : Type} [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    [AddCommGroup W] [Module A W] [Module.Finite A W] [Module.Projective A W]
    (v : Y →ₗ[A] W) (hv : Function.Surjective v) :
    wt x Y = wt x (ker v) + wt x W := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Dsplit R _ v hv,mul_add]

omit [IsArtinianRing A] in
lemma wtProd (Y W : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] [Module.Projective A Y]
    [AddCommGroup W] [Module A W] [Module.Finite A W] [Module.Projective A W] :
    wt x (Y × W) = wt x Y + wt x W := by
  let v := LinearMap.snd A Y W
  rw [wtSplit v (fun w ↦ ⟨(0,w),rfl⟩)]
  congr 1
  let t := (LinearMap.fst A Y W).comp (ker v).subtype
  have ht : Function.Bijective t := by
    constructor
    · intro a b he
      exact Subtype.ext (Prod.ext he ((show a.val.2 = 0 from a.2).trans b.2.symm))
    · exact fun y ↦ ⟨⟨(y,0),rfl⟩,rfl⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [Deq R (f := t) ht]

lemma wtNonneg (hL : Census L) (h : ∀ i : L, 0 ≤ wt x i.val.P)
    (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] [Module.Projective A Y] :
    0 ≤ wt x Y := by
  suffices ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module A V] [Module.Finite A V]
      [Module.Projective A V], size A V ≤ (n : ℝ) → 0 ≤ wt x V by
    exact this (Module.length A Y).toNat Y le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ hv
    rcases subsingleton_or_nontrivial V with hz | hz
    · simp [wt, Dzero R]
    obtain ⟨r,hr,u,hu⟩ := simpleEpi hL V
    obtain ⟨v,hs,-⟩ := splitProj u hu
    obtain ⟨hp,hk⟩ := kerProj v hs
    rw [wtSplit v hs]
    exact add_nonneg (ih (Module.length A (ker v)).toNat (by
      exact_mod_cast (show ((Module.length A (ker v)).toNat : ℝ) < n from
        (sizeSub hk).trans_le hv)) (ker v) le_rfl) (h ⟨r,hr⟩)

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma wtBound (hx : ∀ i, 0 ≤ x i) (r : Ray R A) :
    wt x r.Q + ∑ i : L, x i * (H R A r.S i.val.P - H R A i.val.P r.S) ≤ wt x r.P := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (r.inequality _) (hx i)

lemma wtNext (hx : ∀ i, 0 ≤ x i) (r : Ray R A) : wt x r.Q ≤ wt x r.P := by
  refine (le_add_of_nonneg_right ?_).trans (wtBound hx r)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i)
    (sub_nonneg.mpr (socBound (T := r.S) i.val))

end Weights

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma coverKer {Y M : Type} [AddCommGroup Y] [Module A Y]
    [AddCommGroup M] [Module A M] {r : Ray R A}
    (f : Y →ₗ[A] M) (hf : Function.Surjective f) (u : M →ₗ[A] r.S)
    (v : Y →ₗ[A] r.P) (hv : Function.Surjective v) (h : r.p.comp v = u.comp f) :
    ∃ b : ker v × r.Q →ₗ[A] ker u, Function.Surjective b := by
  obtain ⟨s,hs⟩ := projective_lifting_property v LinearMap.id hv
  let z := (ker v).subtype.coprod (s.comp ((ker r.p).subtype.comp r.q))
  have hh (x : ker v × r.Q) : v (z x) = r.q x.2 := by
    change v ((x.1 : Y) + s (r.q x.2)) = _
    rw [map_add, show v x.1 = 0 from x.1.2,zero_add]
    exact DFunLike.congr_fun hs _
  have hz (x) : f (z x) ∈ ker u := by
    change u (f (z x)) = 0
    rw [← show r.p (v (z x)) = u (f (z x)) from DFunLike.congr_fun h _,hh]
    exact (r.q x.2).2
  refine ⟨(f.comp z).codRestrict _ hz, ?_⟩
  intro x
  obtain ⟨y,hy⟩ := hf x
  have hr : v y ∈ ker r.p := by
    change r.p (v y) = 0
    rw [show r.p (v y) = u (f y) from DFunLike.congr_fun h _,hy]
    exact x.2
  obtain ⟨w,hw⟩ := r.hq.2.2.1 ⟨v y,hr⟩
  have hd : y - s (r.q w) ∈ ker v := by
    change v (y-s (r.q w)) = 0
    rw [map_sub,show v (s (r.q w)) = r.q w from DFunLike.congr_fun hs _,
      show (r.q w : r.P) = v y from congrArg Subtype.val hw,sub_self]
  refine ⟨(⟨_,hd⟩,w),Subtype.ext ?_⟩
  change f (y - s (r.q w) + s (r.q w)) = x
  rw [sub_add_cancel,hy]

lemma propagate (hL : Census L) (hx : ∀ i, 0 ≤ x i) (h : ∀ i : L, 0 ≤ wt x i.val.P)
    (r : Ray R A) (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hm : size A M ≤ (n : ℝ))
    (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] [Module.Projective A Y]
    (hy : wt x Y = 0) (f : Y →ₗ[A] M) (hf : Function.Surjective f)
    (a : r.P →ₗ[A] M) (ha : a ≠ 0) : wt x r.P = 0 := by
  induction n using Nat.strong_induction_on generalizing M Y with
  | h n ih =>
    have hn := wtNonneg hL h
    rcases subsingleton_or_nontrivial M with hm'|hm'
    · exact (ha (Subsingleton.elim _ _)).elim
    obtain ⟨s,hs,u,hu⟩ := simpleEpi hL M
    obtain ⟨v,hv,e⟩ := splitProj (u.comp f) (hu.comp hf)
    obtain ⟨hker,-⟩ := kerProj v hv
    rw [wtSplit v hv] at hy
    have hk := hn (ker v)
    have hp := hn s.P
    have he : wt x s.P = 0 := by linarith
    rcases (u.comp a).surjective_or_eq_zero with hu'|hu'
    · obtain ⟨c,hc⟩ := projective_lifting_property s.p (u.comp a) s.hp.2.2.1
      have hbij := coverIso (r := r) (s := s) c (by rw [hc]; exact hu')
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      rw [Deq R hbij]
    · have hk' : ker u ≠ ⊤ := by
        intro hh
        have := IsSimpleModule.nontrivial A s.S
        obtain ⟨z,hz⟩ := exists_ne (0 : s.S)
        obtain ⟨y,rfl⟩ := hu z
        exact hz (by rw [LinearMap.ker_eq_top.mp hh];rfl)
      obtain ⟨b,hb⟩ := coverKer f hf u v hv e
      let a' := a.codRestrict (ker u) (fun y ↦ DFunLike.congr_fun hu' y)
      have ha' : a' ≠ 0 := fun e ↦ ha (LinearMap.ext fun y ↦ congrArg Subtype.val
          (DFunLike.congr_fun e y))
      apply ih (Module.length A (ker u)).toNat _ (ker u) le_rfl (ker v × s.Q) _ b hb a' ha'
      · exact_mod_cast (show ((Module.length A (ker u)).toNat : ℝ) < n from
          (sizeSub hk').trans_le hm)
      · rw [wtProd]
        have hq := hn s.Q
        have hq' := wtNext hx s
        linarith

end Weights

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

omit [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A] in
lemma crossed : ∑ i : L, x i * wt x i.val.P = 0 := by
  unfold wt
  simp_rw [Finset.mul_sum]
  let t (i j : L) := x i * (x j * D R A i.val.P j.val.P)
  have h : (∑ i : L, ∑ j : L, t i j) = -(∑ i : L, ∑ j : L, t i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [t,D]
    ring
  change (∑ i : L, ∑ j : L, t i j) = 0
  linarith

lemma wtZero (hL : Census L) (hx : ∀ i, 0 ≤ x i) (h : ∀ i : L, 0 ≤ wt x i.val.P)
    (r : L) : wt x r.val.P = 0 := by
  have hpos i : 0 ≤ x i * wt x i.val.P := mul_nonneg (hx i) (h i)
  have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hpos i)).mp (crossed (x := x))
  by_contra hz
  refine (not_le.mpr (lt_of_le_of_ne (h r) (Ne.symm hz))) ?_
  apply Finset.sum_nonpos
  intro i hi
  rcases mul_eq_zero.mp (hn i hi) with he|he
  · rw [he,zero_mul]
  · by_cases ha : ∃ a : r.val.P →ₗ[A] i.val.P, a ≠ 0
    · obtain ⟨a,ha⟩ := ha
      have e := propagate hL hx h r.val (Module.length A i.val.P).toNat i.val.P
        le_rfl i.val.P he LinearMap.id Function.surjective_id a ha
      exact (hz e).elim
    · push Not at ha
      apply mul_nonpos_of_nonneg_of_nonpos (hx i)
      rw [D, homZero R (show Subsingleton (r.val.P →ₗ[A] i.val.P) from
        ⟨fun a b ↦ (ha a).trans (ha b).symm⟩),zero_sub]
      exact neg_nonpos.mpr sizeNN

end Weights

/-! ## 6. Finite separation and the positive weights argument -/

section Alternatives
variable {I J : Type*} [Fintype I]

open scoped Classical in
def dualPair (p : I → ℝ) (t : I × I) (k : I) : ℝ :=
  if p t.1 ≤ 0 then
    if 0 < p t.2 then
      p t.2 * (if t.1 = k then 1 else 0) - p t.1 * (if t.2 = k then 1 else 0)
    else (if t.1 = k then 1 else 0)
  else 0

omit [Fintype I] in
lemma pairPos (p : I → ℝ) (t : I × I) (k : I) : 0 ≤ dualPair p t k := by
  classical
  unfold dualPair
  split_ifs <;> simp <;> linarith

lemma pairValue (p : I → ℝ) (t : I × I) (b : I → ℝ) :
    ∑ k, dualPair p t k * b k =
    if p t.1 ≤ 0 then
      if 0 < p t.2 then p t.2 * b t.1 - p t.1 * b t.2 else b t.1
    else 0 := by
  classical
  by_cases h : p t.1 ≤ 0
  · by_cases g : 0 < p t.2 <;> simp [dualPair,h,g,sub_mul,Finset.sum_sub_distrib]
  · simp [dualPair,h]

lemma pairBound (p b : I → ℝ) (h : ∀ t : I × I, ∑ k, dualPair p t k * b k ≤ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, b i ≤ r * p i := by
  classical
  have hn (i : I) (hi : p i ≤ 0) : b i ≤ 0 := by
    simpa [pairValue, hi, not_lt.mpr hi] using h (i,i)
  by_cases hg : ∀ i, b i ≤ 0
  · exact ⟨0,le_rfl,by simpa using hg⟩
  push Not at hg
  obtain ⟨y,hy⟩ := hg
  have hp : 0 < p y := lt_of_not_ge fun h' ↦ hy.not_ge (hn y h')
  let F := Finset.univ.filter (fun i ↦ 0 < p i)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (fun i ↦ b i / p i) ⟨y, by simp [F,hp]⟩
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨b j / p j,(div_nonneg hy.le hp.le).trans (hmax y (by simp [F,hp])),?_⟩
  intro i
  rcases le_or_gt (p i) 0 with hi|hi
  · have q := h (i,j)
    rw [pairValue] at q
    have q' : p j * b i - p i * b j ≤ 0 := by simpa [hi,hj'] using q
    field_simp
    nlinarith
  · exact (div_le_iff₀ hi).mp (hmax i (by simp [F,hi]))

end Alternatives

section Alternatives
variable {I J : Type*}

lemma sumSwap [Fintype I] {T : Type*} [Fintype T]
    (a : T → I → ℝ) (w : T → ℝ) (b : I → ℝ) :
    ∑ i, (∑ t, w t * a t i) * b i = ∑ t, w t * ∑ i, a t i * b i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A finite alternative proved by eliminating one variable at a time. -/
lemma alternative (s : Finset J) (I : Type*) [Fintype I] (a : J → I → ℝ) (b : I → ℝ)
    (h : ¬ ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ ∀ i, b i ≤ ∑ j ∈ s, z j * a j i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i * b i ∧
      ∀ j ∈ s, ∑ i, w i * a j i ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have he : ¬ ∀ i, b i ≤ 0 := fun he ↦ h ⟨0,fun _ ↦ le_rfl, by simpa using he⟩
    push Not at he
    obtain ⟨y,hy⟩ := he
    refine ⟨fun i ↦ if i = y then 1 else 0, fun i ↦ ?_, by simp [hy],by simp⟩
    by_cases e : i = y <;> simp [e]
  | @insert j s hj ih =>
    let p := a j
    let v := dualPair p
    let d (k : J) (t : I × I) := ∑ i, v t i * a k i
    let e (t : I × I) := ∑ i, v t i * b i
    have hne : ¬ ∃ z : J → ℝ, (∀ k, 0 ≤ z k) ∧ ∀ t, e t ≤ ∑ k ∈ s, z k * d k t := by
      rintro ⟨z,hz,he⟩
      let b' (i : I) := b i - ∑ k ∈ s, z k * a k i
      have hb' : ∀ t, ∑ i, dualPair p t i * b' i ≤ 0 := by
        intro t
        dsimp [b']
        simp_rw [mul_sub,Finset.sum_sub_distrib]
        refine sub_nonpos.mpr ((he t).trans_eq ?_)
        simp only [d,v,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        ring
      obtain ⟨r,hr,ht⟩ := pairBound p b' hb'
      refine h ⟨Function.update z j r, ?_, ?_⟩
      · intro k
        by_cases hk : k = j
        · simpa [hk] using hr
        · simpa [hk] using hz k
      · intro i
        rw [Finset.sum_insert hj,Function.update_self,
          show ∑ k ∈ s, Function.update z j r k * a k i = ∑ k ∈ s, z k * a k i from
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Function.update_of_ne (show k ≠ j from fun e ↦ hj (e ▸ hk))]]
        exact (sub_le_iff_le_add).mp (ht i)
    obtain ⟨w,hw,hb,ha⟩ := ih _ d e hne
    refine ⟨fun i ↦ ∑ t, w t * v t i, fun i ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hw t) (pairPos p t i), ?_,?_⟩
    · rwa [sumSwap]
    intro k hk
    rw [sumSwap]
    rcases Finset.mem_insert.mp hk with rfl|hh
    · apply Finset.sum_nonpos
      intro t _
      apply mul_nonpos_of_nonneg_of_nonpos (hw t)
      change (∑ i, dualPair p t i * p i) ≤ 0
      rw [pairValue]
      split_ifs <;> nlinarith
    · exact ha k hh

end Alternatives

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

/-- A weak equilibrium has no positive discrepancy (by propagation).
Separating each positive coordinate vector now gives an equilibrium
with positive mass at any prescribed vertex. -/
lemma equilibrium (hL : Census L) (i : L) :
    ∃ w : L → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < w i ∧ ∀ j : L, wt w j.val.P = 0 := by
  classical
  let a (j k : L) := D R A k.val.P j.val.P
  let b (k : L) := if k = i then (1 : ℝ) else 0
  have hn : ¬ ∃ z : L → ℝ, (∀ j, 0 ≤ z j) ∧
      ∀ k, b k ≤ ∑ j ∈ Finset.univ, z j * a j k := by
    rintro ⟨z,hz,he⟩
    have hw : ∀ k : L, 0 ≤ wt z k.val.P := fun k ↦
      le_trans (by unfold b; split <;> simp) (he k)
    have h : 1 ≤ wt z i.val.P := by simpa [b,wt,a] using he i
    rw [wtZero hL hz hw i] at h
    norm_num at h
  obtain ⟨w,hw,hb,ha⟩ := alternative Finset.univ L a b hn
  have h : ∀ j : L, 0 ≤ wt w j.val.P := by
    intro j
    rw [← neg_nonpos, wt,← Finset.sum_neg_distrib]
    refine (le_of_eq ?_).trans (ha j (Finset.mem_univ _))
    apply Finset.sum_congr rfl
    intro k _
    dsimp [a,D]
    ring
  exact ⟨w,hw,by simpa [b] using hb,wtZero hL hw h⟩

lemma raySimple (hL : Census L) (i : L) (T : Type) [AddCommGroup T] [Module A T]
    [IsSimpleModule A T] [Module.Finite A T] : D R A i.val.P T = 0 := by
  obtain ⟨w,hw,hi,h⟩ := equilibrium hL i
  obtain ⟨r,hr,⟨e⟩⟩ := hL T
  let v (j : L) := w j * (H R A r.S j.val.P - H R A j.val.P r.S)
  have hv (j : L) : 0 ≤ v j := mul_nonneg (hw j) (sub_nonneg.mpr (socBound j.val))
  have hs := wtBound hw r
  have hl := wtNonneg hL (x := w) (fun j ↦ (h j).ge) r.Q
  have hm : wt w r.P = 0 := h ⟨r,hr⟩
  have hi' : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ ↦ hv j) (Finset.mem_univ i)
  have ht : v i = 0 := le_antisymm (hi'.trans (by
    change wt w r.Q + ∑ j, v j ≤ wt w r.P at hs
    linarith)) (hv i)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hi.ne')
  have h₁ : H R A T i.val.P ≤ H R A r.S i.val.P :=
    sizeInj _ (preInj R i.val.P e.toLinearMap e.surjective)
  have h₂ : H R A i.val.P r.S ≤ H R A i.val.P T :=
    sizeInj _ (postInj R i.val.P e.toLinearMap e.injective)
  exact sub_eq_zero.mpr (le_antisymm (socBound i.val)
    (h₁.trans (he.le.trans h₂)))

end Weights

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

/-! ## 7. From equality on simples to Baer’s criterion -/

lemma projSimple (hL : Census L) (T : Type) [AddCommGroup T] [Module A T]
    [IsSimpleModule A T] [Module.Finite A T]
    (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] [Module.Projective A Y] :
    D R A Y T = 0 := by
  suffices ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module A V] [Module.Finite A V]
      [Module.Projective A V], size A V ≤ (n : ℝ) → D R A V T = 0 by
    exact this (Module.length A Y).toNat Y le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ hv
    rcases subsingleton_or_nontrivial V with hz | hz
    · exact Dzero R T
    obtain ⟨r,hr,u,hu⟩ := simpleEpi hL V
    obtain ⟨v,hs,-⟩ := splitProj u hu
    obtain ⟨hp,hk⟩ := kerProj v hs
    have h₁ := ih (Module.length A (ker v)).toNat (by
      exact_mod_cast (show ((Module.length A (ker v)).toNat : ℝ) < n from
        (sizeSub hk).trans_le hv)) (ker v) le_rfl
    have h₂ : D R A r.P T = 0 := raySimple hL ⟨r,hr⟩ T
    rw [Dsplit R T v hs, h₁, h₂, add_zero]

lemma nonnegRegular (hL : Census L)
    (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] :
    0 ≤ D R A A Y := by
  suffices ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module A V] [Module.Finite A V],
      size A V ≤ (n : ℝ) → 0 ≤ D R A A V by
    exact this (Module.length A Y).toNat Y le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hv
    rcases subsingleton_or_nontrivial V with hz | hz
    · rw [D, homZero R (show Subsingleton (A →ₗ[A] V) from inferInstance),
        homZero R (show Subsingleton (V →ₗ[A] A) from inferInstance), sub_self]
    obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (α := Submodule A V)
    have hs := isSimpleModule_iff_isCoatom.mpr hN
    have hn := sizeSub hN.1
    have hi := ih (Module.length A N).toNat (by
      exact_mod_cast (show ((Module.length A N).toNat : ℝ) < n from hn.trans_le hv)) N le_rfl
    have he : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, N.range_subtype, N.ker_mkQ]
    have hw := Dsum R A _ _ N.subtype_injective N.mkQ_surjective he
    rw [projSimple hL (V ⧸ N) A, add_zero] at hw
    exact hi.trans hw

end Weights

section Weights
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  [IsArtinianRing R] [Module.Finite R A] [IsNoetherianRing A] [IsArtinianRing A]

variable {L : Finset (Ray R A)} {x : L → ℝ}

/-- Apply the inequality to an ideal and its quotient. Equality for the
regular module forces surjectivity of restriction, i.e., Baer's criterion. -/
lemma conclude (hL : Census L) : Module.Injective A A := by
  apply Module.Baer.injective
  intro I u
  have h₁ := nonnegRegular hL I
  have h₂ := nonnegRegular hL (A ⧸ I)
  have he : Function.Exact I.subtype I.mkQ := by
    rw [LinearMap.exact_iff, I.range_subtype, I.ker_mkQ]
  have h₃ := homAdd R A _ _ I.subtype_injective I.mkQ_surjective he
  have h₄ : H R A A A = H R A (A ⧸ I) A + size R (LinearMap.range (pre R A I.subtype)) :=
    homSurj R _ _ I.subtype_injective I.mkQ_surjective he
  have ht : LinearMap.range (pre R A I.subtype) = ⊤ := by
    by_contra hn
    have h₅ : size R (LinearMap.range (pre R A I.subtype)) < H R A I A := sizeSub hn
    unfold D at h₁ h₂
    linarith
  obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp ht u
  exact ⟨v, fun x hx ↦ DFunLike.congr_fun hv (⟨x,hx⟩ : I)⟩

end Weights

end
end ArtinAR

theorem OMA.solution : type_of% @OMA.S_mo_314352.main := by
  intro R A _ _ _ _ _ h
  let h₁ : IsNoetherianRing A := isNoetherian_of_tower R (inferInstance : IsNoetherian R A)
  let h₂ : IsArtinianRing A := isArtinian_of_tower R (inferInstance : IsArtinian R A)
  obtain ⟨L,hL⟩ := ArtinAR.finiteRays (R := R) h
  exact ArtinAR.conclude hL
