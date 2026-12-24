import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
The finite-field argument is adapted from the local torsion comparison
proof by @drdedge. Here its conclusion identifies a projected Hecke
eigenvalue rather than a residual representation.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace ESBad



/-
# Singular fibers in all characteristics

The local valuation and tangent polynomial lemmas follow
`proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H1.lean`,
which credits @mnewlin, @kaleidoKurt and @paulogeyer.

Translate the singularity to the origin and use the pencil of lines through
it. For a line of slope t and tangent roots r,s the coordinate z = 1/(t-r)
has addition law z + w + (r-s)zw. The point at infinity maps to zero.
-/
noncomputable section
namespace SingularFiber
open WeierstrassCurve
open scoped Classical
variable {K : Type} [Field K]

structure Chart (W : WeierstrassCurve K) where
  u : K
  v : K
  r : K
  s : K
  h1 : W.a₁ = -(r+s)
  h2 : W.a₂ = -r*s - 3*u
  h3 : W.a₃ = -2*v - W.a₁*u
  h4 : W.a₄ = W.a₁*v - 3*u^2 - 2*W.a₂*u
  h6 : W.a₆ = v^2 + W.a₁*u*v + W.a₃*v - u^3 - W.a₂*u^2 - W.a₄*u

namespace Chart
variable {W : WeierstrassCurve K} (C : Chart W)

def f (t : K) := (t-C.r)*(t-C.s)

lemma equation (x y : K) :
    W.toAffine.Equation (C.u+x) (C.v+y) ↔
      y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2 := by
  rw [Affine.equation_iff, ← sub_eq_zero, ← sub_eq_zero (a := y^2 - _)]
  rw [C.h6, C.h4, C.h3, C.h2, C.h1]
  ring_nf

lemma smooth (x y : K) :
    W.toAffine.Nonsingular (C.u+x) (C.v+y) ↔
      (y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2) ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', C.equation]
  refine and_congr_right fun he => ⟨?_, ?_⟩
  · rintro h rfl
    have hy : y = 0 := by simpa using he
    subst y
    rw [C.h4, C.h3] at h
    rcases h with h|h <;> exact h (by ring)
  · intro hx
    by_contra! bad
    rw [C.h4, C.h3, C.h2, C.h1] at bad
    apply pow_ne_zero 3 hx
    linear_combination 2 * he - x * bad.1 - y * bad.2

lemma ok (t : K) (h : C.f t ≠ 0) :
    W.toAffine.Nonsingular (C.u+C.f t) (C.v+t*C.f t) := by
  rw [C.smooth]
  exact ⟨by unfold f; ring, h⟩

def pt (t : K) (h : C.f t ≠ 0) : W.toAffine.Point :=
  .some _ _ (C.ok t h)

lemma cover (P : W.toAffine.Point) :
    P = 0 ∨ ∃ (t : K) (h : C.f t ≠ 0), P = C.pt t h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    obtain ⟨X, rfl⟩ : ∃ X, x = C.u + X := ⟨x-C.u, by ring⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, y = C.v + Y := ⟨y-C.v, by ring⟩
    obtain ⟨he, hx⟩ := (C.smooth X Y).mp h
    have hf : C.f (Y/X) = X := by
      unfold f
      field_simp
      linear_combination he
    refine ⟨Y/X, hf.symm ▸ hx, ?_⟩
    unfold pt
    congr 1 <;> simp [hf, div_mul_cancel₀ _ hx]

def z : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => (x-C.u)/(y-C.v-C.r*(x-C.u))

lemma zpt (t : K) (h : C.f t ≠ 0) : C.z (C.pt t h) = 1/(t-C.r) := by
  have hn := (mul_ne_zero_iff.mp h).1
  simp only [pt, z, add_sub_cancel_left, ← sub_mul]
  exact (div_eq_div_iff (mul_ne_zero hn h) hn).mpr (by ring)

lemma z_inj : Function.Injective C.z := by
  intro P Q
  rcases C.cover P with rfl|⟨t,h,rfl⟩ <;> rcases C.cover Q with rfl|⟨u,g,rfl⟩
  · exact fun _ => rfl
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp g).1) e.symm).elim
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp h).1) e).elim
  · rw [C.zpt, C.zpt, one_div, one_div, inv_inj, sub_left_inj]
    rintro rfl
    rfl

lemma z_range (a : K) : (∃ P, C.z P = a) ↔ 1 + (C.r-C.s)*a ≠ 0 := by
  constructor
  · rintro ⟨P, rfl⟩
    rcases C.cover P with rfl|⟨t,h,rfl⟩
    · change 1 + _ * (0 : K) ≠ 0
      simp
    · rw [C.zpt]
      obtain ⟨hr,hs⟩ := mul_ne_zero_iff.mp h
      intro he
      field_simp at he
      exact hs (by linear_combination he)
  · intro h
    by_cases ha : a = 0
    · exact ⟨0, ha.symm⟩
    have hf : C.f (1/a+C.r) ≠ 0 := by
      unfold f
      apply mul_ne_zero
      · rw [add_sub_cancel_right]; exact one_div_ne_zero ha
      · intro he
        field_simp at he
        exact h (by linear_combination he)
    exact ⟨C.pt _ hf, by rw [C.zpt, add_sub_cancel_right, one_div_one_div]⟩

lemma vertical (t w : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) = 0) : C.pt t ht + C.pt w hw = 0 := by
  apply Affine.Point.add_of_Y_eq
  · unfold f
    linear_combination (t-w) * hd
  · rw [Affine.negY, C.h3, C.h1]
    have e : C.f t = C.f w := by unfold f; linear_combination (t-w) * hd
    rw [e]
    linear_combination C.f w * hd

lemma nonvert (t w : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0) :
    ¬ (C.u+C.f t = C.u+C.f w ∧
      C.v+t*C.f t = W.toAffine.negY (C.u+C.f w) (C.v+w*C.f w)) := by
  rintro ⟨hx, hy⟩
  rw [Affine.negY, C.h3, C.h1, ← add_left_cancel hx] at hy
  exact mul_ne_zero hd ht (by linear_combination hy)

lemma chord (t w z : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0)
    (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s) :
    W.toAffine.slope (C.u+C.f t) (C.u+C.f w) (C.v+t*C.f t) (C.v+w*C.f w) = t+w-z := by
  by_cases hx : C.u+C.f t = C.u+C.f w
  · have he : t = w := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-w)*(t+w-(C.r+C.s)) = 0 by unfold f at hx; linear_combination hx)).resolve_right hd)
    subst w
    have hny := fun h => C.nonvert t t ht hd ⟨hx,h⟩
    rw [Affine.slope_of_Y_ne hx hny, div_eq_iff (sub_ne_zero.mpr hny),
      Affine.negY, C.h4, C.h3, C.h2, C.h1]
    unfold f
    linear_combination (t-C.r)*(t-C.s) * hz
  · rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    unfold f
    linear_combination (t-w)*hz

lemma sumCoords (t w z : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) ≠ 0) (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s)
    (hz' : C.f z ≠ 0) : C.pt t ht + C.pt w hw = C.pt z hz' := by
  unfold pt
  rw [Affine.Point.add_some (C.nonvert t w ht hd), Affine.Point.some.injEq]
  rw [C.chord t w z ht hd hz]
  have hx : W.toAffine.addX (C.u+C.f t) (C.u+C.f w) (t+w-z) = C.u+C.f z := by
    rw [Affine.addX, C.h2, C.h1]
    unfold f
    linear_combination -2*hz
  refine ⟨hx, ?_⟩
  rw [Affine.addY, Affine.negAddY, Affine.negY, hx, C.h3, C.h1]
  unfold f
  linear_combination -(t+z-(C.r+C.s))*hz

lemma law (P Q : W.toAffine.Point) :
    C.z (P+Q) = C.z P + C.z Q + (C.r-C.s)*C.z P*C.z Q := by
  rcases C.cover P with rfl|⟨t,ht,rfl⟩
  · simp [z]
  rcases C.cover Q with rfl|⟨w,hw,rfl⟩
  · simp [z]
  obtain ⟨tr, ts⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨wr, ws⟩ := mul_ne_zero_iff.mp hw
  by_cases hd : t+w-(C.r+C.s) = 0
  · rw [C.vertical t w ht hw hd, C.zpt, C.zpt]
    change (0 : K) = _
    field_simp
    linear_combination -hd
  let l := (t*w-C.r*C.s)/(t+w-(C.r+C.s))
  have hz : l * (t+w-(C.r+C.s)) = t*w-C.r*C.s := div_mul_cancel₀ _ hd
  have hz' : C.f l ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact mul_ne_zero tr wr (by linear_combination (t+w-(C.r+C.s))*h - hz)
    · intro h
      exact mul_ne_zero ts ws (by linear_combination (t+w-(C.r+C.s))*h - hz)
  have hl := (mul_ne_zero_iff.mp hz').1
  rw [C.sumCoords t w l ht hw hd hz hz', C.zpt, C.zpt, C.zpt]
  field_simp
  linear_combination -hz

def cusp (h : C.r = C.s) : W.toAffine.Point ≃+ K where
  toEquiv := Equiv.ofBijective C.z ⟨C.z_inj, fun a => (C.z_range a).mpr (by simp [h])⟩
  map_add' P Q := by change C.z _ = C.z P + C.z Q; simp [law,h]

def tor (P : W.toAffine.Point) := 1+(C.r-C.s)*C.z P

def param (P : W.toAffine.Point) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (C.tor P) ((C.z_range _).mp ⟨P,rfl⟩))

def node (h : C.r ≠ C.s) : W.toAffine.Point ≃+ Additive Kˣ where
  toEquiv := Equiv.ofBijective C.param (by
    have d := sub_ne_zero.mpr h
    constructor
    · intro P Q e
      have a : C.tor P = C.tor Q := congrArg (fun y : Additive Kˣ => (y.toMul : K)) e
      exact C.z_inj (mul_left_cancel₀ d (add_left_cancel a))
    · intro y
      have a : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) = y.toMul := by field_simp; ring
      obtain ⟨P,hP⟩ := (C.z_range _).mpr (a.symm ▸ y.toMul.ne_zero : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) ≠ 0)
      refine ⟨P, Additive.toMul.injective (Units.ext ?_)⟩
      change C.tor P = y.toMul
      rwa [tor,hP])
  map_add' P Q := by
    apply Additive.toMul.injective
    apply Units.ext
    change C.tor (P+Q) = C.tor P * C.tor Q
    unfold tor
    rw [law]
    ring

include C in
lemma c4 : W.c₄ = (C.r-C.s)^4 := by
  unfold c₄ b₂ b₄
  rw [C.h4,C.h3,C.h2,C.h1]
  ring

lemma center : 18*W.b₆-W.b₂*W.b₄ = C.u*W.c₄ := by
  unfold c₄ b₆ b₂ b₄
  rw [C.h6,C.h4,C.h3,C.h2,C.h1]
  ring

end Chart

lemma doubleRoot [IsAlgClosed K] (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x z : K, P.b = P.a * -(x+x+z) ∧ P.c = P.a * (x*x+x*z+x*z) ∧
      P.d = P.a * -(x*x*z) := by
  obtain ⟨x,y,z,h⟩ := Multiset.card_eq_three.mp
    ((Cubic.splits_iff_card_roots (φ := RingHom.id K) ha).mp (IsAlgClosed.splits _))
  have bad := mt (Cubic.discr_ne_zero_iff_roots_ne ha h).mpr (not_not.mpr hd)
  obtain ⟨u,w,e⟩ : ∃ u w, (P.map (RingHom.id K)).roots = {u,u,w} := by
    by_cases a : x = y
    · subst y; exact ⟨x,z,h⟩
    by_cases b : x = z
    · subst z; exact ⟨x,y,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
    have : y = z := by by_contra c; exact bad ⟨a,b,c⟩
    subst z
    exact ⟨y,x,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
  exact ⟨u,w,Cubic.b_eq_three_roots ha e,Cubic.c_eq_three_roots ha e,Cubic.d_eq_three_roots ha e⟩

/-- In characteristic two translate the equation directly. Otherwise the
2-torsion cubic has a repeated root, even in characteristic three. -/
lemma singular [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) :
    ∃ x y : K, W.a₃ = -2*y-W.a₁*x ∧ W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x ∧
      W.a₆ = y^2+W.a₁*x*y+W.a₃*y-x^3-W.a₂*x^2-W.a₄*x := by
  by_cases h : (2:K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    by_cases a : W.a₁ = 0
    · rw [Δ_of_char_two,a] at hd
      have b : W.a₃ = 0 := by simpa using hd
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by decide)
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x^3+W.a₂*x^2+W.a₄*x+W.a₆) (n := 2) (by decide)
      refine ⟨x,y,by simp [a,b,h],?_,?_⟩
      · rw [a]; linear_combination -hx + (2*x^2+W.a₂*x)*h
      · rw [a,b,hy]; ring
    let x := -W.a₃/W.a₁
    let y := (3*x^2+2*W.a₂*x+W.a₄)/W.a₁
    have b : W.a₃ = -2*y-W.a₁*x := by rw [h]; unfold x; field_simp; ring
    have c : W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x := by unfold y; field_simp; ring
    refine ⟨x,y,b,c,?_⟩
    let T : VariableChange K := ⟨1,x,0,y⟩
    have d : (T • W).Δ = 0 := by rw [variableChange_Δ,hd,mul_zero]
    have b' : (T • W).a₃ = 0 := by simp [variableChange_a₃,T,b]; ring
    have c' : (T • W).a₄ = 0 := by simp [variableChange_a₄,T,c]; ring
    have a' : (T • W).a₁ = W.a₁ := by simp [variableChange_a₁,T]
    have four : (4:K) = 0 := by linear_combination 2*h
    rw [Δ_of_char_two,b₈,b',c',a'] at d
    have e : (T • W).a₆ = 0 := by simpa [four,a] using d
    simp [variableChange_a₆,T] at e
    linear_combination e
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4:K) ≠ 0
    rw [show (4:K) = 2^2 by ring]
    exact pow_ne_zero _ h
  obtain ⟨x,z,b,c,d⟩ := doubleRoot _ ha (by rw [twoTorsionPolynomial_discr,hd,mul_zero])
  simp only [twoTorsionPolynomial,b₂,b₄,b₆] at b c d
  refine ⟨x,-(W.a₁*x+W.a₃)/2,?_,?_,?_⟩
  · field_simp; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination 2*x*b + c - 2*W.a₁ * (div_mul_cancel₀ (-(W.a₁*x+W.a₃)) h)
  · field_simp
    linear_combination x^2*b + x*c + d

open Polynomial
lemma chart [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) : Nonempty (Chart W) := by
  obtain ⟨x,y,b,c,d⟩ := singular W hd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (X^2+C W.a₁*X-C (W.a₂+3*x))
    (by apply ne_of_eq_of_ne (b := (2 : WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  simp [IsRoot.def] at hr
  refine ⟨⟨x,y,r,-W.a₁-r,by ring,?_,b,c,d⟩⟩
  linear_combination -hr
variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
omit [Fintype k] in
lemma descend {p : k[X]} (hp : p.Splits) {r : K}
    (hr : r ∈ (p.map (algebraMap k K)).roots) : ∃ x : k, algebraMap k K x = r := by
  rw [hp.roots_map,Multiset.mem_map] at hr
  obtain ⟨x,_,e⟩ := hr
  exact ⟨x,e⟩

lemma fixed {r : K} (hr : FiniteField.frobeniusAlgHom k K r = r) :
    ∃ x : k, algebraMap k K x = r := by
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  apply descend (p := X^Fintype.card k-X)
  · rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k h,← Finset.card_def,Finset.card_univ]
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h)]
    simpa [IsRoot.def,sub_eq_zero] using (show r^Fintype.card k = r from hr)

namespace Chart
lemma factor {W : WeierstrassCurve K} (A : Chart W) :
    tangentPolynomial W = C W.c₄ * (X-C A.r) * (X-C A.s) := by
  have e : 54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄ = -(A.r*A.s*W.c₄) := by
    linear_combination 3*A.center + W.c₄*A.h2
  unfold tangentPolynomial
  rw [e,A.h1]
  simp only [map_neg,map_mul,map_add]
  ring

variable {D : WeierstrassCurve k} (A : Chart (D.baseChange K))
lemma branches (h : D.c₄ ≠ 0) :
    let σ := FiniteField.frobeniusAlgHom k K
    if (tangentPolynomial D).Splits then σ A.r = A.r ∧ σ A.s = A.s
    else σ A.r = A.s ∧ σ A.s = A.r := by
  intro σ
  let i := algebraMap k K
  have fac : (tangentPolynomial D).map i = C (i D.c₄)*(X-C A.r)*(X-C A.s) := by
    rw [tangentPolynomial_map]; simpa only [baseChange,map_c₄] using A.factor
  have hr : A.r ∈ ((tangentPolynomial D).map i).roots := by
    rw [fac,mem_roots (by simp [h,i,X_sub_C_ne_zero])]
    simp [IsRoot.def]
  have sum : σ A.r + σ A.s = A.r + A.s := by
    have e : i D.a₁ = -(A.r+A.s) := A.h1
    have t := σ.commutes D.a₁
    change σ (i D.a₁) = i D.a₁ at t
    simpa only [e,map_neg,map_add,neg_inj] using t
  split
  next hs =>
    obtain ⟨x,hx⟩ := descend hs hr
    have a : σ A.r = A.r := hx ▸ σ.commutes x
    exact ⟨a,by rw [a] at sum; exact add_left_cancel sum⟩
  next hs =>
    have ne : σ A.r ≠ A.r := by
      intro e
      obtain ⟨x,hx⟩ := fixed e
      obtain ⟨y,hy⟩ := fixed (k := k) (r := A.s) (add_left_cancel (by rw [e] at sum; exact sum : A.r + σ A.s = A.r + A.s))
      apply hs
      have eq : tangentPolynomial D = C D.c₄*(X-C x)*(X-C y) := by
        apply Polynomial.map_injective i i.injective
        simp [fac,i,hx,hy]
      rw [eq]
      exact ((Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)
    have root := isRoot_of_mem_roots hr
    have t := congrArg (Polynomial.map σ.toRingHom) fac
    rw [Polynomial.map_map,show σ.toRingHom.comp i = i from AlgHom.comp_algebraMap σ] at t
    rw [t] at root
    have a : σ A.r = A.s := by
      have z : A.r = σ A.s := by
        apply Or.resolve_left _ (Ne.symm ne)
        simpa [IsRoot.def,i,h,sub_eq_zero,σ] using root
      rw [← z,add_comm A.r A.s] at sum
      exact add_right_cancel sum
    exact ⟨a,by rw [a,add_comm A.r] at sum; exact add_left_cancel sum⟩

omit [Fintype k] in
-- The center identity recovers u without dividing by 2 or 3. Subtracting
-- the two curve equations then forces the square of the y difference to vanish.
lemma coords (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) : σ A.u = A.u ∧ σ A.v = A.v := by
  have u := congrArg σ A.center
  simp only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄,map_mul,map_sub,map_ofNat,AlgHom.commutes] at u
  have hu : σ A.u = A.u := by
    apply mul_right_cancel₀ (show algebraMap k K D.c₄ ≠ 0 by simp [h])
    rw [← u]
    simpa only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄] using A.center
  refine ⟨hu,?_⟩
  have d := congrArg σ A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_sub,
    map_pow,AlgHom.commutes,hu] at d
  have B := A.h3
  have E := A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at B E
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination E - d - (σ A.v - A.v)*B

omit [Fintype k] in
lemma torMap (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) (t : K) (ht : A.f t ≠ 0)
    (hr : σ t ≠ A.r) :
    A.tor (Affine.Point.map (W' := D.toAffine) σ (A.pt t ht)) =
      (σ t - A.s)/(σ t - A.r) := by
  obtain ⟨u,v⟩ := A.coords σ h
  have hf := (map_ne_zero_iff σ σ.injective).mpr ht
  change 1+(A.r-A.s)*((σ (A.u+A.f t)-A.u)/
    (σ (A.v+t*A.f t)-A.v-A.r*(σ (A.u+A.f t)-A.u))) = _
  rw [map_add,map_add,map_mul,u,v,add_sub_cancel_left,add_sub_cancel_left,← sub_mul]
  have ne := sub_ne_zero.mpr hr
  field_simp
  ring

/-- Exchanging the two tangents inverts the slope ratio, giving the negative sign. -/
lemma action (h : D.c₄ ≠ 0) (hne : A.r ≠ A.s) (P : (D.baseChange K).toAffine.Point) :
    A.node hne (Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k K) P) =
      (if (tangentPolynomial D).Splits then (Nat.card k : ℤ) else -(Nat.card k : ℤ)) • A.node hne P := by
  rcases A.cover P with rfl|⟨t,ht,rfl⟩
  · simp
  let σ := FiniteField.frobeniusAlgHom k K
  have tr : t ≠ A.r := by intro e; exact ht (by simp [f,e])
  have ts : t ≠ A.s := by intro e; exact ht (by simp [f,e])
  have tp : A.tor (A.pt t ht) = (t-A.s)/(t-A.r) := by
    rw [tor,zpt]
    have := sub_ne_zero.mpr tr
    field_simp
    ring
  have b := A.branches h
  apply Additive.toMul.injective
  rw [toMul_zsmul,Nat.card_eq_fintype_card]
  split
  next hs =>
    rw [if_pos hs] at b
    rw [zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change A.tor _ = σ (A.tor (A.pt t ht))
    have hr : σ t ≠ A.r := fun e => tr (σ.injective (e.trans b.1.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2]
  next hs =>
    rw [if_neg hs] at b
    rw [zpow_neg,zpow_natCast]
    apply Units.ext
    rw [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]
    change A.tor _ = (σ (A.tor (A.pt t ht)))⁻¹
    have hr : σ t ≠ A.r := fun e => ts (σ.injective (e.trans b.2.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2,inv_div]

end Chart
section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

end Local
end SingularFiber

open SingularFiber WeierstrassCurve IsLocalRing
open scoped Classical

lemma singularRelation :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    ¬ M.HasGoodReduction R →
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    if M.HasMultiplicativeReduction R then
      ∃ e : Y ≃+ Additive (AlgebraicClosure k)ˣ, ∀ P : Y,
        e (F P) = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • e P
    else Nonempty (Y ≃+ AlgebraicClosure k) := by
  intro v inst U hU R k D hg Y F
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 :=
    (hasGoodReduction_iff_isElliptic_reduction R).trans
      (D.isElliptic_iff.trans isUnit_iff_ne_zero)
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (tangentPolynomial D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    change (∃ _ : U.HasMultiplicativeReduction R,
      ((tangentPolynomial (U.integralModel R)).map (residue R)).Splits) ↔ _
    rw [tangentPolynomial_map, exists_prop, mult]
    rfl
  have hd : D.Δ = 0 := Classical.byContradiction fun e => hg (good.mpr e)
  obtain ⟨A⟩ := chart (D.baseChange (AlgebraicClosure k)) (by simp [baseChange,hd])
  have test : D.c₄ ≠ 0 ↔ A.r ≠ A.s := by
    have a : algebraMap k (AlgebraicClosure k) D.c₄ = (A.r-A.s)^4 := by
      simpa only [WeierstrassCurve.baseChange,map_c₄] using A.c4
    rw [← (map_ne_zero_iff (algebraMap k (AlgebraicClosure k))
      (algebraMap k (AlgebraicClosure k)).injective),a]
    simp [sub_eq_zero]
  split
  next hm =>
    have hc := (mult.mp hm).2
    refine ⟨A.node (test.mp hc), fun P => ?_⟩
    have hs := split.trans (and_iff_right (mult.mp hm))
    simp only [hs]
    exact A.action hc (test.mp hc) P
  next hm => exact ⟨A.cusp (Classical.byContradiction fun e => hm (mult.mpr ⟨hd,test.mpr e⟩))⟩

end
end ESBad

open WeierstrassCurve
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1.H3 := by
  intro v inst M hM R k D Y F bad z J add π φ T faith equiv scalar rel
  have hs := ESBad.singularRelation v M bad
  have nz : (Nat.card k : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases hm : M.HasMultiplicativeReduction R
  · rw [if_pos hm] at hs
    obtain ⟨e, he⟩ := hs
    let t : ℤ := if M.HasSplitMultiplicativeReduction R then 1 else -1
    have ft (x : J) : F (π x) = ((Nat.card k : ℤ) * t) • π x := by
      apply e.injective
      rw [he, map_zsmul]
      change (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
        else -(Nat.card k : ℤ)) • e (π x) = ((Nat.card k : ℤ) * t) • e (π x)
      by_cases split : M.HasSplitMultiplicativeReduction R <;> simp [t, split]
    have eq : (Nat.card k : ℤ) * z - (Nat.card k : ℤ) * t = 0 := by
      apply faith
      intro x
      rw [sub_smul, sub_eq_zero, mul_smul, ← scalar, ← rel, equiv, ft]
    have hz := mul_left_cancel₀ nz (sub_eq_zero.mp eq)
    refine ⟨hm, ?_⟩
    by_cases split : M.HasSplitMultiplicativeReduction R <;> simp [hz, t, split]
  · rw [if_neg hm] at hs
    obtain ⟨e⟩ := hs
    have ch : (Nat.card k : k) = 0 := by
      rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
    have hz : (Nat.card k : AlgebraicClosure k) = 0 := by
      rw [← map_natCast (algebraMap k (AlgebraicClosure k)) (Nat.card k), ch, map_zero]
    exfalso
    apply nz
    apply faith
    intro x
    apply e.injective
    rw [map_zsmul, map_zero, zsmul_eq_mul, Int.cast_natCast, hz, zero_mul]
