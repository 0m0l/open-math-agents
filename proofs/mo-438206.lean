import OMAStatements.S_mo_438206

/-!
Source: https://mathoverflow.net/questions/438206
Credit: @Cameron-Lyons (Codex)

We check the Hodge signs with a square completion and a maximal
isotropic subspace. For the obstruction, a rational form would give
semilinear transports for every field automorphism of ℂ. The square-zero
lines single out x,y up to exchange, and their products determine the
remaining axes. The invariant (1+2t)²/t recovers t up to 1/(4t).
No conjugate of √2 other than itself can have the same invariant.

The fixed-field argument reuses the author's descent proof for
MO 406665 (https://lefttosolve.com/r/98651).
-/

namespace OMA.S_mo_438206
noncomputable section
open Module
open scoped Classical

variable {K : Type} [CommRing K]

private theorem laws (t : K) : GradedLaws t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a b
    ext <;> simp [cup] <;> ring
  · intro a b c
    ext <;> simp [cup] <;> ring
  · intro r a b
    ext <;> simp [cup] <;> ring
  · intro a b
    unfold pair dot3
    ring
  · intro a b c
    ext <;> simp [times,cup,pair,dot3,X,Y,U,V] <;> ring
  · intro a b z
    simp [times,cup,pair,dot3,dot4,X,Y,U,V]
    ring

private theorem pd (K : Type) [CommRing K] : Duality K := by
  constructor
  · intro a h
    have h1 := h X
    have h2 := h Y
    have h3 := h U
    have h4 := h V
    simp [dot4,X,Y,U,V] at h1 h2 h3 h4
    ext <;> simp [h1,h2,h3,h4]
  · intro a h
    have h1 := h ((0,0,0),(1,0,0))
    have h2 := h ((0,0,0),(0,1,0))
    have h3 := h ((0,0,0),(0,0,1))
    have h4 := h ((1,0,0),(0,0,0))
    have h5 := h ((0,1,0),(0,0,0))
    have h6 := h ((0,0,1),(0,0,0))
    simp [pair,dot3] at h1 h2 h3 h4 h5 h6
    ext <;> simp [h1,h2,h3,h4,h5,h6]

private theorem qLL (t : ℝ) : q t L L = 496+40*t := by
  simp [q,pair,dot3,cup,L]
  ring

private theorem qX (t : ℝ) (a : D ℝ) :
    q t a X = 4*a.2.1+6*a.2.2.1+(12+2*t)*a.2.2.2 := by
  simp [q,pair,dot3,cup,L,X]
  ring

private theorem qLX (t : ℝ) : q t L X = 36+2*t := by rw [qX]; unfold L; ring

private theorem qshift (t : ℝ) (a b y : D ℝ) (r : ℝ) :
    q t (a - r • b) y = q t a y - r * q t b y := by
  simp [q,pair,dot3,cup,L]
  ring

private theorem qsymm (t : ℝ) (a b : D ℝ) : q t a b = q t b a :=
  (laws t).2.2.2.1 _ _

private theorem volume {t : ℝ} (ht : 1 < t) : 0 < q t L L := by rw [qLL]; linarith

/-- On the orthogonal hyperplane of the isotropic class x the form
is negative semidefinite, with radical exactly the line of x. -/
private theorem hyperplane {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (a : D ℝ) (hx : q t a X = 0) (ha : 0 ≤ q t a a) :
    a = a.1 • X ∧ q t a a = 0 := by
  have h : 14 * q t a a + (14*a.2.2.1+(16+t)*a.2.2.2)^2 +
      (460+(2-t)*(118+t))*a.2.2.2^2 = 0 := by
    have e : 14 * q t a a + (14*a.2.2.1+(16+t)*a.2.2.2)^2 +
        (460+(2-t)*(118+t))*a.2.2.2^2 =
        14*(2*a.1+3*a.2.2.1+7*a.2.2.2)*q t a X := by
      rw [qX]
      simp [q,pair,dot3,cup,L]
      ring
    rw [e,hx,mul_zero]
  have hp : 0 < 460+(2-t)*(118+t) := by
    have := mul_pos (sub_pos.mpr h2) (show 0 < 118+t by linarith)
    linarith
  have hd : a.2.2.2 = 0 := by
    by_contra hn
    have := mul_pos hp (sq_pos_of_ne_zero hn)
    linarith [sq_nonneg (14*a.2.2.1+(16+t)*a.2.2.2)]
  rw [hd] at h
  have hc : a.2.2.1 = 0 := by nlinarith [sq_nonneg a.2.2.1]
  rw [qX,hd,hc] at hx
  have hb : a.2.1 = 0 := by linarith
  constructor
  · ext <;> simp [X,hb,hc,hd]
  · rw [hc] at h
    linarith

private theorem negative {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (a : D ℝ) (hl : q t a L = 0) (hn : a ≠ 0) : q t a a < 0 := by
  by_contra! h
  have hp : q t L X ≠ 0 := by rw [qLX];linarith
  let r := q t a X / q t L X
  have hx : q t (a - r • L) X = 0 := by
    unfold r; rw [qshift,div_mul_cancel₀ _ hp,sub_self]
  have e : q t (a - r • L) (a - r • L) = q t a a + r^2*q t L L := by
    rw [qshift,qsymm t a (a - r • L),qshift,qsymm t L (a - r • L),qshift,
      hl,qsymm t L a,hl]
    ring
  obtain ⟨ha,he⟩ := hyperplane ht h2 _ hx (by
    rw [e]
    exact add_nonneg h (mul_nonneg (sq_nonneg _) (volume ht).le))
  rw [e] at he
  have hr : r = 0 := by
    by_contra hr
    linarith [mul_pos (sq_pos_of_ne_zero hr) (volume ht)]
  rw [hr,zero_smul,sub_zero] at ha
  have hh : a.1 * q t L X = 0 := by
    have he' : q t (a.1 • X) L = a.1 * q t L X := by
      rw [← qsymm t X L]
      simp [q,pair,dot3,cup,L,X]
      ring
    rw [← he',← ha,hl]
  exact hn (ha.trans (by rw [(mul_eq_zero.mp hh).resolve_right hp,zero_smul]))

/-- The lower three coordinates of L times this vector vanish. -/
private def k0 : D ℝ := (-3,-3,-2,1)

private theorem qk (t : ℝ) : q t k0 L = -216+20*t := by
  simp [k0,q,pair,cup,dot3,L]
  ring

private theorem sameTail {t : ℝ} (h2 : t < 2) (z : E ℝ) :
    ∃ a : D ℝ, (cup t L a).2 = z.2 ∧ q t a L = 0 := by
  let b : D ℝ := (z.2.2.2,z.2.2.1,z.2.1,0)
  let r := q t b L / q t k0 L
  refine ⟨b - r • k0,?_,?_⟩
  · ext <;> simp [cup,L,b,k0] <;> ring
  · have hk : q t k0 L ≠ 0 := by rw [qk]; linarith
    unfold r
    rw [qshift,div_mul_cancel₀ _ hk,sub_self]

private theorem middle {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (z : E ℝ) (h : ∀ a, pair z (cup t L a) = 0) (hz : z ≠ 0) :
    0 < pair z z := by
  obtain ⟨a,ha,he⟩ := sameTail h2 z
  have eq : pair z z + q t a a = 0 := by
    have h1 : pair z z + q t a a = 2*pair z (cup t L a) := by
      unfold q pair
      rw [ha]
      unfold dot3
      ring
    rw [h1,h,mul_zero]
  have hn : a ≠ 0 := by
    intro e
    subst a
    have h₁ := h U
    have h₂ := h Y
    have h₃ := h X
    simp [cup,L] at ha
    simp [pair,← ha,dot3,cup,L,X,Y,U] at h₁ h₂ h₃
    apply hz
    ext <;> simp [← ha,h₁,h₂,h₃]
  linarith [negative ht h2 a he hn]

private theorem polarization {t : ℝ} (ht : 1 < t) (h2 : t < 2) :
    Lefschetz t ∧ Relations t := by
  refine ⟨⟨(volume ht).ne',fun a h => ?_⟩, volume ht, negative ht h2, middle ht h2⟩
  by_contra hn
  exact (negative ht h2 a (h L) hn).ne (h a)

/-- The comparison forced by a rational multiplication table. No
restrictions are imposed on how either basis is changed. -/
private structure Transport (t : ℂ) (σ : ℂ ≃+* ℂ) where
  f : D ℂ → D ℂ
  g : E ℂ → E ℂ
  onto : Function.Surjective f
  inj : Function.Injective g
  add₁ : ∀ a b, f (a+b) = f a + f b
  smul₁ : ∀ r a, f (r • a) = σ r • f a
  add₂ : ∀ a b, g (a+b) = g a + g b
  smul₂ : ∀ r a, g (r • a) = σ r • g a
  prod : ∀ a b, cup t (f a) (f b) = g (cup t a b)

private theorem transport {t : ℂ} (ht : RationalTable t) (σ : ℂ ≃+* ℂ) :
    Nonempty (Transport t σ) := by
  obtain ⟨e,h,c,hc⟩ := ht
  let f := fun x => e.symm (fun i => σ (e x i))
  let g := fun x => h.symm (fun i => σ (h x i))
  have ef (x) (i) : e (f x) i = σ (e x i) := by simp [f]
  have hg (x) (i) : h (g x) i = σ (h x i) := by simp [g]
  refine ⟨⟨f,g,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a
    refine ⟨e.symm (fun i => σ.symm (e a i)),e.injective ?_⟩
    funext i
    rw [ef,e.apply_symm_apply,σ.apply_symm_apply]
  · intro a b he
    apply h.injective
    funext i
    apply σ.injective
    rw [← hg,← hg,he]
  · intro a b
    apply e.injective
    funext i
    simp [ef]
  · intro r a
    apply e.injective
    funext i
    simp [ef]
  · intro a b
    apply h.injective
    funext i
    simp [hg]
  · intro r a
    apply h.injective
    funext i
    simp [hg]
  · intro a b
    apply h.injective
    funext k
    rw [hg,hc,hc]
    simp only [map_sum,map_mul,map_ratCast,ef]

private theorem decomp (a : D ℂ) :
    a = a.1 • X + a.2.1 • Y + a.2.2.1 • U + a.2.2.2 • V := by
  ext <;> simp [X,Y,U,V]

private theorem gzero {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) : F.g 0 = 0 := by
  simpa using F.smul₂ 0 0

private theorem pureV {t : ℂ} {a : D ℂ} (h : (cup t a a).2 = 0) (hn : a.2.2.2 ≠ 0) :
    a = (0,0,0,a.2.2.2) := by
  have h1 := congrArg (fun b => b.2.2) h
  have h2 := congrArg (fun b => b.2.1) h
  have h3 := congrArg (fun b => b.1) h
  simp [cup] at h1 h2 h3
  have h1' : a.1 = 0 := (mul_eq_zero.mp (show a.1 * a.2.2.2 = 0 by linear_combination h1/2)).resolve_right hn
  have h2' : a.2.1 = 0 := (mul_eq_zero.mp (show a.2.1 * a.2.2.2 = 0 by linear_combination h2/2)).resolve_right hn
  have h3' : a.2.2.1 = 0 := (mul_eq_zero.mp (show a.2.2.1 * a.2.2.2 = 0 by linear_combination h3/2)).resolve_right hn
  ext <;> simp [h1',h2',h3']

private theorem pureLastZero {t : ℂ} {a : D ℂ}
    (h : (cup t a a).2 = 0) (he : (cup t a a).1.2.1 = 0) : a.2.2.2 = 0 := by
  by_contra hn
  have hp := pureV h hn
  rw [hp] at he
  simp [cup,hn] at he

private theorem squareZero {t : ℂ} {a : D ℂ} (h : cup t a a = 0) :
    a.2.2.2 = 0 ∧ a.2.2.1 = 0 ∧ a.1 * a.2.1 = 0 := by
  have hv := pureLastZero (a:=a) (t:=t) (by rw [h];rfl) (by rw [h];rfl)
  have hu : a.2.2.1 = 0 := by
    by_contra hn
    have h1 := congrArg (fun b => b.1.2.1) h
    have h2 := congrArg (fun b => b.1.1) h
    simp [cup,hv] at h1 h2
    have hx : a.1 = 0 := (mul_eq_zero.mp (show a.1 * a.2.2.1 = 0 by
      linear_combination h1/2)).resolve_right hn
    simp [hx,hn] at h2
  refine ⟨hv,hu,?_⟩
  have h1 := congrArg (fun b => b.1.1) h
  simp [cup,hv,hu] at h1
  linear_combination h1/2

/-- Surjectivity keeps the last generator outside the first three axes
when these have already been preserved as a subspace. -/
private theorem outOfPlane {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ)
    (hX : (F.f X).2.2.2 = 0) (hY : (F.f Y).2.2.2 = 0)
    (hU : (F.f U).2.2.2 = 0) : (F.f V).2.2.2 ≠ 0 := by
  intro hV
  obtain ⟨a,ha⟩ := F.onto V
  have h (b : D ℂ) : (F.f b).2.2.2 = 0 := by
    rw [decomp b,F.add₁,F.add₁,F.add₁,F.smul₁,F.smul₁,F.smul₁,F.smul₁]
    simp [hX,hY,hU,hV]
  specialize h a
  rw [ha] at h
  exact one_ne_zero h

private theorem full {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ)
    (hX : (F.f X).2.2.1 = 0) (hY : (F.f Y).2.2.1 = 0)
    (vX : (F.f X).2.2.2 = 0) (vY : (F.f Y).2.2.2 = 0)
    (vU : (F.f U).2.2.2 = 0) : (F.f U).2.2.1 ≠ 0 := by
  intro hU
  have hV := outOfPlane F vX vY vU
  obtain ⟨a,ha⟩ := F.onto U
  rw [decomp a,F.add₁,F.add₁,F.add₁,F.smul₁,F.smul₁,F.smul₁,F.smul₁] at ha
  have h1 := congrArg (fun b => b.2.2.2) ha
  simp [vX,vY,vU] at h1
  have hs : σ a.2.2.2 = 0 := (mul_eq_zero.mp (show σ a.2.2.2 * (F.f V).2.2.2 = 0 from h1)).resolve_right hV
  have h2 := congrArg (fun b => b.2.2.1) ha
  simp [hX,hY,hU,hs] at h2
  exact zero_ne_one h2

private theorem relU {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    cup t (F.f U) (F.f U) = cup t (F.f X) (F.f Y) := by
  rw [F.prod,F.prod]
  congr 1
  ext <;> simp [cup,U,X,Y]

private theorem relV {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    cup t (F.f V) (F.f V) = (1+2*σ t) • cup t (F.f X) (F.f Y) +
      (2:ℂ) • cup t (F.f X) (F.f U) + (2*σ t) • cup t (F.f Y) (F.f U) := by
  have h : cup t V V = (1+2*t) • cup t X Y +
      (2:ℂ) • cup t X U + (2*t) • cup t Y U := by
    ext <;> simp [cup,V,X,Y,U]
  rw [F.prod,F.prod,F.prod,F.prod,h,F.add₂,F.add₂,F.smul₂,F.smul₂,F.smul₂]
  have h2 : σ 2 = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  rw [map_add,map_one,map_mul,h2]

private theorem axes {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    ∃ a b p q c d : ℂ, a*b = 0 ∧ p*q = 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      F.f X = (a,b,0,0) ∧ F.f Y = (p,q,0,0) ∧ F.f U = (0,0,c,0) ∧ F.f V = (0,0,0,d) := by
  have hxx : cup t (F.f X) (F.f X) = 0 := by rw [F.prod,show cup t X X = 0 by ext <;> simp [cup,X],gzero]
  have hyy : cup t (F.f Y) (F.f Y) = 0 := by rw [F.prod,show cup t Y Y = 0 by ext <;> simp [cup,Y],gzero]
  obtain ⟨vx,ux,hx⟩ := squareZero hxx
  obtain ⟨vy,uy,hy⟩ := squareZero hyy
  have vu : (F.f U).2.2.2 = 0 := by
    apply pureLastZero (t:=t)
    · rw [relU F]
      ext <;> simp [cup,vx,vy]
    · rw [relU F]
      simp [cup,vx,vy,ux,uy]
  have hv := outOfPlane F vx vy vu
  have hu := full F ux uy vx vy vu
  have e₁ := congrArg (fun b => b.1.2.1) (relU F)
  have e₂ := congrArg (fun b => b.1.2.2) (relU F)
  simp [cup,vx,vy,ux,uy,vu] at e₁ e₂
  have u₁ : (F.f U).1 = 0 :=
    (mul_eq_zero.mp (show (F.f U).1 * (F.f U).2.2.1 = 0 by linear_combination e₁/2)).resolve_right hu
  have u₂ : (F.f U).2.1 = 0 :=
    (mul_eq_zero.mp (show (F.f U).2.1 * (F.f U).2.2.1 = 0 by linear_combination e₂/2)).resolve_right hu
  refine ⟨_,_,_,_,_,_,hx,hy,hu,hv,?_,?_,?_,pureV (t:=t) ?_ hv⟩
  · ext <;> simp [ux,vx]
  · ext <;> simp [uy,vy]
  · ext <;> simp [u₁,u₂,vu]
  · rw [relV F]
    ext <;> simp [cup,vx,vy,vu]

/-- An invariant of the cup table. Scaling each axis cancels in
(1+2t)²/t, and swapping the two square-zero axes does not affect it. -/
private theorem invariant {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    σ t = t ∨ 4 * t * σ t = 1 := by
  obtain ⟨a,b,p,q,c,d,h1,h2,hc,hd,HX,HY,HU,HV⟩ := axes F
  have h := relU F
  have k := relV F
  rw [HX,HY,HU] at h
  rw [HX,HY,HU,HV] at k
  have he : c^2 = a*q+b*p := by
    have e := congrArg (fun x => x.1.1) h
    simpa [cup,pow_two] using e
  have e0 := congrArg (fun x => x.1.1) k
  have e1 := congrArg (fun x => x.1.2.1) k
  have e2 := congrArg (fun x => x.1.2.2) k
  simp [cup] at e0 e1 e2
  have ha : (1+2*t)*d^2 = (1+2*σ t)*c^2 := by
    rw [he]
    linear_combination e0
  have hb : d^2 = (a+σ t*p)*c := by linear_combination e1/2
  have hf : t*d^2 = (b+σ t*q)*c := by linear_combination e2/2
  have hg : (a+σ t*p)*(b+σ t*q) = σ t*c^2 := by
    rw [he]
    linear_combination h1 + (σ t)^2*h2
  have hr : t*d^4 = σ t*c^4 := by
    calc
      _ = (t*d^2)*d^2 := by ring
      _ = ((b+σ t*q)*c)*((a+σ t*p)*c) := congrArg₂ (· * ·) hf hb
      _ = _ := by linear_combination c^2*hg
  have eq : ((σ t - t) * (1 - 4*t*σ t)) * c^4 = 0 := by
    linear_combination t*((1+2*t)*d^2+(1+2*σ t)*c^2)*ha - (1+2*t)^2*hr
  have eq' := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ hc)
  rcases mul_eq_zero.mp eq' with hs|hs
  · exact Or.inl (sub_eq_zero.mp hs)
  · exact Or.inr (sub_eq_zero.mp hs).symm

section

open MvPolynomial

/-- Extend a change of coordinates on the pure transcendental algebra to ℂ. -/
lemma extendPolynomial {K : Type} [Field K] [Algebra K ℂ] {ι : Type} {v : ι → ℂ}
    (h : IsTranscendenceBasis K v) (σ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι K, τ (aeval v p) = aeval v (σ p) := by
  let S := Algebra.adjoin K (Set.range v)
  let _ : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e := h.1.aevalEquiv.toRingEquiv
  let f := (e.symm.trans σ).trans e
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f,fun p => ?_⟩
  have hm (q : MvPolynomial ι K) : algebraMap S ℂ (e q) = aeval v q :=
    h.1.algebraMap_aevalEquiv q
  rw [← hm,IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [f,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact hm _

lemma extendSubfield (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨τ,hτ⟩ := extendPolynomial hs (MvPolynomial.mapEquiv s σ)
  refine ⟨τ,fun x => ?_⟩
  simpa only [mapEquiv_apply,map_C,aeval_C,RingEquiv.coe_toRingHom] using hτ (C x)

lemma algebraic_fixed (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : IsAlgebraic ℚ z := by
  by_contra ht
  have ha : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set ℂ))).mpr ht
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset ha
  let f : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ := bind₁ fun i => -MvPolynomial.X i
  have hff : f.comp f = AlgHom.id ℚ _ := by
    ext i
    simp [f]
  let e := AlgEquiv.ofAlgHom f f hff hff
  obtain ⟨τ,hτ⟩ := extendPolynomial hb e.toRingEquiv
  let i : s := ⟨z,hs rfl⟩
  have hx := hτ (MvPolynomial.X i)
  have he : e.toRingEquiv (MvPolynomial.X i) = -MvPolynomial.X i := by
    change f _ = _
    simp [f]
  rw [he,map_neg,aeval_X] at hx
  change τ z = -z at hx
  rw [h] at hx
  have hz : z = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [mul_zero,two_mul]
    exact eq_neg_iff_add_eq_zero.mp hx
  exact ht (hz ▸ isAlgebraic_zero)

lemma subfield_fixed {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ)
    (hz : IsAlgebraic F z) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : F, algebraMap F ℂ r = z := by
  let K := algebraicClosure F ℂ
  let x : K := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  have hx : ∀ σ : K ≃ₐ[F] K, σ x = x := by
    intro σ
    obtain ⟨τ,hτ⟩ := extendSubfield K σ.toRingEquiv
    apply (algebraMap K ℂ).injective
    exact (hτ x).symm.trans (h τ)
  let _ : IsGalois F K := isGalois_iff.mpr ⟨inferInstance,IsAlgClosure.normal _ _⟩
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
  refine ⟨r,?_⟩
  have he := congrArg (algebraMap K ℂ) hr
  rw [← IsScalarTower.algebraMap_apply F K ℂ] at he
  exact he

lemma fixed_rational (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : ℚ, (r : ℂ) = z :=
  subfield_fixed z (algebraic_fixed z h) h
end

private theorem noQ : ¬RationalTable ((Real.sqrt 2 : ℝ) : ℂ) := by
  intro ht
  let t : ℂ := Real.sqrt 2
  have h2 : t^2 = 2 := by
    unfold t
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have fixed (σ : ℂ ≃+* ℂ) : σ t = t := by
    obtain ⟨F⟩ := transport (t:=t) ht σ
    rcases invariant F with h|h
    · exact h
    have he : σ 2 = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
    have hσ : σ t ^ 2 = 2 := by rw [← map_pow,h2,he]
    have e : (4:ℂ)^2 * t^2 * (σ t)^2 = 1 := by
      rw [← mul_pow,← mul_pow,h,one_pow]
    rw [h2,hσ] at e
    norm_num at e
  obtain ⟨r,hr⟩ := fixed_rational t fixed
  have hr' : (r:ℝ) = Real.sqrt 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact hr
  exact irrational_sqrt_two.ne_rat r hr'.symm

private theorem widthsPos {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : 0 ≤ p.2.2.1) (hs : 0 ≤ p.2.2.2) :
    0 < (widths t p).1 ∧ 0 < (widths t p).2.1 ∧ 0 < (widths t p).2.2.1 ∧
    0 < (widths t p).2.2.2 := by
  have h := mul_nonneg (sub_nonneg.mpr ht.le) hs
  unfold widths
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp <;> linarith

private theorem chartEq (t : ℝ) (z : D ℝ) : chart t z = z * widths t (chart t z) := by
  ext <;> simp [widths,chart]

private theorem productInjective {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : p ∈ body t) {a b : D ℝ}
    (he : a * widths t p = b * widths t p) : a = b := by
  obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=p) ht h2 hp.1.2.2.1 hp.1.2.2.2
  exact Prod.ext (mul_right_cancel₀ h1.ne' (congrArg Prod.fst he))
    (Prod.ext (mul_right_cancel₀ h2'.ne' (congrArg (fun c => c.2.1) he))
    (Prod.ext (mul_right_cancel₀ h3.ne' (congrArg (fun c => c.2.2.1) he))
      (mul_right_cancel₀ h4.ne' (congrArg (fun c => c.2.2.2) he))))

private theorem covers {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : p ∈ body t) : ∃! z ∈ Set.Icc (0:D ℝ) 1, chart t z = p := by
  let z := p / widths t p
  obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=p) ht h2 hp.1.2.2.1 hp.1.2.2.2
  have he : z * widths t p = p :=
    Prod.ext (div_mul_cancel₀ _ h1.ne') (Prod.ext (div_mul_cancel₀ _ h2'.ne')
      (Prod.ext (div_mul_cancel₀ _ h3.ne') (div_mul_cancel₀ _ h4.ne')))
  refine ⟨z,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact ⟨div_nonneg hp.1.1 h1.le, div_nonneg hp.1.2.1 h2'.le,
        div_nonneg hp.1.2.2.1 h3.le,div_nonneg hp.1.2.2.2 h4.le⟩
  · exact ⟨(div_le_one h1).mpr hp.2.1,(div_le_one h2').mpr hp.2.2.1,
        (div_le_one h3).mpr hp.2.2.2.1,(div_le_one h4).mpr hp.2.2.2.2⟩
  · have hs : z.2.2.2 = p.2.2.2 := by simp [z,widths]
    have hr : z.2.2.1*(1+2*p.2.2.2) = p.2.2.1 := congrArg (fun c => c.2.2.1) he
    unfold chart
    rw [hs]
    dsimp only
    rw [hr]
    have e1 := congrArg Prod.fst he
    have e2 := congrArg (fun c => c.2.1) he
    exact Prod.ext e1 (Prod.ext e2 rfl)
  · rintro y ⟨_,hy⟩
    apply productInjective ht h2 hp
    rw [he,← hy,← chartEq]

private theorem facets {t : ℝ} (ht : 1 < t) (h2 : t < 2) : Facets t := by
  refine ⟨?_,?_,fun _ hp => covers ht h2 hp,?_,?_,?_,?_,?_⟩
  · intro p hp b he
    exact productInjective ht h2 hp (by rw [zero_mul,he])
  · intro z hz
    have hr : 0 ≤ (chart t z).2.2.1 :=
      mul_nonneg hz.1.2.2.1 (add_nonneg zero_le_one
        (mul_nonneg (by norm_num) hz.1.2.2.2))
    obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=chart t z) ht h2 hr hz.1.2.2.2
    refine ⟨?_,chartEq t z⟩
    change 0 ≤ chart t z ∧ chart t z ≤ widths t (chart t z)
    constructor
    · rw [chartEq]
      exact ⟨mul_nonneg hz.1.1 h1.le,mul_nonneg hz.1.2.1 h2'.le,
        mul_nonneg hz.1.2.2.1 h3.le,mul_nonneg hz.1.2.2.2 h4.le⟩
    · have h := chartEq t z
      apply le_trans h.le
      exact ⟨mul_le_of_le_one_left h1.le hz.2.1,mul_le_of_le_one_left h2'.le hz.2.2.1,
        mul_le_of_le_one_left h3.le hz.2.2.2.1,mul_le_of_le_one_left h4.le hz.2.2.2.2⟩
  · ext <;> simp [cup,X]
  · ext <;> simp [cup,Y]
  · ext <;> simp [cup,Rtop,X,Y,U] <;> ring
  · ext <;> simp [cup,Rtop,Stop,X,Y,U,V] <;> ring
  · ext <;> simp [Rtop,Stop,X,Y,U,V,L] <;> ring

theorem cubeObstruction :
    ∃ t : ℝ, t = Real.sqrt 2 ∧ 1 < t ∧ t < 2 ∧
      Facets t ∧ GradedLaws t ∧ Duality ℝ ∧ GradedLaws (t : ℂ) ∧ Duality ℂ ∧
      Lefschetz t ∧ Relations t ∧ ¬ RationalTable (t : ℂ) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h2 : Real.sqrt 2 < 2 := by nlinarith
  exact ⟨_,rfl,h1,h2,facets h1 h2,laws _,pd ℝ,laws _,pd ℂ,(polarization h1 h2).1,
    (polarization h1 h2).2,noQ⟩

end
end OMA.S_mo_438206

open OMA.S_mo_438206

theorem OMA.solution : type_of% @OMA.S_mo_438206.main := by
  exact cubeObstruction
