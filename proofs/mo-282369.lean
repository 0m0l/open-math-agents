import OMAStatements.S_mo_282369

-- Problem: Selmer Group of number fields and Ideal lattices
-- Upstream: formal-conjectures statements/mo-282369.lean:0 (declaration OMA.S_mo_282369.main)
-- Credit: @bdilouya

/- The MathOverflow question gives a collision in a cyclic cubic F.
   We use the same positive conjugate units in a degree-three extension
   K/F. The relative integral trace form has diagonal (3,6p,6p) for
   p = 59333. Its entries are rational, but the multiplication table
   is not fixed by the cyclic action. Acting on coefficients preserves
   the twisted pairings. Any field automorphism would have to send the
   first traceless generator to one of four signed choices. The cubic
   relations and the distinct traces of their coefficients then force
   the identity.

   Ground and Tower record data constructed below. The only use of the
   imported conjecture is to specify the type that is being refuted.
-/

section
open NumberField
namespace Sel
noncomputable section
variable {F : Type} [Field F] [NumberField F]

structure Data3 (F : Type) [Field F] [NumberField F] where
  a : 𝓞 F
  b : 𝓞 F
  pair : a^2 + b^2 = 59333
  rad2 : ∀ x : 𝓞 F, 2 ∣ x^2 → 2 ∣ x
  rad3 : ∀ x : 𝓞 F, 3 ∣ x^2 → 3 ∣ x
  radP : ∀ x : 𝓞 F, 59333 ∣ x^2 → 59333 ∣ x
  a3 : ∀ x : 𝓞 F, 3 ∣ a*x → 3 ∣ x
  ap : ∀ x : 𝓞 F, 59333 ∣ a*x → 59333 ∣ x
  bp : ∀ x : 𝓞 F, 59333 ∣ b*x → 59333 ∣ x
  shift : ∃ t A : 𝓞 F, 2*59333*b+3*59333*t-t^3 = 3*A ∧ ∀ x : 𝓞 F, 3 ∣ A*x → 3 ∣ x

structure Tower (D : Data3 F) (K : Type) [Field K] [NumberField K] [Algebra F K] where
  u : K
  v : K
  u_int : IsIntegral ℤ u
  v_int : IsIntegral ℤ v
  uu : u^2 = 2*59333 + algebraMap F K D.b * u - algebraMap F K D.a * v
  vv : v^2 = 2*59333 - algebraMap F K D.b * u + algebraMap F K D.a * v
  uv : u*v = -algebraMap F K D.a * u - algebraMap F K D.b * v
  lin : (F × F × F) ≃ₗ[F] K
  app : ∀ c d e : F, lin (c,d,e) = algebraMap F K c + algebraMap F K d * u + algebraMap F K e * v
  tr : ∀ c d e : F, Algebra.trace F K (lin (c,d,e)) = 3*c

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section

structure Ground (F : Type) [Field F] [NumberField F] where
  x : 𝓞 F
  y : 𝓞 F
  σ : F ≃ₐ[ℚ] F
  xx : x^2 = 153 + x + 9*y
  xy : x*y = -81 + 9*x
  yy : y^2 = 162 - 9*x - 8*y
  σx : σ (x : F) = (y : F)
  σy : σ (y : F) = 1 - (x : F) - (y : F)
  σ3 : ∀ t : F, σ (σ (σ t)) = t
  tr : ∀ t : F, algebraMap ℚ F (Algebra.trace ℚ F t) = t + σ t + σ (σ t)
  nm : ∀ t : F, algebraMap ℚ F (Algebra.norm ℚ t) = t * σ t * σ (σ t)
  deg : Module.finrank ℚ F = 3
  ext : ∀ {L : Type} [Field L] [CharZero L] (f g : F →+* L),
    f (x : F) = g (x : F) → f = g
  rad2 : ∀ t : 𝓞 F, 2 ∣ t^2 → 2 ∣ t
  rad3 : ∀ t : 𝓞 F, 3 ∣ t^2 → 3 ∣ t
  radP : ∀ t : 𝓞 F, 59333 ∣ t^2 → 59333 ∣ t

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
namespace Base
variable {F : Type} [Field F] [NumberField F]

/-- Divisibility of rational integers in the ring of integers reflects to ℤ. -/
theorem pull_dvd {m n : ℤ} (hm : m ≠ 0)
    (h : (m : 𝓞 F) ∣ (n : 𝓞 F)) : m ∣ n := by
  obtain ⟨k,hk⟩ := h
  have h₁ : (n : F) = (m : F) * (k : F) := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 F) F) hk
  have h₂ : algebraMap ℚ F ((n : ℚ) / m) = k := by
    rw [map_div₀, map_intCast, map_intCast, h₁, mul_div_cancel_left₀ _ (by exact_mod_cast hm)]
  have ht : IsIntegral ℤ ((n : ℚ) / m) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp (h₂.symm ▸ k.2)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change (z : ℚ) = (n : ℚ) / m at hz
  refine ⟨z, ?_⟩
  have := (eq_div_iff (show (m : ℚ) ≠ 0 by exact_mod_cast hm)).mp hz
  rw [mul_comm] at this
  exact_mod_cast this.symm

private theorem pow4 {R : Type} [CommRing R] {m x y z : R}
    (hx : m ∣ x^2) (hy : m ∣ y^2) (hz : m ∣ z^2) : m ∣ (x+y+z)^4 := by
  have hu : m ∣ (x+y)^3 := by
    rw [show (x+y)^3 = x^2 * (x+3*y) + y^2 * (y+3*x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  let u := x+y
  rw [show (x+y+z)^4 = (x+y)^3*(u+4*z) + z^2*(6*u^2+4*u*z+z^2) by dsimp [u]; ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hz _)

theorem radtrace (σ : F ≃ₐ[ℚ] F)
    (htr : ∀ t : F, algebraMap ℚ F (Algebra.trace ℚ F t) = t + σ t + σ (σ t))
    (p : ℤ) (hp : Prime p) (t : 𝓞 F) (ht : (p : 𝓞 F) ∣ t^2) :
    let s := RingOfIntegers.mapRingHom σ.toRingHom
    (p : 𝓞 F) ∣ t + s t + s (s t) := by
  intro s
  have aux (a : 𝓞 F) (ha : (p : 𝓞 F) ∣ a^2) : (p : 𝓞 F) ∣ (s a)^2 := by
    simpa only [map_intCast, map_pow] using map_dvd s ha
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral ℤ (Algebra.trace ℚ F (t : F)) from Algebra.isIntegral_trace t.2)
  have heq : (n : 𝓞 F) = t + s t + s (s t) := by
    apply RingOfIntegers.ext
    have h := htr (t : F)
    change (n : ℚ) = _ at hn
    rw [← hn, map_intCast] at h
    simp only [map_intCast, map_add]
    exact h
  rw [← heq]
  have h₄ : (p : 𝓞 F) ∣ ((n ^ 4 : ℤ) : 𝓞 F) := by
    rw [Int.cast_pow, heq]
    exact pow4 ht (aux _ ht) (aux _ (aux _ ht))
  have hd := hp.dvd_of_dvd_pow (pull_dvd hp.ne_zero h₄)
  simpa using map_dvd (algebraMap ℤ (𝓞 F)) hd
theorem gram {R : Type} [CommRing R] (x y : R) (xx : x^2 = 153+x+9*y)
    (xy : x*y = -81+9*x) (yy : y^2 = 162-9*x-8*y) (u v w : R) :
    let z := 1-x-y
    703*u = (u*x+v*y+w*z)*x + (u*y+v*z+w*x)*y + (u*z+v*x+w*y)*z + 234*(u+v+w) := by
  dsimp only
  linear_combination (v+w-2*u)*xx + (v+w-2*u)*xy + (v+w-2*u)*yy

theorem rad (x y : 𝓞 F) (σ : F ≃ₐ[ℚ] F)
    (xx : x^2 = 153+x+9*y) (xy : x*y = -81+9*x) (yy : y^2 = 162-9*x-8*y)
    (σx : σ (x : F) = (y : F)) (σy : σ (y : F) = 1 - (x : F) - (y : F))
    (htr : ∀ t : F, algebraMap ℚ F (Algebra.trace ℚ F t) = t + σ t + σ (σ t))
    (p : ℤ) (hp : Prime p) (hcop : IsCoprime p (703 : ℤ))
    (t : 𝓞 F) (ht : (p : 𝓞 F) ∣ t^2) : (p : 𝓞 F) ∣ t := by
  let s := RingOfIntegers.mapRingHom σ.toRingHom
  let z := 1-x-y
  have sx : s x = y := RingOfIntegers.ext σx
  have sy : s y = z := by
    apply RingOfIntegers.ext
    simp only [z, RingOfIntegers.coe_eq_algebraMap, map_sub, map_one]
    exact σy
  have sz : s z = x := by
    dsimp [z] at *
    rw [map_sub, map_sub, map_one, sx, sy]
    ring
  have h (a : 𝓞 F) : (p : 𝓞 F) ∣ t*a + s t*s a + s (s t)*s (s a) := by
    simpa only [map_mul] using radtrace σ htr p hp (t*a)
      (by rw [mul_pow]; exact dvd_mul_of_dvd_left ht _)
  have h₁ := h x
  have h₂ := h y
  have h₃ := h z
  rw [sx, sy] at h₁
  rw [sy, sz] at h₂
  rw [sz, sx] at h₃
  have hc : IsCoprime (p : 𝓞 F) 703 := by
    simpa using hcop.map (algebraMap ℤ (𝓞 F))
  apply hc.dvd_of_dvd_mul_left
  rw [gram x y xx xy yy t (s t) (s (s t))]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _))
    (dvd_mul_of_dvd_left h₃ _)) (dvd_mul_of_dvd_right (radtrace σ htr p hp t ht) _)
end Base
end
end Sel
end

section
open Polynomial NumberField
namespace Sel
noncomputable section
namespace Base

def cub (R : Type) [CommRing R] : R[X] := X^3 - X^2 - 234 * X + 729
theorem cub_deg : (cub ℚ).natDegree = 3 := by unfold cub; compute_degree!
theorem cub_int {L : Type} [Field L] [CharZero L] (x : L)
    (h : x^3 - x^2 - 234*x + 729 = 0) : IsIntegral ℤ x := by
  refine ⟨cub ℤ, by unfold cub; monicity!, ?_⟩
  simpa [cub] using h

theorem cub_irr : Irreducible (cub ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [cub_deg]; decide)
  intro t ht
  have h : t^3 - t^2 - 234*t + 729 = 0 := by simpa [IsRoot, cub] using ht
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (cub_int _ h)
  change (z : ℚ) = _ at hz
  subst t
  have hi : z^3-z^2-234*z+729 = 0 := by exact_mod_cast h
  have hb : ∀ x : ZMod 2, x^3-x^2-234*x+729 ≠ 0 := by decide
  exact hb z (by simpa using congrArg (Int.castRingHom (ZMod 2)) hi)

variable {F : Type} [Field F] [NumberField F]

theorem cyclic (σ : F ≃ₐ[ℚ] F) (hr : σ ≠ 1) (h3 : ∀ t : F, σ (σ (σ t)) = t)
    (hdeg : Module.finrank ℚ F = 3) :
    (∀ t : F, algebraMap ℚ F (Algebra.trace ℚ F t) = t + σ t + σ (σ t)) ∧
    (∀ t : F, algebraMap ℚ F (Algebra.norm ℚ t) = t * σ t * σ (σ t)) := by
  classical
  have hc : σ * (σ*σ) = 1 := AlgEquiv.ext h3
  have h₁ : (1 : F ≃ₐ[ℚ] F) ≠ σ := Ne.symm hr
  have h₂ : (1 : F ≃ₐ[ℚ] F) ≠ σ*σ := by
    intro h
    rw [← h, mul_one] at hc
    exact hr hc
  have h₃ : σ ≠ σ*σ := by
    intro h
    exact h₁ (mul_left_cancel (show σ * 1 = σ*σ by rw [mul_one, ← h]))
  let S : Finset (F ≃ₐ[ℚ] F) := {1,σ,σ*σ}
  have hsc : S.card = 3 := by simp [S, h₁, h₂, h₃]
  have he : Fintype.card (F ≃ₐ[ℚ] F) = Module.finrank ℚ F := by
    apply le_antisymm AlgEquiv.card_le
    rw [hdeg, ← hsc]
    exact Finset.card_le_univ _
  let := IsGalois.of_card_aut_eq_finrank ℚ F (Nat.card_eq_fintype_card.trans he)
  have hs : Finset.univ = S := (Finset.eq_univ_of_card S (hsc.trans (he.trans hdeg).symm)).symm
  constructor
  · intro t
    rw [trace_eq_sum_automorphisms, hs]
    simp [S, h₁, h₂, h₃, add_assoc]
  · intro t
    rw [Algebra.norm_eq_prod_automorphisms, hs]
    simp [S, h₁, h₂, h₃, mul_assoc]
theorem rel {L : Type} [Field L] [CharZero L] (x : L)
    (h : x^3 - x^2 - 234*x + 729 = 0) :
    ∃ y : L, x^2 = 153+x+9*y ∧ x*y = -81+9*x ∧ y^2 = 162-9*x-8*y ∧
      y^3 - y^2 - 234*y + 729 = 0 ∧ y ≠ x := by
  let y : L := (x^2-x-153)/9
  have xx : x^2 = 153+x+9*y := by dsimp [y]; ring
  have xy : x*y = -81 + 9*x := by linear_combination h/9 - x*xx/9
  have yy : y^2 = 162-9*x-8*y := by linear_combination ((9-y)/9)*xx + ((x-1)/9)*xy
  refine ⟨y,xx,xy,yy,?_,?_⟩
  · linear_combination (y-9)*yy - 9*xy
  · intro hy
    rw [hy] at xx xy
    have hx : x = -234 := by linear_combination xy - xx
    rw [hx] at xx
    norm_num at xx

theorem make_aut (x y : F)
    (xx : x^2 = 153+x+9*y) (yy : y^2 = 162-9*x-8*y)
    (hne : y ≠ x) (s : F →ₐ[ℚ] F) (hs : s x = y)
    (hex : ∀ (f g : F →ₐ[ℚ] F), f x = g x → f = g) :
    ∃ σ : F ≃ₐ[ℚ] F, σ x = y ∧ σ y = 1 - x - y ∧ (∀ t : F, σ (σ (σ t)) = t) ∧ σ ≠ 1 := by
  have sy : s y = 1 - x - y := by
    have h := congrArg s xx
    simp only [map_pow, map_add, map_ofNat, map_mul, hs] at h
    linear_combination (yy-h)/9
  have h3 : s.comp (s.comp s) = AlgHom.id ℚ F := by
    apply hex
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hs, sy, map_sub, map_sub, map_one, hs, sy,
      AlgHom.id_apply]
    ring
  refine ⟨AlgEquiv.ofAlgHom s (s.comp s) h3 h3, hs, sy, fun t => DFunLike.congr_fun h3 t, ?_⟩
  exact fun h => hne (hs.symm.trans (DFunLike.congr_fun h x))

end Base
end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
namespace Base

theorem mkGround {F : Type} [Field F] [NumberField F] (x y : F)
    (σ : F ≃ₐ[ℚ] F)
    (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ y)
    (xx : x^2 = 153+x+9*y) (xy : x*y = -81+9*x) (yy : y^2 = 162-9*x-8*y)
    (σx : σ x = y) (σy : σ y = 1 - x - y)
    (σ3 : ∀ t : F, σ (σ (σ t)) = t) (hr : σ ≠ 1)
    (deg : Module.finrank ℚ F = 3)
    (ext : ∀ {L : Type} [Field L] [CharZero L] (f g : F →+* L), f x = g x → f = g) :
    Nonempty (Ground F) := by
  let X : 𝓞 F := ⟨x,hi⟩
  let Y : 𝓞 F := ⟨y,hj⟩
  have XX : X^2 = 153+X+9*Y := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_add, map_ofNat, map_mul]
    exact xx
  have XY : X*Y = -81+9*X := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_neg, map_add, map_ofNat]
    exact xy
  have YY : Y^2 = 162-9*X-8*Y := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_sub, map_ofNat, map_mul]
    exact yy
  obtain ⟨tr, nm⟩ := cyclic σ hr σ3 deg
  have r := rad X Y σ XX XY YY σx σy tr
  refine ⟨⟨X,Y,σ,XX,XY,YY,σx,σy,σ3,tr,nm,deg,ext,?_,?_,?_⟩⟩
  · simpa using r 2 (by norm_num) ⟨-351,1,by norm_num⟩
  · simpa using r 3 (by norm_num) ⟨-234,1,by norm_num⟩
  · simpa using r 59333 (by norm_num) ⟨-5,422,by norm_num⟩

open Polynomial
theorem cub_eval {L : Type} [Field L] [Algebra ℚ L] (x : L) :
    aeval x (cub ℚ) = x^3 - x^2 - 234*x + 729 := by
  simp only [cub,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
end Base
open Base Polynomial

theorem ground_exists :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Nonempty (Ground F) := by
  let := (show Fact (Irreducible (cub ℚ)) from ⟨cub_irr⟩)
  let F := AdjoinRoot (cub ℚ)
  let pb : PowerBasis ℚ F := AdjoinRoot.powerBasis cub_irr.ne_zero
  let : FiniteDimensional ℚ F := pb.finite
  let : NumberField F := NumberField.mk
  have hd : Module.finrank ℚ F = 3 :=
    pb.finrank.trans ((AdjoinRoot.powerBasis_dim cub_irr.ne_zero).trans cub_deg)
  let x : F := AdjoinRoot.root (cub ℚ)
  have hx : x^3 - x^2 - 234*x + 729 = 0 := by
    rw [← cub_eval]
    exact (AdjoinRoot.aeval_eq (f := cub ℚ) (cub ℚ)).trans AdjoinRoot.mk_self
  obtain ⟨y, xx, xy, yy, hy, hne⟩ := rel x hx
  have he : (cub ℚ).eval₂ (Algebra.ofId ℚ F) y = 0 := by
    change aeval y (cub ℚ) = 0
    exact (cub_eval y).trans hy
  let s : F →ₐ[ℚ] F := AdjoinRoot.liftAlgHom (cub ℚ) (Algebra.ofId ℚ F) y he
  have hs : s x = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  obtain ⟨σ, σx, σy, σ3, hr⟩ := make_aut x y xx yy hne s hs
    (fun _ _ h => AdjoinRoot.algHom_ext h)
  exact ⟨F, inferInstance, inferInstance, mkGround x y σ (cub_int _ hx) (cub_int _ hy)
    xx xy yy σx σy σ3 hr hd (fun _ _ h => AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) h)⟩

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
variable {F : Type} [Field F] [NumberField F] (G : Ground F)

private lemma strip_mod {R : Type} [CommRing R] {m a : R} (b c : R)
    (h : a * b = 1 + m * c) (x : R) (hx : m ∣ a * x) : m ∣ x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨b*y - c*x, by linear_combination -x * h + b * hy⟩

def Ground.par : Data3 F := by
  let a := -34 + 18*G.x + 6*G.y
  let b := -109 + 2*G.x + 8*G.y
  have ha : a^2 = 39064 + 720*G.x + 2220*G.y := by
    dsimp [a]
    linear_combination 324*G.xx + 216*G.xy + 36*G.yy
  have hb : b^2 = 20269 - 720*G.x - 2220*G.y := by
    dsimp [b]
    linear_combination 4*G.xx + 32*G.xy + 64*G.yy
  refine ⟨a,b,by rw [ha,hb]; ring, G.rad2,G.rad3,G.radP,?_,?_,?_,?_⟩
  · apply strip_mod a (13021+240*G.x+740*G.y)
    linear_combination ha
  · apply strip_mod (49333+36172*G.x+50470*G.y) (941+130*G.x+34*G.y)
    dsimp [a]
    linear_combination 651096*G.xx + 1125492*G.xy + 302820*G.yy
  · apply strip_mod (23873+28264*G.x+50688*G.y) (762-62*G.x-136*G.y)
    dsimp [b]
    linear_combination 56528*G.xx + 327488*G.xy + 405504*G.yy
  · let A := -9285308 + 135904*G.x + 613356*G.y
    refine ⟨b, A, ?_, ?_⟩
    · rw [show b^3 = b*b^2 by ring,hb]
      dsimp [b,A]
      linear_combination 1440*G.xx + 10200*G.xy + 17760*G.yy
    · apply strip_mod A (45494740950885 - 1463588578480*G.x - 4744604778080*G.y)
      dsimp [A]
      linear_combination 18469897216*G.xx + 166715067648*G.xy + 376205582736*G.yy

theorem Ground.pa : (G.par.a : F) = -34 + 18*(G.x:F) + 6*(G.y:F) := by
  change ((-34 + 18*G.x + 6*G.y : 𝓞 F) : F) = _
  push_cast
  rfl

theorem Ground.pb : (G.par.b : F) = -109 + 2*(G.x:F) + 8*(G.y:F) := by
  change ((-109 + 2*G.x + 8*G.y : 𝓞 F) : F) = _
  push_cast
  rfl

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
variable {F : Type} [Field F] [NumberField F] (G : Ground F)

theorem Ground.xpoly :
    (G.x:F)^3 - (G.x:F)^2 - 234*(G.x:F) + 729 = 0 := by
  have h : G.x^3 - G.x^2 - 234*G.x + 729 = 0 := by
    linear_combination G.x*G.xx + 9*G.xy
  have he := congrArg (algebraMap (𝓞 F) F) h
  simp only [map_pow, map_mul, map_sub, map_add, map_zero, map_ofNat] at he
  exact he

theorem Ground.xy2 :
    (G.x:F)*(G.y:F) + ((G.x:F)+(G.y:F))*(1-(G.x:F)-(G.y:F)) = -234 := by
  have h : G.x*G.y + (G.x+G.y)*(1-G.x-G.y) = -234 := by
    linear_combination -G.xx - G.yy - G.xy
  have he := congrArg (algebraMap (𝓞 F) F) h
  simp only [map_mul, map_sub, map_neg, map_add, map_one, map_ofNat] at he
  exact he

theorem Ground.xy3 :
    (G.x:F)*(G.y:F)*(1-(G.x:F)-(G.y:F)) = -729 := by
  have h : G.x*G.y*(1-G.x-G.y) = -729 := by
    linear_combination (1-G.x-G.y-9)*G.xy - 9*G.xx
  have he := congrArg (algebraMap (𝓞 F) F) h
  simp only [map_mul, map_sub, map_neg, map_one, map_ofNat] at he
  exact he

theorem Ground.emb {L : Type} [Field L] [CharZero L] (f g : F →+* L) :
    (∀ t, g t = f t) ∨ (∀ t, g t = f (G.σ t)) ∨ (∀ t, g t = f (G.σ (G.σ t))) := by
  have h := congrArg g G.xpoly
  have h2 := congrArg f G.xy2
  have h3 := congrArg f G.xy3
  simp only [map_zero, map_one, map_mul, map_pow, map_add, map_sub, map_neg,
    map_ofNat] at h h2 h3
  have hp : (g G.x - f G.x)*(g G.x - f G.y)*(g G.x - (1-f G.x-f G.y)) = 0 := by
    linear_combination h + g G.x * h2 - h3
  rcases (mul_eq_zero.mp hp) with hp|hp
  · rcases mul_eq_zero.mp hp with e|e
    · exact Or.inl (DFunLike.congr_fun (G.ext g f (sub_eq_zero.mp e)))
    · right; left
      apply DFunLike.congr_fun (f := g) (g := f.comp G.σ.toRingEquiv.toRingHom)
      apply G.ext
      change g G.x = f (G.σ G.x)
      rw [G.σx, sub_eq_zero.mp e]
  · right; right
    have eq := G.ext g ((f.comp G.σ.toRingEquiv.toRingHom).comp G.σ.toRingEquiv.toRingHom)
    apply DFunLike.congr_fun (eq ?_)
    change g G.x = f (G.σ (G.σ G.x))
    rw [G.σx,G.σy,map_sub,map_sub,map_one]
    exact sub_eq_zero.mp hp

include G in
theorem Ground.real (f : F →+* ℂ) (z : F) : (starRingEnd ℂ) (f z) = f z := by
  rcases G.emb f ((starRingEnd ℂ).comp f) with h|h|h
  · exact h z
  · change ∀ t, (starRingEnd ℂ) (f t) = f (G.σ t) at h
    have eq (t : F) : f t = f (G.σ (G.σ t)) := by
      rw [← h, ← h, starRingEnd_apply, starRingEnd_apply, star_star]
    rw [h, eq (G.σ z), G.σ3]
  · change ∀ t, (starRingEnd ℂ) (f t) = f (G.σ (G.σ t)) at h
    have eq (t : F) : f t = f (G.σ t) := by
      have r := congrArg (starRingEnd ℂ) (h t)
      rw [h (G.σ (G.σ t)), G.σ3, starRingEnd_apply, starRingEnd_apply, star_star] at r
      exact r
    rw [h, ← eq, ← eq]

def Ground.α := (14 : F) - (G.x:F)

theorem Ground.αint : IsIntegral ℤ G.α := by
  have h := (14-G.x : 𝓞 F).isIntegral_coe
  rw [map_sub,map_ofNat] at h
  exact h

theorem Ground.αpoly : G.α^3 - 41*G.α^2 + 326*G.α - 1 = 0 := by
  unfold Ground.α
  linear_combination -G.xpoly

theorem Ground.αpos (f : F →+* ℝ) : 0 < f G.α := by
  have h := congrArg f G.αpoly
  simp only [map_zero,map_one,map_mul,map_pow,map_add,map_sub,map_ofNat] at h
  by_contra! hn
  nlinarith [sq_nonneg (f G.α),mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f G.α)) hn]

theorem Ground.αnorm : G.α * G.σ G.α * G.σ (G.σ G.α) = 1 := by
  unfold Ground.α
  simp only [map_sub, map_ofNat, G.σx, G.σy]
  linear_combination 14 * G.xy2 - G.xy3

theorem Ground.αsym :
    G.α + G.σ G.α + G.σ (G.σ G.α) = 41 ∧
    G.α*G.σ G.α + G.σ G.α*G.σ (G.σ G.α) + G.σ (G.σ G.α)*G.α = 326 := by
  unfold Ground.α
  simp only [map_sub, map_ofNat, G.σx, G.σy]
  exact ⟨by ring,by linear_combination G.xy2⟩

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
variable {F : Type} [Field F] [NumberField F] (G : Ground F)

theorem Ground.trZ (w : F) (h : IsIntegral ℤ w) :
    ∃ m : ℤ, w + G.σ w + G.σ (G.σ w) = (m:F) := by
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)
  refine ⟨m,?_⟩
  rw [← G.tr, ← hm]
  change algebraMap ℚ F (m:ℚ) = _
  rw [map_intCast]

theorem Ground.nmZ (w : F) (h : IsIntegral ℤ w) :
    ∃ m : ℤ, w * G.σ w * G.σ (G.σ w) = (m:F) := by
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ h)
  refine ⟨m,?_⟩
  rw [← G.nm, ← hm]
  change algebraMap ℚ F (m:ℚ) = _
  rw [map_intCast]

private theorem mod_five (m n r : ℤ) (h : m^2-2*n=41) (h' : n^2 - 2*m*r = 326)
    (hr : r^2=1) : False := by
  have aux : ∀ a b : ZMod 5, a^2 - 2*b = 41 → b^2 - 2*a = 326 → False := by decide
  have e : (m*r)^2 - 2*n=41 := by rw [mul_pow,hr,mul_one,h]
  have e' : n^2 - 2*(m*r) = 326 := by rw [← mul_assoc,h']
  apply aux ((m*r:ℤ) : ZMod 5) (n:ZMod 5)
  · simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
      congrArg (Int.cast : ℤ → ZMod 5) e
  · simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
      congrArg (Int.cast : ℤ → ZMod 5) e'

theorem Ground.not_square (w : F) (h : G.α = w^2) : False := by
  have hi : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 2) (h ▸ G.αint)
  obtain ⟨m,hm⟩ := G.trZ w hi
  obtain ⟨n,hn⟩ := G.trZ (w * G.σ w) (hi.mul (hi.map G.σ))
  simp only [map_mul,G.σ3] at hn
  obtain ⟨r,hr⟩ := G.nmZ w hi
  have ha := G.αsym
  have hb := G.αnorm
  simp only [h,map_pow] at ha hb
  have h1 : (m:F)^2 - 2*n = 41 := by rw [← hm, ← hn]; linear_combination ha.1
  have h2 : (n:F)^2 - 2*m*r = 326 := by rw [← hn, ← hm, ← hr]; linear_combination ha.2
  have h3 : (r:F)^2 = 1 := by rw [← hr, mul_pow, mul_pow, hb]
  exact mod_five m n r (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)

theorem Ground.αne : G.α ≠ 0 := by
  intro h
  have hn := G.αnorm
  simp [h] at hn

theorem Ground.noRatio (w : F) (h : G.α = G.σ G.α * w^2) : False := by
  have e := congrArg G.σ h
  rw [map_mul,map_pow] at e
  apply G.not_square (G.α * G.σ (G.σ G.α) * G.σ w)
  calc
    _ = G.α * (G.α * G.σ G.α * G.σ (G.σ G.α)) := by rw [G.αnorm,mul_one]
    _ = _ := by linear_combination G.α^2 * G.σ (G.σ G.α) * e

variable {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem Tower.rank {D : Data3 F} (T : Tower D K) : Module.finrank F K = 3 := by
  rw [← T.lin.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

theorem Ground.noRatioUp (T : Tower G.par K) (w : K)
    (h : algebraMap F K G.α = algebraMap F K (G.σ G.α) * w^2) : False := by
  let : FiniteDimensional F K := Module.Finite.of_surjective T.lin.toLinearMap T.lin.surjective
  have eq := congrArg (Algebra.norm F) h
  rw [map_mul,map_pow,Algebra.norm_algebraMap, Algebra.norm_algebraMap,T.rank] at eq
  apply G.noRatio (G.σ G.α * Algebra.norm F w / G.α)
  rw [div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 G.αne)).2
  linear_combination eq

end
end Sel
end

section
open NumberField Polynomial
namespace Sel
noncomputable section
namespace Ext3
variable {F : Type} [Field F] [NumberField F]

theorem no_two : ¬ (59333 : 𝓞 F) ∣ 2 := by
  rintro ⟨z,hz⟩
  have h : algebraMap ℚ F (2/59333) = (z : F) := by
    have e := congrArg (algebraMap (𝓞 F) F) hz
    change algebraMap ℚ F (2/59333) = algebraMap (𝓞 F) F z
    simp only [map_div₀, map_mul, map_ofNat] at e ⊢
    rw [div_eq_iff (by norm_num : (59333 : F) ≠ 0)]
    exact e.trans (mul_comm _ _)
  have hi : IsIntegral ℤ (2/59333 : ℚ) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp
      (h.symm ▸ RingOfIntegers.isIntegral_coe z)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have en : (n : ℚ) * 59333 = 2 := by
    simpa using (eq_div_iff (by norm_num : (59333 : ℚ) ≠ 0)).mp hn
  have ei : n * 59333 = 2 := by exact_mod_cast en
  omega

def pol {R : Type} [CommRing R] (b : R) : R[X] :=
  X^3 - (C (3*59333) * X + C (2*59333*b))

theorem pol_deg {R : Type} [CommRing R] [Nontrivial R] (b : R) :
    (pol b).natDegree = 3 := by
  unfold pol
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  refine max_lt (lt_of_le_of_lt (natDegree_mul_le) ?_) ?_ <;> simp only [natDegree_C, natDegree_X] <;> decide

theorem pol_monic {R : Type} [CommRing R] [Nontrivial R] (b : R) :
    (pol b).Monic := by
  rw [Monic, leadingCoeff, pol_deg]
  simp [pol, coeff_X_pow]

theorem pol_aeval {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    {x : E} {b : R} :
    aeval x (pol b) = 0 ↔ x^3 = 3*59333*x + 2*59333*algebraMap R E b := by
  simp [pol, sub_eq_zero, map_ofNat]

omit [NumberField F] in
theorem pol_int {E : Type} [Field E] [Algebra F E] {x : E} (b : 𝓞 F)
    (h : x^3 = 3*59333*x + 2*59333*algebraMap F E b) : IsIntegral ℤ x := by
  apply isIntegral_trans (A := 𝓞 F)
  refine ⟨pol b, pol_monic b, ?_⟩
  rw [← aeval_def, pol_aeval]
  exact h

theorem pol_irr (D : Data3 F) (b : 𝓞 F)
    (hb : ∀ x : 𝓞 F, 59333 ∣ b*x → 59333 ∣ x) :
    Irreducible (pol (b : F)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [pol_deg]; decide
  intro x hx
  have e : x^3 = 3*59333*x + 2*59333*(b : F) := by
    simpa [IsRoot, pol, sub_eq_zero] using hx
  let t : 𝓞 F := ⟨x, pol_int (F := F) (E := F) b (by simpa using e)⟩
  have et : t^3 = 3*59333*t + 2*59333*b := by
    apply RingOfIntegers.coe_injective
    push_cast
    exact e
  have hd : 59333 ∣ t^2 := D.radP (t^2) ⟨t*(3*t+2*b), by
    calc (t^2)^2 = t*t^3 := by ring
         _ = _ := by rw [et]; ring⟩
  obtain ⟨s, hs⟩ := D.radP t hd
  apply no_two (F := F)
  apply hb
  refine ⟨s^3*59333 - 3*s, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (59333 : 𝓞 F) ≠ 0)
  rw [hs] at et
  linear_combination -et

omit [NumberField F] in
theorem pol_trace {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] {x : E}
    {b : F} (hi : Irreducible (pol b)) (hx : x^3 = 3*59333*x + 2*59333*algebraMap F E b) :
    Algebra.trace F E x = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,
      ← minpoly.eq_of_irreducible_of_monic hi (pol_aeval.mpr hx) (pol_monic b),
      nextCoeff_of_natDegree_pos (by rw [pol_deg]; decide), pol_deg]
  norm_num [pol, coeff_C_mul, coeff_X_pow, coeff_X]

end Ext3
end
end Sel
end

section
open NumberField Polynomial
namespace Sel
noncomputable section
namespace Ext3
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField K] in
theorem mate (a b u : K) (ha : a ≠ 0) (hp : a^2 + b^2 = 59333)
    (hu : u^3 = 3*59333*u + 2*59333*b) :
    ∃ v : K, u^2 = 2*59333 + b*u - a*v ∧ v^2 = 2*59333 - b*u + a*v ∧
      u*v = -a*u - b*v ∧ v^3 = 3*59333*v + 2*59333*a := by
  let v := (2*59333 + b*u - u^2) / a
  have hv : a*v = 2*59333 + b*u - u^2 := mul_div_cancel₀ _ ha
  have huv : u*v = -a*u - b*v := by
    apply mul_left_cancel₀ ha
    linear_combination (u+b)*hv + u*hp - hu
  have hvv : v^2 = 2*59333 - b*u + a*v := by
    apply mul_left_cancel₀ ha
    linear_combination (v+a)*hv + (2*b-u)*huv - 2*v*hp
  exact ⟨v, by linear_combination hv, hvv, huv, by
    linear_combination (v+a)*hvv - b*huv + v*hp⟩

omit [NumberField F] [NumberField K] in
theorem coords (u v : K) [FiniteDimensional F K] (hd : Module.finrank F K = 3)
    (tu : Algebra.trace F K u = 0) (tv : Algebra.trace F K v = 0)
    (tuu : Algebra.trace F K (u^2) = 6 * 59333)
    (tvv : Algebra.trace F K (v^2) = 6 * 59333)
    (tuv : Algebra.trace F K (u*v) = 0) [CharZero F] :
    ∃ l : (F × F × F) ≃ₗ[F] K,
      (∀ c d e : F, l (c,d,e) = algebraMap F K c + algebraMap F K d * u + algebraMap F K e * v) ∧
      (∀ c d e : F, Algebra.trace F K (l (c,d,e)) = 3*c) := by
  let L : (F × F × F) →ₗ[F] K := {
    toFun := fun x => algebraMap F K x.1 + x.2.1 • u + x.2.2 • v
    map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
    map_smul' := by
      rintro s ⟨c,d,e⟩
      change algebraMap F K (s*c) + (s*d) • u + (s*e) • v =
        s • (algebraMap F K c + d • u + e • v)
      simp only [map_mul, mul_smul, smul_add]
      rw [Algebra.smul_def s (algebraMap F K c)] }
  have tl : ∀ c d e, Algebra.trace F K (L (c,d,e)) = 3*c := by
    intro c d e
    change Algebra.trace F K (algebraMap F K c + d • u + e • v) = _
    rw [map_add, map_add, map_smul, map_smul, tu, tv, Algebra.trace_algebraMap, hd]
    simp [nsmul_eq_mul]
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c,d,e⟩ h
    have hc := tl c d e
    rw [h, map_zero] at hc
    have hc' : c = 0 := (mul_eq_zero.mp hc.symm).resolve_left (by norm_num)
    subst c
    change algebraMap F K 0 + d • u + e • v = 0 at h
    rw [map_zero, zero_add] at h
    have hd' : d • u^2 + e • (u*v) = 0 := by
      rw [pow_two, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, h, mul_zero]
    have he' : d • (u*v) + e • v^2 = 0 := by
      rw [pow_two, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, h, zero_mul]
    have td := congrArg (Algebra.trace F K) hd'
    have te := congrArg (Algebra.trace F K) he'
    simp only [map_add, map_smul, tuu, tvv, tuv, smul_eq_mul, map_zero, mul_zero,
       zero_add, add_zero] at td te
    have hd0 : d = 0 := (mul_eq_zero.mp td).resolve_right (by norm_num)
    have he0 : e = 0 := (mul_eq_zero.mp te).resolve_right (by norm_num)
    subst d e
    rfl
  have surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, hd])).mp inj
  exact ⟨LinearEquiv.ofBijective L ⟨inj, surj⟩, fun c d e => by
    change algebraMap F K c + d • u + e • v = _
    simp only [Algebra.smul_def], tl⟩

theorem make (D : Data3 F) (u : K) (hu : u^3 = 3*59333*u + 2*59333*algebraMap F K D.b)
    (hd : Module.finrank F K = 3) : Nonempty (Tower D K) := by
  have ha : D.a ≠ 0 := by
    intro h
    exact no_two (D.ap 2 (by rw [h, zero_mul]; exact dvd_zero _))
  have ha' : algebraMap F K D.a ≠ 0 :=
    fun h => ha <| RingOfIntegers.coe_injective <| by
      rw [map_zero]
      exact (map_eq_zero_iff _ (algebraMap F K).injective).mp h
  have hp : (algebraMap F K D.a)^2 + (algebraMap F K D.b)^2 = 59333 := by
    have h := congrArg (algebraMap (𝓞 F) K) D.pair
    simp only [map_add, map_pow, map_ofNat] at h
    exact h
  obtain ⟨v, huu, hvv, huv, hv⟩ := mate _ _ _ ha' hp hu
  have tu : Algebra.trace F K u = 0 := pol_trace (pol_irr D D.b D.bp) hu
  have tv : Algebra.trace F K v = 0 := pol_trace (pol_irr D D.a D.ap) hv
  have tc : Algebra.trace F K (2*59333) = 6*59333 := by
    have h := Algebra.trace_algebraMap (R := F) (S := K) (2*59333)
    rw [map_mul, map_ofNat, map_ofNat, hd, nsmul_eq_mul] at h
    rw [h]
    norm_num
  have tuu : Algebra.trace F K (u^2) = 6 * 59333 := by
    rw [huu, map_sub, map_add, tc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      map_smul, tu, tv]
    simp
  have tvv : Algebra.trace F K (v^2) = 6 * 59333 := by
    rw [hvv, map_add, map_sub, tc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      map_smul, tu, tv]
    simp
  have tuv : Algebra.trace F K (u*v) = 0 := by
    rw [huv, neg_mul, map_sub, map_neg, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      map_smul, tu, tv]
    simp
  obtain ⟨l, al, tr⟩ := coords u v hd tu tv tuu tvv tuv
  exact ⟨⟨u,v,pol_int D.b hu,pol_int D.a hv,huu,hvv,huv,l,al,tr⟩⟩

end Ext3

theorem tower_exists {F : Type} [Field F] [NumberField F] (D : Data3 F) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), Nonempty (Tower D K) := by
  let f : F[X] := Ext3.pol (D.b : F)
  have hi : Fact (Irreducible f) := ⟨Ext3.pol_irr D D.b D.bp⟩
  let pb := AdjoinRoot.powerBasis hi.out.ne_zero
  have hfin : Module.Finite F (AdjoinRoot f) := pb.finite
  have hf : NumberField (AdjoinRoot f) := NumberField.of_module_finite F _
  have hr : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, ?_⟩
  exact Ext3.make D (AdjoinRoot.root f) (Ext3.pol_aeval.mp hr)
    (pb.finrank.trans (Ext3.pol_deg (D.b : F)))

end
end Sel
end

section
open NumberField
namespace Sel.Maximal
noncomputable section

section Eisenstein
variable {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
  (f : R →+* S) {q A : R} {w y : S}

/-- If the uniformizer has cube q times a unit modulo the radical of q,
then the first nonzero coefficient of a multiple of q is divisible by q. -/
theorem peel (hq : f q ≠ 0) (hr : ∀ x, q ∣ x^2 → q ∣ x)
    (hd : ∀ x, f q ∣ f x → q ∣ x) (ha : ∀ x, q ∣ A*x → q ∣ x)
    (hw : w^3 = f q * (f A + w*y))
    (c : R) (j : ℕ) (hj : j < 3) (x b : S)
    (hx : f q * x = w^j * (f c + w*b)) : q ∣ c := by
  have hpow : (f q)^(3-j) * x^3 = (f A + w*y)^j * (f c + w*b)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero j hq)
    calc
      _ = (f q*x)^3 := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, mul_pow]
      _ = _ := by
        rw [hx, mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul, hw, mul_pow, mul_assoc]
  let J := (Ideal.span ({f q} : Set S)).radical
  let π := Ideal.Quotient.mk J
  have hq' : π (f q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
  have hw' : π w = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨3, Ideal.mem_span_singleton.mpr ⟨_, hw⟩⟩
  have hx' : π (f (A^j * c^3)) = 0 := by
    have h := congrArg π hpow
    simpa only [map_mul, map_add, map_pow, hq', hw', zero_pow (Nat.sub_pos_of_lt hj).ne',
      zero_mul, add_zero] using h.symm
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx')
  have hn' : q ∣ (A^j * c^3)^n := hd _ (by
    rw [map_pow]
    exact Ideal.mem_span_singleton.mp hn)
  have rad : IsRadical q := (isRadical_iff_pow_one_lt 2 (by decide)).mpr hr
  have hcancel : ∀ k : ℕ, q ∣ A^k * c^3 → q ∣ c^3 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact fun h => ih (ha _ h)
  exact rad 3 _ (hcancel j (rad n _ hn'))

theorem peel_three (hq : f q ≠ 0) (hr : ∀ x, q ∣ x^2 → q ∣ x)
    (hd : ∀ x, f q ∣ f x → q ∣ x) (ha : ∀ x, q ∣ A*x → q ∣ x)
    (hw : w^3 = f q * (f A + w*y))
    (c d e : R) (x : S)
    (hx : f q * x = f c + f d*w + f e*w^2) :
    q ∣ c ∧ q ∣ d ∧ q ∣ e := by
  have hc := peel f hq hr hd ha hw c 0 (by decide) x (f d+w*f e) (by rw [hx]; ring)
  refine ⟨hc, ?_⟩
  obtain ⟨c',hc'⟩ := hc
  rw [hc', map_mul] at hx
  have hd' := peel f hq hr hd ha hw d 1 (by decide) (x-f c') (f e)
    (by rw [mul_sub, hx]; ring)
  refine ⟨hd', ?_⟩
  obtain ⟨d',hd''⟩ := hd'
  rw [hd'', map_mul] at hx
  exact peel f hq hr hd ha hw e 2 (by decide) (x-f c'-f d'*w) 0
    (by rw [mul_sub, mul_sub, hx]; ring)

end Eisenstein

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField F] [NumberField K] in
theorem coe_map (c : 𝓞 F) :
    (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) c) = algebraMap F K c := rfl

omit [NumberField F] [NumberField K] in
theorem descend (q : 𝓞 F) (hq : q ≠ 0) (x : 𝓞 F)
    (h : algebraMap (𝓞 F) (𝓞 K) q ∣ algebraMap (𝓞 F) (𝓞 K) x) :
    q ∣ x := by
  obtain ⟨y,hy⟩ := h
  have hf : (q : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hq
  have he : algebraMap F K ((x:F) / (q:F)) = (y:K) := by
    rw [map_div₀, div_eq_iff ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hf)]
    have heq := congrArg (algebraMap (𝓞 K) K) hy
    rw [map_mul, coe_map, coe_map] at heq
    exact heq.trans (mul_comm _ _)
  have hi : IsIntegral ℤ ((x:F)/(q:F)) := by
    rw [← isIntegral_algebraMap_iff (algebraMap F K).injective, he]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨⟨(x:F)/(q:F),hi⟩, RingOfIntegers.ext ?_⟩
  change (x:F) = (q:F)*((x:F)/(q:F))
  field_simp

end
end Sel.Maximal
end

section
open NumberField
namespace Sel.Maximal
noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {D : Data3 F} (T : Tower D K)

abbrev iu : 𝓞 K := ⟨T.u, T.u_int⟩
abbrev iv : 𝓞 K := ⟨T.v, T.v_int⟩


theorem int_sq : (iu T)^2 = 2*59333 + (algebraMap (𝓞 F) (𝓞 K)) D.b * iu T - (algebraMap (𝓞 F) (𝓞 K)) D.a * iv T := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_pow, map_add, map_mul, map_sub,
    map_ofNat, coe_map]
  exact T.uu

theorem int_cube : (iu T)^3 = 3*59333 * iu T + 2*59333*(algebraMap (𝓞 F) (𝓞 K)) D.b := by
  have hp := congrArg (algebraMap F K) (congrArg (algebraMap (𝓞 F) F) D.pair)
  simp only [map_add, map_pow, map_ofNat] at hp
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_pow, map_add, map_mul, map_ofNat, coe_map]
  change T.u ^ 3 = 3*59333 * T.u + 2*59333*algebraMap F K D.b
  linear_combination (T.u + algebraMap F K D.b) * T.uu - algebraMap F K D.a * T.uv + T.u * hp

def GoodAt (q : 𝓞 F) : Prop :=
  ∀ (c d e : 𝓞 F) (x : 𝓞 K),
    (algebraMap (𝓞 F) (𝓞 K)) q*x = (algebraMap (𝓞 F) (𝓞 K)) c + (algebraMap (𝓞 F) (𝓞 K)) d*iu T + (algebraMap (𝓞 F) (𝓞 K)) e*iv T → q ∣ c ∧ q ∣ d ∧ q ∣ e

set_option maxHeartbeats 750000 in
theorem odd_good (q A t : 𝓞 F) (y : 𝓞 K) (hq : (algebraMap (𝓞 F) (𝓞 K)) q ≠ 0)
    (hr : ∀ x : 𝓞 F, q ∣ x^2 → q ∣ x)
    (ha : ∀ x : 𝓞 F, q ∣ D.a*x → q ∣ x)
    (hA : ∀ x : 𝓞 F, q ∣ A*x → q ∣ x)
    (hw : (iu T - (algebraMap (𝓞 F) (𝓞 K)) t)^3 = (algebraMap (𝓞 F) (𝓞 K)) q * ((algebraMap (𝓞 F) (𝓞 K)) A + (iu T - (algebraMap (𝓞 F) (𝓞 K)) t)*y)) : GoodAt T q := by
  intro c d e x hx
  let c' := D.a*c + (D.a*d + e*D.b)*t + 2*59333*e - e*t^2
  let d' := D.a*d + e*D.b - 2*e*t
  have heq : (algebraMap (𝓞 F) (𝓞 K)) q * ((algebraMap (𝓞 F) (𝓞 K)) D.a*x) = (algebraMap (𝓞 F) (𝓞 K)) c' + (algebraMap (𝓞 F) (𝓞 K)) d' * (iu T - (algebraMap (𝓞 F) (𝓞 K)) t) + (algebraMap (𝓞 F) (𝓞 K)) (-e)*(iu T - (algebraMap (𝓞 F) (𝓞 K)) t)^2 := by
    dsimp only [c', d']
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_neg]
    linear_combination (algebraMap (𝓞 F) (𝓞 K)) D.a * hx + (algebraMap (𝓞 F) (𝓞 K)) e * int_sq T
  have hqn : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  obtain ⟨hc,hd,he⟩ := peel_three (algebraMap (𝓞 F) (𝓞 K)) hq hr (descend q hqn) hA hw c' d' (-e) _ heq
  have he' : q ∣ e := dvd_neg.mp he
  have hd' : q ∣ d := by
    apply ha
    have : D.a*d = d' + e*(2*t - D.b) := by dsimp only [d']; ring
    rw [this]
    exact dvd_add hd (dvd_mul_of_dvd_left he' _)
  refine ⟨ha _ ?_,hd',he'⟩
  have : D.a*c = c' - d*(D.a*t) - e*(D.b*t + 2*59333 - t^2) := by
    dsimp only [c']
    ring
  rw [this]
  exact dvd_sub (dvd_sub hc (dvd_mul_of_dvd_left hd' _)) (dvd_mul_of_dvd_left he' _)

theorem good_three : GoodAt T 3 := by
  obtain ⟨t,A,ht,hA⟩ := D.shift
  apply odd_good T 3 A t (59333 - (algebraMap (𝓞 F) (𝓞 K)) t*(iu T - (algebraMap (𝓞 F) (𝓞 K)) t) - ((algebraMap (𝓞 F) (𝓞 K)) t)^2)
    (by rw [map_ofNat]; norm_num) D.rad3 D.a3 hA
  have ht' := congrArg (algebraMap (𝓞 F) (𝓞 K)) ht
  simp only [map_ofNat, map_sub, map_add, map_pow, map_mul] at ht' ⊢
  linear_combination int_cube T + ht'

theorem good_p : GoodAt T 59333 := by
  have hh : ∀ x : 𝓞 F, 59333 ∣ 2*D.b*x → 59333 ∣ x := by
    intro x hx
    apply D.bp
    obtain ⟨y,hy⟩ := hx
    exact ⟨D.b*x - 29666*y, by linear_combination -29666*hy⟩
  apply odd_good T 59333 (2*D.b) 0 3 (by rw [map_ofNat]; norm_num) D.radP D.ap hh
  rw [map_zero, sub_zero, map_mul, map_ofNat, map_ofNat]
  linear_combination int_cube T

end
end Sel.Maximal
end

section
open NumberField
namespace Sel.Maximal
noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {D : Data3 F} (T : Tower D K)


theorem lin_sq (c d e : F) : (T.lin (c,d,e))^2 = T.lin
    (c^2 + 2*59333*(d^2 + e^2),
     2*c*d + (D.b:F)*(d^2 - e^2) - 2*(D.a:F)*d*e,
     2*c*e - (D.a:F)*(d^2 - e^2) - 2*(D.b:F)*d*e) := by
  rw [T.app, T.app]
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat]
  linear_combination ((algebraMap F K) d)^2 * T.uu + 2*(algebraMap F K) d*(algebraMap F K) e*T.uv + ((algebraMap F K) e)^2 * T.vv

theorem tr_fourth (x : K) (d e : F) (h : x = (algebraMap F K) d*T.u + (algebraMap F K) e*T.v) :
    Algebra.trace F K (x^4) = 18*59333^2 * (d^2 + e^2)^2 := by
  have hx : x = T.lin (0,d,e) := by rw [T.app, map_zero, zero_add, h]
  have hp := congrArg (algebraMap (𝓞 F) F) D.pair
  simp only [map_add, map_pow, map_ofNat] at hp
  rw [hx, show (4 : ℕ) = 2*2 by decide, pow_mul, lin_sq, lin_sq, T.tr]
  linear_combination 6*59333*(d^2 + e^2)^2 * hp

theorem even_coords (D : Data3 F) (d e z : 𝓞 F)
    (h : 16*z = 18*59333^2 * (d^2 + e^2)^2) : 2 ∣ d ∧ 2 ∣ e := by
  have h8 : 8 ∣ (d^2 + e^2)^2 := by
    refine ⟨z - 3960455500*(d^2 + e^2)^2, ?_⟩
    apply mul_left_cancel₀ (show (2 : 𝓞 F) ≠ 0 by norm_num)
    linear_combination -h
  have h4 : 4 ∣ (d^2 + e^2) := by
    have h2 := D.rad2 _ (dvd_trans (show (2:𝓞 F) ∣ 8 from ⟨4, by norm_num⟩) h8)
    obtain ⟨t,ht⟩ := h2
    obtain ⟨w,hw⟩ := h8
    rw [ht] at hw
    have ht' : 2 ∣ t^2 := by
      refine ⟨w,?_⟩
      apply mul_left_cancel₀ (show (4:𝓞 F) ≠ 0 by norm_num)
      linear_combination hw
    obtain ⟨s,hs⟩ := D.rad2 t ht'
    exact ⟨s,by rw [ht, hs]; ring⟩
  obtain ⟨t,ht⟩ := h4
  have hs : 2 ∣ d+e := D.rad2 _
    ⟨2*t+d*e,by linear_combination ht⟩
  have hs0 := hs
  obtain ⟨s,hs'⟩ := hs0
  have he : 2 ∣ d*e := by
    refine ⟨s^2-t,?_⟩
    apply mul_left_cancel₀ (show (2:𝓞 F) ≠ 0 by norm_num)
    linear_combination (d+e+2*s)*hs' - ht
  have hd : 2 ∣ d := D.rad2 _ (by
    rw [show d^2 = d*(d+e)-d*e by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hs _) he)
  exact ⟨hd, by simpa using dvd_sub hs hd⟩

theorem unmap_eq (q c d e : 𝓞 F) (x : 𝓞 K)
    (h : (algebraMap (𝓞 F) (𝓞 K)) q*x = (algebraMap (𝓞 F) (𝓞 K)) c + (algebraMap (𝓞 F) (𝓞 K)) d*iu T + (algebraMap (𝓞 F) (𝓞 K)) e*iv T) :
    (algebraMap F K) (q:F) * (x:K) = T.lin ((c:F),(d:F),(e:F)) := by
  have he := congrArg (algebraMap (𝓞 K) K) h
  simp only [map_add, map_mul, coe_map] at he
  rw [T.app]
  exact he

theorem good_two : GoodAt T 2 := by
  intro c d e x h
  have heq := unmap_eq T 2 c d e x h
  have htx : IsIntegral ℤ (Algebra.trace F K (x:K)) :=
    Algebra.isIntegral_trace (L:=F) (RingOfIntegers.isIntegral_coe x)
  let t : 𝓞 F := ⟨_,htx⟩
  have ht : 2*t = 3*c := by
    have he := congrArg (Algebra.trace F K) heq
    rw [T.tr, ← Algebra.smul_def, map_smul, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_ofNat] at he
    apply RingOfIntegers.ext
    simp only [map_mul, map_ofNat]
    exact he
  have hc : 2 ∣ c := ⟨t-c,by linear_combination -ht⟩
  refine ⟨hc,?_⟩
  obtain ⟨c',hc'⟩ := hc
  let z : 𝓞 K := x - (algebraMap (𝓞 F) (𝓞 K)) c'
  have hz : (algebraMap F K) 2 * (z:K) = (algebraMap F K) (d:F)*T.u + (algebraMap F K) (e:F)*T.v := by
    simp only [hc', T.app, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat] at heq
    dsimp only [z]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_ofNat, coe_map]
    linear_combination heq
  have htz := Algebra.isIntegral_trace (L:=F) ((RingOfIntegers.isIntegral_coe z).pow 4)
  let s : 𝓞 F := ⟨_,htz⟩
  have hs : 16*s = 18*59333^2*(d^2+e^2)^2 := by
    have he := tr_fourth T _ _ _ hz
    rw [mul_pow, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul,
      show (2:F)^4 = 16 by norm_num] at he
    apply RingOfIntegers.ext
    simp only [map_mul, map_add, map_pow, map_ofNat]
    exact he
  exact even_coords D d e s hs

end
end Sel.Maximal
end

section
open NumberField
namespace Sel
noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {D : Data3 F} (T : Tower D K)

namespace Maximal


theorem good_mul {q r : 𝓞 F} (hq : (algebraMap (𝓞 F) (𝓞 K)) q ≠ 0) (h₁ : GoodAt T q) (h₂ : GoodAt T r) :
    GoodAt T (q*r) := by
  intro c d e x h
  rw [map_mul, mul_assoc] at h
  obtain ⟨hc,hd,he⟩ := h₁ c d e ((algebraMap (𝓞 F) (𝓞 K)) r*x) h
  obtain ⟨c',rfl⟩ := hc
  obtain ⟨d',rfl⟩ := hd
  obtain ⟨e',rfl⟩ := he
  simp only [map_mul] at h
  have heq : (algebraMap (𝓞 F) (𝓞 K)) r*x = (algebraMap (𝓞 F) (𝓞 K)) c' + (algebraMap (𝓞 F) (𝓞 K)) d'*iu T + (algebraMap (𝓞 F) (𝓞 K)) e'*iv T := by
    apply mul_left_cancel₀ hq
    linear_combination h
  obtain ⟨hc',hd',he'⟩ := h₂ c' d' e' x heq
  exact ⟨mul_dvd_mul_left _ hc', mul_dvd_mul_left _ hd', mul_dvd_mul_left _ he'⟩

theorem clear_denoms (c d e : F) (h : IsIntegral ℤ (T.lin (c,d,e))) :
    IsIntegral ℤ (2*(3*59333)*c) ∧ IsIntegral ℤ (2*(3*59333)*d) ∧
      IsIntegral ℤ (2*(3*59333)*e) := by
  have hu : T.lin (c,d,e) * T.u =
      T.lin (2*59333*d, c + d*(D.b:F) - e*(D.a:F), -d*(D.a:F) - e*(D.b:F)) := by
    rw [T.app, T.app]
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat]
    linear_combination ((algebraMap F K) d) * T.uu + ((algebraMap F K) e) * T.uv
  have hv : T.lin (c,d,e) * T.v =
      T.lin (2*59333*e, -d*(D.a:F) - e*(D.b:F), c - d*(D.b:F) + e*(D.a:F)) := by
    rw [T.app, T.app]
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat]
    linear_combination ((algebraMap F K) d) * T.uv + ((algebraMap F K) e) * T.vv
  have hc := Algebra.isIntegral_trace (L:=F) h
  have hd := Algebra.isIntegral_trace (L:=F) (h.mul T.u_int)
  have he := Algebra.isIntegral_trace (L:=F) (h.mul T.v_int)
  rw [T.tr] at hc
  rw [hu, T.tr] at hd
  rw [hv, T.tr] at he
  refine ⟨?_,?_,?_⟩
  · rw [show 2*(3*59333)*c = ((118666:ℤ):F)*(3*c) by push_cast; ring]
    exact (isIntegral_algebraMap (R:=ℤ) (A:=F)).mul hc
  · rwa [show 2*(3*59333)*d = 3*(2*59333*d) by ring]
  · rwa [show 2*(3*59333)*e = 3*(2*59333*e) by ring]

omit [NumberField F] in
theorem recover (q : 𝓞 F) (hq : q ≠ 0) (c : F) (hc : IsIntegral ℤ ((q:F)*c))
    (h : q ∣ (⟨(q:F)*c,hc⟩ : 𝓞 F)) : IsIntegral ℤ c := by
  obtain ⟨d,hd⟩ := h
  have he : (q:F)*c = (q:F)*(d:F) := congrArg (algebraMap (𝓞 F) F) hd
  rw [mul_left_cancel₀ (RingOfIntegers.coe_ne_zero_iff.mpr hq) he]
  exact RingOfIntegers.isIntegral_coe _

theorem good_remove (q : 𝓞 F) (hq : q ≠ 0) (hgood : GoodAt T q)
    (c d e : F) (h : IsIntegral ℤ (T.lin (c,d,e)))
    (hc : IsIntegral ℤ ((q:F)*c)) (hd : IsIntegral ℤ ((q:F)*d))
    (he : IsIntegral ℤ ((q:F)*e)) :
    IsIntegral ℤ c ∧ IsIntegral ℤ d ∧ IsIntegral ℤ e := by
  let c' : 𝓞 F := ⟨(q:F)*c,hc⟩
  let d' : 𝓞 F := ⟨(q:F)*d,hd⟩
  let e' : 𝓞 F := ⟨(q:F)*e,he⟩
  let x : 𝓞 K := ⟨T.lin (c,d,e),h⟩
  have hx : (algebraMap (𝓞 F) (𝓞 K)) q*x = (algebraMap (𝓞 F) (𝓞 K)) c' + (algebraMap (𝓞 F) (𝓞 K)) d'*iu T + (algebraMap (𝓞 F) (𝓞 K)) e'*iv T := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_add, coe_map]
    change (algebraMap F K) (q:F) * T.lin (c,d,e) =
      (algebraMap F K) ((q:F)*c) + (algebraMap F K) ((q:F)*d)*T.u + (algebraMap F K) ((q:F)*e)*T.v
    rw [T.app, map_mul, map_mul, map_mul]
    ring
  obtain ⟨hc',hd',he'⟩ := hgood c' d' e' x hx
  exact ⟨recover q hq c hc hc', recover q hq d hd hd', recover q hq e he he'⟩

end Maximal

open _root_.Sel.Maximal in
theorem saturated (c d e : F) (h : IsIntegral ℤ (T.lin (c,d,e))) :
    IsIntegral ℤ c ∧ IsIntegral ℤ d ∧ IsIntegral ℤ e := by
  have hg : GoodAt T (2*(3*59333)) :=
    good_mul T (by rw [map_ofNat]; norm_num) (good_two T)
      (good_mul T (by rw [map_ofNat]; norm_num) (good_three T) (good_p T))
  obtain ⟨hc,hd,he⟩ := clear_denoms T c d e h
  apply good_remove T (2*(3*59333)) (by norm_num) hg c d e h
  all_goals
    simp only [map_mul, map_ofNat]
    assumption

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section

private theorem real_pair (a b u v : ℂ)
    (ha : starRingEnd ℂ a = a) (hb : starRingEnd ℂ b = b)
    (hu : u^2 = 2*59333 + b*u - a*v)
    (hv : v^2 = 2*59333 - b*u + a*v)
    (hm : u*v = -a*u - b*v) :
    starRingEnd ℂ u = u ∧ starRingEnd ℂ v = v := by
  let s := starRingEnd ℂ
  have hu' := congrArg s hu
  have hv' := congrArg s hv
  have hm' := congrArg s hm
  change s a = a at ha
  change s b = b at hb
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, ha, hb] at hu' hv' hm'
  have hpos : (2:ℂ)*59333 + u*s u + v*s v ≠ 0 := by
    intro hz
    rw [show u*s u = (Complex.normSq u : ℂ) from Complex.mul_conj u,
        show v*s v = (Complex.normSq v : ℂ) from Complex.mul_conj v] at hz
    have h := congrArg Complex.re hz
    norm_num at h
    linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v]
  constructor
  · apply (mul_right_cancel₀ hpos)
    change s u * _ = u * _
    linear_combination u*hu' - s u*hu + v*hm' - s v*hm
  · apply (mul_right_cancel₀ hpos)
    change s v * _ = v * _
    linear_combination v*hv' - s v*hv + u*hm' - s u*hm

theorem totally {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (G : Ground F) (T : Tower G.par K) : IsTotallyReal K := by
  constructor
  intro w
  apply InfinitePlace.isReal_iff.mpr
  apply ComplexEmbedding.isReal_iff.mpr
  let φ := InfinitePlace.embedding w
  have hr (t : F) : starRingEnd ℂ (φ (algebraMap F K t)) = φ (algebraMap F K t) :=
    G.real (φ.comp (algebraMap F K)) t
  have hu := congrArg φ T.uu
  have hv := congrArg φ T.vv
  have hm := congrArg φ T.uv
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat] at hu hv hm
  obtain ⟨ru,rv⟩ := real_pair _ _ _ _ (hr G.par.a) (hr G.par.b) hu hv hm
  apply RingHom.ext
  intro x
  change starRingEnd ℂ (φ x) = φ x
  obtain ⟨⟨c,d,e⟩, rfl⟩ := T.lin.surjective x
  rw [T.app]
  simp only [map_mul, map_add, ru, rv, hr]

end
end Sel
end

section
open NumberField
open scoped nonZeroDivisors
namespace Sel
noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (G : Ground F) (T : Tower G.par K)

namespace RelativeIso

/-- The relative trace form in our integral basis has rational diagonal. -/
theorem trace_mul (c d e f g h : F) :
    Algebra.trace F K (T.lin (c,d,e) * T.lin (f,g,h)) =
      3*(c*f + 2*59333*(d*g + e*h)) := by
  let a : F := G.par.a
  let b : F := G.par.b
  have hm : T.lin (c,d,e) * T.lin (f,g,h) = T.lin
      (c*f + 2*59333*(d*g + e*h),
       c*g + d*f + b*(d*g - e*h) - a*(d*h + e*g),
       c*h + e*f - a*(d*g - e*h) - b*(d*h + e*g)) := by
    simp only [T.app, map_mul, map_add, map_sub, map_ofNat, a, b]
    linear_combination (algebraMap F K) d*(algebraMap F K) g*T.uu + ((algebraMap F K) d*(algebraMap F K) h + (algebraMap F K) e*(algebraMap F K) g)*T.uv + (algebraMap F K) e*(algebraMap F K) h*T.vv
  rw [hm,T.tr]

/-- Apply the automorphism of the base to the three coordinates. -/
def twist (x : K) : K :=
  let z := T.lin.symm x
  T.lin (G.σ z.1, G.σ z.2.1, G.σ z.2.2)

theorem twist_lin (c d e : F) :
    twist G T (T.lin (c,d,e)) = T.lin (G.σ c, G.σ d, G.σ e) := by
  simp only [twist, LinearEquiv.symm_apply_apply]

theorem twist_add (x y : K) : twist G T (x+y) = twist G T x + twist G T y := by
  unfold twist
  simp only [map_add, Prod.fst_add, Prod.snd_add]
  rw [← map_add T.lin]
  rfl

theorem twist_three (x : K) : twist G T (twist G T (twist G T x)) = x := by
  obtain ⟨⟨c,d,e⟩,rfl⟩ := T.lin.surjective x
  rw [twist_lin,twist_lin,twist_lin,G.σ3,G.σ3,G.σ3]

theorem twist_int {x : K} (hx : IsIntegral ℤ x) : IsIntegral ℤ (twist G T x) := by
  obtain ⟨⟨c,d,e⟩,rfl⟩ := T.lin.surjective x
  obtain ⟨hc,hd,he⟩ := saturated T c d e hx
  have hs {r : F} (hr : IsIntegral ℤ r) : IsIntegral ℤ ((algebraMap F K) (G.σ r)) :=
    (map_isIntegral_int G.σ.toRingEquiv.toRingHom hr).algebraMap
  rw [twist_lin,T.app]
  exact ((hs hc).add ((hs hd).mul T.u_int)).add ((hs he).mul T.v_int)

theorem twist_trace (x y : K) : Algebra.trace F K (twist G T x * twist G T y) =
    G.σ (Algebra.trace F K (x*y)) := by
  obtain ⟨⟨c,d,e⟩,rfl⟩ := T.lin.surjective x
  obtain ⟨⟨f,g,h⟩,rfl⟩ := T.lin.surjective y
  rw [twist_lin,twist_lin,trace_mul,trace_mul]
  simp only [map_mul,map_ofNat,map_add]

omit [NumberField F] [NumberField K] in
theorem trace_div (x : K) (a : F) :
    Algebra.trace F K (x / (algebraMap F K) a) = a⁻¹ * Algebra.trace F K x := by
  rw [div_eq_mul_inv, mul_comm, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem isometry (x y : K) :
    Algebra.trace ℚ K (twist G T x * twist G T y / (algebraMap F K) (G.σ G.α)) =
      Algebra.trace ℚ K (x*y / (algebraMap F K) G.α) := by
  rw [← Algebra.trace_trace (S:=F) (twist G T x * twist G T y / (algebraMap F K) (G.σ G.α)),
    ← Algebra.trace_trace (S:=F) (x*y / (algebraMap F K) G.α), trace_div, trace_div, twist_trace,
    ← map_inv₀, ← map_mul]
  apply (algebraMap ℚ F).injective
  rw [G.tr, G.tr, G.σ3]
  ring

abbrev unitModule (K : Type) [Field K] [NumberField K] : Submodule (𝓞 K) K :=
  ((1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)

def onUnit (x : unitModule K) : unitModule K :=
  ⟨twist G T x, by
    have hx : (x:K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := x.property
    obtain ⟨a,ha⟩ := (FractionalIdeal.mem_one_iff _).mp hx
    have hi : IsIntegral ℤ (x:K) := ha ▸ a.isIntegral_coe
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, twist_int G T hi⟩, rfl⟩⟩

def unitEquiv : unitModule K ≃+ unitModule K where
  toFun := onUnit G T
  invFun x := onUnit G T (onUnit G T x)
  left_inv x := Subtype.ext (twist_three G T x)
  right_inv x := Subtype.ext (twist_three G T x)
  map_add' x y := Subtype.ext (twist_add G T x y)

end RelativeIso

include T in
theorem iso :
    ∃ e : ((1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃+
        ((1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
      ∀ x y : ((1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
        Algebra.trace ℚ K ((e x : K) * (e y : K) / algebraMap F K (G.σ G.α)) =
          Algebra.trace ℚ K ((x : K) * (y : K) / algebraMap F K G.α) := by
  exact ⟨RelativeIso.unitEquiv G T, fun x y => RelativeIso.isometry G T x y⟩

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private theorem pair_zero (G : Ground F) (d e : F)
    (hd : IsIntegral ℤ d) (he : d^2 + e^2 = 1) : d = 0 ∨ e = 0 := by
  by_contra! h
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have lt (ψ : F →+* ℂ) : ‖ψ d‖ < 1 := by
    have h₀ : ψ e ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr h.2
    have hs := congrArg ψ he
    rw [map_add, map_pow, map_pow, map_one, pow_two, pow_two] at hs
    have h₁ : ψ d * ψ d = (Complex.normSq (ψ d) : ℂ) := by
      simpa only [G.real ψ d] using Complex.mul_conj (ψ d)
    have h₂ : ψ e * ψ e = (Complex.normSq (ψ e) : ℂ) := by
      simpa only [G.real ψ e] using Complex.mul_conj (ψ e)
    rw [h₁,h₂] at hs
    have hh := congrArg Complex.re hs
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hh
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hh
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h₀)]
  have lt₁ := lt φ
  have lt₂ : ‖φ (G.σ d)‖ < 1 := lt (φ.comp G.σ.toRingEquiv.toRingHom)
  have lt₃ : ‖φ (G.σ (G.σ d))‖ < 1 :=
    lt ((φ.comp G.σ.toRingEquiv.toRingHom).comp G.σ.toRingEquiv.toRingHom)
  have lt₄ : ‖φ (d * G.σ d * G.σ (G.σ d))‖ < 1 := by
    rw [map_mul,map_mul,norm_mul,norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt₁ lt₂.le) lt₃.le
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hd)
  change (n : ℚ) = Algebra.norm ℚ d at hn
  rw [← G.nm, ← hn, map_intCast, map_intCast] at lt₄
  have hn₀ : n = 0 := by
    rw [Complex.norm_intCast] at lt₄
    obtain ⟨hl,hr⟩ := abs_lt.mp lt₄
    have hl' : -1 < n := by exact_mod_cast hl
    have hr' : n < 1 := by exact_mod_cast hr
    omega
  subst n
  rw [Int.cast_zero] at hn
  exact h.1 ((Algebra.norm_eq_zero_iff (R:=ℚ)).mp hn.symm)

private theorem tr_img (f : K ≃ₐ[ℚ] K) (s : F ≃ₐ[ℚ] F)
    (hf : ∀ w, f (algebraMap F K w) = algebraMap F K (s w)) (t : K) :
    Algebra.trace F K (f t) = s (Algebra.trace F K t) := by
  have he : RingHom.comp (algebraMap F K) s.toRingEquiv.toRingHom =
      RingHom.comp f.toRingEquiv.toRingHom (algebraMap F K) :=
    RingHom.ext fun x => (hf x).symm
  exact (s.symm_apply_eq.mp (Algebra.trace_eq_of_equiv_equiv s.toRingEquiv
    f.toRingEquiv he t).symm)

private theorem tr_sq {D : Data3 F} (T : Tower D K) (d e : F) :
    Algebra.trace F K ((T.lin (0,d,e))^2) = 3*(2*59333*(d^2+e^2)) := by
  let a := (D.a : F)
  let b := (D.b : F)
  have hs : (T.lin (0,d,e))^2 =
      T.lin (2*59333*(d^2+e^2), b*(d^2-e^2)-2*a*d*e, -a*(d^2-e^2)-2*b*d*e) := by
    rw [T.app, T.app]
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_zero,map_ofNat,a,b]
    linear_combination (algebraMap F K d)^2*T.uu + (algebraMap F K e)^2*T.vv +
      2*(algebraMap F K d)*(algebraMap F K e)*T.uv
  rw [hs,T.tr]

theorem signed (G : Ground F) (T : Tower G.par K)
    (f : K ≃ₐ[ℚ] K) (s : F ≃ₐ[ℚ] F)
    (hf : ∀ w, f (algebraMap F K w) = algebraMap F K (s w)) :
    f T.u = T.u ∨ f T.u = -T.u ∨ f T.u = T.v ∨ f T.u = -T.v := by
  obtain ⟨⟨c,d,e⟩,h⟩ := T.lin.surjective (f T.u)
  have hu : T.lin (0,1,0) = T.u := by rw [T.app]; simp
  have h₁ := tr_img f s hf T.u
  rw [← h,T.tr,← hu,T.tr,mul_zero,map_zero] at h₁
  have hc : c = 0 := (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  subst c
  have h₂ := tr_img f s hf (T.u^2)
  rw [map_pow,← h,tr_sq,← hu,tr_sq] at h₂
  simp only [map_mul,map_ofNat,one_pow,zero_pow (by decide : 2 ≠ 0),
    add_zero,mul_one] at h₂
  have hs : d^2 + e^2 = 1 := by linear_combination h₂ / (3*2*59333)
  have hi : IsIntegral ℤ (T.lin (0,d,e)) := by
    rw [h]
    exact T.u_int.map f
  have hd := (saturated T 0 d e hi).2.1
  rw [← h,T.app]
  rcases pair_zero G d e hd hs with rfl|rfl
  · have he : e^2 = 1 := by simpa using hs
    rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp
  · have he : d^2 = 1 := by simpa using hs
    rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp

end
end Sel
end

section
open NumberField
namespace Sel
noncomputable section
variable {F : Type} [Field F] [NumberField F] (G : Ground F)

variable {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem Ground.over (f : K ≃ₐ[ℚ] K) :
    ∃ s : F ≃ₐ[ℚ] F, (∀ w, f (algebraMap F K w) = algebraMap F K (s w)) ∧
       (∀ w, s (G.σ w) = G.σ (s w)) := by
  rcases G.emb (algebraMap F K) (f.toRingHom.comp (algebraMap F K)) with h|h|h
  · exact ⟨AlgEquiv.refl,h,fun _ => rfl⟩
  · exact ⟨G.σ,h,fun _ => rfl⟩
  · exact ⟨G.σ.trans G.σ,h,fun _ => rfl⟩

theorem Ground.invariants :
    let a := (G.par.a:F)
    let b := (G.par.b:F)
    a + G.σ a + G.σ (G.σ a) = -78 ∧ b + G.σ b + G.σ (G.σ b) = -317 ∧
    52*(G.x:F) = -6*b - 8*G.σ b - 1462 := by
  dsimp only
  rw [G.pa,G.pb]
  simp only [map_sub,map_add,map_mul,map_neg,map_ofNat,map_one,G.σx,G.σy]
  constructor
  · ring
  constructor <;> ring

theorem Ground.fixB (s : F ≃ₐ[ℚ] F) (hs : ∀ w, s (G.σ w) = G.σ (s w))
    (hb : s (G.par.b:F) = (G.par.b:F)) (w : F) : s w = w := by
  have h := G.invariants.2.2
  have k := congrArg s h
  simp only [map_mul,map_neg,map_ofNat,map_sub,hs,hb] at k
  have xeq : s (G.x:F) = (G.x:F) := mul_left_cancel₀ (show (52:F) ≠ 0 by norm_num)
    (k.trans h.symm)
  exact DFunLike.congr_fun (G.ext s.toRingHom (RingHom.id F) xeq) w

theorem Ground.one_sign (s : F ≃ₐ[ℚ] F) (hs : ∀ w, s (G.σ w) = G.σ (s w)) :
    s (G.par.b:F) ≠ -(G.par.b:F) ∧ s (G.par.b:F) ≠ (G.par.a:F) ∧
    s (G.par.b:F) ≠ -(G.par.a:F) := by
  obtain ⟨ha,hb,_⟩ := G.invariants
  have k := congrArg s hb
  simp only [map_add, map_neg, map_ofNat, hs] at k
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simp only [h,map_neg] at k
    have hh : (634:F) = 0 := by linear_combination k + hb
    norm_num at hh
  · rw [h,ha] at k
    norm_num at k
  · simp only [h,map_neg] at k
    have hh : (395:F) = 0 := by linear_combination k + ha
    norm_num at hh

theorem Ground.cubes (T : Tower G.par K) :
    T.u^3 = 3*59333*T.u + 2*59333*algebraMap F K G.par.b ∧
    T.v^3 = 3*59333*T.v + 2*59333*algebraMap F K G.par.a := by
  have h := congrArg ((algebraMap F K).comp (algebraMap (𝓞 F) F)) G.par.pair
  simp only [map_add,map_pow,map_ofNat,RingHom.comp_apply] at h
  constructor
  · linear_combination (T.u + algebraMap F K G.par.b) * T.uu +
      (-algebraMap F K G.par.a) * T.uv + T.u * h
  · linear_combination (T.v + algebraMap F K G.par.a) * T.vv -
      algebraMap F K G.par.b * T.uv + T.v * h

theorem Ground.trivial (T : Tower G.par K) (f : K ≃ₐ[ℚ] K) : f = AlgEquiv.refl := by
  obtain ⟨s, hf, hs⟩ := G.over f
  have inj := (algebraMap F K).injective
  have nz : (2*59333:K) ≠ 0 := by norm_num
  obtain ⟨hu,hv⟩ := G.cubes T
  have he := congrArg f hu
  simp only [map_pow,map_add,map_mul,map_ofNat,hf] at he
  obtain ⟨n1,n2,n3⟩ := G.one_sign s hs
  rcases signed G T f s hf with h|h|h|h
  · rw [h] at he
    have hb : s (G.par.b:F) = (G.par.b:F) := by
      apply inj
      apply mul_left_cancel₀ nz
      linear_combination hu - he
    have allw (w : F) : f (algebraMap F K w) = algebraMap F K w := by
      rw [hf,G.fixB s hs hb]
    have ha : algebraMap F K G.par.a ≠ 0 := by
      apply (map_ne_zero_iff _ inj).2
      intro hz
      have k := G.invariants.1
      rw [hz] at k
      norm_num at k
    have h2 := congrArg f T.uu
    simp only [map_pow,map_mul,map_add,map_sub,map_ofNat,h,allw] at h2
    have h3 : f T.v = T.v := by
      apply mul_left_cancel₀ ha
      linear_combination h2 - T.uu
    apply AlgEquiv.ext
    intro w
    obtain ⟨⟨c,d,e⟩,rfl⟩ := T.lin.surjective w
    change f (T.lin (c,d,e)) = T.lin (c,d,e)
    simp only [T.app,map_add,map_mul,allw,h,h3]
  · exfalso
    apply n1
    apply inj
    rw [map_neg]
    apply mul_left_cancel₀ nz
    rw [h] at he
    linear_combination -he - hu
  · exfalso
    apply n2
    apply inj
    apply mul_left_cancel₀ nz
    rw [h] at he
    linear_combination hv - he
  · exfalso
    apply n3
    apply inj
    rw [map_neg]
    apply mul_left_cancel₀ nz
    rw [h] at he
    linear_combination -he - hv

end
end Sel
end

section
open NumberField
open scoped nonZeroDivisors
namespace Sel
noncomputable section
variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

theorem unit_span (x y : F) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (h : x*y=1) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap F K x) = (1 : FractionalIdeal (𝓞 K)⁰ K)^2 := by
  rw [one_pow]
  apply le_antisymm
  · apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, hx.algebraMap⟩,rfl⟩
  · rw [← FractionalIdeal.spanSingleton_one (S := (𝓞 K)⁰) (P := K)]
    apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
    apply (FractionalIdeal.mem_spanSingleton _).mpr
    refine ⟨⟨_, hy.algebraMap⟩,?_⟩
    change algebraMap F K y * algebraMap F K x = 1
    rw [mul_comm, ← map_mul, h, map_one]

end
end Sel
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282369.main) := by
  intro h
  obtain ⟨F,_,_,⟨G⟩⟩ := Sel.ground_exists
  obtain ⟨K,_,_,_,⟨T⟩⟩ := Sel.tower_exists G.par
  have i := G.αint
  have j := i.map G.σ
  have k := j.map G.σ
  have a := G.αnorm
  have b : G.α * (G.σ G.α * G.σ (G.σ G.α)) = 1 := by rw [← mul_assoc,a]
  have c : G.σ G.α * (G.α * G.σ (G.σ G.α)) = 1 := by rw [← mul_assoc,mul_comm (G.σ G.α),a]
  obtain ⟨w,hw⟩ := h K (Sel.totally G T) (G.trivial T)
    (algebraMap F K G.α) (algebraMap F K (G.σ G.α)) 1 1
    (fun φ => G.αpos (φ.comp (algebraMap F K)))
    (fun φ => G.αpos ((φ.comp (algebraMap F K)).comp G.σ.toRingHom))
    (Sel.unit_span _ _ i (j.mul k) b) (Sel.unit_span _ _ j (i.mul k) c)
    (Sel.iso G T)
  exact G.noRatioUp T w hw
