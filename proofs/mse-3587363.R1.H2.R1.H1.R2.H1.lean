import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @sturdy4days, @AlexZander-666

/-!
# The cubic branch of the large prime offset problem

The Eisenstein and Gauss sum argument below adapts @AlexZander-666's
Apache-2.0 proof in PR #182842, file
`proofs/mse-3587363.R1.H2.R1.H1.R1.H2.R1.H1.lean` on upstream main.
The branch here gives the residue of p modulo 9 directly. Primality excludes
zero, so the two remaining residues give p² = 1 modulo 9. Reduction of the
factorial equation modulo each smaller prime supplies the local cubes.
-/

-- Eisenstein arithmetic and Jacobi norm lemmas adapted from proofs/mo-425925.lean on main.
-- Source licensed under Apache-2.0.
/-
A cube modulo n! gives a cube modulo every prime q < p. The cubic Gauss sum at a
split q then relates the two evaluations of its Eisenstein prime factor modulo p.
Multiplicativity extends this equality to every nonzero Eisenstein integer of norm
less than p. A shortest vector represents each nonsingular slope by such an integer.
The resulting polynomial has more roots than its degree.
-/
namespace CubicOffset

open QuadraticAlgebra
open scoped BigOperators

abbrev E (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def changeRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    E R →+* E S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] lemma changeRing_re {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).re = f z.re := rfl

@[simp] lemma changeRing_im {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).im = f z.im := rfl

abbrev red (p : ℕ) : E ℤ →+* E (ZMod p) := changeRing (Int.castRingHom _)

lemma norm_formula {R : Type*} [CommRing R] (z : E R) :
    norm z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [norm_def]
  ring

lemma norm_nonneg (z : E ℤ) : 0 ≤ norm z := by
  rw [norm_formula]
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

lemma norm_same (z : E ℤ) : (norm z).natAbs = norm z := by
  exact Int.natAbs_of_nonneg (norm_nonneg z)

lemma self_mul_star {R : Type*} [CommRing R] (z : E R) :
    z * star z = QuadraticAlgebra.C (norm z) :=
  (algebraMap_norm_eq_mul_star z).symm

lemma changeRing_star {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : changeRing f (star z) = star (changeRing f z) := by
  ext <;> simp

lemma omega_sq {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 2 = ⟨-1, -1⟩ := by
  rw [pow_two, omega_mul_omega_eq_mk]

lemma omega_cube {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 3 = 1 := by
  rw [pow_succ, omega_sq]
  ext <;> simp

lemma root3_prime {R : Type*} [CommMonoid R] {r : R} (hc : r ^ 3 = 1)
    (hne : r ≠ 1) : IsPrimitiveRoot r 3 := by
  have h := orderOf_dvd_of_pow_eq_one hc
  rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
  · exact (hne (orderOf_eq_one_iff.mp h)).elim
  · exact h ▸ IsPrimitiveRoot.orderOf r

lemma omega_primitive : IsPrimitiveRoot (QuadraticAlgebra.omega : E ℤ) 3 :=
  root3_prime omega_cube (by
    intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num at this)

lemma cube_one_cases (z : E ℤ) (h : z ^ 3 = 1) :
    z = 1 ∨ z = QuadraticAlgebra.omega ∨ z = ⟨-1, -1⟩ := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) :=
    ⟨fun r hr => by nlinarith [sq_nonneg (r + 1 / 2)]⟩
  let f : E ℤ →+* E ℚ := changeRing (Int.castRingHom _)
  have hf : Function.Injective f := by
    intro x y hxy
    ext
    · have := congrArg QuadraticAlgebra.re hxy
      simp [f] at this
      exact this
    · have := congrArg QuadraticAlgebra.im hxy
      simp [f] at this
      exact this
  obtain ⟨i, hi, he⟩ := (omega_primitive.map_of_injective hf).eq_pow_of_pow_eq_one
    (show (f z) ^ 3 = 1 by rw [← map_pow, h, map_one])
  have hz := hf (by rw [map_pow, he] : f ((QuadraticAlgebra.omega : E ℤ) ^ i) = f z)
  interval_cases i
  · left
    simpa using hz.symm
  · right; left
    simpa using hz.symm
  · right; right
    simpa only [omega_sq] using hz.symm


lemma char_cube {F : Type*} [Field F] (χ : MulChar F (E ℤ)) (hc : χ ^ 3 = 1)
    {x : F} (hx : x ≠ 0) : χ x ^ 3 = 1 := by
  rw [← χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hc, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]


lemma star_cube_one (z : E ℤ) (h : z ^ 3 = 1) : star z * z = 1 := by
  rcases cube_one_cases z h with h | h | h
  all_goals
    subst z
    ext <;> norm_num

lemma jacobi_norm {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) (E ℤ))
    (hc : χ ^ 3 = 1) (hn : χ ≠ 1) : norm (jacobiSum χ χ) = (p : ℤ) := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) :=
    ⟨fun r hr => by nlinarith [sq_nonneg (r + 1 / 2)]⟩
  let f : E ℤ →+* E ℚ := changeRing (Int.castRingHom _)
  have hf : Function.Injective f := by
    intro x y hxy
    ext
    · have := congrArg QuadraticAlgebra.re hxy
      simpa [f] using this
    · have := congrArg QuadraticAlgebra.im hxy
      simpa [f] using this
  have hs : star χ = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply MulChar.ext
    intro u
    simp only [MulChar.mul_apply, MulChar.star_apply, MulChar.one_apply_coe]
    exact star_cube_one _ (char_cube χ hc (Units.ne_zero u))
  let ψ := χ.ringHomComp f
  have hp : ψ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hf).mpr hn
  have hp3 : ψ ^ 3 = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ringHomComp_apply, ← map_pow,
      char_cube χ hc (Units.ne_zero u), map_one]
  have hp2 : ψ * ψ ≠ 1 := by
    intro h
    apply hp
    simpa [pow_succ, pow_two, h] using hp3
  have hchar : ringChar (E ℚ) ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hchar hp hp hp2
  have hstar : star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    change (starRingEnd (E ℤ)) (jacobiSum χ χ) = _
    rw [← jacobiSum_ringHomComp χ χ (starRingEnd (E ℤ))]
    change jacobiSum (star χ) (star χ) = _
    rw [hs]
  have hJ : f (jacobiSum χ χ * star (jacobiSum χ χ)) = f (p : E ℤ) := by
    rw [hstar, map_mul, ← jacobiSum_ringHomComp χ χ f, ← jacobiSum_ringHomComp χ⁻¹ χ⁻¹ f,
      ← MulChar.ringHomComp_inv, map_natCast]
    simpa [ψ, ZMod.card] using H
  have hJ' := hf hJ
  rw [self_mul_star] at hJ'
  exact congrArg QuadraticAlgebra.re hJ'

/-- A split prime has a norm-p generator given by a cubic Jacobi sum. -/

def natNorm : E ℤ →* ℕ where
  toFun z := (norm z).natAbs
  map_one' := by simp
  map_mul' x y := by simp [Int.natAbs_mul]

@[simp] lemma coe_natNorm (z : E ℤ) : (natNorm z : ℤ) = norm z := norm_same z

lemma norm_red (p : ℕ) (z : E ℤ) :
    norm (red p z) = (natNorm z : ZMod p) := by
  rw [← Int.cast_natCast, coe_natNorm, norm_formula, norm_formula]
  simp

def evaluate {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0) : E ℤ →+* R where
  toFun z := (z.re : R) + z.im * r
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination -((x.im : R) * y.im) * hr

@[simp] lemma evaluate_apply {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr z = (z.re : R) + z.im * r := rfl

lemma conjugate_root {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0) :
    (-1 - r) ^ 2 + (-1 - r) + 1 = 0 := by
  linear_combination hr

lemma evaluate_star {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr (star z) = evaluate (-1 - r) (conjugate_root hr) z := by
  simp
  ring

lemma evaluate_mul_conj {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) :
    evaluate r hr z * evaluate (-1 - r) (conjugate_root hr) z = (natNorm z : R) := by
  rw [← evaluate_star hr z, ← map_mul, self_mul_star]
  change ((norm z : ℤ) : R) + ((0 : ℤ) : R) * r = _
  rw [Int.cast_zero, zero_mul, add_zero, ← coe_natNorm z, Int.cast_natCast]

lemma root_separated {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {r : ZMod p}
    (hr : r ^ 2 + r + 1 = 0) : r ≠ -1 - r := by
  intro he
  have hthree : (3 : ZMod p) = 0 := by linear_combination 4 * hr - (2 * r + 1) * he
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
  exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)

lemma root_of_norm_zero {p : ℕ} [Fact p.Prime] {α : E ℤ}
    (hα : red p α ≠ 0) (hd : p ∣ natNorm α) :
    ∃ (r : ZMod p) (hr : r ^ 2 + r + 1 = 0), evaluate r hr α = 0 := by
  let a : ZMod p := α.re
  let b : ZMod p := α.im
  have hnorm : a ^ 2 - a * b + b ^ 2 = 0 := by
    simpa only [norm_formula, changeRing_re, changeRing_im, Int.coe_castRingHom, a, b] using
      (norm_red p α).trans ((ZMod.natCast_eq_zero_iff _ _).2 hd)
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hnorm
    apply hα
    exact QuadraticAlgebra.ext (by simpa using ha) (by simpa using hb)
  let r := -a / b
  have hr : r ^ 2 + r + 1 = 0 := by
    dsimp [r]
    field_simp [hb]
    linear_combination hnorm
  refine ⟨r, hr, ?_⟩
  change a + b * (-a / b) = 0
  field_simp [hb]
  ring

lemma eval_conjugate_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {r : ZMod p} (hr : r ^ 2 + r + 1 = 0) {α : E ℤ}
    (hα : red p α ≠ 0) (he : evaluate r hr α = 0) :
    evaluate (-1 - r) (conjugate_root hr) α ≠ 0 := by
  intro he'
  simp only [evaluate_apply] at he he'
  have hb : (α.im : ZMod p) * (r - (-1 - r)) = 0 := by linear_combination he - he'
  have hbi : (α.im : ZMod p) = 0 :=
    (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr (root_separated hp3 hr))
  have hre : (α.re : ZMod p) = 0 := by simpa [hbi] using he
  exact hα (QuadraticAlgebra.ext (by simpa using hre) (by simpa using hbi))

/-- Vanishing at one root implies divisibility by the corresponding generator. -/
lemma divides_of_evaluate {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {r : ZMod p} (hr : r ^ 2 + r + 1 = 0)
    {α β : E ℤ} (hβ : norm β = (p : ℤ))
    (ha : evaluate r hr α = 0) (hb : evaluate r hr β = 0) : ∃ γ : E ℤ, α = β * γ := by
  let u := α * star β
  have hu : evaluate r hr u = 0 := by
    change evaluate r hr (α * star β) = 0
    rw [map_mul, ha, zero_mul]
  have hu' : evaluate (-1 - r) (conjugate_root hr) u = 0 := by
    simp only [u, map_mul, evaluate_star, show -1 - (-1 - r) = r by ring, hb, mul_zero]
  have hred : red p u = 0 := by
    by_contra h
    exact eval_conjugate_ne_zero hp3 hr h hu hu'
  have hre : (u.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re hred
  have him : (u.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im hred
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.re p).mp hre
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.im p).mp him
  let γ : E ℤ := ⟨a, b⟩
  have hγ : QuadraticAlgebra.C (p : ℤ) * γ = u := by
    rw [C_mul_eq_smul]
    ext <;> simp [γ, ha, hb]
  have H : QuadraticAlgebra.C (p : ℤ) * α = QuadraticAlgebra.C (p : ℤ) * (β * γ) := by
    calc
      _ = (β * star β) * α := by rw [self_mul_star, hβ]
      _ = β * u := by dsimp [u]; ring
      _ = _ := by rw [← hγ]; ring
  rw [C_mul_eq_smul, C_mul_eq_smul] at H
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨γ, QuadraticAlgebra.ext ?_ ?_⟩
  · have h := congrArg QuadraticAlgebra.re H
    simp only [re_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hp h
  · have h := congrArg QuadraticAlgebra.im H
    simp only [im_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hp h

section Reciprocity

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {K : Type*} [Field K] [CharP K p]

lemma gauss_fixed (χ : MulChar (ZMod q) K) (ψ : AddChar (ZMod q) K)
    (hc : χ ^ 3 = 1) (hs : p ^ 2 % 3 = 1) (hn : (p : ZMod q) ≠ 0)
    (hpow : ∃ u : ZMod q, u ^ 3 = p) :
    gaussSum χ ψ ^ (p ^ 2) = gaussSum χ ψ := by
  obtain ⟨u, hu⟩ := hpow
  have hun : u ≠ 0 := by contrapose! hn; simpa [hn] using hu.symm
  have hval : χ (p : ZMod q) = 1 := by
    rw [← hu, map_pow, ← χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hc,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hun)]
  have hchar : χ ^ (p ^ 2) = χ := by rw [pow_eq_pow_mod _ hc, hs, pow_one]
  have hh := gaussSum_mulShift χ ψ ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hn)).unit)
  simp only [IsUnit.unit_spec, map_pow, hval, one_pow, one_mul] at hh
  rw [pow_two, pow_mul, gaussSum_frob p, gaussSum_frob p, ← pow_mul, ← pow_mul,
    ← pow_two, hchar, AddChar.pow_mulShift, Nat.cast_pow]
  exact hh

/-- Frobenius squared fixes the Gauss sum when p is a cube modulo q. Its cube is q times the Jacobi sum. -/
lemma jacobi_good [IsAlgClosed K] {k : ℕ} {w : K} (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1)
    (hq : (q : K) ≠ 0) (hpq : (p : ZMod q) ≠ 0) (hs : p ^ 2 % 3 = 1)
    (hk : 3 * k + 1 = p ^ 2) (hcube : ∃ u : ZMod q, u ^ 3 = p)
    (χ : MulChar (ZMod q) (E ℤ)) (hχ : orderOf χ = 3) :
    evaluate w hw (jacobiSum χ χ) ^ k = evaluate w hw (star (jacobiSum χ χ)) ^ k := by
  let f := evaluate w hw
  let X := χ.ringHomComp f
  have hc : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hXc : X ^ 3 = 1 := by
    apply MulChar.ext
    intro u
    simp only [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact (map_pow f _ 3).symm.trans (by rw [char_cube χ hc (Units.ne_zero u), map_one])
  have hXn : X ≠ 1 := by
    intro he
    have he' : χ = 1 := by
      apply MulChar.ext
      intro u
      have h := congrArg (fun c : MulChar (ZMod q) K => c u) he
      rw [MulChar.one_apply_coe] at h
      change f (χ u) = 1 at h
      rcases cube_one_cases _ (char_cube χ hc (Units.ne_zero u)) with h₁ | h₁ | h₁
      · simpa using h₁
      · simp [h₁, f] at h
        exact (hw1 h).elim
      · simp [h₁, f] at h
        exfalso
        apply hw1
        have h2 : w ^ 2 = 1 := by linear_combination hw + h
        have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
        simpa [pow_succ, h2] using h3
    rw [he', orderOf_one] at hχ
    omega
  have ho : orderOf X = 3 := (root3_prime hXc hXn).eq_orderOf.symm
  have : NeZero (q : K) := ⟨hq⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K q
  let ψ := AddChar.zmodChar q hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root q hζ
  let G := gaussSum X ψ
  have fixed : G ^ (p ^ 2) = G := gauss_fixed X ψ hXc hs hpq hcube
  have hGn : G ≠ 0 := gaussSum_ne_zero_of_nontrivial (by simpa using hq) hXn hψ
  have hG : (G ^ 3) ^ k = 1 := by
    apply mul_right_cancel₀ hGn
    simpa only [← pow_mul, ← pow_succ, hk, one_mul] using fixed
  have hm : X (-1) = 1 := by
    have h2 : X (-1) ^ 2 = 1 := by rw [← map_pow]; simp
    have h3 : X (-1) ^ 3 = 1 := by
      rw [← X.pow_apply' (by decide : (3 : ℕ) ≠ 0), hXc, MulChar.one_apply (isUnit_one.neg)]
    simpa [pow_succ, h2] using h3
  have hcubic := gaussSum_pow_eq_prod_jacobiSum (χ := X) (by omega : 2 ≤ orderOf X) hψ
  rw [ho] at hcubic
  have cube : G ^ 3 = q * f (jacobiSum χ χ) := by
    simpa [G, hm, ZMod.card, show Finset.Ico 1 (3-1) = {1} by decide,
      X, jacobiSum_ringHomComp] using hcubic
  have hjn := jacobi_norm χ hc (fun he => by simp [he] at hχ)
  let a := f (jacobiSum χ χ)
  let b := f (star (jacobiSum χ χ))
  have hab : a * b = q := by
    change f _ * f _ = _
    rw [← map_mul, self_mul_star, hjn]
    simp [f, QuadraticAlgebra.C]
  have ha : a ≠ 0 := by intro hz; exact hq (by rw [← hab, hz, zero_mul])
  have hwc : w ^ 3 = 1 := by linear_combination (w-1)*hw
  have hfixa : a ^ (p ^ 2) = a := by
    change ((_:ℤ) + (_:ℤ) * w : K) ^ (p ^ 2) = _
    rw [← iterateFrobenius_def, map_add, map_mul, map_intCast, map_intCast,
      iterateFrobenius_def, pow_eq_pow_mod _ hwc, hs, pow_one]
    rfl
  have ha1 : (a ^ k) ^ 3 = 1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_mul, Nat.mul_comm k 3, ← pow_succ, hk, one_mul, hfixa]
  have hab1 : (a ^ k) ^ 2 * b ^ k = 1 := by
    rw [cube, ← hab, mul_pow, mul_pow] at hG
    linear_combination hG
  change a ^ k = b ^ k
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero k ha))
  linear_combination ha1 - hab1

end Reciprocity
section Descent

variable {K : Type*} [Field K] {w : K} {k : ℕ}

def Good (w : K) (hw : w ^ 2 + w + 1 = 0) (k : ℕ) (a : E ℤ) : Prop :=
  evaluate w hw a ^ k = evaluate w hw (star a) ^ k

lemma good_mul {hw : w ^ 2 + w + 1 = 0} {a b : E ℤ} (ha : Good w hw k a)
    (hb : Good w hw k b) : Good w hw k (a * b) := by
  simpa only [Good, star_mul, map_mul, mul_pow, mul_comm (evaluate w hw (star b) ^ k)]
    using congrArg₂ (· * ·) ha hb

lemma good_six {hw : w ^ 2 + w + 1 = 0} (hk : 6 ∣ k) {a : E ℤ}
    (h : a ^ 6 = (star a) ^ 6) : Good w hw k a := by
  obtain ⟨l, rfl⟩ := hk
  simp only [Good, pow_mul, ← map_pow, h]

lemma ramified_factor (a : E ℤ) (h : 3 ∣ natNorm a) :
    ∃ b : E ℤ, a = (⟨1, -1⟩ : E ℤ) * b := by
  have hN := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [← norm_red, norm_formula] at hN
  let r : ZMod 3 := a.re
  let s : ZMod 3 := a.im
  change r ^ 2 - r * s + s ^ 2 = 0 at hN
  have hsum : r + s = 0 := by
    have H : ∀ x y : ZMod 3, x ^ 2 - x*y + y^2 = 0 → x + y = 0 := by decide
    exact H _ _ hN
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a.re + a.im) 3).mp
    (by push_cast; exact hsum)
  refine ⟨⟨a.re - t, t⟩, ?_⟩
  ext <;> simp
  omega

lemma scalar_factor {q : ℕ} (a : E ℤ) (h : red q a = 0) :
    ∃ b : E ℤ, a = QuadraticAlgebra.C (q : ℤ) * b := by
  have hx : (a.re : ZMod q) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have hy : (a.im : ZMod q) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.re q).mp hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.im q).mp hy
  exact ⟨⟨x,y⟩, by ext <;> simp [hx, hy]⟩

lemma unit_six (a : E ℤ) (hu : natNorm a = 1) : a ^ 6 = (star a) ^ 6 := by
  obtain ⟨x,y⟩ := a
  have h := (coe_natNorm (⟨x,y⟩ : E ℤ)).symm
  rw [hu, norm_formula] at h
  change x ^ 2 - x*y + y^2 = 1 at h
  have X : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2*y-x)]
  have Y : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2*x-y)]
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  obtain ⟨xl, xu⟩ := hx
  obtain ⟨yl, yu⟩ := hy
  interval_cases x <;> interval_cases y <;> decide

lemma small_good {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hs : p ^ 2 % 3 = 1)
    (hk : 3*k+1 = p^2) (h6 : 6 ∣ k)
    (cubes : ∀ q : ℕ, q.Prime → q < p → ∃ u : ZMod q, u^3 = p)
    (a : E ℤ) (hn : 0 < natNorm a) (hlt : natNorm a < p) : Good w hw k a := by
  classical
  generalize he : natNorm a = n at hn hlt
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h1 : n = 1
    · exact good_six h6 (unit_six _ (he.trans h1))
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
    have hqp := (Nat.le_of_dvd hn hd).trans_lt hlt
    let : Fact q.Prime := ⟨hq⟩
    have recur (b c : E ℤ) (hfac : a = b * c) (hnorm : 1 < natNorm b)
        (hg : Good w hw k b) : Good w hw k a := by
      have hprod : natNorm b * natNorm c = n := by rw [← map_mul, ← hfac, he]
      have hpos : 0 < natNorm c := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hprod; omega
      have hsmall : natNorm c < n := hprod ▸ lt_mul_of_one_lt_left hpos hnorm
      exact hfac ▸ good_mul hg (ih (natNorm c) hsmall c rfl hpos (hsmall.trans hlt))
    by_cases hred : red q a = 0
    · obtain ⟨c, hc⟩ := scalar_factor _ hred
      apply recur _ _ hc
      · have H : norm (QuadraticAlgebra.C (q : ℤ) : E ℤ) = (q : ℤ)^2 := by
          rw [norm_formula]; simp
        have hN := coe_natNorm (QuadraticAlgebra.C (q : ℤ) : E ℤ)
        rw [H] at hN
        have : natNorm (QuadraticAlgebra.C (q : ℤ) : E ℤ) = q^2 := by exact_mod_cast hN
        rw [this]
        exact one_lt_pow₀ hq.one_lt (by decide)
      · rfl
    by_cases hq3 : q = 3
    · subst q
      obtain ⟨c, hc⟩ := ramified_factor _ (he ▸ hd)
      exact recur _ _ hc (by decide) (good_six h6 (by decide))
    obtain ⟨r, hr, har⟩ := root_of_norm_zero hred (he ▸ hd)
    have hrc : r ^ 3 = 1 := by linear_combination (r-1)*hr
    have hr1 : r ≠ 1 := by
      intro hr1
      have hz : (3 : ZMod q) = 0 := by rw [hr1] at hr; linear_combination hr
      exact hq3 (((Nat.dvd_prime Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp hz)).resolve_left hq.ne_one)
    have hd3 := (root3_prime hrc hr1).dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one
      (by intro hz; simp [hz] at hrc))
    obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod q) (by simpa using hd3)
      omega_primitive
    have hc : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
    let J := jacobiSum χ χ
    have hj : norm J = (q : ℤ) := jacobi_norm χ hc (fun he => by simp [he] at hχ)
    have hjn : natNorm J = q := by exact_mod_cast (coe_natNorm J).trans hj
    have hqK : (q : K) ≠ 0 := (NeZero.of_not_dvd K
      (fun h => hqp.not_ge (Nat.le_of_dvd hq.pos h)) : NeZero (q : K)).out
    have hpq : (p : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => hqp.ne (((Nat.dvd_prime (Fact.out : p.Prime)).mp h).resolve_left hq.ne_one)
    have hg : Good w hw k J := jacobi_good hw hw1 hqK hpq hs hk (cubes q hq hqp) χ hχ
    have H := evaluate_mul_conj hr J
    rw [hjn, ZMod.natCast_self] at H
    rcases mul_eq_zero.mp H with hJ | hJ
    · obtain ⟨c, hfac⟩ := divides_of_evaluate hq3 hr hj har hJ
      exact recur _ _ hfac (hjn ▸ hq.one_lt) hg
    · obtain ⟨c, hfac⟩ := divides_of_evaluate hq3 hr (β := star J) (by simpa using hj)
        har (by rw [evaluate_star]; exact hJ)
      apply recur _ _ hfac
      · simpa [natNorm] using (show 1 < natNorm J from hjn ▸ hq.one_lt)
      · simpa [Good] using hg.symm

end Descent
/-- A reduced basis of the lattice of slope t gives a vector of Eisenstein norm at most p. -/
lemma small_vector {p : ℕ} (hp : p.Prime) (t : ZMod p) :
    ∃ a : E ℤ, 0 < natNorm a ∧ natNorm a ≤ p ∧ (a.im : ZMod p) ≠ 0 ∧
      (a.re : ZMod p) = t * a.im := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let Q := fun (x y : ℤ) => x^2 - x*y + y^2
  have Qpos (x y : ℤ) : 0 ≤ Q x y := by dsimp [Q]; nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
  let basis := fun (x y u v : ℤ) =>
    x*v-y*u = p ∧ (x : ZMod p) = t * y ∧ (u : ZMod p) = t * v
  let sizes := fun (n : ℕ) => ∃ x y u v : ℤ, basis x y u v ∧ Q x y = n
  have init : ∃ n, sizes n := by
    refine ⟨p^2, (p : ℤ), 0, (t.val : ℤ), 1, ?_, ?_⟩
    · simp [basis]
    · simp [Q]
  obtain ⟨x, y, u, v, hb, hN⟩ := Nat.find_spec init
  obtain ⟨hd, hx, hu⟩ := hb
  let N : ℤ := Nat.find init
  have hNp : 0 < N := by
    by_contra! hz
    have h : Q x y = 0 := by change Q x y = N at hN; have := Qpos x y; omega
    dsimp [Q] at h
    have xy : x = 0 ∧ y = 0 := by constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    simp [xy.1, xy.2] at hd
    exact hp.ne_zero (by exact_mod_cast hd.symm)
  let D := 2*x*u - x*v - y*u + 2*y*v
  let s := (D+N)/(2*N)
  let U := u - s*x
  let V := v - s*y
  have hdet : x*V - y*U = p := by dsimp [U,V]; linear_combination hd
  have hUV : (U : ZMod p) = t * V := by
    dsimp [U,V]; push_cast
    linear_combination hu - (s : ZMod p)*hx
  have swapped : basis U V (-x) (-y) := by
    refine ⟨by linear_combination hdet, hUV, ?_⟩
    push_cast
    linear_combination -hx
  have hm := Nat.find_min' init (show sizes (Q U V).toNat from
    ⟨U,V,-x,-y,swapped, (Int.toNat_of_nonneg (Qpos U V)).symm⟩)
  have hleast : N ≤ Q U V := by
    change ((Nat.find init : ℕ) : ℤ) ≤ _
    omega
  have h₁ := Int.emod_nonneg (D+N) (by omega : 2*N ≠ 0)
  have h₂ := Int.emod_lt_of_pos (D+N) (by omega : 0 < 2*N)
  have h₃ := Int.emod_add_mul_ediv (D+N) (2*N)
  change (D+N) % (2*N) + 2*N*s = D+N at h₃
  let T := D - 2*N*s
  have hT : -N ≤ T ∧ T ≤ N := by dsimp [T]; omega
  have hTs : T^2 ≤ N^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT.2) (show 0 ≤ N+T by omega)]
  have hnew : T = 2*x*U-x*V-y*U+2*y*V := by
    dsimp [T,U,V,D]
    change Q x y = N at hN
    rw [← hN]
    dsimp [Q]
    ring
  have ident : 4 * N * Q U V = T^2 + 3 * (p:ℤ)^2 := by
    rw [hnew, ← hdet, ← show Q x y = N from hN]
    dsimp [Q]; ring
  have hle : N ≤ p := by nlinarith [mul_nonneg hNp.le (sub_nonneg.mpr hleast)]
  let a : E ℤ := ⟨x,y⟩
  have ha : (natNorm a : ℤ) = N := (coe_natNorm a).trans ((norm_formula a).trans hN)
  refine ⟨a, by omega, by omega, ?_, hx⟩
  change (y : ZMod p) ≠ 0
  intro hy
  obtain ⟨b, hby⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  obtain ⟨c, hcx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (by simp [hx,hy])
  have hfact : N = (p:ℤ)^2 * Q c b := by
    rw [← show Q x y = N from hN, hcx, hby]
    dsimp [Q]; ring
  have hpos : 1 ≤ Q c b := by
    have := Qpos c b
    by_contra! h
    have hz : Q c b = 0 := by omega
    rw [hz, mul_zero] at hfact; omega
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith [mul_nonneg (sq_nonneg (p:ℤ)) (sub_nonneg.mpr hpos),
    mul_nonneg (show 0 ≤ (p:ℤ)-2 by omega) (show 0 ≤ (p:ℤ) by omega)]
section Endgame

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

lemma all_slopes {k : ℕ} {w : K} (hw : w ^ 2 + w + 1 = 0)
    (good : ∀ a : E ℤ, 0 < natNorm a → natNorm a < p → Good w hw k a)
    (t : ZMod p) (hA : algebraMap (ZMod p) K t + w ≠ 0)
    (hB : algebraMap (ZMod p) K t + (-1-w) ≠ 0) :
    (algebraMap (ZMod p) K t + w) ^ k = (algebraMap (ZMod p) K t + (-1-w)) ^ k := by
  let ι := algebraMap (ZMod p) K
  obtain ⟨a, hpos, hle, hy, hx⟩ := small_vector (Fact.out : p.Prime) t
  have hx' := congrArg ι hx
  simp only [map_intCast, map_mul] at hx'
  have hy' : (a.im : K) ≠ 0 := by
    simpa only [map_intCast] using (show ι (a.im : ZMod p) ≠ 0 from (map_ne_zero ι).mpr hy)
  have h1 : evaluate w hw a = (a.im : K) * (ι t + w) := by
    rw [evaluate_apply, hx']; ring
  have h2 : evaluate (-1-w) (conjugate_root hw) a = (a.im : K) * (ι t + (-1-w)) := by
    rw [evaluate_apply, hx']; ring
  have hlt : natNorm a < p := hle.lt_of_ne (by
    intro hn
    have H := evaluate_mul_conj hw a
    rw [h1, h2, hn, ← map_natCast ι, ZMod.natCast_self, map_zero] at H
    exact (mul_ne_zero (mul_ne_zero hy' hA) (mul_ne_zero hy' hB)) H)
  have H := good a hpos hlt
  unfold Good at H
  rw [evaluate_star, h1, h2, mul_pow, mul_pow] at H
  exact mul_left_cancel₀ (pow_ne_zero _ hy') H

open Polynomial in
lemma unequal_slopes {d : ℕ} (hd : 0 < d) (hlt : d+2 < p) (w v : K) (hwv : w ≠ v)
    (same : ∀ t : ZMod p, algebraMap (ZMod p) K t + w ≠ 0 →
      algebraMap (ZMod p) K t + v ≠ 0 →
      (algebraMap (ZMod p) K t + w) ^ d = (algebraMap (ZMod p) K t + v) ^ d) : False := by
  let A : K[X] := X + Polynomial.C w
  let B : K[X] := X + Polynomial.C v
  let F := A * B * (A^d - B^d)
  have H : F = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (algebraMap (ZMod p) K).injective
    · intro t
      simp only [F, A, B, eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_C]
      by_cases h₁ : algebraMap (ZMod p) K t + w = 0
      · simp [h₁]
      by_cases h₂ : algebraMap (ZMod p) K t + v = 0
      · simp [h₂]
      rw [same t h₁ h₂, sub_self, mul_zero]
    · have h₁ := Polynomial.natDegree_mul_le (p := A*B) (q := A^d-B^d)
      have h₂ := Polynomial.natDegree_mul_le (p := A) (q := B)
      have h₃ := Polynomial.natDegree_sub_le (A^d) (B^d)
      simp only [A, B, natDegree_pow, natDegree_X_add_C, mul_one, max_self] at h₁ h₂ h₃
      simp only [F, A, B, ZMod.card]
      omega
  have hA : A ≠ 0 := (monic_X_add_C _).ne_zero
  have hB : B ≠ 0 := (monic_X_add_C _).ne_zero
  have h := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_ne_zero hA hB))
  have He := congrArg (Polynomial.eval (-w)) h
  simp [A, B, hd.ne'] at He
  exact (pow_ne_zero d (show -w + v ≠ 0 by intro H; exact hwv (by linear_combination -H))) He.symm

lemma contradiction [CharP K p] {k : ℕ} {w : K} (hp : 3 < p)
    (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hk : 3*k+1 = p^2)
    (good : ∀ a : E ℤ, 0 < natNorm a → natNorm a < p → Good w hw k a) : False := by
  let v := -1-w
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hv2 : w^2 = v := by dsimp [v]; linear_combination hw
  have hv3 : v^3 = 1 := by rw [← hv2, ← pow_mul, Nat.mul_comm, pow_mul, hw3, one_pow]
  have hvw : v^2 = w := by rw [← hv2]; calc
    _ = w^3*w := by ring
    _ = _ := by rw [hw3, one_mul]
  have hsep : w ≠ v := by
    intro he
    have he2 : w*w = w*1 := by simpa [pow_two, ← he] using hv2
    exact hw1 (mul_left_cancel₀ (by intro hz; simp [hz] at hw3) he2)
  let a := p/3
  have ha : p = 3*a + p%3 := by dsimp [a]; omega
  have hrem : p % 3 ≠ 0 := by
    intro hz
    have he := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero hz : 3 ∣ p)
    omega
  have base (t : ZMod p) : (algebraMap (ZMod p) K t)^p = algebraMap (ZMod p) K t := by
    rw [← map_pow, ZMod.pow_card]
  by_cases hc : p % 3 = 1
  · have hp' : p = 3*a+1 := by omega
    have hk' : k = p*a+a := by nlinarith only [hk, hp', congrArg (fun x : ℕ => x*p) hp']
    apply unequal_slopes (p := p) (d := a+a) (by omega) (by
      have hp5 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) Fact.out
      omega) w v hsep
    intro t ht hu
    have H := all_slopes hw good t ht hu
    change (_ + w)^k = (_ + v)^k at H
    have hwp : w^p = w := by rw [pow_eq_pow_mod _ hw3, hc, pow_one]
    have hvp : v^p = v := by rw [pow_eq_pow_mod _ hv3, hc, pow_one]
    simp only [hk', pow_add _ (p*a), pow_mul, add_pow_char _ _ p, base, hwp, hvp] at H
    simpa only [pow_add] using H
  · have hc' : p % 3 = 2 := by omega
    have hp' : p = 3*a+2 := by omega
    have hk' : k = p*a+(a+(a+1)) := by nlinarith only [hk, hp', congrArg (fun x : ℕ => x*p) hp']
    apply unequal_slopes (p := p) (d := a+1) (by omega) (by omega) w v hsep
    intro t ht hu
    have H := all_slopes hw good t ht hu
    change (_ + w)^k = (_ + v)^k at H
    have hwp : w^p = v := by rw [pow_eq_pow_mod _ hw3, hc', hv2]
    have hvp : v^p = w := by rw [pow_eq_pow_mod _ hv3, hc', hvw]
    simp only [hk', pow_add _ (p*a), pow_mul, add_pow_char _ _ p, base, hwp, hvp] at H
    let A := algebraMap (ZMod p) K t + w
    let B := algebraMap (ZMod p) K t + v
    change B^a * A^(a+(a+1)) = A^a * B^(a+(a+1)) at H
    rw [pow_add A, pow_add B] at H
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a ht) (pow_ne_zero a hu))
    linear_combination H

end Endgame
end CubicOffset

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R2.H1 := by
  intro p j b hp hlarge _ _ _ _ _ _ hres heq
  have hp3 : 3 < p := by omega
  have h9 : p ^ 2 % 9 = 1 := by
    have h3 : ¬ 3 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    rw [Nat.pow_mod]
    rcases hres with h | h | h
    · omega
    · rw [h]
    · rw [h]
  have localCube (q : ℕ) (hq : q.Prime) (hlt : q < p) : ∃ u : ZMod q, u ^ 3 = p := by
    have hd : q ∣ (p+j).factorial := Nat.dvd_factorial hq.pos (by omega)
    have he := congrArg (fun n : ℕ => (n : ZMod q)) heq.symm
    push_cast at he
    exact ⟨b, by simpa [(ZMod.natCast_eq_zero_iff _ _).mpr hd] using he⟩
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have : NeZero (3 : ZMod p) := ⟨fun h => hp3.not_ge
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 3
  have hw1 := hw.ne_one (by decide : 1 < 3)
  have hroot : w^2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1) = 0 by
      linear_combination hw.pow_eq_one)).resolve_left (sub_ne_zero.mpr hw1)
  obtain ⟨s, hs⟩ := (hp.odd_of_ne_two (by omega)).pow (n := 2)
  let k := (p^2-1)/3
  have hk : 3*k+1 = p^2 := by dsimp [k]; omega
  have h6 : 6 ∣ k := by dsimp [k]; omega
  exact CubicOffset.contradiction (p := p) hp3 hroot hw1 hk
    (CubicOffset.small_good hroot hw1 (by omega) hk h6 localCube)
