import OMAReductions.R_mo_512692_R1

namespace OMA.P512692

open OMA.S_mo_512692 Polynomial

section Alg

variable {K L : Type*} [Field K] [Field L]

lemma ev6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) : evalForm ι f x z =
    ι (f 0) * z ^ 6 + ι (f 1) * x * z ^ 5 + ι (f 2) * x ^ 2 * z ^ 4 + ι (f 3) * x ^ 3 * z ^ 3 +
      ι (f 4) * x ^ 4 * z ^ 2 + ι (f 5) * x ^ 5 * z + ι (f 6) * x ^ 6 := by
  simp [evalForm, Fin.sum_univ_succ]
  ring

lemma dX6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) : derivativeX ι f x z =
    ι (f 1) * z ^ 5 + 2 * ι (f 2) * x * z ^ 4 + 3 * ι (f 3) * x ^ 2 * z ^ 3 +
      4 * ι (f 4) * x ^ 3 * z ^ 2 + 5 * ι (f 5) * x ^ 4 * z + 6 * ι (f 6) * x ^ 5 := by
  simp [derivativeX, Fin.sum_univ_succ]
  ring

lemma dZ6 (ι : K →+* L) (f : BinaryForm K 6) (x z : L) : derivativeZ ι f x z =
    6 * ι (f 0) * z ^ 5 + 5 * ι (f 1) * x * z ^ 4 + 4 * ι (f 2) * x ^ 2 * z ^ 3 +
      3 * ι (f 3) * x ^ 3 * z ^ 2 + 2 * ι (f 4) * x ^ 4 * z + ι (f 5) * x ^ 5 := by
  simp [derivativeZ, Fin.sum_univ_succ]
  ring

lemma ev3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) : evalForm ι f x z =
    ι (f 0) * z ^ 3 + ι (f 1) * x * z ^ 2 + ι (f 2) * x ^ 2 * z + ι (f 3) * x ^ 3 := by
  simp [evalForm, Fin.sum_univ_succ]
  ring

lemma dX3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) : derivativeX ι f x z =
    ι (f 1) * z ^ 2 + 2 * ι (f 2) * x * z + 3 * ι (f 3) * x ^ 2 := by
  simp [derivativeX, Fin.sum_univ_succ]
  ring

lemma dZ3 (ι : K →+* L) (f : BinaryForm K 3) (x z : L) : derivativeZ ι f x z =
    3 * ι (f 0) * z ^ 2 + 2 * ι (f 1) * x * z + ι (f 2) * x ^ 2 := by
  simp [derivativeZ, Fin.sum_univ_succ]
  ring

lemma ev_zero3 (ι : K →+* L) (x z : L) : evalForm ι (0 : BinaryForm K 3) x z = 0 := by
  simp [evalForm]

lemma dX_zero3 (ι : K →+* L) (x z : L) : derivativeX ι (0 : BinaryForm K 3) x z = 0 := by
  simp [derivativeX]

lemma dZ_zero3 (ι : K →+* L) (x z : L) : derivativeZ ι (0 : BinaryForm K 3) x z = 0 := by
  simp [derivativeZ]

lemma ev_hom (ι : K →+* L) (f : BinaryForm K 6) (t x z : L) :
    evalForm ι f (t * x) (t * z) = t ^ 6 * evalForm ι f x z := by
  rw [ev6, ev6]; ring

lemma dX_hom (ι : K →+* L) (f : BinaryForm K 6) (t x z : L) :
    derivativeX ι f (t * x) (t * z) = t ^ 5 * derivativeX ι f x z := by
  rw [dX6, dX6]; ring

lemma dZ_hom (ι : K →+* L) (f : BinaryForm K 6) (t x z : L) :
    derivativeZ ι f (t * x) (t * z) = t ^ 5 * derivativeZ ι f x z := by
  rw [dZ6, dZ6]; ring

lemma euler (ι : K →+* L) (f : BinaryForm K 6) (x z : L) :
    6 * evalForm ι f x z = x * derivativeX ι f x z + z * derivativeZ ι f x z := by
  rw [ev6, dX6, dZ6]; ring

/-- completing the square with shift r -/
def sqf (r : BinaryForm K 3) (f : BinaryForm K 6) : BinaryForm K 6 :=
  ![f 0 + r 0 ^ 2, f 1 + 2 * r 0 * r 1, f 2 + 2 * r 0 * r 2 + r 1 ^ 2,
    f 3 + 2 * r 0 * r 3 + 2 * r 1 * r 2, f 4 + 2 * r 1 * r 3 + r 2 ^ 2, f 5 + 2 * r 2 * r 3,
    f 6 + r 3 ^ 2]

lemma ev_sqf (ι : K →+* L) (r : BinaryForm K 3) (f : BinaryForm K 6) (x z : L) :
    evalForm ι (sqf r f) x z = evalForm ι f x z + evalForm ι r x z ^ 2 := by
  rw [ev6, ev6, ev3]; simp [sqf, map_ofNat]; ring

lemma dX_sqf (ι : K →+* L) (r : BinaryForm K 3) (f : BinaryForm K 6) (x z : L) :
    derivativeX ι (sqf r f) x z =
      derivativeX ι f x z + 2 * evalForm ι r x z * derivativeX ι r x z := by
  rw [dX6, dX6, ev3, dX3]; simp [sqf, map_ofNat]; ring

lemma dZ_sqf (ι : K →+* L) (r : BinaryForm K 3) (f : BinaryForm K 6) (x z : L) :
    derivativeZ ι (sqf r f) x z =
      derivativeZ ι f x z + 2 * evalForm ι r x z * derivativeZ ι r x z := by
  rw [dZ6, dZ6, ev3, dZ3]; simp [sqf, map_ofNat]; ring

lemma ev_two (ι : K →+* L) (h r : BinaryForm K 3) (hr : ∀ i, h i = 2 * r i) (x z : L) :
    evalForm ι h x z = 2 * evalForm ι r x z := by
  rw [ev3, ev3]; simp [hr, map_ofNat]; ring

lemma dX_two (ι : K →+* L) (h r : BinaryForm K 3) (hr : ∀ i, h i = 2 * r i) (x z : L) :
    derivativeX ι h x z = 2 * derivativeX ι r x z := by
  rw [dX3, dX3]; simp [hr, map_ofNat]; ring

lemma dZ_two (ι : K →+* L) (h r : BinaryForm K 3) (hr : ∀ i, h i = 2 * r i) (x z : L) :
    derivativeZ ι h x z = 2 * derivativeZ ι r x z := by
  rw [dZ3, dZ3]; simp [hr, map_ofNat]; ring

/-- the form v ↦ u^2 g(A v) -/
def tr (g : BinaryForm K 6) (a b c d u : K) : BinaryForm K 6 :=
  ![u ^ 2 * (g 0 * (d ^ 6) + g 1 * (b * d ^ 5) + g 2 * (b ^ 2 * d ^ 4) + g 3 * (b ^ 3 * d ^ 3) + g 4 * (b ^ 4 * d ^ 2) + g 5 * (b ^ 5 * d) + g 6 * (b ^ 6)),
    u ^ 2 * (g 0 * (6 * c * d ^ 5) + g 1 * (5 * b * c * d ^ 4 + a * d ^ 5) + g 2 * (4 * b ^ 2 * c * d ^ 3 + 2 * a * b * d ^ 4) + g 3 * (3 * b ^ 3 * c * d ^ 2 + 3 * a * b ^ 2 * d ^ 3) + g 4 * (2 * b ^ 4 * c * d + 4 * a * b ^ 3 * d ^ 2) + g 5 * (b ^ 5 * c + 5 * a * b ^ 4 * d) + g 6 * (6 * a * b ^ 5)),
    u ^ 2 * (g 0 * (15 * c ^ 2 * d ^ 4) + g 1 * (10 * b * c ^ 2 * d ^ 3 + 5 * a * c * d ^ 4) + g 2 * (6 * b ^ 2 * c ^ 2 * d ^ 2 + 8 * a * b * c * d ^ 3 + a ^ 2 * d ^ 4) + g 3 * (3 * b ^ 3 * c ^ 2 * d + 9 * a * b ^ 2 * c * d ^ 2 + 3 * a ^ 2 * b * d ^ 3) + g 4 * (b ^ 4 * c ^ 2 + 8 * a * b ^ 3 * c * d + 6 * a ^ 2 * b ^ 2 * d ^ 2) + g 5 * (5 * a * b ^ 4 * c + 10 * a ^ 2 * b ^ 3 * d) + g 6 * (15 * a ^ 2 * b ^ 4)),
    u ^ 2 * (g 0 * (20 * c ^ 3 * d ^ 3) + g 1 * (10 * b * c ^ 3 * d ^ 2 + 10 * a * c ^ 2 * d ^ 3) + g 2 * (4 * b ^ 2 * c ^ 3 * d + 12 * a * b * c ^ 2 * d ^ 2 + 4 * a ^ 2 * c * d ^ 3) + g 3 * (b ^ 3 * c ^ 3 + 9 * a * b ^ 2 * c ^ 2 * d + 9 * a ^ 2 * b * c * d ^ 2 + a ^ 3 * d ^ 3) + g 4 * (4 * a * b ^ 3 * c ^ 2 + 12 * a ^ 2 * b ^ 2 * c * d + 4 * a ^ 3 * b * d ^ 2) + g 5 * (10 * a ^ 2 * b ^ 3 * c + 10 * a ^ 3 * b ^ 2 * d) + g 6 * (20 * a ^ 3 * b ^ 3)),
    u ^ 2 * (g 0 * (15 * c ^ 4 * d ^ 2) + g 1 * (5 * b * c ^ 4 * d + 10 * a * c ^ 3 * d ^ 2) + g 2 * (b ^ 2 * c ^ 4 + 8 * a * b * c ^ 3 * d + 6 * a ^ 2 * c ^ 2 * d ^ 2) + g 3 * (3 * a * b ^ 2 * c ^ 3 + 9 * a ^ 2 * b * c ^ 2 * d + 3 * a ^ 3 * c * d ^ 2) + g 4 * (6 * a ^ 2 * b ^ 2 * c ^ 2 + 8 * a ^ 3 * b * c * d + a ^ 4 * d ^ 2) + g 5 * (10 * a ^ 3 * b ^ 2 * c + 5 * a ^ 4 * b * d) + g 6 * (15 * a ^ 4 * b ^ 2)),
    u ^ 2 * (g 0 * (6 * c ^ 5 * d) + g 1 * (b * c ^ 5 + 5 * a * c ^ 4 * d) + g 2 * (2 * a * b * c ^ 4 + 4 * a ^ 2 * c ^ 3 * d) + g 3 * (3 * a ^ 2 * b * c ^ 3 + 3 * a ^ 3 * c ^ 2 * d) + g 4 * (4 * a ^ 3 * b * c ^ 2 + 2 * a ^ 4 * c * d) + g 5 * (5 * a ^ 4 * b * c + a ^ 5 * d) + g 6 * (6 * a ^ 5 * b)),
    u ^ 2 * (g 0 * (c ^ 6) + g 1 * (a * c ^ 5) + g 2 * (a ^ 2 * c ^ 4) + g 3 * (a ^ 3 * c ^ 3) + g 4 * (a ^ 4 * c ^ 2) + g 5 * (a ^ 5 * c) + g 6 * (a ^ 6))]

lemma ev_tr (ι : K →+* L) (g : BinaryForm K 6) (a b c d u : K) (x z : L) :
    evalForm ι (tr g a b c d u) x z =
      ι u ^ 2 * evalForm ι g (ι a * x + ι b * z) (ι c * x + ι d * z) := by
  rw [ev6, ev6]; simp [tr, map_ofNat]; ring

lemma dX_tr (ι : K →+* L) (g : BinaryForm K 6) (a b c d u : K) (x z : L) :
    derivativeX ι (tr g a b c d u) x z =
      ι u ^ 2 * (ι a * derivativeX ι g (ι a * x + ι b * z) (ι c * x + ι d * z) +
        ι c * derivativeZ ι g (ι a * x + ι b * z) (ι c * x + ι d * z)) := by
  rw [dX6, dX6, dZ6]; simp [tr, map_ofNat]; ring

lemma dZ_tr (ι : K →+* L) (g : BinaryForm K 6) (a b c d u : K) (x z : L) :
    derivativeZ ι (tr g a b c d u) x z =
      ι u ^ 2 * (ι b * derivativeX ι g (ι a * x + ι b * z) (ι c * x + ι d * z) +
        ι d * derivativeZ ι g (ι a * x + ι b * z) (ι c * x + ι d * z)) := by
  rw [dZ6, dX6, dZ6]; simp [tr, map_ofNat]; ring

end Alg

section Smooth

variable {K : Type*} [Field K]

def NS (f : BinaryForm K 6) : Prop :=
  ∀ x z : AlgebraicClosure K, (x ≠ 0 ∨ z ≠ 0) →
    evalForm (algebraMap K (AlgebraicClosure K)) f x z = 0 →
    derivativeX (algebraMap K (AlgebraicClosure K)) f x z = 0 →
    derivativeZ (algebraMap K (AlgebraicClosure K)) f x z ≠ 0

lemma two_ne (h2 : (2 : K) ≠ 0) : (2 : AlgebraicClosure K) ≠ 0 := by
  intro h
  apply h2
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_ofNat, map_zero]
  exact h

lemma ns_of_smooth (f : BinaryForm K 6) (hs : IsSmooth (⟨0, f⟩ : Model K)) : NS f := by
  intro x z hxz he hX hZ
  have hs' := hs
  simp only [IsSmooth, equation, ev_zero3, dX_zero3, dZ_zero3] at hs'
  obtain ⟨c1, c2⟩ := hs'
  by_cases hz : z = 0
  · subst hz
    have hx : x ≠ 0 := by tauto
    have e1 := ev_hom (algebraMap K (AlgebraicClosure K)) f x⁻¹ x 0
    have e2 := dZ_hom (algebraMap K (AlgebraicClosure K)) f x⁻¹ x 0
    simp only [inv_mul_cancel₀ hx, mul_zero, he, hZ] at e1 e2
    have := c2 0 0 (by simp [e1])
    simp [e2] at this
  · have e1 := ev_hom (algebraMap K (AlgebraicClosure K)) f z⁻¹ x z
    have e2 := dX_hom (algebraMap K (AlgebraicClosure K)) f z⁻¹ x z
    simp only [inv_mul_cancel₀ hz, he, hX, mul_zero] at e1 e2
    have := c1 (z⁻¹ * x) 0 (by simp [e1])
    simp [e2] at this

lemma smooth_of_ns (h2 : (2 : K) ≠ 0) (f : BinaryForm K 6) (hn : NS f) :
    IsSmooth (⟨0, f⟩ : Model K) := by
  have h2' := two_ne h2
  simp only [IsSmooth, equation, ev_zero3, dX_zero3, dZ_zero3]
  constructor
  · intro x y hy
    rw [← not_and_or]
    rintro ⟨hy0, hX⟩
    have hy' : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using hy0
      exact (mul_eq_zero.mp this).resolve_left h2'
    subst hy'
    have hF : evalForm (algebraMap K (AlgebraicClosure K)) f x 1 = 0 := by simpa using hy
    have hX' : derivativeX (algebraMap K (AlgebraicClosure K)) f x 1 = 0 := by simpa using hX
    have hZ : derivativeZ (algebraMap K (AlgebraicClosure K)) f x 1 = 0 := by
      have := euler (algebraMap K (AlgebraicClosure K)) f x 1
      rw [hF, hX'] at this
      linear_combination -this
    exact hn x 1 (Or.inr one_ne_zero) hF hX' hZ
  · intro z y hy
    rw [← not_and_or]
    rintro ⟨hy0, hZ⟩
    have hy' : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using hy0
      exact (mul_eq_zero.mp this).resolve_left h2'
    subst hy'
    have hF : evalForm (algebraMap K (AlgebraicClosure K)) f 1 z = 0 := by simpa using hy
    have hZ' : derivativeZ (algebraMap K (AlgebraicClosure K)) f 1 z = 0 := by simpa using hZ
    have hX : derivativeX (algebraMap K (AlgebraicClosure K)) f 1 z = 0 := by
      have := euler (algebraMap K (AlgebraicClosure K)) f 1 z
      rw [hF, hZ'] at this
      linear_combination -this
    exact hn 1 z (Or.inl one_ne_zero) hF hX hZ'

lemma smooth_sq (h2 : (2 : K) ≠ 0) (M : Model K) (r : BinaryForm K 3)
    (hr : ∀ i, M.h i = 2 * r i) (hs : IsSmooth M) : IsSmooth (⟨0, sqf r M.f⟩ : Model K) := by
  have h2' := two_ne h2
  obtain ⟨c1, c2⟩ := hs
  simp only [IsSmooth, equation, ev_zero3, dX_zero3, dZ_zero3]
  constructor
  · intro x y hy
    rw [← not_and_or]
    rintro ⟨hy0, hX⟩
    have hy' : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using hy0
      exact (mul_eq_zero.mp this).resolve_left h2'
    subst hy'
    have hG : evalForm (algebraMap K (AlgebraicClosure K)) (sqf r M.f) x 1 = 0 := by
      simpa using hy
    have hGX : derivativeX (algebraMap K (AlgebraicClosure K)) (sqf r M.f) x 1 = 0 := by
      simpa using hX
    rw [ev_sqf] at hG
    rw [dX_sqf] at hGX
    have := c1 x (-(evalForm (algebraMap K (AlgebraicClosure K)) r x 1)) (by
      simp only [equation, ev_two _ _ _ hr]; linear_combination -hG)
    rw [ev_two _ _ _ hr, dX_two _ _ _ hr] at this
    rcases this with h | h
    · exact h (by ring)
    · exact h (by linear_combination -hGX)
  · intro z y hy
    rw [← not_and_or]
    rintro ⟨hy0, hZ⟩
    have hy' : y = 0 := by
      have : (2 : AlgebraicClosure K) * y = 0 := by simpa using hy0
      exact (mul_eq_zero.mp this).resolve_left h2'
    subst hy'
    have hG : evalForm (algebraMap K (AlgebraicClosure K)) (sqf r M.f) 1 z = 0 := by
      simpa using hy
    have hGZ : derivativeZ (algebraMap K (AlgebraicClosure K)) (sqf r M.f) 1 z = 0 := by
      simpa using hZ
    rw [ev_sqf] at hG
    rw [dZ_sqf] at hGZ
    have := c2 z (-(evalForm (algebraMap K (AlgebraicClosure K)) r 1 z)) (by
      simp only [equation, ev_two _ _ _ hr]; linear_combination -hG)
    rw [ev_two _ _ _ hr, dZ_two _ _ _ hr] at this
    rcases this with h | h
    · exact h (by ring)
    · exact h (by linear_combination -hGZ)

lemma iso_sq (M : Model K) (r : BinaryForm K 3) (hr : ∀ i, M.h i = 2 * r i) :
    Isomorphic M ⟨0, sqf r M.f⟩ := by
  refine ⟨1, 0, 0, 1, 1, by simp, one_ne_zero, r, fun x z => ?_⟩
  dsimp only
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, ev_zero3, ev_sqf,
    ev_two _ _ _ hr]
  constructor <;> ring

lemma eq_sq {L : Type*} [Field L] (ι : K →+* L) (M : Model K) (r : BinaryForm K 3)
    (hr : ∀ i, M.h i = 2 * r i) (x z y : L) :
    equation ι (⟨0, sqf r M.f⟩ : Model K) x z (y + evalForm ι r x z) = equation ι M x z y := by
  simp only [equation, ev_zero3, ev_sqf, ev_two _ _ _ hr]; ring

lemma pc_sq {L : Type*} [Field L] [Fintype L] (ι : K →+* L) (M : Model K) (r : BinaryForm K 3)
    (hr : ∀ i, M.h i = 2 * r i) : pointCount ι M = pointCount ι ⟨0, sqf r M.f⟩ := by
  have hf : ∀ x z, Nat.card {y : L // equation ι M x z y = 0} =
      Nat.card {y : L // equation ι (⟨0, sqf r M.f⟩ : Model K) x z y = 0} := by
    intro x z
    apply Nat.card_congr
    exact (Equiv.addRight (evalForm ι r x z)).subtypeEquiv (fun y => by
      rw [Equiv.coe_addRight, eq_sq ι M r hr])
  simp only [pointCount, hf]

lemma weil_sq {L : Type*} [Field L] [Fintype K] [Fintype L] (ι : K →+* L) (a b : ℤ)
    (M : Model K) (r : BinaryForm K 3) (hr : ∀ i, M.h i = 2 * r i)
    (hw : HasWeilCoefficients ι a b M) : HasWeilCoefficients ι a b ⟨0, sqf r M.f⟩ := by
  unfold HasWeilCoefficients at *
  rw [← pc_sq ι M r hr, ← pc_sq (RingHom.id K) M r hr]
  exact hw

lemma ns_tr (g : BinaryForm K 6) (a b c d u : K) (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0)
    (hn : NS g) : NS (tr g a b c d u) := by
  intro x z hxz he hX hZ
  rw [ev_tr] at he
  rw [dX_tr] at hX
  rw [dZ_tr] at hZ
  have hu' : (algebraMap K (AlgebraicClosure K)) u ^ 2 ≠ 0 :=
    pow_ne_zero _ ((_root_.map_ne_zero _).mpr hu)
  have hdet' : (algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d -
      (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (_root_.map_ne_zero _).mpr hdet
  have h1 := (mul_eq_zero.mp he).resolve_left hu'
  have h2 := (mul_eq_zero.mp hX).resolve_left hu'
  have h3 := (mul_eq_zero.mp hZ).resolve_left hu'
  refine hn _ _ ?_ h1 ?_ ?_
  · by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hx : x = 0 := by
      have : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d -
        (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * x = 0 := by
        linear_combination (algebraMap K (AlgebraicClosure K)) d * hc1 -
          (algebraMap K (AlgebraicClosure K)) b * hc2
      exact (mul_eq_zero.mp this).resolve_left hdet'
    have hz : z = 0 := by
      have : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d -
        (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * z = 0 := by
        linear_combination (algebraMap K (AlgebraicClosure K)) a * hc2 -
          (algebraMap K (AlgebraicClosure K)) c * hc1
      exact (mul_eq_zero.mp this).resolve_left hdet'
    tauto
  · refine (mul_eq_zero.mp ?_).resolve_left hdet'
    linear_combination (algebraMap K (AlgebraicClosure K)) d * h2 -
      (algebraMap K (AlgebraicClosure K)) c * h3
  · refine (mul_eq_zero.mp ?_).resolve_left hdet'
    linear_combination (algebraMap K (AlgebraicClosure K)) a * h3 -
      (algebraMap K (AlgebraicClosure K)) b * h2

lemma iso_tr (g : BinaryForm K 6) (a b c d u : K) (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0) :
    Isomorphic ⟨0, tr g a b c d u⟩ ⟨0, g⟩ := by
  refine ⟨a, b, c, d, u⁻¹, hdet, inv_ne_zero hu, 0, fun x z => ?_⟩
  dsimp only
  have hu' : (algebraMap K (AlgebraicClosure K)) u ≠ 0 := (_root_.map_ne_zero _).mpr hu
  simp only [ev_zero3, ev_tr, map_inv₀]
  constructor
  · ring
  · field_simp
    ring

end Smooth

section Char

variable {K L : Type*} [Field K] [Field L] [Fintype L]

lemma qc_eq [DecidableEq L] (a : L) : quadraticCharacter L a = quadraticChar L a := by
  rw [quadraticChar_apply]
  have hs : (∃ x : L, x ^ 2 = a) ↔ IsSquare a := by
    simp only [IsSquare, ← pow_two, eq_comm]
  simp only [quadraticCharacter, quadraticCharFun, hs]

lemma csum [DecidableEq L] (ι : K →+* L) (f : BinaryForm K 6) :
    ((Fintype.card L : ℤ) - 1) * characterSum ι f =
      ∑ x : L, ∑ z : L, quadraticChar L (evalForm ι f x z) := by
  have hq : ((Fintype.card L - 1 : ℕ) : ℤ) = (Fintype.card L : ℤ) - 1 := by
    have := Fintype.card_pos (α := L); omega
  rw [Finset.sum_comm, Fintype.sum_eq_add_sum_compl (0 : L)]
  have hz0 : ∑ x : L, quadraticChar L (evalForm ι f x 0) =
      ((Fintype.card L : ℤ) - 1) * quadraticChar L (evalForm ι f 1 0) := by
    rw [Fintype.sum_eq_add_sum_compl (0 : L)]
    have h00 : evalForm ι f 0 0 = 0 := by rw [ev6]; ring
    rw [h00, quadraticChar_zero, zero_add]
    have : ∀ x ∈ ({0}ᶜ : Finset L), quadraticChar L (evalForm ι f x 0) =
        quadraticChar L (evalForm ι f 1 0) := by
      intro x hx
      have hx' : x ≠ 0 := by simpa using hx
      have e := ev_hom ι f x 1 0
      simp only [mul_one, mul_zero] at e
      rw [e, show x ^ 6 = (x ^ 3) ^ 2 by ring, map_mul, quadraticChar_sq_one' (pow_ne_zero 3 hx'),
        one_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
      nsmul_eq_mul, hq]
  have hz1 : ∀ z ∈ ({0}ᶜ : Finset L), ∑ x : L, quadraticChar L (evalForm ι f x z) =
      ∑ x : L, quadraticChar L (evalForm ι f x 1) := by
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz
    have : ∀ x, quadraticChar L (evalForm ι f x z) = quadraticChar L (evalForm ι f (x / z) 1) := by
      intro x
      have e := ev_hom ι f z (x / z) 1
      have hxz : z * (x / z) = x := by field_simp
      rw [hxz, mul_one] at e
      rw [e, show z ^ 6 = (z ^ 3) ^ 2 by ring, map_mul, quadraticChar_sq_one' (pow_ne_zero 3 hz'),
        one_mul]
    simp only [this]
    exact Fintype.sum_bijective (fun x => x / z) (Equiv.divRight₀ z hz').bijective _ _
      (fun x => rfl)
  rw [hz0, Finset.sum_congr rfl hz1, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    nsmul_eq_mul, hq]
  simp only [characterSum, qc_eq]
  ring

lemma csum_tr [DecidableEq L] (ι : K →+* L) (g : BinaryForm K 6) (a b c d u : K)
    (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0) :
    ∑ x : L, ∑ z : L, quadraticChar L (evalForm ι (tr g a b c d u) x z) =
      ∑ x : L, ∑ z : L, quadraticChar L (evalForm ι g x z) := by
  have hu' : ι u ≠ 0 := (_root_.map_ne_zero ι).mpr hu
  have hdet' : ι a * ι d - ι b * ι c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (_root_.map_ne_zero ι).mpr hdet
  simp only [ev_tr, map_mul, quadraticChar_sq_one' hu', one_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun v : L × L => (ι a * v.1 + ι b * v.2, ι c * v.1 + ι d * v.2))
    ?_ _ _ (fun v => rfl)
  rw [← Finite.injective_iff_bijective]
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hx : x = x' := by
    have : (ι a * ι d - ι b * ι c) * (x - x') = 0 := by linear_combination ι d * h1 - ι b * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet')
  have hz : z = z' := by
    have : (ι a * ι d - ι b * ι c) * (z - z') = 0 := by linear_combination ι a * h2 - ι c * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet')
  rw [hx, hz]

lemma cs_tr (ι : K →+* L) (g : BinaryForm K 6) (a b c d u : K)
    (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0) :
    characterSum ι (tr g a b c d u) = characterSum ι g := by
  classical
  have hq : ((Fintype.card L : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := L); omega
  apply mul_left_cancel₀ hq
  rw [csum, csum, csum_tr ι g a b c d u hdet hu]

end Char

lemma weil_tr {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {L : Type} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (a₁ a₂ : ℤ) (g : BinaryForm (ZMod p) 6) (a b c d u : ZMod p)
    (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0) (hw : HasWeilCoefficients ι a₁ a₂ ⟨0, g⟩) :
    HasWeilCoefficients ι a₁ a₂ ⟨0, tr g a b c d u⟩ := by
  have : CharP L p := charP_of_injective_ringHom ι.injective p
  have hbase : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
  have hext : ringChar L ≠ 2 := by rwa [ringChar.eq L p]
  simp only [HasWeilCoefficients] at hw ⊢
  obtain ⟨h1, h2⟩ := hw
  rw [OMA.R_mo_512692_R1.pointCount_eq_characterSum _ hbase] at h1 ⊢
  rw [OMA.R_mo_512692_R1.pointCount_eq_characterSum _ hext] at h2 ⊢
  rw [cs_tr _ g a b c d u hdet hu, cs_tr _ g a b c d u hdet hu]
  exact ⟨h1, h2⟩

section Roots

variable {K : Type*} [Field K]

noncomputable def pol (f : BinaryForm K 6) : (AlgebraicClosure K)[X] :=
  C (algebraMap K (AlgebraicClosure K) (f 0)) + C (algebraMap K (AlgebraicClosure K) (f 1)) * X +
    C (algebraMap K (AlgebraicClosure K) (f 2)) * X ^ 2 +
    C (algebraMap K (AlgebraicClosure K) (f 3)) * X ^ 3 +
    C (algebraMap K (AlgebraicClosure K) (f 4)) * X ^ 4 +
    C (algebraMap K (AlgebraicClosure K) (f 5)) * X ^ 5 +
    C (algebraMap K (AlgebraicClosure K) (f 6)) * X ^ 6

lemma eval_pol (f : BinaryForm K 6) (x : AlgebraicClosure K) :
    (pol f).eval x = evalForm (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [pol, ev6]

lemma eval_dpol (f : BinaryForm K 6) (x : AlgebraicClosure K) :
    (derivative (pol f)).eval x = derivativeX (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [pol, dX6]
  ring

lemma pol_ne (f : BinaryForm K 6) (hn : NS f) : pol f ≠ 0 := by
  intro h
  have e := eval_pol f 0
  have e' := eval_dpol f 0
  rw [h] at e e'
  simp only [eval_zero, derivative_zero] at e e'
  refine hn 0 1 (Or.inr one_ne_zero) e.symm e'.symm ?_
  have := euler (algebraMap K (AlgebraicClosure K)) f 0 1
  rw [← e, ← e'] at this
  linear_combination -this

lemma natDeg_pol (f : BinaryForm K 6) : (pol f).natDegree ≤ 6 := by
  unfold pol; compute_degree

lemma natDeg_pol5 (f : BinaryForm K 6) (h6 : algebraMap K (AlgebraicClosure K) (f 6) = 0) :
    (pol f).natDegree ≤ 5 := by
  unfold pol; rw [h6, C_0, zero_mul, add_zero]; compute_degree

lemma five_le (f : BinaryForm K 6) (hn : NS f) : 5 ≤ (pol f).natDegree := by
  by_cases h6 : algebraMap K (AlgebraicClosure K) (f 6) = 0
  · have h5 : algebraMap K (AlgebraicClosure K) (f 5) ≠ 0 := by
      intro h5
      exact hn 1 0 (Or.inl one_ne_zero) (by rw [ev6, h6]; ring) (by rw [dX6, h6]; ring)
        (by rw [dZ6, h5]; ring)
    apply le_natDegree_of_ne_zero
    simpa [pol, coeff_X_pow, coeff_X, coeff_C] using h5
  · refine le_trans (by norm_num) (le_natDegree_of_ne_zero (n := 6) ?_)
    simpa [pol, coeff_X_pow, coeff_X, coeff_C] using h6

lemma nodup_pol (f : BinaryForm K 6) (hn : NS f) : (pol f).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra hlt
  push Not at hlt
  rw [one_lt_rootMultiplicity_iff_isRoot (pol_ne f hn)] at hlt
  obtain ⟨h1, h2⟩ := hlt
  rw [IsRoot, eval_pol] at h1
  rw [IsRoot, eval_dpol] at h2
  refine hn x 1 (Or.inr one_ne_zero) h1 h2 ?_
  have := euler (algebraMap K (AlgebraicClosure K)) f x 1
  rw [h1, h2] at this
  linear_combination -this

lemma three_roots (f : BinaryForm K 6) (hn : NS f) : ∃ x1 x2 x3 : AlgebraicClosure K,
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ evalForm (algebraMap K (AlgebraicClosure K)) f x1 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) f x2 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) f x3 1 = 0 := by
  classical
  have hc : 2 < (pol f).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nodup_pol f hn), IsAlgClosed.card_roots_eq_natDegree]
    have := five_le f hn; omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
  simp only [Multiset.mem_toFinset, mem_roots (pol_ne f hn), IsRoot, eval_pol] at ha hb hc
  exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩

open Classical in
noncomputable def RS (f : BinaryForm K 6) : Finset (Option (AlgebraicClosure K)) :=
  (pol f).roots.toFinset.image some ∪
    (if algebraMap K (AlgebraicClosure K) (f 6) = 0 then {none} else ∅)

lemma card_RS (f : BinaryForm K 6) : (RS f).card ≤ 6 := by
  classical
  unfold RS
  split_ifs with h6
  · calc _ ≤ ((pol f).roots.toFinset.image some).card + ({none} : Finset _).card :=
          Finset.card_union_le _ _
      _ ≤ (pol f).roots.toFinset.card + 1 := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_right Finset.card_image_le _
      _ ≤ (pol f).roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) _
      _ ≤ (pol f).natDegree + 1 := Nat.add_le_add_right (card_roots' _) _
      _ ≤ 6 := by have := natDeg_pol5 f h6; omega
  · calc _ ≤ ((pol f).roots.toFinset.image some).card + (∅ : Finset (Option _)).card :=
          Finset.card_union_le _ _
      _ ≤ (pol f).roots.toFinset.card := by
          rw [Finset.card_empty, add_zero]; exact Finset.card_image_le
      _ ≤ (pol f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (pol f).natDegree := card_roots' _
      _ ≤ 6 := natDeg_pol f

lemma some_mem_RS (f : BinaryForm K 6) (hn : NS f) (y : AlgebraicClosure K)
    (hy : evalForm (algebraMap K (AlgebraicClosure K)) f y 1 = 0) : some y ∈ RS f := by
  classical
  unfold RS
  rw [Finset.mem_union]
  left
  rw [Finset.mem_image]
  refine ⟨y, ?_, rfl⟩
  rw [Multiset.mem_toFinset, mem_roots (pol_ne f hn), IsRoot, eval_pol]
  exact hy

lemma none_mem_RS (f : BinaryForm K 6)
    (h : evalForm (algebraMap K (AlgebraicClosure K)) f 1 0 = 0) : none ∈ RS f := by
  classical
  have h6 : algebraMap K (AlgebraicClosure K) (f 6) = 0 := by rw [ev6] at h; simpa using h
  unfold RS
  rw [Finset.mem_union]
  right
  rw [if_pos h6]
  exact Finset.mem_singleton_self _

end Roots

section Proj

variable {F : Type*} [Field F]

open Classical in
noncomputable def nrm (p q : F) : Option F := if q = 0 then none else some (p / q)

lemma vec_ne (a b c d : F) (h : a * d - b * c ≠ 0) (y : F) : a * y + b ≠ 0 ∨ c * y + d ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  linear_combination a * hc.2 - c * hc.1

lemma nrm_eq (p q p' q' : F) (h : p ≠ 0 ∨ q ≠ 0) (h' : p' ≠ 0 ∨ q' ≠ 0)
    (he : nrm p q = nrm p' q') : ∃ μ : F, μ ≠ 0 ∧ p = μ * p' ∧ q = μ * q' := by
  unfold nrm at he
  by_cases hq : q = 0 <;> by_cases hq' : q' = 0 <;> simp only [hq, hq', if_true, if_false,
    reduceCtorEq] at he
  · have hp : p ≠ 0 := by tauto
    have hp' : p' ≠ 0 := by tauto
    exact ⟨p / p', div_ne_zero hp hp', by field_simp, by rw [hq, hq', mul_zero]⟩
  · have e := Option.some_injective _ he
    refine ⟨q / q', div_ne_zero hq hq', ?_, by field_simp⟩
    field_simp at e ⊢
    linear_combination e

lemma sig_inj (a b c d : F) (h : a * d - b * c ≠ 0) (y y' : F)
    (he : nrm (a * y + b) (c * y + d) = nrm (a * y' + b) (c * y' + d)) : y = y' := by
  obtain ⟨μ, hμ, e1, e2⟩ := nrm_eq _ _ _ _ (vec_ne a b c d h y) (vec_ne a b c d h y') he
  have h1 : (a * d - b * c) * (1 - μ) = 0 := by linear_combination a * e2 - c * e1
  have hμ1 : μ = 1 := by
    have := (mul_eq_zero.mp h1).resolve_left h
    linear_combination -this
  subst hμ1
  have h2 : (a * d - b * c) * (y - y') = 0 := by linear_combination d * e1 - b * e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h)

lemma three_pt (a b c d a' b' c' d' x1 x2 x3 μ1 μ2 μ3 : F) (hdet : a' * d' - b' * c' ≠ 0)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : a * x1 + b = μ1 * (a' * x1 + b')) (f1 : c * x1 + d = μ1 * (c' * x1 + d'))
    (e2 : a * x2 + b = μ2 * (a' * x2 + b')) (f2 : c * x2 + d = μ2 * (c' * x2 + d'))
    (e3 : a * x3 + b = μ3 * (a' * x3 + b')) (f3 : c * x3 + d = μ3 * (c' * x3 + d')) :
    a = μ1 * a' ∧ b = μ1 * b' ∧ c = μ1 * c' ∧ d = μ1 * d' := by
  have hs : (x2 - x3) * (μ1 - μ3) * (a' * x1 + b') + (x3 - x1) * (μ2 - μ3) * (a' * x2 + b') = 0 := by
    linear_combination (-(x2 - x3)) * e1 + (-(x3 - x1)) * e2 + (-(x1 - x2)) * e3
  have hs' : (x2 - x3) * (μ1 - μ3) * (c' * x1 + d') + (x3 - x1) * (μ2 - μ3) * (c' * x2 + d') = 0 := by
    linear_combination (-(x2 - x3)) * f1 + (-(x3 - x1)) * f2 + (-(x1 - x2)) * f3
  have hs0 : (x2 - x3) * (μ1 - μ3) * ((a' * d' - b' * c') * (x1 - x2)) = 0 := by
    linear_combination (c' * x2 + d') * hs - (a' * x2 + b') * hs'
  have ht0 : (x3 - x1) * (μ2 - μ3) * ((a' * d' - b' * c') * (x1 - x2)) = 0 := by
    linear_combination (a' * x1 + b') * hs' - (c' * x1 + d') * hs
  have hD : (a' * d' - b' * c') * (x1 - x2) ≠ 0 := mul_ne_zero hdet (sub_ne_zero.mpr h12)
  have hm13 : μ1 = μ3 := by
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_right hD)).resolve_left
      (sub_ne_zero.mpr h23)
    exact sub_eq_zero.mp this
  have hm23 : μ2 = μ3 := by
    have := (mul_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_right hD)).resolve_left
      (sub_ne_zero.mpr h13.symm)
    exact sub_eq_zero.mp this
  have hm21 : μ2 = μ1 := hm23.trans hm13.symm
  rw [hm21] at e2 f2
  have ha : a = μ1 * a' := by
    have : (a - μ1 * a') * (x1 - x2) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h12))
  have hc : c = μ1 * c' := by
    have : (c - μ1 * c') * (x1 - x2) = 0 := by linear_combination f1 - f2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h12))
  refine ⟨ha, ?_, hc, ?_⟩
  · linear_combination e1 - x1 * ha
  · linear_combination f1 - x1 * hc

end Proj

section Main

variable {K : Type*} [Field K]

lemma nrm_mem (f : BinaryForm K 6) (hn : NS f) (p q : AlgebraicClosure K) (hpq : p ≠ 0 ∨ q ≠ 0)
    (h : evalForm (algebraMap K (AlgebraicClosure K)) f p q = 0) : nrm p q ∈ RS f := by
  unfold nrm
  split_ifs with hq
  · apply none_mem_RS
    have hp : p ≠ 0 := by tauto
    have e := ev_hom (algebraMap K (AlgebraicClosure K)) f p⁻¹ p q
    rw [hq, mul_zero, inv_mul_cancel₀ hp] at e
    rw [hq] at h
    rw [e, h, mul_zero]
  · apply some_mem_RS f hn
    have e := ev_hom (algebraMap K (AlgebraicClosure K)) f q⁻¹ p q
    rw [inv_mul_cancel₀ hq, h, mul_zero] at e
    rwa [div_eq_inv_mul]

lemma tr_u (g : BinaryForm K 6) (a b c d u : K) (k : Fin (6 + 1)) :
    tr g a b c d u k = u ^ 2 * tr g a b c d 1 k := by
  fin_cases k <;> simp [tr]

lemma exists_ne_of_ns (f : BinaryForm K 6) (hn : NS f) : ∃ k, f k ≠ 0 := by
  by_contra h
  push Not at h
  exact hn 0 1 (Or.inr one_ne_zero) (by simp [ev6, h]) (by simp [dX6, h]) (by simp [dZ6, h])

end Main

theorem H3_proof : OMA.R_mo_512692_R1.H3 := by
  unfold OMA.R_mo_512692_R1.H3
  intro p hp L _ _ ι hcard hp2 a₁ a₂ C reps c
  classical
  obtain ⟨⟨M, hMs, hMw⟩, rfl⟩ := Quot.exists_rep c
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  let r : BinaryForm (ZMod p) 3 := fun i => M.h i / 2
  have hr : ∀ i, M.h i = 2 * r i := fun i => by simp only [r]; field_simp
  let g := sqf r M.f
  have hgs : IsSmooth (⟨0, g⟩ : Model (ZMod p)) := smooth_sq h2 M r hr hMs
  have hgw : HasWeilCoefficients ι a₁ a₂ ⟨0, g⟩ := weil_sq ι a₁ a₂ M r hr hMw
  have hgn : NS g := ns_of_smooth g hgs
  have hq : Quot.mk (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      ⟨⟨0, g⟩, hgs, hgw⟩ = Quot.mk _ ⟨M, hMs, hMw⟩ := (@Quot.sound _ (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      ⟨M, hMs, hMw⟩ ⟨⟨0, g⟩, hgs, hgw⟩ (iso_sq M r hr)).symm
  have hdetA : ∀ A : GL (Fin 2) (ZMod p), A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 ≠ 0 := fun A => by
    have := Matrix.GeneralLinearGroup.det_ne_zero A
    rwa [Matrix.det_fin_two] at this
  let T : GL (Fin 2) (ZMod p) × (ZMod p)ˣ → BinaryForm (ZMod p) 6 := fun x =>
    tr g (x.1.1 0 0) (x.1.1 0 1) (x.1.1 1 0) (x.1.1 1 1) (x.2 : ZMod p)
  have hTs : ∀ x, IsSmooth (⟨0, T x⟩ : Model (ZMod p)) := fun x =>
    smooth_of_ns h2 _ (ns_tr g _ _ _ _ _ (hdetA x.1) x.2.ne_zero hgn)
  have hTw : ∀ x, HasWeilCoefficients ι a₁ a₂ ⟨0, T x⟩ := fun x =>
    weil_tr hp2 ι a₁ a₂ g _ _ _ _ _ (hdetA x.1) x.2.ne_zero hgw
  have hTq : ∀ x, Quot.mk (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      ⟨⟨0, T x⟩, hTs x, hTw x⟩ = Quot.mk _ ⟨M, hMs, hMw⟩ := fun x =>
    (@Quot.sound _ (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      ⟨⟨0, T x⟩, hTs x, hTw x⟩ ⟨⟨0, g⟩, hgs, hgw⟩
      (iso_tr g _ _ _ _ _ (hdetA x.1) x.2.ne_zero)).trans hq
  let Φ : GL (Fin 2) (ZMod p) × (ZMod p)ˣ → reps (Quot.mk _ ⟨M, hMs, hMw⟩) := fun x =>
    ⟨T x, ⟨hTs x, hTw x⟩, hTq x⟩
  let : Fintype (reps (Quot.mk _ ⟨M, hMs, hMw⟩)) := Fintype.ofFinite _
  have hcardG : Fintype.card (GL (Fin 2) (ZMod p) × (ZMod p)ˣ) =
      (p ^ 2 - 1) * (p ^ 2 - p) * (p - 1) := by
    rw [Fintype.card_prod, ZMod.card_units p, ← Nat.card_eq_fintype_card, Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have key : Fintype.card (GL (Fin 2) (ZMod p) × (ZMod p)ˣ) ≤
      (240 * (p - 1)) * Fintype.card (reps (Quot.mk _ ⟨M, hMs, hMw⟩)) := by
    rw [← Finset.card_univ, ← Finset.card_univ (α := reps _)]
    refine Finset.card_le_mul_card_image_of_maps_to (f := Φ) (fun _ _ => Finset.mem_univ _) _ ?_
    intro b _
    by_cases hne : (Finset.univ.filter (fun x => Φ x = b)).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    obtain ⟨x0, hx0⟩ := hne
    rw [Finset.mem_filter] at hx0
    rw [← hx0.2]
    have hTeq : ∀ x, Φ x = Φ x0 → T x = T x0 := fun x h => congrArg Subtype.val h
    obtain ⟨y1, y2, y3, h12, h13, h23, r1, r2, r3⟩ :=
      three_roots (T x0) (ns_of_smooth _ (hTs x0))
    let ιb := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    let xs : Fin 3 → AlgebraicClosure (ZMod p) := ![y1, y2, y3]
    have hxs : Function.Injective xs := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact absurd hij h12
        | exact absurd hij h13
        | exact absurd hij h23
        | exact absurd hij.symm h12
        | exact absurd hij.symm h13
        | exact absurd hij.symm h23
    have hroot : ∀ i, evalForm ιb (T x0) (xs i) 1 = 0 := by
      intro i; fin_cases i
      exacts [r1, r2, r3]
    let σ : GL (Fin 2) (ZMod p) → AlgebraicClosure (ZMod p) → Option (AlgebraicClosure (ZMod p)) :=
      fun A y => nrm (ιb (A.1 0 0) * y + ιb (A.1 0 1)) (ιb (A.1 1 0) * y + ιb (A.1 1 1))
    have hdetb : ∀ A : GL (Fin 2) (ZMod p),
        ιb (A.1 0 0) * ιb (A.1 1 1) - ιb (A.1 0 1) * ιb (A.1 1 0) ≠ 0 := fun A => by
      rw [← map_mul, ← map_mul, ← map_sub]; exact (_root_.map_ne_zero ιb).mpr (hdetA A)
    have hmem : ∀ x, Φ x = Φ x0 → ∀ i, σ x.1 (xs i) ∈ RS g := by
      intro x hx i
      have e := hroot i
      rw [← hTeq x hx] at e
      simp only [T, ev_tr, mul_one] at e
      have hu : ιb (x.2 : ZMod p) ^ 2 ≠ 0 :=
        pow_ne_zero _ ((_root_.map_ne_zero ιb).mpr x.2.ne_zero)
      exact nrm_mem g hgn _ _ (vec_ne _ _ _ _ (hdetb x.1) _) ((mul_eq_zero.mp e).resolve_left hu)
    let e : GL (Fin 2) (ZMod p) → ZMod p := fun A => if A.1 0 0 = 0 then A.1 0 1 else A.1 0 0
    have he0 : ∀ A, e A ≠ 0 := by
      intro A
      simp only [e]
      split_ifs with h
      · intro hb; apply hdetA A; rw [h, hb]; ring
      · exact h
    let ψ : GL (Fin 2) (ZMod p) × (ZMod p)ˣ →
        (Fin 3 → Option (AlgebraicClosure (ZMod p))) × ZMod p :=
      fun x => (fun i => σ x.1 (xs i), e x.1)
    let t := ((Finset.univ : Finset (Fin 3 ↪ (RS g))).image
      (fun emb i => (emb i).1)) ×ˢ (Finset.univ.filter (fun z : ZMod p => z ≠ 0))
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x => Φ x = Φ x0), ψ x ∈ t := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_image]
        refine ⟨⟨fun i => ⟨σ x.1 (xs i), hmem x hx.2 i⟩, ?_⟩, Finset.mem_univ _, rfl⟩
        intro i j hij
        simp only [Subtype.mk.injEq] at hij
        exact hxs (sig_inj _ _ _ _ (hdetb x.1) _ _ hij)
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, he0 x.1⟩
    have hcard_t : t.card ≤ 120 * (p - 1) := by
      rw [Finset.card_product]
      have hE : ((Finset.univ : Finset (Fin 3 ↪ (RS g))).image
          (fun emb i => (emb i).1)).card ≤ 120 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
        have := card_RS g
        generalize (RS g).card = n at this ⊢
        interval_cases n <;> decide
      have hN : (Finset.univ.filter (fun z : ZMod p => z ≠ 0)).card = p - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card]
      rw [hN]
      exact Nat.mul_le_mul_right _ hE
    calc _ ≤ 2 * t.card := by
          refine Finset.card_le_mul_card_image_of_maps_to hmaps 2 ?_
          intro b' _
          by_cases hne' : ((Finset.univ.filter (fun x => Φ x = Φ x0)).filter
              (fun x => ψ x = b')).Nonempty
          swap
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp
          obtain ⟨x1, hx1⟩ := hne'
          rw [Finset.mem_filter, Finset.mem_filter] at hx1
          refine (Finset.card_le_card (s := _) (t := {x1, (x1.1, -x1.2)}) ?_).trans
            Finset.card_le_two
          intro x hx
          rw [Finset.mem_filter, Finset.mem_filter] at hx
          have hψ : ψ x = ψ x1 := hx.2.trans hx1.2.symm
          simp only [ψ, Prod.mk.injEq] at hψ
          obtain ⟨hσ, he⟩ := hψ
          have hμ : ∀ i, ∃ μ : AlgebraicClosure (ZMod p), μ ≠ 0 ∧
              ιb (x.1.1 0 0) * xs i + ιb (x.1.1 0 1) =
                μ * (ιb (x1.1.1 0 0) * xs i + ιb (x1.1.1 0 1)) ∧
              ιb (x.1.1 1 0) * xs i + ιb (x.1.1 1 1) =
                μ * (ιb (x1.1.1 1 0) * xs i + ιb (x1.1.1 1 1)) := fun i =>
            nrm_eq _ _ _ _ (vec_ne _ _ _ _ (hdetb x.1) _) (vec_ne _ _ _ _ (hdetb x1.1) _)
              (congrFun hσ i)
          obtain ⟨μ1, hμ1, e1, f1⟩ := hμ 0
          obtain ⟨μ2, -, e2, f2⟩ := hμ 1
          obtain ⟨μ3, -, e3, f3⟩ := hμ 2
          obtain ⟨ha, hb, hc, hd⟩ := three_pt _ _ _ _ _ _ _ _ y1 y2 y3 μ1 μ2 μ3 (hdetb x1.1)
            h12 h13 h23 e1 f1 e2 f2 e3 f3
          have hone : μ1 = 1 := by
            simp only [e] at he
            by_cases ha1 : x1.1.1 0 0 = 0
            · have ha0 : x.1.1 0 0 = 0 := by
                apply ιb.injective; rw [ha, ha1, map_zero, mul_zero]
              rw [if_pos ha0, if_pos ha1] at he
              have hb1 : x1.1.1 0 1 ≠ 0 := by
                intro hb1; apply hdetA x1.1; rw [ha1, hb1]; ring
              rw [he] at hb
              have hb1' : ιb (x1.1.1 0 1) ≠ 0 := (_root_.map_ne_zero ιb).mpr hb1
              exact mul_right_cancel₀ hb1' (by rw [one_mul]; exact hb.symm)
            · have ha0 : x.1.1 0 0 ≠ 0 := by
                intro h0
                have h0' := ha
                rw [h0, map_zero] at h0'
                exact ha1 (ιb.injective (by
                  rw [map_zero]; exact (mul_eq_zero.mp h0'.symm).resolve_left hμ1))
              rw [if_neg ha0, if_neg ha1] at he
              rw [he] at ha
              have ha1' : ιb (x1.1.1 0 0) ≠ 0 := (_root_.map_ne_zero ιb).mpr ha1
              exact mul_right_cancel₀ ha1' (by rw [one_mul]; exact ha.symm)
          rw [hone, one_mul] at ha hb hc hd
          have hA : x.1 = x1.1 := by
            apply Units.ext
            ext i j
            fin_cases i <;> fin_cases j
            · exact ιb.injective ha
            · exact ιb.injective hb
            · exact ιb.injective hc
            · exact ιb.injective hd
          have hT1 : T x = T x1 := (hTeq x hx.1.2).trans (hTeq x1 hx1.1.2).symm
          simp only [T, hA] at hT1
          obtain ⟨k, hk⟩ := exists_ne_of_ns _ (ns_tr g _ _ _ _ 1 (hdetA x1.1) one_ne_zero hgn)
          have hk' := congrFun hT1 k
          rw [tr_u, tr_u (u := ((x1.2 : (ZMod p)ˣ) : ZMod p))] at hk'
          have hu2 : ((x.2 : ZMod p)) ^ 2 = ((x1.2 : ZMod p)) ^ 2 := mul_right_cancel₀ hk hk'
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with h | h
          · left; exact Prod.ext hA (Units.ext h)
          · right; exact Prod.ext hA (Units.ext (by rw [h, Units.val_neg]))
      _ ≤ 2 * (120 * (p - 1)) := Nat.mul_le_mul_left _ hcard_t
      _ = 240 * (p - 1) := by ring
  rw [Nat.card_eq_fintype_card]
  rw [hcardG] at key
  have key' : (p ^ 2 - 1) * (p ^ 2 - p) * (p - 1) ≤
      240 * Fintype.card (reps (Quot.mk _ ⟨M, hMs, hMw⟩)) * (p - 1) := by
    calc _ ≤ _ := key
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key' hp1

end OMA.P512692

theorem OMA.solution : OMA.R_mo_512692_R1.H3 := OMA.P512692.H3_proof
