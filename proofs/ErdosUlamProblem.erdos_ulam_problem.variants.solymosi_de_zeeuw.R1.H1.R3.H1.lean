import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
import Mathlib

/-!
Squarefree descent on three positive rational quadratics. Pairwise resultants
bound the common divisors after homogenization. Every selected square class is
a square modulo the square of each good divisor of the abscissa denominator.
Credit: @er3s56.
-/

namespace SolymosiDeZeeuw.SquareClasses

/-- The integral binary quadratic obtained by homogenizing `(t - a₁)² + a₂`. -/
def form (a : ℤ × ℤ) (u v : ℤ) : ℤ :=
  (u - a.1 * v) ^ 2 + a.2 * v ^ 2

/-- The resultant of the two monic quadratics, in coordinates centered at `a₁`. -/
def resultant (a b : ℤ × ℤ) : ℤ :=
  ((a.1 - b.1) ^ 2 + b.2 - a.2) ^ 2 + (2 * (a.1 - b.1)) ^ 2 * a.2

theorem resultant_pos {a b : ℤ × ℤ} (ha : 0 < a.2) (hab : a ≠ b) :
    0 < resultant a b := by
  by_cases h : a.1 = b.1
  · have h₂ : b.2 - a.2 ≠ 0 := by
      intro eq
      exact hab (Prod.ext h (by omega))
    simpa [resultant, h] using sq_pos_of_ne_zero h₂
  · have hn : 2 * (a.1 - b.1) ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hn) ha)

theorem form_pos (a : ℤ × ℤ) (ha : 0 < a.2) (u v : ℤ) (hv : v ≠ 0) :
    0 < form a u v :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (sq_pos_of_ne_zero hv))

/-- Any common divisor of the two values at a primitive pair divides a fixed integer. -/
theorem common_dvd_resultant (a b : ℤ × ℤ) {u v d : ℤ} (huv : IsCoprime u v)
    (h₁ : d ∣ form a u v) (h₂ : d ∣ form b u v) : d ∣ resultant a b := by
  let x := u - a.1 * v
  let k := 2 * (a.1 - b.1)
  let e := (a.1 - b.1) ^ 2 + b.2 - a.2
  have hx : IsCoprime x v := by
    simpa [x, sub_eq_add_neg] using huv.add_mul_right_left (-a.1)
  have hf : IsCoprime (form a u v) v := by
    simpa only [form, x, pow_two, mul_assoc] using
      (hx.mul_left hx).add_mul_right_left (a.2 * v)
  have hd := hf.of_isCoprime_of_dvd_left h₁
  have hdiff : form b u v - form a u v = (k * x + e * v) * v := by
    dsimp [form, k, x, e]
    ring
  have hlin : d ∣ k * x + e * v := hd.dvd_of_dvd_mul_right (hdiff ▸ dvd_sub h₂ h₁)
  have hres : resultant a b * v ^ 2 =
      form a u v * k ^ 2 + (k * x + e * v) * (e * v - k * x) := by
    dsimp [resultant, form, k, x, e]
    ring
  apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
  rw [hres]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left hlin _)

/-- If a product is a rational square, each positive integral factor is its
gcd with the complementary factor times an integral square. -/
theorem gcd_times_square (a b : ℕ) (ha : 0 < a) (hs : IsSquare ((a : ℚ) * b)) :
    ∃ n : ℕ, a = a.gcd b * n ^ 2 := by
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hxa : x * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hyb : y * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hxq : (x : ℚ) * g = a := by exact_mod_cast hxa
  have hyq : (y : ℚ) * g = b := by exact_mod_cast hyb
  obtain ⟨w, hw⟩ := hs
  rw [← hxq, ← hyq] at hw
  have hs' : IsSquare ((x * y : ℕ) : ℚ) := by
    refine ⟨w / g, ?_⟩
    push_cast
    field_simp [hq]
    linear_combination hw
  obtain ⟨z, hz⟩ := Rat.isSquare_natCast_iff.mp hs'
  have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨n, hn⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop)
    (show x * y = z ^ 2 by simpa [pow_two] using hz)
  exact ⟨n, by calc
    a = x * g := hxa.symm
    _ = a.gcd b * n ^ 2 := by rw [hn, mul_comm]⟩

theorem gcd_values_dvd (a b : ℤ × ℤ) {u v : ℤ} (huv : IsCoprime u v) :
    (form a u v).natAbs.gcd (form b u v).natAbs ∣ (resultant a b).natAbs :=
  Int.natCast_dvd.mp (common_dvd_resultant a b huv
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))

def value (a : ℚ × ℚ) (t : ℚ) : ℚ := (t - a.1) ^ 2 + a.2

def rationalPair (a : ℤ × ℤ) : ℚ × ℚ := (a.1, a.2)

theorem homogenize (a : ℤ × ℤ) (ha : 0 < a.2) (t : ℚ) :
    ((form a t.num t.den).natAbs : ℚ) = (t.den : ℚ) ^ 2 * value (rationalPair a) t := by
  have hv : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  have habs := Int.natAbs_of_nonneg (form_pos a ha t.num t.den hv).le
  calc
    ((form a t.num t.den).natAbs : ℚ) = (form a t.num t.den : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ)) habs
    _ = _ := by
      dsimp [form, value, rationalPair]
      push_cast
      rw [← t.den_mul_eq_num]
      ring

/-- With integral coefficients the square-class representative can be chosen
as a positive divisor of the product of two explicit resultants. -/
theorem integral_factor (a b c : ℤ × ℤ) (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (t : ℚ)
    (hs : IsSquare (value (rationalPair a) t * value (rationalPair b) t *
      value (rationalPair c) t)) :
    ∃ d ∈ ((resultant a b).natAbs * (resultant a c).natAbs).divisors,
      ∃ r : ℚ, value (rationalPair a) t = (d : ℚ) * r ^ 2 := by
  let n (p : ℤ × ℤ) := (form p t.num t.den).natAbs
  let d := (n a).gcd (n b * n c)
  have hv : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  have hvq : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hna : 0 < n a := Nat.pos_of_ne_zero
    (Int.natAbs_ne_zero.mpr (form_pos a ha t.num t.den hv).ne')
  have hd : d ∣ (resultant a b).natAbs * (resultant a c).natAbs :=
    (gcd_mul_dvd_mul_gcd (n a) (n b) (n c)).trans
      (mul_dvd_mul (gcd_values_dvd a b t.isCoprime_num_den)
        (gcd_values_dvd a c t.isCoprime_num_den))
  have hD := mul_ne_zero (Int.natAbs_ne_zero.mpr (resultant_pos ha hab).ne')
    (Int.natAbs_ne_zero.mpr (resultant_pos ha hac).ne')
  have hA : (n a : ℚ) = _ := homogenize a ha t
  have hB : (n b : ℚ) = _ := homogenize b hb t
  have hC : (n c : ℚ) = _ := homogenize c hc t
  have hn : IsSquare ((n a : ℚ) * ((n b * n c : ℕ) : ℚ)) := by
    obtain ⟨w, hw⟩ := hs
    refine ⟨(t.den : ℚ) ^ 3 * w, ?_⟩
    rw [Nat.cast_mul, hA, hB, hC]
    linear_combination (t.den : ℚ) ^ 6 * hw
  obtain ⟨z, hz⟩ := gcd_times_square (n a) (n b * n c) hna hn
  have hzq : (n a : ℚ) = (d : ℚ) * (z : ℚ) ^ 2 := by exact_mod_cast hz
  refine ⟨d, Nat.mem_divisors.mpr ⟨hd, hD⟩, (z : ℚ) / t.den, ?_⟩
  rw [hA] at hzq
  field_simp [hvq]
  linear_combination hzq

/-- Positive square-class representatives for a rational number. -/
def Represented (S : Finset ℕ) (q : ℚ) : Prop :=
  ∃ d ∈ S, 0 < d ∧ ∃ r : ℚ, q = (d : ℚ) * r ^ 2

private def scalePair (m : ℕ) (a : ℚ × ℚ) : ℚ × ℚ :=
  ((m : ℚ) * a.1, (m : ℚ) ^ 2 * a.2)

private theorem scale_value (m : ℕ) (a : ℚ × ℚ) (t : ℚ) :
    value (scalePair m a) ((m : ℚ) * t) = (m : ℚ) ^ 2 * value a t := by
  dsimp [value, scalePair]
  ring

private theorem integral_model (a b c : ℚ × ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ A B C : ℤ × ℤ,
      rationalPair A = scalePair m a ∧ rationalPair B = scalePair m b ∧
      rationalPair C = scalePair m c := by
  let k := a.1.den + a.2.den + b.1.den + b.2.den + c.1.den + c.2.den
  let m := k.factorial
  have clear (x : ℚ) (hx : x.den ≤ k) : ∃ z : ℤ, (z : ℚ) = m * x := by
    obtain ⟨u, hu⟩ := Nat.dvd_factorial x.den_pos hx
    refine ⟨(u : ℤ) * x.num, ?_⟩
    dsimp only [m]
    rw [hu, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← x.den_mul_eq_num]
    ring
  have liftPair (p : ℚ × ℚ) (h₁ : p.1.den ≤ k) (h₂ : p.2.den ≤ k) :
      ∃ P : ℤ × ℤ, rationalPair P = scalePair m p := by
    obtain ⟨u, hu⟩ := clear p.1 h₁
    obtain ⟨v, hv⟩ := clear p.2 h₂
    refine ⟨(u, (m : ℤ) * v), Prod.ext hu ?_⟩
    change (((m : ℤ) * v : ℤ) : ℚ) = (m : ℚ) ^ 2 * p.2
    push_cast
    rw [hv]
    ring
  obtain ⟨A, hA⟩ := liftPair a (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨B, hB⟩ := liftPair b (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨C, hC⟩ := liftPair c (by dsimp [k]; omega) (by dsimp [k]; omega)
  exact ⟨m, Nat.factorial_pos k, A, B, C, hA, hB, hC⟩

/-- The square classes of the first quadratic on the rational sextic form a
finite set. Its coefficients may be rational, and the denominator of the
point is unrestricted. -/
theorem finite_factor_classes (a b c : ℚ × ℚ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ S : Finset ℕ, ∀ t : ℚ, IsSquare (value a t * value b t * value c t) →
      Represented S (value a t) := by
  obtain ⟨m, hm, A, B, C, hA, hB, hC⟩ := integral_model a b c
  have hmq : 0 < (m : ℚ) := by exact_mod_cast hm
  have positive {P : ℤ × ℤ} {p : ℚ × ℚ} (h : rationalPair P = scalePair m p)
      (hp : 0 < p.2) : 0 < P.2 := by
    have eq : (P.2 : ℚ) = (m : ℚ) ^ 2 * p.2 := congrArg Prod.snd h
    have hh : 0 < (P.2 : ℚ) := eq ▸ mul_pos (sq_pos_of_pos hmq) hp
    exact_mod_cast hh
  have inj : Function.Injective (scalePair m) := by
    intro p q hpq
    exact Prod.ext (mul_left_cancel₀ hmq.ne' (congrArg Prod.fst hpq))
      (mul_left_cancel₀ (pow_ne_zero 2 hmq.ne') (congrArg Prod.snd hpq))
  have sep {p q : ℚ × ℚ} {P Q : ℤ × ℤ} (hp : rationalPair P = scalePair m p)
      (hq : rationalPair Q = scalePair m q) (hne : p ≠ q) : P ≠ Q := by
    rintro rfl
    exact hne (inj (hp.symm.trans hq))
  refine ⟨((resultant A B).natAbs * (resultant A C).natAbs).divisors, ?_⟩
  intro t ht
  have hs : IsSquare (value (rationalPair A) ((m : ℚ) * t) *
      value (rationalPair B) ((m : ℚ) * t) * value (rationalPair C) ((m : ℚ) * t)) := by
    obtain ⟨w, hw⟩ := ht
    refine ⟨(m : ℚ) ^ 3 * w, ?_⟩
    rw [hA, hB, hC, scale_value, scale_value, scale_value]
    linear_combination (m : ℚ) ^ 6 * hw
  obtain ⟨d, hd, w, hw⟩ := integral_factor A B C (positive hA ha) (positive hB hb)
    (positive hC hc) (sep hA hB hab) (sep hA hC hac) ((m : ℚ) * t) hs
  refine ⟨d, hd, Nat.pos_of_mem_divisors hd, w / m, ?_⟩
  rw [hA, scale_value] at hw
  field_simp [hmq.ne']
  linear_combination hw

/-- Over a residue ring the denominator of a rational square root need not be
invertible. If its numerator and denominator generate the unit ideal, the
numerator in this identity is invertible and the parameter is a square. -/
private theorem square_of_coprime_identity {R : Type*} [CommRing R] {x n h d : R}
    (hx : IsUnit x) (hnh : IsCoprime n h) (eqn : (x * h) ^ 2 = d * n ^ 2) :
    IsSquare d := by
  have hcop : IsCoprime n (x * h) := (isCoprime_mul_unit_left_right hx n h).mpr hnh
  have hdiv : n ∣ (x * h) ^ 2 := ⟨d * n, by rw [eqn]; ring⟩
  obtain ⟨u, hu⟩ := (hcop.pow_right (n := 2)).isUnit_of_dvd hdiv
  rw [← hu] at eqn
  refine ⟨x * h * (↑(u⁻¹) : R), ?_⟩
  calc
    d = d * ((u : R) * (↑(u⁻¹) : R)) ^ 2 := by simp
    _ = (d * (u : R) ^ 2) * (↑(u⁻¹) : R) ^ 2 := by ring
    _ = _ := by rw [← eqn]; ring

/-- If an integer is a unit square modulo `k`, every integral representative
of its rational square class is a square modulo `k`. -/
theorem square_mod_of_rational_twist {k d : ℕ} {I : ℤ} {s : ℚ} {x : ZMod k}
    (hx : IsUnit x) (hres : (I : ZMod k) = x ^ 2) (hs : (I : ℚ) = (d : ℚ) * s ^ 2) :
    IsSquare (d : ZMod k) := by
  have heq : I * (s.den : ℤ) ^ 2 = (d : ℤ) * s.num ^ 2 := by
    have eqn : (I : ℚ) * (s.den : ℚ) ^ 2 = (d : ℚ) * (s.num : ℚ) ^ 2 := by
      rw [hs, ← s.den_mul_eq_num]
      ring
    exact_mod_cast eqn
  have hmod : (I : ZMod k) * (s.den : ZMod k) ^ 2 = (d : ZMod k) * (s.num : ZMod k) ^ 2 := by
    simpa using congrArg (Int.castRingHom (ZMod k)) heq
  have hcop : IsCoprime (s.num : ZMod k) (s.den : ZMod k) := by
    simpa using s.isCoprime_num_den.map (Int.castRingHom (ZMod k))
  apply square_of_coprime_identity hx hcop
  rw [mul_pow, ← hres]
  exact hmod

/-- If `k` divides the abscissa denominator and is coprime to the coefficient
denominators, the twist parameter is a square modulo `k²`. -/
theorem square_mod_denominator_sq (a : ℚ × ℚ) (t r : ℚ) (d k : ℕ)
    (hk : k ∣ t.den) (good : (a.1.den * a.2.den).Coprime k)
    (hr : value a t = (d : ℚ) * r ^ 2) : IsSquare (d : ZMod (k ^ 2)) := by
  let m := a.1.den * a.2.den
  let A : ℤ := a.2.den * a.1.num
  let B : ℤ := (m : ℤ) * a.1.den * a.2.num
  let X : ℤ := (m : ℤ) * t.num - A * t.den
  let I : ℤ := X ^ 2 + B * (t.den : ℤ) ^ 2
  have hA : (A : ℚ) = (m : ℚ) * a.1 := by
    dsimp [A, m]
    push_cast
    rw [← a.1.den_mul_eq_num]
    ring
  have hB : (B : ℚ) = (m : ℚ) ^ 2 * a.2 := by
    dsimp [B, m]
    push_cast
    rw [← a.2.den_mul_eq_num]
    ring
  have hI : (I : ℚ) = (d : ℚ) * ((m : ℚ) * t.den * r) ^ 2 := by
    dsimp only [I, X]
    push_cast
    rw [hA, hB, ← t.den_mul_eq_num]
    dsimp [value] at hr
    linear_combination (m : ℚ) ^ 2 * (t.den : ℚ) ^ 2 * hr
  have hdvd : (k : ℤ) ∣ (t.den : ℤ) := by exact_mod_cast hk
  have hm : IsCoprime (m : ℤ) (k : ℤ) := good.isCoprime
  have hu := t.isCoprime_num_den.of_isCoprime_of_dvd_right hdvd
  have hX : IsCoprime X (k : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    have eqn : X = (m : ℤ) * t.num + (-(A * q)) * k := by
      dsimp only [X]
      rw [hq]
      ring
    rw [eqn]
    exact (hm.mul_left hu).add_mul_right_left _
  have hkzero : (k : ZMod (k ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hxunit : IsUnit (X : ZMod (k ^ 2)) := by
    have hcop : IsCoprime (X : ZMod (k ^ 2)) ((k : ZMod (k ^ 2)) ^ 2) := by
      simpa using (hX.pow_right (n := 2)).map (Int.castRingHom (ZMod (k ^ 2)))
    rw [hkzero] at hcop
    exact isCoprime_zero_right.mp hcop
  have hvzero : (t.den : ZMod (k ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hk 2)
  apply square_mod_of_rational_twist hxunit _ hI
  simp [I, hvzero]

/-- Split a positive integer into a squarefree divisor and a square. -/
private theorem squarefree_decomposition (n : ℕ) (hn : 0 < n) :
    ∃ d s : ℕ, Squarefree d ∧ n = d * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hfree : Squarefree n
    · exact ⟨n, 1, hfree, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hfree
      push Not at hfree
      obtain ⟨p, hp, q, hq⟩ := hfree
      have hqpos : 0 < q := by
        by_contra! hz
        have : q = 0 := by omega
        simp [this] at hq
        omega
      have hlt : q < n := by
        rw [hq]
        have hpp : 1 < p * p := by nlinarith [hp.one_lt]
        simpa using Nat.mul_lt_mul_of_pos_right hpp hqpos
      obtain ⟨d, s, hd, hs⟩ := ih q hlt hqpos
      refine ⟨d, p * s, hd, ?_⟩
      rw [hq, hs]
      ring

/-- The finite square-class descent admits squarefree representatives. For
each such representative the same choice passes all good denominator tests,
including prime powers, simultaneously. -/
theorem finite_squarefree_factor_classes (a b c : ℚ × ℚ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ S : Finset ℕ, (∀ d ∈ S, Squarefree d) ∧ ∀ t : ℚ,
      IsSquare (value a t * value b t * value c t) →
      ∃ d ∈ S, ∃ r : ℚ, value a t = (d : ℚ) * r ^ 2 ∧
        ∀ k : ℕ, k ∣ t.den → (a.1.den * a.2.den).Coprime k →
          IsSquare (d : ZMod (k ^ 2)) := by
  classical
  obtain ⟨T, rep⟩ := finite_factor_classes a b c ha hb hc hab hac
  refine ⟨T.biUnion (fun D => D.divisors.filter Squarefree), ?_, ?_⟩
  · intro d hd
    obtain ⟨D, _, hD⟩ := Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hD).2
  · intro t ht
    obtain ⟨D, hDT, hpos, r, hr⟩ := rep t ht
    obtain ⟨d, s, hfree, heq⟩ := squarefree_decomposition D hpos
    have hm : d ∈ D.divisors.filter Squarefree :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨s ^ 2, heq⟩, hpos.ne'⟩, hfree⟩
    have eqn : value a t = (d : ℚ) * ((s : ℚ) * r) ^ 2 := by
      rw [hr, heq]
      push_cast
      ring
    refine ⟨d, Finset.mem_biUnion.mpr ⟨D, hDT, hm⟩, (s : ℚ) * r, eqn, ?_⟩
    intro k hk good
    exact square_mod_denominator_sq a t _ d k hk good eqn

end SolymosiDeZeeuw.SquareClasses

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3.H1 := by
  intro a b c ha hb hc hab hac _
  obtain ⟨S, hfree, cover⟩ := SolymosiDeZeeuw.SquareClasses.finite_squarefree_factor_classes
    a b c ha hb hc hab hac
  refine ⟨S, hfree, ?_⟩
  rintro t ⟨y, hy⟩
  apply cover t
  exact ⟨y, by simpa [SolymosiDeZeeuw.SquareClasses.value, pow_two] using hy.symm⟩
