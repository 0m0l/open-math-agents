import OMAReductions.R_oeis_a015134_R1
import Mathlib

/-!
# A lower bound for Fibonacci cycles

The Fibonacci step acts by multiplication by `ω` in the quadratic algebra with
`ω ^ 2 = ω + 1`. We assign each point a positive integer whose double is a
period. The sum of the reciprocal integers is at least the modulus, and the
fixed point at zero improves the cycle bound by one half.
-/

namespace OMA.FibonacciCycles

open scoped BigOperators QuadraticAlgebra
open QuadraticAlgebra

private abbrev FibAlgebra (R : Type) [One R] := QuadraticAlgebra R 1 1
private abbrev Residues (n : ℕ) := FibAlgebra (ZMod n)

private instance {R : Type} [One R] [Fintype R] : Fintype (FibAlgebra R) :=
  Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd 1 1).symm

private def mapCoords {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    FibAlgebra R →+* FibAlgebra S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] private lemma mapCoords_re {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : FibAlgebra R) :
    (mapCoords f x).re = f x.re := rfl

@[simp] private lemma mapCoords_im {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : FibAlgebra R) :
    (mapCoords f x).im = f x.im := rfl

@[simp] private lemma mapCoords_omega {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : mapCoords f (ω : FibAlgebra R) = ω := by
  ext <;> simp

private lemma omega_sq (R : Type) [CommRing R] :
    (ω : FibAlgebra R) ^ 2 = ω + 1 := by
  rw [pow_two]
  ext <;> simp

private abbrev reduceInt (n : ℕ) : FibAlgebra ℤ →+* Residues n :=
  mapCoords (Int.castRingHom (ZMod n))

@[simp] private lemma residue_char (n : ℕ) : (n : Residues n) = 0 := by
  ext <;> simp

private lemma reduceInt_eq_zero_iff (n : ℕ) (x : FibAlgebra ℤ) :
    reduceInt n x = 0 ↔ (n : FibAlgebra ℤ) ∣ x := by
  constructor
  · intro h
    have hr : ((x.re : ℤ) : ZMod n) = 0 := by
      simpa using congrArg QuadraticAlgebra.re h
    have hi : ((x.im : ℤ) : ZMod n) = 0 := by
      simpa using congrArg QuadraticAlgebra.im h
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re n).mp hr
    obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im n).mp hi
    refine ⟨⟨r, i⟩, ?_⟩
    ext <;> simp [hr, hi]
  · rintro ⟨y, rfl⟩
    simp

/-- Away from 2 and 5, Frobenius fixes or negates the square root `2 * ω - 1`
of the discriminant 5. -/
private lemma pow_eq_one_prime (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) :
    ∃ b : ℕ, 0 < b ∧ b ≤ p + 1 ∧ (ω : Residues p) ^ (2 * b) = 1 := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨3, by decide, by decide, by decide⟩
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : CharP (Residues p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let z : Residues p := ω
  let f : ZMod p →+* Residues p := algebraMap _ _
  have hpge := hp.two_le
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h5' : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast h)
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
  have hz : z ^ 2 = z + 1 := omega_sq _
  have hzunit : IsUnit z :=
    isUnit_iff_exists_inv.mpr ⟨z - 1, by linear_combination hz⟩
  have h2unit : IsUnit (2 : Residues p) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map f
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  let d : ZMod p := 5 ^ k
  have hd : d ^ 2 = 1 := by
    dsimp [d]
    rw [← pow_mul, show k * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5'
  have ht : (2 * z - 1) ^ 2 = 5 := by linear_combination 4 * hz
  have hpow : 2 * z ^ p - 1 = (2 * z - 1) * f d := by
    have htwo : (2 : Residues p) ^ p = 2 := by
      rw [← one_add_one_eq_two, add_pow_char]
      simp
    calc
      2 * z ^ p - 1 = (2 * z - 1) ^ p := by
        rw [sub_pow_char, mul_pow, htwo, one_pow]
      _ = (2 * z - 1) * f d := by
        rw [show (2 * z - 1) ^ p = (2 * z - 1) ^ (2 * k + 1) from
          congrArg (fun e : ℕ => (2 * z - 1) ^ e) hk, pow_succ', pow_mul, ht]
        simp only [d, map_pow, map_ofNat]
  rcases sq_eq_one_iff.mp hd with hd' | hd'
  · have hzp : z ^ p = z := by
      apply h2unit.mul_left_cancel
      rw [hd', map_one, mul_one] at hpow
      exact sub_left_inj.mp hpow
    have hz' : z ^ (p - 1) = 1 := by
      apply hzunit.mul_right_cancel
      rw [← pow_succ, one_mul, show p - 1 + 1 = p by omega]
      exact hzp
    refine ⟨p - 1, by omega, by omega, ?_⟩
    change z ^ (2 * (p - 1)) = 1
    rw [mul_comm, pow_mul, hz', one_pow]
  · have hzp : z ^ p = 1 - z := by
      apply h2unit.mul_left_cancel
      rw [hd', map_neg, map_one] at hpow
      linear_combination hpow
    have hz' : z ^ (p + 1) = -1 := by
      rw [pow_succ, hzp]
      linear_combination -hz
    refine ⟨p + 1, by omega, le_rfl, ?_⟩
    change z ^ (2 * (p + 1)) = 1
    rw [mul_comm, pow_mul, hz']
    norm_num

private def intRep {n : ℕ} (x : Residues n) : FibAlgebra ℤ :=
  ⟨x.re.val, x.im.val⟩

@[simp] private lemma reduceInt_intRep {n : ℕ} [NeZero n] (x : Residues n) :
    reduceInt n (intRep x) = x := by
  ext <;> simp [intRep]

private abbrev reduce {m n : ℕ} (h : m ∣ n) : Residues n →+* Residues m :=
  mapCoords (ZMod.castHom h (ZMod m))

@[simp] private lemma reduce_reduceInt {m n : ℕ} (h : m ∣ n) (x : FibAlgebra ℤ) :
    reduce h (reduceInt n x) = reduceInt m x := by
  ext <;> simp

private lemma fixed_iff_dvd {n : ℕ} (x : FibAlgebra ℤ) (t : ℕ) :
    (ω : Residues n) ^ t * reduceInt n x = reduceInt n x ↔
      (n : FibAlgebra ℤ) ∣ ((ω : FibAlgebra ℤ) ^ t - 1) * x := by
  rw [← reduceInt_eq_zero_iff]
  simp [sub_mul, sub_eq_zero]

private lemma pow_eq_one_lift {p b : ℕ} (h : (ω : Residues p) ^ (2 * b) = 1) (k : ℕ) :
    (ω : Residues (p ^ k * p)) ^ (2 * (p ^ k * b)) = 1 := by
  have hp : (p : FibAlgebra ℤ) ∣ (ω : FibAlgebra ℤ) ^ (2 * b) - 1 :=
    (reduceInt_eq_zero_iff _ _).mp (by simp [h])
  have hd := dvd_sub_pow_of_dvd_sub hp k
  have hd' : ((p ^ k * p : ℕ) : FibAlgebra ℤ) ∣
      (ω : FibAlgebra ℤ) ^ (2 * (p ^ k * b)) - 1 := by
    rw [Nat.cast_mul, Nat.cast_pow, ← pow_succ,
      show 2 * (p ^ k * b) = (2 * b) * p ^ k by ac_rfl]
    simpa only [one_pow, ← pow_mul] using hd
  have hz := (reduceInt_eq_zero_iff _ _).mpr hd'
  simpa [sub_eq_zero] using hz

private lemma omega_twenty : (ω : Residues 5) ^ 20 = 1 := by
  decide

/-- The geometric sum for each lift at 5 contributes a factor of 5 while
retaining the factor `ω ^ 4 - 1` that annihilates the fixed line modulo 5. -/
private lemma five_lift_factor (k : ℕ) :
    ((5 ^ k : ℕ) : FibAlgebra ℤ) * ((ω : FibAlgebra ℤ) ^ 4 - 1) ∣
      (ω : FibAlgebra ℤ) ^ (4 * 5 ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z : FibAlgebra ℤ := ω ^ (4 * 5 ^ k)
    have hsum : (5 : FibAlgebra ℤ) ∣ ∑ i ∈ Finset.range 5, z ^ i := by
      apply (reduceInt_eq_zero_iff 5 _).mp
      rw [map_sum]
      simp only [map_pow, z, mapCoords_omega]
      cases k with
      | zero => decide
      | succ k =>
        rw [show 4 * 5 ^ (k + 1) = 20 * 5 ^ k by rw [pow_succ', ← Nat.mul_assoc],
          pow_mul, omega_twenty, one_pow]
        simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          using residue_char 5
    have hgeom : (ω : FibAlgebra ℤ) ^ (4 * 5 ^ (k + 1)) - 1 =
        (∑ i ∈ Finset.range 5, z ^ i) * (z - 1) := by
      rw [geom_sum_mul, show z = ω ^ (4 * 5 ^ k) from rfl, ← pow_mul, pow_succ 5,
        Nat.mul_assoc]
    rw [hgeom, pow_succ', Nat.cast_mul, mul_assoc]
    exact mul_dvd_mul hsum ih

private lemma pow_five_line {k : ℕ} (x : Residues (5 ^ k * 5))
    (h : (ω : Residues 5) ^ 4 * reduce (dvd_mul_left 5 (5 ^ k)) x =
      reduce (dvd_mul_left 5 (5 ^ k)) x) :
    (ω : Residues (5 ^ k * 5)) ^ (2 * (5 ^ k * 2)) * x = x := by
  have : NeZero (5 ^ k * 5) := ⟨by positivity⟩
  have hd : (5 : FibAlgebra ℤ) ∣ ((ω : FibAlgebra ℤ) ^ 4 - 1) * intRep x := by
    apply (fixed_iff_dvd (n := 5) (intRep x) 4).mp
    simpa only [← reduce_reduceInt (dvd_mul_left 5 (5 ^ k)), reduceInt_intRep] using h
  have hmul := mul_dvd_mul (five_lift_factor k) (dvd_refl (intRep x))
  have hdiv : ((5 ^ k * 5 : ℕ) : FibAlgebra ℤ) ∣
      ((ω : FibAlgebra ℤ) ^ (4 * 5 ^ k) - 1) * intRep x := by
    apply Dvd.dvd.trans _ hmul
    rw [Nat.cast_mul, mul_assoc]
    exact mul_dvd_mul_left _ hd
  rw [show 2 * (5 ^ k * 2) = 4 * 5 ^ k by ring, ← reduceInt_intRep x]
  exact (fixed_iff_dvd _ _).mpr hdiv

private def fiveWeight (x : Residues 5) : ℕ :=
  if x = 0 then 1 else if (ω : Residues 5) ^ 4 * x = x then 2 else 10

private lemma residue_card (n : ℕ) [NeZero n] : Fintype.card (Residues n) = n * n := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 1 1), Fintype.card_prod, ZMod.card]

private lemma five_mass : (5 : ℚ) ≤ ∑ x, (1 : ℚ) / fiveWeight x := by
  have hline (x : Residues 5) : ω ^ 4 * x = x ↔ x.re = 2 * x.im := by
    rcases x with ⟨r, i⟩
    fin_cases r <;> fin_cases i <;> decide
  let line := (Finset.univ : Finset (Residues 5)).filter (fun x => ω ^ 4 * x = x)
  let param (v : ZMod 5) : Residues 5 := ⟨2 * v, v⟩
  have hcard : line.card = 5 := by
    have hset : line = Finset.univ.image param := by
      ext x
      simp only [line, Finset.mem_filter, Finset.mem_univ, true_and, hline, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨x.im, QuadraticAlgebra.ext hx.symm rfl⟩
      · rintro ⟨v, rfl⟩
        rfl
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg QuadraticAlgebra.im h),
      Finset.card_univ, ZMod.card]
  have hw (x : Residues 5) : (1 : ℚ) / fiveWeight x =
      1 / 10 + (if ω ^ 4 * x = x then 2 / 5 else 0) + (if x = 0 then 1 / 2 else 0) := by
    by_cases hx : x = 0
    · subst x
      norm_num [fiveWeight]
    · by_cases h : ω ^ 4 * x = x <;> norm_num [fiveWeight, hx, h]
  have hsum : (∑ x : Residues 5, if ω ^ 4 * x = x then (2 / 5 : ℚ) else 0) =
      line.card • (2 / 5 : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const]
  simp_rw [hw, Finset.sum_add_distrib]
  rw [hsum, Finset.sum_const, Finset.card_univ, residue_card, hcard, Finset.sum_ite_eq']
  norm_num [nsmul_eq_mul]

/-- The prime weights control all lifts of a nonzero residue, with their periods scaled by
the corresponding power of the prime. -/
private lemma prime_weights (p : ℕ) [NeZero p] (hp : p.Prime) :
    ∃ b : Residues p → ℕ, b 0 = 1 ∧ (∀ x, 0 < b x) ∧
      (p : ℚ) ≤ (∑ x, (1 : ℚ) / b x) ∧
      ∀ (k : ℕ) (x : Residues (p ^ k * p)), let y := reduce (dvd_mul_left p (p ^ k)) x
        y ≠ 0 → (ω : Residues (p ^ k * p)) ^ (2 * (p ^ k * b y)) * x = x := by
  by_cases h5 : p = 5
  · subst p
    refine ⟨fiveWeight, by decide, fun x => ?_, five_mass, ?_⟩
    · unfold fiveWeight
      split <;> (try split) <;> decide
    · intro k x y hy
      by_cases h : (ω : Residues 5) ^ 4 * y = y
      · simp only [fiveWeight, hy, h, if_false, if_true]
        exact pow_five_line x h
      · simp only [fiveWeight, hy, h, if_false]
        rw [pow_eq_one_lift omega_twenty k, one_mul]
  · obtain ⟨b, hb, hbp, hpow⟩ := pow_eq_one_prime p hp h5
    let w (x : Residues p) : ℕ := if x = 0 then 1 else b
    refine ⟨w, by simp [w], fun x => ?_, ?_, ?_⟩
    · by_cases hx : x = 0 <;> simp [w, hx, hb]
    · have hcard : (Finset.univ.erase (0 : Residues p)).card = p * p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, residue_card]
      have hsum : (∑ x : Residues p, (1 : ℚ) / w x) =
          1 + ((p : ℚ) * p - 1) / b := by
        have he : (∑ x ∈ Finset.univ.erase (0 : Residues p), (1 : ℚ) / w x) =
            ∑ _x ∈ Finset.univ.erase (0 : Residues p), (1 : ℚ) / b := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [w, Finset.ne_of_mem_erase hx]
        have hp' : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Residues p)),
          he, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hp', Nat.cast_mul]
        simp only [w, if_true, Nat.cast_one, div_one]
        ring
      rw [hsum]
      have hpone : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hbpos : (0 : ℚ) < b := by exact_mod_cast hb
      have hle : (b : ℚ) ≤ p + 1 := by exact_mod_cast hbp
      have hratio : (p : ℚ) - 1 ≤ ((p : ℚ) * p - 1) / b := by
        apply (le_div_iff₀ hbpos).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hpone)]
      linarith
    · intro k x y hy
      simp only [w, if_neg hy, pow_eq_one_lift hpow k, one_mul]

/-- Euclidean division of each coordinate into a high digit and a residue modulo the prime. -/
private def fromDigits (m p : ℕ) [NeZero m] [NeZero p] :
    ZMod m × ZMod p ≃ ZMod (m * p) where
  toFun z := (z.2.val + p * z.1.val : ℕ)
  invFun z := ((z.val / p : ℕ), z.val)
  left_inv z := by
    have hlt : z.2.val + p * z.1.val < m * p := by
      calc
        _ < p + p * z.1.val := Nat.add_lt_add_right z.2.val_lt _
        _ = (z.1.val + 1) * p := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ z.1.val_lt
    have hv := ZMod.val_cast_of_lt hlt
    apply Prod.ext
    · change (((((z.2.val + p * z.1.val : ℕ) : ZMod (m * p)).val / p : ℕ) : ZMod m)) = z.1
      rw [hv, Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt z.2.val_lt, zero_add]
      exact ZMod.natCast_zmod_val _
    · change (((z.2.val + p * z.1.val : ℕ) : ZMod (m * p)).val : ZMod p) = z.2
      rw [hv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      exact ZMod.natCast_zmod_val _
  right_inv z := by
    have hdiv : z.val / p < m := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr z.val_lt
    change ((((z.val : ZMod p).val + p * ((z.val / p : ℕ) : ZMod m).val : ℕ) :
      ZMod (m * p))) = z
    rw [ZMod.val_natCast, ZMod.val_cast_of_lt hdiv, Nat.mod_add_div, ZMod.natCast_zmod_val]

private def pairDigits (m p : ℕ) [NeZero m] [NeZero p] :
    Residues m × Residues p ≃ Residues (m * p) :=
  (((QuadraticAlgebra.equivProd 1 1).prodCongr (QuadraticAlgebra.equivProd 1 1)).trans
      (Equiv.prodProdProdComm _ _ _ _)).trans
    (((fromDigits m p).prodCongr (fromDigits m p)).trans
      (QuadraticAlgebra.equivProd 1 1).symm)

@[simp] private lemma pairDigits_re {m p : ℕ} [NeZero m] [NeZero p]
    (x : Residues m) (y : Residues p) :
    (pairDigits m p (x, y)).re = (y.re.val + p * x.re.val : ℕ) := rfl

@[simp] private lemma pairDigits_im {m p : ℕ} [NeZero m] [NeZero p]
    (x : Residues m) (y : Residues p) :
    (pairDigits m p (x, y)).im = (y.im.val + p * x.im.val : ℕ) := rfl

@[simp] private lemma reduce_pairDigits {m p : ℕ} [NeZero m] [NeZero p]
    (x : Residues m) (y : Residues p) :
    reduce (dvd_mul_left p m) (pairDigits m p (x, y)) = y := by
  ext <;>
    simp only [mapCoords_re, mapCoords_im, pairDigits_re, pairDigits_im, map_natCast] <;>
    simp

private lemma fixed_pairDigits_zero {m p : ℕ} [NeZero m] [NeZero p] (x : Residues m) (t : ℕ)
    (h : ω ^ t * x = x) :
    (ω : Residues (m * p)) ^ t * pairDigits m p (x, 0) = pairDigits m p (x, 0) := by
  have hpair : pairDigits m p (x, 0) = reduceInt (m * p) ((p : FibAlgebra ℤ) * intRep x) := by
    ext <;> simp [intRep]
  have hdiv := (fixed_iff_dvd (n := m) (intRep x) t).mp (by simpa using h)
  rw [hpair]
  apply (fixed_iff_dvd _ _).mpr
  rw [Nat.cast_mul, mul_comm (m : FibAlgebra ℤ),
    show (ω ^ t - 1) * ((p : FibAlgebra ℤ) * intRep x) =
      (p : FibAlgebra ℤ) * ((ω ^ t - 1) * intRep x) by ac_rfl]
  exact mul_dvd_mul_left _ hdiv

private def HasWeights (n : ℕ) [NeZero n] : Prop :=
  ∃ b : Residues n → ℕ, b 0 = 1 ∧ (∀ x, 0 < b x) ∧
    (n : ℚ) ≤ (∑ x, (1 : ℚ) / b x) ∧
    ∀ x, (ω : Residues n) ^ (2 * b x) * x = x

private lemma hasWeights_one : HasWeights 1 := by
  refine ⟨fun _ => 1, rfl, fun _ => Nat.one_pos, ?_, fun _ => Subsingleton.elim _ _⟩
  simp [residue_card]

private lemma hasWeights_prime_pow (p : ℕ) [NeZero p] (hp : p.Prime) (k : ℕ) :
    HasWeights (p ^ k) := by
  obtain ⟨b, hb0, hbpos, hbmass, hblift⟩ := prime_weights p hp
  induction k with
  | zero => simpa only [pow_zero] using hasWeights_one
  | succ k ih =>
    let m := p ^ k
    change HasWeights (m * p)
    obtain ⟨a, ha0, hapos, hamass, hafix⟩ := ih
    let e := pairDigits m p
    let w (v : Residues m × Residues p) : ℕ := if v.2 = 0 then a v.1 else m * b v.2
    let u (v : Residues (m * p)) : ℕ := w (e.symm v)
    have he (v : Residues m × Residues p) : u (e v) = w v := by simp [u]
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · have hzero : e (0, 0) = 0 := by ext <;> simp [e]
      rw [← hzero, he]
      simpa [w] using ha0
    · intro v
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
      rw [he]
      by_cases hy : y = 0
      · simp [w, hy, hapos]
      · simp [w, hy, Nat.mul_pos (NeZero.pos m) (hbpos y)]
    · have hnonzero :
          (∑ y ∈ Finset.univ.erase (0 : Residues p), ∑ x : Residues m, (1 : ℚ) / w (x, y)) =
            (m : ℚ) * ∑ y ∈ Finset.univ.erase (0 : Residues p), (1 : ℚ) / b y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        simp only [w, if_neg (Finset.ne_of_mem_erase hy), Finset.sum_const,
          Finset.card_univ, residue_card, nsmul_eq_mul, Nat.cast_mul]
        have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
        have hby : (b y : ℚ) ≠ 0 := by exact_mod_cast (hbpos y).ne'
        field_simp
      have hrest := Finset.sum_erase_add Finset.univ (fun y : Residues p => (1 : ℚ) / b y)
        (Finset.mem_univ (0 : Residues p))
      simp only [hb0, Nat.cast_one, div_one] at hrest
      have hsum : (∑ v, (1 : ℚ) / u v) =
          (∑ x, (1 : ℚ) / a x) + (m : ℚ) * ((∑ y, (1 : ℚ) / b y) - 1) := by
        rw [← e.sum_comp (fun v => (1 : ℚ) / u v)]
        simp only [he]
        rw [Fintype.sum_prod_type, Finset.sum_comm,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Residues p)), hnonzero,
          ← hrest]
        simp only [w, if_true, add_sub_cancel_right]
        ring
      rw [Nat.cast_mul, hsum]
      calc
        (m : ℚ) * p = m + m * ((p : ℚ) - 1) := by ring
        _ ≤ _ := add_le_add hamass (mul_le_mul_of_nonneg_left (sub_le_sub_right hbmass 1)
          (by positivity))
    · intro v
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
      rw [he]
      by_cases hy : y = 0
      · subst y
        simpa [w, e] using fixed_pairDigits_zero (p := p) x (2 * a x) (hafix x)
      · simp only [w, if_neg hy]
        have hl := hblift k (e (x, y))
        have hr : reduce (dvd_mul_left p (p ^ k)) (e (x, y)) = y := reduce_pairDigits x y
        dsimp only at hl
        rw [hr] at hl
        exact hl hy

private def crt {m n : ℕ} (h : m.Coprime n) :
    Residues (m * n) ≃+* Residues m × Residues n := by
  let c := ZMod.chineseRemainder h
  let f := mapCoords ((RingHom.fst (ZMod m) (ZMod n)).comp c.toRingHom)
  let g := mapCoords ((RingHom.snd (ZMod m) (ZMod n)).comp c.toRingHom)
  exact
    { toFun := fun x => (f x, g x)
      invFun := fun (x, y) => ⟨c.symm (x.re, y.re), c.symm (x.im, y.im)⟩
      left_inv := fun x => QuadraticAlgebra.ext (c.symm_apply_apply x.re) (c.symm_apply_apply x.im)
      right_inv := fun (x, y) => Prod.ext
        (QuadraticAlgebra.ext (congrArg Prod.fst (c.apply_symm_apply (x.re, y.re)))
          (congrArg Prod.fst (c.apply_symm_apply (x.im, y.im))))
        (QuadraticAlgebra.ext (congrArg Prod.snd (c.apply_symm_apply (x.re, y.re)))
          (congrArg Prod.snd (c.apply_symm_apply (x.im, y.im))))
      map_mul' := fun x y => Prod.ext (map_mul f x y) (map_mul g x y)
      map_add' := fun x y => Prod.ext (map_add f x y) (map_add g x y) }

@[simp] private lemma crt_omega {m n : ℕ} (h : m.Coprime n) :
    crt h (ω : Residues (m * n)) = (ω, ω) := by
  simp [crt]

private lemma fixed_pow_mul {R : Type} [Monoid R] (z x : R) {t : ℕ}
    (ht : z ^ t * x = x) (k : ℕ) : z ^ (t * k) * x = x := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ht]

/-- In the product of two residue rings, twice the product of the half-periods is
a period of each pair. The sums of reciprocal weights multiply. -/
private lemma hasWeights_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (hm : HasWeights m) (hn : HasWeights n) : HasWeights (m * n) := by
  obtain ⟨a, ha0, hapos, hamass, hafix⟩ := hm
  obtain ⟨b, hb0, hbpos, hbmass, hbfix⟩ := hn
  let e := crt h
  let w (v : Residues (m * n)) : ℕ := a (e v).1 * b (e v).2
  refine ⟨w, by simp [w, ha0, hb0], fun x => Nat.mul_pos (hapos _) (hbpos _), ?_, ?_⟩
  · have hs : (∑ v, (1 : ℚ) / w v) =
        (∑ x, (1 : ℚ) / a x) * (∑ y, (1 : ℚ) / b y) := by
      have he (v : Residues m × Residues n) : w (e.toEquiv.symm v) = a v.1 * b v.2 := by
        change a (e (e.symm v)).1 * b (e (e.symm v)).2 = _
        rw [e.apply_symm_apply]
      rw [← e.toEquiv.symm.sum_comp (fun v => (1 : ℚ) / w v), Fintype.sum_prod_type]
      simp only [he, Nat.cast_mul, ← one_div_mul_one_div]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hs, Nat.cast_mul]
    exact mul_le_mul hamass hbmass (by positivity) ((by positivity : (0 : ℚ) ≤ m).trans hamass)
  · intro v
    apply e.injective
    rw [map_mul, map_pow, show e ω = (ω, ω) from crt_omega h]
    apply Prod.ext
    · change (ω : Residues m) ^ (2 * w v) * (e v).1 = (e v).1
      rw [show 2 * w v = (2 * a (e v).1) * b (e v).2 by simp [w, Nat.mul_assoc]]
      exact fixed_pow_mul _ _ (hafix _) _
    · change (ω : Residues n) ^ (2 * w v) * (e v).2 = (e v).2
      rw [show 2 * w v = (2 * b (e v).2) * a (e v).1 by dsimp [w]; ac_rfl]
      exact fixed_pow_mul _ _ (hbfix _) _

private lemma hasWeights (n : ℕ) : ∀ [NeZero n], HasWeights n := by
  refine Nat.recOnPrimeCoprime (motive := fun n => ∀ [NeZero n], HasWeights n) ?_ ?_ ?_ n
  · intro h
    exact (h.out rfl).elim
  · intro p k hp _
    have : NeZero p := ⟨hp.ne_zero⟩
    exact hasWeights_prime_pow p hp k
  · intro a b ha hb h ihA ihB _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    exact hasWeights_coprime h ihA ihB

open OMA.S_oeis_a015134 (a orbit step)
open Function

private def repr {n : ℕ} (x : Residues n) : ℕ × ℕ := (x.re.val, x.im.val)

private lemma repr_injective (n : ℕ) [NeZero n] : Injective (@repr n) := by
  intro x y h
  exact QuadraticAlgebra.ext (ZMod.val_injective n (congrArg Prod.fst h))
    (ZMod.val_injective n (congrArg Prod.snd h))

private lemma repr_image (n : ℕ) [NeZero n] :
    Finset.univ.image (@repr n) = Finset.range n ×ˢ Finset.range n := by
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hi : x.re.val = i := congrArg Prod.fst hx
    have hj : x.im.val = j := congrArg Prod.snd hx
    exact ⟨hi ▸ x.re.val_lt, hj ▸ x.im.val_lt⟩
  · rintro ⟨hi, hj⟩
    exact ⟨⟨(i : ZMod n), (j : ZMod n)⟩,
      Prod.ext (ZMod.val_cast_of_lt hi) (ZMod.val_cast_of_lt hj)⟩

private lemma repr_step {n : ℕ} [NeZero n] (x : Residues n) :
    repr (ω * x) = step n (repr x) := by
  rcases x with ⟨i, j⟩
  simp [repr, step, ZMod.val_add]

private lemma repr_iterate {n : ℕ} [NeZero n] (x : Residues n) (k : ℕ) :
    repr (ω ^ k * x) = (step n)^[k] (repr x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, repr_step, ih, iterate_succ_apply']

private lemma repr_periodic {n t : ℕ} [NeZero n] {x : Residues n} (h : ω ^ t * x = x) :
    IsPeriodicPt (step n) t (repr x) := by
  change (step n)^[t] (repr x) = repr x
  rw [← repr_iterate, h]

private lemma orbit_card_eq_period {n : ℕ} [NeZero n] (x : Residues n)
    (hper : 0 < minimalPeriod (step n) (repr x)) :
    (orbit n (repr x)).card = minimalPeriod (step n) (repr x) := by
  let d := minimalPeriod (step n) (repr x)
  let c := (Finset.range d).image (fun i => (step n)^[i] (repr x))
  have hinj : Set.InjOn (fun i => (step n)^[i] (repr x)) ↑(Finset.range d) := by
    intro i hi j hj hij
    exact iterate_injOn_Iio_minimalPeriod
      (Finset.mem_range.mp (Finset.mem_coe.mp hi))
      (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
  have hc : c.card = d := by
    dsimp [c]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcsub : c ⊆ Finset.range n ×ˢ Finset.range n := by
    rw [← repr_image]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨ω ^ i * x, Finset.mem_univ _, repr_iterate x i⟩
  have hdle : d ≤ n * n := by
    simpa only [hc, Finset.card_product, Finset.card_range] using Finset.card_le_card hcsub
  have heq : orbit n (repr x) = c := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨i % d, Finset.mem_range.mpr (Nat.mod_lt _ hper),
        iterate_mod_minimalPeriod_eq⟩
    · exact Finset.image_mono _ (Finset.range_subset_range.mpr hdle)
  rw [heq, hc]

/-- Every nonzero point contributes the reciprocal of a period, and the zero
point contributes one. The total on each cycle is at most one. -/
private lemma count_from_weights (n : ℕ) [NeZero n] (h : HasWeights n) :
    ((n : ℚ) + 1) / 2 ≤ a n := by
  obtain ⟨b, hb0, hbpos, hbmass, hbfix⟩ := h
  let mass (x : Residues n) : ℚ := if x = 0 then 1 else 1 / (2 * (b x : ℚ))
  let label (x : Residues n) := orbit n (repr x)
  let labels : Finset (Finset (ℕ × ℕ)) := Finset.univ.image label
  have hpos (x : Residues n) : 0 < minimalPeriod (step n) (repr x) :=
    (repr_periodic (hbfix x)).minimalPeriod_pos (by have := hbpos x; omega)
  have hcard (x : Residues n) : (label x).card = minimalPeriod (step n) (repr x) :=
    orbit_card_eq_period x (hpos x)
  have hpoint (x : Residues n) : mass x ≤ 1 / ((label x).card : ℚ) := by
    by_cases hx : x = 0
    · subst x
      have hzero : (label 0).card = 1 := by
        have hfix : IsPeriodicPt (step n) 1 (repr (0 : Residues n)) := repr_periodic (by simp)
        rw [hcard]
        exact (hfix.minimalPeriod_le Nat.one_pos).antisymm (hpos 0)
      simp [mass, hzero]
    · have hle : (label x).card ≤ 2 * b x := by
        rw [hcard]
        exact (repr_periodic (hbfix x)).minimalPeriod_le (by have := hbpos x; omega)
      have hlt : 0 < (label x).card := (hcard x).symm ▸ hpos x
      have hr : ((label x).card : ℚ) ≤ (2 * (b x : ℚ)) := by exact_mod_cast hle
      simpa only [mass, if_neg hx] using one_div_le_one_div_of_le (by exact_mod_cast hlt) hr
  have htotal : ((∑ x, (1 : ℚ) / b x) + 1) / 2 = ∑ x, mass x := by
    have hm (x : Residues n) :
        mass x = ((1 : ℚ) / b x + (if x = 0 then 1 else 0)) / 2 := by
      by_cases hx : x = 0
      · subst x
        norm_num [mass, hb0]
      · simp only [mass, if_neg hx, add_zero]
        ring
    simp_rw [hm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hsum : (∑ x, mass x) ≤ (labels.card : ℚ) := by
    calc
      _ = ∑ o ∈ labels, ∑ x ∈ Finset.univ.filter (fun x => label x = o), mass x := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem label hx) _
      _ ≤ ∑ _o ∈ labels, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro o ho
        let s : Finset (Residues n) := Finset.univ.filter (fun x => label x = o)
        have hsubset : s.image (@repr n) ⊆ o := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          rw [← (Finset.mem_filter.mp hx).2]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
            (Nat.mul_pos (NeZero.pos n) (NeZero.pos n)), by simp⟩
        have hsc : s.card ≤ o.card := by
          rw [← Finset.card_image_of_injective s (repr_injective n)]
          exact Finset.card_le_card hsubset
        have hoc : 0 < o.card := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
          rw [hcard]
          exact hpos x
        calc
          (∑ x ∈ s, mass x) ≤ ∑ _x ∈ s, (1 : ℚ) / o.card := by
            apply Finset.sum_le_sum
            intro x hx
            rw [← (Finset.mem_filter.mp hx).2]
            exact hpoint x
          _ ≤ 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            exact (div_le_one₀ (by exact_mod_cast hoc)).mpr (by exact_mod_cast hsc)
      _ = (labels.card : ℚ) := by simp
  have hlabels : labels.card = a n := by
    dsimp [labels, label, a]
    rw [← repr_image n, Finset.image_image]
    rfl
  calc
    ((n : ℚ) + 1) / 2 ≤ ((∑ x, (1 : ℚ) / b x) + 1) / 2 := by gcongr
    _ = ∑ x, mass x := htotal
    _ ≤ (labels.card : ℚ) := hsum
    _ = a n := by rw [hlabels]

end OMA.FibonacciCycles

theorem OMA.solution : OMA.R_oeis_a015134_R1.H3 := by
  change ∀ n : ℕ, 1 ≤ n → ((n : ℚ) + 1) / 2 ≤ OMA.S_oeis_a015134.a n
  intro n hn
  have : NeZero n := ⟨by omega⟩
  exact OMA.FibonacciCycles.count_from_weights n (OMA.FibonacciCycles.hasWeights n)
