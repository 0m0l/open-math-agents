import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1
import Mathlib

namespace BealH1Aux

abbrev R := QuadraticAlgebra ℤ (-2) 1

open QuadraticAlgebra

lemma norm_eq (z : R) : z.norm = z.re * z.re + z.re * z.im + 2 * z.im * z.im := by
  rw [norm_def]; ring

lemma four_norm (z : R) : 4 * z.norm = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
  rw [norm_eq]; ring

lemma norm_nonneg (z : R) : 0 ≤ z.norm := by
  have := four_norm z; nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma norm_pos {z : R} (hz : z ≠ 0) : 0 < z.norm := by
  rcases (norm_nonneg z).lt_or_eq with h | h
  · exact h
  · exfalso; apply hz
    have h4 := four_norm z
    rw [← h] at h4
    have hi : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hr : z.re = 0 := by rw [hi] at h4; nlinarith [sq_nonneg (2 * z.re + z.im)]
    ext <;> simp [hr, hi]

/-- rounding: `x - n * rd x n ∈ [-n/2, n/2)` for `n > 0`. -/
def rd (x n : ℤ) : ℤ := (2 * x + n) / (2 * n)

lemma rd_spec (x n : ℤ) (hn : 0 < n) : |2 * (x - n * rd x n)| ≤ n := by
  unfold rd
  have h1 := Int.emod_def (2 * x + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * x + n) (by omega : (2 * n) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * x + n) (by omega : 0 < 2 * n)
  rw [abs_le]; constructor <;> nlinarith

noncomputable def quot (a b : R) : R :=
  let n := b.norm
  let w := a * star b
  let qb := rd w.im n
  let b' := w.im - n * qb
  let qa := (2 * w.re + b' + n) / (2 * n)
  ⟨qa, qb⟩

lemma star_mul_self (b : R) : b * star b = ((b.norm : ℤ) : R) := by
  rw [← algebraMap_norm_eq_mul_star]; rfl

lemma rem_norm_lt (a b : R) (hb : b ≠ 0) : (a - b * quot a b).norm < b.norm := by
  have hn := norm_pos hb
  set n := b.norm with hn_def
  set w := a * star b with hw
  have key : (a - b * quot a b) * star b = w - quot a b * ((n : ℤ) : R) := by
    rw [hw, sub_mul, mul_comm b, mul_assoc, star_mul_self]
  have hN : (a - b * quot a b).norm * n = (w - quot a b * ((n : ℤ) : R)).norm := by
    rw [← key, map_mul, QuadraticAlgebra.norm_star]
  set qb := rd w.im n with hqb
  set b' := w.im - n * qb with hb'
  set qa := (2 * w.re + b' + n) / (2 * n) with hqa
  have hq : quot a b = ⟨qa, qb⟩ := rfl
  have hre : (w - quot a b * ((n : ℤ) : R)).re = w.re - n * qa := by
    rw [hq]; simp; ring
  have him : (w - quot a b * ((n : ℤ) : R)).im = b' := by
    rw [hq, hb']; simp; ring
  have hB : |2 * b'| ≤ n := rd_spec w.im n hn
  have hA : |2 * (w.re - n * qa) + b'| ≤ n := by
    have h1 := Int.emod_def (2 * w.re + b' + n) (2 * n)
    have h2 := Int.emod_nonneg (2 * w.re + b' + n) (by omega : (2 * n) ≠ 0)
    have h3 := Int.emod_lt_of_pos (2 * w.re + b' + n) (by omega : 0 < 2 * n)
    rw [abs_le]; constructor <;> nlinarith
  have h4 := four_norm (w - quot a b * ((n : ℤ) : R))
  rw [hre, him] at h4
  rw [abs_le] at hA hB
  have hsqA : (2 * (w.re - n * qa) + b') ^ 2 ≤ n ^ 2 := by nlinarith
  have hsqB : (2 * b') ^ 2 ≤ n ^ 2 := by nlinarith
  have : 16 * ((a - b * quot a b).norm * n) < 16 * (n * n) := by
    rw [hN]; nlinarith
  have : (a - b * quot a b).norm * n < n * n := by linarith
  exact lt_of_mul_lt_mul_right this hn.le

noncomputable instance euclid : EuclideanDomain R :=
  { (inferInstance : CommRing R), (inferInstance : Nontrivial R) with
    quotient := fun a b => if b = 0 then 0 else quot a b
    quotient_zero := fun a => by simp
    remainder := fun a b => a - b * (if b = 0 then 0 else quot a b)
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := InvImage (· < ·) (fun z : R => z.norm.natAbs)
    r_wellFounded := (measure fun z : R => z.norm.natAbs).wf
    remainder_lt := fun a b hb => by
      simp only [if_neg hb, InvImage]
      have h1 := rem_norm_lt a b hb
      have h2 := norm_nonneg (a - b * quot a b)
      omega
    mul_left_not_lt := fun a b hb => by
      simp only [InvImage, map_mul, Int.natAbs_mul, not_lt]
      have := norm_pos hb
      have : 1 ≤ b.norm.natAbs := by omega
      exact Nat.le_mul_of_pos_right _ (by omega) }

lemma unit_cases {u : R} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h := isUnit_iff_norm_isUnit.mp hu
  rcases Int.isUnit_iff.mp h with h1 | h1
  · have h4 := four_norm u
    rw [h1] at h4
    have hlo : -1 < u.im := by nlinarith [sq_nonneg (2 * u.re + u.im)]
    have hhi : u.im < 1 := by nlinarith [sq_nonneg (2 * u.re + u.im)]
    have hi : u.im = 0 := by omega
    rw [hi] at h4
    have hlo' : -2 < u.re := by nlinarith
    have hhi' : u.re < 2 := by nlinarith
    have hne : u.re ≠ 0 := by rintro h0; rw [h0] at h4; norm_num at h4
    have : u.re = 1 ∨ u.re = -1 := by omega
    rcases this with h | h
    · left; ext <;> simp [h, hi]
    · right; ext <;> simp [h, hi]
  · have := norm_nonneg u; omega

end BealH1Aux

open BealH1Aux QuadraticAlgebra in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1.H1 := by
  intro z t r ht hr hcop hprimes hnorm
  classical
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [QuadraticAlgebra.norm_zero] at hnorm
    have : (0 : ℤ) < (t : ℤ) ^ r := by positivity
    omega
  have hcopInt : IsCoprime ((t : ℤ) ^ r) (7 * z.im ^ 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (p : ℤ) ∣ (t : ℤ) ^ r :=
      (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
    have h2 : (p : ℤ) ∣ 7 * z.im ^ 2 :=
      (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)
    have hpt : p ∣ t := by
      have : (p : ℤ) ∣ ((t ^ r : ℕ) : ℤ) := by push_cast; exact h1
      exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp this)
    have h14 := hprimes p hp hpt
    rcases hpi.dvd_or_dvd h2 with h7 | hy
    · have : p ∣ 7 := by exact_mod_cast h7
      have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this
      subst this; norm_num at h14
    · have hy' : (p : ℤ) ∣ z.im := hpi.dvd_of_dvd_pow hy
      have hN : (p : ℤ) ∣ z.re * z.re + z.re * z.im + 2 * z.im * z.im := by
        rw [← norm_eq, hnorm]; exact h1
      have hx2 : (p : ℤ) ∣ z.re * z.re := by
        have : (p : ℤ) ∣ z.re * z.im + 2 * z.im * z.im :=
          dvd_add (dvd_mul_of_dvd_right hy' _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy' _) _)
        have := dvd_sub hN this
        simpa [add_assoc] using this
      have hx : (p : ℤ) ∣ z.re := by
        rcases hpi.dvd_or_dvd hx2 with h | h <;> exact h
      have ha : p ∣ z.re.natAbs := Int.natCast_dvd.mp hx
      have hb : p ∣ z.im.natAbs := Int.natCast_dvd.mp hy'
      have := Nat.dvd_gcd ha hb
      rw [hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hzz : IsCoprime z (star z) := by
    apply isCoprime_of_dvd
    · rintro ⟨h, -⟩; exact hz0 h
    · intro d hd _ hdz hds
      apply hd
      rw [isUnit_iff_norm_isUnit]
      apply hcopInt.isUnit_of_dvd'
      · rw [← hnorm]; exact map_dvd QuadraticAlgebra.norm hdz
      · have h2 := map_dvd QuadraticAlgebra.norm (dvd_sub hdz hds)
        convert h2 using 1
        rw [norm_eq]; simp; ring
  have hmul : z * star z = (t : R) ^ r := by
    rw [← algebraMap_norm_eq_mul_star, hnorm]; simp
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hzz hmul
  have hnd : d.norm ^ r = (t : ℤ) ^ r := by
    rw [← hnorm, ← hu, map_mul, map_pow]
    rcases unit_cases u.isUnit with h1 | h1 <;> rw [h1] <;> simp
  have hdt : d.norm = (t : ℤ) :=
    (pow_left_inj₀ (norm_nonneg d) (by positivity) hr.ne').mp hnd
  refine ⟨d, hdt, ?_⟩
  rcases unit_cases u.isUnit with h1 | h1
  · left; rw [← hu, h1, mul_one]
  · right; rw [← hu, h1]; ring
