import OMAReductions.R_oeis_a270559_R1_H2_R3
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Proof of `oeis-a270559.R1.H2.R3.H1` (Representation count by `a^2 + 2*b^2 = 8*r + 1`)

We equip `Zsqrtd (-2)` with a direct integer-arithmetic `EuclideanDomain` structure
using rounded division `roundDiv a d = (2 * a + d) / (2 * d)`, which gives
`4 * (qMod x y).norm * y.norm ≤ 3 * y.norm^2 < 4 * y.norm^2`.
Then we prove the exact representation count for every odd `N ≥ 1` whose inert
prime factors (`p ≡ 5, 7 mod 8`) occur to even exponents by strong induction on `N`:
- For `p ≡ 5, 7 mod 8`, `ZMod.exists_sq_eq_neg_two_iff` shows `p` is inert, so
  multiplication by `p` gives a bijection `{w // w.norm = N / p^2} ≃ {z // z.norm = N}`.
- For `p ≡ 1, 3 mod 8`, `ZMod.exists_sq_eq_neg_two_iff` and `EuclideanDomain.gcd`
  yield a prime `π` of norm `p` with `¬ Associated π (star π)`, and
  `(i, w) ↦ π^i * (star π)^(k - i) * w` gives a bijection
  `Fin (k + 1) × {w // w.norm = M} ≃ {z // z.norm = p^k * M}`.
-/

namespace OMA.P_oeis_a270559_R1_H2_R3_H1

open Finset

private abbrev R := Zsqrtd (-2)

private lemma norm_eq (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma norm_nonneg' (z : R) : 0 ≤ z.norm := by
  rw [norm_eq]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma norm_eq_zero_iff' (z : R) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [norm_eq] at h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    ext <;> assumption
  · rintro rfl
    exact Zsqrtd.norm_zero

private lemma norm_pos_iff (z : R) : 0 < z.norm ↔ z ≠ 0 := by
  have h0 := norm_nonneg' z
  have hz := norm_eq_zero_iff' z
  constructor
  · intro hp h0'; rw [h0', Zsqrtd.norm_zero] at hp; omega
  · intro hne; exact lt_of_le_of_ne h0 (fun h => hne (hz.mp h.symm))

private instance instNoZeroDivisorsR : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_eq_zero_iff' a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff' b).mp hb)

private instance instIsDomainR : IsDomain R := {}

private lemma norm_eq_one_iff_pm (z : R) : z.norm = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    rw [norm_eq] at h
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hre2 : z.re ^ 2 = 1 := by nlinarith
    have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hre2
    rcases hre with hr | hr
    · left; ext <;> simp [hr, him]
    · right; ext <;> simp [hr, him]
  · rintro (rfl | rfl)
    · exact Zsqrtd.norm_one
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_one]

private lemma isUnit_iff_pm (z : R) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  rw [← Zsqrtd.norm_eq_one_iff' (by omega : (-2 : ℤ) ≤ 0), norm_eq_one_iff_pm]

private lemma associated_iff_pm {x y : R} : Associated x y ↔ y = x ∨ y = -x := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases (isUnit_iff_pm (u : R)).mp u.isUnit with h | h
    · left; simp [h]
    · right; simp [h]
  · rintro (h | h)
    · rw [h]
    · rw [h]; exact ⟨-1, by simp⟩

-- Pure integer rounded division for EuclideanDomain Zsqrtd (-2)
private def roundDiv (a d : ℤ) : ℤ := (2 * a + d) / (2 * d)

private lemma roundDiv_bound (a d : ℤ) (hd : 0 < d) :
    (2 * (a - d * roundDiv a d)) ^ 2 ≤ d ^ 2 := by
  unfold roundDiv
  set q := (2 * a + d) / (2 * d)
  set r := (2 * a + d) % (2 * d)
  have h2d : 0 < 2 * d := by omega
  have hdiv : 2 * d * q + r = 2 * a + d := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * a + d) (by omega)
  have hr1 : r < 2 * d := Int.emod_lt_of_pos (2 * a + d) h2d
  have heq : 2 * (a - d * q) = r - d := by linarith
  rw [heq]
  nlinarith

private def qDiv (x y : R) : R :=
  if y = 0 then 0 else
  let z := x * star y
  let d := y.norm
  ⟨roundDiv z.re d, roundDiv z.im d⟩

private def qMod (x y : R) : R := x - y * qDiv x y

private lemma norm_qMod_lt (x : R) {y : R} (hy : y ≠ 0) :
    (qMod x y).norm < y.norm := by
  have hd : 0 < y.norm := (norm_pos_iff y).mpr hy
  set d := y.norm
  set z := x * star y
  have hq : qDiv x y = ⟨roundDiv z.re d, roundDiv z.im d⟩ := by
    simp [qDiv, hy, z, d]
  set u := qMod x y
  have huz : u * star y = z - (d : R) * qDiv x y := by
    have hmul : y * star y = (d : R) := (Zsqrtd.norm_eq_mul_conj y).symm
    calc u * star y = (x - y * qDiv x y) * star y := rfl
      _ = x * star y - (y * star y) * qDiv x y := by ring
      _ = z - (d : R) * qDiv x y := by rw [hmul]
  have hre : (u * star y).re = z.re - d * roundDiv z.re d := by
    rw [huz, hq]; simp
  have him : (u * star y).im = z.im - d * roundDiv z.im d := by
    rw [huz, hq]; simp
  have h4re : (2 * (u * star y).re) ^ 2 ≤ d ^ 2 := by
    rw [hre]; exact roundDiv_bound z.re d hd
  have h4im : (2 * (u * star y).im) ^ 2 ≤ d ^ 2 := by
    rw [him]; exact roundDiv_bound z.im d hd
  have hnorm_prod : (u * star y).norm = u.norm * d := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have h4norm : 4 * (u.norm * d) ≤ 3 * d ^ 2 := by
    rw [← hnorm_prod, norm_eq]
    nlinarith
  nlinarith

private lemma natAbs_norm_qMod_lt (x : R) {y : R} (hy : y ≠ 0) :
    (qMod x y).norm.natAbs < y.norm.natAbs := by
  have hlt := norm_qMod_lt x hy
  have h1 := norm_nonneg' (qMod x y)
  have h2 := norm_nonneg' y
  omega

private noncomputable instance instEuclideanDomainR : EuclideanDomain R where
  quotient := qDiv
  quotient_zero x := by simp [qDiv]
  remainder := qMod
  quotient_mul_add_remainder_eq x y := by simp [qMod]
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : R => a.norm.natAbs) wellFounded_lt
  remainder_lt x y hy := natAbs_norm_qMod_lt x hy
  mul_left_not_lt a b hb := by
    show ¬ (a * b).norm.natAbs < a.norm.natAbs
    have hbpos : 1 ≤ b.norm := (norm_pos_iff b).mpr hb
    have hanon : 0 ≤ a.norm := norm_nonneg' a
    have hmul : (a * b).norm = a.norm * b.norm := Zsqrtd.norm_mul a b
    have hle : a.norm ≤ (a * b).norm := by nlinarith
    have h1 : 0 ≤ (a * b).norm := norm_nonneg' (a * b)
    omega

private lemma norm_pow (z : R) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma prime_of_norm_prime {π : R} {p : ℕ} (hp : p.Prime) (hnorm : π.norm = (p : ℤ)) :
    Prime π := by
  rw [← irreducible_iff_prime]
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff' (by omega : (-2 : ℤ) ≤ 0), hnorm]
    exact_mod_cast hp.ne_one
  · intro a b hab
    have hm : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha0 := norm_nonneg' a
    have hb0 := norm_nonneg' b
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      zify
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0, hm]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with ha1 | hap
    · left
      rw [← Zsqrtd.norm_eq_one_iff]
      exact ha1
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hnat
        have := hp.pos
        nlinarith
      rw [← Zsqrtd.norm_eq_one_iff]
      exact hb1

-- Inert primes: p ≡ 5 or 7 (mod 8)
private lemma inert_dvd_of_dvd_norm {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) {z : R} (hdvd : (p : ℤ) ∣ z.norm) :
    (p : R) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have h0 : ((z.re : ZMod p) ^ 2 + 2 * (z.im : ZMod p) ^ 2) = 0 := by
    have hcast : ((z.norm : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm p).mpr hdvd
    rw [norm_eq] at hcast
    push_cast at hcast
    exact hcast
  have him0 : (z.im : ZMod p) = 0 := by
    by_contra hne
    apply hnsq
    refine ⟨(z.re : ZMod p) * (z.im : ZMod p)⁻¹, ?_⟩
    have hinv : (z.im : ZMod p) * (z.im : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne
    have hsq : ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) ^ 2 =
        (z.re : ZMod p) ^ 2 * ((z.im : ZMod p)⁻¹) ^ 2 := by ring
    have h1 : (z.re : ZMod p) ^ 2 = -(2 * (z.im : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
    rw [← sq, hsq, h1]
    symm
    calc -(2 * (z.im : ZMod p) ^ 2) * ((z.im : ZMod p)⁻¹) ^ 2
        = -2 * ((z.im : ZMod p) * (z.im : ZMod p)⁻¹) ^ 2 := by ring
      _ = -2 := by rw [hinv]; ring
  have hre0 : (z.re : ZMod p) = 0 := by
    rw [him0] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    exact sq_eq_zero_iff.mp h0
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0
  refine ⟨⟨a, b⟩, ?_⟩
  ext
  · simp [ha]
  · simp [hb]

-- Split primes: p ≡ 1 or 3 (mod 8)
private lemma split_prime_exists {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : R, π.norm = (p : ℤ) ∧ Prime π ∧ Prime (star π) ∧ ¬ Associated π (star π) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  let c : ℤ := (x.val : ℤ)
  have hc : (p : ℤ) ∣ c ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [c]
    have hx' : x * x = -2 := hx.symm
    have hval : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    rw [hval, sq, hx']
    ring
  let α : R := ⟨c, 1⟩
  let π : R := EuclideanDomain.gcd (p : R) α
  have hπp : π ∣ (p : R) := EuclideanDomain.gcd_dvd_left (p : R) α
  have hπα : π ∣ α := EuclideanDomain.gcd_dvd_right (p : R) α
  have hnorm_dvd : π.norm ∣ (p : ℤ) ^ 2 := by
    obtain ⟨q, hq⟩ := hπp
    refine ⟨q.norm, ?_⟩
    have := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul] at this
    simpa [sq] using this
  have hπ_nonneg := norm_nonneg' π
  have hnot_p2 : π.norm ≠ (p : ℤ) ^ 2 := by
    intro hp2eq
    obtain ⟨q, hq⟩ := hπp
    have hqnorm : q.norm = 1 := by
      have := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, hp2eq] at this
      have hppos : (0 : ℤ) < (p : ℤ) ^ 2 := by
        have hp' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        positivity
      nlinarith
    have hqu : IsUnit q := (Zsqrtd.norm_eq_one_iff' (by omega : (-2 : ℤ) ≤ 0) q).mp hqnorm
    have hp_dvd_α : (p : R) ∣ α := by
      obtain ⟨r, hr⟩ := hπα
      obtain ⟨u, rfl⟩ := hqu
      refine ⟨(u⁻¹ : Rˣ) * r, ?_⟩
      calc α = π * r := hr
        _ = (π * u) * ((u⁻¹ : Rˣ) * r) := by
          rw [mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]
        _ = (p : R) * ((u⁻¹ : Rˣ) * r) := by rw [← hq]
    obtain ⟨w, hw⟩ := hp_dvd_α
    have him : (1 : ℤ) = (p : ℤ) * w.im := by
      have := congrArg Zsqrtd.im hw
      simpa [α] using this
    have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : (p : ℤ) ∣ 1 := ⟨w.im, him⟩
    have := Int.le_of_dvd (by decide) h1
    omega
  have hnot_1 : π.norm ≠ 1 := by
    intro h1eq
    have hπu : IsUnit π := (Zsqrtd.norm_eq_one_iff' (by omega : (-2 : ℤ) ≤ 0) π).mp h1eq
    obtain ⟨u, hu⟩ := hπu
    have hbez : π = (p : R) * EuclideanDomain.gcdA (p : R) α + α * EuclideanDomain.gcdB (p : R) α :=
      EuclideanDomain.gcd_eq_gcd_ab (p : R) α
    set A := EuclideanDomain.gcdA (p : R) α
    set B := EuclideanDomain.gcdB (p : R) α
    have hαmul : α * star α = ((c ^ 2 + 2 : ℤ) : R) := by
      rw [← Zsqrtd.norm_eq_mul_conj, norm_eq]; simp [α]
    obtain ⟨k, hk⟩ := hc
    have hmul : π * star α = (p : R) * (A * star α + (k : R) * B) := by
      calc π * star α = ((p : R) * A + α * B) * star α := by rw [hbez]
        _ = (p : R) * (A * star α) + (α * star α) * B := by ring
        _ = (p : R) * (A * star α) + ((c ^ 2 + 2 : ℤ) : R) * B := by rw [hαmul]
        _ = (p : R) * (A * star α) + ((p : ℤ) * k : ℤ) * B := by rw [hk]
        _ = (p : R) * (A * star α + (k : R) * B) := by push_cast; ring
    have hp_dvd_star : (p : R) ∣ star α := by
      refine ⟨(u⁻¹ : Rˣ) * (A * star α + (k : R) * B), ?_⟩
      calc star α = ((u⁻¹ : Rˣ) : R) * (π * star α) := by
            rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : Rˣ) : R) * ((p : R) * (A * star α + (k : R) * B)) := by rw [hmul]
        _ = (p : R) * (((u⁻¹ : Rˣ) : R) * (A * star α + (k : R) * B)) := by ring
    obtain ⟨w, hw⟩ := hp_dvd_star
    have him : (-1 : ℤ) = (p : ℤ) * w.im := by
      have := congrArg Zsqrtd.im hw
      simpa [α] using this
    have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
    have := Int.le_of_dvd (by decide) h1
    omega
  have hπnorm : π.norm = (p : ℤ) := by
    have hnat : π.norm.natAbs ∣ p ^ 2 := by
      have : ((π.norm.natAbs : ℤ)) ∣ (p : ℤ) ^ 2 := by
        rwa [Int.natCast_natAbs, abs_of_nonneg hπ_nonneg]
      exact_mod_cast this
    rw [Nat.dvd_prime_pow hp] at hnat
    obtain ⟨i, hi, heq⟩ := hnat
    have hcas : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcas with rfl | rfl | rfl
    · exfalso; apply hnot_1; simp only [pow_zero] at heq; omega
    · simp only [pow_one] at heq; omega
    · exfalso; apply hnot_p2; zify at heq; rw [abs_of_nonneg hπ_nonneg] at heq; exact heq
  have hstar_norm : (star π).norm = (p : ℤ) := by rw [Zsqrtd.norm_conj, hπnorm]
  have hnot_assoc : ¬ Associated π (star π) := by
    rw [associated_iff_pm]
    rintro (h1 | h2)
    · have him : π.im = 0 := by
        have := congrArg Zsqrtd.im h1
        change -π.im = π.im at this
        omega
      have hsq : π.re ^ 2 = (p : ℤ) := by
        rw [norm_eq, him] at hπnorm; linarith
      have hnat : π.re.natAbs * π.re.natAbs = p := by
        zify; rw [← sq, sq_abs]; exact hsq
      rcases hp.eq_one_or_self_of_dvd π.re.natAbs ⟨π.re.natAbs, hnat.symm⟩ with h | h
      · rw [h] at hnat; exact hp.ne_one hnat.symm
      · rw [h] at hnat; have := hp.two_le; nlinarith
    · have hre : π.re = 0 := by
        have := congrArg Zsqrtd.re h2
        change π.re = -π.re at this
        omega
      have h2m : 2 * π.im ^ 2 = (p : ℤ) := by
        rw [norm_eq, hre] at hπnorm; linarith
      have hdvd2 : (2 : ℤ) ∣ (p : ℤ) := ⟨π.im ^ 2, h2m.symm⟩
      have hdvd2' : 2 ∣ p := by exact_mod_cast hdvd2
      rcases hp.eq_one_or_self_of_dvd 2 hdvd2' with h | h
      · omega
      · exact hp2 h.symm
  exact ⟨π, hπnorm, prime_of_norm_prime hp hπnorm, prime_of_norm_prime hp hstar_norm, hnot_assoc⟩

-- Key bijection for split primes: Fin (k + 1) × {w // w.norm = M} ≃ {z // z.norm = p^k * M}
private lemma split_prime_card {p k M : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) (hndvd : ¬ p ∣ M) :
    Nat.card {z : R // z.norm = ((p ^ k * M : ℕ) : ℤ)} =
      (k + 1) * Nat.card {w : R // w.norm = (M : ℤ)} := by
  obtain ⟨π, hπnorm, hπP, hsπP, hna⟩ := split_prime_exists hp hmod
  have hmul_p : π * star π = (p : R) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hπnorm]; simp
  have hπ_ndvd_star : ¬ π ∣ star π := fun hd => by
    have hsame : (star π).norm = π.norm := Zsqrtd.norm_conj π
    obtain ⟨u, hu⟩ := hd
    have hun : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hsame] at this
      have hppos : (0 : ℤ) < π.norm := by rw [hπnorm]; exact_mod_cast hp.pos
      nlinarith
    exact hna ⟨((Zsqrtd.norm_eq_one_iff' (by omega : (-2 : ℤ) ≤ 0) u).mp hun).unit, hu.symm⟩
  have hndvd_w : ∀ w : R, w.norm = (M : ℤ) → ¬ π ∣ w ∧ ¬ star π ∣ w := fun w hw => by
    constructor
    · rintro ⟨q, rfl⟩
      rw [Zsqrtd.norm_mul, hπnorm] at hw
      have hq0 := norm_nonneg' q
      apply hndvd
      refine ⟨q.norm.natAbs, ?_⟩
      zify; rw [abs_of_nonneg hq0]; exact hw.symm
    · rintro ⟨q, rfl⟩
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπnorm] at hw
      have hq0 := norm_nonneg' q
      apply hndvd
      refine ⟨q.norm.natAbs, ?_⟩
      zify; rw [abs_of_nonneg hq0]; exact hw.symm
  let Φ : Fin (k + 1) × {w : R // w.norm = (M : ℤ)} → {z : R // z.norm = ((p ^ k * M : ℕ) : ℤ)} :=
    fun ⟨i, w⟩ => ⟨π ^ i.val * (star π) ^ (k - i.val) * w.1, by
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow, norm_pow, Zsqrtd.norm_conj, hπnorm, w.2,
          ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
      push_cast; ring⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ heq
    have hv : π ^ i₁.val * (star π) ^ (k - i₁.val) * w₁.1 =
        π ^ i₂.val * (star π) ^ (k - i₂.val) * w₂.1 := congrArg Subtype.val heq
    have hπ0 : π ≠ 0 := hπP.ne_zero
    have hs0 : star π ≠ 0 := hsπP.ne_zero
    have hno_lt : ∀ (a b : Fin (k + 1)) (u v : {w : R // w.norm = (M : ℤ)}),
        π ^ a.val * (star π) ^ (k - a.val) * u.1 = π ^ b.val * (star π) ^ (k - b.val) * v.1 →
        a.val < b.val → False := by
      intro a b u v h hab
      have hle_b : b.val ≤ k := Nat.lt_succ_iff.mp b.isLt
      have h1 : k - a.val = (k - b.val) + (b.val - a.val) := by omega
      have h2 : b.val = a.val + (b.val - a.val) := by omega
      have hrew : (π ^ a.val * (star π) ^ (k - b.val)) * ((star π) ^ (b.val - a.val) * u.1) =
          (π ^ a.val * (star π) ^ (k - b.val)) * (π ^ (b.val - a.val) * v.1) := by
        calc (π ^ a.val * (star π) ^ (k - b.val)) * ((star π) ^ (b.val - a.val) * u.1)
            = π ^ a.val * ((star π) ^ (k - b.val) * (star π) ^ (b.val - a.val)) * u.1 := by ring
          _ = π ^ a.val * (star π) ^ (k - a.val) * u.1 := by rw [← pow_add, ← h1]
          _ = π ^ b.val * (star π) ^ (k - b.val) * v.1 := h
          _ = (π ^ a.val * π ^ (b.val - a.val)) * (star π) ^ (k - b.val) * v.1 := by rw [← pow_add, ← h2]
          _ = (π ^ a.val * (star π) ^ (k - b.val)) * (π ^ (b.val - a.val) * v.1) := by ring
      have hcancel := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hs0)) hrew
      have hpos : 0 < b.val - a.val := by omega
      have hπdvd : π ∣ (star π) ^ (b.val - a.val) * u.1 := by
        rw [hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _
      rcases hπP.dvd_or_dvd hπdvd with hpow | hu
      · exact hπ_ndvd_star (hπP.dvd_of_dvd_pow hpow)
      · exact (hndvd_w u.1 u.2).1 hu
    have hi_eq : i₁ = i₂ := by
      apply Fin.ext
      rcases lt_trichotomy i₁.val i₂.val with hlt | he | hgt
      · exact (hno_lt i₁ i₂ w₁ w₂ hv hlt).elim
      · exact he
      · exact (hno_lt i₂ i₁ w₂ w₁ hv.symm hgt).elim
    subst hi_eq
    have hw_eq : w₁.1 = w₂.1 :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hs0)) hv
    exact Prod.ext rfl (Subtype.ext hw_eq)
  have hΦ_surj : Function.Surjective Φ := by
    have haux : ∀ m : ℕ, ∀ z : R, z.norm = ((p ^ m * M : ℕ) : ℤ) →
        ∃ (i : Fin (m + 1)) (w : {w : R // w.norm = (M : ℤ)}),
          π ^ i.val * (star π) ^ (m - i.val) * w.1 = z := by
      intro m
      induction m with
      | zero =>
        intro z hz
        simp only [pow_zero, one_mul] at hz
        exact ⟨⟨0, by omega⟩, ⟨z, hz⟩, by simp⟩
      | succ m ih =>
        intro z hz
        have hπ_dvd_prod : π ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hz]
          push_cast
          refine ⟨star π * ((p : R) ^ m * (M : R)), ?_⟩
          calc (p : R) ^ (m + 1) * (M : R)
              = (p : R) * ((p : R) ^ m * (M : R)) := by rw [pow_succ']; ring
            _ = (π * star π) * ((p : R) ^ m * (M : R)) := by rw [← hmul_p]
            _ = π * (star π * ((p : R) ^ m * (M : R))) := by ring
        rcases hπP.dvd_or_dvd hπ_dvd_prod with ⟨z', hz'⟩ | ⟨z', hz'⟩
        · have hz'norm : z'.norm = ((p ^ m * M : ℕ) : ℤ) := by
            have := congrArg Zsqrtd.norm hz'
            rw [hz, Zsqrtd.norm_mul, hπnorm] at this
            push_cast at this ⊢
            rw [pow_succ'] at this
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            exact mul_left_cancel₀ hp0 (by linarith)
          obtain ⟨i, w, hiw⟩ := ih z' hz'norm
          refine ⟨⟨i.val + 1, by omega⟩, w, ?_⟩
          have hsub : m + 1 - (i.val + 1) = m - i.val := by omega
          rw [hsub, pow_succ']
          calc π * π ^ i.val * star π ^ (m - i.val) * w.1
              = π * (π ^ i.val * star π ^ (m - i.val) * w.1) := by ring
            _ = π * z' := by rw [hiw]
            _ = z := hz'.symm
        · have hz_eq : z = star π * star z' := by
            have := congrArg star hz'
            simpa [star_mul, mul_comm] using this
          have hz'norm : (star z').norm = ((p ^ m * M : ℕ) : ℤ) := by
            have := congrArg Zsqrtd.norm hz_eq
            rw [hz, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπnorm] at this
            push_cast at this ⊢
            rw [pow_succ'] at this
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            exact mul_left_cancel₀ hp0 (by linarith)
          obtain ⟨i, w, hiw⟩ := ih (star z') hz'norm
          refine ⟨⟨i.val, by omega⟩, w, ?_⟩
          have hsub : m + 1 - i.val = (m - i.val) + 1 := by omega
          rw [hsub, pow_succ']
          calc π ^ i.val * (star π * star π ^ (m - i.val)) * w.1
              = star π * (π ^ i.val * star π ^ (m - i.val) * w.1) := by ring
            _ = star π * star z' := by rw [hiw]
            _ = z := hz_eq.symm
    intro ⟨z, hz⟩
    obtain ⟨i, w, hiw⟩ := haux k z hz
    exact ⟨(i, w), Subtype.ext hiw⟩
  have heq : Nat.card {z : R // z.norm = ((p ^ k * M : ℕ) : ℤ)} =
      Nat.card (Fin (k + 1) × {w : R // w.norm = (M : ℤ)}) :=
    (Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)).symm
  rw [heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

-- Inert prime step: multiplication by p gives a bijection {w // w.norm = M} ≃ {z // z.norm = p^2 * M}
private lemma inert_prime_card {p M : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    Nat.card {z : R // z.norm = ((p ^ 2 * M : ℕ) : ℤ)} =
      Nat.card {w : R // w.norm = (M : ℤ)} := by
  let Ψ : {w : R // w.norm = (M : ℤ)} → {z : R // z.norm = ((p ^ 2 * M : ℕ) : ℤ)} :=
    fun w => ⟨(p : R) * w.1, by
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, w.2]
      push_cast; ring⟩
  have hΨ_inj : Function.Injective Ψ := by
    intro w₁ w₂ heq
    have hv : (p : R) * w₁.1 = (p : R) * w₂.1 := congrArg Subtype.val heq
    have hp0 : (p : R) ≠ 0 := by
      intro h0
      have := congrArg Zsqrtd.re h0
      change (p : ℤ) = 0 at this
      exact hp.ne_zero (by exact_mod_cast this)
    exact Subtype.ext (mul_left_cancel₀ hp0 hv)
  have hΨ_surj : Function.Surjective Ψ := by
    intro ⟨z, hz⟩
    have hdvd_norm : (p : ℤ) ∣ z.norm := by
      rw [hz]; push_cast; refine ⟨(p : ℤ) * (M : ℤ), by ring⟩
    obtain ⟨w, hw⟩ := inert_dvd_of_dvd_norm hp hmod hdvd_norm
    have hwnorm : w.norm = (M : ℤ) := by
      have := congrArg Zsqrtd.norm hw
      rw [hz, Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at this
      push_cast at this
      have hp2 : (p : ℤ) * (p : ℤ) ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)
      exact mul_left_cancel₀ hp2 (by linarith)
    exact ⟨⟨w, hwnorm⟩, Subtype.ext hw.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩)).symm

private lemma card_norm_one : Nat.card {z : R // z.norm = 1} = 2 := by
  let e : Bool → {z : R // z.norm = 1} := fun b =>
    if b then ⟨1, Zsqrtd.norm_one⟩ else ⟨-1, by rw [Zsqrtd.norm_neg, Zsqrtd.norm_one]⟩
  have hinj : Function.Injective e := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have := congrArg (fun x : {z : R // z.norm = 1} => x.1.re) h
      simp [e] at this
    · exfalso
      have := congrArg (fun x : {z : R // z.norm = 1} => x.1.re) h
      simp [e] at this
    · rfl
  have hsurj : Function.Surjective e := by
    rintro ⟨z, hz⟩
    rcases (norm_eq_one_iff_pm z).mp hz with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  rw [(Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)).symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_norm_odd (N : ℕ) (hodd : Odd N)
    (hinert : ∀ p ∈ N.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)) :
    Nat.card {z : R // z.norm = (N : ℤ)} =
      2 * ∏ p ∈ N.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3), (N.factorization p + 1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hNpos : 0 < N := by rcases hodd with ⟨m, rfl⟩; omega
    by_cases hN1 : N = 1
    · subst hN1
      simp only [Nat.cast_one, Nat.primeFactors_one, filter_empty, prod_empty, mul_one]
      exact card_norm_one
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hNpos.ne'⟩
      have hp_odd : p % 2 = 1 := by
        rcases hodd with ⟨m, hm⟩
        by_contra h
        have h2 : 2 ∣ p := by omega
        have hp2 : p = 2 := (hp.eq_one_or_self_of_dvd 2 h2).resolve_left (by decide) |>.symm
        rw [hp2, hm] at hp_dvd
        omega
      have hp_mod : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p % 8 = 5 ∨ p % 8 = 7) := by omega
      set k := N.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hNpos.ne' hp_dvd
      rcases hp_mod with h13 | h57
      · -- Split prime p ≡ 1 or 3 (mod 8)
        have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
        let M := N / p ^ k
        have hNM : p ^ k * M = N := Nat.mul_div_cancel' hpk_dvd
        have hMpos : 0 < M := by
          by_contra h0
          have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
          rw [hM0, mul_zero] at hNM
          omega
        have hMlt : M < N := by
          have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
          nlinarith
        have hM_ndvd : ¬ p ∣ M := by
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ N := by
            rw [← hNM, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpm
          have hle := (hp.pow_dvd_iff_le_factorization hNpos.ne').mp hpk1
          omega
        have hModd : Odd M := by
          rcases hodd with ⟨m, hm⟩
          by_contra hne
          rw [Nat.not_odd_iff_even] at hne
          obtain ⟨t, ht⟩ := hne
          have h2M : 2 ∣ M := ⟨t, by omega⟩
          have h2N : 2 ∣ N := dvd_trans h2M ⟨p ^ k, by linarith⟩
          omega
        have hfact_eq : ∀ q, q ≠ p → N.factorization q = M.factorization q := fun q hqp => by
          rw [← hNM, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hMpos.ne',
              Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        have hpf_eq : N.primeFactors = insert p M.primeFactors := by
          rw [← hNM, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hMpos.ne',
              Nat.primeFactors_pow p hk_pos.ne', hp.primeFactors]
          ext q; simp
        have hp_not_M : p ∉ M.primeFactors := fun hm => hM_ndvd (Nat.dvd_of_mem_primeFactors hm)
        have hM_inert : ∀ q ∈ M.primeFactors, (q % 8 = 5 ∨ q % 8 = 7) → Even (M.factorization q) := by
          intro q hqM hq57
          have hqp : q ≠ p := fun h => hp_not_M (h ▸ hqM)
          rw [← hfact_eq q hqp]
          exact hinert q (by rw [hpf_eq]; exact mem_insert_of_mem hqM) hq57
        have hIH := ih M hMlt hModd hM_inert
        have hcard := split_prime_card (k := k) hp h13 hM_ndvd
        rw [hNM] at hcard
        rw [hcard, hIH]
        have hfilt : N.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3) =
            insert p (M.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3)) := by
          rw [hpf_eq, filter_insert, if_pos h13]
        have hp_not_filt : p ∉ M.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3) :=
          fun h => hp_not_M (mem_filter.mp h).1
        rw [hfilt, prod_insert hp_not_filt]
        have hprod_eq : ∏ q ∈ M.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3), (N.factorization q + 1) =
            ∏ q ∈ M.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3), (M.factorization q + 1) := by
          refine prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp_not_filt (h ▸ hq)
          rw [hfact_eq q hqp]
        rw [hprod_eq]
        ring
      · -- Inert prime p ≡ 5 or 7 (mod 8)
        have hk_ev : Even k := hinert p hp_mem h57
        have hk_ge2 : 2 ≤ k := by rcases hk_ev with ⟨j, hj⟩; omega
        have hp2_dvd : p ^ 2 ∣ N := (hp.pow_dvd_iff_le_factorization hNpos.ne').mpr hk_ge2
        let M := N / p ^ 2
        have hNM : p ^ 2 * M = N := Nat.mul_div_cancel' hp2_dvd
        have hMpos : 0 < M := by
          by_contra h0
          have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
          rw [hM0, mul_zero] at hNM
          omega
        have hMlt : M < N := by
          have hgt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
          nlinarith
        have hModd : Odd M := by
          rcases hodd with ⟨m, hm⟩
          by_contra hne
          rw [Nat.not_odd_iff_even] at hne
          obtain ⟨t, ht⟩ := hne
          have h2M : 2 ∣ M := ⟨t, by omega⟩
          have h2N : 2 ∣ N := dvd_trans h2M ⟨p ^ 2, by linarith⟩
          omega
        have hfact_eq : ∀ q, q ≠ p → N.factorization q = M.factorization q := fun q hqp => by
          rw [← hNM, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hMpos.ne',
              Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        have hfact_p : N.factorization p = M.factorization p + 2 := by
          rw [← hNM, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hMpos.ne',
              Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same, add_comm]
        have hM_inert : ∀ q ∈ M.primeFactors, (q % 8 = 5 ∨ q % 8 = 7) → Even (M.factorization q) := by
          intro q hqM hq57
          by_cases hqp : q = p
          · subst hqp
            rcases hk_ev with ⟨j, hj⟩
            exact ⟨j - 1, by omega⟩
          · rw [← hfact_eq q hqp]
            have hqN : q ∈ N.primeFactors := by
              rw [← hNM, Nat.primeFactors_mul (pow_ne_zero 2 hp.ne_zero) hMpos.ne']
              exact mem_union_right _ hqM
            exact hinert q hqN hq57
        have hIH := ih M hMlt hModd hM_inert
        have hcard := inert_prime_card (M := M) hp h57
        rw [hNM] at hcard
        rw [hcard, hIH]
        have hfilt_eq : N.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3) =
            M.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3) := by
          rw [← hNM, Nat.primeFactors_mul (pow_ne_zero 2 hp.ne_zero) hMpos.ne',
              Nat.primeFactors_pow p (by decide), hp.primeFactors]
          ext q; simp only [mem_filter, mem_union, mem_singleton]
          constructor
          · rintro ⟨rfl | hqM, hq13⟩
            · omega
            · exact ⟨hqM, hq13⟩
          · rintro ⟨hqM, hq13⟩; exact ⟨Or.inr hqM, hq13⟩
        rw [hfilt_eq]
        congr 1
        refine prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := by
          intro h; have h13 := (mem_filter.mp hq).2; rw [h] at h13; omega
        rw [hfact_eq q hqp]

theorem main : OMA.R_oeis_a270559_R1_H2_R3.H1 := by
  intro r _
  dsimp only
  intro hinert
  let N := 8 * r + 1
  have hodd : Odd N := ⟨4 * r, by omega⟩
  have heq_type : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (N : ℤ)} ≃ {z : R // z.norm = (N : ℤ)} :=
    { toFun := fun v => ⟨⟨v.1.1, v.1.2⟩, by rw [norm_eq]; exact v.2⟩
      invFun := fun z => ⟨(z.1.re, z.1.im), by rw [← norm_eq]; exact z.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Nat.card_congr heq_type]
  exact card_norm_odd N hodd hinert

end OMA.P_oeis_a270559_R1_H2_R3_H1

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R3.H1 :=
  OMA.P_oeis_a270559_R1_H2_R3_H1.main
