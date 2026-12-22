import OMAStatements.S_mo_504012

namespace OMA.X_mo_504012

open scoped Classical
open GaussianInt Zsqrtd

/-! ### Part 1: Two-square formula r₂(n) = 4 ∑_{d ∣ n} χ₄(d) -/

/-- The non-principal Dirichlet character mod 4, valued in ℤ. -/
def chi4 (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4_neg (n : ℤ) : chi4 (-n) = -chi4 n := by
  unfold chi4; omega

lemma chi4_mul (a b : ℤ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
  have h1 : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  have h2 : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg b (by norm_num), Int.emod_lt_of_pos b (by norm_num)⟩
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha' | ha' | ha' | ha' <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb' | hb' | hb' | hb' <;>
  simp [ha, ha', hb']

lemma chi4_zero : chi4 0 = 0 := by decide
lemma chi4_one : chi4 1 = 1 := by decide
lemma chi4_two : chi4 2 = 0 := by decide

lemma chi4_add_four (n : ℤ) : chi4 (n + 4) = chi4 n := by
  unfold chi4; simp

/-- Divisor sum ∑_{d ∣ n} χ₄(d). -/
def dChi (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, chi4 d

lemma dChi_one : dChi 1 = 1 := by
  simp [dChi, chi4_one]

lemma dChi_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    dChi (m * n) = dChi m * dChi n := by
  unfold dChi
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp1 hp2
    have hc1 : p1.1.Coprime p2.2 := h.coprime_dvd_left hp1.1.1 |>.coprime_dvd_right hp2.2.1
    have hc2 : p2.1.Coprime p1.2 := h.coprime_dvd_left hp2.1.1 |>.coprime_dvd_right hp1.2.1
    have hd1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have hd2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hfst : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
    have hp1pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero hp1.1.2)
    have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1pos (by simpa [hfst] using heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right _ _, left_ne_zero_of_mul hd.2⟩,
             ⟨Nat.gcd_dvd_right _ _, right_ne_zero_of_mul hd.2⟩⟩
    · dsimp only
      rw [← h.gcd_mul d]
      exact Nat.gcd_eq_left hd.1
  · intro p _
    push_cast
    exact (chi4_mul p.1 p.2).symm

lemma dChi_two_pow (k : ℕ) : dChi (2 ^ k) = 1 := by
  unfold dChi
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp [chi4_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : chi4 ((2 ^ (k + 1) : ℕ) : ℤ) = 0 := by
      unfold chi4
      have : ((2 ^ (k + 1) : ℕ) : ℤ) % 4 = 0 ∨ ((2 ^ (k + 1) : ℕ) : ℤ) % 4 = 2 := by
        cases k with
        | zero => right; norm_num
        | succ m =>
          left
          have : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by ring
          push_cast; rw [this]; omega
      omega
    omega

lemma dChi_prime_pow_mod_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (k : ℕ) :
    dChi (p ^ k) = k + 1 := by
  unfold dChi
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hchi : ∀ j : ℕ, chi4 ((p : ℤ) ^ j) = 1 := by
    intro j
    induction j with
    | zero => simp [chi4_one]
    | succ j ih =>
      rw [pow_succ, chi4_mul, ih]
      have : chi4 (p : ℤ) = 1 := by unfold chi4; omega
      rw [this]; ring
  simp [Nat.cast_pow, hchi]

lemma dChi_prime_pow_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    dChi (p ^ k) = if Even k then 1 else 0 := by
  unfold dChi
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hchi : ∀ j : ℕ, chi4 ((p : ℤ) ^ j) = (-1) ^ j := by
    intro j
    induction j with
    | zero => simp [chi4_one]
    | succ j ih =>
      rw [pow_succ, chi4_mul, ih]
      have : chi4 (p : ℤ) = -1 := by unfold chi4; omega
      rw [this]; ring
  simp only [Nat.cast_pow, hchi]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := by rwa [Nat.even_add_one]
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      simp [hk, hk1]

/-- The four units of GaussianInt. -/
def gUnits : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

lemma isUnit_gaussian_iff (u : GaussianInt) : IsUnit u ↔ u ∈ gUnits := by
  rw [← Zsqrtd.norm_eq_one_iff]
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton, Zsqrtd.norm, Zsqrtd.ext_iff]
  constructor
  · intro h
    have hnn : 0 ≤ u.re * u.re + u.im * u.im := by nlinarith
    have h1 : u.re * u.re + u.im * u.im = 1 := by
      have h2 : u.re * u.re - -1 * u.im * u.im = u.re * u.re + u.im * u.im := by ring
      rw [h2] at h; omega
    have hre1 : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
    have him1 : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
    have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
    have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
    rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]

def IsFirstQuad (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

def rotUnit (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then ⟨1, 0⟩
  else if 0 < z.im ∧ z.re ≤ 0 then ⟨0, -1⟩
  else if z.re < 0 ∧ z.im ≤ 0 then ⟨-1, 0⟩
  else ⟨0, 1⟩

def rot (z : GaussianInt) : GaussianInt := rotUnit z * z

lemma rotUnit_mem_gUnits (z : GaussianInt) : rotUnit z ∈ gUnits := by
  unfold rotUnit gUnits; split_ifs <;> simp

lemma isUnit_rotUnit (z : GaussianInt) : IsUnit (rotUnit z) :=
  (isUnit_gaussian_iff _).mpr (rotUnit_mem_gUnits z)

lemma norm_rot (z : GaussianInt) : (rot z).norm = z.norm := by
  unfold rot
  rw [Zsqrtd.norm_mul]
  have hu : (rotUnit z).norm.natAbs = 1 := (Zsqrtd.norm_eq_one_iff).mpr (isUnit_rotUnit z)
  have hnn := GaussianInt.norm_nonneg (rotUnit z)
  have h1 : (rotUnit z).norm = 1 := by omega
  rw [h1, one_mul]

lemma isFirstQuad_rot {z : GaussianInt} (hz : z ≠ 0) : IsFirstQuad (rot z) := by
  unfold rot rotUnit IsFirstQuad
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h; exact hz (Zsqrtd.ext h.1 h.2)
  split_ifs with h1 h2 h3 <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

lemma rot_eq_self {z : GaussianInt} (hz : IsFirstQuad z) : rot z = z := by
  unfold rot rotUnit
  unfold IsFirstQuad at hz
  rw [if_pos hz]
  exact one_mul z

lemma eq_of_associated_of_isFirstQuad {a b : GaussianInt} (ha : IsFirstQuad a) (hb : IsFirstQuad b)
    (hab : Associated a b) : a = b := by
  obtain ⟨u, hu⟩ := hab
  have hmem : (u : GaussianInt) ∈ gUnits := (isUnit_gaussian_iff _).mp u.isUnit
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases hmem with h | h | h | h
  · rw [h] at hu
    have h1 : (⟨1, 0⟩ : GaussianInt) = 1 := rfl
    rw [h1, mul_one] at hu; exact hu
  · rw [h] at hu; have hre := congr_arg Zsqrtd.re hu; simp [Zsqrtd.re_mul] at hre; omega
  · rw [h] at hu; have hre := congr_arg Zsqrtd.re hu; simp [Zsqrtd.re_mul] at hre; omega
  · rw [h] at hu; have him := congr_arg Zsqrtd.im hu; simp [Zsqrtd.im_mul] at him; omega

lemma associated_rot (a : GaussianInt) : Associated a (rot a) := by
  refine ⟨(isUnit_rotUnit a).unit, ?_⟩
  simp [rot, mul_comm]

lemma rot_eq_of_associated {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Associated a b) :
    rot a = rot b := by
  apply eq_of_associated_of_isFirstQuad (isFirstQuad_rot ha) (isFirstQuad_rot hb)
  exact (associated_rot a).symm.trans (hab.trans (associated_rot b))

lemma ne_zero_of_isFirstQuad {z : GaussianInt} (hz : IsFirstQuad z) : z ≠ 0 := by
  intro h; rw [h] at hz; exact absurd hz.1 (by simp)

noncomputable def normSet (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))
    |>.filter (fun z => z.norm = n)

lemma mem_normSet {n : ℕ} {z : GaussianInt} : z ∈ normSet n ↔ z.norm = n := by
  simp only [normSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by cases z; rfl⟩ <;>
  · simp [Zsqrtd.norm] at h; nlinarith

noncomputable def fqSet (n : ℕ) : Finset GaussianInt :=
  (normSet n).filter (fun z => 0 < z.re ∧ 0 ≤ z.im)

lemma mem_fqSet {n : ℕ} {z : GaussianInt} : z ∈ fqSet n ↔ z.norm = n ∧ IsFirstQuad z := by
  simp [fqSet, mem_normSet, IsFirstQuad]

noncomputable def r2 (n : ℕ) : ℕ := (normSet n).card
noncomputable def fqCard (n : ℕ) : ℕ := (fqSet n).card

lemma r2_zero : r2 0 = 1 := by
  unfold r2
  have : normSet 0 = {0} := by
    ext z; simp [mem_normSet, GaussianInt.norm_eq_zero]
  rw [this]; simp

lemma fqCard_one : fqCard 1 = 1 := by
  unfold fqCard
  have : fqSet 1 = {⟨1, 0⟩} := by
    ext z
    simp only [mem_fqSet, Finset.mem_singleton, IsFirstQuad]
    constructor
    · rintro ⟨hn, hre, him⟩
      have hu : IsUnit z := (Zsqrtd.norm_eq_one_iff).mp (by rw [hn]; rfl)
      have hmem := (isUnit_gaussian_iff z).mp hu
      simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> simp at hre him ⊢
    · rintro rfl; simp [Zsqrtd.norm]
  rw [this]; simp

lemma r2_eq_four_mul_fqCard {n : ℕ} (hn : 0 < n) : r2 n = 4 * fqCard n := by
  unfold r2 fqCard
  have hcard : gUnits.card = 4 := by decide
  rw [← hcard, ← Finset.card_product]
  refine Finset.card_bij (fun z _ => (rotUnit z, rot z)) ?_ ?_ ?_
  · intro z hz
    rw [mem_normSet] at hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp [Zsqrtd.norm] at hz; omega
    rw [Finset.mem_product]
    exact ⟨rotUnit_mem_gUnits z, mem_fqSet.mpr ⟨by rw [norm_rot, hz], isFirstQuad_rot hz0⟩⟩
  · intro z1 _ z2 _ heq
    simp only [Prod.mk.injEq] at heq
    have hu : rotUnit z1 ≠ 0 := (isUnit_rotUnit z1).ne_zero
    have hmul : rotUnit z1 * z1 = rotUnit z1 * z2 := by
      calc rotUnit z1 * z1 = rot z1 := rfl
        _ = rot z2 := heq.2
        _ = rotUnit z2 * z2 := rfl
        _ = rotUnit z1 * z2 := by rw [heq.1]
    exact mul_left_cancel₀ hu hmul
  · intro p hp
    rw [Finset.mem_product, mem_fqSet] at hp
    rcases hp with ⟨hu, hz_norm, hz_fq⟩
    have hu_unit : IsUnit p.1 := (isUnit_gaussian_iff _).mpr hu
    let uinv := ((hu_unit.unit)⁻¹ : GaussianIntˣ)
    refine ⟨(uinv : GaussianInt) * p.2, ?_, ?_⟩
    · rw [mem_normSet, Zsqrtd.norm_mul]
      have h1 : ((uinv : GaussianInt)).norm = 1 := by
        have hna := (Zsqrtd.norm_eq_one_iff).mpr uinv.isUnit
        have hnn := GaussianInt.norm_nonneg (uinv : GaussianInt)
        omega
      rw [h1, one_mul, hz_norm]
    · have hw0 : (uinv : GaussianInt) * p.2 ≠ 0 :=
        mul_ne_zero uinv.isUnit.ne_zero (ne_zero_of_isFirstQuad hz_fq)
      have hassoc : Associated ((uinv : GaussianInt) * p.2) p.2 := ⟨hu_unit.unit, by
        rw [mul_comm, ← mul_assoc]; simp [uinv]⟩
      have hrot : rot ((uinv : GaussianInt) * p.2) = p.2 := by
        rw [rot_eq_of_associated hw0 (ne_zero_of_isFirstQuad hz_fq) hassoc, rot_eq_self hz_fq]
      have hru : rotUnit ((uinv : GaussianInt) * p.2) = p.1 := by
        have h1 : rotUnit ((uinv : GaussianInt) * p.2) * ((uinv : GaussianInt) * p.2) = p.2 := hrot
        have h2 : p.1 * ((uinv : GaussianInt) * p.2) = p.2 := by
          rw [← mul_assoc]
          have : p.1 * (uinv : GaussianInt) = 1 := by simp [uinv]
          rw [this, one_mul]
        exact mul_right_cancel₀ hw0 (h1.trans h2.symm)
      exact Prod.ext hru hrot

/-- Step for p = 2: multiplying by (1 + i) induces a bijection fqSet m ≃ fqSet (2 * m). -/
lemma fqCard_two_mul (m : ℕ) (hm : 0 < m) : fqCard (2 * m) = fqCard m := by
  unfold fqCard
  let π : GaussianInt := ⟨1, 1⟩
  have hπ_norm : π.norm = 2 := by simp [π, Zsqrtd.norm]
  have hπ0 : π ≠ 0 := by intro h; have := congr_arg Zsqrtd.re h; simp [π] at this
  symm
  refine Finset.card_bij (fun w _ => rot (π * w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_fqSet] at hw ⊢
    refine ⟨?_, isFirstQuad_rot (mul_ne_zero hπ0 (ne_zero_of_isFirstQuad hw.2))⟩
    rw [norm_rot, Zsqrtd.norm_mul, hπ_norm, hw.1]; push_cast; ring
  · intro w1 hw1 w2 hw2 heq
    rw [mem_fqSet] at hw1 hw2
    have h1 : Associated (π * w1) (π * w2) :=
      (associated_rot _).trans (heq ▸ (associated_rot _).symm)
    obtain ⟨u, hu⟩ := h1
    have hu2 : π * (w1 * u) = π * w2 := by rw [← mul_assoc, hu]
    have hw_eq : w1 * u = w2 := mul_left_cancel₀ hπ0 hu2
    exact eq_of_associated_of_isFirstQuad hw1.2 hw2.2 ⟨u, hw_eq⟩
  · intro z hz
    rw [mem_fqSet] at hz
    have h2dvd : (2 : ℤ) ∣ z.re * z.re + z.im * z.im := by
      have : z.re * z.re + z.im * z.im = (2 * m : ℕ) := by
        simpa [Zsqrtd.norm] using hz.1
      rw [this]; push_cast; exact dvd_mul_right 2 _
    have hpar : z.re % 2 = z.im % 2 := by
      have hre : (z.re * z.re) % 2 = z.re % 2 := by
        rcases Int.emod_two_eq_zero_or_one z.re with h | h <;> simp [Int.mul_emod, h]
      have him : (z.im * z.im) % 2 = z.im % 2 := by
        rcases Int.emod_two_eq_zero_or_one z.im with h | h <;> simp [Int.mul_emod, h]
      omega
    let w0 : GaussianInt := ⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩
    have hmul : π * w0 = z := by
      ext <;> simp [π, w0, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
    have hw0_norm : w0.norm = m := by
      have h := congr_arg Zsqrtd.norm hmul
      rw [Zsqrtd.norm_mul, hπ_norm, hz.1] at h
      push_cast at h; omega
    have hw0_ne0 : w0 ≠ 0 := by
      intro h; rw [h] at hw0_norm; simp [Zsqrtd.norm] at hw0_norm; omega
    refine ⟨rot w0, mem_fqSet.mpr ⟨by rw [norm_rot, hw0_norm], isFirstQuad_rot hw0_ne0⟩, ?_⟩
    have hassoc : Associated (π * rot w0) z := by
      rw [← hmul]
      exact (associated_rot w0).symm.mul_left π
    rw [rot_eq_of_associated (mul_ne_zero hπ0 (ne_zero_of_isFirstQuad (isFirstQuad_rot hw0_ne0)))
        (ne_zero_of_isFirstQuad hz.2) hassoc, rot_eq_self hz.2]

/-- Step for p ≡ 3 (mod 4): if p ∣ z.norm, then p ∣ z in GaussianInt. -/
lemma dvd_of_prime_mod_three_dvd_norm {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    {z : GaussianInt} (hdvd : (p : ℤ) ∣ z.norm) : (p : GaussianInt) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_prime : Prime (p : GaussianInt) :=
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hzstar : (p : GaussianInt) ∣ z * star z := by
    have : (z * star z : GaussianInt) = (z.norm : GaussianInt) := by
      cases z; simp [Zsqrtd.norm]; ext <;> (simp; try ring)
    rw [this]
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by rw [hk]; push_cast; rfl⟩
  rcases hp_prime.dvd_or_dvd hzstar with h | h
  · exact h
  · obtain ⟨c, hc⟩ := h
    have := congr_arg star hc
    have hsp : star (p : GaussianInt) = (p : GaussianInt) := by simp
    rw [star_star, star_mul, hsp, mul_comm] at this
    exact ⟨star c, this⟩

lemma fqCard_prime_mod_three_mul_eq_zero {p m : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hpm : ¬ p ∣ m) : fqCard (p * m) = 0 := by
  unfold fqCard
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_fqSet] at hz
  have hdvd : (p : ℤ) ∣ z.norm := by rw [hz.1]; push_cast; exact dvd_mul_right _ _
  obtain ⟨w, hw⟩ := dvd_of_prime_mod_three_dvd_norm hp h3 hdvd
  have hnorm : z.norm = (p : ℤ) * (p : ℤ) * w.norm := by
    rw [hw, Zsqrtd.norm_mul, Zsqrtd.norm_natCast]
  rw [hz.1] at hnorm
  have hpm' : (p : ℤ) ∣ (m : ℤ) := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨w.norm, ?_⟩
    have : (p : ℤ) * (m : ℤ) = (p : ℤ) * ((p : ℤ) * w.norm) := by
      push_cast at hnorm; linarith
    exact mul_left_cancel₀ hp0 this
  exact hpm (Int.natCast_dvd_natCast.mp hpm')

lemma fqCard_prime_sq_mod_three_mul {p m : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    fqCard (p * p * m) = fqCard m := by
  unfold fqCard
  symm
  refine Finset.card_bij (fun w _ => (p : GaussianInt) * w) ?_ ?_ ?_
  · intro w hw
    rw [mem_fqSet] at hw ⊢
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw.1]; push_cast; ring
    · rcases hw.2 with ⟨h1, h2⟩
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
      · exact mul_pos hp0 h1
      · exact mul_nonneg (le_of_lt hp0) h2
  · intro w1 _ w2 _ heq
    have hp0 : (p : GaussianInt) ≠ 0 := by
      intro h; have := congr_arg Zsqrtd.re h; simp at this; exact hp.ne_zero this
    exact mul_left_cancel₀ hp0 heq
  · intro z hz
    rw [mem_fqSet] at hz
    have hdvd : (p : ℤ) ∣ z.norm := by
      rw [hz.1]; push_cast; exact ⟨(p : ℤ) * m, by ring⟩
    obtain ⟨w, hw⟩ := dvd_of_prime_mod_three_dvd_norm hp h3 hdvd
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hwnorm : w.norm = m := by
      have h := congr_arg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hz.1] at h
      push_cast at h
      nlinarith
    have hwfq : IsFirstQuad w := by
      rcases hz.2 with ⟨h1, h2⟩
      rw [hw] at h1 h2
      simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨w, mem_fqSet.mpr ⟨hwnorm, hwfq⟩, hw.symm⟩

lemma norm_natAbs_dvd_of_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm.natAbs ∣ b.norm.natAbs := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- Step for p ≡ 1 (mod 4): a(p^k * m) = (k + 1) * a(m) whenever p ∤ m. -/
lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hnorm : π.norm = p) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff, hnorm]; exact hp.ne_one
  · intro a b hab
    have h := congr_arg (Int.natAbs ∘ Zsqrtd.norm) hab
    simp only [Function.comp_apply, Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, Int.natAbs_natCast] at h
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, h⟩ with ha1 | hap
    · left; exact (Zsqrtd.norm_eq_one_iff).mp ha1
    · right
      rw [hap] at h
      have hb1 : b.norm.natAbs = 1 := by
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      exact (Zsqrtd.norm_eq_one_iff).mp hb1

lemma not_associated_star_of_norm_prime_mod_one {π : GaussianInt} {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1)
    (hnorm : π.norm = p) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hmem := (isUnit_gaussian_iff _).mp u.isUnit
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hsq : π.re * π.re + π.im * π.im = p := by simpa [Zsqrtd.norm] using hnorm
  rcases hmem with h | h | h | h
  · rw [h] at hu
    have him := congr_arg Zsqrtd.im hu; simp [Zsqrtd.im_mul] at him
    have : π.im = 0 := by omega
    rw [this] at hsq
    have hpsq : p = π.re.natAbs * π.re.natAbs := by
      zify; rw [abs_mul_abs_self]; linarith
    exact hp.not_isSquare ⟨π.re.natAbs, hpsq⟩
  · rw [h] at hu
    have hre := congr_arg Zsqrtd.re hu; simp [Zsqrtd.re_mul] at hre
    have : π.re = 0 := by omega
    rw [this] at hsq
    have hpsq : p = π.im.natAbs * π.im.natAbs := by
      zify; rw [abs_mul_abs_self]; linarith
    exact hp.not_isSquare ⟨π.im.natAbs, hpsq⟩
  · rw [h] at hu
    have hre := congr_arg Zsqrtd.re hu; simp [Zsqrtd.re_mul] at hre
    have : π.re = -π.im := by omega
    rw [this] at hsq
    have : (p : ℤ) = 2 * (π.im * π.im) := by linarith
    omega
  · rw [h] at hu
    have hre := congr_arg Zsqrtd.re hu; simp [Zsqrtd.re_mul] at hre
    have : π.re = π.im := by omega
    rw [this] at hsq
    have : (p : ℤ) = 2 * (π.im * π.im) := by linarith
    omega

lemma fqCard_prime_pow_mod_one_mul {p m : ℕ} (hp : p.Prime) (h1 : p % 4 = 1)
    (hm : 0 < m) (hpm : ¬ p ∣ m) (k : ℕ) :
    fqCard (p ^ k * m) = (k + 1) * fqCard m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨u, v⟩
  have hπ_norm : π.norm = p := by
    simp [π, Zsqrtd.norm]; zify at huv; linarith
  have hsπ_norm : (star π).norm = p := by
    simp [Zsqrtd.norm, π]; zify at huv; linarith
  have hπ_prime : Prime π := prime_of_norm_prime hp hπ_norm
  have hsπ_prime : Prime (star π) := prime_of_norm_prime hp hsπ_norm
  have hnot_assoc : ¬ Associated π (star π) :=
    not_associated_star_of_norm_prime_mod_one hp h1 hπ_norm
  have hπ_not_dvd_sπ : ¬ π ∣ star π := by
    intro hd
    exact hnot_assoc (associated_of_dvd_dvd hd (by
      obtain ⟨c, hc⟩ := hd
      have h := congr_arg Zsqrtd.norm hc
      rw [Zsqrtd.norm_mul, hπ_norm, hsπ_norm] at h
      have hcn : c.norm = 1 := by
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact mul_left_cancel₀ hp0 (by linarith)
      have hcu : IsUnit c := (Zsqrtd.norm_eq_one_iff).mp (by rw [hcn]; rfl)
      exact ⟨((hcu.unit⁻¹ : GaussianIntˣ) : GaussianInt), by rw [hc, mul_assoc]; simp⟩))
  have hπ0 : π ≠ 0 := hπ_prime.ne_zero
  have hsπ0 : star π ≠ 0 := hsπ_prime.ne_zero
  -- Map (j, w) ∈ range (k + 1) ×ˢ fqSet m ↦ rot (π^j * (star π)^(k - j) * w)
  unfold fqCard
  rw [← Finset.card_range (k + 1), ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun (jw : ℕ × GaussianInt) _ => rot (π ^ jw.1 * (star π) ^ (k - jw.1) * jw.2)) ?_ ?_ ?_
  · intro ⟨j, w⟩ hjw
    rw [Finset.mem_product, Finset.mem_range, mem_fqSet] at hjw
    rw [mem_fqSet]
    have hprod0 : π ^ j * (star π) ^ (k - j) * w ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero j hπ0) (pow_ne_zero _ hsπ0)) (ne_zero_of_isFirstQuad hjw.2.2)
    refine ⟨?_, isFirstQuad_rot hprod0⟩
    have hnpow : ∀ (z : GaussianInt) (n : ℕ), (z ^ n).norm = z.norm ^ n := fun z n => by
      induction n with
      | zero => simp [Zsqrtd.norm]
      | succ n ihn => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ihn]
    dsimp only
    rw [norm_rot, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hnpow, hnpow,
        hπ_norm, hsπ_norm, hjw.2.1, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hjw.1)]
    push_cast; ring
  · intro ⟨j1, w1⟩ h1m ⟨j2, w2⟩ h2m heq
    rw [Finset.mem_product, Finset.mem_range, mem_fqSet] at h1m h2m
    have h1lt : j1 ≤ k := Nat.lt_succ_iff.mp h1m.1
    have h2lt : j2 ≤ k := Nat.lt_succ_iff.mp h2m.1
    have hassoc : Associated (π ^ j1 * (star π) ^ (k - j1) * w1) (π ^ j2 * (star π) ^ (k - j2) * w2) :=
      (associated_rot _).trans (heq ▸ (associated_rot _).symm)
    -- Show j1 = j2
    have hπ_not_dvd_w : ∀ w : GaussianInt, w.norm = m → ¬ π ∣ w := by
      intro w hwn hd
      have := norm_natAbs_dvd_of_dvd hd
      rw [hπ_norm, hwn, Int.natAbs_natCast, Int.natAbs_natCast] at this
      exact hpm this
    have hj_eq : j1 = j2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- j1 < j2: π divides (star π)^(j2 - j1) * w1
        have hmul : π ^ j1 * (star π) ^ (k - j2) * ((star π) ^ (j2 - j1) * w1) =
            π ^ j1 * (star π) ^ (k - j1) * w1 := by
          have : (k - j2) + (j2 - j1) = k - j1 := by omega
          calc π ^ j1 * (star π) ^ (k - j2) * ((star π) ^ (j2 - j1) * w1)
              = π ^ j1 * ((star π) ^ (k - j2) * (star π) ^ (j2 - j1)) * w1 := by ring
            _ = π ^ j1 * (star π) ^ ((k - j2) + (j2 - j1)) * w1 := by rw [pow_add]
            _ = π ^ j1 * (star π) ^ (k - j1) * w1 := by rw [this]
        have hmul2 : π ^ j1 * (star π) ^ (k - j2) * (π ^ (j2 - j1) * w2) =
            π ^ j2 * (star π) ^ (k - j2) * w2 := by
          have : j1 + (j2 - j1) = j2 := by omega
          calc π ^ j1 * (star π) ^ (k - j2) * (π ^ (j2 - j1) * w2)
              = (π ^ j1 * π ^ (j2 - j1)) * (star π) ^ (k - j2) * w2 := by ring
            _ = π ^ (j1 + (j2 - j1)) * (star π) ^ (k - j2) * w2 := by rw [pow_add]
            _ = π ^ j2 * (star π) ^ (k - j2) * w2 := by rw [this]
        rw [← hmul, ← hmul2] at hassoc
        obtain ⟨u, hu⟩ := hassoc
        have hcancel : (star π) ^ (j2 - j1) * w1 * u = π ^ (j2 - j1) * w2 := by
          apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hsπ0))
          rw [← mul_assoc, hu]
        have hdvd : π ∣ (star π) ^ (j2 - j1) * w1 := by
          have h1 : π ∣ π ^ (j2 - j1) := dvd_pow_self π (by omega)
          have h2 : π ∣ (star π) ^ (j2 - j1) * w1 * u := by
            rw [hcancel]; exact dvd_mul_of_dvd_left h1 w2
          obtain ⟨c, hc⟩ := h2
          exact ⟨c * (u⁻¹ : GaussianIntˣ), by
            calc (star π) ^ (j2 - j1) * w1
                = (star π) ^ (j2 - j1) * w1 * u * (u⁻¹ : GaussianIntˣ) := by simp [mul_assoc]
              _ = π * c * (u⁻¹ : GaussianIntˣ) := by rw [hc]
              _ = π * (c * (u⁻¹ : GaussianIntˣ)) := by ring⟩
        rcases hπ_prime.dvd_or_dvd hdvd with hd1 | hd2
        · exact hπ_not_dvd_sπ (hπ_prime.dvd_of_dvd_pow hd1)
        · exact hπ_not_dvd_w w1 h1m.2.1 hd2
      · -- j2 < j1 symmetric
        have hmul : π ^ j2 * (star π) ^ (k - j1) * (π ^ (j1 - j2) * w1) =
            π ^ j1 * (star π) ^ (k - j1) * w1 := by
          have : j2 + (j1 - j2) = j1 := by omega
          calc π ^ j2 * (star π) ^ (k - j1) * (π ^ (j1 - j2) * w1)
              = (π ^ j2 * π ^ (j1 - j2)) * (star π) ^ (k - j1) * w1 := by ring
            _ = π ^ (j2 + (j1 - j2)) * (star π) ^ (k - j1) * w1 := by rw [pow_add]
            _ = π ^ j1 * (star π) ^ (k - j1) * w1 := by rw [this]
        have hmul2 : π ^ j2 * (star π) ^ (k - j1) * ((star π) ^ (j1 - j2) * w2) =
            π ^ j2 * (star π) ^ (k - j2) * w2 := by
          have : (k - j1) + (j1 - j2) = k - j2 := by omega
          calc π ^ j2 * (star π) ^ (k - j1) * ((star π) ^ (j1 - j2) * w2)
              = π ^ j2 * ((star π) ^ (k - j1) * (star π) ^ (j1 - j2)) * w2 := by ring
            _ = π ^ j2 * (star π) ^ ((k - j1) + (j1 - j2)) * w2 := by rw [pow_add]
            _ = π ^ j2 * (star π) ^ (k - j2) * w2 := by rw [this]
        rw [← hmul, ← hmul2] at hassoc
        obtain ⟨u, hu⟩ := hassoc
        have hcancel : π ^ (j1 - j2) * w1 * u = (star π) ^ (j1 - j2) * w2 := by
          apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hsπ0))
          rw [← mul_assoc, hu]
        have hdvd : π ∣ (star π) ^ (j1 - j2) * w2 := by
          rw [← hcancel]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) w1) _
        rcases hπ_prime.dvd_or_dvd hdvd with hd1 | hd2
        · exact hπ_not_dvd_sπ (hπ_prime.dvd_of_dvd_pow hd1)
        · exact hπ_not_dvd_w w2 h2m.2.1 hd2
    subst hj_eq
    obtain ⟨u, hu⟩ := hassoc
    have hcancel : w1 * u = w2 := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j1 hπ0) (pow_ne_zero (k - j1) hsπ0))
      rw [← mul_assoc, hu]
    exact Prod.ext rfl (eq_of_associated_of_isFirstQuad h1m.2.2 h2m.2.2 ⟨u, hcancel⟩)
  · -- Surjectivity: induction on k
    intro z hz
    rw [mem_fqSet] at hz
    -- Factor out k factors of π or star π from z
    have hfactor : ∀ (r : ℕ) (z : GaussianInt), z.norm = (p ^ r * m : ℕ) →
        ∃ j ≤ r, ∃ w : GaussianInt, w.norm = m ∧ z = π ^ j * (star π) ^ (r - j) * w := by
      intro r
      induction r with
      | zero =>
        intro z hzn
        exact ⟨0, le_refl 0, z, by simpa using hzn, by simp⟩
      | succ r ih =>
        intro z hzn
        have hp_dvd_zstar : (p : GaussianInt) ∣ z * star z := by
          have : (z * star z : GaussianInt) = (z.norm : GaussianInt) := by
            cases z; simp [Zsqrtd.norm]; ext <;> (simp; try ring)
          rw [this, hzn]
          refine ⟨(p ^ r * m : ℕ), ?_⟩
          push_cast [pow_succ]; ring
        have hπ_dvd_p : π ∣ (p : GaussianInt) := by
          refine ⟨star π, ?_⟩
          have : π * star π = (π.norm : GaussianInt) := by
            simp [π, Zsqrtd.norm]; ext <;> (simp; try ring)
          rw [this, hπ_norm]; push_cast; rfl
        have hπ_dvd_zstar : π ∣ z * star z := hπ_dvd_p.trans hp_dvd_zstar
        rcases hπ_prime.dvd_or_dvd hπ_dvd_zstar with ⟨z', hz'⟩ | ⟨z', hz'⟩
        · have hz'_norm : z'.norm = (p ^ r * m : ℕ) := by
            have h := congr_arg Zsqrtd.norm hz'
            rw [Zsqrtd.norm_mul, hπ_norm, hzn] at h
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            push_cast [pow_succ] at h ⊢
            exact mul_left_cancel₀ hp0 (by linarith)
          obtain ⟨j, hjle, w, hwn, hzw⟩ := ih z' hz'_norm
          refine ⟨j + 1, by omega, w, hwn, ?_⟩
          rw [hz', hzw, show r + 1 - (j + 1) = r - j by omega, pow_succ]
          ring
        · have hsπ_dvd_z : star π ∣ z := by
            refine ⟨star z', ?_⟩
            have := congr_arg star hz'
            simpa [mul_comm] using this
          obtain ⟨z'', hz''⟩ := hsπ_dvd_z
          have hz''_norm : z''.norm = (p ^ r * m : ℕ) := by
            have h := congr_arg Zsqrtd.norm hz''
            rw [Zsqrtd.norm_mul, hsπ_norm, hzn] at h
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            push_cast [pow_succ] at h ⊢
            exact mul_left_cancel₀ hp0 (by linarith)
          obtain ⟨j, hjle, w, hwn, hzw⟩ := ih z'' hz''_norm
          refine ⟨j, by omega, w, hwn, ?_⟩
          rw [hz'', hzw, show r + 1 - j = (r - j) + 1 by omega, pow_succ]
          ring
    obtain ⟨j, hjle, w, hwn, hzw⟩ := hfactor k z hz.1
    have hw0 : w ≠ 0 := by intro h; rw [h] at hwn; simp [Zsqrtd.norm] at hwn; omega
    refine ⟨(j, rot w), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, mem_fqSet]
      exact ⟨by omega, by rw [norm_rot, hwn], isFirstQuad_rot hw0⟩
    · have hassoc : Associated (π ^ j * (star π) ^ (k - j) * rot w) z := by
        rw [hzw]
        exact (associated_rot w).symm.mul_left _
      have hne1 : π ^ j * (star π) ^ (k - j) * rot w ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hsπ0))
          (ne_zero_of_isFirstQuad (isFirstQuad_rot hw0))
      rw [rot_eq_of_associated hne1 (ne_zero_of_isFirstQuad hz.2) hassoc, rot_eq_self hz.2]

/-- Main Part 1 theorem: fqCard n = dChi n for all n ≥ 1. -/
theorem fqCard_eq_dChi : ∀ n : ℕ, 0 < n → (fqCard n : ℤ) = dChi n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [fqCard_one, dChi_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, mul_zero] at hm_mul; omega
        · exact hmpos
      have hpm : ¬ p ∣ m := by
        intro hd
        have : p ^ (k + 1) ∣ n := by
          obtain ⟨c, hc⟩ := hd
          refine ⟨c, ?_⟩
          rw [← hm_mul, hc, pow_succ]; ring
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
        omega
      have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hm_mul
      have ihm : (fqCard m : ℤ) = dChi m := ih m hm_lt hm_pos
      rw [← hm_mul, dChi_mul_of_coprime hcop, ← ihm]
      by_cases hp2 : p = 2
      · rw [hp2]
        have hfq : fqCard (2 ^ k * m) = fqCard m := by
          clear hm_mul hpk_dvd hpm hcop hm_lt ihm hk_pos hp2
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', mul_assoc, fqCard_two_mul _ (mul_pos (pow_pos (by omega) k) hm_pos), ihk]
        rw [hfq, dChi_two_pow, one_mul]
      · have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h2 | hodd
          · exact absurd h2 hp2
          · exact hodd
        rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
        · rw [fqCard_prime_pow_mod_one_mul hp h1 hm_pos hpm k, dChi_prime_pow_mod_one hp h1 k]
          push_cast; ring
        · rw [dChi_prime_pow_mod_three hp h3 k]
          have hfq : (fqCard (p ^ k * m) : ℤ) = (if Even k then 1 else 0) * (fqCard m : ℤ) := by
            clear hm_mul hpk_dvd hcop hm_lt ihm hk_pos
            induction k using Nat.strongRecOn with
            | ind k ihk =>
              rcases k with _ | _ | k
              · simp
              · simp [fqCard_prime_mod_three_mul_eq_zero hp h3 hpm]
              · have heq : p ^ (k + 2) * m = p * p * (p ^ k * m) := by ring
                rw [heq, fqCard_prime_sq_mod_three_mul hp h3, ihk k (by omega)]
                have hev : Even (k + 2) ↔ Even k := by
                  simp [Nat.even_add]
                simp [hev]
          exact hfq

theorem r2_eq_four_mul_dChi {n : ℕ} (hn : 0 < n) : (r2 n : ℤ) = 4 * dChi n := by
  rw [r2_eq_four_mul_fqCard hn]
  push_cast
  rw [fqCard_eq_dChi n hn]

theorem r2_le_four_mul_divisors {n : ℕ} (hn : 0 < n) : r2 n ≤ 4 * n.divisors.card := by
  have h := r2_eq_four_mul_dChi hn
  have hle : dChi n ≤ n.divisors.card := by
    unfold dChi
    calc ∑ d ∈ n.divisors, chi4 d
        ≤ ∑ _d ∈ n.divisors, (1 : ℤ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold chi4; split_ifs <;> omega
      _ = n.divisors.card := by simp
  omega

/-! ### Part 2: HOSW Identity and Jacobi's Four-Square Theorem -/

/-- The finite set of positive integer 4-tuples (a, b, x, y) with a * x + b * y = n. -/
def Sn (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let I := Finset.Icc 1 n
  (I ×ˢ (I ×ˢ (I ×ˢ I))).filter (fun t => t.1 * t.2.2.1 + t.2.1 * t.2.2.2 = n)

lemma mem_Sn {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Sn n ↔ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
      t.1 * t.2.2.1 + t.2.1 * t.2.2.2 = n := by
  rcases t with ⟨a, b, x, y⟩
  simp only [Sn, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hx1, _⟩, ⟨hy1, _⟩⟩, heq⟩
    exact ⟨ha1, hb1, hx1, hy1, heq⟩
  · rintro ⟨ha, hb, hx, hy, heq⟩
    refine ⟨⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, ⟨hx, ?_⟩, ⟨hy, ?_⟩⟩, heq⟩ <;> nlinarith

def gChi (a b : ℤ) : ℤ := chi4 a * chi4 b

lemma gChi_comm (a b : ℤ) : gChi a b = gChi b a := mul_comm _ _
lemma gChi_neg_right (a b : ℤ) : gChi a (-b) = -gChi a b := by simp [gChi, chi4_neg]
lemma gChi_neg_left (a b : ℤ) : gChi (-a) b = -gChi a b := by simp [gChi, chi4_neg]
lemma gChi_zero_left (b : ℤ) : gChi 0 b = 0 := by simp [gChi, chi4_zero]
lemma gChi_zero_right (a : ℤ) : gChi a 0 = 0 := by simp [gChi, chi4_zero]

lemma gChi_lhs_term (a b : ℤ) :
    gChi a b - gChi a (-b) + gChi a (a - b) - gChi a (a + b) +
      gChi (b - a) b - gChi (a + b) b = 2 * gChi a b := by
  unfold gChi chi4
  have h1 : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  have h2 : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg b (by norm_num), Int.emod_lt_of_pos b (by norm_num)⟩
  have hsub : (a - b) % 4 = ((a % 4) - (b % 4)) % 4 := Int.sub_emod a b 4
  have hsub2 : (b - a) % 4 = ((b % 4) - (a % 4)) % 4 := Int.sub_emod b a 4
  have hadd : (a + b) % 4 = ((a % 4) + (b % 4)) % 4 := Int.add_emod a b 4
  have hneg : (-b) % 4 = (-(b % 4)) % 4 := by omega
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha | ha | ha | ha <;>
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb | hb <;>
  simp [hsub, hsub2, hadd, hneg, ha, hb]

/-- Partition a sum over S into three parts: lt, gt, eq according to two Nat projections. -/
lemma sum_split_trichotomy {α : Type*} (S : Finset α) (u v : α → ℕ) (f : α → ℤ) :
    ∑ t ∈ S, f t =
      (∑ t ∈ S.filter (fun t => u t < v t), f t) +
      (∑ t ∈ S.filter (fun t => v t < u t), f t) +
      (∑ t ∈ S.filter (fun t => u t = v t), f t) := by
  have h1 := Finset.sum_filter_add_sum_filter_not S (fun t => u t < v t) f
  have h2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun t => ¬ u t < v t)) (fun t => v t < u t) f
  have hf1 : (S.filter (fun t => ¬ u t < v t)).filter (fun t => v t < u t) =
      S.filter (fun t => v t < u t) := by
    ext t; simp only [Finset.mem_filter]; constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
  have hf2 : (S.filter (fun t => ¬ u t < v t)).filter (fun t => ¬ v t < u t) =
      S.filter (fun t => u t = v t) := by
    ext t; simp only [Finset.mem_filter]; constructor <;> intro h
    · exact ⟨h.1.1, by omega⟩
    · exact ⟨⟨h.1, by omega⟩, by omega⟩
  rw [hf1, hf2] at h2
  linarith

/-- Bijection 1: (a > b) ↔ (y > x) via (a, b, x, y) ↦ (a - b, b, x, x + y). -/
lemma sum_Sn_a_gt_b (n : ℕ) :
    ∑ t ∈ (Sn n).filter (fun t => t.2.1 < t.1), gChi t.1 ((t.1 : ℤ) - t.2.1) =
    ∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1) := by
  refine Finset.sum_nbij (fun t => (t.1 - t.2.1, t.2.1, t.2.2.1, t.2.2.1 + t.2.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht ⊢
    refine ⟨⟨by omega, ht.1.2.1, ht.1.2.2.1, by omega, ?_⟩, by omega⟩
    zify [Nat.le_of_lt ht.2]
    linarith [show (a : ℤ) * x + b * y = n by exact_mod_cast ht.1.2.2.2.2]
  · intro ⟨a1, b1, x1, y1⟩ h1 ⟨a2, b2, x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h1 h2
    simp only [Prod.mk.injEq] at heq ⊢
    rcases heq with ⟨he1, he2, he3, he4⟩
    have hlt1 : b1 < a1 := h1.2
    have hlt2 : b2 < a2 := h2.2
    exact ⟨by omega, he2, he3, by omega⟩
  · intro ⟨a', b', x', y'⟩ h'
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h'
    refine ⟨(a' + b', b', x', y' - x'), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
      refine ⟨⟨by omega, h'.1.2.1, h'.1.2.2.1, by omega, ?_⟩, by omega⟩
      zify [Nat.le_of_lt h'.2]
      linarith [show (a' : ℤ) * x' + b' * y' = n by exact_mod_cast h'.1.2.2.2.2]
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht
    dsimp only
    rw [gChi_comm]
    have h1 : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := Nat.cast_sub (le_of_lt ht.2)
    rw [h1]
    congr 1; ring

/-- Bijection 2: (a < b) ↔ (x > y) via (a, b, x, y) ↦ (a, b - a, x + y, y). -/
lemma sum_Sn_a_lt_b (n : ℕ) :
    ∑ t ∈ (Sn n).filter (fun t => t.1 < t.2.1), gChi t.1 ((t.1 : ℤ) - t.2.1) =
    ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 (-(t.2.1 : ℤ)) := by
  refine Finset.sum_nbij (fun t => (t.1, t.2.1 - t.1, t.2.2.1 + t.2.2.2, t.2.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht ⊢
    refine ⟨⟨ht.1.1, by omega, by omega, ht.1.2.2.2.1, ?_⟩, by omega⟩
    zify [Nat.le_of_lt ht.2]
    linarith [show (a : ℤ) * x + b * y = n by exact_mod_cast ht.1.2.2.2.2]
  · intro ⟨a1, b1, x1, y1⟩ h1 ⟨a2, b2, x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h1 h2
    simp only [Prod.mk.injEq] at heq ⊢
    rcases heq with ⟨he1, he2, he3, he4⟩
    have hlt1 : a1 < b1 := h1.2
    have hlt2 : a2 < b2 := h2.2
    exact ⟨he1, by omega, by omega, he4⟩
  · intro ⟨a', b', x', y'⟩ h'
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h'
    refine ⟨(a', a' + b', x' - y', y'), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
      refine ⟨⟨h'.1.1, by omega, by omega, h'.1.2.2.2.1, ?_⟩, by omega⟩
      zify [Nat.le_of_lt h'.2]
      linarith [show (a' : ℤ) * x' + b' * y' = n by exact_mod_cast h'.1.2.2.2.2]
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht
    dsimp only
    have h1 : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := Nat.cast_sub (le_of_lt ht.2)
    rw [h1]; congr 1; ring

/-- Bijection 3: (x > y) ↔ (a < b) via (a, b, x, y) ↦ (a, a + b, x - y, y). -/
lemma sum_Sn_x_gt_y_add (n : ℕ) :
    ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 ((t.1 : ℤ) + t.2.1) =
    ∑ t ∈ (Sn n).filter (fun t => t.1 < t.2.1), gChi t.1 t.2.1 := by
  refine Finset.sum_nbij (fun t => (t.1, t.1 + t.2.1, t.2.2.1 - t.2.2.2, t.2.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht ⊢
    refine ⟨⟨ht.1.1, by omega, by omega, ht.1.2.2.2.1, ?_⟩, by omega⟩
    zify [Nat.le_of_lt ht.2]
    linarith [show (a : ℤ) * x + b * y = n by exact_mod_cast ht.1.2.2.2.2]
  · intro ⟨a1, b1, x1, y1⟩ h1 ⟨a2, b2, x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h1 h2
    simp only [Prod.mk.injEq] at heq ⊢
    rcases heq with ⟨he1, he2, he3, he4⟩
    have hlt1 : y1 < x1 := h1.2
    have hlt2 : y2 < x2 := h2.2
    exact ⟨he1, by omega, by omega, he4⟩
  · intro ⟨a', b', x', y'⟩ h'
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h'
    refine ⟨(a', b' - a', x' + y', y'), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
      refine ⟨⟨h'.1.1, by omega, by omega, h'.1.2.2.2.1, ?_⟩, by omega⟩
      zify [Nat.le_of_lt h'.2]
      linarith [show (a' : ℤ) * x' + b' * y' = n by exact_mod_cast h'.1.2.2.2.2]
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega, trivial⟩
  · intro ⟨a, b, x, y⟩ _
    dsimp only; push_cast; rfl

/-- Swap involution (a, b, x, y) ↦ (b, a, y, x) on Sn n. -/
lemma sum_Sn_swap (n : ℕ) (P : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    [DecidablePred (fun t : ℕ × ℕ × ℕ × ℕ => P (t.2.1, t.1, t.2.2.2, t.2.2.1))]
    (f : ℕ × ℕ × ℕ × ℕ → ℤ) :
    ∑ t ∈ (Sn n).filter P, f t =
    ∑ t ∈ (Sn n).filter (fun t => P (t.2.1, t.1, t.2.2.2, t.2.2.1)),
      f (t.2.1, t.1, t.2.2.2, t.2.2.1) := by
  refine Finset.sum_nbij (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht ⊢
    exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2.2.1, ht.1.2.2.1, by linarith⟩, ht.2⟩
  · intro ⟨a1, b1, x1, y1⟩ _ ⟨a2, b2, x2, y2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.1 (Prod.ext heq.1 (Prod.ext heq.2.2.2 heq.2.2.1))
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at ht
    refine ⟨(b, a, y, x), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
    exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2.2.1, ht.1.2.2.1, by linarith⟩, ht.2⟩
  · intro ⟨a, b, x, y⟩ _; rfl

/-- Diagonal sum a = b over Sn n. -/
lemma sum_Sn_a_eq_b (n : ℕ) (hn : 0 < n) :
    ∑ t ∈ (Sn n).filter (fun t => t.1 = t.2.1), gChi t.1 t.2.1 =
    ∑ d ∈ n.divisors, ∑ _x ∈ Finset.Ico 1 d, gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) := by
  have hsig : ∑ d ∈ n.divisors, ∑ _x ∈ Finset.Ico 1 d, gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) =
      ∑ p ∈ n.divisors.sigma (fun d => Finset.Ico 1 d), gChi ((n / p.1 : ℕ) : ℤ) ((n / p.1 : ℕ) : ℤ) :=
    Finset.sum_sigma' n.divisors (fun d => Finset.Ico 1 d)
      (fun d _ => gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ))
  rw [hsig]
  refine Finset.sum_nbij (fun t => (⟨t.2.2.1 + t.2.2.2, t.2.2.1⟩ : (d : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico]
    refine ⟨⟨⟨a, ?_⟩, by omega⟩, ⟨ht.1.2.2.1, by omega⟩⟩
    rw [← ht.1.2.2.2.2, ht.2]; ring
  · intro ⟨a1, b1, x1, y1⟩ h1 ⟨a2, b2, x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h1 h2
    dsimp only at h1 h2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hx : x1 = x2 := heq.2
    have hy : y1 = y2 := by omega
    have hmul1 : a1 * (x1 + y1) = n := by rw [← h1.1.2.2.2.2, h1.2]; ring
    have hmul2 : a2 * (x1 + y1) = n := by rw [← h2.1.2.2.2.2, h2.2, hx, hy]; ring
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega) (hmul1.trans hmul2.symm)
    simp only [Prod.mk.injEq]
    have hb1 : a1 = b1 := h1.2
    have hb2 : a2 = b2 := h2.2
    exact ⟨ha, by omega, hx, hy⟩
  · intro ⟨d, x⟩ hdx
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hdx
    refine ⟨(n / d, n / d, x, d - x), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdx.1.1) (by omega)
      refine ⟨⟨hqpos, hqpos, hdx.2.1, by omega, ?_⟩, trivial⟩
      calc (n / d) * x + (n / d) * (d - x) = (n / d) * (x + (d - x)) := by ring
        _ = (n / d) * d := by rw [Nat.add_sub_of_le (le_of_lt hdx.2.2)]
        _ = n := Nat.div_mul_cancel hdx.1.1
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Nat.add_sub_of_le (le_of_lt hdx.2.2), trivial⟩
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht
    have hmul : a * (x + y) = n := by rw [← ht.1.2.2.2.2, ht.2]; ring
    have hq : n / (x + y) = a := by rw [← hmul, Nat.mul_div_cancel _ (by omega)]
    dsimp only
    rw [hq, ht.2]

/-- Diagonal sum x = y over Sn n for any function of (a, b). -/
lemma sum_Sn_x_eq_y (n : ℕ) (hn : 0 < n) (F : ℕ → ℕ → ℤ) :
    ∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), F t.1 t.2.1 =
    ∑ d ∈ n.divisors, ∑ a ∈ Finset.Ico 1 d, F a (d - a) := by
  have hsig : ∑ d ∈ n.divisors, ∑ a ∈ Finset.Ico 1 d, F a (d - a) =
      ∑ p ∈ n.divisors.sigma (fun d => Finset.Ico 1 d), F p.2 (p.1 - p.2) :=
    Finset.sum_sigma' n.divisors (fun d => Finset.Ico 1 d) (fun d a => F a (d - a))
  rw [hsig]
  refine Finset.sum_nbij (fun t => (⟨t.1 + t.2.1, t.1⟩ : (d : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_filter, mem_Sn] at ht
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico]
    refine ⟨⟨⟨x, ?_⟩, by omega⟩, ⟨ht.1.1, by omega⟩⟩
    rw [← ht.1.2.2.2.2, ht.2]; ring
  · intro ⟨a1, b1, x1, y1⟩ h1 ⟨a2, b2, x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn] at h1 h2
    dsimp only at h1 h2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have ha : a1 = a2 := heq.2
    have hb : b1 = b2 := by omega
    have hmul1 : (a1 + b1) * x1 = n := by rw [← h1.1.2.2.2.2, h1.2]; ring
    have hmul2 : (a1 + b1) * x2 = n := by rw [← h2.1.2.2.2.2, h2.2, ha, hb]; ring
    have hx : x1 = x2 := Nat.eq_of_mul_eq_mul_left (by omega) (hmul1.trans hmul2.symm)
    simp only [Prod.mk.injEq]
    have hxy1 : x1 = y1 := h1.2
    have hxy2 : x2 = y2 := h2.2
    exact ⟨ha, hb, hx, by omega⟩
  · intro ⟨d, a⟩ hda
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ico] at hda
    refine ⟨(a, d - a, n / d, n / d), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_Sn]
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hda.1.1) (by omega)
      refine ⟨⟨hda.2.1, by omega, hqpos, hqpos, ?_⟩, trivial⟩
      calc a * (n / d) + (d - a) * (n / d) = (a + (d - a)) * (n / d) := by ring
        _ = d * (n / d) := by rw [Nat.add_sub_of_le (le_of_lt hda.2.2)]
        _ = n := Nat.mul_div_cancel' hda.1.1
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Nat.add_sub_of_le (le_of_lt hda.2.2), trivial⟩
  · intro ⟨a, b, x, y⟩ ht
    dsimp only
    congr 1; omega

/-- Core HOSW finite-sum identity for gChi. -/
theorem hosw_gChi (n : ℕ) (hn : 0 < n) :
    2 * (∑ t ∈ Sn n, gChi t.1 t.2.1) =
    ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ico 1 d,
      (gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) - gChi x ((x : ℤ) - d) - 2 * gChi x d) := by
  have hlhs : 2 * (∑ t ∈ Sn n, gChi t.1 t.2.1) =
      (∑ t ∈ Sn n, gChi t.1 t.2.1) - (∑ t ∈ Sn n, gChi t.1 (-(t.2.1 : ℤ))) +
      (∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) - t.2.1)) - (∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) + t.2.1)) +
      (∑ t ∈ Sn n, gChi ((t.2.1 : ℤ) - t.1) t.2.1) - (∑ t ∈ Sn n, gChi ((t.1 : ℤ) + t.2.1) t.2.1) := by
    rw [Finset.mul_sum]
    simp_rw [← gChi_lhs_term]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hlhs]
  -- Split ∑ g(a, a-b) by a vs b
  have hS3 : ∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) - t.2.1) =
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 (-(t.2.1 : ℤ))) +
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1)) := by
    rw [sum_split_trichotomy (Sn n) (fun t => t.1) (fun t => t.2.1),
        sum_Sn_a_lt_b, sum_Sn_a_gt_b]
    have hzero : ∑ t ∈ (Sn n).filter (fun t => t.1 = t.2.1), gChi t.1 ((t.1 : ℤ) - t.2.1) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      simp only [Finset.mem_filter] at ht
      rw [ht.2, sub_self, gChi_zero_right]
    rw [hzero, add_zero]
  -- Split ∑ g(b-a, b) by swap to ∑ g(a, a-b)
  have hS5 : ∑ t ∈ Sn n, gChi ((t.2.1 : ℤ) - t.1) t.2.1 =
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 (-(t.2.1 : ℤ))) +
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi ((t.1 : ℤ) + t.2.1) t.2.1) := by
    have hswap : ∑ t ∈ Sn n, gChi ((t.2.1 : ℤ) - t.1) t.2.1 =
        ∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) - t.2.1) := by
      have h1 := sum_Sn_swap n (fun _ => True) (fun t => gChi ((t.2.1 : ℤ) - t.1) t.2.1)
      simp only [Finset.filter_true] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => gChi_comm _ _
    rw [hswap, hS3]
    have h1 := sum_Sn_swap n (fun t => t.2.2.2 < t.2.2.1) (fun t => gChi t.1 (-(t.2.1 : ℤ)))
    have h2 := sum_Sn_swap n (fun t => t.2.2.1 < t.2.2.2) (fun t => gChi t.1 ((t.1 : ℤ) + t.2.1))
    dsimp only at h1 h2
    have h1' : ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 (-(t.2.1 : ℤ)) =
        ∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 (-(t.2.1 : ℤ)) := by
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [gChi_neg_right, gChi_comm, gChi_neg_right]
    have h2' : ∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1) =
        ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi ((t.1 : ℤ) + t.2.1) t.2.1 := by
      rw [h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [gChi_comm]; congr 1; ring
    rw [h1', h2']
  -- Split ∑ g(a, a+b) by x vs y
  have hS4 : ∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) + t.2.1) =
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1)) +
      (∑ t ∈ (Sn n).filter (fun t => t.1 < t.2.1), gChi t.1 t.2.1) +
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1)) := by
    rw [sum_split_trichotomy (Sn n) (fun t => t.2.2.1) (fun t => t.2.2.2), sum_Sn_x_gt_y_add]
  -- Split ∑ g(a+b, b) by x vs y
  have hS6 : ∑ t ∈ Sn n, gChi ((t.1 : ℤ) + t.2.1) t.2.1 =
      (∑ t ∈ (Sn n).filter (fun t => t.2.1 < t.1), gChi t.1 t.2.1) +
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi ((t.1 : ℤ) + t.2.1) t.2.1) +
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), gChi ((t.1 : ℤ) + t.2.1) t.2.1) := by
    rw [sum_split_trichotomy (Sn n) (fun t => t.2.2.1) (fun t => t.2.2.2)]
    congr 2
    have h1 := sum_Sn_swap n (fun t => t.2.2.1 < t.2.2.2) (fun t => gChi ((t.1 : ℤ) + t.2.1) t.2.1)
    dsimp only at h1
    have h2 : ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi ((t.2.1 : ℤ) + t.1) t.1 =
        ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 ((t.1 : ℤ) + t.2.1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [gChi_comm]; congr 1; ring
    have h3 := sum_Sn_swap n (fun t => t.1 < t.2.1) (fun t => gChi t.1 t.2.1)
    dsimp only at h3
    calc ∑ t ∈ (Sn n).filter (fun t => t.2.2.1 < t.2.2.2), gChi ((t.1 : ℤ) + t.2.1) t.2.1
        = ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi ((t.2.1 : ℤ) + t.1) t.1 := h1
      _ = ∑ t ∈ (Sn n).filter (fun t => t.2.2.2 < t.2.2.1), gChi t.1 ((t.1 : ℤ) + t.2.1) := h2
      _ = ∑ t ∈ (Sn n).filter (fun t => t.1 < t.2.1), gChi t.1 t.2.1 := sum_Sn_x_gt_y_add n
      _ = ∑ t ∈ (Sn n).filter (fun t => t.2.1 < t.1), gChi t.2.1 t.1 := h3
      _ = ∑ t ∈ (Sn n).filter (fun t => t.2.1 < t.1), gChi t.1 t.2.1 :=
          Finset.sum_congr rfl fun t _ => gChi_comm _ _
  -- Split ∑ g(a, b) by a vs b, and ∑ g(a, -b) by x vs y
  have hS1 := sum_split_trichotomy (Sn n) (fun t => t.1) (fun t => t.2.1) (fun t => gChi t.1 t.2.1)
  have hS2 := sum_split_trichotomy (Sn n) (fun t => t.2.2.1) (fun t => t.2.2.2) (fun t => gChi t.1 (-(t.2.1 : ℤ)))
  have hcomb :
      (∑ t ∈ Sn n, gChi t.1 t.2.1) - (∑ t ∈ Sn n, gChi t.1 (-(t.2.1 : ℤ))) +
      (∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) - t.2.1)) - (∑ t ∈ Sn n, gChi t.1 ((t.1 : ℤ) + t.2.1)) +
      (∑ t ∈ Sn n, gChi ((t.2.1 : ℤ) - t.1) t.2.1) - (∑ t ∈ Sn n, gChi ((t.1 : ℤ) + t.2.1) t.2.1) =
      (∑ t ∈ (Sn n).filter (fun t => t.1 = t.2.1), gChi t.1 t.2.1) -
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), gChi t.1 (-(t.2.1 : ℤ))) -
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), gChi t.1 ((t.1 : ℤ) + t.2.1)) -
      (∑ t ∈ (Sn n).filter (fun t => t.2.2.1 = t.2.2.2), gChi ((t.1 : ℤ) + t.2.1) t.2.1) := by
    linarith
  rw [hcomb, sum_Sn_a_eq_b n hn,
      sum_Sn_x_eq_y n hn (fun a b => gChi a (-(b : ℤ))),
      sum_Sn_x_eq_y n hn (fun a b => gChi a ((a : ℤ) + b)),
      sum_Sn_x_eq_y n hn (fun a b => gChi ((a : ℤ) + b) b)]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hrev : ∑ a ∈ Finset.Ico 1 d, gChi ((a : ℤ) + ((d - a : ℕ) : ℤ)) ((d - a : ℕ) : ℤ) =
      ∑ a ∈ Finset.Ico 1 d, gChi a d := by
    refine Finset.sum_nbij (fun a => d - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
    · intro a1 h1 a2 h2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2; dsimp only at heq; omega
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico] at hb ⊢
      refine ⟨d - b, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      have hsub : ((d - a : ℕ) : ℤ) = (d : ℤ) - a := Nat.cast_sub (le_of_lt ha.2)
      rw [hsub, add_sub_cancel, gChi_comm]
  have hmid : ∑ a ∈ Finset.Ico 1 d, gChi a ((a : ℤ) + ((d - a : ℕ) : ℤ)) =
      ∑ a ∈ Finset.Ico 1 d, gChi a d := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Ico] at ha
    have hsub : ((d - a : ℕ) : ℤ) = (d : ℤ) - a := Nat.cast_sub (le_of_lt ha.2)
    rw [hsub, add_sub_cancel]
  have hneg : ∑ a ∈ Finset.Ico 1 d, gChi a (-((d - a : ℕ) : ℤ)) =
      ∑ a ∈ Finset.Ico 1 d, gChi a ((a : ℤ) - d) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Ico] at ha
    have hsub : ((d - a : ℕ) : ℤ) = (d : ℤ) - a := Nat.cast_sub (le_of_lt ha.2)
    rw [hsub]; congr 1; ring
  simp only [Finset.sum_sub_distrib, two_mul, Finset.sum_add_distrib]
  rw [hneg, hmid, hrev]; ring

/-- Evaluation of ∑_{x=1}^{d-1} chi4(x) * chi4(x - d). -/
lemma sum_chi4_mul_sub (d : ℕ) (hd : 1 ≤ d) :
    ∑ x ∈ Finset.Ico 1 d, chi4 x * chi4 ((x : ℤ) - d) =
    if d % 4 = 0 then (d / 2 : ℤ) else if d % 4 = 2 then -(d / 2 : ℤ) else 0 := by
  -- Use induction in steps of 4
  have hperiod : ∀ (m : ℕ),
      ∑ x ∈ Finset.Ico 1 (m + 4), chi4 x * chi4 ((x : ℤ) - (m + 4 : ℕ)) =
      (∑ x ∈ Finset.Ico 1 m, chi4 x * chi4 ((x : ℤ) - m)) +
      if m % 4 = 0 then 2 else if m % 4 = 2 then -2 else 0 := by
    intro m
    have hshift : ∀ x : ℤ, chi4 (x - (m + 4 : ℕ)) = chi4 (x - m) := by
      intro x
      have : x - (m + 4 : ℕ) + 4 = x - m := by push_cast; ring
      rw [← this, chi4_add_four]
    simp_rw [hshift]
    have hsplit : Finset.Ico 1 (m + 4) =
        Finset.Ico 1 (max 1 m) ∪ Finset.Ico (max 1 m) (m + 4) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    by_cases hm : m = 0
    · subst hm; decide
    · have hm1 : 1 ≤ m := by omega
      have hmax : max 1 m = m := max_eq_right hm1
      rw [hsplit, hmax, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 m (m + 4))]
      congr 1
      have hfour : Finset.Ico m (m + 4) = {m, m + 1, m + 2, m + 3} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hfour]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show m ≠ m + 1 by omega, show m ≠ m + 2 by omega, show m ≠ m + 3 by omega,
        show m + 1 ≠ m + 2 by omega, show m + 1 ≠ m + 3 by omega, show m + 2 ≠ m + 3 by omega,
        or_self, not_false_eq_true]
      have hc : ∀ (k : ℕ), chi4 ((m + k : ℕ) : ℤ) = chi4 ((m % 4 + k : ℕ) : ℤ) := by
        intro k; unfold chi4
        have : (((m + k : ℕ) : ℤ) % 4) = (((m % 4 + k : ℕ) : ℤ) % 4) := by omega
        rw [this]
      have hd0 : ((m : ℤ) - m) = 0 := by ring
      have hd1 : (((m + 1 : ℕ) : ℤ) - m) = 1 := by push_cast; ring
      have hd2 : (((m + 2 : ℕ) : ℤ) - m) = 2 := by push_cast; ring
      have hd3 : (((m + 3 : ℕ) : ℤ) - m) = 3 := by push_cast; ring
      rw [hd0, hd1, hd2, hd3, show (m : ℤ) = ((m + 0 : ℕ) : ℤ) by simp, hc 0, hc 1, hc 2, hc 3]
      rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
      simp [h, chi4]
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hlt : d < 5
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl <;> decide
    · have hge : 1 ≤ d - 4 := by omega
      have hstep := hperiod (d - 4)
      rw [Nat.sub_add_cancel (by omega)] at hstep
      rw [hstep, ih (d - 4) (by omega) hge]
      have hmod : (d - 4) % 4 = d % 4 := by omega
      rw [hmod]
      split_ifs <;> omega

/-- Evaluation of ∑_{x=1}^{d-1} chi4(x). -/
lemma sum_chi4_Ico (d : ℕ) (hd : 1 ≤ d) :
    ∑ x ∈ Finset.Ico 1 d, chi4 x = if d % 4 = 2 ∨ d % 4 = 3 then 1 else 0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hlt : d < 5
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl <;> decide
    · have hsplit : Finset.Ico 1 d = Finset.Ico 1 (d - 4) ∪ Finset.Ico (d - 4) d := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega)]
      rw [ih (d - 4) (by omega) (by omega)]
      set m := d - 4
      have hfour : Finset.Ico m d = {m, m + 1, m + 2, m + 3} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hfour]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show m ≠ m + 1 by omega, show m ≠ m + 2 by omega, show m ≠ m + 3 by omega,
        show m + 1 ≠ m + 2 by omega, show m + 1 ≠ m + 3 by omega, show m + 2 ≠ m + 3 by omega,
        or_self, not_false_eq_true]
      have hsum0 : chi4 m + chi4 (m + 1 : ℕ) + chi4 (m + 2 : ℕ) + chi4 (m + 3 : ℕ) = 0 := by
        have hc : ∀ (k : ℕ), chi4 ((m + k : ℕ) : ℤ) = chi4 ((m % 4 + k : ℕ) : ℤ) := by
          intro k; unfold chi4
          have : (((m + k : ℕ) : ℤ) % 4) = (((m % 4 + k : ℕ) : ℤ) % 4) := by omega
          rw [this]
        rw [show (m : ℤ) = ((m + 0 : ℕ) : ℤ) by simp, hc 0, hc 1, hc 2, hc 3]
        rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
        simp [h, chi4]
      have hmod : m % 4 = d % 4 := by omega
      rw [hmod]
      linarith

def cTerm (d : ℕ) : ℤ :=
  if d % 4 = 0 then -(d / 2 : ℤ) else if d % 4 = 1 then 0 else if d % 4 = 2 then (d / 2 : ℤ) else 2

lemma hosw_inner_sum (n d : ℕ) (hd : 1 ≤ d) :
    ∑ x ∈ Finset.Ico 1 d,
      (gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) - gChi x ((x : ℤ) - d) - 2 * gChi x d) =
    ((d : ℤ) - 1) * (chi4 ((n / d : ℕ) : ℤ)) ^ 2 + cTerm d := by
  simp only [Finset.sum_sub_distrib, gChi, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul]
  rw [sum_chi4_mul_sub d hd, sum_chi4_Ico d hd]
  have hcard : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd
  rw [hcard]
  have hchid : chi4 d = if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 := by
    unfold chi4
    rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with h | h | h | h <;>
    · have h' : (d : ℤ) % 4 = (d % 4 : ℕ) := by omega
      rw [h', h]; norm_num
  rw [hchid]
  unfold cTerm
  rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with h | h | h | h <;>
  simp [h] <;> ring

/-- Divisor sum telescoping: ∑_{d∣n} ((d - 1) χ₄(n/d)² + cTerm d) = σ*(n) - dChi(n). -/
lemma divisor_sum_telescope (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (((d : ℤ) - 1) * (chi4 ((n / d : ℕ) : ℤ)) ^ 2 + cTerm d) =
    (∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)) - dChi n := by
  -- Factor n = 2^a * m with m odd
  set a := n.factorization 2
  set m := n / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hnm : 2 ^ a * m = n := Nat.mul_div_cancel' h2a_dvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hnm; omega
    · exact hpos
  have hm_odd : m % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ m := by
      intro hd
      have : 2 ^ (a + 1) ∣ n := by
        obtain ⟨c, hc⟩ := hd; exact ⟨c, by rw [← hnm, hc, pow_succ]; ring⟩
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp this
      omega
    omega
  have hcop : (2 ^ a).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left a
  -- Biject n.divisors with (Finset.range (a + 1)) ×ˢ m.divisors via (j, u) ↦ 2^j * u
  have hbij : ∀ F : ℕ → ℤ,
      ∑ d ∈ n.divisors, F d =
      ∑ u ∈ m.divisors, ∑ j ∈ Finset.range (a + 1), F (2 ^ j * u) := by
    intro F
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p => 2 ^ p.2 * p.1) ?_ ?_ ?_ ?_
    · intro ⟨u, j⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at hp
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rw [← hnm]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hp.1.1
    · intro ⟨u1, j1⟩ h1 ⟨u2, j2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at h1 h2
      have hu1_odd : Odd u1 := by
        have : u1 ∣ m := h1.1.1
        have h2 : ¬ 2 ∣ u1 := fun h => by have := h.trans this; omega
        exact Nat.odd_iff.mpr (by omega)
      have hu2_odd : Odd u2 := by
        have : u2 ∣ m := h2.1.1
        have h2 : ¬ 2 ∣ u2 := fun h => by have := h.trans this; omega
        exact Nat.odd_iff.mpr (by omega)
      have hc1 : (2 ^ j1).Coprime u2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        have := Nat.odd_iff.mp hu2_odd; omega)).pow_left j1
      have hc2 : (2 ^ j2).Coprime u1 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        have := Nat.odd_iff.mp hu1_odd; omega)).pow_left j2
      have hpow_eq : 2 ^ j1 = 2 ^ j2 := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right ⟨u1, heq.symm⟩)
        (hc2.dvd_of_dvd_mul_right ⟨u2, heq⟩)
      have hj : j1 = j2 := Nat.pow_right_injective (by omega) hpow_eq
      have hmul_eq : 2 ^ j1 * u1 = 2 ^ j1 * u2 := by simpa [hj] using heq
      have hu : u1 = u2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j1) hmul_eq
      exact Prod.ext hu hj
    · intro d hd
      simp only [Finset.mem_coe, Nat.mem_divisors] at hd
      set j := d.factorization 2
      set u := d / 2 ^ j
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd.1 hn)
      have hdj_dvd : 2 ^ j ∣ d := Nat.ordProj_dvd d 2
      have hdu : 2 ^ j * u = d := Nat.mul_div_cancel' hdj_dvd
      have hj_le : j ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (hdj_dvd.trans hd.1)
      have hu_not2 : ¬ 2 ∣ u := by
        intro h2u
        have : 2 ^ (j + 1) ∣ d := by
          obtain ⟨c, hc⟩ := h2u; exact ⟨c, by rw [← hdu, hc, pow_succ]; ring⟩
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mp this
        omega
      have hu_dvd_m : u ∣ m := by
        have hu_dvd_n : u ∣ 2 ^ a * m := by rw [hnm]; exact (dvd_mul_left u (2 ^ j)).trans (hdu ▸ hd.1)
        have hcop_u : u.Coprime (2 ^ a) := ((Nat.prime_two.coprime_iff_not_dvd.mpr hu_not2).symm).pow_right a
        exact hcop_u.dvd_of_dvd_mul_left hu_dvd_n
      refine ⟨(u, j), ?_, hdu⟩
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
      exact ⟨⟨hu_dvd_m, by omega⟩, by omega⟩
    · intro _ _; rfl
  -- Apply hbij to LHS, σ*(n), and dChi(n)
  rw [hbij]
  have hsig : ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ) =
      ∑ d ∈ n.divisors, (if ¬ 4 ∣ d then (d : ℤ) else 0) := by
    rw [Finset.sum_filter]
  rw [hsig, hbij, dChi, hbij, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Nat.mem_divisors] at hu
  have hu_odd : u % 2 = 1 := by
    have h2 : ¬ 2 ∣ u := fun h => by have := h.trans hu.1; omega
    omega
  -- Evaluate the inner sum over j ∈ range (a + 1) for odd u ∣ m
  have hq_chi : ∀ j ∈ Finset.range (a + 1),
      (chi4 ((n / (2 ^ j * u) : ℕ) : ℤ)) ^ 2 = if j = a then 1 else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv : n / (2 ^ j * u) = 2 ^ (a - j) * (m / u) := by
      have hmul : 2 ^ j * u * (2 ^ (a - j) * (m / u)) = n := by
        calc 2 ^ j * u * (2 ^ (a - j) * (m / u))
            = (2 ^ j * 2 ^ (a - j)) * (u * (m / u)) := by ring
          _ = 2 ^ (j + (a - j)) * m := by rw [← pow_add, Nat.mul_div_cancel' hu.1]
          _ = 2 ^ a * m := by rw [Nat.add_sub_of_le (by omega)]
          _ = n := hnm
      rw [← hmul, Nat.mul_div_cancel_left _ (mul_pos (pow_pos (by omega) j) (Nat.pos_of_dvd_of_pos hu.1 hm_pos))]
    rw [hdiv]
    by_cases hja : j = a
    · subst hja
      simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
      have hmu_odd : (m / u) % 2 = 1 := by
        have h1 : u * (m / u) = m := Nat.mul_div_cancel' hu.1
        have h2 : ¬ 2 ∣ (m / u) := fun h => by
          have : 2 ∣ m := h1 ▸ dvd_mul_of_dvd_right h u; omega
        omega
      unfold chi4
      rcases (by omega : (m / u) % 4 = 1 ∨ (m / u) % 4 = 3) with h1 | h3
      · have : ((m / u : ℕ) : ℤ) % 4 = 1 := by omega
        rw [this]; norm_num
      · have : ((m / u : ℕ) : ℤ) % 4 = 3 := by omega
        rw [this]; norm_num
    · simp only [hja, ↓reduceIte]
      have hge1 : 1 ≤ a - j := by omega
      have heven : 2 ∣ 2 ^ (a - j) * (m / u) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      unfold chi4
      rcases (by omega : ((2 ^ (a - j) * (m / u) : ℕ) : ℤ) % 4 = 0 ∨ ((2 ^ (a - j) * (m / u) : ℕ) : ℤ) % 4 = 2) with h0 | h2
      · rw [h0]; norm_num
      · rw [h2]; norm_num
  have hlhs_inner :
      ∑ j ∈ Finset.range (a + 1), (((2 ^ j * u : ℕ) : ℤ) - 1) * (chi4 ((n / (2 ^ j * u) : ℕ) : ℤ)) ^ 2 =
      ((2 ^ a * u : ℕ) : ℤ) - 1 := by
    calc ∑ j ∈ Finset.range (a + 1), (((2 ^ j * u : ℕ) : ℤ) - 1) * (chi4 ((n / (2 ^ j * u) : ℕ) : ℤ)) ^ 2
        = ∑ j ∈ Finset.range (a + 1), (if j = a then (((2 ^ j * u : ℕ) : ℤ) - 1) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hq_chi j hj]; split_ifs <;> ring
      _ = ((2 ^ a * u : ℕ) : ℤ) - 1 := by simp
  rw [Finset.sum_add_distrib, hlhs_inner]
  -- Evaluate the three remaining sums over j ∈ range (a + 1) by induction on a
  have hC0 : cTerm u = 1 - chi4 u := by
    unfold cTerm chi4
    rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h1 | h3
    · have : (u : ℤ) % 4 = 1 := by omega
      simp [h1, this]
    · have : (u : ℤ) % 4 = 3 := by omega
      simp [h3, this]
  have hC1 : cTerm (2 * u) = u := by
    unfold cTerm
    have hmod : (2 * u) % 4 = 2 := by omega
    simp [hmod]
  have hCge2 : ∀ j : ℕ, 2 ≤ j → cTerm (2 ^ j * u) = -((2 ^ (j - 1) * u : ℕ) : ℤ) := by
    intro j hj
    unfold cTerm
    have h4 : 4 ∣ 2 ^ j * u := by
      have : 2 ^ 2 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj
      exact (show 4 = 2 ^ 2 by norm_num) ▸ dvd_mul_of_dvd_left this u
    have hmod : (2 ^ j * u) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    simp only [hmod, ↓reduceIte]
    have hdiv : ((2 ^ j * u : ℕ) : ℤ) / 2 = ((2 ^ (j - 1) * u : ℕ) : ℤ) := by
      have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), pow_succ']
      rw [hpow]; push_cast; rw [mul_assoc, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
  have hsumC : ∀ k : ℕ,
      (((2 ^ k * u : ℕ) : ℤ) - 1) + ∑ j ∈ Finset.range (k + 1), cTerm (2 ^ j * u) =
      (∑ j ∈ Finset.range (k + 1), (if ¬ 4 ∣ 2 ^ j * u then ((2 ^ j * u : ℕ) : ℤ) else 0)) -
      (∑ j ∈ Finset.range (k + 1), chi4 ((2 ^ j * u : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, hC0]
      have h4 : ¬ 4 ∣ u := by omega
      simp [h4]
    | succ k ih =>
      have h1 : ∑ j ∈ Finset.range (k + 1 + 1), cTerm (2 ^ j * u) =
          (∑ j ∈ Finset.range (k + 1), cTerm (2 ^ j * u)) + cTerm (2 ^ (k + 1) * u) :=
        Finset.sum_range_succ _ _
      have h2 : ∑ j ∈ Finset.range (k + 1 + 1), (if ¬ 4 ∣ 2 ^ j * u then ((2 ^ j * u : ℕ) : ℤ) else 0) =
          (∑ j ∈ Finset.range (k + 1), (if ¬ 4 ∣ 2 ^ j * u then ((2 ^ j * u : ℕ) : ℤ) else 0)) +
          (if ¬ 4 ∣ 2 ^ (k + 1) * u then ((2 ^ (k + 1) * u : ℕ) : ℤ) else 0) :=
        Finset.sum_range_succ _ _
      rw [h1, h2]
      have hchi_even : chi4 ((2 ^ (k + 1) * u : ℕ) : ℤ) = 0 := by
        unfold chi4
        have h2d : 2 ∣ 2 ^ (k + 1) * u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
        rcases (by omega : ((2 ^ (k + 1) * u : ℕ) : ℤ) % 4 = 0 ∨ ((2 ^ (k + 1) * u : ℕ) : ℤ) % 4 = 2) with h0 | h2
        · rw [h0]; norm_num
        · rw [h2]; norm_num
      have hsum_chi : ∑ j ∈ Finset.range (k + 1 + 1), chi4 ((2 ^ j * u : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (k + 1), chi4 ((2 ^ j * u : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ, hchi_even, add_zero]
      rw [hsum_chi]
      cases k with
      | zero =>
        simp only [Nat.zero_add, pow_zero, one_mul, pow_one, hC1] at ih ⊢
        have h4 : ¬ 4 ∣ 2 * u := by omega
        rw [if_pos h4]
        push_cast at ih ⊢; linarith
      | succ k =>
        have h4 : 4 ∣ 2 ^ (k + 2) * u := by
          have : 2 ^ 2 ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (by omega)
          exact (show 4 = 2 ^ 2 by norm_num) ▸ dvd_mul_of_dvd_left this u
        rw [if_neg (not_not.mpr h4), add_zero]
        rw [hCge2 (k + 2) (by omega), show k + 2 - 1 = k + 1 by omega]
        push_cast [pow_succ] at ih ⊢
        linarith
  exact hsumC a

/-- Convolution of dChi equals the sum over Sn n. -/
lemma conv_dChi_eq_sum_Sn (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, dChi k * dChi (n - k) = ∑ t ∈ Sn n, gChi t.1 t.2.1 := by
  unfold dChi
  have hlhs : ∑ k ∈ Finset.Ico 1 n, (∑ a ∈ k.divisors, chi4 a) * (∑ b ∈ (n - k).divisors, chi4 b) =
      ∑ p ∈ (Finset.Ico 1 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors),
        gChi p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    rfl
  rw [hlhs]
  refine Finset.sum_nbij (fun p => (p.2.1, p.2.2, p.1 / p.2.1, (n - p.1) / p.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨k, a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at hp
    rw [mem_Sn]
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hp.2.2.1 (by omega)
    have hx_pos : 0 < k / a := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1.1) ha_pos
    have hy_pos : 0 < (n - k) / b := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.2.1) hb_pos
    refine ⟨ha_pos, hb_pos, hx_pos, hy_pos, ?_⟩
    rw [Nat.mul_div_cancel' hp.2.1.1, Nat.mul_div_cancel' hp.2.2.1]
    omega
  · intro ⟨k1, a1, b1⟩ h1 ⟨k2, a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors] at h1 h2
    simp only [Prod.mk.injEq] at heq
    have ha : a1 = a2 := heq.1
    have hb : b1 = b2 := heq.2.1
    have hk : k1 = k2 := by
      calc k1 = a1 * (k1 / a1) := (Nat.mul_div_cancel' h1.2.1.1).symm
        _ = a1 * (k2 / a2) := by rw [heq.2.2.1]
        _ = a2 * (k2 / a2) := by rw [ha]
        _ = k2 := Nat.mul_div_cancel' h2.2.1.1
    subst hk; subst ha; subst hb; rfl
  · intro ⟨a, b, x, y⟩ ht
    simp only [Finset.mem_coe, mem_Sn] at ht
    refine ⟨⟨a * x, a, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Nat.mem_divisors]
      have hax_pos : 0 < a * x := mul_pos ht.1 ht.2.2.1
      have hby_pos : 0 < b * y := mul_pos ht.2.1 ht.2.2.2.1
      have hnk : n - a * x = b * y := by omega
      refine ⟨⟨hax_pos, by omega⟩, ⟨dvd_mul_right a x, by omega⟩, ⟨hnk ▸ dvd_mul_right b y, by omega⟩⟩
    · have hnk : n - a * x = b * y := by omega
      simp only [Prod.mk.injEq]
      exact ⟨trivial, trivial, Nat.mul_div_cancel_left x ht.1, by rw [hnk, Nat.mul_div_cancel_left y ht.2.1]⟩
  · intro _ _; rfl

/-- Ordered integer 4-square representations via GaussianInt × GaussianInt. -/
noncomputable def r4Set (n : ℕ) : Finset (GaussianInt × GaussianInt) :=
  ((Finset.range (n + 1)).sigma (fun k => normSet k ×ˢ normSet (n - k))).image (fun p => p.2)

lemma r4Set_card (n : ℕ) : (r4Set n).card = ∑ k ∈ Finset.range (n + 1), r2 k * r2 (n - k) := by
  unfold r4Set r2
  rw [Finset.card_image_of_injOn, Finset.card_sigma]
  · refine Finset.sum_congr rfl fun k _ => Finset.card_product _ _
  · intro ⟨k1, z1, w1⟩ h1 ⟨k2, z2, w2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_normSet] at h1 h2
    simp only [Prod.mk.injEq] at heq
    have hz : z1 = z2 := heq.1
    have hw : w1 = w2 := heq.2
    have hk : k1 = k2 := by
      have : (k1 : ℤ) = (k2 : ℤ) := by rw [← h1.2.1, hz, h2.2.1]
      exact_mod_cast this
    subst hk; subst hz; subst hw; rfl

lemma mem_r4Set {n : ℕ} {p : GaussianInt × GaussianInt} :
    p ∈ r4Set n ↔ p.1.norm + p.2.norm = n := by
  unfold r4Set
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_normSet]
  constructor
  · rintro ⟨⟨k, z, w⟩, ⟨hk, hz, hw⟩, rfl⟩
    dsimp only
    rw [hz, hw]
    exact_mod_cast Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
  · intro h
    have hnn1 := GaussianInt.norm_nonneg p.1
    have hnn2 := GaussianInt.norm_nonneg p.2
    set k := p.1.norm.natAbs
    have hk1 : (k : ℤ) = p.1.norm := GaussianInt.abs_natCast_norm p.1
    have hkle : k ≤ n := by omega
    refine ⟨⟨k, p⟩, ⟨by dsimp only; omega, hk1.symm, by dsimp only; omega⟩, rfl⟩

/-- Jacobi's Four-Square Theorem: r₄(n) = 8 ∑_{d ∣ n, 4 ∤ d} d for all n ≥ 1. -/
theorem jacobi_four_squares (n : ℕ) (hn : 0 < n) :
    ((r4Set n).card : ℤ) = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ) := by
  rw [r4Set_card]
  have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  simp only [Nat.sub_zero, Nat.sub_self, r2_zero, one_mul, mul_one]
  push_cast
  rw [r2_eq_four_mul_dChi hn]
  have hmid : ∑ k ∈ Finset.Ico 1 n, (r2 k : ℤ) * (r2 (n - k) : ℤ) =
      16 * ∑ k ∈ Finset.Ico 1 n, dChi k * dChi (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [r2_eq_four_mul_dChi hk.1, r2_eq_four_mul_dChi (by omega)]; ring
  rw [hmid, conv_dChi_eq_sum_Sn]
  have hhosw := hosw_gChi n hn
  have hinner : ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ico 1 d,
      (gChi ((n / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) - gChi x ((x : ℤ) - d) - 2 * gChi x d) =
      (∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)) - dChi n := by
    rw [← divisor_sum_telescope n hn]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact hosw_inner_sum n d (Nat.pos_of_mem_divisors hd)
  rw [hinner] at hhosw
  linarith

/-- Natural-number 4-square representations of n. -/
def r4NatSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (n + 1)
  (R ×ˢ (R ×ˢ (R ×ˢ R))).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n)

lemma mem_r4NatSet {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ r4NatSet n ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n := by
  rcases t with ⟨w, x, y, z⟩
  simp only [r4NatSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma r4Set_card_le_sixteen_mul_r4NatSet (n : ℕ) :
    (r4Set n).card ≤ 16 * (r4NatSet n).card := by
  let f : GaussianInt × GaussianInt → ℕ × ℕ × ℕ × ℕ :=
    fun p => (p.1.re.natAbs, p.1.im.natAbs, p.2.re.natAbs, p.2.im.natAbs)
  have hmaps : Set.MapsTo f (r4Set n : Set _) (r4NatSet n : Set _) := by
    intro p hp
    rw [Finset.mem_coe, mem_r4Set] at hp
    rw [Finset.mem_coe, mem_r4NatSet]
    dsimp only [f]
    zify
    simp only [sq_abs]
    simp only [Zsqrtd.norm] at hp
    linarith
  have hfiber : ∀ t ∈ r4NatSet n, ((r4Set n).filter (fun p => f p = t)).card ≤ 16 := by
    intro ⟨a, b, c, d⟩ _
    let signs : Finset ℤ := {1, -1}
    let box : Finset (GaussianInt × GaussianInt) :=
      (signs ×ˢ (signs ×ˢ (signs ×ˢ signs))).image (fun s =>
        (⟨s.1 * a, s.2.1 * b⟩, ⟨s.2.2.1 * c, s.2.2.2 * d⟩))
    have hsub : (r4Set n).filter (fun p => f p = (a, b, c, d)) ⊆ box := by
      intro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hp
      simp only [Finset.mem_filter, f, Prod.mk.injEq] at hp
      rcases hp.2 with ⟨hx1, hy1, hx2, hy2⟩
      have hsign : ∀ (u : ℤ) (k : ℕ), u.natAbs = k → ∃ s ∈ signs, s * k = u := by
        intro u k hu
        rcases Int.natAbs_eq u with h | h
        · exact ⟨1, by simp [signs], by rw [one_mul, ← hu, ← h]⟩
        · exact ⟨-1, by simp [signs], by rw [← hu]; linarith⟩
      obtain ⟨s1, hs1, h1⟩ := hsign x1 a hx1
      obtain ⟨s2, hs2, h2⟩ := hsign y1 b hy1
      obtain ⟨s3, hs3, h3⟩ := hsign x2 c hx2
      obtain ⟨s4, hs4, h4⟩ := hsign y2 d hy2
      simp only [box, Finset.mem_image, Finset.mem_product]
      refine ⟨(s1, s2, s3, s4), ⟨hs1, hs2, hs3, hs4⟩, ?_⟩
      ext <;> assumption
    calc ((r4Set n).filter (fun p => f p = (a, b, c, d))).card
        ≤ box.card := Finset.card_le_card hsub
      _ ≤ (signs ×ˢ (signs ×ˢ (signs ×ˢ signs))).card := Finset.card_image_le
      _ = 16 := by decide
  calc (r4Set n).card
      = ∑ t ∈ r4NatSet n, ((r4Set n).filter (fun p => f p = t)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _t ∈ r4NatSet n, 16 := Finset.sum_le_sum hfiber
    _ = 16 * (r4NatSet n).card := by simp [mul_comm]

/-- For every n ≥ 1 not divisible by 4, there are at least n/2 representations of n as a sum of 4 squares in ℕ⁴. -/
theorem r4NatSet_card_ge_half {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) :
    n ≤ 2 * (r4NatSet n).card := by
  have hj := jacobi_four_squares n hn
  have hmem : n ∈ n.divisors.filter (fun d => ¬ 4 ∣ d) := by
    simp [Nat.mem_divisors, h4, Nat.ne_of_gt hn]
  have hsum_ge : (n : ℤ) ≤ ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ) :=
    Finset.single_le_sum (fun d _ => Nat.cast_nonneg d) hmem
  have h16 := r4Set_card_le_sixteen_mul_r4NatSet n
  omega

/-! ### Part 3: Divisor bound and greedy pairwise-disjoint 4-square representations -/

lemma succ_pow_five_le_300_mul_two_pow (e : ℕ) : (e + 1) ^ 5 ≤ 300 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    by_cases hlt : e < 15
    · interval_cases e <;> norm_num
    · have hge : 15 ≤ e := by omega
      have hstep : (e + 2) ^ 5 ≤ 2 * (e + 1) ^ 5 := by
        have h1 : (e + 1) ^ 4 ≥ 16 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have h2 : (e + 1) ^ 3 ≥ 16 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith [sq_nonneg (e : ℕ)]
      calc (e + 1 + 1) ^ 5 = (e + 2) ^ 5 := rfl
        _ ≤ 2 * (e + 1) ^ 5 := hstep
        _ ≤ 2 * (300 * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = 300 * 2 ^ (e + 1) := by ring

lemma succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega

/-- Auxiliary divisor bound tracking small primes (< 32). -/
lemma divisors_card_pow_five_aux (m : ℕ) (hm : 0 < m) :
    m.divisors.card ^ 5 ≤ 300 ^ (m.primeFactors.filter (· < 32)).card * m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      set e := m.factorization p
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd m)
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set r := m / p ^ e
      have hmul : p ^ e * r = m := Nat.mul_div_cancel' hpe_dvd
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · rw [h0, mul_zero] at hmul; omega
        · exact hpos
      have hpr : ¬ p ∣ r := by
        intro hd
        have : p ^ (e + 1) ∣ m := by
          obtain ⟨c, hc⟩ := hd; exact ⟨c, by rw [← hmul, hc, pow_succ]; ring⟩
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
        omega
      have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left e
      have hr_lt : r < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ e * r := Nat.mul_lt_mul_of_pos_right hpe_gt1 hr_pos
          _ = m := hmul
      have ihr := ih r hr_lt hr_pos
      have hdiv_card : m.divisors.card = (e + 1) * r.divisors.card := by
        rw [← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hpf : m.primeFactors = insert p r.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_r : p ∉ r.primeFactors := by
        simp [Nat.mem_primeFactors, hpr]
      rw [hdiv_card, mul_pow]
      by_cases hp32 : p < 32
      · have hfilt : (m.primeFactors.filter (· < 32)).card =
            (r.primeFactors.filter (· < 32)).card + 1 := by
          rw [hpf, Finset.filter_insert, if_pos hp32, Finset.card_insert_of_notMem]
          simp [hp_not_r]
        rw [hfilt, ← hmul]
        have hpe : (e + 1) ^ 5 ≤ 300 * p ^ e := by
          calc (e + 1) ^ 5 ≤ 300 * 2 ^ e := succ_pow_five_le_300_mul_two_pow e
            _ ≤ 300 * p ^ e := Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left hp.two_le e)
        calc (e + 1) ^ 5 * r.divisors.card ^ 5
            ≤ (300 * p ^ e) * (300 ^ (r.primeFactors.filter (· < 32)).card * r) :=
              Nat.mul_le_mul hpe ihr
          _ = 300 ^ ((r.primeFactors.filter (· < 32)).card + 1) * (p ^ e * r) := by
              rw [pow_succ']; ring
      · have hfilt : (m.primeFactors.filter (· < 32)).card =
            (r.primeFactors.filter (· < 32)).card := by
          rw [hpf, Finset.filter_insert, if_neg hp32]
        rw [hfilt, ← hmul]
        have hpe : (e + 1) ^ 5 ≤ p ^ e := by
          calc (e + 1) ^ 5 ≤ (2 ^ e) ^ 5 := Nat.pow_le_pow_left (succ_le_two_pow e) 5
            _ = 32 ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) e
        calc (e + 1) ^ 5 * r.divisors.card ^ 5
            ≤ p ^ e * (300 ^ (r.primeFactors.filter (· < 32)).card * r) :=
              Nat.mul_le_mul hpe ihr
          _ = 300 ^ (r.primeFactors.filter (· < 32)).card * (p ^ e * r) := by ring

/-- Pure Nat divisor bound: τ(m)^5 ≤ 300^32 * m for all m ≥ 1. -/
theorem divisors_card_pow_five_le {m : ℕ} (hm : 0 < m) :
    m.divisors.card ^ 5 ≤ 300 ^ 32 * m := by
  have h1 := divisors_card_pow_five_aux m hm
  have hcard : (m.primeFactors.filter (· < 32)).card ≤ 32 := by
    calc (m.primeFactors.filter (· < 32)).card
        ≤ (Finset.range 32).card := Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact hx.2)
      _ = 32 := Finset.card_range 32
  exact h1.trans (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) hcard))

/-- Dyadic divisor bound: for 0 < m < 2^(2k + 2), τ(m) ≤ 300^7 * 2^(2*(k/5) + 2). -/
lemma divisors_card_le_dyadic {m k : ℕ} (hm : 0 < m) (hmlt : m < 2 ^ (2 * k + 2)) :
    m.divisors.card ≤ 300 ^ 7 * 2 ^ (2 * (k / 5) + 2) := by
  have h5 := divisors_card_pow_five_le hm
  have h300 : 300 ^ 32 ≤ (300 ^ 7) ^ 5 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2pow : 2 * k + 2 ≤ (2 * (k / 5) + 2) * 5 := by omega
  have hmle : m ≤ (2 ^ (2 * (k / 5) + 2)) ^ 5 := by
    rw [← pow_mul]
    exact (le_of_lt hmlt).trans (Nat.pow_le_pow_right (by norm_num) h2pow)
  have hpow : m.divisors.card ^ 5 ≤ (300 ^ 7 * 2 ^ (2 * (k / 5) + 2)) ^ 5 := by
    rw [mul_pow]
    exact h5.trans (Nat.mul_le_mul h300 hmle)
  by_contra hgt
  push Not at hgt
  have := Nat.pow_lt_pow_left hgt (by norm_num : 5 ≠ 0)
  omega

/-- Generic greedy independent-set extraction on a Finset. -/
lemma exists_pairwise_disjoint_subset {α : Type*} (F : Finset α) (R : α → α → Prop)
    [DecidableRel R] (D : ℕ) (_hD : 0 < D)
    (hdeg : ∀ x ∈ F, (F.filter (fun y => R x y)).card ≤ D)
    (hrefl : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x) :
    ∃ I ⊆ F, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) ∧ F.card ≤ I.card * D := by
  induction hcard : F.card using Nat.strongRecOn generalizing F with
  | ind N ih =>
    by_cases hE : F = ∅
    · subst hE; simp at hcard; subst hcard; exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      let F' := F.filter (fun y => ¬ R x y)
      have hsub : F' ⊆ F := Finset.filter_subset _ _
      have hx_not : x ∉ F' := by simp [F', hrefl x]
      have hlt : F'.card < N := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hx_not (h ▸ hx)⟩)
      have hdeg' : ∀ y ∈ F', (F'.filter (fun z => R y z)).card ≤ D := fun y hy =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg y (hsub hy))
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih F'.card hlt F' hdeg' rfl
      refine ⟨insert x I', Finset.insert_subset hx (hI'sub.trans hsub), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact absurd rfl hab
        · exact (Finset.mem_filter.mp (hI'sub hb')).2
        · intro hba; exact (Finset.mem_filter.mp (hI'sub ha')).2 (hsym _ _ hba)
        · exact hI'ind a ha' b hb' hab
      · have hpart : F.card = F'.card + (F.filter (fun y => R x y)).card := by
          have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun y => R x y)
          dsimp only [F']
          omega
        have hx_not_I' : x ∉ I' := fun h => hx_not (hI'sub h)
        rw [Finset.card_insert_of_notMem hx_not_I', add_mul, one_mul, ← hcard, hpart]
        exact Nat.add_le_add hI'card (hdeg x hx)

/-! ### Part 4: Finite Probabilistic Method (pure Finset weighted sums) -/

/-- Weight of a subset B ⊆ U under independent inclusion probability p. -/
def subsetWeight {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) (B : Finset α) : ℝ :=
  p ^ B.card * (1 - p) ^ (U.card - B.card)

lemma subsetWeight_nonneg {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset α) : 0 ≤ subsetWeight U p B :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_subsetWeight_eq_one {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ B ∈ U.powerset, subsetWeight U p B = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [subsetWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ B ∈ s.powerset, subsetWeight (insert a s) p B =
            (1 - p) * ∑ B ∈ s.powerset, subsetWeight s p B := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hle : B.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
          unfold subsetWeight
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ']
          ring
        have h2 : ∑ B ∈ s.powerset, subsetWeight (insert a s) p (insert a B) =
            p * ∑ B ∈ s.powerset, subsetWeight s p B := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold subsetWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ, pow_succ']
          ring
        rw [h1, h2, ih]; ring
      · intro B1 hB1 B2 hB2 heq
        have ha1 : a ∉ B1 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hB1) h)
        have ha2 : a ∉ B2 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hB2) h)
        have := congr_arg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro B hB hBimg
      rw [Finset.mem_image] at hBimg
      obtain ⟨C, _, rfl⟩ := hBimg
      exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))

/-- Factoring subsetWeight across a disjoint union U = U1 ∪ U2. -/
lemma sum_subsetWeight_union {α : Type*} [DecidableEq α] {U1 U2 : Finset α}
    (hdisj : Disjoint U1 U2) (p : ℝ) (f1 f2 : Finset α → ℝ) :
    ∑ B ∈ (U1 ∪ U2).powerset, subsetWeight (U1 ∪ U2) p B * (f1 (B ∩ U1) * f2 (B ∩ U2)) =
    (∑ B1 ∈ U1.powerset, subsetWeight U1 p B1 * f1 B1) *
    (∑ B2 ∈ U2.powerset, subsetWeight U2 p B2 * f2 B2) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · intro ⟨B1, B2⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hq.1 hq.2
  · intro ⟨B1, B2⟩ h1 ⟨C1, C2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at h1 h2
    have hdisj12 : Disjoint B1 U2 := Disjoint.mono_left h1.1 hdisj
    have hdisj21 : Disjoint B2 U1 := Disjoint.mono_left h1.2 hdisj.symm
    have hdisjC12 : Disjoint C1 U2 := Disjoint.mono_left h2.1 hdisj
    have hdisjC21 : Disjoint C2 U1 := Disjoint.mono_left h2.2 hdisj.symm
    have hfst : B1 = C1 := by
      have := congr_arg (fun t => t ∩ U1) heq
      dsimp only at this
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr h1.1, Finset.inter_eq_left.mpr h2.1,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj21,
          Finset.disjoint_iff_inter_eq_empty.mp hdisjC21,
          Finset.union_empty, Finset.union_empty] at this
      exact this
    have hsnd : B2 = C2 := by
      have := congr_arg (fun t => t ∩ U2) heq
      dsimp only at this
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr h1.2, Finset.inter_eq_left.mpr h2.2,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj12,
          Finset.disjoint_iff_inter_eq_empty.mp hdisjC12,
          Finset.empty_union, Finset.empty_union] at this
      exact this
    exact Prod.ext hfst hsnd
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_powerset] at hB
    refine ⟨(B ∩ U1, B ∩ U2), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hB]
  · intro ⟨B1, B2⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    have hq1 : B1 ⊆ U1 := hq.1
    have hq2 : B2 ⊆ U2 := hq.2
    have hdisjB : Disjoint B1 B2 := Disjoint.mono hq1 hq2 hdisj
    have h1 : (B1 ∪ B2) ∩ U1 = B1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hq1,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hq2 hdisj.symm), Finset.union_empty]
    have h2 : (B1 ∪ B2) ∩ U2 = B2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hq2,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hq1 hdisj), Finset.empty_union]
    dsimp only
    rw [h1, h2]
    unfold subsetWeight
    have hcU : (U1 ∪ U2).card = U1.card + U2.card := Finset.card_union_of_disjoint hdisj
    have hcB : (B1 ∪ B2).card = B1.card + B2.card := Finset.card_union_of_disjoint hdisjB
    have hle1 : B1.card ≤ U1.card := Finset.card_le_card hq.1
    have hle2 : B2.card ≤ U2.card := Finset.card_le_card hq.2
    have hsub : U1.card + U2.card - (B1.card + B2.card) = (U1.card - B1.card) + (U2.card - B2.card) := by omega
    rw [hcU, hcB, hsub, pow_add, pow_add]
    ring

/-- Probability that a single element x ∈ U is included in B is p. -/
lemma sum_subsetWeight_mem {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) {x : α} (hx : x ∈ U) :
    ∑ B ∈ U.powerset, subsetWeight U p B * (if x ∈ B then (1 : ℝ) else 0) = p := by
  have hU : U = {x} ∪ (U.erase x) := by
    ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases hy : y = x
    · subst hy; simp [hx]
    · simp [hy]
  have hdisj : Disjoint ({x} : Finset α) (U.erase x) := by simp
  conv_lhs => rw [hU]
  have hf : ∀ B ∈ ({x} ∪ U.erase x).powerset,
      subsetWeight ({x} ∪ U.erase x) p B * (if x ∈ B then (1 : ℝ) else 0) =
      subsetWeight ({x} ∪ U.erase x) p B *
        ((if x ∈ B ∩ {x} then (1 : ℝ) else 0) * (fun _ => (1 : ℝ)) (B ∩ U.erase x)) := by
    intro B _; simp
  rw [Finset.sum_congr rfl hf, sum_subsetWeight_union hdisj p (fun B => if x ∈ B then 1 else 0) (fun _ => 1)]
  simp only [mul_one, sum_subsetWeight_eq_one]
  have hpows : ({x} : Finset α).powerset = {∅, {x}} := by
    ext B; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  rw [hpows, Finset.sum_pair (by simp)]
  simp [subsetWeight]

/-- Expected cardinality of B ∩ A is p * |A| for A ⊆ U. -/
lemma sum_subsetWeight_inter_card {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (p : ℝ) :
    ∑ B ∈ U.powerset, subsetWeight U p B * ((B ∩ A).card : ℝ) = p * (A.card : ℝ) := by
  have hcard : ∀ B : Finset α, ((B ∩ A).card : ℝ) = ∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0) := by
    intro B
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp [and_comm]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ A, ∑ B ∈ U.powerset, subsetWeight U p B * (if x ∈ B then (1 : ℝ) else 0) = p :=
    fun x hx => sum_subsetWeight_mem U p (hAU hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Probability that B does NOT contain S (for S ⊆ U) is 1 - p^|S|. -/
lemma sum_subsetWeight_not_subset {α : Type*} [DecidableEq α] (U S : Finset α)
    (hSU : S ⊆ U) (p : ℝ) :
    ∑ B ∈ U.powerset, subsetWeight U p B * (if S ⊆ B then (0 : ℝ) else 1) = 1 - p ^ S.card := by
  have hU : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
  have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
  conv_lhs => rw [hU]
  have hf : ∀ B ∈ (S ∪ (U \ S)).powerset,
      subsetWeight (S ∪ (U \ S)) p B * (if S ⊆ B then (0 : ℝ) else 1) =
      subsetWeight (S ∪ (U \ S)) p B *
        ((if S ⊆ B ∩ S then (0 : ℝ) else 1) * (fun _ => (1 : ℝ)) (B ∩ (U \ S))) := by
    intro B _; simp [Finset.subset_inter_iff]
  rw [Finset.sum_congr rfl hf, sum_subsetWeight_union hdisj p (fun B => if S ⊆ B then 0 else 1) (fun _ => 1)]
  simp only [mul_one, sum_subsetWeight_eq_one]
  -- Over S.powerset, S ⊆ B iff B = S
  have h1 : ∑ B ∈ S.powerset, subsetWeight S p B * (if S ⊆ B then (0 : ℝ) else 1) =
      (∑ B ∈ S.powerset, subsetWeight S p B) - subsetWeight S p S := by
    have hsplit : ∑ B ∈ S.powerset, subsetWeight S p B =
        (∑ B ∈ S.powerset, subsetWeight S p B * (if S ⊆ B then (0 : ℝ) else 1)) +
        (∑ B ∈ S.powerset, subsetWeight S p B * (if S ⊆ B then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
    have honly : ∑ B ∈ S.powerset, subsetWeight S p B * (if S ⊆ B then (1 : ℝ) else 0) =
        subsetWeight S p S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro B hB hne
        have hnot : ¬ S ⊆ B := fun hsub => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hB) hsub)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl S)) h
    linarith
  rw [h1, sum_subsetWeight_eq_one]
  simp [subsetWeight]

/-- Key independence lemma: for a pairwise disjoint family of subsets S_i ⊆ U,
    P(∀ i, ¬ S_i ⊆ B) = ∏ i, (1 - p^|S_i|). -/
lemma sum_subsetWeight_avoid_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (p : ℝ) (I : Finset ι) (S : ι → Finset α)
    (hsub : ∀ i ∈ I, S i ⊆ U)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) :
    ∑ B ∈ U.powerset, subsetWeight U p B * (if ∀ i ∈ I, ¬ S i ⊆ B then (1 : ℝ) else 0) =
    ∏ i ∈ I, (1 - p ^ (S i).card) := by
  induction I using Finset.induction_on generalizing U with
  | empty => simp [sum_subsetWeight_eq_one]
  | insert i₀ I' hi₀ ih =>
    have hSi₀ : S i₀ ⊆ U := hsub i₀ (Finset.mem_insert_self _ _)
    let U' := U \ S i₀
    have hU : U = S i₀ ∪ U' := (Finset.union_sdiff_of_subset hSi₀).symm
    have hdisjU : Disjoint (S i₀) U' := Finset.disjoint_sdiff
    have hsub' : ∀ i ∈ I', S i ⊆ U' := fun i hi => by
      rw [Finset.subset_sdiff]
      exact ⟨hsub i (Finset.mem_insert_of_mem hi),
             hdisj i (Finset.mem_insert_of_mem hi) i₀ (Finset.mem_insert_self _ _) (fun h => hi₀ (h ▸ hi))⟩
    have hdisj' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (S i) (S j) :=
      fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    conv_lhs => rw [hU]
    have hf : ∀ B ∈ (S i₀ ∪ U').powerset,
        subsetWeight (S i₀ ∪ U') p B * (if ∀ i ∈ insert i₀ I', ¬ S i ⊆ B then (1 : ℝ) else 0) =
        subsetWeight (S i₀ ∪ U') p B *
          ((if S i₀ ⊆ B ∩ S i₀ then (0 : ℝ) else 1) *
           (if ∀ i ∈ I', ¬ S i ⊆ B ∩ U' then (1 : ℝ) else 0)) := by
      intro B _
      have h1 : S i₀ ⊆ B ∩ S i₀ ↔ S i₀ ⊆ B := by simp [Finset.subset_inter_iff]
      have h2 : (∀ i ∈ I', ¬ S i ⊆ B ∩ U') ↔ (∀ i ∈ I', ¬ S i ⊆ B) := by
        refine forall₂_congr fun i hi => not_congr ?_
        rw [Finset.subset_inter_iff]
        exact and_iff_left (hsub' i hi)
      by_cases ha : S i₀ ⊆ B <;> by_cases hb : ∀ i ∈ I', ¬ S i ⊆ B <;>
        simp [h1, h2, ha, hb]
    rw [Finset.sum_congr rfl hf,
        sum_subsetWeight_union hdisjU p
          (fun B => if S i₀ ⊆ B then (0 : ℝ) else 1)
          (fun B => if ∀ i ∈ I', ¬ S i ⊆ B then (1 : ℝ) else 0),
        sum_subsetWeight_not_subset (S i₀) (S i₀) (Finset.Subset.refl _) p,
        ih U' hsub' hdisj', Finset.prod_insert hi₀]

/-! ### Part 5: Constructing the sparse (1, 1, 1)-universal set S -/

/-- The coordinate set {w, x, y, z} of a 4-tuple. -/
def coordSet (t : ℕ × ℕ × ℕ × ℕ) : Finset ℕ :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

lemma coordSet_card_le_four (t : ℕ × ℕ × ℕ × ℕ) : (coordSet t).card ≤ 4 := by
  unfold coordSet
  calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ).card
      ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({t.2.2.1, t.2.2.2} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({t.2.2.2} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

lemma coordSet_subset_range {n k : ℕ} (hn : n < 2 ^ (2 * k + 2)) {t : ℕ × ℕ × ℕ × ℕ}
    (ht : t ∈ r4NatSet n) : coordSet t ⊆ Finset.range (2 ^ (k + 1)) := by
  rw [mem_r4NatSet] at ht
  intro u hu
  simp only [coordSet, Finset.mem_insert, Finset.mem_singleton] at hu
  rw [Finset.mem_range]
  have hsq : u ^ 2 < (2 ^ (k + 1)) ^ 2 := by
    have hpow : (2 ^ (k + 1)) ^ 2 = 2 ^ (2 * k + 2) := by rw [← pow_mul]; congr 1; omega
    rw [hpow]
    rcases hu with rfl | rfl | rfl | rfl <;> omega
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_left hge 2
  omega

/-- Number of pairs (y, z) ∈ ℕ² with y² + z² = t is at most r2 t. -/
lemma card_two_squares_nat_le_r2 (t : ℕ) :
    (((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 = t)).card ≤ r2 t := by
  unfold r2
  refine Finset.card_le_card_of_injOn (fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt)) ?_ ?_
  · intro ⟨y, z⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_coe, mem_normSet]
    simp only [Zsqrtd.norm]
    have h := hp.2
    zify at h
    linarith
  · intro ⟨y1, z1⟩ _ ⟨y2, z2⟩ _ heq
    have h1 := congr_arg Zsqrtd.re heq
    have h2 := congr_arg Zsqrtd.im heq
    simp only [Int.natCast_inj] at h1 h2
    exact Prod.ext h1 h2

/-- Number of 4-tuples in r4NatSet n with first coordinate u. -/
lemma card_r4NatSet_fst_eq {n k : ℕ} (hn : n < 2 ^ (2 * k + 2)) (u : ℕ) :
    ((r4NatSet n).filter (fun t => t.1 = u)).card ≤ 32 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5)) := by
  let S := (r4NatSet n).filter (fun t => t.1 = u)
  have hmaps : Set.MapsTo (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) (S : Set _)
      (Finset.range (2 ^ (k + 1)) : Set _) := by
    intro t ht
    simp only [S, Finset.mem_coe, Finset.mem_filter] at ht
    exact coordSet_subset_range hn ht.1 (by simp [coordSet])
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ x ∈ Finset.range (2 ^ (k + 1)),
      (S.filter (fun t => t.2.1 = x)).card ≤ 4 * 300 ^ 7 * 2 ^ (2 * (k / 5) + 2) := by
    intro x _
    by_cases hle : u ^ 2 + x ^ 2 ≤ n
    · set rem := n - (u ^ 2 + x ^ 2)
      let P := ((Finset.range (rem + 1)) ×ˢ (Finset.range (rem + 1))).filter
        (fun p => p.1 ^ 2 + p.2 ^ 2 = rem)
      have hcard_le : (S.filter (fun t => t.2.1 = x)).card ≤ P.card := by
        refine Finset.card_le_card_of_injOn (fun t => (t.2.2.1, t.2.2.2)) ?_ ?_
        · intro ⟨w, x', y, z⟩ ht
          simp only [S, Finset.mem_coe, Finset.mem_filter, mem_r4NatSet] at ht
          rcases ht with ⟨⟨hsum0, rfl⟩, rfl⟩
          simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          have hsum : y ^ 2 + z ^ 2 = rem := by omega
          refine ⟨⟨?_, ?_⟩, hsum⟩ <;> nlinarith
        · intro ⟨w1, x1, y1, z1⟩ h1 ⟨w2, x2, y2, z2⟩ h2 heq
          simp only [S, Finset.mem_coe, Finset.mem_filter] at h1 h2
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨h1.1.2.trans h2.1.2.symm, h1.2.trans h2.2.symm, heq.1, heq.2⟩
      have hP : P.card ≤ r2 rem := card_two_squares_nat_le_r2 rem
      have hr2 : r2 rem ≤ 4 * 300 ^ 7 * 2 ^ (2 * (k / 5) + 2) := by
        rcases Nat.eq_zero_or_pos rem with hr0 | hrpos
        · rw [hr0, r2_zero]
          have h1 : 1 ≤ 2 ^ (2 * (k / 5) + 2) := Nat.one_le_two_pow
          have h2 : 1 ≤ 4 * 300 ^ 7 := by norm_num
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        · have hremlt : rem < 2 ^ (2 * k + 2) := by omega
          calc r2 rem ≤ 4 * rem.divisors.card := r2_le_four_mul_divisors hrpos
            _ ≤ 4 * (300 ^ 7 * 2 ^ (2 * (k / 5) + 2)) :=
                Nat.mul_le_mul_left 4 (divisors_card_le_dyadic hrpos hremlt)
            _ = 4 * 300 ^ 7 * 2 ^ (2 * (k / 5) + 2) := by ring
      exact hcard_le.trans (hP.trans hr2)
    · have hempty : S.filter (fun t => t.2.1 = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨w, x', y, z⟩ ht
        simp only [S, Finset.mem_filter, mem_r4NatSet] at ht
        rcases ht with ⟨⟨hsum0, rfl⟩, rfl⟩
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  calc ∑ x ∈ Finset.range (2 ^ (k + 1)), (S.filter (fun t => t.2.1 = x)).card
      ≤ ∑ _x ∈ Finset.range (2 ^ (k + 1)), (4 * 300 ^ 7 * 2 ^ (2 * (k / 5) + 2)) :=
        Finset.sum_le_sum hfiber
    _ = 2 ^ (k + 1) * (4 * 300 ^ 7 * 2 ^ (2 * (k / 5) + 2)) := by simp
    _ = 32 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5)) := by
        rw [pow_add, pow_succ, pow_add]; ring

/-- Number of 4-tuples in r4NatSet n containing u in any of the 4 positions. -/
lemma card_r4NatSet_mem_coord {n k : ℕ} (hn : n < 2 ^ (2 * k + 2)) (u : ℕ) :
    ((r4NatSet n).filter (fun t => u ∈ coordSet t)).card ≤ 128 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5)) := by
  have hsub : (r4NatSet n).filter (fun t => u ∈ coordSet t) ⊆
      ((r4NatSet n).filter (fun t => t.1 = u)) ∪
      ((r4NatSet n).filter (fun t => t.2.1 = u)) ∪
      ((r4NatSet n).filter (fun t => t.2.2.1 = u)) ∪
      ((r4NatSet n).filter (fun t => t.2.2.2 = u)) := by
    intro t ht
    simp only [Finset.mem_filter, coordSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ht ⊢
    rcases ht.2 with h | h | h | h
    · left; left; left; exact ⟨ht.1, h.symm⟩
    · left; left; right; exact ⟨ht.1, h.symm⟩
    · left; right; exact ⟨ht.1, h.symm⟩
    · right; exact ⟨ht.1, h.symm⟩
  have hperm2 : ((r4NatSet n).filter (fun t => t.2.1 = u)).card =
      ((r4NatSet n).filter (fun t => t.1 = u)).card := by
    refine Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h ⊢; exact ⟨by linarith, h.2⟩
    · intro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2.1, heq.1, heq.2.2.1, heq.2.2.2⟩
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h
      exact ⟨(b, a, c, d), by simp only [Finset.mem_filter, mem_r4NatSet]; exact ⟨by linarith, h.2⟩, rfl⟩
  have hperm3 : ((r4NatSet n).filter (fun t => t.2.2.1 = u)).card =
      ((r4NatSet n).filter (fun t => t.1 = u)).card := by
    refine Finset.card_bij (fun t _ => (t.2.2.1, t.2.1, t.1, t.2.2.2)) ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h ⊢; exact ⟨by linarith, h.2⟩
    · intro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2.2.1, heq.2.1, heq.1, heq.2.2.2⟩
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h
      exact ⟨(c, b, a, d), by simp only [Finset.mem_filter, mem_r4NatSet]; exact ⟨by linarith, h.2⟩, rfl⟩
  have hperm4 : ((r4NatSet n).filter (fun t => t.2.2.2 = u)).card =
      ((r4NatSet n).filter (fun t => t.1 = u)).card := by
    refine Finset.card_bij (fun t _ => (t.2.2.2, t.2.1, t.2.2.1, t.1)) ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h ⊢; exact ⟨by linarith, h.2⟩
    · intro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2.2.2, heq.2.1, heq.2.2.1, heq.1⟩
    · intro ⟨a, b, c, d⟩ h; simp only [Finset.mem_filter, mem_r4NatSet] at h
      exact ⟨(d, b, c, a), by simp only [Finset.mem_filter, mem_r4NatSet]; exact ⟨by linarith, h.2⟩, rfl⟩
  have h1 := card_r4NatSet_fst_eq hn u
  calc ((r4NatSet n).filter (fun t => u ∈ coordSet t)).card
      ≤ (((r4NatSet n).filter (fun t => t.1 = u)) ∪
          ((r4NatSet n).filter (fun t => t.2.1 = u)) ∪
          ((r4NatSet n).filter (fun t => t.2.2.1 = u)) ∪
          ((r4NatSet n).filter (fun t => t.2.2.2 = u))).card := Finset.card_le_card hsub
    _ ≤ ((r4NatSet n).filter (fun t => t.1 = u)).card +
        ((r4NatSet n).filter (fun t => t.2.1 = u)).card +
        ((r4NatSet n).filter (fun t => t.2.2.1 = u)).card +
        ((r4NatSet n).filter (fun t => t.2.2.2 = u)).card := by
          have ha := Finset.card_union_le
            (((r4NatSet n).filter (fun t => t.1 = u)) ∪ ((r4NatSet n).filter (fun t => t.2.1 = u)) ∪
              ((r4NatSet n).filter (fun t => t.2.2.1 = u)))
            ((r4NatSet n).filter (fun t => t.2.2.2 = u))
          have hb := Finset.card_union_le
            (((r4NatSet n).filter (fun t => t.1 = u)) ∪ ((r4NatSet n).filter (fun t => t.2.1 = u)))
            ((r4NatSet n).filter (fun t => t.2.2.1 = u))
          have hc := Finset.card_union_le
            ((r4NatSet n).filter (fun t => t.1 = u))
            ((r4NatSet n).filter (fun t => t.2.1 = u))
          omega
    _ = 4 * ((r4NatSet n).filter (fun t => t.1 = u)).card := by rw [hperm2, hperm3, hperm4]; ring
    _ ≤ 4 * (32 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5))) := Nat.mul_le_mul_left 4 h1
    _ = 128 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5)) := by ring

/-- Many pairwise coordinate-disjoint 4-square representations for n ∈ [2^(2k), 2^(2k+2)) with 4 ∤ n. -/
lemma exists_disjoint_four_squares {n k : ℕ} (hn_lo : 2 ^ (2 * k) ≤ n) (hn_hi : n < 2 ^ (2 * k + 2))
    (h4 : ¬ 4 ∣ n) :
    ∃ I ⊆ r4NatSet n,
      (∀ t1 ∈ I, ∀ t2 ∈ I, t1 ≠ t2 → Disjoint (coordSet t1) (coordSet t2)) ∧
      2 ^ (3 * (k / 5)) ≤ I.card * (1024 * 300 ^ 7) := by
  let D := 512 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5))
  have hD : 0 < D := by positivity
  let R : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → Prop :=
    fun t1 t2 => ¬ Disjoint (coordSet t1) (coordSet t2)
  have hdeg : ∀ t ∈ r4NatSet n, ((r4NatSet n).filter (fun s => R t s)).card ≤ D := by
    intro t _
    have hsub : (r4NatSet n).filter (fun s => R t s) ⊆
        (coordSet t).biUnion (fun u => (r4NatSet n).filter (fun s => u ∈ coordSet s)) := by
      intro s hs
      simp only [Finset.mem_filter, R, Finset.not_disjoint_iff] at hs
      obtain ⟨u, hut, hus⟩ := hs.2
      exact Finset.mem_biUnion.mpr ⟨u, hut, Finset.mem_filter.mpr ⟨hs.1, hus⟩⟩
    calc ((r4NatSet n).filter (fun s => R t s)).card
        ≤ ((coordSet t).biUnion (fun u => (r4NatSet n).filter (fun s => u ∈ coordSet s))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ coordSet t, ((r4NatSet n).filter (fun s => u ∈ coordSet s)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ coordSet t, (128 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5))) :=
          Finset.sum_le_sum fun u _ => card_r4NatSet_mem_coord hn_hi u
      _ = (coordSet t).card * (128 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5))) := by simp
      _ ≤ 4 * (128 * 300 ^ 7 * 2 ^ (k + 2 * (k / 5))) :=
          Nat.mul_le_mul_right _ (coordSet_card_le_four t)
      _ = D := by dsimp only [D]; ring
  have hrefl : ∀ t, R t t := fun t => by
    simp only [R, Finset.not_disjoint_iff]
    exact ⟨t.1, by simp [coordSet], by simp [coordSet]⟩
  have hsym : ∀ t1 t2, R t1 t2 → R t2 t1 := fun _ _ h hdisj => h hdisj.symm
  obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_pairwise_disjoint_subset (r4NatSet n) R D hD hdeg hrefl hsym
  refine ⟨I, hIsub, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    have := hIind t1 ht1 t2 ht2 hne
    exact not_not.mp this
  · have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by omega) _) hn_lo
    have hhalf := r4NatSet_card_ge_half hn_pos h4
    have hmul : 2 ^ (2 * k) ≤ I.card * (1024 * 300 ^ 7) * 2 ^ (k + 2 * (k / 5)) := by
      calc 2 ^ (2 * k) ≤ n := hn_lo
        _ ≤ 2 * (r4NatSet n).card := hhalf
        _ ≤ 2 * (I.card * D) := Nat.mul_le_mul_left 2 hIcard
        _ = I.card * (1024 * 300 ^ 7) * 2 ^ (k + 2 * (k / 5)) := by dsimp only [D]; ring
    have hexp : 3 * (k / 5) + (k + 2 * (k / 5)) ≤ 2 * k := by omega
    have hpow : 2 ^ (3 * (k / 5)) * 2 ^ (k + 2 * (k / 5)) ≤ 2 ^ (2 * k) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp
    exact Nat.le_of_mul_le_mul_right (hpow.trans hmul) (pow_pos (by omega) _)

/-- Threshold inequality: for k ≥ 1000, (1024 * 300^7) * (2*k + 3) < 4^(k/10). -/
lemma threshold_ineq {k : ℕ} (hk : 1000 ≤ k) :
    (1024 * 300 ^ 7) * (2 * k + 3) < 4 ^ (k / 10) := by
  have hm_ge : 100 ≤ k / 10 := by omega
  have hk_le : 2 * k + 3 ≤ 20 * (k / 10) + 23 := by omega
  have hmain : ∀ m : ℕ, 100 ≤ m → (1024 * 300 ^ 7) * (20 * m + 23) < 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hlin : 20 * (m + 1) + 23 ≤ 4 * (20 * m + 23) := by omega
      calc (1024 * 300 ^ 7) * (20 * (m + 1) + 23)
          ≤ (1024 * 300 ^ 7) * (4 * (20 * m + 23)) := Nat.mul_le_mul_left _ hlin
        _ = 4 * ((1024 * 300 ^ 7) * (20 * m + 23)) := by ring
        _ < 4 * 4 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 4 ^ (m + 1) := by rw [pow_succ']
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hk_le) (hmain (k / 10) hm_ge)

/-- Existence of a good thin block B_k ⊆ [0, 2^(k+1)) for every k ≥ 1000. -/
lemma exists_good_block (k : ℕ) (hk : 1000 ≤ k) :
    ∃ B ⊆ Finset.range (2 ^ (k + 1)),
      (∀ n ∈ (Finset.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 2))).filter (fun n => ¬ 4 ∣ n),
        ∃ w ∈ B, ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ∧
      (∀ j ∈ Finset.range (k + 2),
        ((B ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ) <
          2 * ((k + 2 : ℕ) : ℝ) * (1 / (2 ^ (k / 10) : ℝ))) := by
  let U := Finset.range (2 ^ (k + 1))
  let p : ℝ := 1 / (2 ^ (k / 10) : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    unfold p
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (k / 10))
  let Targets := (Finset.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 2))).filter (fun n => ¬ 4 ∣ n)
  let covered (B : Finset ℕ) (n : ℕ) : Prop :=
    ∃ w ∈ B, ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2
  let bad1 (B : Finset ℕ) : ℝ :=
    ∑ n ∈ Targets, (if covered B n then (0 : ℝ) else 1)
  let Z (B : Finset ℕ) : ℝ :=
    ∑ j ∈ Finset.range (k + 2), ((B ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ)
  let E_Z : ℝ := ((k + 2 : ℕ) : ℝ) * p
  have hEZ_pos : 0 < E_Z := by positivity
  -- Bound E[bad1] < 1/2
  have hEbad1 : ∑ B ∈ U.powerset, subsetWeight U p B * bad1 B < 1 / 2 := by
    have hcomm : ∑ B ∈ U.powerset, subsetWeight U p B * bad1 B =
        ∑ n ∈ Targets, ∑ B ∈ U.powerset, subsetWeight U p B * (if covered B n then (0 : ℝ) else 1) := by
      simp_rw [bad1, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcomm]
    have hterm : ∀ n ∈ Targets,
        ∑ B ∈ U.powerset, subsetWeight U p B * (if covered B n then (0 : ℝ) else 1) <
          1 / (2 ^ (2 * k + 3) : ℝ) := by
      intro n hn
      simp only [Targets, Finset.mem_filter, Finset.mem_Ico] at hn
      obtain ⟨I, hIsub, hIdisj, hIcard⟩ := exists_disjoint_four_squares hn.1.1 hn.1.2 hn.2
      have hcoord_sub : ∀ t ∈ I, coordSet t ⊆ U := fun t ht =>
        coordSet_subset_range hn.1.2 (hIsub ht)
      have hle_avoid :
          ∑ B ∈ U.powerset, subsetWeight U p B * (if covered B n then (0 : ℝ) else 1) ≤
          ∑ B ∈ U.powerset, subsetWeight U p B * (if ∀ t ∈ I, ¬ coordSet t ⊆ B then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun B _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (subsetWeight_nonneg U (le_of_lt hp_pos) hp_le1 B)
        by_cases hc : covered B n
        · rw [if_pos hc]; split_ifs <;> norm_num
        · by_cases ha : ∀ t ∈ I, ¬ coordSet t ⊆ B
          · rw [if_neg hc, if_pos ha]
          · exfalso
            push Not at ha
            obtain ⟨t, htI, htB⟩ := ha
            have hmem := mem_r4NatSet.mp (hIsub htI)
            apply hc
            refine ⟨t.1, htB (by simp [coordSet]), t.2.1, htB (by simp [coordSet]),
                    t.2.2.1, htB (by simp [coordSet]), t.2.2.2, htB (by simp [coordSet]), hmem.symm⟩
      rw [sum_subsetWeight_avoid_disjoint U p I coordSet hcoord_sub hIdisj] at hle_avoid
      have hprod_le : ∏ t ∈ I, (1 - p ^ (coordSet t).card) ≤ Real.exp (-(I.card : ℝ) * p ^ 4) := by
        have h1 : ∀ t ∈ I, 1 - p ^ (coordSet t).card ≤ Real.exp (-(p ^ 4)) := by
          intro t _
          have hple : p ^ 4 ≤ p ^ (coordSet t).card :=
            pow_le_pow_of_le_one (le_of_lt hp_pos) hp_le1 (coordSet_card_le_four t)
          have hexp := Real.add_one_le_exp (-(p ^ 4))
          linarith
        have hnn : ∀ t ∈ I, 0 ≤ 1 - p ^ (coordSet t).card := fun t _ => by
          have : p ^ (coordSet t).card ≤ 1 := pow_le_one₀ (le_of_lt hp_pos) hp_le1
          linarith
        calc ∏ t ∈ I, (1 - p ^ (coordSet t).card)
            ≤ ∏ _t ∈ I, Real.exp (-(p ^ 4)) := Finset.prod_le_prod hnn h1
          _ = Real.exp (-(p ^ 4)) ^ I.card := by simp
          _ = Real.exp ((I.card : ℝ) * -(p ^ 4)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(I.card : ℝ) * p ^ 4) := by ring_nf
      -- Show (2*k + 3) < (I.card : ℝ) * p^4
      have hexp_gt : ((2 * k + 3 : ℕ) : ℝ) < (I.card : ℝ) * p ^ 4 := by
        have hthresh : ((1024 * 300 ^ 7 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) < (4 ^ (k / 10) : ℝ) := by
          exact_mod_cast threshold_ineq hk
        have h6 : 2 ^ (6 * (k / 10)) ≤ 2 ^ (3 * (k / 5)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hIreal : ((2 ^ (6 * (k / 10)) : ℕ) : ℝ) ≤ (I.card : ℝ) * ((1024 * 300 ^ 7 : ℕ) : ℝ) := by
          exact_mod_cast h6.trans hIcard
        have hpow6 : ((2 ^ (6 * (k / 10)) : ℕ) : ℝ) = (4 ^ (k / 10) : ℝ) * (2 ^ (k / 10) : ℝ) ^ 4 := by
          push_cast
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1; omega
        have hCpos : (0 : ℝ) < ((1024 * 300 ^ 7 : ℕ) : ℝ) := by positivity
        have h2pos : (0 : ℝ) < (2 ^ (k / 10) : ℝ) ^ 4 := by positivity
        unfold p
        rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ h2pos]
        nlinarith
      have h2_le_exp : (2 : ℝ) ^ (2 * k + 3) ≤ Real.exp ((2 * k + 3 : ℕ) : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ (2 * k + 3) ≤ (Real.exp 1) ^ (2 * k + 3) := pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp ((2 * k + 3 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hexp_lt : Real.exp (-(I.card : ℝ) * p ^ 4) < 1 / (2 ^ (2 * k + 3) : ℝ) := by
        rw [show -(I.card : ℝ) * p ^ 4 = -((I.card : ℝ) * p ^ 4) by ring, Real.exp_neg, ← one_div]
        have hlt : Real.exp ((2 * k + 3 : ℕ) : ℝ) < Real.exp ((I.card : ℝ) * p ^ 4) :=
          Real.exp_lt_exp.mpr hexp_gt
        have h2lt : (2 : ℝ) ^ (2 * k + 3) < Real.exp ((I.card : ℝ) * p ^ 4) := lt_of_le_of_lt h2_le_exp hlt
        exact one_div_lt_one_div_of_lt (by positivity) h2lt
      exact lt_of_le_of_lt (hle_avoid.trans hprod_le) hexp_lt
    have hTcard : Targets.card ≤ 2 ^ (2 * k + 2) := by
      calc Targets.card ≤ (Finset.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 2))).card := Finset.card_filter_le _ _
        _ = 2 ^ (2 * k + 2) - 2 ^ (2 * k) := Nat.card_Ico _ _
        _ ≤ 2 ^ (2 * k + 2) := Nat.sub_le _ _
    have hTne : Targets.Nonempty := by
      refine ⟨2 ^ (2 * k) + 1, ?_⟩
      simp only [Targets, Finset.mem_filter, Finset.mem_Ico]
      have h4d : 4 ∣ 2 ^ (2 * k) := by
        have : 2 ^ 2 ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (by omega)
        exact (show 4 = 2 ^ 2 by norm_num) ▸ this
      have hlt : 2 ^ (2 * k) + 1 < 2 ^ (2 * k + 2) := by
        have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
        rw [pow_add]; omega
      exact ⟨⟨by omega, hlt⟩, by omega⟩
    calc ∑ n ∈ Targets, ∑ B ∈ U.powerset, subsetWeight U p B * (if covered B n then (0 : ℝ) else 1)
        < ∑ _n ∈ Targets, (1 / (2 ^ (2 * k + 3) : ℝ)) := Finset.sum_lt_sum_of_nonempty hTne hterm
      _ = (Targets.card : ℝ) / (2 ^ (2 * k + 3) : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ (2 ^ (2 * k + 2) : ℝ) / (2 ^ (2 * k + 3) : ℝ) := by
          gcongr; exact_mod_cast hTcard
      _ = 1 / 2 := by
          rw [show (2 : ℝ) ^ (2 * k + 3) = (2 : ℝ) ^ (2 * k + 2) * 2 by rw [← pow_succ]]
          field_simp
  -- Compute E[Z] = E_Z
  have hEZ : ∑ B ∈ U.powerset, subsetWeight U p B * Z B = E_Z := by
    simp_rw [Z, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (k + 2),
        ∑ B ∈ U.powerset, subsetWeight U p B * (((B ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ)) = p := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : Finset.range (2 ^ j) ⊆ U :=
        Finset.range_mono (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : ∀ B : Finset ℕ,
          subsetWeight U p B * (((B ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ)) =
          (subsetWeight U p B * ((B ∩ Finset.range (2 ^ j)).card : ℝ)) / (2 ^ j : ℝ) := fun B => by ring
      simp_rw [h1, ← Finset.sum_div, sum_subsetWeight_inter_card U _ hsub p, Finset.card_range]
      push_cast
      have h2pos : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combined expectation < 1
  have htotal : ∑ B ∈ U.powerset, subsetWeight U p B * (bad1 B + Z B / (2 * E_Z)) <
      ∑ B ∈ U.powerset, subsetWeight U p B * (1 : ℝ) := by
    have hlhs : ∑ B ∈ U.powerset, subsetWeight U p B * (bad1 B + Z B / (2 * E_Z)) =
        (∑ B ∈ U.powerset, subsetWeight U p B * bad1 B) +
        (∑ B ∈ U.powerset, subsetWeight U p B * Z B) / (2 * E_Z) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    rw [hlhs, hEZ]
    have hrhs : ∑ B ∈ U.powerset, subsetWeight U p B * (1 : ℝ) = 1 := by
      simp [sum_subsetWeight_eq_one]
    rw [hrhs]
    have hdiv : E_Z / (2 * E_Z) = 1 / 2 := by field_simp
    linarith
  -- Extract a witness B ∈ U.powerset
  have hex : ∃ B ∈ U.powerset, bad1 B + Z B / (2 * E_Z) < 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ B ∈ U.powerset, subsetWeight U p B * (1 : ℝ) ≤
        ∑ B ∈ U.powerset, subsetWeight U p B * (bad1 B + Z B / (2 * E_Z)) := by
      refine Finset.sum_le_sum fun B hB => ?_
      exact mul_le_mul_of_nonneg_left (hall B hB) (subsetWeight_nonneg U (le_of_lt hp_pos) hp_le1 B)
    linarith
  obtain ⟨B, hBU, hgood⟩ := hex
  have hZ_nonneg : 0 ≤ Z B := Finset.sum_nonneg fun j _ => by positivity
  have hbad1_nonneg : 0 ≤ bad1 B := Finset.sum_nonneg fun n _ => by split_ifs <;> norm_num
  refine ⟨B, Finset.mem_powerset.mp hBU, ?_, ?_⟩
  · intro n hn
    by_contra hnc
    have hge1 : 1 ≤ bad1 B := by
      have hterm : (if covered B n then (0 : ℝ) else 1) = 1 := if_neg hnc
      calc (1 : ℝ) = (if covered B n then (0 : ℝ) else 1) := hterm.symm
        _ ≤ ∑ m ∈ Targets, (if covered B m then (0 : ℝ) else 1) :=
            Finset.single_le_sum (f := fun m => if covered B m then (0 : ℝ) else 1)
              (fun m _ => by split_ifs <;> norm_num) hn
    have hdiv_nn : 0 ≤ Z B / (2 * E_Z) := div_nonneg hZ_nonneg (by positivity)
    linarith
  · intro j hj
    have hZlt : Z B < 2 * E_Z := by
      have hlt1 : Z B / (2 * E_Z) < 1 := by linarith
      exact (div_lt_one (by positivity)).mp hlt1
    have hterm_le : ((B ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ) ≤ Z B :=
      Finset.single_le_sum (f := fun i => ((B ∩ Finset.range (2 ^ i)).card : ℝ) / (2 ^ i : ℝ))
        (fun i _ => by positivity) hj
    have h2EZ : 2 * E_Z = 2 * ((k + 2 : ℕ) : ℝ) * (1 / (2 ^ (k / 10) : ℝ)) := by
      dsimp only [E_Z, p]; ring
    linarith

/-- Chosen block B_k for k ≥ 1000 (empty for k < 1000). -/
noncomputable def Bseq (k : ℕ) : Finset ℕ :=
  if hk : 1000 ≤ k then (exists_good_block k hk).choose else ∅

lemma Bseq_subset (k : ℕ) : Bseq k ⊆ Finset.range (2 ^ (k + 1)) := by
  unfold Bseq
  split_ifs with hk
  · exact (exists_good_block k hk).choose_spec.1
  · exact Finset.empty_subset _

lemma Bseq_covers {k n : ℕ} (hk : 1000 ≤ k) (hlo : 2 ^ (2 * k) ≤ n) (hhi : n < 2 ^ (2 * k + 2))
    (h4 : ¬ 4 ∣ n) :
    ∃ w ∈ Bseq k, ∃ x ∈ Bseq k, ∃ y ∈ Bseq k, ∃ z ∈ Bseq k,
      n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
  unfold Bseq
  rw [dif_pos hk]
  exact (exists_good_block k hk).choose_spec.2.1 n (by simp [Finset.mem_Ico, hlo, hhi, h4])

lemma Bseq_density_bound (k : ℕ) {j : ℕ} (hj : j ≤ k + 1) :
    ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ) ≤
      2 * ((k + 2 : ℕ) : ℝ) * (1 / (2 ^ (k / 10) : ℝ)) := by
  unfold Bseq
  split_ifs with hk
  · exact le_of_lt ((exists_good_block k hk).choose_spec.2.2 j (Finset.mem_range.mpr (by omega)))
  · simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- The base thin set S₀ and its 2-power closure S. -/
def S0 : Set ℕ := {m : ℕ | m < 2 ^ 1000 ∨ ∃ k : ℕ, 1000 ≤ k ∧ m ∈ Bseq k}

def Sfinal : Set ℕ := {n : ℕ | ∃ a m : ℕ, m ∈ S0 ∧ n = 2 ^ a * m}

/-- Every positive integer n factors as 4^a * m with 4 ∤ m and 0 < m. -/
lemma exists_four_pow_mul_not_dvd (n : ℕ) (hn : 0 < n) :
    ∃ a m : ℕ, 0 < m ∧ ¬ 4 ∣ m ∧ n = 4 ^ a * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨q, hq⟩ := h4
      have hqpos : 0 < q := by omega
      have hqlt : q < n := by omega
      obtain ⟨a, m, hmpos, hm4, hqm⟩ := ih q hqlt hqpos
      refine ⟨a + 1, m, hmpos, hm4, ?_⟩
      rw [hq, hqm, pow_succ']; ring
    · exact ⟨0, n, hn, h4, by simp⟩

/-- Universality of Sfinal for (1, 1, 1). -/
lemma Sfinal_universal :
    ∀ n : ℕ, ∃ w x y z : ℕ, w ∈ Sfinal ∧ x ∈ Sfinal ∧ y ∈ Sfinal ∧ z ∈ Sfinal ∧
      n = w ^ 2 + 1 * x ^ 2 + 1 * y ^ 2 + 1 * z ^ 2 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 0 ∈ Sfinal := ⟨0, 0, Or.inl (by positivity), by simp⟩
    exact ⟨0, 0, 0, 0, h0, h0, h0, h0, by norm_num⟩
  · obtain ⟨a, m, hmpos, hm4, hnm⟩ := exists_four_pow_mul_not_dvd n hn
    have hm_rep : ∃ w x y z : ℕ, w ∈ S0 ∧ x ∈ S0 ∧ y ∈ S0 ∧ z ∈ S0 ∧
        m = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
      by_cases hsmall : m < 2 ^ 2000
      · obtain ⟨w, x, y, z, hsum⟩ := Nat.sum_four_squares m
        have hlt : ∀ u : ℕ, u ^ 2 ≤ m → u < 2 ^ 1000 := by
          intro u hu
          by_contra hge; push Not at hge
          have h1 : (2 ^ 1000) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hge 2
          have h2 : (2 ^ 1000) ^ 2 = 2 ^ 2000 := by rw [← pow_mul]
          omega
        refine ⟨w, x, y, z,
          Or.inl (hlt w (by omega)), Or.inl (hlt x (by omega)),
          Or.inl (hlt y (by omega)), Or.inl (hlt z (by omega)), hsum.symm⟩
      · push Not at hsmall
        set k := Nat.log 4 m
        have hk_ge : 1000 ≤ k := by
          have h4pow : 4 ^ 1000 = 2 ^ 2000 := by
            rw [show (4 : ℕ) = 2 ^ 2 by omega, ← pow_mul]
          exact Nat.le_log_of_pow_le (by omega) (h4pow.symm ▸ hsmall)
        have hlo : 2 ^ (2 * k) ≤ m := by
          have h4k : 4 ^ k ≤ m := Nat.pow_log_le_self 4 (by omega)
          have heq : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by omega, ← pow_mul]
          exact heq ▸ h4k
        have hhi : m < 2 ^ (2 * k + 2) := by
          have h4k1 : m < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
          have heq : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by omega, ← pow_mul, mul_add, mul_one]
          exact heq ▸ h4k1
        obtain ⟨w, hw, x, hx, y, hy, z, hz, hsum⟩ := Bseq_covers hk_ge hlo hhi hm4
        exact ⟨w, x, y, z, Or.inr ⟨k, hk_ge, hw⟩, Or.inr ⟨k, hk_ge, hx⟩,
               Or.inr ⟨k, hk_ge, hy⟩, Or.inr ⟨k, hk_ge, hz⟩, hsum⟩
    obtain ⟨w, x, y, z, hw, hx, hy, hz, hsum⟩ := hm_rep
    refine ⟨2 ^ a * w, 2 ^ a * x, 2 ^ a * y, 2 ^ a * z,
      ⟨a, w, hw, rfl⟩, ⟨a, x, hx, rfl⟩, ⟨a, y, hy, rfl⟩, ⟨a, z, hz, rfl⟩, ?_⟩
    rw [hnm, hsum]
    have h4a : 4 ^ a = (2 ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4a]; ring

/-- Elementary rational geometric bound on the block density term. -/
lemma block_density_le_geom (k : ℕ) :
    2 * ((k + 2 : ℕ) : ℝ) * (1 / (2 ^ (k / 10) : ℝ)) ≤ 304 * (39 / 40 : ℝ) ^ k := by
  have h1 : (1 : ℝ) / (2 ^ (k / 10) : ℝ) ≤ 2 * (19 / 20 : ℝ) ^ k := by
    rw [div_le_iff₀ (by positivity)]
    have h2019 : (20 / 19 : ℝ) ^ 10 ≤ 2 := by norm_num
    have hrem : (20 / 19 : ℝ) ^ (k % 10) ≤ 2 := by
      have hlt : k % 10 < 10 := Nat.mod_lt k (by omega)
      calc (20 / 19 : ℝ) ^ (k % 10) ≤ (20 / 19 : ℝ) ^ 10 :=
            pow_le_pow_right₀ (by norm_num) (le_of_lt hlt)
        _ ≤ 2 := h2019
    have hpow : (20 / 19 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ (k / 10) := by
      have hdiv : 10 * (k / 10) + k % 10 = k := Nat.div_add_mod k 10
      conv_lhs => rw [← hdiv, pow_add, pow_mul]
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2019 _) hrem (by positivity) (by positivity)
    have hinv : (19 / 20 : ℝ) ^ k * (20 / 19 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) < (20 / 19 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt (show (0 : ℝ) < (19 / 20 : ℝ) ^ k by positivity))
    calc (1 : ℝ) = (19 / 20 : ℝ) ^ k * (20 / 19 : ℝ) ^ k := hinv.symm
      _ ≤ (19 / 20 : ℝ) ^ k * (2 * (2 : ℝ) ^ (k / 10)) := hmul
      _ = 2 * (19 / 20 : ℝ) ^ k * (2 : ℝ) ^ (k / 10) := by ring
  have h2 : 4 * ((k + 2 : ℕ) : ℝ) ≤ 304 * (39 / 38 : ℝ) ^ k := by
    have hbern : 1 + (k : ℝ) * (1 / 38 : ℝ) ≤ (1 + (1 / 38 : ℝ)) ^ k :=
      one_add_mul_le_pow (by norm_num) k
    have h39 : (1 : ℝ) + 1 / 38 = 39 / 38 := by norm_num
    rw [h39] at hbern
    push_cast
    linarith
  calc 2 * ((k + 2 : ℕ) : ℝ) * (1 / (2 ^ (k / 10) : ℝ))
      ≤ 2 * ((k + 2 : ℕ) : ℝ) * (2 * (19 / 20 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (4 * ((k + 2 : ℕ) : ℝ)) * (19 / 20 : ℝ) ^ k := by ring
    _ ≤ (304 * (39 / 38 : ℝ) ^ k) * (19 / 20 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 304 * ((39 / 38 : ℝ) * (19 / 20 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
    _ = 304 * (39 / 40 : ℝ) ^ k := by norm_num

/-- Bound on |S0 ∩ [0, 2^j)|: at most C_S * (39/20)^j. -/
lemma S0_range_card_le (j : ℕ) :
    (((Finset.range (2 ^ j)).filter (fun m => m ∈ S0)).card : ℝ) ≤
      ((2 ^ 1000 : ℝ) + 12860) * (39 / 20 : ℝ) ^ j := by
  -- Find K ≥ j so large that for all k ≥ K, Bseq k ∩ Finset.range (2^j) = ∅
  have htend : Filter.Tendsto (fun k : ℕ => 304 * (2 : ℝ) ^ j * (39 / 40 : ℝ) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 39 / 40)
      (by norm_num : (39 / 40 : ℝ) < 1)).const_mul (304 * (2 : ℝ) ^ j)
  have hev := (tendsto_order.mp htend).2 1 (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  set K := max j K0
  have hempty : ∀ k : ℕ, K ≤ k → Bseq k ∩ Finset.range (2 ^ j) = ∅ := by
    intro k hk
    rw [Finset.eq_empty_iff_forall_notMem]
    by_contra hne
    push Not at hne
    have hcard_ge1 : (1 : ℝ) ≤ ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hj_le : j ≤ k + 1 := by omega
    have hbd := Bseq_density_bound k hj_le
    have hgeom := block_density_le_geom k
    have hle1 : ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) / (2 ^ j : ℝ) ≤ 304 * (39 / 40 : ℝ) ^ k :=
      hbd.trans hgeom
    have hlt1 : 304 * (2 : ℝ) ^ j * (39 / 40 : ℝ) ^ k < 1 := hK0 k (le_trans (le_max_right j K0) hk)
    have hcard_lt1 : ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) < 1 := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).mp hle1
      linarith
    linarith
  -- Cover S0 ∩ range(2^j) by range(2^1000) ∪ ⋃_{k < K} (Bseq k ∩ range(2^j))
  have hsub : (Finset.range (2 ^ j)).filter (fun m => m ∈ S0) ⊆
      Finset.range (2 ^ 1000) ∪
      (Finset.range K).biUnion (fun k => Bseq k ∩ Finset.range (2 ^ j)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion, Finset.mem_inter]
    rcases hm.2 with hsmall | ⟨k, _, hmk⟩
    · left; exact hsmall
    · right
      have hklt : k < K := by
        by_contra hge; push Not at hge
        have hemp := hempty k hge
        have hmem : m ∈ Bseq k ∩ Finset.range (2 ^ j) :=
          Finset.mem_inter.mpr ⟨hmk, Finset.mem_range.mpr hm.1⟩
        rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty m)
      exact ⟨k, hklt, hmk, hm.1⟩
  have hcard_nat : ((Finset.range (2 ^ j)).filter (fun m => m ∈ S0)).card ≤
      2 ^ 1000 + ∑ k ∈ Finset.range K, (Bseq k ∩ Finset.range (2 ^ j)).card := by
    calc ((Finset.range (2 ^ j)).filter (fun m => m ∈ S0)).card
        ≤ (Finset.range (2 ^ 1000) ∪
            (Finset.range K).biUnion (fun k => Bseq k ∩ Finset.range (2 ^ j))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (2 ^ 1000)).card +
            ((Finset.range K).biUnion (fun k => Bseq k ∩ Finset.range (2 ^ j))).card :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ 1000 + ∑ k ∈ Finset.range K, (Bseq k ∩ Finset.range (2 ^ j)).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hcard_real : (((Finset.range (2 ^ j)).filter (fun m => m ∈ S0)).card : ℝ) ≤
      (2 ^ 1000 : ℝ) + ∑ k ∈ Finset.range K, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) := by
    exact_mod_cast hcard_nat
  -- Split range K into range j and Ico j K
  have hsplit : Finset.range K = Finset.range j ∪ Finset.Ico j K := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j K) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hcard_real
  -- Sum 1: k < j
  have hsum1 : ∑ k ∈ Finset.range j, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) ≤
      700 * (39 / 20 : ℝ) ^ j := by
    have hterm : ∀ k ∈ Finset.range j,
        ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) ≤ 608 * (39 / 20 : ℝ) ^ k := by
      intro k _
      have hsubk : Bseq k ∩ Finset.range (2 ^ j) ⊆ Bseq k ∩ Finset.range (2 ^ (k + 1)) := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1, Bseq_subset k hx.1⟩
      have hle : ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) ≤
          ((Bseq k ∩ Finset.range (2 ^ (k + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubk
      have hbd := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp
        ((Bseq_density_bound k (le_refl _)).trans (block_density_le_geom k))
      calc ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ)
          ≤ 304 * (39 / 40 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := hle.trans hbd
        _ = 608 * ((39 / 40 : ℝ) * 2) ^ k := by rw [pow_succ, mul_pow]; ring
        _ = 608 * (39 / 20 : ℝ) ^ k := by norm_num
    calc ∑ k ∈ Finset.range j, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ)
        ≤ ∑ k ∈ Finset.range j, (608 * (39 / 20 : ℝ) ^ k) := Finset.sum_le_sum hterm
      _ = 608 * ∑ k ∈ Finset.range j, (39 / 20 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ = 608 * (((39 / 20 : ℝ) ^ j - 1) / (39 / 20 - 1)) := by rw [geom_sum_eq (by norm_num)]
      _ ≤ 700 * (39 / 20 : ℝ) ^ j := by
          have hpos : (0 : ℝ) ≤ (39 / 20 : ℝ) ^ j := by positivity
          have heq : 608 * (((39 / 20 : ℝ) ^ j - 1) / (39 / 20 - 1)) =
              640 * ((39 / 20 : ℝ) ^ j - 1) := by ring
          linarith
  -- Sum 2: j ≤ k < K
  have hsum2 : ∑ k ∈ Finset.Ico j K, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) ≤
      12160 * (39 / 20 : ℝ) ^ j := by
    have hterm : ∀ k ∈ Finset.Ico j K,
        ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) ≤ 304 * (2 : ℝ) ^ j * (39 / 40 : ℝ) ^ k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hbd := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).mp
        ((Bseq_density_bound k (by omega)).trans (block_density_le_geom k))
      linarith
    have hgeom : ∑ k ∈ Finset.Ico j K, (39 / 40 : ℝ) ^ k ≤ 40 * (39 / 40 : ℝ) ^ j := by
      have hshift : ∑ k ∈ Finset.Ico j K, (39 / 40 : ℝ) ^ k =
          (39 / 40 : ℝ) ^ j * ∑ t ∈ Finset.range (K - j), (39 / 40 : ℝ) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k1 h1 k2 h2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2; dsimp only at heq; omega
        · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
          refine ⟨j + t, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          rw [← pow_add, Nat.add_sub_of_le hk.1]
      rw [hshift, geom_sum_eq (by norm_num)]
      have hnn : (0 : ℝ) ≤ (39 / 40 : ℝ) ^ (K - j) := by positivity
      have hnn2 : (0 : ℝ) ≤ (39 / 40 : ℝ) ^ j := by positivity
      have hle40 : ((39 / 40 : ℝ) ^ (K - j) - 1) / (39 / 40 - 1) ≤ 40 := by
        have heq : ((39 / 40 : ℝ) ^ (K - j) - 1) / (39 / 40 - 1) =
            40 * (1 - (39 / 40 : ℝ) ^ (K - j)) := by ring
        linarith
      nlinarith
    calc ∑ k ∈ Finset.Ico j K, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ)
        ≤ ∑ k ∈ Finset.Ico j K, (304 * (2 : ℝ) ^ j * (39 / 40 : ℝ) ^ k) := Finset.sum_le_sum hterm
      _ = 304 * (2 : ℝ) ^ j * ∑ k ∈ Finset.Ico j K, (39 / 40 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ 304 * (2 : ℝ) ^ j * (40 * (39 / 40 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 12160 * ((2 : ℝ) * (39 / 40 : ℝ)) ^ j := by rw [mul_pow]; ring
      _ = 12160 * (39 / 20 : ℝ) ^ j := by norm_num
  have h1le : (1 : ℝ) ≤ (39 / 20 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h2pos : (0 : ℝ) ≤ (2 ^ 1000 : ℝ) := by positivity
  have h2mul : (2 ^ 1000 : ℝ) ≤ (2 ^ 1000 : ℝ) * (39 / 20 : ℝ) ^ j :=
    le_mul_of_one_le_right h2pos h1le
  calc (((Finset.range (2 ^ j)).filter (fun m => m ∈ S0)).card : ℝ)
      ≤ (2 ^ 1000 : ℝ) +
          (∑ k ∈ Finset.range j, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ) +
            ∑ k ∈ Finset.Ico j K, ((Bseq k ∩ Finset.range (2 ^ j)).card : ℝ)) := hcard_real
    _ ≤ (2 ^ 1000 : ℝ) * (39 / 20 : ℝ) ^ j +
          (700 * (39 / 20 : ℝ) ^ j + 12160 * (39 / 20 : ℝ) ^ j) :=
        add_le_add h2mul (add_le_add hsum1 hsum2)
    _ = ((2 ^ 1000 : ℝ) + 12860) * (39 / 20 : ℝ) ^ j := by
        rw [add_mul, ← add_mul]; norm_num

/-- Bound on |Sfinal ∩ [0, 2^j)|: at most 1 + 3 * (2^1000 + 12860) * (39/20)^j. -/
lemma Sfinal_range_card_le (j : ℕ) :
    (((Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal)).card : ℝ) ≤
      1 + 3 * ((2 ^ 1000 : ℝ) + 12860) * (39 / 20 : ℝ) ^ j := by
  have hsub : (Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal) ⊆
      insert 0 ((Finset.range j).biUnion (fun a =>
        ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).image (fun m => 2 ^ a * m))) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · left; rfl
    · right
      obtain ⟨a, m, hm0, rfl⟩ := hn.2
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · simp at hnpos
        · exact hp
      have h2a_lt : 2 ^ a < 2 ^ j := calc 2 ^ a = 2 ^ a * 1 := (mul_one _).symm
        _ ≤ 2 ^ a * m := Nat.mul_le_mul_left _ hmpos
        _ < 2 ^ j := hn.1
      have ha_lt : a < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2a_lt
      have hm_lt : m < 2 ^ (j - a) := by
        have hpow : 2 ^ a * 2 ^ (j - a) = 2 ^ j := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt ha_lt)]
        rw [← hpow] at hn
        exact Nat.lt_of_mul_lt_mul_left hn.1
      exact ⟨a, ha_lt, m, ⟨hm_lt, hm0⟩, rfl⟩
  have hnat : ((Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal)).card ≤
      1 + ∑ a ∈ Finset.range j, ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card := by
    calc ((Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal)).card
        ≤ (insert 0 ((Finset.range j).biUnion (fun a =>
            ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).image (fun m => 2 ^ a * m)))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.range j).biUnion (fun a =>
            ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).image (fun m => 2 ^ a * m))).card := by
          have := Finset.card_insert_le 0 ((Finset.range j).biUnion (fun a =>
            ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).image (fun m => 2 ^ a * m)))
          omega
      _ ≤ 1 + ∑ a ∈ Finset.range j,
            (((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).image (fun m => 2 ^ a * m)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ a ∈ Finset.range j, ((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) 1
  have hreal : (((Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal)).card : ℝ) ≤
      1 + ∑ a ∈ Finset.range j, (((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card : ℝ) := by
    exact_mod_cast hnat
  have hsum : ∑ a ∈ Finset.range j, (((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card : ℝ) ≤
      3 * ((2 ^ 1000 : ℝ) + 12860) * (39 / 20 : ℝ) ^ j := by
    set C : ℝ := (2 ^ 1000 : ℝ) + 12860
    have hCpos : 0 ≤ C := by positivity
    have h1 : ∑ a ∈ Finset.range j, (((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card : ℝ) ≤
        C * ∑ a ∈ Finset.range j, (39 / 20 : ℝ) ^ (j - a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => S0_range_card_le (j - a)
    have h2 : ∑ a ∈ Finset.range j, (39 / 20 : ℝ) ^ (j - a) ≤ 3 * (39 / 20 : ℝ) ^ j := by
      have hfactor : ∑ a ∈ Finset.range j, (39 / 20 : ℝ) ^ (j - a) =
          (39 / 20 : ℝ) ^ j * ∑ a ∈ Finset.range j, (20 / 39 : ℝ) ^ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        have h1 : (39 / 20 : ℝ) ^ j = (39 / 20 : ℝ) ^ (j - a) * (39 / 20 : ℝ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt ha)]
        rw [h1, mul_assoc, ← mul_pow]
        norm_num
      rw [hfactor, geom_sum_eq (by norm_num)]
      have hnn : (0 : ℝ) ≤ (20 / 39 : ℝ) ^ j := by positivity
      have hnn2 : (0 : ℝ) ≤ (39 / 20 : ℝ) ^ j := by positivity
      have hle3 : ((20 / 39 : ℝ) ^ j - 1) / (20 / 39 - 1) ≤ 3 := by
        have heq : ((20 / 39 : ℝ) ^ j - 1) / (20 / 39 - 1) =
            (39 / 19 : ℝ) * (1 - (20 / 39 : ℝ) ^ j) := by ring
        linarith
      nlinarith
    calc ∑ a ∈ Finset.range j, (((Finset.range (2 ^ (j - a))).filter (fun m => m ∈ S0)).card : ℝ)
        ≤ C * ∑ a ∈ Finset.range j, (39 / 20 : ℝ) ^ (j - a) := h1
      _ ≤ C * (3 * (39 / 20 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h2 hCpos
      _ = 3 * C * (39 / 20 : ℝ) ^ j := by rw [← mul_assoc, mul_comm C 3]
  linarith

/-- Sparsity of Sfinal: |{n ≤ x : n ∈ Sfinal}| / x → 0 as x → ∞. -/
lemma Sfinal_sparse :
    Filter.Tendsto
      (fun x : ℝ => (((Finset.Iic (Int.toNat (Int.floor x))).filter (fun n => n ∈ Sfinal)).card : ℝ) / x)
      Filter.atTop (nhds 0) := by
  let C : ℝ := 3 * ((2 ^ 1000 : ℝ) + 12860)
  let g : ℝ → ℝ := fun x =>
    let j := Nat.log 2 (Int.toNat (Int.floor x)) + 1
    2 * (1 / 2 : ℝ) ^ j + 2 * C * (39 / 40 : ℝ) ^ j
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hlog_tendsto : Filter.Tendsto (fun x : ℝ => Nat.log 2 (Int.toNat (Int.floor x)) + 1)
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨(2 ^ b : ℝ), fun x hx => ?_⟩
      have hfl : ((2 ^ b : ℕ) : ℤ) ≤ Int.floor x := by
        rw [Int.le_floor]; exact_mod_cast hx
      have hnat : 2 ^ b ≤ Int.toNat (Int.floor x) :=
        (Int.le_toNat (le_trans (Int.natCast_nonneg _) hfl)).mpr hfl
      have hlg : b ≤ Nat.log 2 (Int.toNat (Int.floor x)) :=
        Nat.le_log_of_pow_le (by norm_num) hnat
      omega
    have h1 : Filter.Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ j + 2 * C * (39 / 40 : ℝ) ^ j)
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      have hb : Filter.Tendsto (fun j : ℕ => 2 * C * (39 / 40 : ℝ) ^ j) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 39 / 40)
          (by norm_num : (39 / 40 : ℝ) < 1)).const_mul (2 * C)
      simpa using ha.add hb
    exact h1.comp hlog_tendsto
  refine squeeze_zero' ?_ ?_ hg_tendsto
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    set N := Int.toNat (Int.floor x)
    set j := Nat.log 2 N + 1
    have hN_ge2 : 2 ≤ N := by
      have : (2 : ℤ) ≤ Int.floor x := Int.le_floor.mpr (by exact_mod_cast hx)
      omega
    have hN_lt : N < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) N
    have hpow_le : 2 ^ (j - 1) ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_le_x : (N : ℝ) ≤ x := by
      have hfl_nn : 0 ≤ Int.floor x := by
        have : (2 : ℤ) ≤ Int.floor x := Int.le_floor.mpr (by exact_mod_cast hx); omega
      have h1 : (N : ℤ) = Int.floor x := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast (h1.symm ▸ Int.floor_le x)
    have hpow_le_x : (2 : ℝ) ^ (j - 1) ≤ x := le_trans (by exact_mod_cast hpow_le) hN_le_x
    have hsub : (Finset.Iic N).filter (fun n => n ∈ Sfinal) ⊆
        (Finset.range (2 ^ j)).filter (fun n => n ∈ Sfinal) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range] at hn ⊢
      exact ⟨lt_of_le_of_lt hn.1 hN_lt, hn.2⟩
    have hcard : (((Finset.Iic N).filter (fun n => n ∈ Sfinal)).card : ℝ) ≤
        1 + C * (39 / 20 : ℝ) ^ j :=
      (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (Sfinal_range_card_le j)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
    have hj_ge1 : 1 ≤ j := by omega
    have hpow_eq : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj_ge1, pow_succ']
    calc (((Finset.Iic N).filter (fun n => n ∈ Sfinal)).card : ℝ) / x
        ≤ (1 + C * (39 / 20 : ℝ) ^ j) / (2 : ℝ) ^ (j - 1) :=
          div_le_div₀ (by positivity) hcard hpow_pos hpow_le_x
      _ = 2 / (2 : ℝ) ^ j + 2 * C * ((39 / 20 : ℝ) ^ j / (2 : ℝ) ^ j) := by
          rw [hpow_eq]; field_simp
      _ = 2 * (1 / 2 : ℝ) ^ j + 2 * C * (39 / 40 : ℝ) ^ j := by
          rw [one_div, inv_pow, ← div_pow, div_eq_mul_inv]
          norm_num

end OMA.X_mo_504012

theorem OMA.solution : type_of% @OMA.S_mo_504012.main := by
  refine ⟨1, 1, 1, le_refl 1, le_refl 1, le_refl 1, OMA.X_mo_504012.Sfinal,
    OMA.X_mo_504012.Sfinal_sparse, OMA.X_mo_504012.Sfinal_universal⟩
