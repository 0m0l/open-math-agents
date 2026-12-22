import OMAReductions.R_oeis_a323748_R1

-- Step oeis-a323748.R1.H1: hypothesis H1 of reduction oeis-a323748.R1
-- Credit: @rongou

private def Ig : GaussianInt := ⟨0, 1⟩

private lemma Ig_sq : Ig ^ 2 = (-1 : GaussianInt) := by
  ext <;> decide

private lemma Ig_pow_two_mul (k : ℕ) : Ig ^ (2 * k) = (((-1 : ℤ) ^ k : ℤ) : GaussianInt) := by
  rw [pow_mul, Ig_sq]
  simp

private lemma Ig_pow_two_mul_add_one (k : ℕ) :
    Ig ^ (2 * k + 1) = (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig := by
  rw [pow_succ, Ig_pow_two_mul]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma gaussian_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

private lemma gaussian_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

private lemma gaussian_unit_eq_pow_odd (u : GaussianIntˣ) {p : ℕ} (hp : Odd p) :
    ∃ v : GaussianInt, v ^ p = (u : GaussianInt) := by
  have hmul : (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
    exact_mod_cast u.mul_inv
  have hnorm_mul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
    rw [← Zsqrtd.norm_mul, hmul, Zsqrtd.norm_one]
  have hn1 : 0 ≤ (u : GaussianInt).norm := GaussianInt.norm_nonneg _
  have hn2 : 0 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := GaussianInt.norm_nonneg _
  have hnorm : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have hd : (u : GaussianInt).norm ∣ 1 := ⟨_, hnorm_mul.symm⟩
    have h1 : (u : GaussianInt).norm = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h <;> linarith
    simpa [Zsqrtd.norm, sq] using h1
  have hu4 : (u : GaussianInt) ^ 4 = 1 := by
    have hcases : ((u : GaussianInt).re = 1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = -1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = 1) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = -1) := by
      have hre1 : -1 ≤ (u : GaussianInt).re := by nlinarith
      have hre2 : (u : GaussianInt).re ≤ 1 := by nlinarith
      have him1 : -1 ≤ (u : GaussianInt).im := by nlinarith
      have him2 : (u : GaussianInt).im ≤ 1 := by nlinarith
      interval_cases hre : (u : GaussianInt).re <;>
        interval_cases him : (u : GaussianInt).im <;> simp_all
    rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · have : (u : GaussianInt) = ⟨1, 0⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨-1, 0⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨0, 1⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨0, -1⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨t, rfl⟩ := hp
    omega
  rcases hmod with h1 | h3
  · refine ⟨(u : GaussianInt), ?_⟩
    rw [show p = 4 * (p / 4) + 1 by omega, pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]
  · refine ⟨(u : GaussianInt) ^ 3, ?_⟩
    rw [← pow_mul, show 3 * p = 4 * (3 * p / 4) + 1 by omega,
      pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]

private lemma gaussian_intCast_re (t : ℤ) : ((t : GaussianInt)).re = t := rfl

private lemma gaussian_intCast_im (t : ℤ) : ((t : GaussianInt)).im = 0 := rfl

private lemma gaussian_intCast_mul_Ig_re (t : ℤ) : ((t : GaussianInt) * Ig).re = 0 := by
  simp [Ig]

private lemma gaussian_intCast_mul_Ig_im (t : ℤ) : ((t : GaussianInt) * Ig).im = t := by
  simp [Ig]

private lemma pow_odd_gaussian_im_re (a b : ℤ) (m : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).im =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) ∧
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).re =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
  have hdecomp : (⟨a, b⟩ : GaussianInt) = (b : GaussianInt) * Ig + (a : GaussianInt) := by
    ext <;> simp [Ig]
  rw [hdecomp, add_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_two_mul]
  constructor
  · rw [gaussian_im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Zsqrtd.im_add, mul_pow, mul_pow, Ig_pow_two_mul, Ig_pow_two_mul_add_one]
    have h1 : (((b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
        (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt)).im) = 0 := by
      have hcast : (b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
          (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt) =
          (((b ^ (2 * k) * (-1 : ℤ) ^ k * a ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) : ℤ)) : GaussianInt) := by
        push_cast; rfl
      rw [hcast, gaussian_intCast_im]
    have h2 : (((b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
        (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt)).im) =
        (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
      have hsub : 2 * m + 1 - (2 * k + 1) = 2 * m - 2 * k := by omega
      rw [hsub]
      have hcast : (b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
          (a : GaussianInt) ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
          ((((-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) : ℤ)) : GaussianInt) * Ig := by
        push_cast; ring
      rw [hcast, gaussian_intCast_mul_Ig_im]
    rw [h1, h2, zero_add]
  · rw [gaussian_re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Zsqrtd.re_add, mul_pow, mul_pow, Ig_pow_two_mul, Ig_pow_two_mul_add_one]
    have h1 : (((b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
        (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt)).re) =
        (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
      have hcast : (b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
          (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt) =
          ((((-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) : ℤ)) : GaussianInt) := by
        push_cast; ring
      rw [hcast, gaussian_intCast_re]
    have h2 : (((b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
        (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt)).re) = 0 := by
      have hcast : (b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
          (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
          (((b ^ (2 * k + 1) * (-1 : ℤ) ^ k * a ^ (2 * m + 1 - (2 * k + 1)) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) : ℤ)) : GaussianInt) * Ig := by
        push_cast; ring
      rw [hcast, gaussian_intCast_mul_Ig_re]
    rw [h1, h2, add_zero]

private lemma le_two_pow_sub_two : ∀ j : ℕ, 4 ≤ j → j ≤ 2 ^ (j - 2) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases eq_or_ne n 3 with rfl | hn3
    · decide
    · have h4 : 4 ≤ n := by omega
      have hih := ih h4
      have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      omega

private lemma choose_mul_pair_eq (p j : ℕ) (hj : 2 ≤ j) (hp : 2 ≤ p) :
    j * (j - 1) * p.choose j = 2 * p.choose 2 * (p - 2).choose (j - 2) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (p' + 2).choose (j' + 2) * (j' + 2) = (p' + 2) * (p' + 1).choose (j' + 1) := by
    have := Nat.add_one_mul_choose_eq (p' + 1) (j' + 1)
    linarith
  have h2 : (p' + 1).choose (j' + 1) * (j' + 1) = (p' + 1) * p'.choose j' := by
    have := Nat.add_one_mul_choose_eq p' j'
    linarith
  have h3 : 2 * (p' + 2).choose 2 = (p' + 2) * (p' + 1) := by
    rw [Nat.choose_two_right]
    have hev : Even ((p' + 2) * (p' + 1)) := by
      simpa [mul_comm] using Nat.even_mul_succ_self (p' + 1)
    obtain ⟨t, ht⟩ := hev
    have hsub : p' + 2 - 1 = p' + 1 := by omega
    rw [hsub]
    omega
  calc
    (j' + 2) * (j' + 1) * (p' + 2).choose (j' + 2)
        = ((p' + 2).choose (j' + 2) * (j' + 2)) * (j' + 1) := by ring
    _ = (p' + 2) * ((p' + 1).choose (j' + 1) * (j' + 1)) := by rw [h1]; ring
    _ = ((p' + 2) * (p' + 1)) * p'.choose j' := by rw [h2]; ring
    _ = 2 * (p' + 2).choose 2 * p'.choose j' := by rw [h3]

private lemma gaussian_norm_pow (u : GaussianInt) (n : ℕ) :
    (u ^ n).norm = u.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma odd_prime_no_solution {x z p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hx : x ≠ 0) (heq : x ^ 2 + 1 = z ^ p) : False := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  -- x is even and z is odd
  have hx_even : 2 ∣ x := by
    by_contra hx_odd
    have hmod4 : (x ^ 2 + 1) % 4 = 2 := by
      have : x % 2 = 1 := by omega
      have h4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases h4 with h | h <;> rw [Nat.add_mod, Nat.pow_mod, h]
    have hz2 : 2 ∣ z := by
      have h2zp : 2 ∣ z ^ p := by omega
      exact Nat.prime_two.dvd_of_dvd_pow h2zp
    have h8 : 4 ∣ z ^ p := by
      have h2p : 2 ^ p ∣ z ^ p := pow_dvd_pow_of_dvd hz2 p
      have h4p : 4 ∣ 2 ^ p := by
        change 2 ^ 2 ∣ 2 ^ p
        exact pow_dvd_pow 2 (by omega)
      exact dvd_trans h4p h2p
    omega
  have hz_odd : ¬ 2 ∣ z := by
    intro h2z
    have h2zp : 2 ∣ z ^ p := dvd_pow h2z (by omega)
    obtain ⟨k, rfl⟩ := hx_even
    have hsq2 : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    omega
  -- Factor in GaussianInt
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  let α : GaussianInt := ⟨(x : ℤ), 1⟩
  let β : GaussianInt := ⟨(x : ℤ), -1⟩
  have hmul_G : α * β = ((z : GaussianInt)) ^ p := by
    have h1 : α * β = (((x ^ 2 + 1 : ℕ) : ℤ) : GaussianInt) := by
      ext <;> simp [α, β, sq]
    rw [h1, heq]
    push_cast
    rfl
  have hgcd_unit : IsUnit (gcd α β) := by
    set g := gcd α β
    have hg1 : g ∣ α := gcd_dvd_left α β
    have hg2 : g ∣ β := gcd_dvd_right α β
    have hg_diff : g ∣ α - β := dvd_sub hg1 hg2
    have hdiff : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
    rw [hdiff] at hg_diff
    obtain ⟨q1, hq1⟩ := hg_diff
    have hnd4 : g.norm ∣ 4 := by
      refine ⟨q1.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hq1
      rw [Zsqrtd.norm_mul] at h
      simpa [Zsqrtd.norm] using h
    have hg_prod : g ∣ ((z : GaussianInt)) ^ p := by
      rw [← hmul_G]
      exact dvd_mul_of_dvd_left hg1 β
    obtain ⟨q2, hq2⟩ := hg_prod
    have hndz : g.norm ∣ ((z : ℤ) ^ p) ^ 2 := by
      refine ⟨q2.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hq2
      rw [Zsqrtd.norm_mul] at h
      have hzG : (((z : GaussianInt)) ^ p).norm = ((z : ℤ) ^ p) ^ 2 := by
        rw [gaussian_norm_pow]
        have hz1 : ((z : GaussianInt)).norm = (z : ℤ) ^ 2 := by
          simp [Zsqrtd.norm, sq]
        rw [hz1, ← pow_mul, mul_comm 2 p, pow_mul]
      rw [hzG] at h
      exact h
    have hodd_z2 : ¬ (2 : ℤ) ∣ ((z : ℤ) ^ p) ^ 2 := by
      intro hd
      have h1 : (2 : ℤ) ∣ (z : ℤ) ^ p := Int.prime_two.dvd_of_dvd_pow hd
      have h2 : (2 : ℤ) ∣ (z : ℤ) := Int.prime_two.dvd_of_dvd_pow h1
      exact hz_odd (Int.ofNat_dvd.mp h2)
    have hgn_nonneg : 0 ≤ g.norm := GaussianInt.norm_nonneg g
    have hgn_one : g.norm = 1 := by
      obtain ⟨k, hk⟩ := hnd4
      have hk_pos : 1 ≤ k := by nlinarith
      have hgn_le : g.norm ≤ 4 := by nlinarith
      interval_cases hgn : g.norm
      · omega
      · rfl
      · exact False.elim (hodd_z2 (dvd_trans (by decide : (2 : ℤ) ∣ 2) (hgn ▸ hndz)))
      · omega
      · exact False.elim (hodd_z2 (dvd_trans (by decide : (2 : ℤ) ∣ 4) (hgn ▸ hndz)))
    have hgs : g * star g = 1 := by
      ext
      · simpa [Zsqrtd.norm, sq] using hgn_one
      · simp; ring
    exact isUnit_iff_exists_inv.mpr ⟨star g, hgs⟩
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hmul_G
  obtain ⟨v, hv⟩ := gaussian_unit_eq_pow_odd u hp_odd
  set γ : GaussianInt := w * v
  have hγp : γ ^ p = α := by
    calc
      γ ^ p = w ^ p * v ^ p := mul_pow w v p
      _ = w ^ p * (u : GaussianInt) := by rw [hv]
      _ = α := hu
  set a : ℤ := γ.re
  set b : ℤ := γ.im
  have hγ_eq : γ = ⟨a, b⟩ := by ext <;> rfl
  obtain ⟨m, hm⟩ := hp_odd
  have hm1 : 1 ≤ m := by omega
  have ⟨him_eq, hre_eq⟩ := pow_odd_gaussian_im_re a b m
  rw [← hγ_eq, ← hm, hγp] at him_eq hre_eq
  have him : (1 : ℤ) = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    simpa [α, hm] using him_eq
  have hre : (x : ℤ) = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
        (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
    simpa [α, hm] using hre_eq
  -- b divides 1, so b = 1 or b = -1
  have hb_dvd : b ∣ 1 := by
    rw [him]
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    exact ⟨(-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m - 2 * k) *
      (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ), by ring⟩
  have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hb_dvd)
  have hb_pow : ∀ k : ℕ, b ^ (2 * k + 1) = b := by
    intro k
    rcases hb_cases with hb | hb <;> rw [hb]
    · simp
    · simp [pow_add, pow_mul]
  -- a ≠ 0 (otherwise x = 0)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hx0 : (x : ℤ) = 0 := by
      rw [hre]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpos : 2 * m + 1 - 2 * k ≠ 0 := by omega
      rw [ha0, zero_pow hpos]
      ring
    exact hx (Int.natCast_eq_zero.mp hx0)
  -- a is even (from norm(γ)^p = z^p odd and b^2 = 1)
  have ha_even : (2 : ℤ) ∣ a := by
    have hnorm_p : (a ^ 2 + b ^ 2) ^ p = (z : ℤ) ^ p := by
      have h1 := congr_arg Zsqrtd.norm hγp
      rw [gaussian_norm_pow, hγ_eq] at h1
      have hαn : α.norm = (x : ℤ) ^ 2 + 1 := by simp [α, Zsqrtd.norm, sq]
      rw [hαn] at h1
      have hzcast : ((x : ℤ) ^ 2 + 1) = (z : ℤ) ^ p := by exact_mod_cast heq
      rw [hzcast] at h1
      simpa [Zsqrtd.norm, sq] using h1
    have hb2 : b ^ 2 = 1 := by rcases hb_cases with hb | hb <;> rw [hb] <;> norm_num
    rw [hb2] at hnorm_p
    by_contra ha_odd
    have h2ab : (2 : ℤ) ∣ a ^ 2 + 1 := by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, a = 2 * c + 1 := ⟨a / 2, by omega⟩
      exact ⟨2 * c ^ 2 + 2 * c + 1, by rw [hc]; ring⟩
    have h2zp : (2 : ℤ) ∣ (z : ℤ) ^ p := by
      rw [← hnorm_p]
      exact dvd_pow h2ab (by omega)
    have h2z : (2 : ℤ) ∣ (z : ℤ) := Int.prime_two.dvd_of_dvd_pow h2zp
    exact hz_odd (Int.ofNat_dvd.mp h2z)
  -- Simplify him and split off the k = m term
  rw [Finset.sum_range_succ] at him
  have hlast : (-1 : ℤ) ^ m * b ^ (2 * m + 1) * a ^ (2 * m - 2 * m) *
      (((2 * m + 1).choose (2 * m + 1) : ℕ) : ℤ) = b * (-1 : ℤ) ^ m := by
    rw [hb_pow m, Nat.sub_self, pow_zero, Nat.choose_self]
    ring
  rw [hlast] at him
  have hsum4 : (4 : ℤ) ∣ ∑ k ∈ Finset.range m,
      (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have ha2 : (4 : ℤ) ∣ a ^ 2 := by
      obtain ⟨c, hc⟩ := ha_even
      exact ⟨c ^ 2, by rw [hc]; ring⟩
    have ha_pow : a ^ 2 ∣ a ^ (2 * m - 2 * k) := pow_dvd_pow a (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans ha2 ha_pow) _) _
  have hbm : b * (-1 : ℤ) ^ m = 1 := by
    have h4sub : (4 : ℤ) ∣ 1 - b * (-1 : ℤ) ^ m := by
      have : 1 - b * (-1 : ℤ) ^ m = ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by linarith
      rw [this]
      exact hsum4
    have hpow_cases : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
    rcases hb_cases with hb | hb <;> rcases hpow_cases with h | h <;> rw [hb, h] at h4sub ⊢ <;> omega
  -- Cancel b * (-1)^m = 1 and divide by b
  have hsum0 : ∑ k ∈ Finset.range m,
      (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) = 0 := by
    have h1 : b * ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) = 0 := by
      rw [Finset.mul_sum]
      have h2 : ∑ k ∈ Finset.range m,
          b * ((-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
              (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb_pow k]
        ring
      rw [h2]
      linarith
    have hb_ne : b ≠ 0 := by rcases hb_cases with hb | hb <;> rw [hb] <;> decide
    exact (mul_eq_zero.mp h1).resolve_left hb_ne
  -- Split off the k = m - 1 term and use 2-adic valuation
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs at hsum0 => arg 1; rw [hm_eq]
  rw [Finset.sum_range_succ] at hsum0
  set A : ℕ := a.natAbs
  have hA_pos : 0 < A := Int.natAbs_pos.mpr ha_ne
  have hA_even : 2 ∣ A := Int.ofNat_dvd_left.mp ha_even
  have hchoose2_pos : 0 < p.choose 2 := Nat.choose_pos (by omega)
  have hT2_ne : p.choose 2 * A ^ 2 ≠ 0 := by positivity
  set v : ℕ := padicValNat 2 (p.choose 2 * A ^ 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot_dvd : ¬ 2 ^ (v + 1) ∣ p.choose 2 * A ^ 2 :=
    pow_succ_padicValNat_not_dvd hT2_ne
  have hdvd_v : 2 ^ v ∣ p.choose 2 * A ^ 2 := pow_padicValNat_dvd
  -- Every earlier term k < m - 1 is divisible by 2 ^ (v + 1)
  have hterm_dvd : ∀ k ∈ Finset.range (m - 1),
      ((2 : ℤ) ^ (v + 1)) ∣
        (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    intro k hk
    have hkm1 : k < m - 1 := Finset.mem_range.mp hk
    set j : ℕ := 2 * m - 2 * k
    have hj4 : 4 ≤ j := by omega
    have hj_le_p : j ≤ p := by omega
    have hchoose_sym : (2 * m + 1).choose (2 * k + 1) = p.choose j := by
      rw [← hm, show 2 * k + 1 = p - j by omega]
      exact Nat.choose_symm hj_le_p
    rw [hchoose_sym]
    -- Show 2^(v+1) | p.choose j * A^j
    have hnat_dvd : 2 ^ (v + 1) ∣ p.choose j * A ^ j := by
      have hid := choose_mul_pair_eq p j (by omega) (by omega)
      have hprod_eq : j * (j - 1) * (p.choose j * A ^ j) =
          2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) * A ^ (j - 2) := by
        have hApow : A ^ j = A ^ 2 * A ^ (j - 2) := by
          rw [← pow_add, show 2 + (j - 2) = j by omega]
        rw [hApow]
        calc
          j * (j - 1) * (p.choose j * (A ^ 2 * A ^ (j - 2)))
              = (j * (j - 1) * p.choose j) * A ^ 2 * A ^ (j - 2) := by ring
          _ = (2 * p.choose 2 * (p - 2).choose (j - 2)) * A ^ 2 * A ^ (j - 2) := by rw [hid]
          _ = 2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) * A ^ (j - 2) := by ring
      have hAj : 2 ^ (j - 2) ∣ A ^ (j - 2) := pow_dvd_pow_of_dvd hA_even (j - 2)
      have hrhs_dvd : 2 ^ (1 + v + (j - 2)) ∣ j * (j - 1) * (p.choose j * A ^ j) := by
        rw [hprod_eq, pow_add, pow_add, pow_one]
        have h1 : 2 * 2 ^ v ∣ 2 * (p.choose 2 * A ^ 2) := mul_dvd_mul_left 2 hdvd_v
        have h2 : 2 * 2 ^ v ∣ 2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) :=
          dvd_mul_of_dvd_left h1 _
        exact mul_dvd_mul h2 hAj
      set r : ℕ := padicValNat 2 j
      have hr_dvd : 2 ^ r ∣ j := pow_padicValNat_dvd
      have hr_not : ¬ 2 ^ (r + 1) ∣ j := pow_succ_padicValNat_not_dvd (by omega)
      have hr_le : r ≤ j - 2 := by
        have h2r_le_j : 2 ^ r ≤ j := Nat.le_of_dvd (by omega) hr_dvd
        have hj_le_pow : j ≤ 2 ^ (j - 2) := le_two_pow_sub_two j hj4
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2r_le_j.trans hj_le_pow)
      have hdvd_r : 2 ^ (v + 1 + r) ∣ j * (j - 1) * (p.choose j * A ^ j) :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hrhs_dvd
      obtain ⟨q, hq⟩ := hr_dvd
      have hq_odd : ¬ 2 ∣ q := by
        intro h2q
        apply hr_not
        rw [hq, pow_succ]
        exact mul_dvd_mul_left (2 ^ r) h2q
      have hj1_odd : ¬ 2 ∣ (j - 1) := by omega
      have hcop : Nat.Coprime (2 ^ (v + 1)) (q * (j - 1)) := by
        have hnot2 : ¬ 2 ∣ q * (j - 1) := fun h =>
          (Nat.prime_two.dvd_mul.mp h).elim hq_odd hj1_odd
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left (v + 1)
      have hdvd_after : 2 ^ (v + 1) ∣ (q * (j - 1)) * (p.choose j * A ^ j) := by
        have hmul_eq : j * (j - 1) * (p.choose j * A ^ j) =
            2 ^ r * ((q * (j - 1)) * (p.choose j * A ^ j)) := by
          calc
            j * (j - 1) * (p.choose j * A ^ j)
                = (2 ^ r * q) * (j - 1) * (p.choose j * A ^ j) := by rw [hq]
            _ = 2 ^ r * ((q * (j - 1)) * (p.choose j * A ^ j)) := by ring
        rw [pow_add, hmul_eq, mul_comm (2 ^ (v + 1)) (2 ^ r)] at hdvd_r
        exact (mul_dvd_mul_iff_left (by positivity : 2 ^ r ≠ 0)).mp hdvd_r
      exact hcop.dvd_of_dvd_mul_left hdvd_after
    have ha_pow_eq : a ^ j = (A : ℤ) ^ j := by
      have hj_even : j = 2 * (m - k) := by omega
      rw [hj_even, pow_mul, pow_mul, Int.natAbs_sq]
    rw [ha_pow_eq]
    have hint_dvd : ((2 : ℤ) ^ (v + 1)) ∣ ((p.choose j * A ^ j : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hnat_dvd
    push_cast at hint_dvd
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ ((-1 : ℤ) ^ k)
    simpa only [mul_comm] using hint_dvd
  -- Therefore 2^(v+1) divides the last term (-1)^(m-1) * a^2 * p.choose 2
  have hsum_dvd : ((2 : ℤ) ^ (v + 1)) ∣ ∑ k ∈ Finset.range (m - 1),
      (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) :=
    Finset.dvd_sum hterm_dvd
  have hlast_dvd : ((2 : ℤ) ^ (v + 1)) ∣
      (-1 : ℤ) ^ (m - 1) * a ^ (2 * m - 2 * (m - 1)) *
        (((2 * m + 1).choose (2 * (m - 1) + 1) : ℕ) : ℤ) := by
    have hneg : (-1 : ℤ) ^ (m - 1) * a ^ (2 * m - 2 * (m - 1)) *
        (((2 * m + 1).choose (2 * (m - 1) + 1) : ℕ) : ℤ) =
        - ∑ k ∈ Finset.range (m - 1),
          (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
      linarith
    rw [hneg]
    exact dvd_neg.mpr hsum_dvd
  have hsub2 : 2 * m - 2 * (m - 1) = 2 := by omega
  have hch2 : (2 * m + 1).choose (2 * (m - 1) + 1) = p.choose 2 := by
    rw [← hm, show 2 * (m - 1) + 1 = p - 2 by omega]
    exact Nat.choose_symm (by omega)
  rw [hsub2, hch2, ← Int.natAbs_sq] at hlast_dvd
  have hfinal_nat : 2 ^ (v + 1) ∣ p.choose 2 * A ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hlast_dvd
    have h2 : (((-1 : ℤ) ^ (m - 1) * (A : ℤ) ^ 2 * (p.choose 2 : ℤ)).natAbs) = p.choose 2 * A ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm]
    rw [h2] at h1
    simpa [Int.natAbs_pow] using h1
  exact hnot_dvd hfinal_nat

theorem OMA.solution : OMA.R_oeis_a323748_R1.H1 := by
  intro x y m hm heq
  by_contra hx
  by_cases h2m : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2m
    have hsq : x ^ 2 + 1 = (y ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact heq
    set w := y ^ k
    rcases lt_or_ge w x with hlt | hge
    · nlinarith
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · omega
      · have hx1 : 1 ≤ x := by omega
        have : (x + 1) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hgt 2
        nlinarith
  · have hm3 : 3 ≤ m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp_odd : Odd p := hp.odd_of_ne_two (fun h => h2m (h ▸ hpm))
    obtain ⟨k, hk⟩ := hpm
    have hzp : x ^ 2 + 1 = (y ^ k) ^ p := by
      rw [← pow_mul, mul_comm, ← hk]
      exact heq
    exact odd_prime_no_solution hp hp_odd hx hzp
