import OMAReductions.R_oeis_a379724_R1_H2_R1

-- Reduction oeis-a379724.R1.H2.R1.H2.R1 of step oeis-a379724.R1.H2.R1.H2
-- Credit: @doncan-orozco
-- Split by the 2-adic class of k = sigma(u^2) (u odd, so u^2 ≡ 1 mod 8). A solution of
-- sigma k = k + u^2 needs sigma k ≡ 2 mod 4 when k ≡ 1 mod 4, which forces k = q^b m^2 with
-- q ≡ 1 mod 4 prime, b ≡ 1 mod 4 (H1); and sigma k ≡ 4 mod 8 when k ≡ 3 mod 8, which forces
-- k = q^b m^2 with q ≡ 3 mod 8 prime, b ≡ 1 mod 4 (H2). H3 is the class k ≡ 7 mod 8.

namespace OMA.R_oeis_a379724_R1_H2_R1_H2_R1

open OMA.S_oeis_a379724 (sigma)
lemma odd_sq_mod_eight (u : ℕ) (hu : Odd u) : u ^ 2 % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hu
  obtain ⟨s, hs⟩ := Nat.even_mul_succ_self t
  have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [h, hs]
  omega


lemma gsta_odd_sq (p : ℕ) (hp : Odd p) : p ^ 2 % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨k, hk⟩ := hp; omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h]

lemma gsta_G (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), p ^ (2 * j)) % 8 = (n + 1) % 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mul, Nat.pow_mod, gsta_odd_sq p hp]
    simp only [one_pow]
    omega

lemma gsta_split (p n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1 + 1), p ^ i = (1 + p) * ∑ j ∈ Finset.range (n + 1), p ^ (2 * j) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have : 2 * (n + 1) + 1 + 1 = (2 * n + 1 + 1) + 1 + 1 := by ring
    rw [this, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h2]
    ring

lemma gsta_par (p : ℕ) (hp : Odd p) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod]
    have : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp; omega
    rw [this]
    simp only [one_pow]
    omega


lemma geom_sum_two_adic (p e : ℕ) (hp : Odd p) : (Even e → (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = 1) ∧ (Odd e → ((∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = 2 ↔ p % 4 = 1 ∧ e % 4 = 1)) ∧ (Odd e → ((∑ i ∈ Finset.range (e + 1), p ^ i) % 8 = 4 ↔ (p % 8 = 3 ∧ e % 4 = 1) ∨ (p % 4 = 1 ∧ e % 8 = 3))) := by
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨k, hk⟩ := hp; omega
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have := gsta_par p hp e
    obtain ⟨k, hk⟩ := he
    omega
  all_goals
    intro ho
    obtain ⟨n, rfl⟩ := ho
    rw [gsta_split]
    have hG := gsta_G p hp n
    generalize (∑ j ∈ Finset.range (n + 1), p ^ (2 * j)) = G at hG ⊢
    have h8 : ((1 + p) * G) % 8 = ((1 + p % 8) % 8 * ((n % 8 + 1) % 8)) % 8 := by
      rw [Nat.mul_mod, hG]
      congr 2 <;> omega
    have hn : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h4 : ((1 + p) * G) % 4 = ((1 + p) * G % 8) % 4 := by omega
    obtain ⟨s, hs⟩ : ∃ s, s = n % 8 := ⟨_, rfl⟩
    rw [← hs] at h8 hn
    rcases hp8 with h | h | h | h <;> rw [h] at h8 <;> interval_cases s <;> omega

private lemma mod4_split_aux (a b : ℕ) (h : a * b % 4 = 2) :
    (a % 2 = 1 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 2 = 1) := by
  have h1 := Nat.mul_mod a b 4
  rw [h] at h1
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hxa : (a % 4) <;> interval_cases hxb : (b % 4) <;> omega

private lemma odd_geom_aux (p : ℕ) (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ Finset.range (a + 1), p ^ i) ↔ Even a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpow : Odd (p ^ (a + 1)) := hp.pow
    rw [Finset.sum_range_succ, Nat.odd_add, ih]
    simp [Nat.not_even_iff_odd.mpr hpow, Nat.even_add_one]

private lemma shape_aux (n : ℕ) : Odd n →
    (Odd (sigma n) → ∃ v : ℕ, n = v ^ 2) ∧
    (sigma n % 4 = 2 → ∃ q b m : ℕ, q.Prime ∧ q % 4 = 1 ∧ b % 4 = 1 ∧ Nat.Coprime q m ∧ n = q ^ b * m ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    intro _
    refine ⟨fun _ => ⟨1, by simp⟩, fun hs => ?_⟩
    simp [sigma] at hs
  | prime_pow p a hp ha =>
    intro hn
    have hpodd := (Nat.odd_pow_iff ha.ne').mp hn
    have hsig : sigma (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
      simp only [sigma, Nat.sum_divisors_prime_pow hp]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [hsig] at hs
      obtain ⟨b, hb⟩ := (odd_geom_aux p hpodd a).mp hs
      exact ⟨p ^ b, by simp only [hb, pow_add, pow_two]⟩
    · rw [hsig] at hs
      have hnodd : ¬ Odd (∑ i ∈ Finset.range (a + 1), p ^ i) := by
        rw [Nat.odd_iff]; omega
      have haodd : Odd a := by
        rw [odd_geom_aux p hpodd a] at hnodd
        exact Nat.not_even_iff_odd.mp hnodd
      have := ((geom_sum_two_adic p a hpodd).2.1 haodd).mp hs
      exact ⟨p, a, 1, hp, this.1, this.2, Nat.coprime_one_right _, by simp⟩
  | coprime x y hx1 hy1 hxy ihx ihy =>
    intro hn
    have hxo := (Nat.odd_mul.mp hn).1
    have hyo := (Nat.odd_mul.mp hn).2
    obtain ⟨hx1', hx2'⟩ := ihx hxo
    obtain ⟨hy1', hy2'⟩ := ihy hyo
    have hsm : sigma (x * y) = sigma x * sigma y := hxy.sum_divisors_mul
    constructor
    · intro hs
      rw [hsm] at hs
      obtain ⟨u, hu⟩ := hx1' (Nat.odd_mul.mp hs).1
      obtain ⟨v, hv⟩ := hy1' (Nat.odd_mul.mp hs).2
      exact ⟨u * v, by rw [hu, hv, mul_pow]⟩
    · intro hs
      rw [hsm] at hs
      rcases mod4_split_aux _ _ hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨v, hv⟩ := hx1' (Nat.odd_iff.mpr h1)
        obtain ⟨q, b, m, hq, hq4, hb4, hqm, hy⟩ := hy2' h2
        have hb0 : b ≠ 0 := by omega
        have hqy : q ∣ y := by
          rw [hy]; exact Dvd.dvd.mul_right (dvd_pow_self q hb0) _
        have hvx : v ∣ x := by
          rw [hv]; exact dvd_pow_self v two_ne_zero
        have hvq : Nat.Coprime v q := (hxy.coprime_dvd_left hvx).coprime_dvd_right hqy
        refine ⟨q, b, v * m, hq, hq4, hb4, Nat.Coprime.mul_right hvq.symm hqm, ?_⟩
        rw [hv, hy]; ring
      · obtain ⟨q, b, m, hq, hq4, hb4, hqm, hx⟩ := hx2' h1
        obtain ⟨v, hv⟩ := hy1' (Nat.odd_iff.mpr h2)
        have hb0 : b ≠ 0 := by omega
        have hqx : q ∣ x := by
          rw [hx]; exact Dvd.dvd.mul_right (dvd_pow_self q hb0) _
        have hvy : v ∣ y := by
          rw [hv]; exact dvd_pow_self v two_ne_zero
        have hqv : Nat.Coprime q v := (hxy.coprime_dvd_left hqx).coprime_dvd_right hvy
        refine ⟨q, b, m * v, hq, hq4, hb4, Nat.Coprime.mul_right hqm hqv, ?_⟩
        rw [hv, hx]; ring

lemma sigma_mod_four_two_shape (k : ℕ) (hk : Odd k) (hs : sigma k % 4 = 2) :
    ∃ q b m : ℕ, q.Prime ∧ q % 4 = 1 ∧ b % 4 = 1 ∧ Nat.Coprime q m ∧ k = q ^ b * m ^ 2 := by
  exact (shape_aux k hk).2 hs

lemma odd_sq_mod_four_aux (v : ℕ) (hv : Odd (v ^ 2)) : v ^ 2 % 4 = 1 := by
  have h2 : v % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_pow_iff two_ne_zero).mp hv)
  have : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]

lemma comb_shape_aux {n x y q b m v : ℕ} (hn : n = x * y) (hxy : Nat.Coprime x y)
    (hx : x = q ^ b * m ^ 2) (hb : b % 4 = 1) (hy : y = v ^ 2) (hqm : Nat.Coprime q m) :
    Nat.Coprime q (m * v) ∧ n = q ^ b * (m * v) ^ 2 := by
  have h1 : Nat.Coprime (q ^ b) y :=
    Nat.Coprime.coprime_dvd_left (by rw [hx]; exact dvd_mul_right _ _) hxy
  have h2 : Nat.Coprime q y := Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by omega)) h1
  have h3 : Nat.Coprime q v :=
    Nat.Coprime.coprime_dvd_right (by rw [hy]; exact dvd_pow_self v two_ne_zero) h2
  refine ⟨Nat.Coprime.mul_right hqm h3, ?_⟩
  rw [hn, hx, hy]; ring

theorem sigma_shape_ind (n : ℕ) : Odd n →
    (Odd (sigma n) → ∃ v : ℕ, n = v ^ 2) ∧ (sigma n % 4 = 2 → n % 4 = 1) ∧
    (sigma n % 8 = 4 → n % 4 = 1 ∨ ∃ q b m : ℕ, q.Prime ∧ q % 8 = 3 ∧ b % 4 = 1 ∧
      Nat.Coprime q m ∧ n = q ^ b * m ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _
    have h1 : sigma 1 = 1 := by simp [sigma]
    refine ⟨fun _ => ⟨1, by simp⟩, fun h => ?_, fun h => ?_⟩ <;> omega
  | prime_pow p a hp ha =>
    intro hn
    have hpo : Odd p := (Nat.odd_pow_iff ha.ne').mp hn
    have hs : sigma (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
      simp only [sigma, Nat.sum_divisors_prime_pow hp]
    obtain ⟨hG1, hG2, hG3⟩ := geom_sum_two_adic p a hpo
    have hp1 : p % 2 = 1 := Nat.odd_iff.mp hpo
    have hpar : (∑ i ∈ Finset.range (a + 1), p ^ i) % 2 = (a + 1) % 2 := by
      rw [Finset.sum_nat_mod]
      simp [Nat.pow_mod, hp1]
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · intro hodd
      have h0 : a % 2 = 0 := by have := Nat.odd_iff.mp hodd; omega
      exact ⟨p ^ (a / 2), by rw [← pow_mul]; congr 1; omega⟩
    · intro h2
      have hao : Odd a := by
        by_contra hne
        have := hG1 (Nat.not_odd_iff_even.mp hne)
        omega
      have := (hG2 hao).mp h2
      rw [Nat.pow_mod, this.1]; simp
    · intro h8
      have hao : Odd a := by
        by_contra hne
        have := hG1 (Nat.not_odd_iff_even.mp hne)
        omega
      rcases (hG3 hao).mp h8 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨p, a, 1, hp, h1, h2, Nat.coprime_one_right _, by simp⟩
      · left; rw [Nat.pow_mod, h1]; simp
  | coprime x y _ _ hxy ihx ihy =>
    intro hn
    have hxo : Odd x := (Nat.odd_mul.mp hn).1
    have hyo : Odd y := (Nat.odd_mul.mp hn).2
    obtain ⟨A1, B1, C1⟩ := ihx hxo
    obtain ⟨A2, B2, C2⟩ := ihy hyo
    have hsm : sigma (x * y) = sigma x * sigma y := hxy.sum_divisors_mul
    have hmx : Odd (sigma x) → x % 4 = 1 := fun h => by
      obtain ⟨u, hu⟩ := A1 h
      have : Odd (u ^ 2) := by rw [← hu]; exact hxo
      rw [hu]; exact odd_sq_mod_four_aux u this
    have hmy : Odd (sigma y) → y % 4 = 1 := fun h => by
      obtain ⟨u, hu⟩ := A2 h
      have : Odd (u ^ 2) := by rw [← hu]; exact hyo
      rw [hu]; exact odd_sq_mod_four_aux u this
    have hmul : x % 4 = 1 → y % 4 = 1 → (x * y) % 4 = 1 := fun h1 h2 => by
      rw [Nat.mul_mod, h1, h2]
    rw [hsm]
    refine ⟨?_, ?_, ?_⟩
    · intro hodd
      obtain ⟨hsx, hsy⟩ := Nat.odd_mul.mp hodd
      obtain ⟨u, hu⟩ := A1 hsx
      obtain ⟨v, hv⟩ := A2 hsy
      exact ⟨u * v, by rw [mul_pow, ← hu, ← hv]⟩
    · intro h2
      have key : (sigma x % 2 = 1 ∧ sigma y % 4 = 2) ∨ (sigma x % 4 = 2 ∧ sigma y % 2 = 1) := by
        obtain ⟨a, ha⟩ : ∃ a, a = sigma x % 4 := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, b = sigma y % 4 := ⟨_, rfl⟩
        have hal : a < 4 := by omega
        have hbl : b < 4 := by omega
        have h : (a * b) % 4 = 2 := by rw [ha, hb, ← Nat.mul_mod]; exact h2
        interval_cases a <;> interval_cases b <;> omega
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact hmul (hmx (Nat.odd_iff.mpr k1)) (B2 k2)
      · exact hmul (B1 k1) (hmy (Nat.odd_iff.mpr k2))
    · intro h8
      have key : (sigma x % 2 = 1 ∧ sigma y % 8 = 4) ∨ (sigma x % 8 = 4 ∧ sigma y % 2 = 1) ∨
          (sigma x % 4 = 2 ∧ sigma y % 4 = 2) := by
        obtain ⟨a, ha⟩ : ∃ a, a = sigma x % 8 := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, b = sigma y % 8 := ⟨_, rfl⟩
        have hal : a < 8 := by omega
        have hbl : b < 8 := by omega
        have h : (a * b) % 8 = 4 := by rw [ha, hb, ← Nat.mul_mod]; exact h8
        interval_cases a <;> interval_cases b <;> omega
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · obtain ⟨u, hu⟩ := A1 (Nat.odd_iff.mpr k1)
        rcases C2 k2 with hy4 | ⟨q, b, m, hq, hq8, hb, hqm, hy⟩
        · left; exact hmul (hmx (Nat.odd_iff.mpr k1)) hy4
        · right
          have hc := comb_shape_aux (n := x * y) (mul_comm x y) hxy.symm hy hb hu hqm
          exact ⟨q, b, m * u, hq, hq8, hb, hc.1, hc.2⟩
      · obtain ⟨u, hu⟩ := A2 (Nat.odd_iff.mpr k2)
        rcases C1 k1 with hx4 | ⟨q, b, m, hq, hq8, hb, hqm, hx⟩
        · left; exact hmul hx4 (hmy (Nat.odd_iff.mpr k2))
        · right
          have hc := comb_shape_aux (n := x * y) rfl hxy hx hb hu hqm
          exact ⟨q, b, m * u, hq, hq8, hb, hc.1, hc.2⟩
      · left; exact hmul (B1 k1) (B2 k2)

lemma sigma_mod_eight_four_shape (k : ℕ) (hk : Odd k) (h4 : k % 4 = 3) (hs : sigma k % 8 = 4) :
    ∃ q b m : ℕ, q.Prime ∧ q % 8 = 3 ∧ b % 4 = 1 ∧ Nat.Coprime q m ∧ k = q ^ b * m ^ 2 := by
  rcases (sigma_shape_ind k hk).2.2 hs with h | h
  · omega
  · exact h

def H1 : Prop := ∀ u q b m : ℕ, 1 < u → Odd u → sigma (u ^ 2) % 4 = 1 →
    q.Prime → q % 4 = 1 → b % 4 = 1 → Nat.Coprime q m → sigma (u ^ 2) = q ^ b * m ^ 2 →
    sigma (sigma (u ^ 2)) ≠ sigma (u ^ 2) + u ^ 2

def H2 : Prop := ∀ u q b m : ℕ, 1 < u → Odd u → sigma (u ^ 2) % 8 = 3 →
    q.Prime → q % 8 = 3 → b % 4 = 1 → Nat.Coprime q m → sigma (u ^ 2) = q ^ b * m ^ 2 →
    sigma (sigma (u ^ 2)) ≠ sigma (u ^ 2) + u ^ 2

def H3 : Prop := ∀ u : ℕ, 1 < u → Odd u → sigma (u ^ 2) % 8 = 7 →
    sigma (sigma (u ^ 2)) ≠ sigma (u ^ 2) + u ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379724_R1_H2_R1.H2 := by
  intro ha hb hc u hu huo hko heq
  have h8 := odd_sq_mod_eight u huo
  have hk2 : sigma (u ^ 2) % 2 = 1 := Nat.odd_iff.mp hko
  have hcase : sigma (u ^ 2) % 4 = 1 ∨ sigma (u ^ 2) % 8 = 3 ∨ sigma (u ^ 2) % 8 = 7 := by omega
  rcases hcase with h | h | h
  · have h2 : sigma (sigma (u ^ 2)) % 4 = 2 := by rw [heq]; omega
    obtain ⟨q, b, m, hq, hq4, hbb, hqm, hsh⟩ := sigma_mod_four_two_shape _ hko h2
    exact ha u q b m hu huo h hq hq4 hbb hqm hsh heq
  · have h4 : sigma (sigma (u ^ 2)) % 8 = 4 := by rw [heq]; omega
    obtain ⟨q, b, m, hq, hq8, hbb, hqm, hsh⟩ := sigma_mod_eight_four_shape _ hko (by omega) h4
    exact hb u q b m hu huo h hq hq8 hbb hqm hsh heq
  · exact hc u hu huo h heq

end OMA.R_oeis_a379724_R1_H2_R1_H2_R1
