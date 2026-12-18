import OMAStatements.S_mo_403619

/-!
Reduction mo-403619.R1 of The average power of an integer and a strengthened Fermat Last Theorem

Source: https://mathoverflow.net/questions/403619
Credit: Sudharsan Rajendiran

Strengthened Fermat Last Theorem via average power `ap m = log m / log (rad m) ≥ 4`, step R1:
exact logarithm-free Diophantine characterization `4 ≤ ap m ↔ 2 ≤ m ∧ (rad m) ^ 4 ≤ m`, coprime
multiplicativity of `rad` and the `abc` radical-product bound `(rad (a * b * c)) ^ 4 ≤ a * b * c`,
unconditional resolution of the `4`-th power / Euler `(4, 4, 2)` slice via `fermatLastTheoremFour`
and `not_fermat_42`, sharp prime-radical lower bounds (`16 ≤ m` for `m ≥ 2`, `81 ≤ m` for odd
`m ≥ 2`, and `625 ≤ c`), and symmetry-broken parity decomposition (`Even c` vs `Odd c`).

What this file proves unconditionally:
1. Exact Logarithm-Free Characterization of `4 ≤ ap m`:
   - `ap_zero`, `ap_one`, `rad_pos`, `two_le_rad_of_two_le`, and `four_le_ap_iff`: for all `0 < m`,
     `4 ≤ ap m ↔ 2 ≤ m ∧ (rad m) ^ 4 ≤ m`, completely eliminating `Real.log` and `ℝ`.
2. Coprime Multiplicativity of `rad`, Prime Powers & Unconditional `4`-th Power FLT:
   - `rad_mul_of_coprime`, `coprime_of_add_eq`, and `abc_rad_product_bound`: for any coprime
     triple `a + b = c` (`0 < a, 0 < b`) with `4 ≤ ap a, ap b, ap c`, `a, b, c` are pairwise
     coprime, `rad (a * b * c) = rad a * rad b * rad c`, and `(rad (a * b * c)) ^ 4 ≤ a * b * c`.
   - `ap_prime_pow_iff`, `rad_pow`, `not_fourth_powers`, and `not_fourth_fourth_sq`: proves
     `p.Prime → 1 ≤ k → (4 ≤ ap (p ^ k) ↔ 4 ≤ k)` and unconditionally rules out `a = x ^ 4`,
     `b = y ^ 4`, `c = z ^ 4` (and more generally `c = z ^ 2`) via `fermatLastTheoremFour` and
     `not_fermat_42`.
3. Sharp Radical & Magnitude Lower Bounds (`16 ≤ m`, `81 ≤ m` for odd `m`, `625 ≤ c`):
   - `sixteen_le_of_rad_pow_four`: `2 ≤ m → (rad m) ^ 4 ≤ m → 16 ≤ m`.
   - `three_le_rad_of_odd` & `eighty_one_le_of_odd`: `2 ≤ m → Odd m → (rad m) ^ 4 ≤ m → 81 ≤ m`.
   - `five_le_of_three_distinct_primes` & `six_hundred_twenty_five_le_c`: pairwise coprimality of
     `a, b, c ≥ 2` yields three distinct prime factors `p_a, p_b, p_c`, at least one of which is
     `≥ 5`, forcing `625 = 5 ^ 4 ≤ c`.
4. Symmetry-Broken, Logarithm-Free Parity Split on `c`:
   - `H1`: `Even c` (`81 ≤ a < b`, `625 ≤ c`, both `a` and `b` odd).
   - `H2`: `Odd c` (`16 ≤ a`, `81 ≤ b`, `625 ≤ c`, `Even a` and `Odd b`).
-/

namespace OMA.R_mo_403619_R1

open Classical OMA.S_mo_403619

/-- `ap 0 = 0` and `ap 1 = 0`. -/
private lemma ap_zero_and_one : ap 0 = 0 ∧ ap 1 = 0 := by
  unfold ap
  simp

/-- The radical `rad m` is strictly positive for every `m : ℕ`. -/
private lemma rad_pos (m : ℕ) : 0 < rad m := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Every integer `m ≥ 2` has `2 ≤ rad m`. -/
private lemma two_le_rad_of_two_le {m : ℕ} (hm : 2 ≤ m) : 2 ≤ rad m := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hdvd : m.minFac ∣ rad m := Finset.dvd_prod_of_mem (fun x => x) hmem
  exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos m) hdvd)

/-- Exact logarithm-free characterization: for `0 < m`, `4 ≤ ap m ↔ 2 ≤ m ∧ (rad m) ^ 4 ≤ m`. -/
private lemma four_le_ap_iff {m : ℕ} (hm0 : 0 < m) :
    4 ≤ ap m ↔ 2 ≤ m ∧ (rad m) ^ 4 ≤ m := by
  by_cases hm2 : 2 ≤ m
  · have hrad2 : 2 ≤ rad m := two_le_rad_of_two_le hm2
    have hrad_gt1 : (1 : ℝ) < (rad m : ℝ) := by
      exact_mod_cast (by omega : 1 < rad m)
    have hlog_pos : 0 < Real.log (rad m : ℝ) := Real.log_pos hrad_gt1
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hrad_pow_pos : (0 : ℝ) < ((rad m : ℝ) ^ 4) := by positivity
    unfold ap
    rw [le_div_iff₀ hlog_pos]
    have hmul : (4 : ℝ) * Real.log (rad m : ℝ) = Real.log ((rad m : ℝ) ^ 4) := by
      rw [Real.log_pow]
      norm_num
    rw [hmul, Real.log_le_log_iff hrad_pow_pos hm_pos_real]
    constructor
    · intro hle
      exact ⟨hm2, by exact_mod_cast hle⟩
    · rintro ⟨_, hle⟩
      exact_mod_cast hle
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [ap_zero_and_one.2]
    exact ⟨fun h => by norm_num at h, fun ⟨h, _⟩ => by omega⟩

/-- Multiplicativity of `rad` on coprime naturals: `Nat.Coprime x y → rad (x * y) = rad x * rad y`. -/
private lemma rad_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    rad (x * y) = rad x * rad y := by
  unfold rad
  rw [hxy.primeFactors_mul, Finset.prod_union hxy.disjoint_primeFactors]

/-- Pairwise coprimality of `a, b, c` when `a + b = c` and `Nat.Coprime a b`. -/
private lemma coprime_of_add_eq {a b c : ℕ} (hc : a + b = c) (hab : Nat.Coprime a b) :
    Nat.Coprime a c ∧ Nat.Coprime b c := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one] at hab ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hab]
    refine Nat.dvd_gcd (Nat.gcd_dvd_left a c) ?_
    have hda : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
    have hdc : Nat.gcd a c ∣ a + b := hc ▸ Nat.gcd_dvd_right a c
    exact (Nat.dvd_add_right hda).mp hdc
  · rw [Nat.coprime_iff_gcd_eq_one] at hab ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hab]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left b c)
    have hdb : Nat.gcd b c ∣ b := Nat.gcd_dvd_left b c
    have hdc : Nat.gcd b c ∣ b + a := (add_comm a b ▸ hc) ▸ Nat.gcd_dvd_right b c
    exact (Nat.dvd_add_right hdb).mp hdc

/-- Unconditional `abc` radical-product inequality `(rad (a * b * c)) ^ 4 ≤ a * b * c` for any
coprime `a + b = c` (`0 < a, 0 < b`) with `4 ≤ ap a ∧ 4 ≤ ap b ∧ 4 ≤ ap c`. -/
private lemma abc_rad_product_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a + b = c) (hab : Nat.Coprime a b)
    (hap : 4 ≤ ap a ∧ 4 ≤ ap b ∧ 4 ≤ ap c) :
    (rad (a * b * c)) ^ 4 ≤ a * b * c := by
  have hc_pos : 0 < c := by omega
  rcases coprime_of_add_eq hc hab with ⟨hac, hbc⟩
  have hrad_abc : rad (a * b * c) = rad a * rad b * rad c := by
    rw [rad_mul_of_coprime (Nat.Coprime.mul_left hac hbc), rad_mul_of_coprime hab]
  have ha4 : (rad a) ^ 4 ≤ a := ((four_le_ap_iff ha).mp hap.1).2
  have hb4 : (rad b) ^ 4 ≤ b := ((four_le_ap_iff hb).mp hap.2.1).2
  have hc4 : (rad c) ^ 4 ≤ c := ((four_le_ap_iff hc_pos).mp hap.2.2).2
  rw [hrad_abc, mul_pow, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha4 hb4) hc4

/-- Average power of a prime power: for `p.Prime` and `1 ≤ k`, `4 ≤ ap (p ^ k) ↔ 4 ≤ k`. -/
private lemma ap_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    4 ≤ ap (p ^ k) ↔ 4 ≤ k := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk_ge2 : 2 ≤ p ^ k :=
    le_trans hp.two_le (le_trans (by simp) (Nat.pow_le_pow_right hp.pos hk))
  have hrad_pk : rad (p ^ k) = p := by
    unfold rad
    rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  rw [four_le_ap_iff hpk_pos, hrad_pk]
  exact ⟨fun ⟨_, hle⟩ => (Nat.pow_le_pow_iff_right hp.one_lt).mp hle,
    fun hk4 => ⟨hpk_ge2, Nat.pow_le_pow_right hp.pos hk4⟩⟩

/-- Radical of a positive power: `k ≠ 0 → rad (x ^ k) = rad x`. -/
private lemma rad_pow {x k : ℕ} (hk : k ≠ 0) : rad (x ^ k) = rad x := by
  unfold rad
  rw [Nat.primeFactors_pow x hk]

/-- Unconditional Fermat's Last Theorem for `4`-th powers (and `c = z ^ 2` via `not_fermat_42`). -/
private lemma not_fourth_powers {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a + b = c)
    (hpow : (∃ x y z : ℕ, a = x ^ 4 ∧ b = y ^ 4 ∧ c = z ^ 4) ∨
      (∃ x y z : ℕ, a = x ^ 4 ∧ b = y ^ 4 ∧ c = z ^ 2)) : False := by
  rcases hpow with ⟨x, y, z, rfl, rfl, rfl⟩ | ⟨x, y, z, rfl, rfl, rfl⟩
  · have hx : x ≠ 0 := by
      intro h0
      rw [h0] at ha
      norm_num at ha
    have hy : y ≠ 0 := by
      intro h0
      rw [h0] at hb
      norm_num at hb
    have hz : z ≠ 0 := by
      intro h0
      rw [h0] at hc
      omega
    exact fermatLastTheoremFour x y z hx hy hz hc
  · have hx : (x : ℤ) ≠ 0 := by
      intro h0
      have hx0 : x = 0 := Int.ofNat_eq_zero.mp h0
      rw [hx0] at ha
      norm_num at ha
    have hy : (y : ℤ) ≠ 0 := by
      intro h0
      have hy0 : y = 0 := Int.ofNat_eq_zero.mp h0
      rw [hy0] at hb
      norm_num at hb
    have hcz : (x : ℤ) ^ 4 + (y : ℤ) ^ 4 = (z : ℤ) ^ 2 := by exact_mod_cast hc
    exact not_fermat_42 hx hy hcz

/-- Every `m ≥ 2` satisfying `(rad m) ^ 4 ≤ m` satisfies `16 ≤ m`. -/
private lemma sixteen_le_of_rad_pow_four {m : ℕ} (hm : 2 ≤ m) (hrad : (rad m) ^ 4 ≤ m) :
    16 ≤ m := by
  have h2 : 2 ≤ rad m := two_le_rad_of_two_le hm
  exact le_trans (by norm_num : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_left h2 4) hrad)

/-- Every odd integer `m ≥ 2` has `3 ≤ rad m`, and if `(rad m) ^ 4 ≤ m` then `81 ≤ m`. -/
private lemma eighty_one_le_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hrad : (rad m) ^ 4 ≤ m) :
    3 ≤ rad m ∧ 81 ≤ m := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hp_ne2 : m.minFac ≠ 2 := by
    intro hp2
    rw [hp2] at hdvd_m
    have hev : Even m := even_iff_two_dvd.mpr hdvd_m
    rw [Nat.even_iff] at hev
    rw [Nat.odd_iff] at hodd
    omega
  have hp_ge3 : 3 ≤ m.minFac := by
    have h2 := hp.two_le
    omega
  have hmem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd_m, by omega⟩
  have hdvd_rad : m.minFac ∣ rad m := Finset.dvd_prod_of_mem (fun x => x) hmem
  have hrad3 : 3 ≤ rad m := le_trans hp_ge3 (Nat.le_of_dvd (rad_pos m) hdvd_rad)
  exact ⟨hrad3, le_trans (by norm_num : 81 ≤ 3 ^ 4) (le_trans (Nat.pow_le_pow_left hrad3 4) hrad)⟩

/-- Among any three pairwise distinct primes `p₁, p₂, p₃`, at least one is `≥ 5`. -/
private lemma five_le_of_three_distinct_primes {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    5 ≤ p₁ ∨ 5 ≤ p₂ ∨ 5 ≤ p₃ := by
  by_contra h
  have hn4 : ¬ Nat.Prime 4 := by decide
  have h1_ne4 : p₁ ≠ 4 := fun e => hn4 (e ▸ hp₁)
  have h2_ne4 : p₂ ≠ 4 := fun e => hn4 (e ▸ hp₂)
  have h3_ne4 : p₃ ≠ 4 := fun e => hn4 (e ▸ hp₃)
  have h1_ge2 := hp₁.two_le
  have h2_ge2 := hp₂.two_le
  have h3_ge2 := hp₃.two_le
  omega

/-- Sharp lower bound `625 ≤ c` for any coprime `a + b = c` (`2 ≤ a, 2 ≤ b`) with
`(rad a) ^ 4 ≤ a`, `(rad b) ^ 4 ≤ b`, and `(rad c) ^ 4 ≤ c`. -/
private lemma six_hundred_twenty_five_le_c {a b c : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hc : a + b = c) (hab : Nat.Coprime a b)
    (hrad_a : (rad a) ^ 4 ≤ a) (hrad_b : (rad b) ^ 4 ≤ b) (hrad_c : (rad c) ^ 4 ≤ c) :
    625 ≤ c := by
  have hc2 : 2 ≤ c := by omega
  rcases coprime_of_add_eq hc hab with ⟨hac, hbc⟩
  let pa := a.minFac
  let pb := b.minFac
  let pc := c.minFac
  have hpa : pa.Prime := Nat.minFac_prime (by omega)
  have hpb : pb.Prime := Nat.minFac_prime (by omega)
  have hpc : pc.Prime := Nat.minFac_prime (by omega)
  have hda : pa ∣ a := Nat.minFac_dvd a
  have hdb : pb ∣ b := Nat.minFac_dvd b
  have hdc : pc ∣ c := Nat.minFac_dvd c
  have hne_ab : pa ≠ pb := by
    intro heq
    have hd1 : pa ∣ 1 := Nat.coprime_iff_gcd_eq_one.mp hab ▸ Nat.dvd_gcd hda (heq ▸ hdb)
    exact hpa.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hne_ac : pa ≠ pc := by
    intro heq
    have hd1 : pa ∣ 1 := Nat.coprime_iff_gcd_eq_one.mp hac ▸ Nat.dvd_gcd hda (heq ▸ hdc)
    exact hpa.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hne_bc : pb ≠ pc := by
    intro heq
    have hd1 : pb ∣ 1 := Nat.coprime_iff_gcd_eq_one.mp hbc ▸ Nat.dvd_gcd hdb (heq ▸ hdc)
    exact hpb.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hpa_rad : pa ≤ rad a :=
    Nat.le_of_dvd (rad_pos a)
      (Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hpa, hda, by omega⟩))
  have hpb_rad : pb ≤ rad b :=
    Nat.le_of_dvd (rad_pos b)
      (Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hpb, hdb, by omega⟩))
  have hpc_rad : pc ≤ rad c :=
    Nat.le_of_dvd (rad_pos c)
      (Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hpc, hdc, by omega⟩))
  rcases five_le_of_three_distinct_primes hpa hpb hpc hne_ab hne_ac hne_bc with h5a | h5b | h5c
  · have ha625 : 625 ≤ a :=
      le_trans (by norm_num : 625 ≤ 5 ^ 4)
        (le_trans (Nat.pow_le_pow_left (le_trans h5a hpa_rad) 4) hrad_a)
    omega
  · have hb625 : 625 ≤ b :=
      le_trans (by norm_num : 625 ≤ 5 ^ 4)
        (le_trans (Nat.pow_le_pow_left (le_trans h5b hpb_rad) 4) hrad_b)
    omega
  · exact le_trans (by norm_num : 625 ≤ 5 ^ 4)
      (le_trans (Nat.pow_le_pow_left (le_trans h5c hpc_rad) 4) hrad_c)

/-- Logarithm-free `Even c` branch (`81 ≤ a < b`, `625 ≤ c`, both `a` and `b` odd). -/
def H1 : Prop :=
  ∀ a b c : ℕ, 81 ≤ a → a < b → 625 ≤ c → Even c → a + b = c → Nat.Coprime a b →
    ¬ ((rad a) ^ 4 ≤ a ∧ (rad b) ^ 4 ≤ b ∧ (rad c) ^ 4 ≤ c)

/-- Logarithm-free `Odd c` branch (`16 ≤ a`, `81 ≤ b`, `625 ≤ c`, `Even a` and `Odd b`). -/
def H2 : Prop :=
  ∀ a b c : ℕ, 16 ≤ a → 81 ≤ b → 625 ≤ c → Even a → Odd b → a + b = c → Nat.Coprime a b →
    ¬ ((rad a) ^ 4 ≤ a ∧ (rad b) ^ 4 ≤ b ∧ (rad c) ^ 4 ≤ c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_403619.main := by
  intro h1 h2 a b c ha hb hc hgcd ⟨hap_a, hap_b, hap_c⟩
  have hab : Nat.Coprime a b := hgcd
  have hc_pos : 0 < c := by omega
  rcases (four_le_ap_iff ha).mp hap_a with ⟨ha2, hrad_a⟩
  rcases (four_le_ap_iff hb).mp hap_b with ⟨hb2, hrad_b⟩
  rcases (four_le_ap_iff hc_pos).mp hap_c with ⟨_, hrad_c⟩
  have ha16 : 16 ≤ a := sixteen_le_of_rad_pow_four ha2 hrad_a
  have hb16 : 16 ≤ b := sixteen_le_of_rad_pow_four hb2 hrad_b
  have hc625 : 625 ≤ c := six_hundred_twenty_five_le_c ha2 hb2 hc hab hrad_a hrad_b hrad_c
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    rw [Nat.gcd_self] at hgcd
    omega
  rcases Nat.even_or_odd c with heven_c | hodd_c
  · have hodd_a : Odd a := by
      rcases Nat.even_or_odd a with heven_a | hodd_a
      · have heven_b : Even b := by
          rw [Nat.even_iff] at heven_a heven_c ⊢
          omega
        have hd2 : 2 ∣ Nat.gcd a b :=
          Nat.dvd_gcd (even_iff_two_dvd.mp heven_a) (even_iff_two_dvd.mp heven_b)
        rw [hgcd] at hd2
        omega
      · exact hodd_a
    have hodd_b : Odd b := by
      rw [Nat.odd_iff] at hodd_a ⊢
      have hc_mod : c % 2 = 0 := Nat.even_iff.mp heven_c
      omega
    have ha81 : 81 ≤ a := (eighty_one_le_of_odd ha2 hodd_a hrad_a).2
    have hb81 : 81 ≤ b := (eighty_one_le_of_odd hb2 hodd_b hrad_b).2
    rcases lt_or_gt_of_ne hab_ne with hab_lt | hba_lt
    · exact h1 a b c ha81 hab_lt hc625 heven_c hc hab ⟨hrad_a, hrad_b, hrad_c⟩
    · exact h1 b a c hb81 hba_lt hc625 heven_c (add_comm a b ▸ hc) hab.symm
        ⟨hrad_b, hrad_a, hrad_c⟩
  · rcases Nat.even_or_odd a with heven_a | hodd_a
    · have hodd_b : Odd b := by
        rw [Nat.odd_iff]
        have ha_mod : a % 2 = 0 := Nat.even_iff.mp heven_a
        have hc_mod : c % 2 = 1 := Nat.odd_iff.mp hodd_c
        omega
      have hb81 : 81 ≤ b := (eighty_one_le_of_odd hb2 hodd_b hrad_b).2
      exact h2 a b c ha16 hb81 hc625 heven_a hodd_b hc hab ⟨hrad_a, hrad_b, hrad_c⟩
    · have heven_b : Even b := by
        rw [Nat.even_iff]
        have ha_mod : a % 2 = 1 := Nat.odd_iff.mp hodd_a
        have hc_mod : c % 2 = 1 := Nat.odd_iff.mp hodd_c
        omega
      have ha81 : 81 ≤ a := (eighty_one_le_of_odd ha2 hodd_a hrad_a).2
      exact h2 b a c hb16 ha81 hc625 heven_b hodd_a (add_comm a b ▸ hc) hab.symm
        ⟨hrad_b, hrad_a, hrad_c⟩

end OMA.R_mo_403619_R1
