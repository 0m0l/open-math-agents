import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1_H2_R1

namespace Erdos699ThreePrimeRow

private theorem coprime_of_not_dvd {C p q x : ℕ} (hF : C.primeFactors = {p,q})
    (hc0 : C ≠ 0) (hpne : ¬ p ∣ x) (hqne : ¬ q ∣ x) : Nat.Coprime C x := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hg
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg
  have hrC : r ∣ C := hrg.trans (Nat.gcd_dvd_left C x)
  have hrx : r ∣ x := hrg.trans (Nat.gcd_dvd_right C x)
  have hr' : r.Prime := hr
  have hrF : r ∈ C.primeFactors := hr'.mem_primeFactors hrC hc0
  have hrF' : r ∈ ({p,q} : Finset ℕ) := hF.symm ▸ hrF
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrF'
  rcases hrF' with rfl | rfl
  · exact hpne hrx
  · exact hqne hrx


private theorem pair_dvd {C j : ℕ} (hj : 2 ≤ j) (hodd : ¬ 2 ∣ C)
    (hc : C.primeFactors.card = 2) (hd : C ∣ j * (j - 1) * (j - 2)) :
    C ∣ j * (j - 1) ∨ C ∣ j * (j - 2) ∨ C ∣ (j - 1) * (j - 2) := by
  classical
  by_cases h01 : C ∣ j * (j - 1)
  · exact Or.inl h01
  by_cases h02 : C ∣ j * (j - 2)
  · exact Or.inr (Or.inl h02)
  right
  right
  by_contra h12
  have hc0 : C ≠ 0 := by rintro rfl; exact hodd (dvd_zero _)
  have hc1 : C ≠ 1 := by intro h; rw [h] at hc; simp at hc
  obtain ⟨p, hp, hpC⟩ := Nat.exists_prime_and_dvd hc1
  have hp' : p.Prime := hp
  have hpF : p ∈ C.primeFactors := hp'.mem_primeFactors hpC hc0
  obtain ⟨q, hqF, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < C.primeFactors.card) p
  have hq : Nat.Prime q := (Nat.mem_primeFactors.mp hqF).1
  have hqC : q ∣ C := Nat.dvd_of_mem_primeFactors hqF
  have hsub : ({p, q} : Finset ℕ) ⊆ C.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpF
    · exact hqF
  have hcard2 : ({p, q} : Finset ℕ).card = 2 := by simp [hqp.symm]
  have hF : C.primeFactors = {p, q} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hc])).symm
  have hj_div : p ∣ j ∨ q ∣ j := by
    by_contra! h
    exact h12 ((coprime_of_not_dvd hF hc0 h.1 h.2).dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hd))
  have hj1_div : p ∣ j - 1 ∨ q ∣ j - 1 := by
    by_contra! h
    have hd₁ : C ∣ (j - 1) * (j * (j - 2)) := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      calc
        (j - 1) * (j * (j - 2)) = j * (j - 1) * (j - 2) := by ac_rfl
        _ = C * c := hc
    exact h02 ((coprime_of_not_dvd hF hc0 h.1 h.2).dvd_of_dvd_mul_left hd₁)
  have hj2_div : p ∣ j - 2 ∨ q ∣ j - 2 := by
    by_contra! h
    have hd₂ : C ∣ (j - 2) * (j * (j - 1)) := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      calc
        (j - 2) * (j * (j - 1)) = j * (j - 1) * (j - 2) := by ac_rfl
        _ = C * c := hc
    exact h01 ((coprime_of_not_dvd hF hc0 h.1 h.2).dvd_of_dvd_mul_left hd₂)
  have no01 {r : ℕ} (hr : Nat.Prime r) (hrj : r ∣ j) (hrj1 : r ∣ j - 1) : False := by
    have hh := Nat.dvd_sub hrj hrj1
    rw [Nat.sub_sub_self (by omega : 1 ≤ j)] at hh
    exact hr.not_dvd_one hh
  have no02 {r : ℕ} (hr : Nat.Prime r) (hrC : r ∣ C) (hrj : r ∣ j) (hrj2 : r ∣ j - 2) : False := by
    have hh := Nat.dvd_sub hrj hrj2
    rw [Nat.sub_sub_self hj] at hh
    have he := (Nat.dvd_prime Nat.prime_two).mp hh
    rcases he with h | h
    · have := hr.one_lt; omega
    · exact hodd (h ▸ hrC)
  have no12 {r : ℕ} (hr : Nat.Prime r) (hrj1 : r ∣ j - 1) (hrj2 : r ∣ j - 2) : False := by
    have hh := Nat.dvd_sub hrj1 hrj2
    rw [show j - 1 - (j - 2) = 1 by omega] at hh
    exact hr.not_dvd_one hh
  rcases hj_div with hpj | hqj <;> rcases hj1_div with hpj1 | hqj1 <;>
    rcases hj2_div with hpj2 | hqj2
  · exact no01 hp hpj hpj1
  · exact no01 hp hpj hpj1
  · exact no02 hp hpC hpj hpj2
  · exact no12 hq hqj1 hqj2
  · exact no12 hp hpj1 hpj2
  · exact no02 hq hqC hqj hqj2
  · exact no01 hq hqj hqj1
  · exact no12 hq hqj1 hqj2



private theorem common_product {C K T : ℤ} (hK : K = 2 * C + 1)
    (hc : C ∣ T) (hk : K ∣ T) : C * K ∣ T := by
  have co : IsCoprime C K := ⟨-2, 1, by rw [hK]; ring⟩
  exact co.mul_dvd hc hk

private theorem unique_multiple {b z : ℤ} (hb : 0 < b) (hz : 0 < z)
    (hlt : z < 2 * b) (h : b ∣ z) : z = b := by
  obtain ⟨q, he⟩ := h
  have hq : 0 < q := pos_of_mul_pos_right (he ▸ hz) hb.le
  rw [he, mul_comm 2] at hlt
  have := lt_of_mul_lt_mul_left hlt hb.le
  rw [he, show q = 1 by omega, mul_one]

private theorem remaining_pair {j y C : ℕ} (hj : 4 ≤ j) (hm : j < C)
    (hs : j + y = 2 * C + 2) (h8 : C % 8 = 7)
    (hc : C.primeFactors.card = 2) (hk : 2 * C + 1 ∣ j * y)
    (hd : C ∣ j * (j - 1) * (j - 2)) : C ∣ (j - 1) * (j - 2) := by
  have hj₁ : 1 ≤ j := by omega
  have hj₂ : 2 ≤ j := by omega
  have H : (j : ℤ) + y = 2 * (C : ℤ) + 2 := by exact_mod_cast hs
  have Hk : (2 * (C : ℤ) + 1) ∣ (j : ℤ) * y := by exact_mod_cast hk
  have hcp : (0 : ℤ) < C := by omega
  let K : ℤ := 2 * C + 1
  have hK : K = 2 * (C : ℤ) + 1 := rfl
  have hp : 0 < (C : ℤ) * K := by dsimp [K]; positivity
  have hC : (C : ZMod 8) = -1 := by
    apply (ZMod.natCast_eq_natCast_iff C 7 8).mpr at h8
    exact h8
  have hj8 := congrArg (fun x : ℤ => (x : ZMod 8)) H
  push_cast at hj8
  rcases pair_dvd hj₂ (by omega) hc hd with hh | hh | hh
  · exfalso
    have hZ : (C : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hj₁, Nat.cast_one] using
        Int.natCast_dvd_natCast.mpr hh
    have h₁ : K ∣ (j : ℤ) * ((j : ℤ) - 1) := by
      have hy : (y : ℤ) = K + 1 - j := by dsimp [K]; linarith [H]
      have hkZ : K ∣ (j : ℤ) * y := by simpa only [hK] using Hk
      have heq : (j : ℤ) * K - (j : ℤ) * y = (j : ℤ) * ((j : ℤ) - 1) := by
        rw [hy]; ring
      rw [← heq]
      exact dvd_sub ⟨j, by ring⟩ hkZ
    have hL := common_product hK hZ h₁
    have hz : 0 < (j : ℤ) * ((j : ℤ) - 1) := mul_pos (by omega) (by omega)
    have hlt : (j : ℤ) * ((j : ℤ) - 1) < (C : ℤ) * K := by
      have hjc : (j : ℤ) < C := by exact_mod_cast hm
      have hj1 : (j : ℤ) - 1 < C := by linarith
      have hcc : (j : ℤ) * ((j : ℤ) - 1) < (C : ℤ) * C :=
        mul_lt_mul_of_pos hjc hj1 (by omega) (by omega)
      dsimp [K]
      nlinarith
    have e := unique_multiple hp hz (by omega) hL
    omega
  · exfalso
    have hZ : (C : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 2) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hj₂, Nat.cast_ofNat] using
        Int.natCast_dvd_natCast.mpr hh
    have hcy : (C : ℤ) ∣ (j : ℤ) * y := by
      have hy : (y : ℤ) = 2 * (C : ℤ) + 2 - j := by linarith [H]
      rw [hy, show (j : ℤ) * (2 * (C : ℤ) + 2 - j) =
        2 * (C : ℤ) * j - (j : ℤ) * ((j : ℤ) - 2) by ring]
      exact dvd_sub ⟨2 * j, by ring⟩ hZ
    have hL := common_product hK hcy (by simpa only [hK] using Hk)
    have hy : (0 : ℤ) < y := by omega
    have hC₇ : (7 : ℤ) ≤ C := by omega
    have hsmall : (j : ℤ) * y < 2 * ((C : ℤ) * K) := by
      have hyl : (y : ℤ) < 2 * (C : ℤ) + 2 := by linarith [H]
      have hjl : (j : ℤ) * y < (C : ℤ) * (2 * (C : ℤ) + 2) :=
        mul_lt_mul_of_pos (by exact_mod_cast hm) hyl (by omega) (by omega)
      dsimp [K]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ C - 7 by omega) (show (0 : ℤ) ≤ C by omega)]
    have e := unique_multiple hp (mul_pos (by omega) hy) hsmall hL
    have h := congrArg (fun z : ℤ => (z : ZMod 8)) e
    push_cast at h
    rw [hC] at hj8 h
    have hK8 : (K : ZMod 8) = -1 := by
      dsimp [K]
      push_cast
      rw [hC]
      decide
    rw [hK8] at h
    have hyneg : (y : ZMod 8) = -(j : ZMod 8) := by
      linear_combination hj8
    have hprod : (j : ZMod 8) * (y : ZMod 8) = 1 := by
      simpa only [hC, hK8, neg_mul, mul_neg, neg_neg, one_mul] using h
    rw [hyneg] at hprod
    exact (by decide : ∀ x : ZMod 8, x * (-x) ≠ 1) j hprod
  · exact hh

private theorem residue_cases : ∀ f g l r : ZMod 3,
    f * g = -1 → f = 2 * l - r → f * r = g ^ 2 + 1 →
    2 * g * r - l * (2 * g - l) = 1 → False := by
  decide

private theorem group_identity {f g l j : ℤ} (hf : 0 < f) (hg : 0 < g)
    (hl : 0 < l) (hfl : 1 < f * l) (hj : 4 ≤ j)
    (hn : j + f * l = 2 * f * g + 2)
    (hfx : 2 * f * g + 1 ∣ (f * l) * j)
    (hgx : g ∣ j - 1) (hgy : g ∣ f * l - 1) :
    ∃ r : ℤ, f = 2 * l - r ∧ f * r = g ^ 2 + 1 ∧
      2 * g * r - l * (2 * g - l) = 1 := by
  let K := 2 * f * g + 1
  have hK : K = 2 * f * g + 1 := rfl
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hfg : IsCoprime f K := ⟨-(2 * g), 1, by dsimp [K]; ring⟩
  have hgg : IsCoprime g K := ⟨-(2 * f), 1, by dsimp [K]; ring⟩
  have hr : K ∣ l * j := hfg.symm.dvd_of_dvd_mul_left (by
    change K ∣ f * (l * j)
    convert hfx using 1; ring)
  obtain ⟨r, hr⟩ := hr
  have hg2 : g ^ 2 ∣ (f * l - 1) * (j - 1) := by
    simpa only [pow_two] using mul_dvd_mul hgy hgx
  have hs0 : g ^ 2 ∣ K * (f * r - 1) := by
    rw [show K * (f * r - 1) = (f * l - 1) * (j - 1) by
      linear_combination -f * hr + hn - hK]
    exact hg2
  obtain ⟨s, hs⟩ := (IsCoprime.pow_left hgg).dvd_of_dvd_mul_left hs0
  have hpos : 0 < K * (f * r - 1) := by
    rw [show K * (f * r - 1) = (f * l - 1) * (j - 1) by
      linear_combination -f * hr + hn - hK]
    exact mul_pos (by omega) (by omega)
  have hspos : 0 < s := by
    rw [hs] at hpos
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos hKpos.le) (sq_nonneg g)
  let D := 2 * g * r - l * (2 * g - l)
  have hD : f * D = 2 * l - r := by
    have hfl2 : f * l ^ 2 = (K + 1) * l - K * r := by
      calc
        f * l ^ 2 = l * (f * l) := by ring
        _ = l * (K + 1 - j) := by congr 1; linarith [hn]
        _ = (K + 1) * l - l * j := by ring
        _ = (K + 1) * l - K * r := by rw [hr]
    dsimp [D]
    calc
      f * (2 * g * r - l * (2 * g - l)) =
          2 * f * g * r - 2 * f * g * l + f * l ^ 2 := by ring
      _ = 2 * f * g * r - 2 * f * g * l + ((K + 1) * l - K * r) := by rw [hfl2]
      _ = 2 * l - r := by dsimp [K]; ring
  have hlr : r < l := by
    have heq : K * (l - r) = l * (f * l - 1) := by
      calc
        K * (l - r) = K * l - K * r := by ring
        _ = K * l - l * j := by rw [hr]
        _ = l * (K - j) := by ring
        _ = l * (f * l - 1) := by congr 1; linarith [hn]
    have hrhs : 0 < l * (f * l - 1) := mul_pos hl (by omega)
    have : 0 < K * (l - r) := by rwa [heq]
    have hlrpos : 0 < l - r := pos_of_mul_pos_right this hKpos.le
    linarith
  have hDpos : 0 < D := by
    have hfD : 0 < f * D := by rw [hD]; linarith
    exact pos_of_mul_pos_right hfD hf.le
  have hsq : (r - (l - g)) ^ 2 = (1 - D * s) * g ^ 2 := by
    calc
      _ = (1 - D * s) * g ^ 2 + (r * (r - 2 * l) + D * (g ^ 2 * s + 1)) := by
        dsimp [D]; ring
      _ = _ := by rw [← hs]; linear_combination r * hD
  have hDs : D * s ≤ 1 := by
    by_contra! h
    have hn' := mul_neg_of_neg_of_pos (by omega : 1 - D * s < 0) (sq_pos_of_pos hg)
    rw [← hsq] at hn'
    exact hn'.not_ge (sq_nonneg _)
  have D1 : D = 1 := by
    have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ s) hDpos.le
    omega
  have s1 : s = 1 := by rw [D1] at hDs; omega
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [D1] at hD; linarith
  · rw [s1] at hs; linarith
  · simpa only [D] using D1

private theorem cofactor_one {A : ℕ} {f g l r : ℤ}
    (ha : ¬ 2 ∣ A) (hb : ¬ 3 ∣ A)
    (hn : (A : ℤ) ∣ 2 * f * g + 2) (hx : (A : ℤ) ∣ f * l)
    (hlin : f = 2 * l - r) (hfr : f * r = g ^ 2 + 1)
    (hD : 2 * g * r - l * (2 * g - l) = 1) : A = 1 := by
  have h2 : (A : ℤ) ∣ 2 * l := by
    rw [show 2 * l = l * (2 * f * g + 2) - (2 * g) * (f * l) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hx _)
  have hodd : Odd A := Nat.not_even_iff_odd.mp (by
    simpa only [even_iff_two_dvd] using ha)
  obtain ⟨k, hk⟩ := hodd
  have hcop : IsCoprime (A : ℤ) 2 := by
    refine ⟨1, -(k : ℤ), ?_⟩
    have hk' : (A : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    rw [hk']
    ring
  have hAl : (A : ℤ) ∣ l := hcop.dvd_of_dvd_mul_left h2
  have hAr : (A : ℤ) ∣ r + f := by
    rw [show r + f = 2 * l by linarith [hlin]]
    exact dvd_mul_of_dvd_right hAl 2
  have hterm1 : (A : ℤ) ∣ (2 : ℤ) * g * (r + f) := by
    simpa only [mul_comm] using dvd_mul_of_dvd_left hAr (2 * g)
  have hterm2 : (A : ℤ) ∣ l * (2 * g - l) := dvd_mul_of_dvd_left hAl _
  have hterm3 : (A : ℤ) ∣ (2 : ℤ) * g * (r + f) - l * (2 * g - l) - (2 * f * g + 2) :=
    dvd_sub (dvd_sub hterm1 hterm2) hn
  have heq : (2 : ℤ) * g * (r + f) - l * (2 * g - l) - (2 * f * g + 2) =
      (2 * g * r - l * (2 * g - l)) - 2 := by ring
  rw [heq, hD] at hterm3
  have hAone : (A : ℤ) ∣ (1 : ℤ) := by simpa using hterm3
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hAone)

private theorem large_exponent {a A C : ℕ} (ha : 2 ≤ a) (hA₂ : ¬ 2 ∣ A)
    (hA₃ : ¬ 3 ∣ A) (hn : 3 * 2 ^ a * A = 2 * C + 2)
    (hsize : 4 * (3 * 2 ^ a * A - 1) < (3 * 2 ^ a) * (3 * 2 ^ a))
    (hc : C.primeFactors.card = 2) : 4 ≤ a := by
  by_contra h
  have ha' : a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl
  · norm_num at hn hsize
    have hApos : 0 < A := by omega
    have hAle : A ≤ 3 := by omega
    interval_cases A
    · have hC : C = 5 := by omega
      subst C
      exact (by decide +kernel : (5 : ℕ).primeFactors.card ≠ 2) hc
    · exact hA₂ (by decide)
    · exact hA₃ (by decide)
  · norm_num at hn hsize
    have hApos : 0 < A := by omega
    have hAle : A ≤ 6 := by omega
    interval_cases A
    · have hC : C = 11 := by omega
      subst C
      exact (by decide +kernel : (11 : ℕ).primeFactors.card ≠ 2) hc
    · exact hA₂ (by decide)
    · exact hA₃ (by decide)
    · exact hA₂ (by decide)
    · have hC : C = 59 := by omega
      subst C
      exact (by decide +kernel : (59 : ℕ).primeFactors.card ≠ 2) hc
    · exact hA₂ (by decide)

private theorem mod_eight {C : ℕ} (h : 16 ∣ 2 * C + 2) : C % 8 = 7 := by omega

private theorem twoC_add_one {a A C : ℕ} (hn : 3 * 2 ^ a * A = 2 * C + 2) :
    2 * C + 1 = 3 * 2 ^ a * A - 1 := by omega

private theorem close_row {a A C t : ℕ} (ha : 2 ≤ a) (hA₂ : ¬ 2 ∣ A)
    (hA₃ : ¬ 3 ∣ A) (hc : C.primeFactors.card = 2)
    (hn : 3 * 2 ^ a * A = 2 * C + 2) (hj : 4 ≤ A * t) (hm : A * t < C)
    (ht2 : 2 ≤ t) (ht : 2 * t < 3 * 2 ^ a)
    (hsize : 4 * (3 * 2 ^ a * A - 1) < (3 * 2 ^ a) * (3 * 2 ^ a))
    (hb : 3 * 2 ^ a * A - 1 ∣ t * (3 * 2 ^ a - t))
    (hd : C ∣ A * t * (A * t - 1) * (A * t - 2))
    (hno : ¬ (C ∣ A * t ∨ C ∣ A * t - 1 ∨ C ∣ A * t - 2)) : False := by
  let j := A * t
  let y := A * (3 * 2 ^ a - t)
  change 4 ≤ j at hj
  change j < C at hm
  have hadd : t + (3 * 2 ^ a - t) = 3 * 2 ^ a := by omega
  have hs : j + y = 2 * C + 2 := by
    dsimp [j, y]
    rw [← Nat.mul_add, hadd, Nat.mul_comm, hn]
  have ha4 := large_exponent ha hA₂ hA₃ hn hsize hc
  have h16 : 16 ∣ 3 * 2 ^ a := by
    have h : 16 ∣ 2 ^ a := pow_dvd_pow 2 (by omega : 4 ≤ a)
    simpa only [Nat.mul_comm] using dvd_mul_of_dvd_left h 3
  have hn16 : 16 ∣ 2 * C + 2 := hn ▸ dvd_mul_of_dvd_left h16 A
  have h8 : C % 8 = 7 := mod_eight hn16
  have hk : 2 * C + 1 ∣ j * y := by
    obtain ⟨v, hv⟩ := hb
    refine ⟨A ^ 2 * v, ?_⟩
    rw [twoC_add_one hn]
    dsimp [j, y]
    linear_combination A ^ 2 * hv
  have hp := remaining_pair hj hm hs h8 hc hk hd
  obtain ⟨g, f, hg1, hf2, he⟩ := exists_dvd_and_dvd_of_dvd_mul hp
  have hfg : C = f * g := by simpa only [Nat.mul_comm] using he
  have hC0 : C ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hfp : 0 < f := by
    by_contra! h
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero h
    rw [hf0, Nat.zero_mul] at hfg
    exact hC0 hfg
  have hf1 : 1 < f := by
    by_contra! hf
    have hf0 : f = 1 := Nat.le_antisymm hf hfp
    have hCg : C = g := by rw [hfg, hf0, Nat.one_mul]
    exact hno (Or.inr (Or.inl (by simpa only [hCg] using hg1)))
  have hgp : 0 < g := by
    by_contra! h
    have hg0 : g = 0 := Nat.eq_zero_of_le_zero h
    rw [hg0, Nat.mul_zero] at hfg
    exact hC0 hfg
  obtain ⟨m, hmul⟩ := hf2
  have J : (j : ℤ) = (f : ℤ) * m + 2 := by
    exact_mod_cast (show j = f * m + 2 by omega)
  have S : (j : ℤ) + y = 2 * (f : ℤ) * g + 2 := by
    exact_mod_cast (show j + y = 2 * f * g + 2 by rw [hs, hfg]; ring)
  let l : ℤ := 2 * (g : ℤ) - m
  have X : (y : ℤ) = f * l := by dsimp [l]; linear_combination S - J
  have hApos : 0 < A := by
    by_contra! h
    have hA0 : A = 0 := by omega
    dsimp [j] at hj
    rw [hA0, Nat.zero_mul] at hj
    omega
  have hlpos : 0 < l := by
    have hypos : (0 : ℤ) < y := by
      exact_mod_cast (show 0 < y by
        dsimp [y]
        exact Nat.mul_pos hApos (by omega))
    have hflpos : 0 < f * l := by rwa [← X]
    exact pos_of_mul_pos_right hflpos (by exact_mod_cast hfp.le)
  have hfl : 1 < f * l := by
    have hDge : 48 ≤ 3 * 2 ^ a := by
      have hpow : 16 ≤ 2 ^ a := by
        have := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ha4
        norm_num at this ⊢
        omega
      nlinarith
    have hy4 : 4 ≤ y := by
      dsimp [y]
      have hDt : 4 ≤ 3 * 2 ^ a - t := by omega
      nlinarith
    rw [← X]
    exact_mod_cast (show 1 < y by omega)
  have G : (g : ℤ) ∣ (j : ℤ) - 1 := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] using
      (Int.natCast_dvd_natCast.mpr hg1)
  have G' : (g : ℤ) ∣ f * l - 1 := by
    rw [← X, show (y : ℤ) - 1 = (g : ℤ) * (2 * f) - ((j : ℤ) - 1) by
      linear_combination S]
    exact dvd_sub (dvd_mul_right _ _) G
  have Ddiv : 2 * (f : ℤ) * g + 1 ∣ (f * l) * j := by
    rw [← X]
    rw [hfg, ← Nat.mul_assoc] at hk
    exact_mod_cast (show 2 * f * g + 1 ∣ y * j by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hk)
  have R : (f : ℤ) * g ≡ -1 [ZMOD 8] := by
    change ((f : ℤ) * g) % 8 = 7
    rw [hfg] at h8
    exact_mod_cast h8
  obtain ⟨r, hlin, hfr, hD1⟩ := group_identity (by exact_mod_cast hfp)
    (by exact_mod_cast hgp) hlpos hfl (by exact_mod_cast hj) (by
      rw [← X]; exact S) Ddiv G G'
  have hAn : (A : ℤ) ∣ 2 * (f : ℤ) * g + 2 := by
    have e : A ∣ 2 * C + 2 := hn ▸ dvd_mul_left A _
    rw [hfg, ← Nat.mul_assoc] at e
    exact_mod_cast e
  have hAx : (A : ℤ) ∣ f * l :=
    X ▸ Int.natCast_dvd_natCast.mpr (dvd_mul_right A (3 * 2 ^ a - t))
  have hA := cofactor_one hA₂ hA₃ hAn hAx hlin hfr hD1
  simp only [hA, Nat.mul_one] at hn
  have hnInt : (3 : ℤ) * (2 : ℤ) ^ a = 2 * ((f : ℤ) * g) + 2 := by
    exact_mod_cast (show 3 * 2 ^ a = 2 * (f * g) + 2 by simpa only [hfg] using hn)
  have ha' : a = (a - 1) + 1 := by omega
  have hfgEq : (f : ℤ) * g + 1 = 3 * (2 : ℤ) ^ (a - 1) := by
    rw [ha', pow_succ] at hnInt
    omega
  have hAmod : (f : ZMod 3) * (g : ZMod 3) = -1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) hfgEq
    push_cast at h
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at h
    simpa only [add_eq_zero_iff_eq_neg] using h
  have hlinmod : (f : ZMod 3) = 2 * (l : ZMod 3) - (r : ZMod 3) := by
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) hlin
    push_cast at h
    exact h
  have hfrmod : (f : ZMod 3) * (r : ZMod 3) = (g : ZMod 3) ^ 2 + 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) hfr
    push_cast at h
    exact h
  have hDmod : 2 * (g : ZMod 3) * (r : ZMod 3) -
      (l : ZMod 3) * (2 * (g : ZMod 3) - (l : ZMod 3)) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) hD1
    push_cast at h
    exact h
  exact residue_cases f g l r hAmod hlinmod hfrmod hDmod

end Erdos699ThreePrimeRow

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H2_R1_H2_R1.H1 := by
  intro a A C t
  dsimp only
  intro ha hA₂ hA₃ _ _ hc hn hj hm ht2 ht hsize hb hd hno
  exact Erdos699ThreePrimeRow.close_row ha hA₂ hA₃ hc hn hj hm ht2 ht hsize hb hd hno
