import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1

/-!
# Distinct prime factors congruent to 1 mod 9 from 3-power exponents

Proves `OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1.H1`:
writing `e = 3^(k+1) * t` with `t` odd, for each `1 ≤ j ≤ k` the cyclotomic factor
`m_j = x_j^2 - x_j + 1` (where `x_j = q^(3^j * t)`) divides `1 + q^e`, satisfies
`m_j ≥ 57`, and is never divisible by `9`. Thus `m_j` has a prime factor `p_j ≠ 3`
for which `-(q^t : ZMod p_j)` has exact multiplicative order `3^(j+1)`. This forces
`9 ∣ p_j - 1` (hence `p_j % 9 = 1`) and pairwise distinctness of `p_1, ..., p_k`.
-/

private lemma add_one_dvd_add_pow_of_odd {a m : ℕ} (hm : Odd m) : 1 + a ∣ 1 + a ^ m := by
  obtain ⟨r, rfl⟩ := hm
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction r with
  | zero => simp
  | succ r ih =>
    have heq : (1 : ℤ) + (a : ℤ) ^ (2 * (r + 1) + 1) =
        ((1 : ℤ) + (a : ℤ) ^ (2 * r + 1)) * (a : ℤ) ^ 2 +
        ((1 : ℤ) + (a : ℤ)) * (1 - (a : ℤ)) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

private lemma not_nine_dvd_sq_sub_add_one {x : ℕ} (hx : 1 ≤ x) : ¬ 9 ∣ x ^ 2 - x + 1 := by
  intro h9
  have hz : ((x ^ 2 - x + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h9
  have hle : x ≤ x ^ 2 := by nlinarith
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at hz
  have hall : ∀ y : ZMod 9, y ^ 2 - y + 1 ≠ 0 := by decide
  exact hall (x : ZMod 9) hz

private lemma cyclotomic_cube_dvd {x : ℕ} (hx : 1 ≤ x) : x ^ 2 - x + 1 ∣ 1 + x ^ 3 := by
  refine ⟨1 + x, ?_⟩
  have hle : x ≤ x ^ 2 := by nlinarith
  zify [hle]
  ring

private lemma orderOf_neg_pow_congr {q t p₁ p₂ : ℕ} (h : p₁ = p₂) :
    orderOf (-(q ^ t : ZMod p₁)) = orderOf (-(q ^ t : ZMod p₂)) := by
  subst h
  rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1.H1 := by
  intro q e k hq he hdvd
  obtain ⟨t, ht_eq⟩ := hdvd
  have ht_odd : Odd t := by
    rw [ht_eq] at he
    exact (Nat.odd_mul.mp he).2
  have ht_pos : 1 ≤ t := by
    obtain ⟨r, hr⟩ := ht_odd
    omega
  have hq2 : 2 ≤ q := hq.two_le
  have hex : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ p : ℕ,
      p.Prime ∧ p ∣ 1 + q ^ e ∧ p % 9 = 1 ∧ orderOf (-(q ^ t : ZMod p)) = 3 ^ (j + 1) := by
    intro j hj1 hjk
    let x : ℕ := q ^ (3 ^ j * t)
    let m : ℕ := x ^ 2 - x + 1
    have h3j : 3 ≤ 3 ^ j := by
      calc
        3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj1
    have hx8 : 8 ≤ x := by
      calc
        8 = 2 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
        _ ≤ q ^ (3 ^ j * t) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hx_le : x ≤ x ^ 2 := by nlinarith
    have hm57 : 57 ≤ m := by
      dsimp [m]
      zify [hx_le]
      nlinarith
    have hnot9 : ¬ 9 ∣ m := not_nine_dvd_sq_sub_add_one (by omega)
    let n : ℕ := if 3 ∣ m then m / 3 else m
    have hn_dvd_m : n ∣ m := by
      dsimp [n]
      split_ifs with h3
      · exact Nat.div_dvd_of_dvd h3
      · exact dvd_refl m
    have hn_ge2 : 2 ≤ n := by
      dsimp [n]
      split_ifs <;> omega
    have hnot3_n : ¬ 3 ∣ n := by
      dsimp [n]
      split_ifs with h3
      · intro h3'
        apply hnot9
        obtain ⟨u, hu⟩ := h3'
        have hm_eq : m = 3 * (m / 3) := (Nat.mul_div_cancel' h3).symm
        exact ⟨u, by omega⟩
      · exact h3
    let p : ℕ := n.minFac
    have hpP : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
    have hp_dvd_m : p ∣ m := hp_dvd_n.trans hn_dvd_m
    have hp_ne3 : p ≠ 3 := fun h => hnot3_n (h ▸ hp_dvd_n)
    have hm_dvd_e : m ∣ 1 + q ^ e := by
      have h1 : m ∣ 1 + x ^ 3 := cyclotomic_cube_dvd (by omega)
      have hexp : (3 ^ j * t) * 3 * 3 ^ (k - j) = e := by
        rw [ht_eq]
        have hpow : 3 ^ j * 3 * 3 ^ (k - j) = 3 ^ (k + 1) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
        calc
          (3 ^ j * t) * 3 * 3 ^ (k - j) = (3 ^ j * 3 * 3 ^ (k - j)) * t := by ring
          _ = 3 ^ (k + 1) * t := by rw [hpow]
      have hx3_pow : (x ^ 3) ^ (3 ^ (k - j)) = q ^ e := by
        dsimp [x]
        rw [← pow_mul, ← pow_mul, ← mul_assoc, hexp]
      have hodd_rem : Odd (3 ^ (k - j)) := Odd.pow (by decide : Odd 3)
      have h2 : 1 + x ^ 3 ∣ 1 + (x ^ 3) ^ (3 ^ (k - j)) :=
        add_one_dvd_add_pow_of_odd hodd_rem
      rw [hx3_pow] at h2
      exact h1.trans h2
    have hp_dvd_e : p ∣ 1 + q ^ e := hp_dvd_m.trans hm_dvd_e
    have : Fact p.Prime := ⟨hpP⟩
    let w : ZMod p := -(q ^ t : ZMod p)
    have hodd3j : Odd (3 ^ j) := Odd.pow (by decide : Odd 3)
    have hw3j : w ^ (3 ^ j) = -(x : ZMod p) := by
      dsimp [w, x]
      rw [hodd3j.neg_pow, ← pow_mul, mul_comm]
      push_cast
      rfl
    have hxm0 : (x : ZMod p) ^ 2 - (x : ZMod p) + 1 = 0 := by
      have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hp_dvd_m
      dsimp [m] at hm0
      rw [Nat.cast_add, Nat.cast_sub hx_le, Nat.cast_pow, Nat.cast_one] at hm0
      exact hm0
    have hx3_neg1 : (x : ZMod p) ^ 3 = -1 := by
      have hmul : ((x : ZMod p) + 1) * ((x : ZMod p) ^ 2 - (x : ZMod p) + 1) =
          (x : ZMod p) ^ 3 + 1 := by ring
      rw [hxm0, mul_zero] at hmul
      linear_combination -hmul
    have hw3j1 : w ^ (3 ^ (j + 1)) = 1 := by
      rw [pow_succ, pow_mul, hw3j]
      have hneg3 : (-(x : ZMod p)) ^ 3 = -((x : ZMod p) ^ 3) := by ring
      rw [hneg3, hx3_neg1, neg_neg]
    have hw3j_ne1 : w ^ (3 ^ j) ≠ 1 := by
      intro h1
      rw [hw3j] at h1
      have hxneg1 : (x : ZMod p) = -1 := by linear_combination -h1
      rw [hxneg1] at hxm0
      have h3zero : (3 : ZMod p) = 0 := by linear_combination hxm0
      have hp3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
      rcases (Nat.dvd_prime Nat.prime_three).mp hp3 with h1' | h3'
      · exact hpP.ne_one h1'
      · exact hp_ne3 h3'
    have hord : orderOf w = 3 ^ (j + 1) := by
      have hd : orderOf w ∣ 3 ^ (j + 1) := orderOf_dvd_of_pow_eq_one hw3j1
      obtain ⟨d, hd_le, hdeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
      have hd_eq : d = j + 1 := by
        by_contra hne
        have hdj : d ≤ j := by omega
        have hpow_dvd : orderOf w ∣ 3 ^ j := by
          rw [hdeq]
          exact Nat.pow_dvd_pow 3 hdj
        exact hw3j_ne1 (orderOf_dvd_iff_pow_eq_one.mp hpow_dvd)
      rw [hdeq, hd_eq]
    have hw_ne0 : w ≠ 0 := by
      intro h0
      have hpow0 : w ^ (3 ^ (j + 1)) = 0 := by
        rw [h0]
        exact zero_pow (Nat.pow_pos (by decide : 0 < 3)).ne'
      rw [hpow0] at hw3j1
      exact zero_ne_one hw3j1
    have hflt : w ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne0
    have hord_dvd_pm1 : 3 ^ (j + 1) ∣ p - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hflt
    have h9_dvd_pm1 : 9 ∣ p - 1 := by
      have h9_dvd : 9 ∣ 3 ^ (j + 1) := by
        change 3 ^ 2 ∣ 3 ^ (j + 1)
        exact Nat.pow_dvd_pow 3 (by omega)
      exact h9_dvd.trans hord_dvd_pm1
    have hp_mod9 : p % 9 = 1 := by
      obtain ⟨c, hc⟩ := h9_dvd_pm1
      have hp2 : 2 ≤ p := hpP.two_le
      omega
    exact ⟨p, hpP, hp_dvd_e, hp_mod9, hord⟩
  let pf : ℕ → ℕ := fun j => if hj : 1 ≤ j ∧ j ≤ k then Classical.choose (hex j hj.1 hj.2) else 0
  have hpf : ∀ j : ℕ, 1 ≤ j ∧ j ≤ k →
      (pf j).Prime ∧ pf j ∣ 1 + q ^ e ∧ pf j % 9 = 1 ∧
      orderOf (-(q ^ t : ZMod (pf j))) = 3 ^ (j + 1) := by
    intro j hj
    have hspec := Classical.choose_spec (hex j hj.1 hj.2)
    have hdef : pf j = Classical.choose (hex j hj.1 hj.2) := dif_pos hj
    refine ⟨hdef ▸ hspec.1, hdef ▸ hspec.2.1, hdef ▸ hspec.2.2.1, ?_⟩
    rw [orderOf_neg_pow_congr hdef]
    exact hspec.2.2.2
  have hmaps : ∀ j ∈ Finset.Icc 1 k,
      pf j ∈ (1 + q ^ e).primeFactors.filter (fun p => p % 9 = 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hpP, hpdvd, hmod9, -⟩ := hpf j hj
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hpP, hpdvd, by positivity⟩, hmod9⟩
  have hinj : Set.InjOn pf (Finset.Icc 1 k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have h1 := (hpf j₁ hj₁).2.2.2
    have h2 := (hpf j₂ hj₂).2.2.2
    have hpow_eq : 3 ^ (j₁ + 1) = 3 ^ (j₂ + 1) := by
      rw [← h1, ← h2]
      exact orderOf_neg_pow_congr heq
    have hsucc : j₁ + 1 = j₂ + 1 := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow_eq
    omega
  have hcard := Finset.card_le_card_of_injOn pf hmaps hinj
  simpa using hcard
