import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1

/-!
Density zero of integers whose central binomial coefficient is not divisible by p^2 for a prime p ≤ B.

By Kummer's theorem (`padicValNat_choose'`), each base-`p` digit `d_j(x) = (x / p^j) % p` with
`2 * d_j(x) ≥ p` produces a base-`p` carry at index `j + 1` in `x + x`. Hence any `x` with
`¬ p^2 ∣ x.centralBinom` has at most one digit `≥ m = (p + 1) / 2`. By induction on the digit
length `L`, at most `(L + 1) * p * m^L` integers in `[0, p^(L + 1))` have this property. Since
`3 * m ≤ 2 * p` for every prime `p ≥ 2`, choosing `L₀` so that
`c * (B + 1) * B * (L + 1) * 2^L ≤ 3^L` for all `L ≥ L₀` yields the desired density bound for all
`N > (max B 2)^L₀`.
-/

open scoped Classical

private lemma carry_of_large_digit (p x j : ℕ) (h : p ≤ 2 * ((x / p ^ j) % p)) :
    p ^ (j + 1) ≤ x % p ^ (j + 1) + x % p ^ (j + 1) := by
  have hmod : x % p ^ (j + 1) = p ^ j * ((x / p ^ j) % p) + x % p ^ j := by
    have h1 : x = p ^ (j + 1) * (x / p ^ (j + 1)) + x % p ^ (j + 1) :=
      (Nat.div_add_mod x (p ^ (j + 1))).symm
    have h2 : x / p ^ j = p * (x / p ^ (j + 1)) + (x / p ^ j) % p := by
      have hdiv : x / p ^ (j + 1) = (x / p ^ j) / p := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact (Nat.div_add_mod (x / p ^ j) p).symm
    have h3 : x = p ^ j * (x / p ^ j) + x % p ^ j := (Nat.div_add_mod x (p ^ j)).symm
    have h4 : p ^ j * (x / p ^ j) = p ^ (j + 1) * (x / p ^ (j + 1)) + p ^ j * ((x / p ^ j) % p) :=
      (congrArg (p ^ j * ·) h2).trans (by rw [mul_add, ← mul_assoc, ← pow_succ])
    omega
  have hle : p ^ j * ((x / p ^ j) % p) ≤ x % p ^ (j + 1) := by
    rw [hmod]
    exact Nat.le_add_right _ _
  calc p ^ (j + 1) = p ^ j * p := pow_succ p j
    _ ≤ p ^ j * (2 * ((x / p ^ j) % p)) := Nat.mul_le_mul_left (p ^ j) h
    _ = p ^ j * ((x / p ^ j) % p) + p ^ j * ((x / p ^ j) % p) := by ring
    _ ≤ x % p ^ (j + 1) + x % p ^ (j + 1) := Nat.add_le_add hle hle

private lemma two_large_digits_dvd_centralBinom {p x j₁ j₂ : ℕ} (hp : p.Prime)
    (hjne : j₁ ≠ j₂) (h1 : p ≤ 2 * ((x / p ^ j₁) % p)) (h2 : p ≤ 2 * ((x / p ^ j₂) % p)) :
    p ^ 2 ∣ x.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  let b : ℕ := max (Nat.log p (x + x) + 1) (max (j₁ + 2) (j₂ + 2))
  have hnb : Nat.log p (x + x) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hkummer : padicValNat p (Nat.choose (x + x) x) =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ x % p ^ i + x % p ^ i)).card :=
    padicValNat_choose' hnb
  have hsub : ({j₁ + 1, j₂ + 1} : Finset ℕ) ⊆
      (Finset.Ico 1 b).filter (fun i => p ^ i ≤ x % p ^ i + x % p ^ i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    rcases hi with rfl | rfl
    · refine ⟨⟨by omega, ?_⟩, carry_of_large_digit p x j₁ h1⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self (j₁ + 1)) ((le_max_left _ _).trans (le_max_right _ _))
    · refine ⟨⟨by omega, ?_⟩, carry_of_large_digit p x j₂ h2⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self (j₂ + 1)) ((le_max_right _ _).trans (le_max_right _ _))
  have hcard2 : 2 ≤ padicValNat p (Nat.choose (x + x) x) := by
    rw [hkummer]
    have hne : j₁ + 1 ≠ j₂ + 1 := by omega
    have hpair : ({j₁ + 1, j₂ + 1} : Finset ℕ).card = 2 := Finset.card_pair hne
    exact hpair ▸ Finset.card_le_card hsub
  have hcb : x.centralBinom = Nat.choose (x + x) x := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact (Nat.pow_dvd_pow p hcard2).trans pow_padicValNat_dvd

private def goodSet (p L : ℕ) : Finset ℕ :=
  (Finset.range (p ^ L)).filter (fun x => ∀ j < L, (x / p ^ j) % p < (p + 1) / 2)

private def badSet (p L : ℕ) : Finset ℕ :=
  (Finset.range (p ^ L)).filter (fun x =>
    ∀ j₁ < L, ∀ j₂ < L, j₁ ≠ j₂ →
      (x / p ^ j₁) % p < (p + 1) / 2 ∨ (x / p ^ j₂) % p < (p + 1) / 2)

private lemma div_pow_succ_eq (p x j : ℕ) : x / p ^ (j + 1) = (x / p) / p ^ j := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

private lemma div_mod_inj (p : ℕ) : Function.Injective (fun x : ℕ => (x / p, x % p)) := by
  intro x y h
  have h1 : x / p = y / p := congrArg Prod.fst h
  have h2 : x % p = y % p := congrArg Prod.snd h
  have hx := Nat.div_add_mod x p
  have hy := Nat.div_add_mod y p
  rw [← hx, ← hy, h1, h2]

private lemma goodSet_card_le (p : ℕ) :
    ∀ L : ℕ, (goodSet p L).card ≤ ((p + 1) / 2) ^ L := by
  intro L
  induction L with
  | zero =>
    have hsub : goodSet p 0 ⊆ Finset.range 1 := by
      rw [goodSet, pow_zero]
      exact Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ L ih =>
    let f : ℕ → ℕ × ℕ := fun x => (x / p, x % p)
    have hsub : (goodSet p (L + 1)).image f ⊆ goodSet p L ×ˢ Finset.range ((p + 1) / 2) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxlt, hxdig⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at hxlt
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · rw [pow_succ'] at hxlt
        exact Nat.div_lt_of_lt_mul hxlt
      · intro j hj
        rw [← div_pow_succ_eq]
        exact hxdig (j + 1) (by omega)
      · simpa using hxdig 0 (by omega)
    calc (goodSet p (L + 1)).card
        = ((goodSet p (L + 1)).image f).card := (Finset.card_image_of_injective _ (div_mod_inj p)).symm
      _ ≤ (goodSet p L ×ˢ Finset.range ((p + 1) / 2)).card := Finset.card_le_card hsub
      _ = (goodSet p L).card * ((p + 1) / 2) := by simp
      _ ≤ ((p + 1) / 2) ^ L * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = ((p + 1) / 2) ^ (L + 1) := (pow_succ _ _).symm

private lemma badSet_card_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ L : ℕ, (badSet p (L + 1)).card ≤ (L + 1) * p * ((p + 1) / 2) ^ L := by
  intro L
  induction L with
  | zero =>
    have hsub : badSet p 1 ⊆ Finset.range p := by
      rw [badSet, pow_one]
      exact Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ L ih =>
    let m := (p + 1) / 2
    let f : ℕ → ℕ × ℕ := fun x => (x / p, x % p)
    let S₁ := (badSet p (L + 2)).filter (fun x => x % p < m)
    let S₂ := (badSet p (L + 2)).filter (fun x => ¬ x % p < m)
    have hsplit : S₁.card + S₂.card = (badSet p (L + 2)).card :=
      Finset.card_filter_add_card_filter_not _
    have hS₁_sub : S₁.image f ⊆ badSet p (L + 1) ×ˢ Finset.range m := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxbad, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxlt, hxdig⟩ := Finset.mem_filter.mp hxbad
      rw [Finset.mem_range] at hxlt
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hxm⟩
      · rw [pow_succ'] at hxlt
        exact Nat.div_lt_of_lt_mul hxlt
      · intro j₁ hj₁ j₂ hj₂ hjne
        rw [← div_pow_succ_eq, ← div_pow_succ_eq]
        exact hxdig (j₁ + 1) (by omega) (j₂ + 1) (by omega) (by omega)
    have hS₂_sub : S₂.image f ⊆ goodSet p (L + 1) ×ˢ Finset.range p := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxbad, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxlt, hxdig⟩ := Finset.mem_filter.mp hxbad
      rw [Finset.mem_range] at hxlt
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Nat.mod_lt x (by omega)⟩
      · rw [pow_succ'] at hxlt
        exact Nat.div_lt_of_lt_mul hxlt
      · intro j hj
        have h0 := hxdig 0 (by omega) (j + 1) (by omega) (by omega)
        rw [pow_zero, Nat.div_one] at h0
        rcases h0 with h0 | h1
        · exact (hxm h0).elim
        · rwa [← div_pow_succ_eq]
    have hS₁ : S₁.card ≤ (L + 1) * p * m ^ (L + 1) := by
      calc S₁.card = (S₁.image f).card := (Finset.card_image_of_injective _ (div_mod_inj p)).symm
        _ ≤ (badSet p (L + 1) ×ˢ Finset.range m).card := Finset.card_le_card hS₁_sub
        _ = (badSet p (L + 1)).card * m := by simp
        _ ≤ ((L + 1) * p * m ^ L) * m := Nat.mul_le_mul_right m ih
        _ = (L + 1) * p * m ^ (L + 1) := by rw [pow_succ, mul_assoc]
    have hS₂ : S₂.card ≤ p * m ^ (L + 1) := by
      calc S₂.card = (S₂.image f).card := (Finset.card_image_of_injective _ (div_mod_inj p)).symm
        _ ≤ (goodSet p (L + 1) ×ˢ Finset.range p).card := Finset.card_le_card hS₂_sub
        _ = (goodSet p (L + 1)).card * p := by simp
        _ ≤ m ^ (L + 1) * p := Nat.mul_le_mul_right p (goodSet_card_le p (L + 1))
        _ = p * m ^ (L + 1) := Nat.mul_comm _ _
    have hsum : (L + 1) * p * m ^ (L + 1) + p * m ^ (L + 1) = (L + 2) * p * m ^ (L + 1) := by ring
    change (badSet p (L + 2)).card ≤ (L + 2) * p * m ^ (L + 1)
    omega

private lemma four_mul_add_one_le_two_pow : ∀ r : ℕ, 5 ≤ r → 4 * r + 1 ≤ 2 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr5 : 5 ≤ r
    · have hprev := ih hr5
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      have h4 : 4 ≤ 2 ^ r := by
        have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    · have hr4 : r = 4 := by omega
      subst hr4
      decide

private lemma exists_exp_decay (K : ℕ) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → K * (L + 1) * 2 ^ L ≤ 3 ^ L := by
  let r : ℕ := K + 5
  refine ⟨4 * r, by omega, ?_⟩
  have hbase : K * (4 * r + 1) * 2 ^ (4 * r) ≤ 3 ^ (4 * r) := by
    have hK : K ≤ 2 ^ r := le_trans (by omega : K ≤ r) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h4r : 4 * r + 1 ≤ 2 ^ r := four_mul_add_one_le_two_pow r (by omega)
    have hprod : K * (4 * r + 1) ≤ 5 ^ r := by
      calc K * (4 * r + 1) ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hK h4r
        _ = 4 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 5 ^ r := Nat.pow_le_pow_left (by omega) r
    have h2 : 2 ^ (4 * r) = 16 ^ r := by rw [pow_mul]; norm_num
    have h3 : 3 ^ (4 * r) = 81 ^ r := by rw [pow_mul]; norm_num
    rw [h2, h3]
    calc K * (4 * r + 1) * 16 ^ r ≤ 5 ^ r * 16 ^ r := Nat.mul_le_mul_right _ hprod
      _ = 80 ^ r := by rw [← mul_pow]; norm_num
      _ ≤ 81 ^ r := Nat.pow_le_pow_left (by omega) r
  intro L hL
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hprev := ih (by omega)
    let M := 4 * r + d
    have hM2 : 2 ≤ M := by omega
    have hstep : 2 * (M + 2) ≤ 3 * (M + 1) := by omega
    have hpow2 : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
    have hpow3 : 3 ^ (M + 1) = 3 * 3 ^ M := by ring
    change K * (M + 2) * 2 ^ (M + 1) ≤ 3 ^ (M + 1)
    rw [hpow2, hpow3]
    calc K * (M + 2) * (2 * 2 ^ M) = K * (2 * (M + 2)) * 2 ^ M := by ring
      _ ≤ K * (3 * (M + 1)) * 2 ^ M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hstep)
      _ = 3 * (K * (M + 1) * 2 ^ M) := by ring
      _ ≤ 3 * 3 ^ M := Nat.mul_le_mul_left 3 hprev

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H2 := by
  intro B c
  let K : ℕ := c * (B + 1) * B
  obtain ⟨L₀, hL₀2, hdecay⟩ := exists_exp_decay K
  refine ⟨(max B 2) ^ L₀, ?_⟩
  intro N hN
  let P : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  have hsub : (Finset.range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p ^ 2 ∣ x.centralBinom) ⊆
      P.biUnion (fun p => (Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)) := by
    intro x hx
    obtain ⟨hxN, p, hpB, hp, hndvd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
      Finset.mem_filter.mpr ⟨hxN, hndvd⟩⟩
  have hP_card : P.card ≤ B + 1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hper_prime : ∀ p ∈ P,
      c * (B + 1) * ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card ≤ N := by
    intro p hpP
    obtain ⟨hpR, hp⟩ := Finset.mem_filter.mp hpP
    have hpB : p ≤ B := by
      rw [Finset.mem_range] at hpR
      omega
    let L : ℕ := Nat.log p N
    have hp_le_max : p ≤ max B 2 := le_trans hpB (le_max_left B 2)
    have hpL₀_le_N : p ^ L₀ ≤ N := by
      have h1 : p ^ L₀ ≤ (max B 2) ^ L₀ := Nat.pow_le_pow_left hp_le_max L₀
      omega
    have hL₀_le_L : L₀ ≤ L := Nat.le_log_of_pow_le hp.one_lt hpL₀_le_N
    have hN_pos : N ≠ 0 := by
      have : 1 ≤ (max B 2) ^ L₀ := Nat.one_le_pow L₀ (max B 2) (by omega)
      omega
    have hpL_le_N : p ^ L ≤ N := Nat.pow_log_le_self p hN_pos
    have hN_lt : N < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
    have hfilt_sub : (Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom) ⊆
        badSet p (L + 1) := by
      intro x hx
      obtain ⟨hxN, hndvd⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at hxN
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hxN hN_lt), ?_⟩
      intro j₁ _ j₂ _ hjne
      by_contra hboth
      have h1 : p ≤ 2 * ((x / p ^ j₁) % p) := by omega
      have h2 : p ≤ 2 * ((x / p ^ j₂) % p) := by omega
      exact hndvd (two_large_digits_dvd_centralBinom hp hjne h1 h2)
    have hcard_le : ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card ≤
        (L + 1) * p * ((p + 1) / 2) ^ L :=
      (Finset.card_le_card hfilt_sub).trans (badSet_card_le p hp.two_le L)
    have h3m : 3 * ((p + 1) / 2) ≤ 2 * p := by
      have := hp.two_le
      omega
    have h3m_pow : 3 ^ L * ((p + 1) / 2) ^ L ≤ 2 ^ L * p ^ L := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left h3m L
    have hdec : K * (L + 1) * 2 ^ L ≤ 3 ^ L := hdecay L hL₀_le_L
    have h3pos : 0 < 3 ^ L := Nat.pow_pos (by omega)
    have hscaled : 3 ^ L * (c * (B + 1) *
        ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card) ≤ 3 ^ L * N := by
      calc 3 ^ L * (c * (B + 1) *
              ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card)
          ≤ 3 ^ L * (c * (B + 1) * ((L + 1) * p * ((p + 1) / 2) ^ L)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_le)
        _ = (c * (B + 1) * p) * (L + 1) * (3 ^ L * ((p + 1) / 2) ^ L) := by ring
        _ ≤ K * (L + 1) * (2 ^ L * p ^ L) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right (L + 1) (Nat.mul_le_mul_left (c * (B + 1)) hpB))
              h3m_pow
        _ = (K * (L + 1) * 2 ^ L) * p ^ L := by ring
        _ ≤ 3 ^ L * p ^ L := Nat.mul_le_mul_right (p ^ L) hdec
        _ ≤ 3 ^ L * N := Nat.mul_le_mul_left (3 ^ L) hpL_le_N
    exact Nat.le_of_mul_le_mul_left hscaled h3pos
  have hsum_bound : c * (B + 1) *
      ∑ p ∈ P, ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card ≤
      (B + 1) * N := by
    calc c * (B + 1) *
          ∑ p ∈ P, ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card
        = ∑ p ∈ P, c * (B + 1) *
            ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ P, N := Finset.sum_le_sum hper_prime
      _ = P.card * N := by simp
      _ ≤ (B + 1) * N := Nat.mul_le_mul_right N hP_card
  have hbi : ((Finset.range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p ^ 2 ∣ x.centralBinom)).card ≤
      ∑ p ∈ P, ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfinal_scaled : (B + 1) * (c *
      ((Finset.range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p ^ 2 ∣ x.centralBinom)).card) ≤
      (B + 1) * N := by
    calc (B + 1) * (c *
            ((Finset.range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p ^ 2 ∣ x.centralBinom)).card)
        = c * (B + 1) *
            ((Finset.range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p ^ 2 ∣ x.centralBinom)).card := by
          ring
      _ ≤ c * (B + 1) *
            ∑ p ∈ P, ((Finset.range N).filter (fun x => ¬ p ^ 2 ∣ x.centralBinom)).card :=
          Nat.mul_le_mul_left _ hbi
      _ ≤ (B + 1) * N := hsum_bound
  exact Nat.le_of_mul_le_mul_left hfinal_scaled (by omega)
