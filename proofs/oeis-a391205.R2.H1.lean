import OMAReductions.R_oeis_a391205_R2

namespace OeisA391205R2H1

open OMA.R_oeis_a391205_R2

lemma seven_of_eq_seven (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hp : 0 < p) (hg : 0 < g)
    (h7 : a = 7 ∨ b = 7 ∨ c = 7) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
  obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
  have h10p : 10 ≤ 10 ^ p := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
  have h10g : 10 ≤ 10 ^ g := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ g := Nat.pow_le_pow_right (by decide) hg
  refine ⟨1, by decide, ?_⟩
  rw [pow_one]
  rcases h7 with rfl | rfl | rfl
  · refine seven_at (j := p + g) ?_
    have hrem : b * 10 ^ p + c < 10 ^ (p + g) := by
      rw [pow_add]
      have hb10 : b * 10 ^ p ≤ 9 * 10 ^ p := Nat.mul_le_mul_right _ hb9
      have : b * 10 ^ p + c < 10 * 10 ^ p := by omega
      have hmul : 10 * 10 ^ p ≤ 10 ^ p * 10 ^ g := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (10 ^ p) h10g
      omega
    have hdiv : (7 * 10 ^ (p + g) + b * 10 ^ p + c) / 10 ^ (p + g) = 7 := by
      rw [Nat.add_assoc, mul_comm 7, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero]
    rw [hdiv]
  · refine seven_at (j := p) ?_
    have hrem : c < 10 ^ p := by omega
    have hmul : a * 10 ^ (p + g) + 7 * 10 ^ p + c = (a * 10 ^ g + 7) * 10 ^ p + c := by
      rw [pow_add]; ring
    rw [hmul, mul_comm (a * 10 ^ g + 7), Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hrem, add_zero]
    have h10dvd : 10 ∣ 10 ^ g := dvd_pow_self 10 (by omega)
    rcases h10dvd with ⟨q, hq⟩
    rw [hq, show a * (10 * q) + 7 = 7 + 10 * (a * q) by ring, Nat.add_mul_mod_self_left]
  · refine seven_at (j := 0) ?_
    simp only [pow_zero, Nat.div_one]
    have h10p_dvd : 10 ∣ 10 ^ p := dvd_pow_self 10 (by omega)
    have h10pg_dvd : 10 ∣ 10 ^ (p + g) := dvd_pow_self 10 (by omega)
    rcases h10p_dvd with ⟨q1, hq1⟩
    rcases h10pg_dvd with ⟨q2, hq2⟩
    rw [hq1, hq2,
      show a * (10 * q2) + b * (10 * q1) + 7 = 7 + 10 * (a * q2 + b * q1) by ring,
      Nat.add_mul_mod_self_left]

def cNeed : ℕ → ℕ
  | 7 => 1 | 3 => 2 | 9 => 3 | 6 => 4 | 5 => 5 | 8 => 5 | 4 => 7 | _ => 100

def aNeed : ℕ → ℕ
  | 7 => 1 | 3 => 3 | 9 => 4 | 6 => 6 | 8 => 6 | 5 => 7 | 4 => 9 | _ => 100

def botLinP : ℕ → ℕ → ℕ
  | 1, 1 => 1 | 3, 1 => 1 | 5, 1 => 1 | 6, 1 => 1 | 7, 1 => 1 | 8, 1 => 1 | 9, 1 => 1
  | 1, 2 => 4 | 2, 2 => 5 | 3, 2 => 2 | 4, 2 => 2 | 5, 2 => 5 | 6, 2 => 1 | 7, 2 => 1 | 8, 2 => 5 | 9, 2 => 2
  | 3, 4 => 3 | 5, 4 => 4 | 6, 4 => 4 | 8, 4 => 5 | 9, 4 => 2
  | _, _ => 100

def botLinM : ℕ → ℕ → ℕ
  | 1, 1 => 1 | 3, 1 => 2 | 5, 1 => 2 | 6, 1 => 2 | 7, 1 => 1 | 8, 1 => 2 | 9, 1 => 2
  | 1, 2 => 5 | 2, 2 => 6 | 3, 2 => 3 | 4, 2 => 3 | 5, 2 => 6 | 6, 2 => 2 | 7, 2 => 1 | 8, 2 => 6 | 9, 2 => 3
  | 3, 4 => 3 | 5, 4 => 5 | 6, 4 => 4 | 8, 4 => 6 | 9, 4 => 2
  | _, _ => 100

def botLinK : ℕ → ℕ → ℕ
  | 1, 1 => 7 | 3, 1 => 9 | 5, 1 => 14 | 6, 1 => 12 | 7, 1 => 1 | 8, 1 => 9 | 9, 1 => 3
  | 1, 2 => 12 | 2, 2 => 14 | 3, 2 => 6 | 4, 2 => 6 | 5, 2 => 14 | 6, 2 => 3 | 7, 2 => 1 | 8, 2 => 14 | 9, 2 => 5
  | 3, 4 => 4 | 5, 4 => 6 | 6, 4 => 5 | 8, 4 => 7 | 9, 4 => 2
  | _, _ => 1

def o1Pruned (a b c p g : ℕ) : Bool :=
  a == 7 || b == 7 || c == 7 || (cNeed c < 100 && p ≥ cNeed c) ||
    (aNeed a < 100 && g ≥ aNeed a) ||
    (botLinP b c < 100 && p ≥ botLinP b c && min p g ≥ botLinM b c)

lemma rule1_hit (a b c p g : ℕ) (hc : c ∈ Finset.Icc 1 9) (hlt100 : cNeed c < 100) (hp : p ≥ cNeed c) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
  have hmod : (a * 10 ^ (p + g) + b * 10 ^ p + c) % 10 ^ p = c := by
    have hlt : c < 10 ^ p := by
      have hp1 : 1 ≤ p := by
        interval_cases c <;> simp [cNeed] at hlt100 hp <;> omega
      have h10 : 10 ≤ 10 ^ p := by
        calc 10 = 10 ^ 1 := by norm_num
          _ ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp1
      omega
    have he : a * 10 ^ (p + g) + b * 10 ^ p + c = c + 10 ^ p * (a * 10 ^ g + b) := by
      rw [pow_add]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  interval_cases c
  · simp [cNeed] at hlt100
  · simp [cNeed] at hlt100
  · refine ⟨3, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 3 ^ 3 < 10 ^ 2) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨10, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 4 ^ 10 < 10 ^ 7) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨7, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 5 ^ 7 < 10 ^ 5) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨5, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 6 ^ 5 < 10 ^ 4) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨1, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 7 ^ 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨5, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 8 ^ 5 < 10 ^ 5) (Nat.pow_le_pow_right (by decide) hp)
  · refine ⟨3, by decide, suffix_hit hmod ?_ (by decide)⟩
    exact lt_of_lt_of_le (by decide : 9 ^ 3 < 10 ^ 3) (Nat.pow_le_pow_right (by decide) hp)

lemma rule2_hit (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hp : 0 < p)
    (hlt100 : aNeed a < 100) (hg : g ≥ aNeed a) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
  obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
  have h10p : 10 ≤ 10 ^ p := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hb10 : b * 10 ^ p ≤ 9 * 10 ^ p := Nat.mul_le_mul_right _ hb9
  have hr_lt : b * 10 ^ p + c < 10 * 10 ^ p := by omega
  have he : a * 10 ^ (p + g) + b * 10 ^ p + c = a * 10 ^ (p + g) + (b * 10 ^ p + c) := by ring
  rw [he]
  have gap_of : ∀ k g0 : ℕ, 0 < k → k ≤ 14 → 1 ≤ g0 → g0 ≤ g →
      k * 10 * (a + 1) ^ (k - 1) ≤ 10 ^ g0 →
      7 ∈ Nat.digits 10 (a ^ k) →
      ∃ k' : ℕ, k' ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + (b * 10 ^ p + c)) ^ k') := by
    intro k g0 hk0 hk14 hg01 hg0 hbound h7
    have hg1 : 1 ≤ g := by omega
    have h10g : 10 ≤ 10 ^ g := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ g := Nat.pow_le_pow_right (by decide) hg1
    have hr_pg : b * 10 ^ p + c < 10 ^ (p + g) := by
      rw [pow_add]
      have : 10 * 10 ^ p ≤ 10 ^ p * 10 ^ g := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (10 ^ p) h10g
      omega
    have hgap : k * (b * 10 ^ p + c) * (a + 1) ^ (k - 1) < 10 ^ (p + g) := by
      have hpos : 0 < k * (a + 1) ^ (k - 1) := by positivity
      calc k * (b * 10 ^ p + c) * (a + 1) ^ (k - 1)
          = (b * 10 ^ p + c) * (k * (a + 1) ^ (k - 1)) := by ring
        _ < (10 * 10 ^ p) * (k * (a + 1) ^ (k - 1)) := Nat.mul_lt_mul_of_pos_right hr_lt hpos
        _ = (k * 10 * (a + 1) ^ (k - 1)) * 10 ^ p := by ring
        _ ≤ 10 ^ g0 * 10 ^ p := Nat.mul_le_mul_right (10 ^ p) hbound
        _ ≤ 10 ^ g * 10 ^ p := Nat.mul_le_mul_right (10 ^ p) (Nat.pow_le_pow_right (by decide) hg0)
        _ = 10 ^ (p + g) := by rw [pow_add, mul_comm]
    exact ⟨k, hk14, prefix_hit (K := k) hk0 le_rfl hr_pg hgap h7⟩
  interval_cases a
  · simp [aNeed] at hlt100
  · simp [aNeed] at hlt100
  · exact gap_of 3 3 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 10 9 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 7 7 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 5 6 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 1 1 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 5 6 (by decide) (by decide) (by decide) hg (by decide) (by decide)
  · exact gap_of 3 4 (by decide) (by decide) (by decide) hg (by decide) (by decide)

lemma pow_linear_mod (u v k : ℕ) (hk : 0 < k) :
    (u + v) ^ k ≡ v ^ k + k * v ^ (k - 1) * u [MOD u ^ 2] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction t with
  | zero => simp [Nat.ModEq, add_comm]
  | succ t ih =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    have hmul : (u + v) ^ (t + 1 + 1) = (u + v) * (u + v) ^ (t + 1) := pow_succ' _ _
    rw [hmul]
    have hstep := ih.mul_left (u + v)
    have hexp : (u + v) * (v ^ (t + 1) + (t + 1) * v ^ t * u) =
        v ^ (t + 1 + 1) + (t + 1 + 1) * v ^ (t + 1) * u + (t + 1) * v ^ t * u ^ 2 := by ring
    rw [hexp] at hstep
    have hkill : v ^ (t + 1 + 1) + (t + 1 + 1) * v ^ (t + 1) * u + (t + 1) * v ^ t * u ^ 2 ≡
        v ^ (t + 1 + 1) + (t + 1 + 1) * v ^ (t + 1) * u [MOD u ^ 2] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hstep.trans hkill

lemma bot_linear_hit {a b c p g k : ℕ} (hk0 : 0 < k) (hk14 : k ≤ 14)
    (hck : c ^ k < 10 ^ p) (hv : k * c ^ (k - 1) * b < 10 ^ (min p g))
    (h7 : 7 ∈ Nat.digits 10 (k * c ^ (k - 1) * b)) :
    ∃ k' : ℕ, k' ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k') := by
  let d := min p g
  let N := 10 ^ (p + d)
  have hd_le_p : d ≤ p := min_le_left p g
  have hd_le_g : d ≤ g := min_le_right p g
  have hm_mod : a * 10 ^ (p + g) + b * 10 ^ p + c ≡ b * 10 ^ p + c [MOD N] := by
    have hdiv : N ∣ 10 ^ (p + g) := Nat.pow_dvd_pow 10 (by omega)
    rcases hdiv with ⟨q, hq⟩
    have he : a * 10 ^ (p + g) + b * 10 ^ p + c = (b * 10 ^ p + c) + N * (a * q) := by
      rw [hq]; ring
    rw [he, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hpow1 := hm_mod.pow k
  have hlin := pow_linear_mod (b * 10 ^ p) c k hk0
  have hdiv2 : N ∣ (b * 10 ^ p) ^ 2 := by
    have h1 : N ∣ (10 ^ p) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow 10 (by omega)
    have h2 : (10 ^ p) ^ 2 ∣ (b * 10 ^ p) ^ 2 := by
      rw [mul_pow]; exact dvd_mul_left _ _
    exact h1.trans h2
  have hpow2 : (b * 10 ^ p + c) ^ k ≡ c ^ k + (k * c ^ (k - 1) * b) * 10 ^ p [MOD N] := by
    have := hlin.of_dvd hdiv2
    simpa [mul_assoc] using this
  have htot := hpow1.trans hpow2
  have hlt : c ^ k + (k * c ^ (k - 1) * b) * 10 ^ p < N := by
    have h1 : c ^ k + (k * c ^ (k - 1) * b) * 10 ^ p < 10 ^ p + (k * c ^ (k - 1) * b) * 10 ^ p :=
      Nat.add_lt_add_right hck _
    have h2 : 10 ^ p + (k * c ^ (k - 1) * b) * 10 ^ p = (k * c ^ (k - 1) * b + 1) * 10 ^ p := by ring
    have h3 : (k * c ^ (k - 1) * b + 1) * 10 ^ p ≤ 10 ^ d * 10 ^ p :=
      Nat.mul_le_mul_right _ hv
    have h4 : 10 ^ d * 10 ^ p = N := by dsimp [N]; rw [pow_add, mul_comm]
    omega
  have hmod_eq : (a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k % N =
      c ^ k + (k * c ^ (k - 1) * b) * 10 ^ p := by
    rw [htot, Nat.mod_eq_of_lt hlt]
  refine ⟨k, hk14, ?_⟩
  have hsplit := Nat.mod_add_div ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) N
  rw [hmod_eq] at hsplit
  rw [← hsplit]
  refine (append_block hlt).mpr (Or.inl ?_)
  rw [mul_comm (k * c ^ (k - 1) * b)]
  exact (append_block hck).mpr (Or.inr h7)

lemma botLin_cert : ∀ b c : Fin 9,
    let bv := b.val + 1
    let cv := c.val + 1
    let p0 := botLinP bv cv
    let m0 := botLinM bv cv
    let k := botLinK bv cv
    p0 < 100 →
      0 < k ∧ k ≤ 14 ∧ cv ^ k < 10 ^ p0 ∧ k * cv ^ (k - 1) * bv < 10 ^ m0 ∧
        7 ∈ Nat.digits 10 (k * cv ^ (k - 1) * bv) := by
  decide +kernel

lemma rule3_hit (a b c p g : ℕ) (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hlt100 : botLinP b c < 100) (hp : p ≥ botLinP b c) (hm : min p g ≥ botLinM b c) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
  obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
  let bi : Fin 9 := ⟨b - 1, by omega⟩
  let ci : Fin 9 := ⟨c - 1, by omega⟩
  have hbi : bi.val + 1 = b := by dsimp [bi]; omega
  have hci : ci.val + 1 = c := by dsimp [ci]; omega
  have hcert := botLin_cert bi ci
  dsimp only at hcert
  rw [hbi, hci] at hcert
  obtain ⟨hk0, hk14, hck, hv, h7⟩ := hcert hlt100
  exact bot_linear_hit hk0 hk14
    (lt_of_lt_of_le hck (Nat.pow_le_pow_right (by decide) hp))
    (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hm)) h7

lemma o1Pruned_hit (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hp : 0 < p) (hg : 0 < g)
    (hpr : o1Pruned a b c p g = true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  unfold o1Pruned at hpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpr
  rcases hpr with (((((h1 | h2) | h3) | ⟨h4a, h4b⟩) | ⟨h5a, h5b⟩) | ⟨⟨h6a, h6b⟩, h7⟩)
  · exact seven_of_eq_seven a b c p g ha hb hc hp hg (Or.inl h1)
  · exact seven_of_eq_seven a b c p g ha hb hc hp hg (Or.inr (Or.inl h2))
  · exact seven_of_eq_seven a b c p g ha hb hc hp hg (Or.inr (Or.inr h3))
  · exact rule1_hit a b c p g hc h4a h4b
  · exact rule2_hit a b c p g ha hb hc hp h5a h5b
  · exact rule3_hit a b c p g hb hc h6a h6b h7

lemma power_quad_bound (A r t : ℕ) :
    (A + r) ^ (t + 2) ≤ A ^ (t + 2) + (t + 2) * A ^ (t + 1) * r +
      (t + 2) * (t + 1) * r ^ 2 * (A + r) ^ t := by
  induction t with
  | zero =>
    have : (A + r) ^ 2 = A ^ 2 + 2 * A * r + r ^ 2 := by ring
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one]
    omega
  | succ t ih =>
    have h1 := power_increment A r (t + 1)
    calc (A + r) ^ (t + 3)
        = (A + r) ^ (t + 2) * A + r * (A + r) ^ (t + 2) := by ring
      _ ≤ (A ^ (t + 2) + (t + 2) * A ^ (t + 1) * r +
            (t + 2) * (t + 1) * r ^ 2 * (A + r) ^ t) * A +
          r * (A ^ (t + 2) + (t + 2) * r * (A + r) ^ (t + 1)) := by gcongr
      _ = A ^ (t + 3) + (t + 3) * A ^ (t + 2) * r +
          (t + 2) * (t + 1) * r ^ 2 * (A + r) ^ t * A +
          (t + 2) * r ^ 2 * (A + r) ^ (t + 1) := by ring
      _ ≤ A ^ (t + 3) + (t + 3) * A ^ (t + 2) * r +
          (t + 2) * (t + 1) * r ^ 2 * (A + r) ^ t * (A + r) +
          (t + 2) * r ^ 2 * (A + r) ^ (t + 1) := by gcongr; omega
      _ = A ^ (t + 3) + (t + 3) * A ^ (t + 2) * r +
          (t + 2) * (t + 2) * r ^ 2 * (A + r) ^ (t + 1) := by ring
      _ ≤ A ^ (t + 3) + (t + 3) * A ^ (t + 2) * r +
          (t + 3) * (t + 2) * r ^ 2 * (A + r) ^ (t + 1) := by gcongr; omega

lemma hit_221 (p g : ℕ) (hp : 10 ≤ p) (hg : 10 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2 * 10 ^ (p + g) + 2 * 10 ^ p + 1) ^ k) := by
  refine ⟨14, le_rfl, ?_⟩
  let A := 2 * 10 ^ (p + g)
  let r := 2 * 10 ^ p + 1
  let D := 10 ^ (14 * p + 13 * g)
  have hm : 2 * 10 ^ (p + g) + 2 * 10 ^ p + 1 = A + r := by dsimp [A, r]; ring
  rw [hm]
  have hA14 : A ^ 14 = 16384 * 10 ^ g * D := by
    dsimp [A, D]
    rw [mul_pow, ← pow_mul]
    have hpow : (p + g) * 14 = g + (14 * p + 13 * g) := by omega
    rw [hpow, pow_add]; ring
  have hA13 : 14 * A ^ 13 * (2 * 10 ^ p) = 229376 * D := by
    dsimp [A, D]
    rw [mul_pow, ← pow_mul]
    have hpow : (p + g) * 13 + p = 14 * p + 13 * g := by omega
    calc 14 * (2 ^ 13 * 10 ^ ((p + g) * 13)) * (2 * 10 ^ p)
        = 229376 * (10 ^ ((p + g) * 13) * 10 ^ p) := by ring
      _ = 229376 * 10 ^ ((p + g) * 13 + p) := by rw [← pow_add]
      _ = 229376 * 10 ^ (14 * p + 13 * g) := by rw [hpow]
  have hlo : (16384 * 10 ^ g + 229376) * D ≤ (A + r) ^ 14 := by
    have h1 : A ^ 14 + 14 * A ^ 13 * r ≤ (A + r) ^ 14 := by
      rw [add_pow]
      have hsub : ({13, 14} : Finset ℕ) ⊆ Finset.range 15 := by decide
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => A ^ i * r ^ (14 - i) * (14).choose i)
      simp only [Finset.sum_pair (by decide : (13 : ℕ) ≠ 14)] at hle
      have h13 : A ^ 13 * r ^ (14 - 13) * (14).choose 13 = 14 * A ^ 13 * r := by
        have hc : (14).choose 13 = 14 := by decide
        rw [hc]; simp; ring
      have h14 : A ^ 14 * r ^ (14 - 14) * (14).choose 14 = A ^ 14 := by
        have hc : (14).choose 14 = 1 := by decide
        rw [hc]; simp
      rw [h13, h14] at hle
      linarith
    have h2 : 14 * A ^ 13 * (2 * 10 ^ p) ≤ 14 * A ^ 13 * r := by
      dsimp [r]; gcongr; omega
    linarith [hA14, hA13]
  have hhi : (A + r) ^ 14 < (16384 * 10 ^ g + 229376 + 1) * D := by
    have hq : (A + r) ^ 14 ≤ A ^ 14 + 14 * A ^ 13 * r + 14 * 13 * r ^ 2 * (A + r) ^ 12 :=
      power_quad_bound A r 12
    have h10p : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
    have h10g : 10 ^ 10 ≤ 10 ^ g := Nat.pow_le_pow_right (by decide) hg
    have hr_le : r ≤ 3 * 10 ^ p := by dsimp [r]; omega
    have hAr_le : A + r ≤ 3 * 10 ^ (p + g) := by
      dsimp [A, r]
      have : 2 * 10 ^ p + 1 ≤ 10 ^ (p + g) := by
        rw [pow_add]
        have : 3 * 10 ^ p ≤ 10 ^ p * 10 ^ g := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (10 ^ p) (by omega)
        omega
      omega
    have herr1 : 2 * (14 * A ^ 13 * 1) < D := by
      have h1 : 14 * A ^ 13 * 1 = 114688 * 10 ^ (13 * p + 13 * g) := by
        dsimp [A]; rw [mul_pow, ← pow_mul]
        have he : (p + g) * 13 = 13 * p + 13 * g := by omega
        rw [he]; ring
      have h2 : D = 10 ^ p * 10 ^ (13 * p + 13 * g) := by
        dsimp [D]; rw [← pow_add]; congr 1; omega
      rw [h1, h2]
      have h3 : 2 * 114688 < 10 ^ p := by omega
      calc 2 * (114688 * 10 ^ (13 * p + 13 * g))
          = (2 * 114688) * 10 ^ (13 * p + 13 * g) := by ring
        _ < 10 ^ p * 10 ^ (13 * p + 13 * g) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    have herr2 : 2 * (14 * 13 * r ^ 2 * (A + r) ^ 12) < D := by
      have h1 : 14 * 13 * r ^ 2 * (A + r) ^ 12 ≤
          14 * 13 * (3 * 10 ^ p) ^ 2 * (3 * 10 ^ (p + g)) ^ 12 := by gcongr
      have h2 : 14 * 13 * (3 * 10 ^ p) ^ 2 * (3 * 10 ^ (p + g)) ^ 12 =
          870500358 * 10 ^ (14 * p + 12 * g) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have he : p * 2 + (p + g) * 12 = 14 * p + 12 * g := by omega
        calc 14 * 13 * (3 ^ 2 * 10 ^ (p * 2)) * (3 ^ 12 * 10 ^ ((p + g) * 12))
            = (14 * 13 * 3 ^ 2 * 3 ^ 12) * (10 ^ (p * 2) * 10 ^ ((p + g) * 12)) := by ring
          _ = 870500358 * 10 ^ (p * 2 + (p + g) * 12) := by rw [← pow_add]; norm_num
          _ = 870500358 * 10 ^ (14 * p + 12 * g) := by rw [he]
      have h3 : D = 10 ^ g * 10 ^ (14 * p + 12 * g) := by
        dsimp [D]; rw [← pow_add]; congr 1; omega
      have h4 : 2 * 870500358 < 10 ^ g := by omega
      have h5 : 2 * (870500358 * 10 ^ (14 * p + 12 * g)) < 10 ^ g * 10 ^ (14 * p + 12 * g) := by
        calc 2 * (870500358 * 10 ^ (14 * p + 12 * g))
            = (2 * 870500358) * 10 ^ (14 * p + 12 * g) := by ring
          _ < 10 ^ g * 10 ^ (14 * p + 12 * g) := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
      rw [h3]
      omega
    have hsplit : 14 * A ^ 13 * r = 229376 * D + 14 * A ^ 13 * 1 := by
      dsimp [r]; rw [mul_add, hA13]
    have hrhs : (16384 * 10 ^ g + 229376 + 1) * D = 16384 * 10 ^ g * D + 229376 * D + D := by ring
    rw [hrhs]
    omega
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdiv : (A + r) ^ 14 / D = 16384 * 10 ^ g + 229376 := by
    have h1 := (Nat.le_div_iff_mul_le hD_pos).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hD_pos).mpr hhi
    omega
  have hsp := Nat.mod_add_div ((A + r) ^ 14) D
  rw [hdiv] at hsp
  rw [← hsp]
  refine (append_block (Nat.mod_lt _ hD_pos)).mpr (Or.inr ?_)
  have hlt229 : 229376 < 10 ^ g :=
    lt_of_lt_of_le (by decide : 229376 < 10 ^ 10) (Nat.pow_le_pow_right (by decide) hg)
  rw [add_comm, mul_comm 16384]
  exact (append_block hlt229).mpr (Or.inl (by decide))

lemma hit_241 (p g : ℕ) (hp : 10 ≤ p) (hg : 10 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2 * 10 ^ (p + g) + 4 * 10 ^ p + 1) ^ k) := by
  refine ⟨6, by decide, ?_⟩
  let A := 2 * 10 ^ (p + g)
  let r := 4 * 10 ^ p + 1
  let D := 10 ^ (6 * p + 5 * g)
  have hm : 2 * 10 ^ (p + g) + 4 * 10 ^ p + 1 = A + r := by dsimp [A, r]; ring
  rw [hm]
  have hA6 : A ^ 6 = 64 * 10 ^ g * D := by
    dsimp [A, D]
    rw [mul_pow, ← pow_mul]
    have hpow : (p + g) * 6 = g + (6 * p + 5 * g) := by omega
    rw [hpow, pow_add]; ring
  have hA5 : 6 * A ^ 5 * (4 * 10 ^ p) = 768 * D := by
    dsimp [A, D]
    rw [mul_pow, ← pow_mul]
    have hpow : (p + g) * 5 + p = 6 * p + 5 * g := by omega
    calc 6 * (2 ^ 5 * 10 ^ ((p + g) * 5)) * (4 * 10 ^ p)
        = 768 * (10 ^ ((p + g) * 5) * 10 ^ p) := by ring
      _ = 768 * 10 ^ ((p + g) * 5 + p) := by rw [← pow_add]
      _ = 768 * 10 ^ (6 * p + 5 * g) := by rw [hpow]
  have hlo : (64 * 10 ^ g + 768) * D ≤ (A + r) ^ 6 := by
    have h1 : A ^ 6 + 6 * A ^ 5 * r ≤ (A + r) ^ 6 := by
      rw [add_pow]
      have hsub : ({5, 6} : Finset ℕ) ⊆ Finset.range 7 := by decide
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => A ^ i * r ^ (6 - i) * (6).choose i)
      simp only [Finset.sum_pair (by decide : (5 : ℕ) ≠ 6)] at hle
      have h5 : A ^ 5 * r ^ (6 - 5) * (6).choose 5 = 6 * A ^ 5 * r := by
        have hc : (6).choose 5 = 6 := by decide
        rw [hc]; simp; ring
      have h6 : A ^ 6 * r ^ (6 - 6) * (6).choose 6 = A ^ 6 := by
        have hc : (6).choose 6 = 1 := by decide
        rw [hc]; simp
      rw [h5, h6] at hle
      linarith
    have h2 : 6 * A ^ 5 * (4 * 10 ^ p) ≤ 6 * A ^ 5 * r := by
      dsimp [r]; gcongr; omega
    linarith [hA6, hA5]
  have hhi : (A + r) ^ 6 < (64 * 10 ^ g + 768 + 1) * D := by
    have hq : (A + r) ^ 6 ≤ A ^ 6 + 6 * A ^ 5 * r + 6 * 5 * r ^ 2 * (A + r) ^ 4 :=
      power_quad_bound A r 4
    have h10p : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
    have h10g : 10 ^ 10 ≤ 10 ^ g := Nat.pow_le_pow_right (by decide) hg
    have hr_le : r ≤ 5 * 10 ^ p := by dsimp [r]; omega
    have hAr_le : A + r ≤ 3 * 10 ^ (p + g) := by
      dsimp [A, r]
      have : 4 * 10 ^ p + 1 ≤ 10 ^ (p + g) := by
        rw [pow_add]
        have : 5 * 10 ^ p ≤ 10 ^ p * 10 ^ g := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (10 ^ p) (by omega)
        omega
      omega
    have herr1 : 2 * (6 * A ^ 5 * 1) < D := by
      have h1 : 6 * A ^ 5 * 1 = 192 * 10 ^ (5 * p + 5 * g) := by
        dsimp [A]; rw [mul_pow, ← pow_mul]
        have he : (p + g) * 5 = 5 * p + 5 * g := by omega
        rw [he]; ring
      have h2 : D = 10 ^ p * 10 ^ (5 * p + 5 * g) := by
        dsimp [D]; rw [← pow_add]; congr 1; omega
      rw [h1, h2]
      have h3 : 2 * 192 < 10 ^ p := by omega
      calc 2 * (192 * 10 ^ (5 * p + 5 * g))
          = (2 * 192) * 10 ^ (5 * p + 5 * g) := by ring
        _ < 10 ^ p * 10 ^ (5 * p + 5 * g) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    have herr2 : 2 * (6 * 5 * r ^ 2 * (A + r) ^ 4) < D := by
      have h1 : 6 * 5 * r ^ 2 * (A + r) ^ 4 ≤
          6 * 5 * (5 * 10 ^ p) ^ 2 * (3 * 10 ^ (p + g)) ^ 4 := by gcongr
      have h2 : 6 * 5 * (5 * 10 ^ p) ^ 2 * (3 * 10 ^ (p + g)) ^ 4 =
          60750 * 10 ^ (6 * p + 4 * g) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have he : p * 2 + (p + g) * 4 = 6 * p + 4 * g := by omega
        calc 6 * 5 * (5 ^ 2 * 10 ^ (p * 2)) * (3 ^ 4 * 10 ^ ((p + g) * 4))
            = (6 * 5 * 5 ^ 2 * 3 ^ 4) * (10 ^ (p * 2) * 10 ^ ((p + g) * 4)) := by ring
          _ = 60750 * 10 ^ (p * 2 + (p + g) * 4) := by rw [← pow_add]; norm_num
          _ = 60750 * 10 ^ (6 * p + 4 * g) := by rw [he]
      have h3 : D = 10 ^ g * 10 ^ (6 * p + 4 * g) := by
        dsimp [D]; rw [← pow_add]; congr 1; omega
      have h4 : 2 * 60750 < 10 ^ g := by omega
      have h5 : 2 * (60750 * 10 ^ (6 * p + 4 * g)) < 10 ^ g * 10 ^ (6 * p + 4 * g) := by
        calc 2 * (60750 * 10 ^ (6 * p + 4 * g))
            = (2 * 60750) * 10 ^ (6 * p + 4 * g) := by ring
          _ < 10 ^ g * 10 ^ (6 * p + 4 * g) := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
      rw [h3]
      omega
    have hsplit : 6 * A ^ 5 * r = 768 * D + 6 * A ^ 5 * 1 := by
      dsimp [r]; rw [mul_add, hA5]
    have hrhs : (64 * 10 ^ g + 768 + 1) * D = 64 * 10 ^ g * D + 768 * D + D := by ring
    rw [hrhs]
    omega
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdiv : (A + r) ^ 6 / D = 64 * 10 ^ g + 768 := by
    have h1 := (Nat.le_div_iff_mul_le hD_pos).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hD_pos).mpr hhi
    omega
  have hsp := Nat.mod_add_div ((A + r) ^ 6) D
  rw [hdiv] at hsp
  rw [← hsp]
  refine (append_block (Nat.mod_lt _ hD_pos)).mpr (Or.inr ?_)
  have hlt768 : 768 < 10 ^ g :=
    lt_of_lt_of_le (by decide : 768 < 10 ^ 10) (Nat.pow_le_pow_right (by decide) hg)
  rw [add_comm, mul_comm 64]
  exact (append_block hlt768).mpr (Or.inl (by decide))

lemma cong_1b1 (b p g k : ℕ) (hp : 10 ≤ p) (hg : 10 ≤ g) (hk : 0 < k) :
    (10 ^ (p + g) + b * 10 ^ p + 1) ^ k ≡
      (b * 10 ^ p + 1) ^ k + k * 10 ^ (p + g) [MOD 10 ^ (p + g + 10)] := by
  let U := 10 ^ (p + g)
  let B := b * 10 ^ p + 1
  have hm : 10 ^ (p + g) + b * 10 ^ p + 1 = U + B := by dsimp [U, B]; ring
  rw [hm]
  have h1 := pow_linear_mod U B k hk
  have hdvd1 : 10 ^ (p + g + 10) ∣ U ^ 2 := by
    dsimp [U]; rw [← pow_mul]; exact Nat.pow_dvd_pow 10 (by omega)
  have h2 := h1.of_dvd hdvd1
  have hB1 : B ≡ 1 [MOD 10 ^ p] := by
    dsimp [B]; rw [Nat.ModEq, add_comm, mul_comm b, Nat.add_mul_mod_self_left]
  have hBp : B ^ (k - 1) ≡ 1 [MOD 10 ^ p] := by
    simpa using hB1.pow (k - 1)
  have hB10 : B ^ (k - 1) ≡ 1 [MOD 10 ^ 10] := hBp.of_dvd (Nat.pow_dvd_pow 10 hp)
  have hmul : k * B ^ (k - 1) * U ≡ k * 1 * U [MOD 10 ^ (p + g + 10)] := by
    have ha := hB10.mul_left k
    have hb := ha.mul_right' U
    have hmod_eq : 10 ^ 10 * U = 10 ^ (p + g + 10) := by
      dsimp only [U]; rw [← pow_add]; congr 1; omega
    rwa [hmod_eq] at hb
  have h3 := (Nat.ModEq.refl (B ^ k)).add hmul
  simpa [mul_one] using h2.trans h3

lemma hit_121_gp1 (p : ℕ) (hp : 10 ≤ p) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10 ^ (p + (p + 1)) + 2 * 10 ^ p + 1) ^ k) := by
  refine ⟨4, by decide, ?_⟩
  let X := 10 ^ p
  have hm : 10 ^ (p + (p + 1)) + 2 * 10 ^ p + 1 = 10 * X ^ 2 + 2 * X + 1 := by
    dsimp [X]
    have h1 : 10 ^ (p + (p + 1)) = 10 * (10 ^ p) ^ 2 := by
      rw [← pow_mul]
      calc 10 ^ (p + (p + 1)) = 10 ^ (1 + p * 2) := by congr 1; omega
        _ = 10 * 10 ^ (p * 2) := by rw [pow_add, pow_one]
    rw [h1]
  rw [hm]
  let c121 : ℕ → ℕ
    | 0 => 1 | 1 => 8 | 2 => 64 | 3 => 272 | 4 => 1096
    | 5 => 2720 | 6 => 6400 | 7 => 8000 | 8 => 10000 | _ => 0
  have hexp : (10 * X ^ 2 + 2 * X + 1) ^ 4 =
      ∑ i ∈ Finset.range 9, c121 i * X ^ i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c121]
    ring
  rw [hexp]
  have hbound : ∀ i < 9, c121 i < 10 ^ p := by
    intro i hi
    have h10 : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
    have hlt : c121 i < 10 ^ 10 := by interval_cases i <;> decide
    exact lt_of_lt_of_le hlt h10
  exact (digit_in_sum p _ 9 hbound).2.mpr ⟨3, by decide, by decide⟩

lemma hit_141_4p3 (p : ℕ) (hp : 10 ≤ p) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10 ^ (p + (4 * p + 3)) + 4 * 10 ^ p + 1) ^ k) := by
  refine ⟨7, by decide, ?_⟩
  let X := 10 ^ p
  have hm : 10 ^ (p + (4 * p + 3)) + 4 * 10 ^ p + 1 = 1000 * X ^ 5 + 4 * X + 1 := by
    dsimp [X]
    have h1 : 10 ^ (p + (4 * p + 3)) = 1000 * (10 ^ p) ^ 5 := by
      rw [← pow_mul]
      calc 10 ^ (p + (4 * p + 3)) = 10 ^ (3 + p * 5) := by congr 1; omega
        _ = 1000 * 10 ^ (p * 5) := by rw [pow_add]; norm_num
    rw [h1]
  rw [hm]
  let c141 : ℕ → ℕ
    | 0 => 1 | 1 => 28 | 2 => 336 | 3 => 2240
    | 4 => 8960 | 5 => 28504 | 6 => 196672 | _ => 0
  let low := ∑ i ∈ Finset.range 7, c141 i * X ^ i
  have hbound : ∀ i < 7, c141 i < 10 ^ p := by
    intro i hi
    have h10 : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
    have hlt : c141 i < 10 ^ 10 := by interval_cases i <;> decide
    exact lt_of_lt_of_le hlt h10
  have hlow_lt : low < X ^ 7 := (digit_in_sum p _ 7 hbound).1
  have hlow_7 : 7 ∈ Nat.digits 10 low := (digit_in_sum p _ 7 hbound).2.mpr ⟨6, by decide, by decide⟩
  have hmod : (1000 * X ^ 5 + 4 * X + 1) ^ 7 % X ^ 7 = low := by
    have hq : (1000 * X ^ 5 + 4 * X + 1) ^ 7 = low + X ^ 7 * (1696384 + 8960000 * X + 26880000 * X ^ 2 + 64008000 * X ^ 3 + 448672000 * X ^ 4 + 3360000000 * X ^ 5 + 13440000000 * X ^ 6 + 26880000000 * X ^ 7 + 56504000000 * X ^ 8 + 560000000000 * X ^ 9 + 3360000000000 * X ^ 10 + 8960000000000 * X ^ 11 + 8960000000000 * X ^ 12 + 35000000000000 * X ^ 13 + 420000000000000 * X ^ 14 + 1680000000000000 * X ^ 15 + 2240000000000000 * X ^ 16 + 21000000000000000 * X ^ 18 + 168000000000000000 * X ^ 19 + 336000000000000000 * X ^ 20 + 7000000000000000000 * X ^ 23 + 28000000000000000000 * X ^ 24 + 1000000000000000000000 * X ^ 28) := by
      dsimp only [low]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c141]
      ring
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
  have hsp := Nat.mod_add_div ((1000 * X ^ 5 + 4 * X + 1) ^ 7) (X ^ 7)
  rw [hmod] at hsp
  rw [← hsp]
  have hX7 : X ^ 7 = 10 ^ (p * 7) := by dsimp [X]; rw [← pow_mul]
  rw [hX7] at hlow_lt ⊢
  exact (append_block hlow_lt).mpr (Or.inl hlow_7)

lemma binom_split_at (b p k j : ℕ) (hjk : j ≤ k) :
    (b * 10 ^ p + 1) ^ k =
      (∑ t ∈ Finset.range j, (k.choose t * b ^ t) * (10 ^ p) ^ t) +
      (k.choose j * b ^ j) * (10 ^ p) ^ j +
      (10 ^ p) ^ (j + 1) *
        (∑ t ∈ Finset.range (k - j), (k.choose (j + 1 + t) * b ^ (j + 1 + t)) * (10 ^ p) ^ t) := by
  rw [binomial_blocks]
  have hk1 : k + 1 = (j + 1) + (k - j) := by omega
  rw [hk1, Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro t _; simp
    · simp
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [one_pow, mul_one]
    rw [pow_add]
    ring

lemma collision_cert : ∀ bi : Fin 2, ∀ ji : Fin 6, ∀ r : Fin 6,
    let b := if bi.val = 0 then 2 else 4
    let j := ji.val + 2
    (b = 2 ∧ j = 2 ∧ r.val = 1) ∨ (b = 4 ∧ j = 5 ∧ r.val = 3) ∨
    ∃ ki : Fin 15,
      let k := ki.val
      j ≤ k ∧ 0 < k ∧ k ≤ 14 ∧
      (∀ t : Fin j, k.choose t.val * b ^ t.val < 10 ^ 10) ∧
      k.choose j * b ^ j + k * 10 ^ r.val < 10 ^ 10 ∧
      7 ∈ Nat.digits 10 (k.choose j * b ^ j + k * 10 ^ r.val) := by
  decide +kernel

lemma hit_1b1 (b p g : ℕ) (hb : b = 2 ∨ b = 4) (hp : 10 ≤ p) (hg : 10 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  by_cases hbig : 7 * p + 6 ≤ p + g
  · refine ⟨7, by decide, ?_⟩
    have hcoeff : ∀ t < 8, ((7).choose t * b ^ t * 1 ^ (7 - t)) < 10 ^ p := by
      intro t ht
      have h10 : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
      have hlt : (7).choose t * b ^ t * 1 ^ (7 - t) < 10 ^ 10 := by
        rcases hb with rfl | rfl <;> (interval_cases t <;> decide)
      exact lt_of_lt_of_le hlt h10
    have hB7_7 : 7 ∈ Nat.digits 10 ((b * 10 ^ p + 1) ^ 7) := by
      rw [binomial_blocks]
      refine (digit_in_sum p _ 8 hcoeff).2.mpr ?_
      rcases hb with rfl | rfl
      · exact ⟨5, by decide, by decide⟩
      · exact ⟨6, by decide, by decide⟩
    have hB7_lt : (b * 10 ^ p + 1) ^ 7 < 10 ^ (p + g) := by
      have h10p : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
      have hble : b * 10 ^ p + 1 ≤ 5 * 10 ^ p := by rcases hb with rfl | rfl <;> omega
      calc (b * 10 ^ p + 1) ^ 7
          ≤ (5 * 10 ^ p) ^ 7 := Nat.pow_le_pow_left hble 7
        _ = 78125 * 10 ^ (7 * p) := by rw [mul_pow, ← pow_mul, mul_comm p 7]; ring
        _ < 10 ^ 6 * 10 ^ (7 * p) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
        _ = 10 ^ (7 * p + 6) := by rw [← pow_add, add_comm]
        _ ≤ 10 ^ (p + g) := Nat.pow_le_pow_right (by decide) hbig
    have hmod : (10 ^ (p + g) + b * 10 ^ p + 1) % 10 ^ (p + g) = b * 10 ^ p + 1 := by
      have hlt : b * 10 ^ p + 1 < 10 ^ (p + g) :=
        lt_of_le_of_lt (Nat.le_self_pow (by decide : 7 ≠ 0) _) hB7_lt
      rw [Nat.add_assoc, add_comm (10 ^ (p + g)), Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    exact suffix_hit hmod hB7_lt hB7_7
  · push Not at hbig
    let j := (p + g) / p
    let r := (p + g) % p
    have hdiv_eq : j * p + r = p + g := by
      dsimp only [j, r]; rw [mul_comm]; exact Nat.div_add_mod (p + g) p
    have hr_lt : r < p := Nat.mod_lt (p + g) (by omega)
    have hj_ge1 : 1 ≤ j := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hj_le7 : j ≤ 7 := by
      have h1 : j * p ≤ p + g := by omega
      nlinarith
    by_cases hr6 : 6 ≤ r
    · refine ⟨7, by decide, seven_at (j := p + g) ?_⟩
      have hcong := cong_1b1 b p g 7 hp hg (by decide)
      have hcong1 := hcong.of_dvd (Nat.pow_dvd_pow 10 (by omega : p + g + 1 ≤ p + g + 10))
      have hdiv_eq_mod : (10 ^ (p + g) + b * 10 ^ p + 1) ^ 7 / 10 ^ (p + g) % 10 =
          ((b * 10 ^ p + 1) ^ 7 + 7 * 10 ^ (p + g)) / 10 ^ (p + g) % 10 := by
        have h1 : ∀ x : ℕ, x / 10 ^ (p + g) % 10 = (x % 10 ^ (p + g + 1)) / 10 ^ (p + g) := by
          intro x; rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [h1, h1, hcong1]
      rw [hdiv_eq_mod]
      have hsplit := binom_split_at b p 7 j hj_le7
      let lo := (∑ t ∈ Finset.range j, ((7).choose t * b ^ t) * (10 ^ p) ^ t) +
        ((7).choose j * b ^ j) * (10 ^ p) ^ j
      let hi := ∑ t ∈ Finset.range (7 - j), ((7).choose (j + 1 + t) * b ^ (j + 1 + t)) * (10 ^ p) ^ t
      have hlo_lt : lo < 10 ^ (p + g) := by
        have hsum_lt : (∑ t ∈ Finset.range j, ((7).choose t * b ^ t) * (10 ^ p) ^ t) < (10 ^ p) ^ j := by
          refine (digit_in_sum p (fun t => (7).choose t * b ^ t) j ?_).1
          intro t ht
          have ht8 : t < 8 := by omega
          have h10 : 10 ^ 10 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide) hp
          have hlt : (7).choose t * b ^ t < 10 ^ 10 := by
            rcases hb with rfl | rfl <;> (interval_cases t <;> decide)
          exact lt_of_lt_of_le hlt h10
        have hcj_lt : (7).choose j * b ^ j + 1 ≤ 10 ^ 6 := by
          rcases hb with rfl | rfl <;> (interval_cases j <;> decide)
        have h10r : 10 ^ 6 ≤ 10 ^ r := Nat.pow_le_pow_right (by decide) hr6
        calc lo < (10 ^ p) ^ j + ((7).choose j * b ^ j) * (10 ^ p) ^ j := Nat.add_lt_add_right hsum_lt _
          _ = ((7).choose j * b ^ j + 1) * (10 ^ p) ^ j := by ring
          _ ≤ 10 ^ 6 * (10 ^ p) ^ j := Nat.mul_le_mul_right _ hcj_lt
          _ ≤ 10 ^ r * (10 ^ p) ^ j := Nat.mul_le_mul_right _ h10r
          _ = 10 ^ (p + g) := by rw [← pow_mul, ← pow_add, mul_comm p j]; congr 1; omega
      have hhi_dvd : 10 ^ (p + g + 1) ∣ (10 ^ p) ^ (j + 1) := by
        rw [← pow_mul]
        exact Nat.pow_dvd_pow 10 (by nlinarith)
      rcases hhi_dvd with ⟨q, hq⟩
      have htot : (b * 10 ^ p + 1) ^ 7 + 7 * 10 ^ (p + g) =
          lo + 10 ^ (p + g) * (7 + 10 * (q * hi)) := by
        rw [hsplit]
        change lo + (10 ^ p) ^ (j + 1) * hi + 7 * 10 ^ (p + g) = _
        rw [hq, pow_succ]
        ring
      rw [htot, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
      omega
    · have hj_ge2 : 2 ≤ j := by
        by_contra hlt
        have hj1 : j = 1 := by omega
        rw [hj1, one_mul] at hdiv_eq
        omega
      let bi : Fin 2 := if b = 2 then 0 else 1
      have hbi : (if bi.val = 0 then 2 else 4) = b := by
        rcases hb with rfl | rfl <;> simp [bi]
      let ji : Fin 6 := ⟨j - 2, by omega⟩
      have hji : ji.val + 2 = j := by dsimp [ji]; omega
      let ri : Fin 6 := ⟨r, by omega⟩
      have hcert := collision_cert bi ji ri
      dsimp only at hcert
      rw [hbi, hji] at hcert
      rcases hcert with ⟨rfl, hj2, hr1⟩ | ⟨rfl, hj5, hr3⟩ | ⟨ki, hjk, hk0, hk14, hlt_t, hval_lt, hval_7⟩
      · have hr1' : r = 1 := hr1
        have hg_eq : g = p + 1 := by rw [hj2, hr1'] at hdiv_eq; omega
        subst hg_eq
        exact hit_121_gp1 p hp
      · have hr3' : r = 3 := hr3
        have hg_eq : g = 4 * p + 3 := by rw [hj5, hr3'] at hdiv_eq; omega
        subst hg_eq
        exact hit_141_4p3 p hp
      · refine ⟨ki.val, hk14, ?_⟩
        let k := ki.val
        let val := k.choose j * b ^ j + k * 10 ^ r
        have hcong := cong_1b1 b p g k hp hg hk0
        have hjp10 : j * p + 10 ≤ p + g + 10 := by omega
        have hcong2 := hcong.of_dvd (Nat.pow_dvd_pow 10 hjp10)
        have hsplit := binom_split_at b p k j hjk
        let lo := ∑ t ∈ Finset.range j, (k.choose t * b ^ t) * (10 ^ p) ^ t
        let hi := ∑ t ∈ Finset.range (k - j), (k.choose (j + 1 + t) * b ^ (j + 1 + t)) * (10 ^ p) ^ t
        have hlo_lt : lo < (10 ^ p) ^ j := by
          refine (digit_in_sum p (fun t => k.choose t * b ^ t) j ?_).1
          intro t ht
          exact lt_of_lt_of_le (hlt_t ⟨t, ht⟩) (Nat.pow_le_pow_right (by decide) hp)
        have hhi_dvd : 10 ^ (j * p + 10) ∣ (10 ^ p) ^ (j + 1) := by
          rw [← pow_mul]
          exact Nat.pow_dvd_pow 10 (by nlinarith)
        rcases hhi_dvd with ⟨q, hq⟩
        have hpg_split : 10 ^ (p + g) = 10 ^ r * (10 ^ p) ^ j := by
          rw [← pow_mul, ← pow_add, mul_comm p j]; congr 1; omega
        have htot : (b * 10 ^ p + 1) ^ k + k * 10 ^ (p + g) =
            (lo + val * 10 ^ (j * p)) + 10 ^ (j * p + 10) * (q * hi) := by
          rw [hsplit]
          change lo + (k.choose j * b ^ j) * (10 ^ p) ^ j + (10 ^ p) ^ (j + 1) * hi +
            k * 10 ^ (p + g) = _
          rw [hpg_split, hq, ← pow_mul, mul_comm p j]
          dsimp only [val]
          ring
        have hblock_lt : lo + val * 10 ^ (j * p) < 10 ^ (j * p + 10) := by
          have hlo_lt' : lo < 10 ^ (j * p) := by rwa [← pow_mul, mul_comm p j] at hlo_lt
          calc lo + val * 10 ^ (j * p)
              < 10 ^ (j * p) + val * 10 ^ (j * p) := Nat.add_lt_add_right hlo_lt' _
            _ = (val + 1) * 10 ^ (j * p) := by ring
            _ ≤ 10 ^ 10 * 10 ^ (j * p) := Nat.mul_le_mul_right _ hval_lt
            _ = 10 ^ (j * p + 10) := by rw [← pow_add, add_comm]
        have hmod_eq : (10 ^ (p + g) + b * 10 ^ p + 1) ^ k % 10 ^ (j * p + 10) =
            lo + val * 10 ^ (j * p) := by
          rw [hcong2, htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hblock_lt]
        have hsp := Nat.mod_add_div ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) (10 ^ (j * p + 10))
        rw [hmod_eq] at hsp
        rw [← hsp]
        refine (append_block hblock_lt).mpr (Or.inl ?_)
        have hlo_lt' : lo < 10 ^ (j * p) := by rwa [← pow_mul, mul_comm p j] at hlo_lt
        rw [mul_comm val]
        exact (append_block hlo_lt').mpr (Or.inr hval_7)

lemma hit_large (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hp : 10 ≤ p) (hg : 10 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  by_cases hpr : o1Pruned a b c p g = true
  · exact o1Pruned_hit a b c p g ha hb hc (by omega) (by omega) hpr
  · obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have hnot : ¬ (a = 7 ∨ b = 7 ∨ c = 7 ∨ (cNeed c < 100 ∧ p ≥ cNeed c) ∨
        (aNeed a < 100 ∧ g ≥ aNeed a) ∨
        ((botLinP b c < 100 ∧ p ≥ botLinP b c) ∧ min p g ≥ botLinM b c)) := by
      intro h
      apply hpr
      unfold o1Pruned
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases h with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h6
    have ha12 : a = 1 ∨ a = 2 := by
      interval_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals exfalso; apply hnot; right; right; right; right; left; simp [aNeed]; omega
    have hc12 : c = 1 ∨ c = 2 := by
      interval_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals exfalso; apply hnot; right; right; right; left; simp [cNeed]; omega
    have hbc : (b = 2 ∧ c = 1) ∨ (b = 4 ∧ c = 1) := by
      rcases hc12 with rfl | rfl
      · interval_cases b
        · exfalso; apply hnot; right; right; right; right; right; simp [botLinP, botLinM]; omega
        · exact Or.inl ⟨rfl, rfl⟩
        · exfalso; apply hnot; right; right; right; right; right; simp [botLinP, botLinM]; omega
        · exact Or.inr ⟨rfl, rfl⟩
        all_goals exfalso; apply hnot; right; right; right; right; right; simp [botLinP, botLinM]; omega
      · interval_cases b <;> (exfalso; apply hnot; right; right; right; right; right; simp [botLinP, botLinM]; omega)
    rcases ha12 with rfl | rfl
    · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hit_1b1 2 p g (Or.inl rfl) hp hg
      · simpa using hit_1b1 4 p g (Or.inr rfl) hp hg
    · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hit_221 p g hp hg
      · exact hit_241 p g hp hg

-- Packed-Nat certificate checkers and their soundness lemmas

-- 1. Box checker: p in 1..9, g in 1..9
def checkBoxG (a b c p : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | g + 1, acc =>
    if o1Pruned a b c p (g + 1) then checkBoxG a b c p g acc
    else if ((a * 10 ^ (p + (g + 1)) + b * 10 ^ p + c) ^ ((acc % 1024) % 8) /
        10 ^ ((acc % 1024) / 8)) % 10 == 7 then checkBoxG a b c p g (acc / 1024)
    else (false, 0)

def checkBoxP (a b c : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | p + 1, acc =>
    let res := checkBoxG a b c (p + 1) 9 acc
    if res.1 then checkBoxP a b c p res.2 else (false, 0)

def checkBoxC (a b : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | c + 1, acc =>
    let res := checkBoxP a b (c + 1) 9 acc
    if res.1 then checkBoxC a b c res.2 else (false, 0)

def checkBoxAB (a b acc : ℕ) : Bool := (checkBoxC a b 9 acc).1

lemma checkBoxG_sound (a b c p n acc : ℕ) (hok : (checkBoxG a b c p n acc).1 = true)
    (g : ℕ) (hg1 : 1 ≤ g) (hgn : g ≤ n) (hnp : o1Pruned a b c p g ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkBoxG at hok
    by_cases hpr : o1Pruned a b c p (n + 1) = true
    · rw [if_pos hpr] at hok
      have hlt : g ≤ n := by
        rcases Nat.eq_or_lt_of_le hgn with rfl | hlt
        · exact (hnp hpr).elim
        · omega
      exact ih acc hok hlt
    · rw [if_neg hpr] at hok
      split at hok
      · rename_i hdig
        rcases Nat.eq_or_lt_of_le hgn with rfl | hlt
        · refine ⟨(acc % 1024) % 8, by omega, seven_at (j := (acc % 1024) / 8) ?_⟩
          exact beq_iff_eq.mp hdig
        · exact ih (acc / 1024) hok (by omega)
      · simp at hok

lemma checkBoxP_sound (a b c n acc : ℕ) (hok : (checkBoxP a b c n acc).1 = true)
    (p g : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hg1 : 1 ≤ g) (hg9 : g ≤ 9)
    (hnp : o1Pruned a b c p g ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkBoxP at hok
    dsimp only at hok
    split at hok
    · rename_i hgok
      rcases Nat.eq_or_lt_of_le hpn with rfl | hlt
      · exact checkBoxG_sound a b c (n + 1) 9 acc hgok g hg1 hg9 hnp
      · exact ih (checkBoxG a b c (n + 1) 9 acc).2 hok (by omega)
    · simp at hok

lemma checkBoxC_sound (a b n acc : ℕ) (hok : (checkBoxC a b n acc).1 = true)
    (c p g : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) (hp1 : 1 ≤ p) (hp9 : p ≤ 9)
    (hg1 : 1 ≤ g) (hg9 : g ≤ 9) (hnp : o1Pruned a b c p g ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkBoxC at hok
    dsimp only at hok
    split at hok
    · rename_i hpok
      rcases Nat.eq_or_lt_of_le hcn with rfl | hlt
      · exact checkBoxP_sound a b (n + 1) 9 acc hpok p g hp1 hp9 hg1 hg9 hnp
      · exact ih (checkBoxP a b (n + 1) 9 acc).2 hok (by omega)
    · simp at hok

-- 2. Sp checker: a in {1,2}, b,c,p in 1..9, g >= 10
def checkSpLoop (a b c p B k5 : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, g, acc => (B ^ k5 < 10 ^ (p + g), acc)
  | rem + 1, g, acc =>
    if B ^ k5 < 10 ^ (p + g) then (true, acc)
    else
      let w := acc % 4096
      let k := w % 8
      let j := w / 8
      let m := a * 10 ^ (p + g) + B
      if (m ^ k / 10 ^ j) % 10 == 7 then checkSpLoop a b c p B k5 rem (g + 1) (acc / 4096)
      else (false, 0)

def checkSpP (a b c : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | p + 1, acc =>
    let p1 := p + 1
    if o1Pruned a b c p1 10 then checkSpP a b c p acc
    else
      let B := b * 10 ^ p1 + c
      let w0 := acc % 4096
      let k5 := w0 % 8 + 1
      let j5 := w0 / 8
      if (B ^ k5 / 10 ^ j5) % 10 == 7 then
        let res := checkSpLoop a b c p1 B k5 65 10 (acc / 4096)
        if res.1 then checkSpP a b c p res.2 else (false, 0)
      else (false, 0)

def checkSpC (a b : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | c + 1, acc =>
    let res := checkSpP a b (c + 1) 9 acc
    if res.1 then checkSpC a b c res.2 else (false, 0)

def checkSpAB (a b acc : ℕ) : Bool := (checkSpC a b 9 acc).1

lemma checkSpLoop_sound (a b c p B k5 rem g0 acc : ℕ)
    (hB : B = b * 10 ^ p + c) (hk5_1 : 1 ≤ k5) (hk5_8 : k5 ≤ 8)
    (hB7 : 7 ∈ Nat.digits 10 (B ^ k5))
    (hok : (checkSpLoop a b c p B k5 rem g0 acc).1 = true)
    (g : ℕ) (hg : g0 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction rem generalizing g0 acc with
  | zero =>
    unfold checkSpLoop at hok
    simp only [decide_eq_true_eq] at hok
    have hlt : B ^ k5 < 10 ^ (p + g) :=
      lt_of_lt_of_le hok (Nat.pow_le_pow_right (by decide) (by omega))
    have hBlt : B < 10 ^ (p + g) :=
      lt_of_le_of_lt (Nat.le_self_pow (by omega : k5 ≠ 0) B) hlt
    have hmod : (a * 10 ^ (p + g) + b * 10 ^ p + c) % 10 ^ (p + g) = B := by
      rw [Nat.add_assoc, ← hB, add_comm (a * 10 ^ (p + g)),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hBlt]
    exact ⟨k5, by omega, suffix_hit hmod hlt hB7⟩
  | succ rem ih =>
    unfold checkSpLoop at hok
    by_cases hlt0 : B ^ k5 < 10 ^ (p + g0)
    · have hlt : B ^ k5 < 10 ^ (p + g) :=
        lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by decide) (by omega))
      have hBlt : B < 10 ^ (p + g) :=
        lt_of_le_of_lt (Nat.le_self_pow (by omega : k5 ≠ 0) B) hlt
      have hmod : (a * 10 ^ (p + g) + b * 10 ^ p + c) % 10 ^ (p + g) = B := by
        rw [Nat.add_assoc, ← hB, add_comm (a * 10 ^ (p + g)),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hBlt]
      exact ⟨k5, by omega, suffix_hit hmod hlt hB7⟩
    · rw [if_neg hlt0] at hok
      dsimp only at hok
      split at hok
      · rename_i hdig
        rcases Nat.eq_or_lt_of_le hg with rfl | hgt
        · refine ⟨(acc % 4096) % 8, by omega, seven_at (j := (acc % 4096) / 8) ?_⟩
          rw [Nat.add_assoc, ← hB]
          exact beq_iff_eq.mp hdig
        · exact ih (g0 + 1) (acc / 4096) hok (by omega)
      · simp at hok

lemma checkSpP_sound (a b c n acc : ℕ) (hok : (checkSpP a b c n acc).1 = true)
    (p g : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hg10 : 10 ≤ g)
    (hnp : o1Pruned a b c p 10 ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkSpP at hok
    dsimp only at hok
    by_cases hpr : o1Pruned a b c (n + 1) 10 = true
    · rw [if_pos hpr] at hok
      rcases Nat.eq_or_lt_of_le hpn with rfl | hlt
      · exact (hnp hpr).elim
      · exact ih acc hok (by omega)
    · rw [if_neg hpr] at hok
      split at hok
      · rename_i hdig5
        split at hok
        · rename_i hloop
          rcases Nat.eq_or_lt_of_le hpn with rfl | hlt
          · exact checkSpLoop_sound a b c (n + 1) (b * 10 ^ (n + 1) + c)
              ((acc % 4096) % 8 + 1) 65 10 (acc / 4096) rfl (by omega) (by omega)
              (seven_at (beq_iff_eq.mp hdig5)) hloop g hg10
          · exact ih (checkSpLoop a b c (n + 1) (b * 10 ^ (n + 1) + c)
              ((acc % 4096) % 8 + 1) 65 10 (acc / 4096)).2 hok (by omega)
        · simp at hok
      · simp at hok

lemma checkSpC_sound (a b n acc : ℕ) (hok : (checkSpC a b n acc).1 = true)
    (c p g : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) (hp1 : 1 ≤ p) (hp9 : p ≤ 9) (hg10 : 10 ≤ g)
    (hnp : o1Pruned a b c p 10 ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkSpC at hok
    dsimp only at hok
    split at hok
    · rename_i hpok
      rcases Nat.eq_or_lt_of_le hcn with rfl | hlt
      · exact checkSpP_sound a b (n + 1) 9 acc hpok p g hp1 hp9 hg10 hnp
      · exact ih (checkSpP a b (n + 1) 9 acc).2 hok (by omega)
    · simp at hok

-- 3. Sg checker: a,b in 1..9, c in {1,2}, g in 1..9, p >= 10
def checkSgLoop (a b c g A k6 : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, p, acc => (k6 * c * (A + 1) ^ (k6 - 1) < 10 ^ p, acc)
  | rem + 1, p, acc =>
    if k6 * c * (A + 1) ^ (k6 - 1) < 10 ^ p then (true, acc)
    else
      let w := acc % 4096
      let k := w % 8
      let j := w / 8
      let m := A * 10 ^ p + c
      if (m ^ k / 10 ^ j) % 10 == 7 then checkSgLoop a b c g A k6 rem (p + 1) (acc / 4096)
      else (false, 0)

def checkSgG (a b c : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | g + 1, acc =>
    let g1 := g + 1
    if o1Pruned a b c 10 g1 then checkSgG a b c g acc
    else
      let A := a * 10 ^ g1 + b
      let w0 := acc % 4096
      let k6 := w0 % 8 + 1
      let j6 := w0 / 8
      if (A ^ k6 / 10 ^ j6) % 10 == 7 then
        let res := checkSgLoop a b c g1 A k6 70 10 (acc / 4096)
        if res.1 then checkSgG a b c g res.2 else (false, 0)
      else (false, 0)

def checkSgC (a b : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, acc => (true, acc)
  | c + 1, acc =>
    let res := checkSgG a b (c + 1) 9 acc
    if res.1 then checkSgC a b c res.2 else (false, 0)

def checkSgAB (a b acc : ℕ) : Bool := (checkSgC a b 2 acc).1

lemma checkSgLoop_sound (a b c g A k6 rem p0 acc : ℕ)
    (hA : A = a * 10 ^ g + b) (hc9 : c ≤ 9) (hp0 : 10 ≤ p0)
    (hk6_1 : 1 ≤ k6) (hk6_8 : k6 ≤ 8) (hA7 : 7 ∈ Nat.digits 10 (A ^ k6))
    (hok : (checkSgLoop a b c g A k6 rem p0 acc).1 = true)
    (p : ℕ) (hp : p0 ≤ p) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  have hm_eq : ∀ p' : ℕ, a * 10 ^ (p' + g) + b * 10 ^ p' + c = A * 10 ^ p' + c := by
    intro p'; rw [hA, pow_add]; ring
  induction rem generalizing p0 acc with
  | zero =>
    unfold checkSgLoop at hok
    simp only [decide_eq_true_eq] at hok
    have hgap : k6 * c * (A + 1) ^ (k6 - 1) < 10 ^ p :=
      lt_of_lt_of_le hok (Nat.pow_le_pow_right (by decide) hp)
    have hc_lt : c < 10 ^ p :=
      lt_of_lt_of_le (by omega : c < 10 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ p))
    rw [hm_eq p]
    exact ⟨k6, by omega, prefix_hit (K := k6) hk6_1 le_rfl hc_lt hgap hA7⟩
  | succ rem ih =>
    unfold checkSgLoop at hok
    by_cases hgap0 : k6 * c * (A + 1) ^ (k6 - 1) < 10 ^ p0
    · have hgap : k6 * c * (A + 1) ^ (k6 - 1) < 10 ^ p :=
        lt_of_lt_of_le hgap0 (Nat.pow_le_pow_right (by decide) hp)
      have hc_lt : c < 10 ^ p :=
        lt_of_lt_of_le (by omega : c < 10 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ p))
      rw [hm_eq p]
      exact ⟨k6, by omega, prefix_hit (K := k6) hk6_1 le_rfl hc_lt hgap hA7⟩
    · rw [if_neg hgap0] at hok
      dsimp only at hok
      split at hok
      · rename_i hdig
        rcases Nat.eq_or_lt_of_le hp with rfl | hgt
        · refine ⟨(acc % 4096) % 8, by omega, seven_at (j := (acc % 4096) / 8) ?_⟩
          rw [hm_eq p0]
          exact beq_iff_eq.mp hdig
        · exact ih (p0 + 1) (acc / 4096) (by omega) hok (by omega)
      · simp at hok

lemma checkSgG_sound (a b c n acc : ℕ) (hc9 : c ≤ 9) (hok : (checkSgG a b c n acc).1 = true)
    (p g : ℕ) (hp10 : 10 ≤ p) (hg1 : 1 ≤ g) (hgn : g ≤ n)
    (hnp : o1Pruned a b c 10 g ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkSgG at hok
    dsimp only at hok
    by_cases hpr : o1Pruned a b c 10 (n + 1) = true
    · rw [if_pos hpr] at hok
      rcases Nat.eq_or_lt_of_le hgn with rfl | hlt
      · exact (hnp hpr).elim
      · exact ih acc hok (by omega)
    · rw [if_neg hpr] at hok
      split at hok
      · rename_i hdig6
        split at hok
        · rename_i hloop
          rcases Nat.eq_or_lt_of_le hgn with rfl | hlt
          · exact checkSgLoop_sound a b c (n + 1) (a * 10 ^ (n + 1) + b)
              ((acc % 4096) % 8 + 1) 70 10 (acc / 4096) rfl hc9 le_rfl (by omega) (by omega)
              (seven_at (beq_iff_eq.mp hdig6)) hloop p hp10
          · exact ih (checkSgLoop a b c (n + 1) (a * 10 ^ (n + 1) + b)
              ((acc % 4096) % 8 + 1) 70 10 (acc / 4096)).2 hok (by omega)
        · simp at hok
      · simp at hok

lemma checkSgC_sound (a b n acc : ℕ) (hok : (checkSgC a b n acc).1 = true)
    (c p g : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) (hc9 : c ≤ 9) (hp10 : 10 ≤ p)
    (hg1 : 1 ≤ g) (hg9 : g ≤ 9) (hnp : o1Pruned a b c 10 g ≠ true) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    unfold checkSgC at hok
    dsimp only at hok
    split at hok
    · rename_i hgok
      rcases Nat.eq_or_lt_of_le hcn with rfl | hlt
      · exact checkSgG_sound a b (n + 1) 9 acc hc9 hgok p g hp10 hg1 hg9 hnp
      · exact ih (checkSgG a b (n + 1) 9 acc).2 hok (by omega)
    · simp at hok

lemma cert_box_a1 : (checkBoxAB 1 1 13697718698499411624614723507071845194401652864283569131063495394649326093156658565651328352726994851802438884209201212003013906657543605734407433630443425736463096642570095443223393226362685986801715096698168700663687595178017171045899618283744736925667202771480628602436361019496948844467906051294164525048296034181544971273814309976280617892261720644487252124366681159120113480770537898858592249447950760345169626035506008575071087503131110455152089816964481815394201546356090021558301772992493895307321548713678821209998009700145309536659478179363466093547933063298733955045810260669401577062994011660043648227721312194495354722802771557998323677721874732796003004217028729430423203479561739859106162969779 && checkBoxAB 1 2 77985684223755878252142129926635249649564754015884374131476787680342665037208327626179388087403435869646557119891120178588778421855782897222041334317034525073892828328983249084708904829908354750425212495337686768713751309119495951653300852759015185628015067424197266818847497271283355205024913417373807948978403235640867939994984720638287884370881199771001448890153170521690271893035634791618475643799993596912766783066542219334971429951188837831600852330620232116823488027402160715935784373834909275544707653028412546030794424975716842276660468795644562039941664015511314682629076845067237869097127499698986410528696302142062683860252679764642406187321187669365300353707578347416574643335817273116093179654370203239534506676180142931633598334846636484512777551982389807680543344440041213081074037772086618875642701775510804286557755710385552634683767090939706483741542054628934436181154447252522576872613698927333254634750099978863952591377008882646478395622507453743844029533363 && checkBoxAB 1 3 2987272210763913262121732290416089769764920981714434373460334171316214342390782329365419971675367891068803014650612836656527003342164741165697280586453456723588885911857105771448282781854340858859722510555947159588200428901679918055350420593503343845808884837802342571272713526554210921585037373859050985272558810585768603866306356396567770856542531711480056655579882145508260261892422350848620454870300050474727637923611622747459986555979259019562967860867782511024243758593187970829004456156522467334869761300550645163726875943856812437988071005954918556260345916342591398448329904257525736347526139059 && checkBoxAB 1 4 21389998791328035471257595175201126392732304160484528937955685466279410238325694090057086573399800128880698139881410284242307414597861386802249830789453705966604895402844758551050090594649157886394163692147904303500500532333331951058520088495645616401041587417568911365398489164113836025856945442305071258322416297018488127508741112833279102437532806511156165761676513344072631911980214587126159942839468097195912825683404048218111736902248704657959136100867217068564743964950250044166602619269933920918716362015050768983996929059397972688178320220818983090559150717678345350448579075684344471686784947213473215263057190357522294866221716230887376673910072657619484323687108613191334162223163550264743770905284964708080281502427120562009504520426563635190225334883420332010818874480215825445624133852993876838052060720829205742638723463512130803798053609683722007609654266854139930 && checkBoxAB 1 5 8113772876559652755873043215130643175550230943497600882042423425322138264290499218746001126333260260221788203890536191182709912626844318842809586973969074793179537778573776399814319791638811385096602896123846038152096006683811964498036431345821217847465705884286223072493390272503565711410368379193212284841725121630925156248173177166056249958122276450103292588120601312110114825830124821541780052732364834411957860587949816256310214995448559312844408531175314347440519361034588715498744489211383761042045016807439148969697804803879785442151621851320306178488702904443991594610690212785384688654535541745541775261825786964458607652424345354327092393149487789763705690319581002699264931499659730392749567269733162997524146327016068102277858895069990819499043 && checkBoxAB 1 6 3570901445445450258711330017264370123588958149525863419436070193558141878445651485173006581741804242924100811476755001784308041307193916728352022192420897437671250465567339758750252514372419639189019419740334379783468741549411835163366239584223468218355796060539699646520655474815883939682807532368409688719911556308193679660132908251567328817851598982121014680528710478429574193366532984535887176427683212571411652277769294903895592863274083489243127859146580622463614727415918856235092325973626895826367193630394247354936664711755768950544480438922205843836400371109124177204448552060962 && checkBoxAB 1 8 7995277068647139730073919352706939775301465331671317330283468854357476185638627123537677226634325873290785373626359008511479915246377444698448919483654350651387280038623008630288635822410853573584756404898353599034308312051969098461401959448112931934043233007230096118633950265962948460823288285894320583773623257172723454877205069602434848704745911930975424677309111659587739229201441904884788737661950799444008505264362416996355489192682347000123702729708950614843834694089338447527584908192082991085732690349415755662803060088552140726717360876191649233012124082674257198058717104716851751684265042684642585986359812652245855232929723546492746787342628902952708474091642161881325628284443224463612913455928447658929856852913619676237587273203881941498129081614447647165475 && checkBoxAB 1 9 951062058537128365463125206527427859363671939087258376371099870073694641786525489373170160203040163203038499802110548616004582902469666204568407446966393162837955822297353706237611134096446669446986490112481638653613514814888764678067686871828263466850670645815467293572488424998229225682430500954634686182593134287512724552004533527629744763412388491824869768411586244042282344343558981781719926005330191342029059500418179069998902378590353657907086591249510326584297115035877565375010573035386918078555358827910496283917213345411005487630182284032574579813121068099) = true := by decide +kernel
lemma cert_box_a2 : (checkBoxAB 2 1 24757310572965741040441017037810023622389603709022731189927049613938720246449076340184215877770255593737549712800630046843773176393947493598863031969946430162685594932674216317450420847899668814783629431893076188229206521660940076903427328710381742394835786845362197019792251229466608470873213894975399803226011649513511026296354856373989612191033211153573377956382500580601470911919188298953795329649739548676279206027420515709711792504706496067140748821643446811549158206640842516426562892003601564924949368783035698972580042871943306968060936002389932900459315501579679023968499942771522053590563483910520275960293680903503907426867183358423352614541193206975391793758688503622502597475253991022829975489659 && checkBoxAB 2 2 95963740761240620624005852515803654029583874381305864651370637482292869774693306486183066021428316106631031602495915146485301939335754481352283498366630021275825104425124148150348533295553719735072792855463785056858700973010628715776722069734302567576533331302567893046190977261219556656846712667772888535925981959074653698177448548422292870267785334304083949504286243614650169729580088529387420095014586612795321555179504265286939217846228890052159747374217746361769762917238359945949448535191476955922429365679447309966183263838446018644904246352437567980444083950427457429956773883315793963214264723728806359141394078077994293919960624913110744204522539583005308573358121249710118769258122468863874787125930958177829459040560546618077196789630403461978856707432302301099462642526654981182603745741956062922387803202310347834853474512263015228501441949447312997418941454430568936287739640989348799183604281207546320723368231841949895172023867949180692993182564690367632879144980 && checkBoxAB 2 3 5972412018476975025127098613478062928222947007145041971419285409629304502809685613221844852814973441958689268911714688122319520843921614279585794306862177648016329007083729158520468003038682352779396068565419075536623937484504053417211592781458504378109304681680750685083557740832404833093204928104636013024196791418567356181579840474531683243775738219231897999637879872357620411429092367536518368934130100941470488336599848943922961780732446895455014465342658384748310789225529703634383531500622865987754551036310141386013496450112006158509878517177202009439812108726679739821082488840713623577153358971 && checkBoxAB 2 4 27495742761061164882157428617330172863640770007678876690210199059810245931108683900000665409825705506706935106921261507180497216282057120878949601556888921127943520533966975284598013787457991257604115455313525180244673286194530181985166926865607952812495203576797149364902914621550192635953226064757076585974940440356690599513169733421670245102834187722654643530599656951185058031980426328292925230829101187349536450311771328175440513949629882197443546788461436296877243465430113833091041984030900739657786134870387352455484417438012567677260401504803153291565869360799996624980386511638732338669744366448333601808172967375715310418265686494315168188882446874788627843019799837699350891290274694266460145828383955577333331508583119544204330457863469063258616580217431562987380917719321485607876332898773744849396185480405418956265088835187111897285413689004105033858918105913255962 && checkBoxAB 2 5 20797958015979238205145319170599020538352238978270709267497060102418831094786313408080182548087380829423305929277343667886415336245766728806815610850149347705216356205936401723499263551504923660149744187427475205999815276875465068631014481301595499234548060321348032978104126258112721457665171907632391446607938565411201367828919300260765314199722036377767224970020485690599641100463744686669976050321960619619139354869068812093885659808518066458703303238377045374184717699949968313412952711865684680982165555338530431352010705690102303384693034962439319728704680611973796039079399861281552119826149093328579784757896436328234008918318292015903816043256446053513263802897848953401813838143579416823985040471572997562588920693281734860062966120460943054900259 && checkBoxAB 2 6 3570901445445450258711330017510768435300434486209362551546943756484409513538873313471252367431280905417655108258571290508274032356735972951912447001287110242688333670720899410813322537768056478991193206224756167820133795231669473327922658349159969907403868187326338537018712316678494128491813751672559067600451981856899725482083212920117573396631194833936462044409618722966080384504762162991335221666874496163862340430432167273154646274698192259351804125529001766317227341734898064603192158158966284055299410090804229087782730377803561883328138627330141681943044123871755791851822063323170 && checkBoxAB 2 8 15097510983582337438798301663976412744998285115042942505980062449591413576677143092649531260855977549214339360603815515467840222325662786988125468805652029836954128689474994597952252890562655527301050295278970176273917735053169815984159870854996067626155413409609373332718367036997899114496460377701708322917556224454394072021690098944442015193642471127983094980717511808232874919297827371728102481503398318256183708986072492398319747620305121656829381290391458284687494396793911785646638943699659858308025611309258261467411199454195263193647680662700704596292906149243181872061628694786776889372738055838646874872984545480315441927971927199249773571567772106423415884244841249633583118531612252988957761390662571570527374832659581903579942885083022983259563974312615958580259 && checkBoxAB 2 9 953002138934935408132159806609411295864913387477765377097864366933002202131715697127922595800372067020833515354790180303549270170483597486615736368322345009593920357320470435936935517079165953750512128295687479963783627273250968393400435790951136636777791764492528766594421947216026538347595111172268415196909662844458003359112942200266238524264218587961618792289245191703607156913538604804890436434709922150999946649715076619245791082332762813942427739175775324459122637050830126957205003922680926863139663210887253218677645580363856613573411854403741331771769293891) = true := by decide +kernel
lemma cert_box_a3 : (checkBoxAB 3 1 100606390013346589994959918439747428683478357227780160973770691820526053750218969104694429873657089385194571695804926182145046885357174865529460389118454819784258148239520827 && checkBoxAB 3 2 207486196985778622642991967468441268818533440370057786011264386550818227550132205850778146779596466731494923492411016051041985169025510394385818232366727479210132533430468593151854430503189746570070982968373610304562601574557795 && checkBoxAB 3 3 98068727212930148850493283213189760133281919472020499923873102640119996568051147784722554767300761807439722188255151581826622857216683907576191388831422267110137411741547617738663444586944393484893778987 && checkBoxAB 3 4 213356491392913415758365073083586209864427605611157835568088741060122481210045064939813183157329007499106956945801275386790539667034763198946340934966013802133367705991847276423859074639643621276530684908261330185773553728679962 && checkBoxAB 3 5 294067074105695666650912670390027973118521242906353225609013308105458767395541116034327973729532703846753184385997661896813623884822760109475467359747790565199658995417061934576529926520182793465707409450 && checkBoxAB 3 6 206736657946572125575085902015951447297392987516562875958382043160156224445822305916696298130245198905400232115631179881483056865359826592370125042505202127082910557261675068697675 && checkBoxAB 3 8 215646668609313677171958408886271227730411950918934164727109899992885436058135247300964233736919790496148849952140635191075579429045866156142828853478777183983903829001909276211504555745937775255325012011 && checkBoxAB 3 9 47908754977420466806418904924736779637535817589109669650229973587924899288905660814423274354056657681031428483811591333016322136606465469541803896377564711979092176442626880768715747560483) = true := by decide +kernel
lemma cert_box_a4 : (checkBoxAB 4 1 2685413948432480234446676693563159945820283019308149271001733086757541232903566284035589030147784942110444522183289917935340964987886869898558388336075233099881750458008522662933782991147805625864559324477362891439360499133273381478073688817142573867784395482934183754777546955235215972983685344754561539506850522670110102576368390104161691909691118667592600395622429871010537628115388404639134055435761347179013966168848354223290893324080760951402543337781257681016682384318160596760114696090557517938180156497011827339954931623085919897373737392037682456627985675681743475108916495134959622287101195707471236035136546078308157005842522 && checkBoxAB 4 2 25873105394578126855443938449384806573766867110450421735479534887343780541983932131655594824956720823992586078761997279353162653829822114342510835041269084540323780776415634084225547215728062898555619078329203094121107172422972010913751177198855704122614252119830296644390657941565182353732038139480678679446855201511297699930513348407803689493725207700533215427644035422013448072393796974482361403575866008216311696554072398689521324202689359040132584092352886094014740812041742956357213721227658766699552046827256644132752967091074698487468459467731609816514356190219693812161251599204383380483186806946898826483588900000029526667609338254728324128293347590911585711103357011038873619331109222634558702645332578489307719088511726842804193192659659570905752113513164179871183142099417501761542252189643608930010569008295752395840920047944868251860581735893296817049996647024730 && checkBoxAB 4 3 1318294806586925475116598633858730880868980297010892776176638870398400960911665937237113264808120553176977908326084644209102937086545890465606529367356308306390752230901038769060193781833472431523243192247088064144683807830890427524109119340368565026511097684078658257223720596967145121845270017948516626942681452132178654395205739651082232081556118280939221334468471217657149076084227782505408171369037798673066559091153695239847398092378012158661238499007305833089614935941635896068065703292526306920874948276785649917134917085994438241896450138 && checkBoxAB 4 4 20987213055935732526756733031008592855487974330488065973230066042615334897780289619120178190976341197835654386287495075395357977523627198012459167986917529195342182317098982318558503732582729465904794311067111277094334845908174795341977229924905352947217824551557998678549309332664114136383159898120903611606282132867278041911981001623557522027608433505768394387602016211669273918228825193322944861672195581168512244673773153419315286144636685413955859382742641802122237474040406785126072904150823836788170841227530400576194032354631478862031572153238937896632698085116227481627776075890428259944319943720356778660542290022134541868978330641045443620099719637249669848175992827145402977383682890745982714830869874860953564361870133670426206152617407190698855374630264590177681251890128922 && checkBoxAB 4 5 9378673564442170879879814563872315309997523409407329542597764377234218774934243596612770101447016236574879918629688687792936539872288761010904677911718694741137348700255891035421019496628187084446047179016567621433477641000156247618804337700865676771012206290638412096826585557445852999564441038030554223259639595391632744107038288622444371594409212917317207763985616719486358600105850015204331099117165246487553144511528265764310289983331051643899841606036318900940027497068872487824581267175057961321545571969818392883354300622446649905415198743202848879154988791475683595301253245973918926161909152524302197303399983044853462779486268853698776193183033862901844779431687176256047194 && checkBoxAB 4 6 2275509683276131450560342008901168205431806648373438760961514220825239710052806330910455301832742129539539954894624855361988405527783672529456760283910528201639165869935926508118242091977042906257233969614572217781682111055161915716549433605170841590437609873936251916142933590743908119130039649431540467928023505777620404488447659856138019291203216135751287846650325015882872900386411836273128354443854732470222940522139117899256285110005213489601131718709739556747495897445347173749723180927088750588314188370002215186621720987682 && checkBoxAB 4 8 12764665860121624632640832959410902748953990270545242642060629286952714136601738886799731549649512120029571442618023835888463123652790614381960741028061655708220465135406503695799829647634428318065226355734631348330564358505860956666147857411965492625272201889492464530057234218254435539428404176535672274651950454680475092871732642635598003409600068463822674211363012351999290471448107884855910814630776903311638856256576425285417173251214594655920916379337231961801502300331677394382894489415994122015939621055093053578784166505200339788764309297228489877809837569465376005030131927082508269283494532971225849608784370301783810537718913248649577867167745907299324467937601267119642175310903166191706 && checkBoxAB 4 9 622305344753943959053850383785030578827737232341100665776805700991014677372721449067578633712854592411874914637359309073355598724102733039308272313138055579896246163254428604586831294459188111330333683598142858920764892002385044530257835143421105902655495793258846319364022271405184662775328295153225686672306952032614668457545072191971048784715623213185432123299837367457801894753917362446006380035302621314926753003110478768167921307881005240801389054423414261509663914091737005202388830496136486703117598017626) = true := by decide +kernel
lemma cert_box_a5 : (checkBoxAB 5 1 907968655323654167456456498291105643517805021695691174894507823221171851368074731413699882586210535291421486753049167150635048483160647192133533990620200753540094406124172209382618149640602042257229938100827009960424646215222620294301396467687909440210791995713222555858259814415314757449580788416407661776574067578357090007081920779002913721650437953520381538490249901746071503605646003479457413048076894661150740792796316351160012262946066289440145203401151806996233169990251913987314773091 && checkBoxAB 5 2 6751949062553865550369371898745264808956256367227363439048196404575670490043796383376280559819467995610605730476938895976843277159537702551489296402293296331368661288577032378386988542883528444192767833777375905974768836408533137414133474159438055927715106714223086138691260911477267511419892299410915169954481467019620290639197196814971967738542927144673079564998771458711991219572413631851083633409624451394329510257042483686643289400800586913567120508630394238961591273605261404695177073658529356808928758918196361205615076141176853296918526867668585208177376755865437947758332716839786894136254581253270697751543400513617154620892075626474969538072461138096517136116875 && checkBoxAB 5 3 1278055747502206056539138336901192493855148272434111525314661681104005182486459164467570528029710698014991109210972738147095129113711254140164675597604948738955687413594774642477042011205158355299451368906424089804791820018712062517861532819953089320610634853645132126657596797871102905675436998566081354807709298167959781130930791729757882297993540900456056752372945628175628490796951578255304430720209709151141719276963034238610571 && checkBoxAB 5 4 2244639823408999531630428408657952160765135892562872731397823152180022639994421658000099858011997820924655379795399430760527607831315653242656683690128400788836592115906726331594627470205134381602687097787168966868447814351255478580889199064689189118095923996600908878656841059840183313297519008211974387460211423935595532454137650785268344962056573150415778704957217918685483431038969612457629225481567651358072625941858697639867647400787083143899744904706195041639934895319225999413008225218606193663362742844817960717288967008016386920619194449764752522128351021799394168538397641709913344900622362 && checkBoxAB 5 5 3560311197874485532551882288424999122054637961957992734929120793973075735911345198720797892014155143155306514455707595586361096221891529431797981747622694617556444602168151048221738880972031004381460606420866190427420628653434613595797610972522795045653298229882282050959494880418458399508141531919564010098195689386310609808146906355020700847448562873117629788975633623108039953061713088208480481502527304186841746665886696133653280873235247340171078948269780286722553197884074351640238648819674925686664393384716296968513805100344824335395 && checkBoxAB 5 6 475434665438704869087693310291260192779806470588869123464091413504640771788223241134404823766929835373316216952601823949188026606761555616923963299727481038331025365813019808256865683596937957644899222603032381798147157132890541700941811305395743517855347864534076910404714107703565231620993917479856758985423494551708364338337428392615367013547016592924971647896142474777820622104644637590303741249093616147177179170 && checkBoxAB 5 8 1952212671238325886450712703475933574822529661269994585579133480616541227749972184732227491902611680302788291623820503143729236632616704868992995263487795202883412804679431960081193483498494009628437082455596773698104882648571921672945584695101647339501870079574007487417055453133741224160004183305383262144657577265699813332489813905254269643182355950218843317693545744629611400156110927109519121736047775912350068834465931475821474092645525244032933609730338584160164388093872842121734613638049588383711493543268306294344297379448077006436605922339 && checkBoxAB 5 9 264247688989586375869636116195788648831088789881740826661797876026219120460728863370430366789232298044149032948683661506021999906653715890447214708869258057873564787081152569127524889470717914219612456529757048473466034799382208750915854830722101139956018407872356504901308064883852936248948853576325565228847582742852664376415160929858283791168374870059066061618226457105224879203845561826980129563339915) = true := by decide +kernel
lemma cert_box_a6 : (checkBoxAB 6 1 919200099551798974329226690544457188655841708763008926650840768115810469632185199723161791588779603581152651961358555354959860064613687119754421800191122134956274857713125878886552318836911136511414740563777060656063740106243798748860566024155610399221785003311858433902756503802616358277919328065458359383948354275671246215294215770280479177144808793243549018258689363829068839102849312067279091688866744950044635540603 && checkBoxAB 6 2 6016853585782703988172164482180137323932077085370544357938086229894309825852025019015642707998399953874719451124268002351077022753434276579214256577115716122865006191909076364486875562342062838979454633749938890347738786176202099958749554461736690256787863671029467627718229393124199464166255129775723596261129283111851301848037683658117349535500360257285641174058900176214244872625930817923092163091289837428132036820129153416043502698632270144897444311047787832850630019852212813447834756463709731908692542948429946433726491096538318649034859157283518530918260224871523 && checkBoxAB 6 3 852565684911342995604419474363542963184483412749712527352245829995546216957526928706065837311072011666325826257370796743413868355717043592890339216853763822297732112585096959149591970860990686670374440861469458686636884452487697309369148390967784297321740567873879261591378041335477253785676765090056452657709440587428464487988863964626714437051257552900767713901073798334538 && checkBoxAB 6 4 1022334367713040448554549774396442433781109305885247782451396945697750578367588317882834958009298147757981575575857106407096794045250344220800478713311588929635203876626077734518185746501671466190806340915409969028973897863172898128197753887610516097142781766528072935585824290488858963035495826648524234172142171958149339690433081921494476947593627321017218686336070905184573345468597991579492619485785630719249984005866785856854785922783082511729126755315311148627340607244680208886007478832354015420901402 && checkBoxAB 6 5 2332916281133014666417399853501522847727459240723849487852131146055542441046238744417233716604357428432570544987829990301358639428047858096082225336783262656411054293942806719646318056633318496254726137292279532738667812069475792242176400325406564389561442838535753415163112100620080568247980848328646624043507904126952257407635034037388539340392388596371727982974053988504089313694702169750364122254816129820520803389446531510378538634134104360969029405964780822367267 && checkBoxAB 6 6 319779369257072708400542661310329105676184239987367966237813488786735363190805757761852691639980354561530257898158542503666233722247706915151426510399659036879312479107720191995958155303600531654434863097707930731042469544708196195916962656508024161789346851529445770560393015737020277380585978539024500167271790449015424892615582823499621820055616919338780706 && checkBoxAB 6 8 746735903196491683820350797345856249942544158240563433367702866908381093982214850201266511422195483313224086299218156278565538061728295652447567000938684548694726197918981748206808521501200577333377362081253434549978816605675546606673678885030885544750746632643013729158717915126188588307650807447068326573642426321425031542605970866971858327438712103135598865722881631089761826361162551450184882465682635757772219273352125244161113758828042763572773256499961528202754590794 && checkBoxAB 6 9 407927830327791798141897278440695463884078197736481885834038303635741543748177963751682565460078286912880915710517320099825314380367454978847837294785818330674400960431310821188024609799158925502686046138222799801338819735847509655356416960664299466310531870376038106396691664739234585574234951121204007693739050768951586375745501175992703859342527579) = true := by decide +kernel
lemma cert_box_a8 : (checkBoxAB 8 1 730056341818100335646172547348486777990982494403992718308528756674792597909294495982642777370571891861066887098320465357312046904669271604306366715518159725203267676235161990354943179451342392392125613547636981987699126319998184880669062328084849850534119508718652095254853212297819625924075520986194427710854118046500811074120620014920025792697752325366776916916946760980307993738515101626193399189531851044091534051402 && checkBoxAB 8 2 3013826504157823742630649765768225891922888619465393399242302851509348201466791963005145036840942472378946131003518255371281127307256923723177426375675534676582277388843915714711632901306252496728937046367612166484968785803406261699470984131392189203582064929922367570228244491135500379171937787391281166215182186959805139358068839604702922113430866592170433384021991017537016877590196588192806934116327684057103353014819171839098966160953628796571648244154089831746748685029302321860501677354962823131255737351030534401758635282376590191191883691677268834495320018669588 && checkBoxAB 8 3 1117334803327535799066611205039766968943028159568259966413705510009539898318597387906853673008125843070892908780898442847340479461162910842941823066701323044345407610629739220122016893408155241882392722842942602454566516096657842212155195356850994797576412204428890899690936555107519252391381899250563007956665975872134594874103649745704989010864916413635118634826521169161300 && checkBoxAB 8 4 1398914485373059267273335829643084253379155394123363030720817973190915374973616636641985640528422636504994704286033507765037808826956165481533504557003553109969691701546017631818651488947427901932282810848088801386508340236818392734237506469772847794971971675991799296717819641355056395436047236161507999945448157799344441764327499474903906575340090234315058912301782051173713363527735540404195968163602972553694396816057581485638365671848823712894519680860997794991893684408272394832677360241741929579046938 && checkBoxAB 8 5 1659684611464383154285111531635435517834517933037740719664809603646458028730518708539476322684565823971385369309567780786032751676163839601812198596745251182413864608731959583998899450390296325295673582174920515256754410571516332283298818309508265976945804111889383014702792874855217422904530348598332584133839163566245392857797330103327643901789507839600492481708649660676682906636088520340857844483342763352432517148727917775706693255472135562626096994575226122570787 && checkBoxAB 8 6 706522560171986908497524817113386540546181006259672942791587945536571683405665595308564370311964534038570257830342448431519687114500244406827579114977463481588089423384103103015938313852311804132975090095998590276825193787287663942854703308630175387132616967125176884054756176860746958016134096392910115655480143337158457334570786744638494025836313384342030370 && checkBoxAB 8 8 1410611727375051021145796676149592573495508865492572043245925555345322421172998062566068902988634497275743172561859701949803180066637529033090243994594038312349522172580145523080013076245672504476844994400933320670103590214223563335899624816767442394004153211156633801786748112480422099809715527644585760371964714577340324921728374334287523408791872849790177383367679386798188612947997565450209110234390446133720534181769516859341374591628534831450899007720171479674278415395 && checkBoxAB 8 9 657893253545437801521356410951098608545453121501294263222076147094010317178085314701361746898934468174097277901737853389883019833682415843551236644732470925783010669003968947370933800262214650095644737262516983663759599883996058572377292871269627769483400992274139894570292123311855447352425286726748366094029924866038883508166118080520611224848796819) = true := by decide +kernel
lemma cert_box_a9 : (checkBoxAB 9 1 138521332673288609959872588927378133541311022977336805681201702104773351985530000958516884304115806504393408114609544637530503352415500890261453581409672543676322459189555345641056429895737277145724292563415392801476928752468233183004222444762184487362694859835 && checkBoxAB 9 2 977654339365417063614350110398462740966471108000738489431538785364139473656179343828255011713597052442342936458098381604923423864992688544512177985025741009274794648547118660728820185735182025792411417014165400860253149192715178440804735995096468035532043602799525559033761633000857711132446693038201622309803907805469957753333282246312904762 && checkBoxAB 9 3 138521332501461795998148980382620516187719266879990356958936048409428423144716873061231473444748533540063072569195378981875151582460962848454434680211432176175068192897332971080275587916125426006973362562931374874940196843823525164242305294874373540668271274059 && checkBoxAB 9 4 334055917476164060354625248266872227120961298464486501730102101077476538237231041879670471523806881449231691302369606137312139960987977300418478964266873063058201283683101176806541205486691429775896109343765246942533276509545724018809734476358767693533150261429482041186202380960154695686217709141213463567789025792124954 && checkBoxAB 9 5 759307235968496668085702074640023274803543413895928043665088815706490679850959799936058612311197282461043734822336531173090227681523304952107214029188577521264678420481523946816682885278207177604332199006203326450356916989500247925218901644948991605500263851238844142097597211124793908087785507 && checkBoxAB 9 6 348350527430476098650504562673363541711353861239876175069778349412855606746095977615617810205830536310939066442866092082218649711994202327604702870108245493097316213628856993221828783219140944157256588276472181332809647007099579975809087124319266 && checkBoxAB 9 8 349613701992355417131930801098635677057379089412154895878694034116207217560032514456623370496678088487985012136220515019964074167368752743168760685748889841229692490761331536388131332590086519367197855876884737658831457732674543375662694663795391057791733807009832013722662872066805797330389027 && checkBoxAB 9 9 73419857891379589965116807513273591674201277612047272646037790323153171760413492816795411758959183762615199125025676139878981835281346426062396881713508254016131282971231413330361019243350978220905983451781287553815813372324681899570936007730) = true := by decide +kernel
lemma cert_sp_a1 : (checkSpAB 1 1 16242839359620978371551490045798640112553745510861116161014678263493818088716416949403111381852111342917785218895256000279174965029966868021932676438621661140511120684859063635539779834782975618618074465848063873986937413131401748040048527824178786368786881993241809428770385647845966794388417422787068756742262716152425231384871789859084954184201331020425226598691722239032823474561929880238857442228551123064691524987613019943144004448668663568921282280890419271294842894614345131841119070867894113248840797401165 && checkSpAB 1 2 49947885568752820703219027734860119857950260084114647639274790633431182497703296063591752619167533221956661134917158748449224410490434403092120946025303607653122133974052587420102213445791355342610836976277365737576318226631347163340720666779658212683286409621189680215104023464487087383296332862455997451324535646236856189997524525267907345473164082737503260694423173304602986670525281365479343496524803613203661943384637480272138466262666991438036540001609234147580298246731831350594161373662564038711461548688282392977165758375976125830176549786950145467306153933858095895661554520385778466631836036298872036556902080734786907404984917712891133750076706874347297938758247602867318192371795163394518717405845830814445985694573324549125854670303045646908401269504547011893271073884393734426124372066057227720150060076454152481473769534458353256681447574452513542215685824361958010383198247717189786328046216064423625738035993997509584727321034057363989121879418224683990480529179998630289505877725908365761621000631929920678333874431919908979220756012797380997995230839236099010989658543684481674473767391225390547923735719652223671310462403238023260293746887965067434748227963307813178208255667511036286576234251107602391210826202952620705732754345810561520551398937815569133728814738545098194852988209988557966684238276779859917816342602618330026069945340462366509295920068461172247544481731679869055785916092755987 && checkSpAB 1 3 130297925207317877966631236024571810888865860959432466094025422509233004097612 && checkSpAB 1 4 15688278085808693187028581745014627625468018393213316167194559523840247226727381277677190922437399001457321467042901085036405179278686869353934709864788100627395554943085945943649778099199374600091129952073483012342263121467710488485175015662017947549751173736990241344622337882838438274554807819367069396401305644049263636990840907573164090747223378132169470535922329331144708188988375961788364125065471159127720510997914206696511909012571389246240803021760209178097225587802045826707184906589149161753945212428506370520634849305564301797287634856844288257806520628603300141231645578652839700078203976764425067274454725772051601339082963663062191028039793613263420258286541665480304057903933724096575100331837866464148767932744961104449178554701892650619949186324926214447947824406920858896075676955978963547048157992343593000139002478265955839770002663953984890468230906096621712713575344923139458489453570088319162790863370937091004247836999463413347597081769295405574393407490171125658334869781183662969739805188439133689817768669991325404111374889731476691626394937359472037162510103068747560713394058912012911944428923653286866847721872452533747800422379391606684291133833204131961697413196578660377 && checkSpAB 1 5 1308290630236635241937470675985602582558327078935401991239600926929760170029057945752038673972490466551855829472746670244973840256142559208944974616225489858487953510761581189611868209013615834002282514937897506160149619404091939555748990293381266297633902789740643095121751810561844776435516975800191012718840229060285089755999416849658566028558894807746042378051917822166073602991653916003945752247300778141892082051472738241961041954 && checkSpAB 1 6 4850029796493301230512978651823328759950631108543252221438804423577095785809117483620680746734533883878519298518997163481317570937395894441262798393884965959297917358236862802468536865393807393 && checkSpAB 1 8 4130130391568353391326127143225128673219706738325953805586208353988882312896039827524321501970336813542614477980729797001616373450865625253302123946889423144619951614976973815649186756992439981434238909021700773838711601336205790148082200761154656951616536633351422127470194835280914615341794020951964764047738443475402011175301517346 && checkSpAB 1 9 4317172958847737232943685079516759096811131063597903892834359045136450) = true := by decide +kernel
lemma cert_sp_a2 : (checkSpAB 2 1 16316612099690161654104385318640118811474074006721708642173474327600500060269674230851485319573202468741084700916086888714108897149031103711360842471646219185745195881596381930026019304923051146081290283911951604669510501274494929238386191173653582446447732870722350995499784507616453293180054675682001988515193474886645609977842747572094323851480870434650077779932867111159631733570958137367171259068745545518632338387682475093047295272166399067933437934275392188856140189544539920542659783017940346574060445511757 && checkSpAB 2 2 50014802463660167455866233679860531924077890769973944158549675089499039267897191969663171402291777920656147587877802692031752545053907031162726456022894207222921117648406600462788897153661582349474976106534155507029444423417684809103140629076946899567302355852276839301976461298022572616472941587155279274956464804818147836930030162251673658044513035856955899506142324113784540978977251455909487300170578705443213139085791846116317515400030470348581995569059774394562913070151451233164341960280833136615435390191582516460152993242568056816068188001401620675992759836688632625515142494942688951246180067552459166952669350302626388082695078074333011717219527160178673714728033954143469477407029247827265496986578241435088054727491703989785778352287325912801226078735521546151593319109763606281221668021047660735839866137708563881916663657043894571636505581175620240159597268052246303246889116698183608013454301792660596558578162468904576996099241656615624281573935451641216371333571663565181795676887159143401375403514368344194709897092258768145610446928731086788290132299003615608889945627154225709888281982929628637801472823007135235216519199712268344586150228540842519969267164563219273224820612334531226021116200255537870596543091000654931132445056832275999938781455157442322208074370691792690335893185867690109800278744306566014437537375801344662563963282384540589540398513161855683442486249301831554484926867943443 && checkSpAB 2 3 130297925207320141037565691513814235078355031172990130644029104238667869204556 && checkSpAB 2 4 15714231344784044077271159808836129086776900290900517631224983492847907095705954360310862093294483400358413761335094010919119611004344070054498753802316427173924170484494498327579447478690076936238066897825568875043970993657213671831659825460927556794983975060588687200837317642952109912087306536386959684800049138059460492057518589728185932022154197702874245254995971056733785227161970035356446416746245413171193969889322244816691910714912139464814700769234224454965550918921645579352858208847327808113301157289287204185872452458209646361133389277159001332481053166958984913109219151074526648095747550906317369248424682547027426295866021023183183956794051306408649788605642993113943474639300071488802088715462022580341360895980427390745739040366283871733552402453731672512045508769929613073235617239610322904381519863125826165858497631297393987415188369033542779860239513484736970642224150772295462353977470469123659585740667101463088330179389872951409972111440158480760052316888741223434742984105650061481692277192770645232811834951090893716502183256224286962753520501806516371618573446140268662622918883002330735716786372583053962549647857166619331872594920038628084423479801219752266620184790336380953 && checkSpAB 2 5 1308290476070549437069273578431276317335174760274757647331716015400318653261811393586556515660922723471589045806834877272178190949090253743970867634050090640073168611030732688252014740757705029971019312636573537118935752883101936917386282135358250328666880448094945836144903696098576542099204663038305243397024195111648741647581410571579526391443803281155053692035026458390860258626421506620944962856018986350763343327905454652053823522 && checkSpAB 2 6 4850029796493301285680160359606426694606986518966942223423253762151779426419821983855386406470450675284848278914124437863915720038898154724829086453982319490221642904009103162603274263924379681 && checkSpAB 2 8 4130130391568353391326127941124307017330591843233383707288707904326004742352318325332661111436729921346766263101600467181004599716364125527484795318513986867309818667636000808150996726730018445072955467786541095795639265779418295498882475350379052700342632499769828571627205852080247569992817797526815000693579300151744615449882628130 && checkSpAB 2 9 4317172958847737232943685079516759096811131063597903892834359045136450) = true := by decide +kernel
lemma cert_sg_a1 : (checkSgAB 1 1 5980241482169940801023983247516004356000808714845584942751390816251531238771649829543284737204873530102754986634189496358 && checkSgAB 1 2 429022131549204356555517078953591255050966658105949246958634462341575673001940371082902841996923922581982533603719541221750043135916550436523403602416859060857668526999647317316103091814029836207262305089940554165515601987070948831442627573527532415016482361476471901596242250225725218113337785660585890888068141030701871647454596395366248039744312141187417647224382648372209212002290756311433450404171243438820847789533649698636640142468517350918692054232520050475748191488878619280572324425278244968481108293960055762007833744546813609026531789354395501310376575685250678543003747659450682917735176028864569077270663655124298136269052792403450680873003251239318960442251023097625900453187965537814992344355710365106608759497198165392298089961070495735821254923150594564071491658685205923000214498479480447847698706106092736275892455600765502385264973646541911508228633516843219182914648706647856154122314355159927674040009478238 && checkSgAB 1 3 33562626 && checkSgAB 1 4 1739286800420002045157991140362677343077497819606167631398481278727863234032360871314485288399462981607828555398568224080028109757505516099986401195927321539272178025434416657290777940622468413378909979384427654763054507425694984483581902246283472653786774373915917685753141710196531837393681576488635107650514892816705426209562026528007358418063535948252840773479113055562643492570763891796755227072121787257476315660688162602076960065097103662776230634706864508224949945075725032085077855872733167300436360231503106690060897497695835041063404085271920041884182596035431274977367149469923524504436121135861951451456288196374507450836015614189792114706907553970324723393041345757037470982724378627341781613597127660185479755934924091849628527780502604701750 && checkSgAB 1 5 47235201364429083127858 && checkSgAB 1 6 49164 && checkSgAB 1 8 6308661636626589400420804892138823440063234745078814564871488812907869609993401125819489597349703976177684 && checkSgAB 1 9 10135576603537485) = true := by decide +kernel
lemma cert_sg_a2 : (checkSgAB 2 1 500505114018509384473608949833646580015364490136992377283679092379883714063544001619794005089054555847530246103624894133045818613934 && checkSgAB 2 2 8605590566405281612321218727261913517359586514774184355524091330159197405478800437977676750287925777080212298676655985699990155195586875496151976978948456766554107183208126829105728301783928740213444530394811643333536548992401381685342306985839028931351884474970232836860585565960066487489170600181476928614300418989477710025007103254660405697289085042505972957363275550975951002609706874184763258709708982606461240749632066290984645239500609438172443509604820214851681626030097974550945409787533051337223848792175653790794683659782344290871520083914591842426487494081345984193046962372568501501212730868210610182153490551227483152015864057862200119413245412623371134136991263429499168680608377250320342010714435158195759161575583129886470917859894281678604264525180835315566845424810590106799074259492621039546019619315196281098636251131335850358806887986945443243035893021886746437516481975169808280037365437802016894341261065389178547057817782543597489436993575470225379039776938369885160801595776577626235888347394563598629701871104129293275527854311121354040908086052792634946909270249388113705146939579224579335928329823581359891746283776739308012980692716603385314304265847330551061136817366793360480015182782575 && checkSgAB 2 3 33562626 && checkSgAB 2 4 4662125275260703190533815399524092493204556281158834345034323765707008672356394950883602064031091801774249448837047422175996202932083889670124280612740577428354185414833344840226851411548509256621970990710552220747249188876641067233459401275229630551124398376850427752116039164681267479847820644833603436985266235112340332687576851558749198294362154481410783356441842677030353382676695775320786401281110370943528202750525112119876469538981187783086739426178339199711019714989067144534589286170993715607204192708626399759062290024208183858061413235180647241280133528320358947182055811203572442140436970375524282779340867 && checkSgAB 2 5 38671983035054253047939891506525988506312493664599753798700362045132850676389175156057702112375453064147327433793561872711629612447762042293272026566892424351813 && checkSgAB 2 6 36873 && checkSgAB 2 8 2380310069482757708277905540409547583467778809637114938682424389008811288178168221597210819781429411860 && checkSgAB 2 9 453095443) = true := by decide +kernel
lemma cert_sg_a3 : (checkSgAB 3 1 73762 && checkSgAB 3 2 1237789515826 && checkSgAB 3 3 33562626 && checkSgAB 3 4 23139807663398902957752268910619 && checkSgAB 3 5 167813154 && checkSgAB 3 6 143395 && checkSgAB 3 8 167813155 && checkSgAB 3 9 1443461738572) = true := by decide +kernel
lemma cert_sg_a4 : (checkSgAB 4 1 867524994772655598935885325391652867889440512485978624367767752165846344413283587617689725547338465172227863263123721194964108641329358 && checkSgAB 4 2 3814238823061534178350056866788937994829303205655859606156213141741798005948960213974626676357125237191940392452669551280155031530551618733247895492265143312322939848934653453667134082090504448210696966389596888230458431210463921725120989037214677817296411238532950243535542094543087655058669272959130356152588442051955841102939992756281256588732275584133383079313621499313787936155566811932671220850958508927545931348884286358690492901759680078951132427121298440608282015465456787718986043863410110411674564163232699222662911075150613375072538643935752689556657489687329529355145914463544470056698782652905795747516218420167376523942610008557201355093170676745373538185747172677739954237 && checkSgAB 4 3 33562626 && checkSgAB 4 4 2007169190249185133985572436468550910972378884351591169109793534928897458424385624384031193416081984228957224914865595321800030426682960050720313093370894107203582096979970405991971234730057509285843056118656232494537086842899772187803979734110743178021383625174883973442329509844544834901409083496628893391553670254496642027565532343423183164068630289371760893013578598309712217068649731210364838828192393626711805091225012839930427472364340334905802556318229163386196017810383468317388892 && checkSgAB 4 5 2717917738086767313310209019301706191507720592100502134714460083687822074533784527793925978583207112830979832021240800985898732662708721648578668444709047310569699280605261 && checkSgAB 4 6 106522 && checkSgAB 4 8 507769645494937432472076127735829934138 && checkSgAB 4 9 436314137) = true := by decide +kernel
lemma cert_sg_a5 : (checkSgAB 5 1 12106311190949962 && checkSgAB 5 2 795617580692722321794924056245735404682440006102170623418991768945591758451247317246805076683458276662920111544679029701673489274073823396051571962537083544447885722175604801165695640369994306187074692379530348800268174871748690838726623743365610255254975179579820998147994551644949334574224849573297137290100711212479989607318114857670246146435923749051983404947501801829337994137584599375082037435085986583194428468543791329996594354330921426269002422780454984154386196269642614628737213 && checkSgAB 5 3 33562626 && checkSgAB 5 4 62015030212499088992826190527802325209061289727746207697545435383067786576383543361238813516857029889050402299698995716521427716775581066582255745202400606337678506225736808065402922064232456577845997619092200128724372950442104027325255934114260056258292623930782321741671478908191924261 && checkSgAB 5 5 3245978321283437619941854208307250 && checkSgAB 5 6 139298 && checkSgAB 5 8 54166934329831816424722675209788949584714476696107443601569386792288792778554734575156455029251046671813400540818294616282578964 && checkSgAB 5 9 167813154) = true := by decide +kernel
lemma cert_sg_a6 : (checkSgAB 6 1 123117507495755470382516326186522044070128441785049412412552061663075348492460 && checkSgAB 6 2 900048561610958156394507312176156841590461135368744052816621618 && checkSgAB 6 3 33562626 && checkSgAB 6 4 1064268591303413760419763000275384128933874489541880270941353078871922913790477745911393525896979345380712514433691691 && checkSgAB 6 5 6327949443349593535351971876825879909326789324271474535884992793831523532710013463513891821430731419389974970913869045650216648818974797884 && checkSgAB 6 6 106522 && checkSgAB 6 8 2047277749313055393078751672147544001709071156246171099765842110083279597341300554612665501913119814972871490183639451329909215731573600276 && checkSgAB 6 9 285282337) = true := by decide +kernel
lemma cert_sg_a8 : (checkSgAB 8 1 9488489431683546928266988555837203048127730782652843439680332989754106007243584842416300 && checkSgAB 8 2 1815447996002792273639827016676367938857351570326760862188517774580787634193389739887473682511895816820783160840083011782718380948347297357333935713166614714440460947776107188471816626269512183726002114824128958832728498183289282211975344799964 && checkSgAB 8 3 33562626 && checkSgAB 8 4 33244334909183393002669170116505210922 && checkSgAB 8 5 19058299183313392170442491204561591192402142043090328775767319258820222392469090983075907430841661034394583312918108492061746803741424382464220 && checkSgAB 8 6 102425 && checkSgAB 8 8 30043738473627959498344930925471073421957321239521202960333693489890832475 && checkSgAB 8 9 419532834) = true := by decide +kernel
lemma cert_sg_a9 : (checkSgAB 9 1 167845914 && checkSgAB 9 2 39208907491164430426 && checkSgAB 9 3 33562626 && checkSgAB 9 4 9853342725582873 && checkSgAB 9 5 687362646050 && checkSgAB 9 6 73746 && checkSgAB 9 8 1924615381034 && checkSgAB 9 9 570564674) = true := by decide +kernel

lemma hit_box (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hp1 : 1 ≤ p) (hp9 : p ≤ 9) (hg1 : 1 ≤ g) (hg9 : g ≤ 9) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  by_cases hpr : o1Pruned a b c p g = true
  · exact o1Pruned_hit a b c p g ha hb hc hp1 hg1 hpr
  · obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have ha7 : a ≠ 7 := by
      intro h; apply hpr; simp [o1Pruned, h]
    have hb7 : b ≠ 7 := by
      intro h; apply hpr; simp [o1Pruned, h]
    have dispatch_b : ∀ {a0 : ℕ} {x1 x2 x3 x4 x5 x6 x8 x9 : ℕ},
        a = a0 →
        (checkBoxAB a0 1 x1 && checkBoxAB a0 2 x2 && checkBoxAB a0 3 x3 &&
         checkBoxAB a0 4 x4 && checkBoxAB a0 5 x5 && checkBoxAB a0 6 x6 &&
         checkBoxAB a0 8 x8 && checkBoxAB a0 9 x9) = true →
        ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
      intro a0 x1 x2 x3 x4 x5 x6 x8 x9 hEq hCert
      subst a0
      simp only [Bool.and_eq_true] at hCert
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩ := hCert
      interval_cases b
      · exact checkBoxC_sound a 1 9 x1 h1 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 2 9 x2 h2 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 3 9 x3 h3 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 4 9 x4 h4 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 5 9 x5 h5 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 6 9 x6 h6 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact (hb7 rfl).elim
      · exact checkBoxC_sound a 8 9 x8 h8 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
      · exact checkBoxC_sound a 9 9 x9 h9 c p g hc1 hc9 hp1 hp9 hg1 hg9 hpr
    interval_cases a
    · exact dispatch_b rfl cert_box_a1
    · exact dispatch_b rfl cert_box_a2
    · exact dispatch_b rfl cert_box_a3
    · exact dispatch_b rfl cert_box_a4
    · exact dispatch_b rfl cert_box_a5
    · exact dispatch_b rfl cert_box_a6
    · exact (ha7 rfl).elim
    · exact dispatch_b rfl cert_box_a8
    · exact dispatch_b rfl cert_box_a9

lemma hit_sp (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hp1 : 1 ≤ p) (hp9 : p ≤ 9) (hg10 : 10 ≤ g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  by_cases hpr : o1Pruned a b c p 10 = true
  · have hpr' : o1Pruned a b c p g = true := by
      unfold o1Pruned at hpr ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpr ⊢
      rcases hpr with (((((h1 | h2) | h3) | ⟨h4a, h4b⟩) | ⟨h5a, h5b⟩) | ⟨⟨h6a, h6b⟩, h7⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr ⟨h4a, h4b⟩))
      · exact Or.inl (Or.inr ⟨h5a, by omega⟩)
      · exact Or.inr ⟨⟨h6a, h6b⟩, by omega⟩
    exact o1Pruned_hit a b c p g ha hb hc hp1 (by omega) hpr'
  · obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have hb7 : b ≠ 7 := by intro h; apply hpr; simp [o1Pruned, h]
    have ha12 : a = 1 ∨ a = 2 := by
      interval_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals exfalso; apply hpr; simp [o1Pruned, aNeed]
    have dispatch_b : ∀ {a0 : ℕ} {x1 x2 x3 x4 x5 x6 x8 x9 : ℕ},
        a = a0 →
        (checkSpAB a0 1 x1 && checkSpAB a0 2 x2 && checkSpAB a0 3 x3 &&
         checkSpAB a0 4 x4 && checkSpAB a0 5 x5 && checkSpAB a0 6 x6 &&
         checkSpAB a0 8 x8 && checkSpAB a0 9 x9) = true →
        ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
      intro a0 x1 x2 x3 x4 x5 x6 x8 x9 hEq hCert
      subst a0
      simp only [Bool.and_eq_true] at hCert
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩ := hCert
      interval_cases b
      · exact checkSpC_sound a 1 9 x1 h1 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 2 9 x2 h2 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 3 9 x3 h3 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 4 9 x4 h4 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 5 9 x5 h5 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 6 9 x6 h6 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact (hb7 rfl).elim
      · exact checkSpC_sound a 8 9 x8 h8 c p g hc1 hc9 hp1 hp9 hg10 hpr
      · exact checkSpC_sound a 9 9 x9 h9 c p g hc1 hc9 hp1 hp9 hg10 hpr
    rcases ha12 with rfl | rfl
    · exact dispatch_b rfl cert_sp_a1
    · exact dispatch_b rfl cert_sp_a2

lemma hit_sg (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hp10 : 10 ≤ p) (hg1 : 1 ≤ g) (hg9 : g ≤ 9) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  by_cases hpr : o1Pruned a b c 10 g = true
  · have hpr' : o1Pruned a b c p g = true := by
      unfold o1Pruned at hpr ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpr ⊢
      rcases hpr with (((((h1 | h2) | h3) | ⟨h4a, h4b⟩) | ⟨h5a, h5b⟩) | ⟨⟨h6a, h6b⟩, h7⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr ⟨h4a, by omega⟩))
      · exact Or.inl (Or.inr ⟨h5a, h5b⟩)
      · exact Or.inr ⟨⟨h6a, by omega⟩, by omega⟩
    exact o1Pruned_hit a b c p g ha hb hc (by omega) hg1 hpr'
  · obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hb9⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have ha7 : a ≠ 7 := by intro h; apply hpr; simp [o1Pruned, h]
    have hb7 : b ≠ 7 := by intro h; apply hpr; simp [o1Pruned, h]
    have hc2 : c ≤ 2 := by
      interval_cases c
      · omega
      · omega
      all_goals exfalso; apply hpr; simp [o1Pruned, cNeed]
    have dispatch_b : ∀ {a0 : ℕ} {x1 x2 x3 x4 x5 x6 x8 x9 : ℕ},
        a = a0 →
        (checkSgAB a0 1 x1 && checkSgAB a0 2 x2 && checkSgAB a0 3 x3 &&
         checkSgAB a0 4 x4 && checkSgAB a0 5 x5 && checkSgAB a0 6 x6 &&
         checkSgAB a0 8 x8 && checkSgAB a0 9 x9) = true →
        ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
      intro a0 x1 x2 x3 x4 x5 x6 x8 x9 hEq hCert
      subst a0
      simp only [Bool.and_eq_true] at hCert
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩ := hCert
      interval_cases b
      · exact checkSgC_sound a 1 2 x1 h1 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 2 2 x2 h2 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 3 2 x3 h3 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 4 2 x4 h4 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 5 2 x5 h5 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 6 2 x6 h6 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact (hb7 rfl).elim
      · exact checkSgC_sound a 8 2 x8 h8 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
      · exact checkSgC_sound a 9 2 x9 h9 c p g hc1 hc2 hc9 hp10 hg1 hg9 hpr
    interval_cases a
    · exact dispatch_b rfl cert_sg_a1
    · exact dispatch_b rfl cert_sg_a2
    · exact dispatch_b rfl cert_sg_a3
    · exact dispatch_b rfl cert_sg_a4
    · exact dispatch_b rfl cert_sg_a5
    · exact dispatch_b rfl cert_sg_a6
    · exact (ha7 rfl).elim
    · exact dispatch_b rfl cert_sg_a8
    · exact dispatch_b rfl cert_sg_a9

end OeisA391205R2H1

theorem OMA.solution : OMA.R_oeis_a391205_R2.H1 := by
  intro a b c p g ha hb hc hp hg _ _
  by_cases hp10 : 10 ≤ p
  · by_cases hg10 : 10 ≤ g
    · exact OeisA391205R2H1.hit_large a b c p g ha hb hc hp10 hg10
    · exact OeisA391205R2H1.hit_sg a b c p g ha hb hc hp10 hg (by omega)
  · by_cases hg10 : 10 ≤ g
    · exact OeisA391205R2H1.hit_sp a b c p g ha hb hc hp (by omega) hg10
    · exact OeisA391205R2H1.hit_box a b c p g ha hb hc hp (by omega) hg (by omega)
