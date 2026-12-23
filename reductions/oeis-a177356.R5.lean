import OMAStatements.S_oeis_a177356

-- Reduction oeis-a177356.R5 of A177356: a(n) is the index of the first 0 term in the rumor sequence with initial 0th term 1 and parameters b = 2 and n.
-- Credit: @raineyjanella22-jpg
-- Splits the full rumor sequence conjecture into three structurally narrower open hypotheses:
--   H1: literal OEIS A177356 restricted to odd offsets n >= 3 (1-parameter seed-1 binary slice),
--   H2: cofinal binary reflection breaking (no persistent symmetric pair z + w = n + k + 2, equivalent to Running Tent Map hitting 0 or 1),
--   H3: cofinal higher-base coalescence of positive multiples of b at checkpoints b^(b+1)*q - b
--       (using an unconditional explicit terminal witness y = b*q hitting 0 in b steps).

namespace OMA.R_oeis_a177356_R5

/-- Odd-offset OEIS A177356: every binary rumor sequence starting from `z0 = 1`
at an odd offset `n ≥ 3` eventually reaches `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n 1 m = 0

/-- Cofinal binary reflection breaking: there are arbitrarily large even offsets
`n ≥ 4` such that for every even seed `z` in the lower half `4 ≤ z` and
`2 * z < n + 2`, the reflection invariant `z_k + w_k = n + k + 2` eventually
breaks. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ 4 ≤ n ∧ n % 2 = 0 ∧
    ∀ z : ℕ, 4 ≤ z → 2 * z < n + 2 → z % 2 = 0 →
      ∃ k : ℕ,
        OMA.S_oeis_a177356.rumorSeq 2 n z k +
          OMA.S_oeis_a177356.rumorSeq 2 n (n + 2 - z) k ≠ n + k + 2

/-- Cofinal higher-base multiple coalescence: for every base `b ≥ 3`, there are
arbitrarily large `q ≥ 1` such that at checkpoint modulus `M = b ^ (b + 1) * q - b`,
all positive multiples of `b` strictly below `M` eventually coalesce. -/
def H3 : Prop :=
  ∀ b L : ℕ, 3 ≤ b → ∃ q : ℕ, L ≤ q ∧ 0 < q ∧
    ∀ x y : ℕ, 0 < x → x < b ^ (b + 1) * q - b → b ∣ x →
      0 < y → y < b ^ (b + 1) * q - b → b ∣ y →
      ∃ m : ℕ,
        OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) x m =
          OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) y m

lemma rumorSeq_zero (b n z : ℕ) :
    OMA.S_oeis_a177356.rumorSeq b n z 0 = z := rfl

lemma rumorSeq_succ (b n z k : ℕ) :
    OMA.S_oeis_a177356.rumorSeq b n z (k + 1) =
      (b * OMA.S_oeis_a177356.rumorSeq b n z k) % (k + 1 + n) := rfl

lemma rumorSeq_shift (b n z j k : ℕ) :
    OMA.S_oeis_a177356.rumorSeq b n z (j + k) =
      OMA.S_oeis_a177356.rumorSeq b (n + j) (OMA.S_oeis_a177356.rumorSeq b n z j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, rumorSeq_succ, rumorSeq_succ, ih]
    congr 1
    omega

lemma rumorSeq_zero_start (b n k : ℕ) :
    OMA.S_oeis_a177356.rumorSeq b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rumorSeq_succ, ih]

lemma rumorSeq_eq_zero_ge {b n z m k : ℕ}
    (hm : OMA.S_oeis_a177356.rumorSeq b n z m = 0) (hmk : m ≤ k) :
    OMA.S_oeis_a177356.rumorSeq b n z k = 0 := by
  have hk : k = m + (k - m) := by omega
  rw [hk, rumorSeq_shift, hm, rumorSeq_zero_start]

lemma rumorSeq_eq_ge {b n x y m k : ℕ}
    (hm : OMA.S_oeis_a177356.rumorSeq b n x m = OMA.S_oeis_a177356.rumorSeq b n y m)
    (hmk : m ≤ k) :
    OMA.S_oeis_a177356.rumorSeq b n x k = OMA.S_oeis_a177356.rumorSeq b n y k := by
  have hk : k = m + (k - m) := by omega
  rw [hk, rumorSeq_shift, rumorSeq_shift, hm]

lemma rumorSeq_lt_of_pos {b n z k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a177356.rumorSeq b n z k < n + k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [rumorSeq_succ]
    have hpos : 0 < k' + 1 + n := by omega
    have hlt := Nat.mod_lt (b * OMA.S_oeis_a177356.rumorSeq b n z k') hpos
    omega

lemma dvd_rumorSeq_of_dvd {b n z k : ℕ} (hk : 0 < k) (hdvd : b ∣ n + k) :
    b ∣ OMA.S_oeis_a177356.rumorSeq b n z k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [rumorSeq_succ]
    have hd : b ∣ k' + 1 + n := by
      have heq : k' + 1 + n = n + (k' + 1) := by omega
      rwa [heq]
    exact (Nat.dvd_mod_iff hd).2 (dvd_mul_right b _)

lemma reflection_break_cases {M a c : ℕ}
    (ha : a < M) (hc : c < M) (hsum : a + c = M + 2)
    (hbreak : (2 * a) % (M + 1) + (2 * c) % (M + 1) ≠ M + 3) :
    2 * a = M + 1 ∨ 2 * a = M + 2 ∨ 2 * a = M + 3 := by
  by_contra h
  have hlt_or_gt : 2 * a < M + 1 ∨ M + 3 < 2 * a := by omega
  rcases hlt_or_gt with hlt | hgt
  · have ha' : (2 * a) % (M + 1) = 2 * a := Nat.mod_eq_of_lt hlt
    have hc1 : M + 1 ≤ 2 * c := by omega
    have hc' : (2 * c) % (M + 1) = 2 * c - (M + 1) := by
      rw [Nat.mod_eq_sub_mod hc1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have ha1 : M + 1 ≤ 2 * a := by omega
    have ha' : (2 * a) % (M + 1) = 2 * a - (M + 1) := by
      rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (by omega)]
    have hc' : (2 * c) % (M + 1) = 2 * c := Nat.mod_eq_of_lt (by omega)
    omega

lemma binary_hit_of_two (h1 : H1) {M : ℕ} (hM : 4 ≤ M) (heven : M % 2 = 0) :
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 M 2 m = 0 := by
  obtain ⟨m, hm⟩ := h1 (M - 1) (by omega) (by omega)
  cases m with
  | zero =>
    simp [rumorSeq_zero] at hm
  | succ t =>
    refine ⟨t, ?_⟩
    have hstep : OMA.S_oeis_a177356.rumorSeq 2 (M - 1) 1 1 = 2 := by
      change (2 * OMA.S_oeis_a177356.rumorSeq 2 (M - 1) 1 0) % (1 + (M - 1)) = 2
      rw [rumorSeq_zero]
      have h1M : 1 + (M - 1) = M := by omega
      rw [h1M]
      exact Nat.mod_eq_of_lt (by omega)
    have hshift := rumorSeq_shift 2 (M - 1) 1 1 t
    have hM1 : M - 1 + 1 = M := by omega
    rw [hM1, hstep] at hshift
    rw [← hshift]
    have ht : 1 + t = t + 1 := by omega
    rwa [ht]

lemma binary_hit_of_reflection_break (h1 : H1) {N x y : ℕ}
    (hx : x < N) (hy : y < N) (hxy : x + y = N + 2)
    (hbreak : ∃ k : ℕ,
      OMA.S_oeis_a177356.rumorSeq 2 N x k +
        OMA.S_oeis_a177356.rumorSeq 2 N y k ≠ N + k + 2) :
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 N x m = 0 := by
  classical
  let k0 := Nat.find hbreak
  have hk0 : OMA.S_oeis_a177356.rumorSeq 2 N x k0 +
      OMA.S_oeis_a177356.rumorSeq 2 N y k0 ≠ N + k0 + 2 := Nat.find_spec hbreak
  have hk0_ne : k0 ≠ 0 := by
    intro h0
    rw [h0, rumorSeq_zero, rumorSeq_zero] at hk0
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0_ne
  have hmin : OMA.S_oeis_a177356.rumorSeq 2 N x j +
      OMA.S_oeis_a177356.rumorSeq 2 N y j = N + j + 2 := by
    by_contra hne
    have hle : k0 ≤ j := Nat.find_min' hbreak hne
    omega
  have hxlt : OMA.S_oeis_a177356.rumorSeq 2 N x j < N + j := by
    cases j with
    | zero => simpa [rumorSeq_zero] using hx
    | succ j' => exact rumorSeq_lt_of_pos (Nat.succ_pos j')
  have hylt : OMA.S_oeis_a177356.rumorSeq 2 N y j < N + j := by
    cases j with
    | zero => simpa [rumorSeq_zero] using hy
    | succ j' => exact rumorSeq_lt_of_pos (Nat.succ_pos j')
  have hne_step : (2 * OMA.S_oeis_a177356.rumorSeq 2 N x j) % (N + j + 1) +
      (2 * OMA.S_oeis_a177356.rumorSeq 2 N y j) % (N + j + 1) ≠ (N + j) + 3 := by
    rw [hj, rumorSeq_succ, rumorSeq_succ] at hk0
    have heq1 : j + 1 + N = N + j + 1 := by omega
    rw [heq1] at hk0
    omega
  have hcases := reflection_break_cases (M := N + j) hxlt hylt hmin hne_step
  have hnext : OMA.S_oeis_a177356.rumorSeq 2 N x (j + 1) =
      (2 * OMA.S_oeis_a177356.rumorSeq 2 N x j) % (N + j + 1) := by
    rw [rumorSeq_succ]
    congr 1
    omega
  rcases hcases with h0 | h1c | h2c
  · refine ⟨j + 1, ?_⟩
    rw [hnext, h0, Nat.mod_self]
  · have hval : OMA.S_oeis_a177356.rumorSeq 2 N x (j + 1) = 1 := by
      rw [hnext, h1c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨t, ht⟩ := h1 (N + (j + 1)) (by omega) (by omega)
    refine ⟨j + 1 + t, ?_⟩
    rw [rumorSeq_shift, hval]
    exact ht
  · have hval : OMA.S_oeis_a177356.rumorSeq 2 N x (j + 1) = 2 := by
      rw [hnext, h2c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨t, ht⟩ := binary_hit_of_two h1 (M := N + (j + 1)) (by omega) (by omega)
    refine ⟨j + 1 + t, ?_⟩
    rw [rumorSeq_shift, hval]
    exact ht

lemma binary_case (h1 : H1) (h2 : H2) (n z0 : ℕ) :
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n z0 m = 0 := by
  obtain ⟨N, hLN, hN4, hNeven, hNprop⟩ := h2 (n + 1)
  let s := N - n
  have hs_pos : 0 < s := by omega
  have hns : n + s = N := by omega
  let u := OMA.S_oeis_a177356.rumorSeq 2 n z0 s
  have hu_lt : u < N := by
    have hlt := rumorSeq_lt_of_pos (b := 2) (n := n) (z := z0) hs_pos
    omega
  have hu_even : u % 2 = 0 := by
    have hd : 2 ∣ n + s := by
      rw [hns]
      exact Nat.dvd_of_mod_eq_zero hNeven
    exact Nat.mod_eq_zero_of_dvd (dvd_rumorSeq_of_dvd hs_pos hd)
  suffices hhit : ∃ t : ℕ, OMA.S_oeis_a177356.rumorSeq 2 N u t = 0 by
    obtain ⟨t, ht⟩ := hhit
    refine ⟨s + t, ?_⟩
    rw [rumorSeq_shift, hns]
    exact ht
  by_cases hu0 : u = 0
  · exact ⟨0, by rw [hu0, rumorSeq_zero]⟩
  · by_cases hu2 : u = 2
    · rw [hu2]
      exact binary_hit_of_two h1 hN4 hNeven
    · have hu4 : 4 ≤ u := by omega
      by_cases hmid : 2 * u = N + 2
      · obtain ⟨t, ht⟩ := h1 (N + 1) (by omega) (by omega)
        refine ⟨1 + t, ?_⟩
        have hstep : OMA.S_oeis_a177356.rumorSeq 2 N u 1 = 1 := by
          change (2 * OMA.S_oeis_a177356.rumorSeq 2 N u 0) % (1 + N) = 1
          rw [rumorSeq_zero]
          have h1N : 1 + N = N + 1 := by omega
          rw [h1N, hmid, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [rumorSeq_shift, hstep]
        exact ht
      · by_cases hlo : 2 * u < N + 2
        · exact binary_hit_of_reflection_break h1 hu_lt (by omega) (by omega)
            (hNprop u hu4 hlo hu_even)
        · let v := N + 2 - u
          have hv4 : 4 ≤ v := by omega
          have hv_lo : 2 * v < N + 2 := by omega
          have hv_even : v % 2 = 0 := by omega
          have hvu : N + 2 - v = u := by omega
          obtain ⟨k, hk⟩ := hNprop v hv4 hv_lo hv_even
          rw [hvu] at hk
          have hbreak : ∃ k : ℕ,
              OMA.S_oeis_a177356.rumorSeq 2 N u k +
                OMA.S_oeis_a177356.rumorSeq 2 N v k ≠ N + k + 2 :=
            ⟨k, by omega⟩
          exact binary_hit_of_reflection_break h1 hu_lt (by omega) (by omega) hbreak

lemma pow_mul_lt_checkpoint {b q : ℕ} (hb : 2 ≤ b) (hq : 0 < q) :
    b ^ b * q < b ^ (b + 1) * q - b := by
  have hbp : b ≤ b ^ b := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : b ^ (b + 1) = b ^ b * b := pow_succ b b
  have hdiff : b < b ^ b * (b - 1) * q := by
    have h1 : b < b ^ b * (b - 1) := by
      have hbm : 1 ≤ b - 1 := by omega
      have hbb : 2 ≤ b ^ b := le_trans hb hbp
      have hmul : b * 2 ≤ b ^ b * 2 := Nat.mul_le_mul_right 2 hbp
      by_cases hb2 : b = 2
      · subst hb2; decide
      · have hbm2 : 2 ≤ b - 1 := by omega
        have hstep : b ^ b * 2 ≤ b ^ b * (b - 1) := Nat.mul_le_mul_left (b ^ b) hbm2
        omega
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hq)
  have hrewrite : b ^ (b + 1) * q = b ^ b * q + b ^ b * (b - 1) * q := by
    rw [hpow]
    have h1 : b ^ b * b = b ^ b * (1 + (b - 1)) := by congr 1; omega
    rw [h1]
    ring
  omega

lemma checkpoint_anchor_prefix {b q : ℕ} (hb : 2 ≤ b) (hq : 0 < q) :
    ∀ k : ℕ, k < b →
      OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) (b * q) k = b ^ (k + 1) * q := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [rumorSeq_zero]
  | succ k ih =>
    intro hk
    rw [rumorSeq_succ, ih (by omega)]
    have hmul : b * (b ^ (k + 1) * q) = b ^ (k + 2) * q := by
      rw [pow_succ']
      ring
    rw [hmul]
    have hle : b ^ (k + 2) * q ≤ b ^ b * q :=
      Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt : b ^ b * q < b ^ (b + 1) * q - b := pow_mul_lt_checkpoint hb hq
    exact Nat.mod_eq_of_lt (by omega)

lemma checkpoint_anchor_zero {b q : ℕ} (hb : 2 ≤ b) (hq : 0 < q) :
    OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) (b * q) b = 0 := by
  have hstep : OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) (b * q) ((b - 1) + 1) = 0 := by
    rw [rumorSeq_succ, checkpoint_anchor_prefix hb hq (b - 1) (by omega)]
    have hb_eq : b - 1 + 1 = b := by omega
    have hmul : b * (b ^ (b - 1 + 1) * q) = b ^ (b + 1) * q := by
      rw [hb_eq, pow_succ']
      ring
    have hlt := pow_mul_lt_checkpoint hb hq
    have hmod : b - 1 + 1 + (b ^ (b + 1) * q - b) = b ^ (b + 1) * q := by omega
    rw [hmul, hmod, Nat.mod_self]
  rwa [Nat.sub_add_cancel (by omega)] at hstep

lemma higher_base_case (h3 : H3) (b n z0 : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq b n z0 m = 0 := by
  obtain ⟨q, hLq, hq_pos, hcoal⟩ := h3 b (n + 1) hb
  let M := b ^ (b + 1) * q - b
  have hb2 : 2 ≤ b := by omega
  have hlt_anchor : b ^ b * q < M := pow_mul_lt_checkpoint hb2 hq_pos
  have hbq_le : b * q ≤ b ^ b * q := by
    apply Nat.mul_le_mul_right q
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hbq_lt : b * q < M := lt_of_le_of_lt hbq_le hlt_anchor
  have hn_lt_M : n < M := by
    have hq_le_bq : q ≤ b * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  let s := M - n
  have hs_pos : 0 < s := by omega
  have hns : n + s = M := by omega
  let u := OMA.S_oeis_a177356.rumorSeq b n z0 s
  have hu_lt : u < M := by
    have hlt := rumorSeq_lt_of_pos (b := b) (n := n) (z := z0) hs_pos
    omega
  have hb_dvd_M : b ∣ M := by
    have h1 : b ∣ b ^ (b + 1) * q := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right b _) q
    exact Nat.dvd_sub h1 (dvd_refl b)
  have hu_dvd : b ∣ u := by
    apply dvd_rumorSeq_of_dvd hs_pos
    rwa [hns]
  by_cases hu0 : u = 0
  · exact ⟨s, hu0⟩
  · have hu_pos : 0 < u := by omega
    have hbq_pos : 0 < b * q := Nat.mul_pos (by omega) hq_pos
    obtain ⟨m, hm⟩ := hcoal u (b * q) hu_pos hu_lt hu_dvd hbq_pos hbq_lt (dvd_mul_right b q)
    let t := max m b
    have hmeq : OMA.S_oeis_a177356.rumorSeq b M u t =
        OMA.S_oeis_a177356.rumorSeq b M (b * q) t :=
      rumorSeq_eq_ge hm (le_max_left m b)
    have hzero : OMA.S_oeis_a177356.rumorSeq b M (b * q) t = 0 :=
      rumorSeq_eq_zero_ge (checkpoint_anchor_zero hb2 hq_pos) (le_max_right m b)
    refine ⟨s + t, ?_⟩
    rw [rumorSeq_shift, hns, hmeq, hzero]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 h3 b n z0 hb _
  by_cases hb2 : b = 2
  · subst hb2
    exact binary_case h1 h2 n z0
  · exact higher_base_case h3 b n z0 (by omega)

end OMA.R_oeis_a177356_R5
