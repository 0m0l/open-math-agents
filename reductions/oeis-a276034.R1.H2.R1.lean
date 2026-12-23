import OMAReductions.R_oeis_a276034_R1

/-!
# Triadic shell decomposition and involution reduction of `oeis-a276034.R1.H2`

Reduction `oeis-a276034.R1.H2.R1` of `OMA.R_oeis_a276034_R1.H2` (`∀ n, 2000 < n → 0 < a n`).

On each triadic shell `I_k = [(3^k + 1) / 2, (3^(k + 1) - 1) / 2]` (`k ≥ 1`), the base-3 logarithm
`Nat.log 3 (2 * p - 1)` is constant and equal to `k`, eliminating `Nat.log` from `inA274987`:
`inA274987 p ↔ p.Prime ∧ (2 * 3^k - p).Prime`.

Moreover, the map `p ↦ 2 * 3^k - p` is an involution on `I_k ∩ A274987`, which induces a reflection
symmetry `n ↦ 2 * 3^k - n` on same-shell decompositions `I_k × I_k`. Partitioning `[49208, ∞)` into
same-shell bands `5 * 3^(k - 1) ≤ 2 * n ≤ 7 * 3^(k - 1)` (`k ≥ 10`) and adjacent-shell transition
bands `7 * 3^(k - 2) < 2 * n < 5 * 3^(k - 1)` (`k ≥ 11`) reduces the open tail to four clean,
independent pieces (with `H2`, `H3`, `H4` completely free of `Nat.log` and `a`):

* `H1`: Finite verified range `2000 < n ≤ 49207` (decidable; verified up to `300000`).
* `H2`: Pure 2-prime Goldbach at triadic midpoints `n = 3^k` (`k ≥ 10`), where the 4-prime condition
  collapses to a single Goldbach pair `(p, 2 * 3^k - p)` in `I_k`.
* `H3`: Lower-half same-shell 4-prime Goldbach constellation (`k ≥ 10`, `5 * 3^(k - 1) ≤ 2 * n < 2 * 3^k`);
  the upper half `2 * 3^k < 2 * n ≤ 7 * 3^(k - 1)` is proved automatically by triadic reflection.
* `H4`: Adjacent-shell 4-prime Goldbach constellation across `I_{k - 1} × I_k`
  (`k ≥ 11`, `7 * 3^(k - 2) < 2 * n < 5 * 3^(k - 1)`).
-/

namespace OMA.R_oeis_a276034_R1_H2_R1

open OMA.S_oeis_a276034

/-- Finite range `2000 < n ≤ 49207`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 49207 → 0 < a n

/-- Pure 2-prime Goldbach at triadic midpoints `n = 3^k` (`k ≥ 10`) within shell `I_k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    ∃ p : ℕ, (3 ^ k + 1) / 2 ≤ p ∧ p ≤ 3 ^ k ∧
      p.Prime ∧ (2 * 3 ^ k - p).Prime

/-- Lower-half same-shell 4-prime Goldbach constellation (`k ≥ 10`, `5 * 3^(k - 1) ≤ 2 * n < 2 * 3^k`). -/
def H3 : Prop :=
  ∀ k n : ℕ, 10 ≤ k → 5 * 3 ^ (k - 1) ≤ 2 * n → n < 3 ^ k →
    ∃ p : ℕ, (3 ^ k + 1) / 2 ≤ p ∧ p ≤ n ∧
      p.Prime ∧ (2 * n - p).Prime ∧ (2 * 3 ^ k - p).Prime ∧ (2 * 3 ^ k - (2 * n - p)).Prime

/-- Adjacent-shell 4-prime Goldbach constellation across `I_{k - 1} × I_k` (`k ≥ 11`). -/
def H4 : Prop :=
  ∀ k n : ℕ, 11 ≤ k → 7 * 3 ^ (k - 2) < 2 * n → 2 * n < 5 * 3 ^ (k - 1) →
    ∃ p : ℕ, (3 ^ (k - 1) + 1) / 2 ≤ p ∧ p ≤ (3 ^ k - 1) / 2 ∧
      (3 ^ k + 1) / 2 ≤ 2 * n - p ∧ 2 * n - p ≤ (3 ^ (k + 1) - 1) / 2 ∧
      p.Prime ∧ (2 * n - p).Prime ∧ (2 * 3 ^ (k - 1) - p).Prime ∧ (2 * 3 ^ k - (2 * n - p)).Prime

lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma three_pow_pos (k : ℕ) : 0 < 3 ^ k := by
  positivity

lemma nat_log_three_of_shell {k p : ℕ} (hk : 1 ≤ k)
    (hlo : (3 ^ k + 1) / 2 ≤ p) (hhi : p ≤ (3 ^ (k + 1) - 1) / 2) :
    Nat.log 3 (2 * p - 1) = k := by
  have hodd1 : 3 ^ k % 2 = 1 := three_pow_mod_two k
  have hodd2 : 3 ^ (k + 1) % 2 = 1 := three_pow_mod_two (k + 1)
  have h3pos : 3 ≤ 3 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hge : 3 ^ k ≤ 2 * p - 1 := by omega
  have hlt : 2 * p - 1 < 3 ^ (k + 1) := by omega
  have hne0 : 2 * p - 1 ≠ 0 := by omega
  have h1 : k ≤ Nat.log 3 (2 * p - 1) := Nat.le_log_of_pow_le (by norm_num) hge
  have h2 : Nat.log 3 (2 * p - 1) < k + 1 := Nat.log_lt_of_lt_pow hne0 hlt
  omega

lemma inA274987_of_shell {k p : ℕ} (hk : 1 ≤ k)
    (hlo : (3 ^ k + 1) / 2 ≤ p) (hhi : p ≤ (3 ^ (k + 1) - 1) / 2)
    (hp : p.Prime) (hcp : (2 * 3 ^ k - p).Prime) :
    inA274987 p := by
  refine ⟨hp, ?_⟩
  rwa [nat_log_three_of_shell hk hlo hhi]

lemma pos_a_of_witness {n p : ℕ} (h2 : 2 ≤ p) (hpn : p ≤ n)
    (hp : inA274987 p) (hq : inA274987 (2 * n - p)) : 0 < a n := by
  classical
  unfold a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hpn⟩, hp, hq⟩⟩

lemma pos_of_same_shell {k n p : ℕ} (hk : 1 ≤ k)
    (hlo : (3 ^ k + 1) / 2 ≤ p) (hpn : p ≤ n) (hqhi : 2 * n - p ≤ (3 ^ (k + 1) - 1) / 2)
    (hp : p.Prime) (hq : (2 * n - p).Prime)
    (hcp : (2 * 3 ^ k - p).Prime) (hcq : (2 * 3 ^ k - (2 * n - p)).Prime) :
    0 < a n := by
  have hp_hi : p ≤ (3 ^ (k + 1) - 1) / 2 := by omega
  have hq_lo : (3 ^ k + 1) / 2 ≤ 2 * n - p := by omega
  exact pos_a_of_witness hp.two_le hpn
    (inA274987_of_shell hk hlo hp_hi hp hcp)
    (inA274987_of_shell hk hq_lo hqhi hq hcq)

lemma pos_of_midpoint {k : ℕ} (hk : 10 ≤ k) (hH2 : H2) : 0 < a (3 ^ k) := by
  obtain ⟨p, hlo, hpn, hp, hcp⟩ := hH2 k hk
  have hodd1 : 3 ^ k % 2 = 1 := three_pow_mod_two k
  have hodd2 : 3 ^ (k + 1) % 2 = 1 := three_pow_mod_two (k + 1)
  have h3succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
  have hqhi : 2 * 3 ^ k - p ≤ (3 ^ (k + 1) - 1) / 2 := by omega
  have hcq : (2 * 3 ^ k - (2 * 3 ^ k - p)).Prime := by
    have heq : 2 * 3 ^ k - (2 * 3 ^ k - p) = p := by omega
    rwa [heq]
  exact pos_of_same_shell (by omega) hlo hpn hqhi hp hcp hcp hcq

lemma pos_of_lower_half {k n : ℕ} (hk : 10 ≤ k)
    (hlo_n : 5 * 3 ^ (k - 1) ≤ 2 * n) (hlt_n : n < 3 ^ k) (hH3 : H3) : 0 < a n := by
  obtain ⟨p, hlo, hpn, hp, hq, hcp, hcq⟩ := hH3 k n hk hlo_n hlt_n
  have hodd1 : 3 ^ k % 2 = 1 := three_pow_mod_two k
  have hodd2 : 3 ^ (k + 1) % 2 = 1 := three_pow_mod_two (k + 1)
  have h3succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
  have hqhi : 2 * n - p ≤ (3 ^ (k + 1) - 1) / 2 := by omega
  exact pos_of_same_shell (by omega) hlo hpn hqhi hp hq hcp hcq

lemma pos_of_upper_half {k n : ℕ} (hk : 10 ≤ k)
    (hgt_n : 3 ^ k < n) (hhi_n : 2 * n ≤ 7 * 3 ^ (k - 1)) (hH3 : H3) : 0 < a n := by
  have h3eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h3succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
  have hodd1 : 3 ^ k % 2 = 1 := three_pow_mod_two k
  have hodd2 : 3 ^ (k + 1) % 2 = 1 := three_pow_mod_two (k + 1)
  set n' := 2 * 3 ^ k - n
  have hlo_n' : 5 * 3 ^ (k - 1) ≤ 2 * n' := by omega
  have hlt_n' : n' < 3 ^ k := by omega
  obtain ⟨p, hlo, hpn', hp, hq, hcp, hcq⟩ := hH3 k n' hk hlo_n' hlt_n'
  set p' := 2 * 3 ^ k - (2 * n' - p)
  have hlo' : (3 ^ k + 1) / 2 ≤ p' := by omega
  have hpn : p' ≤ n := by omega
  have h2np' : 2 * n - p' = 2 * 3 ^ k - p := by omega
  have h23p' : 2 * 3 ^ k - p' = 2 * n' - p := by omega
  have h23q' : 2 * 3 ^ k - (2 * n - p') = p := by omega
  have hqhi' : 2 * n - p' ≤ (3 ^ (k + 1) - 1) / 2 := by omega
  exact pos_of_same_shell (by omega) hlo' hpn hqhi' hcq
    (by rwa [h2np']) (by rwa [h23p']) (by rwa [h23q'])

lemma pos_of_adj_shell {k n : ℕ} (hk : 11 ≤ k)
    (hlo_n : 7 * 3 ^ (k - 2) < 2 * n) (hhi_n : 2 * n < 5 * 3 ^ (k - 1)) (hH4 : H4) :
    0 < a n := by
  obtain ⟨p, hplo, hphi, hqlo, hqhi, hp, hq, hcp, hcq⟩ := hH4 k n hk hlo_n hhi_n
  have hodd : 3 ^ k % 2 = 1 := three_pow_mod_two k
  have hpn : p ≤ n := by omega
  have hk1 : (k - 1) + 1 = k := by omega
  have hphi' : p ≤ (3 ^ ((k - 1) + 1) - 1) / 2 := by rwa [hk1]
  exact pos_a_of_witness hp.two_le hpn
    (inA274987_of_shell (by omega) hplo hphi' hp hcp)
    (inA274987_of_shell (by omega) hqlo hqhi hq hcq)

lemma exists_triadic_upper (n : ℕ) : ∃ k : ℕ, 2 * n < 5 * 3 ^ k := by
  refine ⟨n, ?_⟩
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a276034_R1.H2 := by
  classical
  intro hH1 hH2 hH3 hH4 n hn
  by_cases hsmall : n ≤ 49207
  · exact hH1 n hn hsmall
  · have hge : 49208 ≤ n := by omega
    set k := Nat.find (exists_triadic_upper n)
    have hk_lt : 2 * n < 5 * 3 ^ k := Nat.find_spec (exists_triadic_upper n)
    have hk_ge10 : 10 ≤ k := by
      by_contra hlt10
      have hle9 : k ≤ 9 := by omega
      have hpow : 3 ^ k ≤ 3 ^ 9 := Nat.pow_le_pow_right (by norm_num) hle9
      have h39 : 5 * 3 ^ 9 = 98415 := by norm_num
      omega
    have hk_ge : 5 * 3 ^ (k - 1) ≤ 2 * n := by
      have hmin := Nat.find_min (exists_triadic_upper n) (by omega : k - 1 < k)
      omega
    by_cases hband : 2 * n ≤ 7 * 3 ^ (k - 1)
    · rcases lt_trichotomy n (3 ^ k) with hlt | heq | hgt
      · exact pos_of_lower_half hk_ge10 hk_ge hlt hH3
      · rw [heq]
        exact pos_of_midpoint hk_ge10 hH2
      · exact pos_of_upper_half hk_ge10 hgt hband hH3
    · have hlo_adj : 7 * 3 ^ ((k + 1) - 2) < 2 * n := by
        simpa only [show (k + 1) - 2 = k - 1 by omega] using (by omega : 7 * 3 ^ (k - 1) < 2 * n)
      have hhi_adj : 2 * n < 5 * 3 ^ ((k + 1) - 1) := by
        simpa only [show (k + 1) - 1 = k by omega] using hk_lt
      exact pos_of_adj_shell (by omega) hlo_adj hhi_adj hH4

end OMA.R_oeis_a276034_R1_H2_R1
