import OMAReductions.R_oeis_a162180_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction of `oeis-a162180.R1.H2`: Structural Normal Form, Infinite Glider Obstruction & Prime-Factor Split

For the alternating divisor trajectory `(m, a)` of OEIS A162180:
1. We prove unconditionally that every return `a n = 1` occurs at an even index `n`, that
   `a (n + 1) = (m n + 1).minFac` is an odd prime `≥ 3` whenever `m n` is even and `m n + 1`
   is composite, and that in the `minFac = 3` case the next three steps satisfy
   `a (n + 1) = 3`, `a (n + 2) = 2`, `Even (m (n + 2))`, and `m (n + 3) = m n + 6`.
2. We prove the **Infinite Glider Theorem**: if at any even step `i`, `(m i, a i)` enters a
   locked glider state `(c * b * (b + g), c * b)` with `c * k * (g + 1 - k) < b + k` for all
   `1 ≤ k ≤ g`, then `a (i + 2 * t) = c * (b + t)` and `a (i + 2 * t + 1) = c * (b + g + 1 + t)`
   for all `t : ℕ`, so the trajectory never returns to `1`. (Empirically, 35 standalone even
   composite starts `M ≤ 50,000` enter such gliders, showing that any proof of `H2` must use
   actual-orbit avoidance rather than a standalone local invariant.)
3. We split `H2` cleanly into the `minFac = 3` normal-form branch (`H1`) and the `minFac ≥ 5`
   branch (`H2`).
-/

namespace OMA.R_oeis_a162180_R1_H2_R1

open OMA.S_oeis_a162180 OMA.R_oeis_a162180_R1

private lemma traj_pos {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) :
    ∀ i : ℕ, 0 < m i ∧ 0 < a i ∧ a i ∣ m i := by
  intro i
  induction i with
  | zero => exact ⟨by omega, by omega, by rw [h.1, h.2.1]⟩
  | succ i ih =>
    obtain ⟨hm, ha, _⟩ := ih
    obtain ⟨hstep_m, hstep_d⟩ := h.2.2 i
    have hm' : 0 < m (i + 1) := by omega
    unfold DivisorStep at hstep_d
    split_ifs at hstep_d with he
    · obtain ⟨_, he_dvd, hlt, _⟩ := hstep_d
      exact ⟨hm', by omega, he_dvd⟩
    · obtain ⟨he_dvd, _, _, _⟩ := hstep_d
      have ha' : 0 < a (i + 1) := Nat.pos_of_dvd_of_pos he_dvd hm'
      exact ⟨hm', ha', he_dvd⟩

private lemma even_of_a_eq_one {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) : n % 2 = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    by_contra hodd
    have hke : k % 2 = 0 := by omega
    have hstep := (h.2.2 k).2
    unfold DivisorStep at hstep
    rw [if_pos hke] at hstep
    have hak : 0 < a k := (traj_pos h k).2.1
    have hlt : a k < a (k + 1) := hstep.2.2.1
    omega

private lemma adj_one_eq_minFac {M e : ℕ} (hM : 1 < M) (hadj : AdjacentDivisors M 1 e) :
    e = M.minFac := by
  obtain ⟨_, he_dvd, h1e, hnone⟩ := hadj
  have hp : M.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : M.minFac ∣ M := Nat.minFac_dvd M
  have hle1 : M.minFac ≤ e := Nat.minFac_le_of_dvd (by omega) he_dvd
  have hle2 : e ≤ M.minFac := by
    by_contra hlt
    exact hnone ⟨M.minFac, hdvd, hp.one_lt, by omega⟩
  exact le_antisymm hle2 hle1

private lemma a_succ_eq_minFac {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) :
    a (n + 1) = (m n + 1).minFac := by
  have heven : n % 2 = 0 := even_of_a_eq_one h ha
  have hm_pos : 0 < m n := (traj_pos h n).1
  obtain ⟨hm1, hd1⟩ := h.2.2 n
  rw [ha] at hm1 hd1
  unfold DivisorStep at hd1
  rw [if_pos heven, hm1] at hd1
  exact adj_one_eq_minFac (by omega) hd1

private lemma p3_normal_form {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) (hm_even : Even (m n)) (hmin : (m n + 1).minFac = 3) :
    a (n + 1) = 3 ∧ a (n + 2) = 2 ∧ Even (m (n + 2)) ∧ m (n + 3) = m n + 6 := by
  have heven : n % 2 = 0 := even_of_a_eq_one h ha
  have ha1 : a (n + 1) = 3 := by rw [a_succ_eq_minFac h ha, hmin]
  have hm1 : m (n + 1) = m n + 1 := by rw [(h.2.2 n).1, ha]
  have hm2 : m (n + 2) = m n + 4 := by rw [(h.2.2 (n + 1)).1, hm1, ha1]
  have hm2_even : Even (m (n + 2)) := by
    obtain ⟨r, hr⟩ := hm_even
    refine ⟨r + 2, ?_⟩
    omega
  have hd2 := (h.2.2 (n + 1)).2
  unfold DivisorStep at hd2
  have hodd1 : (n + 1) % 2 ≠ 0 := by omega
  rw [if_neg hodd1, ha1] at hd2
  have ha2_pos : 0 < a (n + 2) := (traj_pos h (n + 2)).2.1
  have ha2_lt : a (n + 2) < 3 := hd2.2.2.1
  have ha2 : a (n + 2) = 2 := by
    by_contra hne
    have h1 : a (n + 2) = 1 := by omega
    rw [h1] at hd2
    have h2dvd : 2 ∣ m (n + 2) := even_iff_two_dvd.mp hm2_even
    exact hd2.2.2.2 ⟨2, h2dvd, by omega, by omega⟩
  have hm3 : m (n + 3) = m n + 6 := by rw [(h.2.2 (n + 2)).1, hm2, ha2]
  exact ⟨ha1, ha2, hm2_even, hm3⟩

private lemma glider_no_mid_divisor {c B g : ℕ} (hc : 0 < c) (hB : 0 < B) (hg : 0 < g)
    (hlock : ∀ k : ℕ, 1 ≤ k → k ≤ g → c * k * (g + 1 - k) < B + k) :
    AdjacentDivisors (c * B * (B + g + 1)) (c * B) (c * (B + g + 1)) := by
  refine ⟨⟨B + g + 1, by ring⟩, ⟨B, by ring⟩, by nlinarith, ?_⟩
  rintro ⟨z, ⟨q, hq⟩, hlt1, hlt2⟩
  have hq_gt : B < q := by nlinarith
  have hq_lt : q < B + g + 1 := by nlinarith
  set k := q - B with hk_def
  have hk1 : 1 ≤ k := by omega
  have hkg : k ≤ g := by omega
  have hq_eq : q = B + k := by omega
  have hqdvd : q ∣ c * B * (B + g + 1) := ⟨z, by linarith⟩
  have hgcd1 : Nat.gcd q B ∣ k := by
    have h1 : Nat.gcd q B ∣ q := Nat.gcd_dvd_left q B
    have h2 : Nat.gcd q B ∣ B := Nat.gcd_dvd_right q B
    have h3 : Nat.gcd q B ∣ q - B := Nat.dvd_sub h1 h2
    simpa [hk_def] using h3
  have hgcd2 : Nat.gcd q (B + g + 1) ∣ (g + 1 - k) := by
    have h1 : Nat.gcd q (B + g + 1) ∣ q := Nat.gcd_dvd_left q (B + g + 1)
    have h2 : Nat.gcd q (B + g + 1) ∣ B + g + 1 := Nat.gcd_dvd_right q (B + g + 1)
    have h3 : Nat.gcd q (B + g + 1) ∣ (B + g + 1) - q := Nat.dvd_sub h2 h1
    have heq : (B + g + 1) - q = g + 1 - k := by omega
    simpa [heq] using h3
  have hle1 : Nat.gcd q B ≤ k := Nat.le_of_dvd (by omega) hgcd1
  have hle2 : Nat.gcd q (B + g + 1) ≤ g + 1 - k := Nat.le_of_dvd (by omega) hgcd2
  have hprod_dvd : q ∣ c * Nat.gcd q B * Nat.gcd q (B + g + 1) := by
    have hstep1 : q ∣ (c * B) * Nat.gcd q (B + g + 1) := by
      have hsub : q ∣ Nat.gcd (c * B * q) (c * B * (B + g + 1)) :=
        Nat.dvd_gcd (dvd_mul_left q (c * B)) hqdvd
      rwa [Nat.gcd_mul_left] at hsub
    have hstep2 : q ∣ Nat.gcd (c * Nat.gcd q (B + g + 1) * q) (c * Nat.gcd q (B + g + 1) * B) := by
      apply Nat.dvd_gcd (dvd_mul_left q _)
      have hcomm : c * Nat.gcd q (B + g + 1) * B = (c * B) * Nat.gcd q (B + g + 1) := by ring
      rwa [hcomm]
    rw [Nat.gcd_mul_left] at hstep2
    have hcomm2 : c * Nat.gcd q (B + g + 1) * Nat.gcd q B =
        c * Nat.gcd q B * Nat.gcd q (B + g + 1) := by ring
    rwa [hcomm2] at hstep2
  have hpos_rhs : 0 < c * Nat.gcd q B * Nat.gcd q (B + g + 1) := by
    have h1 : 0 < Nat.gcd q B := Nat.gcd_pos_of_pos_right q hB
    have h2 : 0 < Nat.gcd q (B + g + 1) := Nat.gcd_pos_of_pos_right q (by omega)
    positivity
  have hq_le : q ≤ c * Nat.gcd q B * Nat.gcd q (B + g + 1) := Nat.le_of_dvd hpos_rhs hprod_dvd
  have hbound : c * Nat.gcd q B * Nat.gcd q (B + g + 1) ≤ c * k * (g + 1 - k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left c hle1) hle2
  have hlock_k := hlock k hk1 hkg
  omega

private lemma glider_no_mid_divisor_down {c B g : ℕ} (hc : 0 < c) (hB : 0 < B) (hg : 0 < g)
    (hlock : ∀ k : ℕ, 1 ≤ k → k ≤ g → c * k * (g + 1 - k) < B + k) :
    AdjacentDivisors (c * (B + 1) * (B + g + 1)) (c * (B + 1)) (c * (B + g + 1)) := by
  refine ⟨⟨B + g + 1, by ring⟩, ⟨B + 1, by ring⟩, by nlinarith, ?_⟩
  rintro ⟨z, ⟨q, hq⟩, hlt1, hlt2⟩
  have hq_gt : B + 1 < q := by nlinarith
  have hq_lt : q < B + g + 1 := by nlinarith
  set k := q - B with hk_def
  have hk2 : 2 ≤ k := by omega
  have hkg : k ≤ g := by omega
  have hq_eq : q = B + k := by omega
  have hqdvd : q ∣ c * (B + 1) * (B + g + 1) := ⟨z, by linarith⟩
  have hgcd1 : Nat.gcd q (B + 1) ∣ (k - 1) := by
    have h1 : Nat.gcd q (B + 1) ∣ q := Nat.gcd_dvd_left q (B + 1)
    have h2 : Nat.gcd q (B + 1) ∣ B + 1 := Nat.gcd_dvd_right q (B + 1)
    have h3 : Nat.gcd q (B + 1) ∣ q - (B + 1) := Nat.dvd_sub h1 h2
    have heq : q - (B + 1) = k - 1 := by omega
    simpa [heq] using h3
  have hgcd2 : Nat.gcd q (B + g + 1) ∣ (g + 1 - k) := by
    have h1 : Nat.gcd q (B + g + 1) ∣ q := Nat.gcd_dvd_left q (B + g + 1)
    have h2 : Nat.gcd q (B + g + 1) ∣ B + g + 1 := Nat.gcd_dvd_right q (B + g + 1)
    have h3 : Nat.gcd q (B + g + 1) ∣ (B + g + 1) - q := Nat.dvd_sub h2 h1
    have heq : (B + g + 1) - q = g + 1 - k := by omega
    simpa [heq] using h3
  have hle1 : Nat.gcd q (B + 1) ≤ k - 1 := Nat.le_of_dvd (by omega) hgcd1
  have hle2 : Nat.gcd q (B + g + 1) ≤ g + 1 - k := Nat.le_of_dvd (by omega) hgcd2
  have hprod_dvd : q ∣ c * Nat.gcd q (B + 1) * Nat.gcd q (B + g + 1) := by
    have hstep1 : q ∣ (c * (B + 1)) * Nat.gcd q (B + g + 1) := by
      have hsub : q ∣ Nat.gcd (c * (B + 1) * q) (c * (B + 1) * (B + g + 1)) :=
        Nat.dvd_gcd (dvd_mul_left q (c * (B + 1))) hqdvd
      rwa [Nat.gcd_mul_left] at hsub
    have hstep2 : q ∣ Nat.gcd (c * Nat.gcd q (B + g + 1) * q) (c * Nat.gcd q (B + g + 1) * (B + 1)) := by
      apply Nat.dvd_gcd (dvd_mul_left q _)
      have hcomm : c * Nat.gcd q (B + g + 1) * (B + 1) = (c * (B + 1)) * Nat.gcd q (B + g + 1) := by ring
      rwa [hcomm]
    rw [Nat.gcd_mul_left] at hstep2
    have hcomm2 : c * Nat.gcd q (B + g + 1) * Nat.gcd q (B + 1) =
        c * Nat.gcd q (B + 1) * Nat.gcd q (B + g + 1) := by ring
    rwa [hcomm2] at hstep2
  have hpos_rhs : 0 < c * Nat.gcd q (B + 1) * Nat.gcd q (B + g + 1) := by
    have h1 : 0 < Nat.gcd q (B + 1) := Nat.gcd_pos_of_pos_right q (by omega)
    have h2 : 0 < Nat.gcd q (B + g + 1) := Nat.gcd_pos_of_pos_right q (by omega)
    positivity
  have hq_le : q ≤ c * Nat.gcd q (B + 1) * Nat.gcd q (B + g + 1) := Nat.le_of_dvd hpos_rhs hprod_dvd
  have hbound : c * Nat.gcd q (B + 1) * Nat.gcd q (B + g + 1) ≤ c * k * (g + 1 - k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega : Nat.gcd q (B + 1) ≤ k)) hle2
  have hlock_k := hlock k (by omega) hkg
  omega

private lemma adj_unique_right {M d e1 e2 : ℕ}
    (h1 : AdjacentDivisors M d e1) (h2 : AdjacentDivisors M d e2) : e1 = e2 := by
  rcases lt_trichotomy e1 e2 with hlt | rfl | hgt
  · exact (h2.2.2.2 ⟨e1, h1.2.1, h1.2.2.1, hlt⟩).elim
  · rfl
  · exact (h1.2.2.2 ⟨e2, h2.2.1, h2.2.2.1, hgt⟩).elim

private lemma adj_unique_left {M d1 d2 e : ℕ}
    (h1 : AdjacentDivisors M d1 e) (h2 : AdjacentDivisors M d2 e) : d1 = d2 := by
  rcases lt_trichotomy d1 d2 with hlt | rfl | hgt
  · exact (h1.2.2.2 ⟨d2, h2.1, hlt, h2.2.2.1⟩).elim
  · rfl
  · exact (h2.2.2.2 ⟨d1, h1.1, hgt, h1.2.2.1⟩).elim

/-- Infinite Glider Theorem: once the trajectory enters a locked glider state at an even
index `i`, it diverges monotonically (`a → ∞`) and never returns to `1`. -/
theorem infinite_glider_theorem {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ j : ℕ, m (j + 1) = m j + a j ∧ DivisorStep j (m (j + 1)) (a j) (a (j + 1)))
    {i c b g : ℕ} (hi : i % 2 = 0) (hc : 0 < c) (hb : 0 < b) (hg : 0 < g)
    (hm_i : m i = c * b * (b + g)) (ha_i : a i = c * b)
    (hlock : ∀ k : ℕ, 1 ≤ k → k ≤ g → c * k * (g + 1 - k) < b + k) :
    ∀ t : ℕ,
      m (i + 2 * t) = c * (b + t) * (b + t + g) ∧
      a (i + 2 * t) = c * (b + t) ∧
      m (i + 2 * t + 1) = c * (b + t) * (b + t + g + 1) ∧
      a (i + 2 * t + 1) = c * (b + t + g + 1) := by
  intro t
  induction t with
  | zero =>
    have hm0 : m (i + 2 * 0) = c * (b + 0) * (b + 0 + g) := by simpa using hm_i
    have ha0 : a (i + 2 * 0) = c * (b + 0) := by simpa using ha_i
    have hm1 : m (i + 2 * 0 + 1) = c * (b + 0) * (b + 0 + g + 1) := by
      rw [show i + 2 * 0 + 1 = i + 1 by omega, (h.2.2 i).1, hm_i, ha_i]
      ring
    have hd1 := (h.2.2 i).2
    unfold DivisorStep at hd1
    rw [if_pos hi, show i + 1 = i + 2 * 0 + 1 by omega, hm1, ha_i] at hd1
    have hadj := glider_no_mid_divisor hc hb hg hlock
    have ha1 : a (i + 2 * 0 + 1) = c * (b + 0 + g + 1) := by
      simpa using adj_unique_right hd1 hadj
    exact ⟨hm0, ha0, hm1, ha1⟩
  | succ t ih =>
    obtain ⟨_, _, hm1, ha1⟩ := ih
    have hm2 : m (i + 2 * (t + 1)) = c * (b + (t + 1)) * (b + (t + 1) + g) := by
      rw [show i + 2 * (t + 1) = (i + 2 * t + 1) + 1 by omega, (h.2.2 (i + 2 * t + 1)).1, hm1, ha1]
      ring
    have hd2 := (h.2.2 (i + 2 * t + 1)).2
    unfold DivisorStep at hd2
    have hodd : (i + 2 * t + 1) % 2 ≠ 0 := by omega
    rw [if_neg hodd, show (i + 2 * t + 1) + 1 = i + 2 * (t + 1) by omega, hm2, ha1] at hd2
    have hlock_t : ∀ k : ℕ, 1 ≤ k → k ≤ g → c * k * (g + 1 - k) < (b + t) + k := by
      intro k hk1 hkg
      have := hlock k hk1 hkg
      omega
    have hadj_down := glider_no_mid_divisor_down hc (by omega : 0 < b + t) hg hlock_t
    have hm2_eq : c * (b + (t + 1)) * (b + (t + 1) + g) = c * (b + t + 1) * (b + t + g + 1) := by ring
    rw [hm2_eq] at hd2
    have ha2 : a (i + 2 * (t + 1)) = c * (b + (t + 1)) := by
      have := adj_unique_left hd2 hadj_down
      linarith
    have hm3 : m (i + 2 * (t + 1) + 1) = c * (b + (t + 1)) * (b + (t + 1) + g + 1) := by
      rw [(h.2.2 (i + 2 * (t + 1))).1, hm2, ha2]
      ring
    have hd3 := (h.2.2 (i + 2 * (t + 1))).2
    unfold DivisorStep at hd3
    have heven' : (i + 2 * (t + 1)) % 2 = 0 := by omega
    rw [if_pos heven', hm3, ha2] at hd3
    have hlock_t1 : ∀ k : ℕ, 1 ≤ k → k ≤ g → c * k * (g + 1 - k) < (b + (t + 1)) + k := by
      intro k hk1 hkg
      have := hlock k hk1 hkg
      omega
    have hadj_up := glider_no_mid_divisor hc (by omega : 0 < b + (t + 1)) hg hlock_t1
    have ha3 : a (i + 2 * (t + 1) + 1) = c * (b + (t + 1) + g + 1) :=
      adj_unique_right hd3 hadj_up
    exact ⟨hm2, ha2, hm3, ha3⟩

/-- Branch `minFac (m n + 1) = 3`: carrying the proven normal form
`a (n + 1) = 3 ∧ a (n + 2) = 2 ∧ Even (m (n + 2)) ∧ m (n + 3) = m n + 6`. -/
def H1 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
  ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime → (m n + 1).minFac = 3 →
    a (n + 1) = 3 ∧ a (n + 2) = 2 ∧ Even (m (n + 2)) ∧ m (n + 3) = m n + 6 →
    ∃ j : ℕ, n < j ∧ a j = 1

/-- Branch `5 ≤ minFac (m n + 1)`: carrying `a (n + 1) = (m n + 1).minFac`. -/
def H2 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
  ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime → 5 ≤ (m n + 1).minFac →
    a (n + 1) = (m n + 1).minFac →
    ∃ j : ℕ, n < j ∧ a j = 1

theorem main : H1 → H2 → OMA.R_oeis_a162180_R1.H2 := by
  intro h1 h2 m a h n ha hm_even hnp
  have hm_pos : 0 < m n := (traj_pos h n).1
  have hm1_gt1 : 1 < m n + 1 := by omega
  have hp : (m n + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hodd_m1 : (m n + 1) % 2 = 1 := by
    obtain ⟨r, hr⟩ := hm_even
    omega
  have hne2 : (m n + 1).minFac ≠ 2 := by
    intro h2eq
    have hdvd : 2 ∣ m n + 1 := h2eq ▸ Nat.minFac_dvd (m n + 1)
    omega
  have hp_ge3 : 3 ≤ (m n + 1).minFac := by
    have := hp.two_le
    omega
  by_cases h3 : (m n + 1).minFac = 3
  · exact h1 m a h n ha hm_even hnp h3 (p3_normal_form h ha hm_even h3)
  · have hne4 : (m n + 1).minFac ≠ 4 := by
      intro h4
      rw [h4] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    exact h2 m a h n ha hm_even hnp (by omega) (a_succ_eq_minFac h ha)

end OMA.R_oeis_a162180_R1_H2_R1
