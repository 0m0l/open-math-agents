import OMAReductions.R_oeis_a375345_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# A375345, reduction R1.H1.R1: exact no-prior-jump elimination and multi-jump linear core

Starting from `OMA.R_oeis_a375345_R1.H1` (late full-countdown divisibility `r ∣ b n m`
with `r^2 ≤ v := b n m + r + (r - 1)` and `v` composite), this reduction proves
unconditionally in-file:
1. The countdown total `b n m + (n - 1 - m)` is always odd; hence `r ∣ b n m` forces
   `Odd r`, `Even (b n m)`, and `2 * r ∣ b n m`.
2. `4 * r ≤ b n m` (ruling out `b n m = 2 * r`, which would force `r = 3, v = 11` prime)
   and `r * (r - 1) ≤ b n m`.
3. The entire no-prior-jump case `b n m = n + m` is discharged directly:
   it forces `2 * n - 1 = p ^ 2` with `p = r` prime and `v = p ^ 2 + p - 1 < (p + 1) ^ 2`,
   so `v.minFac < r`.

What remains is the multi-jump regime (`n + m < b n m`), split cleanly into the
linear-growth least-factor bound (`H1`) and the trajectory bound `b n m < 3 * n` (`H2`).
-/

namespace OMA.R_oeis_a375345_R1_H1_R1

open OMA.S_oeis_a375345

private lemma n_add_m_le_b (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, m ≤ n - 1 → n + m ≤ b n m := by
  intro m hm
  induction m with
  | zero =>
    simp [b]
  | succ k ih =>
    have hk : k ≤ n - 1 := by omega
    have hbk := ih hk
    have hr_pos : 0 < n - (k + 1) := by omega
    have hg_pos : 0 < Nat.gcd (b n k) (n - (k + 1)) :=
      Nat.gcd_pos_of_pos_right (b n k) hr_pos
    change n + (k + 1) ≤ b n k + Nat.gcd (b n k) (n - (k + 1))
    omega

private lemma countdown_total_odd (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, m ≤ n - 1 → Odd (b n m + (n - 1 - m)) := by
  intro m hm
  induction m with
  | zero =>
    have h0 : b n 0 + (n - 1 - 0) = 2 * n - 1 := by simp [b]; omega
    rw [h0]
    exact ⟨n - 1, by omega⟩
  | succ k ih =>
    have hk : k ≤ n - 1 := by omega
    have hodd := ih hk
    have hr_pos : 0 < n - (k + 1) := by omega
    have hr_eq : n - 1 - k = n - (k + 1) := by omega
    have hg_dvd : Nat.gcd (b n k) (n - (k + 1)) ∣ b n k + (n - 1 - k) := by
      rw [hr_eq]
      exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_odd : Odd (Nat.gcd (b n k) (n - (k + 1))) := hodd.of_dvd_nat hg_dvd
    obtain ⟨s, hs⟩ := hodd
    obtain ⟨t, ht⟩ := hg_odd
    have hstep : b n (k + 1) = b n k + Nat.gcd (b n k) (n - (k + 1)) := rfl
    rw [hstep]
    exact ⟨s + t, by omega⟩

private lemma parity_and_two_r_dvd {n m r : ℕ} (hn : 2 ≤ n) (hmr : m + r + 1 = n)
    (hr_dvd : r ∣ b n m) : Odd r ∧ Even (b n m) ∧ 2 * r ∣ b n m := by
  have hm : m ≤ n - 1 := by omega
  have hodd := countdown_total_odd n hn m hm
  have hr_eq : n - 1 - m = r := by omega
  rw [hr_eq] at hodd
  have h_sum_dvd : r ∣ b n m + r := dvd_add hr_dvd dvd_rfl
  have hr_odd : Odd r := hodd.of_dvd_nat h_sum_dvd
  have hb_even : Even (b n m) := by
    obtain ⟨s, hs⟩ := hodd
    obtain ⟨t, ht⟩ := hr_odd
    exact ⟨s - t, by omega⟩
  have hcop : Nat.Coprime 2 r := by
    rw [Nat.coprime_two_left]
    exact hr_odd
  have h2r : 2 * r ∣ b n m :=
    hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hb_even) hr_dvd
  exact ⟨hr_odd, hb_even, h2r⟩

private lemma four_r_le_b {n m r : ℕ} (hr1 : 1 < r) (hr_odd : Odd r)
    (h2r : 2 * r ∣ b n m) (hb_pos : 0 < b n m)
    (hr2 : r ^ 2 ≤ b n m + r + (r - 1))
    (hnp : ¬ (b n m + r + (r - 1)).Prime) : 4 * r ≤ b n m := by
  obtain ⟨k, hk⟩ := h2r
  rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk2
  · have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simp at hk; omega
    · rw [hk] at hr2 hnp
      have hr2' : r ^ 2 ≤ 4 * r := by omega
      have hr_le : r ≤ 4 := by nlinarith
      obtain ⟨t, ht⟩ := hr_odd
      have hr_eq : r = 3 := by omega
      subst hr_eq
      exfalso
      apply hnp
      norm_num
  · omega
  · rw [hk]; nlinarith

private lemma r_mul_pred_le_b {m_b r : ℕ} (hr1 : 1 < r)
    (hr_dvd : r ∣ m_b) (hr2 : r ^ 2 ≤ m_b + r + (r - 1)) :
    r * (r - 1) ≤ m_b := by
  obtain ⟨q, hq⟩ := hr_dvd
  by_contra hlt
  have hq_lt : q < r - 1 := by
    by_contra hge
    have hge' : r - 1 ≤ q := Nat.le_of_not_lt hge
    have : r * (r - 1) ≤ r * q := Nat.mul_le_mul_left r hge'
    omega
  have hq_le : q ≤ r - 2 := by omega
  have h_mul : r * q ≤ r * (r - 2) := Nat.mul_le_mul_left r hq_le
  have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
  have h_sub : r * (r - 2) + r + (r - 1) = r ^ 2 - 1 := by
    zify [show 2 ≤ r by omega, show 1 ≤ r by omega, h1]
    ring
  omega

private lemma b_eq_add_imp_gcd_one (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, m ≤ n - 1 → b n m = n + m →
      ∀ i : ℕ, i < m → Nat.gcd (n + i) (n - (i + 1)) = 1 := by
  intro m hm hbm
  induction m with
  | zero =>
    intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : k ≤ n - 1 := by omega
    have hbk_ge : n + k ≤ b n k := n_add_m_le_b n hn k hk
    have hr_pos : 0 < n - (k + 1) := by omega
    have hg_pos : 0 < Nat.gcd (b n k) (n - (k + 1)) :=
      Nat.gcd_pos_of_pos_right (b n k) hr_pos
    have hstep : b n (k + 1) = b n k + Nat.gcd (b n k) (n - (k + 1)) := rfl
    have hbk_eq : b n k = n + k := by omega
    have hg_eq : Nat.gcd (b n k) (n - (k + 1)) = 1 := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact ih hk hbk_eq i hik
    · rw [← hbk_eq]; exact hg_eq

private lemma no_prior_jump_case {n m r : ℕ} (hn : 2 ≤ n) (hmr : m + r + 1 = n)
    (hr1 : 1 < r) (hr_dvd : r ∣ b n m) (hb_eq : b n m = n + m)
    (hr2 : r ^ 2 ≤ b n m + r + (r - 1))
    (hnp : ¬ (b n m + r + (r - 1)).Prime) :
    ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ (b n m + r + (r - 1)) := by
  have hsum : b n m + r = 2 * n - 1 := by omega
  have hr_dvd_T : r ∣ 2 * n - 1 := by
    rw [← hsum]
    exact dvd_add hr_dvd dvd_rfl
  obtain ⟨k, hk⟩ := hr_dvd_T
  have hT_gt : 2 * r < 2 * n - 1 := by omega
  have hk_ge : 3 ≤ k := by
    have hk_gt : 2 < k := by nlinarith
    omega
  have hm : m ≤ n - 1 := by omega
  have hgcd_all := b_eq_add_imp_gcd_one n (by omega) m hm hb_eq
  have hgcd_T : ∀ j : ℕ, r < j → j ≤ n - 1 → Nat.gcd (2 * n - 1) j = 1 := by
    intro j hj_gt hj_le
    have hi_lt : n - 1 - j < m := by omega
    have h1 := hgcd_all (n - 1 - j) hi_lt
    have h_eq1 : n - (n - 1 - j + 1) = j := by omega
    have h_eq2 : n + (n - 1 - j) + j = 2 * n - 1 := by omega
    rw [h_eq1] at h1
    rw [← h_eq2]
    simpa [Nat.gcd_add_self_right] using h1
  let p := (2 * n - 1).minFac
  have hT_ne1 : 2 * n - 1 ≠ 1 := by omega
  have hp_prime : p.Prime := Nat.minFac_prime hT_ne1
  have hp_dvd : p ∣ 2 * n - 1 := Nat.minFac_dvd (2 * n - 1)
  have hp_odd : Odd p := by
    have hT_odd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    exact hT_odd.of_dvd_nat hp_dvd
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hk_dvd : k ∣ 2 * n - 1 := ⟨r, by rw [hk]; ring⟩
  have hp_le_k : p ≤ k := Nat.minFac_le_of_dvd (by omega) hk_dvd
  have hp_eq_k : p = k := by
    by_contra hne
    have hp_lt_k : p < k := lt_of_le_of_ne hp_le_k hne
    let j := (2 * n - 1) / p
    have hj_mul : p * j = 2 * n - 1 := Nat.mul_div_cancel' hp_dvd
    have hj_gt : r < j := by
      have : p * r < p * j := by
        calc p * r < k * r := Nat.mul_lt_mul_of_pos_right hp_lt_k (by omega)
          _ = r * k := by ring
          _ = 2 * n - 1 := hk.symm
          _ = p * j := hj_mul.symm
      exact Nat.lt_of_mul_lt_mul_left this
    have hj_le : j ≤ n - 1 := by
      have : 3 * j ≤ 3 * (n - 1) := by
        calc 3 * j ≤ p * j := Nat.mul_le_mul_right j hp_ge3
          _ = 2 * n - 1 := hj_mul
          _ ≤ 3 * (n - 1) := by omega
      omega
    have hcop := hgcd_T j hj_gt hj_le
    have hj_dvd : j ∣ 2 * n - 1 := ⟨p, by rw [← hj_mul]; ring⟩
    have h_gcd_eq : Nat.gcd (2 * n - 1) j = j := Nat.gcd_eq_right hj_dvd
    omega
  have hT_pr : 2 * n - 1 = r * p := by rw [hk, hp_eq_k]
  have hv_eq : b n m + r + (r - 1) = r * p + r - 1 := by omega
  have hr_le_p : r ≤ p := by
    have h_lt : r ^ 2 < r * (p + 1) := by
      calc r ^ 2 ≤ b n m + r + (r - 1) := hr2
        _ = r * p + r - 1 := hv_eq
        _ < r * p + r := by omega
        _ = r * (p + 1) := by ring
    have : r * r < r * (p + 1) := by simpa [sq] using h_lt
    have hr_lt : r < p + 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hp_le_r : p ≤ r := Nat.minFac_le_of_dvd hr1 ⟨k, hk⟩
  have hr_eq_p : r = p := le_antisymm hr_le_p hp_le_r
  rw [← hr_eq_p] at hv_eq
  let v := b n m + r + (r - 1)
  have hv_lt : v < (r + 1) ^ 2 := by
    have hv_le : v ≤ r * r + r := by dsimp [v]; rw [hv_eq]; omega
    have h_strict : r * r + r < (r + 1) ^ 2 := by nlinarith only [hr1]
    exact lt_of_le_of_lt hv_le h_strict
  have hv_ge2 : 2 ≤ v := by
    have hr_sq : 4 ≤ r * r := by nlinarith only [hr1]
    dsimp [v]; rw [hv_eq]; omega
  have hv_ne1 : v ≠ 1 := by omega
  have hv_pos : 0 < v := by omega
  let d := v.minFac
  have hd_prime : d.Prime := Nat.minFac_prime hv_ne1
  have hd_dvd : d ∣ v := Nat.minFac_dvd v
  have hd_sq : d ^ 2 ≤ v := Nat.minFac_sq_le_self hv_pos hnp
  have hd_le_r : d ≤ r := by
    have hlt2 : d ^ 2 < (r + 1) ^ 2 := lt_of_le_of_lt hd_sq hv_lt
    by_contra hge
    have hle : r + 1 ≤ d := Nat.le_of_not_lt (fun h => hge (Nat.le_of_lt_succ h))
    have hpow := Nat.pow_le_pow_left hle 2
    omega
  have hd_ne_r : d ≠ r := by
    intro heq
    rw [heq] at hd_dvd
    have hdvd1 : r ∣ r * r + r := ⟨r + 1, by ring⟩
    have hv_plus : v + 1 = r * r + r := by
      have : 1 ≤ r * r + r := by nlinarith only [hr1]
      dsimp [v]; rw [hv_eq]; omega
    have hr_dvd_1 : r ∣ 1 := by
      have h_sub := Nat.dvd_sub hdvd1 hd_dvd
      have : r * r + r - v = 1 := by omega
      rwa [this] at h_sub
    have := Nat.le_of_dvd (by decide : 0 < 1) hr_dvd_1
    omega
  exact ⟨d, hd_prime.two_le, lt_of_le_of_ne hd_le_r hd_ne_r, hd_dvd⟩

/-- Hypothesis 1: Least-factor bound for late multi-jump full-countdown divisibility
    under the linear growth regime `b n m < 3 * n`. -/
def H1 : Prop :=
  ∀ n m r : ℕ, 2 ≤ n → m + r + 1 = n → 1 < r → Odd r →
    r ∣ b n m → 4 * r ≤ b n m → r * (r - 1) ≤ b n m →
    n + m < b n m → b n m < 3 * n →
    let v := b n m + r + (r - 1)
    ¬ v.Prime → ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ v

/-- Hypothesis 2: Linear upper bound `b n m < 3 * n` along the trajectory. -/
def H2 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → m ≤ n - 1 → b n m < 3 * n

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1.H1 := by
  intro h1 h2 n m r hn hmr hr1 hr_dvd v hr2 hnp
  have hm : m ≤ n - 1 := by omega
  have hb_ge : n + m ≤ b n m := n_add_m_le_b n (by omega) m hm
  rcases eq_or_lt_of_le hb_ge with hb_eq | hb_lt
  · exact no_prior_jump_case hn hmr hr1 hr_dvd hb_eq.symm hr2 hnp
  · obtain ⟨hr_odd, _, h2r⟩ := parity_and_two_r_dvd hn hmr hr_dvd
    have hb_pos : 0 < b n m := by omega
    have h4r := four_r_le_b hr1 hr_odd h2r hb_pos hr2 hnp
    have hrr := r_mul_pred_le_b hr1 hr_dvd hr2
    have h3n := h2 n m hn hm
    exact h1 n m r hn hmr hr1 hr_odd hr_dvd h4r hrr hb_lt h3n hnp

end OMA.R_oeis_a375345_R1_H1_R1
