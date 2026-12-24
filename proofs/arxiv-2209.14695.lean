import OMAStatements.S_arxiv_2209_14695
import Mathlib

lemma OMA.P2209.pairsum (n d i : ℕ) (hc : Nat.Coprime d n) (hi : 0 < i) (hin : i < n) :
    d * i / n + d * (n - i) / n = d - 1 := by
  have hn : 0 < n := by omega
  have hnd : ¬ n ∣ d * i := by
    intro h
    have := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h
    exact absurd (Nat.le_of_dvd hi this) (by omega)
  have ha : d * i % n ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hsum : d * i + d * (n - i) = d * n := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmod : (d * i + d * (n - i)) % n = 0 := by rw [hsum]; simp
  have h1 := Nat.div_add_mod (d * i) n
  have h2 := Nat.div_add_mod (d * (n - i)) n
  have l1 := Nat.mod_lt (d * i) hn
  have l2 := Nat.mod_lt (d * (n - i)) hn
  have hb : d * (n - i) % n ≠ 0 := by
    intro h
    apply ha
    have : n ∣ d * (n - i) := Nat.dvd_of_mod_eq_zero h
    have h3 : n ∣ d * i + d * (n - i) := Nat.dvd_of_mod_eq_zero hmod
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right this).mp (by rwa [Nat.add_comm] at h3))
  -- n * (q1 + q2) + (r1 + r2) = d * n with 0 < r1, r2 < n, so r1 + r2 = n
  set q1 := d * i / n
  set q2 := d * (n - i) / n
  set r1 := d * i % n
  set r2 := d * (n - i) % n
  have key : n * (q1 + q2) + (r1 + r2) = n * d := by
    rw [Nat.mul_comm n d, ← hsum]; nlinarith
  have hr : r1 + r2 = n := by
    have hdv : n ∣ r1 + r2 := by
      have : n ∣ n * (q1 + q2) + (r1 + r2) := by rw [key]; exact dvd_mul_right n d
      exact (Nat.dvd_add_right (dvd_mul_right n _)).mp this
    obtain ⟨k, hk⟩ := hdv
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · nlinarith
    rw [hk, hk1, Nat.mul_one]
  rw [hr] at key
  have hm : n * (q1 + q2 + 1) = n * d := by rw [← key]; ring
  have hq : q1 + q2 + 1 = d := Nat.eq_of_mul_eq_mul_left hn hm
  clear_value q1 q2 r1 r2
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_14695.main := by
  intro n d hn hd hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.mul_zero, Nat.zero_div, Nat.add_zero, Nat.add_sub_cancel]
  have hr := Finset.sum_range_reflect (fun i => d * (i + 1) / (m + 1)) m
  have hp : ∑ i ∈ Finset.range m, (d * (i + 1) / (m + 1) + d * (m - i) / (m + 1)) =
      ∑ i ∈ Finset.range m, (d - 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have := OMA.P2209.pairsum (m + 1) d (i + 1) hc (by omega) (by omega)
    rwa [show m + 1 - (i + 1) = m - i by omega] at this
  have hr' : ∑ j ∈ Finset.range m, d * (m - j) / (m + 1) =
      ∑ i ∈ Finset.range m, d * (i + 1) / (m + 1) := by
    rw [← hr]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    congr 2
    omega
  rw [Finset.sum_add_distrib, hr', Finset.sum_const, Finset.card_range, smul_eq_mul] at hp
  rw [two_mul, hp, Nat.mul_comm]
