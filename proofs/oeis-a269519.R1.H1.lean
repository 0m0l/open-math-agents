import OMAReductions.R_oeis_a269519_R1
import Mathlib

open OMA.S_oeis_a269519

-- Dirichlet gives class members above any bound.
private theorem class_gt (n : ℕ) : ∃ p, n < p ∧ InClass p := by
  have hc : IsCoprime (7 : ℤ) ((8 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  obtain ⟨p, hpn, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (by norm_num : (8 : ℕ) ≠ 0) hc
  refine ⟨p, hpn, hpp, ?_⟩
  have h : (p : ℤ) % 8 = 7 := by
    have := hmod
    unfold Int.ModEq at this
    simpa using this
  omega

-- The numbers M + k with M = (N+8)! and 2 ≤ k ≤ N + 8 are not prime.
private theorem not_prime_run (N k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ N + 8) :
    ¬ ((N + 8).factorial + k).Prime := by
  intro hp
  have hd : k ∣ (N + 8).factorial + k :=
    dvd_add (Nat.dvd_factorial (by omega) hk) dvd_rfl
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · have : 0 < (N + 8).factorial := Nat.factorial_pos _
    omega

private theorem big_gap (N : ℕ) : ∃ u v, Adjacent u v ∧ N < v - u := by
  classical
  set M := (N + 8).factorial with hM
  have h7 : InClass 7 := ⟨by norm_num, by norm_num⟩
  have hM7 : 7 ≤ M + 1 := by
    have : 1 ≤ M := Nat.factorial_pos _
    have h2 : 2 ≤ M := by
      have := Nat.self_le_factorial (N + 8)
      omega
    have h8 : 8 ≤ M := by
      have := Nat.self_le_factorial (N + 8)
      omega
    omega
  -- largest class member at most M + 1
  let p0 := Nat.findGreatest InClass (M + 1)
  have hp0 : InClass p0 := Nat.findGreatest_spec hM7 h7
  have hp0le : p0 ≤ M + 1 := Nat.findGreatest_le _
  have hex : ∃ q, p0 < q ∧ InClass q := class_gt p0
  let q0 := Nat.find hex
  have hq0 : p0 < q0 ∧ InClass q0 := Nat.find_spec hex
  have hadj : Adjacent p0 q0 := by
    refine ⟨hp0, hq0.2, hq0.1, ?_⟩
    intro r hr1 hr2 hr
    exact Nat.find_min hex hr2 ⟨hr1, hr⟩
  have hq0big : M + 1 < q0 := by
    by_contra h
    rw [not_lt] at h
    have := Nat.le_findGreatest h hq0.2
    have : q0 ≤ p0 := this
    omega
  have hq0far : M + N + 8 < q0 := by
    by_contra h
    rw [not_lt] at h
    have := not_prime_run N (q0 - M) (by omega) (by omega)
    rw [show (N + 8).factorial + (q0 - M) = q0 by omega] at this
    exact this hq0.2.1
  exact ⟨p0, q0, hadj, by omega⟩

theorem OMA.solution : OMA.R_oeis_a269519_R1.H1 := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hex : ∃ v, ∃ u, Adjacent u v ∧ N < v - u := by
    obtain ⟨u, v, h1, h2⟩ := big_gap N
    exact ⟨v, u, h1, h2⟩
  let q := Nat.find hex
  obtain ⟨p, hpq, hgap⟩ := Nat.find_spec hex
  refine ⟨q, ?_, by omega⟩
  refine ⟨p, hpq, ?_⟩
  intro u v hv huv
  have : ¬ (N < v - u) := fun h => Nat.find_min hex hv ⟨u, huv, h⟩
  omega
