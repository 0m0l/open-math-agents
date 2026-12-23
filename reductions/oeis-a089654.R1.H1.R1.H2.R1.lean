import OMAReductions.R_oeis_a089654_R1_H1_R1

-- Source: OEIS A089654, Erdős's n minus powers of two conjecture.
-- Finite divisor certificates between full residue cutoffs, not a proof of the open tail.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a089654_R1_H1_R1_H2_R1

open OMA.S_oeis_a089654

private def Valid (N : ℕ) (w : ℕ × ℕ) : Prop :=
  1 ≤ w.1 ∧ 1 < w.2 ∧ 2^w.1 + w.2 < N ∧ (N-2^w.1) % w.2 = 0

private instance (N : ℕ) (w : ℕ × ℕ) : Decidable (Valid N w) :=
  by unfold Valid; infer_instance

private theorem fails_of_valid {n : ℕ} (hrow : RowAllPrime n) (w : ℕ × ℕ)
    (hw : Valid (2*n+1) w) : False := by
  rcases hw with ⟨h1,h2,h3,h4⟩
  exact OMA.R_oeis_a089654_R1_H1_R1.np' h4 h2 (by omega)
    (hrow w.1 h1 (by omega))

private def initial : Array (ℕ × ℕ) := #[
  (2,17), (11,19), (14,19), (4,19), (1,17), (10,19), (8,17), (7,17), (8,19)]
private def middle : Array (ℕ × ℕ) := #[
  (3,17), (1,23), (1,29), (19,29), (2,17), (4,29), (1,17), (8,17), (20,37), (4,17), 
  (5,17), (1,31), (6,17), (6,23), (2,23), (7,23), (7,17), (3,17), (10,29), (8,23), 
  (10,23), (2,17), (11,29), (1,17), (8,17), (5,29), (4,17), (5,17), (21,29), (6,17), 
  (12,29), (1,29), (19,29), (7,17), (3,17), (5,23), (6,23), (2,23), (2,17), (24,29), 
  (1,17), (8,17), (8,23), (4,17), (5,17), (9,29), (6,17), (1,23), (2,29), (14,29), 
  (7,17), (3,17), (11,23), (3,29), (5,29), (2,17), (14,37), (1,17), (8,17), (6,23), 
  (4,17), (5,17), (17,29), (6,17), (25,29), (8,23), (10,23), (7,17), (3,17), (4,23), 
  (1,23), (22,29), (2,17), (9,23), (1,17), (8,17), (10,29), (4,17), (5,17), (20,29), 
  (6,17), (5,23), (6,23), (2,23), (7,17), (3,17), (3,23), (7,29), (8,23), (2,17), 
  (19,29), (1,17), (8,17), (1,23), (4,17), (5,17), (9,23), (6,17), (11,23), (23,29), 
  (22,29), (7,17), (3,17), (9,29), (5,23), (6,23), (2,17), (7,23), (1,17), (8,17), 
  (18,29), (4,17), (5,17), (15,29), (6,17), (4,23), (1,23), (12,29), (7,17), (3,17), 
  (17,29), (11,23), (25,29), (2,17), (19,37), (1,17), (8,17), (5,23), (4,17), (5,17), 
  (7,23), (6,17), (3,23), (13,29), (8,23), (7,17), (3,17), (20,29), (4,23), (1,23), 
  (2,17), (5,29), (1,17), (8,17), (11,23), (4,17), (5,17), (1,29), (6,17), (17,29), 
  (5,23), (6,23), (7,17), (3,17), (16,29), (3,23), (20,37), (2,17), (10,23), (1,17), 
  (8,17), (4,23), (4,17), (5,17), (2,29), (6,17), (20,29), (11,23), (18,29), (7,17), 
  (3,17), (15,29), (26,29), (5,23), (2,17), (2,23), (1,17), (8,17), (3,23), (4,17), 
  (5,17), (10,23), (6,17), (16,29), (4,23), (1,23), (7,17), (3,17), (9,23), (8,29), 
  (11,23), (2,17), (10,29), (1,17), (8,17), (20,29), (4,17), (5,17), (2,23), (6,17), 
  (15,29), (3,23), (21,29), (7,17), (3,17), (1,29), (19,29), (4,23), (2,17), (25,29), 
  (1,17), (8,17), (16,29), (4,17), (5,17), (23,29), (6,17), (11,37), (8,29), (5,23), 
  (7,17), (3,17), (7,23), (14,29), (3,23), (2,17), (8,23), (1,17), (8,17), (15,29), 
  (4,17), (5,17), (7,29), (6,17), (9,23), (19,29), (11,23), (7,17), (3,17), (6,29), 
  (7,41), (16,29), (2,17), (6,23), (1,17), (8,17), (5,37), (4,17), (5,17), (8,23), 
  (6,17), (2,29), (14,29), (4,23), (7,17), (3,17), (3,29), (9,23), (15,29), (2,17), 
  (21,29), (1,17), (8,17), (1,29), (4,17), (5,17), (6,23), (6,17), (7,23), (20,41), 
  (3,23), (7,17), (3,17), (10,23), (22,29), (16,47), (2,17), (1,23), (1,17), (8,17), 
  (9,23), (4,17), (5,17), (11,29), (6,17), (3,29), (5,29), (15,29), (7,17), (3,17), 
  (2,23), (7,23), (1,29), (2,17), (17,29), (1,17), (8,17), (6,29), (4,17), (5,17), 
  (1,23), (6,17), (23,29), (9,23), (20,37), (7,17), (3,17), (13,29), (10,29), (2,29), 
  (2,17), (5,23), (1,17), (8,17), (7,23), (4,17), (5,17), (26,29), (6,17), (10,23), 
  (12,29), (1,29), (7,17), (3,17), (4,29), (25,29), (9,23), (2,17), (11,23), (1,17), 
  (8,17), (23,29), (4,17), (5,17), (5,23), (6,17), (2,23), (7,23), (2,29), (7,17), 
  (3,17), (8,23), (10,23), (3,29), (2,17), (4,23), (1,17), (8,17), (7,29), (4,17), 
  (5,17), (11,23), (6,17), (4,29), (25,29), (6,29), (7,17), (3,17), (6,23), (2,23), 
  (7,23), (2,17), (3,23), (1,17), (8,17), (10,23), (4,17), (5,17), (4,23), (6,17), 
  (11,29), (18,29), (9,23), (7,17), (3,17), (26,29), (21,29), (7,29), (2,17), (1,29), 
  (1,17), (8,17), (2,23), (4,17), (5,17), (3,23), (6,17), (8,23), (10,23), (23,29), 
  (7,17), (3,17), (1,23), (9,29), (13,29), (2,17), (2,29), (1,17), (8,17), (11,29), 
  (4,17), (5,17), (5,29), (6,17), (6,23), (2,23), (7,23), (7,17), (3,17), (19,29), 
  (8,23), (10,23), (2,17), (6,29), (1,17), (8,17), (24,29), (4,17), (5,17), (22,29), 
  (6,17), (8,29), (9,29), (13,29), (7,17), (3,17), (5,23), (6,23), (2,23), (2,17), 
  (3,29), (1,17), (8,17), (8,23), (4,17), (5,17), (12,29), (6,17), (1,23), (17,29), 
  (4,29), (7,17), (3,17), (11,23), (16,29), (24,29), (2,17), (23,29), (1,17), (8,17), 
  (6,23), (4,17), (5,17), (10,29), (6,17), (14,29), (8,23), (10,23), (7,17), (3,17), 
  (4,23), (1,23), (26,29), (2,17), (9,23), (1,17), (8,17), (19,29), (4,17), (5,17)]

private theorem initial_ok :
    ∀ i : Fin 9, Valid (15015*(2*i.val+1)) initial[i.val]! := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem middle_ok :
    ∀ i : Fin 470, Valid (285285*(2*i.val+1)) middle[i.val]! := by
  decide +kernel

private theorem quotient_odd {n m : ℕ} (_hm : m % 2 = 1) (h : m ∣ 2*n+1) :
    ∃ u : ℕ, 2*n+1 = m*(2*u+1) := by
  obtain ⟨j,hj⟩ := h
  have hodd : Odd (m*j) := Nat.odd_iff.mpr (by omega)
  rw [Nat.odd_mul] at hodd
  obtain ⟨u,hu⟩ := hodd.2
  exact ⟨u,hj.trans (congrArg (m * ·) (by omega : j = 2*u+1))⟩

private theorem index_lt {m N u bound upper : ℕ} (h : N = m*(2*u+1))
    (hupper : N ≤ upper) (hnext : upper < m*(2*bound+1)) : u < bound := by
  by_contra! hge
  have hh := Nat.mul_le_mul_left m (show 2*bound+1 ≤ 2*u+1 by omega)
  rw [← h] at hh
  exact (not_lt_of_ge (hh.trans hupper)) hnext
private theorem force_mod {n q t : ℕ} (hq : 1 < q) (hbig : 2^t+q < 2*n+1)
    (hrow : RowAllPrime n)
    (hits : ∀ r : Fin q, r.val ≠ 0 →
      ∃ k : Fin t, (2^(k.val+1)) % q = r.val) : q ∣ 2*n+1 := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hc
  let r : Fin q := ⟨(2*n+1)%q, Nat.mod_lt _ (by omega)⟩
  obtain ⟨k,hk⟩ := hits r hc
  have hpow : 2^(k.val+1) ≤ 2^t :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt k.isLt)
  have hcon : 2^(k.val+1) ≡ 2*n+1 [MOD q] := hk
  have hd : q ∣ 2*n+1-2^(k.val+1) := hcon.dvd'
  exact OMA.R_oeis_a089654_R1_H1_R1.np' (Nat.mod_eq_zero_of_dvd hd)
    hq (by omega) (hrow (k.val+1) (by omega) (by omega))

private theorem hits19 : ∀ r : Fin 19, r.val ≠ 0 →
    ∃ k : Fin 18, (2^(k.val+1)) % 19 = r.val := by decide +kernel
private theorem hits29 : ∀ r : Fin 29, r.val ≠ 0 →
    ∃ k : Fin 28, (2^(k.val+1)) % 29 = r.val := by decide +kernel
private theorem hits37 : ∀ r : Fin 37, r.val ≠ 0 →
    ∃ k : Fin 36, (2^(k.val+1)) % 37 = r.val := by decide +kernel

/-- Middle tail: between the 29 and 37 full-residue cutoffs. -/
def H1 : Prop :=
  ∀ n : ℕ, 268435485 < 2*n+1 → 2*n+1 ≤ 68719476773 →
    8273265 ∣ 2*n+1 → RowAllPrime n → False

/-- Large tail: 37 is forced in addition to the previous seven primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 68719476773 < 2*n+1 →
    306110805 ∣ 2*n+1 → RowAllPrime n → False

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1_H1_R1.H2 := by
  intro h1 h2 n hn hr h15 h7 h11 h13
  have d105 : 105 ∣ 2*n+1 := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero h15) (Nat.dvd_of_mod_eq_zero h7)
  have d1155 : 1155 ∣ 2*n+1 := (by decide : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd
    d105 (Nat.dvd_of_mod_eq_zero h11)
  have d15015 : 15015 ∣ 2*n+1 :=
    (by decide : Nat.Coprime 1155 13).mul_dvd_of_dvd_of_dvd d1155
      (Nat.dvd_of_mod_eq_zero h13)
  by_cases low : 2*n+1 ≤ 262163
  · obtain ⟨u,hu⟩ := quotient_odd (by decide : 15015 % 2 = 1) d15015
    let i : Fin 9 := ⟨u,index_lt hu low (by decide)⟩
    apply fails_of_valid hr (initial[i.val]!)
    rw [hu]
    exact initial_ok i
  have d19 := force_mod (by decide : 1 < 19) (lt_of_le_of_lt (by decide : 2^18+19 ≤ 262163) (Nat.lt_of_not_ge low)) hr hits19
  have d285285 : 285285 ∣ 2*n+1 :=
    (by decide : Nat.Coprime 15015 19).mul_dvd_of_dvd_of_dvd d15015 d19
  by_cases mids : 2*n+1 ≤ 268435485
  · obtain ⟨u,hu⟩ := quotient_odd (by decide : 285285 % 2 = 1) d285285
    let i : Fin 470 := ⟨u,index_lt hu mids (by decide)⟩
    apply fails_of_valid hr (middle[i.val]!)
    rw [hu]
    exact middle_ok i
  have d29 := force_mod (by decide : 1 < 29) (lt_of_le_of_lt (by decide : 2^28+29 ≤ 268435485) (Nat.lt_of_not_ge mids)) hr hits29
  have d8273265 : 8273265 ∣ 2*n+1 :=
    (by decide : Nat.Coprime 285285 29).mul_dvd_of_dvd_of_dvd d285285 d29
  by_cases hm : 2*n+1 ≤ 68719476773
  · exact h1 n (Nat.lt_of_not_ge mids) hm d8273265 hr
  · have d37 := force_mod (by decide : 1 < 37) (lt_of_le_of_lt (by decide : 2^36+37 ≤ 68719476773) (Nat.lt_of_not_ge hm)) hr hits37
    exact h2 n (Nat.lt_of_not_ge hm)
      ((by decide : Nat.Coprime 8273265 37).mul_dvd_of_dvd_of_dvd d8273265 d37) hr

end OMA.R_oeis_a089654_R1_H1_R1_H2_R1
