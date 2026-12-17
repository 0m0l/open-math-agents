import OMAStatements.S_oeis_a093456
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
Amarnath Murthy's A093456. Statement #47284, first disproof #47287.
For each prime p = 8t + 1 with t ≥ 2, block 4t contains the composite pt.
The next block starts above pt and ends below p(t+1).
-/

open OMA.S_oeis_a093456 Finset

private theorem bad_block (t : ℕ) (ht : 2 ≤ t) (hp : (8*t+1).Prime) :
    ¬ a093456 (4*t) ∣ a093456 (4*t+1) := by
  let p := 8*t+1
  have mid : 4*t*(4*t+1)/2 = p*t+t := by
    apply Nat.div_eq_of_eq_mul_right (by decide : 0 < 2)
    dsimp [p]
    ring
  have top : (4*t+1)*(4*t+1+1)/2 = p*t+5*t+1 := by
    apply Nat.div_eq_of_eq_mul_right (by decide : 0 < 2)
    dsimp [p]
    ring
  have left : p ∣ a093456 (4*t) := by
    apply dvd_trans (dvd_mul_right p t)
    unfold a093456
    apply dvd_prod_of_mem
    rw [mem_filter, mem_Icc, mid]
    have lo := Nat.mul_le_mul_left (4*t) (Nat.sub_le (4*t) 1)
    refine ⟨⟨?_, by omega⟩, ?_, Nat.not_prime_mul hp.ne_one (by omega)⟩
    · dsimp [p]
      nlinarith [Nat.div_mul_le_self (4*t*(4*t-1)) 2]
    · dsimp [p]
      nlinarith
  intro h
  have hnext := left.trans h
  unfold a093456 at hnext
  rw [Prime.dvd_finsetProd_iff (show Nat.Prime p from hp).prime] at hnext
  obtain ⟨m, hm, u, hu⟩ := hnext
  rw [mem_filter, mem_Icc, Nat.add_sub_cancel, Nat.mul_comm (4*t+1) (4*t), mid, top] at hm
  have a : p*t < p*u := by omega
  have b : p*u < p*(t+1) := by
    rw [Nat.mul_succ]
    dsimp [p] at *
    omega
  have := (Nat.mul_lt_mul_left hp.pos).mp a
  have := (Nat.mul_lt_mul_left hp.pos).mp b
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a093456.main) := by
  intro h
  obtain ⟨M, hM⟩ := h.bddAbove
  obtain ⟨p, hp, hlarge, hmod⟩ := Nat.exists_prime_gt_modEq_one (8*M+16) (k := 8) (by decide)
  change p % 8 = 1 at hmod
  let t := p / 8
  have heq : 8*t+1 = p := by dsimp [t]; omega
  have hbad := bad_block t (by omega) (heq ▸ hp)
  have hbound : 4*t+1 ≤ M := hM (show 4*t+1 ∈ _ from ⟨by omega, by simpa using hbad⟩)
  omega
