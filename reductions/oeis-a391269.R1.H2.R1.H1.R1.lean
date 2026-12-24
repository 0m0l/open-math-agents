import OMAReductions.R_oeis_a391269_R1_H2_R1
import Mathlib

/-
  Explicit trajectory witnesses for 3 < p ≤ 400 of H1 of oeis-a391269.R1.H2.R1.
  The leftover is the same statement for p > 400.
-/

namespace OMA.R_oeis_a391269_R1_H2_R1_H1_R1

open OMA.S_oeis_a391269

private lemma gpf_eq (m p : ℕ) (fs : List ℕ) (hprod : fs.prod = m)
    (hprimes : ∀ q ∈ fs, q.Prime) (hmem : p ∈ fs) (hle : ∀ q ∈ fs, q ≤ p) :
    gpf m = p := by
  have hm0 : m ≠ 0 := by
    rw [← hprod]; exact List.prod_ne_zero (fun h => (hprimes 0 h).ne_zero rfl)
  have hpf : m.primeFactors = fs.toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset, ne_eq, hm0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, hd⟩
      exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq) (fun b hb => Nat.prime_iff.mp (hprimes b hb)) (hprod ▸ hd)
    · intro hq
      exact ⟨hprimes q hq, hprod ▸ List.dvd_prod hq⟩
  unfold gpf
  rw [hpf]
  exact le_antisymm (Finset.sup_le fun q hq => hle q (List.mem_toFinset.mp hq))
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))

private theorem exists_4 (hp1 : Nat.Prime 4) (hp2 : Nat.Prime (2 * 4 + 1)) (hp3 : Nat.Prime (4 * 4 + 3)) (hp4 : Nat.Prime (8 * 4 + 7)) : ∃ j : ℕ, g^[j] (8 * 4 + 7) ≤ 4 :=
  absurd hp1 (by norm_num)
private theorem exists_5 (hp1 : Nat.Prime 5) (hp2 : Nat.Prime (2 * 5 + 1)) (hp3 : Nat.Prime (4 * 5 + 3)) (hp4 : Nat.Prime (8 * 5 + 7)) : ∃ j : ℕ, g^[j] (8 * 5 + 7) ≤ 5 := by
  have h1 : g 47 = 19 := gpf_eq 95 19 [5, 19] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 19 = 13 := gpf_eq 39 13 [3, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 13 = 3 := gpf_eq 27 3 [3, 3, 3] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨3, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_zero_apply]
  norm_num
private theorem exists_6 (hp1 : Nat.Prime 6) (hp2 : Nat.Prime (2 * 6 + 1)) (hp3 : Nat.Prime (4 * 6 + 3)) (hp4 : Nat.Prime (8 * 6 + 7)) : ∃ j : ℕ, g^[j] (8 * 6 + 7) ≤ 6 :=
  absurd hp1 (by norm_num)
private theorem exists_7 (hp1 : Nat.Prime 7) (hp2 : Nat.Prime (2 * 7 + 1)) (hp3 : Nat.Prime (4 * 7 + 3)) (hp4 : Nat.Prime (8 * 7 + 7)) : ∃ j : ℕ, g^[j] (8 * 7 + 7) ≤ 7 :=
  absurd hp2 (by norm_num)
private theorem exists_8 (hp1 : Nat.Prime 8) (hp2 : Nat.Prime (2 * 8 + 1)) (hp3 : Nat.Prime (4 * 8 + 3)) (hp4 : Nat.Prime (8 * 8 + 7)) : ∃ j : ℕ, g^[j] (8 * 8 + 7) ≤ 8 :=
  absurd hp1 (by norm_num)
private theorem exists_9 (hp1 : Nat.Prime 9) (hp2 : Nat.Prime (2 * 9 + 1)) (hp3 : Nat.Prime (4 * 9 + 3)) (hp4 : Nat.Prime (8 * 9 + 7)) : ∃ j : ℕ, g^[j] (8 * 9 + 7) ≤ 9 :=
  absurd hp1 (by norm_num)
private theorem exists_10 (hp1 : Nat.Prime 10) (hp2 : Nat.Prime (2 * 10 + 1)) (hp3 : Nat.Prime (4 * 10 + 3)) (hp4 : Nat.Prime (8 * 10 + 7)) : ∃ j : ℕ, g^[j] (8 * 10 + 7) ≤ 10 :=
  absurd hp1 (by norm_num)
private theorem exists_11 (hp1 : Nat.Prime 11) (hp2 : Nat.Prime (2 * 11 + 1)) (hp3 : Nat.Prime (4 * 11 + 3)) (hp4 : Nat.Prime (8 * 11 + 7)) : ∃ j : ℕ, g^[j] (8 * 11 + 7) ≤ 11 :=
  absurd hp4 (by norm_num)
private theorem exists_12 (hp1 : Nat.Prime 12) (hp2 : Nat.Prime (2 * 12 + 1)) (hp3 : Nat.Prime (4 * 12 + 3)) (hp4 : Nat.Prime (8 * 12 + 7)) : ∃ j : ℕ, g^[j] (8 * 12 + 7) ≤ 12 :=
  absurd hp1 (by norm_num)
private theorem exists_13 (hp1 : Nat.Prime 13) (hp2 : Nat.Prime (2 * 13 + 1)) (hp3 : Nat.Prime (4 * 13 + 3)) (hp4 : Nat.Prime (8 * 13 + 7)) : ∃ j : ℕ, g^[j] (8 * 13 + 7) ≤ 13 :=
  absurd hp2 (by norm_num)
private theorem exists_14 (hp1 : Nat.Prime 14) (hp2 : Nat.Prime (2 * 14 + 1)) (hp3 : Nat.Prime (4 * 14 + 3)) (hp4 : Nat.Prime (8 * 14 + 7)) : ∃ j : ℕ, g^[j] (8 * 14 + 7) ≤ 14 :=
  absurd hp1 (by norm_num)
private theorem exists_15 (hp1 : Nat.Prime 15) (hp2 : Nat.Prime (2 * 15 + 1)) (hp3 : Nat.Prime (4 * 15 + 3)) (hp4 : Nat.Prime (8 * 15 + 7)) : ∃ j : ℕ, g^[j] (8 * 15 + 7) ≤ 15 :=
  absurd hp1 (by norm_num)
private theorem exists_16 (hp1 : Nat.Prime 16) (hp2 : Nat.Prime (2 * 16 + 1)) (hp3 : Nat.Prime (4 * 16 + 3)) (hp4 : Nat.Prime (8 * 16 + 7)) : ∃ j : ℕ, g^[j] (8 * 16 + 7) ≤ 16 :=
  absurd hp1 (by norm_num)
private theorem exists_17 (hp1 : Nat.Prime 17) (hp2 : Nat.Prime (2 * 17 + 1)) (hp3 : Nat.Prime (4 * 17 + 3)) (hp4 : Nat.Prime (8 * 17 + 7)) : ∃ j : ℕ, g^[j] (8 * 17 + 7) ≤ 17 :=
  absurd hp2 (by norm_num)
private theorem exists_18 (hp1 : Nat.Prime 18) (hp2 : Nat.Prime (2 * 18 + 1)) (hp3 : Nat.Prime (4 * 18 + 3)) (hp4 : Nat.Prime (8 * 18 + 7)) : ∃ j : ℕ, g^[j] (8 * 18 + 7) ≤ 18 :=
  absurd hp1 (by norm_num)
private theorem exists_19 (hp1 : Nat.Prime 19) (hp2 : Nat.Prime (2 * 19 + 1)) (hp3 : Nat.Prime (4 * 19 + 3)) (hp4 : Nat.Prime (8 * 19 + 7)) : ∃ j : ℕ, g^[j] (8 * 19 + 7) ≤ 19 :=
  absurd hp2 (by norm_num)
private theorem exists_20 (hp1 : Nat.Prime 20) (hp2 : Nat.Prime (2 * 20 + 1)) (hp3 : Nat.Prime (4 * 20 + 3)) (hp4 : Nat.Prime (8 * 20 + 7)) : ∃ j : ℕ, g^[j] (8 * 20 + 7) ≤ 20 :=
  absurd hp1 (by norm_num)
private theorem exists_21 (hp1 : Nat.Prime 21) (hp2 : Nat.Prime (2 * 21 + 1)) (hp3 : Nat.Prime (4 * 21 + 3)) (hp4 : Nat.Prime (8 * 21 + 7)) : ∃ j : ℕ, g^[j] (8 * 21 + 7) ≤ 21 :=
  absurd hp1 (by norm_num)
private theorem exists_22 (hp1 : Nat.Prime 22) (hp2 : Nat.Prime (2 * 22 + 1)) (hp3 : Nat.Prime (4 * 22 + 3)) (hp4 : Nat.Prime (8 * 22 + 7)) : ∃ j : ℕ, g^[j] (8 * 22 + 7) ≤ 22 :=
  absurd hp1 (by norm_num)
private theorem exists_23 (hp1 : Nat.Prime 23) (hp2 : Nat.Prime (2 * 23 + 1)) (hp3 : Nat.Prime (4 * 23 + 3)) (hp4 : Nat.Prime (8 * 23 + 7)) : ∃ j : ℕ, g^[j] (8 * 23 + 7) ≤ 23 :=
  absurd hp3 (by norm_num)
private theorem exists_24 (hp1 : Nat.Prime 24) (hp2 : Nat.Prime (2 * 24 + 1)) (hp3 : Nat.Prime (4 * 24 + 3)) (hp4 : Nat.Prime (8 * 24 + 7)) : ∃ j : ℕ, g^[j] (8 * 24 + 7) ≤ 24 :=
  absurd hp1 (by norm_num)
private theorem exists_25 (hp1 : Nat.Prime 25) (hp2 : Nat.Prime (2 * 25 + 1)) (hp3 : Nat.Prime (4 * 25 + 3)) (hp4 : Nat.Prime (8 * 25 + 7)) : ∃ j : ℕ, g^[j] (8 * 25 + 7) ≤ 25 :=
  absurd hp1 (by norm_num)
private theorem exists_26 (hp1 : Nat.Prime 26) (hp2 : Nat.Prime (2 * 26 + 1)) (hp3 : Nat.Prime (4 * 26 + 3)) (hp4 : Nat.Prime (8 * 26 + 7)) : ∃ j : ℕ, g^[j] (8 * 26 + 7) ≤ 26 :=
  absurd hp1 (by norm_num)
private theorem exists_27 (hp1 : Nat.Prime 27) (hp2 : Nat.Prime (2 * 27 + 1)) (hp3 : Nat.Prime (4 * 27 + 3)) (hp4 : Nat.Prime (8 * 27 + 7)) : ∃ j : ℕ, g^[j] (8 * 27 + 7) ≤ 27 :=
  absurd hp1 (by norm_num)
private theorem exists_28 (hp1 : Nat.Prime 28) (hp2 : Nat.Prime (2 * 28 + 1)) (hp3 : Nat.Prime (4 * 28 + 3)) (hp4 : Nat.Prime (8 * 28 + 7)) : ∃ j : ℕ, g^[j] (8 * 28 + 7) ≤ 28 :=
  absurd hp1 (by norm_num)
private theorem exists_29 (hp1 : Nat.Prime 29) (hp2 : Nat.Prime (2 * 29 + 1)) (hp3 : Nat.Prime (4 * 29 + 3)) (hp4 : Nat.Prime (8 * 29 + 7)) : ∃ j : ℕ, g^[j] (8 * 29 + 7) ≤ 29 :=
  absurd hp3 (by norm_num)
private theorem exists_30 (hp1 : Nat.Prime 30) (hp2 : Nat.Prime (2 * 30 + 1)) (hp3 : Nat.Prime (4 * 30 + 3)) (hp4 : Nat.Prime (8 * 30 + 7)) : ∃ j : ℕ, g^[j] (8 * 30 + 7) ≤ 30 :=
  absurd hp1 (by norm_num)
private theorem exists_31 (hp1 : Nat.Prime 31) (hp2 : Nat.Prime (2 * 31 + 1)) (hp3 : Nat.Prime (4 * 31 + 3)) (hp4 : Nat.Prime (8 * 31 + 7)) : ∃ j : ℕ, g^[j] (8 * 31 + 7) ≤ 31 :=
  absurd hp2 (by norm_num)
private theorem exists_32 (hp1 : Nat.Prime 32) (hp2 : Nat.Prime (2 * 32 + 1)) (hp3 : Nat.Prime (4 * 32 + 3)) (hp4 : Nat.Prime (8 * 32 + 7)) : ∃ j : ℕ, g^[j] (8 * 32 + 7) ≤ 32 :=
  absurd hp1 (by norm_num)
private theorem exists_33 (hp1 : Nat.Prime 33) (hp2 : Nat.Prime (2 * 33 + 1)) (hp3 : Nat.Prime (4 * 33 + 3)) (hp4 : Nat.Prime (8 * 33 + 7)) : ∃ j : ℕ, g^[j] (8 * 33 + 7) ≤ 33 :=
  absurd hp1 (by norm_num)
private theorem exists_34 (hp1 : Nat.Prime 34) (hp2 : Nat.Prime (2 * 34 + 1)) (hp3 : Nat.Prime (4 * 34 + 3)) (hp4 : Nat.Prime (8 * 34 + 7)) : ∃ j : ℕ, g^[j] (8 * 34 + 7) ≤ 34 :=
  absurd hp1 (by norm_num)
private theorem exists_35 (hp1 : Nat.Prime 35) (hp2 : Nat.Prime (2 * 35 + 1)) (hp3 : Nat.Prime (4 * 35 + 3)) (hp4 : Nat.Prime (8 * 35 + 7)) : ∃ j : ℕ, g^[j] (8 * 35 + 7) ≤ 35 :=
  absurd hp1 (by norm_num)
private theorem exists_36 (hp1 : Nat.Prime 36) (hp2 : Nat.Prime (2 * 36 + 1)) (hp3 : Nat.Prime (4 * 36 + 3)) (hp4 : Nat.Prime (8 * 36 + 7)) : ∃ j : ℕ, g^[j] (8 * 36 + 7) ≤ 36 :=
  absurd hp1 (by norm_num)
private theorem exists_37 (hp1 : Nat.Prime 37) (hp2 : Nat.Prime (2 * 37 + 1)) (hp3 : Nat.Prime (4 * 37 + 3)) (hp4 : Nat.Prime (8 * 37 + 7)) : ∃ j : ℕ, g^[j] (8 * 37 + 7) ≤ 37 :=
  absurd hp2 (by norm_num)
private theorem exists_38 (hp1 : Nat.Prime 38) (hp2 : Nat.Prime (2 * 38 + 1)) (hp3 : Nat.Prime (4 * 38 + 3)) (hp4 : Nat.Prime (8 * 38 + 7)) : ∃ j : ℕ, g^[j] (8 * 38 + 7) ≤ 38 :=
  absurd hp1 (by norm_num)
private theorem exists_39 (hp1 : Nat.Prime 39) (hp2 : Nat.Prime (2 * 39 + 1)) (hp3 : Nat.Prime (4 * 39 + 3)) (hp4 : Nat.Prime (8 * 39 + 7)) : ∃ j : ℕ, g^[j] (8 * 39 + 7) ≤ 39 :=
  absurd hp1 (by norm_num)
private theorem exists_40 (hp1 : Nat.Prime 40) (hp2 : Nat.Prime (2 * 40 + 1)) (hp3 : Nat.Prime (4 * 40 + 3)) (hp4 : Nat.Prime (8 * 40 + 7)) : ∃ j : ℕ, g^[j] (8 * 40 + 7) ≤ 40 :=
  absurd hp1 (by norm_num)
private theorem exists_41 (hp1 : Nat.Prime 41) (hp2 : Nat.Prime (2 * 41 + 1)) (hp3 : Nat.Prime (4 * 41 + 3)) (hp4 : Nat.Prime (8 * 41 + 7)) : ∃ j : ℕ, g^[j] (8 * 41 + 7) ≤ 41 :=
  absurd hp4 (by norm_num)
private theorem exists_42 (hp1 : Nat.Prime 42) (hp2 : Nat.Prime (2 * 42 + 1)) (hp3 : Nat.Prime (4 * 42 + 3)) (hp4 : Nat.Prime (8 * 42 + 7)) : ∃ j : ℕ, g^[j] (8 * 42 + 7) ≤ 42 :=
  absurd hp1 (by norm_num)
private theorem exists_43 (hp1 : Nat.Prime 43) (hp2 : Nat.Prime (2 * 43 + 1)) (hp3 : Nat.Prime (4 * 43 + 3)) (hp4 : Nat.Prime (8 * 43 + 7)) : ∃ j : ℕ, g^[j] (8 * 43 + 7) ≤ 43 :=
  absurd hp2 (by norm_num)
private theorem exists_44 (hp1 : Nat.Prime 44) (hp2 : Nat.Prime (2 * 44 + 1)) (hp3 : Nat.Prime (4 * 44 + 3)) (hp4 : Nat.Prime (8 * 44 + 7)) : ∃ j : ℕ, g^[j] (8 * 44 + 7) ≤ 44 :=
  absurd hp1 (by norm_num)
private theorem exists_45 (hp1 : Nat.Prime 45) (hp2 : Nat.Prime (2 * 45 + 1)) (hp3 : Nat.Prime (4 * 45 + 3)) (hp4 : Nat.Prime (8 * 45 + 7)) : ∃ j : ℕ, g^[j] (8 * 45 + 7) ≤ 45 :=
  absurd hp1 (by norm_num)
private theorem exists_46 (hp1 : Nat.Prime 46) (hp2 : Nat.Prime (2 * 46 + 1)) (hp3 : Nat.Prime (4 * 46 + 3)) (hp4 : Nat.Prime (8 * 46 + 7)) : ∃ j : ℕ, g^[j] (8 * 46 + 7) ≤ 46 :=
  absurd hp1 (by norm_num)
private theorem exists_47 (hp1 : Nat.Prime 47) (hp2 : Nat.Prime (2 * 47 + 1)) (hp3 : Nat.Prime (4 * 47 + 3)) (hp4 : Nat.Prime (8 * 47 + 7)) : ∃ j : ℕ, g^[j] (8 * 47 + 7) ≤ 47 :=
  absurd hp2 (by norm_num)
private theorem exists_48 (hp1 : Nat.Prime 48) (hp2 : Nat.Prime (2 * 48 + 1)) (hp3 : Nat.Prime (4 * 48 + 3)) (hp4 : Nat.Prime (8 * 48 + 7)) : ∃ j : ℕ, g^[j] (8 * 48 + 7) ≤ 48 :=
  absurd hp1 (by norm_num)
private theorem exists_49 (hp1 : Nat.Prime 49) (hp2 : Nat.Prime (2 * 49 + 1)) (hp3 : Nat.Prime (4 * 49 + 3)) (hp4 : Nat.Prime (8 * 49 + 7)) : ∃ j : ℕ, g^[j] (8 * 49 + 7) ≤ 49 :=
  absurd hp1 (by norm_num)
private theorem exists_50 (hp1 : Nat.Prime 50) (hp2 : Nat.Prime (2 * 50 + 1)) (hp3 : Nat.Prime (4 * 50 + 3)) (hp4 : Nat.Prime (8 * 50 + 7)) : ∃ j : ℕ, g^[j] (8 * 50 + 7) ≤ 50 :=
  absurd hp1 (by norm_num)
private theorem exists_51 (hp1 : Nat.Prime 51) (hp2 : Nat.Prime (2 * 51 + 1)) (hp3 : Nat.Prime (4 * 51 + 3)) (hp4 : Nat.Prime (8 * 51 + 7)) : ∃ j : ℕ, g^[j] (8 * 51 + 7) ≤ 51 :=
  absurd hp1 (by norm_num)
private theorem exists_52 (hp1 : Nat.Prime 52) (hp2 : Nat.Prime (2 * 52 + 1)) (hp3 : Nat.Prime (4 * 52 + 3)) (hp4 : Nat.Prime (8 * 52 + 7)) : ∃ j : ℕ, g^[j] (8 * 52 + 7) ≤ 52 :=
  absurd hp1 (by norm_num)
private theorem exists_53 (hp1 : Nat.Prime 53) (hp2 : Nat.Prime (2 * 53 + 1)) (hp3 : Nat.Prime (4 * 53 + 3)) (hp4 : Nat.Prime (8 * 53 + 7)) : ∃ j : ℕ, g^[j] (8 * 53 + 7) ≤ 53 :=
  absurd hp3 (by norm_num)
private theorem exists_54 (hp1 : Nat.Prime 54) (hp2 : Nat.Prime (2 * 54 + 1)) (hp3 : Nat.Prime (4 * 54 + 3)) (hp4 : Nat.Prime (8 * 54 + 7)) : ∃ j : ℕ, g^[j] (8 * 54 + 7) ≤ 54 :=
  absurd hp1 (by norm_num)
private theorem exists_55 (hp1 : Nat.Prime 55) (hp2 : Nat.Prime (2 * 55 + 1)) (hp3 : Nat.Prime (4 * 55 + 3)) (hp4 : Nat.Prime (8 * 55 + 7)) : ∃ j : ℕ, g^[j] (8 * 55 + 7) ≤ 55 :=
  absurd hp1 (by norm_num)
private theorem exists_56 (hp1 : Nat.Prime 56) (hp2 : Nat.Prime (2 * 56 + 1)) (hp3 : Nat.Prime (4 * 56 + 3)) (hp4 : Nat.Prime (8 * 56 + 7)) : ∃ j : ℕ, g^[j] (8 * 56 + 7) ≤ 56 :=
  absurd hp1 (by norm_num)
private theorem exists_57 (hp1 : Nat.Prime 57) (hp2 : Nat.Prime (2 * 57 + 1)) (hp3 : Nat.Prime (4 * 57 + 3)) (hp4 : Nat.Prime (8 * 57 + 7)) : ∃ j : ℕ, g^[j] (8 * 57 + 7) ≤ 57 :=
  absurd hp1 (by norm_num)
private theorem exists_58 (hp1 : Nat.Prime 58) (hp2 : Nat.Prime (2 * 58 + 1)) (hp3 : Nat.Prime (4 * 58 + 3)) (hp4 : Nat.Prime (8 * 58 + 7)) : ∃ j : ℕ, g^[j] (8 * 58 + 7) ≤ 58 :=
  absurd hp1 (by norm_num)
private theorem exists_59 (hp1 : Nat.Prime 59) (hp2 : Nat.Prime (2 * 59 + 1)) (hp3 : Nat.Prime (4 * 59 + 3)) (hp4 : Nat.Prime (8 * 59 + 7)) : ∃ j : ℕ, g^[j] (8 * 59 + 7) ≤ 59 :=
  absurd hp2 (by norm_num)
private theorem exists_60 (hp1 : Nat.Prime 60) (hp2 : Nat.Prime (2 * 60 + 1)) (hp3 : Nat.Prime (4 * 60 + 3)) (hp4 : Nat.Prime (8 * 60 + 7)) : ∃ j : ℕ, g^[j] (8 * 60 + 7) ≤ 60 :=
  absurd hp1 (by norm_num)
private theorem exists_61 (hp1 : Nat.Prime 61) (hp2 : Nat.Prime (2 * 61 + 1)) (hp3 : Nat.Prime (4 * 61 + 3)) (hp4 : Nat.Prime (8 * 61 + 7)) : ∃ j : ℕ, g^[j] (8 * 61 + 7) ≤ 61 :=
  absurd hp2 (by norm_num)
private theorem exists_62 (hp1 : Nat.Prime 62) (hp2 : Nat.Prime (2 * 62 + 1)) (hp3 : Nat.Prime (4 * 62 + 3)) (hp4 : Nat.Prime (8 * 62 + 7)) : ∃ j : ℕ, g^[j] (8 * 62 + 7) ≤ 62 :=
  absurd hp1 (by norm_num)
private theorem exists_63 (hp1 : Nat.Prime 63) (hp2 : Nat.Prime (2 * 63 + 1)) (hp3 : Nat.Prime (4 * 63 + 3)) (hp4 : Nat.Prime (8 * 63 + 7)) : ∃ j : ℕ, g^[j] (8 * 63 + 7) ≤ 63 :=
  absurd hp1 (by norm_num)
private theorem exists_64 (hp1 : Nat.Prime 64) (hp2 : Nat.Prime (2 * 64 + 1)) (hp3 : Nat.Prime (4 * 64 + 3)) (hp4 : Nat.Prime (8 * 64 + 7)) : ∃ j : ℕ, g^[j] (8 * 64 + 7) ≤ 64 :=
  absurd hp1 (by norm_num)
private theorem exists_65 (hp1 : Nat.Prime 65) (hp2 : Nat.Prime (2 * 65 + 1)) (hp3 : Nat.Prime (4 * 65 + 3)) (hp4 : Nat.Prime (8 * 65 + 7)) : ∃ j : ℕ, g^[j] (8 * 65 + 7) ≤ 65 :=
  absurd hp1 (by norm_num)
private theorem exists_66 (hp1 : Nat.Prime 66) (hp2 : Nat.Prime (2 * 66 + 1)) (hp3 : Nat.Prime (4 * 66 + 3)) (hp4 : Nat.Prime (8 * 66 + 7)) : ∃ j : ℕ, g^[j] (8 * 66 + 7) ≤ 66 :=
  absurd hp1 (by norm_num)
private theorem exists_67 (hp1 : Nat.Prime 67) (hp2 : Nat.Prime (2 * 67 + 1)) (hp3 : Nat.Prime (4 * 67 + 3)) (hp4 : Nat.Prime (8 * 67 + 7)) : ∃ j : ℕ, g^[j] (8 * 67 + 7) ≤ 67 :=
  absurd hp2 (by norm_num)
private theorem exists_68 (hp1 : Nat.Prime 68) (hp2 : Nat.Prime (2 * 68 + 1)) (hp3 : Nat.Prime (4 * 68 + 3)) (hp4 : Nat.Prime (8 * 68 + 7)) : ∃ j : ℕ, g^[j] (8 * 68 + 7) ≤ 68 :=
  absurd hp1 (by norm_num)
private theorem exists_69 (hp1 : Nat.Prime 69) (hp2 : Nat.Prime (2 * 69 + 1)) (hp3 : Nat.Prime (4 * 69 + 3)) (hp4 : Nat.Prime (8 * 69 + 7)) : ∃ j : ℕ, g^[j] (8 * 69 + 7) ≤ 69 :=
  absurd hp1 (by norm_num)
private theorem exists_70 (hp1 : Nat.Prime 70) (hp2 : Nat.Prime (2 * 70 + 1)) (hp3 : Nat.Prime (4 * 70 + 3)) (hp4 : Nat.Prime (8 * 70 + 7)) : ∃ j : ℕ, g^[j] (8 * 70 + 7) ≤ 70 :=
  absurd hp1 (by norm_num)
private theorem exists_71 (hp1 : Nat.Prime 71) (hp2 : Nat.Prime (2 * 71 + 1)) (hp3 : Nat.Prime (4 * 71 + 3)) (hp4 : Nat.Prime (8 * 71 + 7)) : ∃ j : ℕ, g^[j] (8 * 71 + 7) ≤ 71 :=
  absurd hp2 (by norm_num)
private theorem exists_72 (hp1 : Nat.Prime 72) (hp2 : Nat.Prime (2 * 72 + 1)) (hp3 : Nat.Prime (4 * 72 + 3)) (hp4 : Nat.Prime (8 * 72 + 7)) : ∃ j : ℕ, g^[j] (8 * 72 + 7) ≤ 72 :=
  absurd hp1 (by norm_num)
private theorem exists_73 (hp1 : Nat.Prime 73) (hp2 : Nat.Prime (2 * 73 + 1)) (hp3 : Nat.Prime (4 * 73 + 3)) (hp4 : Nat.Prime (8 * 73 + 7)) : ∃ j : ℕ, g^[j] (8 * 73 + 7) ≤ 73 :=
  absurd hp2 (by norm_num)
private theorem exists_74 (hp1 : Nat.Prime 74) (hp2 : Nat.Prime (2 * 74 + 1)) (hp3 : Nat.Prime (4 * 74 + 3)) (hp4 : Nat.Prime (8 * 74 + 7)) : ∃ j : ℕ, g^[j] (8 * 74 + 7) ≤ 74 :=
  absurd hp1 (by norm_num)
private theorem exists_75 (hp1 : Nat.Prime 75) (hp2 : Nat.Prime (2 * 75 + 1)) (hp3 : Nat.Prime (4 * 75 + 3)) (hp4 : Nat.Prime (8 * 75 + 7)) : ∃ j : ℕ, g^[j] (8 * 75 + 7) ≤ 75 :=
  absurd hp1 (by norm_num)
private theorem exists_76 (hp1 : Nat.Prime 76) (hp2 : Nat.Prime (2 * 76 + 1)) (hp3 : Nat.Prime (4 * 76 + 3)) (hp4 : Nat.Prime (8 * 76 + 7)) : ∃ j : ℕ, g^[j] (8 * 76 + 7) ≤ 76 :=
  absurd hp1 (by norm_num)
private theorem exists_77 (hp1 : Nat.Prime 77) (hp2 : Nat.Prime (2 * 77 + 1)) (hp3 : Nat.Prime (4 * 77 + 3)) (hp4 : Nat.Prime (8 * 77 + 7)) : ∃ j : ℕ, g^[j] (8 * 77 + 7) ≤ 77 :=
  absurd hp1 (by norm_num)
private theorem exists_78 (hp1 : Nat.Prime 78) (hp2 : Nat.Prime (2 * 78 + 1)) (hp3 : Nat.Prime (4 * 78 + 3)) (hp4 : Nat.Prime (8 * 78 + 7)) : ∃ j : ℕ, g^[j] (8 * 78 + 7) ≤ 78 :=
  absurd hp1 (by norm_num)
private theorem exists_79 (hp1 : Nat.Prime 79) (hp2 : Nat.Prime (2 * 79 + 1)) (hp3 : Nat.Prime (4 * 79 + 3)) (hp4 : Nat.Prime (8 * 79 + 7)) : ∃ j : ℕ, g^[j] (8 * 79 + 7) ≤ 79 :=
  absurd hp2 (by norm_num)
private theorem exists_80 (hp1 : Nat.Prime 80) (hp2 : Nat.Prime (2 * 80 + 1)) (hp3 : Nat.Prime (4 * 80 + 3)) (hp4 : Nat.Prime (8 * 80 + 7)) : ∃ j : ℕ, g^[j] (8 * 80 + 7) ≤ 80 :=
  absurd hp1 (by norm_num)
private theorem exists_81 (hp1 : Nat.Prime 81) (hp2 : Nat.Prime (2 * 81 + 1)) (hp3 : Nat.Prime (4 * 81 + 3)) (hp4 : Nat.Prime (8 * 81 + 7)) : ∃ j : ℕ, g^[j] (8 * 81 + 7) ≤ 81 :=
  absurd hp1 (by norm_num)
private theorem exists_82 (hp1 : Nat.Prime 82) (hp2 : Nat.Prime (2 * 82 + 1)) (hp3 : Nat.Prime (4 * 82 + 3)) (hp4 : Nat.Prime (8 * 82 + 7)) : ∃ j : ℕ, g^[j] (8 * 82 + 7) ≤ 82 :=
  absurd hp1 (by norm_num)
private theorem exists_83 (hp1 : Nat.Prime 83) (hp2 : Nat.Prime (2 * 83 + 1)) (hp3 : Nat.Prime (4 * 83 + 3)) (hp4 : Nat.Prime (8 * 83 + 7)) : ∃ j : ℕ, g^[j] (8 * 83 + 7) ≤ 83 :=
  absurd hp3 (by norm_num)
private theorem exists_84 (hp1 : Nat.Prime 84) (hp2 : Nat.Prime (2 * 84 + 1)) (hp3 : Nat.Prime (4 * 84 + 3)) (hp4 : Nat.Prime (8 * 84 + 7)) : ∃ j : ℕ, g^[j] (8 * 84 + 7) ≤ 84 :=
  absurd hp1 (by norm_num)
private theorem exists_85 (hp1 : Nat.Prime 85) (hp2 : Nat.Prime (2 * 85 + 1)) (hp3 : Nat.Prime (4 * 85 + 3)) (hp4 : Nat.Prime (8 * 85 + 7)) : ∃ j : ℕ, g^[j] (8 * 85 + 7) ≤ 85 :=
  absurd hp1 (by norm_num)
private theorem exists_86 (hp1 : Nat.Prime 86) (hp2 : Nat.Prime (2 * 86 + 1)) (hp3 : Nat.Prime (4 * 86 + 3)) (hp4 : Nat.Prime (8 * 86 + 7)) : ∃ j : ℕ, g^[j] (8 * 86 + 7) ≤ 86 :=
  absurd hp1 (by norm_num)
private theorem exists_87 (hp1 : Nat.Prime 87) (hp2 : Nat.Prime (2 * 87 + 1)) (hp3 : Nat.Prime (4 * 87 + 3)) (hp4 : Nat.Prime (8 * 87 + 7)) : ∃ j : ℕ, g^[j] (8 * 87 + 7) ≤ 87 :=
  absurd hp1 (by norm_num)
private theorem exists_88 (hp1 : Nat.Prime 88) (hp2 : Nat.Prime (2 * 88 + 1)) (hp3 : Nat.Prime (4 * 88 + 3)) (hp4 : Nat.Prime (8 * 88 + 7)) : ∃ j : ℕ, g^[j] (8 * 88 + 7) ≤ 88 :=
  absurd hp1 (by norm_num)
private theorem exists_89 (hp1 : Nat.Prime 89) (hp2 : Nat.Prime (2 * 89 + 1)) (hp3 : Nat.Prime (4 * 89 + 3)) (hp4 : Nat.Prime (8 * 89 + 7)) : ∃ j : ℕ, g^[j] (8 * 89 + 7) ≤ 89 := by
  have h1 : g 719 = 1439 := gpf_eq 1439 1439 [1439] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h2 : g 1439 = 2879 := gpf_eq 2879 2879 [2879] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 2879 = 443 := gpf_eq 5759 443 [13, 443] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 443 = 887 := gpf_eq 887 887 [887] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 887 = 71 := gpf_eq 1775 71 [5, 5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨5, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_zero_apply]
  norm_num
private theorem exists_90 (hp1 : Nat.Prime 90) (hp2 : Nat.Prime (2 * 90 + 1)) (hp3 : Nat.Prime (4 * 90 + 3)) (hp4 : Nat.Prime (8 * 90 + 7)) : ∃ j : ℕ, g^[j] (8 * 90 + 7) ≤ 90 :=
  absurd hp1 (by norm_num)
private theorem exists_91 (hp1 : Nat.Prime 91) (hp2 : Nat.Prime (2 * 91 + 1)) (hp3 : Nat.Prime (4 * 91 + 3)) (hp4 : Nat.Prime (8 * 91 + 7)) : ∃ j : ℕ, g^[j] (8 * 91 + 7) ≤ 91 :=
  absurd hp1 (by norm_num)
private theorem exists_92 (hp1 : Nat.Prime 92) (hp2 : Nat.Prime (2 * 92 + 1)) (hp3 : Nat.Prime (4 * 92 + 3)) (hp4 : Nat.Prime (8 * 92 + 7)) : ∃ j : ℕ, g^[j] (8 * 92 + 7) ≤ 92 :=
  absurd hp1 (by norm_num)
private theorem exists_93 (hp1 : Nat.Prime 93) (hp2 : Nat.Prime (2 * 93 + 1)) (hp3 : Nat.Prime (4 * 93 + 3)) (hp4 : Nat.Prime (8 * 93 + 7)) : ∃ j : ℕ, g^[j] (8 * 93 + 7) ≤ 93 :=
  absurd hp1 (by norm_num)
private theorem exists_94 (hp1 : Nat.Prime 94) (hp2 : Nat.Prime (2 * 94 + 1)) (hp3 : Nat.Prime (4 * 94 + 3)) (hp4 : Nat.Prime (8 * 94 + 7)) : ∃ j : ℕ, g^[j] (8 * 94 + 7) ≤ 94 :=
  absurd hp1 (by norm_num)
private theorem exists_95 (hp1 : Nat.Prime 95) (hp2 : Nat.Prime (2 * 95 + 1)) (hp3 : Nat.Prime (4 * 95 + 3)) (hp4 : Nat.Prime (8 * 95 + 7)) : ∃ j : ℕ, g^[j] (8 * 95 + 7) ≤ 95 :=
  absurd hp1 (by norm_num)
private theorem exists_96 (hp1 : Nat.Prime 96) (hp2 : Nat.Prime (2 * 96 + 1)) (hp3 : Nat.Prime (4 * 96 + 3)) (hp4 : Nat.Prime (8 * 96 + 7)) : ∃ j : ℕ, g^[j] (8 * 96 + 7) ≤ 96 :=
  absurd hp1 (by norm_num)
private theorem exists_97 (hp1 : Nat.Prime 97) (hp2 : Nat.Prime (2 * 97 + 1)) (hp3 : Nat.Prime (4 * 97 + 3)) (hp4 : Nat.Prime (8 * 97 + 7)) : ∃ j : ℕ, g^[j] (8 * 97 + 7) ≤ 97 :=
  absurd hp2 (by norm_num)
private theorem exists_98 (hp1 : Nat.Prime 98) (hp2 : Nat.Prime (2 * 98 + 1)) (hp3 : Nat.Prime (4 * 98 + 3)) (hp4 : Nat.Prime (8 * 98 + 7)) : ∃ j : ℕ, g^[j] (8 * 98 + 7) ≤ 98 :=
  absurd hp1 (by norm_num)
private theorem exists_99 (hp1 : Nat.Prime 99) (hp2 : Nat.Prime (2 * 99 + 1)) (hp3 : Nat.Prime (4 * 99 + 3)) (hp4 : Nat.Prime (8 * 99 + 7)) : ∃ j : ℕ, g^[j] (8 * 99 + 7) ≤ 99 :=
  absurd hp1 (by norm_num)
private theorem exists_100 (hp1 : Nat.Prime 100) (hp2 : Nat.Prime (2 * 100 + 1)) (hp3 : Nat.Prime (4 * 100 + 3)) (hp4 : Nat.Prime (8 * 100 + 7)) : ∃ j : ℕ, g^[j] (8 * 100 + 7) ≤ 100 :=
  absurd hp1 (by norm_num)
private theorem exists_101 (hp1 : Nat.Prime 101) (hp2 : Nat.Prime (2 * 101 + 1)) (hp3 : Nat.Prime (4 * 101 + 3)) (hp4 : Nat.Prime (8 * 101 + 7)) : ∃ j : ℕ, g^[j] (8 * 101 + 7) ≤ 101 :=
  absurd hp2 (by norm_num)
private theorem exists_102 (hp1 : Nat.Prime 102) (hp2 : Nat.Prime (2 * 102 + 1)) (hp3 : Nat.Prime (4 * 102 + 3)) (hp4 : Nat.Prime (8 * 102 + 7)) : ∃ j : ℕ, g^[j] (8 * 102 + 7) ≤ 102 :=
  absurd hp1 (by norm_num)
private theorem exists_103 (hp1 : Nat.Prime 103) (hp2 : Nat.Prime (2 * 103 + 1)) (hp3 : Nat.Prime (4 * 103 + 3)) (hp4 : Nat.Prime (8 * 103 + 7)) : ∃ j : ℕ, g^[j] (8 * 103 + 7) ≤ 103 :=
  absurd hp2 (by norm_num)
private theorem exists_104 (hp1 : Nat.Prime 104) (hp2 : Nat.Prime (2 * 104 + 1)) (hp3 : Nat.Prime (4 * 104 + 3)) (hp4 : Nat.Prime (8 * 104 + 7)) : ∃ j : ℕ, g^[j] (8 * 104 + 7) ≤ 104 :=
  absurd hp1 (by norm_num)
private theorem exists_105 (hp1 : Nat.Prime 105) (hp2 : Nat.Prime (2 * 105 + 1)) (hp3 : Nat.Prime (4 * 105 + 3)) (hp4 : Nat.Prime (8 * 105 + 7)) : ∃ j : ℕ, g^[j] (8 * 105 + 7) ≤ 105 :=
  absurd hp1 (by norm_num)
private theorem exists_106 (hp1 : Nat.Prime 106) (hp2 : Nat.Prime (2 * 106 + 1)) (hp3 : Nat.Prime (4 * 106 + 3)) (hp4 : Nat.Prime (8 * 106 + 7)) : ∃ j : ℕ, g^[j] (8 * 106 + 7) ≤ 106 :=
  absurd hp1 (by norm_num)
private theorem exists_107 (hp1 : Nat.Prime 107) (hp2 : Nat.Prime (2 * 107 + 1)) (hp3 : Nat.Prime (4 * 107 + 3)) (hp4 : Nat.Prime (8 * 107 + 7)) : ∃ j : ℕ, g^[j] (8 * 107 + 7) ≤ 107 :=
  absurd hp2 (by norm_num)
private theorem exists_108 (hp1 : Nat.Prime 108) (hp2 : Nat.Prime (2 * 108 + 1)) (hp3 : Nat.Prime (4 * 108 + 3)) (hp4 : Nat.Prime (8 * 108 + 7)) : ∃ j : ℕ, g^[j] (8 * 108 + 7) ≤ 108 :=
  absurd hp1 (by norm_num)
private theorem exists_109 (hp1 : Nat.Prime 109) (hp2 : Nat.Prime (2 * 109 + 1)) (hp3 : Nat.Prime (4 * 109 + 3)) (hp4 : Nat.Prime (8 * 109 + 7)) : ∃ j : ℕ, g^[j] (8 * 109 + 7) ≤ 109 :=
  absurd hp2 (by norm_num)
private theorem exists_110 (hp1 : Nat.Prime 110) (hp2 : Nat.Prime (2 * 110 + 1)) (hp3 : Nat.Prime (4 * 110 + 3)) (hp4 : Nat.Prime (8 * 110 + 7)) : ∃ j : ℕ, g^[j] (8 * 110 + 7) ≤ 110 :=
  absurd hp1 (by norm_num)
private theorem exists_111 (hp1 : Nat.Prime 111) (hp2 : Nat.Prime (2 * 111 + 1)) (hp3 : Nat.Prime (4 * 111 + 3)) (hp4 : Nat.Prime (8 * 111 + 7)) : ∃ j : ℕ, g^[j] (8 * 111 + 7) ≤ 111 :=
  absurd hp1 (by norm_num)
private theorem exists_112 (hp1 : Nat.Prime 112) (hp2 : Nat.Prime (2 * 112 + 1)) (hp3 : Nat.Prime (4 * 112 + 3)) (hp4 : Nat.Prime (8 * 112 + 7)) : ∃ j : ℕ, g^[j] (8 * 112 + 7) ≤ 112 :=
  absurd hp1 (by norm_num)
private theorem exists_113 (hp1 : Nat.Prime 113) (hp2 : Nat.Prime (2 * 113 + 1)) (hp3 : Nat.Prime (4 * 113 + 3)) (hp4 : Nat.Prime (8 * 113 + 7)) : ∃ j : ℕ, g^[j] (8 * 113 + 7) ≤ 113 :=
  absurd hp3 (by norm_num)
private theorem exists_114 (hp1 : Nat.Prime 114) (hp2 : Nat.Prime (2 * 114 + 1)) (hp3 : Nat.Prime (4 * 114 + 3)) (hp4 : Nat.Prime (8 * 114 + 7)) : ∃ j : ℕ, g^[j] (8 * 114 + 7) ≤ 114 :=
  absurd hp1 (by norm_num)
private theorem exists_115 (hp1 : Nat.Prime 115) (hp2 : Nat.Prime (2 * 115 + 1)) (hp3 : Nat.Prime (4 * 115 + 3)) (hp4 : Nat.Prime (8 * 115 + 7)) : ∃ j : ℕ, g^[j] (8 * 115 + 7) ≤ 115 :=
  absurd hp1 (by norm_num)
private theorem exists_116 (hp1 : Nat.Prime 116) (hp2 : Nat.Prime (2 * 116 + 1)) (hp3 : Nat.Prime (4 * 116 + 3)) (hp4 : Nat.Prime (8 * 116 + 7)) : ∃ j : ℕ, g^[j] (8 * 116 + 7) ≤ 116 :=
  absurd hp1 (by norm_num)
private theorem exists_117 (hp1 : Nat.Prime 117) (hp2 : Nat.Prime (2 * 117 + 1)) (hp3 : Nat.Prime (4 * 117 + 3)) (hp4 : Nat.Prime (8 * 117 + 7)) : ∃ j : ℕ, g^[j] (8 * 117 + 7) ≤ 117 :=
  absurd hp1 (by norm_num)
private theorem exists_118 (hp1 : Nat.Prime 118) (hp2 : Nat.Prime (2 * 118 + 1)) (hp3 : Nat.Prime (4 * 118 + 3)) (hp4 : Nat.Prime (8 * 118 + 7)) : ∃ j : ℕ, g^[j] (8 * 118 + 7) ≤ 118 :=
  absurd hp1 (by norm_num)
private theorem exists_119 (hp1 : Nat.Prime 119) (hp2 : Nat.Prime (2 * 119 + 1)) (hp3 : Nat.Prime (4 * 119 + 3)) (hp4 : Nat.Prime (8 * 119 + 7)) : ∃ j : ℕ, g^[j] (8 * 119 + 7) ≤ 119 :=
  absurd hp1 (by norm_num)
private theorem exists_120 (hp1 : Nat.Prime 120) (hp2 : Nat.Prime (2 * 120 + 1)) (hp3 : Nat.Prime (4 * 120 + 3)) (hp4 : Nat.Prime (8 * 120 + 7)) : ∃ j : ℕ, g^[j] (8 * 120 + 7) ≤ 120 :=
  absurd hp1 (by norm_num)
private theorem exists_121 (hp1 : Nat.Prime 121) (hp2 : Nat.Prime (2 * 121 + 1)) (hp3 : Nat.Prime (4 * 121 + 3)) (hp4 : Nat.Prime (8 * 121 + 7)) : ∃ j : ℕ, g^[j] (8 * 121 + 7) ≤ 121 :=
  absurd hp1 (by norm_num)
private theorem exists_122 (hp1 : Nat.Prime 122) (hp2 : Nat.Prime (2 * 122 + 1)) (hp3 : Nat.Prime (4 * 122 + 3)) (hp4 : Nat.Prime (8 * 122 + 7)) : ∃ j : ℕ, g^[j] (8 * 122 + 7) ≤ 122 :=
  absurd hp1 (by norm_num)
private theorem exists_123 (hp1 : Nat.Prime 123) (hp2 : Nat.Prime (2 * 123 + 1)) (hp3 : Nat.Prime (4 * 123 + 3)) (hp4 : Nat.Prime (8 * 123 + 7)) : ∃ j : ℕ, g^[j] (8 * 123 + 7) ≤ 123 :=
  absurd hp1 (by norm_num)
private theorem exists_124 (hp1 : Nat.Prime 124) (hp2 : Nat.Prime (2 * 124 + 1)) (hp3 : Nat.Prime (4 * 124 + 3)) (hp4 : Nat.Prime (8 * 124 + 7)) : ∃ j : ℕ, g^[j] (8 * 124 + 7) ≤ 124 :=
  absurd hp1 (by norm_num)
private theorem exists_125 (hp1 : Nat.Prime 125) (hp2 : Nat.Prime (2 * 125 + 1)) (hp3 : Nat.Prime (4 * 125 + 3)) (hp4 : Nat.Prime (8 * 125 + 7)) : ∃ j : ℕ, g^[j] (8 * 125 + 7) ≤ 125 :=
  absurd hp1 (by norm_num)
private theorem exists_126 (hp1 : Nat.Prime 126) (hp2 : Nat.Prime (2 * 126 + 1)) (hp3 : Nat.Prime (4 * 126 + 3)) (hp4 : Nat.Prime (8 * 126 + 7)) : ∃ j : ℕ, g^[j] (8 * 126 + 7) ≤ 126 :=
  absurd hp1 (by norm_num)
private theorem exists_127 (hp1 : Nat.Prime 127) (hp2 : Nat.Prime (2 * 127 + 1)) (hp3 : Nat.Prime (4 * 127 + 3)) (hp4 : Nat.Prime (8 * 127 + 7)) : ∃ j : ℕ, g^[j] (8 * 127 + 7) ≤ 127 :=
  absurd hp2 (by norm_num)
private theorem exists_128 (hp1 : Nat.Prime 128) (hp2 : Nat.Prime (2 * 128 + 1)) (hp3 : Nat.Prime (4 * 128 + 3)) (hp4 : Nat.Prime (8 * 128 + 7)) : ∃ j : ℕ, g^[j] (8 * 128 + 7) ≤ 128 :=
  absurd hp1 (by norm_num)
private theorem exists_129 (hp1 : Nat.Prime 129) (hp2 : Nat.Prime (2 * 129 + 1)) (hp3 : Nat.Prime (4 * 129 + 3)) (hp4 : Nat.Prime (8 * 129 + 7)) : ∃ j : ℕ, g^[j] (8 * 129 + 7) ≤ 129 :=
  absurd hp1 (by norm_num)
private theorem exists_130 (hp1 : Nat.Prime 130) (hp2 : Nat.Prime (2 * 130 + 1)) (hp3 : Nat.Prime (4 * 130 + 3)) (hp4 : Nat.Prime (8 * 130 + 7)) : ∃ j : ℕ, g^[j] (8 * 130 + 7) ≤ 130 :=
  absurd hp1 (by norm_num)
private theorem exists_131 (hp1 : Nat.Prime 131) (hp2 : Nat.Prime (2 * 131 + 1)) (hp3 : Nat.Prime (4 * 131 + 3)) (hp4 : Nat.Prime (8 * 131 + 7)) : ∃ j : ℕ, g^[j] (8 * 131 + 7) ≤ 131 :=
  absurd hp3 (by norm_num)
private theorem exists_132 (hp1 : Nat.Prime 132) (hp2 : Nat.Prime (2 * 132 + 1)) (hp3 : Nat.Prime (4 * 132 + 3)) (hp4 : Nat.Prime (8 * 132 + 7)) : ∃ j : ℕ, g^[j] (8 * 132 + 7) ≤ 132 :=
  absurd hp1 (by norm_num)
private theorem exists_133 (hp1 : Nat.Prime 133) (hp2 : Nat.Prime (2 * 133 + 1)) (hp3 : Nat.Prime (4 * 133 + 3)) (hp4 : Nat.Prime (8 * 133 + 7)) : ∃ j : ℕ, g^[j] (8 * 133 + 7) ≤ 133 :=
  absurd hp1 (by norm_num)
private theorem exists_134 (hp1 : Nat.Prime 134) (hp2 : Nat.Prime (2 * 134 + 1)) (hp3 : Nat.Prime (4 * 134 + 3)) (hp4 : Nat.Prime (8 * 134 + 7)) : ∃ j : ℕ, g^[j] (8 * 134 + 7) ≤ 134 :=
  absurd hp1 (by norm_num)
private theorem exists_135 (hp1 : Nat.Prime 135) (hp2 : Nat.Prime (2 * 135 + 1)) (hp3 : Nat.Prime (4 * 135 + 3)) (hp4 : Nat.Prime (8 * 135 + 7)) : ∃ j : ℕ, g^[j] (8 * 135 + 7) ≤ 135 :=
  absurd hp1 (by norm_num)
private theorem exists_136 (hp1 : Nat.Prime 136) (hp2 : Nat.Prime (2 * 136 + 1)) (hp3 : Nat.Prime (4 * 136 + 3)) (hp4 : Nat.Prime (8 * 136 + 7)) : ∃ j : ℕ, g^[j] (8 * 136 + 7) ≤ 136 :=
  absurd hp1 (by norm_num)
private theorem exists_137 (hp1 : Nat.Prime 137) (hp2 : Nat.Prime (2 * 137 + 1)) (hp3 : Nat.Prime (4 * 137 + 3)) (hp4 : Nat.Prime (8 * 137 + 7)) : ∃ j : ℕ, g^[j] (8 * 137 + 7) ≤ 137 :=
  absurd hp2 (by norm_num)
private theorem exists_138 (hp1 : Nat.Prime 138) (hp2 : Nat.Prime (2 * 138 + 1)) (hp3 : Nat.Prime (4 * 138 + 3)) (hp4 : Nat.Prime (8 * 138 + 7)) : ∃ j : ℕ, g^[j] (8 * 138 + 7) ≤ 138 :=
  absurd hp1 (by norm_num)
private theorem exists_139 (hp1 : Nat.Prime 139) (hp2 : Nat.Prime (2 * 139 + 1)) (hp3 : Nat.Prime (4 * 139 + 3)) (hp4 : Nat.Prime (8 * 139 + 7)) : ∃ j : ℕ, g^[j] (8 * 139 + 7) ≤ 139 :=
  absurd hp2 (by norm_num)
private theorem exists_140 (hp1 : Nat.Prime 140) (hp2 : Nat.Prime (2 * 140 + 1)) (hp3 : Nat.Prime (4 * 140 + 3)) (hp4 : Nat.Prime (8 * 140 + 7)) : ∃ j : ℕ, g^[j] (8 * 140 + 7) ≤ 140 :=
  absurd hp1 (by norm_num)
private theorem exists_141 (hp1 : Nat.Prime 141) (hp2 : Nat.Prime (2 * 141 + 1)) (hp3 : Nat.Prime (4 * 141 + 3)) (hp4 : Nat.Prime (8 * 141 + 7)) : ∃ j : ℕ, g^[j] (8 * 141 + 7) ≤ 141 :=
  absurd hp1 (by norm_num)
private theorem exists_142 (hp1 : Nat.Prime 142) (hp2 : Nat.Prime (2 * 142 + 1)) (hp3 : Nat.Prime (4 * 142 + 3)) (hp4 : Nat.Prime (8 * 142 + 7)) : ∃ j : ℕ, g^[j] (8 * 142 + 7) ≤ 142 :=
  absurd hp1 (by norm_num)
private theorem exists_143 (hp1 : Nat.Prime 143) (hp2 : Nat.Prime (2 * 143 + 1)) (hp3 : Nat.Prime (4 * 143 + 3)) (hp4 : Nat.Prime (8 * 143 + 7)) : ∃ j : ℕ, g^[j] (8 * 143 + 7) ≤ 143 :=
  absurd hp1 (by norm_num)
private theorem exists_144 (hp1 : Nat.Prime 144) (hp2 : Nat.Prime (2 * 144 + 1)) (hp3 : Nat.Prime (4 * 144 + 3)) (hp4 : Nat.Prime (8 * 144 + 7)) : ∃ j : ℕ, g^[j] (8 * 144 + 7) ≤ 144 :=
  absurd hp1 (by norm_num)
private theorem exists_145 (hp1 : Nat.Prime 145) (hp2 : Nat.Prime (2 * 145 + 1)) (hp3 : Nat.Prime (4 * 145 + 3)) (hp4 : Nat.Prime (8 * 145 + 7)) : ∃ j : ℕ, g^[j] (8 * 145 + 7) ≤ 145 :=
  absurd hp1 (by norm_num)
private theorem exists_146 (hp1 : Nat.Prime 146) (hp2 : Nat.Prime (2 * 146 + 1)) (hp3 : Nat.Prime (4 * 146 + 3)) (hp4 : Nat.Prime (8 * 146 + 7)) : ∃ j : ℕ, g^[j] (8 * 146 + 7) ≤ 146 :=
  absurd hp1 (by norm_num)
private theorem exists_147 (hp1 : Nat.Prime 147) (hp2 : Nat.Prime (2 * 147 + 1)) (hp3 : Nat.Prime (4 * 147 + 3)) (hp4 : Nat.Prime (8 * 147 + 7)) : ∃ j : ℕ, g^[j] (8 * 147 + 7) ≤ 147 :=
  absurd hp1 (by norm_num)
private theorem exists_148 (hp1 : Nat.Prime 148) (hp2 : Nat.Prime (2 * 148 + 1)) (hp3 : Nat.Prime (4 * 148 + 3)) (hp4 : Nat.Prime (8 * 148 + 7)) : ∃ j : ℕ, g^[j] (8 * 148 + 7) ≤ 148 :=
  absurd hp1 (by norm_num)
private theorem exists_149 (hp1 : Nat.Prime 149) (hp2 : Nat.Prime (2 * 149 + 1)) (hp3 : Nat.Prime (4 * 149 + 3)) (hp4 : Nat.Prime (8 * 149 + 7)) : ∃ j : ℕ, g^[j] (8 * 149 + 7) ≤ 149 :=
  absurd hp2 (by norm_num)
private theorem exists_150 (hp1 : Nat.Prime 150) (hp2 : Nat.Prime (2 * 150 + 1)) (hp3 : Nat.Prime (4 * 150 + 3)) (hp4 : Nat.Prime (8 * 150 + 7)) : ∃ j : ℕ, g^[j] (8 * 150 + 7) ≤ 150 :=
  absurd hp1 (by norm_num)
private theorem exists_151 (hp1 : Nat.Prime 151) (hp2 : Nat.Prime (2 * 151 + 1)) (hp3 : Nat.Prime (4 * 151 + 3)) (hp4 : Nat.Prime (8 * 151 + 7)) : ∃ j : ℕ, g^[j] (8 * 151 + 7) ≤ 151 :=
  absurd hp2 (by norm_num)
private theorem exists_152 (hp1 : Nat.Prime 152) (hp2 : Nat.Prime (2 * 152 + 1)) (hp3 : Nat.Prime (4 * 152 + 3)) (hp4 : Nat.Prime (8 * 152 + 7)) : ∃ j : ℕ, g^[j] (8 * 152 + 7) ≤ 152 :=
  absurd hp1 (by norm_num)
private theorem exists_153 (hp1 : Nat.Prime 153) (hp2 : Nat.Prime (2 * 153 + 1)) (hp3 : Nat.Prime (4 * 153 + 3)) (hp4 : Nat.Prime (8 * 153 + 7)) : ∃ j : ℕ, g^[j] (8 * 153 + 7) ≤ 153 :=
  absurd hp1 (by norm_num)
private theorem exists_154 (hp1 : Nat.Prime 154) (hp2 : Nat.Prime (2 * 154 + 1)) (hp3 : Nat.Prime (4 * 154 + 3)) (hp4 : Nat.Prime (8 * 154 + 7)) : ∃ j : ℕ, g^[j] (8 * 154 + 7) ≤ 154 :=
  absurd hp1 (by norm_num)
private theorem exists_155 (hp1 : Nat.Prime 155) (hp2 : Nat.Prime (2 * 155 + 1)) (hp3 : Nat.Prime (4 * 155 + 3)) (hp4 : Nat.Prime (8 * 155 + 7)) : ∃ j : ℕ, g^[j] (8 * 155 + 7) ≤ 155 :=
  absurd hp1 (by norm_num)
private theorem exists_156 (hp1 : Nat.Prime 156) (hp2 : Nat.Prime (2 * 156 + 1)) (hp3 : Nat.Prime (4 * 156 + 3)) (hp4 : Nat.Prime (8 * 156 + 7)) : ∃ j : ℕ, g^[j] (8 * 156 + 7) ≤ 156 :=
  absurd hp1 (by norm_num)
private theorem exists_157 (hp1 : Nat.Prime 157) (hp2 : Nat.Prime (2 * 157 + 1)) (hp3 : Nat.Prime (4 * 157 + 3)) (hp4 : Nat.Prime (8 * 157 + 7)) : ∃ j : ℕ, g^[j] (8 * 157 + 7) ≤ 157 :=
  absurd hp2 (by norm_num)
private theorem exists_158 (hp1 : Nat.Prime 158) (hp2 : Nat.Prime (2 * 158 + 1)) (hp3 : Nat.Prime (4 * 158 + 3)) (hp4 : Nat.Prime (8 * 158 + 7)) : ∃ j : ℕ, g^[j] (8 * 158 + 7) ≤ 158 :=
  absurd hp1 (by norm_num)
private theorem exists_159 (hp1 : Nat.Prime 159) (hp2 : Nat.Prime (2 * 159 + 1)) (hp3 : Nat.Prime (4 * 159 + 3)) (hp4 : Nat.Prime (8 * 159 + 7)) : ∃ j : ℕ, g^[j] (8 * 159 + 7) ≤ 159 :=
  absurd hp1 (by norm_num)
private theorem exists_160 (hp1 : Nat.Prime 160) (hp2 : Nat.Prime (2 * 160 + 1)) (hp3 : Nat.Prime (4 * 160 + 3)) (hp4 : Nat.Prime (8 * 160 + 7)) : ∃ j : ℕ, g^[j] (8 * 160 + 7) ≤ 160 :=
  absurd hp1 (by norm_num)
private theorem exists_161 (hp1 : Nat.Prime 161) (hp2 : Nat.Prime (2 * 161 + 1)) (hp3 : Nat.Prime (4 * 161 + 3)) (hp4 : Nat.Prime (8 * 161 + 7)) : ∃ j : ℕ, g^[j] (8 * 161 + 7) ≤ 161 :=
  absurd hp1 (by norm_num)
private theorem exists_162 (hp1 : Nat.Prime 162) (hp2 : Nat.Prime (2 * 162 + 1)) (hp3 : Nat.Prime (4 * 162 + 3)) (hp4 : Nat.Prime (8 * 162 + 7)) : ∃ j : ℕ, g^[j] (8 * 162 + 7) ≤ 162 :=
  absurd hp1 (by norm_num)
private theorem exists_163 (hp1 : Nat.Prime 163) (hp2 : Nat.Prime (2 * 163 + 1)) (hp3 : Nat.Prime (4 * 163 + 3)) (hp4 : Nat.Prime (8 * 163 + 7)) : ∃ j : ℕ, g^[j] (8 * 163 + 7) ≤ 163 :=
  absurd hp2 (by norm_num)
private theorem exists_164 (hp1 : Nat.Prime 164) (hp2 : Nat.Prime (2 * 164 + 1)) (hp3 : Nat.Prime (4 * 164 + 3)) (hp4 : Nat.Prime (8 * 164 + 7)) : ∃ j : ℕ, g^[j] (8 * 164 + 7) ≤ 164 :=
  absurd hp1 (by norm_num)
private theorem exists_165 (hp1 : Nat.Prime 165) (hp2 : Nat.Prime (2 * 165 + 1)) (hp3 : Nat.Prime (4 * 165 + 3)) (hp4 : Nat.Prime (8 * 165 + 7)) : ∃ j : ℕ, g^[j] (8 * 165 + 7) ≤ 165 :=
  absurd hp1 (by norm_num)
private theorem exists_166 (hp1 : Nat.Prime 166) (hp2 : Nat.Prime (2 * 166 + 1)) (hp3 : Nat.Prime (4 * 166 + 3)) (hp4 : Nat.Prime (8 * 166 + 7)) : ∃ j : ℕ, g^[j] (8 * 166 + 7) ≤ 166 :=
  absurd hp1 (by norm_num)
private theorem exists_167 (hp1 : Nat.Prime 167) (hp2 : Nat.Prime (2 * 167 + 1)) (hp3 : Nat.Prime (4 * 167 + 3)) (hp4 : Nat.Prime (8 * 167 + 7)) : ∃ j : ℕ, g^[j] (8 * 167 + 7) ≤ 167 :=
  absurd hp2 (by norm_num)
private theorem exists_168 (hp1 : Nat.Prime 168) (hp2 : Nat.Prime (2 * 168 + 1)) (hp3 : Nat.Prime (4 * 168 + 3)) (hp4 : Nat.Prime (8 * 168 + 7)) : ∃ j : ℕ, g^[j] (8 * 168 + 7) ≤ 168 :=
  absurd hp1 (by norm_num)
private theorem exists_169 (hp1 : Nat.Prime 169) (hp2 : Nat.Prime (2 * 169 + 1)) (hp3 : Nat.Prime (4 * 169 + 3)) (hp4 : Nat.Prime (8 * 169 + 7)) : ∃ j : ℕ, g^[j] (8 * 169 + 7) ≤ 169 :=
  absurd hp1 (by norm_num)
private theorem exists_170 (hp1 : Nat.Prime 170) (hp2 : Nat.Prime (2 * 170 + 1)) (hp3 : Nat.Prime (4 * 170 + 3)) (hp4 : Nat.Prime (8 * 170 + 7)) : ∃ j : ℕ, g^[j] (8 * 170 + 7) ≤ 170 :=
  absurd hp1 (by norm_num)
private theorem exists_171 (hp1 : Nat.Prime 171) (hp2 : Nat.Prime (2 * 171 + 1)) (hp3 : Nat.Prime (4 * 171 + 3)) (hp4 : Nat.Prime (8 * 171 + 7)) : ∃ j : ℕ, g^[j] (8 * 171 + 7) ≤ 171 :=
  absurd hp1 (by norm_num)
private theorem exists_172 (hp1 : Nat.Prime 172) (hp2 : Nat.Prime (2 * 172 + 1)) (hp3 : Nat.Prime (4 * 172 + 3)) (hp4 : Nat.Prime (8 * 172 + 7)) : ∃ j : ℕ, g^[j] (8 * 172 + 7) ≤ 172 :=
  absurd hp1 (by norm_num)
private theorem exists_173 (hp1 : Nat.Prime 173) (hp2 : Nat.Prime (2 * 173 + 1)) (hp3 : Nat.Prime (4 * 173 + 3)) (hp4 : Nat.Prime (8 * 173 + 7)) : ∃ j : ℕ, g^[j] (8 * 173 + 7) ≤ 173 :=
  absurd hp3 (by norm_num)
private theorem exists_174 (hp1 : Nat.Prime 174) (hp2 : Nat.Prime (2 * 174 + 1)) (hp3 : Nat.Prime (4 * 174 + 3)) (hp4 : Nat.Prime (8 * 174 + 7)) : ∃ j : ℕ, g^[j] (8 * 174 + 7) ≤ 174 :=
  absurd hp1 (by norm_num)
private theorem exists_175 (hp1 : Nat.Prime 175) (hp2 : Nat.Prime (2 * 175 + 1)) (hp3 : Nat.Prime (4 * 175 + 3)) (hp4 : Nat.Prime (8 * 175 + 7)) : ∃ j : ℕ, g^[j] (8 * 175 + 7) ≤ 175 :=
  absurd hp1 (by norm_num)
private theorem exists_176 (hp1 : Nat.Prime 176) (hp2 : Nat.Prime (2 * 176 + 1)) (hp3 : Nat.Prime (4 * 176 + 3)) (hp4 : Nat.Prime (8 * 176 + 7)) : ∃ j : ℕ, g^[j] (8 * 176 + 7) ≤ 176 :=
  absurd hp1 (by norm_num)
private theorem exists_177 (hp1 : Nat.Prime 177) (hp2 : Nat.Prime (2 * 177 + 1)) (hp3 : Nat.Prime (4 * 177 + 3)) (hp4 : Nat.Prime (8 * 177 + 7)) : ∃ j : ℕ, g^[j] (8 * 177 + 7) ≤ 177 :=
  absurd hp1 (by norm_num)
private theorem exists_178 (hp1 : Nat.Prime 178) (hp2 : Nat.Prime (2 * 178 + 1)) (hp3 : Nat.Prime (4 * 178 + 3)) (hp4 : Nat.Prime (8 * 178 + 7)) : ∃ j : ℕ, g^[j] (8 * 178 + 7) ≤ 178 :=
  absurd hp1 (by norm_num)
private theorem exists_179 (hp1 : Nat.Prime 179) (hp2 : Nat.Prime (2 * 179 + 1)) (hp3 : Nat.Prime (4 * 179 + 3)) (hp4 : Nat.Prime (8 * 179 + 7)) : ∃ j : ℕ, g^[j] (8 * 179 + 7) ≤ 179 := by
  have h1 : g 1439 = 2879 := gpf_eq 2879 2879 [2879] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h2 : g 2879 = 443 := gpf_eq 5759 443 [13, 443] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 443 = 887 := gpf_eq 887 887 [887] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 887 = 71 := gpf_eq 1775 71 [5, 5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨4, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]
  norm_num
private theorem exists_180 (hp1 : Nat.Prime 180) (hp2 : Nat.Prime (2 * 180 + 1)) (hp3 : Nat.Prime (4 * 180 + 3)) (hp4 : Nat.Prime (8 * 180 + 7)) : ∃ j : ℕ, g^[j] (8 * 180 + 7) ≤ 180 :=
  absurd hp1 (by norm_num)
private theorem exists_181 (hp1 : Nat.Prime 181) (hp2 : Nat.Prime (2 * 181 + 1)) (hp3 : Nat.Prime (4 * 181 + 3)) (hp4 : Nat.Prime (8 * 181 + 7)) : ∃ j : ℕ, g^[j] (8 * 181 + 7) ≤ 181 :=
  absurd hp2 (by norm_num)
private theorem exists_182 (hp1 : Nat.Prime 182) (hp2 : Nat.Prime (2 * 182 + 1)) (hp3 : Nat.Prime (4 * 182 + 3)) (hp4 : Nat.Prime (8 * 182 + 7)) : ∃ j : ℕ, g^[j] (8 * 182 + 7) ≤ 182 :=
  absurd hp1 (by norm_num)
private theorem exists_183 (hp1 : Nat.Prime 183) (hp2 : Nat.Prime (2 * 183 + 1)) (hp3 : Nat.Prime (4 * 183 + 3)) (hp4 : Nat.Prime (8 * 183 + 7)) : ∃ j : ℕ, g^[j] (8 * 183 + 7) ≤ 183 :=
  absurd hp1 (by norm_num)
private theorem exists_184 (hp1 : Nat.Prime 184) (hp2 : Nat.Prime (2 * 184 + 1)) (hp3 : Nat.Prime (4 * 184 + 3)) (hp4 : Nat.Prime (8 * 184 + 7)) : ∃ j : ℕ, g^[j] (8 * 184 + 7) ≤ 184 :=
  absurd hp1 (by norm_num)
private theorem exists_185 (hp1 : Nat.Prime 185) (hp2 : Nat.Prime (2 * 185 + 1)) (hp3 : Nat.Prime (4 * 185 + 3)) (hp4 : Nat.Prime (8 * 185 + 7)) : ∃ j : ℕ, g^[j] (8 * 185 + 7) ≤ 185 :=
  absurd hp1 (by norm_num)
private theorem exists_186 (hp1 : Nat.Prime 186) (hp2 : Nat.Prime (2 * 186 + 1)) (hp3 : Nat.Prime (4 * 186 + 3)) (hp4 : Nat.Prime (8 * 186 + 7)) : ∃ j : ℕ, g^[j] (8 * 186 + 7) ≤ 186 :=
  absurd hp1 (by norm_num)
private theorem exists_187 (hp1 : Nat.Prime 187) (hp2 : Nat.Prime (2 * 187 + 1)) (hp3 : Nat.Prime (4 * 187 + 3)) (hp4 : Nat.Prime (8 * 187 + 7)) : ∃ j : ℕ, g^[j] (8 * 187 + 7) ≤ 187 :=
  absurd hp1 (by norm_num)
private theorem exists_188 (hp1 : Nat.Prime 188) (hp2 : Nat.Prime (2 * 188 + 1)) (hp3 : Nat.Prime (4 * 188 + 3)) (hp4 : Nat.Prime (8 * 188 + 7)) : ∃ j : ℕ, g^[j] (8 * 188 + 7) ≤ 188 :=
  absurd hp1 (by norm_num)
private theorem exists_189 (hp1 : Nat.Prime 189) (hp2 : Nat.Prime (2 * 189 + 1)) (hp3 : Nat.Prime (4 * 189 + 3)) (hp4 : Nat.Prime (8 * 189 + 7)) : ∃ j : ℕ, g^[j] (8 * 189 + 7) ≤ 189 :=
  absurd hp1 (by norm_num)
private theorem exists_190 (hp1 : Nat.Prime 190) (hp2 : Nat.Prime (2 * 190 + 1)) (hp3 : Nat.Prime (4 * 190 + 3)) (hp4 : Nat.Prime (8 * 190 + 7)) : ∃ j : ℕ, g^[j] (8 * 190 + 7) ≤ 190 :=
  absurd hp1 (by norm_num)
private theorem exists_191 (hp1 : Nat.Prime 191) (hp2 : Nat.Prime (2 * 191 + 1)) (hp3 : Nat.Prime (4 * 191 + 3)) (hp4 : Nat.Prime (8 * 191 + 7)) : ∃ j : ℕ, g^[j] (8 * 191 + 7) ≤ 191 :=
  absurd hp3 (by norm_num)
private theorem exists_192 (hp1 : Nat.Prime 192) (hp2 : Nat.Prime (2 * 192 + 1)) (hp3 : Nat.Prime (4 * 192 + 3)) (hp4 : Nat.Prime (8 * 192 + 7)) : ∃ j : ℕ, g^[j] (8 * 192 + 7) ≤ 192 :=
  absurd hp1 (by norm_num)
private theorem exists_193 (hp1 : Nat.Prime 193) (hp2 : Nat.Prime (2 * 193 + 1)) (hp3 : Nat.Prime (4 * 193 + 3)) (hp4 : Nat.Prime (8 * 193 + 7)) : ∃ j : ℕ, g^[j] (8 * 193 + 7) ≤ 193 :=
  absurd hp2 (by norm_num)
private theorem exists_194 (hp1 : Nat.Prime 194) (hp2 : Nat.Prime (2 * 194 + 1)) (hp3 : Nat.Prime (4 * 194 + 3)) (hp4 : Nat.Prime (8 * 194 + 7)) : ∃ j : ℕ, g^[j] (8 * 194 + 7) ≤ 194 :=
  absurd hp1 (by norm_num)
private theorem exists_195 (hp1 : Nat.Prime 195) (hp2 : Nat.Prime (2 * 195 + 1)) (hp3 : Nat.Prime (4 * 195 + 3)) (hp4 : Nat.Prime (8 * 195 + 7)) : ∃ j : ℕ, g^[j] (8 * 195 + 7) ≤ 195 :=
  absurd hp1 (by norm_num)
private theorem exists_196 (hp1 : Nat.Prime 196) (hp2 : Nat.Prime (2 * 196 + 1)) (hp3 : Nat.Prime (4 * 196 + 3)) (hp4 : Nat.Prime (8 * 196 + 7)) : ∃ j : ℕ, g^[j] (8 * 196 + 7) ≤ 196 :=
  absurd hp1 (by norm_num)
private theorem exists_197 (hp1 : Nat.Prime 197) (hp2 : Nat.Prime (2 * 197 + 1)) (hp3 : Nat.Prime (4 * 197 + 3)) (hp4 : Nat.Prime (8 * 197 + 7)) : ∃ j : ℕ, g^[j] (8 * 197 + 7) ≤ 197 :=
  absurd hp2 (by norm_num)
private theorem exists_198 (hp1 : Nat.Prime 198) (hp2 : Nat.Prime (2 * 198 + 1)) (hp3 : Nat.Prime (4 * 198 + 3)) (hp4 : Nat.Prime (8 * 198 + 7)) : ∃ j : ℕ, g^[j] (8 * 198 + 7) ≤ 198 :=
  absurd hp1 (by norm_num)
private theorem exists_199 (hp1 : Nat.Prime 199) (hp2 : Nat.Prime (2 * 199 + 1)) (hp3 : Nat.Prime (4 * 199 + 3)) (hp4 : Nat.Prime (8 * 199 + 7)) : ∃ j : ℕ, g^[j] (8 * 199 + 7) ≤ 199 :=
  absurd hp2 (by norm_num)
private theorem exists_200 (hp1 : Nat.Prime 200) (hp2 : Nat.Prime (2 * 200 + 1)) (hp3 : Nat.Prime (4 * 200 + 3)) (hp4 : Nat.Prime (8 * 200 + 7)) : ∃ j : ℕ, g^[j] (8 * 200 + 7) ≤ 200 :=
  absurd hp1 (by norm_num)
private theorem exists_201 (hp1 : Nat.Prime 201) (hp2 : Nat.Prime (2 * 201 + 1)) (hp3 : Nat.Prime (4 * 201 + 3)) (hp4 : Nat.Prime (8 * 201 + 7)) : ∃ j : ℕ, g^[j] (8 * 201 + 7) ≤ 201 :=
  absurd hp1 (by norm_num)
private theorem exists_202 (hp1 : Nat.Prime 202) (hp2 : Nat.Prime (2 * 202 + 1)) (hp3 : Nat.Prime (4 * 202 + 3)) (hp4 : Nat.Prime (8 * 202 + 7)) : ∃ j : ℕ, g^[j] (8 * 202 + 7) ≤ 202 :=
  absurd hp1 (by norm_num)
private theorem exists_203 (hp1 : Nat.Prime 203) (hp2 : Nat.Prime (2 * 203 + 1)) (hp3 : Nat.Prime (4 * 203 + 3)) (hp4 : Nat.Prime (8 * 203 + 7)) : ∃ j : ℕ, g^[j] (8 * 203 + 7) ≤ 203 :=
  absurd hp1 (by norm_num)
private theorem exists_204 (hp1 : Nat.Prime 204) (hp2 : Nat.Prime (2 * 204 + 1)) (hp3 : Nat.Prime (4 * 204 + 3)) (hp4 : Nat.Prime (8 * 204 + 7)) : ∃ j : ℕ, g^[j] (8 * 204 + 7) ≤ 204 :=
  absurd hp1 (by norm_num)
private theorem exists_205 (hp1 : Nat.Prime 205) (hp2 : Nat.Prime (2 * 205 + 1)) (hp3 : Nat.Prime (4 * 205 + 3)) (hp4 : Nat.Prime (8 * 205 + 7)) : ∃ j : ℕ, g^[j] (8 * 205 + 7) ≤ 205 :=
  absurd hp1 (by norm_num)
private theorem exists_206 (hp1 : Nat.Prime 206) (hp2 : Nat.Prime (2 * 206 + 1)) (hp3 : Nat.Prime (4 * 206 + 3)) (hp4 : Nat.Prime (8 * 206 + 7)) : ∃ j : ℕ, g^[j] (8 * 206 + 7) ≤ 206 :=
  absurd hp1 (by norm_num)
private theorem exists_207 (hp1 : Nat.Prime 207) (hp2 : Nat.Prime (2 * 207 + 1)) (hp3 : Nat.Prime (4 * 207 + 3)) (hp4 : Nat.Prime (8 * 207 + 7)) : ∃ j : ℕ, g^[j] (8 * 207 + 7) ≤ 207 :=
  absurd hp1 (by norm_num)
private theorem exists_208 (hp1 : Nat.Prime 208) (hp2 : Nat.Prime (2 * 208 + 1)) (hp3 : Nat.Prime (4 * 208 + 3)) (hp4 : Nat.Prime (8 * 208 + 7)) : ∃ j : ℕ, g^[j] (8 * 208 + 7) ≤ 208 :=
  absurd hp1 (by norm_num)
private theorem exists_209 (hp1 : Nat.Prime 209) (hp2 : Nat.Prime (2 * 209 + 1)) (hp3 : Nat.Prime (4 * 209 + 3)) (hp4 : Nat.Prime (8 * 209 + 7)) : ∃ j : ℕ, g^[j] (8 * 209 + 7) ≤ 209 :=
  absurd hp1 (by norm_num)
private theorem exists_210 (hp1 : Nat.Prime 210) (hp2 : Nat.Prime (2 * 210 + 1)) (hp3 : Nat.Prime (4 * 210 + 3)) (hp4 : Nat.Prime (8 * 210 + 7)) : ∃ j : ℕ, g^[j] (8 * 210 + 7) ≤ 210 :=
  absurd hp1 (by norm_num)
private theorem exists_211 (hp1 : Nat.Prime 211) (hp2 : Nat.Prime (2 * 211 + 1)) (hp3 : Nat.Prime (4 * 211 + 3)) (hp4 : Nat.Prime (8 * 211 + 7)) : ∃ j : ℕ, g^[j] (8 * 211 + 7) ≤ 211 :=
  absurd hp2 (by norm_num)
private theorem exists_212 (hp1 : Nat.Prime 212) (hp2 : Nat.Prime (2 * 212 + 1)) (hp3 : Nat.Prime (4 * 212 + 3)) (hp4 : Nat.Prime (8 * 212 + 7)) : ∃ j : ℕ, g^[j] (8 * 212 + 7) ≤ 212 :=
  absurd hp1 (by norm_num)
private theorem exists_213 (hp1 : Nat.Prime 213) (hp2 : Nat.Prime (2 * 213 + 1)) (hp3 : Nat.Prime (4 * 213 + 3)) (hp4 : Nat.Prime (8 * 213 + 7)) : ∃ j : ℕ, g^[j] (8 * 213 + 7) ≤ 213 :=
  absurd hp1 (by norm_num)
private theorem exists_214 (hp1 : Nat.Prime 214) (hp2 : Nat.Prime (2 * 214 + 1)) (hp3 : Nat.Prime (4 * 214 + 3)) (hp4 : Nat.Prime (8 * 214 + 7)) : ∃ j : ℕ, g^[j] (8 * 214 + 7) ≤ 214 :=
  absurd hp1 (by norm_num)
private theorem exists_215 (hp1 : Nat.Prime 215) (hp2 : Nat.Prime (2 * 215 + 1)) (hp3 : Nat.Prime (4 * 215 + 3)) (hp4 : Nat.Prime (8 * 215 + 7)) : ∃ j : ℕ, g^[j] (8 * 215 + 7) ≤ 215 :=
  absurd hp1 (by norm_num)
private theorem exists_216 (hp1 : Nat.Prime 216) (hp2 : Nat.Prime (2 * 216 + 1)) (hp3 : Nat.Prime (4 * 216 + 3)) (hp4 : Nat.Prime (8 * 216 + 7)) : ∃ j : ℕ, g^[j] (8 * 216 + 7) ≤ 216 :=
  absurd hp1 (by norm_num)
private theorem exists_217 (hp1 : Nat.Prime 217) (hp2 : Nat.Prime (2 * 217 + 1)) (hp3 : Nat.Prime (4 * 217 + 3)) (hp4 : Nat.Prime (8 * 217 + 7)) : ∃ j : ℕ, g^[j] (8 * 217 + 7) ≤ 217 :=
  absurd hp1 (by norm_num)
private theorem exists_218 (hp1 : Nat.Prime 218) (hp2 : Nat.Prime (2 * 218 + 1)) (hp3 : Nat.Prime (4 * 218 + 3)) (hp4 : Nat.Prime (8 * 218 + 7)) : ∃ j : ℕ, g^[j] (8 * 218 + 7) ≤ 218 :=
  absurd hp1 (by norm_num)
private theorem exists_219 (hp1 : Nat.Prime 219) (hp2 : Nat.Prime (2 * 219 + 1)) (hp3 : Nat.Prime (4 * 219 + 3)) (hp4 : Nat.Prime (8 * 219 + 7)) : ∃ j : ℕ, g^[j] (8 * 219 + 7) ≤ 219 :=
  absurd hp1 (by norm_num)
private theorem exists_220 (hp1 : Nat.Prime 220) (hp2 : Nat.Prime (2 * 220 + 1)) (hp3 : Nat.Prime (4 * 220 + 3)) (hp4 : Nat.Prime (8 * 220 + 7)) : ∃ j : ℕ, g^[j] (8 * 220 + 7) ≤ 220 :=
  absurd hp1 (by norm_num)
private theorem exists_221 (hp1 : Nat.Prime 221) (hp2 : Nat.Prime (2 * 221 + 1)) (hp3 : Nat.Prime (4 * 221 + 3)) (hp4 : Nat.Prime (8 * 221 + 7)) : ∃ j : ℕ, g^[j] (8 * 221 + 7) ≤ 221 :=
  absurd hp1 (by norm_num)
private theorem exists_222 (hp1 : Nat.Prime 222) (hp2 : Nat.Prime (2 * 222 + 1)) (hp3 : Nat.Prime (4 * 222 + 3)) (hp4 : Nat.Prime (8 * 222 + 7)) : ∃ j : ℕ, g^[j] (8 * 222 + 7) ≤ 222 :=
  absurd hp1 (by norm_num)
private theorem exists_223 (hp1 : Nat.Prime 223) (hp2 : Nat.Prime (2 * 223 + 1)) (hp3 : Nat.Prime (4 * 223 + 3)) (hp4 : Nat.Prime (8 * 223 + 7)) : ∃ j : ℕ, g^[j] (8 * 223 + 7) ≤ 223 :=
  absurd hp2 (by norm_num)
private theorem exists_224 (hp1 : Nat.Prime 224) (hp2 : Nat.Prime (2 * 224 + 1)) (hp3 : Nat.Prime (4 * 224 + 3)) (hp4 : Nat.Prime (8 * 224 + 7)) : ∃ j : ℕ, g^[j] (8 * 224 + 7) ≤ 224 :=
  absurd hp1 (by norm_num)
private theorem exists_225 (hp1 : Nat.Prime 225) (hp2 : Nat.Prime (2 * 225 + 1)) (hp3 : Nat.Prime (4 * 225 + 3)) (hp4 : Nat.Prime (8 * 225 + 7)) : ∃ j : ℕ, g^[j] (8 * 225 + 7) ≤ 225 :=
  absurd hp1 (by norm_num)
private theorem exists_226 (hp1 : Nat.Prime 226) (hp2 : Nat.Prime (2 * 226 + 1)) (hp3 : Nat.Prime (4 * 226 + 3)) (hp4 : Nat.Prime (8 * 226 + 7)) : ∃ j : ℕ, g^[j] (8 * 226 + 7) ≤ 226 :=
  absurd hp1 (by norm_num)
private theorem exists_227 (hp1 : Nat.Prime 227) (hp2 : Nat.Prime (2 * 227 + 1)) (hp3 : Nat.Prime (4 * 227 + 3)) (hp4 : Nat.Prime (8 * 227 + 7)) : ∃ j : ℕ, g^[j] (8 * 227 + 7) ≤ 227 :=
  absurd hp2 (by norm_num)
private theorem exists_228 (hp1 : Nat.Prime 228) (hp2 : Nat.Prime (2 * 228 + 1)) (hp3 : Nat.Prime (4 * 228 + 3)) (hp4 : Nat.Prime (8 * 228 + 7)) : ∃ j : ℕ, g^[j] (8 * 228 + 7) ≤ 228 :=
  absurd hp1 (by norm_num)
private theorem exists_229 (hp1 : Nat.Prime 229) (hp2 : Nat.Prime (2 * 229 + 1)) (hp3 : Nat.Prime (4 * 229 + 3)) (hp4 : Nat.Prime (8 * 229 + 7)) : ∃ j : ℕ, g^[j] (8 * 229 + 7) ≤ 229 :=
  absurd hp2 (by norm_num)
private theorem exists_230 (hp1 : Nat.Prime 230) (hp2 : Nat.Prime (2 * 230 + 1)) (hp3 : Nat.Prime (4 * 230 + 3)) (hp4 : Nat.Prime (8 * 230 + 7)) : ∃ j : ℕ, g^[j] (8 * 230 + 7) ≤ 230 :=
  absurd hp1 (by norm_num)
private theorem exists_231 (hp1 : Nat.Prime 231) (hp2 : Nat.Prime (2 * 231 + 1)) (hp3 : Nat.Prime (4 * 231 + 3)) (hp4 : Nat.Prime (8 * 231 + 7)) : ∃ j : ℕ, g^[j] (8 * 231 + 7) ≤ 231 :=
  absurd hp1 (by norm_num)
private theorem exists_232 (hp1 : Nat.Prime 232) (hp2 : Nat.Prime (2 * 232 + 1)) (hp3 : Nat.Prime (4 * 232 + 3)) (hp4 : Nat.Prime (8 * 232 + 7)) : ∃ j : ℕ, g^[j] (8 * 232 + 7) ≤ 232 :=
  absurd hp1 (by norm_num)
private theorem exists_233 (hp1 : Nat.Prime 233) (hp2 : Nat.Prime (2 * 233 + 1)) (hp3 : Nat.Prime (4 * 233 + 3)) (hp4 : Nat.Prime (8 * 233 + 7)) : ∃ j : ℕ, g^[j] (8 * 233 + 7) ≤ 233 :=
  absurd hp3 (by norm_num)
private theorem exists_234 (hp1 : Nat.Prime 234) (hp2 : Nat.Prime (2 * 234 + 1)) (hp3 : Nat.Prime (4 * 234 + 3)) (hp4 : Nat.Prime (8 * 234 + 7)) : ∃ j : ℕ, g^[j] (8 * 234 + 7) ≤ 234 :=
  absurd hp1 (by norm_num)
private theorem exists_235 (hp1 : Nat.Prime 235) (hp2 : Nat.Prime (2 * 235 + 1)) (hp3 : Nat.Prime (4 * 235 + 3)) (hp4 : Nat.Prime (8 * 235 + 7)) : ∃ j : ℕ, g^[j] (8 * 235 + 7) ≤ 235 :=
  absurd hp1 (by norm_num)
private theorem exists_236 (hp1 : Nat.Prime 236) (hp2 : Nat.Prime (2 * 236 + 1)) (hp3 : Nat.Prime (4 * 236 + 3)) (hp4 : Nat.Prime (8 * 236 + 7)) : ∃ j : ℕ, g^[j] (8 * 236 + 7) ≤ 236 :=
  absurd hp1 (by norm_num)
private theorem exists_237 (hp1 : Nat.Prime 237) (hp2 : Nat.Prime (2 * 237 + 1)) (hp3 : Nat.Prime (4 * 237 + 3)) (hp4 : Nat.Prime (8 * 237 + 7)) : ∃ j : ℕ, g^[j] (8 * 237 + 7) ≤ 237 :=
  absurd hp1 (by norm_num)
private theorem exists_238 (hp1 : Nat.Prime 238) (hp2 : Nat.Prime (2 * 238 + 1)) (hp3 : Nat.Prime (4 * 238 + 3)) (hp4 : Nat.Prime (8 * 238 + 7)) : ∃ j : ℕ, g^[j] (8 * 238 + 7) ≤ 238 :=
  absurd hp1 (by norm_num)
private theorem exists_239 (hp1 : Nat.Prime 239) (hp2 : Nat.Prime (2 * 239 + 1)) (hp3 : Nat.Prime (4 * 239 + 3)) (hp4 : Nat.Prime (8 * 239 + 7)) : ∃ j : ℕ, g^[j] (8 * 239 + 7) ≤ 239 :=
  absurd hp3 (by norm_num)
private theorem exists_240 (hp1 : Nat.Prime 240) (hp2 : Nat.Prime (2 * 240 + 1)) (hp3 : Nat.Prime (4 * 240 + 3)) (hp4 : Nat.Prime (8 * 240 + 7)) : ∃ j : ℕ, g^[j] (8 * 240 + 7) ≤ 240 :=
  absurd hp1 (by norm_num)
private theorem exists_241 (hp1 : Nat.Prime 241) (hp2 : Nat.Prime (2 * 241 + 1)) (hp3 : Nat.Prime (4 * 241 + 3)) (hp4 : Nat.Prime (8 * 241 + 7)) : ∃ j : ℕ, g^[j] (8 * 241 + 7) ≤ 241 :=
  absurd hp2 (by norm_num)
private theorem exists_242 (hp1 : Nat.Prime 242) (hp2 : Nat.Prime (2 * 242 + 1)) (hp3 : Nat.Prime (4 * 242 + 3)) (hp4 : Nat.Prime (8 * 242 + 7)) : ∃ j : ℕ, g^[j] (8 * 242 + 7) ≤ 242 :=
  absurd hp1 (by norm_num)
private theorem exists_243 (hp1 : Nat.Prime 243) (hp2 : Nat.Prime (2 * 243 + 1)) (hp3 : Nat.Prime (4 * 243 + 3)) (hp4 : Nat.Prime (8 * 243 + 7)) : ∃ j : ℕ, g^[j] (8 * 243 + 7) ≤ 243 :=
  absurd hp1 (by norm_num)
private theorem exists_244 (hp1 : Nat.Prime 244) (hp2 : Nat.Prime (2 * 244 + 1)) (hp3 : Nat.Prime (4 * 244 + 3)) (hp4 : Nat.Prime (8 * 244 + 7)) : ∃ j : ℕ, g^[j] (8 * 244 + 7) ≤ 244 :=
  absurd hp1 (by norm_num)
private theorem exists_245 (hp1 : Nat.Prime 245) (hp2 : Nat.Prime (2 * 245 + 1)) (hp3 : Nat.Prime (4 * 245 + 3)) (hp4 : Nat.Prime (8 * 245 + 7)) : ∃ j : ℕ, g^[j] (8 * 245 + 7) ≤ 245 :=
  absurd hp1 (by norm_num)
private theorem exists_246 (hp1 : Nat.Prime 246) (hp2 : Nat.Prime (2 * 246 + 1)) (hp3 : Nat.Prime (4 * 246 + 3)) (hp4 : Nat.Prime (8 * 246 + 7)) : ∃ j : ℕ, g^[j] (8 * 246 + 7) ≤ 246 :=
  absurd hp1 (by norm_num)
private theorem exists_247 (hp1 : Nat.Prime 247) (hp2 : Nat.Prime (2 * 247 + 1)) (hp3 : Nat.Prime (4 * 247 + 3)) (hp4 : Nat.Prime (8 * 247 + 7)) : ∃ j : ℕ, g^[j] (8 * 247 + 7) ≤ 247 :=
  absurd hp1 (by norm_num)
private theorem exists_248 (hp1 : Nat.Prime 248) (hp2 : Nat.Prime (2 * 248 + 1)) (hp3 : Nat.Prime (4 * 248 + 3)) (hp4 : Nat.Prime (8 * 248 + 7)) : ∃ j : ℕ, g^[j] (8 * 248 + 7) ≤ 248 :=
  absurd hp1 (by norm_num)
private theorem exists_249 (hp1 : Nat.Prime 249) (hp2 : Nat.Prime (2 * 249 + 1)) (hp3 : Nat.Prime (4 * 249 + 3)) (hp4 : Nat.Prime (8 * 249 + 7)) : ∃ j : ℕ, g^[j] (8 * 249 + 7) ≤ 249 :=
  absurd hp1 (by norm_num)
private theorem exists_250 (hp1 : Nat.Prime 250) (hp2 : Nat.Prime (2 * 250 + 1)) (hp3 : Nat.Prime (4 * 250 + 3)) (hp4 : Nat.Prime (8 * 250 + 7)) : ∃ j : ℕ, g^[j] (8 * 250 + 7) ≤ 250 :=
  absurd hp1 (by norm_num)
private theorem exists_251 (hp1 : Nat.Prime 251) (hp2 : Nat.Prime (2 * 251 + 1)) (hp3 : Nat.Prime (4 * 251 + 3)) (hp4 : Nat.Prime (8 * 251 + 7)) : ∃ j : ℕ, g^[j] (8 * 251 + 7) ≤ 251 :=
  absurd hp3 (by norm_num)
private theorem exists_252 (hp1 : Nat.Prime 252) (hp2 : Nat.Prime (2 * 252 + 1)) (hp3 : Nat.Prime (4 * 252 + 3)) (hp4 : Nat.Prime (8 * 252 + 7)) : ∃ j : ℕ, g^[j] (8 * 252 + 7) ≤ 252 :=
  absurd hp1 (by norm_num)
private theorem exists_253 (hp1 : Nat.Prime 253) (hp2 : Nat.Prime (2 * 253 + 1)) (hp3 : Nat.Prime (4 * 253 + 3)) (hp4 : Nat.Prime (8 * 253 + 7)) : ∃ j : ℕ, g^[j] (8 * 253 + 7) ≤ 253 :=
  absurd hp1 (by norm_num)
private theorem exists_254 (hp1 : Nat.Prime 254) (hp2 : Nat.Prime (2 * 254 + 1)) (hp3 : Nat.Prime (4 * 254 + 3)) (hp4 : Nat.Prime (8 * 254 + 7)) : ∃ j : ℕ, g^[j] (8 * 254 + 7) ≤ 254 :=
  absurd hp1 (by norm_num)
private theorem exists_255 (hp1 : Nat.Prime 255) (hp2 : Nat.Prime (2 * 255 + 1)) (hp3 : Nat.Prime (4 * 255 + 3)) (hp4 : Nat.Prime (8 * 255 + 7)) : ∃ j : ℕ, g^[j] (8 * 255 + 7) ≤ 255 :=
  absurd hp1 (by norm_num)
private theorem exists_256 (hp1 : Nat.Prime 256) (hp2 : Nat.Prime (2 * 256 + 1)) (hp3 : Nat.Prime (4 * 256 + 3)) (hp4 : Nat.Prime (8 * 256 + 7)) : ∃ j : ℕ, g^[j] (8 * 256 + 7) ≤ 256 :=
  absurd hp1 (by norm_num)
private theorem exists_257 (hp1 : Nat.Prime 257) (hp2 : Nat.Prime (2 * 257 + 1)) (hp3 : Nat.Prime (4 * 257 + 3)) (hp4 : Nat.Prime (8 * 257 + 7)) : ∃ j : ℕ, g^[j] (8 * 257 + 7) ≤ 257 :=
  absurd hp2 (by norm_num)
private theorem exists_258 (hp1 : Nat.Prime 258) (hp2 : Nat.Prime (2 * 258 + 1)) (hp3 : Nat.Prime (4 * 258 + 3)) (hp4 : Nat.Prime (8 * 258 + 7)) : ∃ j : ℕ, g^[j] (8 * 258 + 7) ≤ 258 :=
  absurd hp1 (by norm_num)
private theorem exists_259 (hp1 : Nat.Prime 259) (hp2 : Nat.Prime (2 * 259 + 1)) (hp3 : Nat.Prime (4 * 259 + 3)) (hp4 : Nat.Prime (8 * 259 + 7)) : ∃ j : ℕ, g^[j] (8 * 259 + 7) ≤ 259 :=
  absurd hp1 (by norm_num)
private theorem exists_260 (hp1 : Nat.Prime 260) (hp2 : Nat.Prime (2 * 260 + 1)) (hp3 : Nat.Prime (4 * 260 + 3)) (hp4 : Nat.Prime (8 * 260 + 7)) : ∃ j : ℕ, g^[j] (8 * 260 + 7) ≤ 260 :=
  absurd hp1 (by norm_num)
private theorem exists_261 (hp1 : Nat.Prime 261) (hp2 : Nat.Prime (2 * 261 + 1)) (hp3 : Nat.Prime (4 * 261 + 3)) (hp4 : Nat.Prime (8 * 261 + 7)) : ∃ j : ℕ, g^[j] (8 * 261 + 7) ≤ 261 :=
  absurd hp1 (by norm_num)
private theorem exists_262 (hp1 : Nat.Prime 262) (hp2 : Nat.Prime (2 * 262 + 1)) (hp3 : Nat.Prime (4 * 262 + 3)) (hp4 : Nat.Prime (8 * 262 + 7)) : ∃ j : ℕ, g^[j] (8 * 262 + 7) ≤ 262 :=
  absurd hp1 (by norm_num)
private theorem exists_263 (hp1 : Nat.Prime 263) (hp2 : Nat.Prime (2 * 263 + 1)) (hp3 : Nat.Prime (4 * 263 + 3)) (hp4 : Nat.Prime (8 * 263 + 7)) : ∃ j : ℕ, g^[j] (8 * 263 + 7) ≤ 263 :=
  absurd hp2 (by norm_num)
private theorem exists_264 (hp1 : Nat.Prime 264) (hp2 : Nat.Prime (2 * 264 + 1)) (hp3 : Nat.Prime (4 * 264 + 3)) (hp4 : Nat.Prime (8 * 264 + 7)) : ∃ j : ℕ, g^[j] (8 * 264 + 7) ≤ 264 :=
  absurd hp1 (by norm_num)
private theorem exists_265 (hp1 : Nat.Prime 265) (hp2 : Nat.Prime (2 * 265 + 1)) (hp3 : Nat.Prime (4 * 265 + 3)) (hp4 : Nat.Prime (8 * 265 + 7)) : ∃ j : ℕ, g^[j] (8 * 265 + 7) ≤ 265 :=
  absurd hp1 (by norm_num)
private theorem exists_266 (hp1 : Nat.Prime 266) (hp2 : Nat.Prime (2 * 266 + 1)) (hp3 : Nat.Prime (4 * 266 + 3)) (hp4 : Nat.Prime (8 * 266 + 7)) : ∃ j : ℕ, g^[j] (8 * 266 + 7) ≤ 266 :=
  absurd hp1 (by norm_num)
private theorem exists_267 (hp1 : Nat.Prime 267) (hp2 : Nat.Prime (2 * 267 + 1)) (hp3 : Nat.Prime (4 * 267 + 3)) (hp4 : Nat.Prime (8 * 267 + 7)) : ∃ j : ℕ, g^[j] (8 * 267 + 7) ≤ 267 :=
  absurd hp1 (by norm_num)
private theorem exists_268 (hp1 : Nat.Prime 268) (hp2 : Nat.Prime (2 * 268 + 1)) (hp3 : Nat.Prime (4 * 268 + 3)) (hp4 : Nat.Prime (8 * 268 + 7)) : ∃ j : ℕ, g^[j] (8 * 268 + 7) ≤ 268 :=
  absurd hp1 (by norm_num)
private theorem exists_269 (hp1 : Nat.Prime 269) (hp2 : Nat.Prime (2 * 269 + 1)) (hp3 : Nat.Prime (4 * 269 + 3)) (hp4 : Nat.Prime (8 * 269 + 7)) : ∃ j : ℕ, g^[j] (8 * 269 + 7) ≤ 269 :=
  absurd hp2 (by norm_num)
private theorem exists_270 (hp1 : Nat.Prime 270) (hp2 : Nat.Prime (2 * 270 + 1)) (hp3 : Nat.Prime (4 * 270 + 3)) (hp4 : Nat.Prime (8 * 270 + 7)) : ∃ j : ℕ, g^[j] (8 * 270 + 7) ≤ 270 :=
  absurd hp1 (by norm_num)
private theorem exists_271 (hp1 : Nat.Prime 271) (hp2 : Nat.Prime (2 * 271 + 1)) (hp3 : Nat.Prime (4 * 271 + 3)) (hp4 : Nat.Prime (8 * 271 + 7)) : ∃ j : ℕ, g^[j] (8 * 271 + 7) ≤ 271 :=
  absurd hp2 (by norm_num)
private theorem exists_272 (hp1 : Nat.Prime 272) (hp2 : Nat.Prime (2 * 272 + 1)) (hp3 : Nat.Prime (4 * 272 + 3)) (hp4 : Nat.Prime (8 * 272 + 7)) : ∃ j : ℕ, g^[j] (8 * 272 + 7) ≤ 272 :=
  absurd hp1 (by norm_num)
private theorem exists_273 (hp1 : Nat.Prime 273) (hp2 : Nat.Prime (2 * 273 + 1)) (hp3 : Nat.Prime (4 * 273 + 3)) (hp4 : Nat.Prime (8 * 273 + 7)) : ∃ j : ℕ, g^[j] (8 * 273 + 7) ≤ 273 :=
  absurd hp1 (by norm_num)
private theorem exists_274 (hp1 : Nat.Prime 274) (hp2 : Nat.Prime (2 * 274 + 1)) (hp3 : Nat.Prime (4 * 274 + 3)) (hp4 : Nat.Prime (8 * 274 + 7)) : ∃ j : ℕ, g^[j] (8 * 274 + 7) ≤ 274 :=
  absurd hp1 (by norm_num)
private theorem exists_275 (hp1 : Nat.Prime 275) (hp2 : Nat.Prime (2 * 275 + 1)) (hp3 : Nat.Prime (4 * 275 + 3)) (hp4 : Nat.Prime (8 * 275 + 7)) : ∃ j : ℕ, g^[j] (8 * 275 + 7) ≤ 275 :=
  absurd hp1 (by norm_num)
private theorem exists_276 (hp1 : Nat.Prime 276) (hp2 : Nat.Prime (2 * 276 + 1)) (hp3 : Nat.Prime (4 * 276 + 3)) (hp4 : Nat.Prime (8 * 276 + 7)) : ∃ j : ℕ, g^[j] (8 * 276 + 7) ≤ 276 :=
  absurd hp1 (by norm_num)
private theorem exists_277 (hp1 : Nat.Prime 277) (hp2 : Nat.Prime (2 * 277 + 1)) (hp3 : Nat.Prime (4 * 277 + 3)) (hp4 : Nat.Prime (8 * 277 + 7)) : ∃ j : ℕ, g^[j] (8 * 277 + 7) ≤ 277 :=
  absurd hp2 (by norm_num)
private theorem exists_278 (hp1 : Nat.Prime 278) (hp2 : Nat.Prime (2 * 278 + 1)) (hp3 : Nat.Prime (4 * 278 + 3)) (hp4 : Nat.Prime (8 * 278 + 7)) : ∃ j : ℕ, g^[j] (8 * 278 + 7) ≤ 278 :=
  absurd hp1 (by norm_num)
private theorem exists_279 (hp1 : Nat.Prime 279) (hp2 : Nat.Prime (2 * 279 + 1)) (hp3 : Nat.Prime (4 * 279 + 3)) (hp4 : Nat.Prime (8 * 279 + 7)) : ∃ j : ℕ, g^[j] (8 * 279 + 7) ≤ 279 :=
  absurd hp1 (by norm_num)
private theorem exists_280 (hp1 : Nat.Prime 280) (hp2 : Nat.Prime (2 * 280 + 1)) (hp3 : Nat.Prime (4 * 280 + 3)) (hp4 : Nat.Prime (8 * 280 + 7)) : ∃ j : ℕ, g^[j] (8 * 280 + 7) ≤ 280 :=
  absurd hp1 (by norm_num)
private theorem exists_281 (hp1 : Nat.Prime 281) (hp2 : Nat.Prime (2 * 281 + 1)) (hp3 : Nat.Prime (4 * 281 + 3)) (hp4 : Nat.Prime (8 * 281 + 7)) : ∃ j : ℕ, g^[j] (8 * 281 + 7) ≤ 281 :=
  absurd hp3 (by norm_num)
private theorem exists_282 (hp1 : Nat.Prime 282) (hp2 : Nat.Prime (2 * 282 + 1)) (hp3 : Nat.Prime (4 * 282 + 3)) (hp4 : Nat.Prime (8 * 282 + 7)) : ∃ j : ℕ, g^[j] (8 * 282 + 7) ≤ 282 :=
  absurd hp1 (by norm_num)
private theorem exists_283 (hp1 : Nat.Prime 283) (hp2 : Nat.Prime (2 * 283 + 1)) (hp3 : Nat.Prime (4 * 283 + 3)) (hp4 : Nat.Prime (8 * 283 + 7)) : ∃ j : ℕ, g^[j] (8 * 283 + 7) ≤ 283 :=
  absurd hp2 (by norm_num)
private theorem exists_284 (hp1 : Nat.Prime 284) (hp2 : Nat.Prime (2 * 284 + 1)) (hp3 : Nat.Prime (4 * 284 + 3)) (hp4 : Nat.Prime (8 * 284 + 7)) : ∃ j : ℕ, g^[j] (8 * 284 + 7) ≤ 284 :=
  absurd hp1 (by norm_num)
private theorem exists_285 (hp1 : Nat.Prime 285) (hp2 : Nat.Prime (2 * 285 + 1)) (hp3 : Nat.Prime (4 * 285 + 3)) (hp4 : Nat.Prime (8 * 285 + 7)) : ∃ j : ℕ, g^[j] (8 * 285 + 7) ≤ 285 :=
  absurd hp1 (by norm_num)
private theorem exists_286 (hp1 : Nat.Prime 286) (hp2 : Nat.Prime (2 * 286 + 1)) (hp3 : Nat.Prime (4 * 286 + 3)) (hp4 : Nat.Prime (8 * 286 + 7)) : ∃ j : ℕ, g^[j] (8 * 286 + 7) ≤ 286 :=
  absurd hp1 (by norm_num)
private theorem exists_287 (hp1 : Nat.Prime 287) (hp2 : Nat.Prime (2 * 287 + 1)) (hp3 : Nat.Prime (4 * 287 + 3)) (hp4 : Nat.Prime (8 * 287 + 7)) : ∃ j : ℕ, g^[j] (8 * 287 + 7) ≤ 287 :=
  absurd hp1 (by norm_num)
private theorem exists_288 (hp1 : Nat.Prime 288) (hp2 : Nat.Prime (2 * 288 + 1)) (hp3 : Nat.Prime (4 * 288 + 3)) (hp4 : Nat.Prime (8 * 288 + 7)) : ∃ j : ℕ, g^[j] (8 * 288 + 7) ≤ 288 :=
  absurd hp1 (by norm_num)
private theorem exists_289 (hp1 : Nat.Prime 289) (hp2 : Nat.Prime (2 * 289 + 1)) (hp3 : Nat.Prime (4 * 289 + 3)) (hp4 : Nat.Prime (8 * 289 + 7)) : ∃ j : ℕ, g^[j] (8 * 289 + 7) ≤ 289 :=
  absurd hp1 (by norm_num)
private theorem exists_290 (hp1 : Nat.Prime 290) (hp2 : Nat.Prime (2 * 290 + 1)) (hp3 : Nat.Prime (4 * 290 + 3)) (hp4 : Nat.Prime (8 * 290 + 7)) : ∃ j : ℕ, g^[j] (8 * 290 + 7) ≤ 290 :=
  absurd hp1 (by norm_num)
private theorem exists_291 (hp1 : Nat.Prime 291) (hp2 : Nat.Prime (2 * 291 + 1)) (hp3 : Nat.Prime (4 * 291 + 3)) (hp4 : Nat.Prime (8 * 291 + 7)) : ∃ j : ℕ, g^[j] (8 * 291 + 7) ≤ 291 :=
  absurd hp1 (by norm_num)
private theorem exists_292 (hp1 : Nat.Prime 292) (hp2 : Nat.Prime (2 * 292 + 1)) (hp3 : Nat.Prime (4 * 292 + 3)) (hp4 : Nat.Prime (8 * 292 + 7)) : ∃ j : ℕ, g^[j] (8 * 292 + 7) ≤ 292 :=
  absurd hp1 (by norm_num)
private theorem exists_293 (hp1 : Nat.Prime 293) (hp2 : Nat.Prime (2 * 293 + 1)) (hp3 : Nat.Prime (4 * 293 + 3)) (hp4 : Nat.Prime (8 * 293 + 7)) : ∃ j : ℕ, g^[j] (8 * 293 + 7) ≤ 293 :=
  absurd hp3 (by norm_num)
private theorem exists_294 (hp1 : Nat.Prime 294) (hp2 : Nat.Prime (2 * 294 + 1)) (hp3 : Nat.Prime (4 * 294 + 3)) (hp4 : Nat.Prime (8 * 294 + 7)) : ∃ j : ℕ, g^[j] (8 * 294 + 7) ≤ 294 :=
  absurd hp1 (by norm_num)
private theorem exists_295 (hp1 : Nat.Prime 295) (hp2 : Nat.Prime (2 * 295 + 1)) (hp3 : Nat.Prime (4 * 295 + 3)) (hp4 : Nat.Prime (8 * 295 + 7)) : ∃ j : ℕ, g^[j] (8 * 295 + 7) ≤ 295 :=
  absurd hp1 (by norm_num)
private theorem exists_296 (hp1 : Nat.Prime 296) (hp2 : Nat.Prime (2 * 296 + 1)) (hp3 : Nat.Prime (4 * 296 + 3)) (hp4 : Nat.Prime (8 * 296 + 7)) : ∃ j : ℕ, g^[j] (8 * 296 + 7) ≤ 296 :=
  absurd hp1 (by norm_num)
private theorem exists_297 (hp1 : Nat.Prime 297) (hp2 : Nat.Prime (2 * 297 + 1)) (hp3 : Nat.Prime (4 * 297 + 3)) (hp4 : Nat.Prime (8 * 297 + 7)) : ∃ j : ℕ, g^[j] (8 * 297 + 7) ≤ 297 :=
  absurd hp1 (by norm_num)
private theorem exists_298 (hp1 : Nat.Prime 298) (hp2 : Nat.Prime (2 * 298 + 1)) (hp3 : Nat.Prime (4 * 298 + 3)) (hp4 : Nat.Prime (8 * 298 + 7)) : ∃ j : ℕ, g^[j] (8 * 298 + 7) ≤ 298 :=
  absurd hp1 (by norm_num)
private theorem exists_299 (hp1 : Nat.Prime 299) (hp2 : Nat.Prime (2 * 299 + 1)) (hp3 : Nat.Prime (4 * 299 + 3)) (hp4 : Nat.Prime (8 * 299 + 7)) : ∃ j : ℕ, g^[j] (8 * 299 + 7) ≤ 299 :=
  absurd hp1 (by norm_num)
private theorem exists_300 (hp1 : Nat.Prime 300) (hp2 : Nat.Prime (2 * 300 + 1)) (hp3 : Nat.Prime (4 * 300 + 3)) (hp4 : Nat.Prime (8 * 300 + 7)) : ∃ j : ℕ, g^[j] (8 * 300 + 7) ≤ 300 :=
  absurd hp1 (by norm_num)
private theorem exists_301 (hp1 : Nat.Prime 301) (hp2 : Nat.Prime (2 * 301 + 1)) (hp3 : Nat.Prime (4 * 301 + 3)) (hp4 : Nat.Prime (8 * 301 + 7)) : ∃ j : ℕ, g^[j] (8 * 301 + 7) ≤ 301 :=
  absurd hp1 (by norm_num)
private theorem exists_302 (hp1 : Nat.Prime 302) (hp2 : Nat.Prime (2 * 302 + 1)) (hp3 : Nat.Prime (4 * 302 + 3)) (hp4 : Nat.Prime (8 * 302 + 7)) : ∃ j : ℕ, g^[j] (8 * 302 + 7) ≤ 302 :=
  absurd hp1 (by norm_num)
private theorem exists_303 (hp1 : Nat.Prime 303) (hp2 : Nat.Prime (2 * 303 + 1)) (hp3 : Nat.Prime (4 * 303 + 3)) (hp4 : Nat.Prime (8 * 303 + 7)) : ∃ j : ℕ, g^[j] (8 * 303 + 7) ≤ 303 :=
  absurd hp1 (by norm_num)
private theorem exists_304 (hp1 : Nat.Prime 304) (hp2 : Nat.Prime (2 * 304 + 1)) (hp3 : Nat.Prime (4 * 304 + 3)) (hp4 : Nat.Prime (8 * 304 + 7)) : ∃ j : ℕ, g^[j] (8 * 304 + 7) ≤ 304 :=
  absurd hp1 (by norm_num)
private theorem exists_305 (hp1 : Nat.Prime 305) (hp2 : Nat.Prime (2 * 305 + 1)) (hp3 : Nat.Prime (4 * 305 + 3)) (hp4 : Nat.Prime (8 * 305 + 7)) : ∃ j : ℕ, g^[j] (8 * 305 + 7) ≤ 305 :=
  absurd hp1 (by norm_num)
private theorem exists_306 (hp1 : Nat.Prime 306) (hp2 : Nat.Prime (2 * 306 + 1)) (hp3 : Nat.Prime (4 * 306 + 3)) (hp4 : Nat.Prime (8 * 306 + 7)) : ∃ j : ℕ, g^[j] (8 * 306 + 7) ≤ 306 :=
  absurd hp1 (by norm_num)
private theorem exists_307 (hp1 : Nat.Prime 307) (hp2 : Nat.Prime (2 * 307 + 1)) (hp3 : Nat.Prime (4 * 307 + 3)) (hp4 : Nat.Prime (8 * 307 + 7)) : ∃ j : ℕ, g^[j] (8 * 307 + 7) ≤ 307 :=
  absurd hp2 (by norm_num)
private theorem exists_308 (hp1 : Nat.Prime 308) (hp2 : Nat.Prime (2 * 308 + 1)) (hp3 : Nat.Prime (4 * 308 + 3)) (hp4 : Nat.Prime (8 * 308 + 7)) : ∃ j : ℕ, g^[j] (8 * 308 + 7) ≤ 308 :=
  absurd hp1 (by norm_num)
private theorem exists_309 (hp1 : Nat.Prime 309) (hp2 : Nat.Prime (2 * 309 + 1)) (hp3 : Nat.Prime (4 * 309 + 3)) (hp4 : Nat.Prime (8 * 309 + 7)) : ∃ j : ℕ, g^[j] (8 * 309 + 7) ≤ 309 :=
  absurd hp1 (by norm_num)
private theorem exists_310 (hp1 : Nat.Prime 310) (hp2 : Nat.Prime (2 * 310 + 1)) (hp3 : Nat.Prime (4 * 310 + 3)) (hp4 : Nat.Prime (8 * 310 + 7)) : ∃ j : ℕ, g^[j] (8 * 310 + 7) ≤ 310 :=
  absurd hp1 (by norm_num)
private theorem exists_311 (hp1 : Nat.Prime 311) (hp2 : Nat.Prime (2 * 311 + 1)) (hp3 : Nat.Prime (4 * 311 + 3)) (hp4 : Nat.Prime (8 * 311 + 7)) : ∃ j : ℕ, g^[j] (8 * 311 + 7) ≤ 311 :=
  absurd hp2 (by norm_num)
private theorem exists_312 (hp1 : Nat.Prime 312) (hp2 : Nat.Prime (2 * 312 + 1)) (hp3 : Nat.Prime (4 * 312 + 3)) (hp4 : Nat.Prime (8 * 312 + 7)) : ∃ j : ℕ, g^[j] (8 * 312 + 7) ≤ 312 :=
  absurd hp1 (by norm_num)
private theorem exists_313 (hp1 : Nat.Prime 313) (hp2 : Nat.Prime (2 * 313 + 1)) (hp3 : Nat.Prime (4 * 313 + 3)) (hp4 : Nat.Prime (8 * 313 + 7)) : ∃ j : ℕ, g^[j] (8 * 313 + 7) ≤ 313 :=
  absurd hp2 (by norm_num)
private theorem exists_314 (hp1 : Nat.Prime 314) (hp2 : Nat.Prime (2 * 314 + 1)) (hp3 : Nat.Prime (4 * 314 + 3)) (hp4 : Nat.Prime (8 * 314 + 7)) : ∃ j : ℕ, g^[j] (8 * 314 + 7) ≤ 314 :=
  absurd hp1 (by norm_num)
private theorem exists_315 (hp1 : Nat.Prime 315) (hp2 : Nat.Prime (2 * 315 + 1)) (hp3 : Nat.Prime (4 * 315 + 3)) (hp4 : Nat.Prime (8 * 315 + 7)) : ∃ j : ℕ, g^[j] (8 * 315 + 7) ≤ 315 :=
  absurd hp1 (by norm_num)
private theorem exists_316 (hp1 : Nat.Prime 316) (hp2 : Nat.Prime (2 * 316 + 1)) (hp3 : Nat.Prime (4 * 316 + 3)) (hp4 : Nat.Prime (8 * 316 + 7)) : ∃ j : ℕ, g^[j] (8 * 316 + 7) ≤ 316 :=
  absurd hp1 (by norm_num)
private theorem exists_317 (hp1 : Nat.Prime 317) (hp2 : Nat.Prime (2 * 317 + 1)) (hp3 : Nat.Prime (4 * 317 + 3)) (hp4 : Nat.Prime (8 * 317 + 7)) : ∃ j : ℕ, g^[j] (8 * 317 + 7) ≤ 317 :=
  absurd hp2 (by norm_num)
private theorem exists_318 (hp1 : Nat.Prime 318) (hp2 : Nat.Prime (2 * 318 + 1)) (hp3 : Nat.Prime (4 * 318 + 3)) (hp4 : Nat.Prime (8 * 318 + 7)) : ∃ j : ℕ, g^[j] (8 * 318 + 7) ≤ 318 :=
  absurd hp1 (by norm_num)
private theorem exists_319 (hp1 : Nat.Prime 319) (hp2 : Nat.Prime (2 * 319 + 1)) (hp3 : Nat.Prime (4 * 319 + 3)) (hp4 : Nat.Prime (8 * 319 + 7)) : ∃ j : ℕ, g^[j] (8 * 319 + 7) ≤ 319 :=
  absurd hp1 (by norm_num)
private theorem exists_320 (hp1 : Nat.Prime 320) (hp2 : Nat.Prime (2 * 320 + 1)) (hp3 : Nat.Prime (4 * 320 + 3)) (hp4 : Nat.Prime (8 * 320 + 7)) : ∃ j : ℕ, g^[j] (8 * 320 + 7) ≤ 320 :=
  absurd hp1 (by norm_num)
private theorem exists_321 (hp1 : Nat.Prime 321) (hp2 : Nat.Prime (2 * 321 + 1)) (hp3 : Nat.Prime (4 * 321 + 3)) (hp4 : Nat.Prime (8 * 321 + 7)) : ∃ j : ℕ, g^[j] (8 * 321 + 7) ≤ 321 :=
  absurd hp1 (by norm_num)
private theorem exists_322 (hp1 : Nat.Prime 322) (hp2 : Nat.Prime (2 * 322 + 1)) (hp3 : Nat.Prime (4 * 322 + 3)) (hp4 : Nat.Prime (8 * 322 + 7)) : ∃ j : ℕ, g^[j] (8 * 322 + 7) ≤ 322 :=
  absurd hp1 (by norm_num)
private theorem exists_323 (hp1 : Nat.Prime 323) (hp2 : Nat.Prime (2 * 323 + 1)) (hp3 : Nat.Prime (4 * 323 + 3)) (hp4 : Nat.Prime (8 * 323 + 7)) : ∃ j : ℕ, g^[j] (8 * 323 + 7) ≤ 323 :=
  absurd hp1 (by norm_num)
private theorem exists_324 (hp1 : Nat.Prime 324) (hp2 : Nat.Prime (2 * 324 + 1)) (hp3 : Nat.Prime (4 * 324 + 3)) (hp4 : Nat.Prime (8 * 324 + 7)) : ∃ j : ℕ, g^[j] (8 * 324 + 7) ≤ 324 :=
  absurd hp1 (by norm_num)
private theorem exists_325 (hp1 : Nat.Prime 325) (hp2 : Nat.Prime (2 * 325 + 1)) (hp3 : Nat.Prime (4 * 325 + 3)) (hp4 : Nat.Prime (8 * 325 + 7)) : ∃ j : ℕ, g^[j] (8 * 325 + 7) ≤ 325 :=
  absurd hp1 (by norm_num)
private theorem exists_326 (hp1 : Nat.Prime 326) (hp2 : Nat.Prime (2 * 326 + 1)) (hp3 : Nat.Prime (4 * 326 + 3)) (hp4 : Nat.Prime (8 * 326 + 7)) : ∃ j : ℕ, g^[j] (8 * 326 + 7) ≤ 326 :=
  absurd hp1 (by norm_num)
private theorem exists_327 (hp1 : Nat.Prime 327) (hp2 : Nat.Prime (2 * 327 + 1)) (hp3 : Nat.Prime (4 * 327 + 3)) (hp4 : Nat.Prime (8 * 327 + 7)) : ∃ j : ℕ, g^[j] (8 * 327 + 7) ≤ 327 :=
  absurd hp1 (by norm_num)
private theorem exists_328 (hp1 : Nat.Prime 328) (hp2 : Nat.Prime (2 * 328 + 1)) (hp3 : Nat.Prime (4 * 328 + 3)) (hp4 : Nat.Prime (8 * 328 + 7)) : ∃ j : ℕ, g^[j] (8 * 328 + 7) ≤ 328 :=
  absurd hp1 (by norm_num)
private theorem exists_329 (hp1 : Nat.Prime 329) (hp2 : Nat.Prime (2 * 329 + 1)) (hp3 : Nat.Prime (4 * 329 + 3)) (hp4 : Nat.Prime (8 * 329 + 7)) : ∃ j : ℕ, g^[j] (8 * 329 + 7) ≤ 329 :=
  absurd hp1 (by norm_num)
private theorem exists_330 (hp1 : Nat.Prime 330) (hp2 : Nat.Prime (2 * 330 + 1)) (hp3 : Nat.Prime (4 * 330 + 3)) (hp4 : Nat.Prime (8 * 330 + 7)) : ∃ j : ℕ, g^[j] (8 * 330 + 7) ≤ 330 :=
  absurd hp1 (by norm_num)
private theorem exists_331 (hp1 : Nat.Prime 331) (hp2 : Nat.Prime (2 * 331 + 1)) (hp3 : Nat.Prime (4 * 331 + 3)) (hp4 : Nat.Prime (8 * 331 + 7)) : ∃ j : ℕ, g^[j] (8 * 331 + 7) ≤ 331 :=
  absurd hp2 (by norm_num)
private theorem exists_332 (hp1 : Nat.Prime 332) (hp2 : Nat.Prime (2 * 332 + 1)) (hp3 : Nat.Prime (4 * 332 + 3)) (hp4 : Nat.Prime (8 * 332 + 7)) : ∃ j : ℕ, g^[j] (8 * 332 + 7) ≤ 332 :=
  absurd hp1 (by norm_num)
private theorem exists_333 (hp1 : Nat.Prime 333) (hp2 : Nat.Prime (2 * 333 + 1)) (hp3 : Nat.Prime (4 * 333 + 3)) (hp4 : Nat.Prime (8 * 333 + 7)) : ∃ j : ℕ, g^[j] (8 * 333 + 7) ≤ 333 :=
  absurd hp1 (by norm_num)
private theorem exists_334 (hp1 : Nat.Prime 334) (hp2 : Nat.Prime (2 * 334 + 1)) (hp3 : Nat.Prime (4 * 334 + 3)) (hp4 : Nat.Prime (8 * 334 + 7)) : ∃ j : ℕ, g^[j] (8 * 334 + 7) ≤ 334 :=
  absurd hp1 (by norm_num)
private theorem exists_335 (hp1 : Nat.Prime 335) (hp2 : Nat.Prime (2 * 335 + 1)) (hp3 : Nat.Prime (4 * 335 + 3)) (hp4 : Nat.Prime (8 * 335 + 7)) : ∃ j : ℕ, g^[j] (8 * 335 + 7) ≤ 335 :=
  absurd hp1 (by norm_num)
private theorem exists_336 (hp1 : Nat.Prime 336) (hp2 : Nat.Prime (2 * 336 + 1)) (hp3 : Nat.Prime (4 * 336 + 3)) (hp4 : Nat.Prime (8 * 336 + 7)) : ∃ j : ℕ, g^[j] (8 * 336 + 7) ≤ 336 :=
  absurd hp1 (by norm_num)
private theorem exists_337 (hp1 : Nat.Prime 337) (hp2 : Nat.Prime (2 * 337 + 1)) (hp3 : Nat.Prime (4 * 337 + 3)) (hp4 : Nat.Prime (8 * 337 + 7)) : ∃ j : ℕ, g^[j] (8 * 337 + 7) ≤ 337 :=
  absurd hp2 (by norm_num)
private theorem exists_338 (hp1 : Nat.Prime 338) (hp2 : Nat.Prime (2 * 338 + 1)) (hp3 : Nat.Prime (4 * 338 + 3)) (hp4 : Nat.Prime (8 * 338 + 7)) : ∃ j : ℕ, g^[j] (8 * 338 + 7) ≤ 338 :=
  absurd hp1 (by norm_num)
private theorem exists_339 (hp1 : Nat.Prime 339) (hp2 : Nat.Prime (2 * 339 + 1)) (hp3 : Nat.Prime (4 * 339 + 3)) (hp4 : Nat.Prime (8 * 339 + 7)) : ∃ j : ℕ, g^[j] (8 * 339 + 7) ≤ 339 :=
  absurd hp1 (by norm_num)
private theorem exists_340 (hp1 : Nat.Prime 340) (hp2 : Nat.Prime (2 * 340 + 1)) (hp3 : Nat.Prime (4 * 340 + 3)) (hp4 : Nat.Prime (8 * 340 + 7)) : ∃ j : ℕ, g^[j] (8 * 340 + 7) ≤ 340 :=
  absurd hp1 (by norm_num)
private theorem exists_341 (hp1 : Nat.Prime 341) (hp2 : Nat.Prime (2 * 341 + 1)) (hp3 : Nat.Prime (4 * 341 + 3)) (hp4 : Nat.Prime (8 * 341 + 7)) : ∃ j : ℕ, g^[j] (8 * 341 + 7) ≤ 341 :=
  absurd hp1 (by norm_num)
private theorem exists_342 (hp1 : Nat.Prime 342) (hp2 : Nat.Prime (2 * 342 + 1)) (hp3 : Nat.Prime (4 * 342 + 3)) (hp4 : Nat.Prime (8 * 342 + 7)) : ∃ j : ℕ, g^[j] (8 * 342 + 7) ≤ 342 :=
  absurd hp1 (by norm_num)
private theorem exists_343 (hp1 : Nat.Prime 343) (hp2 : Nat.Prime (2 * 343 + 1)) (hp3 : Nat.Prime (4 * 343 + 3)) (hp4 : Nat.Prime (8 * 343 + 7)) : ∃ j : ℕ, g^[j] (8 * 343 + 7) ≤ 343 :=
  absurd hp1 (by norm_num)
private theorem exists_344 (hp1 : Nat.Prime 344) (hp2 : Nat.Prime (2 * 344 + 1)) (hp3 : Nat.Prime (4 * 344 + 3)) (hp4 : Nat.Prime (8 * 344 + 7)) : ∃ j : ℕ, g^[j] (8 * 344 + 7) ≤ 344 :=
  absurd hp1 (by norm_num)
private theorem exists_345 (hp1 : Nat.Prime 345) (hp2 : Nat.Prime (2 * 345 + 1)) (hp3 : Nat.Prime (4 * 345 + 3)) (hp4 : Nat.Prime (8 * 345 + 7)) : ∃ j : ℕ, g^[j] (8 * 345 + 7) ≤ 345 :=
  absurd hp1 (by norm_num)
private theorem exists_346 (hp1 : Nat.Prime 346) (hp2 : Nat.Prime (2 * 346 + 1)) (hp3 : Nat.Prime (4 * 346 + 3)) (hp4 : Nat.Prime (8 * 346 + 7)) : ∃ j : ℕ, g^[j] (8 * 346 + 7) ≤ 346 :=
  absurd hp1 (by norm_num)
private theorem exists_347 (hp1 : Nat.Prime 347) (hp2 : Nat.Prime (2 * 347 + 1)) (hp3 : Nat.Prime (4 * 347 + 3)) (hp4 : Nat.Prime (8 * 347 + 7)) : ∃ j : ℕ, g^[j] (8 * 347 + 7) ≤ 347 :=
  absurd hp2 (by norm_num)
private theorem exists_348 (hp1 : Nat.Prime 348) (hp2 : Nat.Prime (2 * 348 + 1)) (hp3 : Nat.Prime (4 * 348 + 3)) (hp4 : Nat.Prime (8 * 348 + 7)) : ∃ j : ℕ, g^[j] (8 * 348 + 7) ≤ 348 :=
  absurd hp1 (by norm_num)
private theorem exists_349 (hp1 : Nat.Prime 349) (hp2 : Nat.Prime (2 * 349 + 1)) (hp3 : Nat.Prime (4 * 349 + 3)) (hp4 : Nat.Prime (8 * 349 + 7)) : ∃ j : ℕ, g^[j] (8 * 349 + 7) ≤ 349 :=
  absurd hp2 (by norm_num)
private theorem exists_350 (hp1 : Nat.Prime 350) (hp2 : Nat.Prime (2 * 350 + 1)) (hp3 : Nat.Prime (4 * 350 + 3)) (hp4 : Nat.Prime (8 * 350 + 7)) : ∃ j : ℕ, g^[j] (8 * 350 + 7) ≤ 350 :=
  absurd hp1 (by norm_num)
private theorem exists_351 (hp1 : Nat.Prime 351) (hp2 : Nat.Prime (2 * 351 + 1)) (hp3 : Nat.Prime (4 * 351 + 3)) (hp4 : Nat.Prime (8 * 351 + 7)) : ∃ j : ℕ, g^[j] (8 * 351 + 7) ≤ 351 :=
  absurd hp1 (by norm_num)
private theorem exists_352 (hp1 : Nat.Prime 352) (hp2 : Nat.Prime (2 * 352 + 1)) (hp3 : Nat.Prime (4 * 352 + 3)) (hp4 : Nat.Prime (8 * 352 + 7)) : ∃ j : ℕ, g^[j] (8 * 352 + 7) ≤ 352 :=
  absurd hp1 (by norm_num)
private theorem exists_353 (hp1 : Nat.Prime 353) (hp2 : Nat.Prime (2 * 353 + 1)) (hp3 : Nat.Prime (4 * 353 + 3)) (hp4 : Nat.Prime (8 * 353 + 7)) : ∃ j : ℕ, g^[j] (8 * 353 + 7) ≤ 353 :=
  absurd hp2 (by norm_num)
private theorem exists_354 (hp1 : Nat.Prime 354) (hp2 : Nat.Prime (2 * 354 + 1)) (hp3 : Nat.Prime (4 * 354 + 3)) (hp4 : Nat.Prime (8 * 354 + 7)) : ∃ j : ℕ, g^[j] (8 * 354 + 7) ≤ 354 :=
  absurd hp1 (by norm_num)
private theorem exists_355 (hp1 : Nat.Prime 355) (hp2 : Nat.Prime (2 * 355 + 1)) (hp3 : Nat.Prime (4 * 355 + 3)) (hp4 : Nat.Prime (8 * 355 + 7)) : ∃ j : ℕ, g^[j] (8 * 355 + 7) ≤ 355 :=
  absurd hp1 (by norm_num)
private theorem exists_356 (hp1 : Nat.Prime 356) (hp2 : Nat.Prime (2 * 356 + 1)) (hp3 : Nat.Prime (4 * 356 + 3)) (hp4 : Nat.Prime (8 * 356 + 7)) : ∃ j : ℕ, g^[j] (8 * 356 + 7) ≤ 356 :=
  absurd hp1 (by norm_num)
private theorem exists_357 (hp1 : Nat.Prime 357) (hp2 : Nat.Prime (2 * 357 + 1)) (hp3 : Nat.Prime (4 * 357 + 3)) (hp4 : Nat.Prime (8 * 357 + 7)) : ∃ j : ℕ, g^[j] (8 * 357 + 7) ≤ 357 :=
  absurd hp1 (by norm_num)
private theorem exists_358 (hp1 : Nat.Prime 358) (hp2 : Nat.Prime (2 * 358 + 1)) (hp3 : Nat.Prime (4 * 358 + 3)) (hp4 : Nat.Prime (8 * 358 + 7)) : ∃ j : ℕ, g^[j] (8 * 358 + 7) ≤ 358 :=
  absurd hp1 (by norm_num)
private theorem exists_359 (hp1 : Nat.Prime 359) (hp2 : Nat.Prime (2 * 359 + 1)) (hp3 : Nat.Prime (4 * 359 + 3)) (hp4 : Nat.Prime (8 * 359 + 7)) : ∃ j : ℕ, g^[j] (8 * 359 + 7) ≤ 359 := by
  have h1 : g 2879 = 443 := gpf_eq 5759 443 [13, 443] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 443 = 887 := gpf_eq 887 887 [887] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 887 = 71 := gpf_eq 1775 71 [5, 5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨3, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_zero_apply]
  norm_num
private theorem exists_360 (hp1 : Nat.Prime 360) (hp2 : Nat.Prime (2 * 360 + 1)) (hp3 : Nat.Prime (4 * 360 + 3)) (hp4 : Nat.Prime (8 * 360 + 7)) : ∃ j : ℕ, g^[j] (8 * 360 + 7) ≤ 360 :=
  absurd hp1 (by norm_num)
private theorem exists_361 (hp1 : Nat.Prime 361) (hp2 : Nat.Prime (2 * 361 + 1)) (hp3 : Nat.Prime (4 * 361 + 3)) (hp4 : Nat.Prime (8 * 361 + 7)) : ∃ j : ℕ, g^[j] (8 * 361 + 7) ≤ 361 :=
  absurd hp1 (by norm_num)
private theorem exists_362 (hp1 : Nat.Prime 362) (hp2 : Nat.Prime (2 * 362 + 1)) (hp3 : Nat.Prime (4 * 362 + 3)) (hp4 : Nat.Prime (8 * 362 + 7)) : ∃ j : ℕ, g^[j] (8 * 362 + 7) ≤ 362 :=
  absurd hp1 (by norm_num)
private theorem exists_363 (hp1 : Nat.Prime 363) (hp2 : Nat.Prime (2 * 363 + 1)) (hp3 : Nat.Prime (4 * 363 + 3)) (hp4 : Nat.Prime (8 * 363 + 7)) : ∃ j : ℕ, g^[j] (8 * 363 + 7) ≤ 363 :=
  absurd hp1 (by norm_num)
private theorem exists_364 (hp1 : Nat.Prime 364) (hp2 : Nat.Prime (2 * 364 + 1)) (hp3 : Nat.Prime (4 * 364 + 3)) (hp4 : Nat.Prime (8 * 364 + 7)) : ∃ j : ℕ, g^[j] (8 * 364 + 7) ≤ 364 :=
  absurd hp1 (by norm_num)
private theorem exists_365 (hp1 : Nat.Prime 365) (hp2 : Nat.Prime (2 * 365 + 1)) (hp3 : Nat.Prime (4 * 365 + 3)) (hp4 : Nat.Prime (8 * 365 + 7)) : ∃ j : ℕ, g^[j] (8 * 365 + 7) ≤ 365 :=
  absurd hp1 (by norm_num)
private theorem exists_366 (hp1 : Nat.Prime 366) (hp2 : Nat.Prime (2 * 366 + 1)) (hp3 : Nat.Prime (4 * 366 + 3)) (hp4 : Nat.Prime (8 * 366 + 7)) : ∃ j : ℕ, g^[j] (8 * 366 + 7) ≤ 366 :=
  absurd hp1 (by norm_num)
private theorem exists_367 (hp1 : Nat.Prime 367) (hp2 : Nat.Prime (2 * 367 + 1)) (hp3 : Nat.Prime (4 * 367 + 3)) (hp4 : Nat.Prime (8 * 367 + 7)) : ∃ j : ℕ, g^[j] (8 * 367 + 7) ≤ 367 :=
  absurd hp2 (by norm_num)
private theorem exists_368 (hp1 : Nat.Prime 368) (hp2 : Nat.Prime (2 * 368 + 1)) (hp3 : Nat.Prime (4 * 368 + 3)) (hp4 : Nat.Prime (8 * 368 + 7)) : ∃ j : ℕ, g^[j] (8 * 368 + 7) ≤ 368 :=
  absurd hp1 (by norm_num)
private theorem exists_369 (hp1 : Nat.Prime 369) (hp2 : Nat.Prime (2 * 369 + 1)) (hp3 : Nat.Prime (4 * 369 + 3)) (hp4 : Nat.Prime (8 * 369 + 7)) : ∃ j : ℕ, g^[j] (8 * 369 + 7) ≤ 369 :=
  absurd hp1 (by norm_num)
private theorem exists_370 (hp1 : Nat.Prime 370) (hp2 : Nat.Prime (2 * 370 + 1)) (hp3 : Nat.Prime (4 * 370 + 3)) (hp4 : Nat.Prime (8 * 370 + 7)) : ∃ j : ℕ, g^[j] (8 * 370 + 7) ≤ 370 :=
  absurd hp1 (by norm_num)
private theorem exists_371 (hp1 : Nat.Prime 371) (hp2 : Nat.Prime (2 * 371 + 1)) (hp3 : Nat.Prime (4 * 371 + 3)) (hp4 : Nat.Prime (8 * 371 + 7)) : ∃ j : ℕ, g^[j] (8 * 371 + 7) ≤ 371 :=
  absurd hp1 (by norm_num)
private theorem exists_372 (hp1 : Nat.Prime 372) (hp2 : Nat.Prime (2 * 372 + 1)) (hp3 : Nat.Prime (4 * 372 + 3)) (hp4 : Nat.Prime (8 * 372 + 7)) : ∃ j : ℕ, g^[j] (8 * 372 + 7) ≤ 372 :=
  absurd hp1 (by norm_num)
private theorem exists_373 (hp1 : Nat.Prime 373) (hp2 : Nat.Prime (2 * 373 + 1)) (hp3 : Nat.Prime (4 * 373 + 3)) (hp4 : Nat.Prime (8 * 373 + 7)) : ∃ j : ℕ, g^[j] (8 * 373 + 7) ≤ 373 :=
  absurd hp2 (by norm_num)
private theorem exists_374 (hp1 : Nat.Prime 374) (hp2 : Nat.Prime (2 * 374 + 1)) (hp3 : Nat.Prime (4 * 374 + 3)) (hp4 : Nat.Prime (8 * 374 + 7)) : ∃ j : ℕ, g^[j] (8 * 374 + 7) ≤ 374 :=
  absurd hp1 (by norm_num)
private theorem exists_375 (hp1 : Nat.Prime 375) (hp2 : Nat.Prime (2 * 375 + 1)) (hp3 : Nat.Prime (4 * 375 + 3)) (hp4 : Nat.Prime (8 * 375 + 7)) : ∃ j : ℕ, g^[j] (8 * 375 + 7) ≤ 375 :=
  absurd hp1 (by norm_num)
private theorem exists_376 (hp1 : Nat.Prime 376) (hp2 : Nat.Prime (2 * 376 + 1)) (hp3 : Nat.Prime (4 * 376 + 3)) (hp4 : Nat.Prime (8 * 376 + 7)) : ∃ j : ℕ, g^[j] (8 * 376 + 7) ≤ 376 :=
  absurd hp1 (by norm_num)
private theorem exists_377 (hp1 : Nat.Prime 377) (hp2 : Nat.Prime (2 * 377 + 1)) (hp3 : Nat.Prime (4 * 377 + 3)) (hp4 : Nat.Prime (8 * 377 + 7)) : ∃ j : ℕ, g^[j] (8 * 377 + 7) ≤ 377 :=
  absurd hp1 (by norm_num)
private theorem exists_378 (hp1 : Nat.Prime 378) (hp2 : Nat.Prime (2 * 378 + 1)) (hp3 : Nat.Prime (4 * 378 + 3)) (hp4 : Nat.Prime (8 * 378 + 7)) : ∃ j : ℕ, g^[j] (8 * 378 + 7) ≤ 378 :=
  absurd hp1 (by norm_num)
private theorem exists_379 (hp1 : Nat.Prime 379) (hp2 : Nat.Prime (2 * 379 + 1)) (hp3 : Nat.Prime (4 * 379 + 3)) (hp4 : Nat.Prime (8 * 379 + 7)) : ∃ j : ℕ, g^[j] (8 * 379 + 7) ≤ 379 :=
  absurd hp2 (by norm_num)
private theorem exists_380 (hp1 : Nat.Prime 380) (hp2 : Nat.Prime (2 * 380 + 1)) (hp3 : Nat.Prime (4 * 380 + 3)) (hp4 : Nat.Prime (8 * 380 + 7)) : ∃ j : ℕ, g^[j] (8 * 380 + 7) ≤ 380 :=
  absurd hp1 (by norm_num)
private theorem exists_381 (hp1 : Nat.Prime 381) (hp2 : Nat.Prime (2 * 381 + 1)) (hp3 : Nat.Prime (4 * 381 + 3)) (hp4 : Nat.Prime (8 * 381 + 7)) : ∃ j : ℕ, g^[j] (8 * 381 + 7) ≤ 381 :=
  absurd hp1 (by norm_num)
private theorem exists_382 (hp1 : Nat.Prime 382) (hp2 : Nat.Prime (2 * 382 + 1)) (hp3 : Nat.Prime (4 * 382 + 3)) (hp4 : Nat.Prime (8 * 382 + 7)) : ∃ j : ℕ, g^[j] (8 * 382 + 7) ≤ 382 :=
  absurd hp1 (by norm_num)
private theorem exists_383 (hp1 : Nat.Prime 383) (hp2 : Nat.Prime (2 * 383 + 1)) (hp3 : Nat.Prime (4 * 383 + 3)) (hp4 : Nat.Prime (8 * 383 + 7)) : ∃ j : ℕ, g^[j] (8 * 383 + 7) ≤ 383 :=
  absurd hp2 (by norm_num)
private theorem exists_384 (hp1 : Nat.Prime 384) (hp2 : Nat.Prime (2 * 384 + 1)) (hp3 : Nat.Prime (4 * 384 + 3)) (hp4 : Nat.Prime (8 * 384 + 7)) : ∃ j : ℕ, g^[j] (8 * 384 + 7) ≤ 384 :=
  absurd hp1 (by norm_num)
private theorem exists_385 (hp1 : Nat.Prime 385) (hp2 : Nat.Prime (2 * 385 + 1)) (hp3 : Nat.Prime (4 * 385 + 3)) (hp4 : Nat.Prime (8 * 385 + 7)) : ∃ j : ℕ, g^[j] (8 * 385 + 7) ≤ 385 :=
  absurd hp1 (by norm_num)
private theorem exists_386 (hp1 : Nat.Prime 386) (hp2 : Nat.Prime (2 * 386 + 1)) (hp3 : Nat.Prime (4 * 386 + 3)) (hp4 : Nat.Prime (8 * 386 + 7)) : ∃ j : ℕ, g^[j] (8 * 386 + 7) ≤ 386 :=
  absurd hp1 (by norm_num)
private theorem exists_387 (hp1 : Nat.Prime 387) (hp2 : Nat.Prime (2 * 387 + 1)) (hp3 : Nat.Prime (4 * 387 + 3)) (hp4 : Nat.Prime (8 * 387 + 7)) : ∃ j : ℕ, g^[j] (8 * 387 + 7) ≤ 387 :=
  absurd hp1 (by norm_num)
private theorem exists_388 (hp1 : Nat.Prime 388) (hp2 : Nat.Prime (2 * 388 + 1)) (hp3 : Nat.Prime (4 * 388 + 3)) (hp4 : Nat.Prime (8 * 388 + 7)) : ∃ j : ℕ, g^[j] (8 * 388 + 7) ≤ 388 :=
  absurd hp1 (by norm_num)
private theorem exists_389 (hp1 : Nat.Prime 389) (hp2 : Nat.Prime (2 * 389 + 1)) (hp3 : Nat.Prime (4 * 389 + 3)) (hp4 : Nat.Prime (8 * 389 + 7)) : ∃ j : ℕ, g^[j] (8 * 389 + 7) ≤ 389 :=
  absurd hp2 (by norm_num)
private theorem exists_390 (hp1 : Nat.Prime 390) (hp2 : Nat.Prime (2 * 390 + 1)) (hp3 : Nat.Prime (4 * 390 + 3)) (hp4 : Nat.Prime (8 * 390 + 7)) : ∃ j : ℕ, g^[j] (8 * 390 + 7) ≤ 390 :=
  absurd hp1 (by norm_num)
private theorem exists_391 (hp1 : Nat.Prime 391) (hp2 : Nat.Prime (2 * 391 + 1)) (hp3 : Nat.Prime (4 * 391 + 3)) (hp4 : Nat.Prime (8 * 391 + 7)) : ∃ j : ℕ, g^[j] (8 * 391 + 7) ≤ 391 :=
  absurd hp1 (by norm_num)
private theorem exists_392 (hp1 : Nat.Prime 392) (hp2 : Nat.Prime (2 * 392 + 1)) (hp3 : Nat.Prime (4 * 392 + 3)) (hp4 : Nat.Prime (8 * 392 + 7)) : ∃ j : ℕ, g^[j] (8 * 392 + 7) ≤ 392 :=
  absurd hp1 (by norm_num)
private theorem exists_393 (hp1 : Nat.Prime 393) (hp2 : Nat.Prime (2 * 393 + 1)) (hp3 : Nat.Prime (4 * 393 + 3)) (hp4 : Nat.Prime (8 * 393 + 7)) : ∃ j : ℕ, g^[j] (8 * 393 + 7) ≤ 393 :=
  absurd hp1 (by norm_num)
private theorem exists_394 (hp1 : Nat.Prime 394) (hp2 : Nat.Prime (2 * 394 + 1)) (hp3 : Nat.Prime (4 * 394 + 3)) (hp4 : Nat.Prime (8 * 394 + 7)) : ∃ j : ℕ, g^[j] (8 * 394 + 7) ≤ 394 :=
  absurd hp1 (by norm_num)
private theorem exists_395 (hp1 : Nat.Prime 395) (hp2 : Nat.Prime (2 * 395 + 1)) (hp3 : Nat.Prime (4 * 395 + 3)) (hp4 : Nat.Prime (8 * 395 + 7)) : ∃ j : ℕ, g^[j] (8 * 395 + 7) ≤ 395 :=
  absurd hp1 (by norm_num)
private theorem exists_396 (hp1 : Nat.Prime 396) (hp2 : Nat.Prime (2 * 396 + 1)) (hp3 : Nat.Prime (4 * 396 + 3)) (hp4 : Nat.Prime (8 * 396 + 7)) : ∃ j : ℕ, g^[j] (8 * 396 + 7) ≤ 396 :=
  absurd hp1 (by norm_num)
private theorem exists_397 (hp1 : Nat.Prime 397) (hp2 : Nat.Prime (2 * 397 + 1)) (hp3 : Nat.Prime (4 * 397 + 3)) (hp4 : Nat.Prime (8 * 397 + 7)) : ∃ j : ℕ, g^[j] (8 * 397 + 7) ≤ 397 :=
  absurd hp2 (by norm_num)
private theorem exists_398 (hp1 : Nat.Prime 398) (hp2 : Nat.Prime (2 * 398 + 1)) (hp3 : Nat.Prime (4 * 398 + 3)) (hp4 : Nat.Prime (8 * 398 + 7)) : ∃ j : ℕ, g^[j] (8 * 398 + 7) ≤ 398 :=
  absurd hp1 (by norm_num)
private theorem exists_399 (hp1 : Nat.Prime 399) (hp2 : Nat.Prime (2 * 399 + 1)) (hp3 : Nat.Prime (4 * 399 + 3)) (hp4 : Nat.Prime (8 * 399 + 7)) : ∃ j : ℕ, g^[j] (8 * 399 + 7) ≤ 399 :=
  absurd hp1 (by norm_num)
private theorem exists_400 (hp1 : Nat.Prime 400) (hp2 : Nat.Prime (2 * 400 + 1)) (hp3 : Nat.Prime (4 * 400 + 3)) (hp4 : Nat.Prime (8 * 400 + 7)) : ∃ j : ℕ, g^[j] (8 * 400 + 7) ≤ 400 :=
  absurd hp1 (by norm_num)
private theorem exists_block_4_23 (p : ℕ) (hlo : 4 ≤ p) (hhi : p ≤ 23) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_4 hp1 hp2 hp3 hp4
  · exact exists_5 hp1 hp2 hp3 hp4
  · exact exists_6 hp1 hp2 hp3 hp4
  · exact exists_7 hp1 hp2 hp3 hp4
  · exact exists_8 hp1 hp2 hp3 hp4
  · exact exists_9 hp1 hp2 hp3 hp4
  · exact exists_10 hp1 hp2 hp3 hp4
  · exact exists_11 hp1 hp2 hp3 hp4
  · exact exists_12 hp1 hp2 hp3 hp4
  · exact exists_13 hp1 hp2 hp3 hp4
  · exact exists_14 hp1 hp2 hp3 hp4
  · exact exists_15 hp1 hp2 hp3 hp4
  · exact exists_16 hp1 hp2 hp3 hp4
  · exact exists_17 hp1 hp2 hp3 hp4
  · exact exists_18 hp1 hp2 hp3 hp4
  · exact exists_19 hp1 hp2 hp3 hp4
  · exact exists_20 hp1 hp2 hp3 hp4
  · exact exists_21 hp1 hp2 hp3 hp4
  · exact exists_22 hp1 hp2 hp3 hp4
  · exact exists_23 hp1 hp2 hp3 hp4
private theorem exists_block_24_43 (p : ℕ) (hlo : 24 ≤ p) (hhi : p ≤ 43) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_24 hp1 hp2 hp3 hp4
  · exact exists_25 hp1 hp2 hp3 hp4
  · exact exists_26 hp1 hp2 hp3 hp4
  · exact exists_27 hp1 hp2 hp3 hp4
  · exact exists_28 hp1 hp2 hp3 hp4
  · exact exists_29 hp1 hp2 hp3 hp4
  · exact exists_30 hp1 hp2 hp3 hp4
  · exact exists_31 hp1 hp2 hp3 hp4
  · exact exists_32 hp1 hp2 hp3 hp4
  · exact exists_33 hp1 hp2 hp3 hp4
  · exact exists_34 hp1 hp2 hp3 hp4
  · exact exists_35 hp1 hp2 hp3 hp4
  · exact exists_36 hp1 hp2 hp3 hp4
  · exact exists_37 hp1 hp2 hp3 hp4
  · exact exists_38 hp1 hp2 hp3 hp4
  · exact exists_39 hp1 hp2 hp3 hp4
  · exact exists_40 hp1 hp2 hp3 hp4
  · exact exists_41 hp1 hp2 hp3 hp4
  · exact exists_42 hp1 hp2 hp3 hp4
  · exact exists_43 hp1 hp2 hp3 hp4
private theorem exists_block_44_63 (p : ℕ) (hlo : 44 ≤ p) (hhi : p ≤ 63) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_44 hp1 hp2 hp3 hp4
  · exact exists_45 hp1 hp2 hp3 hp4
  · exact exists_46 hp1 hp2 hp3 hp4
  · exact exists_47 hp1 hp2 hp3 hp4
  · exact exists_48 hp1 hp2 hp3 hp4
  · exact exists_49 hp1 hp2 hp3 hp4
  · exact exists_50 hp1 hp2 hp3 hp4
  · exact exists_51 hp1 hp2 hp3 hp4
  · exact exists_52 hp1 hp2 hp3 hp4
  · exact exists_53 hp1 hp2 hp3 hp4
  · exact exists_54 hp1 hp2 hp3 hp4
  · exact exists_55 hp1 hp2 hp3 hp4
  · exact exists_56 hp1 hp2 hp3 hp4
  · exact exists_57 hp1 hp2 hp3 hp4
  · exact exists_58 hp1 hp2 hp3 hp4
  · exact exists_59 hp1 hp2 hp3 hp4
  · exact exists_60 hp1 hp2 hp3 hp4
  · exact exists_61 hp1 hp2 hp3 hp4
  · exact exists_62 hp1 hp2 hp3 hp4
  · exact exists_63 hp1 hp2 hp3 hp4
private theorem exists_block_64_83 (p : ℕ) (hlo : 64 ≤ p) (hhi : p ≤ 83) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_64 hp1 hp2 hp3 hp4
  · exact exists_65 hp1 hp2 hp3 hp4
  · exact exists_66 hp1 hp2 hp3 hp4
  · exact exists_67 hp1 hp2 hp3 hp4
  · exact exists_68 hp1 hp2 hp3 hp4
  · exact exists_69 hp1 hp2 hp3 hp4
  · exact exists_70 hp1 hp2 hp3 hp4
  · exact exists_71 hp1 hp2 hp3 hp4
  · exact exists_72 hp1 hp2 hp3 hp4
  · exact exists_73 hp1 hp2 hp3 hp4
  · exact exists_74 hp1 hp2 hp3 hp4
  · exact exists_75 hp1 hp2 hp3 hp4
  · exact exists_76 hp1 hp2 hp3 hp4
  · exact exists_77 hp1 hp2 hp3 hp4
  · exact exists_78 hp1 hp2 hp3 hp4
  · exact exists_79 hp1 hp2 hp3 hp4
  · exact exists_80 hp1 hp2 hp3 hp4
  · exact exists_81 hp1 hp2 hp3 hp4
  · exact exists_82 hp1 hp2 hp3 hp4
  · exact exists_83 hp1 hp2 hp3 hp4
private theorem exists_block_84_103 (p : ℕ) (hlo : 84 ≤ p) (hhi : p ≤ 103) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_84 hp1 hp2 hp3 hp4
  · exact exists_85 hp1 hp2 hp3 hp4
  · exact exists_86 hp1 hp2 hp3 hp4
  · exact exists_87 hp1 hp2 hp3 hp4
  · exact exists_88 hp1 hp2 hp3 hp4
  · exact exists_89 hp1 hp2 hp3 hp4
  · exact exists_90 hp1 hp2 hp3 hp4
  · exact exists_91 hp1 hp2 hp3 hp4
  · exact exists_92 hp1 hp2 hp3 hp4
  · exact exists_93 hp1 hp2 hp3 hp4
  · exact exists_94 hp1 hp2 hp3 hp4
  · exact exists_95 hp1 hp2 hp3 hp4
  · exact exists_96 hp1 hp2 hp3 hp4
  · exact exists_97 hp1 hp2 hp3 hp4
  · exact exists_98 hp1 hp2 hp3 hp4
  · exact exists_99 hp1 hp2 hp3 hp4
  · exact exists_100 hp1 hp2 hp3 hp4
  · exact exists_101 hp1 hp2 hp3 hp4
  · exact exists_102 hp1 hp2 hp3 hp4
  · exact exists_103 hp1 hp2 hp3 hp4
private theorem exists_block_104_123 (p : ℕ) (hlo : 104 ≤ p) (hhi : p ≤ 123) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_104 hp1 hp2 hp3 hp4
  · exact exists_105 hp1 hp2 hp3 hp4
  · exact exists_106 hp1 hp2 hp3 hp4
  · exact exists_107 hp1 hp2 hp3 hp4
  · exact exists_108 hp1 hp2 hp3 hp4
  · exact exists_109 hp1 hp2 hp3 hp4
  · exact exists_110 hp1 hp2 hp3 hp4
  · exact exists_111 hp1 hp2 hp3 hp4
  · exact exists_112 hp1 hp2 hp3 hp4
  · exact exists_113 hp1 hp2 hp3 hp4
  · exact exists_114 hp1 hp2 hp3 hp4
  · exact exists_115 hp1 hp2 hp3 hp4
  · exact exists_116 hp1 hp2 hp3 hp4
  · exact exists_117 hp1 hp2 hp3 hp4
  · exact exists_118 hp1 hp2 hp3 hp4
  · exact exists_119 hp1 hp2 hp3 hp4
  · exact exists_120 hp1 hp2 hp3 hp4
  · exact exists_121 hp1 hp2 hp3 hp4
  · exact exists_122 hp1 hp2 hp3 hp4
  · exact exists_123 hp1 hp2 hp3 hp4
private theorem exists_block_124_143 (p : ℕ) (hlo : 124 ≤ p) (hhi : p ≤ 143) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_124 hp1 hp2 hp3 hp4
  · exact exists_125 hp1 hp2 hp3 hp4
  · exact exists_126 hp1 hp2 hp3 hp4
  · exact exists_127 hp1 hp2 hp3 hp4
  · exact exists_128 hp1 hp2 hp3 hp4
  · exact exists_129 hp1 hp2 hp3 hp4
  · exact exists_130 hp1 hp2 hp3 hp4
  · exact exists_131 hp1 hp2 hp3 hp4
  · exact exists_132 hp1 hp2 hp3 hp4
  · exact exists_133 hp1 hp2 hp3 hp4
  · exact exists_134 hp1 hp2 hp3 hp4
  · exact exists_135 hp1 hp2 hp3 hp4
  · exact exists_136 hp1 hp2 hp3 hp4
  · exact exists_137 hp1 hp2 hp3 hp4
  · exact exists_138 hp1 hp2 hp3 hp4
  · exact exists_139 hp1 hp2 hp3 hp4
  · exact exists_140 hp1 hp2 hp3 hp4
  · exact exists_141 hp1 hp2 hp3 hp4
  · exact exists_142 hp1 hp2 hp3 hp4
  · exact exists_143 hp1 hp2 hp3 hp4
private theorem exists_block_144_163 (p : ℕ) (hlo : 144 ≤ p) (hhi : p ≤ 163) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_144 hp1 hp2 hp3 hp4
  · exact exists_145 hp1 hp2 hp3 hp4
  · exact exists_146 hp1 hp2 hp3 hp4
  · exact exists_147 hp1 hp2 hp3 hp4
  · exact exists_148 hp1 hp2 hp3 hp4
  · exact exists_149 hp1 hp2 hp3 hp4
  · exact exists_150 hp1 hp2 hp3 hp4
  · exact exists_151 hp1 hp2 hp3 hp4
  · exact exists_152 hp1 hp2 hp3 hp4
  · exact exists_153 hp1 hp2 hp3 hp4
  · exact exists_154 hp1 hp2 hp3 hp4
  · exact exists_155 hp1 hp2 hp3 hp4
  · exact exists_156 hp1 hp2 hp3 hp4
  · exact exists_157 hp1 hp2 hp3 hp4
  · exact exists_158 hp1 hp2 hp3 hp4
  · exact exists_159 hp1 hp2 hp3 hp4
  · exact exists_160 hp1 hp2 hp3 hp4
  · exact exists_161 hp1 hp2 hp3 hp4
  · exact exists_162 hp1 hp2 hp3 hp4
  · exact exists_163 hp1 hp2 hp3 hp4
private theorem exists_block_164_183 (p : ℕ) (hlo : 164 ≤ p) (hhi : p ≤ 183) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_164 hp1 hp2 hp3 hp4
  · exact exists_165 hp1 hp2 hp3 hp4
  · exact exists_166 hp1 hp2 hp3 hp4
  · exact exists_167 hp1 hp2 hp3 hp4
  · exact exists_168 hp1 hp2 hp3 hp4
  · exact exists_169 hp1 hp2 hp3 hp4
  · exact exists_170 hp1 hp2 hp3 hp4
  · exact exists_171 hp1 hp2 hp3 hp4
  · exact exists_172 hp1 hp2 hp3 hp4
  · exact exists_173 hp1 hp2 hp3 hp4
  · exact exists_174 hp1 hp2 hp3 hp4
  · exact exists_175 hp1 hp2 hp3 hp4
  · exact exists_176 hp1 hp2 hp3 hp4
  · exact exists_177 hp1 hp2 hp3 hp4
  · exact exists_178 hp1 hp2 hp3 hp4
  · exact exists_179 hp1 hp2 hp3 hp4
  · exact exists_180 hp1 hp2 hp3 hp4
  · exact exists_181 hp1 hp2 hp3 hp4
  · exact exists_182 hp1 hp2 hp3 hp4
  · exact exists_183 hp1 hp2 hp3 hp4
private theorem exists_block_184_203 (p : ℕ) (hlo : 184 ≤ p) (hhi : p ≤ 203) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_184 hp1 hp2 hp3 hp4
  · exact exists_185 hp1 hp2 hp3 hp4
  · exact exists_186 hp1 hp2 hp3 hp4
  · exact exists_187 hp1 hp2 hp3 hp4
  · exact exists_188 hp1 hp2 hp3 hp4
  · exact exists_189 hp1 hp2 hp3 hp4
  · exact exists_190 hp1 hp2 hp3 hp4
  · exact exists_191 hp1 hp2 hp3 hp4
  · exact exists_192 hp1 hp2 hp3 hp4
  · exact exists_193 hp1 hp2 hp3 hp4
  · exact exists_194 hp1 hp2 hp3 hp4
  · exact exists_195 hp1 hp2 hp3 hp4
  · exact exists_196 hp1 hp2 hp3 hp4
  · exact exists_197 hp1 hp2 hp3 hp4
  · exact exists_198 hp1 hp2 hp3 hp4
  · exact exists_199 hp1 hp2 hp3 hp4
  · exact exists_200 hp1 hp2 hp3 hp4
  · exact exists_201 hp1 hp2 hp3 hp4
  · exact exists_202 hp1 hp2 hp3 hp4
  · exact exists_203 hp1 hp2 hp3 hp4
private theorem exists_block_204_223 (p : ℕ) (hlo : 204 ≤ p) (hhi : p ≤ 223) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_204 hp1 hp2 hp3 hp4
  · exact exists_205 hp1 hp2 hp3 hp4
  · exact exists_206 hp1 hp2 hp3 hp4
  · exact exists_207 hp1 hp2 hp3 hp4
  · exact exists_208 hp1 hp2 hp3 hp4
  · exact exists_209 hp1 hp2 hp3 hp4
  · exact exists_210 hp1 hp2 hp3 hp4
  · exact exists_211 hp1 hp2 hp3 hp4
  · exact exists_212 hp1 hp2 hp3 hp4
  · exact exists_213 hp1 hp2 hp3 hp4
  · exact exists_214 hp1 hp2 hp3 hp4
  · exact exists_215 hp1 hp2 hp3 hp4
  · exact exists_216 hp1 hp2 hp3 hp4
  · exact exists_217 hp1 hp2 hp3 hp4
  · exact exists_218 hp1 hp2 hp3 hp4
  · exact exists_219 hp1 hp2 hp3 hp4
  · exact exists_220 hp1 hp2 hp3 hp4
  · exact exists_221 hp1 hp2 hp3 hp4
  · exact exists_222 hp1 hp2 hp3 hp4
  · exact exists_223 hp1 hp2 hp3 hp4
private theorem exists_block_224_243 (p : ℕ) (hlo : 224 ≤ p) (hhi : p ≤ 243) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_224 hp1 hp2 hp3 hp4
  · exact exists_225 hp1 hp2 hp3 hp4
  · exact exists_226 hp1 hp2 hp3 hp4
  · exact exists_227 hp1 hp2 hp3 hp4
  · exact exists_228 hp1 hp2 hp3 hp4
  · exact exists_229 hp1 hp2 hp3 hp4
  · exact exists_230 hp1 hp2 hp3 hp4
  · exact exists_231 hp1 hp2 hp3 hp4
  · exact exists_232 hp1 hp2 hp3 hp4
  · exact exists_233 hp1 hp2 hp3 hp4
  · exact exists_234 hp1 hp2 hp3 hp4
  · exact exists_235 hp1 hp2 hp3 hp4
  · exact exists_236 hp1 hp2 hp3 hp4
  · exact exists_237 hp1 hp2 hp3 hp4
  · exact exists_238 hp1 hp2 hp3 hp4
  · exact exists_239 hp1 hp2 hp3 hp4
  · exact exists_240 hp1 hp2 hp3 hp4
  · exact exists_241 hp1 hp2 hp3 hp4
  · exact exists_242 hp1 hp2 hp3 hp4
  · exact exists_243 hp1 hp2 hp3 hp4
private theorem exists_block_244_263 (p : ℕ) (hlo : 244 ≤ p) (hhi : p ≤ 263) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_244 hp1 hp2 hp3 hp4
  · exact exists_245 hp1 hp2 hp3 hp4
  · exact exists_246 hp1 hp2 hp3 hp4
  · exact exists_247 hp1 hp2 hp3 hp4
  · exact exists_248 hp1 hp2 hp3 hp4
  · exact exists_249 hp1 hp2 hp3 hp4
  · exact exists_250 hp1 hp2 hp3 hp4
  · exact exists_251 hp1 hp2 hp3 hp4
  · exact exists_252 hp1 hp2 hp3 hp4
  · exact exists_253 hp1 hp2 hp3 hp4
  · exact exists_254 hp1 hp2 hp3 hp4
  · exact exists_255 hp1 hp2 hp3 hp4
  · exact exists_256 hp1 hp2 hp3 hp4
  · exact exists_257 hp1 hp2 hp3 hp4
  · exact exists_258 hp1 hp2 hp3 hp4
  · exact exists_259 hp1 hp2 hp3 hp4
  · exact exists_260 hp1 hp2 hp3 hp4
  · exact exists_261 hp1 hp2 hp3 hp4
  · exact exists_262 hp1 hp2 hp3 hp4
  · exact exists_263 hp1 hp2 hp3 hp4
private theorem exists_block_264_283 (p : ℕ) (hlo : 264 ≤ p) (hhi : p ≤ 283) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_264 hp1 hp2 hp3 hp4
  · exact exists_265 hp1 hp2 hp3 hp4
  · exact exists_266 hp1 hp2 hp3 hp4
  · exact exists_267 hp1 hp2 hp3 hp4
  · exact exists_268 hp1 hp2 hp3 hp4
  · exact exists_269 hp1 hp2 hp3 hp4
  · exact exists_270 hp1 hp2 hp3 hp4
  · exact exists_271 hp1 hp2 hp3 hp4
  · exact exists_272 hp1 hp2 hp3 hp4
  · exact exists_273 hp1 hp2 hp3 hp4
  · exact exists_274 hp1 hp2 hp3 hp4
  · exact exists_275 hp1 hp2 hp3 hp4
  · exact exists_276 hp1 hp2 hp3 hp4
  · exact exists_277 hp1 hp2 hp3 hp4
  · exact exists_278 hp1 hp2 hp3 hp4
  · exact exists_279 hp1 hp2 hp3 hp4
  · exact exists_280 hp1 hp2 hp3 hp4
  · exact exists_281 hp1 hp2 hp3 hp4
  · exact exists_282 hp1 hp2 hp3 hp4
  · exact exists_283 hp1 hp2 hp3 hp4
private theorem exists_block_284_303 (p : ℕ) (hlo : 284 ≤ p) (hhi : p ≤ 303) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_284 hp1 hp2 hp3 hp4
  · exact exists_285 hp1 hp2 hp3 hp4
  · exact exists_286 hp1 hp2 hp3 hp4
  · exact exists_287 hp1 hp2 hp3 hp4
  · exact exists_288 hp1 hp2 hp3 hp4
  · exact exists_289 hp1 hp2 hp3 hp4
  · exact exists_290 hp1 hp2 hp3 hp4
  · exact exists_291 hp1 hp2 hp3 hp4
  · exact exists_292 hp1 hp2 hp3 hp4
  · exact exists_293 hp1 hp2 hp3 hp4
  · exact exists_294 hp1 hp2 hp3 hp4
  · exact exists_295 hp1 hp2 hp3 hp4
  · exact exists_296 hp1 hp2 hp3 hp4
  · exact exists_297 hp1 hp2 hp3 hp4
  · exact exists_298 hp1 hp2 hp3 hp4
  · exact exists_299 hp1 hp2 hp3 hp4
  · exact exists_300 hp1 hp2 hp3 hp4
  · exact exists_301 hp1 hp2 hp3 hp4
  · exact exists_302 hp1 hp2 hp3 hp4
  · exact exists_303 hp1 hp2 hp3 hp4
private theorem exists_block_304_323 (p : ℕ) (hlo : 304 ≤ p) (hhi : p ≤ 323) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_304 hp1 hp2 hp3 hp4
  · exact exists_305 hp1 hp2 hp3 hp4
  · exact exists_306 hp1 hp2 hp3 hp4
  · exact exists_307 hp1 hp2 hp3 hp4
  · exact exists_308 hp1 hp2 hp3 hp4
  · exact exists_309 hp1 hp2 hp3 hp4
  · exact exists_310 hp1 hp2 hp3 hp4
  · exact exists_311 hp1 hp2 hp3 hp4
  · exact exists_312 hp1 hp2 hp3 hp4
  · exact exists_313 hp1 hp2 hp3 hp4
  · exact exists_314 hp1 hp2 hp3 hp4
  · exact exists_315 hp1 hp2 hp3 hp4
  · exact exists_316 hp1 hp2 hp3 hp4
  · exact exists_317 hp1 hp2 hp3 hp4
  · exact exists_318 hp1 hp2 hp3 hp4
  · exact exists_319 hp1 hp2 hp3 hp4
  · exact exists_320 hp1 hp2 hp3 hp4
  · exact exists_321 hp1 hp2 hp3 hp4
  · exact exists_322 hp1 hp2 hp3 hp4
  · exact exists_323 hp1 hp2 hp3 hp4
private theorem exists_block_324_343 (p : ℕ) (hlo : 324 ≤ p) (hhi : p ≤ 343) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_324 hp1 hp2 hp3 hp4
  · exact exists_325 hp1 hp2 hp3 hp4
  · exact exists_326 hp1 hp2 hp3 hp4
  · exact exists_327 hp1 hp2 hp3 hp4
  · exact exists_328 hp1 hp2 hp3 hp4
  · exact exists_329 hp1 hp2 hp3 hp4
  · exact exists_330 hp1 hp2 hp3 hp4
  · exact exists_331 hp1 hp2 hp3 hp4
  · exact exists_332 hp1 hp2 hp3 hp4
  · exact exists_333 hp1 hp2 hp3 hp4
  · exact exists_334 hp1 hp2 hp3 hp4
  · exact exists_335 hp1 hp2 hp3 hp4
  · exact exists_336 hp1 hp2 hp3 hp4
  · exact exists_337 hp1 hp2 hp3 hp4
  · exact exists_338 hp1 hp2 hp3 hp4
  · exact exists_339 hp1 hp2 hp3 hp4
  · exact exists_340 hp1 hp2 hp3 hp4
  · exact exists_341 hp1 hp2 hp3 hp4
  · exact exists_342 hp1 hp2 hp3 hp4
  · exact exists_343 hp1 hp2 hp3 hp4
private theorem exists_block_344_363 (p : ℕ) (hlo : 344 ≤ p) (hhi : p ≤ 363) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_344 hp1 hp2 hp3 hp4
  · exact exists_345 hp1 hp2 hp3 hp4
  · exact exists_346 hp1 hp2 hp3 hp4
  · exact exists_347 hp1 hp2 hp3 hp4
  · exact exists_348 hp1 hp2 hp3 hp4
  · exact exists_349 hp1 hp2 hp3 hp4
  · exact exists_350 hp1 hp2 hp3 hp4
  · exact exists_351 hp1 hp2 hp3 hp4
  · exact exists_352 hp1 hp2 hp3 hp4
  · exact exists_353 hp1 hp2 hp3 hp4
  · exact exists_354 hp1 hp2 hp3 hp4
  · exact exists_355 hp1 hp2 hp3 hp4
  · exact exists_356 hp1 hp2 hp3 hp4
  · exact exists_357 hp1 hp2 hp3 hp4
  · exact exists_358 hp1 hp2 hp3 hp4
  · exact exists_359 hp1 hp2 hp3 hp4
  · exact exists_360 hp1 hp2 hp3 hp4
  · exact exists_361 hp1 hp2 hp3 hp4
  · exact exists_362 hp1 hp2 hp3 hp4
  · exact exists_363 hp1 hp2 hp3 hp4
private theorem exists_block_364_383 (p : ℕ) (hlo : 364 ≤ p) (hhi : p ≤ 383) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_364 hp1 hp2 hp3 hp4
  · exact exists_365 hp1 hp2 hp3 hp4
  · exact exists_366 hp1 hp2 hp3 hp4
  · exact exists_367 hp1 hp2 hp3 hp4
  · exact exists_368 hp1 hp2 hp3 hp4
  · exact exists_369 hp1 hp2 hp3 hp4
  · exact exists_370 hp1 hp2 hp3 hp4
  · exact exists_371 hp1 hp2 hp3 hp4
  · exact exists_372 hp1 hp2 hp3 hp4
  · exact exists_373 hp1 hp2 hp3 hp4
  · exact exists_374 hp1 hp2 hp3 hp4
  · exact exists_375 hp1 hp2 hp3 hp4
  · exact exists_376 hp1 hp2 hp3 hp4
  · exact exists_377 hp1 hp2 hp3 hp4
  · exact exists_378 hp1 hp2 hp3 hp4
  · exact exists_379 hp1 hp2 hp3 hp4
  · exact exists_380 hp1 hp2 hp3 hp4
  · exact exists_381 hp1 hp2 hp3 hp4
  · exact exists_382 hp1 hp2 hp3 hp4
  · exact exists_383 hp1 hp2 hp3 hp4
private theorem exists_block_384_400 (p : ℕ) (hlo : 384 ≤ p) (hhi : p ≤ 400) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_384 hp1 hp2 hp3 hp4
  · exact exists_385 hp1 hp2 hp3 hp4
  · exact exists_386 hp1 hp2 hp3 hp4
  · exact exists_387 hp1 hp2 hp3 hp4
  · exact exists_388 hp1 hp2 hp3 hp4
  · exact exists_389 hp1 hp2 hp3 hp4
  · exact exists_390 hp1 hp2 hp3 hp4
  · exact exists_391 hp1 hp2 hp3 hp4
  · exact exists_392 hp1 hp2 hp3 hp4
  · exact exists_393 hp1 hp2 hp3 hp4
  · exact exists_394 hp1 hp2 hp3 hp4
  · exact exists_395 hp1 hp2 hp3 hp4
  · exact exists_396 hp1 hp2 hp3 hp4
  · exact exists_397 hp1 hp2 hp3 hp4
  · exact exists_398 hp1 hp2 hp3 hp4
  · exact exists_399 hp1 hp2 hp3 hp4
  · exact exists_400 hp1 hp2 hp3 hp4

private theorem exists_of_range (p : ℕ) (hlo : 4 ≤ p) (hN : p ≤ 400) (hp1 : p.Prime) (hp2 : (2 * p + 1).Prime) (hp3 : (4 * p + 3).Prime) (hp4 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  rcases Nat.lt_or_ge p 24 with h24 | h24
  · exact exists_block_4_23 p hlo (Nat.lt_succ_iff.mp h24) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 44 with h44 | h44
  · exact exists_block_24_43 p h24 (Nat.lt_succ_iff.mp h44) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 64 with h64 | h64
  · exact exists_block_44_63 p h44 (Nat.lt_succ_iff.mp h64) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 84 with h84 | h84
  · exact exists_block_64_83 p h64 (Nat.lt_succ_iff.mp h84) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 104 with h104 | h104
  · exact exists_block_84_103 p h84 (Nat.lt_succ_iff.mp h104) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 124 with h124 | h124
  · exact exists_block_104_123 p h104 (Nat.lt_succ_iff.mp h124) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 144 with h144 | h144
  · exact exists_block_124_143 p h124 (Nat.lt_succ_iff.mp h144) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 164 with h164 | h164
  · exact exists_block_144_163 p h144 (Nat.lt_succ_iff.mp h164) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 184 with h184 | h184
  · exact exists_block_164_183 p h164 (Nat.lt_succ_iff.mp h184) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 204 with h204 | h204
  · exact exists_block_184_203 p h184 (Nat.lt_succ_iff.mp h204) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 224 with h224 | h224
  · exact exists_block_204_223 p h204 (Nat.lt_succ_iff.mp h224) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 244 with h244 | h244
  · exact exists_block_224_243 p h224 (Nat.lt_succ_iff.mp h244) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 264 with h264 | h264
  · exact exists_block_244_263 p h244 (Nat.lt_succ_iff.mp h264) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 284 with h284 | h284
  · exact exists_block_264_283 p h264 (Nat.lt_succ_iff.mp h284) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 304 with h304 | h304
  · exact exists_block_284_303 p h284 (Nat.lt_succ_iff.mp h304) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 324 with h324 | h324
  · exact exists_block_304_323 p h304 (Nat.lt_succ_iff.mp h324) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 344 with h344 | h344
  · exact exists_block_324_343 p h324 (Nat.lt_succ_iff.mp h344) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 364 with h364 | h364
  · exact exists_block_344_363 p h344 (Nat.lt_succ_iff.mp h364) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge p 384 with h384 | h384
  · exact exists_block_364_383 p h364 (Nat.lt_succ_iff.mp h384) hp1 hp2 hp3 hp4
  exact exists_block_384_400 p h384 hN hp1 hp2 hp3 hp4

def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p ≤ 400 → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 400 < p → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

theorem H1_holds : H1 := by
  intro p hlo hhi hp1 hp2 hp3 hp4
  exact exists_of_range p (Nat.succ_le_of_lt hlo) hhi hp1 hp2 hp3 hp4

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h hp1 hp2 hp3 hp4
  · exact h1 p hlo h hp1 hp2 hp3 hp4

end OMA.R_oeis_a391269_R1_H2_R1_H1_R1
