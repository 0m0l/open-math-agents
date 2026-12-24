import OMAReductions.R_oeis_a392329_R1
import Mathlib

/-
  Explicit trajectory witnesses for 1 ≤ x ≤ 250 of H2 of oeis-a392329.R1.
  The leftover is the same statement for x > 250.
-/

namespace OMA.R_oeis_a392329_R1_H2_R1

open OMA.S_oeis_a392329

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

private theorem exists_1 (hm : (6 * 1 + 1) % 5 = 0) (hp : ((6 * 1 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 1 = 13 ∨ g^[k] 1 = 47 :=
  by omega
private theorem exists_2 (hm : (6 * 2 + 1) % 5 = 0) (hp : ((6 * 2 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 2 = 13 ∨ g^[k] 2 = 47 :=
  by omega
private theorem exists_3 (hm : (6 * 3 + 1) % 5 = 0) (hp : ((6 * 3 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 3 = 13 ∨ g^[k] 3 = 47 :=
  by omega
private theorem exists_4 (hm : (6 * 4 + 1) % 5 = 0) (hp : ((6 * 4 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 4 = 13 ∨ g^[k] 4 = 47 := by
  have h1 : g 4 = 5 := gpf_eq 25 5 [5, 5] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 5 = 31 := gpf_eq 31 31 [31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨7, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_zero_apply]
  omega
private theorem exists_5 (hm : (6 * 5 + 1) % 5 = 0) (hp : ((6 * 5 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 5 = 13 ∨ g^[k] 5 = 47 :=
  by omega
private theorem exists_6 (hm : (6 * 6 + 1) % 5 = 0) (hp : ((6 * 6 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 6 = 13 ∨ g^[k] 6 = 47 :=
  by omega
private theorem exists_7 (hm : (6 * 7 + 1) % 5 = 0) (hp : ((6 * 7 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 7 = 13 ∨ g^[k] 7 = 47 :=
  by omega
private theorem exists_8 (hm : (6 * 8 + 1) % 5 = 0) (hp : ((6 * 8 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 8 = 13 ∨ g^[k] 8 = 47 :=
  by omega
private theorem exists_9 (hm : (6 * 9 + 1) % 5 = 0) (hp : ((6 * 9 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 9 = 13 ∨ g^[k] 9 = 47 := by
  have h1 : g 9 = 11 := gpf_eq 55 11 [5, 11] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 11 = 67 := gpf_eq 67 67 [67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨8, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_zero_apply]
  omega
private theorem exists_10 (hm : (6 * 10 + 1) % 5 = 0) (hp : ((6 * 10 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 10 = 13 ∨ g^[k] 10 = 47 :=
  by omega
private theorem exists_11 (hm : (6 * 11 + 1) % 5 = 0) (hp : ((6 * 11 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 11 = 13 ∨ g^[k] 11 = 47 :=
  by omega
private theorem exists_12 (hm : (6 * 12 + 1) % 5 = 0) (hp : ((6 * 12 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 12 = 13 ∨ g^[k] 12 = 47 :=
  by omega
private theorem exists_13 (hm : (6 * 13 + 1) % 5 = 0) (hp : ((6 * 13 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 13 = 13 ∨ g^[k] 13 = 47 :=
  by omega
private theorem exists_14 (hm : (6 * 14 + 1) % 5 = 0) (hp : ((6 * 14 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 14 = 13 ∨ g^[k] 14 = 47 := by
  have h1 : g 14 = 17 := gpf_eq 85 17 [5, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨5, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_zero_apply]
  omega
private theorem exists_15 (hm : (6 * 15 + 1) % 5 = 0) (hp : ((6 * 15 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 15 = 13 ∨ g^[k] 15 = 47 :=
  by omega
private theorem exists_16 (hm : (6 * 16 + 1) % 5 = 0) (hp : ((6 * 16 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 16 = 13 ∨ g^[k] 16 = 47 :=
  by omega
private theorem exists_17 (hm : (6 * 17 + 1) % 5 = 0) (hp : ((6 * 17 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 17 = 13 ∨ g^[k] 17 = 47 :=
  by omega
private theorem exists_18 (hm : (6 * 18 + 1) % 5 = 0) (hp : ((6 * 18 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 18 = 13 ∨ g^[k] 18 = 47 :=
  by omega
private theorem exists_19 (hm : (6 * 19 + 1) % 5 = 0) (hp : ((6 * 19 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 19 = 13 ∨ g^[k] 19 = 47 := by
  have h1 : g 19 = 23 := gpf_eq 115 23 [5, 23] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 23 = 139 := gpf_eq 139 139 [139] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h11 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h12 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h13 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h14 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h15 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h16 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h17 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨17, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_zero_apply]
  omega
private theorem exists_20 (hm : (6 * 20 + 1) % 5 = 0) (hp : ((6 * 20 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 20 = 13 ∨ g^[k] 20 = 47 :=
  by omega
private theorem exists_21 (hm : (6 * 21 + 1) % 5 = 0) (hp : ((6 * 21 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 21 = 13 ∨ g^[k] 21 = 47 :=
  by omega
private theorem exists_22 (hm : (6 * 22 + 1) % 5 = 0) (hp : ((6 * 22 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 22 = 13 ∨ g^[k] 22 = 47 :=
  by omega
private theorem exists_23 (hm : (6 * 23 + 1) % 5 = 0) (hp : ((6 * 23 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 23 = 13 ∨ g^[k] 23 = 47 :=
  by omega
private theorem exists_24 (hm : (6 * 24 + 1) % 5 = 0) (hp : ((6 * 24 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 24 = 13 ∨ g^[k] 24 = 47 := by
  have h1 : g 24 = 29 := gpf_eq 145 29 [5, 29] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 29 = 7 := gpf_eq 175 7 [5, 5, 7] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h3 : g 7 = 43 := gpf_eq 43 43 [43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨9, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_zero_apply]
  omega
private theorem exists_25 (hm : (6 * 25 + 1) % 5 = 0) (hp : ((6 * 25 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 25 = 13 ∨ g^[k] 25 = 47 :=
  by omega
private theorem exists_26 (hm : (6 * 26 + 1) % 5 = 0) (hp : ((6 * 26 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 26 = 13 ∨ g^[k] 26 = 47 :=
  by omega
private theorem exists_27 (hm : (6 * 27 + 1) % 5 = 0) (hp : ((6 * 27 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 27 = 13 ∨ g^[k] 27 = 47 :=
  by omega
private theorem exists_28 (hm : (6 * 28 + 1) % 5 = 0) (hp : ((6 * 28 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 28 = 13 ∨ g^[k] 28 = 47 :=
  by omega
private theorem exists_29 (hm : (6 * 29 + 1) % 5 = 0) (hp : ((6 * 29 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 29 = 13 ∨ g^[k] 29 = 47 :=
  absurd hp (by norm_num)
private theorem exists_30 (hm : (6 * 30 + 1) % 5 = 0) (hp : ((6 * 30 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 30 = 13 ∨ g^[k] 30 = 47 :=
  by omega
private theorem exists_31 (hm : (6 * 31 + 1) % 5 = 0) (hp : ((6 * 31 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 31 = 13 ∨ g^[k] 31 = 47 :=
  by omega
private theorem exists_32 (hm : (6 * 32 + 1) % 5 = 0) (hp : ((6 * 32 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 32 = 13 ∨ g^[k] 32 = 47 :=
  by omega
private theorem exists_33 (hm : (6 * 33 + 1) % 5 = 0) (hp : ((6 * 33 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 33 = 13 ∨ g^[k] 33 = 47 :=
  by omega
private theorem exists_34 (hm : (6 * 34 + 1) % 5 = 0) (hp : ((6 * 34 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 34 = 13 ∨ g^[k] 34 = 47 := by
  have h1 : g 34 = 41 := gpf_eq 205 41 [5, 41] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 41 = 19 := gpf_eq 247 19 [13, 19] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 19 = 23 := gpf_eq 115 23 [5, 23] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 23 = 139 := gpf_eq 139 139 [139] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h13 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h14 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h15 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h16 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h17 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h18 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h19 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨19, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_zero_apply]
  omega
private theorem exists_35 (hm : (6 * 35 + 1) % 5 = 0) (hp : ((6 * 35 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 35 = 13 ∨ g^[k] 35 = 47 :=
  by omega
private theorem exists_36 (hm : (6 * 36 + 1) % 5 = 0) (hp : ((6 * 36 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 36 = 13 ∨ g^[k] 36 = 47 :=
  by omega
private theorem exists_37 (hm : (6 * 37 + 1) % 5 = 0) (hp : ((6 * 37 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 37 = 13 ∨ g^[k] 37 = 47 :=
  by omega
private theorem exists_38 (hm : (6 * 38 + 1) % 5 = 0) (hp : ((6 * 38 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 38 = 13 ∨ g^[k] 38 = 47 :=
  by omega
private theorem exists_39 (hm : (6 * 39 + 1) % 5 = 0) (hp : ((6 * 39 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 39 = 13 ∨ g^[k] 39 = 47 := by
  have h1 : g 39 = 47 := gpf_eq 235 47 [5, 47] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  refine ⟨1, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_zero_apply]
  omega
private theorem exists_40 (hm : (6 * 40 + 1) % 5 = 0) (hp : ((6 * 40 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 40 = 13 ∨ g^[k] 40 = 47 :=
  by omega
private theorem exists_41 (hm : (6 * 41 + 1) % 5 = 0) (hp : ((6 * 41 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 41 = 13 ∨ g^[k] 41 = 47 :=
  by omega
private theorem exists_42 (hm : (6 * 42 + 1) % 5 = 0) (hp : ((6 * 42 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 42 = 13 ∨ g^[k] 42 = 47 :=
  by omega
private theorem exists_43 (hm : (6 * 43 + 1) % 5 = 0) (hp : ((6 * 43 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 43 = 13 ∨ g^[k] 43 = 47 :=
  by omega
private theorem exists_44 (hm : (6 * 44 + 1) % 5 = 0) (hp : ((6 * 44 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 44 = 13 ∨ g^[k] 44 = 47 := by
  have h1 : g 44 = 53 := gpf_eq 265 53 [5, 53] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 53 = 29 := gpf_eq 319 29 [11, 29] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 29 = 7 := gpf_eq 175 7 [5, 5, 7] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h4 : g 7 = 43 := gpf_eq 43 43 [43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨10, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_zero_apply]
  omega
private theorem exists_45 (hm : (6 * 45 + 1) % 5 = 0) (hp : ((6 * 45 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 45 = 13 ∨ g^[k] 45 = 47 :=
  by omega
private theorem exists_46 (hm : (6 * 46 + 1) % 5 = 0) (hp : ((6 * 46 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 46 = 13 ∨ g^[k] 46 = 47 :=
  by omega
private theorem exists_47 (hm : (6 * 47 + 1) % 5 = 0) (hp : ((6 * 47 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 47 = 13 ∨ g^[k] 47 = 47 :=
  by omega
private theorem exists_48 (hm : (6 * 48 + 1) % 5 = 0) (hp : ((6 * 48 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 48 = 13 ∨ g^[k] 48 = 47 :=
  by omega
private theorem exists_49 (hm : (6 * 49 + 1) % 5 = 0) (hp : ((6 * 49 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 49 = 13 ∨ g^[k] 49 = 47 := by
  have h1 : g 49 = 59 := gpf_eq 295 59 [5, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h8 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h9 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h13 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h14 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨14, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_zero_apply]
  omega
private theorem exists_50 (hm : (6 * 50 + 1) % 5 = 0) (hp : ((6 * 50 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 50 = 13 ∨ g^[k] 50 = 47 :=
  by omega
private theorem exists_51 (hm : (6 * 51 + 1) % 5 = 0) (hp : ((6 * 51 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 51 = 13 ∨ g^[k] 51 = 47 :=
  by omega
private theorem exists_52 (hm : (6 * 52 + 1) % 5 = 0) (hp : ((6 * 52 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 52 = 13 ∨ g^[k] 52 = 47 :=
  by omega
private theorem exists_53 (hm : (6 * 53 + 1) % 5 = 0) (hp : ((6 * 53 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 53 = 13 ∨ g^[k] 53 = 47 :=
  by omega
private theorem exists_54 (hm : (6 * 54 + 1) % 5 = 0) (hp : ((6 * 54 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 54 = 13 ∨ g^[k] 54 = 47 :=
  absurd hp (by norm_num)
private theorem exists_55 (hm : (6 * 55 + 1) % 5 = 0) (hp : ((6 * 55 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 55 = 13 ∨ g^[k] 55 = 47 :=
  by omega
private theorem exists_56 (hm : (6 * 56 + 1) % 5 = 0) (hp : ((6 * 56 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 56 = 13 ∨ g^[k] 56 = 47 :=
  by omega
private theorem exists_57 (hm : (6 * 57 + 1) % 5 = 0) (hp : ((6 * 57 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 57 = 13 ∨ g^[k] 57 = 47 :=
  by omega
private theorem exists_58 (hm : (6 * 58 + 1) % 5 = 0) (hp : ((6 * 58 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 58 = 13 ∨ g^[k] 58 = 47 :=
  by omega
private theorem exists_59 (hm : (6 * 59 + 1) % 5 = 0) (hp : ((6 * 59 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 59 = 13 ∨ g^[k] 59 = 47 := by
  have h1 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h7 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h8 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h13 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨13, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_zero_apply]
  omega
private theorem exists_60 (hm : (6 * 60 + 1) % 5 = 0) (hp : ((6 * 60 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 60 = 13 ∨ g^[k] 60 = 47 :=
  by omega
private theorem exists_61 (hm : (6 * 61 + 1) % 5 = 0) (hp : ((6 * 61 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 61 = 13 ∨ g^[k] 61 = 47 :=
  by omega
private theorem exists_62 (hm : (6 * 62 + 1) % 5 = 0) (hp : ((6 * 62 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 62 = 13 ∨ g^[k] 62 = 47 :=
  by omega
private theorem exists_63 (hm : (6 * 63 + 1) % 5 = 0) (hp : ((6 * 63 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 63 = 13 ∨ g^[k] 63 = 47 :=
  by omega
private theorem exists_64 (hm : (6 * 64 + 1) % 5 = 0) (hp : ((6 * 64 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 64 = 13 ∨ g^[k] 64 = 47 :=
  absurd hp (by norm_num)
private theorem exists_65 (hm : (6 * 65 + 1) % 5 = 0) (hp : ((6 * 65 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 65 = 13 ∨ g^[k] 65 = 47 :=
  by omega
private theorem exists_66 (hm : (6 * 66 + 1) % 5 = 0) (hp : ((6 * 66 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 66 = 13 ∨ g^[k] 66 = 47 :=
  by omega
private theorem exists_67 (hm : (6 * 67 + 1) % 5 = 0) (hp : ((6 * 67 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 67 = 13 ∨ g^[k] 67 = 47 :=
  by omega
private theorem exists_68 (hm : (6 * 68 + 1) % 5 = 0) (hp : ((6 * 68 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 68 = 13 ∨ g^[k] 68 = 47 :=
  by omega
private theorem exists_69 (hm : (6 * 69 + 1) % 5 = 0) (hp : ((6 * 69 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 69 = 13 ∨ g^[k] 69 = 47 := by
  have h1 : g 69 = 83 := gpf_eq 415 83 [5, 83] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 83 = 499 := gpf_eq 499 499 [499] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 499 = 599 := gpf_eq 2995 599 [5, 599] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 599 = 719 := gpf_eq 3595 719 [5, 719] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 719 = 863 := gpf_eq 4315 863 [5, 863] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 863 = 5179 := gpf_eq 5179 5179 [5179] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 5179 = 113 := gpf_eq 31075 113 [5, 5, 11, 113] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  have h8 : g 113 = 97 := gpf_eq 679 97 [7, 97] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 97 = 53 := gpf_eq 583 53 [11, 53] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 53 = 29 := gpf_eq 319 29 [11, 29] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 29 = 7 := gpf_eq 175 7 [5, 5, 7] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h12 : g 7 = 43 := gpf_eq 43 43 [43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h13 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h14 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h15 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h16 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h17 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h18 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨18, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_zero_apply]
  omega
private theorem exists_70 (hm : (6 * 70 + 1) % 5 = 0) (hp : ((6 * 70 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 70 = 13 ∨ g^[k] 70 = 47 :=
  by omega
private theorem exists_71 (hm : (6 * 71 + 1) % 5 = 0) (hp : ((6 * 71 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 71 = 13 ∨ g^[k] 71 = 47 :=
  by omega
private theorem exists_72 (hm : (6 * 72 + 1) % 5 = 0) (hp : ((6 * 72 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 72 = 13 ∨ g^[k] 72 = 47 :=
  by omega
private theorem exists_73 (hm : (6 * 73 + 1) % 5 = 0) (hp : ((6 * 73 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 73 = 13 ∨ g^[k] 73 = 47 :=
  by omega
private theorem exists_74 (hm : (6 * 74 + 1) % 5 = 0) (hp : ((6 * 74 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 74 = 13 ∨ g^[k] 74 = 47 := by
  have h1 : g 74 = 89 := gpf_eq 445 89 [5, 89] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 89 = 107 := gpf_eq 535 107 [5, 107] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 107 = 643 := gpf_eq 643 643 [643] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 643 = 227 := gpf_eq 3859 227 [17, 227] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 227 = 47 := gpf_eq 1363 47 [29, 47] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  refine ⟨5, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_zero_apply]
  omega
private theorem exists_75 (hm : (6 * 75 + 1) % 5 = 0) (hp : ((6 * 75 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 75 = 13 ∨ g^[k] 75 = 47 :=
  by omega
private theorem exists_76 (hm : (6 * 76 + 1) % 5 = 0) (hp : ((6 * 76 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 76 = 13 ∨ g^[k] 76 = 47 :=
  by omega
private theorem exists_77 (hm : (6 * 77 + 1) % 5 = 0) (hp : ((6 * 77 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 77 = 13 ∨ g^[k] 77 = 47 :=
  by omega
private theorem exists_78 (hm : (6 * 78 + 1) % 5 = 0) (hp : ((6 * 78 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 78 = 13 ∨ g^[k] 78 = 47 :=
  by omega
private theorem exists_79 (hm : (6 * 79 + 1) % 5 = 0) (hp : ((6 * 79 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 79 = 13 ∨ g^[k] 79 = 47 :=
  absurd hp (by norm_num)
private theorem exists_80 (hm : (6 * 80 + 1) % 5 = 0) (hp : ((6 * 80 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 80 = 13 ∨ g^[k] 80 = 47 :=
  by omega
private theorem exists_81 (hm : (6 * 81 + 1) % 5 = 0) (hp : ((6 * 81 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 81 = 13 ∨ g^[k] 81 = 47 :=
  by omega
private theorem exists_82 (hm : (6 * 82 + 1) % 5 = 0) (hp : ((6 * 82 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 82 = 13 ∨ g^[k] 82 = 47 :=
  by omega
private theorem exists_83 (hm : (6 * 83 + 1) % 5 = 0) (hp : ((6 * 83 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 83 = 13 ∨ g^[k] 83 = 47 :=
  by omega
private theorem exists_84 (hm : (6 * 84 + 1) % 5 = 0) (hp : ((6 * 84 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 84 = 13 ∨ g^[k] 84 = 47 := by
  have h1 : g 84 = 101 := gpf_eq 505 101 [5, 101] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 101 = 607 := gpf_eq 607 607 [607] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 607 = 3643 := gpf_eq 3643 3643 [3643] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 3643 = 21859 := gpf_eq 21859 21859 [21859] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 21859 = 1543 := gpf_eq 131155 1543 [5, 17, 1543] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h6 : g 1543 = 197 := gpf_eq 9259 197 [47, 197] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 197 = 13 := gpf_eq 1183 13 [7, 13, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨7, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_zero_apply]
  omega
private theorem exists_85 (hm : (6 * 85 + 1) % 5 = 0) (hp : ((6 * 85 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 85 = 13 ∨ g^[k] 85 = 47 :=
  by omega
private theorem exists_86 (hm : (6 * 86 + 1) % 5 = 0) (hp : ((6 * 86 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 86 = 13 ∨ g^[k] 86 = 47 :=
  by omega
private theorem exists_87 (hm : (6 * 87 + 1) % 5 = 0) (hp : ((6 * 87 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 87 = 13 ∨ g^[k] 87 = 47 :=
  by omega
private theorem exists_88 (hm : (6 * 88 + 1) % 5 = 0) (hp : ((6 * 88 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 88 = 13 ∨ g^[k] 88 = 47 :=
  by omega
private theorem exists_89 (hm : (6 * 89 + 1) % 5 = 0) (hp : ((6 * 89 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 89 = 13 ∨ g^[k] 89 = 47 := by
  have h1 : g 89 = 107 := gpf_eq 535 107 [5, 107] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 107 = 643 := gpf_eq 643 643 [643] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 643 = 227 := gpf_eq 3859 227 [17, 227] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 227 = 47 := gpf_eq 1363 47 [29, 47] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  refine ⟨4, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]
  omega
private theorem exists_90 (hm : (6 * 90 + 1) % 5 = 0) (hp : ((6 * 90 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 90 = 13 ∨ g^[k] 90 = 47 :=
  by omega
private theorem exists_91 (hm : (6 * 91 + 1) % 5 = 0) (hp : ((6 * 91 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 91 = 13 ∨ g^[k] 91 = 47 :=
  by omega
private theorem exists_92 (hm : (6 * 92 + 1) % 5 = 0) (hp : ((6 * 92 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 92 = 13 ∨ g^[k] 92 = 47 :=
  by omega
private theorem exists_93 (hm : (6 * 93 + 1) % 5 = 0) (hp : ((6 * 93 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 93 = 13 ∨ g^[k] 93 = 47 :=
  by omega
private theorem exists_94 (hm : (6 * 94 + 1) % 5 = 0) (hp : ((6 * 94 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 94 = 13 ∨ g^[k] 94 = 47 := by
  have h1 : g 94 = 113 := gpf_eq 565 113 [5, 113] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 113 = 97 := gpf_eq 679 97 [7, 97] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 97 = 53 := gpf_eq 583 53 [11, 53] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 53 = 29 := gpf_eq 319 29 [11, 29] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 29 = 7 := gpf_eq 175 7 [5, 5, 7] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h6 : g 7 = 43 := gpf_eq 43 43 [43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h12 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨12, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_zero_apply]
  omega
private theorem exists_95 (hm : (6 * 95 + 1) % 5 = 0) (hp : ((6 * 95 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 95 = 13 ∨ g^[k] 95 = 47 :=
  by omega
private theorem exists_96 (hm : (6 * 96 + 1) % 5 = 0) (hp : ((6 * 96 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 96 = 13 ∨ g^[k] 96 = 47 :=
  by omega
private theorem exists_97 (hm : (6 * 97 + 1) % 5 = 0) (hp : ((6 * 97 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 97 = 13 ∨ g^[k] 97 = 47 :=
  by omega
private theorem exists_98 (hm : (6 * 98 + 1) % 5 = 0) (hp : ((6 * 98 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 98 = 13 ∨ g^[k] 98 = 47 :=
  by omega
private theorem exists_99 (hm : (6 * 99 + 1) % 5 = 0) (hp : ((6 * 99 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 99 = 13 ∨ g^[k] 99 = 47 :=
  absurd hp (by norm_num)
private theorem exists_100 (hm : (6 * 100 + 1) % 5 = 0) (hp : ((6 * 100 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 100 = 13 ∨ g^[k] 100 = 47 :=
  by omega
private theorem exists_101 (hm : (6 * 101 + 1) % 5 = 0) (hp : ((6 * 101 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 101 = 13 ∨ g^[k] 101 = 47 :=
  by omega
private theorem exists_102 (hm : (6 * 102 + 1) % 5 = 0) (hp : ((6 * 102 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 102 = 13 ∨ g^[k] 102 = 47 :=
  by omega
private theorem exists_103 (hm : (6 * 103 + 1) % 5 = 0) (hp : ((6 * 103 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 103 = 13 ∨ g^[k] 103 = 47 :=
  by omega
private theorem exists_104 (hm : (6 * 104 + 1) % 5 = 0) (hp : ((6 * 104 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 104 = 13 ∨ g^[k] 104 = 47 :=
  absurd hp (by norm_num)
private theorem exists_105 (hm : (6 * 105 + 1) % 5 = 0) (hp : ((6 * 105 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 105 = 13 ∨ g^[k] 105 = 47 :=
  by omega
private theorem exists_106 (hm : (6 * 106 + 1) % 5 = 0) (hp : ((6 * 106 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 106 = 13 ∨ g^[k] 106 = 47 :=
  by omega
private theorem exists_107 (hm : (6 * 107 + 1) % 5 = 0) (hp : ((6 * 107 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 107 = 13 ∨ g^[k] 107 = 47 :=
  by omega
private theorem exists_108 (hm : (6 * 108 + 1) % 5 = 0) (hp : ((6 * 108 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 108 = 13 ∨ g^[k] 108 = 47 :=
  by omega
private theorem exists_109 (hm : (6 * 109 + 1) % 5 = 0) (hp : ((6 * 109 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 109 = 13 ∨ g^[k] 109 = 47 := by
  have h1 : g 109 = 131 := gpf_eq 655 131 [5, 131] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 131 = 787 := gpf_eq 787 787 [787] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 787 = 4723 := gpf_eq 4723 4723 [4723] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 4723 = 1667 := gpf_eq 28339 1667 [17, 1667] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 1667 = 1429 := gpf_eq 10003 1429 [7, 1429] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 1429 = 7 := gpf_eq 8575 7 [5, 5, 7, 7, 7] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide) (by decide)
  have h7 : g 7 = 43 := gpf_eq 43 43 [43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h13 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨13, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_zero_apply]
  omega
private theorem exists_110 (hm : (6 * 110 + 1) % 5 = 0) (hp : ((6 * 110 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 110 = 13 ∨ g^[k] 110 = 47 :=
  by omega
private theorem exists_111 (hm : (6 * 111 + 1) % 5 = 0) (hp : ((6 * 111 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 111 = 13 ∨ g^[k] 111 = 47 :=
  by omega
private theorem exists_112 (hm : (6 * 112 + 1) % 5 = 0) (hp : ((6 * 112 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 112 = 13 ∨ g^[k] 112 = 47 :=
  by omega
private theorem exists_113 (hm : (6 * 113 + 1) % 5 = 0) (hp : ((6 * 113 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 113 = 13 ∨ g^[k] 113 = 47 :=
  by omega
private theorem exists_114 (hm : (6 * 114 + 1) % 5 = 0) (hp : ((6 * 114 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 114 = 13 ∨ g^[k] 114 = 47 := by
  have h1 : g 114 = 137 := gpf_eq 685 137 [5, 137] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 137 = 823 := gpf_eq 823 823 [823] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 823 = 449 := gpf_eq 4939 449 [11, 449] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 449 = 11 := gpf_eq 2695 11 [5, 7, 7, 11] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  have h5 : g 11 = 67 := gpf_eq 67 67 [67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨11, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_zero_apply]
  omega
private theorem exists_115 (hm : (6 * 115 + 1) % 5 = 0) (hp : ((6 * 115 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 115 = 13 ∨ g^[k] 115 = 47 :=
  by omega
private theorem exists_116 (hm : (6 * 116 + 1) % 5 = 0) (hp : ((6 * 116 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 116 = 13 ∨ g^[k] 116 = 47 :=
  by omega
private theorem exists_117 (hm : (6 * 117 + 1) % 5 = 0) (hp : ((6 * 117 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 117 = 13 ∨ g^[k] 117 = 47 :=
  by omega
private theorem exists_118 (hm : (6 * 118 + 1) % 5 = 0) (hp : ((6 * 118 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 118 = 13 ∨ g^[k] 118 = 47 :=
  by omega
private theorem exists_119 (hm : (6 * 119 + 1) % 5 = 0) (hp : ((6 * 119 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 119 = 13 ∨ g^[k] 119 = 47 :=
  absurd hp (by norm_num)
private theorem exists_120 (hm : (6 * 120 + 1) % 5 = 0) (hp : ((6 * 120 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 120 = 13 ∨ g^[k] 120 = 47 :=
  by omega
private theorem exists_121 (hm : (6 * 121 + 1) % 5 = 0) (hp : ((6 * 121 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 121 = 13 ∨ g^[k] 121 = 47 :=
  by omega
private theorem exists_122 (hm : (6 * 122 + 1) % 5 = 0) (hp : ((6 * 122 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 122 = 13 ∨ g^[k] 122 = 47 :=
  by omega
private theorem exists_123 (hm : (6 * 123 + 1) % 5 = 0) (hp : ((6 * 123 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 123 = 13 ∨ g^[k] 123 = 47 :=
  by omega
private theorem exists_124 (hm : (6 * 124 + 1) % 5 = 0) (hp : ((6 * 124 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 124 = 13 ∨ g^[k] 124 = 47 := by
  have h1 : g 124 = 149 := gpf_eq 745 149 [5, 149] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 149 = 179 := gpf_eq 895 179 [5, 179] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 179 = 43 := gpf_eq 1075 43 [5, 5, 43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h4 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨9, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_zero_apply]
  omega
private theorem exists_125 (hm : (6 * 125 + 1) % 5 = 0) (hp : ((6 * 125 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 125 = 13 ∨ g^[k] 125 = 47 :=
  by omega
private theorem exists_126 (hm : (6 * 126 + 1) % 5 = 0) (hp : ((6 * 126 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 126 = 13 ∨ g^[k] 126 = 47 :=
  by omega
private theorem exists_127 (hm : (6 * 127 + 1) % 5 = 0) (hp : ((6 * 127 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 127 = 13 ∨ g^[k] 127 = 47 :=
  by omega
private theorem exists_128 (hm : (6 * 128 + 1) % 5 = 0) (hp : ((6 * 128 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 128 = 13 ∨ g^[k] 128 = 47 :=
  by omega
private theorem exists_129 (hm : (6 * 129 + 1) % 5 = 0) (hp : ((6 * 129 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 129 = 13 ∨ g^[k] 129 = 47 :=
  absurd hp (by norm_num)
private theorem exists_130 (hm : (6 * 130 + 1) % 5 = 0) (hp : ((6 * 130 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 130 = 13 ∨ g^[k] 130 = 47 :=
  by omega
private theorem exists_131 (hm : (6 * 131 + 1) % 5 = 0) (hp : ((6 * 131 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 131 = 13 ∨ g^[k] 131 = 47 :=
  by omega
private theorem exists_132 (hm : (6 * 132 + 1) % 5 = 0) (hp : ((6 * 132 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 132 = 13 ∨ g^[k] 132 = 47 :=
  by omega
private theorem exists_133 (hm : (6 * 133 + 1) % 5 = 0) (hp : ((6 * 133 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 133 = 13 ∨ g^[k] 133 = 47 :=
  by omega
private theorem exists_134 (hm : (6 * 134 + 1) % 5 = 0) (hp : ((6 * 134 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 134 = 13 ∨ g^[k] 134 = 47 :=
  absurd hp (by norm_num)
private theorem exists_135 (hm : (6 * 135 + 1) % 5 = 0) (hp : ((6 * 135 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 135 = 13 ∨ g^[k] 135 = 47 :=
  by omega
private theorem exists_136 (hm : (6 * 136 + 1) % 5 = 0) (hp : ((6 * 136 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 136 = 13 ∨ g^[k] 136 = 47 :=
  by omega
private theorem exists_137 (hm : (6 * 137 + 1) % 5 = 0) (hp : ((6 * 137 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 137 = 13 ∨ g^[k] 137 = 47 :=
  by omega
private theorem exists_138 (hm : (6 * 138 + 1) % 5 = 0) (hp : ((6 * 138 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 138 = 13 ∨ g^[k] 138 = 47 :=
  by omega
private theorem exists_139 (hm : (6 * 139 + 1) % 5 = 0) (hp : ((6 * 139 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 139 = 13 ∨ g^[k] 139 = 47 := by
  have h1 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h9 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h10 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h12 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h13 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h14 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h15 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨15, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_zero_apply]
  omega
private theorem exists_140 (hm : (6 * 140 + 1) % 5 = 0) (hp : ((6 * 140 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 140 = 13 ∨ g^[k] 140 = 47 :=
  by omega
private theorem exists_141 (hm : (6 * 141 + 1) % 5 = 0) (hp : ((6 * 141 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 141 = 13 ∨ g^[k] 141 = 47 :=
  by omega
private theorem exists_142 (hm : (6 * 142 + 1) % 5 = 0) (hp : ((6 * 142 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 142 = 13 ∨ g^[k] 142 = 47 :=
  by omega
private theorem exists_143 (hm : (6 * 143 + 1) % 5 = 0) (hp : ((6 * 143 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 143 = 13 ∨ g^[k] 143 = 47 :=
  by omega
private theorem exists_144 (hm : (6 * 144 + 1) % 5 = 0) (hp : ((6 * 144 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 144 = 13 ∨ g^[k] 144 = 47 := by
  have h1 : g 144 = 173 := gpf_eq 865 173 [5, 173] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 173 = 1039 := gpf_eq 1039 1039 [1039] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 1039 = 43 := gpf_eq 6235 43 [5, 29, 43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h4 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨9, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_zero_apply]
  omega
private theorem exists_145 (hm : (6 * 145 + 1) % 5 = 0) (hp : ((6 * 145 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 145 = 13 ∨ g^[k] 145 = 47 :=
  by omega
private theorem exists_146 (hm : (6 * 146 + 1) % 5 = 0) (hp : ((6 * 146 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 146 = 13 ∨ g^[k] 146 = 47 :=
  by omega
private theorem exists_147 (hm : (6 * 147 + 1) % 5 = 0) (hp : ((6 * 147 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 147 = 13 ∨ g^[k] 147 = 47 :=
  by omega
private theorem exists_148 (hm : (6 * 148 + 1) % 5 = 0) (hp : ((6 * 148 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 148 = 13 ∨ g^[k] 148 = 47 :=
  by omega
private theorem exists_149 (hm : (6 * 149 + 1) % 5 = 0) (hp : ((6 * 149 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 149 = 13 ∨ g^[k] 149 = 47 := by
  have h1 : g 149 = 179 := gpf_eq 895 179 [5, 179] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 179 = 43 := gpf_eq 1075 43 [5, 5, 43] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h3 : g 43 = 37 := gpf_eq 259 37 [7, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨8, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_zero_apply]
  omega
private theorem exists_150 (hm : (6 * 150 + 1) % 5 = 0) (hp : ((6 * 150 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 150 = 13 ∨ g^[k] 150 = 47 :=
  by omega
private theorem exists_151 (hm : (6 * 151 + 1) % 5 = 0) (hp : ((6 * 151 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 151 = 13 ∨ g^[k] 151 = 47 :=
  by omega
private theorem exists_152 (hm : (6 * 152 + 1) % 5 = 0) (hp : ((6 * 152 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 152 = 13 ∨ g^[k] 152 = 47 :=
  by omega
private theorem exists_153 (hm : (6 * 153 + 1) % 5 = 0) (hp : ((6 * 153 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 153 = 13 ∨ g^[k] 153 = 47 :=
  by omega
private theorem exists_154 (hm : (6 * 154 + 1) % 5 = 0) (hp : ((6 * 154 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 154 = 13 ∨ g^[k] 154 = 47 :=
  absurd hp (by norm_num)
private theorem exists_155 (hm : (6 * 155 + 1) % 5 = 0) (hp : ((6 * 155 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 155 = 13 ∨ g^[k] 155 = 47 :=
  by omega
private theorem exists_156 (hm : (6 * 156 + 1) % 5 = 0) (hp : ((6 * 156 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 156 = 13 ∨ g^[k] 156 = 47 :=
  by omega
private theorem exists_157 (hm : (6 * 157 + 1) % 5 = 0) (hp : ((6 * 157 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 157 = 13 ∨ g^[k] 157 = 47 :=
  by omega
private theorem exists_158 (hm : (6 * 158 + 1) % 5 = 0) (hp : ((6 * 158 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 158 = 13 ∨ g^[k] 158 = 47 :=
  by omega
private theorem exists_159 (hm : (6 * 159 + 1) % 5 = 0) (hp : ((6 * 159 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 159 = 13 ∨ g^[k] 159 = 47 := by
  have h1 : g 159 = 191 := gpf_eq 955 191 [5, 191] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 191 = 37 := gpf_eq 1147 37 [31, 37] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 37 = 223 := gpf_eq 223 223 [223] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 223 = 103 := gpf_eq 1339 103 [13, 103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨7, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_zero_apply]
  omega
private theorem exists_160 (hm : (6 * 160 + 1) % 5 = 0) (hp : ((6 * 160 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 160 = 13 ∨ g^[k] 160 = 47 :=
  by omega
private theorem exists_161 (hm : (6 * 161 + 1) % 5 = 0) (hp : ((6 * 161 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 161 = 13 ∨ g^[k] 161 = 47 :=
  by omega
private theorem exists_162 (hm : (6 * 162 + 1) % 5 = 0) (hp : ((6 * 162 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 162 = 13 ∨ g^[k] 162 = 47 :=
  by omega
private theorem exists_163 (hm : (6 * 163 + 1) % 5 = 0) (hp : ((6 * 163 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 163 = 13 ∨ g^[k] 163 = 47 :=
  by omega
private theorem exists_164 (hm : (6 * 164 + 1) % 5 = 0) (hp : ((6 * 164 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 164 = 13 ∨ g^[k] 164 = 47 := by
  have h1 : g 164 = 197 := gpf_eq 985 197 [5, 197] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 197 = 13 := gpf_eq 1183 13 [7, 13, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨2, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_zero_apply]
  omega
private theorem exists_165 (hm : (6 * 165 + 1) % 5 = 0) (hp : ((6 * 165 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 165 = 13 ∨ g^[k] 165 = 47 :=
  by omega
private theorem exists_166 (hm : (6 * 166 + 1) % 5 = 0) (hp : ((6 * 166 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 166 = 13 ∨ g^[k] 166 = 47 :=
  by omega
private theorem exists_167 (hm : (6 * 167 + 1) % 5 = 0) (hp : ((6 * 167 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 167 = 13 ∨ g^[k] 167 = 47 :=
  by omega
private theorem exists_168 (hm : (6 * 168 + 1) % 5 = 0) (hp : ((6 * 168 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 168 = 13 ∨ g^[k] 168 = 47 :=
  by omega
private theorem exists_169 (hm : (6 * 169 + 1) % 5 = 0) (hp : ((6 * 169 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 169 = 13 ∨ g^[k] 169 = 47 :=
  absurd hp (by norm_num)
private theorem exists_170 (hm : (6 * 170 + 1) % 5 = 0) (hp : ((6 * 170 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 170 = 13 ∨ g^[k] 170 = 47 :=
  by omega
private theorem exists_171 (hm : (6 * 171 + 1) % 5 = 0) (hp : ((6 * 171 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 171 = 13 ∨ g^[k] 171 = 47 :=
  by omega
private theorem exists_172 (hm : (6 * 172 + 1) % 5 = 0) (hp : ((6 * 172 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 172 = 13 ∨ g^[k] 172 = 47 :=
  by omega
private theorem exists_173 (hm : (6 * 173 + 1) % 5 = 0) (hp : ((6 * 173 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 173 = 13 ∨ g^[k] 173 = 47 :=
  by omega
private theorem exists_174 (hm : (6 * 174 + 1) % 5 = 0) (hp : ((6 * 174 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 174 = 13 ∨ g^[k] 174 = 47 :=
  absurd hp (by norm_num)
private theorem exists_175 (hm : (6 * 175 + 1) % 5 = 0) (hp : ((6 * 175 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 175 = 13 ∨ g^[k] 175 = 47 :=
  by omega
private theorem exists_176 (hm : (6 * 176 + 1) % 5 = 0) (hp : ((6 * 176 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 176 = 13 ∨ g^[k] 176 = 47 :=
  by omega
private theorem exists_177 (hm : (6 * 177 + 1) % 5 = 0) (hp : ((6 * 177 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 177 = 13 ∨ g^[k] 177 = 47 :=
  by omega
private theorem exists_178 (hm : (6 * 178 + 1) % 5 = 0) (hp : ((6 * 178 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 178 = 13 ∨ g^[k] 178 = 47 :=
  by omega
private theorem exists_179 (hm : (6 * 179 + 1) % 5 = 0) (hp : ((6 * 179 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 179 = 13 ∨ g^[k] 179 = 47 :=
  absurd hp (by norm_num)
private theorem exists_180 (hm : (6 * 180 + 1) % 5 = 0) (hp : ((6 * 180 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 180 = 13 ∨ g^[k] 180 = 47 :=
  by omega
private theorem exists_181 (hm : (6 * 181 + 1) % 5 = 0) (hp : ((6 * 181 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 181 = 13 ∨ g^[k] 181 = 47 :=
  by omega
private theorem exists_182 (hm : (6 * 182 + 1) % 5 = 0) (hp : ((6 * 182 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 182 = 13 ∨ g^[k] 182 = 47 :=
  by omega
private theorem exists_183 (hm : (6 * 183 + 1) % 5 = 0) (hp : ((6 * 183 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 183 = 13 ∨ g^[k] 183 = 47 :=
  by omega
private theorem exists_184 (hm : (6 * 184 + 1) % 5 = 0) (hp : ((6 * 184 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 184 = 13 ∨ g^[k] 184 = 47 :=
  absurd hp (by norm_num)
private theorem exists_185 (hm : (6 * 185 + 1) % 5 = 0) (hp : ((6 * 185 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 185 = 13 ∨ g^[k] 185 = 47 :=
  by omega
private theorem exists_186 (hm : (6 * 186 + 1) % 5 = 0) (hp : ((6 * 186 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 186 = 13 ∨ g^[k] 186 = 47 :=
  by omega
private theorem exists_187 (hm : (6 * 187 + 1) % 5 = 0) (hp : ((6 * 187 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 187 = 13 ∨ g^[k] 187 = 47 :=
  by omega
private theorem exists_188 (hm : (6 * 188 + 1) % 5 = 0) (hp : ((6 * 188 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 188 = 13 ∨ g^[k] 188 = 47 :=
  by omega
private theorem exists_189 (hm : (6 * 189 + 1) % 5 = 0) (hp : ((6 * 189 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 189 = 13 ∨ g^[k] 189 = 47 := by
  have h1 : g 189 = 227 := gpf_eq 1135 227 [5, 227] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 227 = 47 := gpf_eq 1363 47 [29, 47] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  refine ⟨2, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_zero_apply]
  omega
private theorem exists_190 (hm : (6 * 190 + 1) % 5 = 0) (hp : ((6 * 190 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 190 = 13 ∨ g^[k] 190 = 47 :=
  by omega
private theorem exists_191 (hm : (6 * 191 + 1) % 5 = 0) (hp : ((6 * 191 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 191 = 13 ∨ g^[k] 191 = 47 :=
  by omega
private theorem exists_192 (hm : (6 * 192 + 1) % 5 = 0) (hp : ((6 * 192 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 192 = 13 ∨ g^[k] 192 = 47 :=
  by omega
private theorem exists_193 (hm : (6 * 193 + 1) % 5 = 0) (hp : ((6 * 193 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 193 = 13 ∨ g^[k] 193 = 47 :=
  by omega
private theorem exists_194 (hm : (6 * 194 + 1) % 5 = 0) (hp : ((6 * 194 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 194 = 13 ∨ g^[k] 194 = 47 := by
  have h1 : g 194 = 233 := gpf_eq 1165 233 [5, 233] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 233 = 1399 := gpf_eq 1399 1399 [1399] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 1399 = 73 := gpf_eq 8395 73 [5, 23, 73] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h4 : g 73 = 439 := gpf_eq 439 439 [439] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 439 = 31 := gpf_eq 2635 31 [5, 17, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h6 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨10, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_zero_apply]
  omega
private theorem exists_195 (hm : (6 * 195 + 1) % 5 = 0) (hp : ((6 * 195 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 195 = 13 ∨ g^[k] 195 = 47 :=
  by omega
private theorem exists_196 (hm : (6 * 196 + 1) % 5 = 0) (hp : ((6 * 196 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 196 = 13 ∨ g^[k] 196 = 47 :=
  by omega
private theorem exists_197 (hm : (6 * 197 + 1) % 5 = 0) (hp : ((6 * 197 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 197 = 13 ∨ g^[k] 197 = 47 :=
  by omega
private theorem exists_198 (hm : (6 * 198 + 1) % 5 = 0) (hp : ((6 * 198 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 198 = 13 ∨ g^[k] 198 = 47 :=
  by omega
private theorem exists_199 (hm : (6 * 199 + 1) % 5 = 0) (hp : ((6 * 199 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 199 = 13 ∨ g^[k] 199 = 47 := by
  have h1 : g 199 = 239 := gpf_eq 1195 239 [5, 239] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 239 = 41 := gpf_eq 1435 41 [5, 7, 41] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h3 : g 41 = 19 := gpf_eq 247 19 [13, 19] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 19 = 23 := gpf_eq 115 23 [5, 23] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 23 = 139 := gpf_eq 139 139 [139] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h6 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h13 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h14 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h15 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h16 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h17 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h18 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h19 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h20 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨20, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_zero_apply]
  omega
private theorem exists_200 (hm : (6 * 200 + 1) % 5 = 0) (hp : ((6 * 200 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 200 = 13 ∨ g^[k] 200 = 47 :=
  by omega
private theorem exists_201 (hm : (6 * 201 + 1) % 5 = 0) (hp : ((6 * 201 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 201 = 13 ∨ g^[k] 201 = 47 :=
  by omega
private theorem exists_202 (hm : (6 * 202 + 1) % 5 = 0) (hp : ((6 * 202 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 202 = 13 ∨ g^[k] 202 = 47 :=
  by omega
private theorem exists_203 (hm : (6 * 203 + 1) % 5 = 0) (hp : ((6 * 203 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 203 = 13 ∨ g^[k] 203 = 47 :=
  by omega
private theorem exists_204 (hm : (6 * 204 + 1) % 5 = 0) (hp : ((6 * 204 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 204 = 13 ∨ g^[k] 204 = 47 :=
  absurd hp (by norm_num)
private theorem exists_205 (hm : (6 * 205 + 1) % 5 = 0) (hp : ((6 * 205 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 205 = 13 ∨ g^[k] 205 = 47 :=
  by omega
private theorem exists_206 (hm : (6 * 206 + 1) % 5 = 0) (hp : ((6 * 206 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 206 = 13 ∨ g^[k] 206 = 47 :=
  by omega
private theorem exists_207 (hm : (6 * 207 + 1) % 5 = 0) (hp : ((6 * 207 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 207 = 13 ∨ g^[k] 207 = 47 :=
  by omega
private theorem exists_208 (hm : (6 * 208 + 1) % 5 = 0) (hp : ((6 * 208 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 208 = 13 ∨ g^[k] 208 = 47 :=
  by omega
private theorem exists_209 (hm : (6 * 209 + 1) % 5 = 0) (hp : ((6 * 209 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 209 = 13 ∨ g^[k] 209 = 47 := by
  have h1 : g 209 = 251 := gpf_eq 1255 251 [5, 251] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 251 = 137 := gpf_eq 1507 137 [11, 137] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 137 = 823 := gpf_eq 823 823 [823] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 823 = 449 := gpf_eq 4939 449 [11, 449] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 449 = 11 := gpf_eq 2695 11 [5, 7, 7, 11] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  have h6 : g 11 = 67 := gpf_eq 67 67 [67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h7 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h12 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨12, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_zero_apply]
  omega
private theorem exists_210 (hm : (6 * 210 + 1) % 5 = 0) (hp : ((6 * 210 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 210 = 13 ∨ g^[k] 210 = 47 :=
  by omega
private theorem exists_211 (hm : (6 * 211 + 1) % 5 = 0) (hp : ((6 * 211 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 211 = 13 ∨ g^[k] 211 = 47 :=
  by omega
private theorem exists_212 (hm : (6 * 212 + 1) % 5 = 0) (hp : ((6 * 212 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 212 = 13 ∨ g^[k] 212 = 47 :=
  by omega
private theorem exists_213 (hm : (6 * 213 + 1) % 5 = 0) (hp : ((6 * 213 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 213 = 13 ∨ g^[k] 213 = 47 :=
  by omega
private theorem exists_214 (hm : (6 * 214 + 1) % 5 = 0) (hp : ((6 * 214 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 214 = 13 ∨ g^[k] 214 = 47 := by
  have h1 : g 214 = 257 := gpf_eq 1285 257 [5, 257] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 257 = 1543 := gpf_eq 1543 1543 [1543] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 1543 = 197 := gpf_eq 9259 197 [47, 197] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 197 = 13 := gpf_eq 1183 13 [7, 13, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨4, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]
  omega
private theorem exists_215 (hm : (6 * 215 + 1) % 5 = 0) (hp : ((6 * 215 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 215 = 13 ∨ g^[k] 215 = 47 :=
  by omega
private theorem exists_216 (hm : (6 * 216 + 1) % 5 = 0) (hp : ((6 * 216 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 216 = 13 ∨ g^[k] 216 = 47 :=
  by omega
private theorem exists_217 (hm : (6 * 217 + 1) % 5 = 0) (hp : ((6 * 217 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 217 = 13 ∨ g^[k] 217 = 47 :=
  by omega
private theorem exists_218 (hm : (6 * 218 + 1) % 5 = 0) (hp : ((6 * 218 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 218 = 13 ∨ g^[k] 218 = 47 :=
  by omega
private theorem exists_219 (hm : (6 * 219 + 1) % 5 = 0) (hp : ((6 * 219 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 219 = 13 ∨ g^[k] 219 = 47 := by
  have h1 : g 219 = 263 := gpf_eq 1315 263 [5, 263] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 263 = 1579 := gpf_eq 1579 1579 [1579] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 1579 = 379 := gpf_eq 9475 379 [5, 5, 379] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h4 : g 379 = 13 := gpf_eq 2275 13 [5, 5, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨4, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]
  omega
private theorem exists_220 (hm : (6 * 220 + 1) % 5 = 0) (hp : ((6 * 220 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 220 = 13 ∨ g^[k] 220 = 47 :=
  by omega
private theorem exists_221 (hm : (6 * 221 + 1) % 5 = 0) (hp : ((6 * 221 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 221 = 13 ∨ g^[k] 221 = 47 :=
  by omega
private theorem exists_222 (hm : (6 * 222 + 1) % 5 = 0) (hp : ((6 * 222 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 222 = 13 ∨ g^[k] 222 = 47 :=
  by omega
private theorem exists_223 (hm : (6 * 223 + 1) % 5 = 0) (hp : ((6 * 223 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 223 = 13 ∨ g^[k] 223 = 47 :=
  by omega
private theorem exists_224 (hm : (6 * 224 + 1) % 5 = 0) (hp : ((6 * 224 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 224 = 13 ∨ g^[k] 224 = 47 := by
  have h1 : g 224 = 269 := gpf_eq 1345 269 [5, 269] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 269 = 19 := gpf_eq 1615 19 [5, 17, 19] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h3 : g 19 = 23 := gpf_eq 115 23 [5, 23] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 23 = 139 := gpf_eq 139 139 [139] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h5 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h11 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h12 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h13 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h14 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h15 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h16 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h17 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h18 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h19 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨19, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_zero_apply]
  omega
private theorem exists_225 (hm : (6 * 225 + 1) % 5 = 0) (hp : ((6 * 225 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 225 = 13 ∨ g^[k] 225 = 47 :=
  by omega
private theorem exists_226 (hm : (6 * 226 + 1) % 5 = 0) (hp : ((6 * 226 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 226 = 13 ∨ g^[k] 226 = 47 :=
  by omega
private theorem exists_227 (hm : (6 * 227 + 1) % 5 = 0) (hp : ((6 * 227 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 227 = 13 ∨ g^[k] 227 = 47 :=
  by omega
private theorem exists_228 (hm : (6 * 228 + 1) % 5 = 0) (hp : ((6 * 228 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 228 = 13 ∨ g^[k] 228 = 47 :=
  by omega
private theorem exists_229 (hm : (6 * 229 + 1) % 5 = 0) (hp : ((6 * 229 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 229 = 13 ∨ g^[k] 229 = 47 :=
  absurd hp (by norm_num)
private theorem exists_230 (hm : (6 * 230 + 1) % 5 = 0) (hp : ((6 * 230 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 230 = 13 ∨ g^[k] 230 = 47 :=
  by omega
private theorem exists_231 (hm : (6 * 231 + 1) % 5 = 0) (hp : ((6 * 231 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 231 = 13 ∨ g^[k] 231 = 47 :=
  by omega
private theorem exists_232 (hm : (6 * 232 + 1) % 5 = 0) (hp : ((6 * 232 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 232 = 13 ∨ g^[k] 232 = 47 :=
  by omega
private theorem exists_233 (hm : (6 * 233 + 1) % 5 = 0) (hp : ((6 * 233 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 233 = 13 ∨ g^[k] 233 = 47 :=
  by omega
private theorem exists_234 (hm : (6 * 234 + 1) % 5 = 0) (hp : ((6 * 234 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 234 = 13 ∨ g^[k] 234 = 47 := by
  have h1 : g 234 = 281 := gpf_eq 1405 281 [5, 281] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 281 = 241 := gpf_eq 1687 241 [7, 241] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h3 : g 241 = 1447 := gpf_eq 1447 1447 [1447] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h4 : g 1447 = 457 := gpf_eq 8683 457 [19, 457] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 457 = 211 := gpf_eq 2743 211 [13, 211] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h6 : g 211 = 181 := gpf_eq 1267 181 [7, 181] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 181 = 1087 := gpf_eq 1087 1087 [1087] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h8 : g 1087 = 593 := gpf_eq 6523 593 [11, 593] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h9 : g 593 = 3559 := gpf_eq 3559 3559 [3559] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h10 : g 3559 = 4271 := gpf_eq 21355 4271 [5, 4271] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 4271 = 523 := gpf_eq 25627 523 [7, 7, 523] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h12 : g 523 = 73 := gpf_eq 3139 73 [43, 73] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h13 : g 73 = 439 := gpf_eq 439 439 [439] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h14 : g 439 = 31 := gpf_eq 2635 31 [5, 17, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h15 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h16 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h17 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h18 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h19 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨19, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_zero_apply]
  omega
private theorem exists_235 (hm : (6 * 235 + 1) % 5 = 0) (hp : ((6 * 235 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 235 = 13 ∨ g^[k] 235 = 47 :=
  by omega
private theorem exists_236 (hm : (6 * 236 + 1) % 5 = 0) (hp : ((6 * 236 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 236 = 13 ∨ g^[k] 236 = 47 :=
  by omega
private theorem exists_237 (hm : (6 * 237 + 1) % 5 = 0) (hp : ((6 * 237 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 237 = 13 ∨ g^[k] 237 = 47 :=
  by omega
private theorem exists_238 (hm : (6 * 238 + 1) % 5 = 0) (hp : ((6 * 238 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 238 = 13 ∨ g^[k] 238 = 47 :=
  by omega
private theorem exists_239 (hm : (6 * 239 + 1) % 5 = 0) (hp : ((6 * 239 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 239 = 13 ∨ g^[k] 239 = 47 :=
  absurd hp (by norm_num)
private theorem exists_240 (hm : (6 * 240 + 1) % 5 = 0) (hp : ((6 * 240 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 240 = 13 ∨ g^[k] 240 = 47 :=
  by omega
private theorem exists_241 (hm : (6 * 241 + 1) % 5 = 0) (hp : ((6 * 241 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 241 = 13 ∨ g^[k] 241 = 47 :=
  by omega
private theorem exists_242 (hm : (6 * 242 + 1) % 5 = 0) (hp : ((6 * 242 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 242 = 13 ∨ g^[k] 242 = 47 :=
  by omega
private theorem exists_243 (hm : (6 * 243 + 1) % 5 = 0) (hp : ((6 * 243 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 243 = 13 ∨ g^[k] 243 = 47 :=
  by omega
private theorem exists_244 (hm : (6 * 244 + 1) % 5 = 0) (hp : ((6 * 244 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 244 = 13 ∨ g^[k] 244 = 47 := by
  have h1 : g 244 = 293 := gpf_eq 1465 293 [5, 293] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h2 : g 293 = 1759 := gpf_eq 1759 1759 [1759] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h3 : g 1759 = 2111 := gpf_eq 10555 2111 [5, 2111] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h4 : g 2111 = 239 := gpf_eq 12667 239 [53, 239] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h5 : g 239 = 41 := gpf_eq 1435 41 [5, 7, 41] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h6 : g 41 = 19 := gpf_eq 247 19 [13, 19] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h7 : g 19 = 23 := gpf_eq 115 23 [5, 23] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h8 : g 23 = 139 := gpf_eq 139 139 [139] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h9 : g 139 = 167 := gpf_eq 835 167 [5, 167] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h10 : g 167 = 59 := gpf_eq 1003 59 [17, 59] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h11 : g 59 = 71 := gpf_eq 355 71 [5, 71] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h12 : g 71 = 61 := gpf_eq 427 61 [7, 61] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h13 : g 61 = 367 := gpf_eq 367 367 [367] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h14 : g 367 = 2203 := gpf_eq 2203 2203 [2203] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h15 : g 2203 = 13219 := gpf_eq 13219 13219 [13219] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h16 : g 13219 = 547 := gpf_eq 79315 547 [5, 29, 547] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h17 : g 547 = 67 := gpf_eq 3283 67 [7, 7, 67] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩) (by decide) (by decide)
  have h18 : g 67 = 31 := gpf_eq 403 31 [13, 31] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h19 : g 31 = 17 := gpf_eq 187 17 [11, 17] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h20 : g 17 = 103 := gpf_eq 103 103 [103] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h21 : g 103 = 619 := gpf_eq 619 619 [619] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩) (by decide) (by decide)
  have h22 : g 619 = 743 := gpf_eq 3715 743 [5, 743] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  have h23 : g 743 = 13 := gpf_eq 4459 13 [7, 7, 7, 13] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide) (by decide)
  refine ⟨23, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_zero_apply]
  omega
private theorem exists_245 (hm : (6 * 245 + 1) % 5 = 0) (hp : ((6 * 245 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 245 = 13 ∨ g^[k] 245 = 47 :=
  by omega
private theorem exists_246 (hm : (6 * 246 + 1) % 5 = 0) (hp : ((6 * 246 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 246 = 13 ∨ g^[k] 246 = 47 :=
  by omega
private theorem exists_247 (hm : (6 * 247 + 1) % 5 = 0) (hp : ((6 * 247 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 247 = 13 ∨ g^[k] 247 = 47 :=
  by omega
private theorem exists_248 (hm : (6 * 248 + 1) % 5 = 0) (hp : ((6 * 248 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 248 = 13 ∨ g^[k] 248 = 47 :=
  by omega
private theorem exists_249 (hm : (6 * 249 + 1) % 5 = 0) (hp : ((6 * 249 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 249 = 13 ∨ g^[k] 249 = 47 :=
  absurd hp (by norm_num)
private theorem exists_250 (hm : (6 * 250 + 1) % 5 = 0) (hp : ((6 * 250 + 1) / 5).Prime) : ∃ k : ℕ, g^[k] 250 = 13 ∨ g^[k] 250 = 47 :=
  by omega
private theorem exists_block_1_20 (x : ℕ) (hlo : 1 ≤ x) (hhi : x ≤ 20) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_1 hm hp
  · exact exists_2 hm hp
  · exact exists_3 hm hp
  · exact exists_4 hm hp
  · exact exists_5 hm hp
  · exact exists_6 hm hp
  · exact exists_7 hm hp
  · exact exists_8 hm hp
  · exact exists_9 hm hp
  · exact exists_10 hm hp
  · exact exists_11 hm hp
  · exact exists_12 hm hp
  · exact exists_13 hm hp
  · exact exists_14 hm hp
  · exact exists_15 hm hp
  · exact exists_16 hm hp
  · exact exists_17 hm hp
  · exact exists_18 hm hp
  · exact exists_19 hm hp
  · exact exists_20 hm hp
private theorem exists_block_21_40 (x : ℕ) (hlo : 21 ≤ x) (hhi : x ≤ 40) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_21 hm hp
  · exact exists_22 hm hp
  · exact exists_23 hm hp
  · exact exists_24 hm hp
  · exact exists_25 hm hp
  · exact exists_26 hm hp
  · exact exists_27 hm hp
  · exact exists_28 hm hp
  · exact exists_29 hm hp
  · exact exists_30 hm hp
  · exact exists_31 hm hp
  · exact exists_32 hm hp
  · exact exists_33 hm hp
  · exact exists_34 hm hp
  · exact exists_35 hm hp
  · exact exists_36 hm hp
  · exact exists_37 hm hp
  · exact exists_38 hm hp
  · exact exists_39 hm hp
  · exact exists_40 hm hp
private theorem exists_block_41_60 (x : ℕ) (hlo : 41 ≤ x) (hhi : x ≤ 60) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_41 hm hp
  · exact exists_42 hm hp
  · exact exists_43 hm hp
  · exact exists_44 hm hp
  · exact exists_45 hm hp
  · exact exists_46 hm hp
  · exact exists_47 hm hp
  · exact exists_48 hm hp
  · exact exists_49 hm hp
  · exact exists_50 hm hp
  · exact exists_51 hm hp
  · exact exists_52 hm hp
  · exact exists_53 hm hp
  · exact exists_54 hm hp
  · exact exists_55 hm hp
  · exact exists_56 hm hp
  · exact exists_57 hm hp
  · exact exists_58 hm hp
  · exact exists_59 hm hp
  · exact exists_60 hm hp
private theorem exists_block_61_80 (x : ℕ) (hlo : 61 ≤ x) (hhi : x ≤ 80) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_61 hm hp
  · exact exists_62 hm hp
  · exact exists_63 hm hp
  · exact exists_64 hm hp
  · exact exists_65 hm hp
  · exact exists_66 hm hp
  · exact exists_67 hm hp
  · exact exists_68 hm hp
  · exact exists_69 hm hp
  · exact exists_70 hm hp
  · exact exists_71 hm hp
  · exact exists_72 hm hp
  · exact exists_73 hm hp
  · exact exists_74 hm hp
  · exact exists_75 hm hp
  · exact exists_76 hm hp
  · exact exists_77 hm hp
  · exact exists_78 hm hp
  · exact exists_79 hm hp
  · exact exists_80 hm hp
private theorem exists_block_81_100 (x : ℕ) (hlo : 81 ≤ x) (hhi : x ≤ 100) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_81 hm hp
  · exact exists_82 hm hp
  · exact exists_83 hm hp
  · exact exists_84 hm hp
  · exact exists_85 hm hp
  · exact exists_86 hm hp
  · exact exists_87 hm hp
  · exact exists_88 hm hp
  · exact exists_89 hm hp
  · exact exists_90 hm hp
  · exact exists_91 hm hp
  · exact exists_92 hm hp
  · exact exists_93 hm hp
  · exact exists_94 hm hp
  · exact exists_95 hm hp
  · exact exists_96 hm hp
  · exact exists_97 hm hp
  · exact exists_98 hm hp
  · exact exists_99 hm hp
  · exact exists_100 hm hp
private theorem exists_block_101_120 (x : ℕ) (hlo : 101 ≤ x) (hhi : x ≤ 120) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_101 hm hp
  · exact exists_102 hm hp
  · exact exists_103 hm hp
  · exact exists_104 hm hp
  · exact exists_105 hm hp
  · exact exists_106 hm hp
  · exact exists_107 hm hp
  · exact exists_108 hm hp
  · exact exists_109 hm hp
  · exact exists_110 hm hp
  · exact exists_111 hm hp
  · exact exists_112 hm hp
  · exact exists_113 hm hp
  · exact exists_114 hm hp
  · exact exists_115 hm hp
  · exact exists_116 hm hp
  · exact exists_117 hm hp
  · exact exists_118 hm hp
  · exact exists_119 hm hp
  · exact exists_120 hm hp
private theorem exists_block_121_140 (x : ℕ) (hlo : 121 ≤ x) (hhi : x ≤ 140) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_121 hm hp
  · exact exists_122 hm hp
  · exact exists_123 hm hp
  · exact exists_124 hm hp
  · exact exists_125 hm hp
  · exact exists_126 hm hp
  · exact exists_127 hm hp
  · exact exists_128 hm hp
  · exact exists_129 hm hp
  · exact exists_130 hm hp
  · exact exists_131 hm hp
  · exact exists_132 hm hp
  · exact exists_133 hm hp
  · exact exists_134 hm hp
  · exact exists_135 hm hp
  · exact exists_136 hm hp
  · exact exists_137 hm hp
  · exact exists_138 hm hp
  · exact exists_139 hm hp
  · exact exists_140 hm hp
private theorem exists_block_141_160 (x : ℕ) (hlo : 141 ≤ x) (hhi : x ≤ 160) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_141 hm hp
  · exact exists_142 hm hp
  · exact exists_143 hm hp
  · exact exists_144 hm hp
  · exact exists_145 hm hp
  · exact exists_146 hm hp
  · exact exists_147 hm hp
  · exact exists_148 hm hp
  · exact exists_149 hm hp
  · exact exists_150 hm hp
  · exact exists_151 hm hp
  · exact exists_152 hm hp
  · exact exists_153 hm hp
  · exact exists_154 hm hp
  · exact exists_155 hm hp
  · exact exists_156 hm hp
  · exact exists_157 hm hp
  · exact exists_158 hm hp
  · exact exists_159 hm hp
  · exact exists_160 hm hp
private theorem exists_block_161_180 (x : ℕ) (hlo : 161 ≤ x) (hhi : x ≤ 180) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_161 hm hp
  · exact exists_162 hm hp
  · exact exists_163 hm hp
  · exact exists_164 hm hp
  · exact exists_165 hm hp
  · exact exists_166 hm hp
  · exact exists_167 hm hp
  · exact exists_168 hm hp
  · exact exists_169 hm hp
  · exact exists_170 hm hp
  · exact exists_171 hm hp
  · exact exists_172 hm hp
  · exact exists_173 hm hp
  · exact exists_174 hm hp
  · exact exists_175 hm hp
  · exact exists_176 hm hp
  · exact exists_177 hm hp
  · exact exists_178 hm hp
  · exact exists_179 hm hp
  · exact exists_180 hm hp
private theorem exists_block_181_200 (x : ℕ) (hlo : 181 ≤ x) (hhi : x ≤ 200) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_181 hm hp
  · exact exists_182 hm hp
  · exact exists_183 hm hp
  · exact exists_184 hm hp
  · exact exists_185 hm hp
  · exact exists_186 hm hp
  · exact exists_187 hm hp
  · exact exists_188 hm hp
  · exact exists_189 hm hp
  · exact exists_190 hm hp
  · exact exists_191 hm hp
  · exact exists_192 hm hp
  · exact exists_193 hm hp
  · exact exists_194 hm hp
  · exact exists_195 hm hp
  · exact exists_196 hm hp
  · exact exists_197 hm hp
  · exact exists_198 hm hp
  · exact exists_199 hm hp
  · exact exists_200 hm hp
private theorem exists_block_201_220 (x : ℕ) (hlo : 201 ≤ x) (hhi : x ≤ 220) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_201 hm hp
  · exact exists_202 hm hp
  · exact exists_203 hm hp
  · exact exists_204 hm hp
  · exact exists_205 hm hp
  · exact exists_206 hm hp
  · exact exists_207 hm hp
  · exact exists_208 hm hp
  · exact exists_209 hm hp
  · exact exists_210 hm hp
  · exact exists_211 hm hp
  · exact exists_212 hm hp
  · exact exists_213 hm hp
  · exact exists_214 hm hp
  · exact exists_215 hm hp
  · exact exists_216 hm hp
  · exact exists_217 hm hp
  · exact exists_218 hm hp
  · exact exists_219 hm hp
  · exact exists_220 hm hp
private theorem exists_block_221_240 (x : ℕ) (hlo : 221 ≤ x) (hhi : x ≤ 240) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_221 hm hp
  · exact exists_222 hm hp
  · exact exists_223 hm hp
  · exact exists_224 hm hp
  · exact exists_225 hm hp
  · exact exists_226 hm hp
  · exact exists_227 hm hp
  · exact exists_228 hm hp
  · exact exists_229 hm hp
  · exact exists_230 hm hp
  · exact exists_231 hm hp
  · exact exists_232 hm hp
  · exact exists_233 hm hp
  · exact exists_234 hm hp
  · exact exists_235 hm hp
  · exact exists_236 hm hp
  · exact exists_237 hm hp
  · exact exists_238 hm hp
  · exact exists_239 hm hp
  · exact exists_240 hm hp
private theorem exists_block_241_250 (x : ℕ) (hlo : 241 ≤ x) (hhi : x ≤ 250) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  interval_cases x
  · exact exists_241 hm hp
  · exact exists_242 hm hp
  · exact exists_243 hm hp
  · exact exists_244 hm hp
  · exact exists_245 hm hp
  · exact exists_246 hm hp
  · exact exists_247 hm hp
  · exact exists_248 hm hp
  · exact exists_249 hm hp
  · exact exists_250 hm hp

private theorem exists_of_range (x : ℕ) (hlo : 1 ≤ x) (hN : x ≤ 250) (hm : (6 * x + 1) % 5 = 0) (hp : ((6 * x + 1) / 5).Prime) :
    ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47 := by
  rcases Nat.lt_or_ge x 21 with h21 | h21
  · exact exists_block_1_20 x hlo (Nat.lt_succ_iff.mp h21) hm hp
  rcases Nat.lt_or_ge x 41 with h41 | h41
  · exact exists_block_21_40 x h21 (Nat.lt_succ_iff.mp h41) hm hp
  rcases Nat.lt_or_ge x 61 with h61 | h61
  · exact exists_block_41_60 x h41 (Nat.lt_succ_iff.mp h61) hm hp
  rcases Nat.lt_or_ge x 81 with h81 | h81
  · exact exists_block_61_80 x h61 (Nat.lt_succ_iff.mp h81) hm hp
  rcases Nat.lt_or_ge x 101 with h101 | h101
  · exact exists_block_81_100 x h81 (Nat.lt_succ_iff.mp h101) hm hp
  rcases Nat.lt_or_ge x 121 with h121 | h121
  · exact exists_block_101_120 x h101 (Nat.lt_succ_iff.mp h121) hm hp
  rcases Nat.lt_or_ge x 141 with h141 | h141
  · exact exists_block_121_140 x h121 (Nat.lt_succ_iff.mp h141) hm hp
  rcases Nat.lt_or_ge x 161 with h161 | h161
  · exact exists_block_141_160 x h141 (Nat.lt_succ_iff.mp h161) hm hp
  rcases Nat.lt_or_ge x 181 with h181 | h181
  · exact exists_block_161_180 x h161 (Nat.lt_succ_iff.mp h181) hm hp
  rcases Nat.lt_or_ge x 201 with h201 | h201
  · exact exists_block_181_200 x h181 (Nat.lt_succ_iff.mp h201) hm hp
  rcases Nat.lt_or_ge x 221 with h221 | h221
  · exact exists_block_201_220 x h201 (Nat.lt_succ_iff.mp h221) hm hp
  rcases Nat.lt_or_ge x 241 with h241 | h241
  · exact exists_block_221_240 x h221 (Nat.lt_succ_iff.mp h241) hm hp
  exact exists_block_241_250 x h241 hN hm hp

def H1 : Prop :=
  ∀ x : ℕ, 0 < x → x ≤ 250 → (6 * x + 1) % 5 = 0 → ((6 * x + 1) / 5).Prime → ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47

def H2 : Prop :=
  ∀ x : ℕ, 250 < x → (6 * x + 1) % 5 = 0 → ((6 * x + 1) / 5).Prime → ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47

theorem H1_holds : H1 := by
  intro x hlo hhi hm hp
  exact exists_of_range x hlo hhi hm hp

theorem main : H1 → H2 → OMA.R_oeis_a392329_R1.H2 := by
  intro h1 h2 x hlo hm hp
  rcases Nat.lt_or_ge 250 x with h | h
  · exact h2 x h hm hp
  · exact h1 x hlo h hm hp

end OMA.R_oeis_a392329_R1_H2_R1
