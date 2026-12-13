import OMAReductions.R_oeis_a353075_R1
import Mathlib.Tactic.NormNum.Prime
set_option maxRecDepth 4096 in
section


-- Step oeis-a353075.R1.H1
-- Credit: @KOTATOYADA

open OMA.S_oeis_a353075

private def key (l : List ℕ) : ℕ :=
  l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, Nat.Prime q) (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hq | hqs
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hprime q List.mem_cons_self)).mp hq))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hqs))

-- Only multiples of prime factors can be smaller admissible candidates.
private theorem next_eq (l : List ℕ) (k : ℕ) (ps : List ℕ)
    (hk : 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (key l))
    (hprod : ps.prod = key l)
    (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hsmall : ∀ q ∈ ps, ∀ i : Fin ((k - 1) / q), (i.val + 1) * q ∈ l) :
    next l = k := by
  unfold next
  refine le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k, hk⟩ ?_)
  intro j hj
  change 0 < j ∧ j ∉ l ∧ 1 < Nat.gcd j (key l) at hj
  by_contra! hjk
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd j (key l) ≠ 1)
  have hm := prime_mem_of_dvd_prod hq ps hprime (hprod ▸ hdiv.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨b, hb⟩ := hdiv.trans (Nat.gcd_dvd_left j (key l))
  have hb0 : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have hbound : b ≤ (k - 1) / q := by
    apply (Nat.le_div_iff_mul_le hq.pos).mpr
    rw [mul_comm, ← hb]
    omega
  have hmem := hsmall q hm ⟨b - 1, by omega⟩
  change (b - 1 + 1) * q ∈ l at hmem
  rw [show b - 1 + 1 = b by omega, mul_comm, ← hb] at hmem
  exact hj.2.1 hmem

-- A finite prefix, indexed through expected so every step can be checked in isolation.
private def data : List ℕ := [1, 2, 3, 7, 5, 37, 14, 541, 8101, 223, 23, 73, 13, 1009, 11, 12097, 46, 22, 4, 6, 8, 10, 12, 16, 18, 15, 9, 21, 24, 26, 20, 28, 30, 32, 34, 25, 859, 35, 17, 613, 69, 42841, 39, 1713601, 19, 92, 27, 2549, 38, 43, 33, 1429, 115, 44, 42, 36, 40, 48, 50, 52, 54, 45, 51, 57, 60, 49, 65, 55, 63, 138, 66, 56, 58, 62, 64, 68, 70, 72, 74, 41, 3067, 131, 404713, 75, 107, 77, 8269, 80, 59, 88, 161, 47, 7681, 78, 606721, 29, 76, 2251]

private def expected (k : ℕ) : List ℕ := (data.take (k + 2)).reverse

private theorem prefix0 : terms 0 = expected 0 := rfl

private theorem prefix1 : terms 1 = expected 1 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 0, prefix0]
  rw [show expected 1 = 3 :: expected 0 from rfl]
  congr 1
  apply next_eq (expected 0) 3 [3]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix2 : terms 2 = expected 2 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 1, prefix1]
  rw [show expected 2 = 7 :: expected 1 from rfl]
  congr 1
  apply next_eq (expected 1) 7 [7]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix3 : terms 3 = expected 3 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 2, prefix2]
  rw [show expected 3 = 5 :: expected 2 from rfl]
  congr 1
  apply next_eq (expected 2) 5 [5, 5]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix4 : terms 4 = expected 4 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 3, prefix3]
  rw [show expected 4 = 37 :: expected 3 from rfl]
  congr 1
  apply next_eq (expected 3) 37 [37]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix5 : terms 5 = expected 5 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 4, prefix4]
  rw [show expected 5 = 14 :: expected 4 from rfl]
  congr 1
  apply next_eq (expected 4) 14 [7, 31]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix6 : terms 6 = expected 6 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 5, prefix5]
  rw [show expected 6 = 541 :: expected 5 from rfl]
  congr 1
  apply next_eq (expected 5) 541 [541]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix7 : terms 7 = expected 7 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 6, prefix6]
  rw [show expected 7 = 8101 :: expected 6 from rfl]
  congr 1
  apply next_eq (expected 6) 8101 [8101]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix8 : terms 8 = expected 8 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 7, prefix7]
  rw [show expected 8 = 223 :: expected 7 from rfl]
  congr 1
  apply next_eq (expected 7) 223 [223, 19687]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix9 : terms 9 = expected 9 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 8, prefix8]
  rw [show expected 9 = 23 :: expected 8 from rfl]
  congr 1
  apply next_eq (expected 8) 23 [23, 78887]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix10 : terms 10 = expected 10 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 9, prefix9]
  rw [show expected 10 = 73 :: expected 9 from rfl]
  congr 1
  apply next_eq (expected 9) 73 [73, 73]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix11 : terms 11 = expected 11 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 10, prefix10]
  rw [show expected 11 = 13 :: expected 10 from rfl]
  congr 1
  apply next_eq (expected 10) 13 [7, 13, 19]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix12 : terms 12 = expected 12 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 11, prefix11]
  rw [show expected 12 = 1009 :: expected 11 from rfl]
  congr 1
  apply next_eq (expected 11) 1009 [1009]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix13 : terms 13 = expected 13 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 12, prefix12]
  rw [show expected 13 = 11 :: expected 12 from rfl]
  congr 1
  apply next_eq (expected 12) 11 [11, 1283]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix14 : terms 14 = expected 14 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 13, prefix13]
  rw [show expected 14 = 12097 :: expected 13 from rfl]
  congr 1
  apply next_eq (expected 13) 12097 [12097]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix15 : terms 15 = expected 15 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 14, prefix14]
  rw [show expected 15 = 46 :: expected 14 from rfl]
  congr 1
  apply next_eq (expected 14) 46 [23, 6311]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix16 : terms 16 = expected 16 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 15, prefix15]
  rw [show expected 16 = 22 :: expected 15 from rfl]
  congr 1
  apply next_eq (expected 15) 22 [11, 51683]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix17 : terms 17 = expected 17 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 16, prefix16]
  rw [show expected 17 = 4 :: expected 16 from rfl]
  congr 1
  apply next_eq (expected 16) 4 [2, 2, 7, 37]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix18 : terms 18 = expected 18 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 17, prefix17]
  rw [show expected 18 = 6 :: expected 17 from rfl]
  congr 1
  apply next_eq (expected 17) 6 [2, 53]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix19 : terms 19 = expected 19 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 18, prefix18]
  rw [show expected 19 = 8 :: expected 18 from rfl]
  congr 1
  apply next_eq (expected 18) 8 [2, 13]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix20 : terms 20 = expected 20 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 19, prefix19]
  rw [show expected 20 = 10 :: expected 19 from rfl]
  congr 1
  apply next_eq (expected 19) 10 [2, 5, 5]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix21 : terms 21 = expected 21 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 20, prefix20]
  rw [show expected 21 = 12 :: expected 20 from rfl]
  congr 1
  apply next_eq (expected 20) 12 [2, 41]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix22 : terms 22 = expected 22 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 21, prefix21]
  rw [show expected 22 = 16 :: expected 21 from rfl]
  congr 1
  apply next_eq (expected 21) 16 [2, 61]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix23 : terms 23 = expected 23 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 22, prefix22]
  rw [show expected 23 = 18 :: expected 22 from rfl]
  congr 1
  apply next_eq (expected 22) 18 [2, 2, 7, 7]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix24 : terms 24 = expected 24 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 23, prefix23]
  rw [show expected 24 = 15 :: expected 23 from rfl]
  congr 1
  apply next_eq (expected 23) 15 [2, 5, 29]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix25 : terms 25 = expected 25 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 24, prefix24]
  rw [show expected 25 = 9 :: expected 24 from rfl]
  congr 1
  apply next_eq (expected 24) 9 [3, 7, 13]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix26 : terms 26 = expected 26 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 25, prefix25]
  rw [show expected 26 = 21 :: expected 25 from rfl]
  congr 1
  apply next_eq (expected 25) 21 [3, 47]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix27 : terms 27 = expected 27 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 26, prefix26]
  rw [show expected 27 = 24 :: expected 26 from rfl]
  congr 1
  apply next_eq (expected 26) 24 [3, 67]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix28 : terms 28 = expected 28 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 27, prefix27]
  rw [show expected 28 = 26 :: expected 27 from rfl]
  congr 1
  apply next_eq (expected 27) 26 [3, 13, 13]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix29 : terms 29 = expected 29 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 28, prefix28]
  rw [show expected 29 = 20 :: expected 28 from rfl]
  congr 1
  apply next_eq (expected 28) 20 [2, 313]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix30 : terms 30 = expected 30 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 29, prefix29]
  rw [show expected 30 = 28 :: expected 29 from rfl]
  congr 1
  apply next_eq (expected 29) 28 [2, 263]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix31 : terms 31 = expected 31 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 30, prefix30]
  rw [show expected 31 = 30 :: expected 30 from rfl]
  congr 1
  apply next_eq (expected 30) 30 [2, 2, 2, 71]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix32 : terms 32 = expected 32 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 31, prefix31]
  rw [show expected 32 = 32 :: expected 31 from rfl]
  congr 1
  apply next_eq (expected 31) 32 [2, 421]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix33 : terms 33 = expected 33 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 32, prefix32]
  rw [show expected 33 = 34 :: expected 32 from rfl]
  congr 1
  apply next_eq (expected 32) 34 [2, 13, 37]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix34 : terms 34 = expected 34 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 33, prefix33]
  rw [show expected 34 = 25 :: expected 33 from rfl]
  congr 1
  apply next_eq (expected 33) 25 [2, 5, 109]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix35 : terms 35 = expected 35 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 34, prefix34]
  rw [show expected 35 = 859 :: expected 34 from rfl]
  congr 1
  apply next_eq (expected 34) 859 [859]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix36 : terms 36 = expected 36 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 35, prefix35]
  rw [show expected 36 = 35 :: expected 35 from rfl]
  congr 1
  apply next_eq (expected 35) 35 [7, 3187]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix37 : terms 37 = expected 37 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 36, prefix36]
  rw [show expected 37 = 17 :: expected 36 from rfl]
  congr 1
  apply next_eq (expected 36) 17 [17, 23, 79]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix38 : terms 38 = expected 38 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 37, prefix37]
  rw [show expected 38 = 613 :: expected 37 from rfl]
  congr 1
  apply next_eq (expected 37) 613 [613]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix39 : terms 39 = expected 39 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 38, prefix38]
  rw [show expected 39 = 69 :: expected 38 from rfl]
  congr 1
  apply next_eq (expected 38) 69 [23, 479]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix40 : terms 40 = expected 40 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 39, prefix39]
  rw [show expected 40 = 42841 :: expected 39 from rfl]
  congr 1
  apply next_eq (expected 39) 42841 [42841]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix41 : terms 41 = expected 41 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 40, prefix40]
  rw [show expected 41 = 39 :: expected 40 from rfl]
  congr 1
  apply next_eq (expected 40) 39 [13, 389, 593]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix42 : terms 42 = expected 42 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 41, prefix41]
  rw [show expected 42 = 1713601 :: expected 41 from rfl]
  congr 1
  apply next_eq (expected 41) 1713601 [1713601]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix43 : terms 43 = expected 43 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 42, prefix42]
  rw [show expected 43 = 19 :: expected 42 from rfl]
  congr 1
  apply next_eq (expected 42) 19 [19, 47, 76757]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix44 : terms 44 = expected 44 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 43, prefix43]
  rw [show expected 44 = 92 :: expected 43 from rfl]
  congr 1
  apply next_eq (expected 43) 92 [23, 157, 9491]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix45 : terms 45 = expected 45 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 44, prefix44]
  rw [show expected 45 = 27 :: expected 44 from rfl]
  congr 1
  apply next_eq (expected 44) 27 [3, 607]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix46 : terms 46 = expected 46 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 45, prefix45]
  rw [show expected 46 = 2549 :: expected 45 from rfl]
  congr 1
  apply next_eq (expected 45) 2549 [2549]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix47 : terms 47 = expected 47 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 46, prefix46]
  rw [show expected 47 = 38 :: expected 46 from rfl]
  congr 1
  apply next_eq (expected 46) 38 [5, 19, 751]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix48 : terms 48 = expected 48 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 47, prefix47]
  rw [show expected 48 = 43 :: expected 47 from rfl]
  congr 1
  apply next_eq (expected 47) 43 [43, 2311]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix49 : terms 49 = expected 49 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 48, prefix48]
  rw [show expected 49 = 33 :: expected 48 from rfl]
  congr 1
  apply next_eq (expected 48) 33 [11, 149]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix50 : terms 50 = expected 50 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 49, prefix49]
  rw [show expected 50 = 1429 :: expected 49 from rfl]
  congr 1
  apply next_eq (expected 49) 1429 [1429]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix51 : terms 51 = expected 51 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 50, prefix50]
  rw [show expected 51 = 115 :: expected 50 from rfl]
  congr 1
  apply next_eq (expected 50) 115 [23, 2111]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix52 : terms 52 = expected 52 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 51, prefix51]
  rw [show expected 52 = 44 :: expected 51 from rfl]
  congr 1
  apply next_eq (expected 51) 44 [11, 11, 37, 37]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix53 : terms 53 = expected 53 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 52, prefix52]
  rw [show expected 53 = 42 :: expected 52 from rfl]
  congr 1
  apply next_eq (expected 52) 42 [7, 733]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix54 : terms 54 = expected 54 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 53, prefix53]
  rw [show expected 54 = 36 :: expected 53 from rfl]
  congr 1
  apply next_eq (expected 53) 36 [2, 5, 5, 37]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix55 : terms 55 = expected 55 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 54, prefix54]
  rw [show expected 55 = 40 :: expected 54 from rfl]
  congr 1
  apply next_eq (expected 54) 40 [2, 3, 11, 23]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix56 : terms 56 = expected 56 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 55, prefix55]
  rw [show expected 56 = 48 :: expected 55 from rfl]
  congr 1
  apply next_eq (expected 55) 48 [2, 2, 19, 19]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix57 : terms 57 = expected 57 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 56, prefix56]
  rw [show expected 57 = 50 :: expected 56 from rfl]
  congr 1
  apply next_eq (expected 56) 50 [2, 2, 2, 241]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix58 : terms 58 = expected 58 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 57, prefix57]
  rw [show expected 58 = 52 :: expected 57 from rfl]
  congr 1
  apply next_eq (expected 57) 52 [2, 1201]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix59 : terms 59 = expected 59 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 58, prefix58]
  rw [show expected 59 = 54 :: expected 58 from rfl]
  congr 1
  apply next_eq (expected 58) 54 [2, 1301]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix60 : terms 60 = expected 60 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 59, prefix59]
  rw [show expected 60 = 45 :: expected 59 from rfl]
  congr 1
  apply next_eq (expected 59) 45 [2, 5, 281]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix61 : terms 61 = expected 61 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 60, prefix60]
  rw [show expected 61 = 51 :: expected 60 from rfl]
  congr 1
  apply next_eq (expected 60) 51 [3, 3, 271]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix62 : terms 62 = expected 62 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 61, prefix61]
  rw [show expected 62 = 57 :: expected 61 from rfl]
  congr 1
  apply next_eq (expected 61) 57 [3, 13, 59]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix63 : terms 63 = expected 63 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 62, prefix62]
  rw [show expected 63 = 60 :: expected 62 from rfl]
  congr 1
  apply next_eq (expected 62) 60 [3, 971]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix64 : terms 64 = expected 64 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 63, prefix63]
  rw [show expected 64 = 49 :: expected 63 from rfl]
  congr 1
  apply next_eq (expected 63) 49 [3, 7, 163]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix65 : terms 65 = expected 65 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 64, prefix64]
  rw [show expected 65 = 65 :: expected 64 from rfl]
  congr 1
  apply next_eq (expected 64) 65 [13, 227]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix66 : terms 66 = expected 66 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 65, prefix65]
  rw [show expected 66 = 55 :: expected 65 from rfl]
  congr 1
  apply next_eq (expected 65) 55 [3, 11, 97]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix67 : terms 67 = expected 67 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 66, prefix66]
  rw [show expected 67 = 63 :: expected 66 from rfl]
  congr 1
  apply next_eq (expected 66) 63 [3, 5, 239]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix68 : terms 68 = expected 68 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 67, prefix67]
  rw [show expected 68 = 138 :: expected 67 from rfl]
  congr 1
  apply next_eq (expected 67) 138 [23, 151]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix69 : terms 69 = expected 69 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 68, prefix68]
  rw [show expected 69 = 66 :: expected 68 from rfl]
  congr 1
  apply next_eq (expected 68) 66 [3, 37, 79]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix70 : terms 70 = expected 70 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 69, prefix69]
  rw [show expected 70 = 56 :: expected 69 from rfl]
  congr 1
  apply next_eq (expected 69) 56 [2, 2, 3, 3, 3, 5, 17]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix71 : terms 71 = expected 71 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 70, prefix70]
  rw [show expected 71 = 58 :: expected 70 from rfl]
  congr 1
  apply next_eq (expected 70) 58 [2, 17, 109]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix72 : terms 72 = expected 72 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 71, prefix71]
  rw [show expected 72 = 62 :: expected 71 from rfl]
  congr 1
  apply next_eq (expected 71) 62 [2, 5, 5, 5, 13]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix73 : terms 73 = expected 73 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 72, prefix72]
  rw [show expected 73 = 64 :: expected 72 from rfl]
  congr 1
  apply next_eq (expected 72) 64 [2, 2, 2, 2, 3, 3, 5, 5]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix74 : terms 74 = expected 74 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 73, prefix73]
  rw [show expected 74 = 68 :: expected 73 from rfl]
  congr 1
  apply next_eq (expected 73) 68 [2, 5, 397]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix75 : terms 75 = expected 75 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 74, prefix74]
  rw [show expected 75 = 70 :: expected 74 from rfl]
  congr 1
  apply next_eq (expected 74) 70 [2, 2, 3, 3, 11, 11]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix76 : terms 76 = expected 76 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 75, prefix75]
  rw [show expected 76 = 72 :: expected 75 from rfl]
  congr 1
  apply next_eq (expected 75) 72 [2, 2381]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix77 : terms 77 = expected 77 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 76, prefix76]
  rw [show expected 77 = 74 :: expected 76 from rfl]
  congr 1
  apply next_eq (expected 76) 74 [2, 2521]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix78 : terms 78 = expected 78 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 77, prefix77]
  rw [show expected 78 = 41 :: expected 77 from rfl]
  congr 1
  apply next_eq (expected 77) 41 [2, 5, 13, 41]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix79 : terms 79 = expected 79 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 78, prefix78]
  rw [show expected 79 = 3067 :: expected 78 from rfl]
  congr 1
  apply next_eq (expected 78) 3067 [3067]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix80 : terms 80 = expected 80 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 79, prefix79]
  rw [show expected 80 = 131 :: expected 79 from rfl]
  congr 1
  apply next_eq (expected 79) 131 [131, 983]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix81 : terms 81 = expected 81 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 80, prefix80]
  rw [show expected 81 = 404713 :: expected 80 from rfl]
  congr 1
  apply next_eq (expected 80) 404713 [404713]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix82 : terms 82 = expected 82 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 81, prefix81]
  rw [show expected 82 = 75 :: expected 81 from rfl]
  congr 1
  apply next_eq (expected 81) 75 [5, 23, 464539]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix83 : terms 83 = expected 83 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 82, prefix82]
  rw [show expected 83 = 107 :: expected 82 from rfl]
  congr 1
  apply next_eq (expected 82) 107 [107, 263, 1093]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix84 : terms 84 = expected 84 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 83, prefix83]
  rw [show expected 84 = 77 :: expected 83 from rfl]
  congr 1
  apply next_eq (expected 83) 77 [7, 1151]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix85 : terms 85 = expected 85 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 84, prefix84]
  rw [show expected 85 = 8269 :: expected 84 from rfl]
  congr 1
  apply next_eq (expected 84) 8269 [8269]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix86 : terms 86 = expected 86 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 85, prefix85]
  rw [show expected 86 = 80 :: expected 85 from rfl]
  congr 1
  apply next_eq (expected 85) 80 [5, 128981]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix87 : terms 87 = expected 87 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 86, prefix86]
  rw [show expected 87 = 59 :: expected 86 from rfl]
  congr 1
  apply next_eq (expected 86) 59 [59, 11351]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix88 : terms 88 = expected 88 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 87, prefix87]
  rw [show expected 88 = 88 :: expected 87 from rfl]
  congr 1
  apply next_eq (expected 87) 88 [11, 431]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix89 : terms 89 = expected 89 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 88, prefix88]
  rw [show expected 89 = 161 :: expected 88 from rfl]
  congr 1
  apply next_eq (expected 88) 161 [23, 227]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix90 : terms 90 = expected 90 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 89, prefix89]
  rw [show expected 90 = 47 :: expected 89 from rfl]
  congr 1
  apply next_eq (expected 89) 47 [3, 47, 101]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix91 : terms 91 = expected 91 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 90, prefix90]
  rw [show expected 91 = 7681 :: expected 90 from rfl]
  congr 1
  apply next_eq (expected 90) 7681 [7681]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix92 : terms 92 = expected 92 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 91, prefix91]
  rw [show expected 92 = 78 :: expected 91 from rfl]
  congr 1
  apply next_eq (expected 91) 78 [7, 13, 4051]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix93 : terms 93 = expected 93 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 92, prefix92]
  rw [show expected 93 = 606721 :: expected 92 from rfl]
  congr 1
  apply next_eq (expected 92) 606721 [606721]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix94 : terms 94 = expected 94 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 93, prefix93]
  rw [show expected 94 = 29 :: expected 93 from rfl]
  congr 1
  apply next_eq (expected 93) 29 [29, 1652789]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix95 : terms 95 = expected 95 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 94, prefix94]
  rw [show expected 95 = 76 :: expected 94 from rfl]
  congr 1
  apply next_eq (expected 94) 76 [11, 19, 73, 1193]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private theorem prefix96 : terms 96 = expected 96 := by
  rw [OMA.R_oeis_a353075_R1.terms_succ 95, prefix95]
  rw [show expected 96 = 2251 :: expected 95 from rfl]
  congr 1
  apply next_eq (expected 95) 2251 [2251]
  · decide +kernel
  · rfl
  · simp only [List.forall_mem_cons]
    norm_num
  · simp only [List.forall_mem_cons]
    decide +kernel

private def indices : Array ℕ := #[1, 2, 3, 19, 5, 20, 4, 21, 27, 22, 15, 23, 13, 7, 26, 24, 39, 25, 45, 31, 28, 18, 11, 29, 36, 30, 47, 32, 96, 33]

private theorem indices_correct (j : Fin 30) :
    1 ≤ indices[j.val]! ∧ indices[j.val]! ≤ 96 ∧
      (expected 96).reverse.getD (indices[j.val]! - 1) 0 = j.val + 1 :=
  (by decide +kernel : ∀ i : Fin 30, 1 ≤ indices[i.val]! ∧ indices[i.val]! ≤ 96 ∧
    (expected 96).reverse.getD (indices[i.val]! - 1) 0 = i.val + 1) j

theorem OMA.solution : OMA.R_oeis_a353075_R1.H1 := by
  intro m hm hmax
  let j : Fin 30 := ⟨m - 1, by omega⟩
  obtain ⟨hpos, hle, heq⟩ := indices_correct j
  refine ⟨indices[j.val]!, hpos, ?_⟩
  rw [OMA.R_oeis_a353075_R1.a_eq _ 96 hpos hle, prefix96, heq]
  dsimp [j]
  omega

end
