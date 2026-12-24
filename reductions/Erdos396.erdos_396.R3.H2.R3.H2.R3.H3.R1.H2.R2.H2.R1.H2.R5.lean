import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

/-!
# A square endpoint for the nine-factor Erdős 396 search

The endpoint lies on the required progression with multiplier 210^9. Complete
prime factor certificates and Kummer carry counts verify divisibility of the
full product of nine consecutive terms. For every positive k the finite search is exactly divisibility on one
primorial progression. At k = 9 its multiplier is 210^10.
The Lucas certificate verifier comes from the merged parent reduction.
-/

-- Credit: @e-zl

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5
open Finset

def H1 : Prop := (2890244731930958113748244809999999999 : ℕ).descFactorial 9 ∣ (2890244731930958113748244809999999999 : ℕ).centralBinom

/-- On the canonical progression, the original ten-factor divisibility is the exact endpoint test. -/
def H2 : Prop :=
  ∃ t : ℕ, 0 < t ∧ let n := 210 ^ 10 * t - 1
    n.descFactorial 10 ∣ n.centralBinom

def H3 : Prop :=
  ∀ k : ℕ, 10 ≤ k → ∃ t : ℕ, 0 < t ∧ let n := primorial (k+1) ^ (k+1) * t - 1
    n.descFactorial (k+1) ∣ n.centralBinom

set_option maxRecDepth 30000 in
lemma proved367 : Nat.Prime 367 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 367 6 [2, 3, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved3671 : Nat.Prime 3671 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3671 13 [2, 5, 367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved367

set_option maxRecDepth 30000 in
lemma proved22027 : Nat.Prime 22027 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 22027 3 [2, 3, 3671] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved3671

set_option maxRecDepth 30000 in
lemma proved60733 : Nat.Prime 60733 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 60733 2 [2, 2, 3, 3, 7, 241] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved881 : Nat.Prime 881 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 881 3 [2, 2, 2, 2, 5, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved20109707 : Nat.Prime 20109707 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 20109707 2 [2, 101, 113, 881] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved881

set_option maxRecDepth 30000 in
lemma proved311 : Nat.Prime 311 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 311 17 [2, 5, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved13063 : Nat.Prime 13063 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 13063 5 [2, 3, 7, 311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved311

set_option maxRecDepth 30000 in
lemma proved862159 : Nat.Prime 862159 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 862159 6 [2, 3, 11, 13063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved13063

set_option maxRecDepth 30000 in
lemma proved24140453 : Nat.Prime 24140453 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 24140453 2 [2, 2, 7, 862159] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved862159

set_option maxRecDepth 30000 in
lemma proved48280907 : Nat.Prime 48280907 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 48280907 2 [2, 24140453] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact proved24140453

set_option maxRecDepth 30000 in
lemma proved7757 : Nat.Prime 7757 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 7757 2 [2, 2, 7, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1270829311 : Nat.Prime 1270829311 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1270829311 11 [2, 3, 5, 43, 127, 7757] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved7757

set_option maxRecDepth 30000 in
lemma proved173431 : Nat.Prime 173431 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 173431 13 [2, 3, 3, 5, 41, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved65707 : Nat.Prime 65707 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 65707 2 [2, 3, 47, 233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved657071 : Nat.Prime 657071 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 657071 7 [2, 5, 65707] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved65707

set_option maxRecDepth 30000 in
lemma proved1669 : Nat.Prime 1669 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1669 2 [2, 2, 3, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved16691 : Nat.Prime 16691 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 16691 6 [2, 5, 1669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1669

set_option maxRecDepth 30000 in
lemma proved30344239 : Nat.Prime 30344239 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 30344239 3 [2, 3, 3, 101, 16691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved16691

set_option maxRecDepth 30000 in
lemma proved773 : Nat.Prime 773 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 773 2 [2, 2, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved46380001 : Nat.Prime 46380001 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 46380001 11 [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 773] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved773

set_option maxRecDepth 30000 in
lemma proved2789 : Nat.Prime 2789 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2789 2 [2, 2, 17, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved219773201 : Nat.Prime 219773201 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 219773201 3 [2, 2, 2, 2, 5, 5, 197, 2789] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved2789

set_option maxRecDepth 30000 in
lemma proved17569 : Nat.Prime 17569 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 17569 11 [2, 2, 2, 2, 2, 3, 3, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved451201 : Nat.Prime 451201 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 451201 19 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved795661 : Nat.Prime 795661 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 795661 6 [2, 2, 3, 5, 89, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1150631 : Nat.Prime 1150631 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1150631 17 [2, 5, 13, 53, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved28393 : Nat.Prime 28393 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 28393 15 [2, 2, 2, 3, 7, 13, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved12068115007271 : Nat.Prime 12068115007271 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 12068115007271 7 [2, 5, 7, 23, 41, 47, 137, 28393] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved28393

set_option maxRecDepth 30000 in
lemma proved313 : Nat.Prime 313 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 313 10 [2, 2, 2, 3, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1321 : Nat.Prime 1321 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1321 13 [2, 2, 2, 3, 5, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1063 : Nat.Prime 1063 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1063 3 [2, 3, 3, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved31891 : Nat.Prime 31891 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 31891 2 [2, 3, 5, 1063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1063

set_option maxRecDepth 30000 in
lemma proved38767 : Nat.Prime 38767 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 38767 5 [2, 3, 7, 13, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved499 : Nat.Prime 499 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 499 7 [2, 3, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1997 : Nat.Prime 1997 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1997 2 [2, 2, 499] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved499

set_option maxRecDepth 30000 in
lemma proved147779 : Nat.Prime 147779 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 147779 2 [2, 37, 1997] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1997

set_option maxRecDepth 30000 in
lemma proved8017 : Nat.Prime 8017 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 8017 5 [2, 2, 2, 2, 3, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved2196659 : Nat.Prime 2196659 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2196659 2 [2, 137, 8017] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved8017

set_option maxRecDepth 30000 in
lemma proved2953 : Nat.Prime 2953 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2953 13 [2, 2, 2, 3, 3, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1399 : Nat.Prime 1399 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1399 13 [2, 3, 233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved4354334339 : Nat.Prime 4354334339 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4354334339 2 [2, 17, 31, 1399, 2953] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1399
  · exact proved2953

set_option maxRecDepth 30000 in
lemma proved2897 : Nat.Prime 2897 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2897 3 [2, 2, 2, 2, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved52147 : Nat.Prime 52147 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 52147 2 [2, 3, 3, 2897] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved2897

set_option maxRecDepth 30000 in
lemma proved521471 : Nat.Prime 521471 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 521471 11 [2, 5, 52147] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved52147

set_option maxRecDepth 30000 in
lemma proved757 : Nat.Prime 757 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 757 2 [2, 2, 3, 3, 3, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved16578301 : Nat.Prime 16578301 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 16578301 6 [2, 2, 3, 5, 5, 73, 757] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved757

set_option maxRecDepth 30000 in
lemma proved419 : Nat.Prime 419 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 419 2 [2, 11, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1553 : Nat.Prime 1553 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1553 3 [2, 2, 2, 2, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved18637 : Nat.Prime 18637 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 18637 2 [2, 2, 3, 1553] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1553

set_option maxRecDepth 30000 in
lemma proved3092325589 : Nat.Prime 3092325589 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3092325589 2 [2, 2, 3, 3, 11, 419, 18637] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved419
  · exact proved18637

set_option maxRecDepth 30000 in
lemma proved310861 : Nat.Prime 310861 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 310861 6 [2, 2, 3, 3, 5, 11, 157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved366485845619 : Nat.Prime 366485845619 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 366485845619 2 [2, 59, 97, 103, 310861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved310861

set_option maxRecDepth 30000 in
lemma proved2423 : Nat.Prime 2423 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2423 5 [2, 7, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved33893 : Nat.Prime 33893 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 33893 2 [2, 2, 37, 229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved187651 : Nat.Prime 187651 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 187651 2 [2, 3, 3, 3, 5, 5, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved977 : Nat.Prime 977 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 977 3 [2, 2, 2, 2, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved13679 : Nat.Prime 13679 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 13679 7 [2, 7, 977] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved977

set_option maxRecDepth 30000 in
lemma proved1258469 : Nat.Prime 1258469 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1258469 2 [2, 2, 23, 13679] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved13679

set_option maxRecDepth 30000 in
lemma proved40271009 : Nat.Prime 40271009 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 40271009 3 [2, 2, 2, 2, 2, 1258469] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1258469

set_option maxRecDepth 30000 in
lemma proved22229596969 : Nat.Prime 22229596969 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 22229596969 7 [2, 2, 2, 3, 23, 40271009] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved40271009

set_option maxRecDepth 30000 in
lemma proved3089 : Nat.Prime 3089 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3089 3 [2, 2, 2, 2, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1013 : Nat.Prime 1013 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1013 3 [2, 2, 11, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved6079 : Nat.Prime 6079 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 6079 17 [2, 3, 1013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1013

set_option maxRecDepth 30000 in
lemma proved24317 : Nat.Prime 24317 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 24317 2 [2, 2, 6079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved6079

set_option maxRecDepth 30000 in
lemma proved145903 : Nat.Prime 145903 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 145903 5 [2, 3, 24317] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved24317

set_option maxRecDepth 30000 in
lemma proved583613 : Nat.Prime 583613 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 583613 2 [2, 2, 145903] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved145903

set_option maxRecDepth 30000 in
lemma proved227609071 : Nat.Prime 227609071 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 227609071 7 [2, 3, 5, 13, 583613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved583613

set_option maxRecDepth 30000 in
lemma proved1406168840639 : Nat.Prime 1406168840639 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1406168840639 31 [2, 3089, 227609071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · exact proved3089
  · exact proved227609071

set_option maxRecDepth 30000 in
lemma proved1597 : Nat.Prime 1597 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1597 11 [2, 2, 3, 7, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved3137 : Nat.Prime 3137 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3137 3 [2, 2, 2, 2, 2, 2, 7, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved25097 : Nat.Prime 25097 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 25097 3 [2, 2, 2, 3137] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved3137

set_option maxRecDepth 30000 in
lemma proved2389 : Nat.Prime 2389 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2389 2 [2, 2, 3, 199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved71671 : Nat.Prime 71671 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 71671 15 [2, 3, 5, 2389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved2389

set_option maxRecDepth 30000 in
lemma proved3767 : Nat.Prime 3767 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3767 5 [2, 7, 269] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved113011 : Nat.Prime 113011 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 113011 3 [2, 3, 5, 3767] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved3767

set_option maxRecDepth 30000 in
lemma proved11681 : Nat.Prime 11681 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 11681 3 [2, 2, 2, 2, 2, 5, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved12781 : Nat.Prime 12781 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 12781 2 [2, 2, 3, 3, 5, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved895769167 : Nat.Prime 895769167 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 895769167 5 [2, 3, 11681, 12781] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved11681
  · exact proved12781

set_option maxRecDepth 30000 in
lemma proved1249 : Nat.Prime 1249 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1249 7 [2, 2, 2, 2, 2, 3, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1419873193 : Nat.Prime 1419873193 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1419873193 5 [2, 2, 2, 3, 3, 3, 19, 277, 1249] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1249

set_option maxRecDepth 30000 in
lemma proved617 : Nat.Prime 617 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 617 3 [2, 2, 2, 7, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved6977 : Nat.Prime 6977 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 6977 3 [2, 2, 2, 2, 2, 2, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1033 : Nat.Prime 1033 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1033 5 [2, 2, 2, 3, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved97103 : Nat.Prime 97103 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 97103 5 [2, 47, 1033] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1033

set_option maxRecDepth 30000 in
lemma proved2948241287 : Nat.Prime 2948241287 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2948241287 5 [2, 17, 19, 47, 97103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved97103

set_option maxRecDepth 30000 in
lemma proved1427 : Nat.Prime 1427 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1427 2 [2, 23, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved3590501 : Nat.Prime 3590501 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3590501 2 [2, 2, 5, 5, 5, 43, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved21543007 : Nat.Prime 21543007 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 21543007 5 [2, 3, 3590501] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved3590501

set_option maxRecDepth 30000 in
lemma proved553353677803 : Nat.Prime 553353677803 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 553353677803 2 [2, 3, 3, 1427, 21543007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1427
  · exact proved21543007

set_option maxRecDepth 30000 in
lemma proved5381 : Nat.Prime 5381 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5381 3 [2, 2, 5, 269] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved107621 : Nat.Prime 107621 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 107621 2 [2, 2, 5, 5381] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved5381

set_option maxRecDepth 30000 in
lemma proved119104952317673327 : Nat.Prime 119104952317673327 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 119104952317673327 5 [2, 107621, 553353677803] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · exact proved107621
  · exact proved553353677803

set_option maxRecDepth 30000 in
lemma proved557 : Nat.Prime 557 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 557 2 [2, 2, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1579 : Nat.Prime 1579 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1579 3 [2, 3, 263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved14633 : Nat.Prime 14633 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 14633 3 [2, 2, 2, 31, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1663 : Nat.Prime 1663 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1663 3 [2, 3, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved16631 : Nat.Prime 16631 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 16631 19 [2, 5, 1663] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1663

set_option maxRecDepth 30000 in
lemma proved1381 : Nat.Prime 1381 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1381 2 [2, 2, 3, 5, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved229247 : Nat.Prime 229247 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 229247 5 [2, 83, 1381] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact proved1381

set_option maxRecDepth 30000 in
lemma proved809 : Nat.Prime 809 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 809 3 [2, 2, 2, 101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved1619 : Nat.Prime 1619 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1619 2 [2, 809] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact proved809

set_option maxRecDepth 30000 in
lemma proved5701 : Nat.Prime 5701 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5701 2 [2, 2, 3, 5, 5, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
lemma proved32324671 : Nat.Prime 32324671 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 32324671 3 [2, 3, 3, 3, 3, 5, 7, 5701] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved5701

set_option maxRecDepth 30000 in
lemma proved1046672846981 : Nat.Prime 1046672846981 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1046672846981 7 [2, 2, 5, 1619, 32324671] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved1619
  · exact proved32324671

private lemma group0 : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 37] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma group1 : ∀ q ∈ ([41, 59, 103, 239, 313, 557, 617, 1321] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact proved313
  · exact proved557
  · exact proved617
  · exact proved1321

private lemma group2 : ∀ q ∈ ([1579, 1597, 2423, 6977, 14633, 16631, 17569, 22027] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proved1579
  · exact proved1597
  · exact proved2423
  · exact proved6977
  · exact proved14633
  · exact proved16631
  · exact proved17569
  · exact proved22027

private lemma group3 : ∀ q ∈ ([25097, 31891, 33893, 38767, 60733, 71671, 113011, 147779] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proved25097
  · exact proved31891
  · exact proved33893
  · exact proved38767
  · exact proved60733
  · exact proved71671
  · exact proved113011
  · exact proved147779

private lemma group4 : ∀ q ∈ ([173431, 187651, 229247, 451201, 521471, 657071, 795661, 1150631] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proved173431
  · exact proved187651
  · exact proved229247
  · exact proved451201
  · exact proved521471
  · exact proved657071
  · exact proved795661
  · exact proved1150631

private lemma group5 : ∀ q ∈ ([2196659, 16578301, 20109707, 30344239, 46380001, 48280907, 219773201, 895769167] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proved2196659
  · exact proved16578301
  · exact proved20109707
  · exact proved30344239
  · exact proved46380001
  · exact proved48280907
  · exact proved219773201
  · exact proved895769167

private lemma group6 : ∀ q ∈ ([1270829311, 1419873193, 2948241287, 3092325589, 4354334339, 22229596969, 366485845619, 1046672846981] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proved1270829311
  · exact proved1419873193
  · exact proved2948241287
  · exact proved3092325589
  · exact proved4354334339
  · exact proved22229596969
  · exact proved366485845619
  · exact proved1046672846981

private lemma group7 : ∀ q ∈ ([1406168840639, 12068115007271, 119104952317673327] : List ℕ), Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact proved1406168840639
  · exact proved12068115007271
  · exact proved119104952317673327

lemma certified_product {n : ℕ} (F : List ℕ) (D : ℕ) (value : D=n.descFactorial 9)
    (positive : 0<D) (div : D ∣ F.prod) (primes : ∀ q∈F, q.Prime)
    (tests : ∀ q∈F, ¬ q ^ (((Ico 1 (Nat.log q (2*n)+1)).filter
      fun j => q^j ≤ 2*(n%q^j)).card+1) ∣ D) : n.descFactorial 9 ∣ n.centralBinom := by
  rw [←value,←Nat.factorization_le_iff_dvd positive.ne' (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hd : p ∣ D
  · by_cases hp : p.Prime
    · obtain ⟨q,hq,pq⟩ := hp.prime.dvd_prod_iff.mp (hd.trans div)
      have eq := ((Nat.dvd_prime (primes q hq)).mp pq).resolve_left hp.ne_one
      subst q
      have no := tests p hq
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul n,
        Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)]
      simp only [two_mul] at no
      by_contra! larger
      exact no ((hp.pow_dvd_iff_le_factorization positive.ne').mpr larger)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2400000 in
theorem nine_factors : H1 := by
  let F : List ℕ := ([2, 3, 5, 7, 11, 13, 17, 37]:List ℕ) ++ ([41, 59, 103, 239, 313, 557, 617, 1321]:List ℕ) ++ ([1579, 1597, 2423, 6977, 14633, 16631, 17569, 22027]:List ℕ) ++ ([25097, 31891, 33893, 38767, 60733, 71671, 113011, 147779]:List ℕ) ++ ([173431, 187651, 229247, 451201, 521471, 657071, 795661, 1150631]:List ℕ) ++ ([2196659, 16578301, 20109707, 30344239, 46380001, 48280907, 219773201, 895769167]:List ℕ) ++ ([1270829311, 1419873193, 2948241287, 3092325589, 4354334339, 22229596969, 366485845619, 1046672846981]:List ℕ) ++ ([1406168840639, 12068115007271, 119104952317673327]:List ℕ)
  let L : List ℕ := [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 13, 17, 37, 41, 59, 103, 239, 313, 557, 617, 1321, 1579, 1597, 2423, 6977, 14633, 16631, 17569, 22027, 25097, 31891, 33893, 38767, 60733, 71671, 113011, 147779, 173431, 187651, 229247, 451201, 521471, 657071, 795661, 1150631, 2196659, 16578301, 20109707, 30344239, 46380001, 48280907, 219773201, 895769167, 1270829311, 1419873193, 2948241287, 3092325589, 4354334339, 22229596969, 366485845619, 1046672846981, 1406168840639, 12068115007271, 119104952317673327]
  have pr : ∀ q∈F, q.Prime := by
    intro q hq
    have listed := (by decide +kernel : ∀ r∈F, r∈([2, 3, 5, 7, 11, 13, 17, 37] : List ℕ) ∨ r∈([41, 59, 103, 239, 313, 557, 617, 1321] : List ℕ) ∨ r∈([1579, 1597, 2423, 6977, 14633, 16631, 17569, 22027] : List ℕ) ∨ r∈([25097, 31891, 33893, 38767, 60733, 71671, 113011, 147779] : List ℕ) ∨ r∈([173431, 187651, 229247, 451201, 521471, 657071, 795661, 1150631] : List ℕ) ∨ r∈([2196659, 16578301, 20109707, 30344239, 46380001, 48280907, 219773201, 895769167] : List ℕ) ∨ r∈([1270829311, 1419873193, 2948241287, 3092325589, 4354334339, 22229596969, 366485845619, 1046672846981] : List ℕ) ∨ r∈([1406168840639, 12068115007271, 119104952317673327] : List ℕ)) q hq
    rcases listed with h | h | h | h | h | h | h | h
    · exact group0 q h
    · exact group1 q h
    · exact group2 q h
    · exact group3 q h
    · exact group4 q h
    · exact group5 q h
    · exact group6 q h
    · exact group7 q h
  apply certified_product L ((2890244731930958113748244809999999999 : ℕ).descFactorial 9) rfl (by decide +kernel) (by decide +kernel)
  · intro q hq
    exact pr q ((by decide +kernel : ∀ q ∈ L, q ∈ F) q hq)
  · decide +kernel


-- The next valuation lemmas are from @dogaozden's merged ancestor
-- Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2. They apply pointwise at the same n.
private lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

private lemma large_prime_sum_le {p k n B : ℕ} (hp : p.Prime)
    (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i : ℕ, i ≤ k → (n - i).factorization p ≤ B) :
    (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤ B := by
  by_cases hex : ∃ i ∈ Finset.range (k + 1), (n - i).factorization p ≠ 0
  · rcases hex with ⟨i0, hi0_mem, hi0_ne⟩
    have hi0_lt : i0 < k + 1 := Finset.mem_range.mp hi0_mem
    have hsingle : (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        (n - i0).factorization p := by
      refine Finset.sum_eq_single i0 ?_ ?_
      · intro j hj_mem hj_ne
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj_mem
        by_contra hj_nz
        have hd_i0 : p ^ 1 ∣ n - i0 :=
          (hp.pow_dvd_iff_le_factorization (show n - i0 ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_i0
        have hd_j : p ^ 1 ∣ n - j :=
          (hp.pow_dvd_iff_le_factorization (show n - j ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_j
        by_cases hlt : i0 < j
        · have hdiff : (n - j) + (j - i0) = n - i0 := by omega
          rw [← hdiff] at hd_i0
          have hd_sub : p ∣ j - i0 := (Nat.dvd_add_iff_right hd_j).mpr hd_i0
          have hple : p ≤ j - i0 := Nat.le_of_dvd (by omega) hd_sub
          omega
        · have hdiff : (n - i0) + (i0 - j) = n - j := by omega
          rw [← hdiff] at hd_j
          have hd_sub : p ∣ i0 - j := (Nat.dvd_add_iff_right hd_i0).mpr hd_j
          have hple : p ≤ i0 - j := Nat.le_of_dvd (by omega) hd_sub
          omega
      · intro hnot
        exact absurd hi0_mem hnot
    rw [hsingle]
    exact hB i0 (by omega)
  · have hzero : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 := by
      intro i hi
      by_contra hnz
      exact hex ⟨i, hi, hnz⟩
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le B

private lemma small_sum_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e]
  have hsum_eq :
      (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by
      rw [Finset.mem_range] at hi
      omega
    exact valuation_sub_eq_of_pow_dvd hp hik hkn hdvd
  rw [hsum_eq, ← factorial_factorization_eq_sum (k + 1) p]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))

private lemma large_sum_le {p k n B : ℕ} (hp : p.Prime) (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i : ℕ, i ≤ k → padicValNat p (n - i) ≤ B) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ B := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e] at hB ⊢
  exact large_prime_sum_le hp hpk hkn hB


private theorem canonical_scale_large {k : ℕ} (hk : 1 ≤ k) :
    k+2 ≤ primorial (k+1) ^ (k+1) := by
  have h2 : 2 ≤ primorial (k+1) := (show 2 ≤ k+1 by omega).trans le_primorial_self
  exact (Nat.lt_two_pow_self (n := k+1)).trans_le (Nat.pow_le_pow_left h2 _)

private theorem canonical_scale_dvd {k A : ℕ} (ha : 0 < A)
    (h : ∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) : primorial (k+1) ^ (k+1) ∣ A := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (primorial_ne_zero _)) ha.ne').mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases little : p ≤ k+1
    · have one := (Nat.squarefree_iff_factorization_le_one (primorial_ne_zero _)).mp
          (squarefree_primorial (k+1)) p
      have hh := (hp.pow_dvd_iff_le_factorization ha.ne').mp (h p hp little)
      simpa only [mul_one] using (Nat.mul_le_mul_left (k+1) one) |>.trans (by simpa only [mul_one] using hh)
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun d => little (hp.dvd_primorial_iff.mp d)),mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,mul_zero]
    exact Nat.zero_le _

private theorem canonical_divisibility {k t : ℕ} (hk : 1 ≤ k) (ht : 0 < t) :
    let n := primorial (k+1) ^ (k+1) * t - 1
    (∀ p : ℕ, p.Prime → k+1 < p → ∀ i ≤ k, padicValNat p (n - i) ≤ n.centralBinom.factorization p) ↔
      n.descFactorial (k+1) ∣ n.centralBinom := by
  let n := primorial (k+1) ^ (k+1) * t - 1
  have low := Nat.le_mul_of_pos_right (primorial (k+1) ^ (k+1)) ht
  have base := canonical_scale_large hk
  have hn : k < n := by dsimp [n]; omega
  have nz : n.descFactorial (k+1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have factors : ∀ i ∈ range (k+1), n-i ≠ 0 := fun i hi => by have := mem_range.mp hi; omega
  change (∀ p : ℕ, p.Prime → k+1 < p → ∀ i ≤ k, padicValNat p (n-i) ≤ n.centralBinom.factorization p) ↔
      n.descFactorial (k+1) ∣ n.centralBinom
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd nz (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_cases hp : p.Prime
    · rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply factors]
      simp only [Nat.factorization_def _ hp]
      rw [← Nat.factorization_def _ hp]
      by_cases little : p ≤ k+1
      · have d : p^(k+1) ∣ primorial (k+1) ^ (k+1) :=
          pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr little) _
        have dn : p^(k+1) ∣ n+1 := by
          dsimp [n]
          rw [Nat.sub_add_cancel (by omega)]
          exact dvd_mul_of_dvd_left d t
        exact (small_sum_le (k := k) hp hn dn).trans
          ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
            (dn.trans (Nat.succ_dvd_centralBinom n)))
      · exact large_sum_le (k := k) hp (by omega) hn (h p hp (by omega))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · intro h p hp _ i hi
    have hi' : i ∈ range (k+1) := mem_range.mpr (by omega)
    have d : n-i ∣ n.descFactorial (k+1) := by
      rw [Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem (fun j => n-j) hi'
    rw [← Nat.factorization_def _ hp]
    exact (Nat.factorization_le_iff_dvd (factors i hi') (Nat.centralBinom_ne_zero _)).mpr (d.trans h) p

set_option maxHeartbeats 800000 in
/-- At every positive k the full finite-sieve step is exactly divisibility of the
falling product on the progression with multiplier primorial(k+1)^(k+1). -/
theorem progression_criterion {k : ℕ} (hk : 1 ≤ k) : (∃ B A s T U: ℕ, k+1 ≤ B ∧ k+2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p∣A ↔ p≤B)) ∧
    (∀ p : ℕ, p.Prime → p≤k+1 → p^(k+1)∣A) ∧ A*T<(U+1)^(s+2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧ (k+1)*(T/B^s/B+(U-B))<G.card ∧
      ∀ u∈G, let n := A*(u+1)-1
        ∀ p : ℕ, p.Prime → B<p → p≤n → ∀ e∈Icc 1 (s+1), n%p^e≤k →
          e ≤ ((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)).card) ↔ (∃ t : ℕ, 0 < t ∧ let n := primorial (k+1) ^ (k+1) * t - 1
    n.descFactorial (k+1) ∣ n.centralBinom) := by
  classical
  constructor
  · rintro ⟨B,A,s,T,U,hB,hA,hpr,hpow,hU,G,hGT,hcard,htest⟩
    obtain ⟨bad,hbad,hgood⟩ := OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.power_tail_sieve k B A s T U hA (by omega)
      (fun p hp hgt hd => hgt.not_ge ((hpr p hp).mp hd)) hU
    obtain ⟨u,hu,hout⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hcard)
    let n := A*(u+1)-1
    have enough : k+2 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right A (Nat.succ_pos u))
    have hn : n+1=A*(u+1) := Nat.sub_add_cancel (by omega)
    have hkn : k<n := by dsimp [n]; omega
    have scale := canonical_scale_dvd (by omega : 0 < A) hpow
    obtain ⟨t,ht⟩ := dvd_mul_of_dvd_left scale (u+1)
    have htpos : 0 < t := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z, Nat.mul_zero] at ht
      exact ((by omega : 0 < k+2).trans_le enough).ne' ht
    refine ⟨t,htpos,(canonical_divisibility hk htpos).mp ?_⟩
    rw [← ht]
    change ∀ p : ℕ, p.Prime → k+1<p → ∀ i ≤ k, padicValNat p (n-i) ≤ n.centralBinom.factorization p
    clear ht htpos t scale enough
    intro p hp hpk i hi
    let : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ n-i
    · have hne : n-i ≠ 0 := by omega
      have hpB : B < p := by
        by_contra! hle
        have hd1 : p ∣ n+1 := hn ▸ dvd_mul_of_dvd_left ((hpr p hp).mpr hle) _
        have hx : n+1 = (n-i)+(i+1) := by omega
        rw [hx] at hd1
        have hpi := (Nat.dvd_add_right hd).mp hd1
        have := Nat.le_of_dvd (Nat.succ_pos i) hpi
        omega
      let e := padicValNat p (n-i)
      have he : 0 < e := one_le_padicValNat_of_dvd hne hd
      have hv : e ≤ s+1 := by
        by_contra! h
        exact hgood u (mem_range.mp (hGT hu)) hout i hi p hp hpB
          ((padicValNat_dvd_iff_le hne).mpr (by omega : s+2 ≤ e))
      have hiq : i < p^e := (show i < p by omega).trans_le (Nat.le_self_pow he.ne' _)
      have hres := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr
        (show p^e ∣ n-i from pow_padicValNat_dvd)
      have hr : n % p^e ≤ k := by
        change i % p^e = n % p^e at hres
        rwa [← hres, Nat.mod_eq_of_lt hiq]
      have hpn := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans (Nat.sub_le n i)
      have hc := htest u hu p hp hpB hpn e (mem_Icc.mpr ⟨he,hv⟩) hr
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
        Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)]
      simpa only [n, two_mul] using hc
    · simp [padicValNat.eq_zero_of_not_dvd hd]
  · rintro ⟨t,ht,raw⟩
    have test := (canonical_divisibility hk ht).mpr raw
    let A : ℕ := primorial (k+1) ^ (k+1)
    let s := A*t
    let n := A*t-1
    have scaleLarge : k+2 ≤ A := canonical_scale_large hk
    have aspos : 0<A := by omega
    have ts : t ≤ s := Nat.le_mul_of_pos_left _ aspos
    have big : s < (k+1)^s := (Nat.lt_two_pow_self (n := s)).trans_le (Nat.pow_le_pow_left (by omega) _)
    have upper : A*t<(k+2)^(s+2) := calc
      s < 2^s := Nat.lt_two_pow_self
      _ ≤ (k+2)^s := Nat.pow_le_pow_left (by omega) _
      _ ≤ (k+2)^(s+2) := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨k+1,A,s,t,k+1,le_rfl,scaleLarge,?_,?_,upper,{t-1},?_,?_,?_⟩
    · intro p hp
      change p ∣ primorial (k+1) ^ (k+1) ↔ p ≤ k+1
      exact ⟨fun d => hp.dvd_primorial_iff.mp (hp.dvd_of_dvd_pow d),
        fun le => (dvd_pow_self p (by omega : k+1 ≠ 0)).trans
          (pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr le) _)⟩
    · intro p hp le
      exact pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr le) _
    · exact singleton_subset_iff.mpr (by rw [mem_range]; omega)
    · have tiny : t / (k+1)^s=0 := Nat.div_eq_of_lt (ts.trans_lt big)
      simp [tiny]
    · intro u hu
      have ueq := mem_singleton.mp hu
      subst u
      dsimp only
      rw [show A*(t-1+1)-1=n by dsimp [n]; rw [Nat.sub_add_cancel ht]]
      intro p hp lp _ e he residue
      let i := n%p^e
      have dvd : p^e ∣ n-i := by
        refine ⟨n/p^e,?_⟩
        have h := Nat.mod_add_div n (p^e)
        dsimp [i]; omega
      have nlarge : k<n := by
        have low := Nat.le_mul_of_pos_right A ht
        dsimp [n]; omega
      have pos : n-i≠0 := by dsimp [i]; omega
      let : Fact p.Prime := ⟨hp⟩
      have h := ((padicValNat_dvd_iff_le pos).mp dvd).trans (test p hp lp i residue)
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
        Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)] at h
      simpa only [two_mul] using h

/-- The ten-term specialization has canonical multiplier 210^10. -/
theorem ten_term_criterion : (∃ B A s T U: ℕ, 9+1 ≤ B ∧ 9+2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p∣A ↔ p≤B)) ∧
    (∀ p : ℕ, p.Prime → p≤9+1 → p^(9+1)∣A) ∧ A*T<(U+1)^(s+2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧ (9+1)*(T/B^s/B+(U-B))<G.card ∧
      ∀ u∈G, let n := A*(u+1)-1
        ∀ p : ℕ, p.Prime → B<p → p≤n → ∀ e∈Icc 1 (s+1), n%p^e≤9 →
          e ≤ ((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)).card) ↔ H2 := by
  simpa only [H2, show primorial (9+1) = 210 by decide +kernel] using
    (progression_criterion (by decide : 1 ≤ 9))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := by
  intro witness atNine rest k hk
  by_cases higher : 10≤k
  · exact (progression_criterion (by omega : 1 ≤ k)).mpr (rest k higher)
  by_cases eq9 : k=9
  · subst k
    exact ten_term_criterion.mpr atNine
  have eqk : k=8 := by omega
  subst k
  let n : ℕ := 2890244731930958113748244809999999999
  let A : ℕ := 794280046581000000000
  let T : ℕ := 3638823289559010
  refine ⟨9,A,40,T,9,by decide,by decide +kernel,?_,?_,by decide +kernel,{T-1},?_,by decide +kernel,?_⟩
  · intro p hp
    have fa : A=210^9 := by decide +kernel
    rw [fa]
    constructor
    · intro hd
      have v := hp.dvd_of_dvd_pow hd
      have part : 210=2*3*5*7 := by decide
      rw [part] at v
      rcases hp.dvd_mul.mp v with v | v
      · rcases hp.dvd_mul.mp v with v | v
        · rcases hp.dvd_mul.mp v with v | v
          · exact (Nat.le_of_dvd (by decide) v).trans (by decide : 2≤9)
          · exact (Nat.le_of_dvd (by decide) v).trans (by decide : 3≤9)
        · exact (Nat.le_of_dvd (by decide) v).trans (by decide : 5≤9)
      · exact (Nat.le_of_dvd (by decide) v).trans (by decide : 7≤9)
    · intro small
      interval_cases p <;> first | decide +kernel | norm_num at hp
  · intro p hp small
    interval_cases p <;> first | decide +kernel | norm_num at hp
  · exact singleton_subset_iff.mpr (by rw [mem_range]; decide +kernel)
  · intro u hu
    have eq : u=T-1 := mem_singleton.mp hu
    subst u
    dsimp only
    rw [show A*(T-1+1)-1=n by decide +kernel]
    change ∀ p : ℕ, p.Prime → 9 < p → p≤n → ∀ e∈Icc 1 (40+1), n%p^e ≤ 8 →
      e ≤ ((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)).card
    intro p hp _ _ e _ small
    let i := n%p^e
    have sub : p^e ∣ n-i := by
      refine ⟨n/p^e,?_⟩
      have h := Nat.mod_add_div n (p^e)
      dsimp [i]; omega
    have term : n-i ∣ n.descFactorial 9 := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_prod_of_mem (fun j => n-j) (mem_range.mpr (by change n%p^e<9; omega))
    have v := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp (sub.trans (term.trans witness))
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul n,
      Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)] at v
    simpa only [two_mul] using v

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5
