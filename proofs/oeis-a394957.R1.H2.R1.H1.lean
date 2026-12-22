import OMAReductions.R_oeis_a394957_R1_H2_R1

/-!
# Step oeis-a394957.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a394957.R1.H2.R1

H1 concerns the collisions C(n,i) + C(n,j) = C(n,k) + C(n,l) with
i < k ≤ l < j ≤ n/2 and j - i ∈ {3, 4}, other than the two shapes
(j, k, l) = (i+3, i+1, i+2) and (i+4, i+2, i+2) that the reduction proves.
Writing a collision as (h; b, c) with j = i + h, k = i + b, l = i + c, the
seven remaining shapes are (3;1,1), (3;2,2), (4;1,1), (4;1,2), (4;1,3),
(4;2,3) and (4;3,3). None of them occurs in the increasing half of any row:

* (3;1,1), (4;1,1), (4;1,2), (4;1,3): excluded for every row (lemmas
  no_lower_double_span_three, no_lower_double_span_four,
  no_lower_pair_span_four, no_span_four_collision_all).
* (3;2,2): happens only for n = 19, i = 4 (upper_double_span_three_iff),
  which contradicts 400 < n.
* (4;2,3) and (4;3,3): the collision is turned into an integer polynomial
  equation; algebraic bounds leave a finite parameter range, which residue
  sieves close (no_upper_pair_span_four, no_upper_double_span_four). The
  sieve certificates are checked by the kernel with decide +kernel.

So the hypotheses of H1 are contradictory and H1 holds. The proof is
self-contained apart from Mathlib, which the imported reduction already
brings in.
-/

-- Memory note: every lemma except the final theorem is stated with abbrev instead of theorem,
-- so Lean checks the proofs one at a time instead of in parallel threads, and the (4;2,3)
-- sieve uses 624 blocks of 2^11 values. Both only lower peak memory; the mathematics is unchanged.

-- Credit: @avivorly

-- Source module: Pascal423SieveBase

namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad2 : List ℕ := [1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad5 : List ℕ := [4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad7 : List ℕ := [2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad11 : List ℕ := [2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad13 : List ℕ := [1, 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad17 : List ℕ := [5, 9, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad19 : List ℕ := [1, 3, 6, 7, 13, 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad23 : List ℕ := [12, 17, 19, 20, 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad29 : List ℕ := [4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 19, 20, 22, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad31 : List ℕ := [1, 4, 6, 7, 13, 15, 16, 21, 22, 26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad37 : List ℕ := [0, 1, 2, 5, 17, 19, 22, 26, 29, 33, 35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad41 : List ℕ := [10, 15, 24, 26, 27, 34, 38, 40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad43 : List ℕ := [2, 5, 10, 13, 16, 18, 19, 21, 23, 24, 27, 32, 33, 35, 38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad47 : List ℕ := [0, 4, 11, 13, 21, 24, 26, 28, 31, 33, 35, 41, 42, 46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad53 : List ℕ := [1, 3, 8, 9, 10, 14, 22, 25, 26, 29, 32, 33, 35, 38, 40, 43, 46, 47, 50, 52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad59 : List ℕ := [7, 15, 18, 23, 28, 30, 31, 36, 38, 42, 45, 48, 50, 51, 52, 54, 58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad61 : List ℕ := [0, 5, 10, 12, 15, 17, 22, 27, 28, 29, 38, 39, 41, 44, 45, 46, 53, 54, 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad67 : List ℕ := [1, 13, 15, 18, 24, 28, 29, 30, 32, 34, 38, 42, 43, 44, 48, 49, 50, 57, 58, 60, 61, 63, 65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad71 : List ℕ := [3, 4, 5, 14, 16, 18, 19, 20, 21, 22, 23, 26, 29, 30, 34, 38, 44, 46, 47, 53, 54, 55, 57, 58, 60, 62, 67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad73 : List ℕ := [5, 7, 8, 10, 11, 13, 21, 22, 26, 29, 30, 31, 33, 35, 37, 41, 43, 44, 47, 48, 58, 60, 63, 69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad79 : List ℕ := [0, 3, 6, 8, 9, 12, 15, 17, 21, 23, 30, 31, 33, 34, 36, 40, 42, 48, 51, 52, 59, 61, 63, 66, 68, 70, 72, 75, 76, 77]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad83 : List ℕ := [0, 1, 2, 4, 6, 7, 10, 13, 16, 17, 18, 21, 23, 24, 26, 27, 28, 29, 32, 37, 45, 48, 49, 61, 62, 69, 71, 77, 81]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad89 : List ℕ := [3, 11, 14, 21, 22, 26, 32, 37, 38, 40, 45, 47, 48, 52, 53, 57, 61, 64, 66, 69, 72, 83, 85, 86, 87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad97 : List ℕ := [1, 2, 11, 12, 14, 15, 16, 21, 26, 28, 33, 37, 43, 44, 45, 46, 48, 49, 51, 55, 61, 62, 64, 65, 70, 73, 75, 78, 81, 83, 84, 85, 86, 89, 90, 91, 92, 96]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad101 : List ℕ := [1, 4, 5, 7, 8, 9, 10, 13, 18, 22, 25, 26, 27, 29, 31, 33, 34, 36, 37, 41, 44, 50, 52, 54, 64, 70, 71, 72, 79, 82, 95]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad103 : List ℕ := [1, 3, 6, 8, 9, 15, 17, 18, 19, 20, 25, 26, 27, 31, 33, 34, 40, 43, 44, 47, 54, 65, 70, 75, 76, 87, 89, 92, 98]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad107 : List ℕ := [8, 9, 11, 15, 18, 24, 33, 38, 40, 41, 44, 47, 55, 57, 69, 77, 79, 83, 86, 92, 94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad109 : List ℕ := [1, 3, 7, 9, 14, 19, 25, 27, 38, 47, 48, 62, 66, 70, 75, 82, 90, 92, 95, 96]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad113 : List ℕ := [7, 10, 28, 36, 59, 63, 64, 66, 77, 83, 94, 98]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad127 : List ℕ := [30, 42, 62, 74, 83, 93, 94, 114, 125, 126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad131 : List ℕ := [5, 27, 29, 40, 49, 57, 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad137 : List ℕ := [7, 44, 60, 66, 85, 111, 112]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad139 : List ℕ := [39, 75, 104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad149 : List ℕ := [28, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad151 : List ℕ := [92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad157 : List ℕ := [5, 119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad163 : List ℕ := [93, 134]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad191 : List ℕ := [74]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def Sieve (k : ℕ) : Prop :=
  k % 2 ∉ bad2 ∧
  k % 5 ∉ bad5 ∧
  k % 7 ∉ bad7 ∧
  k % 11 ∉ bad11 ∧
  k % 13 ∉ bad13 ∧
  k % 17 ∉ bad17 ∧
  k % 19 ∉ bad19 ∧
  k % 23 ∉ bad23 ∧
  k % 29 ∉ bad29 ∧
  k % 31 ∉ bad31 ∧
  k % 37 ∉ bad37 ∧
  k % 41 ∉ bad41 ∧
  k % 43 ∉ bad43 ∧
  k % 47 ∉ bad47 ∧
  k % 53 ∉ bad53 ∧
  k % 59 ∉ bad59 ∧
  k % 61 ∉ bad61 ∧
  k % 67 ∉ bad67 ∧
  k % 71 ∉ bad71 ∧
  k % 73 ∉ bad73 ∧
  k % 79 ∉ bad79 ∧
  k % 83 ∉ bad83 ∧
  k % 89 ∉ bad89 ∧
  k % 97 ∉ bad97 ∧
  k % 101 ∉ bad101 ∧
  k % 103 ∉ bad103 ∧
  k % 107 ∉ bad107 ∧
  k % 109 ∉ bad109 ∧
  k % 113 ∉ bad113 ∧
  k % 127 ∉ bad127 ∧
  k % 131 ∉ bad131 ∧
  k % 137 ∉ bad137 ∧
  k % 139 ∉ bad139 ∧
  k % 149 ∉ bad149 ∧
  k % 151 ∉ bad151 ∧
  k % 157 ∉ bad157 ∧
  k % 163 ∉ bad163 ∧
  k % 191 ∉ bad191

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
instance instDecidableSieve (k : ℕ) : Decidable (Sieve k) := by
  unfold Sieve
  infer_instance

end Pascal423Finite

-- Source module: BalancedBoolean

namespace BalancedBoolean

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def allOn (f : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => f base
  | r+1 => allOn f base r && allOn f (base+2^r) r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev sound (f : ℕ → Bool) (r base : ℕ) (h : allOn f base r=true) :
    ∀ k : ℕ, base ≤ k → k < base+2^r → f k=true := by
  induction r generalizing base with
  | zero =>
    intro k h₁ h₂
    have hk : k=base := by norm_num at h₂; omega
    subst k
    exact h
  | succ r ih =>
    simp only [allOn, Bool.and_eq_true] at h
    intro k h₁ h₂
    by_cases hl : k < base+2^r
    · exact ih base h.1 k h₁ hl
    · apply ih (base+2^r) h.2 k (by omega)
      rw [pow_succ] at h₂
      omega

end BalancedBoolean

-- Source module: Pascal423BitSieveBase
namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_2 (k : ℕ) : (2:ℕ).testBit (k%2)=false ↔ k%2∉bad2 := by
  have ht : ∀ r : Fin 2, (2:ℕ).testBit r.val=false ↔ r.val∉bad2 := by decide +kernel
  exact ht ⟨k%2,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_5 (k : ℕ) : (16:ℕ).testBit (k%5)=false ↔ k%5∉bad5 := by
  have ht : ∀ r : Fin 5, (16:ℕ).testBit r.val=false ↔ r.val∉bad5 := by decide +kernel
  exact ht ⟨k%5,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_7 (k : ℕ) : (4:ℕ).testBit (k%7)=false ↔ k%7∉bad7 := by
  have ht : ∀ r : Fin 7, (4:ℕ).testBit r.val=false ↔ r.val∉bad7 := by decide +kernel
  exact ht ⟨k%7,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_11 (k : ℕ) : (4:ℕ).testBit (k%11)=false ↔ k%11∉bad11 := by
  have ht : ∀ r : Fin 11, (4:ℕ).testBit r.val=false ↔ r.val∉bad11 := by decide +kernel
  exact ht ⟨k%11,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_13 (k : ℕ) : (4098:ℕ).testBit (k%13)=false ↔ k%13∉bad13 := by
  have ht : ∀ r : Fin 13, (4098:ℕ).testBit r.val=false ↔ r.val∉bad13 := by decide +kernel
  exact ht ⟨k%13,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_17 (k : ℕ) : (2592:ℕ).testBit (k%17)=false ↔ k%17∉bad17 := by
  have ht : ∀ r : Fin 17, (2592:ℕ).testBit r.val=false ↔ r.val∉bad17 := by decide +kernel
  exact ht ⟨k%17,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_19 (k : ℕ) : (270538:ℕ).testBit (k%19)=false ↔ k%19∉bad19 := by
  have ht : ∀ r : Fin 19, (270538:ℕ).testBit r.val=false ↔ r.val∉bad19 := by decide +kernel
  exact ht ⟨k%19,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_23 (k : ℕ) : (5902336:ℕ).testBit (k%23)=false ↔ k%23∉bad23 := by
  have ht : ∀ r : Fin 23, (5902336:ℕ).testBit r.val=false ↔ r.val∉bad23 := by decide +kernel
  exact ht ⟨k%23,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_29 (k : ℕ) : (140112368:ℕ).testBit (k%29)=false ↔ k%29∉bad29 := by
  have ht : ∀ r : Fin 29, (140112368:ℕ).testBit r.val=false ↔ r.val∉bad29 := by decide +kernel
  exact ht ⟨k%29,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_31 (k : ℕ) : (73507026:ℕ).testBit (k%31)=false ↔ k%31∉bad31 := by
  have ht : ∀ r : Fin 31, (73507026:ℕ).testBit r.val=false ↔ r.val∉bad31 := by decide +kernel
  exact ht ⟨k%31,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_37 (k : ℕ) : (43558502439:ℕ).testBit (k%37)=false ↔ k%37∉bad37 := by
  have ht : ∀ r : Fin 37, (43558502439:ℕ).testBit r.val=false ↔ r.val∉bad37 := by decide +kernel
  exact ht ⟨k%37,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_41 (k : ℕ) : (1391787541504:ℕ).testBit (k%41)=false ↔ k%41∉bad41 := by
  have ht : ∀ r : Fin 41, (1391787541504:ℕ).testBit r.val=false ↔ r.val∉bad41 := by decide +kernel
  exact ht ⟨k%41,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_43 (k : ℕ) : (322284889124:ℕ).testBit (k%43)=false ↔ k%43∉bad43 := by
  have ht : ∀ r : Fin 43, (322284889124:ℕ).testBit r.val=false ↔ r.val∉bad43 := by decide +kernel
  exact ht ⟨k%43,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_47 (k : ℕ) : (77011265529873:ℕ).testBit (k%47)=false ↔ k%47∉bad47 := by
  have ht : ∀ r : Fin 47, (77011265529873:ℕ).testBit r.val=false ↔ r.val∉bad47 := by decide +kernel
  exact ht ⟨k%47,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_53 (k : ℕ) : (5850824135689994:ℕ).testBit (k%53)=false ↔ k%53∉bad53 := by
  have ht : ∀ r : Fin 53, (5850824135689994:ℕ).testBit r.val=false ↔ r.val∉bad53 := by decide +kernel
  exact ht ⟨k%53,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_59 (k : ℕ) : (314447478500130944:ℕ).testBit (k%59)=false ↔ k%59∉bad59 := by
  have ht : ∀ r : Fin 59, (314447478500130944:ℕ).testBit r.val=false ↔ r.val∉bad59 := by decide +kernel
  exact ht ⟨k%59,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_61 (k : ℕ) : (603608519970821153:ℕ).testBit (k%61)=false ↔ k%61∉bad61 := by
  have ht : ∀ r : Fin 61, (603608519970821153:ℕ).testBit r.val=false ↔ r.val∉bad61 := by decide +kernel
  exact ht ⟨k%61,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_67 (k : ℕ) : (50009971671733411842:ℕ).testBit (k%67)=false ↔ k%67∉bad67 := by
  have ht : ∀ r : Fin 67, (50009971671733411842:ℕ).testBit r.val=false ↔ r.val∉bad67 := by decide +kernel
  exact ht ⟨k%67,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_71 (k : ℕ) : (153834185063892074552:ℕ).testBit (k%71)=false ↔ k%71∉bad71 := by
  have ht : ∀ r : Fin 71, (153834185063892074552:ℕ).testBit r.val=false ↔ r.val∉bad71 := by decide +kernel
  exact ht ⟨k%71,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_73 (k : ℕ) : (600960785260306509216:ℕ).testBit (k%73)=false ↔ k%73∉bad73 := by
  have ht : ∀ r : Fin 73, (600960785260306509216:ℕ).testBit r.val=false ↔ r.val∉bad73 := by decide +kernel
  exact ht ⟨k%73,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_79 (k : ℕ) : (270736528744029448475465:ℕ).testBit (k%79)=false ↔ k%79∉bad79 := by
  have ht : ∀ r : Fin 79, (270736528744029448475465:ℕ).testBit r.val=false ↔ r.val∉bad79 := by decide +kernel
  exact ht ⟨k%79,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_83 (k : ℕ) : (2571925764141660236096727:ℕ).testBit (k%83)=false ↔ k%83∉bad83 := by
  have ht : ∀ r : Fin 83, (2571925764141660236096727:ℕ).testBit r.val=false ↔ r.val∉bad83 := by decide +kernel
  exact ht ⟨k%83,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_89 (k : ℕ) : (280476197510535474636146696:ℕ).testBit (k%89)=false ↔ k%89∉bad89 := by
  have ht : ∀ r : Fin 89, (280476197510535474636146696:ℕ).testBit r.val=false ↔ r.val∉bad89 := by decide +kernel
  exact ht ⟨k%89,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_97 (k : ℕ) : (88660552456906045844053153798:ℕ).testBit (k%97)=false ↔ k%97∉bad97 := by
  have ht : ∀ r : Fin 97, (88660552456906045844053153798:ℕ).testBit r.val=false ↔ r.val∉bad97 := by decide +kernel
  exact ht ⟨k%97,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_101 (k : ℕ) : (39619529705932187647751759794:ℕ).testBit (k%101)=false ↔ k%101∉bad101 := by
  have ht : ∀ r : Fin 101, (39619529705932187647751759794:ℕ).testBit r.val=false ↔ r.val∉bad101 := by decide +kernel
  exact ht ⟨k%101,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_103 (k : ℕ) : (322638237293051114533842486090:ℕ).testBit (k%103)=false ↔ k%103∉bad103 := by
  have ht : ∀ r : Fin 103, (322638237293051114533842486090:ℕ).testBit r.val=false ↔ r.val∉bad103 := by decide +kernel
  exact ht ⟨k%103,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_107 (k : ℕ) : (24846599613833234197290191616:ℕ).testBit (k%107)=false ↔ k%107∉bad107 := by
  have ht : ∀ r : Fin 107, (24846599613833234197290191616:ℕ).testBit r.val=false ↔ r.val∉bad107 := by decide +kernel
  exact ht ⟨k%107,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_109 (k : ℕ) : (125036818709024434756860265098:ℕ).testBit (k%109)=false ↔ k%109∉bad109 := by
  have ht : ∀ r : Fin 109, (125036818709024434756860265098:ℕ).testBit r.val=false ↔ r.val∉bad109 := by decide +kernel
  exact ht ⟨k%109,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_113 (k : ℕ) : (336729513309941356861300147328:ℕ).testBit (k%113)=false ↔ k%113∉bad113 := by
  have ht : ∀ r : Fin 113, (336729513309941356861300147328:ℕ).testBit r.val=false ↔ r.val∉bad113 := by decide +kernel
  exact ht ⟨k%113,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_127 (k : ℕ) : (127626656812506314352763265299335086080:ℕ).testBit (k%127)=false ↔ k%127∉bad127 := by
  have ht : ∀ r : Fin 127, (127626656812506314352763265299335086080:ℕ).testBit r.val=false ↔ r.val∉bad127 := by decide +kernel
  exact ht ⟨k%127,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_131 (k : ℕ) : (649037107316853598245550253146144:ℕ).testBit (k%131)=false ↔ k%131∉bad131 := by
  have ht : ∀ r : Fin 131, (649037107316853598245550253146144:ℕ).testBit r.val=false ↔ r.val∉bad131 := by decide +kernel
  exact ht ⟨k%131,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_137 (k : ℕ) : (7788445326487942610379269715525760:ℕ).testBit (k%137)=false ↔ k%137∉bad137 := by
  have ht : ∀ r : Fin 137, (7788445326487942610379269715525760:ℕ).testBit r.val=false ↔ r.val∉bad137 := by decide +kernel
  exact ht ⟨k%137,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_139 (k : ℕ) : (20282409641430602287454168809472:ℕ).testBit (k%139)=false ↔ k%139∉bad139 := by
  have ht : ∀ r : Fin 139, (20282409641430602287454168809472:ℕ).testBit r.val=false ↔ r.val∉bad139 := by decide +kernel
  exact ht ⟨k%139,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_149 (k : ℕ) : (2415919104:ℕ).testBit (k%149)=false ↔ k%149∉bad149 := by
  have ht : ∀ r : Fin 149, (2415919104:ℕ).testBit r.val=false ↔ r.val∉bad149 := by decide +kernel
  exact ht ⟨k%149,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_151 (k : ℕ) : (4951760157141521099596496896:ℕ).testBit (k%151)=false ↔ k%151∉bad151 := by
  have ht : ∀ r : Fin 151, (4951760157141521099596496896:ℕ).testBit r.val=false ↔ r.val∉bad151 := by decide +kernel
  exact ht ⟨k%151,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_157 (k : ℕ) : (664613997892457936451903530140172320:ℕ).testBit (k%157)=false ↔ k%157∉bad157 := by
  have ht : ∀ r : Fin 157, (664613997892457936451903530140172320:ℕ).testBit r.val=false ↔ r.val∉bad157 := by decide +kernel
  exact ht ⟨k%157,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_163 (k : ℕ) : (21778071482949965181970257917832358526976:ℕ).testBit (k%163)=false ↔ k%163∉bad163 := by
  have ht : ∀ r : Fin 163, (21778071482949965181970257917832358526976:ℕ).testBit r.val=false ↔ r.val∉bad163 := by decide +kernel
  exact ht ⟨k%163,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bitmask_191 (k : ℕ) : (18889465931478580854784:ℕ).testBit (k%191)=false ↔ k%191∉bad191 := by
  have ht : ∀ r : Fin 191, (18889465931478580854784:ℕ).testBit r.val=false ↔ r.val∉bad191 := by decide +kernel
  exact ht ⟨k%191,Nat.mod_lt k (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def sieveB (k : ℕ) : Bool :=
  !(2:ℕ).testBit (k%2) && (!(16:ℕ).testBit (k%5) && (!(4:ℕ).testBit (k%7) && (!(4:ℕ).testBit (k%11) && (!(4098:ℕ).testBit (k%13) && (!(2592:ℕ).testBit (k%17) && (!(270538:ℕ).testBit (k%19) && (!(5902336:ℕ).testBit (k%23) && (!(140112368:ℕ).testBit (k%29) && (!(73507026:ℕ).testBit (k%31) && (!(43558502439:ℕ).testBit (k%37) && (!(1391787541504:ℕ).testBit (k%41) && (!(322284889124:ℕ).testBit (k%43) && (!(77011265529873:ℕ).testBit (k%47) && (!(5850824135689994:ℕ).testBit (k%53) && (!(314447478500130944:ℕ).testBit (k%59) && (!(603608519970821153:ℕ).testBit (k%61) && (!(50009971671733411842:ℕ).testBit (k%67) && (!(153834185063892074552:ℕ).testBit (k%71) && (!(600960785260306509216:ℕ).testBit (k%73) && (!(270736528744029448475465:ℕ).testBit (k%79) && (!(2571925764141660236096727:ℕ).testBit (k%83) && (!(280476197510535474636146696:ℕ).testBit (k%89) && (!(88660552456906045844053153798:ℕ).testBit (k%97) && (!(39619529705932187647751759794:ℕ).testBit (k%101) && (!(322638237293051114533842486090:ℕ).testBit (k%103) && (!(24846599613833234197290191616:ℕ).testBit (k%107) && (!(125036818709024434756860265098:ℕ).testBit (k%109) && (!(336729513309941356861300147328:ℕ).testBit (k%113) && (!(127626656812506314352763265299335086080:ℕ).testBit (k%127) && (!(649037107316853598245550253146144:ℕ).testBit (k%131) && (!(7788445326487942610379269715525760:ℕ).testBit (k%137) && (!(20282409641430602287454168809472:ℕ).testBit (k%139) && (!(2415919104:ℕ).testBit (k%149) && (!(4951760157141521099596496896:ℕ).testBit (k%151) && (!(664613997892457936451903530140172320:ℕ).testBit (k%157) && (!(21778071482949965181970257917832358526976:ℕ).testBit (k%163) && (!(18889465931478580854784:ℕ).testBit (k%191))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev sieveB_iff (k : ℕ) : sieveB k=true ↔ Sieve k := by
  simp [sieveB,Sieve,bitmask_2,bitmask_5,bitmask_7,bitmask_11,bitmask_13,bitmask_17,bitmask_19,bitmask_23,bitmask_29,bitmask_31,bitmask_37,bitmask_41,bitmask_43,bitmask_47,bitmask_53,bitmask_59,bitmask_61,bitmask_67,bitmask_71,bitmask_73,bitmask_79,bitmask_83,bitmask_89,bitmask_97,bitmask_101,bitmask_103,bitmask_107,bitmask_109,bitmask_113,bitmask_127,bitmask_131,bitmask_137,bitmask_139,bitmask_149,bitmask_151,bitmask_157,bitmask_163,bitmask_191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def acceptable (k : ℕ) : Bool :=
  decide (k=0) || decide (1275729<k) || !sieveB k || [1072,6496,295492].contains k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev extract (k : ℕ) (hk1 : 1≤k) (hkm : k≤1275729) (hs : Sieve k)
    (h : acceptable k=true) : k=1072 ∨ k=6496 ∨ k=295492 := by
  have hsb : sieveB k=true := (sieveB_iff k).mpr hs
  simpa [acceptable,hsb,show k≠0 by omega,show ¬1275729<k by omega] using h

end Pascal423Finite

-- Source module: Pascal423Fast
namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def fastB (k : ℕ) : Bool :=
  !(2:ℕ).testBit (k%2) && (!(140112368:ℕ).testBit (k%29) && (!(88660552456906045844053153798:ℕ).testBit (k%97) && (!(153834185063892074552:ℕ).testBit (k%71) && (!(270736528744029448475465:ℕ).testBit (k%79) && (!(5850824135689994:ℕ).testBit (k%53) && (!(2571925764141660236096727:ℕ).testBit (k%83) && (!(322284889124:ℕ).testBit (k%43) && (!(50009971671733411842:ℕ).testBit (k%67) && (!(600960785260306509216:ℕ).testBit (k%73) && (!(73507026:ℕ).testBit (k%31) && (!(270538:ℕ).testBit (k%19) && (!(603608519970821153:ℕ).testBit (k%61) && (!(39619529705932187647751759794:ℕ).testBit (k%101) && (!(77011265529873:ℕ).testBit (k%47) && (!(43558502439:ℕ).testBit (k%37) && (!(314447478500130944:ℕ).testBit (k%59) && (!(322638237293051114533842486090:ℕ).testBit (k%103) && (!(280476197510535474636146696:ℕ).testBit (k%89) && (!(5902336:ℕ).testBit (k%23) && (!(16:ℕ).testBit (k%5) && (!(24846599613833234197290191616:ℕ).testBit (k%107) && (!(1391787541504:ℕ).testBit (k%41) && (!(125036818709024434756860265098:ℕ).testBit (k%109) && (!(2592:ℕ).testBit (k%17) && (!(4098:ℕ).testBit (k%13) && (!(4:ℕ).testBit (k%7) && (!(336729513309941356861300147328:ℕ).testBit (k%113) && (!(4:ℕ).testBit (k%11) && (!(127626656812506314352763265299335086080:ℕ).testBit (k%127) && (!(649037107316853598245550253146144:ℕ).testBit (k%131) && (!(7788445326487942610379269715525760:ℕ).testBit (k%137) && (!(20282409641430602287454168809472:ℕ).testBit (k%139) && (!(2415919104:ℕ).testBit (k%149) && (!(664613997892457936451903530140172320:ℕ).testBit (k%157) && (!(21778071482949965181970257917832358526976:ℕ).testBit (k%163) && (!(4951760157141521099596496896:ℕ).testBit (k%151) && (!(18889465931478580854784:ℕ).testBit (k%191))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev fastB_iff (k : ℕ) : fastB k=true ↔ Sieve k := by
  simp [fastB, bitmask_2,bitmask_29,bitmask_97,bitmask_71,bitmask_79,bitmask_53,bitmask_83,bitmask_43,bitmask_67,bitmask_73,bitmask_31,bitmask_19,bitmask_61,bitmask_101,bitmask_47,bitmask_37,bitmask_59,bitmask_103,bitmask_89,bitmask_23,bitmask_5,bitmask_107,bitmask_41,bitmask_109,bitmask_17,bitmask_13,bitmask_7,bitmask_113,bitmask_11,bitmask_127,bitmask_131,bitmask_137,bitmask_139,bitmask_149,bitmask_157,bitmask_163,bitmask_151,bitmask_191]
  unfold Sieve
  tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def acceptableFast (k : ℕ) : Bool :=
  decide (k=0) || decide (1275729<k) || !fastB k || [1072,6496,295492].contains k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev acceptableFast_eq (k : ℕ) : acceptableFast k=acceptable k := by
  have h : fastB k=true ↔ sieveB k=true := (fastB_iff k).trans (sieveB_iff k).symm
  have he : fastB k=sieveB k := by
    exact Bool.eq_iff_iff.mpr h
  simp only [acceptableFast,acceptable,he]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev fast_allOn_eq (base r : ℕ) :
    BalancedBoolean.allOn acceptableFast base r=BalancedBoolean.allOn acceptable base r := by
  induction r generalizing base with
  | zero => exact acceptableFast_eq base
  | succ r ih => simp only [BalancedBoolean.allOn,ih]

end Pascal423Finite

-- Source module: PascalCollisionResults

/-!
An independent arithmetic exclusion for one nontrivial collision shape in OEIS A394957.
This is an auxiliary result; it does not prove the full conjecture or its merged H2.
-/
namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def F (n t : ℤ) : ℤ :=
  (3*t-14)*n^2 + (5*t-34)*n + t^2-10*t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev F_four (n : ℤ) : F n 4 = -2*n^2-14*n-24 := by unfold F; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev F_five (n : ℤ) : F n 5 = n^2-9*n-25 := by unfold F; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev F_sub (n s t : ℤ) :
    F n t - F n s = (t-s)*(3*n^2+5*n+t+s-10) := by unfold F; ring

/- An integer root cannot lie between four and five. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_integer_root (n t : ℤ) (hn : 12 ≤ n) (ht : -n ≤ t) : F n t ≠ 0 := by
  by_cases h : t ≤ 4
  · have hcoef : 0 ≤ 3*n^2+5*n+4+t-10 := by
      nlinarith only [hn, ht, sq_nonneg n]
    have hprod := mul_nonneg (show 0 ≤ 4-t by omega) hcoef
    have hdiff := F_sub n t 4
    have hle : F n t ≤ F n 4 := by omega
    have hneg : F n 4 < 0 := by
      rw [F_four]
      nlinarith only [hn, sq_nonneg n]
    exact ne_of_lt (hle.trans_lt hneg)
  · have h5 : 5 ≤ t := by omega
    have hcoef : 0 ≤ 3*n^2+5*n+t+5-10 := by
      nlinarith only [hn, h5, sq_nonneg n]
    have hprod := mul_nonneg (show 0 ≤ t-5 by omega) hcoef
    have hdiff := F_sub n 5 t
    have hle : F n 5 ≤ F n t := by omega
    have hnn : 0 ≤ (n-12)*(n+3) := mul_nonneg (by omega) (by omega)
    have hpos : 0 < F n 5 := by
      rw [F_five]
      nlinarith only [hnn]
    exact ne_of_gt (hpos.trans_le hle)

/- The cleared span-four, inner-gap-two collision equation has no integer solution above 11. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_middle_gap_two (n d : ℤ) (hn : 12 ≤ n) :
    d^4 + 3*d^2*n^2 + 3*d^2*n - 10*d^2 -
      3*n^3 - 18*n^2 - 24*n ≠ 0 := by
  have ht : -n ≤ d^2-n := by nlinarith only [sq_nonneg d]
  have he : F n (d^2-n) = d^4 + 3*d^2*n^2 + 3*d^2*n - 10*d^2 -
      3*n^3 - 18*n^2 - 24*n := by unfold F; ring
  rw [← he]
  exact no_integer_root n (d^2-n) hn ht

end PascalCollisionAudit


namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev cleared_collision (a x b₀ b₁ b₂ b₃ b₄ : ℤ)
    (h₀ : b₁ * (a+1) = b₀*x)
    (h₁ : b₂ * (a+2) = b₁*(x-1))
    (h₂ : b₃ * (a+3) = b₂*(x-2))
    (h₃ : b₄ * (a+4) = b₃*(x-3))
    (hc : b₀ + b₄ = b₁ + b₃) (hb : b₀ ≠ 0) :
    (a+1)*(a+2)*(a+3)*(a+4) + x*(x-1)*(x-2)*(x-3)
      - x*(a+2)*(a+3)*(a+4) - x*(x-1)*(x-2)*(a+4) = 0 := by
  have h₂' : b₂*(a+1)*(a+2) = b₀*x*(x-1) := by
    linear_combination (a+1)*h₁ + (x-1)*h₀
  have h₃' : b₃*(a+1)*(a+2)*(a+3) = b₀*x*(x-1)*(x-2) := by
    linear_combination (a+1)*(a+2)*h₂ + (x-2)*h₂'
  have h₄' : b₄*(a+1)*(a+2)*(a+3)*(a+4) = b₀*x*(x-1)*(x-2)*(x-3) := by
    linear_combination (a+1)*(a+2)*(a+3)*h₃ + (x-3)*h₃'
  have hz : b₀*((a+1)*(a+2)*(a+3)*(a+4) + x*(x-1)*(x-2)*(x-3)
      - x*(a+2)*(a+3)*(a+4) - x*(x-1)*(x-2)*(a+4)) = 0 := by
    linear_combination (a+1)*(a+2)*(a+3)*(a+4)*hc - h₄' +
      (a+2)*(a+3)*(a+4)*h₀ + (a+4)*h₃'
  exact (mul_eq_zero.mp hz).resolve_left hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_step (n a : ℕ) (ha : a ≤ n) :
    (n.choose (a+1) : ℤ) * ((a:ℤ)+1) = (n.choose a : ℤ) * ((n:ℤ)-a) := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq n a)
  push_cast [ha] at h
  exact h

/- The span-four symmetric shape is absent from every sufficiently long Pascal row. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_span_four_collision (n a : ℕ) (hn : 12 ≤ n) (ha : a+4 ≤ n) :
    n.choose a + n.choose (a+4) ≠ n.choose (a+1) + n.choose (a+3) := by
  intro hc
  have h₀ := choose_step n a (by omega)
  have h₁ := choose_step n (a+1) (by omega)
  have h₂ := choose_step n (a+2) (by omega)
  have h₃ := choose_step n (a+3) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₀ h₁ h₂ h₃
  have h₁' : (n.choose (a+2):ℤ)*((a:ℤ)+2) = (n.choose (a+1):ℤ)*((n:ℤ)-a-1) := by
    convert h₁ using 1 <;> ring
  have h₂' : (n.choose (a+3):ℤ)*((a:ℤ)+3) = (n.choose (a+2):ℤ)*((n:ℤ)-a-2) := by
    convert h₂ using 1 <;> ring
  have h₃' : (n.choose (a+4):ℤ)*((a:ℤ)+4) = (n.choose (a+3):ℤ)*((n:ℤ)-a-3) := by
    convert h₃ using 1 <;> ring
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ) = (n.choose (a+1):ℤ)+(n.choose (a+3):ℤ) := by
    exact_mod_cast hc
  have hb : (n.choose a:ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hp := cleared_collision (a:ℤ) ((n:ℤ)-a) _ _ _ _ _ h₀ h₁' h₂' h₃' hc' hb
  have hpoly : ((n:ℤ)-2*a-4)^4 + 3*((n:ℤ)-2*a-4)^2*(n:ℤ)^2 +
      3*((n:ℤ)-2*a-4)^2*n - 10*((n:ℤ)-2*a-4)^2 -
      3*(n:ℤ)^3 - 18*(n:ℤ)^2 - 24*n = 0 := by
    linear_combination 4*hp
  exact no_middle_gap_two (n:ℤ) ((n:ℤ)-2*a-4) (by exact_mod_cast hn) hpoly

/- In fact the shape never occurs in any Pascal row, including the finitely many short rows. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_span_four_collision_all (n a : ℕ) (ha : a+4 ≤ n) :
    n.choose a + n.choose (a+4) ≠ n.choose (a+1) + n.choose (a+3) := by
  by_cases hn : 12 ≤ n
  · exact no_span_four_collision n a hn ha
  have hnl : 4 ≤ n := by omega
  have hnu : n ≤ 11 := by omega
  have hau : a ≤ 7 := by omega
  interval_cases n <;> interval_cases a <;> norm_num [Nat.choose] at *

end PascalCollisionAudit


namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_quad_mod13 (a : ℤ) : -a^2+13*a+54 ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 13)) h
  have hm' : -(a : ZMod 13)^2+13*(a : ZMod 13)+54 = 0 := by simpa using hm
  have ht : ∀ z : ZMod 13, -z^2+13*z+54 ≠ 0 := by decide +kernel
  exact ht (a : ZMod 13) hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_cubic_mod9 (a : ℤ) : -3*a^3+15*a^2+312*a+840 ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 9)) h
  have hm' : -3*(a : ZMod 9)^3+15*(a : ZMod 9)^2+312*(a : ZMod 9)+840 = 0 := by simpa using hm
  have ht : ∀ z : ZMod 9, -3*z^3+15*z^2+312*z+840 ≠ 0 := by decide +kernel
  exact ht (a : ZMod 9) hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_cubic1_mod11 (a : ℤ) : -2*a^3+60*a^2+734*a+1968 ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 11)) h
  have hm' : -2*(a : ZMod 11)^3+60*(a : ZMod 11)^2+734*(a : ZMod 11)+1968 = 0 := by simpa using hm
  have ht : ∀ z : ZMod 11, -2*z^3+60*z^2+734*z+1968 ≠ 0 := by decide +kernel
  exact ht (a : ZMod 11) hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_cubic2_mod11 (a : ℤ) : -a^3+115*a^2+1322*a+3744 ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 11)) h
  have hm' : -(a : ZMod 11)^3+115*(a : ZMod 11)^2+1322*(a : ZMod 11)+3744 = 0 := by simpa using hm
  have ht : ∀ z : ZMod 11, -z^3+115*z^2+1322*z+3744 ≠ 0 := by decide +kernel
  exact ht (a : ZMod 11) hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_polynomial_311 (a u : ℤ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    a^2*u-a^2+3*a*u^2+20*a*u+13*a+u^3+15*u^2+62*u+54 ≠ 0 := by
  by_cases hz : u=0
  · subst u
    simpa using no_quad_mod13 a
  · have hu1 : 0 ≤ u-1 := by omega
    have he : a^2*u-a^2+3*a*u^2+20*a*u+13*a+u^3+15*u^2+62*u+54 =
        a^2*(u-1)+3*a*u^2+20*a*u+13*a+u^3+15*u^2+62*u+54 := by ring
    rw [he]
    apply ne_of_gt
    positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_polynomial_411 (a u : ℤ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    2*a^3*u+2*a^3+6*a^2*u^2+60*a^2*u+90*a^2+4*a*u^3+78*a*u^2+
    450*a*u+652*a+u^4+26*u^3+251*u^2+1018*u+1320 ≠ 0 := by
  apply ne_of_gt
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_polynomial_412 (a u : ℤ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    a^3*u-3*a^3+5*a^2*u^2+40*a^2*u+15*a^2+4*a*u^3+71*a*u^2+
    347*a*u+312*a+u^4+26*u^3+239*u^2+862*u+840 ≠ 0 := by
  by_cases h3 : 3 ≤ u
  · have he : a^3*u-3*a^3+5*a^2*u^2+40*a^2*u+15*a^2+4*a*u^3+71*a*u^2+
        347*a*u+312*a+u^4+26*u^3+239*u^2+862*u+840 =
        a^3*(u-3)+5*a^2*u^2+40*a^2*u+15*a^2+4*a*u^3+71*a*u^2+
        347*a*u+312*a+u^4+26*u^3+239*u^2+862*u+840 := by ring
    rw [he]
    have : 0 ≤ u-3 := by omega
    apply ne_of_gt
    positivity
  · have hu2 : u ≤ 2 := by omega
    interval_cases u
    · convert no_cubic_mod9 a using 1; ring
    · convert no_cubic1_mod11 a using 1; ring
    · convert no_cubic2_mod11 a using 1; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_two (n a : ℕ) (ha : a+2 ≤ n) :
    (n.choose (a+2):ℤ)*((a:ℤ)+1)*((a:ℤ)+2) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1) := by
  have h₀ := choose_step n a (by omega)
  have h₁ := choose_step n (a+1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁
  have h₁' : (n.choose (a+2):ℤ)*((a:ℤ)+2) = (n.choose (a+1):ℤ)*((n:ℤ)-a-1) := by
    convert h₁ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*h₁' + ((n:ℤ)-a-1)*h₀

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_three (n a : ℕ) (ha : a+3 ≤ n) :
    (n.choose (a+3):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) := by
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_step n (a+2) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₃
  have h₃' : (n.choose (a+3):ℤ)*((a:ℤ)+3) = (n.choose (a+2):ℤ)*((n:ℤ)-a-2) := by
    convert h₃ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*h₃' + ((n:ℤ)-a-2)*h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_four (n a : ℕ) (ha : a+4 ≤ n) :
    (n.choose (a+4):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) := by
  have h₃ := choose_clear_three n a (by omega)
  have h₄ := choose_step n (a+3) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₄
  have h₄' : (n.choose (a+4):ℤ)*((a:ℤ)+4) = (n.choose (a+3):ℤ)*((n:ℤ)-a-3) := by
    convert h₄ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*h₄' + ((n:ℤ)-a-3)*h₃

/- A span-three collision with the lower interior coefficient repeated is impossible. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_lower_double_span_three (n a : ℕ) (ha : 2*(a+3) ≤ n) :
    n.choose a + n.choose (a+3) ≠ 2*n.choose (a+1) := by
  intro hc
  have hc' : (n.choose a:ℤ)+(n.choose (a+3):ℤ) = 2*(n.choose (a+1):ℤ) := by exact_mod_cast hc
  have h₀ := choose_step n a (by omega)
  have h₃ := choose_clear_three n a (by omega)
  have hz : (n.choose a:ℤ)*(((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) -
      2*((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3)) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*hc' - h₃ +
      2*((a:ℤ)+2)*((a:ℤ)+3)*h₀
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hp := (mul_eq_zero.mp hz).resolve_left hb
  let u : ℤ := (n:ℤ)-2*a-6
  have hu : 0 ≤ u := by dsimp [u]; omega
  have he : ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) -
      2*((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3) =
      (a:ℤ)^2*u-(a:ℤ)^2+3*a*u^2+20*a*u+13*a+u^3+15*u^2+62*u+54 := by dsimp [u]; ring
  rw [he] at hp
  exact no_polynomial_311 (a:ℤ) u (by positivity) hu hp

/- A span-four collision with the lowest interior coefficient repeated is impossible. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_lower_double_span_four (n a : ℕ) (ha : 2*(a+4) ≤ n) :
    n.choose a + n.choose (a+4) ≠ 2*n.choose (a+1) := by
  intro hc
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ) = 2*(n.choose (a+1):ℤ) := by exact_mod_cast hc
  have h₀ := choose_step n a (by omega)
  have h₄ := choose_clear_four n a (by omega)
  have hz : (n.choose a:ℤ)*(((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) -
      2*((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*hc' - h₄ +
      2*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*h₀
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hp := (mul_eq_zero.mp hz).resolve_left hb
  let u : ℤ := (n:ℤ)-2*a-8
  have hu : 0 ≤ u := by dsimp [u]; omega
  have he : ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) -
      2*((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) =
      2*(a:ℤ)^3*u+2*(a:ℤ)^3+6*(a:ℤ)^2*u^2+60*(a:ℤ)^2*u+90*(a:ℤ)^2+4*a*u^3+78*a*u^2+
      450*a*u+652*a+u^4+26*u^3+251*u^2+1018*u+1320 := by dsimp [u]; ring
  rw [he] at hp
  exact no_polynomial_411 (a:ℤ) u (by positivity) hu hp

/- A span-four collision with the two lowest interior coefficients is impossible. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_lower_pair_span_four (n a : ℕ) (ha : 2*(a+4) ≤ n) :
    n.choose a + n.choose (a+4) ≠ n.choose (a+1)+n.choose (a+2) := by
  intro hc
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ) = (n.choose (a+1):ℤ)+(n.choose (a+2):ℤ) := by exact_mod_cast hc
  have h₀ := choose_step n a (by omega)
  have h₂ := choose_clear_two n a (by omega)
  have h₄ := choose_clear_four n a (by omega)
  have hz : (n.choose a:ℤ)*(((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) -
      ((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) -
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((a:ℤ)+3)*((a:ℤ)+4)) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*hc' - h₄ +
      ((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*h₀ + ((a:ℤ)+3)*((a:ℤ)+4)*h₂
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hp := (mul_eq_zero.mp hz).resolve_left hb
  let u : ℤ := (n:ℤ)-2*a-8
  have hu : 0 ≤ u := by dsimp [u]; omega
  have he : ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) +
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) -
      ((n:ℤ)-a)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) -
      ((n:ℤ)-a)*((n:ℤ)-a-1)*((a:ℤ)+3)*((a:ℤ)+4) =
      (a:ℤ)^3*u-3*(a:ℤ)^3+5*(a:ℤ)^2*u^2+40*(a:ℤ)^2*u+15*(a:ℤ)^2+4*a*u^3+71*a*u^2+
      347*a*u+312*a+u^4+26*u^3+239*u^2+862*u+840 := by dsimp [u]; ring
  rw [he] at hp
  exact no_polynomial_412 (a:ℤ) u (by positivity) hu hp

end PascalCollisionAudit


namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev square_offset_two (n a : ℕ) (ha : a+2 ≤ n)
    (hc : n.choose a + n.choose (a+2) = 2*n.choose (a+1)) :
    ((n:ℤ)-2*a-2)^2 = (n:ℤ)+2 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+2):ℤ)=2*(n.choose (a+1):ℤ) := by exact_mod_cast hc
  have h₀ := choose_step n a (by omega)
  have h₂ := choose_clear_two n a ha
  have hz : (n.choose a:ℤ)*(((n:ℤ)-2*a-2)^2-(n:ℤ)-2) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*hc' - h₂ + 2*((a:ℤ)+2)*h₀
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hp := (mul_eq_zero.mp hz).resolve_left hb
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev square_offset_three (n a : ℕ) (ha : a+3 ≤ n)
    (hc : n.choose a + n.choose (a+3) = n.choose (a+1)+n.choose (a+2)) :
    ((n:ℤ)-2*a-3)^2 = (n:ℤ)+3 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+3):ℤ)=(n.choose (a+1):ℤ)+(n.choose (a+2):ℤ) := by exact_mod_cast hc
  have h₀ := choose_step n a (by omega)
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_clear_three n a ha
  have hz : (n.choose a:ℤ)*((n:ℤ)+1)*(((n:ℤ)-2*a-3)^2-(n:ℤ)-3) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*hc' - h₃ +
      ((a:ℤ)+2)*((a:ℤ)+3)*h₀ + ((a:ℤ)+3)*h₂
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hn : (n:ℤ)+1 ≠ 0 := by omega
  have hp := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hb hn)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev square_offset_four (n a : ℕ) (ha : a+4 ≤ n)
    (hc : n.choose a + n.choose (a+4) = 2*n.choose (a+2)) :
    ((n:ℤ)-2*a-4)^2 = (n:ℤ)+4 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ)=2*(n.choose (a+2):ℤ) := by exact_mod_cast hc
  have h₂ := choose_clear_two n a (by omega)
  have h₄ := choose_clear_four n a ha
  have hz : (n.choose a:ℤ)*((n:ℤ)+1)*((n:ℤ)+2)*(((n:ℤ)-2*a-4)^2-(n:ℤ)-4) = 0 := by
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*hc' - h₄ +
      2*((a:ℤ)+3)*((a:ℤ)+4)*h₂
  have hb : (n.choose a:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  have hn₁ : (n:ℤ)+1 ≠ 0 := by omega
  have hn₂ : (n:ℤ)+2 ≠ 0 := by omega
  have hp := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hb hn₁) hn₂)
  omega

/- The three square-offset families already present in A394957. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def KnownSquareOffset (n : ℕ) : Prop :=
  ∃ d : ℤ, (n:ℤ)+2=d^2 ∨ (n:ℤ)+3=d^2 ∨ (n:ℤ)+4=d^2

/- Every collision of width at most four is a known square-offset family or one of
exactly three residual shapes. This is a partial classification, not the full conjecture. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev short_collision_classification (n a h b c : ℕ)
    (hh : 2 ≤ h) (hh4 : h ≤ 4) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c < h)
    (ha : 2*(a+h) ≤ n)
    (he : n.choose a+n.choose (a+h)=n.choose (a+b)+n.choose (a+c)) :
    KnownSquareOffset n ∨
      (h=3 ∧ b=2 ∧ c=2) ∨ (h=4 ∧ b=2 ∧ c=3) ∨ (h=4 ∧ b=3 ∧ c=3) := by
  by_cases h2 : h=2
  · subst h
    have hb' : b=1 := by omega
    have hc' : c=1 := by omega
    subst b; subst c
    left
    exact ⟨(n:ℤ)-2*a-2, Or.inl (square_offset_two n a (by omega) (by simpa only [two_mul] using he)).symm⟩
  by_cases h3 : h=3
  · subst h
    by_cases hb1 : b=1
    · subst b
      by_cases hc1 : c=1
      · subst c
        exact False.elim (no_lower_double_span_three n a ha (by simpa only [two_mul] using he))
      · have hc2 : c=2 := by omega
        subst c
        left
        exact ⟨(n:ℤ)-2*a-3, Or.inr (Or.inl (square_offset_three n a (by omega) he).symm)⟩
    · have hb2 : b=2 := by omega
      have hc2 : c=2 := by omega
      exact Or.inr (Or.inl ⟨rfl,hb2,hc2⟩)
  have h4 : h=4 := by omega
  subst h
  by_cases hb1 : b=1
  · subst b
    by_cases hc1 : c=1
    · subst c
      exact False.elim (no_lower_double_span_four n a ha (by simpa only [two_mul] using he))
    by_cases hc2 : c=2
    · subst c
      exact False.elim (no_lower_pair_span_four n a ha he)
    have hc3 : c=3 := by omega
    subst c
    exact False.elim (no_span_four_collision_all n a (by omega) he)
  by_cases hb2 : b=2
  · subst b
    by_cases hc2 : c=2
    · subst c
      left
      exact ⟨(n:ℤ)-2*a-4, Or.inr (Or.inr (square_offset_four n a (by omega) (by simpa only [two_mul] using he)).symm)⟩
    have hc3 : c=3 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hc3⟩))
  have hb3 : b=3 := by omega
  have hc3 : c=3 := by omega
  exact Or.inr (Or.inr (Or.inr ⟨rfl,hb3,hc3⟩))

end PascalCollisionAudit


namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_le_in_first_half (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction hij using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (lt_of_lt_of_le hk hj)).trans ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev strict_lower_double_span_four (n a : ℕ) (ha : 2*(a+4) ≤ n) :
    2*n.choose (a+1) < n.choose a+n.choose (a+4) := by
  have h₀ := choose_step n a (by omega)
  have h₄ := choose_clear_four n a (by omega)
  let u : ℤ := (n:ℤ)-2*a-8
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hp : 0 < 2*(a:ℤ)^3*u+2*(a:ℤ)^3+6*(a:ℤ)^2*u^2+60*(a:ℤ)^2*u+90*(a:ℤ)^2+4*a*u^3+78*a*u^2+
      450*a*u+652*a+u^4+26*u^3+251*u^2+1018*u+1320 := by positivity
  have hb : 0 < (n.choose a:ℤ) := by exact_mod_cast Nat.choose_pos (show a≤n by omega)
  have he : (n.choose a:ℤ)*(2*(a:ℤ)^3*u+2*(a:ℤ)^3+6*(a:ℤ)^2*u^2+60*(a:ℤ)^2*u+90*(a:ℤ)^2+4*a*u^3+78*a*u^2+
      450*a*u+652*a+u^4+26*u^3+251*u^2+1018*u+1320) =
      (((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4))*
      ((n.choose a:ℤ)+(n.choose (a+4):ℤ)-2*(n.choose (a+1):ℤ)) := by
    dsimp [u]
    linear_combination -h₄ + 2*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*h₀
  have hprod := mul_pos hb hp
  rw [he] at hprod
  have hd : 0 < ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) := by positivity
  have hh := (mul_pos_iff_of_pos_left hd).mp hprod
  have hcast : 2*(n.choose (a+1):ℤ) < (n.choose a:ℤ)+(n.choose (a+4):ℤ) := by omega
  exact_mod_cast hcast

/- For every width at least four, the lowest interior coefficient cannot be the repeated summand. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev strict_lower_double_all_widths (n a h : ℕ) (hh : 4 ≤ h) (ha : 2*(a+h) ≤ n) :
    2*n.choose (a+1) < n.choose a+n.choose (a+h) := by
  have hs := strict_lower_double_span_four n a (by omega)
  have hm := choose_le_in_first_half n (a+4) (a+h) (by omega) (by omega)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_five (n a : ℕ) (ha : a+5 ≤ n) :
    (n.choose (a+5):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*((a:ℤ)+5) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3)*((n:ℤ)-a-4) := by
  have h₄ := choose_clear_four n a (by omega)
  have h₅ := choose_step n (a+4) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₅
  have h₅' : (n.choose (a+5):ℤ)*((a:ℤ)+5) = (n.choose (a+4):ℤ)*((n:ℤ)-a-4) := by
    convert h₅ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*h₅' + ((n:ℤ)-a-4)*h₄

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev strict_lower_pair_span_five (n a : ℕ) (ha : 2*(a+5) ≤ n) :
    n.choose (a+1)+n.choose (a+2) < n.choose a+n.choose (a+5) := by
  have h₀ := choose_step n a (by omega)
  have h₂ := choose_clear_two n a (by omega)
  have h₅ := choose_clear_five n a (by omega)
  let u : ℤ := (n:ℤ)-2*a-10
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hp : 0 < 2*(a:ℤ)^4*u + 9*(a:ℤ)^3*u^2 + 103*(a:ℤ)^3*u + 144*(a:ℤ)^3 +
      10*(a:ℤ)^2*u^3 + 228*(a:ℤ)^2*u^2 + 1512*(a:ℤ)^2*u + 2328*(a:ℤ)^2 +
      5*a*u^4 + 160*a*u^3 + 1858*a*u^2 + 8833*a*u + 12768*a +
      u^5 + 40*u^4 + 635*u^3 + 4940*u^2 + 18264*u + 23760 := by positivity
  have hb : 0 < (n.choose a:ℤ) := by exact_mod_cast Nat.choose_pos (show a≤n by omega)
  have he : (n.choose a:ℤ)*(2*(a:ℤ)^4*u + 9*(a:ℤ)^3*u^2 + 103*(a:ℤ)^3*u + 144*(a:ℤ)^3 +
      10*(a:ℤ)^2*u^3 + 228*(a:ℤ)^2*u^2 + 1512*(a:ℤ)^2*u + 2328*(a:ℤ)^2 +
      5*a*u^4 + 160*a*u^3 + 1858*a*u^2 + 8833*a*u + 12768*a +
      u^5 + 40*u^4 + 635*u^3 + 4940*u^2 + 18264*u + 23760) =
      (((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*((a:ℤ)+5))*
      ((n.choose a:ℤ)+(n.choose (a+5):ℤ)-(n.choose (a+1):ℤ)-(n.choose (a+2):ℤ)) := by
    dsimp [u]
    linear_combination -h₅ + ((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*((a:ℤ)+5)*h₀ +
      ((a:ℤ)+3)*((a:ℤ)+4)*((a:ℤ)+5)*h₂
  have hprod := mul_pos hb hp
  rw [he] at hprod
  have hd : 0 < ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*((a:ℤ)+5) := by positivity
  have hh := (mul_pos_iff_of_pos_left hd).mp hprod
  have hcast : (n.choose (a+1):ℤ)+(n.choose (a+2):ℤ) < (n.choose a:ℤ)+(n.choose (a+5):ℤ) := by omega
  exact_mod_cast hcast

/- For every width at least five, the two lowest interior coefficients give a strictly smaller sum. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev strict_lower_pair_all_widths (n a h : ℕ) (hh : 5 ≤ h) (ha : 2*(a+h) ≤ n) :
    n.choose (a+1)+n.choose (a+2) < n.choose a+n.choose (a+h) := by
  have hs := strict_lower_pair_span_five n a (by omega)
  have hm := choose_le_in_first_half n (a+5) (a+h) (by omega) (by omega)
  omega

end PascalCollisionAudit


namespace PascalResidual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def cubic (a n : ℤ) : ℤ :=
  -2*a^3+7*a^2*n-5*a^2-5*a*n^2+20*a*n+3*a+n^3-9*n^2+8*n+6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev zero_a_impossible (n : ℤ) : cubic 0 n ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 5)) h
  have hm' : (n:ZMod 5)^3-9*(n:ZMod 5)^2+8*(n:ZMod 5)+6=0 := by
    simpa [cubic] using hm
  have ht : ∀ z : ZMod 5, z^3-9*z^2+8*z+6≠0 := by decide +kernel
  exact ht _ hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev u_bound (a u : ℤ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h : -(u+4)*a^2+(u^2-10*u-20)*a+u^3-19*u-24=0) : a<2*u := by
  by_contra hb
  have hv : 0 ≤ a-2*u := by omega
  have he : -(u+4)*a^2+(u^2-10*u-20)*a+u^3-19*u-24 =
    -(u^3+3*u^2*(a-2*u)+36*u^2+u*(a-2*u)^2+26*u*(a-2*u)+59*u+
      4*(a-2*u)^2+20*(a-2*u)+24) := by ring
  have hp : 0 < u^3+3*u^2*(a-2*u)+36*u^2+u*(a-2*u)^2+26*u*(a-2*u)+59*u+
      4*(a-2*u)^2+20*(a-2*u)+24 := by positivity
  rw [he] at h
  omega

/- Every admissible cubic solution has a bounded auxiliary integer k. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bounded_parameter (a n : ℤ) (ha : 0 ≤ a) (hn : 2*(a+3)≤n)
    (h : cubic a n = 0) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ 71 ∧
      k*(n-2*a+1)=36*a-12 ∧
      (-k^2+36*k+1296)*a^2+(-18*k^2-444*k-864)*a+
        k^3+29*k^2+144*k+144=0 := by
  have ha0 : a≠0 := by
    intro hz
    subst a
    exact zero_a_impossible n h
  have ha1 : 1 ≤ a := by omega
  unfold cubic at h
  let u := n-2*a-3
  have hu : 3 ≤ u := by dsimp [u]; omega
  have hcu : -(u+4)*a^2+(u^2-10*u-20)*a+u^3-19*u-24=0 := by
    dsimp [u]
    linear_combination h
  have hau : a < 2*u := u_bound a u ha (by omega) hcu
  let k := -(n^2-3*a*n+a^2-10*n+3*a+18)
  have hkrel : k*(n-2*a+1)=36*a-12 := by
    dsimp [k]
    linear_combination -h
  have hkrel' : k*(u+4)=36*a-12 := by
    convert hkrel using 1 <;> dsimp [u] <;> ring
  have hkpos : 1 ≤ k := by
    by_contra hk
    have hk0 : k≤0 := by omega
    have hm := mul_nonpos_of_nonpos_of_nonneg hk0 (show 0≤u+4 by omega)
    nlinarith only [hm, hkrel', ha1]
  have hkle : k ≤ 71 := by
    by_contra hk
    have hk72 : 0≤k-72 := by omega
    have hm := mul_nonneg hk72 (show 0≤u+4 by omega)
    nlinarith only [hm, hkrel', hau]
  refine ⟨k,hkpos,hkle,hkrel,?_⟩
  have hq : n^2-3*a*n+a^2-10*n+3*a+18+k=0 := by dsimp [k]; ring
  linear_combination k^2*hq - (k*n+(2*k+36)*a-k-12-3*a*k-10*k)*hkrel

end PascalResidual

namespace PascalResidual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_step (n a : ℕ) (ha : a ≤ n) :
    (n.choose (a+1) : ℤ) * ((a:ℤ)+1) = (n.choose a : ℤ) * ((n:ℤ)-a) := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq n a)
  push_cast [ha] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_two (n a : ℕ) (ha : a+2 ≤ n) :
    (n.choose (a+2):ℤ)*((a:ℤ)+1)*((a:ℤ)+2) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1) := by
  have h₀ := choose_step n a (by omega)
  have h₁ := choose_step n (a+1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁
  have h₁' : (n.choose (a+2):ℤ)*((a:ℤ)+2) = (n.choose (a+1):ℤ)*((n:ℤ)-a-1) := by
    convert h₁ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*h₁' + ((n:ℤ)-a-1)*h₀

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_three (n a : ℕ) (ha : a+3 ≤ n) :
    (n.choose (a+3):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) := by
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_step n (a+2) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₃
  have h₃' : (n.choose (a+3):ℤ)*((a:ℤ)+3) = (n.choose (a+2):ℤ)*((n:ℤ)-a-2) := by
    convert h₃ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*h₃' + ((n:ℤ)-a-2)*h₂

/- Exact bridge from the actual binomial equality; no polynomial equation is assumed. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev binomial_collision_cubic (n a : ℕ) (ha : a+3 ≤ n)
    (hc : n.choose a+n.choose (a+3)=2*n.choose (a+2)) :
    cubic (a:ℤ) (n:ℤ)=0 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+3):ℤ)=2*(n.choose (a+2):ℤ) := by
    exact_mod_cast hc
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_clear_three n a ha
  have hz : (n.choose a:ℤ)*cubic (a:ℤ) (n:ℤ)=0 := by
    unfold cubic
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*hc' - h₃ +
      2*((a:ℤ)+3)*h₂
  have hb : (n.choose a:ℤ)≠0 := by
    exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  exact (mul_eq_zero.mp hz).resolve_left hb

end PascalResidual


namespace PascalCubicFinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def quad {R : Type*} [CommRing R] (k a : R) : R :=
  (-k^2+36*k+1296)*a^2 + (-18*k^2-444*k-864)*a + k^3+29*k^2+144*k+144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_root_mod (k : ℤ) (m : ℕ)
    (hm : ∀ x : ZMod m, quad (k : ZMod m) x ≠ 0) (a : ℤ) : quad k a ≠ 0 := by
  intro h
  have hh := congrArg (Int.castRingHom (ZMod m)) h
  have hh' : quad (k : ZMod m) (a : ZMod m) = 0 := by simpa [quad] using hh
  exact hm (a : ZMod m) hh'

/- Exact finite certificate for the 71 possible integer parameters of the residual cubic. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev classify (k a : ℤ) (hk1 : 1 ≤ k) (hk71 : k ≤ 71) (hp : quad k a = 0) :
    (k=11 ∧ a=4) ∨ (k=48 ∧ a=3) := by
  interval_cases k
  · exact False.elim (no_root_mod 1 37 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 2 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 3 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 4 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 5 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 6 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 7 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 8 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 9 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 10 7 (by decide +kernel) a hp)
  · have hf : (a-4)*(1571*a-1642)=0 := by
      unfold quad at hp
      linear_combination hp
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl ⟨rfl, by omega⟩
    · omega
  · exact False.elim (no_root_mod 12 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 13 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 14 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 15 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 16 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 17 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 18 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 19 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 20 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 21 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 22 29 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 23 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 24 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 25 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 26 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 27 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 28 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 29 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 30 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 31 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 32 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 33 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 34 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 35 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 36 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 37 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 38 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 39 31 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 40 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 41 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 42 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 43 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 44 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 45 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 46 43 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 47 13 (by decide +kernel) a hp)
  · have hf : 144*((a-3)*(5*a-427))=0 := by
      unfold quad at hp
      linear_combination hp
    have hf' := (mul_eq_zero.mp hf).resolve_left (by norm_num : (144:ℤ) ≠ 0)
    rcases mul_eq_zero.mp hf' with h | h
    · exact Or.inr ⟨rfl, by omega⟩
    · omega
  · exact False.elim (no_root_mod 49 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 50 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 51 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 52 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 53 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 54 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 55 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 56 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 57 37 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 58 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 59 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 60 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 61 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 62 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 63 11 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 64 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 65 23 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 66 7 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 67 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 68 13 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 69 19 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 70 17 (by decide +kernel) a hp)
  · exact False.elim (no_root_mod 71 17 (by decide +kernel) a hp)

end PascalCubicFinite

namespace PascalResidual

/- Complete classification of the residual span-three, upper-double collision,
valid in every Pascal row: the sole increasing-half collision is (n,a)=(19,4). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev upper_double_span_three_iff (n a : ℕ) (ha : 2*(a+3) ≤ n) :
    n.choose a+n.choose (a+3)=2*n.choose (a+2) ↔ n=19 ∧ a=4 := by
  constructor
  · intro hc
    have hn : 2*((a:ℤ)+3)≤(n:ℤ) := by exact_mod_cast ha
    have hcu := binomial_collision_cubic n a (by omega) hc
    obtain ⟨k,hk1,hk71,hkr,hkq⟩ := bounded_parameter (a:ℤ) (n:ℤ) (by positivity) hn hcu
    change PascalCubicFinite.quad k (a:ℤ)=0 at hkq
    rcases PascalCubicFinite.classify k (a:ℤ) hk1 hk71 hkq with h | h
    · obtain ⟨hk,ha4⟩ := h
      rw [hk,ha4] at hkr
      have hn19 : (n:ℤ)=19 := by omega
      exact ⟨by exact_mod_cast hn19, by exact_mod_cast ha4⟩
    · obtain ⟨hk,ha3⟩ := h
      rw [hk,ha3] at hkr
      omega
  · rintro ⟨rfl,rfl⟩
    decide +kernel

end PascalResidual


namespace PascalCollisionAudit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev lower_double_span_two_iff (n a : ℕ) (ha : a+2 ≤ n) :
    n.choose a+n.choose (a+2)=2*n.choose (a+1) ↔
      ((n:ℤ)-2*a-2)^2=(n:ℤ)+2 := by
  constructor
  · exact square_offset_two n a ha
  · intro hs
    have h₀ := choose_step n a (by omega)
    have h₂ := choose_clear_two n a ha
    have he : (((a:ℤ)+1)*((a:ℤ)+2))*
        ((n.choose a:ℤ)+(n.choose (a+2):ℤ)-2*(n.choose (a+1):ℤ)) =
        (n.choose a:ℤ)*(((n:ℤ)-2*a-2)^2-(n:ℤ)-2) := by
      linear_combination h₂ - 2*((a:ℤ)+2)*h₀
    have hz : (((a:ℤ)+1)*((a:ℤ)+2))*
        ((n.choose a:ℤ)+(n.choose (a+2):ℤ)-2*(n.choose (a+1):ℤ)) = 0 := by
      rw [he,hs]
      ring
    have hd : ((a:ℤ)+1)*((a:ℤ)+2) ≠ 0 := by positivity
    have hp := (mul_eq_zero.mp hz).resolve_left hd
    have hh : (n.choose a:ℤ)+(n.choose (a+2):ℤ)=2*(n.choose (a+1):ℤ) := by omega
    exact_mod_cast hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev lower_pair_span_three_iff (n a : ℕ) (ha : a+3 ≤ n) :
    n.choose a+n.choose (a+3)=n.choose (a+1)+n.choose (a+2) ↔
      ((n:ℤ)-2*a-3)^2=(n:ℤ)+3 := by
  constructor
  · exact square_offset_three n a ha
  · intro hs
    have h₀ := choose_step n a (by omega)
    have h₂ := choose_clear_two n a (by omega)
    have h₃ := choose_clear_three n a ha
    have he : (((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3))*
        ((n.choose a:ℤ)+(n.choose (a+3):ℤ)-(n.choose (a+1):ℤ)-(n.choose (a+2):ℤ)) =
        (n.choose a:ℤ)*((n:ℤ)+1)*(((n:ℤ)-2*a-3)^2-(n:ℤ)-3) := by
      linear_combination h₃ - ((a:ℤ)+2)*((a:ℤ)+3)*h₀ - ((a:ℤ)+3)*h₂
    have hz : (((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3))*
        ((n.choose a:ℤ)+(n.choose (a+3):ℤ)-(n.choose (a+1):ℤ)-(n.choose (a+2):ℤ)) = 0 := by
      rw [he,hs]
      ring
    have hd : ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) ≠ 0 := by positivity
    have hp := (mul_eq_zero.mp hz).resolve_left hd
    have hh : (n.choose a:ℤ)+(n.choose (a+3):ℤ)=(n.choose (a+1):ℤ)+(n.choose (a+2):ℤ) := by omega
    exact_mod_cast hh

/- Complete iff classification of all collision shapes of width at most three. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev width_le_three_iff (n a h b c : ℕ)
    (hh : 2 ≤ h) (hh3 : h ≤ 3) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c < h)
    (ha : 2*(a+h) ≤ n) :
    (n.choose a+n.choose (a+h)=n.choose (a+b)+n.choose (a+c)) ↔
      (h=2 ∧ b=1 ∧ c=1 ∧ ((n:ℤ)-2*a-2)^2=(n:ℤ)+2) ∨
      (h=3 ∧ b=1 ∧ c=2 ∧ ((n:ℤ)-2*a-3)^2=(n:ℤ)+3) ∨
      (h=3 ∧ b=2 ∧ c=2 ∧ n=19 ∧ a=4) := by
  by_cases h2 : h=2
  · subst h
    have hb1 : b=1 := by omega
    have hc1 : c=1 := by omega
    subst b; subst c
    simpa [two_mul] using lower_double_span_two_iff n a (by omega)
  have h3 : h=3 := by omega
  subst h
  by_cases hb1 : b=1
  · subst b
    by_cases hc1 : c=1
    · subst c
      constructor
      · intro he
        exact False.elim (no_lower_double_span_three n a ha (by simpa only [two_mul] using he))
      · intro hf
        rcases hf with hf | hf | hf <;> omega
    have hc2 : c=2 := by omega
    subst c
    simpa using lower_pair_span_three_iff n a (by omega)
  have hb2 : b=2 := by omega
  have hc2 : c=2 := by omega
  subst b; subst c
  simpa [two_mul] using PascalResidual.upper_double_span_three_iff n a ha

/- The strengthened width-four necessity theorem leaves only two residual quartics. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev width_le_four_classification (n a h b c : ℕ)
    (hh : 2 ≤ h) (hh4 : h ≤ 4) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c < h)
    (ha : 2*(a+h) ≤ n)
    (he : n.choose a+n.choose (a+h)=n.choose (a+b)+n.choose (a+c)) :
    KnownSquareOffset n ∨ (n=19 ∧ a=4) ∨
      (h=4 ∧ b=2 ∧ c=3) ∨ (h=4 ∧ b=3 ∧ c=3) := by
  rcases short_collision_classification n a h b c hh hh4 hb hbc hc ha he with hs | hs | hs | hs
  · exact Or.inl hs
  · rcases hs with ⟨rfl,rfl,rfl⟩
    exact Or.inr (Or.inl ((PascalResidual.upper_double_span_three_iff n a ha).mp (by simpa only [two_mul] using he)))
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr hs))

/- Complete exclusion of repetition at the first inner index for every width at least three. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_lower_double_width_ge_three (n a h : ℕ) (hh : 3 ≤ h) (ha : 2*(a+h) ≤ n) :
    n.choose a+n.choose (a+h) ≠ 2*n.choose (a+1) := by
  by_cases h3 : h=3
  · subst h
    exact no_lower_double_span_three n a ha
  exact ne_of_gt (strict_lower_double_all_widths n a h (by omega) ha)

/- Complete exclusion of the first two inner indices for every width at least four. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_lower_pair_width_ge_four (n a h : ℕ) (hh : 4 ≤ h) (ha : 2*(a+h) ≤ n) :
    n.choose a+n.choose (a+h) ≠ n.choose (a+1)+n.choose (a+2) := by
  by_cases h4 : h=4
  · subst h
    exact no_lower_pair_span_four n a ha
  exact ne_of_gt (strict_lower_pair_all_widths n a h (by omega) ha)

end PascalCollisionAudit


-- Source module: PascalQuartic433

namespace PascalQuartic433

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def F (a n : ℤ) : ℤ :=
  4*a^4 - 10*a^3*n + 30*a^3 + 12*a^2*n^2 - 54*a^2*n + 74*a^2 - 6*a*n^3 + 48*a*n^2 - 74*a*n + 72*a + n^4 - 14*n^3 + 35*n^2 - 22*n + 24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def S (a n : ℤ) : ℤ :=
  -6*a^4 + 12*a^3*n - 122*a^3 - 12*a^2*n^2 + 214*a^2*n - 596*a^2 + 3*a*n^3 - 199*a*n^2 + 678*a*n - 912*a + 40*n^3 - 466*n^2 + 232*n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def R (a k : ℤ) : ℤ :=
  -6*a^4*k^3 + 33048*a^4*k^2 + 26796960*a^4*k + 5149090944*a^4 - 170*a^3*k^3 + 286200*a^3*k^2 + 280984320*a^3*k + 56887280640*a^3 - 1200*a^2*k^3 + 720864*a^2*k^2 + 1028170368*a^2*k + 223827131520*a^2 - 3210*a*k^3 + 186420*a*k^2 + 1474752960*a*k + 362131948800*a + k^4 - 1868*k^3 - 487356*k^2 + 643663008*k + 193670977536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def U (a n k : ℤ) : ℤ :=
  17496*a^4*k + 11536992*a^4 - 18*a^3*k^2*n - 72*a^3*k^2 + 76680*a^3*k*n + 468720*a^3*k + 24097824*a^3*n + 298277856*a^3 + 9*a^2*k^2*n^2 - 588*a^2*k^2*n - 1830*a^2*k^2 - 27216*a^2*k*n^2 + 1480932*a^2*k*n + 3880692*a^2*k - 9552816*a^2*n^2 + 489262032*a^2*n + 2418005664*a^2 + 240*a*k^2*n^2 - 5756*a*k^2*n - 13964*a*k^2 - 405000*a*k*n^2 + 6125604*a*k*n + 10812516*a*k - 152740080*a*n^2 + 2338016400*a*n + 7573969440*a + 1600*k^2*n^2 - 14880*k^2*n - 28604*k^2 - 561600*k*n^2 + 5931600*k*n + 8514456*k - 338256000*n^2 + 3150433440*n + 8069624064

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def V (a n k : ℤ) : ℤ :=
  11664*a^4*k + 7691328*a^4 - 12*a^3*k^2*n - 48*a^3*k^2 + 45288*a^3*k*n + 162792*a^3*k + 12219552*a^3*n + 100146528*a^3 + 12*a^2*k^2*n^2 - 214*a^2*k^2*n - 604*a^2*k^2 - 43704*a^2*k*n^2 + 252768*a^2*k*n + 677784*a^2*k - 14401152*a^2*n^2 + 71853984*a^2*n + 445364640*a^2 - 3*a*k^2*n^3 + 199*a*k^2*n^2 - 678*a*k^2*n - 2298*a*k^2 + 9072*a*k*n^3 - 189996*a*k*n^2 + 373656*a*k*n + 877428*a*k + 3184272*a*n^3 - 76082976*a*n^2 + 102296880*a*n + 783827424*a + k^3 - 40*k^2*n^3 + 466*k^2*n^2 - 232*k^2*n - 1868*k^2 + 14040*k*n^3 - 181284*k*n^2 + 161208*k*n + 199140*k + 8456400*n^3 - 98633376*n^2 - 1240848*n + 439316064

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bezout (a n k : ℤ) : R a k = U a n k * F a n + V a n k * (S a n+k) := by
  unfold R U V F S
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev rational_identity (a n : ℤ) :
    (n-2*a-1)^2*S a n +
      12*(162*a^2+206*a*(n-2*a-1)+270*a+45*(n-2*a-1)^2+125*(n-2*a-1)+108) =
    (-6*a^2+3*a*n-83*a+40*n+14)*F a n := by
  unfold S F
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev range_bound (a D : ℤ) (ha : 0≤a) (hD : 7≤D)
    (h : -2*a^3*D-30*a^2*D+36*a^2+2*a*D^3-30*a*D^2+60*a+
      D^4-10*D^3-D^2+10*D+24=0) : a<2*D := by
  by_contra hbad
  let t := D-7
  let v := a-2*D
  have ht : 0≤t := by dsimp [t]; omega
  have hv : 0≤v := by dsimp [v]; omega
  have he : -2*a^3*D-30*a^2*D+36*a^2+2*a*D^3-30*a*D^2+60*a+
      D^4-10*D^3-D^2+10*D+24 =
    -(11*t^4+22*t^3*v+498*t^3+12*t^2*v^2+612*t^2*v+7081*t^2+
      2*t*v^3+198*t*v^2+5190*t*v+40890*t+14*v^3+762*v^2+13828*v+83640) := by
    dsimp [t,v]
    ring
  have hp : 0<11*t^4+22*t^3*v+498*t^3+12*t^2*v^2+612*t^2*v+7081*t^2+
      2*t*v^3+198*t*v^2+5190*t*v+40890*t+14*v^3+762*v^2+13828*v+83640 := by positivity
  rw [he] at h
  omega

/- Every first-half quartic solution yields one of finitely many integer Runge parameters. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bounded_parameter (a n : ℤ) (ha : 0≤a) (hn : 2*(a+4)≤n)
    (hf : F a n=0) : ∃ k : ℤ, 1≤k ∧ k≤14436 ∧ R a k=0 := by
  let D := n-2*a-1
  have hD : 7≤D := by dsimp [D]; omega
  have hcurve : -2*a^3*D-30*a^2*D+36*a^2+2*a*D^3-30*a*D^2+60*a+
      D^4-10*D^3-D^2+10*D+24=0 := by
    dsimp [D]
    unfold F at hf
    linear_combination hf
  have haD := range_bound a D ha hD hcurve
  let k := -S a n
  have hr : k*D^2 = 12*(162*a^2+206*a*D+270*a+45*D^2+125*D+108) := by
    have hident := rational_identity a n
    rw [hf] at hident
    dsimp [k,D]
    nlinarith only [hident]
  have hP : 0<162*a^2+206*a*D+270*a+45*D^2+125*D+108 := by positivity
  have hDD : 0<D^2 := by positivity
  have hkp : 1≤k := by
    have : 0<k*D^2 := by nlinarith only [hr,hP]
    have : 0<k := (mul_pos_iff_of_pos_right hDD).mp this
    omega
  have ha2 : a^2≤4*D^2 := by
    have hm := mul_nonneg (show 0≤2*D-a by omega) (show 0≤2*D+a by omega)
    nlinarith only [hm]
  have had : a*D≤2*D^2 := by
    have hm := mul_nonneg (show 0≤2*D-a by omega) (show 0≤D by omega)
    nlinarith only [hm]
  have hlinear : 665*D≤95*D^2 := by
    have hm := mul_nonneg (show 0≤D-7 by omega) (show 0≤D by omega)
    nlinarith only [hm]
  have hconstant : 108≤3*D^2 := by nlinarith only [hD]
  have hb : k*D^2≤14436*D^2 := by
    nlinarith only [hr,ha2,had,hlinear,hconstant,haD]
  have hkle : k≤14436 := (mul_le_mul_iff_left₀ hDD).mp hb
  refine ⟨k,hkp,hkle,?_⟩
  rw [bezout,hf]
  dsimp [k]
  ring

end PascalQuartic433

namespace PascalQuartic433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_step (n a : ℕ) (ha : a ≤ n) :
    (n.choose (a+1) : ℤ) * ((a:ℤ)+1) = (n.choose a : ℤ) * ((n:ℤ)-a) := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq n a)
  push_cast [ha] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_two (n a : ℕ) (ha : a+2 ≤ n) :
    (n.choose (a+2):ℤ)*((a:ℤ)+1)*((a:ℤ)+2) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1) := by
  have h₀ := choose_step n a (by omega)
  have h₁ := choose_step n (a+1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁
  have h₁' : (n.choose (a+2):ℤ)*((a:ℤ)+2) = (n.choose (a+1):ℤ)*((n:ℤ)-a-1) := by
    convert h₁ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*h₁' + ((n:ℤ)-a-1)*h₀

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_three (n a : ℕ) (ha : a+3 ≤ n) :
    (n.choose (a+3):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) := by
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_step n (a+2) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₃
  have h₃' : (n.choose (a+3):ℤ)*((a:ℤ)+3) = (n.choose (a+2):ℤ)*((n:ℤ)-a-2) := by
    convert h₃ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*h₃' + ((n:ℤ)-a-2)*h₂


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_four (n a : ℕ) (ha : a+4 ≤ n) :
    (n.choose (a+4):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) := by
  have h₃ := choose_clear_three n a (by omega)
  have h₄ := choose_step n (a+3) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₄
  have h₄' : (n.choose (a+4):ℤ)*((a:ℤ)+4) = (n.choose (a+3):ℤ)*((n:ℤ)-a-3) := by
    convert h₄ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*h₄' + ((n:ℤ)-a-3)*h₃

/- Bridge from the exact Pascal-row equality to the Runge quartic. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev binomial_collision_quartic (n a : ℕ) (ha : a+4 ≤ n)
    (hc : n.choose a+n.choose (a+4)=2*n.choose (a+3)) : F (a:ℤ) (n:ℤ)=0 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ)=2*(n.choose (a+3):ℤ) := by exact_mod_cast hc
  have h₃ := choose_clear_three n a (by omega)
  have h₄ := choose_clear_four n a ha
  have hz : (n.choose a:ℤ)*F (a:ℤ) (n:ℤ)=0 := by
    unfold F
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*hc' - h₄ +
      2*((a:ℤ)+4)*h₃
  have hb : (n.choose a:ℤ)≠0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  exact (mul_eq_zero.mp hz).resolve_left hb

end PascalQuartic433

-- Source module: PascalQuarticTables


namespace PascalQuarticFinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def poly {R : Type*} [CommRing R] (a s : R) : R :=
  (6*s^3+33048*s^2-26796960*s+5149090944)*a^4 +
  (170*s^3+286200*s^2-280984320*s+56887280640)*a^3 +
  (1200*s^3+720864*s^2-1028170368*s+223827131520)*a^2 +
  (3210*s^3+186420*s^2-1474752960*s+362131948800)*a +
  s^4+1868*s^3-487356*s^2-643663008*s+193670977536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev exclude_mod (p : ℕ) [NeZero p] (bad : List ℕ)
    (cert : ∀ k : ZMod p, k.val ∈ bad → ∀ a : ZMod p, poly a (-k) ≠ 0)
    (k : ℕ) (a : ℤ) (h : poly a (-(k:ℤ)) = 0) : k % p ∉ bad := by
  intro hbad
  have hm := congrArg (Int.castRingHom (ZMod p)) h
  have hm' : poly (a : ZMod p) (-(k : ZMod p))=0 := by simpa [poly] using hm
  apply cert (k : ZMod p) _ (a : ZMod p) hm'
  simpa only [ZMod.val_natCast] using hbad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad2 : List ℕ := [1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check2 : ∀ k : ZMod 2, k.val ∈ bad2 → ∀ a : ZMod 2, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad7 : List ℕ := [0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check7 : ∀ k : ZMod 7, k.val ∈ bad7 → ∀ a : ZMod 7, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad11 : List ℕ := [0, 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check11 : ∀ k : ZMod 11, k.val ∈ bad11 → ∀ a : ZMod 11, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad13 : List ℕ := [11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check13 : ∀ k : ZMod 13, k.val ∈ bad13 → ∀ a : ZMod 13, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad17 : List ℕ := [0, 8, 12, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check17 : ∀ k : ZMod 17, k.val ∈ bad17 → ∀ a : ZMod 17, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad19 : List ℕ := [4, 7, 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check19 : ∀ k : ZMod 19, k.val ∈ bad19 → ∀ a : ZMod 19, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad23 : List ℕ := [0, 6, 9, 14, 15, 16, 20, 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check23 : ∀ k : ZMod 23, k.val ∈ bad23 → ∀ a : ZMod 23, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad29 : List ℕ := [9, 12, 13, 14, 18, 19, 21, 23, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check29 : ∀ k : ZMod 29, k.val ∈ bad29 → ∀ a : ZMod 29, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad31 : List ℕ := [8, 9, 11, 14, 15, 16, 17, 18, 25, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check31 : ∀ k : ZMod 31, k.val ∈ bad31 → ∀ a : ZMod 31, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad37 : List ℕ := [3, 6, 7, 9, 14, 26, 29, 31, 36]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check37 : ∀ k : ZMod 37, k.val ∈ bad37 → ∀ a : ZMod 37, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad41 : List ℕ := [1, 4, 5, 11, 17, 18, 21, 33, 35, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check41 : ∀ k : ZMod 41, k.val ∈ bad41 → ∀ a : ZMod 41, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad43 : List ℕ := [0, 1, 4, 7, 8, 10, 12, 16, 20, 23, 29, 30, 34, 35, 39, 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check43 : ∀ k : ZMod 43, k.val ∈ bad43 → ∀ a : ZMod 43, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad47 : List ℕ := [1, 3, 10, 14, 19, 20, 24, 25, 29, 35, 36, 41, 42, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check47 : ∀ k : ZMod 47, k.val ∈ bad47 → ∀ a : ZMod 47, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad53 : List ℕ := [4, 5, 7, 13, 14, 15, 17, 21, 23, 24, 27, 28, 31, 33, 35, 41, 42, 46, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check53 : ∀ k : ZMod 53, k.val ∈ bad53 → ∀ a : ZMod 53, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad59 : List ℕ := [0, 1, 2, 3, 6, 7, 8, 17, 18, 20, 28, 30, 37, 38, 39, 45, 49, 50, 52, 55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check59 : ∀ k : ZMod 59, k.val ∈ bad59 → ∀ a : ZMod 59, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad61 : List ℕ := [1, 4, 11, 13, 16, 19, 20, 27, 29, 39, 40, 42, 52, 58, 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check61 : ∀ k : ZMod 61, k.val ∈ bad61 → ∀ a : ZMod 61, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad67 : List ℕ := [1, 19, 20, 22, 25, 28, 31, 33, 36, 43, 47, 56, 64, 66]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check67 : ∀ k : ZMod 67, k.val ∈ bad67 → ∀ a : ZMod 67, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad71 : List ℕ := [5, 9, 16, 20, 21, 29, 50, 55, 58, 64, 67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check71 : ∀ k : ZMod 71, k.val ∈ bad71 → ∀ a : ZMod 71, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad73 : List ℕ := [10, 24, 30, 35, 37, 49, 61, 72]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check73 : ∀ k : ZMod 73, k.val ∈ bad73 → ∀ a : ZMod 73, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad79 : List ℕ := [34, 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check79 : ∀ k : ZMod 79, k.val ∈ bad79 → ∀ a : ZMod 79, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad83 : List ℕ := [57, 71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check83 : ∀ k : ZMod 83, k.val ∈ bad83 → ∀ a : ZMod 83, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad97 : List ℕ := [8, 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check97 : ∀ k : ZMod 97, k.val ∈ bad97 → ∀ a : ZMod 97, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad101 : List ℕ := [17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check101 : ∀ k : ZMod 101, k.val ∈ bad101 → ∀ a : ZMod 101, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad103 : List ℕ := [64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check103 : ∀ k : ZMod 103, k.val ∈ bad103 → ∀ a : ZMod 103, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def bad107 : List ℕ := [7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check107 : ∀ k : ZMod 107, k.val ∈ bad107 → ∀ a : ZMod 107, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def Sieve (k : ℕ) : Prop :=
  k % 2 ∉ bad2 ∧
  k % 7 ∉ bad7 ∧
  k % 11 ∉ bad11 ∧
  k % 13 ∉ bad13 ∧
  k % 17 ∉ bad17 ∧
  k % 19 ∉ bad19 ∧
  k % 23 ∉ bad23 ∧
  k % 29 ∉ bad29 ∧
  k % 31 ∉ bad31 ∧
  k % 37 ∉ bad37 ∧
  k % 41 ∉ bad41 ∧
  k % 43 ∉ bad43 ∧
  k % 47 ∉ bad47 ∧
  k % 53 ∉ bad53 ∧
  k % 59 ∉ bad59 ∧
  k % 61 ∉ bad61 ∧
  k % 67 ∉ bad67 ∧
  k % 71 ∉ bad71 ∧
  k % 73 ∉ bad73 ∧
  k % 79 ∉ bad79 ∧
  k % 83 ∉ bad83 ∧
  k % 97 ∉ bad97 ∧
  k % 101 ∉ bad101 ∧
  k % 103 ∉ bad103 ∧
  k % 107 ∉ bad107


end PascalQuarticFinite

-- Source module: PascalQuarticFinishMask
namespace PascalQuarticFinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask2 : ∀ r : Fin 2, (Nat.testBit 2 r.val=true ↔ r.val ∈ bad2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot2 (k : ℕ) : (!(Nat.testBit 2 (k%2)))=true ↔ k%2 ∉ bad2 := by
  have h := mask2 ⟨k%2, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask7 : ∀ r : Fin 7, (Nat.testBit 1 r.val=true ↔ r.val ∈ bad7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot7 (k : ℕ) : (!(Nat.testBit 1 (k%7)))=true ↔ k%7 ∉ bad7 := by
  have h := mask7 ⟨k%7, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask11 : ∀ r : Fin 11, (Nat.testBit 513 r.val=true ↔ r.val ∈ bad11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot11 (k : ℕ) : (!(Nat.testBit 513 (k%11)))=true ↔ k%11 ∉ bad11 := by
  have h := mask11 ⟨k%11, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask13 : ∀ r : Fin 13, (Nat.testBit 2048 r.val=true ↔ r.val ∈ bad13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot13 (k : ℕ) : (!(Nat.testBit 2048 (k%13)))=true ↔ k%13 ∉ bad13 := by
  have h := mask13 ⟨k%13, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask17 : ∀ r : Fin 17, (Nat.testBit 12545 r.val=true ↔ r.val ∈ bad17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot17 (k : ℕ) : (!(Nat.testBit 12545 (k%17)))=true ↔ k%17 ∉ bad17 := by
  have h := mask17 ⟨k%17, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask19 : ∀ r : Fin 19, (Nat.testBit 4240 r.val=true ↔ r.val ∈ bad19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot19 (k : ℕ) : (!(Nat.testBit 4240 (k%19)))=true ↔ k%19 ∉ bad19 := by
  have h := mask19 ⟨k%19, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask23 : ∀ r : Fin 23, (Nat.testBit 5358145 r.val=true ↔ r.val ∈ bad23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot23 (k : ℕ) : (!(Nat.testBit 5358145 (k%23)))=true ↔ k%23 ∉ bad23 := by
  have h := mask23 ⟨k%23, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask29 : ∀ r : Fin 29, (Nat.testBit 145519104 r.val=true ↔ r.val ∈ bad29) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot29 (k : ℕ) : (!(Nat.testBit 145519104 (k%29)))=true ↔ k%29 ∉ bad29 := by
  have h := mask29 ⟨k%29, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask31 : ∀ r : Fin 31, (Nat.testBit 168282880 r.val=true ↔ r.val ∈ bad31) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot31 (k : ℕ) : (!(Nat.testBit 168282880 (k%31)))=true ↔ k%31 ∉ bad31 := by
  have h := mask31 ⟨k%31, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask37 : ∀ r : Fin 37, (Nat.testBit 71470957256 r.val=true ↔ r.val ∈ bad37) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot37 (k : ℕ) : (!(Nat.testBit 71470957256 (k%37)))=true ↔ k%37 ∉ bad37 := by
  have h := mask37 ⟨k%37, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask41 : ∀ r : Fin 41, (Nat.testBit 180391118898 r.val=true ↔ r.val ∈ bad41) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot41 (k : ℕ) : (!(Nat.testBit 180391118898 (k%41)))=true ↔ k%41 ∉ bad41 := by
  have h := mask41 ⟨k%41, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask43 : ∀ r : Fin 43, (Nat.testBit 5000962053523 r.val=true ↔ r.val ∈ bad43) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot43 (k : ℕ) : (!(Nat.testBit 5000962053523 (k%43)))=true ↔ k%43 ∉ bad43 := by
  have h := mask43 ⟨k%43, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask47 : ∀ r : Fin 47, (Nat.testBit 15496830796810 r.val=true ↔ r.val ∈ bad47) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot47 (k : ℕ) : (!(Nat.testBit 15496830796810 (k%47)))=true ↔ k%47 ∉ bad47 := by
  have h := mask47 ⟨k%47, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask53 : ∀ r : Fin 53, (Nat.testBit 217748829561008 r.val=true ↔ r.val ∈ bad53) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot53 (k : ℕ) : (!(Nat.testBit 217748829561008 (k%53)))=true ↔ k%53 ∉ bad53 := by
  have h := mask53 ⟨k%53, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask59 : ∀ r : Fin 59, (Nat.testBit 42257394294981071 r.val=true ↔ r.val ∈ bad59) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot59 (k : ℕ) : (!(Nat.testBit 42257394294981071 (k%59)))=true ↔ k%59 ∉ bad59 := by
  have h := mask59 ⟨k%59, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask61 : ∀ r : Fin 61, (Nat.testBit 1445661528372619282 r.val=true ↔ r.val ∈ bad61) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot61 (k : ℕ) : (!(Nat.testBit 1445661528372619282 (k%61)))=true ↔ k%61 ∉ bad61 := by
  have h := mask61 ⟨k%61, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask67 : ∀ r : Fin 67, (Nat.testBit 92305927575931715586 r.val=true ↔ r.val ∈ bad67) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot67 (k : ℕ) : (!(Nat.testBit 92305927575931715586 (k%67)))=true ↔ k%67 ∉ bad67 := by
  have h := mask67 ⟨k%67, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask71 : ∀ r : Fin 71, (Nat.testBit 166346081737003565600 r.val=true ↔ r.val ∈ bad71) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot71 (k : ℕ) : (!(Nat.testBit 166346081737003565600 (k%71)))=true ↔ k%71 ∉ bad71 := by
  have h := mask71 ⟨k%71, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask73 : ∀ r : Fin 73, (Nat.testBit 4724672889001701540864 r.val=true ↔ r.val ∈ bad73) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot73 (k : ℕ) : (!(Nat.testBit 4724672889001701540864 (k%73)))=true ↔ k%73 ∉ bad73 := by
  have h := mask73 ⟨k%73, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask79 : ∀ r : Fin 79, (Nat.testBit 576460769483292672 r.val=true ↔ r.val ∈ bad79) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot79 (k : ℕ) : (!(Nat.testBit 576460769483292672 (k%79)))=true ↔ k%79 ∉ bad79 := by
  have h := mask79 ⟨k%79, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask83 : ∀ r : Fin 83, (Nat.testBit 2361327356622898462720 r.val=true ↔ r.val ∈ bad83) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot83 (k : ℕ) : (!(Nat.testBit 2361327356622898462720 (k%83)))=true ↔ k%83 ∉ bad83 := by
  have h := mask83 ⟨k%83, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask97 : ∀ r : Fin 97, (Nat.testBit 16777472 r.val=true ↔ r.val ∈ bad97) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot97 (k : ℕ) : (!(Nat.testBit 16777472 (k%97)))=true ↔ k%97 ∉ bad97 := by
  have h := mask97 ⟨k%97, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask101 : ∀ r : Fin 101, (Nat.testBit 131072 r.val=true ↔ r.val ∈ bad101) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot101 (k : ℕ) : (!(Nat.testBit 131072 (k%101)))=true ↔ k%101 ∉ bad101 := by
  have h := mask101 ⟨k%101, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask103 : ∀ r : Fin 103, (Nat.testBit 18446744073709551616 r.val=true ↔ r.val ∈ bad103) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot103 (k : ℕ) : (!(Nat.testBit 18446744073709551616 (k%103)))=true ↔ k%103 ∉ bad103 := by
  have h := mask103 ⟨k%103, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev mask107 : ∀ r : Fin 107, (Nat.testBit 128 r.val=true ↔ r.val ∈ bad107) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev maskNot107 (k : ℕ) : (!(Nat.testBit 128 (k%107)))=true ↔ k%107 ∉ bad107 := by
  have h := mask107 ⟨k%107, Nat.mod_lt _ (by norm_num)⟩
  simpa using not_congr h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def sieveB (k : ℕ) : Bool :=
  !(Nat.testBit 2 (k%2)) && (!(Nat.testBit 1 (k%7)) && (!(Nat.testBit 513 (k%11)) && (!(Nat.testBit 2048 (k%13)) && (!(Nat.testBit 12545 (k%17)) && (!(Nat.testBit 4240 (k%19)) && (!(Nat.testBit 5358145 (k%23)) && (!(Nat.testBit 145519104 (k%29)) && (!(Nat.testBit 168282880 (k%31)) && (!(Nat.testBit 71470957256 (k%37)) && (!(Nat.testBit 180391118898 (k%41)) && (!(Nat.testBit 5000962053523 (k%43)) && (!(Nat.testBit 15496830796810 (k%47)) && (!(Nat.testBit 217748829561008 (k%53)) && (!(Nat.testBit 42257394294981071 (k%59)) && (!(Nat.testBit 1445661528372619282 (k%61)) && (!(Nat.testBit 92305927575931715586 (k%67)) && (!(Nat.testBit 166346081737003565600 (k%71)) && (!(Nat.testBit 4724672889001701540864 (k%73)) && (!(Nat.testBit 576460769483292672 (k%79)) && (!(Nat.testBit 2361327356622898462720 (k%83)) && (!(Nat.testBit 16777472 (k%97)) && (!(Nat.testBit 131072 (k%101)) && (!(Nat.testBit 18446744073709551616 (k%103)) && (!(Nat.testBit 128 (k%107))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev sieveB_iff (k : ℕ) : sieveB k=true ↔ Sieve k := by
  simp only [sieveB,Sieve,Bool.and_eq_true,maskNot2, maskNot7, maskNot11, maskNot13, maskNot17, maskNot19, maskNot23, maskNot29, maskNot31, maskNot37, maskNot41, maskNot43, maskNot47, maskNot53, maskNot59, maskNot61, maskNot67, maskNot71, maskNot73, maskNot79, maskNot83, maskNot97, maskNot101, maskNot103, maskNot107]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def acceptable (k : ℕ) : Bool :=
  decide (14436 < k) || (!(sieveB k) || (decide (k=54) || (decide (k=150) || decide (k=432))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_0 : BalancedBoolean.allOn acceptable 0 12=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_4096 : BalancedBoolean.allOn acceptable 4096 12=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_8192 : BalancedBoolean.allOn acceptable 8192 12=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_12288 : BalancedBoolean.allOn acceptable 12288 12=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_left : BalancedBoolean.allOn acceptable 0 13=true := by
  change (BalancedBoolean.allOn acceptable 0 12 && BalancedBoolean.allOn acceptable 4096 12)=true
  simpa only [Bool.and_eq_true] using (And.intro checked_0 checked_4096)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev checked_right : BalancedBoolean.allOn acceptable 8192 13=true := by
  change (BalancedBoolean.allOn acceptable 8192 12 && BalancedBoolean.allOn acceptable 12288 12)=true
  simpa only [Bool.and_eq_true] using (And.intro checked_8192 checked_12288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev range_checked : BalancedBoolean.allOn acceptable 0 14=true := by
  change (BalancedBoolean.allOn acceptable 0 13 && BalancedBoolean.allOn acceptable 8192 13)=true
  simpa only [Bool.and_eq_true] using (And.intro checked_left checked_right)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev finite_sieve : ∀ k : Fin 14437, Sieve k.val → k.val=54 ∨ k.val=150 ∨ k.val=432 := by
  intro k hs
  have hb := BalancedBoolean.sound acceptable 14 0 range_checked k.val (by omega)
    (by have hk := k.isLt; norm_num; omega)
  have hsb := (sieveB_iff k.val).mpr hs
  have hle : ¬14436<k.val := by have hk := k.isLt; omega
  simpa [acceptable,hsb,hle] using hb

/- No nonnegative a can satisfy the Runge resultant for any allowed auxiliary parameter. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_nonnegative_root (a k : ℤ) (ha : 0 ≤ a) (hk1 : 1 ≤ k) (hkm : k ≤ 14436)
    (h : poly a (-k)=0) : False := by
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, k=(K:ℤ) := ⟨k.toNat, by omega⟩
  have h2 := exclude_mod 2 bad2 check2 K a h
  have h7 := exclude_mod 7 bad7 check7 K a h
  have h11 := exclude_mod 11 bad11 check11 K a h
  have h13 := exclude_mod 13 bad13 check13 K a h
  have h17 := exclude_mod 17 bad17 check17 K a h
  have h19 := exclude_mod 19 bad19 check19 K a h
  have h23 := exclude_mod 23 bad23 check23 K a h
  have h29 := exclude_mod 29 bad29 check29 K a h
  have h31 := exclude_mod 31 bad31 check31 K a h
  have h37 := exclude_mod 37 bad37 check37 K a h
  have h41 := exclude_mod 41 bad41 check41 K a h
  have h43 := exclude_mod 43 bad43 check43 K a h
  have h47 := exclude_mod 47 bad47 check47 K a h
  have h53 := exclude_mod 53 bad53 check53 K a h
  have h59 := exclude_mod 59 bad59 check59 K a h
  have h61 := exclude_mod 61 bad61 check61 K a h
  have h67 := exclude_mod 67 bad67 check67 K a h
  have h71 := exclude_mod 71 bad71 check71 K a h
  have h73 := exclude_mod 73 bad73 check73 K a h
  have h79 := exclude_mod 79 bad79 check79 K a h
  have h83 := exclude_mod 83 bad83 check83 K a h
  have h97 := exclude_mod 97 bad97 check97 K a h
  have h101 := exclude_mod 101 bad101 check101 K a h
  have h103 := exclude_mod 103 bad103 check103 K a h
  have h107 := exclude_mod 107 bad107 check107 K a h
  have hs : Sieve K := ⟨h2, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h79, h83, h97, h101, h103, h107⟩
  have hc := finite_sieve ⟨K, by omega⟩ hs
  change K=54 ∨ K=150 ∨ K=432 at hc
  rcases hc with hK | hK | hK
  · subst K
    have he : poly a (-(54:ℤ)) = 432*(a+1)*(15489699*a^3+153186746*a^2+497881342*a+524819468) := by unfold poly; ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    have hp : 0 < 432*(a+1)*(15489699*a^3+153186746*a^2+497881342*a+524819468) := by positivity
    omega
  · subst K
    have he : poly a (-(150:ℤ)) = 432*(a+2)*(22898067*a^3+197029511*a^2+509232938*a+316500774) := by unfold poly; ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    have hp : 0 < 432*(a+2)*(22898067*a^3+197029511*a^2+509232938*a+316500774) := by positivity
    omega
  · subst K
    have he : poly a (-(432:ℤ)) = 3456*(a+1)*(6484143*a^3+56588377*a^2+147630770*a+76680700) := by unfold poly; ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    have hp : 0 < 3456*(a+1)*(6484143*a^3+56588377*a^2+147630770*a+76680700) := by positivity
    omega

end PascalQuarticFinite

-- Source module: PascalComplete433Proof
namespace PascalQuartic433
/- The upper repeated-inner span-four collision never occurs in the increasing half-row. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_upper_double_span_four (n a : ℕ) (ha : 2*(a+4) ≤ n) :
    n.choose a+n.choose (a+4) ≠ 2*n.choose (a+3) := by
  intro hc
  have hf := binomial_collision_quartic n a (by omega) hc
  obtain ⟨k,hk1,hkm,hR⟩ := bounded_parameter (a:ℤ) (n:ℤ) (by positivity) (by exact_mod_cast ha) hf
  apply PascalQuarticFinite.no_nonnegative_root (a:ℤ) k (by positivity) hk1 hkm
  unfold PascalQuarticFinite.poly
  unfold R at hR
  linear_combination hR
end PascalQuartic433

-- Source module: PascalQuartic423

namespace PascalQuartic423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def F (a n : ℤ) : ℤ :=
  2*a^4 - 5*a^3*n + 15*a^3 + 8*a^2*n^2 - 21*a^2*n + 41*a^2 - 5*a*n^3 + 26*a*n^2 - 17*a*n + 52*a + n^4 - 10*n^3 + 11*n^2 - 2*n + 24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def S (a n : ℤ) : ℤ :=
  -3*a^4 + 6*a^3*n - 181*a^3 - 9*a^2*n^2 + 335*a^2*n - 1218*a^2 + 3*a*n^3 - 501*a*n^2 + 996*a*n - 2632*a + 154*n^3 - 1462*n^2 - 940*n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def R (a k : ℤ) : ℤ :=
  -3*a^4*k^3 + 3813048*a^4*k^2 + 16930652544*a^4*k + 18772878687744*a^4 - 301*a^3*k^3 + 40552416*a^3*k^2 + 183596749248*a^3*k + 204521303669248*a^3 - 4450*a^2*k^3 + 141145440*a^2*k^2 + 685735007040*a^2*k + 778203122421760*a^2 - 19170*a*k^3 + 162064200*a*k^2 + 983160819840*a*k + 1174355624570880*a + k^4 - 19332*k^3 + 13745088*k^2 + 371913267200*k + 522618624933888

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def U (a n k : ℤ) : ℤ :=
  3571560*a^4*k + 8342023680*a^4 - 9*a^3*k^2*n - 180*a^3*k^2 + 5852376*a^3*k*n + 231834960*a^3*k + 12217814784*a^3*n + 539712662400*a^3 + 9*a^2*k^2*n^2 - 1068*a^2*k^2*n - 14358*a^2*k^2 - 3155616*a^2*k*n^2 + 352691112*a^2*k*n + 2407567032*a^2*k - 6774035904*a^2*n^2 + 741011792448*a^2*n + 5534799091968*a^2 + 924*a*k^2*n^2 - 35260*a*k^2*n - 279008*a*k^2 - 170011776*a*k*n^2 + 2206372400*a*k*n + 8031630832*a*k - 367305711744*a*n^2 + 4849057600640*a*n + 19156641223168*a + 23716*k^2*n^2 - 213136*k^2*n - 544312*k^2 - 411872384*k*n^2 + 3239111744*k*n + 8883162368*k - 1004689258496*n^2 + 8031078342656*n + 21775776038912

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def V (a n k : ℤ) : ℤ :=
  2381040*a^4*k + 5561349120*a^4 - 6*a^3*k^2*n - 120*a^3*k^2 + 2711064*a^3*k*n + 28758360*a^3*k + 5364535296*a^3*n + 65983829760*a^3 + 9*a^2*k^2*n^2 - 335*a^2*k^2*n - 3232*a^2*k^2 - 4054536*a^2*k*n^2 + 12828760*a^2*k*n + 111240848*a^2*k - 8588628864*a^2*n^2 + 26506347520*a^2*n + 263504892032*a^2 - 3*a*k^2*n^3 + 501*a*k^2*n^2 - 996*a*k^2*n - 16538*a*k^2 + 1051872*a*k*n^3 - 19616424*a*k*n^2 + 8301024*a*k*n + 146182792*a*k + 2258011968*a*n^3 - 44217421056*a*n^2 + 19169958336*a*n + 399037408768*a + k^3 - 154*k^2*n^3 + 1462*k^2*n^2 + 940*k^2*n - 19332*k^2 + 2674496*k*n^3 - 22387808*k*n^2 - 14145440*k*n + 26808576*k + 6523956224*n^3 - 55454200832*n^2 - 34772295680*n + 158717370368

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bezout (a n k : ℤ) : R a k = U a n k * F a n + V a n k * (S a n+k) := by
  unfold R U V F S
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev rational_identity (a n : ℤ) :
    (n-2*a+3)^2*S a n + 8*(596*a^2 - 1601*a*n + 8577*a + 3689*n^2 + 1269*n + 3006) = (-6*a^2 + 3*a*n - 299*a + 154*n + 1002)*F a n := by
  unfold S F
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev range_bound (a D : ℤ) (ha : 0≤a) (hD : 11≤D)
    (h : D^4 + 3*D^3*a - 22*D^3 + 2*D^2*a^2 - 61*D^2*a + 155*D^2 - D*a^3 - 49*D*a^2 + 312*D*a - 446*D + 180*a^2 - 420*a + 480=0) : a<4*D := by
  by_contra hbad
  let t := D-11
  let v := a-4*D
  have ht : 0≤t := by dsimp [t]; omega
  have hv : 0≤v := by dsimp [v]; omega
  have he : D^4 + 3*D^3*a - 22*D^3 + 2*D^2*a^2 - 61*D^2*a + 155*D^2 - D*a^3 - 49*D*a^2 + 312*D*a - 446*D + 180*a^2 - 420*a + 480 = -(19*t^4 + 29*t^3*v + 1886*t^3 + 10*t^2*v^2 + 1410*t^2*v + 44161*t^2 + t*v^3 + 269*t*v^2 + 18741*t*v + 390206*t + 11*v^3 + 1569*v^2 + 74560*v + 1180392) := by dsimp [t,v]; ring
  have hp : 0 < 19*t^4 + 29*t^3*v + 1886*t^3 + 10*t^2*v^2 + 1410*t^2*v + 44161*t^2 + t*v^3 + 269*t*v^2 + 18741*t*v + 390206*t + 11*v^3 + 1569*v^2 + 74560*v + 1180392 := by positivity
  rw [he] at h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bounded_parameter (a n : ℤ) (ha : 0≤a) (hn : 2*(a+4)≤n)
    (hf : F a n=0) : ∃ k : ℤ, 1≤k ∧ k≤2007816 ∧ R a k=0 ∧ S a n+k=0 := by
  let D := n-2*a+3
  have hD : 11≤D := by dsimp [D]; omega
  have hcurve : D^4 + 3*D^3*a - 22*D^3 + 2*D^2*a^2 - 61*D^2*a + 155*D^2 - D*a^3 - 49*D*a^2 + 312*D*a - 446*D + 180*a^2 - 420*a + 480=0 := by
    dsimp [D]
    unfold F at hf
    linear_combination hf
  have haD := range_bound a D ha hD hcurve
  let k := -S a n
  have hr : k*D^2 = 8*(3689*D^2 + 13155*D*a - 20865*D + 12150*a^2 - 28350*a + 32400) := by
    have hident := rational_identity a n
    rw [hf] at hident
    dsimp [k,D]
    nlinarith only [hident]
  have hcoef1 : 0≤13155*D-28350 := by omega
  have hcoef2 : 0≤3689*D-20865 := by omega
  have hP : 0 < 3689*D^2 + 13155*D*a - 20865*D + 12150*a^2 - 28350*a + 32400 := by
    have he : 3689*D^2 + 13155*D*a - 20865*D + 12150*a^2 - 28350*a + 32400 = 12150*a^2+a*(13155*D-28350)+D*(3689*D-20865)+32400 := by ring
    rw [he]
    positivity
  have hDD : 0<D^2 := by positivity
  have hkp : 1≤k := by
    have : 0<k*D^2 := by nlinarith only [hr,hP]
    have : 0<k := (mul_pos_iff_of_pos_right hDD).mp this
    omega
  have ha2 : a^2≤16*D^2 := by
    have hm := mul_nonneg (show 0≤4*D-a by omega) (show 0≤4*D+a by omega)
    nlinarith only [hm]
  have had : a*D≤4*D^2 := by
    have hm := mul_nonneg (show 0≤4*D-a by omega) (show 0≤D by omega)
    nlinarith only [hm]
  have hconstant : 32400≤268*D^2 := by nlinarith only [hD]
  have hb : k*D^2≤2007816*D^2 := by
    nlinarith only [hr,ha2,had,hconstant,ha,hD]
  have hkle : k≤2007816 := (mul_le_mul_iff_left₀ hDD).mp hb
  refine ⟨k,hkp,hkle,?_,?_⟩
  · rw [bezout,hf]
    dsimp [k]
    ring
  · dsimp [k]; ring

end PascalQuartic423

namespace PascalQuartic423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_step (n a : ℕ) (ha : a ≤ n) :
    (n.choose (a+1) : ℤ) * ((a:ℤ)+1) = (n.choose a : ℤ) * ((n:ℤ)-a) := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) (Nat.choose_succ_right_eq n a)
  push_cast [ha] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_two (n a : ℕ) (ha : a+2 ≤ n) :
    (n.choose (a+2):ℤ)*((a:ℤ)+1)*((a:ℤ)+2) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1) := by
  have h₀ := choose_step n a (by omega)
  have h₁ := choose_step n (a+1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₁
  have h₁' : (n.choose (a+2):ℤ)*((a:ℤ)+2) = (n.choose (a+1):ℤ)*((n:ℤ)-a-1) := by
    convert h₁ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*h₁' + ((n:ℤ)-a-1)*h₀

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_three (n a : ℕ) (ha : a+3 ≤ n) :
    (n.choose (a+3):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2) := by
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_step n (a+2) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₃
  have h₃' : (n.choose (a+3):ℤ)*((a:ℤ)+3) = (n.choose (a+2):ℤ)*((n:ℤ)-a-2) := by
    convert h₃ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*h₃' + ((n:ℤ)-a-2)*h₂


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev choose_clear_four (n a : ℕ) (ha : a+4 ≤ n) :
    (n.choose (a+4):ℤ)*((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4) =
      (n.choose a:ℤ)*((n:ℤ)-a)*((n:ℤ)-a-1)*((n:ℤ)-a-2)*((n:ℤ)-a-3) := by
  have h₃ := choose_clear_three n a (by omega)
  have h₄ := choose_step n (a+3) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₄
  have h₄' : (n.choose (a+4):ℤ)*((a:ℤ)+4) = (n.choose (a+3):ℤ)*((n:ℤ)-a-3) := by
    convert h₄ using 1 <;> ring
  linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*h₄' + ((n:ℤ)-a-3)*h₃


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev binomial_collision_quartic (n a : ℕ) (ha : a+4 ≤ n)
    (hc : n.choose a+n.choose (a+4)=n.choose (a+2)+n.choose (a+3)) : F (a:ℤ) (n:ℤ)=0 := by
  have hc' : (n.choose a:ℤ)+(n.choose (a+4):ℤ)=(n.choose (a+2):ℤ)+(n.choose (a+3):ℤ) := by exact_mod_cast hc
  have h₂ := choose_clear_two n a (by omega)
  have h₃ := choose_clear_three n a (by omega)
  have h₄ := choose_clear_four n a ha
  have hz : (n.choose a:ℤ)*F (a:ℤ) (n:ℤ)=0 := by
    unfold F
    linear_combination ((a:ℤ)+1)*((a:ℤ)+2)*((a:ℤ)+3)*((a:ℤ)+4)*hc' - h₄ +
      ((a:ℤ)+3)*((a:ℤ)+4)*h₂ + ((a:ℤ)+4)*h₃
  have hb : (n.choose a:ℤ)≠0 := by exact_mod_cast (Nat.choose_pos (show a≤n by omega)).ne'
  exact (mul_eq_zero.mp hz).resolve_left hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_cubic_mod5 (n : ℤ) : n^3-8*n^2-5*n-12≠0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 5)) h
  have hm' : (n:ZMod 5)^3-8*(n:ZMod 5)^2-5*(n:ZMod 5)-12=0 := by simpa using hm
  have ht : ∀ z : ZMod 5, z^3-8*z^2-5*z-12≠0 := by decide +kernel
  exact ht _ hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_cubic_mod11 (n : ℤ) : n^3-27*n^2+104*n-588≠0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 11)) h
  have hm' : (n:ZMod 11)^3-27*(n:ZMod 11)^2+104*(n:ZMod 11)-588=0 := by simpa using hm
  have ht : ∀ z : ZMod 11, z^3-27*z^2+104*z-588≠0 := by decide +kernel
  exact ht _ hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev F_zero (n : ℤ) (h : F 0 n=0) : n=2 := by
  have hp : (n-2)*(n^3-8*n^2-5*n-12)=0 := by unfold F at h; linear_combination h
  have hfirst := (mul_eq_zero.mp hp).resolve_right (no_cubic_mod5 n)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev F_six (n : ℤ) (h : F 6 n=0) : n=13 := by
  have hp : (n-13)*(n^3-27*n^2+104*n-588)=0 := by unfold F at h; linear_combination h
  have hfirst := (mul_eq_zero.mp hp).resolve_right (no_cubic_mod11 n)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_exception (a n : ℤ) (hn : 2*(a+4)≤n) (hf : F a n=0)
    (ha : a=0 ∨ a=6) : False := by
  rcases ha with rfl | rfl
  · have he := F_zero n hf
    omega
  · have he := F_six n hf
    omega

end PascalQuartic423

namespace PascalQuartic423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev range_bound_tight (a D : ℤ) (ha : 0≤a) (hD : 11≤D)
    (h : D^4+3*D^3*a-22*D^3+2*D^2*a^2-61*D^2*a+155*D^2-D*a^3-49*D*a^2+312*D*a-446*D+180*a^2-420*a+480=0) :
    100*a<308*D-1000 := by
  by_contra hbad
  let t := D-11
  let v := 100*a-308*D+1000
  have ht : 0≤t := by dsimp [t]; omega
  have hv : 0≤v := by dsimp [v]; omega
  have he : 1000000*(D^4+3*D^3*a-22*D^3+2*D^2*a^2-61*D^2*a+155*D^2-D*a^3-49*D*a^2+312*D*a-446*D+180*a^2-420*a+480) =
    -(5312*t^4+131392*t^3*v+543555328*t^3+724*t^2*v^2+6516336*t^2*v+12205557312*t^2+
      t*v^3+17828*t*v^2+74656096*t*v+91087557888*t+11*v^3+90504*v^2+247823152*v+225805070592) := by
    dsimp [t,v]
    ring
  have hp : 0 < 5312*t^4+131392*t^3*v+543555328*t^3+724*t^2*v^2+6516336*t^2*v+12205557312*t^2+
      t*v^3+17828*t*v^2+74656096*t*v+91087557888*t+11*v^3+90504*v^2+247823152*v+225805070592 := by positivity
  rw [h] at he
  omega

/- A sharper bound reduces the finite certificate by more than a third. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev bounded_parameter_tight (a n : ℤ) (ha : 0≤a) (hn : 2*(a+4)≤n)
    (hf : F a n=0) : ∃ k : ℤ, 1≤k ∧ k≤1275729 ∧ R a k=0 := by
  obtain ⟨k,hkp,_,hR,hS⟩ := bounded_parameter a n ha hn hf
  let D := n-2*a+3
  have hD : 11≤D := by dsimp [D]; omega
  have hcurve : D^4+3*D^3*a-22*D^3+2*D^2*a^2-61*D^2*a+155*D^2-D*a^3-49*D*a^2+312*D*a-446*D+180*a^2-420*a+480=0 := by
    dsimp [D]
    unfold F at hf
    linear_combination hf
  have haD := range_bound_tight a D ha hD hcurve
  have hr : k*D^2 = 8*(12150*a^2+13155*a*D-28350*a+3689*D^2-20865*D+32400) := by
    have hident := rational_identity a n
    rw [hf] at hident
    dsimp [D]
    linear_combination ((n-2*a+3)^2)*hS - hident
  have ha2 : 10000*a^2≤94864*D^2-616000*D+1000000 := by
    have hm := mul_nonneg (show 0≤308*D-1000-100*a by omega)
      (show 0≤308*D-1000+100*a by omega)
    nlinarith only [hm]
  have had : 100*a*D≤308*D^2-1000*D := by
    have hm := mul_nonneg (show 0≤308*D-1000-100*a by omega) (show 0≤D by omega)
    nlinarith only [hm]
  have hcorr : -9008550000*D+12474000000≤0 := by omega
  have hDD : 0<D^2 := by positivity
  have hb : (10000*k)*D^2≤12757292800*D^2 := by
    nlinarith only [hr,ha2,had,hcorr,ha]
  have hk : 10000*k≤12757292800 := (mul_le_mul_iff_left₀ hDD).mp hb
  exact ⟨k,hkp,by omega,hR⟩

end PascalQuartic423

-- Source module: Pascal423Tables

namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
def poly {R : Type*} [CommRing R] (a s : R) : R :=
  (3*s^3+3813048*s^2-16930652544*s+18772878687744)*a^4 +
  (301*s^3+40552416*s^2-183596749248*s+204521303669248)*a^3 +
  (4450*s^3+141145440*s^2-685735007040*s+778203122421760)*a^2 +
  (19170*s^3+162064200*s^2-983160819840*s+1174355624570880)*a +
  s^4+19332*s^3+13745088*s^2-371913267200*s+522618624933888

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev exclude_mod (p : ℕ) [NeZero p] (bad : List ℕ)
    (cert : ∀ k : ZMod p, k.val ∈ bad → ∀ a : ZMod p, poly a (-k) ≠ 0)
    (k : ℕ) (a : ℤ) (h : poly a (-(k:ℤ)) = 0) : k % p ∉ bad := by
  intro hbad
  have hm := congrArg (Int.castRingHom (ZMod p)) h
  have hm' : poly (a : ZMod p) (-(k : ZMod p))=0 := by simpa [poly] using hm
  apply cert (k : ZMod p) _ (a : ZMod p) hm'
  simpa only [ZMod.val_natCast] using hbad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check2 : ∀ k : ZMod 2, k.val ∈ bad2 → ∀ a : ZMod 2, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check5 : ∀ k : ZMod 5, k.val ∈ bad5 → ∀ a : ZMod 5, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check7 : ∀ k : ZMod 7, k.val ∈ bad7 → ∀ a : ZMod 7, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check11 : ∀ k : ZMod 11, k.val ∈ bad11 → ∀ a : ZMod 11, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check13 : ∀ k : ZMod 13, k.val ∈ bad13 → ∀ a : ZMod 13, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check17 : ∀ k : ZMod 17, k.val ∈ bad17 → ∀ a : ZMod 17, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check19 : ∀ k : ZMod 19, k.val ∈ bad19 → ∀ a : ZMod 19, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check23 : ∀ k : ZMod 23, k.val ∈ bad23 → ∀ a : ZMod 23, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check29 : ∀ k : ZMod 29, k.val ∈ bad29 → ∀ a : ZMod 29, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check31 : ∀ k : ZMod 31, k.val ∈ bad31 → ∀ a : ZMod 31, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check37 : ∀ k : ZMod 37, k.val ∈ bad37 → ∀ a : ZMod 37, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check41 : ∀ k : ZMod 41, k.val ∈ bad41 → ∀ a : ZMod 41, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check43 : ∀ k : ZMod 43, k.val ∈ bad43 → ∀ a : ZMod 43, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check47 : ∀ k : ZMod 47, k.val ∈ bad47 → ∀ a : ZMod 47, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check53 : ∀ k : ZMod 53, k.val ∈ bad53 → ∀ a : ZMod 53, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check59 : ∀ k : ZMod 59, k.val ∈ bad59 → ∀ a : ZMod 59, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check61 : ∀ k : ZMod 61, k.val ∈ bad61 → ∀ a : ZMod 61, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check67 : ∀ k : ZMod 67, k.val ∈ bad67 → ∀ a : ZMod 67, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check71 : ∀ k : ZMod 71, k.val ∈ bad71 → ∀ a : ZMod 71, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check73 : ∀ k : ZMod 73, k.val ∈ bad73 → ∀ a : ZMod 73, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check79 : ∀ k : ZMod 79, k.val ∈ bad79 → ∀ a : ZMod 79, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check83 : ∀ k : ZMod 83, k.val ∈ bad83 → ∀ a : ZMod 83, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check89 : ∀ k : ZMod 89, k.val ∈ bad89 → ∀ a : ZMod 89, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check97 : ∀ k : ZMod 97, k.val ∈ bad97 → ∀ a : ZMod 97, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check101 : ∀ k : ZMod 101, k.val ∈ bad101 → ∀ a : ZMod 101, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check103 : ∀ k : ZMod 103, k.val ∈ bad103 → ∀ a : ZMod 103, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check107 : ∀ k : ZMod 107, k.val ∈ bad107 → ∀ a : ZMod 107, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check109 : ∀ k : ZMod 109, k.val ∈ bad109 → ∀ a : ZMod 109, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check113 : ∀ k : ZMod 113, k.val ∈ bad113 → ∀ a : ZMod 113, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check127 : ∀ k : ZMod 127, k.val ∈ bad127 → ∀ a : ZMod 127, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check131 : ∀ k : ZMod 131, k.val ∈ bad131 → ∀ a : ZMod 131, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check137 : ∀ k : ZMod 137, k.val ∈ bad137 → ∀ a : ZMod 137, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check139 : ∀ k : ZMod 139, k.val ∈ bad139 → ∀ a : ZMod 139, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check149 : ∀ k : ZMod 149, k.val ∈ bad149 → ∀ a : ZMod 149, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check151 : ∀ k : ZMod 151, k.val ∈ bad151 → ∀ a : ZMod 151, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check157 : ∀ k : ZMod 157, k.val ∈ bad157 → ∀ a : ZMod 157, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check163 : ∀ k : ZMod 163, k.val ∈ bad163 → ∀ a : ZMod 163, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev check191 : ∀ k : ZMod 191, k.val ∈ bad191 → ∀ a : ZMod 191, poly a (-k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev implies_sieve (k : ℕ) (a : ℤ) (h : poly a (-(k:ℤ))=0) : Sieve k := by
  have h2 := exclude_mod 2 bad2 check2 k a h
  have h5 := exclude_mod 5 bad5 check5 k a h
  have h7 := exclude_mod 7 bad7 check7 k a h
  have h11 := exclude_mod 11 bad11 check11 k a h
  have h13 := exclude_mod 13 bad13 check13 k a h
  have h17 := exclude_mod 17 bad17 check17 k a h
  have h19 := exclude_mod 19 bad19 check19 k a h
  have h23 := exclude_mod 23 bad23 check23 k a h
  have h29 := exclude_mod 29 bad29 check29 k a h
  have h31 := exclude_mod 31 bad31 check31 k a h
  have h37 := exclude_mod 37 bad37 check37 k a h
  have h41 := exclude_mod 41 bad41 check41 k a h
  have h43 := exclude_mod 43 bad43 check43 k a h
  have h47 := exclude_mod 47 bad47 check47 k a h
  have h53 := exclude_mod 53 bad53 check53 k a h
  have h59 := exclude_mod 59 bad59 check59 k a h
  have h61 := exclude_mod 61 bad61 check61 k a h
  have h67 := exclude_mod 67 bad67 check67 k a h
  have h71 := exclude_mod 71 bad71 check71 k a h
  have h73 := exclude_mod 73 bad73 check73 k a h
  have h79 := exclude_mod 79 bad79 check79 k a h
  have h83 := exclude_mod 83 bad83 check83 k a h
  have h89 := exclude_mod 89 bad89 check89 k a h
  have h97 := exclude_mod 97 bad97 check97 k a h
  have h101 := exclude_mod 101 bad101 check101 k a h
  have h103 := exclude_mod 103 bad103 check103 k a h
  have h107 := exclude_mod 107 bad107 check107 k a h
  have h109 := exclude_mod 109 bad109 check109 k a h
  have h113 := exclude_mod 113 bad113 check113 k a h
  have h127 := exclude_mod 127 bad127 check127 k a h
  have h131 := exclude_mod 131 bad131 check131 k a h
  have h137 := exclude_mod 137 bad137 check137 k a h
  have h139 := exclude_mod 139 bad139 check139 k a h
  have h149 := exclude_mod 149 bad149 check149 k a h
  have h151 := exclude_mod 151 bad151 check151 k a h
  have h157 := exclude_mod 157 bad157 check157 k a h
  have h163 := exclude_mod 163 bad163 check163 k a h
  have h191 := exclude_mod 191 bad191 check191 k a h
  exact ⟨h2, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h79, h83, h89, h97, h101, h103, h107, h109, h113, h127, h131, h137, h139, h149, h151, h157, h163, h191⟩

end Pascal423Finite

-- Source module: Pascal423Exceptional
namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev third_cubic_ne (a : ℤ) :
    1206281515269*a^3-12071575936337*a^2-545980497290000*a-5498862115347704 ≠ 0 := by
  intro h
  have hm := congrArg (Int.castRingHom (ZMod 23)) h
  have hm' : 1206281515269*(a:ZMod 23)^3-12071575936337*(a:ZMod 23)^2-
      545980497290000*(a:ZMod 23)-5498862115347704=0 := by simpa using hm
  have ht : ∀ z : ZMod 23, 1206281515269*z^3-12071575936337*z^2-
      545980497290000*z-5498862115347704≠0 := by decide +kernel
  exact ht _ hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev exceptional (a k : ℤ) (ha : 0 ≤ a) (h : poly a (-k)=0)
    (hk : k=1072 ∨ k=6496 ∨ k=295492) : a=0 ∨ a=6 := by
  rcases hk with rfl | rfl | rfl
  · have he : poly a (-1072) = 1728000*(a+4)*(23900889*a^3+163405933*a^2+312829430*a+132322096) := by unfold poly; ring
    rw [he] at h
    have hp : 0 < 1728000*(a+4)*(23900889*a^3+163405933*a^2+312829430*a+132322096) := by positivity
    omega
  · have he : poly a (-6496) = 13824*a*(20893742997*a^3+218886550499*a^2+721134894060*a+661524014400) := by unfold poly; ring
    rw [he] at h
    have hp : 0 < 20893742997*a^3+218886550499*a^2+721134894060*a+661524014400 := by positivity
    have hz := (mul_eq_zero.mp h).resolve_right (ne_of_gt hp)
    left
    omega
  · have he : poly a (-295492) = 216000*(a-6)*(1206281515269*a^3-12071575936337*a^2-545980497290000*a-5498862115347704) := by unfold poly; ring
    rw [he] at h
    have hz := (mul_eq_zero.mp h).resolve_right (third_cubic_ne a)
    right
    omega

end Pascal423Finite

-- Source module: Pascal423Check (v2: 624 blocks of 2^11 values, stated with abbrev)
namespace Pascal423Checks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_0 : BalancedBoolean.allOn Pascal423Finite.acceptable 0 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_1 : BalancedBoolean.allOn Pascal423Finite.acceptable 2048 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_2 : BalancedBoolean.allOn Pascal423Finite.acceptable 4096 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_3 : BalancedBoolean.allOn Pascal423Finite.acceptable 6144 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_4 : BalancedBoolean.allOn Pascal423Finite.acceptable 8192 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_5 : BalancedBoolean.allOn Pascal423Finite.acceptable 10240 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_6 : BalancedBoolean.allOn Pascal423Finite.acceptable 12288 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_7 : BalancedBoolean.allOn Pascal423Finite.acceptable 14336 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_8 : BalancedBoolean.allOn Pascal423Finite.acceptable 16384 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_9 : BalancedBoolean.allOn Pascal423Finite.acceptable 18432 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_10 : BalancedBoolean.allOn Pascal423Finite.acceptable 20480 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_11 : BalancedBoolean.allOn Pascal423Finite.acceptable 22528 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_12 : BalancedBoolean.allOn Pascal423Finite.acceptable 24576 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_13 : BalancedBoolean.allOn Pascal423Finite.acceptable 26624 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_14 : BalancedBoolean.allOn Pascal423Finite.acceptable 28672 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_15 : BalancedBoolean.allOn Pascal423Finite.acceptable 30720 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_16 : BalancedBoolean.allOn Pascal423Finite.acceptable 32768 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_17 : BalancedBoolean.allOn Pascal423Finite.acceptable 34816 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_18 : BalancedBoolean.allOn Pascal423Finite.acceptable 36864 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_19 : BalancedBoolean.allOn Pascal423Finite.acceptable 38912 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_20 : BalancedBoolean.allOn Pascal423Finite.acceptable 40960 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_21 : BalancedBoolean.allOn Pascal423Finite.acceptable 43008 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_22 : BalancedBoolean.allOn Pascal423Finite.acceptable 45056 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_23 : BalancedBoolean.allOn Pascal423Finite.acceptable 47104 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_24 : BalancedBoolean.allOn Pascal423Finite.acceptable 49152 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_25 : BalancedBoolean.allOn Pascal423Finite.acceptable 51200 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_26 : BalancedBoolean.allOn Pascal423Finite.acceptable 53248 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_27 : BalancedBoolean.allOn Pascal423Finite.acceptable 55296 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_28 : BalancedBoolean.allOn Pascal423Finite.acceptable 57344 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_29 : BalancedBoolean.allOn Pascal423Finite.acceptable 59392 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_30 : BalancedBoolean.allOn Pascal423Finite.acceptable 61440 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_31 : BalancedBoolean.allOn Pascal423Finite.acceptable 63488 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_32 : BalancedBoolean.allOn Pascal423Finite.acceptable 65536 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_33 : BalancedBoolean.allOn Pascal423Finite.acceptable 67584 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_34 : BalancedBoolean.allOn Pascal423Finite.acceptable 69632 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_35 : BalancedBoolean.allOn Pascal423Finite.acceptable 71680 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_36 : BalancedBoolean.allOn Pascal423Finite.acceptable 73728 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_37 : BalancedBoolean.allOn Pascal423Finite.acceptable 75776 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_38 : BalancedBoolean.allOn Pascal423Finite.acceptable 77824 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_39 : BalancedBoolean.allOn Pascal423Finite.acceptable 79872 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_40 : BalancedBoolean.allOn Pascal423Finite.acceptable 81920 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_41 : BalancedBoolean.allOn Pascal423Finite.acceptable 83968 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_42 : BalancedBoolean.allOn Pascal423Finite.acceptable 86016 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_43 : BalancedBoolean.allOn Pascal423Finite.acceptable 88064 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_44 : BalancedBoolean.allOn Pascal423Finite.acceptable 90112 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_45 : BalancedBoolean.allOn Pascal423Finite.acceptable 92160 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_46 : BalancedBoolean.allOn Pascal423Finite.acceptable 94208 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_47 : BalancedBoolean.allOn Pascal423Finite.acceptable 96256 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_48 : BalancedBoolean.allOn Pascal423Finite.acceptable 98304 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_49 : BalancedBoolean.allOn Pascal423Finite.acceptable 100352 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_50 : BalancedBoolean.allOn Pascal423Finite.acceptable 102400 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_51 : BalancedBoolean.allOn Pascal423Finite.acceptable 104448 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_52 : BalancedBoolean.allOn Pascal423Finite.acceptable 106496 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_53 : BalancedBoolean.allOn Pascal423Finite.acceptable 108544 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_54 : BalancedBoolean.allOn Pascal423Finite.acceptable 110592 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_55 : BalancedBoolean.allOn Pascal423Finite.acceptable 112640 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_56 : BalancedBoolean.allOn Pascal423Finite.acceptable 114688 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_57 : BalancedBoolean.allOn Pascal423Finite.acceptable 116736 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_58 : BalancedBoolean.allOn Pascal423Finite.acceptable 118784 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_59 : BalancedBoolean.allOn Pascal423Finite.acceptable 120832 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_60 : BalancedBoolean.allOn Pascal423Finite.acceptable 122880 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_61 : BalancedBoolean.allOn Pascal423Finite.acceptable 124928 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_62 : BalancedBoolean.allOn Pascal423Finite.acceptable 126976 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_63 : BalancedBoolean.allOn Pascal423Finite.acceptable 129024 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_64 : BalancedBoolean.allOn Pascal423Finite.acceptable 131072 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_65 : BalancedBoolean.allOn Pascal423Finite.acceptable 133120 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_66 : BalancedBoolean.allOn Pascal423Finite.acceptable 135168 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_67 : BalancedBoolean.allOn Pascal423Finite.acceptable 137216 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_68 : BalancedBoolean.allOn Pascal423Finite.acceptable 139264 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_69 : BalancedBoolean.allOn Pascal423Finite.acceptable 141312 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_70 : BalancedBoolean.allOn Pascal423Finite.acceptable 143360 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_71 : BalancedBoolean.allOn Pascal423Finite.acceptable 145408 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_72 : BalancedBoolean.allOn Pascal423Finite.acceptable 147456 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_73 : BalancedBoolean.allOn Pascal423Finite.acceptable 149504 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_74 : BalancedBoolean.allOn Pascal423Finite.acceptable 151552 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_75 : BalancedBoolean.allOn Pascal423Finite.acceptable 153600 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_76 : BalancedBoolean.allOn Pascal423Finite.acceptable 155648 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_77 : BalancedBoolean.allOn Pascal423Finite.acceptable 157696 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_78 : BalancedBoolean.allOn Pascal423Finite.acceptable 159744 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_79 : BalancedBoolean.allOn Pascal423Finite.acceptable 161792 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_80 : BalancedBoolean.allOn Pascal423Finite.acceptable 163840 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_81 : BalancedBoolean.allOn Pascal423Finite.acceptable 165888 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_82 : BalancedBoolean.allOn Pascal423Finite.acceptable 167936 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_83 : BalancedBoolean.allOn Pascal423Finite.acceptable 169984 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_84 : BalancedBoolean.allOn Pascal423Finite.acceptable 172032 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_85 : BalancedBoolean.allOn Pascal423Finite.acceptable 174080 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_86 : BalancedBoolean.allOn Pascal423Finite.acceptable 176128 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_87 : BalancedBoolean.allOn Pascal423Finite.acceptable 178176 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_88 : BalancedBoolean.allOn Pascal423Finite.acceptable 180224 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_89 : BalancedBoolean.allOn Pascal423Finite.acceptable 182272 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_90 : BalancedBoolean.allOn Pascal423Finite.acceptable 184320 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_91 : BalancedBoolean.allOn Pascal423Finite.acceptable 186368 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_92 : BalancedBoolean.allOn Pascal423Finite.acceptable 188416 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_93 : BalancedBoolean.allOn Pascal423Finite.acceptable 190464 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_94 : BalancedBoolean.allOn Pascal423Finite.acceptable 192512 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_95 : BalancedBoolean.allOn Pascal423Finite.acceptable 194560 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_96 : BalancedBoolean.allOn Pascal423Finite.acceptable 196608 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_97 : BalancedBoolean.allOn Pascal423Finite.acceptable 198656 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_98 : BalancedBoolean.allOn Pascal423Finite.acceptable 200704 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_99 : BalancedBoolean.allOn Pascal423Finite.acceptable 202752 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_100 : BalancedBoolean.allOn Pascal423Finite.acceptable 204800 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_101 : BalancedBoolean.allOn Pascal423Finite.acceptable 206848 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_102 : BalancedBoolean.allOn Pascal423Finite.acceptable 208896 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_103 : BalancedBoolean.allOn Pascal423Finite.acceptable 210944 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_104 : BalancedBoolean.allOn Pascal423Finite.acceptable 212992 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_105 : BalancedBoolean.allOn Pascal423Finite.acceptable 215040 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_106 : BalancedBoolean.allOn Pascal423Finite.acceptable 217088 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_107 : BalancedBoolean.allOn Pascal423Finite.acceptable 219136 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_108 : BalancedBoolean.allOn Pascal423Finite.acceptable 221184 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_109 : BalancedBoolean.allOn Pascal423Finite.acceptable 223232 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_110 : BalancedBoolean.allOn Pascal423Finite.acceptable 225280 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_111 : BalancedBoolean.allOn Pascal423Finite.acceptable 227328 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_112 : BalancedBoolean.allOn Pascal423Finite.acceptable 229376 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_113 : BalancedBoolean.allOn Pascal423Finite.acceptable 231424 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_114 : BalancedBoolean.allOn Pascal423Finite.acceptable 233472 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_115 : BalancedBoolean.allOn Pascal423Finite.acceptable 235520 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_116 : BalancedBoolean.allOn Pascal423Finite.acceptable 237568 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_117 : BalancedBoolean.allOn Pascal423Finite.acceptable 239616 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_118 : BalancedBoolean.allOn Pascal423Finite.acceptable 241664 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_119 : BalancedBoolean.allOn Pascal423Finite.acceptable 243712 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_120 : BalancedBoolean.allOn Pascal423Finite.acceptable 245760 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_121 : BalancedBoolean.allOn Pascal423Finite.acceptable 247808 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_122 : BalancedBoolean.allOn Pascal423Finite.acceptable 249856 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_123 : BalancedBoolean.allOn Pascal423Finite.acceptable 251904 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_124 : BalancedBoolean.allOn Pascal423Finite.acceptable 253952 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_125 : BalancedBoolean.allOn Pascal423Finite.acceptable 256000 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_126 : BalancedBoolean.allOn Pascal423Finite.acceptable 258048 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_127 : BalancedBoolean.allOn Pascal423Finite.acceptable 260096 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_128 : BalancedBoolean.allOn Pascal423Finite.acceptable 262144 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_129 : BalancedBoolean.allOn Pascal423Finite.acceptable 264192 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_130 : BalancedBoolean.allOn Pascal423Finite.acceptable 266240 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_131 : BalancedBoolean.allOn Pascal423Finite.acceptable 268288 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_132 : BalancedBoolean.allOn Pascal423Finite.acceptable 270336 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_133 : BalancedBoolean.allOn Pascal423Finite.acceptable 272384 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_134 : BalancedBoolean.allOn Pascal423Finite.acceptable 274432 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_135 : BalancedBoolean.allOn Pascal423Finite.acceptable 276480 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_136 : BalancedBoolean.allOn Pascal423Finite.acceptable 278528 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_137 : BalancedBoolean.allOn Pascal423Finite.acceptable 280576 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_138 : BalancedBoolean.allOn Pascal423Finite.acceptable 282624 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_139 : BalancedBoolean.allOn Pascal423Finite.acceptable 284672 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_140 : BalancedBoolean.allOn Pascal423Finite.acceptable 286720 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_141 : BalancedBoolean.allOn Pascal423Finite.acceptable 288768 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_142 : BalancedBoolean.allOn Pascal423Finite.acceptable 290816 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_143 : BalancedBoolean.allOn Pascal423Finite.acceptable 292864 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_144 : BalancedBoolean.allOn Pascal423Finite.acceptable 294912 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_145 : BalancedBoolean.allOn Pascal423Finite.acceptable 296960 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_146 : BalancedBoolean.allOn Pascal423Finite.acceptable 299008 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_147 : BalancedBoolean.allOn Pascal423Finite.acceptable 301056 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_148 : BalancedBoolean.allOn Pascal423Finite.acceptable 303104 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_149 : BalancedBoolean.allOn Pascal423Finite.acceptable 305152 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_150 : BalancedBoolean.allOn Pascal423Finite.acceptable 307200 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_151 : BalancedBoolean.allOn Pascal423Finite.acceptable 309248 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_152 : BalancedBoolean.allOn Pascal423Finite.acceptable 311296 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_153 : BalancedBoolean.allOn Pascal423Finite.acceptable 313344 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_154 : BalancedBoolean.allOn Pascal423Finite.acceptable 315392 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_155 : BalancedBoolean.allOn Pascal423Finite.acceptable 317440 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_156 : BalancedBoolean.allOn Pascal423Finite.acceptable 319488 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_157 : BalancedBoolean.allOn Pascal423Finite.acceptable 321536 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_158 : BalancedBoolean.allOn Pascal423Finite.acceptable 323584 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_159 : BalancedBoolean.allOn Pascal423Finite.acceptable 325632 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_160 : BalancedBoolean.allOn Pascal423Finite.acceptable 327680 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_161 : BalancedBoolean.allOn Pascal423Finite.acceptable 329728 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_162 : BalancedBoolean.allOn Pascal423Finite.acceptable 331776 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_163 : BalancedBoolean.allOn Pascal423Finite.acceptable 333824 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_164 : BalancedBoolean.allOn Pascal423Finite.acceptable 335872 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_165 : BalancedBoolean.allOn Pascal423Finite.acceptable 337920 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_166 : BalancedBoolean.allOn Pascal423Finite.acceptable 339968 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_167 : BalancedBoolean.allOn Pascal423Finite.acceptable 342016 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_168 : BalancedBoolean.allOn Pascal423Finite.acceptable 344064 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_169 : BalancedBoolean.allOn Pascal423Finite.acceptable 346112 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_170 : BalancedBoolean.allOn Pascal423Finite.acceptable 348160 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_171 : BalancedBoolean.allOn Pascal423Finite.acceptable 350208 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_172 : BalancedBoolean.allOn Pascal423Finite.acceptable 352256 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_173 : BalancedBoolean.allOn Pascal423Finite.acceptable 354304 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_174 : BalancedBoolean.allOn Pascal423Finite.acceptable 356352 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_175 : BalancedBoolean.allOn Pascal423Finite.acceptable 358400 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_176 : BalancedBoolean.allOn Pascal423Finite.acceptable 360448 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_177 : BalancedBoolean.allOn Pascal423Finite.acceptable 362496 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_178 : BalancedBoolean.allOn Pascal423Finite.acceptable 364544 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_179 : BalancedBoolean.allOn Pascal423Finite.acceptable 366592 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_180 : BalancedBoolean.allOn Pascal423Finite.acceptable 368640 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_181 : BalancedBoolean.allOn Pascal423Finite.acceptable 370688 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_182 : BalancedBoolean.allOn Pascal423Finite.acceptable 372736 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_183 : BalancedBoolean.allOn Pascal423Finite.acceptable 374784 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_184 : BalancedBoolean.allOn Pascal423Finite.acceptable 376832 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_185 : BalancedBoolean.allOn Pascal423Finite.acceptable 378880 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_186 : BalancedBoolean.allOn Pascal423Finite.acceptable 380928 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_187 : BalancedBoolean.allOn Pascal423Finite.acceptable 382976 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_188 : BalancedBoolean.allOn Pascal423Finite.acceptable 385024 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_189 : BalancedBoolean.allOn Pascal423Finite.acceptable 387072 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_190 : BalancedBoolean.allOn Pascal423Finite.acceptable 389120 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_191 : BalancedBoolean.allOn Pascal423Finite.acceptable 391168 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_192 : BalancedBoolean.allOn Pascal423Finite.acceptable 393216 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_193 : BalancedBoolean.allOn Pascal423Finite.acceptable 395264 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_194 : BalancedBoolean.allOn Pascal423Finite.acceptable 397312 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_195 : BalancedBoolean.allOn Pascal423Finite.acceptable 399360 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_196 : BalancedBoolean.allOn Pascal423Finite.acceptable 401408 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_197 : BalancedBoolean.allOn Pascal423Finite.acceptable 403456 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_198 : BalancedBoolean.allOn Pascal423Finite.acceptable 405504 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_199 : BalancedBoolean.allOn Pascal423Finite.acceptable 407552 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_200 : BalancedBoolean.allOn Pascal423Finite.acceptable 409600 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_201 : BalancedBoolean.allOn Pascal423Finite.acceptable 411648 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_202 : BalancedBoolean.allOn Pascal423Finite.acceptable 413696 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_203 : BalancedBoolean.allOn Pascal423Finite.acceptable 415744 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_204 : BalancedBoolean.allOn Pascal423Finite.acceptable 417792 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_205 : BalancedBoolean.allOn Pascal423Finite.acceptable 419840 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_206 : BalancedBoolean.allOn Pascal423Finite.acceptable 421888 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_207 : BalancedBoolean.allOn Pascal423Finite.acceptable 423936 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_208 : BalancedBoolean.allOn Pascal423Finite.acceptable 425984 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_209 : BalancedBoolean.allOn Pascal423Finite.acceptable 428032 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_210 : BalancedBoolean.allOn Pascal423Finite.acceptable 430080 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_211 : BalancedBoolean.allOn Pascal423Finite.acceptable 432128 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_212 : BalancedBoolean.allOn Pascal423Finite.acceptable 434176 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_213 : BalancedBoolean.allOn Pascal423Finite.acceptable 436224 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_214 : BalancedBoolean.allOn Pascal423Finite.acceptable 438272 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_215 : BalancedBoolean.allOn Pascal423Finite.acceptable 440320 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_216 : BalancedBoolean.allOn Pascal423Finite.acceptable 442368 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_217 : BalancedBoolean.allOn Pascal423Finite.acceptable 444416 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_218 : BalancedBoolean.allOn Pascal423Finite.acceptable 446464 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_219 : BalancedBoolean.allOn Pascal423Finite.acceptable 448512 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_220 : BalancedBoolean.allOn Pascal423Finite.acceptable 450560 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_221 : BalancedBoolean.allOn Pascal423Finite.acceptable 452608 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_222 : BalancedBoolean.allOn Pascal423Finite.acceptable 454656 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_223 : BalancedBoolean.allOn Pascal423Finite.acceptable 456704 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_224 : BalancedBoolean.allOn Pascal423Finite.acceptable 458752 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_225 : BalancedBoolean.allOn Pascal423Finite.acceptable 460800 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_226 : BalancedBoolean.allOn Pascal423Finite.acceptable 462848 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_227 : BalancedBoolean.allOn Pascal423Finite.acceptable 464896 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_228 : BalancedBoolean.allOn Pascal423Finite.acceptable 466944 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_229 : BalancedBoolean.allOn Pascal423Finite.acceptable 468992 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_230 : BalancedBoolean.allOn Pascal423Finite.acceptable 471040 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_231 : BalancedBoolean.allOn Pascal423Finite.acceptable 473088 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_232 : BalancedBoolean.allOn Pascal423Finite.acceptable 475136 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_233 : BalancedBoolean.allOn Pascal423Finite.acceptable 477184 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_234 : BalancedBoolean.allOn Pascal423Finite.acceptable 479232 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_235 : BalancedBoolean.allOn Pascal423Finite.acceptable 481280 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_236 : BalancedBoolean.allOn Pascal423Finite.acceptable 483328 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_237 : BalancedBoolean.allOn Pascal423Finite.acceptable 485376 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_238 : BalancedBoolean.allOn Pascal423Finite.acceptable 487424 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_239 : BalancedBoolean.allOn Pascal423Finite.acceptable 489472 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_240 : BalancedBoolean.allOn Pascal423Finite.acceptable 491520 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_241 : BalancedBoolean.allOn Pascal423Finite.acceptable 493568 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_242 : BalancedBoolean.allOn Pascal423Finite.acceptable 495616 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_243 : BalancedBoolean.allOn Pascal423Finite.acceptable 497664 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_244 : BalancedBoolean.allOn Pascal423Finite.acceptable 499712 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_245 : BalancedBoolean.allOn Pascal423Finite.acceptable 501760 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_246 : BalancedBoolean.allOn Pascal423Finite.acceptable 503808 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_247 : BalancedBoolean.allOn Pascal423Finite.acceptable 505856 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_248 : BalancedBoolean.allOn Pascal423Finite.acceptable 507904 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_249 : BalancedBoolean.allOn Pascal423Finite.acceptable 509952 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_250 : BalancedBoolean.allOn Pascal423Finite.acceptable 512000 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_251 : BalancedBoolean.allOn Pascal423Finite.acceptable 514048 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_252 : BalancedBoolean.allOn Pascal423Finite.acceptable 516096 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_253 : BalancedBoolean.allOn Pascal423Finite.acceptable 518144 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_254 : BalancedBoolean.allOn Pascal423Finite.acceptable 520192 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_255 : BalancedBoolean.allOn Pascal423Finite.acceptable 522240 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_256 : BalancedBoolean.allOn Pascal423Finite.acceptable 524288 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_257 : BalancedBoolean.allOn Pascal423Finite.acceptable 526336 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_258 : BalancedBoolean.allOn Pascal423Finite.acceptable 528384 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_259 : BalancedBoolean.allOn Pascal423Finite.acceptable 530432 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_260 : BalancedBoolean.allOn Pascal423Finite.acceptable 532480 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_261 : BalancedBoolean.allOn Pascal423Finite.acceptable 534528 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_262 : BalancedBoolean.allOn Pascal423Finite.acceptable 536576 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_263 : BalancedBoolean.allOn Pascal423Finite.acceptable 538624 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_264 : BalancedBoolean.allOn Pascal423Finite.acceptable 540672 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_265 : BalancedBoolean.allOn Pascal423Finite.acceptable 542720 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_266 : BalancedBoolean.allOn Pascal423Finite.acceptable 544768 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_267 : BalancedBoolean.allOn Pascal423Finite.acceptable 546816 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_268 : BalancedBoolean.allOn Pascal423Finite.acceptable 548864 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_269 : BalancedBoolean.allOn Pascal423Finite.acceptable 550912 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_270 : BalancedBoolean.allOn Pascal423Finite.acceptable 552960 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_271 : BalancedBoolean.allOn Pascal423Finite.acceptable 555008 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_272 : BalancedBoolean.allOn Pascal423Finite.acceptable 557056 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_273 : BalancedBoolean.allOn Pascal423Finite.acceptable 559104 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_274 : BalancedBoolean.allOn Pascal423Finite.acceptable 561152 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_275 : BalancedBoolean.allOn Pascal423Finite.acceptable 563200 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_276 : BalancedBoolean.allOn Pascal423Finite.acceptable 565248 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_277 : BalancedBoolean.allOn Pascal423Finite.acceptable 567296 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_278 : BalancedBoolean.allOn Pascal423Finite.acceptable 569344 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_279 : BalancedBoolean.allOn Pascal423Finite.acceptable 571392 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_280 : BalancedBoolean.allOn Pascal423Finite.acceptable 573440 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_281 : BalancedBoolean.allOn Pascal423Finite.acceptable 575488 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_282 : BalancedBoolean.allOn Pascal423Finite.acceptable 577536 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_283 : BalancedBoolean.allOn Pascal423Finite.acceptable 579584 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_284 : BalancedBoolean.allOn Pascal423Finite.acceptable 581632 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_285 : BalancedBoolean.allOn Pascal423Finite.acceptable 583680 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_286 : BalancedBoolean.allOn Pascal423Finite.acceptable 585728 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_287 : BalancedBoolean.allOn Pascal423Finite.acceptable 587776 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_288 : BalancedBoolean.allOn Pascal423Finite.acceptable 589824 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_289 : BalancedBoolean.allOn Pascal423Finite.acceptable 591872 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_290 : BalancedBoolean.allOn Pascal423Finite.acceptable 593920 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_291 : BalancedBoolean.allOn Pascal423Finite.acceptable 595968 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_292 : BalancedBoolean.allOn Pascal423Finite.acceptable 598016 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_293 : BalancedBoolean.allOn Pascal423Finite.acceptable 600064 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_294 : BalancedBoolean.allOn Pascal423Finite.acceptable 602112 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_295 : BalancedBoolean.allOn Pascal423Finite.acceptable 604160 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_296 : BalancedBoolean.allOn Pascal423Finite.acceptable 606208 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_297 : BalancedBoolean.allOn Pascal423Finite.acceptable 608256 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_298 : BalancedBoolean.allOn Pascal423Finite.acceptable 610304 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_299 : BalancedBoolean.allOn Pascal423Finite.acceptable 612352 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_300 : BalancedBoolean.allOn Pascal423Finite.acceptable 614400 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_301 : BalancedBoolean.allOn Pascal423Finite.acceptable 616448 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_302 : BalancedBoolean.allOn Pascal423Finite.acceptable 618496 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_303 : BalancedBoolean.allOn Pascal423Finite.acceptable 620544 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_304 : BalancedBoolean.allOn Pascal423Finite.acceptable 622592 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_305 : BalancedBoolean.allOn Pascal423Finite.acceptable 624640 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_306 : BalancedBoolean.allOn Pascal423Finite.acceptable 626688 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_307 : BalancedBoolean.allOn Pascal423Finite.acceptable 628736 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_308 : BalancedBoolean.allOn Pascal423Finite.acceptable 630784 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_309 : BalancedBoolean.allOn Pascal423Finite.acceptable 632832 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_310 : BalancedBoolean.allOn Pascal423Finite.acceptable 634880 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_311 : BalancedBoolean.allOn Pascal423Finite.acceptable 636928 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_312 : BalancedBoolean.allOn Pascal423Finite.acceptable 638976 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_313 : BalancedBoolean.allOn Pascal423Finite.acceptable 641024 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_314 : BalancedBoolean.allOn Pascal423Finite.acceptable 643072 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_315 : BalancedBoolean.allOn Pascal423Finite.acceptable 645120 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_316 : BalancedBoolean.allOn Pascal423Finite.acceptable 647168 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_317 : BalancedBoolean.allOn Pascal423Finite.acceptable 649216 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_318 : BalancedBoolean.allOn Pascal423Finite.acceptable 651264 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_319 : BalancedBoolean.allOn Pascal423Finite.acceptable 653312 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_320 : BalancedBoolean.allOn Pascal423Finite.acceptable 655360 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_321 : BalancedBoolean.allOn Pascal423Finite.acceptable 657408 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_322 : BalancedBoolean.allOn Pascal423Finite.acceptable 659456 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_323 : BalancedBoolean.allOn Pascal423Finite.acceptable 661504 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_324 : BalancedBoolean.allOn Pascal423Finite.acceptable 663552 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_325 : BalancedBoolean.allOn Pascal423Finite.acceptable 665600 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_326 : BalancedBoolean.allOn Pascal423Finite.acceptable 667648 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_327 : BalancedBoolean.allOn Pascal423Finite.acceptable 669696 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_328 : BalancedBoolean.allOn Pascal423Finite.acceptable 671744 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_329 : BalancedBoolean.allOn Pascal423Finite.acceptable 673792 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_330 : BalancedBoolean.allOn Pascal423Finite.acceptable 675840 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_331 : BalancedBoolean.allOn Pascal423Finite.acceptable 677888 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_332 : BalancedBoolean.allOn Pascal423Finite.acceptable 679936 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_333 : BalancedBoolean.allOn Pascal423Finite.acceptable 681984 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_334 : BalancedBoolean.allOn Pascal423Finite.acceptable 684032 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_335 : BalancedBoolean.allOn Pascal423Finite.acceptable 686080 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_336 : BalancedBoolean.allOn Pascal423Finite.acceptable 688128 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_337 : BalancedBoolean.allOn Pascal423Finite.acceptable 690176 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_338 : BalancedBoolean.allOn Pascal423Finite.acceptable 692224 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_339 : BalancedBoolean.allOn Pascal423Finite.acceptable 694272 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_340 : BalancedBoolean.allOn Pascal423Finite.acceptable 696320 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_341 : BalancedBoolean.allOn Pascal423Finite.acceptable 698368 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_342 : BalancedBoolean.allOn Pascal423Finite.acceptable 700416 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_343 : BalancedBoolean.allOn Pascal423Finite.acceptable 702464 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_344 : BalancedBoolean.allOn Pascal423Finite.acceptable 704512 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_345 : BalancedBoolean.allOn Pascal423Finite.acceptable 706560 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_346 : BalancedBoolean.allOn Pascal423Finite.acceptable 708608 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_347 : BalancedBoolean.allOn Pascal423Finite.acceptable 710656 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_348 : BalancedBoolean.allOn Pascal423Finite.acceptable 712704 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_349 : BalancedBoolean.allOn Pascal423Finite.acceptable 714752 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_350 : BalancedBoolean.allOn Pascal423Finite.acceptable 716800 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_351 : BalancedBoolean.allOn Pascal423Finite.acceptable 718848 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_352 : BalancedBoolean.allOn Pascal423Finite.acceptable 720896 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_353 : BalancedBoolean.allOn Pascal423Finite.acceptable 722944 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_354 : BalancedBoolean.allOn Pascal423Finite.acceptable 724992 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_355 : BalancedBoolean.allOn Pascal423Finite.acceptable 727040 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_356 : BalancedBoolean.allOn Pascal423Finite.acceptable 729088 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_357 : BalancedBoolean.allOn Pascal423Finite.acceptable 731136 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_358 : BalancedBoolean.allOn Pascal423Finite.acceptable 733184 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_359 : BalancedBoolean.allOn Pascal423Finite.acceptable 735232 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_360 : BalancedBoolean.allOn Pascal423Finite.acceptable 737280 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_361 : BalancedBoolean.allOn Pascal423Finite.acceptable 739328 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_362 : BalancedBoolean.allOn Pascal423Finite.acceptable 741376 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_363 : BalancedBoolean.allOn Pascal423Finite.acceptable 743424 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_364 : BalancedBoolean.allOn Pascal423Finite.acceptable 745472 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_365 : BalancedBoolean.allOn Pascal423Finite.acceptable 747520 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_366 : BalancedBoolean.allOn Pascal423Finite.acceptable 749568 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_367 : BalancedBoolean.allOn Pascal423Finite.acceptable 751616 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_368 : BalancedBoolean.allOn Pascal423Finite.acceptable 753664 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_369 : BalancedBoolean.allOn Pascal423Finite.acceptable 755712 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_370 : BalancedBoolean.allOn Pascal423Finite.acceptable 757760 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_371 : BalancedBoolean.allOn Pascal423Finite.acceptable 759808 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_372 : BalancedBoolean.allOn Pascal423Finite.acceptable 761856 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_373 : BalancedBoolean.allOn Pascal423Finite.acceptable 763904 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_374 : BalancedBoolean.allOn Pascal423Finite.acceptable 765952 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_375 : BalancedBoolean.allOn Pascal423Finite.acceptable 768000 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_376 : BalancedBoolean.allOn Pascal423Finite.acceptable 770048 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_377 : BalancedBoolean.allOn Pascal423Finite.acceptable 772096 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_378 : BalancedBoolean.allOn Pascal423Finite.acceptable 774144 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_379 : BalancedBoolean.allOn Pascal423Finite.acceptable 776192 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_380 : BalancedBoolean.allOn Pascal423Finite.acceptable 778240 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_381 : BalancedBoolean.allOn Pascal423Finite.acceptable 780288 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_382 : BalancedBoolean.allOn Pascal423Finite.acceptable 782336 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_383 : BalancedBoolean.allOn Pascal423Finite.acceptable 784384 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_384 : BalancedBoolean.allOn Pascal423Finite.acceptable 786432 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_385 : BalancedBoolean.allOn Pascal423Finite.acceptable 788480 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_386 : BalancedBoolean.allOn Pascal423Finite.acceptable 790528 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_387 : BalancedBoolean.allOn Pascal423Finite.acceptable 792576 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_388 : BalancedBoolean.allOn Pascal423Finite.acceptable 794624 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_389 : BalancedBoolean.allOn Pascal423Finite.acceptable 796672 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_390 : BalancedBoolean.allOn Pascal423Finite.acceptable 798720 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_391 : BalancedBoolean.allOn Pascal423Finite.acceptable 800768 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_392 : BalancedBoolean.allOn Pascal423Finite.acceptable 802816 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_393 : BalancedBoolean.allOn Pascal423Finite.acceptable 804864 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_394 : BalancedBoolean.allOn Pascal423Finite.acceptable 806912 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_395 : BalancedBoolean.allOn Pascal423Finite.acceptable 808960 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_396 : BalancedBoolean.allOn Pascal423Finite.acceptable 811008 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_397 : BalancedBoolean.allOn Pascal423Finite.acceptable 813056 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_398 : BalancedBoolean.allOn Pascal423Finite.acceptable 815104 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_399 : BalancedBoolean.allOn Pascal423Finite.acceptable 817152 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_400 : BalancedBoolean.allOn Pascal423Finite.acceptable 819200 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_401 : BalancedBoolean.allOn Pascal423Finite.acceptable 821248 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_402 : BalancedBoolean.allOn Pascal423Finite.acceptable 823296 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_403 : BalancedBoolean.allOn Pascal423Finite.acceptable 825344 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_404 : BalancedBoolean.allOn Pascal423Finite.acceptable 827392 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_405 : BalancedBoolean.allOn Pascal423Finite.acceptable 829440 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_406 : BalancedBoolean.allOn Pascal423Finite.acceptable 831488 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_407 : BalancedBoolean.allOn Pascal423Finite.acceptable 833536 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_408 : BalancedBoolean.allOn Pascal423Finite.acceptable 835584 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_409 : BalancedBoolean.allOn Pascal423Finite.acceptable 837632 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_410 : BalancedBoolean.allOn Pascal423Finite.acceptable 839680 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_411 : BalancedBoolean.allOn Pascal423Finite.acceptable 841728 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_412 : BalancedBoolean.allOn Pascal423Finite.acceptable 843776 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_413 : BalancedBoolean.allOn Pascal423Finite.acceptable 845824 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_414 : BalancedBoolean.allOn Pascal423Finite.acceptable 847872 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_415 : BalancedBoolean.allOn Pascal423Finite.acceptable 849920 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_416 : BalancedBoolean.allOn Pascal423Finite.acceptable 851968 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_417 : BalancedBoolean.allOn Pascal423Finite.acceptable 854016 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_418 : BalancedBoolean.allOn Pascal423Finite.acceptable 856064 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_419 : BalancedBoolean.allOn Pascal423Finite.acceptable 858112 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_420 : BalancedBoolean.allOn Pascal423Finite.acceptable 860160 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_421 : BalancedBoolean.allOn Pascal423Finite.acceptable 862208 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_422 : BalancedBoolean.allOn Pascal423Finite.acceptable 864256 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_423 : BalancedBoolean.allOn Pascal423Finite.acceptable 866304 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_424 : BalancedBoolean.allOn Pascal423Finite.acceptable 868352 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_425 : BalancedBoolean.allOn Pascal423Finite.acceptable 870400 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_426 : BalancedBoolean.allOn Pascal423Finite.acceptable 872448 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_427 : BalancedBoolean.allOn Pascal423Finite.acceptable 874496 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_428 : BalancedBoolean.allOn Pascal423Finite.acceptable 876544 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_429 : BalancedBoolean.allOn Pascal423Finite.acceptable 878592 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_430 : BalancedBoolean.allOn Pascal423Finite.acceptable 880640 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_431 : BalancedBoolean.allOn Pascal423Finite.acceptable 882688 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_432 : BalancedBoolean.allOn Pascal423Finite.acceptable 884736 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_433 : BalancedBoolean.allOn Pascal423Finite.acceptable 886784 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_434 : BalancedBoolean.allOn Pascal423Finite.acceptable 888832 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_435 : BalancedBoolean.allOn Pascal423Finite.acceptable 890880 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_436 : BalancedBoolean.allOn Pascal423Finite.acceptable 892928 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_437 : BalancedBoolean.allOn Pascal423Finite.acceptable 894976 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_438 : BalancedBoolean.allOn Pascal423Finite.acceptable 897024 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_439 : BalancedBoolean.allOn Pascal423Finite.acceptable 899072 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_440 : BalancedBoolean.allOn Pascal423Finite.acceptable 901120 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_441 : BalancedBoolean.allOn Pascal423Finite.acceptable 903168 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_442 : BalancedBoolean.allOn Pascal423Finite.acceptable 905216 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_443 : BalancedBoolean.allOn Pascal423Finite.acceptable 907264 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_444 : BalancedBoolean.allOn Pascal423Finite.acceptable 909312 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_445 : BalancedBoolean.allOn Pascal423Finite.acceptable 911360 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_446 : BalancedBoolean.allOn Pascal423Finite.acceptable 913408 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_447 : BalancedBoolean.allOn Pascal423Finite.acceptable 915456 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_448 : BalancedBoolean.allOn Pascal423Finite.acceptable 917504 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_449 : BalancedBoolean.allOn Pascal423Finite.acceptable 919552 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_450 : BalancedBoolean.allOn Pascal423Finite.acceptable 921600 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_451 : BalancedBoolean.allOn Pascal423Finite.acceptable 923648 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_452 : BalancedBoolean.allOn Pascal423Finite.acceptable 925696 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_453 : BalancedBoolean.allOn Pascal423Finite.acceptable 927744 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_454 : BalancedBoolean.allOn Pascal423Finite.acceptable 929792 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_455 : BalancedBoolean.allOn Pascal423Finite.acceptable 931840 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_456 : BalancedBoolean.allOn Pascal423Finite.acceptable 933888 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_457 : BalancedBoolean.allOn Pascal423Finite.acceptable 935936 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_458 : BalancedBoolean.allOn Pascal423Finite.acceptable 937984 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_459 : BalancedBoolean.allOn Pascal423Finite.acceptable 940032 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_460 : BalancedBoolean.allOn Pascal423Finite.acceptable 942080 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_461 : BalancedBoolean.allOn Pascal423Finite.acceptable 944128 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_462 : BalancedBoolean.allOn Pascal423Finite.acceptable 946176 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_463 : BalancedBoolean.allOn Pascal423Finite.acceptable 948224 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_464 : BalancedBoolean.allOn Pascal423Finite.acceptable 950272 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_465 : BalancedBoolean.allOn Pascal423Finite.acceptable 952320 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_466 : BalancedBoolean.allOn Pascal423Finite.acceptable 954368 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_467 : BalancedBoolean.allOn Pascal423Finite.acceptable 956416 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_468 : BalancedBoolean.allOn Pascal423Finite.acceptable 958464 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_469 : BalancedBoolean.allOn Pascal423Finite.acceptable 960512 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_470 : BalancedBoolean.allOn Pascal423Finite.acceptable 962560 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_471 : BalancedBoolean.allOn Pascal423Finite.acceptable 964608 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_472 : BalancedBoolean.allOn Pascal423Finite.acceptable 966656 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_473 : BalancedBoolean.allOn Pascal423Finite.acceptable 968704 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_474 : BalancedBoolean.allOn Pascal423Finite.acceptable 970752 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_475 : BalancedBoolean.allOn Pascal423Finite.acceptable 972800 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_476 : BalancedBoolean.allOn Pascal423Finite.acceptable 974848 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_477 : BalancedBoolean.allOn Pascal423Finite.acceptable 976896 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_478 : BalancedBoolean.allOn Pascal423Finite.acceptable 978944 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_479 : BalancedBoolean.allOn Pascal423Finite.acceptable 980992 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_480 : BalancedBoolean.allOn Pascal423Finite.acceptable 983040 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_481 : BalancedBoolean.allOn Pascal423Finite.acceptable 985088 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_482 : BalancedBoolean.allOn Pascal423Finite.acceptable 987136 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_483 : BalancedBoolean.allOn Pascal423Finite.acceptable 989184 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_484 : BalancedBoolean.allOn Pascal423Finite.acceptable 991232 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_485 : BalancedBoolean.allOn Pascal423Finite.acceptable 993280 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_486 : BalancedBoolean.allOn Pascal423Finite.acceptable 995328 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_487 : BalancedBoolean.allOn Pascal423Finite.acceptable 997376 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_488 : BalancedBoolean.allOn Pascal423Finite.acceptable 999424 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_489 : BalancedBoolean.allOn Pascal423Finite.acceptable 1001472 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_490 : BalancedBoolean.allOn Pascal423Finite.acceptable 1003520 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_491 : BalancedBoolean.allOn Pascal423Finite.acceptable 1005568 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_492 : BalancedBoolean.allOn Pascal423Finite.acceptable 1007616 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_493 : BalancedBoolean.allOn Pascal423Finite.acceptable 1009664 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_494 : BalancedBoolean.allOn Pascal423Finite.acceptable 1011712 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_495 : BalancedBoolean.allOn Pascal423Finite.acceptable 1013760 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_496 : BalancedBoolean.allOn Pascal423Finite.acceptable 1015808 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_497 : BalancedBoolean.allOn Pascal423Finite.acceptable 1017856 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_498 : BalancedBoolean.allOn Pascal423Finite.acceptable 1019904 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_499 : BalancedBoolean.allOn Pascal423Finite.acceptable 1021952 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_500 : BalancedBoolean.allOn Pascal423Finite.acceptable 1024000 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_501 : BalancedBoolean.allOn Pascal423Finite.acceptable 1026048 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_502 : BalancedBoolean.allOn Pascal423Finite.acceptable 1028096 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_503 : BalancedBoolean.allOn Pascal423Finite.acceptable 1030144 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_504 : BalancedBoolean.allOn Pascal423Finite.acceptable 1032192 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_505 : BalancedBoolean.allOn Pascal423Finite.acceptable 1034240 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_506 : BalancedBoolean.allOn Pascal423Finite.acceptable 1036288 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_507 : BalancedBoolean.allOn Pascal423Finite.acceptable 1038336 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_508 : BalancedBoolean.allOn Pascal423Finite.acceptable 1040384 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_509 : BalancedBoolean.allOn Pascal423Finite.acceptable 1042432 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_510 : BalancedBoolean.allOn Pascal423Finite.acceptable 1044480 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_511 : BalancedBoolean.allOn Pascal423Finite.acceptable 1046528 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_512 : BalancedBoolean.allOn Pascal423Finite.acceptable 1048576 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_513 : BalancedBoolean.allOn Pascal423Finite.acceptable 1050624 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_514 : BalancedBoolean.allOn Pascal423Finite.acceptable 1052672 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_515 : BalancedBoolean.allOn Pascal423Finite.acceptable 1054720 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_516 : BalancedBoolean.allOn Pascal423Finite.acceptable 1056768 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_517 : BalancedBoolean.allOn Pascal423Finite.acceptable 1058816 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_518 : BalancedBoolean.allOn Pascal423Finite.acceptable 1060864 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_519 : BalancedBoolean.allOn Pascal423Finite.acceptable 1062912 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_520 : BalancedBoolean.allOn Pascal423Finite.acceptable 1064960 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_521 : BalancedBoolean.allOn Pascal423Finite.acceptable 1067008 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_522 : BalancedBoolean.allOn Pascal423Finite.acceptable 1069056 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_523 : BalancedBoolean.allOn Pascal423Finite.acceptable 1071104 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_524 : BalancedBoolean.allOn Pascal423Finite.acceptable 1073152 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_525 : BalancedBoolean.allOn Pascal423Finite.acceptable 1075200 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_526 : BalancedBoolean.allOn Pascal423Finite.acceptable 1077248 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_527 : BalancedBoolean.allOn Pascal423Finite.acceptable 1079296 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_528 : BalancedBoolean.allOn Pascal423Finite.acceptable 1081344 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_529 : BalancedBoolean.allOn Pascal423Finite.acceptable 1083392 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_530 : BalancedBoolean.allOn Pascal423Finite.acceptable 1085440 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_531 : BalancedBoolean.allOn Pascal423Finite.acceptable 1087488 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_532 : BalancedBoolean.allOn Pascal423Finite.acceptable 1089536 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_533 : BalancedBoolean.allOn Pascal423Finite.acceptable 1091584 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_534 : BalancedBoolean.allOn Pascal423Finite.acceptable 1093632 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_535 : BalancedBoolean.allOn Pascal423Finite.acceptable 1095680 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_536 : BalancedBoolean.allOn Pascal423Finite.acceptable 1097728 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_537 : BalancedBoolean.allOn Pascal423Finite.acceptable 1099776 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_538 : BalancedBoolean.allOn Pascal423Finite.acceptable 1101824 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_539 : BalancedBoolean.allOn Pascal423Finite.acceptable 1103872 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_540 : BalancedBoolean.allOn Pascal423Finite.acceptable 1105920 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_541 : BalancedBoolean.allOn Pascal423Finite.acceptable 1107968 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_542 : BalancedBoolean.allOn Pascal423Finite.acceptable 1110016 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_543 : BalancedBoolean.allOn Pascal423Finite.acceptable 1112064 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_544 : BalancedBoolean.allOn Pascal423Finite.acceptable 1114112 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_545 : BalancedBoolean.allOn Pascal423Finite.acceptable 1116160 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_546 : BalancedBoolean.allOn Pascal423Finite.acceptable 1118208 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_547 : BalancedBoolean.allOn Pascal423Finite.acceptable 1120256 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_548 : BalancedBoolean.allOn Pascal423Finite.acceptable 1122304 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_549 : BalancedBoolean.allOn Pascal423Finite.acceptable 1124352 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_550 : BalancedBoolean.allOn Pascal423Finite.acceptable 1126400 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_551 : BalancedBoolean.allOn Pascal423Finite.acceptable 1128448 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_552 : BalancedBoolean.allOn Pascal423Finite.acceptable 1130496 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_553 : BalancedBoolean.allOn Pascal423Finite.acceptable 1132544 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_554 : BalancedBoolean.allOn Pascal423Finite.acceptable 1134592 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_555 : BalancedBoolean.allOn Pascal423Finite.acceptable 1136640 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_556 : BalancedBoolean.allOn Pascal423Finite.acceptable 1138688 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_557 : BalancedBoolean.allOn Pascal423Finite.acceptable 1140736 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_558 : BalancedBoolean.allOn Pascal423Finite.acceptable 1142784 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_559 : BalancedBoolean.allOn Pascal423Finite.acceptable 1144832 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_560 : BalancedBoolean.allOn Pascal423Finite.acceptable 1146880 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_561 : BalancedBoolean.allOn Pascal423Finite.acceptable 1148928 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_562 : BalancedBoolean.allOn Pascal423Finite.acceptable 1150976 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_563 : BalancedBoolean.allOn Pascal423Finite.acceptable 1153024 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_564 : BalancedBoolean.allOn Pascal423Finite.acceptable 1155072 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_565 : BalancedBoolean.allOn Pascal423Finite.acceptable 1157120 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_566 : BalancedBoolean.allOn Pascal423Finite.acceptable 1159168 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_567 : BalancedBoolean.allOn Pascal423Finite.acceptable 1161216 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_568 : BalancedBoolean.allOn Pascal423Finite.acceptable 1163264 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_569 : BalancedBoolean.allOn Pascal423Finite.acceptable 1165312 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_570 : BalancedBoolean.allOn Pascal423Finite.acceptable 1167360 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_571 : BalancedBoolean.allOn Pascal423Finite.acceptable 1169408 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_572 : BalancedBoolean.allOn Pascal423Finite.acceptable 1171456 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_573 : BalancedBoolean.allOn Pascal423Finite.acceptable 1173504 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_574 : BalancedBoolean.allOn Pascal423Finite.acceptable 1175552 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_575 : BalancedBoolean.allOn Pascal423Finite.acceptable 1177600 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_576 : BalancedBoolean.allOn Pascal423Finite.acceptable 1179648 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_577 : BalancedBoolean.allOn Pascal423Finite.acceptable 1181696 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_578 : BalancedBoolean.allOn Pascal423Finite.acceptable 1183744 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_579 : BalancedBoolean.allOn Pascal423Finite.acceptable 1185792 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_580 : BalancedBoolean.allOn Pascal423Finite.acceptable 1187840 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_581 : BalancedBoolean.allOn Pascal423Finite.acceptable 1189888 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_582 : BalancedBoolean.allOn Pascal423Finite.acceptable 1191936 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_583 : BalancedBoolean.allOn Pascal423Finite.acceptable 1193984 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_584 : BalancedBoolean.allOn Pascal423Finite.acceptable 1196032 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_585 : BalancedBoolean.allOn Pascal423Finite.acceptable 1198080 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_586 : BalancedBoolean.allOn Pascal423Finite.acceptable 1200128 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_587 : BalancedBoolean.allOn Pascal423Finite.acceptable 1202176 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_588 : BalancedBoolean.allOn Pascal423Finite.acceptable 1204224 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_589 : BalancedBoolean.allOn Pascal423Finite.acceptable 1206272 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_590 : BalancedBoolean.allOn Pascal423Finite.acceptable 1208320 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_591 : BalancedBoolean.allOn Pascal423Finite.acceptable 1210368 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_592 : BalancedBoolean.allOn Pascal423Finite.acceptable 1212416 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_593 : BalancedBoolean.allOn Pascal423Finite.acceptable 1214464 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_594 : BalancedBoolean.allOn Pascal423Finite.acceptable 1216512 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_595 : BalancedBoolean.allOn Pascal423Finite.acceptable 1218560 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_596 : BalancedBoolean.allOn Pascal423Finite.acceptable 1220608 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_597 : BalancedBoolean.allOn Pascal423Finite.acceptable 1222656 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_598 : BalancedBoolean.allOn Pascal423Finite.acceptable 1224704 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_599 : BalancedBoolean.allOn Pascal423Finite.acceptable 1226752 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_600 : BalancedBoolean.allOn Pascal423Finite.acceptable 1228800 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_601 : BalancedBoolean.allOn Pascal423Finite.acceptable 1230848 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_602 : BalancedBoolean.allOn Pascal423Finite.acceptable 1232896 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_603 : BalancedBoolean.allOn Pascal423Finite.acceptable 1234944 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_604 : BalancedBoolean.allOn Pascal423Finite.acceptable 1236992 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_605 : BalancedBoolean.allOn Pascal423Finite.acceptable 1239040 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_606 : BalancedBoolean.allOn Pascal423Finite.acceptable 1241088 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_607 : BalancedBoolean.allOn Pascal423Finite.acceptable 1243136 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_608 : BalancedBoolean.allOn Pascal423Finite.acceptable 1245184 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_609 : BalancedBoolean.allOn Pascal423Finite.acceptable 1247232 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_610 : BalancedBoolean.allOn Pascal423Finite.acceptable 1249280 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_611 : BalancedBoolean.allOn Pascal423Finite.acceptable 1251328 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_612 : BalancedBoolean.allOn Pascal423Finite.acceptable 1253376 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_613 : BalancedBoolean.allOn Pascal423Finite.acceptable 1255424 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_614 : BalancedBoolean.allOn Pascal423Finite.acceptable 1257472 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_615 : BalancedBoolean.allOn Pascal423Finite.acceptable 1259520 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_616 : BalancedBoolean.allOn Pascal423Finite.acceptable 1261568 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_617 : BalancedBoolean.allOn Pascal423Finite.acceptable 1263616 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_618 : BalancedBoolean.allOn Pascal423Finite.acceptable 1265664 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_619 : BalancedBoolean.allOn Pascal423Finite.acceptable 1267712 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_620 : BalancedBoolean.allOn Pascal423Finite.acceptable 1269760 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_621 : BalancedBoolean.allOn Pascal423Finite.acceptable 1271808 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_622 : BalancedBoolean.allOn Pascal423Finite.acceptable 1273856 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev block_623 : BalancedBoolean.allOn Pascal423Finite.acceptable 1275904 11=true := by
  rw [← Pascal423Finite.fast_allOn_eq]
  decide +kernel

end Pascal423Checks

-- Source module: Pascal423SieveFinish

namespace Pascal423Finite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev tail_allOn (base r : ℕ) (hb : 1275729<base) :
    BalancedBoolean.allOn acceptable base r=true := by
  induction r generalizing base with
  | zero => simp [BalancedBoolean.allOn,acceptable,hb]
  | succ r ih =>
    change (BalancedBoolean.allOn acceptable base r &&
      BalancedBoolean.allOn acceptable (base+2^r) r)=true
    simpa only [Bool.and_eq_true] using And.intro (ih base hb) (ih (base+2^r) (lt_of_lt_of_le hb (Nat.le_add_right base (2^r))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev join (base r : ℕ)
    (hl : BalancedBoolean.allOn acceptable base r=true)
    (hr : BalancedBoolean.allOn acceptable (base+2^r) r=true) :
    BalancedBoolean.allOn acceptable base (r+1)=true := by
  change (BalancedBoolean.allOn acceptable base r && BalancedBoolean.allOn acceptable (base+2^r) r)=true
  simpa only [Bool.and_eq_true] using And.intro hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev all_checked : BalancedBoolean.allOn acceptable 0 21=true :=
  (join 0 20 (join 0 19 (join 0 18 (join 0 17 (join 0 16 (join 0 15 (join 0 14 (join 0 13 (join 0 12 (join 0 11 Pascal423Checks.block_0 Pascal423Checks.block_1) (join 4096 11 Pascal423Checks.block_2 Pascal423Checks.block_3)) (join 8192 12 (join 8192 11 Pascal423Checks.block_4 Pascal423Checks.block_5) (join 12288 11 Pascal423Checks.block_6 Pascal423Checks.block_7))) (join 16384 13 (join 16384 12 (join 16384 11 Pascal423Checks.block_8 Pascal423Checks.block_9) (join 20480 11 Pascal423Checks.block_10 Pascal423Checks.block_11)) (join 24576 12 (join 24576 11 Pascal423Checks.block_12 Pascal423Checks.block_13) (join 28672 11 Pascal423Checks.block_14 Pascal423Checks.block_15)))) (join 32768 14 (join 32768 13 (join 32768 12 (join 32768 11 Pascal423Checks.block_16 Pascal423Checks.block_17) (join 36864 11 Pascal423Checks.block_18 Pascal423Checks.block_19)) (join 40960 12 (join 40960 11 Pascal423Checks.block_20 Pascal423Checks.block_21) (join 45056 11 Pascal423Checks.block_22 Pascal423Checks.block_23))) (join 49152 13 (join 49152 12 (join 49152 11 Pascal423Checks.block_24 Pascal423Checks.block_25) (join 53248 11 Pascal423Checks.block_26 Pascal423Checks.block_27)) (join 57344 12 (join 57344 11 Pascal423Checks.block_28 Pascal423Checks.block_29) (join 61440 11 Pascal423Checks.block_30 Pascal423Checks.block_31))))) (join 65536 15 (join 65536 14 (join 65536 13 (join 65536 12 (join 65536 11 Pascal423Checks.block_32 Pascal423Checks.block_33) (join 69632 11 Pascal423Checks.block_34 Pascal423Checks.block_35)) (join 73728 12 (join 73728 11 Pascal423Checks.block_36 Pascal423Checks.block_37) (join 77824 11 Pascal423Checks.block_38 Pascal423Checks.block_39))) (join 81920 13 (join 81920 12 (join 81920 11 Pascal423Checks.block_40 Pascal423Checks.block_41) (join 86016 11 Pascal423Checks.block_42 Pascal423Checks.block_43)) (join 90112 12 (join 90112 11 Pascal423Checks.block_44 Pascal423Checks.block_45) (join 94208 11 Pascal423Checks.block_46 Pascal423Checks.block_47)))) (join 98304 14 (join 98304 13 (join 98304 12 (join 98304 11 Pascal423Checks.block_48 Pascal423Checks.block_49) (join 102400 11 Pascal423Checks.block_50 Pascal423Checks.block_51)) (join 106496 12 (join 106496 11 Pascal423Checks.block_52 Pascal423Checks.block_53) (join 110592 11 Pascal423Checks.block_54 Pascal423Checks.block_55))) (join 114688 13 (join 114688 12 (join 114688 11 Pascal423Checks.block_56 Pascal423Checks.block_57) (join 118784 11 Pascal423Checks.block_58 Pascal423Checks.block_59)) (join 122880 12 (join 122880 11 Pascal423Checks.block_60 Pascal423Checks.block_61) (join 126976 11 Pascal423Checks.block_62 Pascal423Checks.block_63)))))) (join 131072 16 (join 131072 15 (join 131072 14 (join 131072 13 (join 131072 12 (join 131072 11 Pascal423Checks.block_64 Pascal423Checks.block_65) (join 135168 11 Pascal423Checks.block_66 Pascal423Checks.block_67)) (join 139264 12 (join 139264 11 Pascal423Checks.block_68 Pascal423Checks.block_69) (join 143360 11 Pascal423Checks.block_70 Pascal423Checks.block_71))) (join 147456 13 (join 147456 12 (join 147456 11 Pascal423Checks.block_72 Pascal423Checks.block_73) (join 151552 11 Pascal423Checks.block_74 Pascal423Checks.block_75)) (join 155648 12 (join 155648 11 Pascal423Checks.block_76 Pascal423Checks.block_77) (join 159744 11 Pascal423Checks.block_78 Pascal423Checks.block_79)))) (join 163840 14 (join 163840 13 (join 163840 12 (join 163840 11 Pascal423Checks.block_80 Pascal423Checks.block_81) (join 167936 11 Pascal423Checks.block_82 Pascal423Checks.block_83)) (join 172032 12 (join 172032 11 Pascal423Checks.block_84 Pascal423Checks.block_85) (join 176128 11 Pascal423Checks.block_86 Pascal423Checks.block_87))) (join 180224 13 (join 180224 12 (join 180224 11 Pascal423Checks.block_88 Pascal423Checks.block_89) (join 184320 11 Pascal423Checks.block_90 Pascal423Checks.block_91)) (join 188416 12 (join 188416 11 Pascal423Checks.block_92 Pascal423Checks.block_93) (join 192512 11 Pascal423Checks.block_94 Pascal423Checks.block_95))))) (join 196608 15 (join 196608 14 (join 196608 13 (join 196608 12 (join 196608 11 Pascal423Checks.block_96 Pascal423Checks.block_97) (join 200704 11 Pascal423Checks.block_98 Pascal423Checks.block_99)) (join 204800 12 (join 204800 11 Pascal423Checks.block_100 Pascal423Checks.block_101) (join 208896 11 Pascal423Checks.block_102 Pascal423Checks.block_103))) (join 212992 13 (join 212992 12 (join 212992 11 Pascal423Checks.block_104 Pascal423Checks.block_105) (join 217088 11 Pascal423Checks.block_106 Pascal423Checks.block_107)) (join 221184 12 (join 221184 11 Pascal423Checks.block_108 Pascal423Checks.block_109) (join 225280 11 Pascal423Checks.block_110 Pascal423Checks.block_111)))) (join 229376 14 (join 229376 13 (join 229376 12 (join 229376 11 Pascal423Checks.block_112 Pascal423Checks.block_113) (join 233472 11 Pascal423Checks.block_114 Pascal423Checks.block_115)) (join 237568 12 (join 237568 11 Pascal423Checks.block_116 Pascal423Checks.block_117) (join 241664 11 Pascal423Checks.block_118 Pascal423Checks.block_119))) (join 245760 13 (join 245760 12 (join 245760 11 Pascal423Checks.block_120 Pascal423Checks.block_121) (join 249856 11 Pascal423Checks.block_122 Pascal423Checks.block_123)) (join 253952 12 (join 253952 11 Pascal423Checks.block_124 Pascal423Checks.block_125) (join 258048 11 Pascal423Checks.block_126 Pascal423Checks.block_127))))))) (join 262144 17 (join 262144 16 (join 262144 15 (join 262144 14 (join 262144 13 (join 262144 12 (join 262144 11 Pascal423Checks.block_128 Pascal423Checks.block_129) (join 266240 11 Pascal423Checks.block_130 Pascal423Checks.block_131)) (join 270336 12 (join 270336 11 Pascal423Checks.block_132 Pascal423Checks.block_133) (join 274432 11 Pascal423Checks.block_134 Pascal423Checks.block_135))) (join 278528 13 (join 278528 12 (join 278528 11 Pascal423Checks.block_136 Pascal423Checks.block_137) (join 282624 11 Pascal423Checks.block_138 Pascal423Checks.block_139)) (join 286720 12 (join 286720 11 Pascal423Checks.block_140 Pascal423Checks.block_141) (join 290816 11 Pascal423Checks.block_142 Pascal423Checks.block_143)))) (join 294912 14 (join 294912 13 (join 294912 12 (join 294912 11 Pascal423Checks.block_144 Pascal423Checks.block_145) (join 299008 11 Pascal423Checks.block_146 Pascal423Checks.block_147)) (join 303104 12 (join 303104 11 Pascal423Checks.block_148 Pascal423Checks.block_149) (join 307200 11 Pascal423Checks.block_150 Pascal423Checks.block_151))) (join 311296 13 (join 311296 12 (join 311296 11 Pascal423Checks.block_152 Pascal423Checks.block_153) (join 315392 11 Pascal423Checks.block_154 Pascal423Checks.block_155)) (join 319488 12 (join 319488 11 Pascal423Checks.block_156 Pascal423Checks.block_157) (join 323584 11 Pascal423Checks.block_158 Pascal423Checks.block_159))))) (join 327680 15 (join 327680 14 (join 327680 13 (join 327680 12 (join 327680 11 Pascal423Checks.block_160 Pascal423Checks.block_161) (join 331776 11 Pascal423Checks.block_162 Pascal423Checks.block_163)) (join 335872 12 (join 335872 11 Pascal423Checks.block_164 Pascal423Checks.block_165) (join 339968 11 Pascal423Checks.block_166 Pascal423Checks.block_167))) (join 344064 13 (join 344064 12 (join 344064 11 Pascal423Checks.block_168 Pascal423Checks.block_169) (join 348160 11 Pascal423Checks.block_170 Pascal423Checks.block_171)) (join 352256 12 (join 352256 11 Pascal423Checks.block_172 Pascal423Checks.block_173) (join 356352 11 Pascal423Checks.block_174 Pascal423Checks.block_175)))) (join 360448 14 (join 360448 13 (join 360448 12 (join 360448 11 Pascal423Checks.block_176 Pascal423Checks.block_177) (join 364544 11 Pascal423Checks.block_178 Pascal423Checks.block_179)) (join 368640 12 (join 368640 11 Pascal423Checks.block_180 Pascal423Checks.block_181) (join 372736 11 Pascal423Checks.block_182 Pascal423Checks.block_183))) (join 376832 13 (join 376832 12 (join 376832 11 Pascal423Checks.block_184 Pascal423Checks.block_185) (join 380928 11 Pascal423Checks.block_186 Pascal423Checks.block_187)) (join 385024 12 (join 385024 11 Pascal423Checks.block_188 Pascal423Checks.block_189) (join 389120 11 Pascal423Checks.block_190 Pascal423Checks.block_191)))))) (join 393216 16 (join 393216 15 (join 393216 14 (join 393216 13 (join 393216 12 (join 393216 11 Pascal423Checks.block_192 Pascal423Checks.block_193) (join 397312 11 Pascal423Checks.block_194 Pascal423Checks.block_195)) (join 401408 12 (join 401408 11 Pascal423Checks.block_196 Pascal423Checks.block_197) (join 405504 11 Pascal423Checks.block_198 Pascal423Checks.block_199))) (join 409600 13 (join 409600 12 (join 409600 11 Pascal423Checks.block_200 Pascal423Checks.block_201) (join 413696 11 Pascal423Checks.block_202 Pascal423Checks.block_203)) (join 417792 12 (join 417792 11 Pascal423Checks.block_204 Pascal423Checks.block_205) (join 421888 11 Pascal423Checks.block_206 Pascal423Checks.block_207)))) (join 425984 14 (join 425984 13 (join 425984 12 (join 425984 11 Pascal423Checks.block_208 Pascal423Checks.block_209) (join 430080 11 Pascal423Checks.block_210 Pascal423Checks.block_211)) (join 434176 12 (join 434176 11 Pascal423Checks.block_212 Pascal423Checks.block_213) (join 438272 11 Pascal423Checks.block_214 Pascal423Checks.block_215))) (join 442368 13 (join 442368 12 (join 442368 11 Pascal423Checks.block_216 Pascal423Checks.block_217) (join 446464 11 Pascal423Checks.block_218 Pascal423Checks.block_219)) (join 450560 12 (join 450560 11 Pascal423Checks.block_220 Pascal423Checks.block_221) (join 454656 11 Pascal423Checks.block_222 Pascal423Checks.block_223))))) (join 458752 15 (join 458752 14 (join 458752 13 (join 458752 12 (join 458752 11 Pascal423Checks.block_224 Pascal423Checks.block_225) (join 462848 11 Pascal423Checks.block_226 Pascal423Checks.block_227)) (join 466944 12 (join 466944 11 Pascal423Checks.block_228 Pascal423Checks.block_229) (join 471040 11 Pascal423Checks.block_230 Pascal423Checks.block_231))) (join 475136 13 (join 475136 12 (join 475136 11 Pascal423Checks.block_232 Pascal423Checks.block_233) (join 479232 11 Pascal423Checks.block_234 Pascal423Checks.block_235)) (join 483328 12 (join 483328 11 Pascal423Checks.block_236 Pascal423Checks.block_237) (join 487424 11 Pascal423Checks.block_238 Pascal423Checks.block_239)))) (join 491520 14 (join 491520 13 (join 491520 12 (join 491520 11 Pascal423Checks.block_240 Pascal423Checks.block_241) (join 495616 11 Pascal423Checks.block_242 Pascal423Checks.block_243)) (join 499712 12 (join 499712 11 Pascal423Checks.block_244 Pascal423Checks.block_245) (join 503808 11 Pascal423Checks.block_246 Pascal423Checks.block_247))) (join 507904 13 (join 507904 12 (join 507904 11 Pascal423Checks.block_248 Pascal423Checks.block_249) (join 512000 11 Pascal423Checks.block_250 Pascal423Checks.block_251)) (join 516096 12 (join 516096 11 Pascal423Checks.block_252 Pascal423Checks.block_253) (join 520192 11 Pascal423Checks.block_254 Pascal423Checks.block_255)))))))) (join 524288 18 (join 524288 17 (join 524288 16 (join 524288 15 (join 524288 14 (join 524288 13 (join 524288 12 (join 524288 11 Pascal423Checks.block_256 Pascal423Checks.block_257) (join 528384 11 Pascal423Checks.block_258 Pascal423Checks.block_259)) (join 532480 12 (join 532480 11 Pascal423Checks.block_260 Pascal423Checks.block_261) (join 536576 11 Pascal423Checks.block_262 Pascal423Checks.block_263))) (join 540672 13 (join 540672 12 (join 540672 11 Pascal423Checks.block_264 Pascal423Checks.block_265) (join 544768 11 Pascal423Checks.block_266 Pascal423Checks.block_267)) (join 548864 12 (join 548864 11 Pascal423Checks.block_268 Pascal423Checks.block_269) (join 552960 11 Pascal423Checks.block_270 Pascal423Checks.block_271)))) (join 557056 14 (join 557056 13 (join 557056 12 (join 557056 11 Pascal423Checks.block_272 Pascal423Checks.block_273) (join 561152 11 Pascal423Checks.block_274 Pascal423Checks.block_275)) (join 565248 12 (join 565248 11 Pascal423Checks.block_276 Pascal423Checks.block_277) (join 569344 11 Pascal423Checks.block_278 Pascal423Checks.block_279))) (join 573440 13 (join 573440 12 (join 573440 11 Pascal423Checks.block_280 Pascal423Checks.block_281) (join 577536 11 Pascal423Checks.block_282 Pascal423Checks.block_283)) (join 581632 12 (join 581632 11 Pascal423Checks.block_284 Pascal423Checks.block_285) (join 585728 11 Pascal423Checks.block_286 Pascal423Checks.block_287))))) (join 589824 15 (join 589824 14 (join 589824 13 (join 589824 12 (join 589824 11 Pascal423Checks.block_288 Pascal423Checks.block_289) (join 593920 11 Pascal423Checks.block_290 Pascal423Checks.block_291)) (join 598016 12 (join 598016 11 Pascal423Checks.block_292 Pascal423Checks.block_293) (join 602112 11 Pascal423Checks.block_294 Pascal423Checks.block_295))) (join 606208 13 (join 606208 12 (join 606208 11 Pascal423Checks.block_296 Pascal423Checks.block_297) (join 610304 11 Pascal423Checks.block_298 Pascal423Checks.block_299)) (join 614400 12 (join 614400 11 Pascal423Checks.block_300 Pascal423Checks.block_301) (join 618496 11 Pascal423Checks.block_302 Pascal423Checks.block_303)))) (join 622592 14 (join 622592 13 (join 622592 12 (join 622592 11 Pascal423Checks.block_304 Pascal423Checks.block_305) (join 626688 11 Pascal423Checks.block_306 Pascal423Checks.block_307)) (join 630784 12 (join 630784 11 Pascal423Checks.block_308 Pascal423Checks.block_309) (join 634880 11 Pascal423Checks.block_310 Pascal423Checks.block_311))) (join 638976 13 (join 638976 12 (join 638976 11 Pascal423Checks.block_312 Pascal423Checks.block_313) (join 643072 11 Pascal423Checks.block_314 Pascal423Checks.block_315)) (join 647168 12 (join 647168 11 Pascal423Checks.block_316 Pascal423Checks.block_317) (join 651264 11 Pascal423Checks.block_318 Pascal423Checks.block_319)))))) (join 655360 16 (join 655360 15 (join 655360 14 (join 655360 13 (join 655360 12 (join 655360 11 Pascal423Checks.block_320 Pascal423Checks.block_321) (join 659456 11 Pascal423Checks.block_322 Pascal423Checks.block_323)) (join 663552 12 (join 663552 11 Pascal423Checks.block_324 Pascal423Checks.block_325) (join 667648 11 Pascal423Checks.block_326 Pascal423Checks.block_327))) (join 671744 13 (join 671744 12 (join 671744 11 Pascal423Checks.block_328 Pascal423Checks.block_329) (join 675840 11 Pascal423Checks.block_330 Pascal423Checks.block_331)) (join 679936 12 (join 679936 11 Pascal423Checks.block_332 Pascal423Checks.block_333) (join 684032 11 Pascal423Checks.block_334 Pascal423Checks.block_335)))) (join 688128 14 (join 688128 13 (join 688128 12 (join 688128 11 Pascal423Checks.block_336 Pascal423Checks.block_337) (join 692224 11 Pascal423Checks.block_338 Pascal423Checks.block_339)) (join 696320 12 (join 696320 11 Pascal423Checks.block_340 Pascal423Checks.block_341) (join 700416 11 Pascal423Checks.block_342 Pascal423Checks.block_343))) (join 704512 13 (join 704512 12 (join 704512 11 Pascal423Checks.block_344 Pascal423Checks.block_345) (join 708608 11 Pascal423Checks.block_346 Pascal423Checks.block_347)) (join 712704 12 (join 712704 11 Pascal423Checks.block_348 Pascal423Checks.block_349) (join 716800 11 Pascal423Checks.block_350 Pascal423Checks.block_351))))) (join 720896 15 (join 720896 14 (join 720896 13 (join 720896 12 (join 720896 11 Pascal423Checks.block_352 Pascal423Checks.block_353) (join 724992 11 Pascal423Checks.block_354 Pascal423Checks.block_355)) (join 729088 12 (join 729088 11 Pascal423Checks.block_356 Pascal423Checks.block_357) (join 733184 11 Pascal423Checks.block_358 Pascal423Checks.block_359))) (join 737280 13 (join 737280 12 (join 737280 11 Pascal423Checks.block_360 Pascal423Checks.block_361) (join 741376 11 Pascal423Checks.block_362 Pascal423Checks.block_363)) (join 745472 12 (join 745472 11 Pascal423Checks.block_364 Pascal423Checks.block_365) (join 749568 11 Pascal423Checks.block_366 Pascal423Checks.block_367)))) (join 753664 14 (join 753664 13 (join 753664 12 (join 753664 11 Pascal423Checks.block_368 Pascal423Checks.block_369) (join 757760 11 Pascal423Checks.block_370 Pascal423Checks.block_371)) (join 761856 12 (join 761856 11 Pascal423Checks.block_372 Pascal423Checks.block_373) (join 765952 11 Pascal423Checks.block_374 Pascal423Checks.block_375))) (join 770048 13 (join 770048 12 (join 770048 11 Pascal423Checks.block_376 Pascal423Checks.block_377) (join 774144 11 Pascal423Checks.block_378 Pascal423Checks.block_379)) (join 778240 12 (join 778240 11 Pascal423Checks.block_380 Pascal423Checks.block_381) (join 782336 11 Pascal423Checks.block_382 Pascal423Checks.block_383))))))) (join 786432 17 (join 786432 16 (join 786432 15 (join 786432 14 (join 786432 13 (join 786432 12 (join 786432 11 Pascal423Checks.block_384 Pascal423Checks.block_385) (join 790528 11 Pascal423Checks.block_386 Pascal423Checks.block_387)) (join 794624 12 (join 794624 11 Pascal423Checks.block_388 Pascal423Checks.block_389) (join 798720 11 Pascal423Checks.block_390 Pascal423Checks.block_391))) (join 802816 13 (join 802816 12 (join 802816 11 Pascal423Checks.block_392 Pascal423Checks.block_393) (join 806912 11 Pascal423Checks.block_394 Pascal423Checks.block_395)) (join 811008 12 (join 811008 11 Pascal423Checks.block_396 Pascal423Checks.block_397) (join 815104 11 Pascal423Checks.block_398 Pascal423Checks.block_399)))) (join 819200 14 (join 819200 13 (join 819200 12 (join 819200 11 Pascal423Checks.block_400 Pascal423Checks.block_401) (join 823296 11 Pascal423Checks.block_402 Pascal423Checks.block_403)) (join 827392 12 (join 827392 11 Pascal423Checks.block_404 Pascal423Checks.block_405) (join 831488 11 Pascal423Checks.block_406 Pascal423Checks.block_407))) (join 835584 13 (join 835584 12 (join 835584 11 Pascal423Checks.block_408 Pascal423Checks.block_409) (join 839680 11 Pascal423Checks.block_410 Pascal423Checks.block_411)) (join 843776 12 (join 843776 11 Pascal423Checks.block_412 Pascal423Checks.block_413) (join 847872 11 Pascal423Checks.block_414 Pascal423Checks.block_415))))) (join 851968 15 (join 851968 14 (join 851968 13 (join 851968 12 (join 851968 11 Pascal423Checks.block_416 Pascal423Checks.block_417) (join 856064 11 Pascal423Checks.block_418 Pascal423Checks.block_419)) (join 860160 12 (join 860160 11 Pascal423Checks.block_420 Pascal423Checks.block_421) (join 864256 11 Pascal423Checks.block_422 Pascal423Checks.block_423))) (join 868352 13 (join 868352 12 (join 868352 11 Pascal423Checks.block_424 Pascal423Checks.block_425) (join 872448 11 Pascal423Checks.block_426 Pascal423Checks.block_427)) (join 876544 12 (join 876544 11 Pascal423Checks.block_428 Pascal423Checks.block_429) (join 880640 11 Pascal423Checks.block_430 Pascal423Checks.block_431)))) (join 884736 14 (join 884736 13 (join 884736 12 (join 884736 11 Pascal423Checks.block_432 Pascal423Checks.block_433) (join 888832 11 Pascal423Checks.block_434 Pascal423Checks.block_435)) (join 892928 12 (join 892928 11 Pascal423Checks.block_436 Pascal423Checks.block_437) (join 897024 11 Pascal423Checks.block_438 Pascal423Checks.block_439))) (join 901120 13 (join 901120 12 (join 901120 11 Pascal423Checks.block_440 Pascal423Checks.block_441) (join 905216 11 Pascal423Checks.block_442 Pascal423Checks.block_443)) (join 909312 12 (join 909312 11 Pascal423Checks.block_444 Pascal423Checks.block_445) (join 913408 11 Pascal423Checks.block_446 Pascal423Checks.block_447)))))) (join 917504 16 (join 917504 15 (join 917504 14 (join 917504 13 (join 917504 12 (join 917504 11 Pascal423Checks.block_448 Pascal423Checks.block_449) (join 921600 11 Pascal423Checks.block_450 Pascal423Checks.block_451)) (join 925696 12 (join 925696 11 Pascal423Checks.block_452 Pascal423Checks.block_453) (join 929792 11 Pascal423Checks.block_454 Pascal423Checks.block_455))) (join 933888 13 (join 933888 12 (join 933888 11 Pascal423Checks.block_456 Pascal423Checks.block_457) (join 937984 11 Pascal423Checks.block_458 Pascal423Checks.block_459)) (join 942080 12 (join 942080 11 Pascal423Checks.block_460 Pascal423Checks.block_461) (join 946176 11 Pascal423Checks.block_462 Pascal423Checks.block_463)))) (join 950272 14 (join 950272 13 (join 950272 12 (join 950272 11 Pascal423Checks.block_464 Pascal423Checks.block_465) (join 954368 11 Pascal423Checks.block_466 Pascal423Checks.block_467)) (join 958464 12 (join 958464 11 Pascal423Checks.block_468 Pascal423Checks.block_469) (join 962560 11 Pascal423Checks.block_470 Pascal423Checks.block_471))) (join 966656 13 (join 966656 12 (join 966656 11 Pascal423Checks.block_472 Pascal423Checks.block_473) (join 970752 11 Pascal423Checks.block_474 Pascal423Checks.block_475)) (join 974848 12 (join 974848 11 Pascal423Checks.block_476 Pascal423Checks.block_477) (join 978944 11 Pascal423Checks.block_478 Pascal423Checks.block_479))))) (join 983040 15 (join 983040 14 (join 983040 13 (join 983040 12 (join 983040 11 Pascal423Checks.block_480 Pascal423Checks.block_481) (join 987136 11 Pascal423Checks.block_482 Pascal423Checks.block_483)) (join 991232 12 (join 991232 11 Pascal423Checks.block_484 Pascal423Checks.block_485) (join 995328 11 Pascal423Checks.block_486 Pascal423Checks.block_487))) (join 999424 13 (join 999424 12 (join 999424 11 Pascal423Checks.block_488 Pascal423Checks.block_489) (join 1003520 11 Pascal423Checks.block_490 Pascal423Checks.block_491)) (join 1007616 12 (join 1007616 11 Pascal423Checks.block_492 Pascal423Checks.block_493) (join 1011712 11 Pascal423Checks.block_494 Pascal423Checks.block_495)))) (join 1015808 14 (join 1015808 13 (join 1015808 12 (join 1015808 11 Pascal423Checks.block_496 Pascal423Checks.block_497) (join 1019904 11 Pascal423Checks.block_498 Pascal423Checks.block_499)) (join 1024000 12 (join 1024000 11 Pascal423Checks.block_500 Pascal423Checks.block_501) (join 1028096 11 Pascal423Checks.block_502 Pascal423Checks.block_503))) (join 1032192 13 (join 1032192 12 (join 1032192 11 Pascal423Checks.block_504 Pascal423Checks.block_505) (join 1036288 11 Pascal423Checks.block_506 Pascal423Checks.block_507)) (join 1040384 12 (join 1040384 11 Pascal423Checks.block_508 Pascal423Checks.block_509) (join 1044480 11 Pascal423Checks.block_510 Pascal423Checks.block_511))))))))) (join 1048576 19 (join 1048576 18 (join 1048576 17 (join 1048576 16 (join 1048576 15 (join 1048576 14 (join 1048576 13 (join 1048576 12 (join 1048576 11 Pascal423Checks.block_512 Pascal423Checks.block_513) (join 1052672 11 Pascal423Checks.block_514 Pascal423Checks.block_515)) (join 1056768 12 (join 1056768 11 Pascal423Checks.block_516 Pascal423Checks.block_517) (join 1060864 11 Pascal423Checks.block_518 Pascal423Checks.block_519))) (join 1064960 13 (join 1064960 12 (join 1064960 11 Pascal423Checks.block_520 Pascal423Checks.block_521) (join 1069056 11 Pascal423Checks.block_522 Pascal423Checks.block_523)) (join 1073152 12 (join 1073152 11 Pascal423Checks.block_524 Pascal423Checks.block_525) (join 1077248 11 Pascal423Checks.block_526 Pascal423Checks.block_527)))) (join 1081344 14 (join 1081344 13 (join 1081344 12 (join 1081344 11 Pascal423Checks.block_528 Pascal423Checks.block_529) (join 1085440 11 Pascal423Checks.block_530 Pascal423Checks.block_531)) (join 1089536 12 (join 1089536 11 Pascal423Checks.block_532 Pascal423Checks.block_533) (join 1093632 11 Pascal423Checks.block_534 Pascal423Checks.block_535))) (join 1097728 13 (join 1097728 12 (join 1097728 11 Pascal423Checks.block_536 Pascal423Checks.block_537) (join 1101824 11 Pascal423Checks.block_538 Pascal423Checks.block_539)) (join 1105920 12 (join 1105920 11 Pascal423Checks.block_540 Pascal423Checks.block_541) (join 1110016 11 Pascal423Checks.block_542 Pascal423Checks.block_543))))) (join 1114112 15 (join 1114112 14 (join 1114112 13 (join 1114112 12 (join 1114112 11 Pascal423Checks.block_544 Pascal423Checks.block_545) (join 1118208 11 Pascal423Checks.block_546 Pascal423Checks.block_547)) (join 1122304 12 (join 1122304 11 Pascal423Checks.block_548 Pascal423Checks.block_549) (join 1126400 11 Pascal423Checks.block_550 Pascal423Checks.block_551))) (join 1130496 13 (join 1130496 12 (join 1130496 11 Pascal423Checks.block_552 Pascal423Checks.block_553) (join 1134592 11 Pascal423Checks.block_554 Pascal423Checks.block_555)) (join 1138688 12 (join 1138688 11 Pascal423Checks.block_556 Pascal423Checks.block_557) (join 1142784 11 Pascal423Checks.block_558 Pascal423Checks.block_559)))) (join 1146880 14 (join 1146880 13 (join 1146880 12 (join 1146880 11 Pascal423Checks.block_560 Pascal423Checks.block_561) (join 1150976 11 Pascal423Checks.block_562 Pascal423Checks.block_563)) (join 1155072 12 (join 1155072 11 Pascal423Checks.block_564 Pascal423Checks.block_565) (join 1159168 11 Pascal423Checks.block_566 Pascal423Checks.block_567))) (join 1163264 13 (join 1163264 12 (join 1163264 11 Pascal423Checks.block_568 Pascal423Checks.block_569) (join 1167360 11 Pascal423Checks.block_570 Pascal423Checks.block_571)) (join 1171456 12 (join 1171456 11 Pascal423Checks.block_572 Pascal423Checks.block_573) (join 1175552 11 Pascal423Checks.block_574 Pascal423Checks.block_575)))))) (join 1179648 16 (join 1179648 15 (join 1179648 14 (join 1179648 13 (join 1179648 12 (join 1179648 11 Pascal423Checks.block_576 Pascal423Checks.block_577) (join 1183744 11 Pascal423Checks.block_578 Pascal423Checks.block_579)) (join 1187840 12 (join 1187840 11 Pascal423Checks.block_580 Pascal423Checks.block_581) (join 1191936 11 Pascal423Checks.block_582 Pascal423Checks.block_583))) (join 1196032 13 (join 1196032 12 (join 1196032 11 Pascal423Checks.block_584 Pascal423Checks.block_585) (join 1200128 11 Pascal423Checks.block_586 Pascal423Checks.block_587)) (join 1204224 12 (join 1204224 11 Pascal423Checks.block_588 Pascal423Checks.block_589) (join 1208320 11 Pascal423Checks.block_590 Pascal423Checks.block_591)))) (join 1212416 14 (join 1212416 13 (join 1212416 12 (join 1212416 11 Pascal423Checks.block_592 Pascal423Checks.block_593) (join 1216512 11 Pascal423Checks.block_594 Pascal423Checks.block_595)) (join 1220608 12 (join 1220608 11 Pascal423Checks.block_596 Pascal423Checks.block_597) (join 1224704 11 Pascal423Checks.block_598 Pascal423Checks.block_599))) (join 1228800 13 (join 1228800 12 (join 1228800 11 Pascal423Checks.block_600 Pascal423Checks.block_601) (join 1232896 11 Pascal423Checks.block_602 Pascal423Checks.block_603)) (join 1236992 12 (join 1236992 11 Pascal423Checks.block_604 Pascal423Checks.block_605) (join 1241088 11 Pascal423Checks.block_606 Pascal423Checks.block_607))))) (join 1245184 15 (join 1245184 14 (join 1245184 13 (join 1245184 12 (join 1245184 11 Pascal423Checks.block_608 Pascal423Checks.block_609) (join 1249280 11 Pascal423Checks.block_610 Pascal423Checks.block_611)) (join 1253376 12 (join 1253376 11 Pascal423Checks.block_612 Pascal423Checks.block_613) (join 1257472 11 Pascal423Checks.block_614 Pascal423Checks.block_615))) (join 1261568 13 (join 1261568 12 (join 1261568 11 Pascal423Checks.block_616 Pascal423Checks.block_617) (join 1265664 11 Pascal423Checks.block_618 Pascal423Checks.block_619)) (join 1269760 12 (join 1269760 11 Pascal423Checks.block_620 Pascal423Checks.block_621) (join 1273856 11 Pascal423Checks.block_622 Pascal423Checks.block_623)))) (tail_allOn 1277952 15 (by decide))))) (tail_allOn 1310720 18 (by decide))) (tail_allOn 1572864 19 (by decide))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev finite_sieve (k : ℕ) (hk : k≤1275729) (hs : Sieve k) :
    k=1072 ∨ k=6496 ∨ k=295492 := by
  have hk1 : 1≤k := by
    by_contra h
    have hz : k=0 := by omega
    subst k
    exact (show ¬Sieve 0 by decide +kernel) hs
  have hacc := BalancedBoolean.sound acceptable 21 0 all_checked k (by omega) (by norm_num; omega)
  exact extract k hk1 hk hs hacc

end Pascal423Finite

-- Source module: PascalComplete423Proof

namespace PascalQuartic423

/- The two upper interior entries cannot balance endpoints of span four
    in the increasing half of any row of Pascal's triangle. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
abbrev no_upper_pair_span_four (n a : ℕ) (ha : 2*(a+4) ≤ n) :
    n.choose a+n.choose (a+4) ≠ n.choose (a+2)+n.choose (a+3) := by
  intro hc
  have hF := binomial_collision_quartic n a (by omega) hc
  have haI : (0 : ℤ) ≤ a := by positivity
  have hnI : (2 : ℤ)*((a : ℤ)+4) ≤ n := by exact_mod_cast ha
  obtain ⟨k, hk1, hkm, hR⟩ := bounded_parameter_tight (a : ℤ) (n : ℤ) haI hnI hF
  have hp : Pascal423Finite.poly (a : ℤ) (-k) = 0 := by
    unfold Pascal423Finite.poly
    unfold R at hR
    linear_combination hR
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = (K : ℤ) := ⟨k.toNat, by omega⟩
  have hs := Pascal423Finite.implies_sieve K (a : ℤ) hp
  have he := Pascal423Finite.finite_sieve K (by omega) hs
  have heI : (K : ℤ)=1072 ∨ (K : ℤ)=6496 ∨ (K : ℤ)=295492 := by omega
  have haCases := Pascal423Finite.exceptional (a : ℤ) (K : ℤ) haI hp heI
  exact no_exception (a : ℤ) (n : ℤ) hnI hF haCases

end PascalQuartic423

-- The step: no collision has any of the seven remaining shapes of span three or four.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 10000 in
theorem OMA.solution : OMA.R_oeis_a394957_R1_H2_R1.H1 := by
  intro n i k l j hn hik hkl hlj hj hj4 hj3 hnot3 hnot4 hcol
  exfalso
  have hjcases : j=i+3 ∨ j=i+4 := by omega
  rcases hjcases with rfl | rfl
  · have ha : 2*(i+3)≤n := by omega
    have hk : k=i+1 ∨ k=i+2 := by omega
    rcases hk with rfl | rfl
    · have hl : l=i+1 ∨ l=i+2 := by omega
      rcases hl with rfl | rfl
      · exact PascalCollisionAudit.no_lower_double_span_three n i ha (by simpa only [two_mul] using hcol)
      · exact hnot3 ⟨rfl,rfl,rfl⟩
    · have hl : l=i+2 := by omega
      subst l
      have he := (PascalResidual.upper_double_span_three_iff n i ha).mp (by simpa only [two_mul] using hcol)
      omega
  · have ha : 2*(i+4)≤n := by omega
    have hk : k=i+1 ∨ k=i+2 ∨ k=i+3 := by omega
    rcases hk with rfl | rfl | rfl
    · have hl : l=i+1 ∨ l=i+2 ∨ l=i+3 := by omega
      rcases hl with rfl | rfl | rfl
      · exact PascalCollisionAudit.no_lower_double_span_four n i ha (by simpa only [two_mul] using hcol)
      · exact PascalCollisionAudit.no_lower_pair_span_four n i ha hcol
      · exact PascalCollisionAudit.no_span_four_collision_all n i (by omega) hcol
    · have hl : l=i+2 ∨ l=i+3 := by omega
      rcases hl with rfl | rfl
      · exact hnot4 ⟨rfl,rfl,rfl⟩
      · exact PascalQuartic423.no_upper_pair_span_four n i ha hcol
    · have hl : l=i+3 := by omega
      subst l
      exact PascalQuartic433.no_upper_double_span_four n i ha (by simpa only [two_mul] using hcol)
