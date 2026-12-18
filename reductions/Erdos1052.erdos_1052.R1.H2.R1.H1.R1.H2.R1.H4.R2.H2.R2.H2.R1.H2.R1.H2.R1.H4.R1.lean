import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4
-- Credit: @jeffreywong7

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem not_lt_of_le_18128 {q : ℕ} (qb : q ≤ 18128)
    (h : ((q :: [8191, 3, 5, 7, 13, 127, 163, 1303, 3301, 3361]).map (fun p => p + 1)).prod <
      2 * ((q :: [8191, 3, 5, 7, 13, 127, 163, 1303, 3301, 3361]).map (fun p => p)).prod) : False := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
  norm_num at h <;> omega

private theorem small_of_8191 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (ha : padicValNat 2 n % 4 = 2)
    (h13 : 13 ∣ n) (h127 : 127 ∣ n) (h163 : 163 ∣ n)
    (h1303 : 1303 ∣ n) (h3301 : 3301 ∣ n) (h3361 : 3361 ∣ n) (h8191 : 8191 ∣ n) :
    ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191, 3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ) := by
  intro q qp qn qb qt qz
  by_contra hq
  obtain ⟨h41n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime41, h41n, hn.2.ne'⟩) (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have mem {p : ℕ} (hp : p.Prime) (ht : p ≠ 2) (hz : p ≠ 41) (d : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht, Nat.mem_primeFactors.mpr ⟨hp, d, hn.2.ne'⟩⟩,
      by simpa using hz⟩
  obtain ⟨child, seed, _, _, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 41) prime41) E
  have m5 : 5 ∈ P := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have m3 : 3 ∈ P := child 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by norm_num) (by decide) (by decide) h13
  have m7 : 7 ∈ P := child 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (by norm_num) (by decide) (by decide) h127
  have m163 := mem (by norm_num) (by decide) (by decide) h163
  have m1303 := mem (by norm_num) (by decide) (by decide) h1303
  have m3301 := mem (by norm_num) (by decide) (by decide) h3301
  have m3361 := mem (by norm_num) (by decide) (by decide) h3361
  have m8191 := mem (by norm_num) (by decide) (by decide) h8191
  let L : List ℕ := [8191, 3, 5, 7, 13, 127, 163, 1303, 3301, 3361]
  have hLP : ∀ p ∈ L, p ∈ P := by
    intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsub : (q :: L).toFinset ⊆ P := by
    intro p hp
    rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hm
    · exact mem qp qt qz qn
    · exact hLP p hm
  have hnd : (q :: L).Nodup := List.nodup_cons.mpr ⟨hq, by decide⟩
  have bound := S_abund hP (K := 41 ^ n.factorization 41)
    (K' := 1 + 41 ^ n.factorization 41) (by positivity) (Nat.le_add_left _ _) E hsub
  rw [List.prod_toFinset (fun p => p + 1) hnd, List.prod_toFinset (fun p => p) hnd] at bound
  exact not_lt_of_le_18128 qb bound

/-- The forced core and the low prime restriction force the Mersenne prime 8191. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 3301 ∣ n → 3361 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 →
      q ∈ ([3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ)) →
    8191 ∣ n

/-- The remaining branch with 8191 and the narrower low prime restriction. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 3301 ∣ n → 3361 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → 8191 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → 13 ∣ q + 1 → q = 3301) →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191, 3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1.H4 := by
  rintro forced ⟨A, bounded⟩
  refine ⟨A, ?_⟩
  intro n hn hs ha h20 h28 hm he h13 h127 h163 h1303 h3301 h3361 h3 hsup hsmall
  have h8191 := forced n hn hs ha hm he h13 h127 h163 h1303 h3301 h3361 hsmall
  exact bounded n hn hs ha h20 h28 hm he h13 h127 h163 h1303 h3301 h3361 h3 h8191 hsup
    (small_of_8191 hn hs ha h13 h127 h163 h1303 h3301 h3361 h8191)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
