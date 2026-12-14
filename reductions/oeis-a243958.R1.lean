import OMAStatements.S_oeis_a243958

-- Reduction oeis-a243958.R1 of A243958: Primes of the form 2*n^2+86*n+41.
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a243958_R1

open OMA.S_oeis_a243958 LucasLehmer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite100 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 100) (hp : (f n).Prime) (hex : f n ≠ 521) : ¬(2 ^ f n-1).Prime := by
  interval_cases n
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (317 : ℕ)-1).Prime
    intro hm
    have hd : 9511 ∣ 2 ^ (317 : ℕ)-1 := by decide
    have hlt : 9511 < 2 ^ (317 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 9511 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hex
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (857 : ℕ)-1).Prime
    intro hm
    have hd : 6857 ∣ 2 ^ (857 : ℕ)-1 := by decide
    have hlt : 6857 < 2 ^ (857 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 6857 hd with h|h <;> omega
  · change ¬(2 ^ (977 : ℕ)-1).Prime
    intro hm
    have hd : 867577 ∣ 2 ^ (977 : ℕ)-1 := by decide
    have hlt : 867577 < 2 ^ (977 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 867577 hd with h|h <;> omega
  · norm_num [f] at hp
  · change ¬(2 ^ (1229 : ℕ)-1).Prime
    intro hm
    have hd : 36871 ∣ 2 ^ (1229 : ℕ)-1 := by decide
    have hlt : 36871 < 2 ^ (1229 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 36871 hd with h|h <;> omega
  · change ¬(2 ^ (1361 : ℕ)-1).Prime
    intro hm
    have hd : 8167 ∣ 2 ^ (1361 : ℕ)-1 := by decide
    have hlt : 8167 < 2 ^ (1361 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 8167 hd with h|h <;> omega
  · norm_num [f] at hp
  · change ¬(2 ^ (1637 : ℕ)-1).Prime
    intro hm
    have hd : 81679753 ∣ 2 ^ (1637 : ℕ)-1 := by decide
    have hlt : 81679753 < 2 ^ (1637 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 81679753 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (2081 : ℕ)-1).Prime
    intro hm
    have hd : 266369 ∣ 2 ^ (2081 : ℕ)-1 := by decide
    have hlt : 266369 < 2 ^ (2081 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 266369 hd with h|h <;> omega
  · change ¬(2 ^ (2237 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 2237 := lucas_lehmer_necessity 2237 (by decide) hm
    exact (show ¬LucasLehmerTest 2237 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (2729 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 2729 := lucas_lehmer_necessity 2729 (by decide) hm
    exact (show ¬LucasLehmerTest 2729 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (3257 : ℕ)-1).Prime
    intro hm
    have hd : 97711 ∣ 2 ^ (3257 : ℕ)-1 := by decide
    have hlt : 97711 < 2 ^ (3257 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 97711 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (3821 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 3821 := lucas_lehmer_necessity 3821 (by decide) hm
    exact (show ¬LucasLehmerTest 3821 by norm_num) ht
  · norm_num [f] at hp
  · change ¬(2 ^ (4217 : ℕ)-1).Prime
    intro hm
    have hd : 2184407 ∣ 2 ^ (4217 : ℕ)-1 := by decide
    have hlt : 2184407 < 2 ^ (4217 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 2184407 hd with h|h <;> omega
  · change ¬(2 ^ (4421 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 4421 := lucas_lehmer_necessity 4421 (by decide) hm
    exact (show ¬LucasLehmerTest 4421 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (5501 : ℕ)-1).Prime
    intro hm
    have hd : 693127 ∣ 2 ^ (5501 : ℕ)-1 := by decide
    have hlt : 693127 < 2 ^ (5501 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 693127 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (6197 : ℕ)-1).Prime
    intro hm
    have hd : 297457 ∣ 2 ^ (6197 : ℕ)-1 := by decide
    have hlt : 297457 < 2 ^ (6197 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 297457 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (8501 : ℕ)-1).Prime
    intro hm
    have hd : 680081 ∣ 2 ^ (8501 : ℕ)-1 := by decide
    have hlt : 680081 < 2 ^ (8501 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 680081 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (9341 : ℕ)-1).Prime
    intro hm
    have hd : 74729 ∣ 2 ^ (9341 : ℕ)-1 := by decide
    have hlt : 74729 < 2 ^ (9341 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 74729 hd with h|h <;> omega
  · change ¬(2 ^ (9629 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 9629 := lucas_lehmer_necessity 9629 (by decide) hm
    exact (show ¬LucasLehmerTest 9629 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (12401 : ℕ)-1).Prime
    intro hm
    have hd : 1264903 ∣ 2 ^ (12401 : ℕ)-1 := by decide
    have hlt : 1264903 < 2 ^ (12401 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 1264903 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (13397 : ℕ)-1).Prime
    intro hm
    have hd : 509087 ∣ 2 ^ (13397 : ℕ)-1 := by decide
    have hlt : 509087 < 2 ^ (13397 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 509087 hd with h|h <;> omega
  · norm_num [f] at hp
  · change ¬(2 ^ (14081 : ℕ)-1).Prime
    intro hm
    have hd : 422431 ∣ 2 ^ (14081 : ℕ)-1 := by decide
    have hlt : 422431 < 2 ^ (14081 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 422431 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (15137 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 15137 := lucas_lehmer_necessity 15137 (by decide) hm
    exact (show ¬LucasLehmerTest 15137 by norm_num) ht
  · change ¬(2 ^ (15497 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 15497 := lucas_lehmer_necessity 15497 (by decide) hm
    exact (show ¬LucasLehmerTest 15497 by norm_num) ht
  · norm_num [f] at hp
  · change ¬(2 ^ (16229 : ℕ)-1).Prime
    intro hm
    have hd : 5193281 ∣ 2 ^ (16229 : ℕ)-1 := by decide
    have hlt : 5193281 < 2 ^ (16229 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 5193281 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (18521 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 18521 := lucas_lehmer_necessity 18521 (by decide) hm
    exact (show ¬LucasLehmerTest 18521 by norm_num) ht
  · change ¬(2 ^ (18917 : ℕ)-1).Prime
    intro hm
    have hd : 100335769 ∣ 2 ^ (18917 : ℕ)-1 := by decide
    have hlt : 100335769 < 2 ^ (18917 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 100335769 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (20129 : ℕ)-1).Prime
    intro hm
    have hd : 105959057 ∣ 2 ^ (20129 : ℕ)-1 := by decide
    have hlt : 105959057 < 2 ^ (20129 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 105959057 hd with h|h <;> omega
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (21377 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 21377 := lucas_lehmer_necessity 21377 (by decide) hm
    exact (show ¬LucasLehmerTest 21377 by norm_num) ht
  · norm_num [f] at hp
  · change ¬(2 ^ (22229 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 22229 := lucas_lehmer_necessity 22229 (by decide) hm
    exact (show ¬LucasLehmerTest 22229 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (23537 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 23537 := lucas_lehmer_necessity 23537 (by decide) hm
    exact (show ¬LucasLehmerTest 23537 by norm_num) ht
  · change ¬(2 ^ (23981 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 23981 := lucas_lehmer_necessity 23981 (by decide) hm
    exact (show ¬LucasLehmerTest 23981 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · change ¬(2 ^ (26261 : ℕ)-1).Prime
    intro hm
    have hd : 2678623 ∣ 2 ^ (26261 : ℕ)-1 := by decide
    have hlt : 2678623 < 2 ^ (26261 : ℕ)-1 := by decide
    rcases hm.eq_one_or_self_of_dvd 2678623 hd with h|h <;> omega
  · change ¬(2 ^ (26729 : ℕ)-1).Prime
    intro hm
    have ht : LucasLehmerTest 26729 := lucas_lehmer_necessity 26729 (by decide) hm
    exact (show ¬LucasLehmerTest 26729 by norm_num) ht
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp

private theorem disc_eq (n : ℕ) : (2*n+43)^2=2*f n+1767 := by unfold f; ring
private theorem disc_iff {p : ℕ} : (∃ n : ℕ, 1≤n ∧ f n=p) ↔ 129≤p ∧ (Nat.sqrt (2*p+1767))^2=2*p+1767 := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    constructor
    · unfold f; nlinarith
    · rw [←disc_eq, Nat.sqrt_eq']
  · rintro ⟨hp,hs⟩
    let a := Nat.sqrt (2*p+1767)
    have hsq : a^2=2*p+1767 := hs
    have ha : 45≤a := by
      by_contra! h
      have hb := Nat.pow_le_pow_left (show a≤44 by omega) 2
      omega
    have hm : a%2=1 := by
      have e := congrArg (· % 2) hsq
      rw [Nat.pow_mod] at e
      by_contra! h
      have h0 : a%2=0 := by omega
      rw [h0] at e
      norm_num at e
    let n := (a-43)/2
    have hn : 1≤n := by dsimp [n]; omega
    have e : a=2*n+43 := by dsimp [n]; omega
    refine ⟨n, hn, ?_⟩
    have he := disc_eq n
    rw [←e, hsq] at he
    omega

private theorem list_square (p : ℕ) (hp : p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 30402457, 32582657, 37156667, 42643801, 43112609, 57885161, 74207281, 77232917, 82589933, 136279841] : List ℕ))
    (hsq : (Nat.sqrt (2*p+1767))^2=2*p+1767) : p=521 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | norm_num at hsq

/-- Computational leaf: the GIMPS list through 82,589,933 is complete (only
exponents beyond f(100) are needed). The Sept 4, 2026 verification milestone
reports all tests up to that exponent double-checked. No external computation
is assumed in the reduction proof itself. See https://www.mersenne.org/primes/
and https://www.mersenne.org/report_milestones/. -/
def H1 : Prop := ∀ p : ℕ, 28641 < p → p ≤ 82589933 → (2^p-1).Prime →
  p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 30402457, 32582657, 37156667, 42643801, 43112609, 57885161, 74207281, 77232917, 82589933, 136279841] : List ℕ)

/-- Unresolved tail, in the exponent variable, with an exact square discriminator
and the necessary Lucas-Lehmer congruence replacing primality of the huge Mersenne number. -/
def H2 : Prop := ∀ p : ℕ, 82589933 < p → p.Prime →
  (Nat.sqrt (2*p+1767))^2=2*p+1767 → ¬LucasLehmerTest p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243958.main := by
  intro h1 h2 n hn hp he hm
  by_cases hs : n≤100
  · exact finite100 n hn hs hp he hm
  have hf : 28641 < f n := by
    have hn' : 101 ≤ n := by omega
    have h := Nat.pow_le_pow_left hn' 2
    unfold f
    omega
  have hsq : (Nat.sqrt (2*f n+1767))^2=2*f n+1767 := by
    rw [←disc_eq, Nat.sqrt_eq']
  by_cases hbound : f n≤82589933
  · exact he (list_square _ (h1 _ hf hbound hm) hsq)
  · exact h2 _ (by omega) hp hsq (lucas_lehmer_necessity _ (by omega) hm)

end OMA.R_oeis_a243958_R1
