import OMAReductions.R_oeis_a373616_R1

namespace OMA.R_oeis_a373616_R1_H1_R1

open OMA.S_oeis_a373616 Finset

/-- The sorted-divisor gap criterion avoids enumerating subsets. -/
def H1 : Prop :=
  ∀ p : ℕ, IsPractical p ↔
    0 < p ∧ ∀ d ∈ p.divisors, d ≤ (∑ a ∈ p.divisors.filter (· < d), a) + 1

/-- Eventually one polygonal difference has no gap in its ordered divisors. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ,
    let u := k * (11 * k - 9) / 2
    let p := n-u
    u < n ∧ ∀ d ∈ p.divisors, d ≤ (∑ a ∈ p.divisors.filter (· < d), a) + 1

lemma mass_ge (p t : ℕ) (hp : IsPractical p) (ht : t < p) : t ≤ (∑ d ∈ range (t+1), if d ∣ p then d else 0) := by
  obtain ⟨s, hs, he⟩ := hp.2 t ht
  have hsub : s ⊆ range (t+1) := by
    intro d hd
    have hle : d ≤ ∑ b ∈ s, b := single_le_sum (fun b _ => Nat.zero_le b) hd
    rw [he] at hle
    simpa using hle
  rw [← he]
  calc
    ∑ d ∈ s, d = ∑ d ∈ s, (if d ∣ p then d else 0) := by
      apply sum_congr rfl
      intro d hd
      simp [(Nat.mem_divisors.mp (hs hd)).1]
    _ ≤ ∑ d ∈ range ((∑ d ∈ s, d)+1), (if d ∣ p then d else 0) := by
      apply sum_le_sum_of_subset_of_nonneg
      · simpa [he] using hsub
      · intro i _ _; exact Nat.zero_le _

-- Each of the 542 admissible indices has a divisor-sum obstruction.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table (k : Fin 542) :
    let p := 1612172 - k.val * (11 * k.val - 9) / 2
    ∃ t < p, (∑ d ∈ range (t+1), if d ∣ p then d else 0) < t := by
  let witness (k p : ℕ) : ℕ :=
    if k = 232 then 1525 else if k = 275 then 1513 else if k = 328 then 745
  else if k = 243 then 373 else if k = 56 ∨ k = 67 ∨ k = 408 ∨ k = 419 then 181
  else if p % 2 ≠ 0 then 2 else if p % 4 ≠ 0 then 4 else if p % 8 ≠ 0 then 8
  else if p % 16 ≠ 0 then 16 else if p % 32 ≠ 0 then 32 else if p % 64 ≠ 0 then 64
  else if p % 128 ≠ 0 then 128 else if p % 256 ≠ 0 then 256 else 512
  have allRows : ∀ i : Fin 542,
      let p := 1612172 - i.val * (11 * i.val - 9) / 2
      let t := witness i.val p
      t < p ∧ (∑ d ∈ range (t+1), if d ∣ p then d else 0) < t := by
    dsimp only [witness]
    decide +kernel
  exact ⟨_, allRows k⟩

lemma endpoint : 1612172 ∈ S := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, k, hp, hk⟩
  have hbound : k < 542 := by
    by_contra! h
    have ht : 5953 ≤ 11*k-9 := by omega
    have hh := Nat.mul_le_mul h ht
    omega
  have hab : 1612172 - k * (11 * k - 9) / 2 = p := by omega
  have hr := table ⟨k,hbound⟩
  change ∃ t < 1612172-k*(11*k-9)/2, (∑ d ∈ range (t+1), if d ∣ 1612172-k*(11*k-9)/2 then d else 0) < t at hr
  rw [hab] at hr
  obtain ⟨t,ht,hg⟩ := hr
  exact hg.not_ge (mass_ge _ _ hp ht)

theorem main : H1 → H2 → OMA.R_oeis_a373616_R1.H1 := by
  intro h1 h2
  refine ⟨?_, endpoint⟩
  obtain ⟨N,hN⟩ := h2
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change n < N
  by_contra! h
  obtain ⟨k,hu,hg⟩ := hN n h
  let u := k * (11*k-9)/2
  change u < n at hu
  exact hn.2 ⟨n-u,k,(h1 _).2 ⟨Nat.sub_pos_of_lt hu,hg⟩,by dsimp [u]; omega⟩

end OMA.R_oeis_a373616_R1_H1_R1
