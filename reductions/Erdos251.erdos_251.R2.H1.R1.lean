import OMAReductions.R_Erdos251_erdos_251_R2

namespace OMA.R_Erdos251_erdos_251_R2_H1_R1

/-- Elementary supply of offsets and room in the index bound. Take the primes
starting at index 8n and use the parent's quadratic nth-prime estimate.
The slack ratio grows like 4^n. -/
def H1 : Prop := ∀ A N : ℕ, ∃ n ≥ N, ∃ f : ℕ → ℕ,
  (StrictMono f ∧ f (8*n) ≤ (17 * (16*n+2)^2) ∧
    ∀ k ≤ 8*n, (f k).Prime ∧ 8*n+1 < f k) ∧
  (17 * (16*n+2)^2) + 8*n + 2 ≤ (2 ^ (2 ^ n : ℕ) : ℕ) ∧ A*(2^n+2)^2 < 2^(4*n)

/-- A growing-tuple prime existence problem with no consecutiveness constraint. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (f : ℕ → ℕ),
  (m ≤ 8*n ∧ StrictMono f ∧ f m ≤ (17 * (16*n+2)^2) ∧
    ∀ k ≤ m, (f k).Prime ∧ 8*n+1 < f k) →
  0 < ((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)).card

/-- Conditional sparsity of any one extra prime given the tuple.
The expected cost per extra site is roughly 2^(-n) up to local factors,
whereas only an inverse quadratic saving is requested. -/
def H3 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (f : ℕ → ℕ),
  (m ≤ 8*n ∧ StrictMono f ∧ f m ≤ (17 * (16*n+2)^2) ∧
    ∀ k ≤ m, (f k).Prime ∧ 8*n+1 < f k) →
  let S := ((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k))
  ∀ d < 5 * (17 * (16*n+2)^2), (∀ k ≤ m, f k ≠ d) →
    5 * (17 * (16*n+2)^2) * (S.filter fun x => Nat.Prime (x+d)).card <
      S.card ∨ S.card = 0

lemma isolated (n m : ℕ) (f : ℕ → ℕ)
    (pos : 0 < ((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)).card)
    (bound : ∀ d < 5 * (17 * (16*n+2)^2), (∀ k ≤ m, f k ≠ d) →
      5 * (17 * (16*n+2)^2) * (((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)).filter fun x => Nat.Prime (x+d)).card <
        ((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)).card ∨ ((Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)).card = 0) :
    ∃ x < (2 ^ (2 ^ n : ℕ) : ℕ), (∀ k ≤ m, Nat.Prime (x+f k)) ∧
      ∀ d < 5 * (17 * (16*n+2)^2), Nat.Prime (x+d) → ∃ k ≤ m, f k = d := by
  classical
  let L := 5 * (17 * (16*n+2)^2)
  let S := (Finset.Ico 1 (2 ^ (2 ^ n : ℕ))).filter fun x => ∀ k ∈ Finset.range (m+1), Nat.Prime (x + f k)
  let bad (d : ℕ) := S.filter fun x => Nat.Prime (x+d) ∧
    ∀ k ≤ m, f k ≠ d
  have hl : 0 < L := by unfold L; positivity
  have small (d : ℕ) (hd : d ∈ Finset.range L) : L * (bad d).card < S.card := by
    by_cases h : ∀ k ≤ m, f k ≠ d
    · apply lt_of_le_of_lt _ ((bound d (Finset.mem_range.mp hd) h).resolve_right pos.ne')
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hs,ha,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs,ha⟩
    · simp only [bad, h, and_false, Finset.filter_false, Finset.card_empty, mul_zero]; exact pos
  let U := (Finset.range L).biUnion bad
  have hu : U.card < S.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := L)
    calc
      L * U.card ≤ L * ∑ d ∈ Finset.range L, (bad d).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ < ∑ _d ∈ Finset.range L, S.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hl.ne') small
      _ = L * S.card := by simp
  obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hx
  refine ⟨x, (Finset.mem_Ico.mp hr).2, fun k hk => ht k (Finset.mem_range.mpr (by omega)), ?_⟩
  intro d hd hprime
  by_contra! h
  exact hout (Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd,
    Finset.mem_filter.mpr ⟨hx,hprime,h⟩⟩)

lemma indexed (n m : ℕ) (f : ℕ → ℕ) (hp : (m ≤ 8*n ∧ StrictMono f ∧ f m ≤ (17 * (16*n+2)^2) ∧
    ∀ k ≤ m, (f k).Prime ∧ 8*n+1 < f k))
    (x : ℕ) (ht : ∀ k ≤ m, Nat.Prime (x+f k))
    (onlyP : ∀ d < 5 * (17 * (16*n+2)^2), Nat.Prime (x+d) → ∃ k ≤ m, f k = d) :
    ∃ i ≤ x + (17 * (16*n+2)^2), (∀ k ≤ m, Nat.nth Nat.Prime (i+k) = x + f k) ∧
      4 * (17 * (16*n+2)^2) ≤ Nat.nth Nat.Prime (i+m+1) - Nat.nth Nat.Prime (i+m) := by
  let i := Nat.count Nat.Prime (x+f 0)
  have mono := hp.2.1
  have top := hp.2.2.1
  have step (k : ℕ) (he : Nat.nth Nat.Prime (i+k) = x + f k)
      (hs : Nat.nth Nat.Prime (i+k+1) < x + 5 * (17 * (16*n+2)^2)) :
      ∃ l ≤ m, k < l ∧ Nat.nth Nat.Prime (i+k+1) = x + f l := by
    have hlt : Nat.nth Nat.Prime (i+k) < Nat.nth Nat.Prime (i+k+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (i+k))
    rw [he] at hlt
    let d := Nat.nth Nat.Prime (i+k+1) - x
    have hd : x+d = Nat.nth Nat.Prime (i+k+1) := by unfold d; omega
    obtain ⟨l,hl,el⟩ := onlyP d (by omega) (hd.symm ▸ Nat.prime_nth_prime (i+k+1))
    exact ⟨l,hl,mono.lt_iff_lt.mp (by omega),by omega⟩
  have eqs (k : ℕ) (hk : k ≤ m) : Nat.nth Nat.Prime (i+k) = x + f k := by
    induction k with
    | zero => exact Nat.nth_count (ht 0 (Nat.zero_le _))
    | succ k ih =>
      have he := ih (by omega)
      have hle : Nat.nth Nat.Prime (i+k+1) ≤ x + f (k+1) := by
        by_contra! h
        have hprev := Nat.le_nth_of_lt_nth_succ h (ht _ hk)
        have hinc : f k < f (k+1) := mono (Nat.lt_succ_self k)
        omega
      have htop : f (k+1) ≤ f m := mono.monotone hk
      have hinc : f k < f (k+1) := mono (Nat.lt_succ_self k)
      obtain ⟨l,_,hl,el⟩ := step k he (by omega)
      have := mono.monotone (show k+1 ≤ l from hl)
      rw [← Nat.add_assoc]
      omega
  refine ⟨i, ?_, eqs, ?_⟩
  · have hzero : Nat.nth Nat.Prime i = x + f 0 := eqs 0 (Nat.zero_le _)
    have htwo := Nat.add_two_le_nth_prime i
    have := mono.monotone (Nat.zero_le m)
    omega
  · by_contra! h
    have he := eqs m le_rfl
    obtain ⟨l,hl,hl',_⟩ := step m he (by omega)
    omega

/-- Translate the whole tuple and its prefix separately. The first gives two
blocks of small gaps, the second stops after one block. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos251_erdos_251_R2.H1 := by
  rintro supply ⟨N,hN⟩ ⟨B,hB⟩ A
  obtain ⟨n,hn,f,hf,room,slack⟩ := supply A (max N B)
  have get (m : ℕ) (hm : m ≤ 8*n) : ∃ x < (2 ^ (2 ^ n : ℕ) : ℕ), ∃ i ≤ x + (17 * (16*n+2)^2), (∀ k ≤ m, Nat.nth Nat.Prime (i+k) = x + f k) ∧ 4 * (17 * (16*n+2)^2) ≤ Nat.nth Nat.Prime (i+m+1) - Nat.nth Nat.Prime (i+m) := by
    have hp : (m ≤ 8*n ∧ StrictMono f ∧ f m ≤ (17 * (16*n+2)^2) ∧
    ∀ k ≤ m, (f k).Prime ∧ 8*n+1 < f k) :=
      ⟨hm,hf.1,(hf.1.monotone hm).trans hf.2.1,fun k hk => hf.2.2 k (hk.trans hm)⟩
    obtain ⟨x,hx,ht,ho⟩ := isolated n m f (hN n (by omega) m f hp) (hB n (by omega) m f hp)
    obtain ⟨i,hi,he,hg⟩ := indexed n m f hp x ht ho
    exact Exists.intro x (And.intro hx (Exists.intro i (And.intro hi (And.intro he hg))))
  obtain ⟨x,hx,i,hi,ei,_⟩ := get (8*n) le_rfl
  obtain ⟨y,hy,j,hj,ej,hg⟩ := get (4*n) (by omega)
  refine ⟨i,j,4*n,2^n+1,(17 * (16*n+2)^2),?_,?_,slack,?_,?_,hg⟩
  · positivity
  · rw [pow_succ]
    omega
  · intro k hk
    simp only [Nat.add_assoc]
    rw [ei _ (by omega), ei _ (by omega), ej _ (by omega), ej _ (by omega)]
    rw [show ((x + f (k+1) - (x + f k) : ℕ) : ℤ) - ((y + f (k+1) - (y + f k) : ℕ) : ℤ) = 0 by omega]
    exact dvd_zero _
  · intro k hk
    simp only [Nat.add_assoc]
    rw [ei _ (by omega), ei _ (by omega)]
    have hmax : f (4*n+(k+1)) ≤ f (8*n) := hf.1.monotone (show 4*n+(k+1) ≤ 8*n by omega)
    have := hf.2.1
    omega

end OMA.R_Erdos251_erdos_251_R2_H1_R1
