import OMAStatements.S_oeis_a348348

/-!
# A348348 via one-sided patterns and the cost of using one multiplier

For a length N, first allow different multipliers for the two signs.
The third question asks how many extra failures are needed to use the
same multiplier. A vanishing fraction along a subsequence suffices.
Indeed, each bad index can spoil at most n of the dilations giving
length n. This also gives an equivalence with the original conjecture.

Separately, for n ≥ 4 the multiplier must contain every prime ≤ 2n+1.
-/

namespace OMA.R_oeis_a348348_R2

open OMA.S_oeis_a348348 Finset

/-- Arbitrarily long patterns for the minus sign alone. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ u : ℕ, ∀ j, 1 ≤ j → j ≤ n → (j*u-1).Prime

/-- Arbitrarily long patterns for the plus sign alone. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ v : ℕ, ∀ j, 1 ≤ j → j ≤ n → (j*v+1).Prime

/-- On arbitrarily large intervals, using a common multiplier costs
at most an arbitrarily small fraction of the indices. Compare with any
pair of separate multipliers, including an optimal pair. -/
def H3 : Prop := ∀ D : ℕ, 1 ≤ D → ∃ N ≥ D, ∀ u v : ℕ, ∃ k : ℕ,
    D * ((Icc 1 N).filter fun j => ¬ ((j*k-1).Prime ∧ (j*k+1).Prime)).card ≤
    N + D * ((Icc 1 N).filter fun j => ¬ ((j*u-1).Prime ∧ (j*v+1).Prime)).card

/-- The number of t in [1,N/n] spoiled by a set E of exceptions is
at most n times its size. Each such t is recovered from (j,j*t). -/
lemma spoiled (E : Finset ℕ) (n N : ℕ) :
    ((Icc 1 (N/n)).filter fun t => ∃ j ∈ Icc 1 n, j*t ∈ E).card ≤ n * E.card := by
  let pairs := Icc 1 n ×ˢ E
  let quot : ℕ × ℕ → ℕ := fun z => z.2 / z.1
  have sub : ((Icc 1 (N/n)).filter fun t => ∃ j ∈ Icc 1 n, j*t ∈ E) ⊆
      pairs.image quot := by
    intro t ht
    obtain ⟨j,hj,h⟩ := (mem_filter.mp ht).2
    exact mem_image.mpr ⟨(j,j*t),mem_product.mpr ⟨hj,h⟩,
      Nat.mul_div_cancel_left t (mem_Icc.mp hj).1⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp [pairs,Nat.card_Icc]

lemma extract_run (n N k : ℕ)
    (small : n * ((Icc 1 N).filter fun j => ¬ ((j*k-1).Prime ∧ (j*k+1).Prime)).card <
      N/n) : ∃ t, 1 ≤ t ∧ t ≤ N/n ∧ Qualifies n (t*k) := by
  let E := (Icc 1 N).filter fun j => ¬ ((j*k-1).Prime ∧ (j*k+1).Prime)
  let T := Icc 1 (N/n)
  have lt : (T.filter fun t => ∃ j ∈ Icc 1 n, j*t ∈ E).card < T.card :=
    (spoiled E n N).trans_lt (by simpa [T,E,Nat.card_Icc] using small)
  obtain ⟨t,ht,free⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  refine ⟨t,lo,hi,?_⟩
  intro j hj le
  rw [← Nat.mul_assoc]
  by_contra bad
  have bound : j*t ≤ N := (Nat.mul_le_mul le hi).trans (Nat.mul_div_le _ _)
  exact free (mem_filter.mpr ⟨ht,j,mem_Icc.mpr ⟨hj,le⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj lo,bound⟩,bad⟩⟩)

lemma enough {n N E : ℕ} (hn : 1 ≤ n) (big : 2*n*n ≤ N)
    (small : 2*n*n * E ≤ N) : n*E < N/n := by
  by_contra! le
  have upper := (Nat.lt_div_mul_add (a := N) hn).trans_le
    (Nat.add_le_add_right (Nat.mul_le_mul_right n le) n)
  have bound : n ≤ n*n := Nat.le_mul_of_pos_left _ hn
  by_cases zero : E = 0
  · rw [zero] at upper
    simp at upper
    nlinarith
  have h : n ≤ n*E*n := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn (by omega)))
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a348348.main := by
  intro minus plus loss n hn
  have pos : 1 ≤ 2*n*n := Nat.mul_pos (Nat.mul_pos (by decide) hn) hn
  obtain ⟨N,big,compare⟩ := loss (2*n*n) pos
  obtain ⟨u,hu⟩ := minus N (pos.trans big)
  obtain ⟨v,hv⟩ := plus N (pos.trans big)
  obtain ⟨k,hk⟩ := compare u v
  have none : ((Icc 1 N).filter fun j => ¬ ((j*u-1).Prime ∧ (j*v+1).Prime)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact fun h => h ⟨hu j lo hi,hv j lo hi⟩
  rw [none,card_empty,mul_zero,add_zero] at hk
  obtain ⟨t,_,_,h⟩ := extract_run n N k (enough hn big hk)
  exact ⟨t*k,h⟩

theorem criterion : (type_of% @OMA.S_oeis_a348348.main) ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ⟨?_,?_,?_⟩,fun h => main h.1 h.2.1 h.2.2⟩
  · intro n hn
    obtain ⟨k,hk⟩ := h n hn
    exact ⟨k,fun j lo hi => (hk j lo hi).1⟩
  · intro n hn
    obtain ⟨k,hk⟩ := h n hn
    exact ⟨k,fun j lo hi => (hk j lo hi).2⟩
  · intro D hd
    obtain ⟨k,hk⟩ := h D hd
    refine ⟨D,le_rfl,fun u v => ⟨k,?_⟩⟩
    have none : ((Icc 1 D).filter fun j => ¬ ((j*k-1).Prime ∧ (j*k+1).Prime)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j hj
      exact fun bad => bad (hk j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    rw [none,card_empty,mul_zero]
    exact Nat.zero_le _

/-- At j = k-2 the upper number would be a nontrivial square. -/
lemma initial_bound {n k : ℕ} (hn : 1 ≤ n) (h : Qualifies n k) : n+3 ≤ k := by
  have first := (h 1 le_rfl hn).1.two_le
  rw [one_mul] at first
  by_contra! low
  have hp := (h (k-2) (by omega) (by omega)).2
  have eq : (k-2)*k+1 = (k-1)*(k-1) := by
    obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
    rw [e,Nat.add_sub_cancel_left,show 2+s-1 = s+1 by omega]
    ring
  rw [eq] at hp
  exact Nat.not_prime_mul (by omega) (by omega) hp

/-- An inverse of k modulo p has a signed representative of size ≤ n.
This produces a composite unless p divides k or is itself large. -/
lemma obstruction {n k p : ℕ} (h : Qualifies n k) (hp : p.Prime)
    (range : p ≤ 2*n+1) (lt : p < k-1) : p ∣ k := by
  by_contra miss
  obtain ⟨m,mp,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr miss).symm hp.one_lt
  have pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at inv)
  have le : k ≤ m*k := Nat.le_mul_of_pos_left k pos
  have d : p ∣ m*k-1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_comm m k, ← Nat.mod_sub_of_le (by omega : 1 ≤ k*m%p)]
    omega
  by_cases short : m ≤ n
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (h m pos short).1).mp d
    omega
  have d' : p ∣ (p-m)*k+1 := by
    have eq : (p-m)*k+1 = p*k - (m*k-1) := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right k mp.le
      omega
    rw [eq]
    exact Nat.dvd_sub (dvd_mul_right _ _) d
  have eq := (Nat.prime_dvd_prime_iff_eq hp (h (p-m) (by omega) (by omega)).2).mp d'
  have := Nat.le_mul_of_pos_left k (by omega : 0 < p-m)
  omega

/-- Write k = 2r. Of r-1 and r-2 one is odd. Any prime factor
of that odd number cannot divide k, so the odd number exceeds n+1. -/
lemma double_bound {n k : ℕ} (hn : 4 ≤ n) (h : Qualifies n k) : 2*n+2 < k := by
  have lower := initial_bound (by omega) h
  have small (p : ℕ) (hp : p.Prime) (le : p ≤ n+1) : p ∣ k :=
    obstruction h hp (by omega) (by omega)
  obtain ⟨r,e⟩ := small 2 Nat.prime_two (by omega)
  by_contra! low
  obtain ⟨s,hs,odd,cases⟩ : ∃ s : ℕ, 1 < s ∧ ¬ 2 ∣ s ∧ (r = s+1 ∨ r = s+2) := by
    by_cases even : 2 ∣ r
    · exact ⟨r-1,by omega,by omega,Or.inl (by omega)⟩
    · exact ⟨r-2,by omega,by omega,Or.inr (by omega)⟩
  obtain ⟨p,hp,ds⟩ := Nat.exists_prime_and_dvd hs.ne'
  have le := Nat.le_of_dvd (by omega : 0 < s) ds
  have dk := small p hp (by omega)
  have d := Nat.dvd_sub dk (dvd_mul_of_dvd_right ds 2)
  have two : p ∣ 2 := by
    rcases cases with c | c
    · rwa [show k-2*s = 2 by omega] at d
    · rw [show k-2*s = 2*2 by omega] at d
      exact (hp.dvd_mul.mp d).elim id id
  exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two ▸ ds)

theorem forced_primes {n k p : ℕ} (hn : 4 ≤ n) (h : Qualifies n k)
    (hp : p.Prime) (range : p ≤ 2*n+1) : p ∣ k :=
  obstruction h hp range (by have := double_bound hn h; omega)

/-- The whole primorial divides every successful multiplier. -/
theorem forced_primorial {n k : ℕ} (hn : 4 ≤ n) (h : Qualifies n k) :
    primorial (2*n+1) ∣ k := by
  unfold primorial
  apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨lt,pr⟩ := mem_filter.mp hp
  exact forced_primes hn h pr (Nat.le_of_lt_succ (mem_range.mp lt))

/-- In particular the least multiplier, whenever defined, has this lower bound. -/
theorem least_bound {n : ℕ} (hn : 4 ≤ n) (ex : ∃ k, Qualifies n k) :
    primorial (2*n+1) ≤ a n := by
  have h : Qualifies n (a n) := Nat.sInf_mem (s := {k | Qualifies n k}) ex
  have := initial_bound (by omega) h
  exact Nat.le_of_dvd (by omega) (forced_primorial hn h)

end OMA.R_oeis_a348348_R2
