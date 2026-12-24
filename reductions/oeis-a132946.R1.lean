import OMAStatements.S_oeis_a132946

-- Reduction oeis-a132946.R1 of A132946: Trajectory of 13 under map n -> A132948(n).
-- Credit: @yuka30240
--
-- Two one-sided questions, both still open. In the forward direction,
-- count primes whose small divisors of p-1 have all been used. In the
-- reverse direction, assign prime indices greedily to labels, with no
-- reference to the forward process. There is no growth-rate hypothesis
-- on individual steps. One direction must have a strict deficit on a
-- cycle if the other has a strict surplus.
--
-- The dual ordering is suggested by OEIS A132948, A132949 and A139317.
-- https://oeis.org/A132948
-- https://oeis.org/A132949
-- https://oeis.org/A139317
-- The proof below derives the dual rule directly from the given target.

namespace OMA.R_oeis_a132946_R1

open OMA.S_oeis_a132946 Finset Function

/-- Along the forward walk the excess of rows that have already used all
small divisors, over the remaining rows, is unbounded above. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, n + B ≤ 2 * (∑ i ∈ range n,
    if ∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
        d ≤ traj i → d ∈ used (traj i - 1) then (1 : ℕ) else 0)

/-- Assign each positive label k the first as yet unassigned prime index j
with k dividing the j-th prime minus one. Starting at label 13, there are
arbitrarily long prefixes of the resulting walk where at least half the
assignments have index greater than label. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, (∀ k : ℕ, 0 < k →
    IsLeast {j : ℕ | 0 < j ∧ k ∣ Nat.nth Nat.Prime (j-1) - 1 ∧
      ∀ l : ℕ, 0 < l → l < k → g l ≠ j} (g k)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ 2 * (∑ i ∈ range n,
      if g^[i] 13 < g^[i+1] 13 then (1 : ℕ) else 0)

lemma room (m : ℕ) :
    0 < Nat.nth Nat.Prime m - 1 ∧ Nat.nth Nat.Prime m - 1 ∉ used m := by
  have pos (i : ℕ) : 0 < Nat.nth Nat.Prime i - 1 := by
    have := Nat.add_two_le_nth_prime i
    omega
  suffices bound : ∀ i k : ℕ, k ∈ used i → k < Nat.nth Nat.Prime i - 1 from
    ⟨pos m, fun h => (lt_irrefl _) (bound m _ h)⟩
  intro i
  induction i with
  | zero => simp [used]
  | succ i ih =>
    have hlt : Nat.nth Nat.Prime i - 1 < Nat.nth Nat.Prime (i + 1) - 1 := by
      have hinc : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
      have := pos i
      omega
    intro k hk
    rw [used, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · apply lt_of_le_of_lt _ hlt
      unfold stepFrom
      apply Nat.sInf_le
      exact ⟨pos i, fun h => lt_irrefl _ (ih _ h), dvd_rfl⟩
    · exact (ih _ hk).trans hlt

lemma step_spec (m : ℕ) :
    0 < A132948 (m+1) ∧ A132948 (m+1) ∉ used m ∧
    A132948 (m+1) ∣ Nat.nth Nat.Prime m - 1 := by
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ used m ∧ k ∣ Nat.nth Nat.Prime m - 1})
    ⟨_, (room m).1, (room m).2, dvd_rfl⟩

lemma least {k m : ℕ} (hk : 0 < k) (hu : k ∉ used m)
    (hd : k ∣ Nat.nth Nat.Prime m - 1) : A132948 (m+1) ≤ k :=
  Nat.sInf_le (s := {j : ℕ | 0 < j ∧ j ∉ used m ∧ j ∣ Nat.nth Nat.Prime m - 1})
    ⟨hk, hu, hd⟩

lemma used_mono : Monotone used := by
  apply monotone_nat_of_le_succ
  intro i
  rw [used]
  exact Finset.subset_insert _ _

lemma used_at (m : ℕ) : A132948 (m+1) ∈ used (m+1) := by
  rw [used]
  exact Finset.mem_insert_self _ _

lemma used_iff (j m : ℕ) : A132948 (j+1) ∈ used m ↔ j < m := by
  constructor
  · intro h
    by_contra! he
    exact (step_spec j).2.1 (used_mono he h)
  · intro h
    exact used_mono h (used_at j)

lemma initial_segment (k : ℕ) : ∃ r : ℕ, ∀ j : ℕ, 0 < j → j ≤ k → j ∈ used r := by
  induction k with
  | zero => exact ⟨0, by intros; omega⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨p, hp, hgt, hmod⟩ :=
      Nat.exists_prime_gt_modEq_one (Nat.nth Nat.Prime r) (Nat.succ_ne_zero k)
    let m := Nat.count Nat.Prime p
    have pm : Nat.nth Nat.Prime m = p := Nat.nth_count hp
    have rm : r < m := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by rwa [pm])
    have old (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) : j ∈ used m :=
      used_mono rm.le (hr j hj hjk)
    refine ⟨m+1, ?_⟩
    intro j hj hjk
    rcases hjk.eq_or_lt with rfl | h
    · by_cases usedAlready : k+1 ∈ used m
      · exact used_mono (Nat.le_succ m) usedAlready
      have dvd : k+1 ∣ Nat.nth Nat.Prime m - 1 := by
        rw [pm]
        exact (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
      have ge : k+1 ≤ A132948 (m+1) := by
        by_contra! h
        exact (step_spec m).2.1 (old _ (step_spec m).1 (Nat.le_of_lt_succ h))
      rw [← le_antisymm (least hj usedAlready dvd) ge]
      exact used_at m
    · exact used_mono (Nat.le_succ m) (old _ hj (Nat.le_of_lt_succ h))

lemma all_used (k : ℕ) (hk : 0 < k) : ∃ m : ℕ, k ∈ used m := by
  obtain ⟨m, hm⟩ := initial_segment k
  exact ⟨m, hm k hk le_rfl⟩

lemma divisor_precedes (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hd : A132948 i ∣ A132948 j) : i ≤ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  by_contra! gt
  have free : A132948 (i+1) ∉ used j := by rw [used_iff]; omega
  have le := least (step_spec i).1 free (hd.trans (step_spec j).2.2)
  have he := le_antisymm le (Nat.le_of_dvd (step_spec j).1 hd)
  have h : A132948 (i+1) ∈ used i := he ▸ (used_iff j i).2 (by omega)
  exact (step_spec i).2.1 h


lemma injective_pos (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (he : A132948 i = A132948 j) : i = j := by
  exact le_antisymm (divisor_precedes i j hi hj (he ▸ dvd_rfl))
    (divisor_precedes j i hj hi (he ▸ dvd_rfl))

lemma mem_preimage {k m : ℕ} (hk : k ∈ used m) : ∃ n, 0 < n ∧ n ≤ m ∧ A132948 n = k := by
  induction m with
  | zero => simp [used] at hk
  | succ m ih =>
    rw [used, Finset.mem_insert] at hk
    rcases hk with h | h
    · exact ⟨m+1, by omega, le_rfl, h.symm⟩
    · obtain ⟨n, hn, hnm, he⟩ := ih h
      exact ⟨n, hn, by omega, he⟩

theorem permutes (k : ℕ) (hk : 0 < k) : ∃! i : ℕ, 0 < i ∧ A132948 i = k := by
  obtain ⟨m, hm⟩ := all_used k hk
  obtain ⟨i, hi, _, he⟩ := mem_preimage hm
  exact ⟨i, ⟨hi, he⟩, fun j hj => injective_pos j i hj.1 hi (hj.2.trans he.symm)⟩

lemma prime_index (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hd : A132948 i ∣ Nat.nth Nat.Prime (j-1) - 1) (hle : A132948 i ≤ A132948 j) :
    i ≤ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  by_contra! gt
  have free : A132948 (i+1) ∉ used j := by rw [used_iff]; omega
  have rev := least (m := j) (step_spec i).1 free hd
  exact gt.ne (injective_pos _ _ hj hi (le_antisymm rev hle))

lemma fpos {i : ℕ} (hi : 0 < i) : 0 < A132948 i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (step_spec i).1

lemma tpos (i : ℕ) : 0 < traj i := by
  induction i with
  | zero => rw [traj]; decide
  | succ i ih => rw [traj]; exact fpos ih

lemma dual_greedy (g : ℕ → ℕ) (hg : ∀ k : ℕ, 0 < k → 0 < g k ∧ A132948 (g k) = k) :
    ∀ k : ℕ, 0 < k →
      IsLeast {j : ℕ | 0 < j ∧ k ∣ Nat.nth Nat.Prime (j-1) - 1 ∧
        ∀ l : ℕ, 0 < l → l < k → g l ≠ j} (g k) := by
  intro k hk
  obtain ⟨hpos, hval⟩ := hg k hk
  constructor
  · refine ⟨hpos, ?_, ?_⟩
    · have h := (step_spec (g k - 1)).2.2
      rwa [Nat.sub_add_cancel hpos, hval] at h
    · intro l hl hlt eq
      have := (hg l hl).2
      rw [eq, hval] at this
      exact hlt.ne this.symm
  · intro j hj
    obtain ⟨hjp, hd, hf⟩ := hj
    apply prime_index _ _ hpos hjp
    · rwa [hval]
    · rw [hval]
      by_contra! lt
      have hu := hg (A132948 j) (fpos hjp)
      exact hf _ (fpos hjp) lt (injective_pos _ _ hu.1 hjp hu.2)

lemma greedy_ascent (i : ℕ) :
    (∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
          d ≤ traj i → d ∈ used (traj i - 1)) ↔ traj i < traj (i+1) := by
  rw [traj]
  have hi := tpos i
  have hn : 0 < Nat.nth Nat.Prime (traj i-1) - 1 := (room _).1
  have hm := step_spec (traj i - 1)
  rw [Nat.sub_add_cancel hi] at hm
  constructor
  · intro h
    by_contra! hle
    exact hm.2.1 (h _ (Nat.mem_divisors.mpr ⟨hm.2.2, hn.ne'⟩) hle)
  · intro ht d hd hle
    by_contra hu
    have h := least (m := traj i - 1) (Nat.pos_of_mem_divisors hd) hu (Nat.mem_divisors.mp hd).1
    rw [Nat.sub_add_cancel hi] at h
    exact ht.not_ge (h.trans hle)

/-- A periodic binary word inherits a deficit from every complete block.
The last incomplete block can contribute a surplus of at most p. -/
lemma deficit (f : ℕ → ℕ) (p d : ℕ) (hp : 0 < p)
    (per : ∀ i, f (i+p) = f i) (bit : ∀ i, f i ≤ 1)
    (whole : 2 * (∑ i ∈ range p, f i) + d ≤ p) (n : ℕ) :
    2 * (∑ i ∈ range n, f i) + n / p * d ≤ n + p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < p
    · have bound : ∑ i ∈ range n, f i ≤ n := by
        calc
          _ ≤ ∑ _i ∈ range n, (1 : ℕ) := Finset.sum_le_sum fun i _ => bit i
          _ = _ := by simp
      rw [Nat.div_eq_of_lt h, zero_mul]
      omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have recBound := ih m (by omega)
      have shift : ∑ i ∈ range m, f (p+i) = ∑ i ∈ range m, f i := by
        apply sum_congr rfl
        intro i _
        rw [add_comm p i, per]
      rw [hm, sum_range_add, shift, add_comm p m, Nat.add_div_right _ hp, add_mul, one_mul]
      omega

lemma reverse_balance (a b : ℕ → ℕ) (p : ℕ)
    (rev : ∀ i ≤ p, b i = a (p-i)) :
    (∑ i ∈ range p, if a i < a (i+1) then (1:ℕ) else 0) +
    (∑ i ∈ range p, if b i < b (i+1) then (1:ℕ) else 0) ≤ p := by
  rw [← sum_range_reflect (fun i => if b i < b (i+1) then (1:ℕ) else 0) p, ← sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ range p, (1 : ℕ) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      rw [rev _ (by omega), rev _ (by omega)]
      rw [show p - (p - 1 - i) = i+1 by omega, show p - (p - 1 - i + 1) = i by omega]
      split_ifs <;> omega
    _ = _ := by simp

lemma has_inverse : ∃ g : ℕ → ℕ, ∀ k : ℕ, 0 < k → 0 < g k ∧ A132948 (g k) = k := by
  refine ⟨fun k => sInf {j : ℕ | 0 < j ∧ A132948 j = k}, ?_⟩
  intro k hk
  obtain ⟨j, hj, _⟩ := permutes k hk
  exact Nat.sInf_mem (s := {j : ℕ | 0 < j ∧ A132948 j = k}) ⟨j, hj⟩

lemma reversal (g : ℕ → ℕ) (hg : ∀ k : ℕ, 0 < k → 0 < g k ∧ A132948 (g k) = k)
    (p : ℕ) (per : ∀ i, traj (i+p) = traj i) :
    ∀ i ≤ p, g^[i] 13 = traj (p-i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h := per 0
    rw [zero_add, traj] at h
    simpa using h.symm
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply', ih (by omega)]
    let j := p - (i+1)
    have hj : p-i = j+1 := by unfold j; omega
    rw [hj, traj]
    have hu := hg _ (fpos (tpos j))
    exact injective_pos _ _ hu.1 (tpos j) hu.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132946.main := by
  intro hf hb
  rintro ⟨p, hp, per⟩
  obtain ⟨g, hg⟩ := has_inverse
  have rev := reversal g hg p per
  have gp : g^[p] 13 = 13 := by simpa [traj] using rev p le_rfl
  have gper (i : ℕ) : g^[i+p] 13 = g^[i] 13 := by rw [iterate_add_apply, gp]
  let fwd : ℕ → ℕ := fun i => if traj i < traj (i+1) then 1 else 0
  let bwd : ℕ → ℕ := fun i => if g^[i] 13 < g^[i+1] 13 then 1 else 0
  have fp (i : ℕ) : fwd (i+p) = fwd i := by
    unfold fwd
    rw [show i+p+1 = i+1+p by omega, per, per]
  have bp (i : ℕ) : bwd (i+p) = bwd i := by
    unfold bwd
    rw [show i+p+1 = i+1+p by omega, gper, gper]
  have majority : p < 2 * (∑ i ∈ range p, fwd i) := by
    by_contra! few
    obtain ⟨n, hn⟩ := hf (p+1)
    have hsum : n + (p+1) ≤ 2 * (∑ i ∈ range n, fwd i) := by
      unfold fwd
      simpa only [greedy_ascent] using hn
    have lim := deficit fwd p 0 hp fp (by intro i; unfold fwd; split <;> decide) few n
    omega
  have bound : (∑ i ∈ range p, fwd i) + (∑ i ∈ range p, bwd i) ≤ p :=
    reverse_balance traj (fun i => g^[i] 13) p rev
  have few : 2 * (∑ i ∈ range p, bwd i) + 1 ≤ p := by omega
  obtain ⟨n, hn, hn'⟩ := hb g (dual_greedy g hg) ((p+1)*p)
  have many : n ≤ 2 * (∑ i ∈ range n, bwd i) := hn'
  have lim := deficit bwd p 1 hp bp (by intro i; unfold bwd; split <;> decide) few n
  have q : p+1 ≤ n/p := (Nat.le_div_iff_mul_le hp).2 hn
  omega

end OMA.R_oeis_a132946_R1
