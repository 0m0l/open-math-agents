import OMAReductions.R_oeis_a354717_R1

/-!
# A354717 via the first pair sharing a prime

Remove the terms at indices divisible by four to form the core stream.
For n >= 4 in the stream, its two previous stream terms are exactly the
two core terms among the preceding three original positions. Call n a
q-slot when both are divisible by the prime q. Only the FIRST q-slot
is used. Its isolate is the unique index divisible by four among those
three positions. A slot is tested before the new term is selected.

At a first q-slot n whose isolate avoids m, the values m*q and m^2*q
are locally legal. If both are smaller than a n, both have already
occurred. Each such earlier occurrence forces either a local opportunity
for m, or a q-slot immediately afterwards in the core stream. There is
room for only one occurrence of the latter kind. This is a finite
certificate, independent of any asymptotic growth law.

The two open questions are whether the primes giving first slots with
a compatible isolate are unbounded, and whether the value chosen at
first slots grows faster than the prime. No bound on prefix holes or
on the jumps of the sequence is assumed. The conclusion also covers
prime powers.

Source: https://oeis.org/A354717. Uses the phase and greedy theorems
of the parent reduction, PR #163027.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2
open OMA.S_oeis_a354717

/-- For each fixed positive modulus, arbitrarily large primes have
a first slot whose isolate is coprime to that modulus. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ b : ℕ, 0 < b → ∀ B : ℕ,
    ∃ q > B, Nat.Prime q ∧ ∃ n ≥ 4, n%4 ≠ 0 ∧
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j) ∧
      (∀ t ≥ 4, t < n → t%4 ≠ 0 →
        ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j)) ∧
      (∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime b)

/-- At first slots, the ratio of the selected value to the shared
prime tends to infinity as the prime tends to infinity. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, ∃ B : ℕ,
    ∀ q > B, Nat.Prime q → ∀ n ≥ 4, n%4 ≠ 0 →
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j) →
      (∀ t ≥ 4, t < n → t%4 ≠ 0 →
        ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j)) →
      D*q < a n

variable {a : ℕ → ℕ} {q n m d i K : ℕ}

/-- The two core predecessors of the next core index are the current
index and its immediate predecessor, including across an isolate. -/
lemma neighbours (lo : 4 ≤ i) (ci : i%4 ≠ 0) :
    let t := if i%4 = 3 then i+2 else i+1
    let u := if i%4 = 1 then i-2 else i-1
    i < t ∧ t%4 ≠ 0 ∧ u < i ∧ i ≤ u+3 ∧ u%4 ≠ 0 ∧
      (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → j = u ∨ j = i) ∧
      (∀ j < t, t ≤ j+3 → j%4 = 0 → (j < i ∧ i ≤ j+3) ∨ (i < j ∧ j ≤ i+3)) ∧
      (∀ r > i, r%4 ≠ 0 → t ≤ r ∧ (t = r → i = if r%4 = 1 then r-2 else r-1)) := by
  dsimp only
  split_ifs <;> refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩ <;>
    intros <;> try omega
  all_goals split <;> omega

/-- If the centre has value d*q with d and m of identical prime
support, a preceding core neighbour that is coprime to m must carry q. -/
lemma force_factor (pr : q.Prime) {x : ℕ}
    (same : ∀ z : ℕ, z.Coprime d ↔ z.Coprime m)
    (hit : ¬ x.Coprime (d*q)) (free : x.Coprime m) : q ∣ x := by
  by_contra h
  exact hit (Nat.coprime_mul_iff_right.mpr
    ⟨(same x).mpr free,(pr.coprime_iff_not_dvd.mpr h).symm⟩)

/-- Before the first q-slot, any sufficiently late d*q, in the absence
of opportunities for m, must be its immediate core predecessor. -/
lemma last_only (ha : Valid a) (one : a 0 = 1) (pr : q.Prime)
    (cn : n%4 ≠ 0)
    (first : ∀ t ≥ 4, t < n → t%4 ≠ 0 →
      ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j))
    (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (same : ∀ z : ℕ, z.Coprime d ↔ z.Coprime m)
    (hm : 1 < m) (lo : 4 ≤ i) (late : K ≤ i) (old : i < n) (eq : a i = d*q) :
    i = if n%4 = 1 then n-2 else n-1 := by
  have avoid (j : ℕ) (h : (a j).Coprime (a i)) : (a j).Coprime m := by
    rw [eq] at h
    exact (same _).mp (Nat.coprime_mul_iff_right.mp h).1
  have ci : i%4 ≠ 0 := by
    intro c
    apply no i late
    intro j hj near
    exact iff_of_true (avoid j ((FourCoprime.local_rule ha one hj near).mpr (Or.inr c))) (Or.inr c)
  let t := if i%4 = 3 then i+2 else i+1
  let u := if i%4 = 1 then i-2 else i-1
  obtain ⟨it,ct,ui,near,cu,parents,iso,nxt⟩ := neighbours lo ci
  obtain ⟨tn,hend⟩ := nxt n old cn
  have free : (a u).Coprime m := by
    by_contra meet
    apply no t (late.trans it.le)
    intro j hj close
    by_cases cj : j%4 = 0
    · refine iff_of_true (avoid j ?_) (Or.inl cj)
      rcases iso j hj close cj with ⟨lt,h⟩|⟨lt,h⟩
      · exact (FourCoprime.local_rule ha one lt h).mpr (Or.inl cj)
      · exact ((FourCoprime.local_rule ha one lt h).mpr (Or.inr cj)).symm
    · refine iff_of_false ?_ (not_or_intro cj ct)
      rcases parents j hj close cj with rfl|rfl
      · exact meet
      · intro cop
        rw [eq,Nat.coprime_comm,Nat.coprime_mul_iff_right] at cop
        have hmd : m.Coprime m := (same _).mp cop.1
        exact Nat.not_coprime_of_dvd_of_dvd hm dvd_rfl dvd_rfl hmd
  have qprev : q ∣ a u := by
    apply force_factor pr same _ free
    rw [← eq]
    exact fun cop => (FourCoprime.local_rule ha one ui near).mp cop |>.elim cu ci
  apply hend
  by_contra ne
  apply first t (lo.trans it.le) (lt_of_le_of_ne tn ne) ct
  intro j hj close cj
  rcases parents j hj close cj with rfl|rfl
  · exact qprev
  · rw [eq]
    exact dvd_mul_left _ _

/-- Greed at a q-slot exhausts smaller multiples d*q if the isolate
is coprime to d. -/
lemma exhausted (ha : LexLeast a) (pr : q.Prime) (lo : 4 ≤ n) (cn : n%4 ≠ 0)
    (pair : ∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j)
    (avoid : ∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime d)
    (pos : 0 < d) (small : d*q < a n) : ∃ i < n, a i = d*q := by
  rw [FourCoprime.unique ha] at pair avoid small ⊢
  by_contra! skip
  apply (Nat.not_le_of_gt small)
  apply FourCoprime.least_admissible lo (Nat.mul_pos pos pr.pos) skip
  have link := FourCoprime.productive_test pr (show 0 < 1 by decide) cn lo pair
  rw [pow_one] at link
  intro j hj near
  have same := link j hj near
  exact ⟨fun h => same.mp (Nat.coprime_mul_iff_right.mp h).2,
    fun h => Nat.coprime_mul_iff_right.mpr ⟨avoid j hj near (h.resolve_right cn),same.mpr h⟩⟩

/-- A single first q-slot forces a local opportunity for m as late as K
provided q dominates the initial segment and m^2*q is affordable. -/
lemma certificate (ha : LexLeast a) (hm : 1 < m) (pr : q.Prime)
    (past : ∀ j < K+4, a j < q)
    (lo : 4 ≤ n) (cn : n%4 ≠ 0)
    (pair : ∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j)
    (first : ∀ t ≥ 4, t < n → t%4 ≠ 0 →
      ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j))
    (avoid : ∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime m)
    (large : m^2*q < a n) :
    ∃ t ≥ K, ∀ j < t, t ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0) := by
  by_contra absent
  have no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)) :=
    fun t ht ok => absent ⟨t,ht,ok⟩
  have one : a 0 = 1 := by
    rw [FourCoprime.unique ha]
    exact FourCoprime.start (by decide : 0 < 4)
  have forced (d : ℕ) (dp : 0 < d) (small : d*q < a n)
      (same : ∀ z : ℕ, z.Coprime d ↔ z.Coprime m) :
      a (if n%4 = 1 then n-2 else n-1) = d*q := by
    obtain ⟨i,old,eq⟩ := exhausted ha pr lo cn pair
      (fun j hj near cj => (same _).mpr (avoid j hj near cj)) dp small
    have late : K+4 ≤ i := by
      by_contra! early
      exact (past i early).not_ge (eq.symm ▸ Nat.le_mul_of_pos_left q dp)
    have idn := last_only ha.1 one pr cn first no same hm (by omega : 4 ≤ i)
      (by omega) old eq
    exact idn ▸ eq
  have gap : m*q < m^2*q :=
    Nat.mul_lt_mul_of_pos_right (lt_self_pow₀ hm (by decide : 1 < 2)) pr.pos
  have h := forced m (by omega) (gap.trans large) (fun _ => Iff.rfl)
  have h' := forced (m^2) (pow_pos (by omega : 0 < m) 2) large
    (fun z => Nat.coprime_pow_right_iff (by decide : 0 < 2) z m)
  exact gap.ne (h.symm.trans h')

/-- Both hypotheses together actually give recurrence for every m > 1. -/
lemma recurrence (ha : LexLeast a) (h₁ : H1) (h₂ : H2) (hm : 1 < m) (K : ℕ) :
    ∃ t ≥ K, ∀ j < t, t ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0) := by
  obtain ⟨B,growth⟩ := h₂ a ha (m^2)
  let S := ∑ j : Fin (K+4), a j.val
  obtain ⟨q,big,pr,n,lo,cn,pair,first,avoid⟩ := h₁ a ha m (by omega) (B+S)
  have past : ∀ j < K+4, a j < q := by
    intro j hj
    have le : a j ≤ S := Finset.single_le_sum (f := fun j : Fin (K+4) => a j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j,hj⟩ : Fin (K+4)))
    omega
  exact certificate ha hm pr past lo cn pair first avoid
    (growth q (by omega) pr n lo cn pair first)

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H2 := by
  intro h₁ h₂ m hm _ K
  exact recurrence FourCoprime.lexicographically_least h₁ h₂ hm K

end OMA.R_oeis_a354717_R1_H2_R2
