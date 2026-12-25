import OMAStatements.S_oeis_a352976

/-!
# A352976 follows from special cases of the prime tuples conjecture

The two hypotheses are purely arithmetic and remain open. The first asks
for a triple of primes, the second for a family of quadruples. All the
systems are admissible. At 2 choose an odd input. At 3 avoid zero and
at most one more residue. At any larger prime at most four residues are
excluded. This would follow from Dickson's conjecture on linear forms.

Write a reference for the larger of the two most recent terms. Suppose
an odd prime p divides no sufficiently late reference.

* The running record of the first n terms is asymptotic to n, with no
  assumption on p. We use the record argument from our PR 295528.
* The least missing even number tracks the record under the assumption
  on p. Values above a missing even must be issued by odd references.
  Small references crossing a fixed cutoff have disjoint prime factors.
  Large ones must also avoid p, leaving too few slots to cover the gap.
  This is the role of even_guard.
* For p greater than three take X=12pq, with q, X/2−1, X/3−1 and X−1
  prime and q large. Then X occurs, and must be a strict local minimum.
  Before X, the record is less than X+q, so X−1 cannot be used.
  Encountering X−2 would force a rise to X. Therefore X must precede
  X−2, and hence be issued via 3. But X−3 would then have appeared
  earlier via 3, again forcing a rise to X. See checkpoints.
* For p=3 the prime 3 cannot be used to issue X at all. Taking X=12q
  needs only q, X/2−1 and X−1 prime. See three_references.
* Once every odd prime recurs, a missing value must be a power of two.
  The even case then follows by a finite packing argument. We discard
  squares and twice squares and use Chebyshev's estimate. This last
  argument adapts the crossing idea of Valdemar1703 in PR 277094.

The sequence and its conjecture are due to Scott R. Shannon. Source:
https://oeis.org/A352976. The basic sequence lemmas and final passage
to surjectivity come from 7fff-zip's original reduction. Earlier shared
lemmas are individually credited below.
-/

namespace OMA.R_oeis_a352976_R2
open Finset OMA.S_oeis_a352976

/-- The three prime pattern for recurrence of 3. -/
def H1 : Prop := ∀ Q : ℕ, ∃ q ≥ Q, q.Prime ∧ (6*q-1).Prime ∧ (12*q-1).Prime

/-- The four prime patterns for recurrence of primes greater than 3. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ∀ Q : ℕ, ∃ q ≥ Q,
    q.Prime ∧ (6*p*q-1).Prime ∧ (4*p*q-1).Prime ∧ (12*p*q-1).Prime

namespace Recur

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L43-L44 (via LTS Wiki)
lemma terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := by
  simp [terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L46-L49 (via LTS Wiki)
lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => rw [terms_succ, List.length_cons, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L51-L57 (via LTS Wiki)
lemma rev_getD (k m i : ℕ) (hi : i < k + 2) (hkm : k ≤ m) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_length]; omega), ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L59-L62 (via LTS Wiki)
lemma a_one : a 1 = 1 := by
  simp only [a]
  rw [if_neg (by omega)]
  simp [terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L64-L67 (via LTS Wiki)
lemma a_two : a 2 = 2 := by
  simp only [a]
  rw [if_neg (by omega)]
  simp [terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L69-L77 (via LTS Wiki)
lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  have h := rev_getD (k + 1) (k + 3) (k + 2) (by omega) (by omega)
  simp only [a]
  rw [if_neg (by omega)]
  have e : k + 3 - 1 = k + 2 := by omega
  rw [e, h, terms_succ, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by rw [List.length_reverse, terms_length])]
  rw [List.length_reverse, terms_length]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L79-L82 (via LTS Wiki)
lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 0 = a (k + 2) := by
  cases k with
  | zero => simp [terms, a_two]
  | succ k => rw [terms_succ, a_add_three]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L84-L87 (via LTS Wiki)
lemma terms_getD_one (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ k => rw [terms_succ]; simpa using terms_getD_zero k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L89-L114 (via LTS Wiki)
lemma mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨2, by omega, by omega, by rw [a_two, h]⟩
      · exact ⟨1, by omega, by omega, by rw [a_one, h]⟩
    · rintro ⟨i, h1, h2, h3⟩
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · rw [a_one] at h3; simp [terms, ← h3]
      · rw [a_two] at h3; simp [terms, ← h3]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih, ← a_add_three]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k + 3, by omega, by omega, h.symm⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (k + 3) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · have : i = k + 3 := by omega
        subst this
        exact Or.inl h3.symm

/-- The defining property of the term `a (k + 3)`, given that the reference value is at least 2. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L117-L136 (via LTS Wiki)
lemma spec_aux (k : ℕ) (hM : 2 ≤ max (a (k + 2)) (a (k + 1))) :
    0 < a (k + 3) ∧ a (k + 3) ∉ terms k ∧ 1 < Nat.gcd (a (k + 3)) (max (a (k + 2)) (a (k + 1))) ∧
      ∀ x, 0 < x → x ∉ terms k → 1 < Nat.gcd x (max (a (k + 2)) (a (k + 1))) → a (k + 3) ≤ x := by
  set M := max (a (k + 2)) (a (k + 1)) with hMdef
  set S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x M} with hS
  have hnext : a (k + 3) = sInf S := by
    rw [a_add_three, next, terms_getD_zero, terms_getD_one]
  have hne : S.Nonempty := by
    refine ⟨M * ((terms k).sum + 1), by positivity, ?_, ?_⟩
    · intro hmem
      have h1 : M * ((terms k).sum + 1) ≤ (terms k).sum := List.le_sum_of_mem hmem
      have h2 : (terms k).sum + 1 ≤ M * ((terms k).sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]; omega
  have hmem := Nat.sInf_mem hne
  rw [← hnext] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  intro x h1 h2 h3
  rw [hnext]
  exact Nat.sInf_le ⟨h1, h2, h3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L138-L149 (via LTS Wiki)
lemma two_le_max (k : ℕ) : 2 ≤ max (a (k + 2)) (a (k + 1)) := by
  induction k with
  | zero => rw [a_two, a_one]; simp
  | succ k ih =>
    have h := (spec_aux k ih).2.2.1
    have h2 : 2 ≤ a (k + 3) := by
      by_contra hlt
      have h01 : a (k + 3) = 0 ∨ a (k + 3) = 1 := by omega
      rcases h01 with h0 | h0
      · have := (spec_aux k ih).1; omega
      · rw [h0, Nat.gcd_one_left] at h; omega
    exact le_trans h2 (le_max_left _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L151-L158 (via LTS Wiki)
lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain rfl | rfl | ⟨k, rfl⟩ : n = 1 ∨ n = 2 ∨ ∃ k, n = k + 3 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨n - 3, by omega⟩)
  · rw [a_one]; omega
  · rw [a_two]; omega
  · exact (spec_aux k (two_le_max k)).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L160-L160 (via LTS Wiki)
lemma a_zero : a 0 = 0 := by simp [a]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L162-L172 (via LTS Wiki)
lemma a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · have h1 : i = 1 := by omega
    have h2 : j = 2 := by omega
    subst h1; subst h2
    rw [a_one, a_two]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    intro heq
    apply (spec_aux k (two_le_max k)).2.1
    rw [mem_terms]
    exact ⟨i, hi, by omega, heq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L174-L187 (via LTS Wiki)
lemma a_injective : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have := a_pos j (by omega)
      rw [a_zero] at hij; omega
    · exact a_ne i j h0 h hij
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have := a_pos i (by omega)
      rw [a_zero] at hij; omega
    · exact a_ne j i h0 h hij.symm

/-- The terms tend to infinity: beyond some index they all exceed `B`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L190-L197 (via LTS Wiki)
lemma a_large (B : ℕ) : ∃ N, ∀ i, N ≤ i → B < a i := by
  have hfin : (a ⁻¹' Set.Iic B).Finite :=
    Set.Finite.preimage (a_injective.injOn) (Set.finite_Iic B)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun i hi => ?_⟩
  by_contra hle
  have : i ≤ N := hN (by simpa using Nat.le_of_not_lt hle)
  omega

/-- Minimality: an unused positive number sharing a factor with the reference value bounds the next term. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L206-L213 (via LTS Wiki)
lemma le_of_cand (n x : ℕ) (hn : 1 ≤ n) (hx : 0 < x) (hun : ∀ i, 1 ≤ i → a i ≠ x)
    (hg : 1 < Nat.gcd x (max (a n) (a (n + 1)))) : a (n + 2) ≤ x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply (spec_aux k (two_le_max k)).2.2.2 x hx
  · rw [mem_terms]
    rintro ⟨i, h1, -, h3⟩
    exact hun i h1 h3
  · rwa [max_comm]

/-- If a prime `q` divides the reference value infinitely often, every positive multiple of `q` is a term. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L216-L230 (via LTS Wiki)
lemma all_multiples (q : ℕ) (hq : q.Prime)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ q ∣ max (a n) (a (n + 1))) (m : ℕ) (hm : 0 < m) :
    ∃ i, 1 ≤ i ∧ a i = q * m := by
  by_contra hne
  push Not at hne
  obtain ⟨N, hN⟩ := a_large (q * m)
  obtain ⟨n, hn, hdvd⟩ := h (N + 1)
  have hle : a (n + 2) ≤ q * m := by
    apply le_of_cand n (q * m) (by omega) (Nat.mul_pos hq.pos hm) hne
    have hd : q ∣ Nat.gcd (q * m) (max (a n) (a (n + 1))) := Nat.dvd_gcd (dvd_mul_right q m) hdvd
    have hpos : 0 < Nat.gcd (q * m) (max (a n) (a (n + 1))) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hm)
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  have := hN (n + 2) (by omega)
  omega

-- Elementary facts from the earlier work on the even case. The no-double-descent
-- argument was also discussed in desk note 1196577.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L36-L38 (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L40-L43 (via LTS Wiki)
lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L45-L55 (via LTS Wiki)
lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L656-L665 (via LTS Wiki)
lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L669-L679 (via LTS Wiki)
lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L681-L684 (via LTS Wiki)
lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he

/-- A prime term can never have a smaller successor. -/
lemma prime_up {i : ℕ} (hi : 1 ≤ i) (hp : (a i).Prime) : a i < a (i+1) := by
  by_cases hl : i=1
  · subst i; rw [a_one] at hp; exact (Nat.not_prime_one hp).elim
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  by_cases drop : a (n+2) < a (n+1)
  · exact rebound n drop
  obtain ⟨p,pr,div,d,_⟩ := shared n
  rw [max_eq_left (le_of_not_gt drop)] at div
  have eq := ((Nat.dvd_prime hp).mp div).resolve_left pr.ne_one
  rw [eq] at d
  exact lt_of_le_of_ne (Nat.le_of_dvd (a_pos _ (by omega)) d)
    (a_ne _ _ (by omega) (by omega))

lemma free_prod {n t : ℕ} (pt : t.Prime) (hp : (a (n+4)).Prime)
    (tz : t ∣ a (n+3)) (hr : a (n+3) < a (n+4)) :
    t * a (n+4) ∉ terms (n+2) := by
  have zlt : a (n+3) < t * a (n+4) := hr.trans_le (Nat.le_mul_of_pos_left _ pt.pos)
  intro used
  obtain ⟨i,hi,bi,ei⟩ := (mem_terms _ _).mp used
  have lo : 2 < a i := by rw [ei]; have := hp.two_le; have := pt.two_le; nlinarith
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at lo; omega
    · rw [a_two] at lo; omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have hv : a (n+4) < t * a (n+4) := by nlinarith [hp.pos,pt.two_le]
  have kb : k+3 ≤ n+2 := by
    by_contra! h
    rcases (show k=n ∨ k=n+1 by omega) with rfl|rfl
    · exact zlt.ne ei
    · exact hv.ne ei
  obtain ⟨r,pr,rc,rd,_⟩ := shared k
  rw [ei] at rd
  rcases pr.dvd_mul.mp rd with rt|rv
  · rw [((Nat.dvd_prime pt).mp rt).resolve_left pr.ne_one] at rc
    have h := candidate pt (a_pos (n+3) (by omega)) (later_fresh (n:=k) (i:=n+3) (by omega)) rc tz
    omega
  · rw [((Nat.dvd_prime hp).mp rv).resolve_left pr.ne_one] at rc
    have h := candidate hp hp.pos (later_fresh (n:=k) (by omega)) rc dvd_rfl
    omega

/-- Before a rising prime v the two terms u,z satisfy z < v < u.
Some prime t divides both z and u. The unused tv blocks a new record. -/
lemma rising_barrier (n : ℕ) (hp : (a (n+4)).Prime) (hr : a (n+3) < a (n+4)) :
    a (n+5) ≤ a (n+2) := by
  obtain ⟨p,pp,pc,pv,_⟩ := shared (n+1)
  change p ∣ max (a (n+3)) (a (n+2)) at pc
  have pe := ((Nat.dvd_prime hp).mp pv).resolve_left pp.ne_one
  rw [pe] at pc
  have hu := Nat.le_of_dvd (lt_of_lt_of_le (a_pos _ (by omega)) (le_max_right _ _)) pc
  have ul : a (n+4) < a (n+2) := by
    have := a_ne (n+2) (n+4) (by omega) (by omega)
    omega
  rw [max_eq_right (by omega)] at pc
  have rise : a (n+1) ≤ a (n+2) := by
    by_contra! h
    have := rebound n h
    omega
  obtain ⟨t,pt,tc,tz,_⟩ := shared n
  rw [max_eq_left rise] at tc
  have tv : t ≠ a (n+4) := ((Nat.le_of_dvd (a_pos _ (by omega)) tz).trans_lt hr).ne
  have prod := ((Nat.coprime_primes pt hp).mpr tv).mul_dvd_of_dvd_of_dvd tc pc
  have h := candidate (n:=n+2) hp (Nat.mul_pos pt.pos hp.pos) (free_prod pt hp tz hr)
    (by change a (n+4) ∣ max (a (n+4)) (a (n+3)); rw [max_eq_left hr.le]) (dvd_mul_left _ _)
  exact h.trans (Nat.le_of_dvd (a_pos _ (by omega)) prod)

/-- The larger predecessor producing a record above the initial segment is composite. -/
lemma record_composite (n : ℕ) (hn : 2 ≤ n) (recHigh : a n < a (n+3)) :
    ¬ (max (a (n+2)) (a (n+1))).Prime := by
  intro h
  rcases lt_or_gt_of_ne (a_ne (n+1) (n+2) (by omega) (by omega)) with h1|h1
  · rw [max_eq_left h1.le] at h
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    exact recHigh.not_ge (rising_barrier k h h1)
  · rw [max_eq_right h1.le] at h
    exact h1.not_ge (prime_up (by omega) h).le

/-- A second moment inequality for divisibilities in U inside [1,X]. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L123-L237 (via LTS Wiki)
lemma moment {S U : Finset ℕ} {X : ℕ} (prime : ∀ r ∈ S, r.Prime)
    (inc : U ⊆ Ioc 0 X) :
    (∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ))^2 ≤
      U.card * ((X:ℝ)*(∑ r ∈ S, (1:ℝ)/r) + X*(∑ r ∈ S, (1:ℝ)/r)^2) := by
  classical
  let I := Ioc 0 X
  let b (r x : ℕ) : ℝ := if r ∣ x then 1 else 0
  let w (x : ℕ) := ∑ r ∈ S, b r x
  let σ := ∑ r ∈ S, (1:ℝ)/r
  let Q := ∑ x ∈ I, (w x)^2
  have total (r : ℕ) : ∑ x ∈ I, b r x = ((X/r : ℕ) : ℝ) := by
    simp only [b,I,sum_boole,Nat.Ioc_filter_dvd_card_eq_div]
  have pair (r s : ℕ) (hr : r ∈ S) (hs : s ∈ S) :
      (∑ x ∈ I, b r x*b s x) ≤
        (if r=s then (X:ℝ)*(1/r) else 0) + (X:ℝ)*((1/r)*(1/s)) := by
    by_cases he : r=s
    · subst s
      have idem (x : ℕ) : b r x*b r x=b r x := by by_cases h : r∣x <;> simp [b,h]
      simp_rw [idem]
      rw [total]
      simp only [if_true, mul_one_div]
      have e : ((X/r:ℕ):ℝ) ≤ X/(r:ℝ) := Nat.cast_div_le
      exact e.trans (le_add_of_nonneg_right (by positivity))
    · have cop := (Nat.coprime_primes (prime r hr) (prime s hs)).mpr he
      have cross (x : ℕ) : b r x*b s x=b (r*s) x := by
        by_cases h : r∣x ∧ s∣x
        · simp [b,h.1,h.2,cop.mul_dvd_of_dvd_of_dvd h.1 h.2]
        · have ne : ¬ r*s∣x := fun hh => h ⟨(dvd_mul_right _ _).trans hh,(dvd_mul_left _ _).trans hh⟩
          rcases not_and_or.mp h with h|h <;> simp [b,h,ne]
      simp_rw [cross]
      rw [total,if_neg he,zero_add]
      have upper : ((X/(r*s):ℕ):ℝ) ≤ X/((r*s:ℕ):ℝ) := Nat.cast_div_le
      push_cast at upper
      convert upper using 1; ring
  have highQ : Q ≤ X*σ+X*σ^2 := by
    have expansion : Q=∑ r ∈ S, ∑ s ∈ S, ∑ x ∈ I, b r x*b s x := by
      dsimp only [Q,w]
      simp_rw [sq,Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expansion]
    apply le_trans (sum_le_sum (fun r hr => sum_le_sum (fun s hs => pair r s hr hs)))
    simp_rw [sum_add_distrib]
    have diag : (∑ r ∈ S, ∑ s ∈ S, if r=s then (X:ℝ)*(1/r) else 0)=X*σ := by
      rw [show (X:ℝ)*σ=∑ r ∈ S, (X:ℝ)*(1/r) by exact mul_sum _ _ _]
      exact sum_congr rfl (fun r hr => by simp [hr])
    rw [diag]
    apply le_of_eq
    congr 1
    dsimp only [σ]
    simp_rw [←mul_assoc (X:ℝ),←mul_sum,←sum_mul,←mul_sum]
    ring
  have hs : (∑ x ∈ U, w x) = ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ) := by
    dsimp only [w]
    rw [sum_comm]
    simp only [b,sum_boole]
  rw [←hs]
  apply (sq_sum_le_card_mul_sum_sq (s:=U) (f:=w)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => sq_nonneg (w x))).trans highQ

lemma floor_bound (r X : ℕ) (hr : 0 < r) :
    (X:ℝ)*(1/r) ≤ ((X/r:ℕ):ℝ)+1 := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  rw [mul_one_div,div_le_iff₀ rp]
  have h := Nat.lt_mul_div_succ X hr
  rw [mul_comm] at h
  exact_mod_cast h.le

lemma avoid {S E : Finset ℕ} {X : ℕ} (hx : 0 < X)
    (hs : ∀ r ∈ S, r.Prime ∧ r ≤ X)
    (he : E ⊆ Ioc 0 X) (ha : ∀ r ∈ S, ∀ x ∈ E, ¬ r ∣ x) :
    (E.card:ℝ) * (∑ r ∈ S, (1:ℝ)/r) ≤ 3*X := by
  let U := Ioc 0 X \ E
  let σ := ∑ r ∈ S, (1:ℝ)/r
  let A := ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have hσ : 0 ≤ σ := sum_nonneg fun _ _ => by positivity
  have hu : (U.card:ℝ)+E.card=X := by
    exact_mod_cast (card_sdiff_add_card_eq_card he).trans (by simp)
  have hcs : A^2 ≤ U.card*((X:ℝ)*σ + X*σ^2) :=
    moment (fun r hr => (hs r hr).1) sdiff_subset
  have lo : (X:ℝ)*σ ≤ A+X := by
    have hbound (r) (hr : r ∈ S) :
        (X:ℝ)*(1/r) ≤ (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)+1 := by
      have eq : U.filter (fun x => r ∣ x) = (Ioc 0 X).filter (fun x => r ∣ x) := by
        ext x
        simp only [mem_filter,U,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => ha r hr x e h.2⟩,h.2⟩⟩
      rw [eq,Nat.Ioc_filter_dvd_card_eq_div]
      exact floor_bound r X (hs r hr).1.pos
    have count : (S.card:ℝ) ≤ X := by
      exact_mod_cast (card_le_card (show S ⊆ Ioc 0 X from fun r hr =>
        mem_Ioc.mpr ⟨(hs r hr).1.pos,(hs r hr).2⟩)).trans (by simp)
    have h := sum_le_sum hbound
    rw [←mul_sum,sum_add_distrib] at h
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      h.trans (add_le_add_right (show ∑ _r ∈ S,(1:ℝ) ≤ (X:ℝ) by simpa using count) A)
  by_cases hz : σ=0
  · change (E.card:ℝ)*σ ≤ _
    rw [hz,mul_zero]; positivity
  have pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hz)
  have hu' : (U.card:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) E.card]
  have hu'' : (E.card:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  by_cases le : σ ≤ 1
  · change (E.card:ℝ)*σ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) E.card),hu'',hX]
  have hil : ((X:ℝ)*σ-X)^2 ≤ A^2 :=
    pow_le_pow_left₀ (by nlinarith) (by linarith) 2
  have hsq := hil.trans hcs
  change (E.card:ℝ)*σ ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hX pos)
  nlinarith only [hsq,congrArg (fun y : ℝ => y * ((X:ℝ)*σ^2)) hu,
    mul_le_mul_of_nonneg_right hu' (mul_pos hX pos).le, sq_nonneg (X:ℝ)]

lemma separated {C B : ℕ} (_hB : 0 < B) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ E F : Finset ℕ, E ⊆ Ioc 0 (C*n) → F ⊆ Ioc 0 (C*n) →
      n ≤ E.card → (∀ e ∈ E, ∀ f ∈ F, Nat.Coprime e f) → B*F.card < n := by
  classical
  obtain ⟨S,prime,large⟩ : ∃ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) ∧
      (3:ℝ)*C*(B+1) < ∑ r ∈ S, (1:ℝ)/r := by
    by_contra! bound
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (c:=(3:ℝ)*C*(B+1))
    · intro n; simp only [Set.indicator_apply]; split <;> positivity
    intro T
    simpa only [sum_filter,Set.indicator_apply, Set.mem_ofPred_eq] using
      bound (T.filter Nat.Prime) (fun r hr => (mem_filter.mp hr).2)
  refine ⟨S.sup id + 1,fun n hn E F he hf hne hdis => ?_⟩
  by_contra! big
  have hnx : n ≤ C*n := hne.trans ((card_le_card he).trans (by simp))
  have hx : 0 < C*n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let P := fun r : ℕ => ∀ e ∈ E, ¬ r ∣ e
  have hs (r) (hr : r ∈ S) : r.Prime ∧ r ≤ C*n :=
    ⟨prime r hr, (le_sup (f:=id) hr).trans ((Nat.le_of_succ_le hn).trans hnx)⟩
  have h₁ := avoid (E:=E) (S:=S.filter P) hx
    (fun r hr => hs r (mem_filter.mp hr).1) he (fun _ hr => (mem_filter.mp hr).2)
  have h₂ := avoid (E:=F) (S:=S.filter (fun r => ¬P r)) hx
    (fun r hr => hs r (mem_filter.mp hr).1) hf (by
      intro r hr f hff hd
      apply (mem_filter.mp hr).2
      intro e hee he'
      exact (prime r (mem_filter.mp hr).1).not_dvd_one
        (by simpa only [(hdis e hee f hff).gcd_eq_one] using Nat.dvd_gcd he' hd))
  have r1 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ E.card by exact_mod_cast hne)
    (show 0 ≤ ∑ r ∈ S.filter P,(1:ℝ)/r from sum_nonneg fun _ _ => by positivity)
  have r2 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (B:ℝ)*F.card by exact_mod_cast big)
    (show 0 ≤ ∑ r ∈ S.filter (fun r => ¬P r),(1:ℝ)/r from sum_nonneg fun _ _ => by positivity)
  rw [←sum_filter_add_sum_filter_not S P] at large
  push_cast at h₁ h₂
  nlinarith only [r1,r2,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) B),
    mul_lt_mul_of_pos_left large hn']

lemma slice {X Y b r : ℕ} (h : X+2*b ≤ Y) (hr : 0 < r) (hrb : r ≤ b) :
    (b:ℝ)*(1/r) ≤ (((Ioc X Y).filter fun x => r ∣ x).card:ℝ) := by
  have sub : (Ioc 0 Y).filter (fun x => r ∣ x) ⊆
      (Ioc 0 X).filter (fun x => r ∣ x) ∪ (Ioc X Y).filter (fun x => r ∣ x) := by
    intro x hx
    simp only [mem_union,mem_filter,mem_Ioc] at *
    rcases le_or_gt x X with l|l
    · exact Or.inl ⟨⟨hx.1.1,l⟩,hx.2⟩
    · exact Or.inr ⟨⟨l,hx.1.2⟩,hx.2⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div] at c
  have ub : ((Y/r:ℕ):ℝ) ≤ ((X/r:ℕ):ℝ) + (((Ioc X Y).filter fun x => r ∣ x).card:ℝ) :=
    by exact_mod_cast c
  have h1 : (X:ℝ)+2*b ≤ Y := by exact_mod_cast h
  have h2 : 1 ≤ (b:ℝ)*(1/r) := by
    rw [mul_one_div]
    exact (one_le_div (by exact_mod_cast hr)).mpr (by exact_mod_cast hrb)
  have h3 : ((X/r:ℕ):ℝ) ≤ (X:ℝ)*(1/r) := by rw [mul_one_div]; exact Nat.cast_div_le
  linarith only [ub,h2,h3,floor_bound r Y hr,mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1:ℝ)/r by positivity)]

/-- Few high labels force a small reciprocal sum of primes whose multiples
saturate the next slice. -/
lemma tiny {b C X Y : ℕ} {S U : Finset ℕ}
    (hb : 0 < b) (hc : 1 ≤ C) (hxy : X + 2*b ≤ Y) (hy : Y ≤ C*b)
    (prime : ∀ r ∈ S, r.Prime ∧ r ≤ b) (sub : U ⊆ Ioc 0 Y)
    (mult : ∀ r ∈ S, ∀ x ∈ Ioc X Y, r ∣ x → x ∈ U)
    (few : 200*C*C*U.card < b) : (100:ℝ)*C*(∑ r ∈ S,(1:ℝ)/r) < 1 := by
  let σ := ∑ r ∈ S,(1:ℝ)/r
  let A := ∑ r ∈ S, (((U.filter (fun x => r ∣ x)).card : ℕ) : ℝ)
  have lo : (b:ℝ)*σ ≤ A := by
    dsimp [σ,A]
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    apply (slice hxy (prime r hr).1.pos (prime r hr).2).trans
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => by
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mult r hr x h1 h2,h2⟩
  have high : A^2 ≤ U.card*((Y:ℝ)*σ + Y*σ^2) := moment (fun r hr => (prime r hr).1) sub
  have cp : (1:ℝ) ≤ C := by exact_mod_cast hc
  have f : (200:ℝ)*C*C*U.card < b := by exact_mod_cast few
  have y : (Y:ℝ) ≤ (C:ℝ)*b := by exact_mod_cast hy
  have bs : (0:ℝ) < b := by exact_mod_cast hb
  have sn : 0 ≤ σ := sum_nonneg fun _ _ => by positivity
  have sq := (pow_le_pow_left₀ (mul_nonneg bs.le sn) lo 2).trans high
  by_cases hz : σ=0
  · change (100:ℝ)*C*σ < 1
    rw [hz,mul_zero];norm_num
  have hs : 0 < σ := lt_of_le_of_ne sn (Ne.symm hz)
  have bound : (b:ℝ)*σ ≤ U.card*C*(1+σ) := by
    apply le_of_mul_le_mul_left _ (mul_pos bs hs)
    nlinarith only [sq,mul_le_mul_of_nonneg_right y
      (show 0 ≤ (U.card:ℝ)*(σ+σ^2) by positivity)]
  change (100:ℝ)*C*σ < 1
  apply lt_of_mul_lt_mul_left _ bs.le
  nlinarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (200:ℝ)*C by positivity),
    mul_lt_mul_of_pos_right f (show 0 < 1+σ by positivity),
    mul_le_mul_of_nonneg_right cp (mul_pos bs hs).le]

/-- Each label has at most two children in the sequence. -/
lemma twice {P C : Finset ℕ} (cover : ∀ x ∈ P, ∃ v ∈ C, ∃ i : ℕ, a i=v ∧
    (a (i+1) = x ∨ a (i+2) = x)) : P.card ≤ 2*C.card := by
  classical
  let j := Function.invFun a
  have sub : P ⊆ C.image (fun v => a (j v+1)) ∪ C.image (fun v => a (j v+2)) := by
    intro x hx
    obtain ⟨v,hv,i,rfl,he⟩ := cover x hx
    have eq : j (a i) = i := Function.leftInverse_invFun a_injective i
    rcases he with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- A child above X has a parent v whose every prime factor is saturated
through X in the prefix U. -/
lemma parent {X L : ℕ} (hx : 2 ≤ X) (U : Finset ℕ)
    (hu : ∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) {x : ℕ} (mem : x ∈ U)
    (large : X < x) :
    ∃ v ∈ U, 1 < v ∧ 1 < x.gcd v ∧
      (∀ r : ℕ, r.Prime → r ∣ v → ∀ y ∈ Ioc 0 X, r ∣ y → y ∈ U) ∧
      ∃ i, a i = v ∧ (a (i+1) = x ∨ a (i+2) = x) := by
  obtain ⟨j,hj,bj,rfl⟩ := (hu x).mp mem
  have hj3 : 3 ≤ j := by
    by_contra! h
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · rw [a_one] at large; omega
    · rw [a_two] at large; omega
  obtain ⟨n,rfl⟩ : ∃ n, j=n+3 := ⟨j-3,by omega⟩
  let v := max (a (n+2)) (a (n+1))
  obtain ⟨i,hi,hb,e,adj⟩ : ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=v ∧
      (a (i+1) = a (n+3) ∨ a (i+2) = a (n+3)) := by
    rcases max_choice (a (n+2)) (a (n+1)) with hv|hv
    · exact ⟨n+2,by omega,by omega,hv.symm,Or.inl rfl⟩
    · exact ⟨n+1,by omega,by omega,hv.symm,Or.inr rfl⟩
  refine ⟨v,(hu v).mpr ⟨i,hi,hb,e⟩,two_le_max n,(selected n).2.2,?_,i,e,adj⟩
  intro r pr dv y hy dy
  obtain ⟨pos,by'⟩ := mem_Ioc.mp hy
  by_contra free
  have miss : y ∉ terms n := by
    intro old
    obtain ⟨k,hk,bk,eq⟩ := (mem_terms _ _).mp old
    exact free ((hu y).mpr ⟨k,hk,by omega,eq⟩)
  exact large.not_ge ((candidate pr pos miss dv dy).trans by')

lemma sparse {C B : ℕ} (hB : 0 < B) : ∃ n₀, ∀ n ≥ n₀, ∀ L X : ℕ,
    2 ≤ X → L+n ≤ X → X ≤ C*n → ∀ U : Finset ℕ,
    (∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) → U ⊆ Ioc 0 (C*n) →
    B*(U.filter (fun x => X < x)).card < n := by
  obtain ⟨n₀,h₀⟩ := separated (C:=C) (B:=B*2) (by positivity)
  refine ⟨n₀,fun n hn L X hx hl hx' U hu bound => ?_⟩
  let E := Ioc 0 X \ U
  let F := U.filter (fun v => ∀ e ∈ E, Nat.Coprime e v)
  have cardU : U.card ≤ L := by
    have sub : U ⊆ (Ioc 0 L).image a := by
      intro x h
      obtain ⟨i,hi,bi,eq⟩ := (hu _).mp h
      exact mem_image.mpr ⟨i,mem_Ioc.mpr ⟨hi,bi⟩,eq⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have cardE : n ≤ E.card := by
    have := card_le_card_sdiff_add_card (s:=Ioc 0 X) (t:=U)
    simp only [Nat.card_Ioc,Nat.sub_zero] at this
    unfold E
    omega
  have few := h₀ n hn E F (sdiff_subset.trans (Ioc_subset_Ioc_right hx'))
    ((filter_subset _ U).trans bound) cardE (fun e he _ hf => (mem_filter.mp hf).2 e he)
  have c : (U.filter (fun x => X < x)).card ≤ 2*F.card := by
    apply twice
    intro x h
    obtain ⟨hu',gt⟩ := mem_filter.mp h
    obtain ⟨v,hv,_,_,sat,adj⟩ := parent hx U hu hu' gt
    refine ⟨v,mem_filter.mpr ⟨hv,?_⟩,adj⟩
    intro e he
    have he' := mem_sdiff.mp he
    exact Nat.coprime_of_dvd (fun p hp pe pv => he'.2 (sat p hp pv e he'.1 pe))
  rw [Nat.mul_assoc] at few
  exact lt_of_le_of_lt (Nat.mul_le_mul_left B c) few

lemma cover_count {S : Finset ℕ} {Z r : ℕ} :
    let V := S.biUnion (fun t => ((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u))
    (V.card:ℝ) ≤ (Z:ℝ)/r*(∑ t ∈ S,(1:ℝ)/t) := by
  intro V
  rw [mul_sum]
  refine (Nat.cast_le.mpr (show V.card ≤ ∑ t ∈ S,
      (((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u)).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun t _ => ?_
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))

lemma lower_guard {S : Finset ℕ} {C r : ℕ} (prime : ∀ t ∈ S, t.Prime) (mem : r ∈ S)
    (small : (100:ℝ)*C*(∑ t ∈ S,(1:ℝ)/t) < 1) : C < r := by
  by_contra! h
  have hr : (0:ℝ) < r := by exact_mod_cast (prime r mem).pos
  have le : (1:ℝ)/r ≤ ∑ t ∈ S,(1:ℝ)/t := single_le_sum (f:=fun t : ℕ => (1:ℝ)/t) (fun _ _ => by positivity) mem
  have lt := (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 100*C by positivity)).trans_lt small
  rw [mul_one_div,div_lt_iff₀ hr,one_mul] at lt
  linarith [show (r:ℝ) ≤ C by exact_mod_cast h]

/-- If an entire row r is filled by the end of the prefix, a multiple in the
last slice is either covered by another fast prime or has a parent which
is itself such a multiple, apart from the single possible parent r. -/
lemma no_fast {C b Y Z L r : ℕ} {U : Finset ℕ} (hc : 1 ≤ C)
    (hy : 2 ≤ Y) (gap : Y + 8*b ≤ Z) (hz : Z = C*b)
    (hu : ∀ x, x ∈ U ↔ ∃ i, 1 ≤ i ∧ i ≤ L ∧ a i=x) (lim : U ⊆ Ioc 0 Z)
    (pr : r.Prime) (rb : r ≤ b) (full : ∀ x ∈ Ioc 0 Z, r ∣ x → x ∈ U)
    (S : Finset ℕ) (hs : ∀ t, t ∈ S ↔ t.Prime ∧ t ≤ b ∧ ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U)
    (small : (100:ℝ)*C*(∑ t ∈ S,(1:ℝ)/t) < 1) : False := by
  have sr : r ∈ S :=
    (hs r).mpr ⟨pr,rb,fun x hx => full x ((Ioc_subset_Ioc_right (by omega : Y ≤ Z)) hx)⟩
  have cr := lower_guard (fun t ht => ((hs t).mp ht).1) sr small
  have rp := pr.pos
  have zrb : Z/r ≤ b := by
    have := Nat.mul_div_le Z r
    exact Nat.le_of_mul_le_mul_left (this.trans (hz.le.trans (Nat.mul_le_mul_right b cr.le))) rp
  let V := S.biUnion (fun t => ((Ioc 0 (Z/r)).filter (fun x => t ∣ x)).image (fun u => r*u))
  have mark (x s : ℕ) (px : 0 < x) (bx : x ≤ Z) (dx : r ∣ x)
      (ps : s.Prime) (ds : s ∣ x/r) (sat : ∀ u ∈ Ioc 0 Y, s ∣ u → u ∈ U) : x ∈ V := by
    have xeq := Nat.mul_div_cancel' dx
    have pos : 0 < x/r := by by_contra! q; rw [Nat.eq_zero_of_le_zero q,mul_zero] at xeq; omega
    have up : x/r ≤ Z/r := Nat.div_le_div_right bx
    have sb := (Nat.le_of_dvd pos ds).trans (up.trans zrb)
    exact mem_biUnion.mpr ⟨s,(hs s).mpr ⟨ps,sb,sat⟩,mem_image.mpr
      ⟨x/r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,up⟩,ds⟩,xeq⟩⟩
  let P := (Ioc Y Z).filter (fun x => r ∣ x)
  have cover : (P \ V).card ≤ 2*(insert r V).card := by
    apply twice
    intro x hx
    obtain ⟨hx,notin⟩ := mem_sdiff.mp hx
    obtain ⟨hh,dx⟩ := mem_filter.mp hx
    obtain ⟨yx,xz⟩ := mem_Ioc.mp hh
    have px : 0 < x := by omega
    obtain ⟨v,hv,pv,g,sat,adj⟩ := parent hy U hu (full x (mem_Ioc.mpr ⟨px,xz⟩) dx) yx
    have rv : r ∣ v := by
      obtain ⟨s,ps,ds⟩ := Nat.exists_prime_and_dvd g.ne'
      have sx := ds.trans (Nat.gcd_dvd_left _ _)
      have sv := ds.trans (Nat.gcd_dvd_right _ _)
      rw [←Nat.mul_div_cancel' dx] at sx
      rcases ps.dvd_mul.mp sx with sr'|sx'
      · rwa [←((Nat.dvd_prime pr).mp sr').resolve_left ps.ne_one]
      exact False.elim (notin (mark x s px xz dx ps sx' (sat s ps sv)))
    refine ⟨v,?_,adj⟩
    by_cases eq : v=r
    · simp [eq]
    apply mem_insert_of_mem
    have nv : v/r ≠ 1 := by
      intro h
      have := Nat.mul_div_cancel' rv
      rw [h,mul_one] at this
      exact eq this.symm
    obtain ⟨s,ps,ds⟩ := Nat.exists_prime_and_dvd nv
    apply mark v s (by omega) (mem_Ioc.mp (lim hv)).2 rv ps ds
    exact sat s ps (ds.trans (Nat.div_dvd_of_dvd rv))
  have pc : P.card ≤ 2+3*V.card := by
    have c := card_le_card_sdiff_add_card (s:=P) (t:=V)
    have := card_insert_le r V
    omega
  have count : (P.card:ℝ) ≤ 2+3*(V.card:ℝ) := by exact_mod_cast pc
  have lb : ((4*b:ℕ):ℝ)*(1/r) ≤ (P.card:ℝ) := slice (by omega) rp (by omega)
  have vc : (V.card:ℝ) ≤ (Z:ℝ)/r*(∑ t ∈ S,(1:ℝ)/t) := cover_count
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  rw [←mul_div_right_comm,le_div_iff₀ rr,hz] at vc
  push_cast at vc lb
  rw [mul_one_div,div_le_iff₀ rr] at lb
  have pos : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have up : (r:ℝ) ≤ b := by exact_mod_cast rb
  nlinarith only [vc,lb,mul_le_mul_of_nonneg_right count rr.le,up,pos,
    mul_lt_mul_of_pos_left small pos]

/-- Near-linear envelope, with a fixed additive slack in the coefficient. -/
theorem envelope (k : ℕ) : ∃ b₀, ∀ b ≥ b₀, ∀ i ≤ k*b, a i ≤ (k+11)*b := by
  classical
  let C := k+11
  let B := 200*C*C
  have hc : 1 ≤ C := by unfold C; omega
  obtain ⟨m,hm⟩ := sparse (C:=C) (B:=B) (by unfold B; positivity)
  let early := (range 5).sup a
  refine ⟨m+C+early,fun b hb => ?_⟩
  let X := k*b+b
  let Y := X+2*b
  let Z := C*b
  have pos : 0 < b := by omega
  have x2 : 2 ≤ X := by unfold X; unfold C at hb; omega
  have eq : Z = Y+8*b := by unfold Z C Y X; ring
  have bz : b ≤ Z := Nat.le_mul_of_pos_left b hc
  have zsq : Z ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right b (by omega : C ≤ b)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    change a i ≤ Z
    by_contra! gt
    have big : 5 ≤ i := by
      by_contra! h
      have ai : a i ≤ early := le_sup (f:=a) (mem_range.mpr h)
      omega
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    have prev (j : ℕ) (hj : j < n+3) : a j ≤ Z := ih j hj (hj.le.trans hi)
    let U := (Ioc 0 (n+2)).image a
    have hu (x : ℕ) : x ∈ U ↔ ∃ j, 1 ≤ j ∧ j ≤ n+2 ∧ a j=x := by
      simp only [U,mem_image,mem_Ioc,and_assoc,Nat.succ_le_iff]
    have lim : U ⊆ Ioc 0 Z := by
      intro x hx
      obtain ⟨j,hj,bj,rfl⟩ := (hu x).mp hx
      exact mem_Ioc.mpr ⟨a_pos _ hj,prev j (by omega)⟩
    have hthin : B*(U.filter (fun x => X < x)).card < b :=
      hm b (by omega) (n+2) X x2 (by unfold X; omega) (by change X ≤ Z;omega) U hu lim
    let S := (Nat.primesLE b).filter (fun t => ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U)
    have hs (t) : t ∈ S ↔ Nat.Prime t ∧ t ≤ b ∧ ∀ x ∈ Ioc 0 Y, t ∣ x → x ∈ U := by
      simp only [S,mem_filter,Nat.mem_primesLE]; tauto
    let W := U.filter (fun x => X < x ∧ x ≤ Y)
    have few : B*W.card < b := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left B (card_le_card ?_)) hthin
      exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    have small : (100:ℝ)*C*(∑ r ∈ S,(1:ℝ)/r) < 1 :=
      tiny (X:=X) (Y:=Y) (U:=W) pos hc le_rfl (by change Y ≤ Z;omega)
        (fun r hr => ⟨((hs r).mp hr).1,((hs r).mp hr).2.1⟩)
        (fun x hx => mem_Ioc.mpr ⟨(mem_Ioc.mp (lim (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2.2⟩)
        (fun r hr x hx d => mem_filter.mpr ⟨((hs r).mp hr).2.2 x
          (mem_Ioc.mpr ⟨lt_trans (by omega : 0 < X) (mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2⟩) d,mem_Ioc.mp hx⟩) few
    let v := max (a (n+2)) (a (n+1))
    have v2 : 2 ≤ v := two_le_max n
    have vz : v ≤ Z := max_le (prev _ (by omega)) (prev _ (by omega))
    have nonprime : ¬v.Prime := record_composite n (by omega) ((prev n (by omega)).trans_lt gt)
    have sm := (Nat.minFac_sq_le_self (by omega : 0 < v) nonprime).trans (vz.trans zsq)
    have rb : v.minFac ≤ b := by nlinarith
    have pr := Nat.minFac_prime (by omega : v ≠ 1)
    refine no_fast (Y:=Y) hc (by unfold Y;omega) eq.ge rfl hu lim pr rb ?_ S hs small
    intro x hx d
    by_contra free
    have notold : x ∉ terms n := by
      intro h
      exact free ((hu x).mpr ((mem_terms n x).mp h))
    exact gt.not_ge ((candidate pr (mem_Ioc.mp hx).1 notold (Nat.minFac_dvd v) d).trans (mem_Ioc.mp hx).2)

/-- In particular, the running record divided by the prefix length tends to one.
The reverse bound follows by counting the distinct positive terms. -/
theorem records (d : ℕ) (hd : 0 < d) :
    ∃ N, ∀ n ≥ N, ∀ i ≤ n, d * a i ≤ (d+1)*n := by
  let k := 22*d
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨B,cert⟩ := envelope k
  refine ⟨k*(B+2*d+2),fun n hn i hi => ?_⟩
  let b := n/k+1
  have bn : k*(b-1) ≤ n := by simpa [b] using Nat.mul_div_le n k
  have nb : n < k*b := Nat.lt_mul_div_succ n hk
  have hb : B+2*d+2 < b := Nat.lt_of_mul_lt_mul_left (hn.trans_lt nb)
  have upper := cert b (by omega) i (hi.trans nb.le)
  have kn : k*b ≤ n+k := by dsimp [b]; rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n k) _
  have hk' : k=22*d := rfl
  have want : 2*(d+1) ≤ b := by omega
  rw [hk'] at kn upper
  nlinarith only [Nat.mul_le_mul_left d upper,
    Nat.mul_le_mul_left (d+1) kn, Nat.mul_le_mul_left (11*d) want]

/-- A prime needs an earlier multiple distinct from itself. -/
lemma prior_prime {q i : ℕ} (hq : q.Prime) (big : 2 < q) (hi : 1 ≤ i)
    (hit : a i=q) : ∃ j < i, 2*q ≤ a j := by
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at hit;omega
    · rw [a_two] at hit;omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  obtain ⟨p,pp,pv,pd,_⟩ := shared k
  rw [hit] at pd
  rw [((Nat.dvd_prime hq).mp pd).resolve_left pp.ne_one] at pv
  obtain ⟨j,hj,bj,d⟩ : ∃ j, 1 ≤ j ∧ j < k+3 ∧ q ∣ a j := by
    rcases max_choice (a (k+2)) (a (k+1)) with h|h
    · rw [h] at pv; exact ⟨k+2,by omega,by omega,pv⟩
    · rw [h] at pv; exact ⟨k+1,by omega,by omega,pv⟩
  refine ⟨j,bj,?_⟩
  obtain ⟨t,ht⟩ := d
  have pos := a_pos _ hj
  have ne := a_ne _ _ hj bj
  have tw : 2 ≤ t := by
    by_contra! h
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp_all
  rw [ht,mul_comm q]
  exact Nat.mul_le_mul_right _ tw

/-- If the output exceeds X, every later reference at most X avoids
every prime of the original reference. The very next reference contains
the large output, so any later small reference must still be unused
at the earlier choice. Compare @Valdemar1703's crossing argument in
Crossing.exit_unique, PR 277094. -/
lemma crossing_later {n m X r : ℕ} (hn : X < a (n+3)) (lt : n < m)
    (pr : r.Prime) (rn : r ∣ max (a (n+2)) (a (n+1)))
    (sm : max (a (m+2)) (a (m+1)) ≤ X) :
    ¬ r ∣ max (a (m+2)) (a (m+1)) := by
  have gap : n+2 ≤ m := by
    by_contra! small
    obtain rfl : m = n+1 := by omega
    exact hn.not_ge ((le_max_left _ _).trans sm)
  have free : max (a (m+2)) (a (m+1)) ∉ terms n := by
    rcases max_choice (a (m+2)) (a (m+1)) with e|e
    · rw [e]; exact later_fresh (by omega)
    · rw [e]; exact later_fresh (by omega)
  intro div
  have pos : 0 < max (a (m+2)) (a (m+1)) := lt_of_lt_of_le (by decide) (two_le_max m)
  exact hn.not_ge ((candidate pr pos free rn div).trans sm)

/-- The small references that ever select a value above X are pairwise
coprime. Split them in two and use the coprime sets estimate. -/
lemma crossing_sparse (C : ℕ) :
    ∃ b₀, ∀ b ≥ b₀, ∀ X ≤ C*b, ∀ L : Finset ℕ, L ⊆ Ioc 0 X →
      (∀ v ∈ L, ∃ n : ℕ, X < a (n+3) ∧ max (a (n+2)) (a (n+1)) = v) →
      L.card < 2*b := by
  obtain ⟨b₀,few⟩ := separated (C:=C) (B:=1) (by decide)
  refine ⟨b₀,fun b hb X hx L sub cert => ?_⟩
  by_contra! many
  obtain ⟨E,hE,ce⟩ := exists_subset_card_eq (show b ≤ L.card by omega)
  have inc : L ⊆ Ioc 0 (C*b) := sub.trans (Ioc_subset_Ioc_right hx)
  have f : 1*(L \ E).card < b := by
    apply few b hb E (L \ E) (hE.trans inc) (sdiff_subset.trans inc) ce.ge
    intro v hv w hw
    obtain ⟨hw',ne⟩ := mem_sdiff.mp hw
    obtain ⟨n,hn,rfl⟩ := cert _ (hE hv)
    obtain ⟨m,hm,rfl⟩ := cert _ hw'
    rcases lt_trichotomy n m with lt|rfl|gt
    · exact Nat.coprime_of_dvd fun _ pr dv =>
        crossing_later hn lt pr dv (mem_Ioc.mp (sub hw')).2
    · exact (ne hv).elim
    · exact Nat.coprime_of_dvd fun _ pr dv dw =>
        crossing_later hm gt pr dw (mem_Ioc.mp (sub (hE hv))).2 dv
  have := card_sdiff_add_card_eq_card hE
  omega

/-- A gap of length 8pb starting after even X has 4pb odd slots.
Reserve 3b of those slots for odd multiples of p. -/
lemma odd_parent_count {p X b : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hb : 0 < b) (he : 2 ∣ X) {H : Finset ℕ}
    (hh : ∀ v ∈ H, X < v ∧ v ≤ X+8*(p*b) ∧ ¬2 ∣ v ∧ ¬p ∣ v) :
    H.card + 3*b ≤ 4*(p*b) := by
  let D := X/(2*p)
  let f : ℕ → ℕ := fun j => 2*(p*(D+j+1))+p
  have inj : Function.Injective f := by
    intro i j e
    dsimp [f] at e
    have eq : p*(D+i+1) = p*(D+j+1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hp.pos eq
    omega
  have fpart (j : ℕ) (hj : j < 3*b) :
      X < f j ∧ f j ≤ X+8*(p*b) ∧ ¬2 ∣ f j ∧ p ∣ f j := by
    have pos := hp.pos
    have d1 : 2*p*D ≤ X := Nat.mul_div_le X (2*p)
    have d2 : X < 2*p*(D+1) := Nat.lt_mul_div_succ X (by positivity)
    have d3 : 2*p*(D+1) ≤ 2*p*(D+j+1) := Nat.mul_le_mul_left _ (by omega)
    have pass : p*(j+1) ≤ p*(3*b) := Nat.mul_le_mul_left _ hj
    have bb : p ≤ p*b := Nat.le_mul_of_pos_right p hb
    have pm := hp.eq_two_or_odd.resolve_left odd
    dsimp [f]
    refine ⟨?_,?_,?_,⟨2*(D+j+1)+1,by ring⟩⟩
    · nlinarith only [d2,d3,pos]
    · nlinarith only [d1,pass,bb]
    · omega
  let Q := (range (3*b)).image f
  have cq : Q.card = 3*b := by
    unfold Q
    rw [card_image_of_injective _ inj,card_range]
  have dis : Disjoint H Q := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv'
    exact (hh _ hv).2.2.2 (fpart i (mem_range.mp hi)).2.2.2
  have part (v) (hv : v ∈ H ∪ Q) :
      X < v ∧ v ≤ X+8*(p*b) ∧ ¬2 ∣ v := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨lo,up,ho,_⟩ := hh _ h
      exact ⟨lo,up,ho⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨lo,up,ho,_⟩ := fpart i (mem_range.mp hi)
      exact ⟨lo,up,ho⟩
  have bound : (H ∪ Q).card ≤ (range (4*(p*b))).card := by
    apply card_le_card_of_injOn (fun v => (v-X)/2)
    · intro v hv
      obtain ⟨lo,up,ho⟩ := part _ hv
      apply mem_range.mpr
      change (v-X)/2 < 4*(p*b)
      omega
    · intro u hu v hv e
      obtain ⟨lu,uu,ou⟩ := part _ hu
      obtain ⟨lv,uv,ov⟩ := part _ hv
      change (u-X)/2 = (v-X)/2 at e
      omega
  rw [card_union_of_disjoint dis,cq,card_range] at bound
  exact bound

/-- While an even label X is missing, all outputs above X have odd
references. Above the initial exceptions they also avoid p as a factor
of the reference. Each reference has only two slots for such outputs. -/
lemma frontier_limit {p N : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (C : ℕ) :
    ∃ b₀, ∀ b ≥ b₀, 0 < b → ∀ X t : ℕ, (range (N+4)).sup a ≤ X →
      2 ≤ X → X ≤ C*b → 2 ∣ X → (∀ i, 1 ≤ i → i ≤ t → a i ≠ X) →
      (∀ i ≤ t, a i ≤ X+8*(p*b)) → t+2*b ≤ X+8*(p*b) := by
  classical
  obtain ⟨b₀,few⟩ := crossing_sparse C
  refine ⟨b₀,fun b hb pos X t early hx xc even miss bound => ?_⟩
  let L := (Ioc 0 X).filter fun v =>
    ∃ n : ℕ, X < a (n+3) ∧ max (a (n+2)) (a (n+1)) = v
  let H := (Ioc X (X+8*(p*b))).filter fun v => ¬2 ∣ v ∧ ¬p ∣ v
  have cl : L.card < 2*b :=
    few b hb X xc L (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  have ch : H.card + 3*b ≤ 4*(p*b) := by
    apply odd_parent_count hp odd pos even
    intro v hv
    obtain ⟨hi,hd⟩ := mem_filter.mp hv
    exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hd⟩
  let U := (Ioc 0 t).image a
  have cu : U.card = t := by
    unfold U
    rw [card_image_of_injective _ a_injective,Nat.card_Ioc,Nat.sub_zero]
  have cover : (U \ Ioc 0 X).card ≤ 2*(L ∪ H).card := by
    apply twice
    intro x h
    obtain ⟨hit,out⟩ := mem_sdiff.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    obtain ⟨pj,bj⟩ := mem_Ioc.mp hj
    have large : X < a j := lt_of_not_ge fun le =>
      out (mem_Ioc.mpr ⟨a_pos _ pj,le⟩)
    have far : N+4 ≤ j := by
      by_contra! small
      exact large.not_ge ((le_sup (f:=a) (mem_range.mpr small)).trans early)
    obtain ⟨n,rfl⟩ : ∃ n, j=n+3 := ⟨j-3,by omega⟩
    let v := max (a (n+2)) (a (n+1))
    have pv : 1 < v := two_le_max n
    have src : v ∈ L ∪ H := by
      rcases le_or_gt v X with low|high
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨by omega,low⟩,n,large,rfl⟩)
      · have free : X ∉ terms n := by
          intro used
          obtain ⟨i,hi,bi,eq⟩ := (mem_terms _ _).mp used
          exact miss i hi (by omega) eq
        have nd : ¬2 ∣ v := fun div =>
          large.not_ge (candidate Nat.prime_two (by omega) free div even)
        have np := off (n+1) (by omega)
        rw [max_comm] at np
        have up : v ≤ X+8*(p*b) :=
          max_le (bound (n+2) (by omega)) (bound (n+1) (by omega))
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨high,up⟩,nd,np⟩)
    refine ⟨v,src,?_⟩
    rcases max_choice (a (n+2)) (a (n+1)) with h|h
    · exact ⟨n+2,h.symm,Or.inl rfl⟩
    · exact ⟨n+1,h.symm,Or.inr rfl⟩
  have hi := cover.trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  have lo := card_le_card_sdiff_add_card (s:=U) (t:=Ioc 0 X)
  rw [cu,Nat.card_Ioc,Nat.sub_zero] at lo
  omega

/-- If an odd prime eventually disappears from the references, a large
unused even X bounds all prior terms by (1+1/d)X, for any fixed d.
Use a test prefix of length T = X+8pb-b with b just above X/(16pd).
The record estimate bounds the whole test prefix by T+b. If X were
still missing, the preceding count would require at least 2b holes. -/
theorem even_guard {p N : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (d : ℕ) (hd : 0 < d) :
    ∃ X₀, ∀ X ≥ X₀, 2 ∣ X → ∀ k : ℕ, X ∉ terms k →
      ∀ j ≤ k+2, d * a j ≤ (d+1)*X := by
  let D := 16*p*d
  let C := D+8*p
  have hp' := hp.pos
  have dp : 0 < D := by unfold D; positivity
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨b₀,few⟩ := frontier_limit hp odd off D
  obtain ⟨n₀,recbound⟩ := records C cp
  let early := (range (N+4)).sup a
  refine ⟨2+early+n₀+D+D*b₀,fun X hx even k free j hj => ?_⟩
  let b := X/D+1
  let M := X+8*(p*b)
  let T := M-b
  have bp : 0 < b := Nat.succ_pos _
  have db : X < D*b := Nat.lt_mul_div_succ X dp
  have big : b₀ < b := Nat.lt_of_mul_lt_mul_left ((show D*b₀ ≤ X by omega).trans_lt db)
  have bb : b ≤ p*b := Nat.le_mul_of_pos_left _ hp'
  have xt : X ≤ T := by unfold T M; omega
  have tb : T+b = M := by unfold T M; omega
  have mc : M ≤ C*b := by
    dsimp [M,C]
    rw [add_mul,mul_assoc 8]
    exact Nat.add_le_add_right db.le _
  have bound (i) (hi : i ≤ T) : a i ≤ M := by
    have up := recbound T (by omega) i hi
    apply Nat.le_of_mul_le_mul_left _ cp
    rw [← tb,mul_add]
    rw [add_mul C 1 T,one_mul] at up
    exact up.trans (Nat.add_le_add_left ((Nat.sub_le M b).trans mc) (C*T))
  have short : k+2 < T := by
    by_contra! late
    have miss (i) (hi : 1 ≤ i) (bi : i ≤ T) : a i ≠ X := fun e =>
      free ((mem_terms k X).mpr ⟨i,hi,bi.trans late,e⟩)
    have count : T+2*b ≤ M := few b big.le bp X T (by change early ≤ X; omega)
      (by omega) db.le even miss bound
    omega
  have room : d*M ≤ (d+1)*X := by
    have slack : D*b ≤ 2*X := by
      change D*(X/D+1) ≤ 2*X
      rw [mul_add,mul_one]
      have := Nat.mul_div_le X D
      omega
    dsimp [M]
    dsimp [D] at slack
    nlinarith only [slack]
  exact (Nat.mul_le_mul_left d (bound j (hj.trans short.le))).trans room

lemma spaced {v w r : ℕ} (dr : r ∣ v) (dw : r ∣ w) (lt : v < w) :
    v + r ≤ w := by
  obtain ⟨m,rfl⟩ := dr
  obtain ⟨k,rfl⟩ := dw
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left lt)

lemma short_multiple {r x : ℕ} (pos : 0 < x) (div : r ∣ x) (lim : x < 3*r) :
    x = r ∨ x = 2*r := by
  obtain ⟨m,e⟩ := div
  rw [e,mul_comm r] at pos lim ⊢
  have m3 := Nat.lt_of_mul_lt_mul_right lim
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl <;> simp_all

/-- If the last prime at a peak generates a term, a still earlier
multiple of that prime was at least as large as the new term. -/
lemma prime_parent {n r : ℕ} (pr : r.Prime)
    (he : max (a (n+4)) (a (n+3)) = r) :
    r ∣ a (n+2) ∧ a (n+5) < a (n+2) := by
  have up : a (n+3) < a (n+4) := by
    by_contra! h
    rw [max_eq_right h] at he
    have hp : (a (n+3)).Prime := he.symm ▸ pr
    exact (prime_up (by omega) hp).not_ge h
  rw [max_eq_left up.le] at he
  have hp : (a (n+4)).Prime := he.symm ▸ pr
  have top := rising_barrier n hp up
  obtain ⟨t,pt,ht,dr,_⟩ := shared (n+1)
  change t ∣ a (n+4) at dr
  have eq : t = r := ((Nat.dvd_prime pr).mp (he ▸ dr)).resolve_left pt.ne_one
  change t ∣ max (a (n+3)) (a (n+2)) at ht
  rw [eq] at ht
  have l := Nat.le_of_dvd (two_le_max (n+1) |>.trans' (by decide : 0 < 2)) ht
  change r ≤ max (a (n+3)) (a (n+2)) at l
  rw [max_eq_right (by omega : a (n+3) ≤ a (n+2))] at ht
  exact ⟨ht, lt_of_le_of_ne top (a_ne _ _ (by omega) (by omega)).symm⟩

lemma early_at {n r v : ℕ} (even : 2 ∣ v)
    (parentEq : max (a (n+4)) (a (n+3)) = 2*r)
    (small : 2*r < v) (later : v < a (n+5)) :
    ∃ j, a j = 2*r ∧ ∃ i < j, a i = v := by
  have twiceEven : 2 ∣ max (a (n+4)) (a (n+3)) := parentEq.symm ▸ dvd_mul_right _ _
  have hv : v ∈ terms (n+2) := by
    by_contra fresh
    exact later.not_ge (candidate (n:=n+2) Nat.prime_two (by omega) fresh twiceEven even)
  obtain ⟨i,_,bi,hi⟩ := (mem_terms _ _).mp hv
  rcases max_choice (a (n+4)) (a (n+3)) with h|h
  · refine ⟨n+4, h.symm.trans parentEq, i, ?_,hi⟩
    by_contra! b
    rw [show i=n+4 by omega] at hi
    omega
  · refine ⟨n+3, h.symm.trans parentEq, i, ?_,hi⟩
    by_contra! b
    rcases (show i=n+3 ∨ i=n+4 by omega) with rfl|rfl <;> omega

/-- When y is 2r or 3r and every preceding term is smaller than y+r,
the parent cannot be r. For 3r, the only other possible parent
divisible by r is 2r, which we exclude separately. -/
lemma exclude_parent {n r y : ℕ} (pr : r.Prime) (mult : r ∣ y) (hit : a (n+5) = y)
    (tall : ∀ i < n+5, a i < y+r) :
    max (a (n+4)) (a (n+3)) ≠ r := by
  intro e
  obtain ⟨d,lt⟩ := prime_parent pr e
  rw [hit] at lt
  exact (tall _ (by omega : n+2 < n+5)).not_ge (spaced mult d lt)

/-- After d*r was selected via d, any further choice controlled by
d*r and strictly smaller than it must be through r. -/
lemma small_again {n i d r : ℕ} (pd : d.Prime) (pr : r.Prime)
    (via : d ∣ max (a (n+4)) (a (n+3))) (hit : a (n+5) = d*r)
    (after : n+5 < i+3) (parentEq : max (a (i+2)) (a (i+1)) = d*r)
    (low : a (i+3) < d*r) : r ∣ a (i+3) := by
  obtain ⟨t,pt,dp,dx,_⟩ := shared i
  rw [parentEq] at dp
  rcases pt.dvd_mul.mp dp with td|tr
  · rw [((Nat.dvd_prime pd).mp td).resolve_left pt.ne_one] at dx
    have bound := candidate (n:=n+2) pd (selected i).1
      (later_fresh (i:=i+3) (by omega)) via dx
    change a (n+5) ≤ a (i+3) at bound
    omega
  · rwa [((Nat.dvd_prime pr).mp tr).resolve_left pt.ne_one] at dx

/-- If X is a local minimum following a value strictly above it,
a prior d*r with no available intermediate value would have to fit
two distinct smaller r-multiples after itself. -/
lemma trap {n k d r X : ℕ} (pd : d.Prime) (pr : r.Prime)
    (dx : d ∣ X) (target : a (k+1) = X) (high : X < a k)
    (sooner : n+5 ≤ k) (hit : a (n+5) = d*r) (less : d*r < X)
    (via : d ∣ max (a (n+4)) (a (n+3)))
    (gap : ∀ i ≤ k, a i < X → a i ≤ d*r)
    (only : ∀ i, n+5 < i → i ≤ k → r ∣ a i → a i < d*r → a i = r) :
    False := by
  have before : n+5 < k := by
    by_contra! h
    rw [show k=n+5 by omega] at high
    omega
  have step (i : ℕ) (next : n+5 < i+3) (prev : i+3 ≤ k)
      (div : d ∣ max (a (i+2)) (a (i+1))) : a (i+3) < d*r := by
    have bound : a (i+3) ≤ a (k+1) := by
      exact candidate pd (a_pos _ (by omega)) (later_fresh (by omega)) div (target.symm ▸ dx)
    have ne := a_ne (i+3) (k+1) (by omega) (by omega)
    have lc := gap (i+3) prev (by omega)
    have diff := a_ne (n+5) (i+3) (by omega) next
    omega
  have back (i : ℕ) (next : n+5 < i+3) (prev : i+3 ≤ k)
      (eq : max (a (i+2)) (a (i+1)) = d*r) : a (i+3) = r := by
    have div : d ∣ max (a (i+2)) (a (i+1)) := by rw [eq]; exact dvd_mul_right _ _
    have lt := step i next prev div
    exact only _ next prev (small_again pd pr via hit next eq lt) lt
  rcases lt_or_ge (a (n+5)) (a (n+4)) with down|up
  · have last : a (n+3) ≤ a (n+4) := by
      by_contra! h
      exact down.not_gt (rebound (n+2) h)
    rw [max_eq_left last] at via
    have lt := step (n+3) (by omega) (by omega) (by rw [max_eq_right down.le];exact via)
    have lr : a (n+5) < a (n+6) := rebound (n+3) down
    change a (n+6) < d*r at lt
    omega
  · have a1 : a (n+6) = r :=
      back (n+3) (by omega) (by omega) ((max_eq_left up).trans hit)
    have lr : r < d*r := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pd.one_lt pr.pos
    have pre : n+6 < k := by
      by_contra! h
      rw [show k=n+6 by omega] at high
      omega
    have a2 : a (n+7) = r := back (n+4) (by omega) (by omega)
      ((max_eq_right (by omega : a (n+6) ≤ a (n+5))).trans hit)
    exact a_ne (n+6) (n+7) (by omega) (by omega) (a1.trans a2.symm)

lemma via_small {n d r : ℕ} (pd : d.Prime) (pr : r.Prime) (sd : d ≤ 3)
    (hit : a (n+5) = d*r)
    (tall : ∀ i < n+5, a i < d*r+r)
    (no2 : max (a (n+4)) (a (n+3)) ≠ 2*r) :
    d ∣ max (a (n+4)) (a (n+3)) := by
  obtain ⟨t,pt,par,out,_⟩ := shared (n+2)
  change t ∣ max (a (n+4)) (a (n+3)) at par
  change t ∣ a (n+5) at out
  rw [hit] at out
  rcases pt.dvd_mul.mp out with hd|hr
  · rwa [((Nat.dvd_prime pd).mp hd).resolve_left pt.ne_one] at par
  rw [((Nat.dvd_prime pr).mp hr).resolve_left pt.ne_one] at par
  have ne := exclude_parent pr (dvd_mul_left r d) hit tall
  have lim : max (a (n+4)) (a (n+3)) < d*r := by
    rcases max_choice (a (n+4)) (a (n+3)) with e|e
    · rw [e] at par ⊢
      have diff := a_ne (n+4) (n+5) (by omega) (by omega)
      by_contra! ge
      exact (tall _ (by omega : n+4 < n+5)).not_ge
        (spaced (dvd_mul_left r d) par (by omega))
    · rw [e] at par ⊢
      have diff := a_ne (n+3) (n+5) (by omega) (by omega)
      by_contra! ge
      exact (tall _ (by omega : n+3 < n+5)).not_ge
        (spaced (dvd_mul_left r d) par (by omega))
  have pos : 0 < max (a (n+4)) (a (n+3)) := lt_of_lt_of_le (by decide : 0 < 2) (two_le_max (n+2))
  exact False.elim ((short_multiple pos par
    (lim.trans_le (Nat.mul_le_mul_right _ sd))).elim ne no2)

lemma before_large (i : ℕ) (hi : (range 5).sup a < a i) :
    ∃ n : ℕ, i=n+5 := by
  by_cases h : i < 5
  · exact False.elim (hi.not_ge (le_sup (f:=a) (mem_range.mpr h)))
  · exact ⟨i-5,by omega⟩

lemma double_absent {k X r w : ℕ} (pr : r.Prime)
    (target : a (k+1) = X) (high : X < a k)
    (size : X = 2*r+2) (middle : X=w+1) (dw : 2 ∣ X)
    (early : (range 5).sup a < 2*r)
    (top : ∀ i ≤ k, a i < 3*r) (avoid : ∀ i ≤ k, a i ≠ w) :
    ∀ i ≤ k, a i ≠ 2*r := by
  intro i hi e
  obtain ⟨n,rfl⟩ := before_large i (by omega)
  have diff : max (a (n+4)) (a (n+3)) ≠ 2*r := by
    have t := a_ne (n+4) (n+5) (by omega) (by omega)
    have u := a_ne (n+3) (n+5) (by omega) (by omega)
    omega
  have via := via_small Nat.prime_two pr (by decide) e
    (fun i h => by have := top i (by omega); omega) diff
  apply trap Nat.prime_two pr dw target high hi e (by omega) via
  · intro j hj _
    have := avoid j hj
    omega
  · intro j hj _ div lt
    exact (short_multiple (a_pos j (by omega)) div (by omega)).resolve_right (by omega)

/-- Even numbers 2s and X bound the two parts of this argument at
different scales. If 3s had parent 2s, a fresh even number below 3s
would obstruct the choice. Conversely 2s cannot itself be printed
after 3s while X is still missing. -/
lemma triple_absent {k X r s w : ℕ} (ps : s.Prime)
    (target : a (k+1) = X) (high : X < a k)
    (size : X = 3*s+3) (mid : X=w+1) (evenX : 2 ∣ X)
    (size2 : X=2*r+2) (dx : 3 ∣ X)
    (early : (range 5).sup a < 3*s) (large : 12 < s)
    (top : ∀ i ≤ k, a i < 4*s)
    (wmiss : ∀ i ≤ k, a i ≠ w)
    (rmiss : ∀ i ≤ k, a i ≠ 2*r)
    (bar : ∀ j, a j = 2*s → ∀ i < j, a i < X-4) :
    ∀ i ≤ k, a i ≠ 3*s := by
  intro i hi e
  obtain ⟨n,rfl⟩ := before_large i (by omega)
  have diff : max (a (n+4)) (a (n+3)) ≠ 2*s := by
    intro par
    have even : 2 ∣ X-4 := Nat.dvd_sub evenX (by decide)
    obtain ⟨j,hj,i,ij,eq⟩ := early_at even par (by omega) (by omega)
    exact (bar j hj i ij).ne eq
  have via := via_small Nat.prime_three ps (by decide) e
    (fun i h => by have := top i (by omega); omega) diff
  apply trap Nat.prime_three ps dx target high hi e (by omega) via
  · intro j hj _
    have := wmiss j hj
    have := rmiss j hj
    omega
  · intro j hj _ div lt
    refine (short_multiple (a_pos j (by omega)) div lt).resolve_right ?_
    intro two
    have h := bar j two _ hj
    omega

/-- A drop to X from a late reference has to use one of its factors.
The factors 2 and 3 are both blocked by the two unissued products,
p is absent from late references, and q would cost too much height. -/
lemma no_drop {n N p q X r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (late : N ≤ n+1)
    (hit : a (n+3) = X) (fact : X = 12*p*q)
    (d2 : X=2*r+2) (d3 : X=3*s+3)
    (top : ∀ i ≤ n+2, a i < X+q)
    (miss2 : ∀ i ≤ n+2, a i ≠ 2*r)
    (miss3 : ∀ i ≤ n+2, a i ≠ 3*s) : False := by
  have high : X < a (n+2) := by
    by_contra! h
    apply off (n+2) (by omega)
    rw [hit,max_eq_right h,fact]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have back : a (n+1) ≤ a (n+2) := by
    by_contra! h
    have := rebound n h
    omega
  have ng : ¬ p ∣ a (n+2) := by
    have hh := off (n+1) late
    change ¬ p ∣ max (a (n+1)) (a (n+2)) at hh
    rwa [max_eq_right back] at hh
  obtain ⟨t,pt,par,out,_⟩ := shared n
  have block (d v : ℕ) (e : t = d) (dvd : d ∣ v) (pos : 0 < v)
      (sm : v < X) (abs : ∀ i ≤ n+2, a i ≠ v) : False := by
    have fresh : v ∉ terms n := by
      intro mem
      obtain ⟨i,_,hi,eq⟩ := (mem_terms n v).mp mem
      exact abs i hi eq
    have b := candidate pt pos fresh par (e.symm ▸ dvd)
    omega
  have d : t ∣ a (n+2) := by rwa [max_eq_left back] at par
  rw [hit,fact] at out
  rcases pt.dvd_mul.mp out with a1|a2
  · rcases pt.dvd_mul.mp a1 with small|eq
    · have c : t = 2 ∨ t = 3 := by
        rw [show (12:ℕ)=2*(2*3) by decide] at small
        rcases pt.dvd_mul.mp small with u|u
        · exact .inl (((Nat.dvd_prime Nat.prime_two).mp u).resolve_left pt.ne_one)
        rcases pt.dvd_mul.mp u with u|u
        · exact .inl (((Nat.dvd_prime Nat.prime_two).mp u).resolve_left pt.ne_one)
        · exact .inr (((Nat.dvd_prime Nat.prime_three).mp u).resolve_left pt.ne_one)
      rcases c with e|e
      · exact block 2 _ e (dvd_mul_right _ r) (by omega) (by omega) miss2
      · exact block 3 _ e (dvd_mul_right _ s) (by omega) (by omega) miss3
    · exact ng ((((Nat.dvd_prime pp).mp eq).resolve_left pt.ne_one) ▸ d)
  · rw [((Nat.dvd_prime pq).mp a2).resolve_left pt.ne_one] at d
    have qx : q ∣ X := by rw [fact]; exact dvd_mul_left _ _
    exact (top _ le_rfl).not_ge (spaced qx d high)

/-- Turn a bound conditioned on an unused even number into a
pointwise bound on all terms before the index of that number. -/
lemma before_even {d u : ℕ}
    (bound : ∀ X ≥ u, 2 ∣ X → ∀ k : ℕ, X ∉ terms k →
      ∀ j ≤ k+2, d*a j ≤ (d+1)*X)
    {v i : ℕ} (even : 2 ∣ v) (big : 2 < v) (start : u ≤ v) (hit : a i=v) :
    ∀ j < i, d*a j ≤ (d+1)*v := by
  have late : 3 ≤ i := by
    by_contra! h
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [a_zero] at hit; omega
    · rw [a_one] at hit; omega
    · rw [a_two] at hit; omega
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  intro j hj
  apply bound v start even k _ j (by omega)
  rw [←hit]
  exact later_fresh (by omega)

lemma even_event {d u : ℕ} (hd : 0 < d)
    (bound : ∀ X ≥ u, 2 ∣ X → ∀ k : ℕ, X ∉ terms k →
      ∀ j ≤ k+2, d*a j ≤ (d+1)*X)
    {v : ℕ} (even : 2 ∣ v) (start : u ≤ v) :
    ∃ i, 1 ≤ i ∧ a i=v := by
  obtain ⟨m,hm⟩ := a_large ((d+1)*v)
  by_cases occurs : v ∈ terms m
  · obtain ⟨i,hi,_,e⟩ := (mem_terms m v).mp occurs
    exact ⟨i,hi,e⟩
  exact False.elim ((hm m le_rfl).not_ge
    ((Nat.le_mul_of_pos_left _ hd).trans (bound v start even m occurs m (by omega))))

lemma checkpoints {n N p q X r s w : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pw : w.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (late : N ≤ n+1)
    (hit : a (n+3) = X) (fact : X = 12*p*q)
    (d2 : X=2*r+2) (d3 : X=3*s+3) (d1 : X=w+1)
    (big : 12 < s) (early : (range 5).sup a < 3*s)
    (top : ∀ i ≤ n+2, a i < X+q)
    (bar : ∀ j, a j = 2*s → ∀ i < j, a i < X-4) : False := by
  have lim : 12*q ≤ X := by
    rw [fact]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pp.pos)
  have even : 2 ∣ X := by omega
  have threes : 3 ∣ X := by omega
  have avoid : ∀ i ≤ n+2, a i ≠ w := by
    intro i hi e
    have pos : 1 ≤ i := by
      by_contra! h
      rw [show i=0 by omega,a_zero] at e
      omega
    obtain ⟨j,hj,lo⟩ := prior_prime pw (by omega) pos e
    have := top j (by omega)
    omega
  have high : X < a (n+2) := by
    by_contra! h
    apply off (n+2) (by omega)
    rw [hit,max_eq_right h,fact]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have two := double_absent pr hit high d2 d1 even (by omega)
    (fun i hi => by have := top i hi; omega) avoid
  have three := triple_absent ps hit high d3 d1 even d2 threes early big
    (fun i hi => by have := top i hi; omega) avoid two bar
  exact no_drop pp pq off late hit fact d2 d3 top two three

/-- Failure of recurrence for p rules out all sufficiently large
prime quadruples of the indicated form, provided the even frontier
tracks the record. -/
theorem quadruple {p N : ℕ} (pp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1)))
    (guarded : ∀ d : ℕ, 0 < d → ∃ u : ℕ, ∀ X ≥ u, 2 ∣ X →
       ∀ k : ℕ, X ∉ terms k → ∀ i ≤ k+2, d*a i ≤ (d+1)*X) :
    ∃ Q, ∀ q ≥ Q, q.Prime → (6*p*q-1).Prime →
      (4*p*q-1).Prime → ¬ (12*p*q-1).Prime := by
  have pos := pp.pos
  obtain ⟨u,bound⟩ := guarded (24*p) (by positivity)
  obtain ⟨v,second⟩ := guarded 4 (by decide)
  let L := (range (N+6)).sup a
  refine ⟨L+u+v+50,?_⟩
  intro q hq pq pr ps pw
  let X := 12*p*q
  let r := 6*p*q-1
  let s := 4*p*q-1
  let w := X-1
  have pqlo : q ≤ p*q := Nat.le_mul_of_pos_left q pos
  have d2 : X=2*r+2 := by unfold X r; rw [mul_assoc,mul_assoc]; omega
  have d3 : X=3*s+3 := by unfold X s; rw [mul_assoc,mul_assoc]; omega
  have big : 12*q ≤ X := by unfold X; rw [mul_assoc]; omega
  have d1 : X=w+1 := by unfold w; omega
  have even : 2 ∣ X := by omega
  obtain ⟨i,_,hit⟩ := even_event (d:=24*p) (by positivity) bound even (by omega)
  have late : N+6 ≤ i := by
    by_contra! h
    have el : a i ≤ L := le_sup (f:=a) (mem_range.mpr h)
    omega
  obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
  have early : (range 5).sup a ≤ L := by
    apply Finset.sup_le
    intro j hj
    have := mem_range.mp hj
    exact le_sup (f:=a) (mem_range.mpr (by omega))
  have top (j : ℕ) (hj : j ≤ n+2) : a j < X+q := by
    have ineq := before_even bound even (by omega) (by omega) hit j (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a:=24*p)
    have step : 24*p*(X+q) = 24*p*X+2*X := by unfold X; ring
    rw [step]
    rw [add_mul,one_mul] at ineq
    omega
  have scl : 4*q ≤ s+1 := by
    unfold s
    rw [mul_assoc]
    omega
  have bar (j : ℕ) (hj : a j=2*s) (i : ℕ) (ij : i < j) : a i < X-4 := by
    have := before_even second (dvd_mul_right 2 s) (by omega) (by omega) hj i ij
    omega
  exact checkpoints (r:=r) (s:=s) (w:=w) pp pq pr ps pw off
    (by omega) hit rfl d2 d3 d1 (by omega) (by omega) top bar

/-- Every odd prime occurs in arbitrarily late controlling maxima
if its four linear forms are simultaneously prime at unbounded inputs. -/
theorem odd_references {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (patterns : ∀ Q : ℕ, ∃ q ≥ Q, q.Prime ∧ (6*p*q-1).Prime ∧
      (4*p*q-1).Prime ∧ (12*p*q-1).Prime) :
    ∀ N : ℕ, ∃ i ≥ N, p ∣ max (a i) (a (i+1)) := by
  intro N
  by_contra! off
  obtain ⟨Q,fail⟩ := quadruple hp off (even_guard hp odd off)
  obtain ⟨q,hq,pq,pr,ps,pw⟩ := patterns Q
  exact fail q hq pq pr ps pw

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.H1.R2.lean#L686-L692 (via LTS Wiki)
lemma small_factor {p x : ℕ} (_hp : p.Prime) (hd : p ∣ x) (hpos : 0 < x) (hne : x ≠ p) :
    2*p ≤ x := by
  obtain ⟨k,rfl⟩ := hd
  have hh : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  simpa [two_mul,mul_comm] using Nat.mul_le_mul_left p hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.H1.R2.lean#L696-L708 (via LTS Wiki)
lemma rising_prime {n p : ℕ} (hp : p.Prime) (he : a (n+3)=p)
    (rise : a (n+2) ≤ p) (fresh : 2*p ∉ terms (n+1)) : a (n+4)=2*p := by
  have hc : (max (a (n+3)) (a (n+2)))=p := by
    rw [he,max_eq_left rise]
  have upper := candidate (n:=n+1) hp (show 0 < 2*p by have := hp.pos; omega) fresh
    (show p ∣ (max (a (n+3)) (a (n+2))) by rw [hc]) (dvd_mul_left p 2)
  obtain ⟨q,hq,hd,hv,_⟩ := shared (n+1)
  rw [hc] at hd
  rcases (Nat.dvd_prime hp).mp hd with hbad|hqp
  · exact (hq.ne_one hbad).elim
  · subst q
    exact le_antisymm upper (small_factor hp hv (a_pos _ (by omega)) (fun ht =>
      a_ne (n+3) (n+4) (by omega) (by omega) (he.trans ht.symm)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.H1.R2.lean#L787-L810 (via LTS Wiki)
lemma no_early_double {N n p : ℕ} (hp : p.Prime) (he : a (n+4)=p)
    (large : (Finset.range (N+5)).sup a < p)
    (odd : ∀ k ≥ N, ¬ 2 ∣ (max (a (k+2)) (a (k+1)))) : 2*p ∉ terms (n+2) := by
  intro hh
  obtain ⟨j,hj,hb,hv⟩ := (mem_terms _ _).mp hh
  have far : N+5 ≤ j := by
    by_contra! h
    have bound := Finset.le_sup (s:=Finset.range (N+5)) (f:=a) (Finset.mem_range.mpr h)
    rw [hv] at bound
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  obtain ⟨q,hq,hqc,hqv,i,hi,hik,hiv⟩ := shared k
  rw [hv] at hqv
  rcases hq.dvd_mul.mp hqv with htwo|hprime
  · have eq := ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_left hq.ne_one
    exact odd k (by omega) (eq ▸ hqc)
  · have eq := ((Nat.dvd_prime hp).mp hprime).resolve_left hq.ne_one
    have same := a_injective ((hiv.trans eq).trans he.symm)
    have pos := hp.pos
    by_cases hj' : k+3=n+4
    · have both := (congrArg a hj').symm.trans hv
      rw [he] at both
      omega
    · omega

-- The crossing assignment is due to Valdemar1703, with Gemini 4 Neon.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/277094
lemma factor_at_step (n : ℕ) : ∃ p, p.Prime ∧ p ∣ a (n+2) ∧
    p ∣ max (a (n+2)) (a (n+1)) := by
  by_cases h : a (n+1) ≤ a (n+2)
  · obtain ⟨p,hp,hd,_⟩ := shared n
    rw [max_eq_left h] at hd ⊢
    exact ⟨p,hp,hd,hd⟩
  push Not at h
  cases n with
  | zero => simp [a_one, a_two] at h
  | succ n =>
    have h₀ : a (n+1) ≤ a (n+2) := by
      by_contra! h'
      exact h.not_gt (rebound n h')
    obtain ⟨p,hp,hd,he,_⟩ := shared n
    rw [max_eq_left h₀] at hd
    rw [max_eq_right h.le]
    exact ⟨p,hp,he,hd⟩

/-- A descent across X at positions k,k+1 is assigned a prime from the
last low term before the next upcrossing. By greedy minimality, no term
at or after that upcrossing can be a multiple of this prime below X. -/
lemma exit_exists {X k : ℕ} (hk : 2 ≤ k) (hin : a (k+1) ≤ X) :
    ∃ p ∈ Nat.primesLE X, ∃ t, k < t ∧ (∀ j, k < j → j ≤ t → a j ≤ X) ∧
      p ∣ a t ∧ ∀ j, t < j → a j ≤ X → ¬ p ∣ a j := by
  have hex : ∃ j, k < j ∧ X < a j := by
    obtain ⟨N,hN⟩ := a_large X
    exact ⟨max (k+1) N,lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _),hN _ (le_max_right _ _)⟩
  let j := Nat.find hex
  have hj : k < j ∧ X < a j := Nat.find_spec hex
  have block : ∀ i, k < i → i < j → a i ≤ X := by
    intro i hi hij
    by_contra! h
    exact (Nat.find_min hex hij) ⟨hi,h⟩
  have hj' : k + 1 < j := by
    by_contra! hz
    have hh : j = k+1 := by omega
    rw [hh] at hj
    exact hj.2.not_ge hin
  obtain ⟨n,hn⟩ : ∃ n, j = n+3 := ⟨j-3,by omega⟩
  rw [hn] at hj hj' block
  obtain ⟨p,hp,hd,hr⟩ := factor_at_step n
  have hh := block (n+2) (by omega) (by omega)
  have hpx := (Nat.le_of_dvd (a_pos (n+2) (by omega)) hd).trans hh
  refine ⟨p, Nat.mem_primesLE.mpr ⟨hpx,hp⟩,n+2,by omega,?_,hd,?_⟩
  · intro i hi hii
    exact block i hi (by omega)
  · intro i hi hix hdiv
    exact hj.2.not_ge ((candidate hp (a_pos i (by omega)) (later_fresh hi) hr hdiv).trans hix)

/-- When there are no late even references, every sufficiently large
prime and every sufficiently large even label is a strict local minimum. -/
lemma last_drops {N : ℕ}
    (odd : ∀ k ≥ N, ¬ 2 ∣ max (a k) (a (k+1))) :
    ∃ B, ∀ i, B < a i → 2 ∣ a i ∨ (a i).Prime →
      4 ≤ i ∧ a i < a (i-1) := by
  have alt (k : ℕ) (hk : N ≤ k) : ¬ 2 ∣ max (a (k+2)) (a (k+1)) := by
    rw [max_comm]
    exact odd (k+1) (by omega)
  refine ⟨(range (N+5)).sup a,?_⟩
  intro i hi h
  have far : N+5 ≤ i := by
    by_contra! l
    exact hi.not_ge (le_sup (f:=a) (mem_range.mpr l))
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  refine ⟨by omega,?_⟩
  change a (n+4) < a (n+3)
  by_contra! rise
  rcases h with he|hp
  · apply alt (n+2) (by omega)
    change 2 ∣ max (a (n+4)) (a (n+3))
    rwa [max_eq_left rise]
  · have fresh := no_early_double hp rfl hi alt
    have eq : a (n+5) = 2*a (n+4) := rising_prime (n:=n+1) hp rfl rise fresh
    apply odd (n+4) (by omega)
    change 2 ∣ max (a (n+4)) (a (n+5))
    rw [eq,max_eq_right (by omega)]
    exact dvd_mul_right _ _

/-- A set of valleys can have one predecessor of its own per value.
Predecessors above the cutoff are accounted for by distinct exit primes. -/
lemma valley_limit {X : ℕ} (S : Finset ℕ) (small : S ⊆ Icc 1 X)
    (pred : ℕ → ℕ)
    (pair : ∀ x ∈ S, 2 ≤ pred x ∧ a (pred x + 1) = x ∧ a (pred x) ∉ S) :
    2*S.card ≤ X + X.primeCounting := by
  let close (x : ℕ) := a (pred x) ≤ X
  let inst : DecidablePred close := fun x => by unfold close; infer_instance
  let near := S.filter close
  let far := S.filter fun x => ¬ close x
  have inj {v w : ℕ} (hv : v ∈ S) (hw : w ∈ S) (e : pred v = pred w) : v=w := by
    rw [← (pair v hv).2.1, ← (pair w hw).2.1,e]
  have low : near.card ≤ (Icc 1 X \ S).card := by
    apply card_le_card_of_injOn (fun x => a (pred x))
    · intro x hx
      obtain ⟨hs,lim⟩ := mem_filter.mp hx
      obtain ⟨p,_,out⟩ := pair x hs
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨a_pos _ (by omega),lim⟩,out⟩
    · intro x hx y hy e
      exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (a_injective e)
  have signal (x : ℕ) (hx : x ∈ far) :
      ∃ p ∈ Nat.primesLE X, ∃ t, pred x < t ∧ (∀ j, pred x < j → j ≤ t → a j ≤ X) ∧
        p ∣ a t ∧ ∀ j, t < j → a j ≤ X → ¬ p ∣ a j := by
    have mem := (mem_filter.mp hx).1
    apply exit_exists (pair x mem).1
    rw [(pair x mem).2.1]
    exact (mem_Icc.mp (small mem)).2
  let f (x : ℕ) := if hx : x ∈ far then (signal x hx).choose else 0
  have sig (x : ℕ) (hx : x ∈ far) :
      f x ∈ Nat.primesLE X ∧ ∃ t, pred x < t ∧ (∀ j, pred x < j → j ≤ t → a j ≤ X) ∧
        f x ∣ a t ∧ ∀ j, t < j → a j ≤ X → ¬ f x ∣ a j := by
    dsimp only [f]
    rw [dif_pos hx]
    exact (signal x hx).choose_spec
  have diff (v w : ℕ) (hv : v ∈ far) (hw : w ∈ far) (lt : pred v < pred w) :
      f v ≠ f w := by
    obtain ⟨_,i,_,lo,_,spent⟩ := sig v hv
    obtain ⟨_,j,hj,l,d,_⟩ := sig w hw
    have high : ¬ a (pred w) ≤ X := (mem_filter.mp hw).2
    have before : i < pred w := lt_of_not_ge fun h => high (lo _ lt h)
    exact fun e => spent j (before.trans hj) (l j hj le_rfl) (e.symm ▸ d)
  have high : far.card ≤ (Nat.primesLE X).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (sig x hx).1
    · intro x hx y hy e
      rcases lt_trichotomy (pred x) (pred y) with l|eq|l
      · exact False.elim (diff x y hx hy l e)
      · exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq
      · exact False.elim (diff y x hy hx l e.symm)
  have total : near.card+far.card = S.card := card_filter_add_card_filter_not (s:=S) close
  have size := card_le_card small
  rw [card_sdiff_of_subset small,Nat.card_Icc] at low
  rw [Nat.card_Icc] at size
  rw [Nat.primesLE_card_eq_primeCounting] at high
  omega

/-- Every missing label with all odd prime rows recurrent is a square
or twice a square, since it must be a power of two. -/
lemma absent_shape
    (recurs : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ N : ℕ, ∃ i ≥ N, p ∣ max (a i) (a (i+1)))
    {t m : ℕ} (pos : 1 ≤ m) (bound : m ≤ 4*(t*t))
    (missing : ¬∃ i, 1 ≤ i ∧ a i=m) :
    ∃ j ≤ 2*t, m = j*j ∨ m = 2*(j*j) := by
  have uniq : ∀ {d : ℕ}, d.Prime → d ∣ m → d=2 := by
    intro d hd dm
    by_contra ne
    obtain ⟨k,e⟩ := dm
    have pk : 0 < k := Nat.pos_of_ne_zero (fun z => by simp [z] at e;omega)
    obtain ⟨i,hi,hit⟩ := all_multiples d hd (recurs d hd ne) k pk
    exact missing ⟨i,hi,hit.trans e.symm⟩
  have power := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m ≠ 0) uniq
  let e := m.primeFactorsList.length
  let j : ℕ := 2^(e/2)
  have shape : m=j*j ∨ m=2*(j*j) := by
    change m=2^e at power
    dsimp only [j]
    rcases (show e=e/2+e/2 ∨ e=1+(e/2+e/2) by omega) with h|h
    · left
      rw [power,←pow_add,← h]
    · right
      rw [power,←pow_add,← Nat.pow_one 2,← pow_add, ←h]
  refine ⟨j,?_,shape⟩
  by_contra! bad
  have h := Nat.mul_self_lt_mul_self bad
  nlinarith only [h, bound, show j*j ≤ m by omega]

lemma many_marked (X : ℕ) :
    X/2 + X.primeCounting ≤
      ((Icc 1 X).filter fun v => 2 ∣ v ∨ v.Prime).card + 1 := by
  let E := (Icc 1 (X/2)).image (fun i : ℕ => 2*i)
  let P := Nat.primesLE X
  have size : E.card = X/2 := by
    dsimp only [E]
    rw [card_image_of_injective _ (fun i j h => by omega),Nat.card_Icc]
    omega
  have sub : E ∪ P ⊆ (Icc 1 X).filter fun v => 2 ∣ v ∨ v.Prime := by
    intro v mem
    rcases mem_union.mp mem with e|p
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      have := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),Or.inl (dvd_mul_right _ _)⟩
    · obtain ⟨lo,pr⟩ := Nat.mem_primesLE.mp p
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,lo⟩,Or.inr pr⟩
  have shared : E ∩ P ⊆ {2} := by
    intro v hv
    obtain ⟨e,p⟩ := mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_singleton.mpr (((Nat.dvd_prime (Nat.mem_primesLE.mp p).2).mp
      (dvd_mul_right 2 i)).resolve_left (by decide)).symm
  have h := card_union_add_card_inter E P
  have ht : P.card = X.primeCounting := Nat.primesLE_card_eq_primeCounting _
  have ct := card_le_card shared
  rw [card_singleton] at ct
  have := card_le_card sub
  omega

-- Reuses our prime-counting argument in PR 295649.
/-- The classical Chebyshev bound easily precludes O(√x) prime counting. -/
theorem large_count (C : ℕ) : ∃ t : ℕ, C*t < Nat.primeCounting (4*(t*t)) := by
  let u := 100*(C+1)
  let y := 4*(u*u*(u*u))
  refine ⟨u*u,lt_of_not_ge ?_⟩
  change ¬ y.primeCounting ≤ C*(u*u)
  intro h
  have hu : (u:ℝ) = 100*((C:ℝ)+1) := by simp [u]
  have hu1 : (1:ℝ) ≤ u := by linarith [Nat.cast_nonneg (α:=ℝ) C]
  have hy : (y:ℝ) = 4*(u:ℝ)^4 := by simp only [y,Nat.cast_mul,Nat.cast_ofNat];ring
  have hy1 : (1:ℝ) ≤ y := by rw [hy];linarith [one_le_pow₀ (n:=4) hu1]
  have hl : Real.log ((y:ℝ)+1) ≤ 12*u := by
    have hl1 : (y:ℝ)+1 ≤ (3*(u:ℝ))^4 := by rw [hy];nlinarith only [one_le_pow₀ (n:=4) hu1]
    have hl2 := Real.log_le_log (by linarith : 0 < (y:ℝ)+1) hl1
    rw [Real.log_pow] at hl2
    norm_num at hl2
    linarith [Real.log_le_sub_one_of_pos (show 0 < 3*(u:ℝ) by linarith)]
  have ht : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have hf : (y:ℝ)*(1/2) ≤ ((C:ℝ)*(u*u)+1)*(12*u) := calc
    _ ≤ (y:ℝ)*Real.log 2 := by gcongr
    _ ≤ y.primeCounting * Real.log y + Real.log (y+1) :=
      sub_le_iff_le_add.mp ((Chebyshev.psi_ge y).trans (Chebyshev.psi_le_primeCounting_mul_log y))
    _ ≤ (C:ℝ)*(u*u)*(12*u) + 12*u := by
      have hn : (y.primeCounting:ℝ) ≤ (C:ℝ)*(u*u) := by exact_mod_cast h
      have hl' : Real.log y ≤ 12*u :=
        (Real.log_le_log (by linarith : (0:ℝ)<y) (by linarith : (y:ℝ) ≤ y+1)).trans hl
      exact add_le_add (mul_le_mul hn hl' (Real.log_nonneg hy1) (by positivity)) hl
    _ = _ := by ring
  have hc : ((C:ℝ)*(u*u)+1)*(12*u) ≤ ((C:ℝ)+1)*(u:ℝ)^2*(12*u) := by
    gcongr
    nlinarith only [one_le_pow₀ (n:=2) hu1]
  have hk : (0:ℝ) < (u:ℝ)^4 := by positivity
  have hh : ((C:ℝ)+1)*(u:ℝ)^2*(12*u) = (12/100)*(u:ℝ)^4 := by
    rw [show (C:ℝ)+1 = u/100 by linarith]
    ring
  rw [hy] at hf
  linarith only [hf,hc,hh,hk]

/-- Once all odd prime rows recur, the even row follows by counting
isolated valleys. In place of partial summation over the missing labels,
it now suffices to discard the squares and the doubles of squares. -/
theorem even_of_odd
    (recurs : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ N : ℕ, ∃ i ≥ N, p ∣ max (a i) (a (i+1))) :
    ∀ N : ℕ, ∃ i ≥ N, 2 ∣ max (a i) (a (i+1)) := by
  intro N
  by_contra! off
  obtain ⟨B,drop⟩ := last_drops off
  obtain ⟨t,large⟩ := large_count (2*B+16)
  have tp : 0 < t := by
    by_contra! h
    have e : t=0 := by omega
    rw [e] at large
    norm_num at large
  let X := 4*(t*t)
  let D := (Icc 1 X).filter fun v => 2 ∣ v ∨ v.Prime
  let V := (Icc 1 B) ∪ (range (2*t+1)).image (fun j : ℕ => j*j) ∪
    (range (2*t+1)).image (fun j : ℕ => 2*(j*j))
  let S := D \ V
  have excluded : V.card ≤ B+4*t+2 := by
    dsimp only [V]
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _)
    rw [Nat.card_Icc,card_range]
    omega
  have small : S ⊆ Icc 1 X := fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  let prev (v : ℕ) := Function.invFun a v - 1
  have pair (x : ℕ) (hx : x ∈ S) : 2 ≤ prev x ∧ a (prev x + 1)=x ∧ a (prev x) ∉ S := by
    obtain ⟨inD,notV⟩ := mem_sdiff.mp hx
    obtain ⟨lo,mark⟩ := mem_filter.mp inD
    obtain ⟨pos,le⟩ := mem_Icc.mp lo
    have bx : B < x := by
      by_contra! b
      exact notV (mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨pos,b⟩)))
    have seen : ∃ i, 1 ≤ i ∧ a i=x := by
      by_contra miss
      obtain ⟨j,hj,eq⟩ := absent_shape recurs pos le miss
      apply notV
      have hm := mem_range.mpr (show j < 2*t+1 by omega)
      rcases eq with e|e
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,hm,e.symm⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨j,hm,e.symm⟩)
    obtain ⟨i,_,rfl⟩ := seen
    obtain ⟨fi,lt⟩ := drop i bx mark
    obtain ⟨m,rfl⟩ : ∃ m, i=m+3 := ⟨i-3,by omega⟩
    have ep : prev (a (m+3)) = m+2 := by
      unfold prev
      rw [Function.leftInverse_invFun a_injective]; omega
    rw [ep]
    refine ⟨by omega,rfl,?_⟩
    intro inside
    have hd := (drop (m+2) (by change a (m+3) < a (m+2) at lt; omega)
      (mem_filter.mp (mem_sdiff.mp inside).1).2).2
    exact (rebound m hd).not_gt lt
  have val := valley_limit S small prev pair
  have many : X/2+X.primeCounting ≤ D.card+1 := many_marked X
  have rem : D.card ≤ S.card+V.card := card_le_card_sdiff_add_card (s:=D) (t:=V)
  have lx : (2*B+16)*t < X.primeCounting := large
  have div : 2 ∣ X := by unfold X; omega
  have := Nat.le_mul_of_pos_right B tp
  rw [Nat.add_mul, Nat.mul_assoc] at lx
  omega

/-- For 3 the second small row cannot be used at all. It therefore
suffices to have primes q, 6q−1 and 12q−1 at arbitrarily large scales. -/
theorem three_references
    (pattern : ∀ Q : ℕ, ∃ q ≥ Q, q.Prime ∧ (6*q-1).Prime ∧ (12*q-1).Prime) :
    ∀ N : ℕ, ∃ i ≥ N, 3 ∣ max (a i) (a (i+1)) := by
  intro N
  by_contra! off
  obtain ⟨u,bound⟩ := even_guard Nat.prime_three (by decide) off 24 (by decide)
  let L := (range (N+6)).sup a
  obtain ⟨q,hq,pq,pr,pw⟩ := pattern (L+u+20)
  let X := 12*q
  let r := 6*q-1
  let w := X-1
  have even : 2 ∣ X := by unfold X; omega
  obtain ⟨i,_,hit⟩ := even_event (by decide : 0 < 24) bound even (by unfold X;omega)
  have late : N+6 ≤ i := by
    by_contra! h
    have el : a i ≤ L := le_sup (f:=a) (mem_range.mpr h)
    unfold X at hit
    omega
  obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
  have early : (range 5).sup a ≤ L := by
    apply Finset.sup_le
    intro j hj
    have := mem_range.mp hj
    exact le_sup (f:=a) (mem_range.mpr (by omega))
  have d2 : X=2*r+2 := by unfold X r; omega
  have d1 : X=w+1 := by unfold w X; omega
  have expn : X=12*q := rfl
  have top (j : ℕ) (hj : j ≤ n+2) : a j < X+q := by
    have := before_even bound even (by omega) (by omega) hit j (by omega)
    omega
  have avoid : ∀ i ≤ n+2, a i ≠ w := by
    intro i hi e
    have pos : 1 ≤ i := by
      by_contra! h
      rw [show i=0 by omega,a_zero] at e
      omega
    obtain ⟨j,hj,lo⟩ := prior_prime pw (by omega) pos e
    have := top j (by omega)
    omega
  have high : X < a (n+2) := by
    by_contra! h
    apply off (n+2) (by omega)
    rw [hit,max_eq_right h]
    omega
  have absent := double_absent (r:=r) pr hit high d2 d1 even (by omega)
    (fun i hi => by have := top i hi; omega) avoid
  obtain ⟨t,pt,par,out,_⟩ := shared n
  rw [hit,expn] at out
  have back : a (n+1) ≤ a (n+2) := by
    by_contra! d
    have := rebound n d
    omega
  have v := par
  rw [max_eq_left back] at v
  rcases pt.dvd_mul.mp out with a1|a2
  · have small : t = 2 ∨ t = 3 := by
      rw [show (12:ℕ)=4*3 by decide] at a1
      rcases pt.dvd_mul.mp a1 with d|d
      · rw [show (4:ℕ)=2^2 by decide] at d
        exact .inl (((Nat.dvd_prime Nat.prime_two).mp (pt.dvd_of_dvd_pow d)).resolve_left pt.ne_one)
      exact .inr (((Nat.dvd_prime Nat.prime_three).mp d).resolve_left pt.ne_one)
    rcases small with rfl|rfl
    · have fresh : 2*r ∉ terms n := by
        intro h
        obtain ⟨j,_,hj,e⟩ := (mem_terms _ _).mp h
        exact absent j hj e
      have := candidate pt (by omega : 0 < 2*r) fresh par (dvd_mul_right _ _)
      omega
    · apply off (n+1) (by omega)
      rw [max_eq_right back]
      exact v
  · rw [((Nat.dvd_prime pq).mp a2).resolve_left pt.ne_one] at v
    exact (top _ le_rfl).not_ge (spaced (dvd_mul_left q 12) v high)

end Recur

open Recur

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352976.main := by
  intro trip quad
  have oddRows (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
      ∀ N : ℕ, ∃ i ≥ N, p ∣ max (a i) (a (i+1)) := by
    by_cases h : p = 3
    · subst p
      exact three_references trip
    exact odd_references hp odd (quad p hp (by have := hp.two_le; omega))
  have hP (p : ℕ) (hp : p.Prime) :
      ∀ N : ℕ, ∃ i ≥ N, p ∣ max (a i) (a (i+1)) := by
    by_cases h : p=2
    · subst p
      exact even_of_odd oddRows
    exact oddRows p hp h
  -- The final surjectivity argument is adapted from the original split.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/1793c063a0ec25f0d0036f7506b61e2cce50dffb/reductions/oeis-a352976.R1.lean#L326-L344 (via LTS Wiki)
  refine ⟨fun n hn => a_pos n hn, a_injective.injOn, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  rcases Nat.eq_or_lt_of_le hm' with h | h
  · exact ⟨1, le_refl 1, by rw [a_one, h]⟩
  · have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    obtain ⟨c, hc⟩ := Nat.minFac_dvd m
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc; omega
      · exact h0
    obtain ⟨i, hi, hai⟩ := all_multiples _ hp (hP _ hp) c hcpos
    exact ⟨i, hi, by rw [hai, ← hc]⟩

end OMA.R_oeis_a352976_R2
