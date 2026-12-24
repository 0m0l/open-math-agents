import OMAStatements.S_oeis_a300059

/-!
# Forced prime exponents in long runs of A300059
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a300059_R1

open OMA.S_oeis_a300059 (sig InA300059 HasRun)

private lemma expIn (a w : ℕ) : a+1 ∈ sig (2^(a+1)*(2*w+1)) := by
  let n := 2^(a+1)*(2*w+1)
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by positivity) (by omega))
  have hD : 2 ∣ n := by
    dsimp [n]
    rw [pow_succ]
    exact ⟨2^a*(2*w+1), by ring⟩
  have he : n.factorization 2 = a+1 := by
    dsimp [n]
    rw [Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (by omega : 2*w+1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*w+1), add_zero]
  rw [show sig n = n.primeFactors.val.map (fun p => n.factorization p) by rfl]
  apply Multiset.mem_map.mpr
  exact ⟨2, Finset.mem_def.mp (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hD, hn⟩), he⟩

/-- The even signature contains every exponent for which the run is long enough
to meet a full residue period on its even sites. -/
lemma forced {m k : ℕ} (hr : ∀ i : ℕ, i < m → InA300059 (k+i))
    (a : ℕ) (hl : 2 * 2^(a+1) ≤ m+2) :
    a+1 ∈ sig (k + k%2) := by
  let x := k+k%2
  let s := x/2
  let u : ℕ := 2^a
  let L := 2*u
  have hp : 0 < u := by dsimp [u]; positivity
  have hx : x = 2*s := by dsimp [s,x]; omega
  have hL : L = 2^(a+1) := by dsimp [L,u]; rw [pow_succ]; omega
  have hlen : 2*L ≤ m+2 := hL.symm ▸ hl
  have chain : ∀ j : ℕ, j<L → sig x = sig (x+2*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        have hb : k%2 + 2*j < m := by omega
        have hs := (hr (k%2+2*j) hb).1.2
        have e1 : k + (k%2 + 2*j) = x+2*j := by dsimp [x]; omega
        have e2 : k + (k%2 + 2*j) + 2 = x+2*(j+1) := by dsimp [x]; omega
        rw [e2, e1] at hs
        exact (ih (by omega)).trans hs
  have lift : ∃ j w : ℕ, j<L ∧ s+j = u+L*w := by
    have hLp : 0 < L := by dsimp [L]; omega
    have hrL : s%L < L := Nat.mod_lt s hLp
    have hbase := Nat.mod_add_div s L
    by_cases h : s%L ≤ u
    · refine ⟨u-s%L, s/L, ?_, ?_⟩
      · dsimp [L] at *; omega
      · omega
    · refine ⟨L+u-s%L, s/L+1, ?_, ?_⟩
      · omega
      · rw [Nat.mul_add, Nat.mul_one]
        omega
  obtain ⟨j,w,hj,hs⟩ := lift
  have hnode : x+2*j = 2^(a+1)*(2*w+1) := by
    calc
      _ = 2*(s+j) := by rw [hx]; ring
      _ = 2*(u+L*w) := by rw [hs]
      _ = _ := by rw [← hL]; dsimp [L]; ring
  rw [chain j hj, hnode]
  exact expIn a w

private lemma sigOfList {n : ℕ} (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) (h : l.prod = n) :
    sig n = l.toFinset.val.map (fun p => l.count p) := by
  have hperm := Nat.primeFactorsList_unique h hp
  have hs : l.toFinset = n.primeFactors := by
    ext p
    simpa [← Nat.toFinset_factors] using (hperm.mem_iff (a := p)).symm.symm
  unfold sig
  rw [← hs]
  congr 1
  funext p
  rw [← Nat.primeFactorsList_count_eq]
  exact (List.perm_iff_count.mp hperm p).symm

private lemma row402677 : sig 402677 = ({1,1} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([11,36607] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402678 : sig 402678 = ({1,1,3} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([2,3,3,3,7457] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402679 : sig 402679 = ({1,1} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([17,23687] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402680 : sig 402680 = ({1,1,3} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([2,2,2,5,10067] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402681 : sig 402681 = ({1,1} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([3,134227] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402682 : sig 402682 = ({1,1,3} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([2,7,7,7,587] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma row402683 : sig 402683 = ({1,1} : Multiset ℕ) := by
  have hp : ∀ p ∈ ([139,2897] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    all_goals subst p <;> norm_num
  rw [sigOfList _ hp (by decide)]
  decide

private lemma four : HasRun 4 := by
  refine ⟨402677, ?_⟩
  intro i hi
  interval_cases i <;>
    unfold InA300059 OMA.S_oeis_a300059.InA279767 <;>
    norm_num [row402677, row402678, row402679, row402680, row402681, row402682, row402683]

/-- The remaining even run lengths; the source run must satisfy the signature constraint. -/
def H1 : Prop := ∀ m k : ℕ, 4 ≤ m → m%2=0 →
    (∀ i : ℕ, i < m → InA300059 (k+i)) →
    (∀ a : ℕ, 2*2^(a+1) ≤ m+2 → a+1 ∈ sig (k+k%2)) → HasRun (m+1)

/-- The remaining odd run lengths with the same signature constraint. -/
def H2 : Prop := ∀ m k : ℕ, 4 ≤ m → m%2=1 →
    (∀ i : ℕ, i < m → InA300059 (k+i)) →
    (∀ a : ℕ, 2*2^(a+1) ≤ m+2 → a+1 ∈ sig (k+k%2)) → HasRun (m+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300059.main := by
  intro h1 h2 m _ h
  by_cases hs : m < 4
  · obtain ⟨k,hk⟩ := four
    exact ⟨k,fun i hi => hk i (by omega)⟩
  obtain ⟨k,hk⟩ := h
  by_cases he : m%2=0
  · exact h1 m k (by omega) he hk (forced hk)
  · exact h2 m k (by omega) (by omega) hk (forced hk)

end OMA.R_oeis_a300059_R1
