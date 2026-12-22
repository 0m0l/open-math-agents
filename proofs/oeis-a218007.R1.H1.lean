import OMAReductions.R_oeis_a218007_R1

-- Credit: @ordinarybob.

/-!
Finite range of OEIS A218007. Each even integer from 8 through 3000 has
two distinct prime summands. A list of sixteen choices for the smaller
summand suffices. For an odd integer above 7, adjoin 1 to the pair for
the preceding even integer.
-/

namespace A218007Finite

private def candidates : List ℕ :=
  [3, 5, 37, 53, 61, 29, 13, 101, 79, 7, 23, 11, 19, 103, 31, 73]

private def passes (x : ℕ) : Bool :=
  (List.range' 2 53).all (fun d => decide (x = d ∨ x % d ≠ 0))

private theorem prime_of_passes {x : ℕ} (hx : 2 ≤ x) (top : x ≤ 3000)
    (test : passes x = true) : x.Prime := by
  by_contra composite
  have lo := (Nat.minFac_prime (n := x) (by omega)).two_le
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) composite
  have hi : x.minFac < 55 := by
    by_contra! large
    have lower := Nat.mul_le_mul large large
    rw [pow_two] at sq
    omega
  have strict := (Nat.not_prime_iff_minFac_lt hx).1 composite
  have hd : x.minFac ∈ List.range' 2 53 := List.mem_range'_1.mpr ⟨lo, by omega⟩
  have hdvd := of_decide_eq_true (List.all_eq_true.mp test x.minFac hd)
  rcases hdvd with eq | ne
  · omega
  · exact ne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

private def covered (k : ℕ) : Bool :=
  candidates.any fun p => decide (p < 8 + 2*k - p) && passes (8 + 2*k - p)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem coverage : (List.range 1497).all covered = true := by decide +kernel

private theorem pair_for (k : ℕ) (hk : k < 1497) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 8 + 2*k := by
  have h := List.all_eq_true.mp coverage k (List.mem_range.mpr hk)
  obtain ⟨p, hp, hgood⟩ := List.any_eq_true.mp h
  have allPrime : candidates.all (fun t => decide t.Prime) = true := by decide +kernel
  have prime := of_decide_eq_true (List.all_eq_true.mp allPrime p hp)
  obtain ⟨lt, valid⟩ : p < 8 + 2*k - p ∧ passes (8 + 2*k - p) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hgood
  have two := prime.two_le
  exact ⟨p, 8 + 2*k - p, prime, prime_of_passes (by omega) (by omega) valid, lt, by omega⟩

private theorem single (p : ℕ) (hp : p = 1 ∨ p.Prime) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = p := by
  exact ⟨{p}, by simp, by simp, by simpa using hp, by simp⟩

private theorem pair (a b : ℕ) (ha : a = 1 ∨ a.Prime) (hb : b.Prime) (ne : a ≠ b) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = a + b := by
  refine ⟨{a,b}, by simp [ne], by simp [ne], ?_, by simp [ne]⟩
  intro t h
  rcases (by simpa using h : t = a ∨ t = b) with rfl | rfl
  · exact ha
  · exact .inr hb

private theorem with_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = 1 + (p+q) := by
  have op := hp.ne_one.symm
  have oq := hq.ne_one.symm
  refine ⟨{1,p,q}, by simp [op,oq,pq], by simp [op,oq,pq], ?_, by simp [op,oq,pq]⟩
  intro t h
  rcases (by simpa using h : t = 1 ∨ t = p ∨ t = q) with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr hp
  · exact .inr hq

theorem finite_range : ∀ n : ℕ, 0 < n → n ≤ 3000 →
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  intro n pos top
  by_cases small : n ≤ 7
  · interval_cases n
    · exact single 1 (.inl rfl)
    · exact single 2 (.inr (by decide))
    · exact single 3 (.inr (by decide))
    · exact pair 1 3 (.inl rfl) (by decide) (by decide)
    · exact single 5 (.inr (by decide))
    · exact pair 1 5 (.inl rfl) (by decide) (by decide)
    · exact single 7 (.inr (by decide))
  · let k := (n-8)/2
    obtain ⟨p,q,hp,hq,lt,sum⟩ := pair_for k (by dsimp [k]; omega)
    have cases : n = p+q ∨ n = 1+(p+q) := by dsimp [k] at sum; omega
    rcases cases with eq | eq
    · rw [eq]
      exact pair p q (.inr hp) hq lt.ne
    · rw [eq]
      exact with_one p q hp hq lt.ne

end A218007Finite

theorem OMA.solution : OMA.R_oeis_a218007_R1.H1 := by
  exact A218007Finite.finite_range
