import OMAReductions.R_oeis_a374445_R1

/-!
# A374445. Multiplicities of prime supports

Use the support graph of NOELOO6 (reduction R1, PR #144182, notes
#628701 and #632688). The index j counts greedy steps starting at 1,
so the current label is a(j+1).

The first question allows a different support for each bound. The second
asks for a uniform bound on finite multiplicities. It only asks for one
more visit when the current support has already appeared often enough.
Together they give one recurrent support. Recurrence propagates backwards
through the finite prefix leading to it.
-/

namespace OMA.R_oeis_a374445_R1_H1_R1

open OMA.S_oeis_a374445 PrimorialWalk Nat Finset

/-- Some support occurs at least k times, for every k. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k ≤ ((range (n+1)).filter fun i =>
    ((terms i).headD 0).primeFactors = ((terms n).headD 0).primeFactors).card

/-- Once any support has occurred K times, it must occur again. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    K ≤ ((range (n+1)).filter fun i =>
      ((terms i).headD 0).primeFactors = ((terms n).headD 0).primeFactors).card →
    ∃ m > n, ((terms m).headD 0).primeFactors = ((terms n).headD 0).primeFactors

lemma recurring (many : H1) (again : H2) :
    ∃ n : ℕ, 0 < n ∧ ∀ N : ℕ, ∃ m ≥ N,
      ((terms m).headD 0).primeFactors = ((terms n).headD 0).primeFactors := by
  obtain ⟨K,hK⟩ := again
  obtain ⟨n,hn⟩ := many (K+2)
  let S := ((terms n).headD 0).primeFactors
  have pos : 0 < n := by
    have le := hn.trans (card_filter_le _ _)
    rw [card_range] at le
    omega
  refine ⟨n,pos,?_⟩
  suffices h : ∀ N : ℕ, ∃ m ≥ N, n ≤ m ∧ ((terms m).headD 0).primeFactors = S by
    intro N
    obtain ⟨m,le,_,eq⟩ := h N
    exact ⟨m,le,eq⟩
  intro N
  induction N with
  | zero => exact ⟨n,by omega,le_rfl,rfl⟩
  | succ N ih =>
    obtain ⟨m,le,nm,eq⟩ := ih
    obtain ⟨j,lt,e⟩ := hK m (by omega) (by
      rw [eq]
      exact (show K ≤ K+2 by omega).trans (hn.trans
        (card_le_card (filter_subset_filter _ (range_mono (by omega))))))
    exact ⟨j,by omega,by omega,e.trans eq⟩

lemma takeNeighbor {S : Finset ℕ}
    (often : ∀ N, ∃ n ≥ N, ((terms n).headD 0).primeFactors = S)
    {x : ℕ} (hx : 0 < x) (adj : Disjoint S x.primeFactors ∧ ∃ k, S ∪ x.primeFactors = primesLE k) :
    ∃ n, (terms n).headD 0 = x := by
  obtain ⟨N,hN⟩ := b_escape x
  obtain ⟨m,hm,eq⟩ := often N
  by_contra miss
  have fresh : x ∉ terms m := by
    intro h
    obtain ⟨i,_,he⟩ := mem_terms.mp h
    exact miss ⟨i,he⟩
  rw [← eq] at adj
  have ok := (edge_iff hx (b_pos m)).mp (edge_symm adj)
  exact (not_le_of_gt (hN (m+1) (by omega))) ((b_step m).2 ⟨hx,fresh,ok⟩)

lemma backwards (n : ℕ) (pos : 0 < n)
    (h : ∀ N, ∃ m ≥ N, ((terms m).headD 0).primeFactors = ((terms n).headD 0).primeFactors) :
    ∀ N, ∃ m ≥ N, ((terms m).headD 0).primeFactors = {2} := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rwa [b_one, Nat.prime_two.primeFactors] at h
    apply ih hn
    exact spread takeNeighbor h
      ((edge_iff (b_pos (n+1)) (b_pos n)).mpr (b_step n).1.2.2)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) (support_nonempty (b_large hn))

theorem main : H1 → H2 → OMA.R_oeis_a374445_R1.H1 := by
  intro many again
  obtain ⟨n,pn,hn⟩ := recurring many again
  intro N
  obtain ⟨m,hm,em⟩ := backwards n pn hn (N+1)
  have pos := b_pos m
  have pow : (terms m).headD 0 = 2 ^ ((terms m).headD 0).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd pos.ne'
    intro p hp hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩
    rwa [em,mem_singleton] at h
  refine ⟨m+1,by omega,_,?_,(b_eq m).trans pow⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,pow_zero] at pow
  exact (b_large (by omega : 0 < m)).ne pow.symm

end OMA.R_oeis_a374445_R1_H1_R1
