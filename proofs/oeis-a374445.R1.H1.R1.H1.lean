import OMAReductions.R_oeis_a374445_R1_H1_R1

-- Credit: @mikkolaaks0
-- We use PrimorialWalk from the R1 reduction by NOELOO6.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/reductions/oeis-a374445.R1.lean (via LTS Wiki)
-- If every support had fewer than k visits, no prime beyond 3^k+3
-- could enter the walk. In fact all terms would be uniformly bounded.

open Finset Nat OMA.S_oeis_a374445 PrimorialWalk
namespace BoundedVisits

private noncomputable def term (i : ℕ) := (terms i).headD 0

private noncomputable def visits (n : ℕ) (S : Finset ℕ) :=
  (range (n+1)).filter fun i => (term i).primeFactors = S

private lemma lastVisit {k : ℕ} (hk : 0 < k) (n : ℕ) (S : Finset ℕ)
    (h : k ≤ (visits n S).card) :
    ∃ m : ℕ, k ≤ (visits m (term m).primeFactors).card := by
  have hn := card_pos.mp (lt_of_lt_of_le hk h)
  let m := (visits n S).max' hn
  have hm : (term m).primeFactors = S := (mem_filter.mp (max'_mem _ hn)).2
  refine ⟨m, ?_⟩
  rw [hm]
  apply h.trans
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi)), (mem_filter.mp hi).2⟩

private lemma smallMissing {M : ℕ} (hM : 3 ≤ M) (i : ℕ) :
    ∃ r ∈ primesLE M \ (term i).primeFactors, 2 ≤ r ∧ r ≤ 3 := by
  have p2 : 2 ∈ primesLE M := mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have p3 : 3 ∈ primesLE M := mem_primesLE.mpr ⟨hM, Nat.prime_three⟩
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · exact ⟨2, mem_sdiff.mpr ⟨p2, by rw [term, b_zero, primeFactors_one]; simp⟩, by decide, by decide⟩
  rcases b_good hi with h|h
  · exact ⟨3, mem_sdiff.mpr ⟨p3,h.2⟩, by decide, le_rfl⟩
  · exact ⟨2, mem_sdiff.mpr ⟨p2,h.1⟩, le_rfl, by decide⟩

-- All k trial values have the desired support and differ only in the
-- exponent of a missing small prime. At least one of them is unused.
private lemma greedyBound {k M i : ℕ} (hM : 3 ≤ M)
    (hX : (term i).primeFactors ⊆ primesLE M)
    (few : ∀ S, (visits i S).card < k) :
    term (i+1) ≤ (∏ p ∈ primesLE M \ (term i).primeFactors, p) * 3^k := by
  let S := primesLE M \ (term i).primeFactors
  obtain ⟨r, hr, hr2, hr3⟩ := smallMissing hM i
  have primes : ∀ p ∈ S, p.Prime := fun p hp => prime_of_mem_primesLE (mem_sdiff.mp hp).1
  let v := ∏ p ∈ S, p
  have hv : 0 < v := value_pos primes
  let f := fun j : ℕ => v*r^(j+1)
  have hf (j : ℕ) : (f j).primeFactors = S := by
    dsimp only [f]
    rw [primeFactors_mul hv.ne' (by positivity), primeFactors_pow_succ,
      (primes r hr).primeFactors, show v.primeFactors = S from value_support primes]
    exact Finset.union_eq_left.mpr (singleton_subset_iff.mpr hr)
  have inj : Function.Injective f := by
    intro a b hab
    exact Nat.succ.inj (Nat.pow_right_injective hr2 (Nat.eq_of_mul_eq_mul_left hv hab))
  by_contra! h
  have sub : (range k).image f ⊆ (visits i S).image term := by
    intro x hmem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
    have hu : f j ≤ v*3^k :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hr3 _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) (mem_range.mp hj)))
    have used : f j ∈ terms i := by
      by_contra miss
      have hp : 0 < f j := by dsimp [f]; positivity
      have adj := (edge_iff hp (b_pos i)).mp (edge_symm (by
        rw [hf]
        exact ⟨Finset.disjoint_sdiff, M, Finset.union_sdiff_of_subset hX⟩))
      exact h.not_ge ((b_step i).2 ⟨hp,miss,adj⟩ |>.trans hu)
    obtain ⟨l,hl,e⟩ := mem_terms.mp used
    have eq : term l = f j := e
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),by rw [eq,hf]⟩,eq⟩
  have hc := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj, card_range] at hc
  exact (few S).not_ge hc

private lemma keepSupport {k M i : ℕ} (hM : 3^k ≤ M)
    (h : term (i+1) ≤ (∏ p ∈ primesLE M \ (term i).primeFactors, p) * 3^k) :
    (term (i+1)).primeFactors ⊆ primesLE M := by
  let S := primesLE M \ (term i).primeFactors
  have hs : ∀ p ∈ S, p.Prime := fun p hp => prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hv := value_pos hs
  obtain ⟨_,m,hm⟩ := (edge_iff (b_pos (i+1)) (b_pos i)).mpr (b_step i).1.2.2
  change (term (i+1)).primeFactors ∪ (term i).primeFactors = primesLE m at hm
  intro p hp
  refine mem_primesLE.mpr ⟨?_, prime_of_mem_primeFactors hp⟩
  by_contra! hbig
  have pm : p ≤ m := (mem_primesLE.mp (hm ▸ Finset.mem_union_left _ hp :
      p ∈ primesLE m)).1
  have sub : insert p S ⊆ (term (i+1)).primeFactors := by
    refine insert_subset hp ?_
    intro r hr
    obtain ⟨hr',hn⟩ := mem_sdiff.mp hr
    have hu : r ∈ primesLE m := primesLE_mono (show M ≤ m by omega) hr'
    rw [← hm,mem_union] at hu
    exact hu.resolve_right hn
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun j : ℕ => j) sub).trans
    (Nat.prod_primeFactors_dvd _)
  have no : p ∉ S := fun hs => hbig.not_ge (mem_primesLE.mp (mem_sdiff.mp hs).1).1
  rw [prod_insert no, mul_comm] at hd
  exact (Nat.mul_lt_mul_of_pos_left (hM.trans_lt hbig) hv).not_ge
    ((Nat.le_of_dvd (b_pos (i+1)) hd).trans h)

end BoundedVisits

open BoundedVisits

theorem OMA.solution : OMA.R_oeis_a374445_R1_H1_R1.H1 := by
  intro k
  change ∃ n, k ≤ (visits n (term n).primeFactors).card
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact ⟨0,Nat.zero_le _⟩
  by_contra no
  have few (i : ℕ) (S : Finset ℕ) : (visits i S).card < k :=
    lt_of_not_ge (fun h => no (lastVisit hk i S h))
  let M := 3^k+3
  have hM : 3 ≤ M := Nat.le_add_left _ _
  have cap (i : ℕ) : (term i).primeFactors ⊆ primesLE M := by
    induction i with
    | zero => rw [term, b_zero, primeFactors_one]; exact empty_subset _
    | succ i ih =>
      exact keepSupport (show 3^k ≤ M by omega) (greedyBound hM ih (few i))
  obtain ⟨i,hi⟩ := b_escape (primorial M * 3^k)
  have sub : primesLE M \ (term i).primeFactors ⊆ primesLE M := sdiff_subset
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun j : ℕ => j) sub
  have hm := Nat.le_of_dvd (primorial_pos M) hd
  exact (hi (i+1) (by omega)).not_ge
    ((greedyBound hM (cap i) (few i)).trans (Nat.mul_le_mul_right _ hm))
