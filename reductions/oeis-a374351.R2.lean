import OMAStatements.S_oeis_a374351

/-!
# A374351. Frequencies, growth, and a criterion in terms of consecutive pairs

Sequence by David James Sycamore. Formal statement by max-otc.
The construction, injectivity and first occurrence of a prime in greedyHistory
are adapted from pRizz, Left to Solve A374351 note #1440349.
-- uses note #1440349

All results through fewPairs are unconditional. In particular, the statements
multiplicities, tripleGrowth and primeFrequencies can be used independently.
Only coverage and main assume the two recurrence hypotheses.
-/

namespace OMA.R_oeis_a374351_R2

open OMA.S_oeis_a374351 Finset
open scoped Classical

/-- Along a subsequence the number of adjacent pairs with primorial radical
grows faster than any fixed power of the logarithm of the prefix length.
Here the first member of the pair has index 3 through 2^s. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ s : ℕ, 16 ≤ s ∧ s^b <
    ((range (2^s-2)).filter fun i => IsPrimorialNum (rad (a (i+3)*a (i+4)))).card

/-- Restricting the first member of the pair to avoid one more prime
has at most polynomial cost in the restricted count and log length. -/
def H2 : Prop :=
  ∀ d p : ℕ, 1 ≤ d → p.Prime → ∃ r : ℕ, 1 ≤ r ∧ ∀ s : ℕ, 16 ≤ s →
    s + ((range (2^s-2)).filter fun i => IsPrimorialNum (rad (a (i+3)*a (i+4))) ∧
      Nat.Coprime (a (i+3)) d).card ≤
    (s + ((range (2^s-2)).filter fun i => IsPrimorialNum (rad (a (i+3)*a (i+4))) ∧
      Nat.Coprime (a (i+3)) (d*p)).card)^r

open Real Chebyshev

/- The history and first-entry formula, adapted from the proof shared by pRizz on this problem, note #1440349. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem greedyHistory :
    let choices (l : List ℕ) : Set ℕ :=
      {k | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 1 0) ∧
        IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}
    (∀ (n : ℕ) (_hn : 1 ≤ n), 0 < a n) ∧
    (Set.InjOn a (Set.Ici 1)) ∧
    (∀ (l : List ℕ) (_hl : 2 ≤ l.length) (_hp : ∀ x ∈ l, 0 < x), nextTerm l ∈ choices l ∧ ∀ m ∈ choices l, nextTerm l ≤ m) ∧
    (∀ (n : ℕ), (st n).length = n+2) ∧
    (∀ (n : ℕ), (st n).Nodup ∧ ∀ x ∈ st n, 0 < x) ∧
    (∀ (n : ℕ), a (n+3) = nextTerm (st n)) ∧
    (∀ (n q : ℕ) (_hq : q.Prime)
        (_hfresh : ∀ v ∈ st n, ¬ q ∣ v) (_hnew : q ∣ a (n+3)), a (n+3) = ∏ p ∈ Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors, p) := by
  intro choices

  /- A prime absent from every history entry supplies a bounded fresh
  candidate whenever it covers the prime supports of the last two entries. -/

  have candidate_below_primorial (l : List ℕ) (q : ℕ)
      (hq : q.Prime) (hl : 2 ≤ l.length) (hx : 0 < l.getD 1 0) (hy : 0 < l.getD 0 0)
      (hcover : (l.getD 1 0 * l.getD 0 0).primeFactors ⊆ Nat.primesLE q)
      (hfresh : ∀ v ∈ l, ¬ q ∣ v) :
      ∃ k ∈ choices l, k ≤ primorial q ∧ q ∣ k ∧
        k = ∏ p ∈ Nat.primesLE q \ (l.getD 1 0 * l.getD 0 0).primeFactors, p := by
    classical
    let x := l.getD 1 0
    let y := l.getD 0 0
    let existing := (x*y).primeFactors
    let available := Nat.primesLE q
    let missing := available \ existing
    let k := ∏ p ∈ missing, p
    have hxy : 0 < x*y := mul_pos hx hy
    have hp_each (p : ℕ) (hp : p ∈ missing) : p.Prime :=
      Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hkpos : 0 < k := Finset.prod_pos fun p hp ↦ (hp_each p hp).pos
    have hqmissing : q ∈ missing := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩, ?_⟩
      intro hm
      have hqd : q ∣ x*y := (Nat.mem_primeFactors.mp hm).2.1
      rcases hq.dvd_mul.mp hqd with h | h
      · apply hfresh x _ h
        dsimp [x]
        rw [List.getD_eq_getElem _ _ (show 1 < l.length by omega)]
        exact List.getElem_mem _
      · apply hfresh y _ h
        dsimp [y]
        rw [List.getD_eq_getElem _ _ (show 0 < l.length by omega)]
        exact List.getElem_mem _
    have hqk : q ∣ k := Finset.dvd_prod_of_mem id hqmissing
    have hkfac : k.primeFactors = missing := Nat.primeFactors_prod hp_each
    have hxsub : x.primeFactors ⊆ existing := by
      change x.primeFactors ⊆ (x*y).primeFactors
      rw [Nat.primeFactors_mul hx.ne' hy.ne']
      exact Finset.subset_union_left
    have hcop : Nat.Coprime k x := by
      rw [← Nat.disjoint_primeFactors hkpos.ne' hx.ne', hkfac, Finset.disjoint_left]
      intro p hp hpx
      exact (Finset.mem_sdiff.mp hp).2 (hxsub hpx)
    have hr : IsPrimorialNum (rad (x*y*k)) := by
      refine ⟨q, ?_⟩
      rw [rad, Nat.primeFactors_mul hxy.ne' hkpos.ne', hkfac,
        primorial_eq_prod_primesLE]
      have heq : existing ∪ missing = available :=
        Finset.union_sdiff_of_subset hcover
      exact congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) heq.symm
    have hle : k ≤ primorial q := by
      apply Nat.le_of_dvd (primorial_pos q)
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset
    exact ⟨k,⟨hkpos,fun hm ↦ hfresh k hm hqk,hcop,hr⟩,hle,hqk,rfl⟩

  have getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
      l.getD i 0 ∈ l := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _

  /- Every positive history of length at least two has a legal choice. -/

  have choices_nonempty (l : List ℕ) (hl : 2 ≤ l.length)
      (hpos : ∀ t ∈ l, 0 < t) : (choices l).Nonempty := by
    let x := l.getD 1 0
    let y := l.getD 0 0
    have hx : 0 < x := hpos _ (getD_mem_of_lt (by omega))
    have hy : 0 < y := hpos _ (getD_mem_of_lt (by omega))
    obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (x*y+l.sum+1)
    have hc : (x*y).primeFactors ⊆ Nat.primesLE q := by
      intro p hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mul_pos hx hy) hd).trans (by omega),hprime⟩
    have hf : ∀ t ∈ l, ¬ q ∣ t := by
      intro t ht hd
      have ht' : t ≤ l.sum := List.le_sum_of_mem ht
      have hqt := Nat.le_of_dvd (hpos t ht) hd
      omega
    obtain ⟨k,hk,_,_⟩ := candidate_below_primorial l q hqp hl hx hy hc hf
    exact ⟨k,hk⟩

  /- The actual greedy choice is legal and is at most every legal candidate. -/

  have greedy_choice (l : List ℕ) (hl : 2 ≤ l.length) (hp : ∀ x ∈ l, 0 < x) :
      nextTerm l ∈ choices l ∧ ∀ m ∈ choices l, nextTerm l ≤ m := by
    change sInf (choices l) ∈ choices l ∧ ∀ m ∈ choices l, sInf (choices l) ≤ m
    exact ⟨Nat.sInf_mem (choices_nonempty l hl hp), fun _ hm ↦ Nat.sInf_le hm⟩

  have state_length (n : ℕ) : (st n).length = n+2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st, List.length_cons, ih]

  /- All states consist of distinct positive terms. -/

  have state_invariants (n : ℕ) : (st n).Nodup ∧ ∀ x ∈ st n, 0 < x := by
    induction n with
    | zero => simp [st]
    | succ n ih =>
      have h := (greedy_choice (st n) (by rw [state_length]; omega) ih.2).1
      have hn : nextTerm (st n) ∉ st n := h.2.1
      have hp : 0 < nextTerm (st n) := h.1
      rw [st]
      exact ⟨List.nodup_cons.mpr ⟨hn,ih.1⟩, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun e ↦ e.symm ▸ hp) (ih.2 x)⟩

  /- Later chronological states extend earlier chronological states. -/

  have chronological_prefix {n m : ℕ} (h : n ≤ m) :
      (st n).reverse <+: (st m).reverse := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ m _ ih =>
      apply ih.trans
      rw [st, List.reverse_cons]
      exact List.prefix_append _ _

  /- At every positive index the displayed sequence has a positive value. -/

  have positive (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    have hi : n-1 < (st n).reverse.length := by rw [List.length_reverse,state_length]; omega
    have hmem : a n ∈ st n := by
      unfold a
      rw [List.getD_eq_getElem _ _ hi, ← List.mem_reverse]
      exact List.getElem_mem _
    exact (state_invariants n).2 _ hmem

  /- The exact sequence is injective on its positive indices. -/

  have injective_positive : Set.InjOn a (Set.Ici 1) := by
    intro n hn m hm heq
    have hn' : n-1 < (st n).reverse.length := by rw [List.length_reverse,state_length]; omega
    have hm' : m-1 < (st m).reverse.length := by rw [List.length_reverse,state_length]; omega
    have hnb : n-1 < (st (max n m)).reverse.length := by
      rw [List.length_reverse,state_length]
      have hnmax : n ≤ max n m := le_max_left n m
      omega
    have hmb : m-1 < (st (max n m)).reverse.length := by
      rw [List.length_reverse,state_length]
      have hmmax : m ≤ max n m := le_max_right n m
      omega
    have en : a n = (st (max n m)).reverse[n-1] := by
      unfold a
      rw [List.getD_eq_getElem _ _ hn']
      exact (chronological_prefix (le_max_left n m)).getElem hn'
    have em : a m = (st (max n m)).reverse[m-1] := by
      unfold a
      rw [List.getD_eq_getElem _ _ hm']
      exact (chronological_prefix (le_max_right n m)).getElem hm'
    have hnd : (st (max n m)).reverse.Nodup := List.nodup_reverse.mpr (state_invariants _).1
    have he : n-1 = m-1 := hnd.getElem_inj_iff.mp (en.symm.trans (heq.trans em))
    have hn0 : 1 ≤ n := hn
    have hm0 : 1 ≤ m := hm
    omega

  /- The term appended at step n is the sequence entry at index n+3. -/

  have a_after (n : ℕ) : a (n+3) = nextTerm (st n) := by
    have hs : n+2 < (st (n+1)).reverse.length := by rw [List.length_reverse,state_length]; omega
    have hb : n+2 < (st (n+3)).reverse.length := by rw [List.length_reverse,state_length]; omega
    unfold a
    rw [show n+3-1=n+2 by omega, List.getD_eq_getElem _ _ hb]
    rw [← (chronological_prefix (show n+1≤n+3 by omega)).getElem hs]
    have hstate : (st (n+1)).reverse = (st n).reverse ++ [nextTerm (st n)] := by
      rw [st,List.reverse_cons]
    rw [List.getElem_of_eq hstate hs]
    rw [List.getElem_append_right (by rw [List.length_reverse,state_length])]
    simp [List.length_reverse,state_length]

  /- A history containing a factor p has already contained every smaller
  prime as a factor of some term. -/

  have supports_downward (n : ℕ) :
      ∀ v ∈ st n, ∀ p ∈ v.primeFactors, ∀ q ≤ p, q.Prime → ∃ u ∈ st n, q ∣ u := by
    induction n with
    | zero =>
      intro v hv p hp q hqp hq
      change v ∈ [2,1] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have he : p=2 := le_antisymm (Nat.le_of_dvd (by decide) (Nat.mem_primeFactors.mp hp).2.1)
          (Nat.mem_primeFactors.mp hp).1.two_le
        have h : q=2 := le_antisymm (he ▸ hqp) hq.two_le
        exact ⟨2, by simp [st], by simp [h]⟩
      · have hv' : v=1 := by simpa using hv
        subst v
        simp at hp
    | succ n ih =>
      intro v hv p hp q hqp hq
      have hchoice := (greedy_choice (st n) (by rw [state_length]; omega) (state_invariants n).2).1
      rw [st,List.mem_cons] at hv
      rcases hv with rfl | hv
      · let x := (st n).getD 1 0
        let y := (st n).getD 0 0
        let k := nextTerm (st n)
        have hxm : x ∈ st n := getD_mem_of_lt (by rw [state_length]; omega)
        have hym : y ∈ st n := getD_mem_of_lt (by rw [state_length]; omega)
        have hx : 0 < x := (state_invariants n).2 _ hxm
        have hy : 0 < y := (state_invariants n).2 _ hym
        have hk : 0 < k := hchoice.1
        obtain ⟨b,hb⟩ := hchoice.2.2.2
        change primorial b = rad (x*y*k) at hb
        have hf := congrArg Nat.primeFactors hb
        rw [primeFactors_primorial, rad, Nat.primeFactors_prod_primeFactors,
          Nat.primeFactors_mul (mul_ne_zero hx.ne' hy.ne') hk.ne',
          Nat.primeFactors_mul hx.ne' hy.ne'] at hf
        have hp' : p ∈ Nat.primesLE b := by
          rw [hf]
          exact Finset.mem_union_right _ hp
        have hqb := hqp.trans (Nat.mem_primesLE.mp hp').1
        have hq' := Nat.mem_primesLE.mpr ⟨hqb,hq⟩
        rw [hf] at hq'
        rcases Finset.mem_union.mp hq' with hxy | hqk
        · rcases Finset.mem_union.mp hxy with hqx | hqy
          · exact ⟨x, by simp [st,hxm],(Nat.mem_primeFactors.mp hqx).2.1⟩
          · exact ⟨y, by simp [st,hym],(Nat.mem_primeFactors.mp hqy).2.1⟩
        · exact ⟨k,by simp [st,k],(Nat.mem_primeFactors.mp hqk).2.1⟩
      · obtain ⟨u,hu,hd⟩ := ih v hv p hp q hqp hq
        exact ⟨u,by simp [st,hu],hd⟩

  /- If q has not appeared as a factor, all factors of the last two terms are
  smaller than q. -/

  have covered_before_introduction (n q : ℕ) (hq : q.Prime)
      (hfresh : ∀ v ∈ st n, ¬ q ∣ v) :
      ((st n).getD 1 0 * (st n).getD 0 0).primeFactors ⊆ Nat.primesLE q := by
    have hxm : (st n).getD 1 0 ∈ st n := getD_mem_of_lt (by rw [state_length]; omega)
    have hym : (st n).getD 0 0 ∈ st n := getD_mem_of_lt (by rw [state_length]; omega)
    have hx := (state_invariants n).2 _ hxm
    have hy := (state_invariants n).2 _ hym
    have allsmall (u : ℕ) (hu : u ∈ st n) : u.primeFactors ⊆ Nat.primesLE q := by
      intro p hp
      have hp_lt : p < q := by
        by_contra! hqp
        obtain ⟨t,ht,hd⟩ := supports_downward n u hu p hp q hqp hq
        exact hfresh t ht hd
      exact Nat.mem_primesLE.mpr ⟨hp_lt.le,(Nat.mem_primeFactors.mp hp).1⟩
    rw [Nat.primeFactors_mul hx.ne' hy.ne']
    exact Finset.union_subset (allsmall _ hxm) (allsmall _ hym)

  /- If the greedy step introduces an unseen prime q above the current pair's
  prime support, it is exactly the squarefree product of the missing primes
  through q. This bounds both its support and its exponents. -/

  have first_introducing_term (l : List ℕ) (q : ℕ) (hq : q.Prime)
      (hl : 2 ≤ l.length) (hpos : ∀ x ∈ l, 0 < x)
      (hcover : (l.getD 1 0*l.getD 0 0).primeFactors ⊆ Nat.primesLE q)
      (hfresh : ∀ x ∈ l, ¬ q ∣ x) (hnew : q ∣ nextTerm l) :
      nextTerm l = ∏ p ∈ Nat.primesLE q \ (l.getD 1 0*l.getD 0 0).primeFactors, p := by
    let x := l.getD 1 0
    let y := l.getD 0 0
    let z := nextTerm l
    let missing := Nat.primesLE q \ (x*y).primeFactors
    have hx : 0 < x := hpos _ (getD_mem_of_lt (by omega))
    have hy : 0 < y := hpos _ (getD_mem_of_lt (by omega))
    obtain ⟨hz,hmin⟩ := greedy_choice l hl hpos
    have hzpos : 0 < z := hz.1
    have hxy : 0 < x*y := mul_pos hx hy
    obtain ⟨k,hk,_,_,hkeq⟩ := candidate_below_primorial l q hq hl hx hy hcover hfresh
    change k = ∏ p ∈ missing, p at hkeq
    obtain ⟨b,hb⟩ := hz.2.2.2
    change primorial b = rad (x*y*z) at hb
    have hb' := congrArg Nat.primeFactors hb
    rw [primeFactors_primorial, rad, Nat.primeFactors_prod_primeFactors,
      Nat.primeFactors_mul hxy.ne' hzpos.ne'] at hb'
    have hqmem : q ∈ Nat.primesLE b := by
      rw [hb']
      exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq,hnew,hzpos.ne'⟩)
    have hsub : missing ⊆ z.primeFactors := by
      intro p hp
      obtain ⟨hpp,habs⟩ := Finset.mem_sdiff.mp hp
      have hpq := (Nat.mem_primesLE.mp hpp).1
      have hpb := hpq.trans (Nat.mem_primesLE.mp hqmem).1
      have hbmem := Nat.mem_primesLE.mpr ⟨hpb,(Nat.mem_primesLE.mp hpp).2⟩
      rw [hb'] at hbmem
      exact (Finset.mem_union.mp hbmem).resolve_left habs
    change z = ∏ p ∈ missing, p
    rw [← hkeq]
    have hdiv : k ∣ z := by
      rw [hkeq]
      exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd z)
    exact le_antisymm (hmin k hk) (Nat.le_of_dvd hzpos hdiv)

  /- The chronological term introducing a new prime q is exactly the product
  of the primes through q that do not divide the product of the last two terms. -/

  have first_introducing_a (n q : ℕ) (hq : q.Prime)
      (hfresh : ∀ v ∈ st n, ¬ q ∣ v) (hnew : q ∣ a (n+3)) :
      a (n+3) = ∏ p ∈ Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors, p := by
    rw [a_after] at hnew ⊢
    exact first_introducing_term (st n) q hq (by rw [state_length]; omega)
      (state_invariants n).2 (covered_before_introduction n q hq hfresh) hfresh hnew

  exact ⟨@positive, @injective_positive, @greedy_choice, @state_length, @state_invariants, @a_after, @first_introducing_a⟩

/- Three-term windows and the bound of one previously unseen prime per step. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem windows :
    let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
    let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))
    (∀ (n : ℕ), 0 < a (n+1)) ∧
    (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
    (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
    (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
    (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
        (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
    (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
    (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
    (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
    (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := by
  intro window Good

  let choices (l : List ℕ) : Set ℕ :=
    {k | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 1 0) ∧
      IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}
  let seen (n : ℕ) := (st n).toFinset.biUnion Nat.primeFactors

  obtain ⟨positive, injective_positive, greedy_choice, state_length, state_invariants, a_after, first_introducing_a⟩ :
      (∀ (n : ℕ) (_hn : 1 ≤ n), 0 < a n) ∧
      (Set.InjOn a (Set.Ici 1)) ∧
      (∀ (l : List ℕ) (_hl : 2 ≤ l.length) (_hp : ∀ x ∈ l, 0 < x), nextTerm l ∈ choices l ∧ ∀ m ∈ choices l, nextTerm l ≤ m) ∧
      (∀ (n : ℕ), (st n).length = n+2) ∧
      (∀ (n : ℕ), (st n).Nodup ∧ ∀ x ∈ st n, 0 < x) ∧
      (∀ (n : ℕ), a (n+3) = nextTerm (st n)) ∧
      (∀ (n q : ℕ) (_hq : q.Prime)
          (_hfresh : ∀ v ∈ st n, ¬ q ∣ v) (_hnew : q ∣ a (n+3)), a (n+3) = ∏ p ∈ Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors, p) := greedyHistory

  have seed : a 1 = 1 ∧ a 2 = 2 := by
    constructor
    · simp [a,st]
    · simp [a,st]

  have top (n : ℕ) : (st n).getD 0 0 = a (n+2) := by
    cases n with
    | zero => simp [st,seed.2]
    | succ n =>
      rw [show n+1+2=n+3 by omega,a_after,st]
      rfl

  have second (n : ℕ) : (st n).getD 1 0 = a (n+1) := by
    cases n with
    | zero => simp [st,seed.1]
    | succ n =>
      rw [show n+1+1=n+2 by omega,←top,st]
      rfl

  have pos (n : ℕ) : 0 < a (n+1) := positive _ (by omega)

  have distinct {i j : ℕ} (he : a (i+1) = a (j+1)) : i = j :=
    Nat.succ.inj (injective_positive (show i+1 ∈ Set.Ici 1 from Nat.succ_pos _)
      (show j+1 ∈ Set.Ici 1 from Nat.succ_pos _) he)

  have old {v n : ℕ} : v ∈ st n ↔ ∃ i < n+2, a (i+1) = v := by
    induction n with
    | zero =>
      rw [st]
      constructor
      · intro h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact ⟨1,by decide,seed.2⟩
        · exact ⟨0,by decide,seed.1⟩
      · rintro ⟨i,hi,rfl⟩
        interval_cases i <;> simp [seed.1,seed.2]
    | succ n ih =>
      rw [st,List.mem_cons,←a_after,ih]
      constructor
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨n+2,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases he : i = n+2
        · left; rw [he]
        exact Or.inr ⟨i,by omega,rfl⟩

  have candidates {k n : ℕ} :
      k ∈ choices (st n) ↔ 0 < k ∧ k ∉ st n ∧ Good (a (n+1)) (a (n+2)) k := by
    simp only [choices,Set.mem_ofPred_eq,top,second,Good]

  have pick (n : ℕ) : Good (a (n+1)) (a (n+2)) (a (n+3)) := by
    rw [a_after]
    exact (candidates.mp (greedy_choice (st n) (by rw [state_length];omega)
      (state_invariants n).2).1).2.2

  have smaller {k n : ℕ} (hk : 0 < k) (hv : k ∉ st n)
      (hg : Good (a (n+1)) (a (n+2)) k) : a (n+3) ≤ k := by
    rw [a_after]
    exact (greedy_choice (st n) (by rw [state_length];omega)
      (state_invariants n).2).2 k (candidates.mpr ⟨hk,hv,hg⟩)

  have prefix_support {u : ℕ} :
      IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d := by
    constructor
    · rintro ⟨d,h⟩
      have he := congrArg Nat.primeFactors h
      rw [primeFactors_primorial, rad, Nat.primeFactors_prod_primeFactors] at he
      exact ⟨d,he.symm⟩
    · rintro ⟨d,h⟩
      exact ⟨d,by rw [rad,h,primorial_eq_prod_primesLE]⟩

  have level (n : ℕ) : ∃ d, (window n).primeFactors = Nat.primesLE d :=
    prefix_support.mp (pick n).2

  have window_pos (n : ℕ) : 0 < window n :=
    Nat.mul_pos (Nat.mul_pos (pos n) (pos (n+1))) (pos (n+2))

  have below_of_absent {n p : ℕ} (hp : p.Prime) (h : ¬ p ∣ window n) :
      (window n).primeFactors ⊆ Nat.primesLE p := by
    obtain ⟨d,hd⟩ := level n
    have he : d < p := by
      by_contra! hl
      exact h (Nat.mem_primeFactors.mp (hd.symm ▸ Nat.mem_primesLE.mpr ⟨hl,hp⟩ :
        p ∈ (window n).primeFactors)).2.1
    rw [hd]
    intro r hr
    obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hr
    exact Nat.mem_primesLE.mpr ⟨hl.trans he.le,hr⟩

  have mem_seen {p n : ℕ} : p ∈ seen n ↔ p.Prime ∧ ∃ v ∈ st n, p ∣ v := by
    simp only [seen,mem_biUnion,List.mem_toFinset,Nat.mem_primeFactors]
    constructor
    · rintro ⟨v,hv,hp,hd,_⟩
      exact ⟨hp,v,hv,hd⟩
    · rintro ⟨hp,v,hv,hd⟩
      exact ⟨v,hv,hp,hd,((state_invariants n).2 v hv).ne'⟩

  have fresh_top {p q n : ℕ} (hp : p ∈ seen (n+1) \ seen n)
      (hq : q ∈ seen (n+1) \ seen n) : p ≤ q := by
    have hnew (r : ℕ) (h : r ∈ seen (n+1) \ seen n) :
        r.Prime ∧ (∀ v ∈ st n, ¬ r ∣ v) ∧ r ∣ a (n+3) := by
      obtain ⟨hi,ho⟩ := mem_sdiff.mp h
      obtain ⟨hr,v,hv,hd⟩ := mem_seen.mp hi
      have hh : ∀ w ∈ st n, ¬ r ∣ w :=
        fun w hw hd' => ho (mem_seen.mpr ⟨hr,w,hw,hd'⟩)
      refine ⟨hr,hh,?_⟩
      rw [st,List.mem_cons] at hv
      rw [a_after]
      rwa [←hv.resolve_right (fun e => hh v e hd)]
    obtain ⟨hr,_,hd⟩ := hnew p hp
    obtain ⟨hu,ht,he⟩ := hnew q hq
    have hpm : p ∈ (a (n+3)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,hd,(pos (n+2)).ne'⟩
    let D := Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors
    have hf : ∀ p ∈ D, Nat.Prime p :=
      fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    rw [first_introducing_a n q hu ht he,Nat.primeFactors_prod hf] at hpm
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp hpm).1).1

  have seen_card (n : ℕ) : (seen n).card ≤ n+1 := by
    induction n with
    | zero =>
      apply card_le_one.mpr
      intro p hp q hq
      have hh {r : ℕ} (h : r ∈ seen 0) : r = 2 := by
        obtain ⟨hr,v,hv,hd⟩ := mem_seen.mp h
        simp only [st,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl
        · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
        exact False.elim (hr.not_dvd_one hd)
      exact (hh hp).trans (hh hq).symm
    | succ n ih =>
      have hl : (seen (n+1) \ seen n).card ≤ 1 :=
        card_le_one.mpr (fun _ h _ h' => Nat.le_antisymm (fresh_top h h') (fresh_top h' h))
      have : (seen (n+1)).card ≤ (seen (n+1) \ seen n).card + (seen n).card := card_le_card_sdiff_add_card
      omega

  have level_card {n d : ℕ} (hd : (window n).primeFactors = Nat.primesLE d) :
      (Nat.primesLE d).card ≤ n+2 := by
    apply le_trans _ (seen_card (n+1))
    apply card_le_card
    rw [←hd]
    intro p hp
    obtain ⟨hr,hp,_⟩ := Nat.mem_primeFactors.mp hp
    refine mem_seen.mpr ⟨hr,?_⟩
    unfold window at hp; rw [hr.dvd_mul,hr.dvd_mul] at hp
    rcases hp with (h|h)|h
    · exact ⟨_,old.mpr ⟨n,by omega,rfl⟩,h⟩
    · exact ⟨_,old.mpr ⟨n+1,by omega,rfl⟩,h⟩
    · exact ⟨_,old.mpr ⟨n+2,by omega,rfl⟩,h⟩

  exact ⟨@pos, @distinct, @old, @pick, @smaller, @prefix_support, @level, @below_of_absent, @level_card⟩

/- Two consequences of Chebyshev estimates for extending the initial segment of primes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem availablePrimes :
    (∀ (K : ℕ), ∃ C D : ℕ, 1 ≤ C ∧ ∀ d ≥ D, ∃ h : ℕ, d ≤ h ∧
          (Nat.primesLE d).card * K ≤ (Nat.primesLE h \ Nat.primesLE d).card ∧
          primorial h ≤ (primorial d)^C) ∧
    (∀ {s d : ℕ} (_hs : 16 ≤ s) (_hd : (Nat.primesLE d).card ≤ 2^s), ∃ h : ℕ, d ≤ h ∧ (Nat.primesLE h \ Nat.primesLE d).card = s ∧ h ≤ 2^(4*s)) := by
  have stretch_estimates (n : ℕ) (hn : 4096^2 ≤ n) :
      (n:ℝ) ≤ 4 * theta n ∧ (Nat.primeCounting n:ℝ) * log n ≤ 8 * n := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hs : 4096 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hl : 0 < log n := log_pos (by linarith)
    have hsmall : √(n:ℝ) * log n ≤ (n:ℝ)/16 := by
      have hroot : 0 < √(n:ℝ) := by linarith
      have h := log_le_sub_one_of_pos (show 0 < √(n:ℝ)/64 by positivity)
      rw [log_div hroot.ne' (by norm_num), log_sqrt hn0] at h
      have hlog : log n ≤ √(n:ℝ)/16 := by
        linarith only [h,hs,log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hlog hroot.le,sq_sqrt hn0]
    constructor
    · have hhalf : 1/2 ≤ log 2 := by
        have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
        rw [log_inv] at h
        linarith
      have ha : log ((n:ℝ)+1) ≤ 2*log n := calc
        _ ≤ log ((n:ℝ)^2) := log_le_log (by positivity) (by nlinarith only [h2])
        _ = _ := by rw [log_pow]; norm_num
      have hb := mul_le_mul_of_nonneg_right (show 1 ≤ √(n:ℝ) by linarith) hl.le
      linarith only [theta_ge n,ha,hb,hsmall,mul_le_mul_of_nonneg_left hhalf hn0]
    · have h := pi_le_log4_mul_div (show (1:ℝ) < n by linarith)
      rw [Nat.floor_natCast,log_sqrt hn0] at h
      have he := (le_div_iff₀ (show 0 < log n / 2 by positivity)).mp (sub_le_iff_le_add.mpr h)
      linarith only [he,hsmall,hn0,mul_le_mul_of_nonneg_right
        (log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)) hn0]

  have stretch (K : ℕ) :
      ∃ C D : ℕ, 1 ≤ C ∧ ∀ d ≥ D, ∃ h : ℕ, d ≤ h ∧
        (Nat.primesLE d).card * K ≤ (Nat.primesLE h \ Nat.primesLE d).card ∧
        primorial h ≤ (primorial d)^C := by
    let M := 64*(K+1)
    have hm : 1 ≤ M := by unfold M; omega
    refine ⟨12*M,4096^2+M,by omega,?_⟩
    intro d hd
    let h := M*d
    have hdh : d ≤ h := Nat.le_mul_of_pos_left _ hm
    have he : (h:ℝ) = (M:ℝ)*d := Nat.cast_mul M d
    have h2 : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
    obtain ⟨hdlo,hdhi⟩ := stretch_estimates d (by omega)
    have hhlo := (stretch_estimates h (by omega)).1.trans
      (mul_le_mul_of_nonneg_left (theta_le_pi_mul_log h) (by norm_num))
    refine ⟨h,hdh,?_,?_⟩
    · have hlog : log h ≤ 2 * log d := calc
        _ ≤ log ((d:ℝ)^2) := by
          apply log_le_log (by linarith)
          rw [he,sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show M ≤ d by omega))
            (Nat.cast_nonneg _)
        _ = _ := by rw [log_pow]; norm_num
      have hr : (Nat.primeCounting d:ℝ) * ((K:ℝ)+1) ≤ Nat.primeCounting h := by
        apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ) < h by linarith))
        have eh : (h:ℝ) = 64*((K:ℝ)+1)*d := by simp [he,M]
        linarith only [hhlo,eh,mul_le_mul_of_nonneg_left hlog
          (show 0 ≤ (Nat.primeCounting d:ℝ) * ((K:ℝ)+1) by positivity),
          mul_le_mul_of_nonneg_right hdhi (show 0 ≤ (K:ℝ)+1 by positivity)]
      have hp : Nat.primeCounting d * (K+1) ≤ Nat.primeCounting h := by exact_mod_cast hr
      rw [card_sdiff_of_subset (Nat.primesLE_mono hdh), Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting]
      rw [Nat.mul_succ] at hp
      omega
    · have ht : theta h ≤ ((12*M:ℕ):ℝ) * theta d := by
        have htop := (theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) h)).trans
          (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num))
            (Nat.cast_nonneg h))
        rw [Nat.cast_mul 12 M,Nat.cast_ofNat]
        linarith only [he,htop,mul_le_mul_of_nonneg_left hdlo (Nat.cast_nonneg (α:=ℝ) M)]
      rw [theta_eq_log_primorial,theta_eq_log_primorial,Nat.floor_natCast,Nat.floor_natCast,
        ← Real.log_pow] at ht
      have hh : (0:ℝ) < primorial h := by exact_mod_cast primorial_pos h
      have hd' : (0:ℝ) < primorial d := by exact_mod_cast primorial_pos d
      exact_mod_cast (log_le_log_iff hh (pow_pos hd' (12*M))).mp ht

  have more_primes {s d : ℕ} (hs : 16 ≤ s) (hd : (Nat.primesLE d).card ≤ 2^s) :
      ∃ h : ℕ, d ≤ h ∧ (Nat.primesLE h \ Nat.primesLE d).card = s ∧ h ≤ 2^(4*s) := by
    let m : ℕ := 2^(4*s)
    have he : s < 2^s := s.lt_two_pow_self
    have hv : 4*s*(2^s+s+2) < m := calc
      _ ≤ 4*2^s*(3*2^s) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 he.le) (by omega)
      _ = 12*(2^s)^2 := by ring
      _ < (2^s)^2*(2^s)^2 := Nat.mul_lt_mul_of_pos_right
        (show 12 < (2^s)^2 by nlinarith only [show 16 ≤ 2^s by omega]) (by positivity)
      _ = m := by unfold m; rw [Nat.mul_comm 4 s,pow_mul]; ring
    have hpi : 2^s+s < Nat.primeCounting m := by
      have hm' : 2 ≤ m := by
        have : 4*s < m := (4*s).lt_two_pow_self
        omega
      have hm : (2:ℝ) ≤ m := by exact_mod_cast hm'
      have hl : 0 < log m := log_pos (by linarith)
      have ha : log ((m:ℝ)+1) ≤ 2 * log m := calc
        _ ≤ log ((m:ℝ)^2) := log_le_log (by positivity) (by nlinarith only [hm])
        _ = _ := by rw [log_pow]; norm_num
      have hb : log m = 4 * (s:ℝ) * log 2 := by
        unfold m
        rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_ofNat]
      have hc : 4 * (s:ℝ) * (2^s+s+2) < m := by exact_mod_cast hv
      have hx := (div_le_iff₀ hl).mp (Chebyshev.pi_ge m)
      by_contra! h
      have hy := mul_le_mul_of_nonneg_right
        (show (Nat.primeCounting m:ℝ) ≤ 2^s+s by exact_mod_cast h) hl.le
      rw [hb] at hx hy ha
      linarith only [hx,hy,ha,mul_lt_mul_of_pos_right hc (log_pos (by norm_num : (1:ℝ) < 2))]
    rw [Nat.primesLE_card_eq_primeCounting] at hd
    obtain ⟨h,hh⟩ := Nat.surjective_primeCounting (Nat.primeCounting d + s)
    have hdh : d ≤ h := by
      by_contra! hlt
      have := Nat.monotone_primeCounting hlt.le
      omega
    refine ⟨h,hdh,?_,?_⟩
    · rw [card_sdiff_of_subset (Nat.primesLE_mono hdh),Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting,hh]
      omega
    · change h ≤ m
      by_contra! hlt
      have := Nat.monotone_primeCounting hlt.le
      omega

  exact ⟨@stretch, @more_primes⟩

/- A supply of distinct products with bounded exponents on a given set of primes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem exponentGrid :
    (∀ (P : Finset ℕ) (_hp : ∀ p ∈ P, Nat.Prime p) (t : ℕ), ∃ G : Finset ℕ, G.card = t ^ P.card ∧ ∀ x ∈ G,
          0 < x ∧ x ≤ (∏ p ∈ P, p)^t ∧ x.primeFactors ⊆ P) := by
  have grid (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (t : ℕ) :
      ∃ G : Finset ℕ, G.card = t ^ P.card ∧ ∀ x ∈ G,
        0 < x ∧ x ≤ (∏ p ∈ P, p)^t ∧ x.primeFactors ⊆ P := by
    induction P using Finset.induction_on with
    | empty => exact ⟨{1},by simp,by simp⟩
    | @insert p P hP ih =>
      have hpr := hp p (mem_insert_self ..)
      obtain ⟨G,hc,hg⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
      have no (x : ℕ) (hx : x ∈ G) : ¬p ∣ x :=
        fun h => hP ((hg x hx).2.2 (Nat.mem_primeFactors.mpr ⟨hpr,h,(hg x hx).1.ne'⟩))
      -- The new prime does not divide any old multiplier, so its exponent is unique.
      have exp_le {i j x y : ℕ} (hx : x ∈ G) (he : p^i*x = p^j*y) : j ≤ i := by
        by_contra! h
        obtain ⟨u,hu⟩ := pow_dvd_pow p (show i+1 ≤ j from h)
        rw [hu,pow_succ,mul_assoc,mul_assoc] at he
        exact no x hx ⟨u*y,Nat.eq_of_mul_eq_mul_left (pow_pos hpr.pos i) he⟩
      refine ⟨(range t ×ˢ G).image (fun z => p^z.1*z.2),?_,?_⟩
      · rw [card_image_of_injOn,card_product,card_range,hc,card_insert_of_notMem hP,pow_succ']
        rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
        have h1 : x ∈ G := (mem_product.mp hx).2
        have h2 : y ∈ G := (mem_product.mp hy).2
        change p^i*x = p^j*y at he
        obtain rfl := le_antisymm (exp_le h2 he.symm) (exp_le h1 he)
        obtain rfl := Nat.eq_of_mul_eq_mul_left (pow_pos hpr.pos i) he
        rfl
      · intro z hz
        obtain ⟨⟨i,x⟩,hi,rfl⟩ := mem_image.mp hz
        obtain ⟨hi,hx⟩ := mem_product.mp hi
        obtain ⟨hpos,hle,hs⟩ := hg x hx
        refine ⟨Nat.mul_pos (pow_pos hpr.pos i) hpos,?_,?_⟩
        · rw [prod_insert hP,mul_pow]
          exact Nat.mul_le_mul (pow_le_pow_right₀ hpr.one_lt.le (mem_range.mp hi).le) hle
        · intro q hq
          obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
          rcases hprime.dvd_mul.mp hd with h|h
          · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hprime hpr).mp
              (hprime.dvd_of_dvd_pow h)))
          exact mem_insert_of_mem (hs (Nat.mem_primeFactors.mpr ⟨hprime,h,hpos.ne'⟩))

  exact @grid

/- A quasi-polynomial bound relative to the missing primes, a bound on every exponent, and a uniform count for any finite support. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem multiplicities :
    let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
    let core (n : ℕ) :=
      ∏ p ∈ (window n).primeFactors \ (a (n+1)*a (n+2)).primeFactors, p
    (∀ (n : ℕ), core n ∣ rad (a (n+3))) ∧
    (∀ {n s : ℕ} (_hs : 16 ≤ s) (_hn : n+2 < 2^s), a (n+3) ≤ core n * 2^(12*s^2)) ∧
    (∀ {n s p : ℕ} (_hs : 16 ≤ s) (_hn : n+2 < 2^s) (_hp : p.Prime), (a (n+3)).factorization p ≤ 12*s^2+1) ∧
    (∀ {N s : ℕ} (_hs : 16 ≤ s) (_hn : N+2 ≤ 2^s)
        {S : Finset ℕ} (_hp : ∀ p ∈ S, Nat.Prime p), ((range N).filter (fun i => (a (i+3)).primeFactors ⊆ S)).card ≤ (12*s^2+2)^S.card) := by
  intro window core

  let choices (l : List ℕ) : Set ℕ :=
    {k | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 1 0) ∧
      IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}
  let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))

  obtain ⟨_, _, _, state_length, _, _, _⟩ :
      (∀ (n : ℕ) (_hn : 1 ≤ n), 0 < a n) ∧
      (Set.InjOn a (Set.Ici 1)) ∧
      (∀ (l : List ℕ) (_hl : 2 ≤ l.length) (_hp : ∀ x ∈ l, 0 < x), nextTerm l ∈ choices l ∧ ∀ m ∈ choices l, nextTerm l ≤ m) ∧
      (∀ (n : ℕ), (st n).length = n+2) ∧
      (∀ (n : ℕ), (st n).Nodup ∧ ∀ x ∈ st n, 0 < x) ∧
      (∀ (n : ℕ), a (n+3) = nextTerm (st n)) ∧
      (∀ (n q : ℕ) (_hq : q.Prime)
          (_hfresh : ∀ v ∈ st n, ¬ q ∣ v) (_hnew : q ∣ a (n+3)), a (n+3) = ∏ p ∈ Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors, p) := greedyHistory

  obtain ⟨pos, distinct, _, _, smaller, prefix_support, level, _, level_card⟩ :
      (∀ (n : ℕ), 0 < a (n+1)) ∧
      (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
      (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
      (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
      (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
          (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
      (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
      (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
      (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := windows

  obtain ⟨_, more_primes⟩ :
      (∀ (K : ℕ), ∃ C D : ℕ, 1 ≤ C ∧ ∀ d ≥ D, ∃ h : ℕ, d ≤ h ∧
            (Nat.primesLE d).card * K ≤ (Nat.primesLE h \ Nat.primesLE d).card ∧
            primorial h ≤ (primorial d)^C) ∧
      (∀ {s d : ℕ} (_hs : 16 ≤ s) (_hd : (Nat.primesLE d).card ≤ 2^s), ∃ h : ℕ, d ≤ h ∧ (Nat.primesLE h \ Nat.primesLE d).card = s ∧ h ≤ 2^(4*s)) := availablePrimes

  obtain grid :
      (∀ (P : Finset ℕ) (_hp : ∀ p ∈ P, Nat.Prime p) (t : ℕ), ∃ G : Finset ℕ, G.card = t ^ P.card ∧ ∀ x ∈ G,
            0 < x ∧ x ≤ (∏ p ∈ P, p)^t ∧ x.primeFactors ⊆ P) := exponentGrid

  have fixed_product {u v h : ℕ} (hu : 0 < u) (hv : 0 < v)
      (hb : (u*v).primeFactors ⊆ Nat.primesLE h) :
      let c := ∏ p ∈ Nat.primesLE h \ (u*v).primeFactors, p
      0 < c ∧
        ∀ x : ℕ, 0 < x → x.primeFactors ⊆ Nat.primesLE h →
        Disjoint x.primeFactors u.primeFactors → Good u v (c*x) := by
    intro w
    let D := Nat.primesLE h \ (u*v).primeFactors
    let c := ∏ p ∈ D, p
    have hd : ∀ p ∈ D, Nat.Prime p :=
      fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    have hc : 0 < c := prod_pos (fun p hp => (hd p hp).pos)
    have hf : c.primeFactors = D := Nat.primeFactors_prod hd
    refine ⟨hc,?_⟩
    intro x hx hs hr
    have hcx := Nat.mul_pos hc hx
    have he : (c*x).primeFactors = D ∪ x.primeFactors := by
      rw [Nat.primeFactors_mul hc.ne' hx.ne',hf]
    constructor
    · rw [←Nat.disjoint_primeFactors hcx.ne' hu.ne',he,Finset.disjoint_left]
      intro p hp hpu
      rcases mem_union.mp hp with hp|hp
      · apply (mem_sdiff.mp hp).2
        rw [Nat.primeFactors_mul hu.ne' hv.ne']
        exact mem_union_left _ hpu
      exact (Finset.disjoint_left.mp hr) hp hpu
    · apply prefix_support.mpr
      refine ⟨h,?_⟩
      change (u*v*(c*x)).primeFactors = _
      rw [Nat.primeFactors_mul (Nat.mul_pos hu hv).ne' hcx.ne',he,←union_assoc,
        show (u*v).primeFactors ∪ D = Nat.primesLE h from union_sdiff_of_subset hb]
      exact union_eq_left.mpr hs

  have core_dvd (n : ℕ) : core n ∣ rad (a (n+3)) := by
    apply prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    unfold window at h; rw [Nat.primeFactors_mul (Nat.mul_pos (pos n) (pos (n+1))).ne' (pos (n+2)).ne'] at h
    exact (mem_union.mp h).resolve_left h'

  have extend_core {n s d h : ℕ} (hd : (window n).primeFactors = Nat.primesLE d)
      (hu : d ≤ h) (hs : (Nat.primesLE h \ Nat.primesLE d).card = s) (hn : n+2 < 2^s) :
      a (n+3) ≤ core n * (h^s * (h^s)^2) := by
    let x := a (n+1)
    let y := a (n+2)
    let E := (x*y).primeFactors
    let D := Nat.primesLE d \ E
    let P := Nat.primesLE h \ Nat.primesLE d
    let Q := ∏ p ∈ P, p
    have hx : 0 < x := pos n
    have hy : 0 < y := pos (n+1)
    have hed : E ⊆ Nat.primesLE d := by
      rw [←hd]; unfold window; rw [Nat.primeFactors_mul (Nat.mul_pos hx hy).ne' (pos (n+2)).ne']
      exact subset_union_left
    have hP : ∀ p ∈ P, Nat.Prime p := fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    have hb : Q ≤ h^s := by
      rw [←hs,←prod_const]
      exact prod_le_prod' (fun p hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1)
    have heq : Nat.primesLE h \ E = D ∪ P := by
      have hsu := Nat.primesLE_mono hu
      ext p
      simp only [D,P,mem_sdiff,mem_union]
      have := @hed p
      have := @hsu p
      tauto
    have hdis : Disjoint D P := by
      apply disjoint_left.mpr
      intro p hp hpp
      exact (mem_sdiff.mp hpp).2 (mem_sdiff.mp hp).1
    let c := ∏ p ∈ Nat.primesLE h \ E, p
    have hcx : c = core n * Q := by
      unfold c core
      rw [hd,heq,prod_union hdis]
    obtain ⟨hc,hf⟩ := fixed_product hx hy (hed.trans (Nat.primesLE_mono hu))
    have hsep : Disjoint P x.primeFactors := by
      apply disjoint_left.mpr
      intro p hp hpx
      apply (mem_sdiff.mp hp).2
      apply hed
      unfold E
      rw [Nat.primeFactors_mul hx.ne' hy.ne']
      exact mem_union_left _ hpx
    obtain ⟨G,hcard,hG⟩ := grid P hP 2
    obtain ⟨x,hx,hnew⟩ : ∃ x ∈ G, c*x ∉ st n := by
      by_contra! hbad
      have hh : G.card ≤ (st n).toFinset.card := by
        apply card_le_card_of_injOn (fun x => c*x)
        · intro x hx
          exact List.mem_toFinset.mpr (hbad x hx)
        exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h
      have hj := hh.trans (List.toFinset_card_le _)
      rw [state_length,hcard,hs] at hj
      exact hn.not_ge hj
    obtain ⟨hp,hu,hsub⟩ := hG x hx
    have hg := hf x hp (Subset.trans hsub sdiff_subset) (Disjoint.mono_left hsub hsep)
    refine (smaller (k:=c*x) (Nat.mul_pos hc hp) hnew hg).trans ?_
    rw [hcx,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb (hu.trans (Nat.pow_le_pow_left hb _)))

  have pointwise {n s : ℕ} (hs : 16 ≤ s) (hn : n+2 < 2^s) :
      a (n+3) ≤ core n * 2^(12*s^2) := by
    obtain ⟨d,hd⟩ := level n
    obtain ⟨h,hu,hh,hb⟩ := more_primes hs ((level_card hd).trans hn.le)
    refine (extend_core hd hu hh hn).trans (Nat.mul_le_mul_left _ ?_)
    have ht := Nat.pow_le_pow_left hb s
    refine (Nat.mul_le_mul ht (Nat.pow_le_pow_left ht 2)).trans_eq ?_
    rw [← pow_mul, ←pow_mul, ←pow_add]
    congr 1
    ring

  have exponent_bound {n s p : ℕ} (hs : 16 ≤ s) (hn : n+2 < 2^s) (hp : p.Prime) :
      (a (n+3)).factorization p ≤ 12*s^2+1 := by
    have hc : Squarefree (core n) := by
      obtain ⟨d,hd⟩ := level n
      apply (squarefree_primorial d).squarefree_of_dvd
      unfold core
      rw [hd,primorial_eq_prod_primesLE]
      exact prod_dvd_prod_of_subset _ _ _ sdiff_subset
    obtain ⟨y,hy⟩ := (core_dvd n).trans (Nat.prod_primeFactors_dvd _)
    have hcy := pointwise hs hn
    have hpos := pos (n+2)
    rw [hy] at hcy hpos
    have h : y ≤ p^(12*s^2) :=
      (Nat.le_of_mul_le_mul_left hcy (Nat.pos_of_mul_pos_right hpos)).trans (Nat.pow_le_pow_left hp.two_le _)
    rw [hy,Nat.factorization_mul hc.ne_zero (Nat.pos_of_mul_pos_left hpos).ne',Finsupp.add_apply,
      add_comm]
    exact Nat.add_le_add (Nat.factorization_le_of_le_pow h) (hc.natFactorization_le_one p)

  have constant_support {N s : ℕ} (hs : 16 ≤ s) (hn : N+2 ≤ 2^s)
      {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
      ((range N).filter (fun i => (a (i+3)).primeFactors ⊆ S)).card ≤ (12*s^2+2)^S.card := by
    let T := (range N).filter fun i => (a (i+3)).primeFactors ⊆ S
    have bound (i : ↥T) (p : ↥S) : (a (i.val+3)).factorization p.val < 12*s^2+2 := by
      have := mem_range.mp (mem_filter.mp i.property).1
      exact Nat.lt_succ_of_le (exponent_bound hs (by omega) (hp _ p.property))
    let f : ↥T → ↥S → Fin (12*s^2+2) := fun i p => ⟨_,bound i p⟩
    have inj : Function.Injective f := by
      intro i j hij
      have he : a (i.val+3) = a (j.val+3) := by
        apply Nat.eq_of_factorization_eq (pos (i.val+2)).ne' (pos (j.val+2)).ne'
        intro p
        by_cases h : p ∈ S
        · exact congrArg Fin.val (congrFun hij ⟨p,h⟩)
        have hz (u : ↥T) : (a (u.val+3)).factorization p = 0 := by
          by_contra hne
          exact h ((mem_filter.mp u.property).2 (Finsupp.mem_support_iff.mpr hne))
        rw [hz,hz]
      have h := distinct (i:=i.val+2) (j:=j.val+2) he
      exact Subtype.ext (Nat.add_right_cancel h)
    simpa only [T,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
      Fintype.card_le_of_injective f inj

  exact ⟨@core_dvd, @pointwise, @exponent_bound, @constant_support⟩

/- Auxiliary growth estimates. Code the quotients of the exponents by a single small integer. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem digitBounds :
    (∀ {S T : Finset ℕ} {L b N : ℕ} (_hl : 0 < L)
        (_hf : ∀ i ∈ T, (a (i+3)).primeFactors ⊆ S)
        (_hb : ∀ i ∈ T, ∀ u : ℕ, u^L ≤ a (i+3) → u^b ≤ N), ∃ U : ℕ, U^b ≤ N ∧ T.card ≤ L^S.card * U ∨ T.card = 0) ∧
    (∀ {d h n t : ℕ} (_hdh : d ≤ h)
        (_ht : n+2 < t^(Nat.primesLE h \ Nat.primesLE d).card)
        (_ha : (a (n+1)*a (n+2)).primeFactors ⊆ Nat.primesLE d), a (n+3) ≤ (primorial h)^(t+1)) ∧
    (∀ (A D : ℕ) (_ha : 1 ≤ A) (_hd : 1 ≤ D), ∃ B, ∀ N ≥ B, ∀ d : ℕ, primorial d ≤ N^D → A^(Nat.primesLE d).card ≤ N) ∧
    (∀ (r N : ℕ) (_hr : 1 ≤ r), ∃ z : ℕ, 1 ≤ z ∧ z^r ≤ N+1 ∧ N+1 < (z+1)^r) ∧
    (∀ {M K k N z : ℕ} (_hn : 2 ≤ N) (_hz : 1 ≤ z)
        (_h1 : ((3*M)^K)^k ≤ N) (_h2 : z^(k*K) ≤ N+1), ((M*(z+2))^k)^K ≤ N^3) := by
  let choices (l : List ℕ) : Set ℕ :=
    {k | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 1 0) ∧
      IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}
  let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
  let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))

  obtain ⟨_, _, _, state_length, _, _, _⟩ :
      (∀ (n : ℕ) (_hn : 1 ≤ n), 0 < a n) ∧
      (Set.InjOn a (Set.Ici 1)) ∧
      (∀ (l : List ℕ) (_hl : 2 ≤ l.length) (_hp : ∀ x ∈ l, 0 < x), nextTerm l ∈ choices l ∧ ∀ m ∈ choices l, nextTerm l ≤ m) ∧
      (∀ (n : ℕ), (st n).length = n+2) ∧
      (∀ (n : ℕ), (st n).Nodup ∧ ∀ x ∈ st n, 0 < x) ∧
      (∀ (n : ℕ), a (n+3) = nextTerm (st n)) ∧
      (∀ (n q : ℕ) (_hq : q.Prime)
          (_hfresh : ∀ v ∈ st n, ¬ q ∣ v) (_hnew : q ∣ a (n+3)), a (n+3) = ∏ p ∈ Nat.primesLE q \ ((st n).getD 1 0 * (st n).getD 0 0).primeFactors, p) := greedyHistory

  obtain ⟨pos, distinct, _, _, smaller, prefix_support, _, _, _⟩ :
      (∀ (n : ℕ), 0 < a (n+1)) ∧
      (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
      (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
      (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
      (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
          (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
      (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
      (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
      (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := windows

  obtain grid :
      (∀ (P : Finset ℕ) (_hp : ∀ p ∈ P, Nat.Prime p) (t : ℕ), ∃ G : Finset ℕ, G.card = t ^ P.card ∧ ∀ x ∈ G,
            0 < x ∧ x ≤ (∏ p ∈ P, p)^t ∧ x.primeFactors ⊆ P) := exponentGrid

  have product_covers {u v h : ℕ} (hu : 0 < u) (hv : 0 < v)
      (hb : (u*v).primeFactors ⊆ Nat.primesLE h) :
      ∃ c : ℕ, 0 < c ∧ c ≤ primorial h ∧
        ∀ x : ℕ, 0 < x → x.primeFactors ⊆ Nat.primesLE h →
        Disjoint x.primeFactors u.primeFactors → Good u v (c*x) := by
    let D := Nat.primesLE h \ u.primeFactors
    let c := ∏ p ∈ D, p
    have hd : ∀ p ∈ D, Nat.Prime p :=
      fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    have hc : 0 < c := prod_pos (fun p hp => (hd p hp).pos)
    have hf : c.primeFactors = D := Nat.primeFactors_prod hd
    have hl : c ≤ primorial h := by
      apply Nat.le_of_dvd (primorial_pos h)
      rw [primorial_eq_prod_primesLE]
      exact prod_dvd_prod_of_subset _ _ id sdiff_subset
    refine ⟨c,hc,hl,?_⟩
    intro x hx hs hr
    have hcx := Nat.mul_pos hc hx
    have he : (c*x).primeFactors = D ∪ x.primeFactors := by
      rw [Nat.primeFactors_mul hc.ne' hx.ne',hf]
    constructor
    · rw [←Nat.disjoint_primeFactors hcx.ne' hu.ne',he,Finset.disjoint_left]
      intro p hp hpu
      rcases mem_union.mp hp with hp|hp
      · exact (mem_sdiff.mp hp).2 hpu
      exact (Finset.disjoint_left.mp hr) hp hpu
    · apply prefix_support.mpr
      refine ⟨h,?_⟩
      rw [Nat.primeFactors_mul (Nat.mul_pos hu hv).ne' hcx.ne',he]
      refine Subset.antisymm (union_subset hb (union_subset sdiff_subset hs)) ?_
      intro p hp
      by_cases ha : p ∈ u.primeFactors
      · apply mem_union_left
        rw [Nat.primeFactors_mul hu.ne' hv.ne']
        exact mem_union_left _ ha
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hp,ha⟩))

  have split_digits {S : Finset ℕ} {x L : ℕ} (hx : 0 < x)
      (hs : x.primeFactors ⊆ S) (hl : 0 < L) :
      ∃ u : ℕ, ∃ f : ↥S → Fin L, 0 < u ∧ u^L ≤ x ∧
        (∏ p : ↥S, (p:ℕ)^(f p).val) * u^L = x := by
    let u := ∏ p : ↥S, (p:ℕ)^(x.factorization p / L)
    let f : ↥S → Fin L := fun p => ⟨x.factorization p % L,Nat.mod_lt _ hl⟩
    have he : (∏ p : ↥S, (p:ℕ)^(f p).val) * u^L = x := by
      unfold u
      rw [←Finset.prod_pow,←prod_mul_distrib]
      calc
        _ = ∏ p : ↥S, (p:ℕ)^(x.factorization p) := by
          apply prod_congr rfl
          intro p _
          rw [←pow_mul,←pow_add, Nat.mul_comm (x.factorization p / L)]
          exact congrArg ((p:ℕ) ^ ·) (Nat.mod_add_div _ _)
        _ = ∏ p ∈ S, p^(x.factorization p) := prod_attach S (fun p => p^(x.factorization p))
        _ = ∏ p ∈ x.primeFactors, p^(x.factorization p) := by
          symm
          apply prod_subset hs
          intro p _ hp
          have hz : x.factorization p = 0 := by
            by_contra he
            exact hp (Finsupp.mem_support_iff.mpr he)
          rw [hz,pow_zero]
        _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
    have hp : 0 < u := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_pow hl.ne',mul_zero] at he
      omega
    exact ⟨u,f,hp,Nat.le_of_dvd hx ⟨_,by rw [mul_comm,he]⟩,he⟩

  have count_digits {S T : Finset ℕ} {L b N : ℕ} (hl : 0 < L)
      (hf : ∀ i ∈ T, (a (i+3)).primeFactors ⊆ S)
      (hb : ∀ i ∈ T, ∀ u : ℕ, u^L ≤ a (i+3) → u^b ≤ N) :
      ∃ U : ℕ, U^b ≤ N ∧ T.card ≤ L^S.card * U ∨ T.card = 0 := by
    by_cases h : T.Nonempty
    · have hd (i : ↥T) := split_digits (pos (i.val+2)) (hf _ i.property) hl
      choose u f hu using hd
      obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset ↥T) u
        (by obtain ⟨j,hj⟩ := h; exact ⟨⟨j,hj⟩,mem_univ _⟩)
      refine ⟨u i,Or.inl ⟨hb _ i.property _ (hu i).2.1,?_⟩⟩
      let g : ↥T → (↥S → Fin L) × Fin (u i) :=
        fun j => (f j,⟨u j - 1,by have := (hu j).1;have := hmax j (mem_univ _);omega⟩)
      have hinj : Function.Injective g := by
        intro j k he
        have hff : f j = f k := congrArg Prod.fst he
        have hu' : u j = u k := by
          have h1 : u j-1 = u k-1 := congrArg (fun p => p.2.val) he
          have := (hu j).1
          have := (hu k).1
          omega
        have hx : a (j.val+3) = a (k.val+3) := by
          rw [←(hu j).2.2,←(hu k).2.2,hu',hff]
        exact Subtype.ext (Nat.add_right_cancel (distinct (i:=j.val+2) (j:=k.val+2) hx))
      simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
        using Fintype.card_le_of_injective g hinj
    exact ⟨0,Or.inr (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))⟩

  have scale_bound {d h n t : ℕ} (hdh : d ≤ h)
      (ht : n+2 < t^(Nat.primesLE h \ Nat.primesLE d).card)
      (ha : (a (n+1)*a (n+2)).primeFactors ⊆ Nat.primesLE d) : a (n+3) ≤ (primorial h)^(t+1) := by
    let P := Nat.primesLE h \ Nat.primesLE d
    have hd := Nat.primesLE_mono hdh
    have hs : P ⊆ Nat.primesLE h := sdiff_subset
    have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ d < p := by
      have hq := Nat.prime_of_mem_primesLE (hs hp)
      exact ⟨hq,lt_of_not_ge fun hl => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hl,hq⟩)⟩
    have hprod : ∏ p ∈ P, p ≤ primorial h := by
      apply Nat.le_of_dvd (primorial_pos h)
      rw [primorial_eq_prod_primesLE]
      exact prod_dvd_prod_of_subset _ _ id hs
    obtain ⟨c,hc,hl,hf⟩ := product_covers (pos n) (pos (n+1)) (ha.trans hd)
    have hsep : Disjoint P (a (n+1)).primeFactors := by
      apply Finset.disjoint_left.mpr
      intro p hp hh
      apply (hP p hp).2.not_ge
      apply (Nat.mem_primesLE.mp (ha _)).1
      rw [Nat.primeFactors_mul (pos n).ne' (pos (n+1)).ne']
      exact mem_union_left _ hh
    obtain ⟨G,hcard,hG⟩ := grid P (fun p hp => (hP _ hp).1) t
    obtain ⟨x,hx,hnew⟩ : ∃ x ∈ G, c*x ∉ st n := by
      by_contra! hbad
      have hh : G.card ≤ (st n).toFinset.card := by
        apply card_le_card_of_injOn (fun x => c*x)
        · intro x hx
          exact List.mem_toFinset.mpr (hbad x hx)
        exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h
      have hj := hh.trans (List.toFinset_card_le _)
      rw [state_length,hcard] at hj
      exact ht.not_ge hj
    obtain ⟨hp,hu,hsub⟩ := hG x hx
    refine (smaller (Nat.mul_pos hc hp) hnew (hf x hp (hsub.trans hs)
      (Disjoint.mono_left hsub hsep))).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul hl (hu.trans (Nat.pow_le_pow_left hprod _))

  have fixed_cost (A D : ℕ) (ha : 1 ≤ A) (hd : 1 ≤ D) :
      ∃ B, ∀ N ≥ B, ∀ d : ℕ, primorial d ≤ N^D → A^(Nat.primesLE d).card ≤ N := by
    let X := A^(D+D)
    have hx : 1 ≤ X := Nat.pow_pos ha
    refine ⟨X^X,?_⟩
    intro N hn d h
    let S := Nat.primesLE d
    let T := S.filter fun p => p ≤ X
    have hc : T.card ≤ X := by
      have hsub : T ⊆ Icc 1 X := by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,hp'⟩
      simpa using card_le_card hsub
    have ht : X^T.card ≤ N := (Nat.pow_le_pow_right hx hc).trans hn
    have hs : X^(S \ T).card ≤ primorial d := by
      have he : ∏ p ∈ S \ T, p ≤ primorial d := by
        apply Nat.le_of_dvd (primorial_pos d)
        rw [primorial_eq_prod_primesLE]
        exact prod_dvd_prod_of_subset _ _ id sdiff_subset
      apply le_trans _ he
      rw [←prod_const]
      apply prod_le_prod'
      intro p hp
      exact (lt_of_not_ge (fun hh => (mem_sdiff.mp hp).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hh⟩))).le
    have hn' : N ≤ N^D := Nat.le_self_pow (by omega) _
    have hb : X^S.card ≤ N^(D+D) := by
      rw [←card_sdiff_add_card_eq_card (show T ⊆ S from filter_subset ..),pow_add,pow_add]
      exact Nat.mul_le_mul (hs.trans h) (ht.trans hn')
    apply le_of_pow_le_pow_left₀ (n:=D+D) (by omega) (by omega)
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact hb

  have side (r N : ℕ) (hr : 1 ≤ r) :
      ∃ z : ℕ, 1 ≤ z ∧ z^r ≤ N+1 ∧ N+1 < (z+1)^r := by
    have ex : ∃ z : ℕ, N+1 < (z+1)^r :=
      ⟨N+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by omega) _)⟩
    let z := Nat.find ex
    have hz : N+1 < (z+1)^r := Nat.find_spec ex
    have hl : 1 ≤ z := by
      by_contra! hh
      rw [show z = 0 by omega,zero_add,one_pow] at hz
      omega
    refine ⟨z,hl,?_,hz⟩
    have hn : z-1 < z := by omega
    have := Nat.find_min ex hn
    rwa [Nat.sub_add_cancel hl,not_lt] at this

  have cost_bound {M K k N z : ℕ} (hn : 2 ≤ N) (hz : 1 ≤ z)
      (h1 : ((3*M)^K)^k ≤ N) (h2 : z^(k*K) ≤ N+1) :
      ((M*(z+2))^k)^K ≤ N^3 := by
    have h : M*(z+2) ≤ 3*M*z := by
      rw [mul_right_comm 3 M z, mul_comm _ M]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ ((3*M*z)^k)^K := Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
      _ = ((3*M)^K)^k*z^(k*K) := by
        rw [← pow_mul,mul_pow,←pow_mul,mul_comm K k]
      _ ≤ N*(N+1) := Nat.mul_le_mul h1 h2
      _ ≤ N^3 := by
        rw [show 3=2+1 from rfl,pow_succ']
        exact Nat.mul_le_mul_left _ (by nlinarith)

  exact ⟨@count_digits, @scale_bound, @fixed_cost, @side, @cost_bound⟩

/- Unconditionally, any polynomial bound on the radical of a triple misses all but a subpower number of starts. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem tripleGrowth :
    let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
    let low (d N : ℕ) :=
      (range N).filter fun n => (window n).primeFactors ⊆ Nat.primesLE d
    let modest (D N : ℕ) :=
      (range N).filter (fun n => rad (window n) ≤ N^D)
    (∀ (D b : ℕ) (_hd : 1 ≤ D) (_hb : 1 ≤ b), ∃ B, ∀ N ≥ B, (modest D N).card ^ b ≤ N) ∧
    (∀ (D b : ℕ) (_hd : 1 ≤ D) (_hb : 1 ≤ b), ∃ B d₀, ∀ N ≥ B, ∀ d ≥ d₀, primorial d ≤ N^D → (low d N).card^b ≤ N) := by
  intro window low modest

  let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))

  obtain ⟨pos, _, _, _, _, _, level, _, _⟩ :
      (∀ (n : ℕ), 0 < a (n+1)) ∧
      (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
      (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
      (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
      (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
          (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
      (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
      (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
      (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := windows

  obtain ⟨stretch, _⟩ :
      (∀ (K : ℕ), ∃ C D : ℕ, 1 ≤ C ∧ ∀ d ≥ D, ∃ h : ℕ, d ≤ h ∧
            (Nat.primesLE d).card * K ≤ (Nat.primesLE h \ Nat.primesLE d).card ∧
            primorial h ≤ (primorial d)^C) ∧
      (∀ {s d : ℕ} (_hs : 16 ≤ s) (_hd : (Nat.primesLE d).card ≤ 2^s), ∃ h : ℕ, d ≤ h ∧ (Nat.primesLE h \ Nat.primesLE d).card = s ∧ h ≤ 2^(4*s)) := availablePrimes

  obtain ⟨count_digits, scale_bound, fixed_cost, side, cost_bound⟩ :
      (∀ {S T : Finset ℕ} {L b N : ℕ} (_hl : 0 < L)
          (_hf : ∀ i ∈ T, (a (i+3)).primeFactors ⊆ S)
          (_hb : ∀ i ∈ T, ∀ u : ℕ, u^L ≤ a (i+3) → u^b ≤ N), ∃ U : ℕ, U^b ≤ N ∧ T.card ≤ L^S.card * U ∨ T.card = 0) ∧
      (∀ {d h n t : ℕ} (_hdh : d ≤ h)
          (_ht : n+2 < t^(Nat.primesLE h \ Nat.primesLE d).card)
          (_ha : (a (n+1)*a (n+2)).primeFactors ⊆ Nat.primesLE d), a (n+3) ≤ (primorial h)^(t+1)) ∧
      (∀ (A D : ℕ) (_ha : 1 ≤ A) (_hd : 1 ≤ D), ∃ B, ∀ N ≥ B, ∀ d : ℕ, primorial d ≤ N^D → A^(Nat.primesLE d).card ≤ N) ∧
      (∀ (r N : ℕ) (_hr : 1 ≤ r), ∃ z : ℕ, 1 ≤ z ∧ z^r ≤ N+1 ∧ N+1 < (z+1)^r) ∧
      (∀ {M K k N z : ℕ} (_hn : 2 ≤ N) (_hz : 1 ≤ z)
          (_h1 : ((3*M)^K)^k ≤ N) (_h2 : z^(k*K) ≤ N+1), ((M*(z+2))^k)^K ≤ N^3) := digitBounds

  have root_le {x u N z K C D : ℕ} (hd : 1 ≤ D) (hc : 1 ≤ C)
      (hu : u^((K*(D*C))*(z+2)) ≤ x) (hx : x ≤ ((N^D)^C)^(z+2)) :
      u^K ≤ N := by
    have h := hu.trans hx
    rw [Nat.mul_assoc,pow_mul u K,←pow_mul N,←pow_mul N] at h
    exact le_of_pow_le_pow_left₀ (n:=D*C*(z+2)) (by positivity) (by omega) h

  have scaled_low (D b : ℕ) (hd : 1 ≤ D) (hb : 1 ≤ b) :
      ∃ B d₀, ∀ N ≥ B, ∀ d ≥ d₀, primorial d ≤ N^D → (low d N).card^b ≤ N := by
    let K := b*4
    have hk : 1 ≤ K := by unfold K;omega
    obtain ⟨C,H,hc,hs⟩ := stretch K
    let M := K*(D*C)
    have hm : 1 ≤ M := Nat.mul_pos hk (Nat.mul_pos hd hc)
    obtain ⟨B,hB⟩ := fixed_cost ((3*M)^K) D (Nat.pow_pos (Nat.mul_pos (by decide) hm)) hd
    refine ⟨B+2,H+2,?_⟩
    intro N hN d hd' hrad
    let S := Nat.primesLE d
    let k := S.card
    have hp : 1 ≤ k := card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
    obtain ⟨h,hdh,he,hc'⟩ := hs d (by omega)
    obtain ⟨z,hz,hleft,hright⟩ := side (k*K) N (Nat.mul_pos hp hk)
    have hnew : N+1 < (z+1)^(Nat.primesLE h \ S).card :=
      hright.trans_le (Nat.pow_le_pow_right (by omega) he)
    let T := low d N
    have Ht (i : ℕ) (hi : i ∈ T) :
        i < N ∧ ((a (i+1)*a (i+2)).primeFactors ∪ (a (i+3)).primeFactors) ⊆ S := by
      obtain ⟨hr,hf⟩ := mem_filter.mp hi
      unfold window at hf; rw [Nat.primeFactors_mul (Nat.mul_pos (pos i) (pos (i+1))).ne' (pos (i+2)).ne'] at hf
      exact ⟨mem_range.mp hr,hf⟩
    have hf (i : ℕ) (hi : i ∈ T) : (a (i+3)).primeFactors ⊆ S :=
      Subset.trans subset_union_right (Ht i hi).2
    have hval (i : ℕ) (hi : i ∈ T) (u : ℕ) (hu : u^(M*(z+2)) ≤ a (i+3)) :
        u^K ≤ N := by
      obtain ⟨hl,hg⟩ := Ht i hi
      have hv := scale_bound (n:=i) (t:=z+1) hdh ((show i+2 ≤ N+1 by omega).trans_lt hnew)
        (Subset.trans subset_union_left hg)
      exact root_le hd hc hu (hv.trans (Nat.pow_le_pow_left
        (hc'.trans (Nat.pow_le_pow_left hrad _)) _))
    obtain ⟨U,hU|hU⟩ := count_digits (by positivity : 0 < M*(z+2)) hf hval
    · have hu := cost_bound (by omega : 2 ≤ N) hz (hB N (by omega) d hrad) hleft
      apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by omega)
      rw [←pow_mul]
      refine (Nat.pow_le_pow_left hU.2 K).trans ?_
      rw [mul_pow]
      exact (Nat.mul_le_mul hu hU.1).trans_eq (pow_succ N 3).symm
    · rw [hU,zero_pow (by omega : b ≠ 0)]
      exact Nat.zero_le _

  have uniform_primorial (D b : ℕ) (hd : 1 ≤ D) (hb : 1 ≤ b) :
      ∃ B, ∀ N ≥ B, (modest D N).card ^ b ≤ N := by
    obtain ⟨B,d₀,hB⟩ := scaled_low D b hd hb
    refine ⟨B + primorial d₀,?_⟩
    intro N hN
    have h0 : primorial d₀ ≤ N^D :=
      (show primorial d₀ ≤ N by omega).trans (Nat.le_self_pow (by omega) _)
    choose f hf using level
    let d := max d₀ ((modest D N).sup f)
    have hprim : primorial d ≤ N^D := by
      by_cases he : (modest D N).sup f ≤ d₀
      · rwa [show d=d₀ from max_eq_left he]
      have hh : (modest D N).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h,sup_empty] at he
        exact he (Nat.zero_le _)
      obtain ⟨i,hi,heq⟩ := exists_mem_eq_sup _ hh f
      rw [show d = f i from (max_eq_right (le_of_not_ge he)).trans heq,
        primorial_eq_prod_primesLE,←hf i]
      exact (mem_filter.mp hi).2
    have hsub : modest D N ⊆ low d N := by
      intro i hi
      refine mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩
      rw [hf i]
      exact Nat.primesLE_mono ((le_sup (f:=f) hi).trans (le_max_right ..))
    exact (Nat.pow_le_pow_left (card_le_card hsub) b).trans
      (hB N (by omega) d (le_max_left ..) hprim)

  exact ⟨@uniform_primorial, @scaled_low⟩

/- The frequency of each prime is between one third and one half, up to subpower errors. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem primeFrequencies :
    let count (p N : ℕ) := ((range N).filter fun i => p ∣ a (i+1)).card
    (∀ {p : ℕ} (_hp : p.Prime) (b : ℕ), ∃ B, ∀ N ≥ B, (N-(3*count p N+2))^b ≤ N ∧ 2*count p N ≤ N+2) := by
  intro count

  let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
  let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))
  let low (d N : ℕ) :=
    (range N).filter fun n => (window n).primeFactors ⊆ Nat.primesLE d
  let modest (D N : ℕ) :=
    (range N).filter (fun n => rad (window n) ≤ N^D)
  let mark (p i : ℕ) : ℕ := if p ∣ a (i+1) then 1 else 0
  let loss (d i : ℕ) : ℕ :=
    if (window i).primeFactors ⊆ Nat.primesLE d then 1 else 0

  obtain ⟨_, _, _, pick, _, _, _, below_of_absent, _⟩ :
      (∀ (n : ℕ), 0 < a (n+1)) ∧
      (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
      (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
      (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
      (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
          (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
      (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
      (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
      (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := windows

  obtain ⟨_, scaled_low⟩ :
      (∀ (D b : ℕ) (_hd : 1 ≤ D) (_hb : 1 ≤ b), ∃ B, ∀ N ≥ B, (modest D N).card ^ b ≤ N) ∧
      (∀ (D b : ℕ) (_hd : 1 ≤ D) (_hb : 1 ≤ b), ∃ B d₀, ∀ N ≥ B, ∀ d ≥ d₀, primorial d ≤ N^D → (low d N).card^b ≤ N) := tripleGrowth

  have thin (d b : ℕ) : ∃ B : ℕ, ∀ N ≥ B, (low d N).card ^ b ≤ N := by
    by_cases hz : b = 0
    · subst b
      exact ⟨1,fun N hN => by simpa using hN⟩
    obtain ⟨B,d₀,hB⟩ := scaled_low 1 b (by decide) (by omega)
    refine ⟨B + primorial (max d d₀),?_⟩
    intro N hN
    have hsub : low d N ⊆ low (max d d₀) N := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,Subset.trans h' (Nat.primesLE_mono (le_max_left ..))⟩
    exact (Nat.pow_le_pow_left (card_le_card hsub) b).trans
      (hB N (by omega) (max d d₀) (le_max_right ..) (by rw [pow_one]; omega))

  have mark_le (p i : ℕ) : mark p i ≤ 1 := by unfold mark;split <;> omega

  have count_step (p n : ℕ) : count p (n+1) = count p n + mark p n := by
    unfold count mark
    rw [range_add_one,filter_insert]
    by_cases h : p ∣ a (n+1)
    · rw [if_pos h,if_pos h,card_insert_of_notMem (by simp)]
    · rw [if_neg h,if_neg h,add_zero]

  have low_step (d n : ℕ) : (low d (n+1)).card = (low d n).card + loss d n := by
    unfold low loss
    rw [range_add_one,filter_insert]
    split
    · exact card_insert_of_notMem (by simp)
    · exact (add_zero _).symm

  have local_bound {p : ℕ} (hp : p.Prime) (n : ℕ) :
      1 ≤ mark p n + mark p (n+1) + mark p (n+2) + loss p n := by
    by_cases h : p ∣ window n
    · unfold window at h
      rw [hp.dvd_mul,hp.dvd_mul] at h
      unfold mark
      simp only [Nat.add_assoc,Nat.reduceAdd]
      split_ifs <;> omega
    · unfold loss
      rw [if_pos (below_of_absent hp h)]
      omega

  have count_lower {p : ℕ} (hp : p.Prime) (N : ℕ) :
      N ≤ 3 * count p N + (low p N).card + 2 := by
    suffices ∀ n, n ≤ count p n + count p (n+1) + count p (n+2) + (low p n).card by
      have h := this N
      rw [count_step p (N+1),count_step p N] at h
      by_cases hz : N = 0
      · omega
      have hx := this (N-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hx
      rw [show N-1+2 = N+1 by omega,count_step p N] at hx
      have hl := low_step p (N-1)
      have hc := count_step p (N-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hl hc
      have := mark_le p N
      omega
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h := local_bound hp n
      rw [count_step p (n+2),low_step]
      have := count_step p n
      have := count_step p (n+1)
      omega

  have avoid_two {p : ℕ} (hp : p.Prime) (n : ℕ) :
      mark p n + mark p (n+2) ≤ 1 := by
    have h : ¬ (p ∣ a (n+1) ∧ p ∣ a (n+3)) :=
      fun hv => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv.2 hv.1 (pick n).1
    unfold mark
    simp only [Nat.add_assoc,Nat.reduceAdd]
    split_ifs <;> omega

  have count_upper {p : ℕ} (hp : p.Prime) (N : ℕ) :
      2*count p N ≤ N+2 := by
    suffices ∀ n, count p n + count p (n+2) ≤ n+2 by
      have h := this N
      rw [count_step p (N+1),count_step p N] at h
      omega
    intro n
    induction n with
    | zero =>
      rw [show 0+2=1+1 by decide, count_step p 1,show 1=0+1 by decide,count_step p 0]
      have h0 : count p 0 = 0 := by simp [count]
      have := mark_le p 0
      have h1 := mark_le p (0+1)
      omega
    | succ n ih =>
      rw [count_step p n,show n+1+2=n+2+1 by omega,count_step p (n+2)]
      have := avoid_two hp n
      omega

  have rates {p : ℕ} (hp : p.Prime) (b : ℕ) :
      ∃ B, ∀ N ≥ B, (N-(3*count p N+2))^b ≤ N ∧ 2*count p N ≤ N+2 := by
    obtain ⟨B,hB⟩ := thin p b
    refine ⟨B,fun N hN => ⟨?_,count_upper hp N⟩⟩
    exact (Nat.pow_le_pow_left (show N-(3*count p N+2) ≤ (low p N).card by
      have := count_lower hp N
      omega) b).trans (hB N hN)

  exact @rates

/- Any omission forces a polylogarithmic bound on the corresponding pairs. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem fewPairs :
    let pairs (d s : ℕ) :=
      (range (2^s-2)).filter fun i => IsPrimorialNum (rad (a (i+3)*a (i+4))) ∧
        Nat.Coprime (a (i+3)) d
    (∀ {m : ℕ} (_hm : 0 < m) (_hu : ∀ i, a (i+1) ≠ m), ∃ k : ℕ, ∀ s ≥ 16, s+(pairs m s).card ≤ s^k) := by
  intro pairs

  let window (n : ℕ) := a (n+1) * a (n+2) * a (n+3)
  let Good (x y k : ℕ) := Nat.Coprime k x ∧ IsPrimorialNum (rad (x*y*k))
  let core (n : ℕ) :=
    ∏ p ∈ (window n).primeFactors \ (a (n+1)*a (n+2)).primeFactors, p

  obtain ⟨pos, distinct, old, _, smaller, prefix_support, _, _, _⟩ :
      (∀ (n : ℕ), 0 < a (n+1)) ∧
      (∀ {i j : ℕ} (_he : a (i+1) = a (j+1)), i = j) ∧
      (∀ {v n : ℕ}, v ∈ st n ↔ ∃ i < n+2, a (i+1) = v) ∧
      (∀ (n : ℕ), Good (a (n+1)) (a (n+2)) (a (n+3))) ∧
      (∀ {k n : ℕ} (_hk : 0 < k) (_hv : k ∉ st n)
          (_hg : Good (a (n+1)) (a (n+2)) k), a (n+3) ≤ k) ∧
      (∀ {u : ℕ}, IsPrimorialNum (rad u) ↔ ∃ d, u.primeFactors = Nat.primesLE d) ∧
      (∀ (n : ℕ), ∃ d, (window n).primeFactors = Nat.primesLE d) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_h : ¬ p ∣ window n), (window n).primeFactors ⊆ Nat.primesLE p) ∧
      (∀ {n d : ℕ} (_hd : (window n).primeFactors = Nat.primesLE d), (Nat.primesLE d).card ≤ n+2) := windows

  obtain ⟨_, _, _, constant_support⟩ :
      (∀ (n : ℕ), core n ∣ rad (a (n+3))) ∧
      (∀ {n s : ℕ} (_hs : 16 ≤ s) (_hn : n+2 < 2^s), a (n+3) ≤ core n * 2^(12*s^2)) ∧
      (∀ {n s p : ℕ} (_hs : 16 ≤ s) (_hn : n+2 < 2^s) (_hp : p.Prime), (a (n+3)).factorization p ≤ 12*s^2+1) ∧
      (∀ {N s : ℕ} (_hs : 16 ≤ s) (_hn : N+2 ≤ 2^s)
          {S : Finset ℕ} (_hp : ∀ p ∈ S, Nat.Prime p), ((range N).filter (fun i => (a (i+3)).primeFactors ⊆ S)).card ≤ (12*s^2+2)^S.card) := multiplicities

  have pair_choice {n m : ℕ} (hm : 0 < m) (ha : IsPrimorialNum (rad (a (n+1)*a (n+2))))
      (hc : Nat.Coprime (a (n+1)) m) (hl : ¬ (a (n+1)).primeFactors ⊆ Nat.primesLE m) :
      Good (a (n+1)) (a (n+2)) m := by
    obtain ⟨d,hd⟩ := prefix_support.mp ha
    have h : m ≤ d := by
      by_contra! hdm
      apply hl
      apply Subset.trans _ (Nat.primesLE_mono hdm.le)
      rw [← hd,Nat.primeFactors_mul (pos n).ne' (pos (n+1)).ne']
      exact subset_union_left
    refine ⟨hc.symm,prefix_support.mpr ⟨d,?_⟩⟩
    rw [Nat.primeFactors_mul (Nat.mul_pos (pos n) (pos (n+1))).ne' hm.ne',hd,union_eq_left]
    intro p hp
    obtain ⟨hpr,hpv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hm hpv).trans h,hpr⟩

  have pairs_few {m s : ℕ} (hm : 0 < m) (hu : ∀ i, a (i+1) ≠ m) (hs : 16 ≤ s) :
      (pairs m s).card ≤ (12*s^2+2)^(Nat.primesLE m).card + m := by
    let N := 2^s-2
    let T := (range N).filter fun i => a (i+5) ≤ m
    have ht : T.card ≤ m := by
      have : T.card ≤ (Icc 1 m).card := by
        apply card_le_card_of_injOn (fun i => a (i+5))
        · intro i hi
          exact mem_Icc.mpr ⟨pos (i+4),(mem_filter.mp hi).2⟩
        · exact fun i _ j _ he => Nat.add_right_cancel (distinct (i:=i+4) (j:=j+4) he)
      simpa using this
    let U := (range N).filter fun i => (a (i+3)).primeFactors ⊆ Nat.primesLE m
    have hn : N+2 ≤ 2^s := by
      have := s.lt_two_pow_self
      unfold N
      omega
    have hh : U.card ≤ (12*s^2+2)^(Nat.primesLE m).card :=
      constant_support hs hn (fun _ hp => Nat.prime_of_mem_primesLE hp)
    have hsub : pairs m s ⊆ U ∪ T := by
      intro i hi
      obtain ⟨hr,ha,hc⟩ := mem_filter.mp hi
      by_cases hl : (a (i+3)).primeFactors ⊆ Nat.primesLE m
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,hl⟩)
      have hne : m ∉ st (i+2) := by
        intro hmem
        obtain ⟨j,_,h⟩ := old.mp hmem
        exact hu j h
      exact mem_union_right _ (mem_filter.mpr ⟨hr,smaller hm hne (pair_choice (n:=i+2) hm ha hc hl)⟩)
    exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hh ht))

  have slow {m : ℕ} (hm : 0 < m) (hu : ∀ i, a (i+1) ≠ m) :
      ∃ k : ℕ, ∀ s ≥ 16, s+(pairs m s).card ≤ s^k := by
    let r := (Nat.primesLE m).card
    refine ⟨4*r+m+2,?_⟩
    intro s hs
    have hs1 : 1 ≤ s := by omega
    have hg : 12*s^2+2 ≤ s^4 := by
      rw [show 4 = 2*2 by decide,pow_mul]
      nlinarith only [show 16^2 ≤ s^2 from Nat.pow_le_pow_left hs 2]
    have ht : (pairs m s).card ≤ s^(4*r) + m := by
      rw [pow_mul]
      exact (pairs_few hm hu hs).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hg r) m)
    let z := s^(4*r+m+1)
    have h1 : s ≤ z := Nat.le_self_pow (by omega) _
    have h2 : s^(4*r) ≤ z := Nat.pow_le_pow_right hs1 (by omega)
    have h3 : m ≤ z := (Nat.lt_two_pow_self (n:=m)).le.trans
      ((Nat.pow_le_pow_left (show 2 ≤ s by omega) m).trans (Nat.pow_le_pow_right hs1 (by omega)))
    have hp : 3*z ≤ z*s := by rw [mul_comm 3];exact Nat.mul_le_mul_left z (by omega)
    rw [show 4*r+m+2=4*r+m+1+1 by omega,pow_succ]
    change _ ≤ z*s
    omega

  exact @slow

/- Iteration of H2 contradicts H1 in the presence of an omission. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem coverage :
    (∀ (_h : H1) (_h' : H2) (m : ℕ) (_hm : 0 < m), ∃ n, a (n+1) = m) := by
  let pairs (d s : ℕ) :=
    (range (2^s-2)).filter fun i => IsPrimorialNum (rad (a (i+3)*a (i+4))) ∧
      Nat.Coprime (a (i+3)) d

  obtain slow :
      (∀ {m : ℕ} (_hm : 0 < m) (_hu : ∀ i, a (i+1) ≠ m), ∃ k : ℕ, ∀ s ≥ 16, s+(pairs m s).card ≤ s^k) := fewPairs

  have transfer (h : H2) (m : ℕ) (hm : 0 < m) :
      ∃ r : ℕ, 1 ≤ r ∧ ∀ s : ℕ, 16 ≤ s → s+(pairs 1 s).card ≤ (s+(pairs m s).card)^r := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h1 : m=1
      · subst m
        exact ⟨1,by decide,by simp⟩
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨d,rfl⟩ := hd
      have hd : 0 < d := Nat.pos_of_mul_pos_left hm
      have hl : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
      obtain ⟨t,ht,hI⟩ := ih d hl hd
      obtain ⟨r,hr,hQ⟩ := h d p hd hp
      refine ⟨r*t,Nat.mul_pos hr ht,?_⟩
      intro s hs
      rw [mul_comm p d,pow_mul]
      exact (hI s hs).trans (Nat.pow_le_pow_left (hQ s hs) _)

  have occurs (h : H1) (h' : H2) (m : ℕ) (hm : 0 < m) :
      ∃ n, a (n+1) = m := by
    by_contra! hu
    obtain ⟨k,hk⟩ := slow hm hu
    obtain ⟨r,_,hR⟩ := transfer h' m hm
    obtain ⟨s,hs,hgt⟩ := h (k*r)
    have he : s^(k*r) < (pairs 1 s).card := by simpa [pairs] using hgt
    rw [pow_mul] at he
    exact he.not_ge ((Nat.le_add_left _ _).trans ((hR s hs).trans (Nat.pow_le_pow_left (hk s hs) r)))

  exact @occurs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374351.main := by
  intro h h'
  refine ⟨fun i hi => greedyHistory.1 i hi,greedyHistory.2.1,?_⟩
  intro m hm
  obtain ⟨i,hi⟩ := coverage h h' m hm
  exact ⟨i+1,Nat.succ_pos _,hi⟩

end OMA.R_oeis_a374351_R2
