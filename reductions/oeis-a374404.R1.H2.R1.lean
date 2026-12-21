import OMAReductions.R_oeis_a374404_R1

-- Credit: @Deldor14
namespace OMA.R_oeis_a374404_R1_H2_R1

-- The primorial-support and existence lemmas up to next_le_of_candidate
-- are from the merged A374404.R1 reduction by Air-crypto (Apache-2.0).
open OMA.S_oeis_a374404

private def prefixPrimes (B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter Nat.Prime

@[simp] private lemma mem_prefixPrimes {p B : ℕ} :
    p ∈ prefixPrimes B ↔ p.Prime ∧ p ≤ B := by
  simp [prefixPrimes, and_comm]

private lemma factors_primorial (B : ℕ) : (primorial B).primeFactors = prefixPrimes B :=
  Nat.primeFactors_prod (fun _ hp => (mem_prefixPrimes.mp hp).1)

private lemma factors_rad (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod_primeFactors x

private def maxFactor (x : ℕ) : ℕ := x.primeFactors.sup id

private lemma factors_le_iff (x B : ℕ) :
    x.primeFactors ⊆ prefixPrimes B ↔ maxFactor x ≤ B := by
  rw [maxFactor, Finset.sup_le_iff]
  exact ⟨fun h p hp => (mem_prefixPrimes.mp (h hp)).2,
    fun h p hp => mem_prefixPrimes.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h p hp⟩⟩

private lemma rad_eq_primorial_iff (x B : ℕ) :
    rad x = primorial B ↔ x.primeFactors = prefixPrimes B := by
  constructor
  · intro h
    rw [← factors_rad x, h, factors_primorial]
  · intro h
    exact congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h

private lemma least_primorial (x : ℕ) :
    sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P} = primorial (maxFactor x) := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨⟨_, rfl⟩, ?_⟩
    exact Finset.prod_dvd_prod_of_subset _ _ id ((factors_le_iff x _).mpr le_rfl)
  · apply le_csInf
    · refine ⟨primorial (maxFactor x), ⟨_, rfl⟩, ?_⟩
      exact Finset.prod_dvd_prod_of_subset _ _ id ((factors_le_iff x _).mpr le_rfl)
    rintro P ⟨⟨B, rfl⟩, hdiv⟩
    apply primorial_mono
    apply (factors_le_iff x B).mp
    rw [← factors_rad x, ← factors_primorial]
    exact Nat.primeFactors_mono hdiv (primorial_pos _).ne'

private lemma prefix_of_primorial (x : ℕ) (h : IsPrimorial (rad x)) :
    x.primeFactors = prefixPrimes (maxFactor x) := by
  obtain ⟨B, hB⟩ := h
  have he := (rad_eq_primorial_iff x B).mp hB.symm
  have hle : maxFactor x ≤ B := (factors_le_iff x B).mp (he.subset)
  apply Finset.Subset.antisymm ((factors_le_iff x _).mpr le_rfl)
  intro p hp
  have hm := mem_prefixPrimes.mp hp
  rw [he]
  exact mem_prefixPrimes.mpr ⟨hm.1, hm.2.trans hle⟩

private noncomputable def NextPrime (B : ℕ) : ℕ := sInf {p : ℕ | B < p ∧ p.Prime}

private lemma nextPrime_spec (B : ℕ) :
    B < NextPrime B ∧ (NextPrime B).Prime := by
  change sInf {p : ℕ | B < p ∧ p.Prime} ∈ {p : ℕ | B < p ∧ p.Prime}
  apply Nat.sInf_mem
  
  obtain ⟨p, hp, hBp⟩ := Nat.exists_infinite_primes (B + 1)
  exact ⟨p, by omega, hBp⟩

private lemma prefix_step (B : ℕ) :
    prefixPrimes (NextPrime B) = insert (NextPrime B) (prefixPrimes B) := by
  ext p
  have hs := nextPrime_spec B
  simp only [mem_prefixPrimes, Finset.mem_insert]
  constructor
  · intro hp
    by_cases hpB : p ≤ B
    · exact Or.inr ⟨hp.1, hpB⟩
    · have hge : NextPrime B ≤ p := Nat.sInf_le ⟨lt_of_not_ge hpB, hp.1⟩
      exact Or.inl (le_antisymm hp.2 hge)
  · rintro (rfl | hp)
    · exact ⟨hs.2, le_rfl⟩
    · exact ⟨hp.1, hp.2.trans hs.1.le⟩

private lemma least_unused_prime {x : ℕ} (hx : x ≠ 0) (hp : IsPrimorial (rad x)) :
    sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} = NextPrime (maxFactor x) := by
  unfold NextPrime
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  by_cases h : p.Prime
  · have hm : p ∣ x ↔ p ≤ maxFactor x := by
      have he : p ∈ x.primeFactors ↔ p ∣ x := by
        rw [Nat.mem_primeFactors_of_ne_zero hx, and_iff_right h]
      rw [← he, prefix_of_primorial x hp, mem_prefixPrimes, and_iff_right h]
    simp [h, hm, not_le]
  · simp [h]

open Classical in
private def candidate (l : List ℕ) (k : ℕ) : Prop :=
  let x := l.getD 1 0 * l.getD 0 0
  0 < k ∧ k ∉ l ∧
    if IsPrimorial (rad x) then
      sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} ∣ k ∧ IsPrimorial (rad (x * k))
    else rad (x * k) = sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}

private lemma next_eq_inf (l : List ℕ) : next l = sInf {k : ℕ | candidate l k} := by
  classical
  by_cases h : IsPrimorial (rad (l.getD 1 0 * l.getD 0 0))
  · simp only [next, candidate, h, if_true]
  · simp only [next, candidate, h, if_false]

private lemma full_support_bound (B z : ℕ) (hB : 2 ≤ B) :
    ∃ k, z < k ∧ 0 < k ∧ k.primeFactors = prefixPrimes B := by
  refine ⟨primorial B * 2 ^ (z + 1), ?_, ?_, ?_⟩
  · have hp := Nat.lt_pow_self (n := z + 1) (a := 2) (by decide)
    have hd : 2 ^ (z + 1) ≤ primorial B * 2 ^ (z + 1) :=
      Nat.le_mul_of_pos_left _ (primorial_pos B)
    omega
  · exact Nat.mul_pos (primorial_pos B) (pow_pos (by decide) _)
  · rw [Nat.primeFactors_mul (primorial_pos _).ne' (pow_ne_zero _ (by decide)),
      factors_primorial, Nat.primeFactors_prime_pow (by omega) (by decide : Nat.Prime 2)]
    exact Finset.union_eq_left.mpr (by simp [hB, Nat.prime_two])

open Classical in
private lemma candidate_full {l : List ℕ} {k : ℕ}
    (hx : 0 < l.getD 1 0 * l.getD 0 0) (hk : 0 < k) (hl : k ∉ l)
    (hf : k.primeFactors =
      prefixPrimes (if IsPrimorial (rad (l.getD 1 0 * l.getD 0 0))
        then NextPrime (maxFactor (l.getD 1 0 * l.getD 0 0))
        else maxFactor (l.getD 1 0 * l.getD 0 0))) :
    candidate l k := by
  classical
  let x := l.getD 1 0 * l.getD 0 0
  change 0 < x at hx
  change k.primeFactors = prefixPrimes (if IsPrimorial (rad x)
    then NextPrime (maxFactor x) else maxFactor x) at hf
  refine ⟨hk, hl, ?_⟩
  change if IsPrimorial (rad x) then
    sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} ∣ k ∧ IsPrimorial (rad (x*k))
    else rad (x*k) = sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}
  have hs : x.primeFactors ⊆ prefixPrimes (maxFactor x) := (factors_le_iff _ _).mpr le_rfl
  by_cases h : IsPrimorial (rad x)
  · simp only [h, if_true] at hf ⊢
    rw [least_unused_prime hx.ne' h]
    have hnext := nextPrime_spec (maxFactor x)
    refine ⟨(Nat.mem_primeFactors.mp (show NextPrime (maxFactor x) ∈ k.primeFactors from by
      rw [hf]; exact mem_prefixPrimes.mpr ⟨hnext.2, le_rfl⟩)).2.1, ?_⟩
    refine ⟨NextPrime (maxFactor x), ((rad_eq_primorial_iff _ _).mpr ?_).symm⟩
    rw [Nat.primeFactors_mul hx.ne' hk.ne', hf, Finset.union_eq_right]
    exact hs.trans (fun p hp => mem_prefixPrimes.mpr
      ⟨(mem_prefixPrimes.mp hp).1, (mem_prefixPrimes.mp hp).2.trans hnext.1.le⟩)
  · simp only [h, if_false] at hf ⊢
    rw [least_primorial]
    apply (rad_eq_primorial_iff _ _).mpr
    rw [Nat.primeFactors_mul hx.ne' hk.ne', hf, Finset.union_eq_right]
    exact hs

private lemma exists_candidate {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    ∃ k, candidate l k := by
  classical
  let x := l.getD 1 0 * l.getD 0 0
  let B := if IsPrimorial (rad x) then NextPrime (maxFactor x) else maxFactor x
  have hB : 2 ≤ B := by
    dsimp [B]
    split
    · exact (nextPrime_spec _).2.two_le
    · rename_i h
      have hx1 : x ≠ 1 := by
        intro e
        exact h ⟨0, by simp [e, rad]⟩
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
      exact hp.two_le.trans (Finset.le_sup (f := id)
        (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx.ne'⟩))
  obtain ⟨k, hbig, hk, hf⟩ := full_support_bound B (l.toFinset.sup id) hB
  refine ⟨k, candidate_full hx hk (fun hmem => ?_) hf⟩
  exact ((Nat.not_le_of_gt hbig)) (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))

private lemma next_candidate {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    candidate l (next l) := by
  rw [next_eq_inf]
  exact Nat.sInf_mem (exists_candidate hx)

private lemma next_le_of_candidate {l : List ℕ} {k : ℕ} (h : candidate l k) :
    next l ≤ k := by
  rw [next_eq_inf]
  exact Nat.sInf_le h

private def holes (x : ℕ) := prefixPrimes (maxFactor x) \ x.primeFactors
private def fill (x : ℕ) := ∏ p ∈ holes x, p

open Classical in
/-- The arithmetic condition on a new value forces it to be a multiple of
this divisor, computed from the product of the preceding two terms. -/
private noncomputable def demand (x : ℕ) : ℕ :=
  if IsPrimorial (rad x) then NextPrime (maxFactor x) else fill x

private lemma prime_hole {p x : ℕ} (h : p∈holes x) : p.Prime :=
  (mem_prefixPrimes.mp (Finset.mem_sdiff.mp h).1).1

private lemma fill_factors (x : ℕ) : (fill x).primeFactors=holes x :=
  Nat.primeFactors_prod (fun _ hp => prime_hole hp)

private lemma fill_pos (x : ℕ) : 0<fill x :=
  Finset.prod_pos (fun _ h => (prime_hole h).pos)

private lemma fill_union (x : ℕ) : x.primeFactors ∪ holes x = prefixPrimes (maxFactor x) := by
  have hx := (factors_le_iff x _).mpr le_rfl
  unfold holes
  ext p
  simp only [Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro (ha|⟨hb,_⟩)
    · exact hx ha
    · exact hb
  · intro hb
    by_cases ha : p∈x.primeFactors
    · exact Or.inl ha
    · exact Or.inr ⟨hb,ha⟩

private lemma fill_not_one {x : ℕ} (h : ¬IsPrimorial (rad x)) : fill x≠1 := by
  intro he
  have hh : holes x=∅ := by rw [←fill_factors,he,Nat.primeFactors_one]
  have H := fill_union x
  rw [hh,Finset.union_empty] at H
  exact h ⟨_,((rad_eq_primorial_iff x _).mpr H).symm⟩

private lemma demand_gt_one (x : ℕ) : 1<demand x := by
  classical
  by_cases h : IsPrimorial (rad x)
  · simpa only [demand,if_pos h] using (nextPrime_spec (maxFactor x)).2.one_lt
  · have := fill_not_one h
    have := fill_pos x
    rw [demand,if_neg h]
    omega

private def pair (l : List ℕ) := l.getD 1 0 * l.getD 0 0

private lemma forced {l : List ℕ} (hx : 0<pair l) {k : ℕ} (hk : candidate l k) :
    demand (pair l) ∣ k := by
  classical
  let x := pair l
  change 0<x at hx
  obtain ⟨hk0,_,hr⟩ := hk
  change (if IsPrimorial (rad x) then
    sInf {q : ℕ | q.Prime ∧ ¬q ∣ x} ∣ k ∧ IsPrimorial (rad (x*k))
    else rad (x*k)=sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}) at hr
  change demand x ∣ k
  by_cases h : IsPrimorial (rad x)
  · change (if IsPrimorial (rad x) then _ else _) ∣ k
    rw [if_pos h]
    rw [if_pos h,least_unused_prime hx.ne' h] at hr
    exact hr.1
  · change (if IsPrimorial (rad x) then _ else _) ∣ k
    rw [if_neg h]
    rw [if_neg h,least_primorial] at hr
    have H := (rad_eq_primorial_iff _ _).mp hr
    rw [Nat.primeFactors_mul hx.ne' hk0.ne'] at H
    apply dvd_trans _ (Nat.prod_primeFactors_dvd k)
    apply Finset.prod_dvd_prod_of_subset _ _ id
    intro p hp
    obtain ⟨hB,hn⟩ := Finset.mem_sdiff.mp hp
    rw [←H,Finset.mem_union] at hB
    exact hB.resolve_left hn

private lemma demand_candidate {l : List ℕ} (hx : 0<pair l) (fresh : demand (pair l) ∉ l) :
    candidate l (demand (pair l)) := by
  classical
  let x := pair l
  change 0<x at hx
  refine ⟨by have := demand_gt_one x; exact lt_trans Nat.zero_lt_one this,fresh,?_⟩
  change if IsPrimorial (rad x) then
    sInf {q : ℕ | q.Prime ∧ ¬q ∣ x} ∣ demand x ∧ IsPrimorial (rad (x*demand x))
    else rad (x*demand x)=sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}
  by_cases h : IsPrimorial (rad x)
  · simp only [if_pos h, demand,least_unused_prime hx.ne' h,dvd_refl,true_and]
    let q := NextPrime (maxFactor x)
    refine ⟨q,((rad_eq_primorial_iff _ q).mpr ?_).symm⟩
    rw [Nat.primeFactors_mul hx.ne' (nextPrime_spec _).2.ne_zero,
      (nextPrime_spec _).2.primeFactors, prefix_of_primorial x h]
    simpa [q,Finset.union_comm] using (prefix_step (maxFactor x)).symm
  · simp only [if_neg h,demand,least_primorial]
    apply (rad_eq_primorial_iff _ _).mpr
    rw [Nat.primeFactors_mul hx.ne' (fill_pos _).ne',fill_factors,fill_union]

/-- At every positive state the forced divisor is attained if and only
if it is fresh, and it divides the selected value even after it was used. -/
theorem next_demand {l : List ℕ} (hx : 0<pair l) :
    demand (pair l) ∣ next l ∧ (next l=demand (pair l) ↔ demand (pair l) ∉ l) := by
  have hn := next_candidate hx
  have hd := forced hx hn
  refine ⟨hd,⟨fun h => h ▸ hn.2.1,fun fresh => ?_⟩⟩
  exact le_antisymm (next_le_of_candidate (demand_candidate hx fresh)) (Nat.le_of_dvd hn.1 hd)

/-- A prime p is chosen exactly when it is this state's forced divisor
and has not already appeared as a whole term. -/
theorem prime_next_iff {p : ℕ} (hp : p.Prime) {l : List ℕ} (hx : 0<pair l) :
    next l=p ↔ demand (pair l)=p ∧ p∉l := by
  obtain ⟨hd,he⟩ := next_demand hx
  constructor
  · intro hn
    rw [hn] at hd
    have H := (Nat.dvd_prime hp).mp hd
    have H' := demand_gt_one (pair l)
    have eq : demand (pair l)=p := H.resolve_left (by omega)
    exact ⟨eq,hn ▸ (next_candidate hx).2.1⟩
  · rintro ⟨eq,fresh⟩
    have h := he.mpr (eq ▸ fresh)
    exact h.trans eq

-- History indexing identities from the same merged reduction.
private noncomputable def value (t : ℕ) : ℕ := (terms t).getD 0 0

private lemma terms_length (t : ℕ) : (terms t).length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms, ih, Nat.add_assoc]

private lemma pair_pos (t : ℕ) :
    0 < (terms t).getD 1 0 ∧ 0 < value t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hprod : 0 < (terms t).getD 1 0 * (terms t).getD 0 0 :=
      Nat.mul_pos ih.1 ih.2
    exact ⟨ih.2, (next_candidate hprod).1⟩

private lemma value_succ (t : ℕ) : value (t + 1) = next (terms t) := rfl

private lemma terms_reverse_append (t u : ℕ) :
    ∃ L : List ℕ, (terms (t + u)).reverse = (terms t).reverse ++ L := by
  induction u with
  | zero => exact ⟨[], by simp⟩
  | succ u ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ [next (terms (t + u))], ?_⟩
    rw [← Nat.add_assoc t u 1]
    simp [terms, hL, List.append_assoc]

private lemma a_value (t : ℕ) : a (t + 2) = value t := by
  unfold a
  rw [if_neg (by omega)]
  obtain ⟨L, hL⟩ := terms_reverse_append t 2
  rw [hL, List.getD_append _ _ _ _ (by simp [terms_length])]
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  congr 1
  omega

private lemma a_one : a 1 = 1 := by
  unfold a
  rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
  obtain ⟨L, hL⟩ := terms_reverse_append 0 1
  rw [show (1 : ℕ) = 0 + 1 by decide, hL]
  simp [terms]

/-- Product of the two consecutive history entries before the (t+3)rd term. -/
private noncomputable def stateProduct (t : ℕ) : ℕ := pair (terms t)
private noncomputable def request (t : ℕ) := demand (stateProduct t)

private theorem state_pos (t : ℕ) : 0<stateProduct t :=
  mul_pos (pair_pos t).1 (pair_pos t).2

/-- Above the two initial values, having occurred as a prime term is exactly
having been requested at least once. This removes the novelty test from the
history of prime requests, including requests made at nonprimorial pairs. -/
theorem occurs_iff_requested {p : ℕ} (hp : p.Prime) (hp2 : 2<p) (t : ℕ) :
    p∈terms t ↔ ∃ j<t, request j=p := by
  induction t with
  | zero =>
    simp [terms,show p≠2 by omega,show p≠1 by omega]
  | succ t ih =>
    rw [terms,List.mem_cons,eq_comm (a:=p) (b:=next (terms t)),prime_next_iff hp (state_pos t)]
    change (request t=p ∧ p∉terms t) ∨ p∈terms t ↔ ∃ j<t+1,request j=p
    constructor
    · rintro (⟨he,_⟩ | hold)
      · exact ⟨t,by omega,he⟩
      · obtain ⟨j,hj,he⟩ := ih.mp hold
        exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases hold : p∈terms t
      · exact Or.inr hold
      · have ht : j=t := by
          by_contra hne
          exact hold (ih.mpr ⟨j,by omega,he⟩)
        exact Or.inl ⟨ht ▸ he,hold⟩

/-- A prime p>2 is emitted at the first state requesting p, and only there. -/
theorem term_iff_first_request {p : ℕ} (hp : p.Prime) (hp2 : 2<p) (t : ℕ) :
    a (t+3)=p ↔ request t=p ∧ ∀ j<t, request j≠p := by
  have hh : a (t+3)=next (terms t) := (a_value (t+1)).trans (value_succ t)
  rw [hh,prime_next_iff hp (state_pos t),occurs_iff_requested hp hp2 t]
  change (request t=p ∧ ¬∃ j<t, request j=p) ↔ _
  simp only [not_exists,not_and]
/-- If a singleton gap of an incomplete prime support requests a prime above
2, that prime has already been requested at some earlier state. -/
def H1 : Prop := ∀ t : ℕ, ¬IsPrimorial (rad (stateProduct t)) →
    (request t).Prime → 2<request t → ∃ j<t, request j=request t

/-- At a primorial pair state, all smaller primes above the initial two
have already had a request. The product and its first missing prime are
computed solely from that pair. -/
def H2 : Prop := ∀ t : ℕ, IsPrimorial (rad (stateProduct t)) →
    ∀ p : ℕ, p.Prime → 2<p → p<request t → ∃ j<t, request j=p

private lemma prime_at_large (t : ℕ) {p : ℕ} (h : a (t+3)=p) (hp : p.Prime) : 2<p := by
  have H := (a_value (t+1)).trans (value_succ t)
  have hn := (next_candidate (state_pos t)).2.1
  have two_init : 2∈terms t := OMA.R_oeis_a374404_R1.terms_mono (Nat.zero_le t) 2 (by decide)
  by_contra! hsmall
  have eq : p=2 := le_antisymm hsmall hp.two_le
  exact hn (by rw [←H,h,eq];exact two_init)

/-- The two support-history assertions suffice to order every prime term.
The initial prime 2 is handled separately. -/
theorem main : H1 → H2 → OMA.R_oeis_a374404_R1.H2 := by
  intro hi hf i j hi0 hij hip hjp
  have ii : 2 ≤ i := by
    by_contra! h
    have e : i=1 := by omega
    rw [e,a_one] at hip
    exact Nat.not_prime_one hip
  have hj : 3≤j := by omega
  obtain ⟨t,rt⟩ : ∃ t : ℕ, j=t+3 := ⟨j-3,by omega⟩
  subst j
  have q2 := prime_at_large t rfl hjp
  obtain ⟨ht,htmin⟩ := (term_iff_first_request hjp q2 t).mp rfl
  by_cases ei : i=2
  · have h2 : a 2=2 := a_value 0
    simpa [ei,h2] using q2
  have hs : 3 ≤ i := by omega
  obtain ⟨s,rs⟩ : ∃ s : ℕ, i=s+3 := ⟨i-3,by omega⟩
  subst i
  have p2 := prime_at_large s rfl hip
  obtain ⟨hsr,hsmin⟩ := (term_iff_first_request hip p2 s).mp rfl
  have hst : s<t := by omega
  by_contra! hle
  have neq : a (t+3)≠a (s+3) := by
    intro eq
    exact htmin s hst (hsr.trans eq.symm)
  have qlt : a (t+3)<request s := by omega
  by_cases hfull : IsPrimorial (rad (stateProduct s))
  · obtain ⟨j,hj,hq⟩ := hf s hfull (a (t+3)) hjp q2 qlt
    exact htmin j (hj.trans hst) hq
  · obtain ⟨j,hj,hp⟩ := hi s hfull (hsr ▸ hip) (hsr ▸ p2)
    exact hsmin j hj (hp.trans hsr)

end OMA.R_oeis_a374404_R1_H2_R1
