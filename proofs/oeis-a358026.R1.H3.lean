import OMAReductions.R_oeis_a358026_R1

/-!
# Coverage of the three-case greedy sequence A358026

This file adapts the execution and coverage arguments of Brean0 and ksepehr
(Apache-2.0) to the range step of eltociear's first reduction.
The original sequence is due to David James Sycamore. Sudharsan Rajendiran
formalized its definition. The prime-order question is separate.

* https://oeis.org/A358026
* https://github.com/Brean0/open-math-agents/blob/c7dd07c3bc852a0160f2bff990d3139beadac045/reductions/oeis-a358026.R1.lean
* https://github.com/lefttosolve2/open-math-agents/pull/290787
* https://github.com/lefttosolve2/open-math-agents/blob/5893cbd644cb6f2298471414f99e3fc8b7049054/reductions/oeis-a358026.R2.lean

The changes here isolate surjectivity, use the merged R1 hypothesis as the
target and omit the conditional argument for the ordering of primes.
-/

namespace A358026Coverage
open OMA.S_oeis_a358026
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Existence and basic properties of the greedy choices in zero-based indexing. -/
theorem execution :
    let x := fun i : ℕ => a (i+1)
    x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 3 ∧ (∀ k, 0 < x k) ∧ Function.Injective x ∧
    (∀ k, 0 < x (k+3) ∧ (∀ t < k+3, x t ≠ x (k+3)) ∧ Rule (x (k+1)) (x (k+2)) (x (k+3))) ∧
    (∀ k m, 0 < m ∧ (∀ t < k+3, x t ≠ m) ∧ Rule (x (k+1)) (x (k+2)) m → x (k+3) ≤ m) := by
  classical

  let x (i : ℕ) := a (i+1)

  have terms_length (k : ℕ) : (terms k).length = k+3 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

  have stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+3) :
      (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [terms, List.reverse_cons, List.getD_append, ih]
      simp [terms_length]; omega

  have x0 : x 0 = 1 := by change a (0+1) = 1; rw [a,stable (k:=0) (by decide) (by decide)]; rfl
  have x1 : x 1 = 2 := by change a (1+1) = 2; rw [a,stable (k:=0) (by decide) (by decide)]; rfl
  have x2 : x 2 = 3 := by change a (2+1) = 3; rw [a,stable (k:=0) (by decide) (by decide)]; rfl

  have termStep (k : ℕ) : x (k+3) = next (terms k) := by
    change a (k+3+1) = next (terms k)
    rw [a,stable (k := k+1) (by omega) (by omega)]
    rw [terms, List.reverse_cons, List.getD_append_right]
    · simp [terms_length,List.getD]
    · simp [terms_length]

  have memTerms (k m : ℕ) : m ∈ terms k ↔ ∃ i < k+3, x i = m := by
    induction k with
    | zero =>
      change m ∈ [3,2,1] ↔ ∃ i < 3, x i = m
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl|rfl|rfl)
        · exact ⟨2,by decide,x2⟩
        · exact ⟨1,by decide,x1⟩
        · exact ⟨0,by decide,x0⟩
      · rintro ⟨i,hi,rfl⟩; interval_cases i <;> simp [x0,x1,x2]
    | succ k ih =>
      rw [terms,List.mem_cons,← termStep,ih]
      constructor
      · rintro (rfl|⟨i,hi,he⟩)
        · exact ⟨k+3,by omega,rfl⟩
        · exact ⟨i,by omega,he⟩
      · rintro ⟨i,hi,he⟩
        rcases lt_or_ge i (k+3) with h|h
        · exact Or.inr ⟨i,h,he⟩
        · exact Or.inl (by simpa [show i=k+3 by omega] using he.symm)

  have heads (k : ℕ) : (terms k).getD 0 0 = x (k+2) ∧ (terms k).getD 1 0 = x (k+1) := by
    induction k with
    | zero => exact ⟨x2.symm,x1.symm⟩
    | succ k ih => exact ⟨(termStep k).symm,ih.1⟩

  let Unused (i v : ℕ) := ∀ k < i, x k ≠ v

  let Eligible (k v : ℕ) := 0 < v ∧ Unused (k+3) v ∧ Rule (x (k+1)) (x (k+2)) v

  have stepEq (k : ℕ) : x (k+3) = sInf {v | Eligible k v} := by
    rw [termStep,next,(heads k).1,(heads k).2]
    congr 1
    ext m
    simp [Eligible,Unused,memTerms]

  have greedyLe {k m : ℕ} (h : Eligible k m) : x (k+3) ≤ m := by
    rw [stepEq]; exact Nat.sInf_le h

  let M (i : ℕ) := (Finset.range i).sup x

  have leM {i k : ℕ} (h : k < i) : x k ≤ M i := Finset.le_sup (f := x) (Finset.mem_range.mpr h)

  have unusedLarge {i v : ℕ} (h : M i < v) : Unused i v := fun _ hk he => h.not_ge (he ▸ leM hk)

  have gtGcd {p u v : ℕ} (hp : p.Prime) (hu : p ∣ u) (hv : p ∣ v) (vpos : 0 < v) :
      1 < u.gcd v := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ vpos) (Nat.dvd_gcd hu hv))

  have existsEligible {k : ℕ} (hi : 1 < x (k+1)) (hj : 1 < x (k+2)) : ∃ v, Eligible k v := by
    obtain ⟨q,hq,hP⟩ := Nat.exists_infinite_primes (M (k+3)+1)
    have hiq : x (k+1) < q := lt_of_le_of_lt (leM (i:=k+3) (by omega)) (by omega)
    have hjq : x (k+2) < q := lt_of_le_of_lt (leM (i:=k+3) (by omega)) (by omega)
    by_cases cop : Nat.gcd (x (k+1)) (x (k+2)) = 1
    · let v := x (k+1)*x (k+2)*q
      have H1 : x (k+1) ∣ v := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have H2 : x (k+2) ∣ v := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have qle : q ≤ v := Nat.le_mul_of_pos_left q (Nat.mul_pos (by omega) (by omega))
      refine ⟨v,by omega,unusedLarge (by omega),Or.inl ⟨cop,?_,?_⟩⟩
      · rwa [Nat.gcd_eq_right H1]
      · rwa [Nat.gcd_eq_right H2]
    have gcdpos := Nat.gcd_pos_of_pos_left (x (k+2)) (show 0 < x (k+1) by omega)
    by_cases sub : ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)
    · exact ⟨q,hP.pos,unusedLarge (by omega),Or.inr (Or.inl ⟨by omega,sub,
        hP.coprime_iff_not_dvd.mpr (fun h => hiq.not_ge (Nat.le_of_dvd (by omega) h)),
        hP.coprime_iff_not_dvd.mpr (fun h => hjq.not_ge (Nat.le_of_dvd (by omega) h))⟩)⟩
    push Not at sub
    obtain ⟨p,hp,hd,hn⟩ := sub
    have qle := Nat.le_mul_of_pos_left q hp.pos
    exact ⟨p*q,Nat.mul_pos hp.pos hP.pos,unusedLarge (by omega),Or.inr (Or.inr
      ⟨by omega,⟨p,hp,hd,hn⟩,p,hp,hd,hn,dvd_mul_right _ _⟩)⟩

  have lastPair (k : ℕ) : 1 < x (k+1) ∧ 1 < x (k+2) := by
    induction k with
    | zero => exact ⟨by rw [x1]; decide,by rw [x2]; decide⟩
    | succ k ih =>
      have h : Eligible k (x (k+3)) := by rw [stepEq]; exact Nat.sInf_mem (existsEligible ih.1 ih.2)
      have hne := h.2.1 0 (by omega)
      have hp := h.1
      exact ⟨ih.2,by change 1 < x (k+3); rw [x0] at hne; omega⟩

  have step (k : ℕ) : Eligible k (x (k+3)) := by
    rw [stepEq]; exact Nat.sInf_mem (existsEligible (lastPair k).1 (lastPair k).2)

  have xpos (k : ℕ) : 0 < x k := by
    cases k with
    | zero => rw [x0]; decide
    | succ k => exact Nat.zero_lt_of_lt (lastPair k).1

  have xinj : Function.Injective x := by
    have before (i j : ℕ) (h : i < j) : x i ≠ x j := by
      by_cases small : j < 3
      · interval_cases j <;> interval_cases i <;> simp [x0,x1,x2]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      exact (step n).2.1 i h
    exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
      (le_of_not_gt (fun h => before i j h he))

  exact ⟨x0,x1,x2,xpos,xinj,step,fun _ _ h => greedyLe h⟩


end A358026Coverage

open OMA.S_oeis_a358026 A358026Coverage

/- The reset case recurs arbitrarily late. A missing prime power contradicts
the restrictions on the common factors at those resets. Coverage of prime
powers then rules out a missing positive integer. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a358026_R1.H3 := by
  change Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}
  classical

  let x (i : ℕ) := a (i+1)

  let Unused (i v : ℕ) := ∀ k < i, x k ≠ v

  let Eligible (k v : ℕ) := 0 < v ∧ Unused (k+3) v ∧ Rule (x (k+1)) (x (k+2)) v

  obtain ⟨x0,x1,x2,xpos,xinj,hstep,hgreedy⟩ := execution
  change x 0 = 1 at x0
  change x 1 = 2 at x1
  change x 2 = 3 at x2
  change ∀ i, 0 < x i at xpos
  change Function.Injective x at xinj
  have step (k : ℕ) : Eligible k (x (k+3)) := hstep k
  have greedyLe {k m : ℕ} (h : Eligible k m) : x (k+3) ≤ m := hgreedy k m h
  have gtGcd {p u v : ℕ} (hp : p.Prime) (hu : p ∣ u) (hv : p ∣ v) (vpos : 0 < v) :
      1 < u.gcd v := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ vpos) (Nat.dvd_gcd hu hv))

  let M (i : ℕ) := (Finset.range i).sup x

  have leM {i k : ℕ} (h : k < i) : x k ≤ M i := Finset.le_sup (f := x) (Finset.mem_range.mpr h)

  let Bcase (k : ℕ) := 1 < (x (k+1)).gcd (x (k+2)) ∧
    ∀ p, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)

  let Cprime (k p : ℕ) := p.Prime ∧ p ∣ x (k+2) ∧ ¬p ∣ x (k+1)

  let Ccase (k : ℕ) := 1 < (x (k+1)).gcd (x (k+2)) ∧ ∃ p, Cprime k p

  have Bcop {k : ℕ} (b : Bcase k) : (x (k+3)).Coprime (x (k+1)) ∧ (x (k+3)).Coprime (x (k+2)) := by
    rcases (step k).2.2 with ⟨h,_⟩|⟨_,_,hs⟩|⟨_,⟨p,hp,hd,hn⟩,_⟩
    · have := b.1; omega
    · exact hs
    · exact (hn (b.2 p hp hd)).elim

  have Beligible {k v : ℕ} (b : Bcase k) (hv : 0 < v) (u : Unused (k+3) v)
      (hi : v.Coprime (x (k+1))) (hj : v.Coprime (x (k+2))) : x (k+3) ≤ v :=
    greedyLe ⟨hv,u,Or.inr (Or.inl ⟨b.1,b.2,hi,hj⟩)⟩

  have Cdiv {k : ℕ} (c : Ccase k) : ∃ p, Cprime k p ∧ p ∣ x (k+3) := by
    rcases (step k).2.2 with ⟨h,_⟩|⟨_,h,_⟩|⟨_,_,p,hp,hd,hn,hm⟩
    · have := c.1; omega
    · obtain ⟨p,hp,hd,hn⟩ := c.2; exact (hn (h p hp hd)).elim
    · exact ⟨p,⟨hp,hd,hn⟩,hm⟩

  have Celigible {k p v : ℕ} (h : 1 < (x (k+1)).gcd (x (k+2))) (c : Cprime k p)
      (hv : 0 < v) (u : Unused (k+3) v) (hd : p ∣ v) : x (k+3) ≤ v :=
    greedyLe ⟨hv,u,Or.inr (Or.inr ⟨h,⟨p,c⟩,p,c.1,c.2.1,c.2.2,hd⟩)⟩

  have nonBcommon {k : ℕ} (b : ¬Bcase k) : 1 < (x (k+2)).gcd (x (k+3)) := by
    rcases (step k).2.2 with ⟨_,_,h⟩|⟨h,hs,_⟩|⟨_,_,p,hp,hd,_,hm⟩
    · rwa [Nat.gcd_comm]
    · exact (b ⟨h,hs⟩).elim
    · exact gtGcd hp hd hm (xpos _)

  have C_after_nonB {k : ℕ} (h : ¬Bcase k) (h' : ¬Bcase (k+1)) : Ccase (k+1) := by
    have common := nonBcommon h
    refine ⟨common,?_⟩
    by_contra! no
    apply h'
    refine ⟨common,fun p hp hd => ?_⟩
    by_contra hn
    exact no p ⟨hp,hd,hn⟩

  have fresh_on_C_tail {K : ℕ} (tailC : ∀ k ≥ K, Ccase k) :
      ∃ n ≥ K, ∃ q, q.Prime ∧ q ∣ x (n+3) ∧ ∀ j < n+3, ¬q ∣ x j := by
    classical
    let B := M (K+3)
    have reaches : ∃ q i, q.Prime ∧ B < q ∧ q ∣ x i := by
      by_contra! small
      obtain ⟨Q,hQ,hQP⟩ := Nat.exists_infinite_primes (B+1)
      have never (i) : ¬Q ∣ x i := small Q i hQP (by omega)
      obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (B*Q+1))
      let k := max N K
      obtain ⟨p,hp,_⟩ := Cdiv (tailC k (le_max_right _ _))
      have ple : p ≤ B := by by_contra! h; exact small p (k+2) hp.1 h hp.2.1
      have up := Celigible (tailC k (le_max_right _ _)).1 hp (Nat.mul_pos hp.1.pos hQP.pos)
        (fun j _ he => never j (he ▸ dvd_mul_left Q p)) (dvd_mul_right p Q)
      have low := hN (k+3) (le_trans (le_max_left N K) (by omega))
      have := Nat.mul_le_mul_right Q ple
      omega
    obtain ⟨q,j,hq,hlarge,hj⟩ := reaches
    let E : ∃ i, q ∣ x i := ⟨j,hj⟩
    let i := Nat.find E
    have hi : q ∣ x i := Nat.find_spec E
    have late : K+3 ≤ i := by
      by_contra! h
      have le : x i ≤ B := leM h
      have := Nat.le_of_dvd (xpos _) hi
      omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    refine ⟨n,by omega,q,hq,hn ▸ hi,?_⟩
    intro j hj
    exact Nat.find_min E (by change j < i; omega)

  have arbitrarily_B (N : ℕ) : ∃ k ≥ N, Bcase k := by
    by_contra! noB
    have tailC (k) (hk : k ≥ N+1) : Ccase k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      exact C_after_nonB (noB j (by omega)) (noB (j+1) (by omega))
    obtain ⟨n,hn,q,hq,hd,fresh⟩ := fresh_on_C_tail tailC
    obtain ⟨r,hr,hrd⟩ := Cdiv (tailC n hn)
    have rne : r ≠ q := fun h => fresh (n+2) (by omega) (h ▸ hr.2.1)
    have product := ((Nat.coprime_primes hr.1 hq).2 rne).mul_dvd_of_dvd_of_dvd hrd hd
    have bound := Celigible (tailC n hn).1 hr (Nat.mul_pos hr.1.pos hq.pos)
      (fun j hj he => fresh j hj (he ▸ dvd_mul_left q r)) (dvd_mul_right r q)
    have eq := le_antisymm bound (Nat.le_of_dvd (xpos _) product)
    obtain ⟨s,hs,hsd⟩ := Cdiv (tailC (n+1) (by omega))
    have sf : s ∣ r*q := eq ▸ hs.2.1
    have sq : s=q := by
      rcases hs.1.dvd_mul.mp sf with h|h
      · exact (hs.2.2 (((Nat.prime_dvd_prime_iff_eq hs.1 hr.1).mp h).symm ▸ hr.2.1)).elim
      · exact (Nat.prime_dvd_prime_iff_eq hs.1 hq).mp h
    have qprime : Cprime (n+1) q := sq ▸ hs
    have qUnused : Unused (n+4) q := by
      intro j hj he
      rcases lt_or_ge j (n+3) with h|h
      · exact fresh j h (he ▸ dvd_refl _)
      · rw [show j=n+3 by omega,eq] at he
        have := Nat.mul_lt_mul_of_pos_right hr.1.one_lt hq.pos
        simp at this
        omega
    have qle := Celigible (tailC (n+1) (by omega)).1 qprime hq.pos qUnused (dvd_refl _)
    have single : x (n+4) = q := le_antisymm qle (Nat.le_of_dvd (xpos _) (sq ▸ hsd))
    obtain ⟨t,ht,hdt,hnt⟩ := (tailC (n+2) (by omega)).2
    have tdiv : t ∣ q := single ▸ hdt
    exact hnt (show t ∣ x (n+3) from ((Nat.prime_dvd_prime_iff_eq ht hq).mp tdiv).symm ▸ hd)

  let y (k : ℕ) := x (k+2)
  let reset (k : ℕ) := (y k).Coprime (y (k+1))
  let meets (m v : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ v
  let covers (m v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v

  have lateAbove (m : ℕ) : ∃ N, ∀ n ≥ N, m < x n := by
    induction m with
    | zero => exact ⟨0, fun n _ => xpos n⟩
    | succ m ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases occurs : ∃ i, x i = m+1
      · obtain ⟨i,hi⟩ := occurs
        refine ⟨max N (i+1),fun n hn => ?_⟩
        have hlo := hN n (le_trans (le_max_left _ _) hn)
        have hlt : i < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
        have hne : x n ≠ m+1 := fun h => hlt.ne' (xinj (h.trans hi.symm))
        omega
      · refine ⟨N,fun n hn => ?_⟩
        have hlo := hN n hn
        have hne : x n ≠ m+1 := fun h => occurs ⟨n,h⟩
        omega

  have resetFields {k : ℕ} (h : reset k) :
      1 < (x (k+1)).gcd (x (k+2)) ∧
      (∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)) ∧
      (x (k+3)).Coprime (x (k+1)) ∧ (x (k+3)).Coprime (x (k+2)) := by
    change (x (k+2)).Coprime (x (k+3)) at h
    rcases (step k).2.2 with ⟨_,_,hA⟩ | hB | ⟨_,_,p,hp,hj,_,hv⟩
    · exact False.elim ((Nat.not_lt_of_ge (le_of_eq h.symm)) hA)
    · exact hB
    · have hg := gtGcd hp hj hv (xpos _)
      exact False.elim ((Nat.not_lt_of_ge (le_of_eq h)) hg)

  have resetOfPred {k : ℕ} (hg : 1 < (x (k+1)).gcd (x (k+2)))
      (hs : ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)) : reset k := by
    rcases (step k).2.2 with ⟨hA,_⟩ | hB | ⟨_,⟨p,hp,hj,hn⟩,_⟩
    · omega
    · exact (show (x (k+3)).Coprime (x (k+2)) from hB.2.2.2).symm
    · exact (hn (hs p hp hj)).elim

  have separated {k : ℕ} (h : reset k) : ¬ reset (k+1) := by
    intro hh
    have t := (resetFields hh).1
    change (x (k+2)).gcd (x (k+3)) = 1 at h
    change 1 < (x (k+2)).gcd (x (k+3)) at t
    omega

  have fieldSubset {m K : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
      (large : ∀ n ≥ K, m < x n) {k p : ℕ} (hk : K ≤ k)
      (hn : ¬ reset k) (hp : p.Prime) (hpm : p ∣ m) (hj : p ∣ y (k+1)) : p ∣ y k := by
    by_contra hi
    have gp : 0 < (y k).gcd (y (k+1)) := Nat.gcd_pos_of_pos_left (y (k+1)) (xpos (k+2))
    have hg : 1 < (y k).gcd (y (k+1)) := by
      change ¬ (y k).gcd (y (k+1)) = 1 at hn
      omega
    have elig : Eligible (k+1) m :=
      ⟨hm,fun i _ => missing i,Or.inr (Or.inr ⟨hg,⟨p,hp,hj,hi⟩,p,hp,hj,hi,hpm⟩)⟩
    exact (large _ (by omega)).not_ge (greedyLe elig)

  have leftMeets {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
      (large : ∀ n ≥ K, m < x n) (hk : K ≤ k) (hr : reset k) : meets m (x (k+1)) := by
    by_contra no
    obtain ⟨hg,hs,_,_⟩ := resetFields hr
    have cop1 : m.Coprime (x (k+1)) := by
      by_contra hc
      exact no (Nat.Prime.not_coprime_iff_dvd.mp hc)
    have cop2 : m.Coprime (x (k+2)) := by
      by_contra hc
      obtain ⟨p,hp,hm',hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact no ⟨p,hp,hm',hs p hp hj⟩
    have elig : Eligible k m := ⟨hm,fun i _ => missing i,Or.inr (Or.inl ⟨hg,hs,cop1,cop2⟩)⟩
    exact (large _ (by omega)).not_ge (greedyLe elig)

  have resetMisses {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
      (large : ∀ n ≥ K, m < x n) (hk : K ≤ k) (hr : reset k) : ¬ covers m (y (k+1)) := by
    intro hall
    obtain ⟨p,hp,hpm,hi⟩ := leftMeets hm missing large hk hr
    have cop := (resetFields hr).2.2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hall p hp hpm,hi⟩) cop

  have resetMeets {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
      (large : ∀ n ≥ K, m < x n) (unbounded : ∀ N, ∃ k ≥ N, reset k)
      (hk : K ≤ k) (hr : reset k) : meets m (y (k+1)) := by
    by_contra no
    have tail (n : ℕ) (hn : k+1 ≤ n) : ¬ meets m (y n) ∧ ¬ reset n := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨no,separated hr⟩
      | succ n hn ih =>
        constructor
        · rintro ⟨p,hp,hpm,hj⟩
          exact ih.1 ⟨p,hp,hpm,fieldSubset hm missing large (by omega) ih.2 hp hpm hj⟩
        · intro h
          exact ih.1 (leftMeets hm missing large (by omega) h)
    obtain ⟨n,hn,h⟩ := unbounded (k+1)
    exact (tail n hn).2 h

  have eventuallyNoCover {m K : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
      (large : ∀ n ≥ K, m < x n) (unbounded : ∀ N, ∃ k ≥ N, reset k) :
      ∃ L ≥ K, ∀ i ≥ L, ¬ covers m (x i) := by
    obtain ⟨k,hk,hr⟩ := unbounded K
    have tail (n : ℕ) (hn : k+1 ≤ n) : ¬ covers m (y n) := by
      induction n, hn using Nat.le_induction with
      | base => exact resetMisses hm missing large hk hr
      | succ n hn ih =>
        by_cases h : reset n
        · exact resetMisses hm missing large (by omega) h
        · intro hall
          exact ih (fun p hp hpm => fieldSubset hm missing large (by omega) h hp hpm (hall p hp hpm))
    refine ⟨k+3,by omega,fun i hi => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
    exact tail n (by omega)

  have onlyPrime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q^e) : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

  have cannotBeA {i j q e : ℕ} (hq : q.Prime) (hc : i.Coprime j)
      (gi : 1 < (q^e).gcd i) (gj : 1 < (q^e).gcd j) : False := by
    obtain ⟨p,hp,hpQ,hpi⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (show ¬ (q^e).Coprime i from fun h => gi.ne' h)
    obtain ⟨r,hr,hrQ,hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (show ¬ (q^e).Coprime j from fun h => gj.ne' h)
    obtain rfl := onlyPrime hp hq hpQ
    obtain rfl := onlyPrime hr hp hrQ
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hpi,hrj⟩) hc

  have all_positive_of_cases
      (unboundedB : ∀ N, ∃ k ≥ N, 1 < (x (k+1)).gcd (x (k+2)) ∧
          ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1))
      (powers : ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ i, x i = p^e)
      (m : ℕ) (hm : 0 < m) : ∃ i, x i = m := by
    by_contra! missing
    have resets (N : ℕ) : ∃ k ≥ N, reset k := by
      obtain ⟨k,hk,hg,hs⟩ := unboundedB N
      exact ⟨k,hk,resetOfPred hg hs⟩
    obtain ⟨K,large⟩ := lateAbove m
    obtain ⟨L,hLK,hL⟩ := eventuallyNoCover hm missing large resets
    obtain ⟨q,hq,hP⟩ := Nat.exists_infinite_primes (m+1)
    let u := q*m*(M L+1)
    have qmpos : 0 < q*m := Nat.mul_pos hP.pos hm
    have hu : M L < u := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ qmpos)
    have hmu : m ∣ u := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hqu : q ∣ u := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have uMissing (i : ℕ) : x i ≠ u := by
      intro he
      by_cases hi : i < L
      · exact hu.not_ge (he ▸ leM hi)
      · apply hL i (by omega)
        exact fun p _ hpm => he ▸ dvd_trans hpm hmu
    let e := max u (M (K+3))
    have hpower : e < q^e := Nat.lt_pow_self hP.one_lt
    obtain ⟨i,hi⟩ := powers q hP e
    have ile : K+3 ≤ i := by
      by_contra! hn
      have hh := leM hn
      have he : M (K+3) ≤ e := le_max_right _ _
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    have hk : K ≤ k := by omega
    have aboveU : u < x (k+3) := hi ▸ lt_of_le_of_lt (le_max_left _ _) hpower
    rcases (step k).2.2 with ⟨hc,gi,gj⟩ | hB | ⟨hg,hex,p,hp,hj,hn,hv⟩
    · exact cannotBeA hP hc (hi ▸ gi) (hi ▸ gj)
    · have hr : reset k := resetOfPred hB.1 hB.2.1
      obtain ⟨p,hp,hpm,hpv⟩ := resetMeets hm missing large resets hk hr
      change p ∣ x (k+3) at hpv
      have hpq := onlyPrime hp hP (hi ▸ hpv)
      have hle := Nat.le_of_dvd hm hpm
      omega
    · have hpq := onlyPrime hp hP (hi ▸ hv)
      have poss : Eligible k u := ⟨by omega,fun i _ => uMissing i,
        Or.inr (Or.inr ⟨hg,hex,p,hp,hj,hn,hpq ▸ hqu⟩)⟩
      exact aboveU.not_ge (greedyLe poss)

  have hpowers : ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ i, x i = p^e := by
    intro p hp e
    by_contra! missing
    have pos : 0 < p^e := pow_pos hp.pos _
    obtain ⟨K,large⟩ := lateAbove (p^e)
    have resets (N : ℕ) : ∃ k ≥ N, reset k := by
      obtain ⟨k,hk,h⟩ := arbitrarily_B N
      exact ⟨k,hk,resetOfPred h.1 h.2⟩
    obtain ⟨k,hk,hr⟩ := resets K
    obtain ⟨q,hq,hqP,hqy⟩ := resetMeets pos missing large resets hk hr
    apply resetMisses pos missing large hk hr
    intro t ht htp
    rw [onlyPrime ht hp htp, ← onlyPrime hq hp hqP]
    exact hqy
  rintro m hm
  obtain ⟨i,hi⟩ := all_positive_of_cases arbitrarily_B hpowers m hm
  exact ⟨i+1,by simp,hi⟩
