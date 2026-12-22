import OMAReductions.R_oeis_a350072_R1

/-!
Squarefree case of https://oeis.org/A350072.
The separation, quotient, lower_base and capacity arguments adapt
Donald Frederick (@neurofoo), PR #262672, head 410a558ea71c972079b03291abf8284de7ceae5e.
https://github.com/lefttosolve2/open-math-agents/pull/262672/files
Here the second successor also has multiplicity at most one if the top
gap is small. A telescoping bound then contradicts divisibility.
-/
namespace OMA.R_oeis_a350072_R1_H2_R2
open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le)


lemma separate {a b q : ℕ} (ab : a < b) (aq : a < q) (bq : b < 4*q)
    (ra : a%6 = 5) (rb : b%6 = 5) (rq : q%6 = 1) (hq : q.Prime)
    (da : q ∣ (a^2+a+1)) (db : q ∣ (b^2+b+1)) : False := by
  have id : (b-a)*(b+a+1)+(a^2+a+1)=(b^2+b+1) := by
    have h : b-a+a=b := by omega
    generalize b-a=d at h ⊢
    rw [← h]
    ring
  have diff : q ∣ (b-a)*(b+a+1) := by
    apply (Nat.dvd_add_iff_left da).mpr
    rwa [id]
  rcases hq.dvd_mul.mp diff with ⟨k,h⟩|⟨k,h⟩
  · have hk : k < 4 := by
      by_contra! h'
      have := Nat.mul_le_mul_left q h'
      omega
    have e := Nat.mul_mod q k 6
    rw [rq, one_mul, Nat.mod_mod] at e
    have nz : k ≠ 0 := by intro z; rw [z,mul_zero] at h; omega
    omega
  · have hk : k < 5 := by
      by_contra! h'
      have := Nat.mul_le_mul_left q h'
      omega
    have e := Nat.mul_mod q k 6
    rw [rq, one_mul, Nat.mod_mod] at e
    omega

lemma no_square {p q : ℕ} (pq : p < 4*q) (hp : 17 ≤ p)
    (factors : ∀ r : ℕ, r.Prime → r ∣ (p^2+p+1) → 17 ≤ r) : ¬ q^2 ∣ (p^2+p+1) := by
  rintro ⟨k,h⟩
  have pos : 0 < k := by
    by_contra! h0
    simp [show k=0 by omega] at h
  have ne : k ≠ 1 := by
    intro he
    rw [he, mul_one] at h
    rcases le_or_gt q p with l|l
    · nlinarith [Nat.pow_le_pow_left l 2]
    · nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2]
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd ne
  have h17 := (factors r hr (hd.trans (show k ∣ (p^2+p+1) by rw [h]; exact dvd_mul_left _ _))).trans
    (Nat.le_of_dvd pos hd)
  nlinarith only [h, Nat.mul_le_mul_left (q^2) h17,
    Nat.pow_le_pow_left (show p+1 ≤ 4*q by omega) 2, hp]

lemma telescope (S : Finset ℕ) (Q : ℕ) (hQ : 17 ≤ Q)
    (facts : ∀ p ∈ S, 17 ≤ p ∧ p.Prime ∧ nextPrime p ≤ Q) :
    17^2 * (∏ p ∈ S, nextPrime p ^ 2) ≤ Q^2 * ∏ p ∈ S, (p^2+p+1) := by
  induction S using Finset.induction_on_max generalizing Q with
  | empty => simpa using Nat.pow_le_pow_left hQ 2
  | insert p S top ih =>
    obtain ⟨hp,pr,ub⟩ := facts p (mem_insert_self ..)
    have h := ih p hp (fun v hv => ⟨(facts v (mem_insert_of_mem hv)).1,
      (facts v (mem_insert_of_mem hv)).2.1,next_le (top v hv) pr⟩)
    have ne : p ∉ S := fun he => (top p he).false
    rw [prod_insert ne, prod_insert ne, mul_left_comm, ← mul_assoc (Q^2)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ub 2) (h.trans
      (Nat.mul_le_mul_right _ (show p^2 ≤ (p^2+p+1) by omega))) |>.trans_eq (by ring)

lemma once (S : Finset ℕ) {q : ℕ} (hq : q.Prime) (rq : q%6=1)
    (facts : ∀ p ∈ S, 17 ≤ p ∧ p%6=5 ∧ p < 4*q)
    (single : ∀ a ∈ S, ∀ b ∈ S, a < b → a < q)
    (fac : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ (p^2+p+1) → 17 ≤ r) :
    ¬ q^2 ∣ ∏ p ∈ S, (p^2+p+1) := by
  intro d
  have dq := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans d
  obtain ⟨p,hp,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp dq
  obtain ⟨lp,rp,pq⟩ := facts p hp
  have rest : Nat.Coprime q (∏ v ∈ S.erase p, (v^2+v+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    obtain ⟨vp,mem⟩ := mem_erase.mp hv
    obtain ⟨_,rv,vq⟩ := facts v mem
    apply hq.coprime_iff_not_dvd.mpr
    intro dv
    rcases lt_or_gt_of_ne vp with lt|gt
    · exact separate lt (single v mem p hp lt) pq rv rp rq hq dv dp
    · exact separate gt (single p hp v mem gt) vq rp rv rq hq dp dv
  apply no_square pq lp (fac p hp)
  apply (rest.pow_left 2).dvd_of_dvd_mul_right
  rwa [Finset.mul_prod_erase _ (fun x : ℕ => x^2+x+1) hp]

/-- The second largest base has its successor at most one quarter
of the largest base. No connectivity assumption is required. -/
theorem gap (S : Finset ℕ) {M : ℕ} (hM : M ∈ S)
    (top : ∀ p ∈ S, p ≤ M)
    (facts : ∀ p ∈ S, 17 ≤ p ∧ p.Prime ∧ p%6=5)
    (closed : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ (p^2+p+1) → ∃ u ∈ S, nextPrime u = r)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣ ∏ p ∈ S, nextPrime p ^ 2)
    (u : ℕ) (hu : u ∈ S) (huM : u < M)
    (second : ∀ a ∈ S, a < M → a ≤ u) :
    4 * nextPrime u ≤ M ∧ 4624 ≤ nextPrime M ∧
      nextPrime M * (∏ p ∈ S, (p^2+p+1)) ≤ ∏ p ∈ S, nextPrime p ^ 2 := by
  let Q := nextPrime M
  let q := nextPrime u
  obtain ⟨lo,mp,_⟩ := facts M hM
  have lt : M < Q := (next_spec M).1
  have qm : q ≤ M := next_le huM mp
  have uq : u < q := (next_spec u).1
  have qp : q.Prime := (next_spec u).2
  have Qp : Q.Prime := (next_spec M).2
  have fac : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ (p^2+p+1) → 17 ≤ r := by
    intro p hp r hr hd
    obtain ⟨v,hv,rfl⟩ := closed p hp r hr hd
    exact (facts v hv).1.trans (next_spec v).1.le
  obtain ⟨c,hc⟩ := div
  have force (v : ℕ) (hv : v ∈ S) (h : M < 4 * nextPrime v)
      (hs : ∀ a ∈ S, ∀ b ∈ S, a < b → a < nextPrime v) : nextPrime v ∣ c := by
    by_contra bad
    have d : nextPrime v ^ 2 ∣ ∏ p ∈ S, nextPrime p ^ 2 :=
      dvd_prod_of_mem (fun p => nextPrime p ^ 2) hv
    rw [hc] at d
    obtain ⟨x,hx,dx⟩ := ((next_spec v).2.prime.dvd_finsetProd_iff _).mp
      ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans
        ((((next_spec v).2.coprime_iff_not_dvd.mpr bad).pow_left 2).dvd_of_dvd_mul_right d))
    have r := OMA.R_oeis_a350072_R1.cubic_prime_residue (p := x) (next_spec v).2
      (by have := (facts v hv).1; have := (next_spec v).1; omega) dx
    exact once S (next_spec v).2 r
      (fun p hp => ⟨(facts p hp).1,(facts p hp).2.2,(top p hp).trans_lt h⟩)
      hs fac ((((next_spec v).2.coprime_iff_not_dvd.mpr bad).pow_left 2).dvd_of_dvd_mul_right d)
  have Qc : Q ∣ c := force M hM (by change M < 4*Q; omega) fun a ha _ _ _ =>
    (top a ha).trans_lt lt
  have cp : 0 < c := by
    have hpos : 0 < ∏ p ∈ S, nextPrime p ^ 2 :=
      Finset.prod_pos fun p _ => pow_pos (next_spec p).2.pos _
    rw [hc] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have large := Nat.le_of_dvd cp Qc
  have bound : 4*q ≤ M := by
    by_contra! hsmall
    have qc : q ∣ c := force u hu hsmall fun a ha b hb ab =>
      (second a ha (ab.trans_le (top b hb))).trans_lt uq
    have co : Q.Coprime q := Qp.coprime_iff_not_dvd.mpr fun d =>
      (qm.trans_lt lt).not_ge (Nat.le_of_dvd qp.pos d)
    have lb := Nat.le_of_dvd cp (co.mul_dvd_of_dvd_of_dvd Qc qc)
    have tel := telescope S Q (by omega) fun p hp => by
      refine ⟨(facts p hp).1,(facts p hp).2.1,?_⟩
      exact next_le ((top p hp).trans_lt lt) Qp
    rw [hc, mul_left_comm] at tel
    rw [mul_comm (Q^2)] at tel
    have ub := Nat.le_of_mul_le_mul_left tel
      (show 0 < ∏ p ∈ S, (p^2+p+1) from Finset.prod_pos fun p _ => Nat.succ_pos _)
    obtain ⟨v,hv,mv,vM⟩ := Nat.exists_prime_lt_and_le_two_mul M mp.ne_zero
    have b : Q ≤ 2*M := (next_le mv hv).trans vM
    nlinarith only [lb,ub, Nat.mul_lt_mul_of_pos_left (show Q < 17^2*q by omega) Qp.pos]

  refine ⟨bound, ?_, ?_⟩
  let T := S.erase M
  have hq : 17 ≤ q := (facts u hu).1.trans uq.le
  have tel := telescope T q hq fun p hp => by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    have le := second p mem ((top p mem).lt_of_ne ne)
    exact ⟨(facts p mem).1,(facts p mem).2.1,next_le (le.trans_lt uq) qp⟩
  have hh : Q^2 * (∏ p ∈ T, nextPrime p ^ 2) = (M^2+M+1) * (∏ p ∈ T, (p^2+p+1)) * c := by
    unfold T Q
    rwa [mul_prod_erase _ (fun x : ℕ => x^2+x+1) hM, mul_prod_erase _ (fun p => nextPrime p ^ 2) hM]
  have pos : 0 < ∏ p ∈ T, (p^2+p+1) := prod_pos fun p _ => Nat.succ_pos _
  have mid : 17^2 * (M^2+M+1) * c ≤ Q^2 * q^2 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = Q^2 * (17^2 * (∏ p ∈ T, nextPrime p ^ 2)) := by
        rw [mul_left_comm (Q^2), hh]; ring
      _ ≤ Q^2 * (q^2 * ∏ p ∈ T, (p^2+p+1)) := Nat.mul_le_mul_left _ tel
      _ = _ := by ring
  have lb : (4*q)^2 ≤ (M^2+M+1) := (Nat.pow_le_pow_left bound 2).trans (by omega)
  have il : 17^2 * (4*q)^2 * Q ≤ Q^2*q^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ lb) large).trans mid
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q*q^2 by have := Qp.pos; positivity)
  nlinarith only [il]
  rw [hc, mul_comm]
  exact Nat.mul_le_mul_left _ large

open OMA.R_oeis_a350072_R1 (successor_injective next_value shift_exponent)

-- The forced chain from 5 and 11 follows PR #262672.
theorem lower_base (S : Finset ℕ)
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) :
    ∀ p ∈ S, 17 ≤ p := by
  have force {p u q : ℕ} (hp : p ∈ S) (hu : u.Prime)
      (hq : q.Prime) (huq : nextPrime u = q) (d : q ∣ p^2+p+1) : u ∈ S := by
    obtain ⟨v,hv,eq⟩ := closed p hp q hq d
    have h := successor_injective hu (facts v hv).1 (huq.trans eq.symm)
    exact h.symm ▸ hv
  have no5 (h5 : 5 ∈ S) : False := by
    have h29 : 29 ∈ S := force (q := 31) h5 (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    have h61 : 61 ∈ S := force (q := 67) h29 (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    have := (facts 61 h61).2
    omega
  intro p hp
  have := (facts p hp).2
  have opts : 17 ≤ p ∨ p=5 ∨ p=11 := by omega
  rcases opts with ok|rfl|rfl
  · exact ok
  · exact False.elim (no5 hp)
  · have h5 : 5 ∈ S := force (q := 7) hp (by decide) (by decide)
      (next_value (by decide) (by decide) (by decide)) (by decide)
    exact False.elim (no5 h5)

lemma extend {a b : ℕ} (hb : b.Prime) (h : 10*b ≤ 13*a)
    (tail : ∀ p : ℕ, b ≤ p → p < 4^16 → 10*nextPrime p ≤ 13*p) :
    ∀ p : ℕ, a ≤ p → p < 4^16 → 10*nextPrime p ≤ 13*p := by
  intro p hp ub
  by_cases lt : p < b
  · have := next_le lt hb
    omega
  · exact tail p (by omega) ub

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem prime_chain : ∀ p : ℕ, 17 ≤ p → p < 4^16 → 10*nextPrime p ≤ 13*p := by
  refine extend (b := 19) (by norm_num) (by decide) ?_
  refine extend (b := 23) (by norm_num) (by decide) ?_
  refine extend (b := 29) (by norm_num) (by decide) ?_
  refine extend (b := 37) (by norm_num) (by decide) ?_
  refine extend (b := 47) (by norm_num) (by decide) ?_
  refine extend (b := 61) (by norm_num) (by decide) ?_
  refine extend (b := 79) (by norm_num) (by decide) ?_
  refine extend (b := 101) (by norm_num) (by decide) ?_
  refine extend (b := 131) (by norm_num) (by decide) ?_
  refine extend (b := 167) (by norm_num) (by decide) ?_
  refine extend (b := 211) (by norm_num) (by decide) ?_
  refine extend (b := 271) (by norm_num) (by decide) ?_
  refine extend (b := 349) (by norm_num) (by decide) ?_
  refine extend (b := 449) (by norm_num) (by decide) ?_
  refine extend (b := 577) (by norm_num) (by decide) ?_
  refine extend (b := 743) (by norm_num) (by decide) ?_
  refine extend (b := 953) (by norm_num) (by decide) ?_
  refine extend (b := 1237) (by norm_num) (by decide) ?_
  refine extend (b := 1607) (by norm_num) (by decide) ?_
  refine extend (b := 2089) (by norm_num) (by decide) ?_
  refine extend (b := 2713) (by norm_num) (by decide) ?_
  refine extend (b := 3517) (by norm_num) (by decide) ?_
  refine extend (b := 4567) (by norm_num) (by decide) ?_
  refine extend (b := 5927) (by norm_num) (by decide) ?_
  refine extend (b := 7703) (by norm_num) (by decide) ?_
  refine extend (b := 10009) (by norm_num) (by decide) ?_
  refine extend (b := 13009) (by norm_num) (by decide) ?_
  refine extend (b := 16903) (by norm_num) (by decide) ?_
  refine extend (b := 21961) (by norm_num) (by decide) ?_
  refine extend (b := 28549) (by norm_num) (by decide) ?_
  refine extend (b := 37097) (by norm_num) (by decide) ?_
  refine extend (b := 48221) (by norm_num) (by decide) ?_
  refine extend (b := 62687) (by norm_num) (by decide) ?_
  refine extend (b := 81463) (by norm_num) (by decide) ?_
  refine extend (b := 105899) (by norm_num) (by decide) ?_
  refine extend (b := 137659) (by norm_num) (by decide) ?_
  refine extend (b := 178951) (by norm_num) (by decide) ?_
  refine extend (b := 232633) (by norm_num) (by decide) ?_
  refine extend (b := 302417) (by norm_num) (by decide) ?_
  refine extend (b := 393137) (by norm_num) (by decide) ?_
  refine extend (b := 511061) (by norm_num) (by decide) ?_
  refine extend (b := 664379) (by norm_num) (by decide) ?_
  refine extend (b := 863689) (by norm_num) (by decide) ?_
  refine extend (b := 1122761) (by norm_num) (by decide) ?_
  refine extend (b := 1459589) (by norm_num) (by decide) ?_
  refine extend (b := 1897459) (by norm_num) (by decide) ?_
  refine extend (b := 2466691) (by norm_num) (by decide) ?_
  refine extend (b := 3206677) (by norm_num) (by decide) ?_
  refine extend (b := 4168667) (by norm_num) (by decide) ?_
  refine extend (b := 5419213) (by norm_num) (by decide) ?_
  refine extend (b := 7044959) (by norm_num) (by decide) ?_
  refine extend (b := 9158417) (by norm_num) (by decide) ?_
  refine extend (b := 11905937) (by norm_num) (by decide) ?_
  refine extend (b := 15477703) (by norm_num) (by decide) ?_
  refine extend (b := 20120999) (by norm_num) (by decide) ?_
  refine extend (b := 26157293) (by norm_num) (by decide) ?_
  refine extend (b := 34004479) (by norm_num) (by decide) ?_
  refine extend (b := 44205817) (by norm_num) (by decide) ?_
  refine extend (b := 57467561) (by norm_num) (by decide) ?_
  refine extend (b := 74707819) (by norm_num) (by decide) ?_
  refine extend (b := 97120157) (by norm_num) (by decide) ?_
  refine extend (b := 126256199) (by norm_num) (by decide) ?_
  refine extend (b := 164133041) (by norm_num) (by decide) ?_
  refine extend (b := 213372953) (by norm_num) (by decide) ?_
  refine extend (b := 277384837) (by norm_num) (by decide) ?_
  refine extend (b := 360600283) (by norm_num) (by decide) ?_
  refine extend (b := 468780353) (by norm_num) (by decide) ?_
  refine extend (b := 609414437) (by norm_num) (by decide) ?_
  refine extend (b := 792238723) (by norm_num) (by decide) ?_
  refine extend (b := 1029910327) (by norm_num) (by decide) ?_
  refine extend (b := 1338883421) (by norm_num) (by decide) ?_
  refine extend (b := 1740548389) (by norm_num) (by decide) ?_
  refine extend (b := 2262712877) (by norm_num) (by decide) ?_
  refine extend (b := 2941526719) (by norm_num) (by decide) ?_
  refine extend (b := 3823984729) (by norm_num) (by decide) ?_
  refine extend (b := 4971180047) (by norm_num) (by decide) ?_
  intro p h u; omega

lemma bound_by_ratios (S : Finset ℕ) {Q A B : ℕ} (_hB : 0 < B)
    (lower : Q * (∏ p ∈ S, (p^2+p+1)) ≤ ∏ p ∈ S, nextPrime p ^ 2)
    (ratio : ∀ p ∈ S, A * nextPrime p ≤ B * p) :
    Q * (A^2)^S.card ≤ (B^2)^S.card := by
  have pos : 0 < ∏ p ∈ S, (p^2+p+1) := prod_pos fun p _ => Nat.succ_pos _
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (A^2)^S.card * (Q * ∏ p ∈ S, (p^2+p+1)) := by ring
    _ ≤ (A^2)^S.card * ∏ p ∈ S, nextPrime p ^ 2 := Nat.mul_le_mul_left _ lower
    _ ≤ (B^2)^S.card * ∏ p ∈ S, (p^2+p+1) := by
      rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro p hp
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left (ratio p hp) 2).trans (by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (by omega))

theorem size (S : Finset ℕ) {M : ℕ} (_hM : M ∈ S)
    (top : ∀ p ∈ S, p ≤ M)
    (facts : ∀ p ∈ S, 17 ≤ p ∧ p.Prime)
    (big : 4624 ≤ nextPrime M)
    (low : nextPrime M * (∏ p ∈ S, (p^2+p+1)) ≤ ∏ p ∈ S, nextPrime p ^ 2) :
    17 ≤ S.card := by
  by_contra! h
  have crude := bound_by_ratios S (A := 1) (B := 2) (by decide) low (by
    intro p hp
    obtain ⟨v,hv,mv,vM⟩ := Nat.exists_prime_lt_and_le_two_mul p (facts p hp).2.ne_zero
    rw [one_mul]
    exact (next_le mv hv).trans vM)
  simp only [one_pow, mul_one] at crude
  have upper := crude.trans (Nat.pow_le_pow_right (by decide) (by omega : S.card ≤ 16))
  have sharp := bound_by_ratios S (A := 10) (B := 13) (by decide) low fun p hp =>
    prime_chain p (facts p hp).1 (((top p hp).trans_lt (next_spec M).1).trans_le upper)
  have imp := (Nat.mul_le_mul_right _ big).trans sharp
  generalize S.card = j at h imp
  interval_cases j <;> norm_num at imp

-- Adapted from the related valuation comparison for two bases.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a350072.R2.H2.R1.lean#L245-L254 (via LTS Wiki)
theorem capacity (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q)
    (small : ∀ u ∈ S, (∑ p ∈ S, (p^2+p+1).factorization (nextPrime u)) ≤ 2) :
    (∏ p ∈ S, (p^2+p+1)) ∣ ∏ u ∈ S, nextPrime u ^ 2 := by
  have hg (p : ℕ) (_ : p ∈ S) : p^2+p+1 ≠ 0 := Nat.succ_ne_zero _
  have hs (p : ℕ) (_ : p ∈ S) : nextPrime p ^ 2 ≠ 0 :=
    pow_ne_zero _ (next_spec p).2.ne_zero
  refine (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hg)
    (prod_ne_zero_iff.mpr hs)).mp (Finsupp.le_def.mpr fun q => ?_)
  by_cases hq : q.Prime
  · by_cases d : q ∣ ∏ p ∈ S, (p^2+p+1)
    · obtain ⟨p,hp,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
      obtain ⟨u,hu,rfl⟩ := closed p hp q hq dp
      rw [Nat.factorization_prod_apply hg, shift_exponent S (fun _ => 2) pr hu]
      exact small u hu
    · rw [Nat.factorization_eq_zero_of_not_dvd d]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Unconditional restrictions on every squarefree support, without connectivity. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2) →
    17 ≤ S.card ∧ ∃ M ∈ S, 4624 ≤ nextPrime M ∧
      ∀ p ∈ S, p ≠ M → 4 * nextPrime p ≤ M

/-- Only large, separated, strongly connected supports remain. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 17 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) →
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ p^2+p+1) →
    ∀ M ∈ S, 4624 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → 4 * nextPrime p ≤ M) →
      ¬ (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2)

theorem sparse : H1 := by
  intro S hs pr div
  have closed (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r.Prime) (d : r ∣ p^2+p+1) :
      ∃ u ∈ S, nextPrime u = r := by
    have h := (d.trans (dvd_prod_of_mem (fun v => v^2+v+1) hp)).trans div
    obtain ⟨v,hv,dv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    exact ⟨v,hv,((Nat.prime_dvd_prime_iff_eq hr (next_spec v).2).mp
      (hr.dvd_of_dvd_pow dv)).symm⟩
  have res := OMA.R_oeis_a350072_R1.squarefree_residues S pr div
  have lo := lower_base S (fun p hp => ⟨pr p hp,res p hp⟩) closed
  have ne : S.Nonempty := card_pos.mp (by omega)
  let M := S.max' ne
  have hM : M ∈ S := max'_mem _ _
  have top (p : ℕ) (hp : p ∈ S) : p ≤ M := le_max' S p hp
  have nn : (S.erase M).Nonempty := card_pos.mp (by rw [card_erase_of_mem hM]; omega)
  let u := (S.erase M).max' nn
  have hu : u ∈ S.erase M := max'_mem _ _
  obtain ⟨neM,hsu⟩ := mem_erase.mp hu
  have second (p : ℕ) (hp : p ∈ S) (lt : p < M) : p ≤ u :=
    le_max' _ p (mem_erase.mpr ⟨lt.ne,hp⟩)
  obtain ⟨bound,big,low⟩ := gap S hM top (fun p hp => ⟨lo p hp,pr p hp,res p hp⟩)
    closed div u hsu ((top u hsu).lt_of_ne neM) second
  refine ⟨size S hM top (fun p hp => ⟨lo p hp,pr p hp⟩) big low,M,hM,big,?_⟩
  intro p hp hne
  have le := second p hp ((top p hp).lt_of_ne hne)
  exact (Nat.mul_le_mul_left 4 (next_le (le.trans_lt (next_spec u).1) (next_spec u).2)).trans bound

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H2 := by
  intro restrict exclude S hcard facts closed conn
  by_contra! small
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (facts p hp).1
  have div := capacity S pr closed small
  obtain ⟨big,M,hM,large,sep⟩ := restrict S (by omega) pr div
  exact exclude S big facts closed conn M hM large sep div

end OMA.R_oeis_a350072_R1_H2_R2
