import OMAReductions.R_oeis_a364246_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a364246.R1.H2.R1.H2
-- The two bounds on the multiplier depend on whether the kernel has a prime factor above p.

/-! A backward gap argument for A364246.
Before the first term covering all primes below p, control only the size
of the multiplier of the greedy kernel. This prevents a pair of factors
above p with a missing prime between them. At the first cover itself
no size control is needed, by minimality of the chosen multiple.
-/

namespace OMA.R_oeis_a364246_R1_H2_R1_H2_R1
open OMA.S_oeis_a364246

/-- While coverage is still pending, a kernel supported at or below p
needs a multiplier of at most p squared. -/
def H1 : Prop :=
  ∀ p i m : ℕ, p.Prime →
    (∀ j, 0 < j → j ≤ i+2 → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) →
    a (i+2) = kOf (a (i+1)) * m →
    (∀ r : ℕ, r.Prime → p < r → ¬r ∣ kOf (a (i+1))) → m ≤ p*p

/-- In the same range, a kernel with a factor above p needs a multiplier
of at most p. -/
def H2 : Prop :=
  ∀ p i m : ℕ, p.Prime →
    (∀ j, 0 < j → j ≤ i+2 → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) →
    a (i+2) = kOf (a (i+1)) * m →
    (∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ kOf (a (i+1))) → m ≤ p

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L16-L19 (via LTS Wiki)
private lemma missing_exists {x : ℕ} (hx : 0 < x) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ x := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p,h, fun hd => by have := Nat.le_of_dvd hx hd; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L21-L26 (via LTS Wiki)
private lemma sieve_nonempty {x : ℕ}
    (h : ¬∀ q ∈ Finset.range (gpf x), q.Prime → q ∣ x) :
    ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬q ∣ x).Nonempty := by
  push Not at h
  obtain ⟨q,hq,hp,hn⟩ := h
  exact ⟨q,Finset.mem_filter.mpr ⟨hq,hp,hn⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L28-L38 (via LTS Wiki)
private lemma kernel_large {x : ℕ} (hx : 0 < x) : 1 < kOf x := by
  classical
  unfold kOf
  split_ifs with h
  · have hm := Nat.sInf_mem (s:={p : ℕ | p.Prime ∧ ¬p ∣ x}) (missing_exists hx)
    exact hm.1.one_lt
  · obtain ⟨q,hq⟩ := sieve_nonempty h
    have d := Finset.dvd_prod_of_mem id hq
    have hp := (Finset.mem_filter.mp hq).2.1
    have hpos : 0 < ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬q ∣ x).prod id := Finset.prod_pos (fun i hi => (Finset.mem_filter.mp hi).2.1.pos)
    exact hp.one_lt.trans_le (Nat.le_of_dvd hpos d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L58-L61 (via LTS Wiki)
private lemma tab_len (n : ℕ) : (tab n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L63-L78 (via LTS Wiki)
private lemma index_eq {n j : ℕ} (hj : j ≤ n) : (tab n).getD j 0 = a (j+1) := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [tab, List.getD_append _ _ _ _ (by rw [tab_len]; omega)]
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · rw [tab, List.getD_append _ _ _ _ (by rw [tab_len]; omega)]
      exact ih h
    · have : j=n+1 := by omega
      subst j
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L80-L81 (via LTS Wiki)
private lemma end_value (n : ℕ) : (tab n).getD ((tab n).length-1) 0 = a (n+1) := by
  rw [tab_len,Nat.add_sub_cancel,index_eq (le_refl n)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L83-L86 (via LTS Wiki)
private lemma next_value (n : ℕ) : next (tab n) = a (n+2) := by
  rw [← index_eq (le_refl (n+1)),tab,List.getD_eq_getElem]
  · simp [tab_len]
  · simp [tab_len]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L88-L98 (via LTS Wiki)
private lemma tab_value {n z : ℕ} : z ∈ tab n ↔ ∃ j, 0 < j ∧ j ≤ n+1 ∧ a j = z := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
    have hi' : i ≤ n := by rw [tab_len] at hi; omega
    refine ⟨i+1,by omega,by omega,?_⟩
    rw [← index_eq hi',List.getD_eq_getElem _ _ hi,he]
  · rintro ⟨j,hj,hjn,he⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    rw [← he, ← index_eq (show i ≤ n by omega),List.getD_eq_getElem _ _ (by rw [tab_len]; omega)]
    exact List.getElem_mem _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L100-L114 (via LTS Wiki)
private lemma next_spec {n : ℕ} (hx : 0 < a (n+1)) :
    let k := kOf (a (n+1))
    IsLeast {z : ℕ | 0 < z ∧ z ∉ tab n ∧ k ∣ z} (a (n+2)) := by
  dsimp only
  rw [← next_value, next,end_value]
  have hk : 0 < kOf (a (n+1)) := by have := kernel_large hx; omega
  let m := (tab n).sum + 1
  let z := kOf (a (n+1)) * m
  have hm : 0 < m := Nat.succ_pos _
  have hn : z ∉ tab n := by
    intro hz
    have hle := List.single_le_sum (l:=tab n) (fun _ _ => Nat.zero_le _) z hz
    have hlarge : m ≤ z := Nat.le_mul_of_pos_left _ hk
    exact Nat.not_succ_le_self _ (hlarge.trans hle)
  exact ⟨Nat.sInf_mem ⟨z,Nat.mul_pos hk hm,hn,dvd_mul_right _ _⟩, fun _ => Nat.sInf_le⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L116-L119 (via LTS Wiki)
private lemma a_pos (n : ℕ) : 0 < a (n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact (next_spec ih).1.1

-- Strengthening of kernel_factor from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a364246.R1.H2.R1.lean#L184-L202 (via LTS Wiki)
private lemma predecessor_gap {p r s x : ℕ} (hx : 0 < x)
    (hprev : ¬(∀ z : ℕ, z.Prime → z < p → z ∣ x))
    (hr : r.Prime) (hs : s.Prime) (hpr : p < r) (hrs : r < s)
    (hd : s ∣ kOf x) (hn : ¬r ∣ kOf x) :
    r ∣ x ∧ ¬s ∣ x ∧ ∃ t : ℕ, t.Prime ∧ s < t ∧ t ∣ x := by
  classical
  unfold kOf at hd hn
  split_ifs at hd hn with h
  · have hm := Nat.sInf_mem (s:={t : ℕ | t.Prime ∧ ¬t ∣ x}) (missing_exists hx)
    have he := (hm.1.eq_one_or_self_of_dvd s hd).resolve_left hs.ne_one
    exfalso
    apply hprev
    intro z hz hzp
    by_contra hnd
    have := Nat.sInf_le (s:={t : ℕ | t.Prime ∧ ¬t ∣ x}) (show z ∈ _ from ⟨hz,hnd⟩)
    omega
  · obtain ⟨j,hj,hsj⟩ := (hs.prime.dvd_finsetProd_iff id).mp hd
    have hjp := (Finset.mem_filter.mp hj).2.1
    have he : s = j := (hjp.eq_one_or_self_of_dvd s hsj).resolve_left hs.ne_one
    subst j
    obtain ⟨hsg,_,hns⟩ := Finset.mem_filter.mp hj
    have hlt : s < gpf x := Finset.mem_range.mp hsg
    obtain ⟨t,ht,hst⟩ := Finset.lt_sup_iff.mp hlt
    refine ⟨?_,hns,t,(Nat.mem_primeFactors.mp ht).1,hst,(Nat.mem_primeFactors.mp ht).2.1⟩
    by_contra hnr
    apply hn
    have hmem : r ∈ ((Finset.range (gpf x)).filter fun z => z.Prime ∧ ¬z ∣ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrs.trans hlt),hr,hnr⟩
    exact Finset.dvd_prod_of_mem id hmem

private lemma prime_separation {q s : ℕ} (hq : q.Prime) (hs : s.Prime) (hlt : q < s) :
    ¬q ∣ s := by
  intro hd
  exact hlt.ne ((hs.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)

private lemma high_pair (h1 : H1) (h2 : H2) {p i q s : ℕ} (hp : p.Prime)
    (hbefore : ∀ j, 0 < j → j ≤ i+2 → ¬(∀ z : ℕ, z.Prime → z < p → z ∣ a j))
    (hq : q.Prime) (hs : s.Prime) (hpq : p < q) (hqs : q < s)
    (hqd : q ∣ a (i+2)) (hsd : s ∣ a (i+2)) : s ∣ kOf (a (i+1)) := by
  obtain ⟨m,hm⟩ := (next_spec (a_pos i)).1.2.2
  have hmpos : 0 < m := by
    have hpos : 0 < a (i+2) := a_pos (i+1)
    rw [hm] at hpos
    by_contra! hzero
    have hz : m = 0 := by omega
    simp [hz] at hpos
  rw [hm] at hqd hsd
  by_contra hn
  have hsm := (hs.dvd_mul.mp hsd).resolve_left hn
  by_cases hk : ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ kOf (a (i+1))
  · exact (not_lt_of_ge ((Nat.le_of_dvd hmpos hsm).trans (h2 p i m hp hbefore hm hk)))
      (hpq.trans hqs)
  · have hlow : ∀ r : ℕ, r.Prime → p < r → ¬r ∣ kOf (a (i+1)) :=
      fun r hr hpr hd => hk ⟨r,hr,hpr,hd⟩
    have hqm := (hq.dvd_mul.mp hqd).resolve_left (hlow q hq hpq)
    have hbound := h1 p i m hp hbefore hm hlow
    obtain ⟨l,hl⟩ := hsm
    rw [hl] at hqm hmpos hbound
    have hql := (hq.dvd_mul.mp hqm).resolve_left (prime_separation hq hs hqs)
    have hlpos : 0 < l := by
      by_contra! hzero
      have hz : l = 0 := by omega
      simp [hz] at hmpos
    have hpl := hpq.trans_le (Nat.le_of_dvd hlpos hql)
    exact (not_lt_of_ge hbound) (((Nat.mul_lt_mul_left hp.pos).mpr hpl).trans_le
      (Nat.mul_le_mul_right l (hpq.trans hqs).le))

private lemma no_gap (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (i : ℕ)
    (hbefore : ∀ j, 0 < j → j ≤ i+1 → ¬(∀ z : ℕ, z.Prime → z < p → z ∣ a j)) :
    ∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → p < q → q < r → r < s →
      q ∣ a (i+1) → ¬r ∣ a (i+1) → s ∣ a (i+1) → False := by
  induction i with
  | zero =>
    intro q r s hq hr hs hpq hqr hrs hqdiv
    exact (hq.not_dvd_one hqdiv).elim
  | succ i ih =>
    intro q r s hq hr hs hpq hqr hrs hqdiv hrmiss hsdiv
    have hsk := high_pair h1 h2 hp (i:=i) hbefore hq hs hpq (hqr.trans hrs) hqdiv hsdiv
    have hrk : ¬r ∣ kOf (a (i+1)) :=
      fun hd => hrmiss (dvd_trans hd (next_spec (a_pos i)).1.2.2)
    obtain ⟨hrd,hsn,t,ht,hst,htd⟩ := predecessor_gap (a_pos i)
      (hbefore (i+1) (by omega) (by omega)) hr hs (hpq.trans hqr) hrs hsk hrk
    exact ih (fun j hj hjb => hbefore j hj (by omega)) r s t hr hs ht (hpq.trans hqr)
      hrs hst hrd hsn htd

/-- Removing a large factor from the multiplier would give an earlier cover. -/
private lemma first_factor {i p s : ℕ}
    (hcov : ∀ z : ℕ, z.Prime → z < p → z ∣ a (i+2))
    (hf : ∀ j, 0 < j → j < i+2 → ¬(∀ z : ℕ, z.Prime → z < p → z ∣ a j))
    (hs : s.Prime) (hps : p < s) (hd : s ∣ a (i+2)) : s ∣ kOf (a (i+1)) := by
  let k := kOf (a (i+1))
  have hmin := next_spec (a_pos i)
  obtain ⟨m,hm⟩ := hmin.1.2.2
  rw [hm] at hd
  by_contra hn
  obtain ⟨l,hl⟩ := (hs.dvd_mul.mp hd).resolve_left hn
  have he : a (i+2) = k*l*s := by
    change a (i+2) = kOf (a (i+1))*l*s
    rw [hm,hl,Nat.mul_comm s l,Nat.mul_assoc]
  have hpos : 0 < k*l := by
    have h := hmin.1.1
    rw [he] at h
    by_contra! hzero
    have hz : k*l = 0 := by omega
    simp only [hz,Nat.zero_mul,lt_self_iff_false] at h
  have hlt : k*l < a (i+2) := by
    rw [he]
    simpa only [Nat.mul_one] using (Nat.mul_lt_mul_left hpos).mpr hs.one_lt
  have hmem : k*l ∈ tab i := by
    by_contra hnmem
    exact (not_lt_of_ge (hmin.2 (show k*l ∈ {z : ℕ | 0 < z ∧ z ∉ tab i ∧ k ∣ z} from
      ⟨hpos,hnmem,dvd_mul_right _ _⟩))) hlt
  obtain ⟨j,hj,hji,hej⟩ := tab_value.mp hmem
  apply hf j hj (by omega)
  intro z hz hzp
  rw [hej]
  have hzd := hcov z hz hzp
  rw [he] at hzd
  exact (hz.dvd_mul.mp hzd).resolve_right (prime_separation hz hs (hzp.trans hps))

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1_H2_R1.H2 := by
  intro h1 h2 n p hp hf q hq hpq hqg
  obtain ⟨hn,hcov,hfirst⟩ := hf
  obtain ⟨s,hmem,hqs⟩ := Finset.lt_sup_iff.mp hqg
  obtain ⟨hs,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact hs.not_dvd_one hd
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  have hsk := first_factor (i:=i) hcov hfirst hs (hpq.trans hqs) hd
  by_contra hnq
  have hqk : ¬q ∣ kOf (a (i+1)) :=
    fun d => hnq (dvd_trans d (next_spec (a_pos i)).1.2.2)
  obtain ⟨hqd,hsn,t,ht,hst,htd⟩ := predecessor_gap (a_pos i)
    (hfirst (i+1) (by omega) (by omega)) hq hs hpq hqs hsk hqk
  exact no_gap h1 h2 hp i (fun j hj hjb => hfirst j hj (by omega))
    q s t hq hs ht hpq hqs hst hqd hsn htd

end
end OMA.R_oeis_a364246_R1_H2_R1_H2_R1
