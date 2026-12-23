import OMAReductions.R_mo_297783_R1
import Mathlib

-- Credit: @oneski
namespace OMA.R_mo_297783_R1_H1_R1
open OMA.S_mo_297783

/-- For a prime multiplier q, only the close range with too few positions
for the prime-counting argument remains. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ q →
  4 * (q-1) ≤ p → p ≤ q * (p.primeCounting + 1) →
  ∃ t, (q-1)*p < t ∧ t < q*p ∧ sieve t = q

/-- For a proper prime factor q of a composite multiplier, use the smaller
cofactor bound π(Mp/q) to restrict the remaining local visit problem. -/
def H2 : Prop := ∀ p M q : ℕ, p.Prime → q.Prime → q ∣ M → q < M →
  4 * (M-1) ≤ p → p ≤ q * ((M*p/q).primeCounting + 1) →
  ∃ t, (M-1)*p < t ∧ t < M*p ∧ sieve t = q



section Reduction

private theorem lastVisit_succ (n q : ℕ) : lastVisit (n+1) q = if q = sieve n then n else lastVisit n q := rfl

private theorem mem_primeDivisors_iff {n q : ℕ} (hn : 0 < n) :
    q ∈ primeDivisors n ↔ q.Prime ∧ q ∣ n := by
  simp only [primeDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · tauto
  · rintro ⟨hp, hd⟩
    exact ⟨by have := Nat.le_of_dvd hn hd; omega, hp, hd⟩

private theorem select_spec {n : ℕ} (hn : 2 ≤ n) (last : ℕ → ℕ) :
    (select last n).Prime ∧ select last n ∣ n ∧
      ∀ q, q.Prime → q ∣ n → last (select last n) ≤ last q := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem := (mem_primeDivisors_iff (by omega : 0 < n)).2 ⟨hq, hqd⟩
  cases he : (primeDivisors n).argmin last with
  | none =>
    have := List.argmin_eq_none.mp he
    simp_all
  | some p =>
    have hm : p ∈ (primeDivisors n).argmin last := he
    have hp := (mem_primeDivisors_iff (by omega : 0 < n)).1 (List.argmin_mem hm)
    simpa [select, he] using And.intro hp.1 (And.intro hp.2
      (fun q hq hd => List.le_of_mem_argmin
        ((mem_primeDivisors_iff (by omega : 0 < n)).2 ⟨hq, hd⟩) hm))

/-- Every timestamp is strictly before the current index (except at index zero). -/
private theorem lastVisit_lt {n : ℕ} (hn : 0 < n) (q : ℕ) : lastVisit n q < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastVisit_succ]
    split_ifs
    · omega
    · by_cases h : n = 0
      · subst n; simp [lastVisit]
      · have := ih (by omega); omega

/-- A positive timestamp is a genuine earlier selection of that prime. -/
private theorem lastVisit_origin (n q : ℕ) :
    lastVisit n q = 0 ∨
      (0 < lastVisit n q ∧ lastVisit n q < n ∧ sieve (lastVisit n q) = q) := by
  induction n with
  | zero => simp [lastVisit]
  | succ n ih =>
    by_cases h : q = sieve n
    · rw [lastVisit_succ, if_pos h]
      by_cases hn : n = 0
      · exact Or.inl hn
      · exact Or.inr ⟨by omega, by omega, h.symm⟩
    · simpa only [lastVisit_succ, if_neg h] using
        ih.imp_right (fun ⟨hp, hb, hs⟩ => ⟨hp, by omega, hs⟩)

/-- Any selection before the current index is at most the stored timestamp. -/
private theorem selection_le_lastVisit {t n q : ℕ} (ht : t < n) (hs : sieve t = q) :
    t ≤ lastVisit n q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastVisit_succ]
    split_ifs with h
    · omega
    · have htn : t < n := by
        by_contra hh
        have : t = n := by omega
        subst t
        exact h hs.symm
      exact ih htn

/-- Exact positive-timestamp characterization, including the latest-visit property. -/
private theorem lastVisit_eq_iff {n q t : ℕ} (ht : 0 < t) :
    lastVisit n q = t ↔ t < n ∧ sieve t = q ∧
      ∀ u, t < u → u < n → sieve u ≠ q := by
  constructor
  · intro h
    rcases lastVisit_origin n q with hz | ⟨_, hb, hs⟩
    · omega
    · refine ⟨by omega, by simpa [h] using hs, ?_⟩
      intro u hu hun hus
      have := selection_le_lastVisit hun hus
      omega
  · rintro ⟨htn, hs, hlatest⟩
    have hle := selection_le_lastVisit htn hs
    rcases lastVisit_origin n q with hz | ⟨_, hb, hsel⟩
    · omega
    · by_contra hne
      exact hlatest _ (by omega) hb hsel

/-- A zero timestamp means that no positive visit has occurred yet. -/
private theorem lastVisit_eq_zero_iff (n q : ℕ) :
    lastVisit n q = 0 ↔ ∀ t, 0 < t → t < n → sieve t ≠ q := by
  constructor
  · intro hz t ht htn hs
    have := selection_le_lastVisit htn hs
    omega
  · intro h
    rcases lastVisit_origin n q with hz | ⟨hp, hb, hs⟩
    · exact hz
    · exact False.elim (h _ hp hb hs)

private theorem lastVisit_mono (q : ℕ) : Monotone (fun n => lastVisit n q) := by
  intro a b hab
  change lastVisit a q ≤ lastVisit b q
  rcases lastVisit_origin a q with hz | ⟨_, hb, hs⟩
  · omega
  · exact selection_le_lastVisit (lt_of_lt_of_le hb hab) hs

private theorem lastVisit_multiple_bound {n q : ℕ} (_hn : 0 < n) (hq : q.Prime) (hqd : q ∣ n) :
    lastVisit n q = 0 ∨
      (q ∣ lastVisit n q ∧ lastVisit n q ≤ n - q) := by
  rcases lastVisit_origin n q with hz | ⟨hp, hb, hs⟩
  · exact Or.inl hz
  · have htwo : 2 ≤ lastVisit n q := by
      by_contra hh
      have hone : lastVisit n q = 1 := by omega
      have : sieve 1 = 0 := by decide
      rw [hone, this] at hs
      have := hq.two_le
      omega
    have hd : q ∣ lastVisit n q := by
      have := (select_spec htwo (lastVisit (lastVisit n q))).2.1
      change sieve (lastVisit n q) ∣ lastVisit n q at this
      rwa [hs] at this
    obtain ⟨a, ha⟩ := hqd
    obtain ⟨b, hb'⟩ := hd
    have hab : b < a := by nlinarith [hq.two_le]
    right
    refine ⟨⟨b, hb'⟩, ?_⟩
    have : lastVisit n q + q ≤ n := by nlinarith [hq.two_le]
    omega

/-- A strictly oldest candidate is selected; no tie-breaking assumption is needed. -/
private theorem sieve_eq_of_strictly_oldest {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hpd : p ∣ n)
    (hold : ∀ q, q.Prime → q ∣ n → q ≠ p → lastVisit n p < lastVisit n q) :
    sieve n = p := by
  have h := select_spec hn (lastVisit n)
  change (sieve n).Prime ∧ sieve n ∣ n ∧ _ at h
  by_contra hne
  have := hold _ h.1 h.2.1 hne
  have hh : lastVisit n (sieve n) ≤ lastVisit n p := h.2.2 p hp hpd
  omega

/-- At `M*p`, a selection of every competitor after `(M-1)*p` forces `p` to win. -/
private theorem sieve_mul_eq_of_competitors_selected {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hcompetitors : ∀ q, q.Prime → q ∣ M * p → q ≠ p →
      ∃ t, (M - 1) * p < t ∧ t < M * p ∧ sieve t = q) :
    sieve (M * p) = p := by
  have hn : 2 ≤ M * p := by nlinarith [hp.two_le]
  have hpd : p ∣ M * p := dvd_mul_left p M
  apply sieve_eq_of_strictly_oldest hn hp hpd
  intro q hq hqd hne
  obtain ⟨t, ht, htn, hs⟩ := hcompetitors q hq hqd hne
  have hbound : lastVisit (M * p) p ≤ (M - 1) * p := by
    rcases lastVisit_multiple_bound (by omega : 0 < M * p) hp hpd with hz | ⟨_, hb⟩
    · omega
    · have : M * p - p = (M - 1) * p := by rw [Nat.sub_mul]; simp
      omega
  have := selection_le_lastVisit htn hs
  omega



/-- During a refresh-free interval the timestamp of `q` is at most its left endpoint. -/
private theorem lastVisit_le_of_no_refresh {a b n q : ℕ} (hn : n < b)
    (habs : ∀ t, a < t → t < b → sieve t ≠ q) : lastVisit n q ≤ a := by
  rcases lastVisit_origin n q with hz | ⟨_, ht, hs⟩
  · omega
  · by_contra h
    exact habs _ (by omega) (by omega) hs

/-- Distinct multiples of an absent prime have distinct selected blockers. -/
private theorem sieve_injOn_multiples_of_no_refresh {a b q : ℕ} (hq : q.Prime)
    (habs : ∀ t, a < t → t < b → sieve t ≠ q) :
    Set.InjOn sieve {n | a < n ∧ n < b ∧ q ∣ n ∧ 2 ≤ n} := by
  have ordered : ∀ n m, a < n → n < b → q ∣ n → 2 ≤ n →
      n < m → m < b → q ∣ m → 2 ≤ m → sieve n ≠ sieve m := by
    intro n m han hnb hqn hn hnm hmb hqm hm heq
    have hsel := select_spec hm (lastVisit m)
    change (sieve m).Prime ∧ sieve m ∣ m ∧ _ at hsel
    have hle := hsel.2.2 q hq hqm
    change lastVisit m (sieve m) ≤ lastVisit m q at hle
    have hprev := selection_le_lastVisit hnm heq
    have hbound := lastVisit_le_of_no_refresh hmb habs
    omega
  intro n hn m hm heq
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (ordered n m hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 h
      hm.2.1 hm.2.2.1 hm.2.2.2 heq)
  · exact h
  · exact False.elim (ordered m n hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 h
      hn.2.1 hn.2.2.1 hn.2.2.2 heq.symm)

/-- A blocker other than `q` divides the cofactor of a multiple of `q`. -/
private theorem sieve_dvd_cofactor {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hqn : q ∣ n)
    (hne : sieve n ≠ q) : sieve n ∣ n / q := by
  have hs := select_spec hn (lastVisit n)
  change (sieve n).Prime ∧ sieve n ∣ n ∧ _ at hs
  have hd : sieve n ∣ q * (n / q) := by simpa [Nat.mul_div_cancel' hqn] using hs.2.1
  rcases hs.1.dvd_mul.mp hd with h | h
  · have hpq : sieve n = q := by
      exact (Nat.prime_dvd_prime_iff_eq hs.1 hq).mp h
    exact False.elim (hne hpq)
  · exact h

/-- Pigeonhole bound: without a refresh, any finite collection of multiples is
bounded by the number of possible prime blockers in their cofactors. -/
private theorem card_multiples_le_primeCounting_of_no_refresh {a b q B : ℕ}
    (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, a < n ∧ n < b ∧ q ∣ n ∧ 2 ≤ n)
    (hB : ∀ n ∈ S, n / q ≤ B)
    (habs : ∀ t, a < t → t < b → sieve t ≠ q) :
    S.card ≤ Nat.primeCounting B := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn sieve
  · intro n hn
    obtain ⟨han, hnb, hqn, htwo⟩ := hS n hn
    have hs := select_spec htwo (lastVisit n)
    change (sieve n).Prime ∧ sieve n ∣ n ∧ _ at hs
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, hs.1⟩
    have hd := sieve_dvd_cofactor htwo hq hqn (habs n han hnb)
    exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos) hd).trans
      (hB n hn)
  · intro n hn m hm heq
    exact sieve_injOn_multiples_of_no_refresh hq habs (hS n hn) (hS m hm) heq

/-- More candidate multiples than possible blockers force a refresh. -/
private theorem exists_refresh_of_primeCounting_lt_card {a b q B : ℕ}
    (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, a < n ∧ n < b ∧ q ∣ n ∧ 2 ≤ n)
    (hB : ∀ n ∈ S, n / q ≤ B) (hcard : Nat.primeCounting B < S.card) :
    ∃ t, a < t ∧ t < b ∧ sieve t = q := by
  by_contra h
  have habs : ∀ t, a < t → t < b → sieve t ≠ q := by
    intro t hat htb heq
    exact h ⟨t, hat, htb, heq⟩
  have := card_multiples_le_primeCounting_of_no_refresh hq S hS hB habs
  omega



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/reductions/mo-297783.R1.lean#L12-L29 (via LTS Wiki)
private theorem sieve_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sieve (p ^ (a + 1)) = p := by
  have hpMem : p ∈ primeDivisors (p ^ (a + 1)) := by
    have hd := dvd_pow_self p (Nat.succ_ne_zero a)
    simp only [primeDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (pow_pos hp.pos _) hd), hp, hd⟩
  have huniq {q : ℕ} (hq : q ∈ primeDivisors (p ^ (a + 1))) : q = p := by
    simp only [primeDivisors, List.mem_filter, decide_eq_true_eq] at hq
    exact (Nat.prime_dvd_prime_iff_eq hq.2.1 hp).mp (hq.2.1.dvd_of_dvd_pow hq.2.2)
  unfold sieve select
  cases h : (primeDivisors (p ^ (a + 1))).argmin (lastVisit (p ^ (a + 1))) with
  | none =>
    rw [List.argmin_eq_none.mp h] at hpMem
    exact (List.not_mem_nil hpMem).elim
  | some q =>
    have hq : q ∈ (primeDivisors (p ^ (a + 1))).argmin (lastVisit (p ^ (a + 1))) := by
      simp [h]
    exact huniq (List.argmin_mem hq)

/-- A power of two forces a visit strictly between p and 2p. -/
private theorem two_visit_between {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ t, p < t ∧ t < 2 * p ∧ sieve t = 2 := by
  let k := Nat.log 2 p
  have hle : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hne : 2 ^ k ≠ p := by
    intro he
    have hd : p ∣ 2 ^ k := by rw [he]
    have hd2 := hp.dvd_of_dvd_pow hd
    have he2 := (Nat.prime_two.eq_one_or_self_of_dvd p hd2).resolve_left hp.ne_one
    omega
  have hlt : 2 ^ k < p := by omega
  refine ⟨2 ^ (k + 1), Nat.lt_pow_succ_log_self (by omega) p, ?_, ?_⟩
  · rw [pow_succ]; omega
  · exact sieve_prime_power Nat.prime_two k

/-- Exact H1 for M=2, strengthened to every prime p>2. -/
private theorem sieve_two_mul {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    sieve (2 * p) = p := by
  apply sieve_mul_eq_of_competitors_selected (by omega : 0 < 2) hp
  intro q hq hd hne
  have hq2 : q = 2 := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact (Nat.prime_two.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
    · exact False.elim (hne ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))
  subst q
  simpa using two_visit_between hp hp2

/-- A waiting q needs distinct blockers at consecutive multiples.  Every such
blocker divides a cofactor at most M*p/q. -/
private theorem refresh_of_few {p M q : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    (hq : q.Prime) (hqd : q ∣ M*p)
    (hqK : q * ((M*p/q).primeCounting + 1) < p) :
    ∃ t, (M-1)*p < t ∧ t < M*p ∧ sieve t = q := by
  let K := (M*p/q).primeCounting + 1
  let f : ℕ → ℕ := fun i => M * p - q * (i + 1)
  let S := (Finset.range K).image f
  have hstep : ∀ i, i < K → q * (i + 1) < p := by
    intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (by omega)) hqK
  have hsub : ∀ i, i < K → q * (i + 1) ≤ M * p := by
    intro i hi
    have := hstep i hi
    nlinarith
  have hS : ∀ n ∈ S, (M-1)*p < n ∧ n < M*p ∧ q ∣ n ∧ 2 ≤ n := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hi' : i < K := Finset.mem_range.mp hi
    have hs := hstep i hi'
    have hb := hsub i hi'
    have he : f i + q * (i+1) = M*p := Nat.sub_add_cancel hb
    have hm : (M-1)*p + p = M*p := by
      have heM : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
      nlinarith
    have hpos : 0 < q*(i+1) := Nat.mul_pos hq.pos (by omega)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · exact Nat.dvd_sub hqd (dvd_mul_right q (i+1))
    · have : p ≤ (M-1)*p := by nlinarith [hp.two_le]
      have := hp.two_le
      omega
  have hcard : S.card = K := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := hsub i (Finset.mem_range.mp hi)
    have hj' := hsub j (Finset.mem_range.mp hj)
    change M*p-q*(i+1) = M*p-q*(j+1) at hij
    have he : q*(i+1) = q*(j+1) := by omega
    nlinarith [hq.pos]
  apply exists_refresh_of_primeCounting_lt_card (B := M*p/q) hq S hS
    (fun n hn => Nat.div_le_div_right (hS n hn).2.1.le)
  rw [hcard]
  exact Nat.lt_succ_self _

open Filter Real


/-- For a fixed multiplier, the available primes eventually become too few to block every visit. -/
private theorem eventually_few_blockers (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ p : ℕ in atTop, 2 * M * ((p * M).primeCounting + 1) < p := by
  have hM' : 0 < M := by omega
  have ht : Tendsto (fun p : ℕ => p * M) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_mul_of_pos_right p hM') tendsto_id
  have hr : Tendsto (fun p : ℕ => ((p*M : ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hpi := hr.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlog := (Real.tendsto_log_atTop.comp hr).eventually
    (eventually_ge_atTop (8 * (M : ℝ)^2 * (Real.log 4 + 1)))
  filter_upwards [hpi,hlog,eventually_gt_atTop (4*M)] with p hpi hl hp
  change (⌊((p*M : ℕ):ℝ)⌋₊.primeCounting : ℝ) ≤ _ at hpi
  rw [Nat.floor_natCast] at hpi
  change 8 * (M : ℝ)^2 * (Real.log 4 + 1) ≤ Real.log ((p*M:ℕ):ℝ) at hl
  have hc : 0 < log 4 + 1 := by positivity
  have hm : 0 < (M : ℝ) := by positivity
  have hx : 0 < Real.log ((p*M:ℕ):ℝ) := lt_of_lt_of_le (by positivity) hl
  have hu := (le_div_iff₀ hx).mp hpi
  have hw := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (p*M).primeCounting)).trans hu
  push_cast at hw
  have hsmall : ((p*M).primeCounting:ℝ) * (8 * M^2) ≤ (p:ℝ) * M := by
    apply le_of_mul_le_mul_right _ hc
    convert hw using 1 <;> ring
  have hsmall' : ((p*M).primeCounting:ℝ) * (8*M) ≤ p := by
    apply le_of_mul_le_mul_right _ hm
    calc
      _ = ((p*M).primeCounting:ℝ) * (8 * M^2) := by ring
      _ ≤ _ := hsmall
  have hpr : 4 * (M:ℝ) < p := by exact_mod_cast hp
  exact_mod_cast (show 2*(M:ℝ)*(((p*M).primeCounting:ℝ)+1) < p by nlinarith)

/-- Each fixed multiplier has only finitely many possible exceptions. -/
theorem sieve_eventually_for_fixed_multiplier (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ p : ℕ in atTop, p.Prime → sieve (p*M) = p := by
  filter_upwards [eventually_few_blockers M hM] with p h hp
  rw [mul_comm p M] at h ⊢
  apply sieve_mul_eq_of_competitors_selected (by omega) hp
  intro q hq hd hne
  have hdiv := (hq.dvd_mul.mp hd).resolve_right
    (fun e => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp e))
  have hqM := Nat.le_of_dvd (by omega : 0 < M) hdiv
  have hcount := Nat.monotone_primeCounting (Nat.div_le_self (M*p) q)
  apply refresh_of_few hp hM hq hd
  exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : q ≤ 2*M) (by omega)) h

theorem main : H1 → H2 → OMA.R_mo_297783_R1.H1 := by
  intro hprime hproper p M hp hM hlarge
  rw [Nat.mul_comm p M]
  by_cases ht : M = 2
  · subst M
    exact sieve_two_mul hp (by omega)
  apply sieve_mul_eq_of_competitors_selected (by omega) hp
  intro q hq hqd hne
  have hd : q ∣ M := (hq.dvd_mul.mp hqd).resolve_right
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  by_cases hf : q * ((M*p/q).primeCounting + 1) < p
  · exact refresh_of_few hp hM hq hqd hf
  have hle := Nat.le_of_dvd (by omega : 0 < M) hd
  by_cases heq : q = M
  · subst M
    rw [Nat.mul_div_cancel_left _ hq.pos] at hf
    exact hprime p q hp hq (by omega) hlarge (by omega)
  · exact hproper p M q hp hq hd (by omega) hlarge (by omega)
end Reduction
end OMA.R_mo_297783_R1_H1_R1
