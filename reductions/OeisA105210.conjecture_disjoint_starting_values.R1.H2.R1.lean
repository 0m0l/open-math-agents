import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1

-- Reduction of the unbounded disjoint-orbit step for A105210.
-- Credit: @bobjones523

/-!
The transition adds one and the sum of the distinct proper prime factors. Its unusually large
relative jumps come exactly from twice a prime greater than three. Independently, every orbit
has arbitrarily large proper prime divisors. The latter follows by constructing an interval
of any prescribed length whose every member has such a divisor. A trajectory with bounded
jumps cannot skip all those intervals. Thus common terms need only have bounded proper prime
divisors, treating the explicit rapid steps and the remaining steps separately.
-/

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1
open OeisA105210 Finset

/-- For each pair of starting values, the primes whose doubles occur in both tails are bounded. -/
def H1 : Prop :=
  ∀ j k : ℕ, j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ p : ℕ, p.Prime → 3 < p → 100000000 < 2*p →
      2*p ∈ sequenceSet j → 2*p ∈ sequenceSet k → p ≤ B

/-- On shared tail terms with moderate outgoing jumps, their proper prime divisors are bounded. -/
def H2 : Prop :=
  ∀ j k : ℕ, j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ m : ℕ, 100000000 < m → m ∈ sequenceSet j → m ∈ sequenceSet k →
      3*nextTermFn m ≤ 4*m+12 → ∀ q : ℕ, q.Prime → q ∣ m → q < m → q ≤ B

/-- A repeated prime factor in a product is counted only once in the union. -/

theorem sum_union_bound (s t : Finset ℕ) :
    (∑ p ∈ s ∪ t, p) ≤ (∑ p ∈ s, p) + ∑ p ∈ t, p := by
  calc
    _ ≤ (∑ p ∈ s ∪ t, p) + ∑ p ∈ s ∩ t, p := Nat.le_add_right _ _
    _ = _ := Finset.sum_union_inter

theorem prime_sum_le (n : ℕ) : (∑ p ∈ n.primeFactors, p) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2
    · interval_cases n <;> simp
    by_cases prime : n.Prime
    · simp [prime.primeFactors]
    obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp prime
    have up : 2 ≤ u := by by_contra! h; interval_cases u <;> simp_all
    have vp : 2 ≤ v := by by_contra! h; interval_cases v <;> simp_all
    have ub := ih u hu
    have vb := ih v hv
    rw [← he, Nat.primeFactors_mul (by omega) (by omega)]
    calc
      _ ≤ _ := sum_union_bound _ _
      _ ≤ u + v := Nat.add_le_add ub vb
      _ ≤ u * v := by
        obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le up
        obtain ⟨v', hv'⟩ := Nat.exists_eq_add_of_le vp
        rw [hu',hv']; nlinarith

theorem step_factor_bound {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    nextTermFn (u*v) ≤ u*v+1+u+v := by
  have hu' := prime_sum_le u
  have hv' := prime_sum_le v
  have hsum : sumRelevantPrimeFactors (u*v) ≤ ∑ p ∈ (u*v).primeFactors, p := by
    exact sum_le_sum (fun p _ => by split <;> omega)
  rw [Nat.primeFactors_mul (by omega) (by omega)] at hsum
  have h := sum_union_bound u.primeFactors v.primeFactors
  unfold nextTermFn
  omega

theorem odd_transition_bound {n : ℕ} (odd : n % 2 = 1) : 3 * nextTermFn n ≤ 4*n+12 := by
  by_cases hs : n < 2
  · interval_cases n <;> norm_num [nextTermFn,sumRelevantPrimeFactors]
  by_cases hp : n.Prime
  · simp [nextTermFn,sumRelevantPrimeFactors,hp.primeFactors]; omega
  obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
  have up : 3 ≤ u := by by_contra! h; interval_cases u <;> simp_all <;> omega
  have vp : 3 ≤ v := by by_contra! h; interval_cases v <;> simp_all <;> omega
  have hstep := step_factor_bound (by omega : 2 ≤ u) (by omega : 2 ≤ v)
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le up
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le vp
  rw [← he]; rw [hw,hz] at hstep ⊢; nlinarith

private theorem smaller_factor_bound {u v : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) :
    3 * nextTermFn (u*v) ≤ 4*(u*v)+12 := by
  have h := step_factor_bound (by omega : 2 ≤ u) (by omega : 2 ≤ v)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
  rw [ha,hb] at h ⊢; nlinarith

theorem twice_prime_step {p : ℕ} (hp : p.Prime) (h : 3 < p) : nextTermFn (2*p) = 3*p+3 := by
  have neq : 2 ≠ p := by omega
  simp [nextTermFn,sumRelevantPrimeFactors,Nat.primeFactors_mul (by decide : 2 ≠ 0) hp.ne_zero,
    Nat.prime_two.primeFactors,hp.primeFactors,neq,show 2<2*p by omega,show p<2*p by omega]
  omega

theorem large_jump_iff {n : ℕ} : 4*n+12 < 3*nextTermFn n ↔ ∃ p, p.Prime ∧ 3<p ∧ n=2*p := by
  constructor
  · intro hj
    rcases Nat.even_or_odd' n with ⟨m,he|ho⟩
    · subst n
      by_cases hs : m ≤ 3
      · interval_cases m <;> exfalso <;> revert hj <;> decide +kernel
      by_cases hp : m.Prime
      · exact ⟨m,hp,by omega,rfl⟩
      obtain ⟨u,v,hu,hv,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have up : 2 ≤ u := by by_contra! h'; interval_cases u <;> simp_all
      have vp : 2 ≤ v := by by_contra! h'; interval_cases v <;> simp_all
      by_cases h3u : 3 ≤ u
      · have small := smaller_factor_bound h3u (by omega : 3 ≤ 2*v)
        rw [show u*(2*v) = 2*m by rw [← h]; ring] at small
        omega
      by_cases h3v : 3 ≤ v
      · have small := smaller_factor_bound (by omega : 3 ≤ 2*u) h3v
        rw [show 2*u*v = 2*m by rw [← h]; ring] at small
        omega
      have hu2 : u=2 := by omega
      have hv2 : v=2 := by omega
      subst u; subst v; subst m
      exfalso; revert hj; decide +kernel
    · have h := odd_transition_bound (n:=n) (by omega)
      omega
  · rintro ⟨p,hp,h,rfl⟩
    rw [twice_prime_step hp h]; omega


private theorem prime_factor_block (B A : ℕ) : ∃ M, A < M ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ B+2 → ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ M+i ∧ q < M+i := by
  let D := (B+2).factorial
  have hD : 0 < D := Nat.factorial_pos _
  let M := (A+1)*D*D
  have hM : A < M := by
    have h₁ := Nat.le_mul_of_pos_right (A+1) hD
    have h₂ := Nat.le_mul_of_pos_right ((A+1)*D) hD
    dsimp [M]; omega
  refine ⟨M,hM,?_⟩
  intro i lo hi
  obtain ⟨c,hc⟩ := Nat.dvd_factorial (by omega : 0 < i) hi
  change D = i*c at hc
  have cpos : 0 < c := by
    by_contra! hn
    have hz : c=0 := by omega
    rw [hz,Nat.mul_zero] at hc
    omega
  let V := (A+1)*c*D+1
  have Vgt : 1 < V := by
    change 1 < (A+1)*c*D+1
    have pos : 0 < (A+1)*c*D := by positivity
    omega
  have split : M+i=i*V := by
    dsimp [M,V]
    conv_lhs => lhs; lhs; rhs; rw [hc]
    ring
  obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd (by omega : V ≠ 1)
  have big : B < q := by
    by_contra! small
    have intoD : q ∣ D := Nat.dvd_factorial hq.pos (by omega)
    have dn : q ∣ (A+1)*c*D := dvd_mul_of_dvd_right intoD _
    have one : q ∣ 1 := (Nat.dvd_add_iff_right dn).mpr (show q ∣ (A+1)*c*D+1 from dvd)
    have := Nat.dvd_one.mp one
    exact hq.ne_one this
  have qle := Nat.le_of_dvd (by omega : 0 < V) dvd
  refine ⟨q,hq,big,split ▸ ?_,?_⟩
  · exact dvd_mul_of_dvd_right dvd i
  · rw [split]; nlinarith [Nat.zero_le ((i-2)*V), Nat.sub_add_cancel lo]

private theorem le_factor_sum {q m : ℕ} (hp : q.Prime) (hd : q ∣ m) (hm : q < m) :
    q ≤ sumRelevantPrimeFactors m := by
  have mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have h := Finset.single_le_sum (f:=fun p : ℕ => if p < m then p else 0)
    (fun p (_ : p ∈ m.primeFactors) => Nat.zero_le _) mem
  simpa [sumRelevantPrimeFactors,hm] using h

theorem unbounded_jumps (s : ℕ → ℕ) (step : ∀ i, s (i+1) = nextTermFn (s i)) (B : ℕ) :
    ∃ i, B < sumRelevantPrimeFactors (s i) := by
  by_contra! capped
  obtain ⟨M,start,block⟩ := prime_factor_block B (s 0)
  have lower (i : ℕ) : i ≤ s i := by
    induction i with
    | zero => omega
    | succ i ih => rw [step]; unfold nextTermFn; omega
  have reaches : ∃ i, M+2 ≤ s i := ⟨M+2,lower _⟩
  generalize hn : Nat.find reaches = n
  have above : M+2 ≤ s n := hn ▸ Nat.find_spec reaches
  rcases n with _|j
  · omega
  have before : s j < M+2 := by
    apply Nat.lt_of_not_ge
    exact Nat.find_min reaches (by omega)
  have st := step j
  unfold nextTermFn at st
  have top := capped j
  obtain ⟨q,hp,big,hd,hm⟩ := block (s (j+1)-M) (by omega) (by omega)
  have eq : M+(s (j+1)-M)=s (j+1) := by omega
  rw [eq] at hd hm
  have lo := le_factor_sum hp hd hm
  have hi := capped (j+1)
  omega

private theorem sum_bound_by_small_primes (m B : ℕ)
    (h : ∀ p ∈ m.primeFactors, p < m → p ≤ B) :
    sumRelevantPrimeFactors m ≤ ∑ p ∈ range (B+1), p := by
  let s := m.primeFactors.filter (fun p => p < m)
  have sub : s ⊆ range (B+1) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_range.mpr (by have := h p hm hl; omega)
  have sum_eq : (∑ p ∈ s, p) = sumRelevantPrimeFactors m := by
    simp [s,Finset.sum_filter,sumRelevantPrimeFactors]
  rw [← sum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem unbounded_proper_prime (s : ℕ → ℕ) (step : ∀ i, s (i+1) = nextTermFn (s i)) (B : ℕ) :
    ∃ i q, q.Prime ∧ B < q ∧ q ∣ s i ∧ q < s i := by
  obtain ⟨i,large⟩ := unbounded_jumps s step (∑ p ∈ range (B+1), p)
  refine ⟨i,?_⟩
  by_contra none
  have all_small := sum_bound_by_small_primes (s i) B (by
    intro p mem lt
    by_contra! high
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    exact none ⟨p,prime,high,dvd,lt⟩)
  omega



private theorem next_mem {k m : ℕ} (h : m ∈ sequenceSet k) : nextTermFn m ∈ sequenceSet k := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i+1,by omega,?_⟩
  rw [show sequenceStartingAt k (i+1) = nextTermFn (sequenceStartingAt k i) by
    apply sequenceStartingAt.eq_3; omega,he]

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1.H2 := by
  intro fast moderate j k hj hk hne m hjm hkm high
  obtain ⟨A,ha⟩ := fast j k hj hk hne
  obtain ⟨B,hb⟩ := moderate j k hj hk hne
  let s := fun i : ℕ => (nextTermFn^[i]) m
  have st (i : ℕ) : s (i+1) = nextTermFn (s i) := Function.iterate_succ_apply' _ _ _
  have mem {a : ℕ} (seed : m ∈ sequenceSet a) (i : ℕ) : s i ∈ sequenceSet a := by
    induction i with
    | zero => simpa [s] using seed
    | succ i ih => rw [st]; exact next_mem ih
  have low (i : ℕ) : m ≤ s i := by
    induction i with
    | zero => simp [s]
    | succ i ih => rw [st]; unfold nextTermFn; omega
  obtain ⟨i,q,hq,large,dvd,proper⟩ := unbounded_proper_prime s st (max (max A B) 2)
  have xhigh : 100000000 < s i := lt_of_lt_of_le high (low i)
  have xj := mem hjm i
  have xk := mem hkm i
  by_cases rapid : 4*s i+12 < 3*nextTermFn (s i)
  · obtain ⟨p,hp,p3,hx⟩ := large_jump_iff.mp rapid
    rw [hx] at xhigh xj xk dvd
    have lim := ha p hp p3 xhigh xj xk
    rcases hq.dvd_mul.mp dvd with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    · have := Nat.le_of_dvd hp.pos d
      omega
  · have := hb (s i) xhigh xj xk (by omega) q hq dvd proper
    omega

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1
