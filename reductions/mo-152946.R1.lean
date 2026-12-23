import OMAStatements.S_mo_152946

/-!
# Bounded prime-exponent jumps in the multiplicative arithmetic derivation

For n = ∏p^e, repeatedly replace every prime-power factor p^e by e·p^(e−1), and multiply the results. Kovács and Soltész ask whether an orbit tending to infinity must have a fixed prime whose exponent is unbounded.

If each exponent can rise by at most J in one step on an escaping orbit, every set of J distinct primes contains one whose exponent tends to infinity. In particular, at most J−1 primes can have bounded exponents (for J≥1). The restriction on jumps is uniform along the orbit and over primes; no restriction on the number of prime divisors is needed.

The key is an exact equation for the exponent of a prime p after a step. If this coordinate is bounded, eventually strictly fewer than p factors of p arrive per step from all the other prime exponents combined. Hence p^p divides no sufficiently large exponent anywhere in the orbit. The Chinese remainder theorem places a block of J consecutive forbidden exponent values arbitrarily high if J specified prime coordinates are bounded. Starting above all initial exponents, this interval cannot be crossed in jumps of at most J. For p=2 the result also implies that at late times no positive odd-prime exponent is a multiple of four, and at most one of those exponents can be even at a time. If a positive even maximum for the two-adic exponent is attained, it is 2 modulo 4 and every other positive exponent subsequently stays odd.

Without any restriction on jumps, escape is equivalent to at least one fixed exponent tending to infinity or arbitrarily large primes p eventually dividing every subsequent iterate to order at least p. The original question is also equivalent to the conjunction of two narrower assertions. One concerns arbitrarily high powers of variable primes dividing individual exponents. The other concerns arbitrarily many distinct exponents sharing a variable prime divisor at the same step. Both imply escape, and bounding both gives a uniform bound on the size of each upward jump. The general conjecture and existence of an escaping orbit remain open.

The persistence of multiples of p in its own exponent is Claim 5 of Kovács and Soltész, A multiplicative variant arithmetic derivation (2013). The proof formalizes this ingredient before proving the restrictions on other exponents and the bounded-jump theorem.

https://mathoverflow.net/questions/152946
https://math.bme.hu/~kovacsi/Pub/arithmetic_derivation_v04.pdf
-/

namespace PrimeTransfer
open OMA.S_mo_152946

private def a (n t : ℕ) := f^[t] n
private def val (n t p : ℕ) := (a n t).factorization p

theorem term_next (n t : ℕ) : a n (t+1) = f (a n t) := Function.iterate_succ_apply' _ _ _

theorem factor_pos {x q : ℕ} (h : q∈x.primeFactors) :
    0 < x.factorization q * q^(x.factorization q-1) := by
  have pp := Nat.prime_of_mem_primeFactors h
  exact Nat.mul_pos (pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2)
    (Nat.dvd_of_mem_primeFactors h)) (pow_pos pp.pos _)

theorem map_pos (x : ℕ) : 0 < f x := Finset.prod_pos (fun _ h => factor_pos h)

theorem valuation_formula (x p : ℕ) :
    (f x).factorization p = x.factorization p-1 +
      ∑ q ∈ x.primeFactors, (x.factorization q).factorization p := by
  classical
  unfold f
  rw [Nat.factorization_prod (fun q h => (factor_pos h).ne'),Finset.sum_apply']
  have term (q : ℕ) (h : q∈x.primeFactors) :
      (x.factorization q * q^(x.factorization q-1)).factorization p =
      (if q=p then x.factorization q-1 else 0) + (x.factorization q).factorization p := by
    have pp := Nat.prime_of_mem_primeFactors h
    have exp := pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2) (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.factorization_mul exp.ne' (pow_ne_zero _ pp.ne_zero),Finsupp.add_apply,pp.factorization_pow]
    by_cases eq : q=p <;> simp [eq,Nat.add_comm]
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib]
  congr 1
  by_cases h : p∈x.primeFactors
  · simp [h]
  · have z : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [h,z]

theorem decreases_at_most_one (n t p : ℕ) : val n t p ≤ val n (t+1) p+1 := by
  unfold val
  rw [term_next,valuation_formula]
  omega

theorem self_contribution {x p : ℕ} (hp : p.Prime) (pos : 0 < x.factorization p) (div : p∣x.factorization p) :
    x.factorization p ≤ (f x).factorization p := by
  have member : p ∈ x.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have one := hp.factorization_pos_of_dvd pos.ne' div
  have low := Finset.single_le_sum (f := fun q => (x.factorization q).factorization p)
    (fun _ _ => Nat.zero_le _) member
  rw [valuation_formula]
  omega

theorem permanent_multiple {n t p k : ℕ} (hp : p.Prime) (start : k*p ≤ val n t p) :
    ∀ j ≥ t, k*p ≤ val n j p := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact start
  | succ j late ih =>
    rcases ih.lt_or_eq with above|hit
    · have := decreases_at_most_one n j p
      omega
    · rcases Nat.eq_zero_or_pos k with rfl|kp
      · simp
      · have vp : 0 < val n j p := hit ▸ Nat.mul_pos kp hp.pos
        have d : p ∣ val n j p := hit ▸ dvd_mul_left p k
        have h := self_contribution (x := a n j) hp vp d
        rw [hit]
        simpa only [val,term_next] using h

end PrimeTransfer

namespace PrimeTransfer

private def bounded (n p : ℕ) := ∃ B, ∀ t, val n t p ≤ B

private def foreign (x p : ℕ) := ∑ q ∈ x.primeFactors.erase p, (x.factorization q).factorization p

theorem recurrent_strip {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ k T, ∀ t ≥ T, k*p ≤ val n t p ∧ val n t p < k*p+p := by
  obtain ⟨B,hB⟩ := h
  let P (j : ℕ) := ∃ t, j*p ≤ val n t p
  classical
  let k := Nat.findGreatest P B
  have start : P k := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le B) ⟨0,by simp⟩
  obtain ⟨T,hT⟩ := start
  refine ⟨k,T,fun t ht => ⟨permanent_multiple hp hT _ ht,?_⟩⟩
  by_contra! ge
  have next : P (k+1) := ⟨t,by rwa [Nat.add_mul,Nat.one_mul]⟩
  have low : k+1 ≤ (k+1)*p := Nat.le_mul_of_pos_right _ hp.pos
  obtain ⟨u,hu⟩ := next
  exact (Nat.lt_succ_self k).not_ge (Nat.le_findGreatest (low.trans (hu.trans (hB u))) ⟨u,hu⟩)

theorem unbounded_exponent_tends {n p : ℕ} (hp : p.Prime) (h : ¬bounded n p) :
    Filter.Tendsto (fun t => val n t p) Filter.atTop Filter.atTop := by
  unfold bounded at h
  push Not at h
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨T,high⟩ := h (M*p)
  exact Filter.eventually_atTop.2 ⟨T,fun j hj => (Nat.le_mul_of_pos_right M hp.pos).trans
    (permanent_multiple hp high.le j hj)⟩

theorem flux_formula (x p : ℕ) :
    (factors : ℕ) → factors = x.factorization p →
    (OMA.S_mo_152946.f x).factorization p = factors-1 + factors.factorization p + foreign x p := by
  rintro _ rfl
  rw [valuation_formula, Nat.add_assoc]
  congr 1
  by_cases mem : p ∈ x.primeFactors
  · exact (Finset.add_sum_erase _ _ mem).symm
  · have z : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [foreign,mem,z]

theorem one_step_flux (n t p : ℕ) :
    val n (t+1) p = val n t p - 1 + (val n t p).factorization p + foreign (a n t) p := by
  unfold val
  rw [term_next]
  exact flux_formula _ _ _ rfl

/-- Away from finitely many early steps, a bounded prime exponent allows fewer than p
incoming factors p from all other prime exponents combined. -/
theorem foreign_bound {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ T, ∀ t ≥ T, foreign (a n t) p < p := by
  obtain ⟨k,T,strip⟩ := recurrent_strip hp h
  refine ⟨T,?_⟩
  intro t ht
  have lo := (strip t ht).1
  have hi := (strip (t+1) (by omega)).2
  have step := one_step_flux n t p
  rcases lo.lt_or_eq with lt|eq
  · omega
  · rcases Nat.eq_zero_or_pos k with rfl|pos
    · simp only [Nat.zero_mul,Nat.zero_add] at eq hi
      omega
    · have epos : 0 < val n t p := eq ▸ Nat.mul_pos pos hp.pos
      have dv : p∣val n t p := eq ▸ dvd_mul_left _ _
      have adds := hp.factorization_pos_of_dvd epos.ne' dv
      omega

theorem foreign_single {x p q : ℕ} (hq : q ∈ x.primeFactors) (ne : q≠p) :
    (x.factorization q).factorization p ≤ foreign x p :=
  Finset.single_le_sum (f := fun v => (x.factorization v).factorization p) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,hq⟩)

theorem foreign_pair {x p q r : ℕ} (hq : q ∈ x.primeFactors) (hr : r ∈ x.primeFactors)
    (qn : q≠p) (rn : r≠p) (qr : q≠r) :
    (x.factorization q).factorization p + (x.factorization r).factorization p ≤ foreign x p := by
  classical
  let S := x.primeFactors.erase p
  have qs : q∈S := Finset.mem_erase.mpr ⟨qn,hq⟩
  have rs : r∈S.erase q := Finset.mem_erase.mpr ⟨qr.symm,Finset.mem_erase.mpr ⟨rn,hr⟩⟩
  have a := Finset.single_le_sum (f := fun v => (x.factorization v).factorization p) (fun _ _ => Nat.zero_le _) rs
  have b := Finset.add_sum_erase S (fun v => (x.factorization v).factorization p) qs
  change _ ≤ ∑ v ∈ S, (x.factorization v).factorization p
  omega

theorem foreign_power_excluded {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ T, ∀ t ≥ T, ∀ q ∈ (a n t).primeFactors, q≠p → ¬p^p ∣ val n t q := by
  obtain ⟨T,ht⟩ := foreign_bound hp h
  refine ⟨T,?_⟩
  intro t late q hq ne dv
  have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
  have low := (hp.pow_dvd_iff_le_factorization pos.ne').1 dv
  exact (ht t late).not_ge (low.trans (foreign_single hq ne))

end PrimeTransfer

namespace PrimeTransfer
open OMA.S_mo_152946

private def rises (n : ℕ) := ∃ p, p.Prime ∧ ¬ bounded n p
private def permanentPrimes (n : ℕ) := ∀ K, ∃ p > K, p.Prime ∧ ∃ t, p ≤ val n t p

theorem bounded_on_initial {n : ℕ} (h : ¬ rises n) (K : ℕ) :
    ∃ B, ∀ p ≤ K, p.Prime → ∀ t, val n t p ≤ B := by
  have hb (p : ℕ) (hp : p.Prime) : bounded n p := by
    by_contra bad
    exact h ⟨p,hp,bad⟩
  induction K with
  | zero =>
    exact ⟨0,fun p le pp => False.elim (by have := pp.two_le; omega)⟩
  | succ K ih =>
    obtain ⟨B,b⟩ := ih
    by_cases pr : (K+1).Prime
    · obtain ⟨C,c⟩ := hb _ pr
      refine ⟨max B C,?_⟩
      intro p le pp t
      rcases le.lt_or_eq with lt|rfl
      · exact (b _ (by omega) pp t).trans (le_max_left ..)
      · exact (c t).trans (le_max_right ..)
    · exact ⟨B,fun p le pp => b p (by by_contra! hi; exact pr ((show p=K+1 by omega) ▸ pp)) pp⟩

theorem old_or_exponent {x p : ℕ} (hit : p ∈ (f x).primeFactors) :
    p ∈ x.primeFactors ∨ ∃ q ∈ x.primeFactors, p ∣ x.factorization q := by
  have pp := Nat.prime_of_mem_primeFactors hit
  have dv := Nat.dvd_of_mem_primeFactors hit
  unfold f at dv
  obtain ⟨q,hq,qd⟩ := (pp.prime.dvd_finsetProd_iff _).1 dv
  rcases pp.dvd_mul.mp qd with d|d
  · exact Or.inr ⟨q,hq,d⟩
  · have e := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq)).1 (pp.dvd_of_dvd_pow d)
    exact Or.inl (e ▸ hq)

theorem bounded_support {n : ℕ} (fixed : ¬ rises n) (few : ¬ permanentPrimes n) :
    ∃ L, ∀ t, ∀ p ∈ (a n t).primeFactors, p ≤ L := by
  unfold permanentPrimes at few
  push Not at few
  obtain ⟨K,small⟩ := few
  obtain ⟨B,b⟩ := bounded_on_initial fixed K
  let L := max n (max K B)
  refine ⟨L,?_⟩
  intro t
  induction t with
  | zero =>
    intro p hp
    change p∈n.primeFactors at hp
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.dvd_of_mem_primeFactors hp)).trans (le_max_left ..)
  | succ t ih =>
    intro p hp
    rw [term_next] at hp
    rcases old_or_exponent hp with old|⟨q,hq,dv⟩
    · exact ih _ old
    · have primeq := Nat.prime_of_mem_primeFactors hq
      have qp := primeq.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
      have pl : p ≤ val n t q := Nat.le_of_dvd qp dv
      rcases le_or_gt q K with low|high
      · exact pl.trans ((b q low primeq t).trans ((le_max_right K B).trans (le_max_right ..)))
      · exact pl.trans ((small q high primeq t).le.trans (ih _ hq))

theorem bounded_terms {n : ℕ} (fixed : ¬rises n) (few : ¬permanentPrimes n) :
    ∃ C, ∀ t, a n t ≤ C := by
  obtain ⟨L,hL⟩ := bounded_support fixed few
  obtain ⟨B,hB⟩ := bounded_on_initial fixed L
  refine ⟨((L+1)^B)^(L+1),?_⟩
  intro t
  rcases Nat.eq_zero_or_pos (a n t) with z|pos
  · simp [z]
  let S := (a n t).primeFactors
  have card : S.card ≤ L+1 := by
    have sub : S ⊆ Finset.range (L+1) := fun p hp => Finset.mem_range.mpr (by have := hL t p hp; omega)
    simpa using Finset.card_le_card sub
  calc
    a n t = ∏ p ∈ S, p^((a n t).factorization p) := Nat.prod_primeFactors_pow_factorization pos.ne'
    _ ≤ ∏ _p ∈ S, (L+1)^B := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (by have := hL t p hp; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (hB p (hL t p hp) (Nat.prime_of_mem_primeFactors hp) t))
    _ = ((L+1)^B)^S.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) card

theorem eventual_growth_of_rises {n : ℕ} (h : rises n) :
    Filter.Tendsto (a n) Filter.atTop Filter.atTop := by
  obtain ⟨p,hp,un⟩ := h
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨T,ht⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 (unbounded_exponent_tends hp un) M)
  apply Filter.eventually_atTop.2
  refine ⟨T+1,?_⟩
  intro t late
  have pos : 0 < a n t := by
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [eq,term_next]
    exact map_pos _
  have d := (hp.pow_dvd_iff_le_factorization pos.ne').2 (ht t (by omega))
  exact (Nat.le_of_lt ((Nat.lt_pow_self hp.one_lt) : M < p^M)).trans (Nat.le_of_dvd pos d)

theorem eventual_growth_of_permanent {n : ℕ} (h : permanentPrimes n) :
    Filter.Tendsto (a n) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨p,large,pp,t,hit⟩ := h M
  apply Filter.eventually_atTop.2
  refine ⟨t+1,?_⟩
  intro j hj
  have v := permanent_multiple (k := 1) pp (by simpa using hit) j (show t≤j by omega)
  have hp : 0 < val n j p := by simpa using lt_of_lt_of_le pp.pos (show p ≤ val n j p by simpa using v)
  have mem : p∈(a n j).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact hp.ne'
  exact large.le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp mem).2.2) (Nat.dvd_of_mem_primeFactors mem))

theorem escape_iff (n : ℕ) : Filter.Tendsto (a n) Filter.atTop Filter.atTop ↔ rises n ∨ permanentPrimes n := by
  constructor
  · intro esc
    by_contra! no
    obtain ⟨C,hC⟩ := bounded_terms no.1 no.2
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 esc (C+1))
    have := hT T le_rfl
    have := hC T
    omega
  · rintro (one|many)
    · exact eventual_growth_of_rises one
    · exact eventual_growth_of_permanent many

end PrimeTransfer

namespace PrimeTransfer

/-- If the p-coordinate is bounded, every sufficiently large exponent everywhere
in the entire orbit avoids divisibility by p^p, including at the early times. -/
theorem excluded_divisor {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ B, ∀ t q, B < val n t q → ¬ p^p ∣ val n t q := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨T,late⟩ := foreign_power_excluded hp ⟨C,hC⟩
  let X := (Finset.range T).sum (a n)
  refine ⟨max C X,?_⟩
  intro t q large
  have pos : 0 < val n t q := by omega
  have mem : q ∈ (a n t).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact pos.ne'
  have ne : q≠p := by rintro rfl; have := hC t; omega
  by_cases ht : T ≤ t
  · exact late t ht q mem ne
  · have under : a n t ≤ X := Finset.single_le_sum (f := a n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : t<T))
    have tiny : val n t q < a n t := Nat.factorization_lt _ (Nat.mem_primeFactors.mp mem).2.2
    omega

/-- Any specified k distinct bounded prime coordinates exclude whole intervals
of k consecutive exponent values. Such intervals start arbitrarily high. -/
theorem forbidden_blocks {n k : ℕ} (ps : Fin k → ℕ) (distinct : Function.Injective ps)
    (prime : ∀ i, (ps i).Prime) (bound : ∀ i, bounded n (ps i)) (H : ℕ) :
    ∃ A > H, ∀ t q j, j < k → val n t q ≠ A+j := by
  classical
  choose B good using fun i => excluded_divisor (prime i) (bound i)
  let moduli := fun i : Fin k => ps i ^ ps i
  have mp (i : Fin k) : 0 < moduli i := pow_pos (prime i).pos _
  let remn := fun i : Fin k => (i.val+1)*moduli i-i.val
  have pairwise : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) (fun i j => (moduli i).Coprime (moduli j)) := by
    intro i _ j _ ne
    exact (((Nat.coprime_primes (prime i) (prime j)).2 (fun eq => ne (distinct eq))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset remn moduli Finset.univ (fun i _ => (mp i).ne') pairwise
  let D := Finset.univ.prod moduli
  have dp : 0 < D := Finset.prod_pos (fun i _ => mp i)
  let C := H+(Finset.univ.sum B)+1
  let A := crt.val+C*D
  have huge : C ≤ A := le_trans (Nat.le_mul_of_pos_right _ dp) (Nat.le_add_left ..)
  refine ⟨A,by dsimp [C] at huge; omega,?_⟩
  intro t q j hj eq
  let i : Fin k := ⟨j,hj⟩
  have bsmall : B i ≤ Finset.univ.sum B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have large : B i < val n t q := by dsimp [C] at huge; omega
  apply good i t q large
  rw [eq]
  have dvi : moduli i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have extra : moduli i ∣ C*D := dvi.trans (dvd_mul_left _ _)
  have he : A ≡ crt.val [MOD moduli i] := by
    change (crt.val+C*D) % moduli i = crt.val % moduli i
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd extra]
  have sum := ((he.trans (crt.property i (Finset.mem_univ i))).add_right j)
  have jle : j ≤ (j+1)*moduli i := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (mp i))
  have add : remn i+j=(j+1)*moduli i := Nat.sub_add_cancel jle
  rw [add] at sum
  exact (sum.dvd_iff dvd_rfl).2 (dvd_mul_left _ _)

private def jumpCap (n k : ℕ) := ∀ t p, val n (t+1) p ≤ val n t p + k

/-- A uniform bound k on one-step exponent increases is incompatible with
both escape and k distinct bounded prime coordinates. -/
theorem bounded_if_capped {n k : ℕ} (cap : jumpCap n k)
    (ps : Fin k → ℕ) (distinct : Function.Injective ps)
    (prime : ∀ i, (ps i).Prime) (bound : ∀ i, bounded n (ps i)) :
    ∃ C, ∀ t, a n t ≤ C := by
  obtain ⟨A,large,gap⟩ := forbidden_blocks ps distinct prime bound n
  have below (t p : ℕ) : val n t p < A := by
    induction t with
    | zero =>
      change n.factorization p < A
      rcases Nat.eq_zero_or_pos n with rfl|pos
      · simpa using large
      · exact (Nat.factorization_lt p pos.ne').trans large
    | succ t ih =>
      have next := cap t p
      by_contra! crosses
      have forbidden := gap (t+1) p (val n (t+1) p - A) (by omega)
      omega
  apply bounded_terms
  · rintro ⟨p,_,un⟩
    exact un ⟨A, fun t => (below t p).le⟩
  · intro all
    obtain ⟨p,above,_,t,hit⟩ := all A
    have := below t p
    omega

theorem capped_escape {n k : ℕ} (esc : Filter.Tendsto (a n) Filter.atTop Filter.atTop)
    (cap : jumpCap n k) (ps : Fin k → ℕ) (distinct : Function.Injective ps)
    (prime : ∀ i, (ps i).Prime) :
    ∃ i, Filter.Tendsto (fun t => val n t (ps i)) Filter.atTop Filter.atTop := by
  by_contra! none
  have b (i : Fin k) : bounded n (ps i) := by
    by_contra un
    exact none i (unbounded_exponent_tends (prime i) un)
  obtain ⟨C,hC⟩ := bounded_if_capped cap ps distinct prime b
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 esc (C+1))
  have := hT T le_rfl
  have := hC T
  omega

end PrimeTransfer

namespace PrimeTransfer

theorem eventual_parity {n : ℕ} (b : bounded n 2) : ∃ T, ∀ t ≥ T,
    (∀ q ∈ (a n t).primeFactors, q≠2 → ¬ 4 ∣ val n t q) ∧
    (∀ q ∈ (a n t).primeFactors, ∀ r ∈ (a n t).primeFactors,
      q≠2 → r≠2 → 2∣val n t q → 2∣val n t r → q=r) := by
  obtain ⟨T,h⟩ := foreign_bound Nat.prime_two b
  obtain ⟨U,u⟩ := foreign_power_excluded Nat.prime_two b
  refine ⟨max T U,fun t ht => ⟨fun q hq ne => u t ((le_max_right T U).trans ht) q hq ne,?_⟩⟩
  intro q hq r hr qn rn qeven reven
  by_contra ne
  have pos (i : ℕ) (hi : i ∈ (a n t).primeFactors) : 0 < val n t i :=
    (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hi).2.2
      (Nat.dvd_of_mem_primeFactors hi)
  have l := Nat.prime_two.factorization_pos_of_dvd (pos q hq).ne' qeven
  have r' := Nat.prime_two.factorization_pos_of_dvd (pos r hr).ne' reven
  have pair := foreign_pair hq hr qn rn ne
  have bound := h t ((le_max_left T U).trans ht)
  change (val n t q).factorization 2 + (val n t r).factorization 2 ≤ _ at pair
  omega

/-- Each positive forbidden multiple of four gives a permanent lower barrier for
every odd prime's exponent. -/
theorem common_barriers {n : ℕ} (b : bounded n 2) : ∃ T, ∀ t ≥ T, ∀ q ≠ 2, ∀ k > 0,
    4*k < val n t q → ∀ j ≥ t, 4*k < val n j q := by
  obtain ⟨T,hT⟩ := eventual_parity b
  refine ⟨T,?_⟩
  intro t late q ne k pos above j le
  induction j,le using Nat.le_induction with
  | base => exact above
  | succ j hj ih =>
    have step := decreases_at_most_one n j q
    by_contra! low
    have e : val n (j+1) q=4*k := by omega
    have vp : 0 < val n (j+1) q := by omega
    have mem : q ∈ (a n (j+1)).primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]
      exact vp.ne'
    apply (hT (j+1) (by omega)).1 q mem ne
    rw [e]
    exact dvd_mul_right _ _

/-- When a positive even upper bound on the two-adic exponent is actually hit,
it stays fixed, is exactly two modulo four, and all odd-prime exponents stay odd
whenever positive. -/
theorem frozen_even {n t B : ℕ} (pos : 0 < B) (even : 2∣B) (upper : ∀ j ≥ t, val n j 2 ≤ B)
    (hit : val n t 2=B) :
    B%4=2 ∧ ∀ j ≥ t, val n j 2=B ∧
      ∀ q∈(a n j).primeFactors, q≠2 → ¬2∣val n j q := by
  obtain ⟨k,hk⟩ := even
  have fixed (j : ℕ) (late : t ≤ j) : val n j 2=B := by
    have lo := permanent_multiple (k := k) Nat.prime_two (by omega : k*2 ≤ val n t 2) j late
    have hi := upper j late
    omega
  have bval := Nat.prime_two.factorization_pos_of_dvd pos.ne' (show 2∣B from ⟨k,hk⟩)
  have supply (j : ℕ) (late : t ≤ j) : B.factorization 2=1 ∧ foreign (a n j) 2=0 := by
    have f := one_step_flux n j 2
    rw [fixed j late,fixed _ (by omega)] at f
    omega
  have nb : ¬4∣B := by
    intro d
    have l := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) pos.ne').1 d
    have u := (supply t le_rfl).1
    omega
  refine ⟨by omega,fun j late => ⟨fixed j late,?_⟩⟩
  intro q hq ne ev
  have qp := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
  have l := Nat.prime_two.factorization_pos_of_dvd qp.ne' ev
  have u := foreign_single hq ne
  have z := (supply j late).2
  change (val n j q).factorization 2 ≤ _ at u
  change 0 < (val n j q).factorization 2 at l
  omega

end PrimeTransfer

namespace PrimeTransfer
open OMA.S_mo_152946

private def donors (x p : ℕ) := x.primeFactors.filter (fun q => 0 < (x.factorization q).factorization p)

theorem donor_count_le (x p : ℕ) : (donors x p).card ≤ (f x).factorization p := by
  classical
  let g := fun q => (x.factorization q).factorization p
  have eq : ∑ q ∈ donors x p, g q = ∑ q ∈ x.primeFactors, g q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi no
    have h : ¬ 0 < g i := fun pos => no (Finset.mem_filter.mpr ⟨hi,pos⟩)
    omega
  have le : (donors x p).card ≤ ∑ q ∈ donors x p, g q := by
    simpa using Finset.sum_le_sum (s := donors x p) (f := fun _ => 1) (g := g)
      (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [valuation_formula]
  change _ ≤ _ + ∑ q ∈ x.primeFactors, g q
  omega

theorem input_le {x p q : ℕ} (hq : q ∈ x.primeFactors) :
    (x.factorization q).factorization p ≤ (f x).factorization p := by
  have h := Finset.single_le_sum (f := fun q => (x.factorization q).factorization p)
    (fun _ _ => Nat.zero_le _) hq
  rw [valuation_formula]
  omega

theorem cap_from_inputs {n B D : ℕ}
    (each : ∀ t p q, q∈(a n t).primeFactors → (val n t q).factorization p ≤ B)
    (width : ∀ t p, (donors (a n t) p).card ≤ D) : jumpCap n (D*B) := by
  intro t p
  let g := fun q => (val n t q).factorization p
  let S := donors (a n t) p
  have eq : ∑ q ∈ S, g q = ∑ q ∈ (a n t).primeFactors, g q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi no
    have h : ¬ 0 < g i := fun pos => no (Finset.mem_filter.mpr ⟨hi,pos⟩)
    omega
  have cap : ∑ q ∈ S, g q ≤ ∑ _q ∈ S, B := Finset.sum_le_sum
    (fun i hi => each t p i (Finset.mem_filter.mp hi).1)
  have count : ∑ _q ∈ S, B = S.card*B := by simp
  have le := Nat.mul_le_mul_right B (width t p)
  change val n (t+1) p ≤ _
  unfold val
  rw [term_next,valuation_formula]
  change _-1 + (∑ q ∈ (a n t).primeFactors, g q) ≤ _ + D*B
  apply Nat.add_le_add (Nat.sub_le ..)
  rw [← eq]
  exact cap.trans (count.le.trans le)

theorem repeat_bounded {n i j : ℕ} (lt : i < j) (eq : a n i=a n j) :
    ∃ C, ∀ t, a n t ≤ C := by
  let C := (Finset.range j).sum (a n)
  refine ⟨C,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge t j with small|late
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr small)
    · let d := t-j
      have ij : a n (d+i)=a n t := by
        calc a n (d+i) = f^[d] (a n i) := Function.iterate_add_apply ..
             _ = f^[d] (a n j) := congrArg (f^[d]) eq
             _ = a n (d+j) := (Function.iterate_add_apply f d j n).symm
             _ = a n t := congrArg (a n) (Nat.sub_add_cancel late)
      rw [←ij]
      exact ih (d+i) (by dsimp [d]; omega)

theorem escape_of_large (n : ℕ) (large : ∀ B, ∃ t, B < a n t) :
    Filter.Tendsto (a n) Filter.atTop Filter.atTop := by
  have no {i j : ℕ} (lt : i < j) (eq : a n i = a n j) : False := by
    obtain ⟨C,hC⟩ := repeat_bounded lt eq
    obtain ⟨t,hi⟩ := large C
    exact hi.not_ge (hC t)
  have inj : Function.Injective (a n) := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (no lt eq).elim
    · exact same
    · exact (no gt eq.symm).elim
  simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite

theorem exponent_le_number (x p : ℕ) : x.factorization p ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl|hp
  · simp
  · exact (Nat.factorization_lt _ hp.ne').le

end PrimeTransfer

namespace OMA.R_mo_152946_R1
open PrimeTransfer OMA.S_mo_152946

/-- Arbitrarily high powers of input primes dividing individual exponents
force an unbounded exponent at some fixed prime. The input prime may vary. -/
def H1 : Prop := ∀ n, (∀ B : ℕ, ∃ t p q : ℕ, q ∈ (a n t).primeFactors ∧
    B < (val n t q).factorization p) → rises n

/-- If arbitrarily many different prime factors have exponents sharing a
prime divisor at the same step, some fixed prime exponent is unbounded. -/
def H2 : Prop := ∀ n, (∀ D : ℕ, ∃ t p : ℕ, D < (donors (a n t) p).card) → rises n

theorem necessary (full : type_of% @OMA.S_mo_152946.main) : H1 ∧ H2 := by
  have use (n : ℕ) (large : ∀ B, ∃ t, B < a n t) : rises n := by
    obtain ⟨p,pp,un⟩ := full n (escape_of_large n large)
    refine ⟨p,pp,?_⟩
    rintro ⟨B,hB⟩
    obtain ⟨t,hi⟩ := un B
    exact hi.not_ge (hB t)
  constructor
  · intro n hypothesis
    apply use n
    intro B
    obtain ⟨t,p,q,hq,high⟩ := hypothesis B
    refine ⟨t+1,?_⟩
    rw [term_next]
    exact high.trans_le ((input_le (p := p) hq).trans (exponent_le_number _ _))
  · intro n hypothesis
    apply use n
    intro B
    obtain ⟨t,p,high⟩ := hypothesis B
    refine ⟨t+1,?_⟩
    rw [term_next]
    exact high.trans_le ((donor_count_le _ _).trans (exponent_le_number _ _))

theorem main : H1 → H2 → type_of% @OMA.S_mo_152946.main := by
  intro h₁ h₂ n esc
  suffices hr : rises n by
    obtain ⟨p,pp,un⟩ := hr
    refine ⟨p,pp,?_⟩
    unfold bounded at un
    push Not at un
    exact un
  by_contra fixed
  have a₁ := mt (h₁ n) fixed
  have a₂ := mt (h₂ n) fixed
  push Not at a₁ a₂
  obtain ⟨B,each⟩ := a₁
  obtain ⟨D,width⟩ := a₂
  have cap := cap_from_inputs each width
  let ps (i : Fin (D*B)) := Nat.nth Nat.Prime i.val
  have inj : Function.Injective ps := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Nat.primeCounting' h
    simpa [ps,Nat.primeCounting'_nth_eq] using h'
  obtain ⟨i,hi⟩ := capped_escape esc cap ps inj (fun j => Nat.prime_nth_prime j.val)
  apply fixed
  refine ⟨ps i,Nat.prime_nth_prime i.val,?_⟩
  rintro ⟨C,hC⟩
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hi (C+1))
  exact (Nat.not_succ_le_self C) ((hT T le_rfl).trans (hC T))

end OMA.R_mo_152946_R1
