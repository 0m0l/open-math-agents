import OMAStatements.S_mo_368734

/-! For the orbit of zero under the quintic, a bound on the number of distinct
prime factors of infinitely many index divisors suffices. The least-prime-factor
argument of Chen, Gassert and Stange (Lemma 2.1, arXiv:1608.02177) starts
the induction below. Rigid divisibility supplies the local valuation bound. -/

namespace OMA.R_mo_368734_R2

/-- Each prime occurs in the nonzero orbit terms with bounded valuation. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ e : ℕ, ∀ n : ℕ, 0 < n →
    (((fun x : ℕ => x ^ 5 + 3)^[n] 0)).factorization p ≤ e

/-- Infinitely many index divisors have at most a fixed number of distinct prime factors. -/
def H2 : Prop :=
  ∃ k : ℕ, Set.Infinite {n : ℕ | 0 < n ∧
    n ∣ (fun x : ℕ => x ^ 5 + 3)^[n] 0 ∧ n.primeFactors.card ≤ k}

lemma orbit_return (p n : ℕ) :
    p ∣ (fun x : ℕ => x ^ 5 + 3)^[n] 0 ↔
      Function.IsPeriodicPt (fun x : ZMod p => x ^ 5 + 3) n 0 := by
  have h : Function.Semiconj (Nat.cast : ℕ → ZMod p)
      (fun x : ℕ => x ^ 5 + 3) (fun x : ZMod p => x ^ 5 + 3) := by
    intro x
    push_cast
    rfl
  rw [← ZMod.natCast_eq_zero_iff, h.iterate_right n 0]
  simp [Function.IsPeriodicPt, Function.IsFixedPt]

lemma permutation_of_full_period {p : ℕ} (hp : p.Prime) (f : ZMod p → ZMod p)
    (hfull : Function.minimalPeriod f 0 = p) :
    ∃ σ : Equiv.Perm (ZMod p), orderOf σ = p ∧ ∀ x, σ x = f x := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let orbit (i : Fin p) := f^[i.val] 0
  have hinj : Function.Injective orbit := by
    intro i j hij
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (hfull.symm ▸ i.isLt) (hfull.symm ▸ j.isLt)).mp hij)
  have hbij : Function.Bijective orbit := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [ZMod.card]⟩
  have hzero : Function.IsPeriodicPt f p 0 :=
    (Function.isPeriodicPt_iff_minimalPeriod_dvd).mpr (dvd_of_eq hfull)
  have hall (x : ZMod p) : Function.IsPeriodicPt f p x := by
    obtain ⟨i, rfl⟩ := hbij.2 x
    exact hzero.apply_iterate i.val
  have honto : Function.Surjective f := by
    intro x
    refine ⟨f^[p.pred] x, ?_⟩
    exact (congrFun (Function.comp_iterate_pred_of_pos f hp.pos) x).trans (hall x).eq
  let σ : Equiv.Perm (ZMod p) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp honto)
  have hpow : σ ^ p = 1 := by
    ext x
    exact (hall x).eq
  have hord : Function.IsPeriodicPt f (orderOf σ) 0 := by
    change (σ ^ orderOf σ) 0 = 0
    rw [pow_orderOf_eq_one]
    rfl
  have hlow := hord.minimalPeriod_dvd
  rw [hfull] at hlow
  exact ⟨σ, Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr hpow) hlow, fun _ => rfl⟩

/-- All divisors supported on primes up to B are uniformly bounded when their
prime exponents are bounded coordinatewise. -/
lemma smooth_divisor_bound {u : ℕ → ℕ} (hu : ∀ n, 0 < n → 0 < u n)
    (hv : ∀ p : ℕ, p.Prime → ∃ e : ℕ, ∀ n, 0 < n → (u n).factorization p ≤ e)
    (B : ℕ) : ∃ L : ℕ, ∀ n d : ℕ, 0 < n → n ∣ u n → d ∣ n →
      (∀ q ∈ d.primeFactors, q ≤ B) → d ≤ L := by
  classical
  let E (q : ℕ) := if h : q.Prime then (hv q h).choose else 0
  refine ⟨∏ q ∈ Finset.range (B + 1), (q + 1) ^ E q, ?_⟩
  intro n d hn hn_dvd hd_dvd hs
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd_dvd
  have hfac := (Nat.factorization_le_iff_dvd hd (hu n hn).ne').2 (hd_dvd.trans hn_dvd)
  calc
    d = ∏ q ∈ d.primeFactors, q ^ d.factorization q := Nat.prod_primeFactors_pow_factorization hd
    _ ≤ ∏ q ∈ d.primeFactors, (q + 1) ^ E q := by
      apply Finset.prod_le_prod'
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have he : d.factorization q ≤ E q := by
        simpa [E, hp] using (hfac q).trans ((hv q hp).choose_spec n hn)
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) he)
    _ ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ E q := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · exact fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs q hq))
      · exact fun q _ _ => Nat.one_le_pow _ _ (Nat.succ_pos q)

/-- If earlier prime factors of an index are bounded, its next prime factor
is either a full-cycle prime or divides one of a bounded collection of terms. -/
lemma next_prime_bound {u : ℕ → ℕ} (hu : ∀ n, 0 < n → 0 < u n)
    (f : (p : ℕ) → ZMod p → ZMod p)
    (hret : ∀ p n, p ∣ u n ↔ Function.IsPeriodicPt (f p) n 0)
    (hsmooth : ∀ B : ℕ, ∃ L : ℕ, ∀ n d : ℕ, 0 < n → n ∣ u n → d ∣ n →
      (∀ q ∈ d.primeFactors, q ≤ B) → d ≤ L)
    (C : ℕ) (hcyc : ∀ p : ℕ, p.Prime → Function.minimalPeriod (f p) 0 = p → p ≤ C)
    (B : ℕ) : ∃ M : ℕ, ∀ n, 0 < n → n ∣ u n → ∀ p ∈ n.primeFactors,
      (∀ q ∈ n.primeFactors, q < p → q ≤ B) → p ≤ M := by
  obtain ⟨L, hL⟩ := hsmooth B
  refine ⟨max C ((Finset.range (L + 1)).sup u), ?_⟩
  intro n hn hdiv p hpn hsmall
  have hp := Nat.prime_of_mem_primeFactors hpn
  let : Fact p.Prime := ⟨hp⟩
  let t := Function.minimalPeriod (f p) 0
  have hreturn := (hret p n).1 ((Nat.dvd_of_mem_primeFactors hpn).trans hdiv)
  have htpos : 0 < t := hreturn.minimalPeriod_pos hn
  have htdvd : t ∣ n := hreturn.minimalPeriod_dvd
  have htcard : t ≤ p := by
    simpa only [ZMod.card] using
      (Function.minimalPeriod_le_card (f := f p) (x := 0))
  rcases lt_or_eq_of_le htcard with hlt | heq
  · have htL : t ≤ L := hL n t hn hdiv htdvd (fun q hq =>
      hsmall q (Nat.primeFactors_mono htdvd hn.ne' hq)
        ((Nat.le_of_mem_primeFactors hq).trans_lt hlt))
    have hpt : p ∣ u t := (hret p t).2 (Function.isPeriodicPt_minimalPeriod _ _)
    have hsup : u t ≤ (Finset.range (L + 1)).sup u :=
      Finset.le_sup (f := u) (Finset.mem_range.mpr (Nat.lt_succ_of_le htL))
    exact ((Nat.le_of_dvd (hu t htpos) hpt).trans hsup).trans (le_max_right _ _)
  · exact (hcyc p hp heq).trans (le_max_left _ _)

/-- Bound the prime of each rank by induction on the number of smaller factors. -/
lemma bounded_prime_ranks {u : ℕ → ℕ}
    (hnext : ∀ B : ℕ, ∃ M : ℕ, ∀ n, 0 < n → n ∣ u n → ∀ p ∈ n.primeFactors,
      (∀ q ∈ n.primeFactors, q < p → q ≤ B) → p ≤ M) (k : ℕ) :
    ∃ M : ℕ, ∀ n, 0 < n → n ∣ u n → ∀ p ∈ n.primeFactors,
      (n.primeFactors.filter (· < p)).card < k → p ≤ M := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨M, hM⟩ := hnext B
    refine ⟨M, ?_⟩
    intro n hn hd p hp hr
    apply hM n hn hd p hp
    intro q hq hqp
    apply hB n hn hd q hq
    have hsub : n.primeFactors.filter (· < q) ⊂ n.primeFactors.filter (· < p) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun i hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans hqp⟩, ?_⟩
      intro heq
      have hm : q ∈ n.primeFactors.filter (· < p) := Finset.mem_filter.mpr ⟨hq, hqp⟩
      rw [← heq] at hm
      exact (lt_irrefl q) (Finset.mem_filter.mp hm).2
    exact (Finset.card_lt_card hsub).trans_le (Nat.le_of_lt_succ hr)

theorem main : H1 → H2 → type_of% @OMA.S_mo_368734.main := by
  classical
  intro hval hsparse
  let u (n : ℕ) := (fun x : ℕ => x ^ 5 + 3)^[n] 0
  let f (p : ℕ) (x : ZMod p) := x ^ 5 + 3
  have hu (n : ℕ) (hn : 0 < n) : 0 < u n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [u, Function.iterate_succ_apply']
    omega
  have hsmooth := smooth_divisor_bound (u := u) hu hval
  obtain ⟨k, hk⟩ := hsparse
  have hgood : Set.Infinite {p : ℕ | p.Prime ∧ Function.minimalPeriod (f p) 0 = p} := by
    by_contra! hfin
    obtain ⟨C, hC⟩ := hfin.bddAbove
    have hcyc (p : ℕ) (hp : p.Prime) (ht : Function.minimalPeriod (f p) 0 = p) : p ≤ C :=
      hC (show p ∈ {p : ℕ | p.Prime ∧ Function.minimalPeriod (f p) 0 = p} from ⟨hp, ht⟩)
    have hnext := next_prime_bound hu f orbit_return hsmooth C hcyc
    obtain ⟨B, hB⟩ := bounded_prime_ranks hnext (k + 1)
    obtain ⟨L, hL⟩ := hsmooth B
    obtain ⟨n, ⟨hn, hd, hr⟩, hnL⟩ := hk.exists_gt L
    apply hnL.not_ge (hL n n hn hd (dvd_refl _) ?_)
    intro p hp
    apply hB n hn hd p hp
    exact Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans hr)
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ 5 + Polynomial.C 3, ?_, hgood.mono ?_⟩
  · have h : ((Polynomial.X : Polynomial ℤ) ^ 5 + Polynomial.C 3).coeff 5 ≠ 0 := by
      simp [Polynomial.coeff_X_pow]
    exact (by decide : 2 ≤ 5).trans (Polynomial.le_natDegree_of_ne_zero h)
  · rintro p ⟨hp, ht⟩
    obtain ⟨σ, horder, hσ⟩ := permutation_of_full_period hp (f p) ht
    exact ⟨hp, σ, horder, fun x => by simp [hσ, f]⟩

end OMA.R_mo_368734_R2
