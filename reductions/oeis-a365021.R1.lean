import OMAStatements.S_oeis_a365021

-- Reduction oeis-a365021.R1
-- Credit: @para1lel
/-
The finite computation builds on the search in @nijv's note #717177 and
Rocchelli's OEIS data. The certificates below were generated independently.
For 2 ≤ n ≤ 360 we give complements d and Lucas witnesses for p#/d+1.

For the tail let S count the complements left after sieving to the cube
root of p#+1. Each surviving composite uses a distinct pair of large primes.
The smaller prime starts that pair and identifies the complement uniquely.
Write T for the number of such starting primes. A failure forces T ≥ S.

We prove the Laplace estimate pm_laplace averaged over all translations,
and quantify the factor gap using a Jacobi nonresidue. H1 asks for a bound
at the prescribed translations. H2 asks for a bound on the total positive
discrepancy of k-fold pair counts over each dyadic block. The coefficients
31 and 13 compare a full set of pairs to thinning S at rate 13/31. Summing
by the binomial theorem gives the weight (14/32)^S in H1. A failure in a
block would contribute at least 1, exceeding the two error budgets together.
-/
namespace OMA.R_oeis_a365021_R1

open OMA.S_oeis_a365021 Finset
open scoped BigOperators
private def Good (n : ℕ) := primorial (Nat.nth Nat.Prime (n-2)) < 2 * a n

private lemma adjacent {n p : ℕ} (hn : 2 ≤ n) (e : Nat.nth Nat.Prime (n-1) = p) :
    primorial p = p * primorial (Nat.nth Nat.Prime (n-2)) := by
  let q := Nat.nth Nat.Prime (n-2)
  have qp : q < p := e ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-2 < n-1 by omega))
  have pp : p.Prime := e ▸ Nat.prime_nth_prime _
  have step : p.primesLE = insert p q.primesLE := by
    ext r
    rw [mem_insert, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨fun ⟨le,pr⟩ => ?_, fun h => h.elim (by rintro rfl; exact ⟨le_rfl,pp⟩)
      (fun h => ⟨h.1.trans qp.le, h.2⟩)⟩
    rcases le.eq_or_lt with eq | lt
    · exact Or.inl eq
    right
    refine ⟨?_,pr⟩
    have cnt := Nat.count_strict_mono pr lt
    rw [← e, Nat.count_nth (fun f => (Nat.infinite_setOfPred_prime f).elim)] at cnt
    exact (Nat.nth_count pr) ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show Nat.count Nat.Prime r ≤ n-2 by omega)
  rw [primorial_eq_prod_primesLE,step,prod_insert,primorial_eq_prod_primesLE]
  exact fun h => qp.not_ge (Nat.mem_primesLE.mp h).1

private theorem witness {n p d M : ℕ} (hn : 2 ≤ n) (e : Nat.nth Nat.Prime (n-1) = p)
    (small : d < 2*p) (factor : d*M = primorial p) (prime : (M+1).Prime) : Good n := by
  have pm := primorial_pos p
  have dp : 0 < d := Nat.pos_of_mul_pos_right (factor.symm ▸ pm)
  have mp : 0 < M := Nat.pos_of_mul_pos_left (factor.symm ▸ pm)
  have le : M+1 ≤ a n := by
    unfold a
    rw [e]
    exact le_sup (f := fun d => d+1) (b := M) (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨d,by rw [mul_comm, factor]⟩,pm.ne'⟩,prime⟩)
  have lt := Nat.mul_lt_mul_of_pos_right small mp
  rw [factor, adjacent hn e, mul_comm 2 p, mul_assoc p] at lt
  have pp := (show p.Prime from e ▸ Nat.prime_nth_prime _).pos
  exact (Nat.lt_of_mul_lt_mul_left lt).trans_le (Nat.mul_le_mul_left _ (by omega : M ≤ a n))

private def sift (p : ℕ) := (Icc 1 p).filter fun d => Odd d ∧
  ∀ q ∈ p.primesLE, 2 < q → ¬ q^2 ∣ d ∧ ¬ q^2 ∣ primorial p + d

private def candidate (p d : ℕ) := primorial p / d + 1

private lemma small_divides {p q : ℕ} (pr : q.Prime) (h : q ≤ p) : q ∣ primorial p := by
  rw [primorial_eq_prod_primesLE]
  exact dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨h,pr⟩)

private theorem sift_spec {p d : ℕ} (mem : d ∈ sift p) :
    1 ≤ d ∧ d ≤ p ∧ d ∣ primorial p ∧ d*candidate p d = primorial p + d ∧
    ∀ q : ℕ, q.Prime → q ∣ candidate p d → p < q := by
  obtain ⟨i,odd,avoid⟩ := mem_filter.mp mem
  obtain ⟨dp,le⟩ := mem_Icc.mp i
  have large : ∀ q : ℕ, q.Prime → q ∣ d → 2 < q := by
    intro q prime div
    have := prime.two_le
    have nd := (Nat.not_even_iff_odd.mpr odd)
    exact lt_of_le_of_ne this (fun eq => nd (even_iff_two_dvd.mpr (eq.symm ▸ div)))
  have sf : Squarefree d := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q prime dv
    have qd := dvd_trans (dvd_mul_right q q) dv
    exact (avoid q (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd dp qd).trans le,prime⟩)
      (large q prime qd)).1 (by rwa [sq])
  have div : d ∣ primorial p := by
    rw [← Nat.prod_primeFactors_of_squarefree sf,primorial_eq_prod_primesLE]
    apply prod_dvd_prod_of_subset
    intro q hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd dp dv).trans le,pr⟩
  have key : d * candidate p d = primorial p + d := by
    rw [candidate, Nat.mul_add, Nat.mul_div_cancel' div, mul_one]
  refine ⟨dp,le,div,key,fun q pr qc => ?_⟩
  by_contra! small
  have qd := (Nat.dvd_add_iff_right (small_divides pr small)).mpr
    (key ▸ dvd_mul_of_dvd_right qc d)
  apply (avoid q (Nat.mem_primesLE.mpr ⟨small,pr⟩) (large q pr qd)).2
  rw [← key,sq]
  exact Nat.mul_dvd_mul qd qc

/-- No large prime can account for two different losses. -/
theorem separate {p d e : ℕ} (hd : d ∈ sift p) (he : e ∈ sift p) (ne : d ≠ e) :
    (candidate p d).Coprime (candidate p e) := by
  obtain ⟨_,dl,_,de,hi⟩ := sift_spec hd
  obtain ⟨_,el,_,ee,_⟩ := sift_spec he
  apply Nat.coprime_of_dvd
  intro q pr qd qe
  have b := hi q pr qd
  have h₁ : q ∣ primorial p+d := de ▸ dvd_mul_of_dvd_right qd d
  have h₂ : q ∣ primorial p+e := ee ▸ dvd_mul_of_dvd_right qe e
  rcases ne.lt_or_gt with lt | lt
  · have := Nat.le_of_dvd (by omega : 0 < primorial p+e - (primorial p+d)) (Nat.dvd_sub h₂ h₁)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < primorial p+d - (primorial p+e)) (Nat.dvd_sub h₁ h₂)
    omega


private theorem pm_odd_card (p : ℕ) : p ≤ 2 * #((Icc 1 p).filter Odd) := by
  have h : #(range ((p + 1) / 2)) ≤ #((Icc 1 p).filter Odd) := by
    apply card_le_card_of_injOn (fun i => 2 * i + 1)
    · intro i hi
      have := mem_range.mp hi
      change 2 * i + 1 ∈ (Icc 1 p).filter Odd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, i, rfl⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [card_range] at h
  omega

private def pm_exc (p a q : ℕ) :=
  (Icc 1 p).filter (fun d => Odd d ∧ q ^ 2 ∣ a + d)

private theorem pm_exc_bound (p a q : ℕ) (ho : Odd q) :
    (#(pm_exc p a q) : ℝ) ≤ p / (2 * (q : ℝ) ^ 2) + 1 := by
  have h : #(pm_exc p a q) ≤ #(range (p / (2 * q ^ 2) + 1)) := by
    apply card_le_card_of_injOn (fun d => d / (2 * q ^ 2))
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hd).1).2))
    · intro d hd e he hde
      obtain ⟨_, hod, hdv⟩ := mem_filter.mp hd
      obtain ⟨_, hoe, hev⟩ := mem_filter.mp he
      apply (Nat.modEq_iff_eq_of_div_eq hde).mp
      apply (Nat.modEq_and_modEq_iff_modEq_mul (show Odd (q ^ 2) from ho.pow).coprime_two_left).mp
      exact ⟨(Nat.odd_iff.mp hod).trans (Nat.odd_iff.mp hoe).symm,
        Nat.ModEq.add_left_cancel' a (hdv.modEq_zero_nat.trans hev.zero_modEq_nat)⟩
  rw [card_range] at h
  calc
    _ ≤ (↑(p / (2 * q ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by
      have hc : ((2 * q ^ 2 : ℕ) : ℝ) = 2 * (q : ℝ) ^ 2 := by norm_cast
      rw [Nat.cast_add, Nat.cast_one, ← hc]
      exact add_le_add_left Nat.cast_div_le _

private theorem pm_recip (p : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 2 < q ∧ Odd q ∧ q ≤ p) :
    ∑ q ∈ s, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 4 := by
  let k (q : ℕ) := q / 2 - 1
  let f (i : ℕ) : ℝ := 1 / (4 * ((i : ℝ) + 1))
  have hk : ∀ q ∈ s, q = 2 * k q + 3 := by
    intro q hq
    obtain ⟨hq', ho, _⟩ := hs q hq
    have := Nat.odd_iff.mp ho
    dsimp [k]
    omega
  have hinj : Set.InjOn k (↑s : Set ℕ) := by
    intro q hq r hr he
    exact (hk q hq).trans (by rw [he, ← hk r hr])
  calc
    _ ≤ ∑ q ∈ s, (f (k q) - f (k q + 1)) := by
      refine sum_le_sum fun q hq => ?_
      have he : (q : ℝ) = 2 * (k q : ℝ) + 3 := by exact_mod_cast hk q hq
      rw [he]
      dsimp [f]
      push_cast
      field_simp
      nlinarith
    _ = ∑ i ∈ s.image k, (f i - f (i + 1)) := by rw [sum_image hinj]
    _ ≤ ∑ i ∈ range p, (f i - f (i + 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
        have := hk q hq
        have := (hs q hq).2.2
        apply mem_range.mpr
        omega
      · intro i _ _
        apply sub_nonneg.mpr
        dsimp [f]
        gcongr
        omega
    _ = f 0 - f p := sum_range_sub' f p
    _ ≤ 1 / 4 := by
      apply (sub_le_self _ (by dsimp [f]; positivity)).trans
      norm_num [f]

private theorem pm_few_primes :
    ∀ᶠ p : ℕ in Filter.atTop, 16 * (#(Nat.primesLE p) : ℝ) ≤ p := by
  have ht : Filter.Tendsto (fun p : ℕ => (p : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp ht).eventually
      (Filter.eventually_ge_atTop (16 * (Real.log 4 + 1)))] with p hπ hl
  change 16 * (Real.log 4 + 1) ≤ Real.log (p : ℝ) at hl
  have hpos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hl
  rw [Nat.floor_natCast] at hπ
  rw [Nat.primesLE_card_eq_primeCounting]
  have hb : (Real.log 4 + 1) * p / Real.log p ≤ (p : ℝ) / 16 := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p)]
  linarith only [hπ, hb]

theorem pm_many : ∀ᶠ p : ℕ in Filter.atTop,
    p ≤ 8 * ((Finset.Icc 1 p).filter (fun d => Odd d ∧ ∀ q ∈ Nat.primesLE p,
      2 < q → ¬q^2 ∣ d ∧ ¬q^2 ∣ primorial p + d)).card := by
  filter_upwards [pm_few_primes] with p hπ
  let Q := (Nat.primesLE p).filter (fun q => 2 < q)
  let B := fun q => pm_exc p 0 q ∪ pm_exc p (primorial p) q
  let G := (Icc 1 p).filter (fun d => Odd d ∧ ∀ q ∈ Nat.primesLE p,
    2 < q → ¬q^2 ∣ d ∧ ¬q^2 ∣ primorial p + d)
  have hQ : ∀ q ∈ Q, 2 < q ∧ Odd q ∧ q ≤ p := by
    intro q hq
    obtain ⟨hmem, hgt⟩ := mem_filter.mp hq
    exact ⟨hgt, (Nat.prime_of_mem_primesLE hmem).odd_of_ne_two hgt.ne',
      Nat.le_of_mem_primesLE hmem⟩
  have hB : (#(Q.biUnion B) : ℝ) ≤ (p : ℝ) * (1 / 4) + 2 * #Q := by
    calc
      _ ≤ (↑(∑ q ∈ Q, #(B q)) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ Q, ((p : ℝ) * (1 / (q : ℝ) ^ 2) + 2) := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun q hq => ?_
        have ho := (hQ q hq).2.1
        have hu : (#(B q) : ℝ) ≤ #(pm_exc p 0 q) + (#(pm_exc p (primorial p) q) : ℝ) :=
          by exact_mod_cast card_union_le _ _
        exact (hu.trans (add_le_add (pm_exc_bound p 0 q ho)
          (pm_exc_bound p (primorial p) q ho))).trans (by ring_nf; exact le_rfl)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (pm_recip p Q hQ)
          (Nat.cast_nonneg p)) _
  have hcover : (Icc 1 p).filter Odd ⊆ G ∪ Q.biUnion B := by
    intro d hd
    obtain ⟨hm, ho⟩ := mem_filter.mp hd
    apply mem_union.mpr
    by_cases h : d ∈ G
    · exact Or.inl h
    · right
      simp only [G, mem_filter, hm, ho, true_and] at h
      push Not at h
      obtain ⟨q, hq, hgt, hbad⟩ := h
      refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq, hgt⟩, ?_⟩
      by_cases hdv : q ^ 2 ∣ d
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm, ho, by simpa using hdv⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm, ho, hbad hdv⟩))
  have hsum : (p : ℝ) ≤ 2 * ((#G : ℝ) + #(Q.biUnion B)) := by
    exact_mod_cast (pm_odd_card p).trans (Nat.mul_le_mul_left 2
      ((card_le_card hcover).trans (card_union_le _ _)))
  have hcard : (#Q : ℝ) ≤ #(Nat.primesLE p) := by exact_mod_cast card_filter_le _ _
  change p ≤ 8 * #G
  exact_mod_cast (show (p : ℝ) ≤ 8 * #G by linarith only [hsum, hB, hπ, hcard])


private theorem pm_prime_blocks (p : ℕ) (hp : 2300 ≤ p) :
    4 * #(Nat.primesLE p) ≤ p := by
  have hπ : Nat.primeCounting 210 = 46 := by decide +kernel
  have hφ : Nat.totient 210 = 48 := by decide +kernel
  have h := Nat.primeCounting_add_le (show 210 ≠ 0 by decide) le_rfl (p - 210)
  rw [Nat.add_sub_of_le (by omega), hπ, hφ] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  omega

private theorem pm_small_primes (p : ℕ) (hp : 2300 ≤ p) :
    115 * #(Nat.primesLE p.sqrt) ≤ p := by
  have hs : 47 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsp : 47 * p.sqrt ≤ p := (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le p)
  have hπ : Nat.primeCounting 6 = 3 := by decide +kernel
  have hφ : Nat.totient 6 = 2 := by decide +kernel
  have h := Nat.primeCounting_add_le (show 6 ≠ 0 by decide) le_rfl (p.sqrt - 6)
  rw [Nat.add_sub_of_le (by omega), hπ, hφ] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  omega

private def pm_odd_primes (n : ℕ) := (Nat.primesLE n).filter (fun q => 2 < q)

private theorem pm_effective_recip (p n : ℕ) (hp : 2300 ≤ p) (hn : n ≤ p) :
    ∑ q ∈ pm_odd_primes n, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 7 / 30 := by
  have h9 : 9 ∉ insert 15 (pm_odd_primes n) := by
    simp [pm_odd_primes, Nat.mem_primesLE, show ¬Nat.Prime 9 by decide]
  have h15 : 15 ∉ pm_odd_primes n := by
    simp [pm_odd_primes, Nat.mem_primesLE, show ¬Nat.Prime 15 by decide]
  have h := pm_recip p (insert 9 (insert 15 (pm_odd_primes n))) (by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨by decide, by decide, by omega⟩
    · exact ⟨by decide, by decide, by omega⟩
    · obtain ⟨hmem, hgt⟩ := mem_filter.mp hq
      exact ⟨hgt, (Nat.prime_of_mem_primesLE hmem).odd_of_ne_two hgt.ne',
        (Nat.le_of_mem_primesLE hmem).trans hn⟩)
  rw [sum_insert h9, sum_insert h15] at h
  norm_num at h ⊢
  linarith only [h]

private theorem pm_effective_exc (p n a : ℕ) (hp : 2300 ≤ p) (hn : n ≤ p) :
    (#((pm_odd_primes n).biUnion (pm_exc p a)) : ℝ) ≤
      (p : ℝ) / 2 * (7 / 30) + #(Nat.primesLE n) := by
  calc
    _ ≤ (↑(∑ q ∈ pm_odd_primes n, #(pm_exc p a q)) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ q ∈ pm_odd_primes n, ((p : ℝ) / 2 * (1 / (q : ℝ) ^ 2) + 1) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hmem, hgt⟩ := mem_filter.mp hq
      apply (pm_exc_bound p a q ((Nat.prime_of_mem_primesLE hmem).odd_of_ne_two hgt.ne')).trans
      ring_nf
      exact le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left (pm_effective_recip p n hp hn)
        (by positivity)) (by exact_mod_cast card_filter_le _ _)

theorem pm_effective (p : ℕ) (hp : 2300 ≤ p) :
    p ≤ 128 * ((Finset.Icc 1 p).filter (fun d => Odd d ∧ ∀ q ∈ Nat.primesLE p,
      2 < q → ¬q^2 ∣ d ∧ ¬q^2 ∣ primorial p + d)).card := by
  let G := (Icc 1 p).filter (fun d => Odd d ∧ ∀ q ∈ Nat.primesLE p,
    2 < q → ¬q^2 ∣ d ∧ ¬q^2 ∣ primorial p + d)
  let A := (pm_odd_primes p.sqrt).biUnion (pm_exc p 0)
  let B := (pm_odd_primes p).biUnion (pm_exc p (primorial p))
  have hcover : (Icc 1 p).filter Odd ⊆ G ∪ (A ∪ B) := by
    intro d hd
    obtain ⟨hm, ho⟩ := mem_filter.mp hd
    apply mem_union.mpr
    by_cases h : d ∈ G
    · exact Or.inl h
    · right
      simp only [G, mem_filter, hm, ho, true_and] at h
      push Not at h
      obtain ⟨q, hq, hgt, hbad⟩ := h
      apply mem_union.mpr
      by_cases hdv : q ^ 2 ∣ d
      · obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have hs : q ≤ p.sqrt := Nat.le_sqrt.mpr (by
          rw [← sq]
          exact (Nat.le_of_dvd hpos hdv).trans hle)
        have hqs := Nat.mem_primesLE.mpr ⟨hs, Nat.prime_of_mem_primesLE hq⟩
        exact Or.inl (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqs, hgt⟩,
          mem_filter.mpr ⟨hm, ho, by simpa using hdv⟩⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq, hgt⟩,
          mem_filter.mpr ⟨hm, ho, hbad hdv⟩⟩)
  have hsum : (p : ℝ) ≤ 2 * ((#G : ℝ) + (#A + (#B : ℝ))) := by
    exact_mod_cast (pm_odd_card p).trans (Nat.mul_le_mul_left 2
      (((card_le_card hcover).trans (card_union_le _ _)).trans
        (Nat.add_le_add_left (card_union_le A B) _)))
  have hπ : 4 * (#(Nat.primesLE p) : ℝ) ≤ p := by exact_mod_cast pm_prime_blocks p hp
  have hs : 115 * (#(Nat.primesLE p.sqrt) : ℝ) ≤ p := by exact_mod_cast pm_small_primes p hp
  have hA := pm_effective_exc p p.sqrt 0 hp (Nat.sqrt_le_self p)
  have hB := pm_effective_exc p p (primorial p) hp le_rfl
  change p ≤ 128 * #G
  exact_mod_cast (show (p : ℝ) ≤ 128 * #G by
    linarith only [hsum, hπ, hs, hA, hB, Nat.cast_nonneg (α := ℝ) p])

-- Include the second half of the interval: some small indices need d > p.
private def family (p : ℕ) : Finset ℕ :=
  (Ico 1 (2*p)).filter fun d => Odd d ∧ d ∣ primorial p ∧
    ∀ q ∈ p.primesLE, ¬ q ∣ candidate p d

private lemma family_size (p : ℕ) (hp : 2300 ≤ p) : p ≤ 128 * #(family p) := by
  apply (show p ≤ 128 * #(sift p) from pm_effective p hp).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro d h
  obtain ⟨lo,hi,div,_,avoid⟩ := sift_spec h
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩, (mem_filter.mp h).2.1,div,?_⟩
  intro q hq hd
  exact (avoid q (Nat.prime_of_mem_primesLE hq) hd).not_ge (Nat.le_of_mem_primesLE hq)

private lemma family_sep {p q i j : ℕ} (hpq : p < q) (prime : q.Prime)
    (hi : i ∈ family p) (hj : j ∈ family p) (eq : i ≡ j [MOD q]) : i = j := by
  have il := mem_Ico.mp (mem_filter.mp hi).1
  have jl := mem_Ico.mp (mem_filter.mp hj).1
  have io := Nat.odd_iff.mp (mem_filter.mp hi).2.1
  have jo := Nat.odd_iff.mp (mem_filter.mp hj).2.1
  rcases prime.eq_two_or_odd with h | qp
  · omega
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.odd_iff.mpr qp).coprime_two_left).mp
    ⟨io.trans jo.symm,eq⟩).eq_of_lt_of_lt (by omega) (by omega)

private def band (p : ℕ) : Finset ℕ := (2^p : ℕ).primesLE \ p.primesLE

private lemma band_spec {p q : ℕ} (hq : q ∈ band p) : q.Prime ∧ p < q ∧ q ≤ 2^p := by
  obtain ⟨inQ,out⟩ := mem_sdiff.mp hq
  obtain ⟨up,pr⟩ := Nat.mem_primesLE.mp inQ
  exact ⟨pr,lt_of_not_ge (fun h => out (Nat.mem_primesLE.mpr ⟨h,pr⟩)),up⟩

private abbrev stricken (Q : Finset ℕ) (t d : ℕ) : Prop := ∃ q ∈ Q, q ∣ t + d

private def remains (D Q : Finset ℕ) (t : ℕ) : Finset ℕ :=
  D.filter fun d => ¬stricken Q t d

private noncomputable def retention (Q : Finset ℕ) : ℝ := ∏ q ∈ Q, (1 - 1 / (q : ℝ))

private lemma retention_mem {Q : Finset ℕ} (hp : ∀ q ∈ Q, q.Prime) :
    0 < retention Q ∧ retention Q ≤ 1 := by
  have pos : ∀ q ∈ Q, 0 < 1 - 1 / (q : ℝ) := by
    intro q hq
    have one : (1:ℝ) < q := by exact_mod_cast (hp q hq).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr one)
  exact ⟨prod_pos pos,prod_le_one (fun q hq => (pos q hq).le)
    (fun q _ => sub_le_self _ (by positivity))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7556e345edb78ad870e78ac4c93a4c5573407d8b/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L229-L269 (via LTS Wiki)
private lemma pmEuler_sum {N : ℕ} (hN : 1 ≤ N) :
    (∑ q ∈ N.primesLE, Real.log q / q) ≤ Real.log N + Real.log 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hsum : (∑ q ∈ N.primesLE, ((N / q : ℕ) : ℝ) * Real.log q) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ q ∈ N.primesLE, ∑ n ∈ range N,
          if q ∣ n + 1 then Real.log q else 0 := by
        refine sum_congr rfl fun q _ => ?_
        rw [← Nat.card_multiples N q, ← sum_boole]
        simp only [sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ range N, ∑ q ∈ N.primesLE,
          if q ∣ n + 1 then Real.log q else 0 := sum_comm
      _ ≤ ∑ _n ∈ range N, Real.log N := by
        refine sum_le_sum fun n hn => ?_
        have hnN : n + 1 ≤ N := mem_range.mp hn
        have hf : N.primesLE.filter (· ∣ n + 1) = (n + 1).primeFactors := by
          ext q
          rw [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, by omega⟩,
            fun h => ⟨⟨(Nat.le_of_dvd (by omega) h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
        have hd := Nat.prod_primeFactors_dvd (n + 1)
        rw [← sum_filter, hf, ← Real.log_prod, ← Nat.cast_prod]
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hd (by omega))
            (by exact_mod_cast (Nat.le_of_dvd (by omega) hd).trans hnN)
        · exact fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ q ∈ N.primesLE, Real.log q / q) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    refine le_trans ?_ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun q hq => ?_
    have hc : (N : ℝ) / q - 1 ≤ (N / q : ℕ) := by
      simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
        (Nat.sub_one_lt_floor ((N : ℝ) / q)).le
    calc
      _ = ((N : ℝ) / q - 1) * Real.log q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.prime_of_mem_primesLE hq).log_pos.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  linarith [Chebyshev.theta_le_log4_mul_x hNr.le]

private lemma pmEuler_small (N : ℕ) :
    Real.log N ≤ ∏ q ∈ N.primesLE, (1 - 1 / (q : ℝ))⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => 1 / (n : ℝ)
      map_one' := by simp
      map_mul' := by intros; simp [one_div, mul_comm] }
  have hf : ∀ {q : ℕ}, q.Prime → ‖f q‖ < 1 := by
    intro q hq
    change ‖1 / (q : ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity), div_lt_one]
    · exact_mod_cast hq.one_lt
    · exact_mod_cast hq.pos
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (N + 1)).2
  have hi : ∀ n ∈ Icc 1 N, n ∈ (N + 1).smoothNumbers := by
    intro n hn
    exact Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  calc
    Real.log N ≤ (harmonic N : ℝ) := by
      simpa using log_le_harmonic_floor N (Nat.cast_nonneg N)
    _ = ∑ n ∈ Icc 1 N, f n := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, f,
        MonoidHom.coe_mk, OneHom.coe_mk, one_div]
    _ ≤ ∏ q ∈ (N + 1).primesBelow, (1 - f q)⁻¹ := by
      rw [← sum_subtype_of_mem f hi, ← H.tsum_eq]
      exact H.summable.sum_le_tsum _ fun _ _ => by change 0 ≤ 1 / (_ : ℝ); positivity

private lemma pmEuler_zeta (N : ℕ) {s : ℝ} (hs : 1 < s) :
    (∏ q ∈ N.primesLE, (1 - 1 / (q : ℝ) ^ s)⁻¹) ≤ 1 + 1 / (s - 1) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => 1 / (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intros; simp [Real.mul_rpow, one_div, mul_comm] }
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr hs
  calc
    _ = ∑' n : (N + 1).smoothNumbers, f n :=
      EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hf (N + 1)
    _ ≤ ∑' n : ℕ, f n :=
      hf.tsum_subtype_le f _ (fun n => by change 0 ≤ 1 / (n : ℝ) ^ s; positivity)
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s := by
      rw [hf.tsum_eq_zero_add]
      change 1 / (↑(0 : ℕ) : ℝ) ^ s + (∑' n : ℕ, 1 / (↑(n + 1) : ℝ) ^ s) = _
      simp only [Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0), div_zero, zero_add,
        Nat.cast_add_one]
    _ ≤ 1 + 1 / (s - 1) := by
      have h : 0 ≤ ZetaAsymptotics.termTSum s :=
        tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n + 1) s
      rw [ZetaAsymptotics.termTSum_of_lt hs, sub_nonneg, one_div, one_div,
        inv_mul_le_iff₀ (by linarith : 0 < s)] at h
      refine h.trans (le_of_eq ?_)
      have : 0 < s - 1 := by linarith
      field_simp
      ring

private lemma pmEuler_factor {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) :
    (1 - 1 / q)⁻¹ ≤ Real.exp (2 * t * (Real.log q / q)) * (1 - 1 / q ^ (t + 1))⁻¹ := by
  have hq0 : 0 < q := by linarith
  have ha : 1 / 2 ≤ 1 - 1 / q := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq]
  have hb : 0 < 1 - 1 / q ^ (t + 1) := by
    have hr := Real.one_lt_rpow (by linarith : 1 < q) (by linarith : 0 < t + 1)
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)
  rw [← div_eq_mul_inv, le_div_iff₀ hb, inv_mul_le_iff₀ (by linarith : 0 < 1 - 1 / q)]
  calc
    _ ≤ t * (Real.log q / q) + (1 - 1 / q) := by
      have h := Real.add_one_le_exp (-(Real.log q * t))
      rw [Real.exp_neg] at h
      rw [Real.rpow_add_one hq0.ne', Real.rpow_def_of_pos hq0, one_div, mul_inv]
      simp only [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hq0.le)]
    _ ≤ (1 - 1 / q) * (2 * t * (Real.log q / q) + 1) := by
      have hlog := Real.log_nonneg (by linarith : 1 ≤ q)
      linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2 * t * (Real.log q / q))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

private lemma pmEuler_big (p : ℕ) (hp : 2 ≤ p) :
    (∏ q ∈ (2 ^ p : ℕ).primesLE, (1 - 1 / (q : ℝ))⁻¹) ≤ 2 * Real.exp 4 * p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let t := (p : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr hp0
  have hsum : (∑ q ∈ (2 ^ p : ℕ).primesLE, Real.log q / q) ≤ 2 * (p : ℝ) := by
    refine (pmEuler_sum (N := 2 ^ p) (Nat.succ_le_of_lt (by positivity))).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hExp : (∏ q ∈ (2 ^ p : ℕ).primesLE, Real.exp (2 * t * (Real.log q / q))) ≤
      Real.exp 4 := by
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * t)).trans (le_of_eq ?_)
    dsimp [t]
    field_simp
    ring
  calc
    _ ≤ ∏ q ∈ (2 ^ p : ℕ).primesLE,
        Real.exp (2 * t * (Real.log q / q)) * (1 - 1 / (q : ℝ) ^ (t + 1))⁻¹ := by
      refine prod_le_prod (fun q hq => ?_) fun q hq =>
        pmEuler_factor (by exact_mod_cast Nat.two_le_of_mem_primesLE hq) ht
      have h : (1 : ℝ) < q := by exact_mod_cast Nat.one_lt_of_mem_primesLE hq
      exact inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one (by linarith)).mpr h).le)
    _ ≤ Real.exp 4 * (1 + 1 / (t + 1 - 1)) := by
      rw [prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left (pmEuler_zeta _ (by linarith : 1 < t + 1))
        (prod_nonneg fun _ _ => (Real.exp_pos _).le) |>.trans ?_
      exact mul_le_mul_of_nonneg_right hExp (by rw [add_sub_cancel_right]; positivity)
    _ ≤ _ := by
      rw [add_sub_cancel_right, one_div, show t⁻¹ = (p : ℝ) by simp [t]]
      nlinarith [Real.exp_pos 4]

theorem pm_band_lower : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
    Real.log p ≤ C * p * ∏ q ∈ (Nat.primesLE (2^p) \ Nat.primesLE p), (1 - 1 / (q : ℝ)) := by
  refine ⟨2 * Real.exp 4, by positivity, fun p hp => ?_⟩
  have hs : p.primesLE ⊆ (2 ^ p : ℕ).primesLE := Nat.primesLE_mono Nat.lt_two_pow_self.le
  have hd : 0 < ∏ q ∈ (2 ^ p : ℕ).primesLE \ p.primesLE, (1 - 1 / (q : ℝ)) := by
    refine prod_pos fun q hq => ?_
    have h : (1 : ℝ) < q := by exact_mod_cast Nat.one_lt_of_mem_primesLE (mem_sdiff.mp hq).1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  refine (pmEuler_small p).trans ?_
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pmEuler_big p hp) hd.le)
  rw [← prod_sdiff hs, ← mul_assoc, prod_inv_distrib (s := (2 ^ p : ℕ).primesLE \ p.primesLE),
    mul_inv_cancel₀ hd.ne', one_mul]

private def pmAvoidSet (D Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (range M).filter (fun t => ∀ d ∈ D, ∃ q ∈ Q, q ∣ t + d)

-- Project a successful residue to its coordinates modulo q and M.
private theorem pmAvoidProject (D Q : Finset ℕ) (q M : ℕ)
    (hq : 0 < q) (hM : 0 < M) (hc : q.Coprime M) (hdvd : ∀ r ∈ Q, r ∣ M) :
    (pmAvoidSet D (insert q Q) (q * M)).card ≤
      ∑ a ∈ range q, (pmAvoidSet (D.filter (fun d => ¬ q ∣ a + d)) Q M).card := by
  let B (a : ℕ) := pmAvoidSet (D.filter (fun d => ¬ q ∣ a + d)) Q M
  change _ ≤ ∑ a ∈ range q, (B a).card
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun t => (⟨t % q, t % M⟩ : Σ _ : ℕ, ℕ))
  · intro t ht
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt t hq),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt t hM), ?_⟩⟩
    intro d hd
    obtain ⟨hdD, hnd⟩ := mem_filter.mp hd
    obtain ⟨r, hr, hrd⟩ := (mem_filter.mp ht).2 d hdD
    rcases mem_insert.mp hr with rfl | hr
    · exact (hnd (Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq t r).add_right d).trans
        (Nat.modEq_zero_iff_dvd.mpr hrd)))).elim
    · exact ⟨r, hr, Nat.modEq_zero_iff_dvd.mp
        (((Nat.ModEq.of_dvd (hdvd r hr) (Nat.mod_modEq t M)).add_right d).trans
          (Nat.modEq_zero_iff_dvd.mpr hrd))⟩
  · intro t ht u hu he
    have heq : t ≡ u [MOD q] := congrArg Sigma.fst he
    have heM : t ≡ u [MOD M] := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨heq, heM⟩).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ht).1) (mem_range.mp (mem_filter.mp hu).1)

-- Each d contributes at most once as the residue a varies.
private theorem pmAvoidHits (D : Finset ℕ) (q : ℕ) :
    (∑ a ∈ range q, (D.filter (fun d => q ∣ a + d)).card) ≤ D.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ D, 1 := by
      refine sum_le_sum fun d _ => ?_
      rw [← card_filter]
      refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨ha, had⟩ := mem_filter.mp ha
      obtain ⟨hb, hbd⟩ := mem_filter.mp hb
      exact (Nat.ModEq.add_right_cancel Nat.ModEq.rfl
        ((Nat.modEq_zero_iff_dvd.mpr had).trans (Nat.modEq_zero_iff_dvd.mpr hbd).symm)
        ).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
    _ = _ := by simp

private theorem pmAvoidFirstTerms (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (k : ℕ) :
    x ^ k + k * z * x ^ (k - 1) ≤ (x + z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (x ^ k + k * z * x ^ (k - 1)) * x + x ^ k * z := by
        cases k <;> simp [pow_succ]
        ring
      _ ≤ (x + z) ^ k * x + (x + z) ^ k * z := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih hx)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hz) k) hz)
      _ = _ := by rw [← mul_add, pow_succ]

-- A residue can remove at most one constraint, so the sum is affine in the hit count.
private theorem pmAvoidAverage (D : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≡ j [MOD q] → i = j)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑ a ∈ range q, (1 - s) ^ (D.filter (fun d => ¬ q ∣ a + d)).card) ≤
      (q : ℝ) * (1 - (1 - 1 / (q : ℝ)) * s) ^ D.card := by
  have hx := sub_nonneg.mpr hs'
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have row (a : ℕ) : (1 - s) ^ (D.filter (fun d => ¬ q ∣ a + d)).card =
      (1 - s) ^ D.card + ((D.filter (fun d => q ∣ a + d)).card : ℝ) *
        (s * (1 - s) ^ (D.card - 1)) := by
    have hle : (D.filter (fun d => q ∣ a + d)).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi, hqi⟩ := mem_filter.mp hi
      obtain ⟨hj, hqj⟩ := mem_filter.mp hj
      exact sep i hi j hj (Nat.ModEq.add_left_cancel Nat.ModEq.rfl
        ((Nat.modEq_zero_iff_dvd.mpr hqi).trans (Nat.modEq_zero_iff_dvd.mpr hqj).symm))
    have hsum := card_filter_add_card_filter_not (s := D) (fun d => q ∣ a + d)
    rcases Nat.eq_zero_or_pos (D.filter (fun d => q ∣ a + d)).card with h | h
    · rw [h, zero_add] at hsum
      simp [h, hsum]
    · have hone : (D.filter (fun d => q ∣ a + d)).card = 1 := by omega
      rw [hone, add_comm] at hsum
      rw [← hsum, hone, pow_succ, Nat.add_sub_cancel, Nat.cast_one]
      ring
  simp_rw [row]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
  calc
    _ ≤ (q : ℝ) * (1 - s) ^ D.card + (D.card : ℝ) * (s * (1 - s) ^ (D.card - 1)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (pmAvoidHits D q)) (mul_nonneg hs (pow_nonneg hx _)))
    _ = (q : ℝ) * ((1 - s) ^ D.card + D.card * (s / q) * (1 - s) ^ (D.card - 1)) := by
      field_simp
    _ ≤ (q : ℝ) * (1 - s + s / q) ^ D.card :=
      mul_le_mul_of_nonneg_left (pmAvoidFirstTerms _ _ hx (div_nonneg hs hq'.le) _) hq'.le
    _ = _ := by rw [show 1 - s + s / q = 1 - (1 - 1 / (q : ℝ)) * s by ring]

theorem pm_cover (D Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (sep : ∀ q ∈ Q, ∀ i ∈ D, ∀ j ∈ D, i ≡ j [MOD q] → i = j) :
    let M := ∏ q ∈ Q, q
    (((range M).filter (fun t => ∀ d ∈ D, ∃ q ∈ Q, q ∣ t + d)).card : ℝ) ≤
      (M : ℝ) * (1 - ∏ q ∈ Q, (1 - 1 / (q : ℝ))) ^ D.card := by
  change ((pmAvoidSet D Q (∏ q ∈ Q, q)).card : ℝ) ≤
    ((∏ q ∈ Q, q : ℕ) : ℝ) * (1 - ∏ q ∈ Q, (1 - 1 / (q : ℝ))) ^ D.card
  induction Q using Finset.induction_on generalizing D with
  | empty =>
    by_cases hD : D = ∅
    · simp [pmAvoidSet, hD]
    · obtain ⟨d, hd⟩ := nonempty_iff_ne_empty.mpr hD
      have he : pmAvoidSet D ∅ 1 = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
        obtain ⟨r, hr, _⟩ := (mem_filter.mp ht).2 d hd
        exact notMem_empty r hr
      simp [he, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hD))]
  | @insert q Q hqQ ih =>
    have hq := hp q (mem_insert_self q Q)
    have hpQ : ∀ r ∈ Q, r.Prime := fun r hr => hp r (mem_insert_of_mem hr)
    let M := ∏ r ∈ Q, r
    let s := ∏ r ∈ Q, (1 - 1 / (r : ℝ))
    have hM : 0 < M := prod_pos fun r hr => (hpQ r hr).pos
    have hc : q.Coprime M := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hq (hpQ r hr)).mpr (fun he => hqQ (he ▸ hr))
    have hs0 : ∀ r ∈ Q, (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
      intro r hr
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hpQ r hr).one_lt.le
      exact sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one hr1)
    have hs : 0 ≤ s := prod_nonneg hs0
    have hs' : s ≤ 1 := prod_le_one hs0 fun r _ => sub_le_self _ (by positivity)
    rw [prod_insert hqQ, prod_insert hqQ, Nat.cast_mul]
    calc
      _ ≤ ∑ a ∈ range q, ((pmAvoidSet (D.filter (fun d => ¬ q ∣ a + d)) Q M).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr (pmAvoidProject D Q q M hq.pos hM hc
          (fun _ hr => dvd_prod_of_mem (fun r => r) hr))
      _ ≤ ∑ a ∈ range q, (M : ℝ) * (1 - s) ^ (D.filter (fun d => ¬ q ∣ a + d)).card := by
        refine sum_le_sum fun a _ => ih _ hpQ ?_
        intro r hr i hi j hj
        exact sep r (mem_insert_of_mem hr) i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      _ ≤ (M : ℝ) * ((q : ℝ) * (1 - (1 - 1 / (q : ℝ)) * s) ^ D.card) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (pmAvoidAverage D q hq.pos (sep q (mem_insert_self q Q)) s hs hs') (Nat.cast_nonneg M)
      _ = _ := by rw [← mul_assoc, mul_comm (M : ℝ)]
-- Count all subsets of the covered points, not just the event that all are covered.
private lemma pm_mgf (D Q : Finset ℕ) (u : ℝ) (hu : 0 ≤ u) (hp : ∀ q ∈ Q, q.Prime)
    (sep : ∀ q ∈ Q, ∀ i ∈ D, ∀ j ∈ D, i ≡ j [MOD q] → i = j) :
    let M := ∏ q ∈ Q, q
    ∑ t ∈ range M, (1 + u) ^ (#D - #(remains D Q t)) ≤ M * (1 + u * (1 - retention Q)) ^ #D := by
  classical
  let M := ∏ q ∈ Q, q
  let hit := fun t => D.filter (stricken Q t)
  have line (t : ℕ) : (1 + u) ^ (#D - #(remains D Q t)) =
      ∑ U ∈ D.powerset, if ∀ d ∈ U, stricken Q t d then u^#U else 0 := by
    have eq : (D.powerset.filter (fun U => ∀ d ∈ U, stricken Q t d)) = (hit t).powerset := by
      ext U
      simp only [hit, mem_filter, mem_powerset, subset_iff]
      exact ⟨fun ⟨a,b⟩ d hd => ⟨a hd,b d hd⟩,fun h => ⟨fun _ hd => (h hd).1,fun _ hd => (h hd).2⟩⟩
    have card : #(hit t) + #(remains D Q t) = #D := card_filter_add_card_filter_not (stricken Q t)
    rw [← sum_filter, eq, show #D - #(remains D Q t) = #(hit t) by omega, add_comm]
    simpa only [one_pow,mul_one] using (sum_pow_mul_eq_add_pow u 1 (hit t)).symm
  change ∑ t ∈ range M, _ ≤ _
  simp_rw [line]
  rw [sum_comm]
  calc
    _ ≤ ∑ U ∈ D.powerset, (M : ℝ) * (u * (1 - retention Q))^#U := by
      refine sum_le_sum fun U hU => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_pow,mul_comm (u^#U),← mul_assoc]
      have sub := mem_powerset.mp hU
      exact mul_le_mul_of_nonneg_right
        (pm_cover U Q hp (fun q hq i hi j hj => sep q hq i (sub hi) j (sub hj))) (pow_nonneg hu _)
    _ = _ := by
      rw [← mul_sum, add_comm 1]
      congr 1
      simpa only [one_pow,mul_one] using sum_pow_mul_eq_add_pow (u * (1 - retention Q)) 1 D

open scoped Classical in
theorem pm_lower_tail (D Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (sep : ∀ q ∈ Q, ∀ i ∈ D, ∀ j ∈ D, i ≡ j [MOD q] → i = j) :
    let M := ∏ q ∈ Q, q
    (#{t ∈ range M | 4 * (#(remains D Q t) : ℝ) ≤ #D * retention Q} : ℝ) ≤
      M * Real.exp (-(#D : ℝ) * retention Q / 4) := by
  classical
  let M := ∏ q ∈ Q, q
  let μ := (#D : ℝ) * retention Q
  let E := (range M).filter (fun t => 4 * (#(remains D Q t) : ℝ) ≤ μ)
  have weight : (#E : ℝ) * (2:ℝ)^#D ≤
      (∑ t ∈ range M, (2:ℝ)^(#D - #(remains D Q t))) * Real.exp (μ / 4) := by
    rw [sum_mul]
    calc
      _ = ∑ _t ∈ E, (2:ℝ)^#D := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ E, (2:ℝ)^(#D - #(remains D Q t)) * Real.exp (μ / 4) := by
        refine sum_le_sum fun t ht => ?_
        have le : #(remains D Q t) ≤ #D := card_filter_le _ _
        have e : (2:ℝ)^#(remains D Q t) ≤ Real.exp (μ / 4) := by
          calc
            _ ≤ Real.exp 1 ^ #(remains D Q t) := by
              exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
            _ ≤ _ := by
              rw [Real.exp_one_pow,Real.exp_le_exp]
              linarith [(mem_filter.mp ht).2]
        apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
        rw [← pow_add,Nat.sub_add_cancel le]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have half : (2 - retention Q)^#D ≤ (2:ℝ)^#D * Real.exp (-μ/2) := by
    have le := (retention_mem hp).2
    rw [show -μ / 2 = (#D : ℝ) * (-retention Q / 2) by dsimp [μ]; ring,Real.exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-retention Q / 2)]) _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^#D by positivity)
  have mg := pm_mgf D Q 1 zero_le_one hp sep
  rw [show (1:ℝ)+1 = 2 by norm_num,show (1:ℝ)+1*(1-retention Q) = 2-retention Q by ring] at mg
  refine weight.trans ((mul_le_mul_of_nonneg_right mg (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left half (Nat.cast_nonneg M))
    (Real.exp_pos _).le).trans ?_
  rw [show -(#D:ℝ) * retention Q / 4 = -μ/2 + μ/4 by dsimp [μ]; ring, Real.exp_add]
  exact le_of_eq (by ring)


private theorem pmNRmod {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym (a : ℤ) m = jacobiSym (b : ℤ) m := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_mod, ← Int.natCast_mod, show a % m = b % m from h]

private theorem pmNRodd {m : ℕ} (hm : Odd m) (hn : ¬ IsSquare m) :
    ∃ x : ℕ, jacobiSym (x : ℤ) m = -1 := by
  have hex : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
    by_contra! h
    apply hn
    conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hm.pos.ne']
    exact Finset.isSquare_prod _ fun p hp => (Nat.not_odd_iff_even.mp (h p hp)).isSquare_pow p
  obtain ⟨p, hp, he⟩ := hex
  have hprime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hm.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨y, hy⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨x, hxp, hxrest⟩ := Nat.chineseRemainder (Nat.coprime_ordCompl hprime hm.pos.ne') y.val 1
  have hjp : jacobiSym (x : ℤ) p = -1 := by
    rw [pmNRmod hxp, ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact hy
  refine ⟨x, ?_⟩
  rw [← Nat.ordProj_mul_ordCompl_eq_self m p,
    jacobiSym.mul_right' _ (Nat.ordProj_pos m p).ne' (Nat.ordCompl_pos p hm.pos.ne').ne',
    jacobiSym.pow_right, hjp, he.neg_one_pow, pmNRmod hxrest, Nat.cast_one,
    jacobiSym.one_left, mul_one]

private theorem pmNRwitness (B : ℕ) (hp : 0 < B) (hn : ¬ IsSquare B) :
    ∃ a : ℕ, a < 8 * B ∧ Odd a ∧ jacobiSym (B : ℤ) a = -1 := by
  obtain ⟨e, m, hm, hB⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hex : ∃ r x : ℕ, r % 4 = 1 ∧ ZMod.χ₈ r ^ e * jacobiSym (x : ℤ) m = -1 := by
    by_cases hs : IsSquare m
    · have he : Odd e := by
        apply Nat.not_even_iff_odd.mp
        intro he
        exact hn (hB.symm ▸ (he.isSquare_pow 2).mul hs)
      refine ⟨5, 1, rfl, ?_⟩
      rw [show ZMod.χ₈ (5 : ℕ) = -1 by decide, he.neg_one_pow, Nat.cast_one,
        jacobiSym.one_left, mul_one]
    · obtain ⟨x, hx⟩ := pmNRodd hm hs
      exact ⟨1, x, rfl, by rw [Nat.cast_one, map_one, one_pow, one_mul, hx]⟩
  obtain ⟨r, x, hr, hx⟩ := hex
  have hc : Nat.Coprime 8 m := (Nat.coprime_two_left.mpr hm).pow_left 3
  let a : ℕ := Nat.chineseRemainder hc r x
  have ha8 : a ≡ r [MOD 8] := (Nat.chineseRemainder hc r x).property.1
  have ham : a ≡ x [MOD m] := (Nat.chineseRemainder hc r x).property.2
  have ha4 : a % 4 = 1 := Eq.trans (ha8.of_dvd (show 4 ∣ 8 by decide)) hr
  have ha : Odd a := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one ha4)
  have hle : m ≤ B := Nat.le_of_dvd hp (hB.symm ▸ dvd_mul_left m (2 ^ e))
  refine ⟨a, lt_of_lt_of_le (Nat.chineseRemainder_lt_mul hc r x (by decide) hm.pos.ne')
    (Nat.mul_le_mul_left 8 hle), ha, ?_⟩
  rw [hB, Nat.cast_mul, jacobiSym.mul_left, Nat.cast_pow, Nat.cast_two,
    jacobiSym.pow_left, jacobiSym.at_two ha, ZMod.χ₈_nat_mod_eight, show a % 8 = r % 8 from ha8,
    ← ZMod.χ₈_nat_mod_eight, jacobiSym.quadratic_reciprocity_one_mod_four' hm ha4, pmNRmod ham]
  exact hx

theorem pm_nonres (B : ℕ) (hp : 0 < B) (hn : ¬ IsSquare B) :
    ∃ a : ℕ, 0 < a ∧ a < 8 * B ∧ a.Coprime (8 * B) ∧
      ∀ k : ℕ, ∃ q : ℕ, q.Prime ∧ q ∣ a + 8 * B * k ∧ ¬ IsSquare (B : ZMod q) := by
  obtain ⟨a, hlt, ha, hj⟩ := pmNRwitness B hp hn
  have hg : (B : ℤ).gcd (a : ℤ) = 1 := by
    by_contra h
    have hz := jacobiSym.eq_zero_iff.mpr ⟨ha.pos.ne', h⟩
    rw [hj] at hz
    contradiction
  rw [Int.gcd_natCast_natCast] at hg
  have hc : a.Coprime (8 * B) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_two_right.mpr ha).pow_right 3, Nat.Coprime.symm hg⟩
  refine ⟨a, ha.pos, hlt, hc, fun k => ?_⟩
  have hmod : a + 8 * B * k ≡ a [MOD 4 * B] := by
    apply Nat.add_modEq_left_iff.mpr
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) B) k
  have hodd : Odd (a + 8 * B * k) := by
    apply Nat.odd_iff.mpr
    exact Eq.trans (hmod.of_dvd (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) B)) (Nat.odd_iff.mp ha)
  have hk : jacobiSym (B : ℤ) (a + 8 * B * k) = -1 := by
    rw [jacobiSym.mod_right' B hodd, show (a + 8 * B * k) % (4 * B) = a % (4 * B) from hmod,
      ← jacobiSym.mod_right' B ha, hj]
  obtain ⟨q, hq, hd, hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hk
  exact ⟨q, hq, hd, by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjq⟩

private theorem pmGapClass (a m L t : ℕ) (ht : 0 < t) (hmt : m.Coprime t) :
    |(#{k ∈ range L | t ∣ a + m * k} : ℚ) - (L : ℚ) / t| < 1 := by
  let : NeZero t := ⟨ht.ne'⟩
  let v := ((m : ZMod t)⁻¹ * -(a : ZMod t)).val
  have hu := (ZMod.isUnit_iff_coprime m t).mpr hmt
  have hv : (m : ZMod t) * v = -(a : ZMod t) := by
    dsimp only [v]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  have hclass : ∀ k : ℕ, t ∣ a + m * k ↔ k ≡ v [MOD t] := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
      ← ZMod.natCast_eq_natCast_iff, ← hu.mul_right_inj (b := (k : ZMod t)), hv,
      eq_neg_iff_add_eq_zero, add_comm]
  have hc := Nat.count_modEq_card_eq_ceil L ht v
  rw [Nat.count_eq_card_filter_range] at hc
  have hc' := congrArg (fun n : ℤ => (n : ℚ)) hc
  simp only [Int.cast_natCast] at hc'
  simp_rw [hclass]
  rw [hc', abs_lt]
  have ht' : 0 < (t : ℚ) := by exact_mod_cast ht
  have hlow : ((v % t : ℕ) : ℚ) / t < 1 :=
    (div_lt_one ht').mpr (by exact_mod_cast Nat.mod_lt v ht)
  have hhigh : 0 ≤ ((v % t : ℕ) : ℚ) / t := by positivity
  rw [sub_div]
  constructor
  · linarith only [hlow, Int.le_ceil ((L : ℚ) / t - ↑(v % t) / t)]
  · linarith only [hhigh, Int.ceil_lt_add_one ((L : ℚ) / t - ↑(v % t) / t)]

private def pmGapSift (a m L t : ℕ) (s : Finset ℕ) : Finset ℕ :=
  {k ∈ range L | t ∣ a + m * k ∧ ∀ p ∈ s, ¬p ∣ a + m * k}

private theorem pmGapSplit (a m L t p : ℕ) (s : Finset ℕ) (h : p.Coprime t) :
    (pmGapSift a m L (p * t) s).card + (pmGapSift a m L t (insert p s)).card =
    (pmGapSift a m L t s).card := by
  have hd : ∀ n : ℕ, p * t ∣ n ↔ p ∣ n ∧ t ∣ n := fun n =>
    ⟨fun e => ⟨dvd_of_mul_right_dvd e, dvd_of_mul_left_dvd e⟩,
      fun e => h.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
  have he : pmGapSift a m L (p * t) s =
      (pmGapSift a m L t s).filter (fun k => p ∣ a + m * k) := by
    ext k
    simp only [pmGapSift, mem_filter, hd]
    tauto
  have hn : pmGapSift a m L t (insert p s) =
      (pmGapSift a m L t s).filter (fun k => ¬p ∣ a + m * k) := by
    ext k
    simp only [pmGapSift, mem_filter, forall_mem_insert]
    tauto
  rw [he, hn, card_filter_add_card_filter_not]

private theorem pmGapBound (a m L : ℕ) (s : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (hmt : m.Coprime t) (hs : ∀ p ∈ s, p.Prime ∧ p.Coprime m ∧ p.Coprime t) :
    |((pmGapSift a m L t s).card : ℚ) - (L : ℚ) / t * ∏ p ∈ s, (1 - 1 / (p : ℚ))| <
      2 ^ s.card := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa [pmGapSift] using pmGapClass a m L t ht hmt
  | @insert p s hp ih =>
    obtain ⟨hpp, hpm, hpt⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime ∧ q.Coprime m ∧ q.Coprime t :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have h₁ := ih t ht hmt hs'
    have h₂ := ih (p * t) (Nat.mul_pos hpp.pos ht) (hpm.symm.mul_right hmt) (by
      intro q hq
      obtain ⟨hqq, hqm, hqt⟩ := hs' q hq
      have hqp : q.Coprime p := (Nat.coprime_primes hqq hpp).mpr (by
        rintro rfl
        exact hp hq)
      exact ⟨hqq, hqm, hqp.mul_right hqt⟩)
    have hc := congrArg (fun n : ℕ => (n : ℚ)) (pmGapSplit a m L t p s hpt)
    simp only [Nat.cast_add] at hc
    have he (x : ℚ) : (L : ℚ) / t * ((1 - 1 / (p : ℚ)) * x) =
        (L : ℚ) / t * x - (L : ℚ) / ↑(p * t) * x := by
      rw [Nat.cast_mul, div_eq_mul_inv _ ((p : ℚ) * t), mul_inv_rev]
      ring
    rw [prod_insert hp, he, card_insert_of_notMem hp, pow_succ]
    rw [abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hc]

theorem pm_avoid (a m d : ℕ) (hd : 0 < d) (hm : 0 < m) (co : a.Coprime m) :
    ∃ k : ℕ, k ≤ 4 ^ d.primeFactors.card ∧ (a + m * k).Coprime d := by
  let s := d.primeFactors \ m.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p.Coprime m ∧ p.Coprime 1 := by
    obtain ⟨hpd, hpm⟩ := mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpd
    exact ⟨hpp, hpp.coprime_iff_not_dvd.mpr fun e =>
      hpm (Nat.mem_primeFactors.mpr ⟨hpp, e, hm.ne'⟩), Nat.coprime_one_right _⟩
  have hb := pmGapBound a m (4 ^ s.card) s 1 Nat.one_pos (Nat.coprime_one_right _) hs
  rw [abs_lt] at hb
  simp only [Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat] at hb
  have hmain : (2 : ℚ) ^ s.card ≤ (4 : ℚ) ^ s.card * ∏ p ∈ s, (1 - 1 / (p : ℚ)) := by
    calc
      (2 : ℚ) ^ s.card = (4 : ℚ) ^ s.card * (1 / 2 : ℚ) ^ s.card := by
        rw [← mul_pow]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
        intro p hp
        have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
        linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hp2]
  have hpos : 0 < ((pmGapSift a m (4 ^ s.card) 1 s).card : ℚ) := by
    linarith only [hb.1, hmain]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hkL, _, hks⟩ := mem_filter.mp hk
  refine ⟨k, (mem_range.mp hkL).le.trans ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Finset.card_le_card sdiff_subset)
  · by_contra hn
    obtain ⟨p, hpp, hpk, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpm : ¬p ∣ m := fun e => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpp, hpk, e⟩
      ((Nat.coprime_add_mul_left_left a m k).mpr co)
    exact hks p (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd.ne'⟩,
      fun he => hpm (Nat.mem_primeFactors.mp he).2.1⟩) hpk

theorem pm_size (d : ℕ) (hd : 0 < d) :
    (4 ^ d.primeFactors.card) ^ 2 ≤ 16 ^ 6 * d := by
  have hsmall : (d.primeFactors.filter (· < 16)).card ≤ 6 := by
    have hsub : d.primeFactors.filter (· < 16) ⊆ Nat.primesBelow 16 := by
      intro p hp
      obtain ⟨hpd, hp16⟩ := mem_filter.mp hp
      exact Nat.mem_primesBelow.mpr ⟨hp16, Nat.prime_of_mem_primeFactors hpd⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  let s := d.primeFactors.filter (fun p => ¬p < 16)
  have hlarge : 16 ^ s.card ≤ d := by
    calc
      16 ^ s.card = ∏ _p ∈ s, 16 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ d := Nat.le_of_dvd hd ((Finset.prod_dvd_prod_of_subset s d.primeFactors id
        (filter_subset _ _)).trans d.prod_primeFactors_dvd)
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (4 : ℕ) ^ 2 = 16 by decide,
    ← card_filter_add_card_filter_not (s := d.primeFactors) (· < 16), pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsmall) hlarge
private lemma family_factor {p d : ℕ} (hd : d ∈ family p) :
    1 ≤ d ∧ d < 2*p ∧ d * (primorial p / d) = primorial p ∧ 1 < candidate p d := by
  have i := mem_Ico.mp (mem_filter.mp hd).1
  have e := Nat.mul_div_cancel' (mem_filter.mp hd).2.2.1
  have pos := Nat.pos_of_mul_pos_left (e.symm ▸ primorial_pos p : 0 < d * (primorial p / d))
  exact ⟨i.1,i.2,e,Nat.succ_lt_succ pos⟩

private lemma pm_not_square {p d r : ℕ} (hp : 2 ≤ p) (hd : d ∈ family p)
    (e : candidate p d = r*r) : False := by
  obtain ⟨_,_,fac,lt⟩ := family_factor hd
  have nd := (mem_filter.mp hd).2.2.2 2 (Nat.mem_primesLE.mpr ⟨hp,Nat.prime_two⟩)
  have odd : Odd r := by
    apply Nat.not_even_iff_odd.mp
    exact fun h => nd (e.symm ▸ dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) r)
  obtain ⟨k,rfl⟩ := odd
  have form : primorial p / d = 2*2*(k*(k+1)) := by
    unfold candidate at e
    nlinarith
  apply Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial p) 2 Nat.prime_two
  rw [← fac,form]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private lemma pm_splitting {p d r b q : ℕ} (hd : d ∈ family p)
    (e : candidate p d = r * (r+2*b)) (pr : q.Prime) (le : q ≤ p) (nd : ¬ q ∣ d) :
    IsSquare ((↑(b^2+1 : ℕ)) : ZMod q) := by
  have eq := (family_factor hd).2.2.1
  have dv := (pr.dvd_mul.mp (eq.symm ▸ small_divides pr le : q ∣ d*(primorial p/d))).resolve_left nd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have id : (r+b)*(r+b) = primorial p / d + (b^2+1) := by
    unfold candidate at e
    nlinarith
  refine ⟨((r+b : ℕ) : ZMod q),?_⟩
  rw [← Nat.cast_mul,id,Nat.cast_add (primorial p / d),zero,zero_add]

/-- Even without assuming primality of the factors, a split with gap 2b
    needs a Jacobi nonresidue witness above p. -/
theorem pm_factor_gap {p d r b : ℕ} (hp : 2 ≤ p) (hd : d ∈ family p)
    (e : candidate p d = r * (r + 2*b)) :
    0 < b ∧ p < 16 * (b^2+1) * 4^d.primeFactors.card ∧
      p < 2 * 16^8 * (b^2+1)^2 := by
  have hb : 0 < b := by
    by_contra! h
    exact pm_not_square hp hd (r := r) (by simpa [show b = 0 by omega] using e)
  have ns : ¬ IsSquare (b^2+1) := by
    rintro ⟨x,h⟩
    rcases le_or_gt x b with le|gt
    · nlinarith [Nat.mul_le_mul le le]
    · have := Nat.mul_le_mul gt gt
      nlinarith
  obtain ⟨dp,du,_,_⟩ := family_factor hd
  obtain ⟨a,ap,al,co,bad⟩ := pm_nonres (b^2+1) (by positivity) ns
  obtain ⟨k,lk,ck⟩ := pm_avoid a (8*(b^2+1)) d dp (by positivity) co
  obtain ⟨q,pr,dv,nq⟩ := bad k
  have big : p < q := by
    by_contra! le
    apply nq (pm_splitting hd e pr le ?_)
    exact fun qd => pr.ne_one (Nat.eq_one_of_dvd_coprimes ck dv qd)
  have bnd : p < 16 * (b^2+1) * 4^d.primeFactors.card := by
    apply (big.trans_le (Nat.le_of_dvd (by positivity) dv)).trans_le
    have o : 1 ≤ 4^d.primeFactors.card := Nat.succ_le_of_lt (by positivity)
    nlinarith [Nat.mul_le_mul_left (8*(b^2+1)) lk, Nat.mul_le_mul_left (8*(b^2+1)) o]
  refine ⟨hb,bnd,?_⟩
  have sq := pm_size d dp
  have g := Nat.mul_le_mul_left ((16 * (b^2+1))^2) (sq.trans (Nat.mul_le_mul_left _ du.le))
  suffices h : p * p < 2 * 16^8 * (b^2+1)^2 * p from Nat.lt_of_mul_lt_mul_right h
  nlinarith only [g, Nat.mul_self_lt_mul_self bnd]

-- The same estimate works at every cutoff, including the cube root.
private noncomputable def expected (p : ℕ) (Q : Finset ℕ) : ℝ :=
  (#(family p) : ℝ) * retention Q

theorem pm_typical : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 2300 ≤ p → ∀ Q : Finset ℕ, Q ⊆ band p →
    let M := ∏ q ∈ Q, q
    c * Real.log p ≤ expected p Q / 4 ∧
      (#{t ∈ range M | 4 * (#(remains (family p) Q t) : ℝ) ≤ expected p Q} : ℝ) ≤
        M * Real.exp (-c * Real.log p) := by
  obtain ⟨C,cpos,bnd⟩ := pm_band_lower
  refine ⟨1 / (512 * C), by positivity, ?_⟩
  intro p hp Q sub
  have hq : ∀ q ∈ Q, q.Prime := fun _ h => (band_spec (sub h)).1
  have band_le : retention (band p) ≤ retention Q := by
    apply prod_le_prod_of_subset_of_le_one sub
    · intro q h
      have pr : (1:ℝ) < q := by exact_mod_cast (band_spec h).1.one_lt
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr pr.le)
    · exact fun q _ _ => sub_le_self _ (by positivity)
  have lb : 1 / (512 * C) * Real.log p ≤ expected p Q / 4 := by
    have log : Real.log p ≤ C * p * retention Q :=
      (bnd p (by omega)).trans (mul_le_mul_of_nonneg_left band_le (by positivity))
    have sz : (p : ℝ) ≤ 128 * #(family p) := by exact_mod_cast family_size p hp
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sz cpos.le)
      (retention_mem hq).1.le
    unfold expected
    field_simp
    linarith only [le,log]
  refine ⟨lb, (pm_lower_tail (family p) Q hq (fun q h i hi j hj =>
    family_sep (band_spec (sub h)).2.1 (hq q h) hi hj)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  unfold expected at lb
  linarith only [lb]


-- The first sieve uses no prime larger than the cube root of p# + 1.
private def smallBand (p : ℕ) := (band p).filter fun q => q^3 ≤ primorial p + 1

private def live (p : ℕ) := remains (family p) (smallBand p) (primorial p)

-- Count *primes* in the remaining interval that start an admissible pair.
open scoped Classical in
private noncomputable def starts (p : ℕ) := (band p).filter fun r =>
  primorial p + 1 < r^3 ∧ ∃ d ∈ family p, ∃ b : ℕ,
    0 < b ∧ p < 16 * (b^2+1) * 4^d.primeFactors.card ∧
    p < 2 * 16^8 * (b^2+1)^2 ∧ (r+2*b).Prime ∧ d * (r * (r+2*b)) = primorial p + d

private lemma pm_product {p d : ℕ} (hd : d ∈ family p) :
    d * candidate p d = primorial p + d := by
  rw [candidate, Nat.mul_add, (family_factor hd).2.2.1, mul_one]

private lemma pm_pair {p d : ℕ} (hp : 2 ≤ p) (hd : d ∈ live p)
    (np : ¬ (candidate p d).Prime) : (candidate p d).minFac ∈ starts p := by
  classical
  obtain ⟨hf,free⟩ := mem_filter.mp hd
  let c := candidate p d
  let r := c.minFac
  let s := c / r
  have hc : 1 < c := (family_factor hf).2.2.2
  have pr : r.Prime := Nat.minFac_prime hc.ne'
  have dv : r ∣ c := Nat.minFac_dvd _
  have rs : r * s = c := Nat.mul_div_cancel' dv
  have le : r ≤ s := Nat.minFac_le_div (by omega : 0 < c) np
  have hi : p < r := lt_of_not_ge fun h =>
    (mem_filter.mp hf).2.2.2 r (Nat.mem_primesLE.mpr ⟨h,pr⟩) dv
  have cb : c ≤ primorial p + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have ub : r ≤ 2^p := by
    have h : c ≤ 4^p := cb.trans (primorial_lt_four_pow p (by omega))
    have z := (Nat.minFac_sq_le_self (by omega : 0 < c) np).trans h
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm p, pow_mul]
    exact z
  have mem : r ∈ band p := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨ub,pr⟩,
    fun h => hi.not_ge (Nat.le_of_mem_primesLE h)⟩
  have cube : primorial p + 1 < r^3 := by
    refine lt_of_not_ge fun h => free ⟨r,mem_filter.mpr ⟨mem,h⟩,?_⟩
    rw [← pm_product hf]
    exact dvd_mul_of_dvd_right dv _
  have ps : s.Prime := by
    by_contra ns
    have ls := pr.two_le.trans le
    have sm := Nat.minFac_sq_le_self (by omega : 0 < s) ns
    have p' := Nat.minFac_prime (by omega : s ≠ 1)
    have rd : r ≤ s.minFac := Nat.minFac_le_of_dvd p'.two_le
      (dvd_trans (Nat.minFac_dvd s) (show s ∣ c from rs ▸ dvd_mul_left s r))
    apply cube.not_ge
    calc
      r^3 = r*r^2 := by ring
      _ ≤ r*s := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left rd _).trans sm)
      _ ≤ _ := rs.le.trans cb
  have ro := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have so := Nat.odd_iff.mp (ps.odd_of_ne_two (by omega))
  let b := (s-r)/2
  have sb : s = r + 2*b := by dsimp [b]; omega
  have e : candidate p d = r * (r+2*b) := by rw [← sb]; exact rs.symm
  obtain ⟨bp,g₁,g₂⟩ := pm_factor_gap hp hf e
  exact mem_filter.mpr ⟨mem,cube,d,hf,b,bp,g₁,g₂,sb ▸ ps,by rw [← e,pm_product hf]⟩

private theorem pm_incidence {p : ℕ} (hp : 2 ≤ p) :
    #{d ∈ live p | ¬(candidate p d).Prime} ≤ #(starts p) := by
  classical
  refine card_le_card_of_injOn (fun d => (candidate p d).minFac)
    (fun d h => pm_pair hp (mem_filter.mp h).1 (mem_filter.mp h).2) ?_
  intro i hi j hj e
  have h₁ : i ∈ family p := (mem_filter.mp (mem_filter.mp hi).1).1
  have h₂ : j ∈ family p := (mem_filter.mp (mem_filter.mp hj).1).1
  let r := (candidate p i).minFac
  have mem : r ∈ starts p := pm_pair hp (mem_filter.mp hi).1 (mem_filter.mp hi).2
  obtain ⟨pr,gt,_⟩ := band_spec (mem_filter.mp mem).1
  apply family_sep gt pr h₁ h₂
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (primorial p))
  have a : r ∣ primorial p+i := by rw [← pm_product h₁]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  have b : r ∣ primorial p+j := by
    rw [← pm_product h₂]
    apply dvd_mul_of_dvd_right
    change r = (candidate p j).minFac at e
    rw [e]
    exact Nat.minFac_dvd _
  exact (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm

/-- A bound for the whole generating function, averaged over translations.
    The actual shift at each p in the problem is the single value p#. -/
theorem pm_laplace (p : ℕ) (Q : Finset ℕ) (sub : Q ⊆ band p) (z : ℝ)
    (hz : 0 < z) (hi : z ≤ 1) :
    let M := ∏ q ∈ Q, q
    ∑ t ∈ range M, z ^ #(remains (family p) Q t) ≤
      M * Real.exp (-(1-z) * expected p Q) := by
  let M := ∏ q ∈ Q, q
  let D := family p
  let u := (1-z)/z
  have hu : 0 ≤ u := div_nonneg (by linarith) hz.le
  have hp : ∀ q ∈ Q, q.Prime := fun q h => (band_spec (sub h)).1
  have e : (1+u)*z = 1 := by dsimp [u]; field_simp; ring
  have mg := pm_mgf D Q u hu hp (fun q h i hi j hj =>
    family_sep (band_spec (sub h)).2.1 (hp q h) hi hj)
  change ∑ t ∈ range M, z ^ #(remains D Q t) ≤ _
  calc
    _ = (∑ t ∈ range M, (1+u)^(#D - #(remains D Q t))) * z^#D := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      have le : #(remains D Q t) ≤ #D := card_filter_le _ _
      have h : z^#D = z^(#D - #(remains D Q t)) * z^#(remains D Q t) := by
        rw [← pow_add,Nat.sub_add_cancel le]
      rw [h, ← mul_assoc, ← mul_pow, e, one_pow, one_mul]
    _ ≤ M * (1 + u * (1 - retention Q)) ^ #D * z ^ #D :=
      mul_le_mul_of_nonneg_right mg (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      have he : -(1-z)*expected p Q = (#D:ℝ) * (-(1-z)*retention Q) := by
        dsimp [D,expected]; ring
      rw [he,Real.exp_nat_mul]
      have nonneg := sub_nonneg.mpr (retention_mem hp).2
      apply pow_le_pow_left₀ (by positivity)
      have id : (1+u*(1-retention Q))*z = -(1-z)*retention Q + 1 := by
        dsimp [u]; field_simp; ring
      rw [id]
      exact Real.add_one_le_exp _

private def shell (u : ℕ) := (Ico (2^u) (2^(u+1))).filter fun p => 2423 < p ∧ p.Prime

-- Weighted counts of k-element sets. At each p the weight depends only on
-- the output of the small sieve, independently of which k primes are counted.
private noncomputable def coeff (w : ℝ) (s m k : ℕ) := w^k * (m.choose k : ℝ) / 32^s

private noncomputable def pairMoment (u k : ℕ) : ℝ :=
  ∑ p ∈ shell u, coeff 31 #(live p) #(starts p) k

private noncomputable def sieveMoment (u k : ℕ) : ℝ :=
  ∑ p ∈ shell u, coeff 13 #(live p) #(live p) k

private lemma pm_generation (w : ℝ) (s : ℕ) :
    ∑ k ∈ range (s+1), coeff w s s k = ((w+1)/32)^s := by
  unfold coeff
  rw [← sum_div,div_pow,add_pow]
  simp only [one_pow,mul_one]

private lemma pm_partial (s K : ℕ) :
    ∑ k ∈ range K, coeff 13 s s k ≤ (7/16:ℝ)^s := by
  rw [show (7/16:ℝ) = (13+1)/32 by norm_num,← pm_generation]
  rcases le_total K (s+1) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; unfold coeff; positivity)
  · apply le_of_eq
    symm
    refine sum_subset (range_mono h) fun k _ hk => ?_
    have lt : s < k := by rw [mem_range] at hk; omega
    simp [coeff,Nat.choose_eq_zero_of_lt lt]

private theorem pm_block (u K : ℕ) :
    ∑ k ∈ range K, pairMoment u k ≤
    (∑ p ∈ shell u, (7/16:ℝ)^#(live p)) +
      ∑ k ∈ range K, max (pairMoment u k - sieveMoment u k) 0 := by
  have h : ∑ k ∈ range K, sieveMoment u k ≤ ∑ p ∈ shell u, (7/16:ℝ)^#(live p) := by
    unfold sieveMoment
    rw [sum_comm]
    exact sum_le_sum fun p _ => pm_partial _ _
  refine le_trans ?_ (add_le_add_left h _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => by linarith [le_max_left (pairMoment u k - sieveMoment u k) 0]

private lemma pm_obstruction {n p u : ℕ} (hn : 2 ≤ n) (e : Nat.nth Nat.Prime (n-1) = p)
    (hp : p ∈ shell u) (bad : ¬ Good n) :
    1 ≤ ∑ k ∈ range (#(live p)+1), pairMoment u k := by
  have large := (mem_filter.mp hp).2.1
  have le : #(live p) ≤ #(starts p) := by
    have allC : ∀ d ∈ live p, ¬(candidate p d).Prime := by
      intro d hd pr
      obtain ⟨_,bound,fac,_⟩ := family_factor (mem_filter.mp hd).1
      exact bad (witness hn e bound fac pr)
    have inc := pm_incidence (p:=p) (by omega)
    rwa [filter_true_of_mem allC] at inc
  have exactSum : ∑ k ∈ range (#(live p)+1), coeff 31 #(live p) #(live p) k = 1 := by
    rw [pm_generation]; norm_num
  rw [← exactSum]
  refine sum_le_sum fun k _ => ?_
  have part : coeff 31 #(live p) #(live p) k ≤ coeff 31 #(live p) #(starts p) k := by
    unfold coeff
    gcongr
  exact part.trans (single_le_sum (f := fun q => coeff 31 #(live q) #(starts q) k)
    (by intros; unfold coeff; positivity) hp)

-- One gcd tests divisibility by all possible small factors at once.
private def pmTrial (p r : ℕ) : Bool :=
  Nat.beq (Nat.gcd r (if Nat.ble r p.sqrt then (r - 1).factorial else p.sqrt.factorial)) 1

private theorem pmTrial_iff {p r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ p) :
    pmTrial p r = true ↔ r.Prime := by
  have he : (if Nat.ble r p.sqrt then (r - 1).factorial else p.sqrt.factorial) =
      (min (r - 1) p.sqrt).factorial := by
    split <;> rename_i h <;> rw [Nat.ble_eq] at h
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]
  rw [pmTrial, he, Nat.beq_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨hr2, fun m hm hmr hd => ?_⟩
    have hm' : m ≤ min (r - 1) p.sqrt :=
      le_min (Nat.le_sub_one_of_lt (hmr.trans_lt (Nat.sqrt_lt_self hr2)))
        (hmr.trans (Nat.sqrt_le_sqrt hr))
    have hone := Nat.eq_one_of_dvd_coprimes hc hd (Nat.dvd_factorial (by omega) hm')
    omega
  · intro hp
    exact hp.coprime_factorial_of_lt
      ((min_le_left _ _).trans_lt (Nat.sub_lt hp.pos Nat.one_pos))

-- Traverse odd candidates in reverse order, keeping the largest prime at the head.
private def pmOdds (p : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [2] fun i tail =>
    let r := 2 * i + 3
    if pmTrial p r then r :: tail else tail

private theorem pmOdds_spec {p k : ℕ} (hk : 2 * k + 1 ≤ p) :
    (pmOdds p k).Nodup ∧ (∀ r, r ∈ pmOdds p k ↔ r.Prime ∧ (r = 2 ∨ r ≤ 2 * k + 1)) := by
  induction k with
  | zero =>
    change [2].Nodup ∧ (∀ r : ℕ, r ∈ [2] ↔ _)
    refine ⟨by simp, fun r => ?_⟩
    rw [List.mem_singleton]
    exact ⟨fun h => ⟨h.symm ▸ Nat.prime_two, .inl h⟩, fun ⟨hr, h⟩ => by have := hr.two_le; omega⟩
  | succ k ih =>
    obtain ⟨hn, hm⟩ := ih (by omega)
    let q := 2 * k + 3
    have hq : pmTrial p q = true ↔ q.Prime := pmTrial_iff (by omega) (by omega)
    change (if pmTrial p q then q :: pmOdds p k else pmOdds p k).Nodup ∧
      (∀ r, r ∈ (if pmTrial p q then q :: pmOdds p k else pmOdds p k) ↔ _)
    split
    · rename_i ht
      refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, fun r => ?_⟩
      · rw [hm]; omega
      · rw [List.mem_cons, hm]
        constructor
        · rintro (rfl | ⟨hr, hr'⟩)
          · exact ⟨hq.mp ht, by omega⟩
          · exact ⟨hr, by omega⟩
        · rintro ⟨hr, hr'⟩
          have := hr.eq_two_or_odd
          by_cases h : r = q
          · exact .inl h
          · exact .inr ⟨hr, by omega⟩
    · rename_i ht
      refine ⟨hn, fun r => ?_⟩
      rw [hm]
      refine and_congr_right fun hr => ?_
      have := hr.eq_two_or_odd
      have h : r ≠ q := fun he => ht (hq.mpr (he ▸ hr))
      omega

private def pmPrimes (p : ℕ) : List ℕ :=
  if p < 2 then [] else pmOdds p ((p - 1) / 2)

private theorem pmPrimes_spec (p : ℕ) :
    (pmPrimes p).Nodup ∧ (∀ r, r ∈ pmPrimes p ↔ r ≤ p ∧ r.Prime) := by
  unfold pmPrimes
  split
  · refine ⟨by simp, fun r => ?_⟩
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨h, hr⟩ => by have := hr.two_le; omega
  · obtain ⟨hn, hm⟩ := pmOdds_spec (p := p) (k := (p - 1) / 2) (by omega)
    refine ⟨hn, fun r => ?_⟩
    rw [hm, and_comm (a := r ≤ p)]
    refine and_congr_right fun hr => ?_
    have := hr.eq_two_or_odd
    omega

private theorem pmPrimes_finset (p : ℕ) : (pmPrimes p).toFinset = Nat.primesLE p := by
  ext r
  rw [List.mem_toFinset, (pmPrimes_spec p).2, Nat.mem_primesLE]

private theorem pmPrimes_ok (p : ℕ) : (pmPrimes p).prod = primorial p ∧
    (∀ r ∈ pmPrimes p, r.Prime) ∧ (pmPrimes p).Nodup := by
  obtain ⟨h, hm⟩ := pmPrimes_spec p
  refine ⟨?_, fun _ hr => ((hm _).mp hr).2, h⟩
  rw [primorial_eq_prod_primesLE, ← pmPrimes_finset, List.prod_toFinset _ h]
  simp

private theorem pmPrimes_nth {p n : ℕ} (h : p ∈ pmPrimes p) (hs : (pmPrimes p).length = n) :
    Nat.nth Nat.Prime (n - 1) = p := by
  have hp := ((pmPrimes_spec p).2 p |>.mp h).2
  rw [← List.toFinset_card_of_nodup (pmPrimes_ok p).2.2, pmPrimes_finset,
    Nat.primesLE_eq_filter_range, ← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos hp] at hs
  rw [← hs, Nat.add_sub_cancel]
  exact Nat.nth_count hp

-- Modular powering adapted from A175257 and
-- https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/OeisA233549.conjecture_1.R1.H1.R1.H1.lean#L240-L261 (via LTS Wiki).
private def pmLadder (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => Nat.mod (Nat.mul (Nat.pow (prev (Nat.div e 4)) 4)
      (Nat.pow a (Nat.mod e 4))) m)

private def pmPow (a e m : ℕ) : ℕ := pmLadder a m (e.log2/2+1) e

private theorem pmPow_cast (a e m : ℕ) : (pmPow a e m : ZMod m) = (a : ZMod m)^e := by
  have step (d n : ℕ) (hn : n < 4^d) : (pmLadder a m d n : ZMod m) = (a : ZMod m)^n := by
    induction d generalizing n with
    | zero => rw [show n = 0 by simpa using hn, pow_zero]; exact Nat.cast_one
    | succ d ih =>
      rw [pow_succ] at hn
      change (↑((pmLadder a m d (n/4)^4 * a^(n%4)) % m) : ZMod m) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ (by omega), Nat.cast_pow,
        ← pow_mul, ← pow_add]
      congr 1; omega
  apply step
  rw [show (4 : ℕ) = 2^2 from rfl, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def pmProd : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ p => Nat.mul x p)

private theorem pmProd_eq (f : List ℕ) : pmProd f = f.prod := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change p * pmProd f = _
    rw [ih, List.prod_cons]

-- Only the leftmost leaf needs to verify the full power as well.
private def pmLeaf (N a : ℕ) (full : Bool) : List ℕ → Bool
  | [] => !full || a % N == 1 % N
  | [p] => (a % N != 1 % N) && (!full || pmPow a p N % N == 1 % N)
  | _ => false

-- Each child receives the parent base raised to the product of its sibling's factors.
private def pmTree (N : ℕ) : ℕ → ℕ → ℕ → Bool → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool → List ℕ → Bool) (fun a _ => pmLeaf N a)
    (fun _ go a n full f =>
      let cut := Nat.div n 2
      if cut == 0 then pmLeaf N a full f else
        let l := f.take cut
        let r := f.drop cut
        go (pmPow a (pmProd r) N) cut full l && go (pmPow a (pmProd l) N) (Nat.sub n cut) false r)

private def pmLucas (M g : ℕ) (f : List ℕ) : Bool :=
  pmTree (M+1) (f.length.log2 + 1) g f.length true f

private def pmCert (N a : ℕ) (full : Bool) (f : List ℕ) : Prop :=
  (full = true → (a : ZMod N) ^ f.prod = 1) ∧
  ∀ q : ℕ, q.Prime → q ∣ f.prod → (a : ZMod N) ^ (f.prod / q) ≠ 1

private theorem pmOne (a N : ℕ) : a % N = 1 % N ↔ (a : ZMod N) = 1 := by
  change a ≡ 1 [MOD N] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

private theorem pmLeaf_ok {N a : ℕ} {full : Bool} {f : List ℕ}
    (hf : ∀ p ∈ f, p.Prime) (hc : pmLeaf N a full f = true) : pmCert N a full f := by
  match f with
  | [] =>
    refine ⟨fun ht => ?_, fun q hq hd => (hq.not_dvd_one (by simpa using hd)).elim⟩
    simpa [pmLeaf, ht, pmOne] using hc
  | [p] =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [pmCert, List.prod_cons, List.prod_nil, mul_one]
    constructor
    · intro ht
      simpa [ht, pmOne, pmPow_cast] using hr
    · intro q hq hd
      have he := ((Nat.dvd_prime (hf p (by simp))).mp hd).resolve_left hq.ne_one
      rw [← he, Nat.div_self hq.pos, pow_one]
      simpa [bne_iff_ne, ne_eq, pmOne] using hl
  | _ :: _ :: _ => simp [pmLeaf] at hc

private theorem pmMerge_ok {N a : ℕ} {full : Bool} {l r : List ℕ}
    (hl : pmCert N (pmPow a (pmProd r) N) full l)
    (hr : pmCert N (pmPow a (pmProd l) N) false r) : pmCert N a full (l ++ r) := by
  unfold pmCert at *
  rw [pmProd_eq, pmPow_cast] at hl hr
  rw [List.prod_append]
  constructor
  · intro ht
    rw [mul_comm, pow_mul]
    exact hl.1 ht
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with h | h
    · rw [mul_comm, Nat.mul_div_assoc _ h, pow_mul]
      exact hl.2 q hq h
    · rw [Nat.mul_div_assoc _ h, pow_mul]
      exact hr.2 q hq h

private theorem pmTree_ok {N d a n : ℕ} {full : Bool} {f : List ℕ}
    (hf : ∀ p ∈ f, p.Prime) (hc : pmTree N d a n full f = true) : pmCert N a full f := by
  induction d generalizing f a n full with
  | zero => exact pmLeaf_ok hf hc
  | succ d ih =>
    let cut := Nat.div n 2
    let l := f.take cut
    let r := f.drop cut
    change (if cut == 0 then pmLeaf N a full f else
        pmTree N d (pmPow a (pmProd r) N) cut full l &&
        pmTree N d (pmPow a (pmProd l) N) (Nat.sub n cut) false r) = true at hc
    split at hc
    · exact pmLeaf_ok hf hc
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
    have he : l ++ r = f := List.take_append_drop cut f
    rw [← he] at hf ⊢
    exact pmMerge_ok (ih (fun p h => hf p (List.mem_append_left r h)) hl)
      (ih (fun p h => hf p (List.mem_append_right l h)) hr)

private theorem pmLucas_ok {M g : ℕ} {f : List ℕ} (hp : f.prod = M)
    (hf : ∀ q ∈ f, q.Prime) (hc : pmLucas M g f = true) : (M+1).Prime := by
  subst M
  have ht := pmTree_ok hf hc
  apply lucas_primality (f.prod+1) (g : ZMod (f.prod+1))
  · rw [Nat.add_sub_cancel]; exact ht.1 rfl
  · rw [Nat.add_sub_cancel]; exact ht.2
private def pmRow (n p d g : ℕ) : Bool :=
  let ps := pmPrimes p
  let fs := ps.filter fun q => d % q != 0
  let M := pmProd fs
  decide (2 ≤ n ∧ p ∈ ps ∧ ps.length = n ∧ d < 2*p ∧ d*M = pmProd ps) && pmLucas M g fs

private theorem pmRow_ok {n p d g : ℕ} (h : pmRow n p d g) : Good n := by
  let fs := (pmPrimes p).filter fun q => d % q != 0
  obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,member,len,sm,prod⟩ := of_decide_eq_true hc
  have hf : ∀ q ∈ fs, q.Prime := fun q hq => (pmPrimes_ok p).2.1 q (List.mem_filter.mp hq).1
  have eq : d * pmProd fs = pmProd (pmPrimes p) := prod
  rw [pmProd_eq (pmPrimes p),(pmPrimes_ok p).1] at eq
  exact witness hn (pmPrimes_nth member len) sm eq (pmLucas_ok (pmProd_eq fs).symm hf hl)

private def Through (m : ℕ) := ∀ n, 2 ≤ n → n ≤ m → Good n

private theorem pmNext {n : ℕ} (h : Through n) (p d g : ℕ) (c : pmRow (n+1) p d g) :
    Through (n+1) := by
  intro m hm up
  rcases up.eq_or_lt with rfl | lt
  · exact pmRow_ok c
  exact h m hm (by omega)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pm_prefix : Through 360 := by
  have h1 : Through 1 := by intro n hn le; omega
  have h2 : Through 2 := pmNext h1 3 1 3 (by decide +kernel)
  have h3 : Through 3 := pmNext h2 5 1 3 (by decide +kernel)
  have h4 : Through 4 := pmNext h3 7 1 2 (by decide +kernel)
  have h5 : Through 5 := pmNext h4 11 1 3 (by decide +kernel)
  have h6 : Through 6 := pmNext h5 13 5 3 (by decide +kernel)
  have h7 : Through 7 := pmNext h6 17 5 5 (by decide +kernel)
  have h8 : Through 8 := pmNext h7 19 3 14 (by decide +kernel)
  have h9 : Through 9 := pmNext h8 23 13 15 (by decide +kernel)
  have h10 : Through 10 := pmNext h9 29 3 2 (by decide +kernel)
  have h11 : Through 11 := pmNext h10 31 1 34 (by decide +kernel)
  have h12 : Through 12 := pmNext h11 37 7 12 (by decide +kernel)
  have h13 : Through 13 := pmNext h12 41 11 12 (by decide +kernel)
  have h14 : Through 14 := pmNext h13 43 23 2 (by decide +kernel)
  have h15 : Through 15 := pmNext h14 47 7 6 (by decide +kernel)
  have h16 : Through 16 := pmNext h15 53 7 3 (by decide +kernel)
  have h17 : Through 17 := pmNext h16 59 13 7 (by decide +kernel)
  have h18 : Through 18 := pmNext h17 61 17 14 (by decide +kernel)
  have h19 : Through 19 := pmNext h18 67 21 2 (by decide +kernel)
  have h20 : Through 20 := pmNext h19 71 23 3 (by decide +kernel)
  have h21 : Through 21 := pmNext h20 73 47 7 (by decide +kernel)
  have h22 : Through 22 := pmNext h21 79 29 26 (by decide +kernel)
  have h23 : Through 23 := pmNext h22 83 5 6 (by decide +kernel)
  have h24 : Through 24 := pmNext h23 89 55 26 (by decide +kernel)
  have h25 : Through 25 := pmNext h24 97 85 5 (by decide +kernel)
  have h26 : Through 26 := pmNext h25 101 31 10 (by decide +kernel)
  have h27 : Through 27 := pmNext h26 103 21 19 (by decide +kernel)
  have h28 : Through 28 := pmNext h27 107 31 10 (by decide +kernel)
  have h29 : Through 29 := pmNext h28 109 11 7 (by decide +kernel)
  have h30 : Through 30 := pmNext h29 113 21 11 (by decide +kernel)
  have h31 : Through 31 := pmNext h30 127 23 3 (by decide +kernel)
  have h32 : Through 32 := pmNext h31 131 5 3 (by decide +kernel)
  have h33 : Through 33 := pmNext h32 137 57 11 (by decide +kernel)
  have h34 : Through 34 := pmNext h33 139 21 2 (by decide +kernel)
  have h35 : Through 35 := pmNext h34 149 97 2 (by decide +kernel)
  have h36 : Through 36 := pmNext h35 151 67 7 (by decide +kernel)
  have h37 : Through 37 := pmNext h36 157 11 2 (by decide +kernel)
  have h38 : Through 38 := pmNext h37 163 7 3 (by decide +kernel)
  have h39 : Through 39 := pmNext h38 167 41 7 (by decide +kernel)
  have h40 : Through 40 := pmNext h39 173 43 55 (by decide +kernel)
  have h41 : Through 41 := pmNext h40 179 29 3 (by decide +kernel)
  have h42 : Through 42 := pmNext h41 181 39 7 (by decide +kernel)
  have h43 : Through 43 := pmNext h42 191 11 28 (by decide +kernel)
  have h44 : Through 44 := pmNext h43 193 15 7 (by decide +kernel)
  have h45 : Through 45 := pmNext h44 197 89 7 (by decide +kernel)
  have h46 : Through 46 := pmNext h45 199 21 11 (by decide +kernel)
  have h47 : Through 47 := pmNext h46 211 11 15 (by decide +kernel)
  have h48 : Through 48 := pmNext h47 223 83 3 (by decide +kernel)
  have h49 : Through 49 := pmNext h48 227 47 2 (by decide +kernel)
  have h50 : Through 50 := pmNext h49 229 43 10 (by decide +kernel)
  have h51 : Through 51 := pmNext h50 233 85 3 (by decide +kernel)
  have h52 : Through 52 := pmNext h51 239 85 2 (by decide +kernel)
  have h53 : Through 53 := pmNext h52 241 17 10 (by decide +kernel)
  have h54 : Through 54 := pmNext h53 251 17 11 (by decide +kernel)
  have h55 : Through 55 := pmNext h54 257 11 7 (by decide +kernel)
  have h56 : Through 56 := pmNext h55 263 127 3 (by decide +kernel)
  have h57 : Through 57 := pmNext h56 269 177 2 (by decide +kernel)
  have h58 : Through 58 := pmNext h57 271 167 3 (by decide +kernel)
  have h59 : Through 59 := pmNext h58 277 15 2 (by decide +kernel)
  have h60 : Through 60 := pmNext h59 281 23 2 (by decide +kernel)
  have h61 : Through 61 := pmNext h60 283 21 7 (by decide +kernel)
  have h62 : Through 62 := pmNext h61 293 17 3 (by decide +kernel)
  have h63 : Through 63 := pmNext h62 307 67 2 (by decide +kernel)
  have h64 : Through 64 := pmNext h63 311 149 11 (by decide +kernel)
  have h65 : Through 65 := pmNext h64 313 113 43 (by decide +kernel)
  have h66 : Through 66 := pmNext h65 317 15 7 (by decide +kernel)
  have h67 : Through 67 := pmNext h66 331 131 3 (by decide +kernel)
  have h68 : Through 68 := pmNext h67 337 47 18 (by decide +kernel)
  have h69 : Through 69 := pmNext h68 347 61 15 (by decide +kernel)
  have h70 : Through 70 := pmNext h69 349 95 3 (by decide +kernel)
  have h71 : Through 71 := pmNext h70 353 53 15 (by decide +kernel)
  have h72 : Through 72 := pmNext h71 359 115 2 (by decide +kernel)
  have h73 : Through 73 := pmNext h72 367 31 11 (by decide +kernel)
  have h74 : Through 74 := pmNext h73 373 79 44 (by decide +kernel)
  have h75 : Through 75 := pmNext h74 379 1 19 (by decide +kernel)
  have h76 : Through 76 := pmNext h75 383 163 7 (by decide +kernel)
  have h77 : Through 77 := pmNext h76 389 11 24 (by decide +kernel)
  have h78 : Through 78 := pmNext h77 397 113 3 (by decide +kernel)
  have h79 : Through 79 := pmNext h78 401 555 7 (by decide +kernel)
  have h80 : Through 80 := pmNext h79 409 23 3 (by decide +kernel)
  have h81 : Through 81 := pmNext h80 419 161 12 (by decide +kernel)
  have h82 : Through 82 := pmNext h81 421 37 7 (by decide +kernel)
  have h83 : Through 83 := pmNext h82 431 107 12 (by decide +kernel)
  have h84 : Through 84 := pmNext h83 433 73 3 (by decide +kernel)
  have h85 : Through 85 := pmNext h84 439 29 43 (by decide +kernel)
  have h86 : Through 86 := pmNext h85 443 191 12 (by decide +kernel)
  have h87 : Through 87 := pmNext h86 449 51 7 (by decide +kernel)
  have h88 : Through 88 := pmNext h87 457 31 6 (by decide +kernel)
  have h89 : Through 89 := pmNext h88 461 145 3 (by decide +kernel)
  have h90 : Through 90 := pmNext h89 463 167 12 (by decide +kernel)
  have h91 : Through 91 := pmNext h90 467 61 2 (by decide +kernel)
  have h92 : Through 92 := pmNext h91 479 367 3 (by decide +kernel)
  have h93 : Through 93 := pmNext h92 487 3 7 (by decide +kernel)
  have h94 : Through 94 := pmNext h93 491 131 31 (by decide +kernel)
  have h95 : Through 95 := pmNext h94 499 5 12 (by decide +kernel)
  have h96 : Through 96 := pmNext h95 503 199 7 (by decide +kernel)
  have h97 : Through 97 := pmNext h96 509 7 12 (by decide +kernel)
  have h98 : Through 98 := pmNext h97 521 67 3 (by decide +kernel)
  have h99 : Through 99 := pmNext h98 523 499 6 (by decide +kernel)
  have h100 : Through 100 := pmNext h99 541 101 12 (by decide +kernel)
  have h101 : Through 101 := pmNext h100 547 23 10 (by decide +kernel)
  have h102 : Through 102 := pmNext h101 557 163 15 (by decide +kernel)
  have h103 : Through 103 := pmNext h102 563 165 15 (by decide +kernel)
  have h104 : Through 104 := pmNext h103 569 101 2 (by decide +kernel)
  have h105 : Through 105 := pmNext h104 571 23 12 (by decide +kernel)
  have h106 : Through 106 := pmNext h105 577 61 14 (by decide +kernel)
  have h107 : Through 107 := pmNext h106 587 129 7 (by decide +kernel)
  have h108 : Through 108 := pmNext h107 593 17 10 (by decide +kernel)
  have h109 : Through 109 := pmNext h108 599 83 7 (by decide +kernel)
  have h110 : Through 110 := pmNext h109 601 131 2 (by decide +kernel)
  have h111 : Through 111 := pmNext h110 607 157 10 (by decide +kernel)
  have h112 : Through 112 := pmNext h111 613 229 7 (by decide +kernel)
  have h113 : Through 113 := pmNext h112 617 149 2 (by decide +kernel)
  have h114 : Through 114 := pmNext h113 619 193 7 (by decide +kernel)
  have h115 : Through 115 := pmNext h114 631 347 22 (by decide +kernel)
  have h116 : Through 116 := pmNext h115 641 723 11 (by decide +kernel)
  have h117 : Through 117 := pmNext h116 643 163 26 (by decide +kernel)
  have h118 : Through 118 := pmNext h117 647 35 3 (by decide +kernel)
  have h119 : Through 119 := pmNext h118 653 1003 7 (by decide +kernel)
  have h120 : Through 120 := pmNext h119 659 51 11 (by decide +kernel)
  have h121 : Through 121 := pmNext h120 661 107 2 (by decide +kernel)
  have h122 : Through 122 := pmNext h121 673 103 12 (by decide +kernel)
  have h123 : Through 123 := pmNext h122 677 97 11 (by decide +kernel)
  have h124 : Through 124 := pmNext h123 683 213 2 (by decide +kernel)
  have h125 : Through 125 := pmNext h124 691 47 43 (by decide +kernel)
  have h126 : Through 126 := pmNext h125 701 37 6 (by decide +kernel)
  have h127 : Through 127 := pmNext h126 709 41 7 (by decide +kernel)
  have h128 : Through 128 := pmNext h127 719 41 23 (by decide +kernel)
  have h129 : Through 129 := pmNext h128 727 55 18 (by decide +kernel)
  have h130 : Through 130 := pmNext h129 733 473 7 (by decide +kernel)
  have h131 : Through 131 := pmNext h130 739 15 7 (by decide +kernel)
  have h132 : Through 132 := pmNext h131 743 893 11 (by decide +kernel)
  have h133 : Through 133 := pmNext h132 751 223 7 (by decide +kernel)
  have h134 : Through 134 := pmNext h133 757 85 2 (by decide +kernel)
  have h135 : Through 135 := pmNext h134 761 7 14 (by decide +kernel)
  have h136 : Through 136 := pmNext h135 769 271 47 (by decide +kernel)
  have h137 : Through 137 := pmNext h136 773 13 34 (by decide +kernel)
  have h138 : Through 138 := pmNext h137 787 559 26 (by decide +kernel)
  have h139 : Through 139 := pmNext h138 797 79 43 (by decide +kernel)
  have h140 : Through 140 := pmNext h139 809 39 2 (by decide +kernel)
  have h141 : Through 141 := pmNext h140 811 209 31 (by decide +kernel)
  have h142 : Through 142 := pmNext h141 821 11 28 (by decide +kernel)
  have h143 : Through 143 := pmNext h142 823 127 2 (by decide +kernel)
  have h144 : Through 144 := pmNext h143 827 183 33 (by decide +kernel)
  have h145 : Through 145 := pmNext h144 829 155 3 (by decide +kernel)
  have h146 : Through 146 := pmNext h145 839 627 6 (by decide +kernel)
  have h147 : Through 147 := pmNext h146 853 581 3 (by decide +kernel)
  have h148 : Through 148 := pmNext h147 857 53 7 (by decide +kernel)
  have h149 : Through 149 := pmNext h148 859 191 38 (by decide +kernel)
  have h150 : Through 150 := pmNext h149 863 609 19 (by decide +kernel)
  have h151 : Through 151 := pmNext h150 877 571 12 (by decide +kernel)
  have h152 : Through 152 := pmNext h151 881 39 10 (by decide +kernel)
  have h153 : Through 153 := pmNext h152 883 755 7 (by decide +kernel)
  have h154 : Through 154 := pmNext h153 887 339 10 (by decide +kernel)
  have h155 : Through 155 := pmNext h154 907 149 31 (by decide +kernel)
  have h156 : Through 156 := pmNext h155 911 77 42 (by decide +kernel)
  have h157 : Through 157 := pmNext h156 919 77 23 (by decide +kernel)
  have h158 : Through 158 := pmNext h157 929 681 35 (by decide +kernel)
  have h159 : Through 159 := pmNext h158 937 59 35 (by decide +kernel)
  have h160 : Through 160 := pmNext h159 941 545 5 (by decide +kernel)
  have h161 : Through 161 := pmNext h160 947 43 12 (by decide +kernel)
  have h162 : Through 162 := pmNext h161 953 431 11 (by decide +kernel)
  have h163 : Through 163 := pmNext h162 967 323 3 (by decide +kernel)
  have h164 : Through 164 := pmNext h163 971 51 10 (by decide +kernel)
  have h165 : Through 165 := pmNext h164 977 203 15 (by decide +kernel)
  have h166 : Through 166 := pmNext h165 983 141 7 (by decide +kernel)
  have h167 : Through 167 := pmNext h166 991 277 24 (by decide +kernel)
  have h168 : Through 168 := pmNext h167 997 263 2 (by decide +kernel)
  have h169 : Through 169 := pmNext h168 1009 67 15 (by decide +kernel)
  have h170 : Through 170 := pmNext h169 1013 469 12 (by decide +kernel)
  have h171 : Through 171 := pmNext h170 1019 1 2 (by decide +kernel)
  have h172 : Through 172 := pmNext h171 1021 1 7 (by decide +kernel)
  have h173 : Through 173 := pmNext h172 1031 79 28 (by decide +kernel)
  have h174 : Through 174 := pmNext h173 1033 73 14 (by decide +kernel)
  have h175 : Through 175 := pmNext h174 1039 145 10 (by decide +kernel)
  have h176 : Through 176 := pmNext h175 1049 5 18 (by decide +kernel)
  have h177 : Through 177 := pmNext h176 1051 87 6 (by decide +kernel)
  have h178 : Through 178 := pmNext h177 1061 317 7 (by decide +kernel)
  have h179 : Through 179 := pmNext h178 1063 3 11 (by decide +kernel)
  have h180 : Through 180 := pmNext h179 1069 35 11 (by decide +kernel)
  have h181 : Through 181 := pmNext h180 1087 179 2 (by decide +kernel)
  have h182 : Through 182 := pmNext h181 1091 19 12 (by decide +kernel)
  have h183 : Through 183 := pmNext h182 1093 155 7 (by decide +kernel)
  have h184 : Through 184 := pmNext h183 1097 433 19 (by decide +kernel)
  have h185 : Through 185 := pmNext h184 1103 555 6 (by decide +kernel)
  have h186 : Through 186 := pmNext h185 1109 59 12 (by decide +kernel)
  have h187 : Through 187 := pmNext h186 1117 215 7 (by decide +kernel)
  have h188 : Through 188 := pmNext h187 1123 3 7 (by decide +kernel)
  have h189 : Through 189 := pmNext h188 1129 41 11 (by decide +kernel)
  have h190 : Through 190 := pmNext h189 1151 643 23 (by decide +kernel)
  have h191 : Through 191 := pmNext h190 1153 217 12 (by decide +kernel)
  have h192 : Through 192 := pmNext h191 1163 509 11 (by decide +kernel)
  have h193 : Through 193 := pmNext h192 1171 185 11 (by decide +kernel)
  have h194 : Through 194 := pmNext h193 1181 589 14 (by decide +kernel)
  have h195 : Through 195 := pmNext h194 1187 503 24 (by decide +kernel)
  have h196 : Through 196 := pmNext h195 1193 213 2 (by decide +kernel)
  have h197 : Through 197 := pmNext h196 1201 167 6 (by decide +kernel)
  have h198 : Through 198 := pmNext h197 1213 143 3 (by decide +kernel)
  have h199 : Through 199 := pmNext h198 1217 611 7 (by decide +kernel)
  have h200 : Through 200 := pmNext h199 1223 77 3 (by decide +kernel)
  have h201 : Through 201 := pmNext h200 1229 155 23 (by decide +kernel)
  have h202 : Through 202 := pmNext h201 1231 91 22 (by decide +kernel)
  have h203 : Through 203 := pmNext h202 1237 191 7 (by decide +kernel)
  have h204 : Through 204 := pmNext h203 1249 211 6 (by decide +kernel)
  have h205 : Through 205 := pmNext h204 1259 31 2 (by decide +kernel)
  have h206 : Through 206 := pmNext h205 1277 89 19 (by decide +kernel)
  have h207 : Through 207 := pmNext h206 1279 523 35 (by decide +kernel)
  have h208 : Through 208 := pmNext h207 1283 185 10 (by decide +kernel)
  have h209 : Through 209 := pmNext h208 1289 669 14 (by decide +kernel)
  have h210 : Through 210 := pmNext h209 1291 329 2 (by decide +kernel)
  have h211 : Through 211 := pmNext h210 1297 131 55 (by decide +kernel)
  have h212 : Through 212 := pmNext h211 1301 241 15 (by decide +kernel)
  have h213 : Through 213 := pmNext h212 1303 213 21 (by decide +kernel)
  have h214 : Through 214 := pmNext h213 1307 571 30 (by decide +kernel)
  have h215 : Through 215 := pmNext h214 1319 299 2 (by decide +kernel)
  have h216 : Through 216 := pmNext h215 1321 287 18 (by decide +kernel)
  have h217 : Through 217 := pmNext h216 1327 299 11 (by decide +kernel)
  have h218 : Through 218 := pmNext h217 1361 13 2 (by decide +kernel)
  have h219 : Through 219 := pmNext h218 1367 293 6 (by decide +kernel)
  have h220 : Through 220 := pmNext h219 1373 55 7 (by decide +kernel)
  have h221 : Through 221 := pmNext h220 1381 379 7 (by decide +kernel)
  have h222 : Through 222 := pmNext h221 1399 219 21 (by decide +kernel)
  have h223 : Through 223 := pmNext h222 1409 231 7 (by decide +kernel)
  have h224 : Through 224 := pmNext h223 1423 241 30 (by decide +kernel)
  have h225 : Through 225 := pmNext h224 1427 347 24 (by decide +kernel)
  have h226 : Through 226 := pmNext h225 1429 449 11 (by decide +kernel)
  have h227 : Through 227 := pmNext h226 1433 107 24 (by decide +kernel)
  have h228 : Through 228 := pmNext h227 1439 19 12 (by decide +kernel)
  have h229 : Through 229 := pmNext h228 1447 83 24 (by decide +kernel)
  have h230 : Through 230 := pmNext h229 1451 123 19 (by decide +kernel)
  have h231 : Through 231 := pmNext h230 1453 451 39 (by decide +kernel)
  have h232 : Through 232 := pmNext h231 1459 123 7 (by decide +kernel)
  have h233 : Through 233 := pmNext h232 1471 393 28 (by decide +kernel)
  have h234 : Through 234 := pmNext h233 1481 57 22 (by decide +kernel)
  have h235 : Through 235 := pmNext h234 1483 579 7 (by decide +kernel)
  have h236 : Through 236 := pmNext h235 1487 241 23 (by decide +kernel)
  have h237 : Through 237 := pmNext h236 1489 79 3 (by decide +kernel)
  have h238 : Through 238 := pmNext h237 1493 2701 14 (by decide +kernel)
  have h239 : Through 239 := pmNext h238 1499 109 12 (by decide +kernel)
  have h240 : Through 240 := pmNext h239 1511 43 28 (by decide +kernel)
  have h241 : Through 241 := pmNext h240 1523 497 14 (by decide +kernel)
  have h242 : Through 242 := pmNext h241 1531 29 11 (by decide +kernel)
  have h243 : Through 243 := pmNext h242 1543 791 3 (by decide +kernel)
  have h244 : Through 244 := pmNext h243 1549 307 12 (by decide +kernel)
  have h245 : Through 245 := pmNext h244 1553 259 12 (by decide +kernel)
  have h246 : Through 246 := pmNext h245 1559 209 6 (by decide +kernel)
  have h247 : Through 247 := pmNext h246 1567 311 6 (by decide +kernel)
  have h248 : Through 248 := pmNext h247 1571 383 12 (by decide +kernel)
  have h249 : Through 249 := pmNext h248 1579 1229 43 (by decide +kernel)
  have h250 : Through 250 := pmNext h249 1583 497 19 (by decide +kernel)
  have h251 : Through 251 := pmNext h250 1597 13 3 (by decide +kernel)
  have h252 : Through 252 := pmNext h251 1601 35 19 (by decide +kernel)
  have h253 : Through 253 := pmNext h252 1607 319 6 (by decide +kernel)
  have h254 : Through 254 := pmNext h253 1609 339 19 (by decide +kernel)
  have h255 : Through 255 := pmNext h254 1613 211 24 (by decide +kernel)
  have h256 : Through 256 := pmNext h255 1619 523 35 (by decide +kernel)
  have h257 : Through 257 := pmNext h256 1621 317 14 (by decide +kernel)
  have h258 : Through 258 := pmNext h257 1627 257 3 (by decide +kernel)
  have h259 : Through 259 := pmNext h258 1637 373 3 (by decide +kernel)
  have h260 : Through 260 := pmNext h259 1657 813 21 (by decide +kernel)
  have h261 : Through 261 := pmNext h260 1663 85 3 (by decide +kernel)
  have h262 : Through 262 := pmNext h261 1667 95 5 (by decide +kernel)
  have h263 : Through 263 := pmNext h262 1669 335 51 (by decide +kernel)
  have h264 : Through 264 := pmNext h263 1693 683 22 (by decide +kernel)
  have h265 : Through 265 := pmNext h264 1697 95 3 (by decide +kernel)
  have h266 : Through 266 := pmNext h265 1699 41 3 (by decide +kernel)
  have h267 : Through 267 := pmNext h266 1709 731 10 (by decide +kernel)
  have h268 : Through 268 := pmNext h267 1721 193 12 (by decide +kernel)
  have h269 : Through 269 := pmNext h268 1723 113 66 (by decide +kernel)
  have h270 : Through 270 := pmNext h269 1733 65 3 (by decide +kernel)
  have h271 : Through 271 := pmNext h270 1741 31 38 (by decide +kernel)
  have h272 : Through 272 := pmNext h271 1747 571 2 (by decide +kernel)
  have h273 : Through 273 := pmNext h272 1753 751 34 (by decide +kernel)
  have h274 : Through 274 := pmNext h273 1759 853 12 (by decide +kernel)
  have h275 : Through 275 := pmNext h274 1777 79 6 (by decide +kernel)
  have h276 : Through 276 := pmNext h275 1783 631 11 (by decide +kernel)
  have h277 : Through 277 := pmNext h276 1787 7 3 (by decide +kernel)
  have h278 : Through 278 := pmNext h277 1789 521 2 (by decide +kernel)
  have h279 : Through 279 := pmNext h278 1801 901 11 (by decide +kernel)
  have h280 : Through 280 := pmNext h279 1811 371 15 (by decide +kernel)
  have h281 : Through 281 := pmNext h280 1823 143 19 (by decide +kernel)
  have h282 : Through 282 := pmNext h281 1831 41 15 (by decide +kernel)
  have h283 : Through 283 := pmNext h282 1847 355 12 (by decide +kernel)
  have h284 : Through 284 := pmNext h283 1861 367 3 (by decide +kernel)
  have h285 : Through 285 := pmNext h284 1867 2653 35 (by decide +kernel)
  have h286 : Through 286 := pmNext h285 1871 97 7 (by decide +kernel)
  have h287 : Through 287 := pmNext h286 1873 299 6 (by decide +kernel)
  have h288 : Through 288 := pmNext h287 1877 33 2 (by decide +kernel)
  have h289 : Through 289 := pmNext h288 1879 493 14 (by decide +kernel)
  have h290 : Through 290 := pmNext h289 1889 47 7 (by decide +kernel)
  have h291 : Through 291 := pmNext h290 1901 1439 23 (by decide +kernel)
  have h292 : Through 292 := pmNext h291 1907 57 2 (by decide +kernel)
  have h293 : Through 293 := pmNext h292 1913 367 28 (by decide +kernel)
  have h294 : Through 294 := pmNext h293 1931 651 7 (by decide +kernel)
  have h295 : Through 295 := pmNext h294 1933 291 7 (by decide +kernel)
  have h296 : Through 296 := pmNext h295 1949 109 23 (by decide +kernel)
  have h297 : Through 297 := pmNext h296 1951 259 11 (by decide +kernel)
  have h298 : Through 298 := pmNext h297 1973 237 10 (by decide +kernel)
  have h299 : Through 299 := pmNext h298 1979 149 6 (by decide +kernel)
  have h300 : Through 300 := pmNext h299 1987 7 3 (by decide +kernel)
  have h301 : Through 301 := pmNext h300 1993 241 2 (by decide +kernel)
  have h302 : Through 302 := pmNext h301 1997 1685 3 (by decide +kernel)
  have h303 : Through 303 := pmNext h302 1999 577 3 (by decide +kernel)
  have h304 : Through 304 := pmNext h303 2003 151 14 (by decide +kernel)
  have h305 : Through 305 := pmNext h304 2011 71 11 (by decide +kernel)
  have h306 : Through 306 := pmNext h305 2017 619 2 (by decide +kernel)
  have h307 : Through 307 := pmNext h306 2027 381 11 (by decide +kernel)
  have h308 : Through 308 := pmNext h307 2029 579 7 (by decide +kernel)
  have h309 : Through 309 := pmNext h308 2039 193 7 (by decide +kernel)
  have h310 : Through 310 := pmNext h309 2053 241 11 (by decide +kernel)
  have h311 : Through 311 := pmNext h310 2063 139 28 (by decide +kernel)
  have h312 : Through 312 := pmNext h311 2069 707 11 (by decide +kernel)
  have h313 : Through 313 := pmNext h312 2081 217 11 (by decide +kernel)
  have h314 : Through 314 := pmNext h313 2083 467 23 (by decide +kernel)
  have h315 : Through 315 := pmNext h314 2087 295 12 (by decide +kernel)
  have h316 : Through 316 := pmNext h315 2089 1009 7 (by decide +kernel)
  have h317 : Through 317 := pmNext h316 2099 1339 2 (by decide +kernel)
  have h318 : Through 318 := pmNext h317 2111 105 2 (by decide +kernel)
  have h319 : Through 319 := pmNext h318 2113 195 19 (by decide +kernel)
  have h320 : Through 320 := pmNext h319 2129 133 10 (by decide +kernel)
  have h321 : Through 321 := pmNext h320 2131 163 3 (by decide +kernel)
  have h322 : Through 322 := pmNext h321 2137 317 23 (by decide +kernel)
  have h323 : Through 323 := pmNext h322 2141 301 60 (by decide +kernel)
  have h324 : Through 324 := pmNext h323 2143 421 2 (by decide +kernel)
  have h325 : Through 325 := pmNext h324 2153 473 2 (by decide +kernel)
  have h326 : Through 326 := pmNext h325 2161 203 6 (by decide +kernel)
  have h327 : Through 327 := pmNext h326 2179 831 7 (by decide +kernel)
  have h328 : Through 328 := pmNext h327 2203 41 28 (by decide +kernel)
  have h329 : Through 329 := pmNext h328 2207 1041 28 (by decide +kernel)
  have h330 : Through 330 := pmNext h329 2213 155 34 (by decide +kernel)
  have h331 : Through 331 := pmNext h330 2221 317 7 (by decide +kernel)
  have h332 : Through 332 := pmNext h331 2237 809 11 (by decide +kernel)
  have h333 : Through 333 := pmNext h332 2239 145 2 (by decide +kernel)
  have h334 : Through 334 := pmNext h333 2243 667 35 (by decide +kernel)
  have h335 : Through 335 := pmNext h334 2251 219 19 (by decide +kernel)
  have h336 : Through 336 := pmNext h335 2267 469 12 (by decide +kernel)
  have h337 : Through 337 := pmNext h336 2269 61 3 (by decide +kernel)
  have h338 : Through 338 := pmNext h337 2273 221 3 (by decide +kernel)
  have h339 : Through 339 := pmNext h338 2281 313 3 (by decide +kernel)
  have h340 : Through 340 := pmNext h339 2287 745 26 (by decide +kernel)
  have h341 : Through 341 := pmNext h340 2293 111 14 (by decide +kernel)
  have h342 : Through 342 := pmNext h341 2297 313 3 (by decide +kernel)
  have h343 : Through 343 := pmNext h342 2309 431 6 (by decide +kernel)
  have h344 : Through 344 := pmNext h343 2311 155 26 (by decide +kernel)
  have h345 : Through 345 := pmNext h344 2333 661 3 (by decide +kernel)
  have h346 : Through 346 := pmNext h345 2339 449 7 (by decide +kernel)
  have h347 : Through 347 := pmNext h346 2341 163 23 (by decide +kernel)
  have h348 : Through 348 := pmNext h347 2347 1003 7 (by decide +kernel)
  have h349 : Through 349 := pmNext h348 2351 709 3 (by decide +kernel)
  have h350 : Through 350 := pmNext h349 2357 349 2 (by decide +kernel)
  have h351 : Through 351 := pmNext h350 2371 253 15 (by decide +kernel)
  have h352 : Through 352 := pmNext h351 2377 155 3 (by decide +kernel)
  have h353 : Through 353 := pmNext h352 2381 163 3 (by decide +kernel)
  have h354 : Through 354 := pmNext h353 2383 667 3 (by decide +kernel)
  have h355 : Through 355 := pmNext h354 2389 19 3 (by decide +kernel)
  have h356 : Through 356 := pmNext h355 2393 1019 3 (by decide +kernel)
  have h357 : Through 357 := pmNext h356 2399 97 3 (by decide +kernel)
  have h358 : Through 358 := pmNext h357 2411 187 6 (by decide +kernel)
  have h359 : Through 359 := pmNext h358 2417 671 3 (by decide +kernel)
  have h360 : Through 360 := pmNext h359 2423 97 39 (by decide +kernel)
  exact h360


/-- A Laplace bound at the prescribed translations p#, using only the
    small sieve up to the cube root of p#+1. -/
def H1 : Prop := ∀ u : ℕ, ∑ p ∈ shell u, (7/16:ℝ)^#(live p) < 1/2

/-- Positive discrepancies of weighted k-fold prime-pair counts compared
    with independent thinning at retention 13/31. Order zero cancels. -/
def H2 : Prop := ∀ u K : ℕ,
  ∑ k ∈ range K, max (pairMoment u k - sieveMoment u k) 0 ≤ (1:ℝ)/2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365021.main := by
  intro h₁ h₂ n hn
  change Good n
  rcases le_or_gt n 360 with le|gt
  · exact pm_prefix n hn le
  let p := Nat.nth Nat.Prime (n-1)
  have pp : p.Prime := Nat.prime_nth_prime _
  have b : Nat.nth Nat.Prime (360-1) = 2423 :=
    pmPrimes_nth (p := 2423) (n := 360) (by decide +kernel) (by decide +kernel)
  have hp : 2423 < p := by
    rw [← b]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 360-1 < n-1 by omega)
  let u := Nat.log 2 p
  have mem : p ∈ shell u := mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Nat.pow_log_le_self 2 pp.ne_zero,Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩,hp,pp⟩
  by_contra bad
  have h := (pm_obstruction hn rfl mem bad).trans (pm_block u _)
  linarith only [h,h₁ u,h₂ u (#(live p)+1)]

end OMA.R_oeis_a365021_R1
