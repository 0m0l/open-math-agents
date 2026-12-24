import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1

-- Reduction Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H1.R2 of step Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R2

/-
For a fixed positive n, a solution of k σ(k) = n is determined by v₂(k) and
the vector U(p) of total valuations flowing from odd q < p with v_q(k) ≥ 2.
Indeed, at the largest prime of disagreement the larger sources cancel,
the diagonal is zero, and the smaller odd singletons contribute nothing.
The two counts below see only support and excess, respectively.
For example n = 196560 has solutions 315 and 351 with the same v₂;
σ(3²) = 13 and σ(3³) = 40 give different upward supports.
-/
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma BigOperators Classical

lemma off_support {k p : ℕ} (hp : p ∉ k.primeFactors) : k.factorization p = 0 := by
  simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp

lemma local_zero {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (σ 1 (p^i)).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero]
  have hd : p ∣ ∑ j ∈ range i, p^(j+1) :=
    Finset.dvd_sum fun j _ => by rw [pow_succ]; exact dvd_mul_left _ _
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)

lemma no_single_ascent {q p i : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (h2 : q ≠ 2) (hi : i ≤ 1) : (σ 1 (q^i)).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [sigma_one_apply_prime_pow hq]
  interval_cases i
  · simpa using hp.not_dvd_one
  · have hq' := hq.eq_two_or_odd.resolve_left h2
    have hp' := hp.eq_two_or_odd
    have hq2 := hq.two_le
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < 1 + q) h
    omega

lemma balance {n k : ℕ} (hn : n ≠ 0) (hk : k * σ 1 k = n) (p : ℕ) :
    k.factorization p +
      (∑ q ∈ n.primeFactors, (σ 1 (q ^ k.factorization q)).factorization p) =
      n.factorization p := by
  have hd : k ∣ n := hk ▸ dvd_mul_right _ _
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (hk.symm ▸ hn : k * σ 1 k ≠ 0)
  have hs : σ 1 k ≠ 0 := right_ne_zero_of_mul (hk.symm ▸ hn : k * σ 1 k ≠ 0)
  have prod : σ 1 k = ∏ q ∈ n.primeFactors, σ 1 (q ^ k.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hk0, Finsupp.prod,
      Nat.support_factorization]
    refine Finset.prod_subset (Nat.primeFactors_mono hd hn) ?_
    intro q _ hq
    rw [off_support hq, pow_zero, isMultiplicative_sigma.map_one]
  have h := congrArg (fun m : ℕ => m.factorization p) hk
  change (k * σ 1 k).factorization p = _ at h
  rw [Nat.factorization_mul hk0 hs, Finsupp.add_apply] at h
  rw [prod] at hs h
  rw [Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp hs)] at h
  exact h

lemma two_budget {n : ℕ} (hn : n ≠ 0) (hl : 3 ≤ Real.log n) :
    ((n.factorization 2 : ℝ) + 1) ≤ (Real.log n)^2 := by
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr
    (le_refl (n.factorization 2))
  have hpow : (2:ℝ) ^ n.factorization 2 ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.factorization 2))
    (sub_nonneg.mpr Real.log_two_gt_d9.le)]

lemma recover {n k l : ℕ} (hn : n ≠ 0) (hk : k * σ 1 k = n) (hl : l * σ 1 l = n)
    (htwo : k.factorization 2 = l.factorization 2)
    (hu : ∀ p : ℕ, (∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < k.factorization q,
          (σ 1 (q ^ k.factorization q)).factorization p) =
        (∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < l.factorization q,
          (σ 1 (q ^ l.factorization q)).factorization p)) : k = l := by
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (hk.symm ▸ hn : k * σ 1 k ≠ 0)
  have hl0 : l ≠ 0 := left_ne_zero_of_mul (hl.symm ▸ hn : l * σ 1 l ≠ 0)
  have dk : k ∣ n := hk ▸ dvd_mul_right _ _
  have dl : l ∣ n := hl ▸ dvd_mul_right _ _
  apply Nat.eq_of_factorization_eq hk0 hl0
  intro r
  by_contra hne
  have hr : r ∈ n.primeFactors := by
    by_contra h
    exact hne ((off_support (fun he => h (Nat.primeFactors_mono dk hn he))).trans
      (off_support (fun he => h (Nat.primeFactors_mono dl hn he))).symm)
  let D := n.primeFactors.filter fun p => k.factorization p ≠ l.factorization p
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image D (fun p => p)
    ⟨r,mem_filter.mpr ⟨hr,hne⟩⟩
  obtain ⟨hpP,hpne⟩ := mem_filter.mp hp
  have pp := (Nat.mem_primeFactors.mp hpP).1
  let A := fun q : ℕ => q < p ∧ q ≠ 2
  let V := fun x q : ℕ => (σ 1 (q ^ x.factorization q)).factorization p
  have trimmed (x : ℕ) : (∑ q ∈ n.primeFactors with A q, V x q) =
      ∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < x.factorization q, V x q := by
    symm
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨h,a,b,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h,a,b⟩
    · intro q hq h
      obtain ⟨hP,ha,hb⟩ := mem_filter.mp hq
      apply no_single_ascent pp (Nat.mem_primeFactors.mp hP).1 ha hb
      exact le_of_not_gt fun e => h (mem_filter.mpr ⟨hP,ha,hb,e⟩)
  have same : (∑ q ∈ n.primeFactors, V k q) = ∑ q ∈ n.primeFactors, V l q := by
    rw [← sum_filter_add_sum_filter_not _ A, ← sum_filter_add_sum_filter_not _ A (V l),
      trimmed, trimmed]
    refine congrArg₂ (· + ·) (hu p) (Finset.sum_congr rfl ?_)
    intro q hq
    obtain ⟨hP,ha⟩ := mem_filter.mp hq
    by_cases he : q = p
    · subst q
      exact (local_zero pp _).trans (local_zero pp _).symm
    have hv : k.factorization q = l.factorization q := by
      by_contra hdiff
      have hqp : q ≤ p := hmax q (mem_filter.mpr ⟨hP,hdiff⟩)
      exact ha ⟨lt_of_le_of_ne hqp he, fun h => hdiff (h.symm ▸ htwo)⟩
    simp only [V,hv]
  have bk := balance hn hk p
  change k.factorization p + (∑ q ∈ n.primeFactors, V k q) = _ at bk
  rw [same] at bk
  exact hpne (Nat.add_right_cancel (bk.trans (balance hn hl p).symm))

/-- Count possible supports of the odd, nonsingleton upward contributions. -/
def H1 : Prop := ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
    (((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
      (fun (k p : ℕ) => min 1 (∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < k.factorization q,
          (σ 1 (q ^ k.factorization q)).factorization p))).card : ℝ) ≤ (Real.log n)^a

/-- Count only multiplicities beyond the first hit. -/
def H2 : Prop := ∃ b : ℕ, ∀ᶠ n : ℕ in atTop,
    (((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
      (fun (k p : ℕ) => (∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < k.factorization q,
          (σ 1 (q ^ k.factorization q)).factorization p) - 1)).card : ℝ) ≤ (Real.log n)^b

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H1 := by
  classical
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨2 + (a + b), ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ha,hb,eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 3)]
    with n hA hB hn hlog
  let S := (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n)
  let U := fun (k p : ℕ) => ∑ q ∈ n.primeFactors with q < p ∧ q ≠ 2 ∧ 1 < k.factorization q,
          (σ 1 (q ^ k.factorization q)).factorization p
  let F := fun k p => min 1 (U k p)
  let G := fun k p => U k p - 1
  let T := range (n.factorization 2 + 1)
  change ((S.image F).card : ℝ) ≤ _ at hA
  change ((S.image G).card : ℝ) ≤ _ at hB
  have hT : (T.card : ℝ) ≤ (Real.log n)^2 := by
    simpa [T] using two_budget hn.ne' hlog
  have hcard : S.card ≤ (T ×ˢ (S.image F ×ˢ S.image G)).card := by
    apply Finset.card_le_card_of_injOn (fun (k : ℕ) => (k.factorization 2, F k, G k))
    · intro k hk
      have hd := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
      have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
      have hle := (Nat.factorization_le_iff_dvd hk0 hn.ne').mpr hd 2
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
        mem_product.mpr ⟨mem_image_of_mem F hk,mem_image_of_mem G hk⟩⟩
    · intro k hk l hl he
      obtain ⟨h2,hfg⟩ := Prod.mk.inj he
      obtain ⟨hf,hg⟩ := Prod.mk.inj hfg
      apply recover hn.ne' (mem_filter.mp hk).2.2 (mem_filter.mp hl).2.2 h2
      intro p
      have hf' : min 1 (U k p) = min 1 (U l p) := congrFun hf p
      have hg' : U k p - 1 = U l p - 1 := congrFun hg p
      change U k p = U l p
      omega
  rw [card_product,card_product] at hcard
  refine le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans hcard)) ?_
  rw [Nat.cast_mul,Nat.cast_mul,pow_add,pow_add]
  have hpos : 0 ≤ Real.log n := by linarith
  exact mul_le_mul hT (mul_le_mul hA hB (by positivity) (by positivity))
    (by positivity) (by positivity)

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R2
