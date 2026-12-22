import OMAReductions.R_Erdos886_erdos_886_R1_H2_R1

/-! Two improved factor thresholds in the squarefree short divisor problem.

Put A = 1 - 4ε. A bounded-divisor-count factor of size at least n^(A+δ)
forces boundedly many near divisors, for any fixed δ > 0. For a single prime
the exponent improves further to A/(1+A) + δ, strictly below 1/2 - ε for
small δ. Both bounds follow from one shifted second moment over the primes.
The unshifted estimate uses q = 0. For a prime, use q = A or -A according
to the fixed sign in a gcd fiber. -/

-- Reduction Erdos886.erdos_886.R1.H2.R1.H1.R1 of step Erdos886.erdos_886.R1.H2.R1.H1
-- Credit: @connoranderson

namespace OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1

open Filter Finset Real Erdos886

/-- A weighted second moment. Off-diagonal inner products are bounded using
gcd(d,e) ≤ |d-e|. The shift must have absolute value at most one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ε q : ℝ), 1 < n → Squarefree n → 0 < ε → ε < 1 / 4 →
    -1 ≤ q → q ≤ 1 → ∀ S ⊆ Erdos886Divisors n ε 1,
      (∑ p ∈ n.primeFactors, log p *
        (∑ d ∈ S, ((if p ∣ d then (1 : ℝ) else -1) + q)) ^ 2) ≤
      (S.card : ℝ) * ((S.card : ℝ) * ((1 - 4 * ε + q ^ 2) * log n) + 4 * log n)

/-- It remains to treat integers with all primes and all factors of bounded
divisor count below the two thresholds, allowing an arbitrarily small positive
slack in the exponents. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ M K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      Even n → Squarefree n →
      (∀ m : ℕ, m ∣ n → m.divisors.card ≤ M →
        (m : ℝ) < (n : ℝ) ^ (1 - 4 * ε + δ)) →
      (∀ p : ℕ, p.Prime → p ∣ n →
        (p : ℝ) < (n : ℝ) ^ ((1 - 4 * ε) / (2 - 4 * ε) + δ)) →
      (Erdos886Divisors n ε 1).card ≤ K

theorem log_factor {n : ℕ} (hs : Squarefree n) :
    ∑ p ∈ n.primeFactors, log p = log n := by
  rw [← Real.log_prod]
  · rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem fiber_lower {n m r : ℕ} {t q : ℝ} (hn : 0 < n) (hs : Squarefree n)
    (hm : m ∣ n) (S : Finset ℕ) (hr : ∀ d ∈ S, Nat.gcd d m = r)
    (ht : ∀ p ∈ m.primeFactors, ((if p ∣ r then (1 : ℝ) else -1) + q) ^ 2 = t) :
    (S.card : ℝ) ^ 2 * (t * log m) ≤
      ∑ p ∈ n.primeFactors, log p *
        (∑ d ∈ S, ((if p ∣ d then (1 : ℝ) else -1) + q)) ^ 2 := by
  have heq (p) (hp : p ∈ m.primeFactors) (d) (hd : d ∈ S) :
      (if p ∣ d then (1 : ℝ) else -1) + q =
        (if p ∣ r then (1 : ℝ) else -1) + q := by
    rw [← hr d hd]
    simp [Nat.dvd_gcd_iff,(Nat.mem_primeFactors.mp hp).2.1]
  refine le_trans (b := ∑ p ∈ m.primeFactors, log p *
    (∑ d ∈ S, ((if p ∣ d then (1 : ℝ) else -1) + q)) ^ 2) ?_ ?_
  · rw [← log_factor (hs.squarefree_of_dvd hm), mul_sum, mul_sum]
    refine le_of_eq (sum_congr rfl fun p hp => ?_)
    rw [sum_congr rfl (heq p hp), sum_const, nsmul_eq_mul, mul_pow, ht p hp]
    ring
  · refine sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hm hn.ne') ?_
    intro p hp _
    have hl : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact mul_nonneg (log_nonneg hl) (sq_nonneg _)

theorem fiber_cap (h₁ : H1) {n m r B : ℕ} {ε q t δ : ℝ}
    (hn : 1 < n) (hs : Squarefree n) (hε : 0 < ε) (he : ε < 1/4)
    (hm : m ∣ n) (S : Finset ℕ) (hS : S ⊆ Erdos886Divisors n ε 1)
    (hr : ∀ d ∈ S, Nat.gcd d m = r) (hl : -1 ≤ q) (hu : q ≤ 1)
    (ht : ∀ p ∈ m.primeFactors, ((if p ∣ r then (1 : ℝ) else -1) + q) ^ 2 = t)
    (hδ : 0 < δ) (hB : 4 ≤ (B : ℝ) * δ)
    (hgap : (1 - 4 * ε + q ^ 2 + δ) * log n ≤ t * log m) :
    S.card ≤ B := by
  by_cases hne : S.Nonempty
  · have h := (fiber_lower (by omega : 0 < n) hs hm S hr ht).trans
      (h₁ n ε q hn hs hε he hl hu S hS)
    have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
    have hn' : 0 < log n := log_pos (by exact_mod_cast hn)
    have hi : (S.card : ℝ) * (δ * log n) ≤ 4 * log n := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [h,mul_le_mul_of_nonneg_left hgap (sq_nonneg (S.card : ℝ))]
    have hj : (S.card : ℝ) * δ ≤ 4 := by
      apply le_of_mul_le_mul_right _ hn'
      rw [mul_assoc]
      exact hi
    exact_mod_cast le_of_mul_le_mul_right (hj.trans hB) hδ
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem prime_shift {A δ L P : ℝ} (ha : 0 < A) (hl : 0 < L) (hd : 0 < δ)
    (hp : (A / (1 + A) + δ) * L ≤ P) :
    (A + A ^ 2 + δ) * L ≤ (1 + A) ^ 2 * P := by
  have hx : 0 < 1 + A := by linarith
  have h1 := mul_le_mul_of_nonneg_left hp (sq_nonneg (1 + A))
  have h2 : (1 + A) ^ 2 * ((A / (1 + A) + δ) * L) =
      (A + A ^ 2 + δ) * L + (2 * A + A ^ 2) * δ * L := by
    field_simp
    ring
  rw [h2] at h1
  exact (le_add_of_nonneg_right (by positivity)).trans h1

theorem large_factor (h₁ : H1) {n m B : ℕ} {ε δ : ℝ}
    (hn : 1 < n) (hs : Squarefree n) (hε : 0 < ε) (he : ε < 1/4)
    (hm : m ∣ n) (hδ : 0 < δ) (hB : 4 ≤ (B : ℝ) * δ)
    (hsize : (n : ℝ) ^ (1 - 4 * ε + δ) ≤ (m : ℝ) ∨
      m.Prime ∧ (n : ℝ) ^ ((1 - 4 * ε) / (2 - 4 * ε) + δ) ≤ (m : ℝ)) :
    (Erdos886Divisors n ε 1).card ≤ B * m.divisors.card := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < log n := log_pos (by exact_mod_cast hn)
  have hm0 := Nat.pos_of_dvd_of_pos hm (by omega : 0 < n)
  refine card_le_mul_card_image_of_maps_to (f := fun d => Nat.gcd d m)
    (fun d _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m,hm0.ne'⟩) B ?_
  intro r _
  let S := (Erdos886Divisors n ε 1).filter fun d => Nat.gcd d m = r
  have hS : S ⊆ Erdos886Divisors n ε 1 := filter_subset _ _
  have hr : ∀ d ∈ S, Nat.gcd d m = r := fun d h => (mem_filter.mp h).2
  rcases hsize with h | ⟨hp,h⟩
  · have hh := log_le_log (by positivity) h
    rw [log_rpow hn'] at hh
    refine fiber_cap h₁ hn hs hε he hm S hS hr (q := 0) (t := 1)
      (by norm_num) (by norm_num) ?_ hδ hB ?_
    · intro p _
      split <;> norm_num
    · simpa using hh
  · let A := 1 - 4 * ε
    have ha : 0 < A := by unfold A; linarith
    have ha' : A < 1 := by unfold A; linarith
    have hh := log_le_log (by positivity) h
    rw [log_rpow hn',show 2 - 4 * ε = 1 + A by unfold A; ring] at hh
    have hgap := prime_shift ha hpos hδ hh
    have hm' (p) (h : p ∈ m.primeFactors) : p = m :=
      (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp (Nat.mem_primeFactors.mp h).2.1
    by_cases hx : m ∣ r
    · refine fiber_cap h₁ hn hs hε he hm S hS hr (q := A) (t := (1 + A) ^ 2)
        (by linarith) ha'.le ?_ hδ hB hgap
      intro p h
      rw [hm' p h, if_pos hx]
    · refine fiber_cap h₁ hn hs hε he hm S hS hr (q := -A) (t := (1 + A) ^ 2)
        (by linarith) (by linarith) ?_ hδ hB ?_
      · intro p h
        rw [hm' p h, if_neg hx]
        ring
      · rw [neg_sq]
        exact hgap

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R1_H2_R1.H1 := by
  intro h₁ h₂ ε hε he
  obtain ⟨M,K,δ,hδ,hN⟩ := h₂ ε hε he
  obtain ⟨B,hB⟩ := exists_nat_gt (4 / δ)
  have hb := ((div_lt_iff₀ hδ).mp hB).le
  refine ⟨M,max K (B * max M 2),?_⟩
  filter_upwards [hN, eventually_gt_atTop 1] with n h hn
  intro w hev hs _ _ _
  by_cases hsmall : ∀ m : ℕ, m ∣ n → m.divisors.card ≤ M →
      (m : ℝ) < (n : ℝ) ^ (1 - 4 * ε + δ)
  · by_cases hp : ∀ p : ℕ, p.Prime → p ∣ n →
        (p : ℝ) < (n : ℝ) ^ ((1 - 4 * ε) / (2 - 4 * ε) + δ)
    · exact (h hev hs hsmall hp).trans (le_max_left _ _)
    push Not at hp
    obtain ⟨p,hp,hpn,hbig⟩ := hp
    have hcard : p.divisors.card ≤ 2 := by
      rw [hp.divisors]
      exact (card_insert_le _ _).trans (by simp)
    exact (large_factor h₁ hn hs hε he hpn hδ hb (.inr ⟨hp,hbig⟩)).trans
      ((Nat.mul_le_mul_left _ (hcard.trans (le_max_right M 2))).trans (le_max_right _ _))
  · push Not at hsmall
    obtain ⟨m,hm,ht,hbig⟩ := hsmall
    exact (large_factor h₁ hn hs hε he hm hδ hb (.inl hbig)).trans
      ((Nat.mul_le_mul_left _ (ht.trans (le_max_left M 2))).trans (le_max_right _ _))

end OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1
