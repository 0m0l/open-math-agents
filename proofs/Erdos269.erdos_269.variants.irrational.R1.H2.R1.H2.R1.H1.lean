import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1

/-! A block estimate for the reciprocals of partial least common multiples. -/

open Erdos269 Finset

private theorem splitSmooth (P : Finset ℕ) (M A : ℕ) (hA : 0 < A)
    (hm : ∀ p ∈ P, p ≤ M) (x : ℕ) (hx : HasPrimeFactorsIn P x) :
    ∃ c y : ℕ, HasPrimeFactorsIn P y ∧ y ≤ A ∧ x = c*y ∧ (c = 1 ∨ c*A ≤ M*x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x ≤ A
    · exact ⟨1,x,hx,h,by simp,Or.inl rfl⟩
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have hrM := hm r (hx.2 r hr hd)
    obtain ⟨z,rfl⟩ := hd
    have hz : 0 < z := Nat.pos_of_mul_pos_left hx.1
    have hs : HasPrimeFactorsIn P z :=
      ⟨hz,fun p hp hd => hx.2 p hp (dvd_mul_of_dvd_right hd _)⟩
    obtain ⟨c,y,hy,hle,he,hc⟩ := ih z (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hz) hs
    refine ⟨r*c,y,hy,hle,by rw [mul_assoc, ← he],Or.inr ?_⟩
    rcases hc with rfl | hc
    · rw [mul_one]
      exact Nat.mul_le_mul hrM (by omega)
    · rw [mul_assoc, mul_left_comm M]
      exact Nat.mul_le_mul_left _ hc

private theorem growth (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hc : 3 ≤ P.card) :
    (∀ i, 0 < partialLcm P i) ∧ ∃ K : ℕ, 0 < K ∧ ∀ i,
      4*K * partialLcm P i ≤ partialLcm P ((i+1)*K) := by
  obtain ⟨p,hpP,q,hqP,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have pp := hp p hpP
  have pq := hp q hqP
  have powers (r : ℕ) (hr : r ∈ P) (k : ℕ) : HasPrimeFactorsIn P (r^k) := by
    refine ⟨pow_pos (hp r hr).pos _, fun s hs hd => ?_⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hs (hp r hr)).mp (hs.dvd_of_dvd_pow hd)]
  have inf : (Set.ofPred (HasPrimeFactorsIn P)).Infinite := by
    apply (Set.infinite_range_of_injective (pow_right_strictMono₀ pp.one_lt).injective).mono
    rintro _ ⟨k,rfl⟩
    exact powers p hpP k
  have ha : StrictMono (a P) := Nat.nth_strictMono inf
  have good (i : ℕ) : HasPrimeFactorsIn P (a P i) := Nat.nth_mem_of_infinite inf i
  have pos (i : ℕ) : 0 < partialLcm P i :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun j _ => (good j).1.ne')
  let M := P.sup id
  have hm (r : ℕ) (hr : r ∈ P) : r ≤ M := le_sup (f := id) hr
  let Q := q^(4*(M+1))
  let B := p^Q
  let K := M*B+1
  have hQ : 4*(M+1) ≤ Q := (Nat.lt_pow_self pq.one_lt).le
  have hB : Q ≤ B := (Nat.lt_pow_self pp.one_lt).le
  refine ⟨pos,K,Nat.succ_pos _,fun i => ?_⟩
  let j := (i+1)*K
  have big : B * a P i < a P j := by
    by_contra! he
    let T := (range K ×ˢ range (i+1)).image (fun t => t.1 * a P t.2)
    have sub : (range (j+1)).image (a P) ⊆ T := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      have hn' := (ha.monotone (show n ≤ j from Nat.le_of_lt_succ (mem_range.mp hn))).trans he
      obtain ⟨c,y,hy,hl,eq,hc⟩ := splitSmooth P M _ (good i).1 hm _ (good n)
      obtain ⟨k,hk⟩ := Nat.subset_range_nth (show y ∈ Set.ofPred (HasPrimeFactorsIn P) from hy)
      change a P k = y at hk
      have hck : c ≤ M*B := by
        rcases hc with rfl | hc
        · have := hm p hpP
          have := pp.one_lt
          exact Nat.mul_pos (by omega) (by omega)
        · apply Nat.le_of_mul_le_mul_right _ (good i).1
          rw [mul_assoc]
          exact hc.trans (Nat.mul_le_mul_left _ hn')
      exact mem_image.mpr ⟨(c,k),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hck),
        mem_range.mpr (Nat.lt_succ_of_le (ha.le_iff_le.mp (show a P k ≤ a P i by rw [hk]; exact hl)))⟩,
        by simp [hk,eq]⟩
    have hh := (card_le_card sub).trans (show T.card ≤ K*(i+1) by
      unfold T
      exact card_image_le.trans (by simp))
    rw [card_image_of_injective _ ha.injective,card_range,mul_comm K] at hh
    exact Nat.not_succ_le_self j hh
  have mult (u : ℕ) (hu : HasPrimeFactorsIn P u) (huB : u ≤ B) :
      u * partialLcm P i ∣ partialLcm P j := by
    have aux (x : ℕ) (hx : HasPrimeFactorsIn P x) (hl : x < a P j) : x ∣ partialLcm P j := by
      obtain ⟨k,hk⟩ := Nat.subset_range_nth (show x ∈ Set.ofPred (HasPrimeFactorsIn P) from hx)
      change a P k = x at hk
      rw [← hk] at hl ⊢
      exact Finset.dvd_lcm (mem_range.mpr (ha.lt_iff_lt.mp hl))
    have ud := aux u hu (lt_of_le_of_lt (huB.trans (Nat.le_mul_of_pos_right _ (good i).1)) big)
    apply (Nat.dvd_div_iff_mul_dvd ud).mp
    apply Finset.lcm_dvd
    intro k hk
    apply (Nat.dvd_div_iff_mul_dvd ud).mpr
    apply aux
    · refine ⟨Nat.mul_pos hu.1 (good k).1,fun r hr hd => ?_⟩
      exact (hr.dvd_mul.mp hd).elim (hu.2 r hr) ((good k).2 r hr)
    · exact lt_of_le_of_lt (Nat.mul_le_mul huB (ha.monotone (mem_range.mp hk).le)) big
  have dd : partialLcm P i ∣ partialLcm P j :=
    dvd_trans (dvd_mul_left _ B) (mult B (powers p hpP _) le_rfl)
  have cp : Nat.Coprime B Q := ((Nat.coprime_primes pp pq).mpr hne).pow _ _
  have div (u : ℕ) (hu : HasPrimeFactorsIn P u) (hl : u ≤ B) :
      u ∣ partialLcm P j / partialLcm P i :=
    (Nat.dvd_div_iff_mul_dvd dd).mpr (by rw [mul_comm]; exact mult u hu hl)
  have hh := (Nat.dvd_div_iff_mul_dvd dd).mp (cp.mul_dvd_of_dvd_of_dvd
    (div B (powers p hpP _) le_rfl) (div Q (powers q hqP _) hB))
  rw [mul_comm] at hh
  apply le_trans _ (Nat.le_of_dvd (pos j) hh)
  apply Nat.mul_le_mul_right
  unfold K
  nlinarith

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1_H2_R1.H1 := by
  intro P hp hc
  obtain ⟨pos,K,hK,grow⟩ := growth P hp hc
  let D (i : ℕ) : ℝ := partialLcm P i
  let S (i : ℕ) := ∑ k ∈ range i, 1 / D k
  have dp (i : ℕ) : 0 < D i := by unfold D; exact_mod_cast pos i
  have block (i t : ℕ) (hit : i ≤ t) : D i * (S t - S i) ≤ t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hit
    unfold S
    rw [sum_range_add,add_sub_cancel_left,Finset.mul_sum]
    calc
      _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
        apply sum_le_sum
        intro k _
        rw [mul_one_div,div_le_one (dp _)]
        have hd : partialLcm P i ∣ partialLcm P (i+k) :=
          Finset.lcm_dvd fun l hl => Finset.dvd_lcm (range_mono (Nat.le_add_right i k) hl)
        unfold D
        exact_mod_cast Nat.le_of_dvd (pos _) hd
      _ ≤ _ := by simp
  refine ⟨pos,2*K,fun i m him => ?_⟩
  change D i * (S m - S i) ≤ ((2*K : ℕ) : ℝ) * (i+1)
  push_cast
  suffices ∀ n i : ℕ, m-i = n → i ≤ m →
      D i * (S m - S i) ≤ 2*K*((i : ℝ)+1) from this _ i rfl him
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hn hi
    let j := (i+1)*K
    have hj : i < j := Nat.le_mul_of_pos_right _ hK
    have je : (j : ℝ) = (i+1 : ℝ)*K := by unfold j; push_cast; rfl
    by_cases h : m ≤ j
    · apply (block i m hi).trans
      have hh : (m : ℝ) ≤ j := by exact_mod_cast h
      linarith [Nat.cast_nonneg j (α := ℝ)]
    have tail := ih (m-j) (by omega) j rfl (by omega)
    have gg : 4*(K : ℝ)*D i ≤ D j := by unfold D j; exact_mod_cast grow i
    have hS : S j ≤ S m := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun k _ _ => (one_div_pos.mpr (dp k)).le)
    have ht : D i * (S m - S j) ≤ j := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4*K by positivity)
      have hh : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith [mul_le_mul_of_nonneg_right gg (sub_nonneg.mpr hS),
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K (α := ℝ))]
    linarith [block i j hj.le]
