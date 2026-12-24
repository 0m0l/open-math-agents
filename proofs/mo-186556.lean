import OMAStatements.S_mo_186556

open OMA.S_mo_186556

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_186556.main := by
  classical
  intro K A G _ _ _ _ _ a b m hm sep q D C
  have scalar_mem (I : Ideal A) (c : K) (x : A) (hx : x ∈ I) : c • x ∈ I := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ hx
  have power_mul (i j : ℕ) (x y : A) (hx : x ∈ m^i) (hy : y ∈ m^j) :
      x * y ∈ m^(i+j) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hy
  have slope (n : ℕ) (x : A) (hx : x ∈ m^n) : D.d x - q^n • x ∈ m^(n+1) := by
    induction n generalizing x with
    | zero => simpa using D.fixed x
    | succ n ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun u v hu hv => ?_)
      · have h₁ := power_mul (n+1) 1 _ _ (ih u hu) (by simpa using hv : v ∈ m^1)
        have h₂ := power_mul n 2 _ _ (scalar_mem _ (q^n) u hu) (D.tangent v hv)
        have h₃ := (m^(n+1+1)).add_mem h₁ h₂
        have h₄ : D.d (u * v) - q^(n+1) • (u * v) =
            (D.d u - q^n • u) * v + (q^n • u) * (D.d v - q • v) +
              (D.d u - q^n • u) * (D.d v - v) := by
          simp only [map_mul, pow_succ, Algebra.smul_def]
          ring
        have h₅ := power_mul (n+1) 1 _ _ (ih u hu)
          (by simpa using D.fixed v : D.d v - v ∈ m^1)
        exact h₄ ▸ (m^(n+1+1)).add_mem h₃ h₅
      · rw [map_add, smul_add, add_sub_add_comm]
        exact (m^(n+1+1)).add_mem hu hv
  have advance (i n : ℕ) (x : A) (he : D.d x = q^i • x) (hn : i ≠ n)
      (hx : x ∈ m^n) : x ∈ m^(n+1) := by
    have h := slope n x hx
    rw [he, ← sub_smul] at h
    have hc : q^i - q^n ≠ 0 := sub_ne_zero.mpr (fun heq => hn (D.distinct heq))
    simpa [smul_smul, hc] using scalar_mem _ (q^i - q^n)⁻¹ _ h
  have degree (i : ℕ) (x : A) (he : D.d x = q^i • x) : x ∈ m^i := by
    suffices ∀ n ≤ i, x ∈ m^n from this i le_rfl
    intro n
    induction n with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      intro h
      exact advance i n x he (by omega) (ih (by omega))
  have separated (i : ℕ) (x : A) (he : D.d x = q^i • x) (hx : x ∈ m^(i+1)) :
      x = 0 := by
    apply sep x
    intro n
    induction n with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      by_cases h : n = i
      · simpa [h] using hx
      · exact advance i n x he (Ne.symm h) ih
  have remainder (x : A) (n : ℕ) (h : ∀ j < n, D.parts x j = 0) :
      x - D.parts x n ∈ m^(n+1) := by
    have hs : ∀ j ∈ (D.parts x).support.erase n, D.parts x j ∈ m^(n+1) := by
      intro j hj
      have hne := Finset.ne_of_mem_erase hj
      by_cases hlt : j < n
      · rw [h j hlt]
        exact (m^(n+1)).zero_mem
      · exact Ideal.pow_le_pow_right (by omega : n+1 ≤ j) (degree _ _ (D.eigen x j))
    have hsum := (m^(n+1)).sum_mem hs
    by_cases hn : n ∈ (D.parts x).support
    · have hx := Finset.sum_erase_add _ (fun j => D.parts x j) hn
      rw [D.expand x] at hx
      rw [← eq_sub_of_add_eq hx]
      exact hsum
    · have hz : D.parts x n = 0 := by simpa using hn
      rw [Finset.erase_eq_of_notMem hn, D.expand x] at hsum
      simpa [hz] using hsum
  have lower (n : ℕ) (x : A) (hx : x ∈ m^n) : ∀ j < n, D.parts x j = 0 := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      have hl := ih (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      intro j hj
      by_cases h : j = n
      · subst j
        apply separated n _ (D.eigen x n)
        simpa using (m^(n+1)).sub_mem hx (remainder x n hl)
      · exact hl j (by omega)
  let L : A →ₗ[K] G := (Finsupp.lsum K C.s).comp D.parts
  have evaluate (x : A) : L x = ∑ i ∈ (D.parts x).support, C.s i (D.parts x i) := by
    rw [LinearMap.comp_apply, Finsupp.lsum_apply]
    rfl
  have pure (i : ℕ) (x : A) (he : D.d x = q^i • x) : L x = C.s i x := by
    change Finsupp.lsum K C.s (D.parts x) = _
    rw [D.purePart i x he, Finsupp.lsum_single]
  have mul_pure (i j : ℕ) (x y : A) (hx : D.d x = q^i • x) (hy : D.d y = q^j • y) :
      L (x*y) = L x * L y := by
    have h : D.d (x*y) = q^(i+j) • (x*y) := by
      simp only [map_mul, hx, hy, pow_add, Algebra.smul_def]
      ring
    rw [pure _ _ h, pure _ _ hx, pure _ _ hy]
    exact C.product i j x y (degree i x hx) (degree j y hy)
  have mulL (x y : A) : L (x*y) = L x * L y := by
    conv_lhs => rw [← D.expand x, ← D.expand y]
    conv_rhs =>
      congr
      · rw [← D.expand x]
      · rw [← D.expand y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => mul_pure j i _ _ (D.eigen x j) (D.eigen y i)))
  have unit : L 1 = 1 := (pure 0 1 (by simp)).trans C.unit
  let f := AlgHom.ofLinearMap L unit mulL
  have symbol (i : ℕ) (x : A) (hx : x ∈ m^i) : L (D.parts x i) = C.s i x := by
    rw [pure i _ (D.eigen x i)]
    have hp := degree i _ (D.eigen x i)
    have hz := (C.ker i _ ((m^i).sub_mem hx hp)).mpr (remainder x i (lower i x hx))
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · change Function.Injective L
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    rw [evaluate] at hx
    have hz := C.direct _ _ (fun i _ => degree i _ (D.eigen x i)) hx
    rw [← D.expand x]
    exact Finset.sum_eq_zero fun i hi => separated i _ (D.eigen x i)
      ((C.ker i _ (degree i _ (D.eigen x i))).mp (hz i hi))
  · intro g
    obtain ⟨t, v, hv, hg⟩ := C.span g
    refine ⟨∑ i ∈ t, D.parts (v i) i, ?_⟩
    change L (∑ i ∈ t, D.parts (v i) i) = g
    rw [map_sum, ← hg]
    exact Finset.sum_congr rfl (fun i hi => symbol i (v i) (hv i hi))
  · intro x
    change b (L x) = a x
    conv_lhs => rw [← D.expand x]
    conv_rhs => rw [← D.expand x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pure i _ (D.eigen x i)]
    cases i with
    | zero => exact C.vertex _
    | succ i =>
      have hi := degree (i+1) _ (D.eigen x (i+1))
      rw [C.positive i _ hi]
      symm
      apply (hm _).mp
      simpa using Ideal.pow_le_pow_right (by omega : 1 ≤ i+1) hi
