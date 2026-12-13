import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1_H2_R1

/-! A dyadic cancellation argument following Erdős, Guy and Selfridge,
Another Property of 239 and Some Related Questions, Theorem 3.
We bound the total cost by partial summation via Chebyshev's theta function. -/

open Filter Finset

private lemma costBound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) * Real.log 2 ≤
        ∑ p ∈ x.primesLE, (Real.log x - Real.log p + Real.log 2) →
      (m : ℝ) * Real.log x ≤ K * x := by
  obtain ⟨A, _, hA⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Real.log 4 + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(|A| + B * Real.log 2) / Real.log 2, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hA.bound,
    tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    eventually_ge_atTop 2] with x ha hp hx
  have hl := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast hx)
  simp only [Nat.floor_natCast, Real.norm_eq_abs] at ha hp
  rw [abs_of_nonneg (show 0 ≤ (x : ℝ) / Real.log x ^ 2 by positivity)] at ha
  have hu := (le_abs_self _).trans (ha.trans (mul_le_mul_of_nonneg_right
    (le_abs_self A) (by positivity)))
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.log x))
  have h₂ := mul_le_mul_of_nonneg_right hp hl.le
  field_simp at h₁ h₂
  intro m hm
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, ← Chebyshev.theta_eq_sum_primesLE_log] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith only [mul_le_mul_of_nonneg_right hm hl.le, h₁, mul_le_mul_of_nonneg_right h₂ h2.le]

private lemma liftInto {n q : ℕ} (hp : 0 < q) (hq : q ≤ 2*n) :
    ∃ j : ℕ, n < 2^j * q ∧ 2^j * q ≤ 2*n := by
  have he : ∃ j : ℕ, n < 2^j * q :=
    ⟨_, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  generalize hj : Nat.find he = j
  cases j with
  | zero => simpa
  | succ j =>
    have h := Nat.find_min he (show j < Nat.find he by omega)
    rw [pow_succ', mul_assoc]
    omega


private lemma cancelFactors (n : ℕ) (hn : 2 ≤ n) :
    ∃ (D : Finset ℕ) (m : ℕ), D ⊆ Ico (n+1) (2*n+1) ∧
      (∏ x ∈ D, x) = 2^m * (2*n).choose n ∧
      ((m + D.card : ℕ) : ℝ) * Real.log 2 ≤
        ∑ p ∈ (2*n).primesLE, (Real.log (↑(2*n : ℕ) : ℝ) - Real.log p + Real.log 2) := by
  let c := (2*n).choose n
  let P := c.primeFactors
  let q := fun p : ℕ => p ^ c.factorization p
  have hc : c ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2*n)).ne'
  have dvd : ∀ p ∈ P, p ∣ q p := by
    intro p hp
    obtain ⟨a,b,d⟩ := Nat.mem_primeFactors.mp hp
    exact dvd_pow_self p (a.factorization_pos_of_dvd d b).ne'
  have pos : ∀ p ∈ P, 0 < q p := fun p hp =>
    pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have hl : ∀ p ∈ P, ∃ j : ℕ, n < 2^j * q p ∧ 2^j * q p ≤ 2*n :=
    fun p hp => liftInto (pos p hp) (Nat.pow_factorization_choose_le (by omega))
  choose! j hj using hl
  let f := fun p => 2 ^ j p * q p
  have unique : ∀ p ∈ P, ∀ r ∈ P, f p = f r → p = 2 ∨ p = r := by
    intro p hp r hr e
    have a := (Nat.mem_primeFactors.mp hp).1
    have b : p ∣ f r := e ▸ dvd_mul_of_dvd_right (dvd p hp) (2 ^ j p)
    exact (a.dvd_mul.mp b).imp
      (fun h => (Nat.prime_dvd_prime_iff_eq a Nat.prime_two).mp (a.dvd_of_dvd_pow h))
      (fun h => (Nat.prime_dvd_prime_iff_eq a (Nat.mem_primeFactors.mp hr).1).mp
        (a.dvd_of_dvd_pow h))
  have inj : Set.InjOn f P := by
    intro p hp r hr e
    rcases unique p hp r hr e with h|h
    · rcases unique r hr p hp e.symm with g|g <;> omega
    · exact h
  refine ⟨P.image f, ∑ p ∈ P, j p, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨(hj p hp).1, Nat.lt_succ_of_le (hj p hp).2⟩
  · rw [prod_image inj]
    unfold f
    rw [prod_mul_distrib, ← prod_pow_eq_pow_sum]
    exact congrArg _ (Nat.prod_primeFactors_pow_factorization hc).symm
  · have sub : P ⊆ (2*n).primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (pos p hp) (dvd p hp)).trans
        (Nat.pow_factorization_choose_le (by omega)), (Nat.mem_primeFactors.mp hp).1⟩
    rw [card_image_of_injOn inj, Nat.cast_add, Nat.cast_sum, add_mul, sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have h := (Nat.mul_le_mul_left (2^j p) (Nat.le_of_dvd (pos p hp) (dvd p hp))).trans
        (hj p hp).2
      have pp := (Nat.mem_primeFactors.mp hp).1.pos
      have l := Real.log_le_log (by positivity : (0 : ℝ) < 2^j p * p)
        (show (2:ℝ)^j p * p ≤ ↑(2*n : ℕ) by exact_mod_cast h)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at l
      linarith
    · intro p hp _
      obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
      exact add_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast b.pos)
        (Nat.cast_le.mpr a))) (Real.log_nonneg (by norm_num))


private lemma exchange (n m : ℕ) (D : Finset ℕ)
    (hd : D ⊆ Ico (n+1) (2*n+1))
    (he : (∏ x ∈ D, x) = 2^m * (2*n).choose n)
    (ht : m + D.card ≤ n) :
    ∃ S : Finset ℕ, (∀ x ∈ S, n < x ∧ x ≤ 2*n + 2*(m+D.card)) ∧
      (∏ x ∈ S, x) = n.factorial := by
  let I := Ico (n+1) (2*n+1)
  let J := Ico (n+1) (n+1+(m+D.card))
  have hcard : m ≤ (J \ D).card := by
    have a := card_sdiff_add_card_inter J D
    have b := card_le_card (inter_subset_right (s₁ := J) (s₂ := D))
    have c : J.card = m+D.card := by simp [J]
    omega
  obtain ⟨T,hT,hk⟩ := exists_subset_card_eq hcard
  have sub : T ⊆ I \ D := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (hT hx)
    obtain ⟨l,u⟩ := mem_Ico.mp a
    exact Finset.mem_sdiff.mpr ⟨mem_Ico.mpr ⟨l, by omega⟩, b⟩
  let U := (I \ D) \ T
  have hu : ∀ x ∈ U, n < x ∧ x ≤ 2*n := by
    intro x hx
    obtain ⟨l,u⟩ := mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    omega
  have hv : ∀ x ∈ T.image (2 * ·), 2*n < x ∧ x ≤ 2*n+2*(m+D.card) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨l,u⟩ := mem_Ico.mp (Finset.mem_sdiff.mp (hT hy)).1
    omega
  refine ⟨U ∪ T.image (2 * ·), ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · have := hu x h
      omega
    · have := hv x h
      omega
  · have dis : Disjoint U (T.image (2 * ·)) :=
      disjoint_left.mpr fun _ a b => (hv _ b).1.not_ge (hu _ a).2
    rw [prod_union dis, prod_image (show Set.InjOn (2 * · : ℕ → ℕ) T from
      fun _ _ _ _ h => by dsimp at h; omega), prod_mul_distrib, prod_const, hk]
    have hI : (∏ x ∈ I, x) = (2*n).choose n * n.factorial := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
      have h := prod_Ico_consecutive (fun x => x) (by omega : 1 ≤ n+1)
        (by omega : n+1 ≤ 2*n+1)
      rw [prod_Ico_id_eq_factorial, prod_Ico_id_eq_factorial] at h
      have c := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)
      rw [show 2*n-n=n by omega] at c
      exact h.trans (c.symm.trans (mul_comm _ _))
    have h := prod_sdiff (f := fun x => x) hd
    rw [he, hI, ← prod_sdiff (f := fun x => x) sub] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (by omega : n ≤ 2*n))
    change (∏ x ∈ U, x) * (2^m * ∏ x ∈ T, x) * _ = _
    unfold U
    convert h using 1 <;> ring


private lemma enumerateFactors (n b : ℕ) (hn : 2 ≤ n) (S : Finset ℕ)
    (hs : ∀ x ∈ S, n < x ∧ x ≤ b) (hp : (∏ x ∈ S, x) = n.factorial) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (S.card-1) ≤ b ∧
      ∏ i < S.card, a i = n.factorial := by
  have hk : 0 < S.card := by
    by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [he, prod_empty] at hp
    have := Nat.factorial_le hn
    norm_num at this
    omega
  let e := S.orderEmbOfFin rfl
  let a := fun i : ℕ => if h : i < S.card then e ⟨i,h⟩ else b+i+1
  have ha : ∀ i, i < S.card → n < a i ∧ a i ≤ b := by
    intro i hi
    simp only [a, dif_pos hi]
    exact hs _ (S.orderEmbOfFin_mem rfl _)
  refine ⟨a, ?_, (ha 0 hk).1, (ha _ (by omega)).2, ?_⟩
  · intro i j hij
    by_cases hj : j < S.card
    · simp only [a, dif_pos hj, dif_pos (hij.trans hj)]
      exact e.strictMono (show (⟨i,hij.trans hj⟩ : Fin S.card) < ⟨j,hj⟩ from hij)
    · have eq : a j = b+j+1 := dif_neg hj
      by_cases hi : i < S.card
      · have := ha i hi
        omega
      · have ei : a i = b+i+1 := dif_neg hi
        omega
  · rw [Nat.Iio_eq_range]
    rw [← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ i : Fin S.card, e i := prod_congr rfl fun i _ => dif_pos i.isLt
      _ = ∏ x ∈ S, x := by
        have h := prod_image (f := fun x : ℕ => x) (s := univ) e.injective.injOn
        rw [show univ.image e = S from S.image_orderEmbOfFin_univ rfl] at h
        exact h.symm
      _ = _ := hp


theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1.H1 := by
  obtain ⟨K,hK,hcost⟩ := costBound
  obtain ⟨C,hC⟩ := exists_nat_gt (4*K)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcost
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop N,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*K))] with n hn hnN hlog
  change 2*K ≤ Real.log n at hlog
  obtain ⟨D,m,hd,he,hb⟩ := cancelFactors n hn
  let t := m+D.card
  have h : (t : ℝ) * Real.log n ≤ 2*K*n := by
    have u := hN (2*n) (by omega) t hb
    have l := Real.log_le_log (by positivity : (0 : ℝ) < n)
      (show (n : ℝ) ≤ ↑(2*n : ℕ) by exact_mod_cast (show n ≤ 2*n by omega))
    push_cast at u l
    linarith only [u, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg t)]
  have ht : t ≤ n := by
    have a : (t : ℝ) ≤ n := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
      linarith only [h, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)]
    exact_mod_cast a
  obtain ⟨S,hs,hp⟩ := exchange n m D hd he ht
  obtain ⟨a,ha,h0,hl,hm⟩ := enumerateFactors n (2*n+2*t) hn S hs hp
  refine ⟨a (S.card-1), ⟨S.card,a,ha,h0,rfl,hm⟩, ?_⟩
  have ub : (a (S.card-1) : ℝ) ≤ 2*n+2*(t : ℝ) := by exact_mod_cast hl
  rw [Nat.cast_one, one_mul]
  have lp : 0 ≤ Real.log n := le_trans (by positivity) hlog
  linarith only [mul_le_mul_of_nonneg_right ub lp, h,
    mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg n)]
