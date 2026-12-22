import OMAStatements.S_oeis_a020495

/-!
Hardy and Littlewood's Conjecture H, OEIS A020495.
Statement by @Dugongue (#15188). Reduction by @science-prince.

All three estimates below involve only finite sums and products. The first
also gives convergence at each fixed nonsquare by rescaling it by powers of 4.
The last two concern complementary frequencies on a grid with no aliasing.
-/

namespace OMA.R_oeis_a020495_R1
open OMA.S_oeis_a020495 Finset Filter
open scoped Topology Classical

/-- A uniform quadratic character tail, with no infinite product in the estimate. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop ⊓ principal {n : ℕ | ¬ IsSquare n}, ∀ m : ℕ, n ≤ m →
      |∑ p ∈ ((Ico (n+1) (m+1)).filter Nat.Prime).filter
        (fun p : ℕ => (n : ℝ) * Real.sqrt (Real.log n) < (p : ℝ)), (jacobiSym (n : ℤ) p : ℝ) / p| < ε

/-- Major arcs about rationals with denominator at most the eighth root. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let B := n.sqrt.sqrt.sqrt
    let major := fun a : ZMod (2*n+1) => ∃ q ∈ Icc 1 B,
      min ((q : ZMod (2*n+1)) * a).val (-((q : ZMod (2*n+1)) * a)).val ≤ B
    (∑ a : ZMod (2*n+1) with major a,
      ∑ t ∈ range (n.sqrt+1) ×ˢ ((range (n+1)).filter Nat.Prime),
        (ZMod.stdAddChar (N := 2*n+1) (a * (↑(t.1 ^ 2 + t.2) - ↑n))).re) /
      (↑(2*n+1 : ℕ) : ℝ) / (Real.sqrt n / Real.log n * partialProduct n n))
    (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 1)

/-- Cancellation on the complementary arcs, relative to the finite local model. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    let B := n.sqrt.sqrt.sqrt
    let major := fun a : ZMod (2*n+1) => ∃ q ∈ Icc 1 B,
      min ((q : ZMod (2*n+1)) * a).val (-((q : ZMod (2*n+1)) * a)).val ≤ B
    (∑ a : ZMod (2*n+1) with ¬ major a,
      ∑ t ∈ range (n.sqrt+1) ×ˢ ((range (n+1)).filter Nat.Prime),
        (ZMod.stdAddChar (N := 2*n+1) (a * (↑(t.1 ^ 2 + t.2) - ↑n))).re) /
      (↑(2*n+1 : ℕ) : ℝ) / (Real.sqrt n / Real.log n * partialProduct n n))
    (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 0)

/-- The finite box contains every representation, including those with k = 0. -/
lemma rep_box (n : ℕ) : repCount n =
    ((range (n.sqrt+1) ×ˢ ((range (n+1)).filter Nat.Prime)).filter
      (fun t => t.1 ^ 2 + t.2 = n)).card := by
  rw [repCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨k,p⟩
  simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff, Nat.le_sqrt']
  exact ⟨fun ⟨hp, h⟩ => ⟨⟨by omega, by omega, hp⟩, h⟩, fun h => ⟨h.1.2.2, h.2⟩⟩

/-- The grid length exceeds the largest possible sum k² + p. -/
lemma detect (n x : ℕ) (hx : x ≤ 2*n) :
    (∑ a : ZMod (2*n+1), (ZMod.stdAddChar (N := 2*n+1) (a * (↑x - ↑n))).re) =
      (↑(2*n+1 : ℕ) : ℝ) * (if x = n then 1 else 0) := by
  have h : ((x : ZMod (2*n+1)) - ↑n = 0) ↔ x = n := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : x < 2*n+1),
      Nat.mod_eq_of_lt (by omega : n < 2*n+1)]
  rw [← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card, if_congr h rfl rfl]
  split <;> simp

lemma fourier_count (n : ℕ) :
    (∑ a : ZMod (2*n+1),
      ∑ t ∈ range (n.sqrt+1) ×ˢ ((range (n+1)).filter Nat.Prime),
        (ZMod.stdAddChar (N := 2*n+1) (a * (↑(t.1 ^ 2 + t.2) - ↑n))).re) /
      (↑(2*n+1 : ℕ) : ℝ) = repCount n := by
  rw [sum_comm, rep_box, natCast_card_filter, div_eq_iff (by positivity : (↑(2*n+1 : ℕ) : ℝ) ≠ 0),
    mul_comm _ (↑(2*n+1 : ℕ) : ℝ), mul_sum]
  refine sum_congr rfl fun t ht => detect n (t.1 ^ 2 + t.2) ?_
  simp only [mem_product, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_sqrt'] at ht
  omega

set_option maxHeartbeats 500000 in
lemma finite_model (h₂ : H2) (h₃ : H3) :
    Tendsto (fun n : ℕ => (repCount n : ℝ) / (Real.sqrt n / Real.log n * partialProduct n n))
      (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 1) := by
  unfold H2 at h₂
  unfold H3 at h₃
  have h := h₂.add h₃
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← add_div, ← add_div, sum_filter_add_sum_filter_not, fourier_count]

lemma finite_exceptions (h : Tendsto (fun n : ℕ => (repCount n : ℝ) /
    (Real.sqrt n / Real.log n * partialProduct n n))
    (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 1)) : notSquareOrSquarePlusPrime.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1
    (h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  refine (Set.finite_Iio N).subset fun n hn => ?_
  change n < N
  by_contra! hnN
  have hpos := hN n hnN hn.1
  have hz : repCount n = 0 := by
    rw [rep_box, card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht
    exact hn.2 t.1 t.2 (mem_filter.mp (mem_product.mp (mem_filter.mp ht).1).2).2
      (mem_filter.mp ht).2
  simp [hz] at hpos

/-- Every local factor in the odd-prime product is positive. -/
lemma local_pos (n p : ℕ) (hp : 2 < p) :
    0 < 1 - (jacobiSym (n : ℤ) p : ℝ) / (p - 1) := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p - 1)]
  rcases jacobiSym.trichotomy n p with hj | hj | hj <;> rw [hj] <;> push_cast <;> linarith

lemma product_pos (n m : ℕ) : 0 < partialProduct n m :=
  prod_pos fun p hp => local_pos n p (mem_filter.mp hp).2.2

/- Telescope a bound for the difference between the log and its linear part.
Here x = p - 2, so the right side is 2/(p-2) - 2/(p-1). -/
set_option maxHeartbeats 600000 in
lemma local_error (x j : ℝ) (hx : 0 < x) (hj : j = 0 ∨ j = 1 ∨ j = -1) :
    |Real.log (1 - j / (x + 1)) + j / (x + 2)| ≤ 2 / x - 2 / (x + 1) := by
  rcases hj with rfl | rfl | rfl
  · simp only [zero_div, sub_zero, Real.log_one, add_zero, abs_zero]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hx (by linarith))
  · rw [show 1 - 1 / (x + 1) = x / (x + 1) by field_simp; ring, abs_le]
    have h : 0 < x / (x + 1) := by positivity
    constructor
    · refine le_trans ?_ (add_le_add (Real.one_sub_inv_le_log_of_pos h) (le_refl _))
      rw [inv_div]
      field_simp
      linarith
    · refine le_trans (add_le_add (Real.log_le_sub_one_of_pos h) (le_refl _)) ?_
      field_simp
      nlinarith
  · rw [show 1 - -1 / (x + 1) = (x + 2) / (x + 1) by field_simp; ring, abs_le]
    have h : 0 < (x + 2) / (x + 1) := by positivity
    constructor
    · refine le_trans ?_ (add_le_add (Real.one_sub_inv_le_log_of_pos h) (le_refl _))
      rw [inv_div]
      field_simp
      nlinarith
    · refine le_trans (add_le_add (Real.log_le_sub_one_of_pos h) (le_refl _)) ?_
      field_simp
      nlinarith

lemma log_step (n m : ℕ) (hm : 2 ≤ m) :
    Real.log (partialProduct n (m+1)) = Real.log (partialProduct n m) +
      (if (m+1).Prime then Real.log (1 - (jacobiSym (n : ℤ) (m+1) : ℝ) /
        (↑(m+1 : ℕ) - 1)) else 0) := by
  have h : 2 < m+1 := by omega
  have hpos := (product_pos n m).ne'
  unfold partialProduct at hpos ⊢
  rw [prod_filter] at hpos
  rw [prod_filter, prod_filter, prod_range_succ _ (m+1)]
  by_cases hp : (m+1).Prime
  · rw [if_pos ⟨hp,h⟩, if_pos hp, Real.log_mul hpos (local_pos n _ h).ne']
  · rw [if_neg (fun z => hp z.1), if_neg hp, mul_one, add_zero]

/-- A uniform bound with an explicit remainder, valid also for square n. -/
lemma log_error (n a m : ℕ) (ha : 2 ≤ a) (hm : a ≤ m) :
    |Real.log (partialProduct n m) - Real.log (partialProduct n a) +
      ∑ p ∈ Ico (a + 1) (m + 1) with p.Prime, (jacobiSym (n : ℤ) p : ℝ) / p| ≤
    2 / ((a : ℝ) - 1) - 2 / ((m : ℝ) - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_filter, sum_Ico_succ_top (Nat.succ_le_succ hm), log_step n m (by omega)]
    rw [sum_filter] at ih
    have hx : (0 : ℝ) < m - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
    have he : |(if (m+1).Prime then Real.log (1 - (jacobiSym (n : ℤ) (m+1) : ℝ) /
        (↑(m+1 : ℕ) - 1)) else 0) +
        (if (m+1).Prime then (jacobiSym (n : ℤ) (m+1) : ℝ) / ↑(m+1 : ℕ) else 0)| ≤
        2 / ((m : ℝ) - 1) - 2 / (↑(m+1 : ℕ) - 1) := by
      by_cases hp : (m+1).Prime
      · have hj : (jacobiSym (n : ℤ) (m+1) : ℝ) = 0 ∨
            (jacobiSym (n : ℤ) (m+1) : ℝ) = 1 ∨ (jacobiSym (n : ℤ) (m+1) : ℝ) = -1 := by
          exact_mod_cast jacobiSym.trichotomy (n : ℤ) (m+1)
        rw [if_pos hp, if_pos hp]
        have hh := local_error _ _ hx hj
        rw [show (m : ℝ) - 1 + 1 = m by ring, show (m : ℝ) - 1 + 2 = m + 1 by ring] at hh
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_sub_cancel_right] using hh
      · rw [if_neg hp, if_neg hp, add_zero, abs_zero]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hx (by push_cast; linarith))
    rw [show ∀ x y z u v : ℝ, x + y - z + (u + v) = (x - z + u) + (y + v) by intros; ring]
    exact (abs_add_le _ _).trans ((add_le_add ih he).trans (le_of_eq (by ring)))

/-- Only odd primes occur in the product. -/
lemma scale_product (n k : ℕ) : partialProduct (4^k*n) = partialProduct n := by
  funext m
  unfold partialProduct
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp', hp₂⟩ := (mem_filter.mp hp).2
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_four (hp'.odd_of_ne_two (by omega)),
    one_pow, one_mul]

lemma scale_nonsquare (n k : ℕ) (hn : ¬ IsSquare n) : ¬ IsSquare (4^k*n) := by
  intro h
  apply hn
  rw [← Rat.isSquare_natCast_iff] at h ⊢
  push_cast at h
  have hs : IsSquare ((4 : ℚ)^k) := by
    exact ⟨2^k, by rw [← mul_pow]; norm_num⟩
  have ht := h.div hs
  rwa [mul_div_cancel_left₀ _ (by positivity : (4 : ℚ)^k ≠ 0)] at ht

/- Chebyshev's bound disposes of the whole near interval without character
cancellation. This is uniform in the upper truncation and in the numerator. -/
set_option maxHeartbeats 500000 in
lemma near_window (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ u m : ℕ,
      |∑ p ∈ ((Ico (n+1) (m+1)).filter Nat.Prime).filter
        (fun p : ℕ => ¬ (n : ℝ) * Real.sqrt (Real.log n) < (p : ℝ)), (jacobiSym (u : ℤ) p : ℝ) / p| < ε := by
  let C := Real.log 4 + 1
  have hC : 0 < C := add_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4)) zero_lt_one
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨A,hA⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hcast.eventually (eventually_ge_atTop A),
    ht.eventually (eventually_ge_atTop 1), ht.eventually (eventually_gt_atTop (C/ε))] with n hn ha hb hc
  intro u m
  let y := Real.sqrt (Real.log n)
  let X := (n : ℝ) * y
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have np : (0 : ℝ) < n := by linarith
  have hy : 1 ≤ y := hb
  have hp : 0 < y := by linarith
  have hX : (n : ℝ) ≤ X := le_mul_of_one_le_right np.le hy
  have hl : y^2 ≤ Real.log X := by
    rw [show y^2 = Real.log n from Real.sq_sqrt (Real.log_pos hn').le]
    exact Real.log_le_log np hX
  let s : Finset ℕ := ((Ico (n+1) (m+1)).filter Nat.Prime).filter
    (fun p : ℕ => ¬ (n : ℝ) * Real.sqrt (Real.log n) < (p : ℝ))
  have hs : s ⊆ Nat.primesLE ⌊X⌋₊ := by
    intro p ht'
    obtain ⟨hpr,hle⟩ := mem_filter.mp ht'
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt hle), (mem_filter.mp hpr).2⟩
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ ≤ ∑ _p ∈ s, 1 / (n : ℝ) := by
      refine sum_le_sum fun p h => ?_
      have hnp := (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      refine div_le_div₀ zero_le_one ?_ np (by exact_mod_cast (show n ≤ p by omega))
      rcases jacobiSym.trichotomy (u : ℤ) p with hj | hj | hj <;> simp [hj]
    _ = (s.card : ℝ) / n := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) / n := by
      refine div_le_div_of_nonneg_right ?_ np.le
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card hs
    _ ≤ (C * X / Real.log X) / n := div_le_div_of_nonneg_right (hA X (le_trans ha hX)) np.le
    _ ≤ (C * X / y^2) / n := by
      refine div_le_div_of_nonneg_right ?_ np.le
      exact div_le_div_of_nonneg_left (mul_nonneg hC.le (np.le.trans hX)) (by positivity) hl
    _ = C / y := by unfold X; field_simp
    _ < ε := by
      change C/ε < y at hc
      rw [div_lt_iff₀ he] at hc
      rw [div_lt_iff₀ hp, mul_comm]
      exact hc

lemma full_tail (h : H1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop ⊓ principal {n : ℕ | ¬ IsSquare n}, ∀ m : ℕ, n ≤ m →
      |∑ p ∈ Ico (n+1) (m+1) with p.Prime, (jacobiSym (n : ℤ) p : ℝ) / p| < ε := by
  have hn := (near_window _ (half_pos he)).filter_mono
    (inf_le_left : atTop ⊓ principal {n : ℕ | ¬ IsSquare n} ≤ atTop)
  filter_upwards [h _ (half_pos he), hn] with n hfar hnear
  intro m hm
  rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => (n : ℝ) * Real.sqrt (Real.log n) < p)]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (hfar m hm) (hnear n m)).trans_eq (add_halves ε))


lemma uniform_log (h : H1) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ IsSquare n → ∀ m ≥ n,
      dist (Real.log (partialProduct n m)) (Real.log (partialProduct n n)) < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 (full_tail h (ε/2) (half_pos he)))
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε + 1)
  refine ⟨max 2 (max N K), fun n hn ns m hm => ?_⟩
  have ha : 2 ≤ n := by omega
  have hn' : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hm' : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have hu : 2 / ((n : ℝ) - 1) < ε / 2 := by
    have g : 4 / ε < (n : ℝ) - 1 := by
      have : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
      linarith
    rw [div_lt_iff₀ he] at g
    rw [div_lt_iff₀ hn']
    linarith
  have h₁ := abs_le.mp (log_error n n m ha hm)
  have h₂ := abs_lt.mp (hN n (by omega) ns m hm)
  have h₃ : (0 : ℝ) < 2 / (m - 1) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Pointwise convergence follows from a diagonal tail estimate even though
that estimate is only for large inputs. Move the input, keeping every factor. -/
lemma log_converges (h : H1) (n : ℕ) (hn : ¬ IsSquare n) :
    ∃ L : ℝ, Tendsto (fun m => Real.log (partialProduct n m)) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε he
  obtain ⟨K,hK⟩ := uniform_log h ε he
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn IsSquare.zero)
  have hb : K ≤ 4^K * n := le_trans (Nat.lt_pow_self (by decide : 1 < 4)).le
    (Nat.le_mul_of_pos_right _ hn')
  refine ⟨4^K * n, fun m hm => ?_⟩
  have hh := hK _ hb (scale_nonsquare n K hn) m hm
  rwa [scale_product] at hh

lemma log_diagonal (h : H1) (L : ℕ → ℝ)
    (hL : ∀ n, ¬ IsSquare n →
      Tendsto (fun m => Real.log (partialProduct n m)) atTop (𝓝 (L n))) :
    Tendsto (fun n => Real.log (partialProduct n n) - L n)
      (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨N,hN⟩ := uniform_log h (ε/2) (half_pos he)
  refine eventually_inf_principal.2 (eventually_atTop.2 ⟨N, fun n hn ns => ?_⟩)
  have hb : dist (L n) (Real.log (partialProduct n n)) ≤ ε/2 := by
    refine le_of_tendsto ((hL n ns).dist tendsto_const_nhds) ?_
    exact (eventually_ge_atTop n).mono fun m hm => (hN n hn ns m hm).le
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq, dist_comm]
  exact hb.trans_lt (half_lt_self he)

lemma singular_series (h : H1) : ∃ S : ℕ → ℝ,
    (∀ n, 0 < S n) ∧
    (∀ n, ¬ IsSquare n → Tendsto (partialProduct n) atTop (𝓝 (S n))) ∧
    Tendsto (fun n => partialProduct n n / S n)
      (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (𝓝 1) := by
  let L := fun n => limUnder atTop (fun m => Real.log (partialProduct n m))
  have hL : ∀ n, ¬ IsSquare n →
      Tendsto (fun m => Real.log (partialProduct n m)) atTop (𝓝 (L n)) :=
    fun n hn => tendsto_nhds_limUnder (log_converges h n hn)
  refine ⟨fun n => Real.exp (L n), fun _ => Real.exp_pos _, ?_, ?_⟩
  · intro n hn
    simpa only [Real.exp_log (product_pos _ _), Function.comp_def] using (hL n hn).rexp
  · simpa only [Real.exp_sub, Real.exp_log (product_pos _ _), Real.exp_zero, Function.comp_def]
      using (log_diagonal h L hL).rexp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a020495.main := by
  intro h₁ h₂ h₃
  obtain ⟨S,_,hs,hr⟩ := singular_series h₁
  have ht := finite_model h₂ h₃
  refine ⟨finite_exceptions ht, S, hs, ?_⟩
  have ht' := ht.mul hr
  rw [one_mul] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [div_mul_eq_div_div, div_mul_div_cancel₀ (product_pos n n).ne', div_mul_eq_div_div]

end OMA.R_oeis_a020495_R1
