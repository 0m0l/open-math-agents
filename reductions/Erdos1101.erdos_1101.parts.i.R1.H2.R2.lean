import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1

-- Reduction Erdos1101.erdos_1101.parts.i.R1.H2.R2 of step Erdos1101.erdos_1101.parts.i.R1.H2
-- Credit: @dywsy21

/-! # Permuting the residues of a finite sieve

The goal is a long covered interval whose starting point is small
compared with the product of the moduli used to cover it.

H1 extracts many comparable moduli beyond a given index scale. H2 asks
for a selection of denominators with a spacing property for sums of
fractions. Neither hypothesis refers to the gaps of the sifted set.

The main analytic step is short_permutation. At frequency h, the CRT
idempotents give fractions summing to h / q modulo one. On the rows
retained by H2, Cauchy-Schwarz and a geometric sum estimate bound
the average absolute value of each column subsum. Inclusion-exclusion
over omitted columns and the arithmetic mean bound then give a small
permanent. A translated Fejér kernel finds a permutation in the required
interval. Projection to a divisor of the modulus allows the fixed
initial sieve period to be omitted from H2.

The greedy sieve uses a fixed initial segment. We pad the remaining
offsets to a set of size N and assign them to N later moduli using the
permutation. The prefix comparison in eventually_no_cover implements
the gap observation of @yy5652-hash and @MMexicann.
-/

open Filter Finset Erdos1101
open scoped ComplexConjugate

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R2

/-- A pool in a single dyadic interval. The indices start beyond k * t and
the moduli have no prime factor less than t. The fourth powers control
how much is lost by taking all the moduli from this interval. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℕ), StrictMono u → (∀ i, 1 < u i) →
    (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) →
    ∀ m : ℕ, 2 ≤ m → (∀ᶠ i : ℕ in atTop, u i ≤ i ^ m) →
    ∀ k b W : ℕ, 1 ≤ k → 21 ≤ b →
    ∃ e t A : ℕ, W ≤ e ∧ 1 ≤ A ∧
      let d := e ^ (32 * m)
      d ^ b ≤ t ∧ t ≤ d ^ (2 * b) ∧ (2 * A) ^ 4 ≤ d * (u t) ^ 4 ∧
      ∃ f : Fin (e * (k * t)) ↪ ℕ, ∀ i, k * t ≤ f i ∧
        t ≤ (u (f i)).minFac ∧ A ≤ u (f i) ∧ u (f i) ≤ 2 * A

/-- Finite spacing problem for sums of fractions. Select N denominators.
Write q for their product, and x i / q for a fraction in [0,1) whose
denominator divides the i-th selected integer. Whenever the fractional
part of the sum lies in (0, d ^ N / q), at least half the fractions
should have few pairs closer than d ^ 10 / N on the circle. There is no
upper restriction on b, so an arbitrarily small fixed exponent suffices. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ b k : ℕ, 21 ≤ b ∧ 32 * b * m ≤ k ∧ ∀ᶠ e : ℕ in atTop,
    let d := e ^ (32 * m)
    ∀ t : ℕ, d ^ b ≤ t → t ≤ d ^ (2 * b) →
    let N := k * t
    ∀ A : ℕ, 1 ≤ A → 2 * A ≤ t ^ (m + 1) →
    ∀ v : Fin (e * N) → ℕ, (∀ i j, i ≠ j → Nat.Coprime (v i) (v j)) →
    (∀ i, 1 < v i ∧ t ≤ (v i).minFac ∧ A ≤ v i ∧ v i ≤ 2 * A) →
    ∃ g : Fin N ↪ Fin (e * N),
      let q := ∏ i, v (g i)
      ∀ x : Fin N → ℕ, (∀ i, x i < q ∧ q ∣ v (g i) * x i) →
      0 < (∑ i, x i) % q → (∑ i, x i) % q < d ^ N →
      ∃ B : Finset (Fin N), N ≤ 2 * B.card ∧
        d ^ 10 * ((B ×ˢ B).filter fun z =>
          let r := Nat.dist (x z.1) (x z.2)
          N * min r (q - r) < d ^ 10 * q).card ≤ N ^ 2

/- Cancel all maps that omit a column, leaving exactly the permutations. -/
lemma omit_columns {α : Type} [Fintype α] [DecidableEq α] (f : α → α → ℂ) :
    (∑ σ : Equiv.Perm α, ∏ i, f i (σ i)) =
    ∑ T ∈ (univ : Finset α).powerset,
      (-1 : ℂ) ^ T.card * ∏ i, ∑ j ∈ univ \ T, f i j := by
  classical
  have char (g : α → α) :
      (∑ T ∈ (univ : Finset α).powerset,
        if ∀ i, g i ∉ T then (-1 : ℂ) ^ T.card else 0) =
        if Function.Surjective g then 1 else 0 := by
    let U := (univ : Finset α) \ univ.image g
    have hf : (univ.powerset.filter fun T : Finset α => ∀ i, g i ∉ T) = U.powerset := by
      ext T
      simp only [mem_filter, mem_powerset, subset_univ, true_and]
      constructor
      · intro h x hx
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hd
        obtain ⟨i, _, rfl⟩ := mem_image.mp hd
        exact h i hx
      · intro h i hi
        exact (mem_sdiff.mp (h hi)).2 (mem_image_of_mem _ (mem_univ i))
    have hu : U = ∅ ↔ Function.Surjective g := by
      simp [U, eq_empty_iff_forall_notMem, Function.Surjective]
    rw [← sum_filter, hf]
    have he := congrArg (fun z : ℤ => (z : ℂ))
      (Finset.sum_powerset_neg_one_pow_card (x := U))
    simpa [hu, apply_ite] using he
  calc
    _ = ∑ g ∈ (univ : Finset (α → α)).filter Function.Surjective, ∏ i, f i (g i) := by
      refine sum_bij (fun σ _ => (σ : α → α)) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.surjective⟩
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro g hg
        have hs := (mem_filter.mp hg).2
        exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
          mem_univ _, rfl⟩
    _ = ∑ g : α → α, ∑ T ∈ (univ : Finset α).powerset,
          (-1 : ℂ) ^ T.card * (∏ i, if g i ∉ T then f i (g i) else 0) := by
      rw [sum_filter]
      refine sum_congr rfl fun g _ => ?_
      simp only [Fintype.prod_ite_zero, mul_ite, mul_zero]
      have eq := congrArg (fun z : ℂ => z * ∏ i, f i (g i)) (char g)
      simpa only [sum_mul, ite_mul, zero_mul, one_mul] using eq.symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      have he : univ \ T = univ.filter (fun x => x ∉ T) := by ext; simp
      rw [← mul_sum, he]
      simp only [sum_filter]
      rw [Fintype.prod_sum]

lemma permutations_bound {α : Type} [Fintype α] [DecidableEq α] (f : α → α → ℂ)
    (B : ℝ) (hf : ∀ T : Finset α, (∏ i, ‖∑ j ∈ T, f i j‖) ≤ B) :
    ‖∑ σ : Equiv.Perm α, ∏ i, f i (σ i)‖ ≤ 2 ^ Fintype.card α * B := by
  rw [omit_columns]
  apply (norm_sum_le _ _).trans
  have h := sum_le_sum (s := (univ : Finset α).powerset)
    (f := fun T => ‖(-1 : ℂ) ^ T.card * ∏ i, ∑ j ∈ univ \ T, f i j‖)
    (g := fun _ => B) fun T _ => by
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
        using hf (univ \ T)
  simpa only [sum_const, card_powerset, card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    using h


lemma mean_product_upper {α : Type} (s : Finset α) (w : α → ℝ) (M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hM : 0 < M) (hm : ∑ i ∈ s, w i ≤ M * s.card) :
    ∏ i ∈ s, w i ≤ M ^ s.card := by
  have h : ∑ i ∈ s, (w i / M - 1) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, sub_nonpos,
      div_le_iff₀' hM]
    exact hm
  have he : ∏ i ∈ s, (w i / M) ≤ 1 := by
    apply le_trans (b := ∏ i ∈ s, Real.exp (w i / M - 1))
    · refine prod_le_prod (fun i hi => div_nonneg (hw i hi) hM.le) fun i _ => ?_
      simpa using Real.add_one_le_exp (w i / M - 1)
    · rw [← Real.exp_sum, Real.exp_le_one_iff]
      exact h
  rwa [prod_div_distrib, prod_const, div_le_one (pow_pos hM _)] at he

lemma gain_product {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}
    (hN : Fintype.card α = N) (hp : 0 < N) (d : ℝ) (hd : 1 ≤ d)
    (B : Finset α) (hB : N ≤ 2 * B.card)
    (z : α → ℝ) (hz : ∀ i, 0 ≤ z i) (hu : ∀ i, z i ≤ N)
    (hsmall : d ^ 4 * ∑ i ∈ B, z i ≤ (N : ℝ) * B.card) :
    (d ^ 2) ^ N * ∏ i, z i ≤ (N : ℝ) ^ N := by
  classical
  have hdp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hNp : 0 < (N : ℝ) := by positivity
  have hprod := mean_product_upper B (fun i => d ^ 4 * z i) N
    (fun i _ => mul_nonneg (by positivity) (hz i)) hNp (by rwa [← mul_sum])
  rw [prod_mul_distrib, prod_const] at hprod
  have hrem : ∏ i ∈ univ \ B, z i ≤ (N : ℝ) ^ (univ \ B).card := by
    rw [← prod_const]
    exact prod_le_prod (fun i _ => hz i) (fun i _ => hu i)
  calc
    _ ≤ (d ^ 4) ^ B.card * ∏ i, z i := by
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hz i)
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hd (by omega)
    _ = ((d ^ 4) ^ B.card * ∏ i ∈ B, z i) * ∏ i ∈ univ \ B, z i := by
      rw [← prod_sdiff (f := z) (subset_univ B)]
      ring
    _ ≤ (N : ℝ) ^ B.card * (N : ℝ) ^ (univ \ B).card :=
      mul_le_mul hprod hrem (prod_nonneg fun i _ => hz i) (by positivity)
    _ = _ := by
      rw [← pow_add, card_sdiff_of_subset (subset_univ B), card_univ, hN, Nat.add_sub_of_le]
      simpa [hN] using card_le_univ B

lemma factorial_bound (N : ℕ) : (N : ℝ) ^ N ≤ 3 ^ N * N.factorial := by
  apply (div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))).mp
  refine (Real.pow_div_factorial_le_exp N (by positivity) N).trans ?_
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (Real.exp_pos _).le he N

lemma permutation_gain {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}
    (hN : Fintype.card α = N) (hp : 0 < N) (d : ℝ) (hd : 24 ≤ d)
    (f : α → α → ℂ) (hf : ∀ i j, ‖f i j‖ = 1)
    (B : Finset α) (hB : N ≤ 2 * B.card)
    (hs : ∀ T : Finset α, d ^ 4 * ∑ i ∈ B, ‖∑ j ∈ T, f i j‖ ≤ (N : ℝ) * B.card) :
    4 * d ^ N * ‖∑ σ : Equiv.Perm α, ∏ i, f i (σ i)‖ ≤ (N.factorial : ℝ) := by
  have hd' : 0 < d := by linarith
  have hu (T : Finset α) (i : α) : ‖∑ j ∈ T, f i j‖ ≤ N := by
    apply (norm_sum_le _ _).trans
    have ht := card_le_univ T
    simpa [hf, hN] using (show (∑ j ∈ T, ‖f i j‖) ≤ (Fintype.card α : ℝ) by
      simpa [hf] using (Nat.cast_le.mpr ht : (T.card : ℝ) ≤ Fintype.card α))
  have hb := permutations_bound f ((N : ℝ) ^ N / (d ^ 2) ^ N) fun T => by
    rw [le_div_iff₀' (by positivity)]
    exact gain_product hN hp d (by linarith) B hB _ (fun _ => norm_nonneg _) (hu T) (hs T)
  rw [hN] at hb
  have hc : 4 * d ^ N * (2 : ℝ) ^ N * 3 ^ N ≤ (d ^ 2) ^ N := by
    calc
      _ ≤ 4 ^ N * d ^ N * (2 : ℝ) ^ N * 3 ^ N := by
        gcongr
        exact le_self_pow₀ (by norm_num) hp.ne'
      _ = (24 * d) ^ N := by rw [← mul_pow, ← mul_pow, ← mul_pow]; ring_nf
      _ ≤ _ := by gcongr; nlinarith
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * d ^ N)).trans
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4 * d ^ N * (2 ^ N * (3 ^ N * (N.factorial : ℝ))) := by
      gcongr
      exact factorial_bound N
    _ = (4 * d ^ N * 2 ^ N * 3 ^ N) * (N.factorial : ℝ) := by ring
    _ ≤ (d ^ 2) ^ N * (N.factorial : ℝ) := by gcongr
    _ = _ := mul_comm _ _


lemma complex_alignment (z : ℂ) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

lemma gram_majorant {α : Type} (B : Finset α) (z w : α → ℂ) (D : ℕ)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    (∑ k ∈ range D, ‖∑ i ∈ B, w i * z i ^ k‖ ^ 2) ≤
      ∑ i ∈ B, ∑ j ∈ B, ‖∑ k ∈ range D, (z i * conj (z j)) ^ k‖ := by
  have h (k : ℕ) : ((‖∑ i ∈ B, w i * z i ^ k‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ B, ∑ j ∈ B, (w i * conj (w j)) * (z i * conj (z j)) ^ k := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, mul_pow]
    ring
  have e : ((∑ k ∈ range D, ‖∑ i ∈ B, w i * z i ^ k‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ B, ∑ j ∈ B, (w i * conj (w j)) *
        ∑ k ∈ range D, (z i * conj (z j)) ^ k := by
    simp only [Complex.ofReal_sum, h]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [mul_sum]
  rw [← Complex.ofReal_re (∑ k ∈ range D, ‖∑ i ∈ B, w i * z i ^ k‖ ^ 2), e,
    Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hw i) (norm_nonneg _) (hw j))

lemma row_cauchy {α : Type} (T B : Finset α) (z : α → ℂ) (v : α → ℕ) (D : ℕ)
    (hv : Function.Injective v) (hD : ∀ j, v j < D) :
    (∑ i ∈ B, ‖∑ j ∈ T, z i ^ v j‖) ^ 2 ≤
      (T.card : ℝ) * ∑ i ∈ B, ∑ j ∈ B, ‖∑ k ∈ range D, (z i * conj (z j)) ^ k‖ := by
  choose w hw he using fun i => complex_alignment (∑ j ∈ T, z i ^ v j)
  let F := fun k : ℕ => ∑ i ∈ B, w i * z i ^ k
  have halign : ((∑ i ∈ B, ‖∑ j ∈ T, z i ^ v j‖ : ℝ) : ℂ) = ∑ j ∈ T, F (v j) := by
    simp only [Complex.ofReal_sum, ← he, mul_sum, F]
    rw [sum_comm]
  have hle : (∑ i ∈ B, ‖∑ j ∈ T, z i ^ v j‖) ≤ ∑ j ∈ T, ‖F (v j)‖ := by
    rw [← Complex.ofReal_re (∑ i ∈ B, ‖∑ j ∈ T, z i ^ v j‖), halign]
    exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
  have hsub : T.image v ⊆ range D := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hD j)
  apply (pow_le_pow_left₀ (by positivity) hle 2).trans
  apply sq_sum_le_card_mul_sum_sq.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum : (∑ j ∈ T, ‖F (v j)‖ ^ 2) ≤ ∑ k ∈ range D, ‖F k‖ ^ 2 := by
    rw [← sum_image (f := fun k => ‖F k‖ ^ 2) hv.injOn]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  exact hsum.trans (gram_majorant B z w D hw)

lemma small_rows {α : Type} [Fintype α] {N : ℕ} (hN : Fintype.card α = N)
    (B : Finset α) (hB : N ≤ 2 * B.card) (z : α → ℂ) (v : α → ℕ) (D : ℕ) (d : ℝ)
    (hv : Function.Injective v) (hD : ∀ j, v j < D)
    (hG : 4 * d ^ 8 * (∑ i ∈ B, ∑ j ∈ B,
      ‖∑ k ∈ range D, (z i * conj (z j)) ^ k‖) ≤ (N : ℝ) ^ 3) (T : Finset α) :
    d ^ 4 * ∑ i ∈ B, ‖∑ j ∈ T, z i ^ v j‖ ≤ (N : ℝ) * B.card := by
  have hT : (T.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ T).trans hN.le
  have hB' : (N : ℝ) ≤ 2 * B.card := by exact_mod_cast hB
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← pow_mul]
  have hG' := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) N)
  have hb := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hB'
    (Nat.cast_nonneg (α := ℝ) N)) 2
  apply (mul_le_mul_of_nonneg_left (row_cauchy T B z v D hv hD)
    (by positivity : 0 ≤ d ^ 8)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ ∑ i ∈ B, ∑ j ∈ B,
      ‖∑ k ∈ range D, (z i * conj (z j)) ^ k‖)) (by positivity : 0 ≤ d ^ 8)).trans
  linear_combination (hG' + hb) / 4


lemma cross_real (z : ℂ) (hz : ‖z‖ = 1) (k l : ℕ) (hl : l ≤ k) :
    (z ^ k * conj (z ^ l)).re = (z ^ (k - l)).re := by
  have e : z ^ k * conj (z ^ l) = z ^ (k - l) := by
    nth_rw 1 [← Nat.sub_add_cancel hl]
    rw [pow_add, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  rw [e]

lemma cross_pair {β : Type} [Fintype β] (z : β → ℂ) (hu : ∀ s, ‖z s‖ = 1)
    (H : ℕ) (hb : ∀ h : ℕ, 0 < h → h < H →
      4 * (H : ℝ) * ‖∑ s, z s ^ h‖ ≤ Fintype.card β)
    (k l : ℕ) (hk : k < H) (hl : l < H) :
    (if l = k then 4 * (H : ℝ) * Fintype.card β else 0) - Fintype.card β ≤
      4 * (H : ℝ) * ∑ s, (z s ^ k * conj (z s ^ l)).re := by
  by_cases h : l = k
  · subst l
    simp only [cross_real _ (hu _) k k le_rfl, Nat.sub_self, pow_zero,
      Complex.one_re, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact sub_le_self _ (by positivity)
  rw [if_neg h, zero_sub]
  have hn (m : ℕ) (hm : 0 < m) (hm' : m < H) :
      -(Fintype.card β : ℝ) ≤ 4 * (H : ℝ) * ∑ s, (z s ^ m).re := by
    rw [← Complex.re_sum]
    have hr := neg_le_abs (∑ s, z s ^ m).re
    have hr' := hr.trans (Complex.abs_re_le_norm _)
    have hmul := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 4 * (H : ℝ) by positivity)
    linarith only [hmul, hb m hm hm']
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp only [cross_real _ (hu _) k l hlt.le]
    exact hn (k - l) (by omega) (by omega)
  · have swap (s : β) : (z s ^ k * conj (z s ^ l)).re =
        (z s ^ l * conj (z s ^ k)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [swap, cross_real _ (hu _) l k hgt.le]
    exact hn (l - k) (by omega) (by omega)

lemma energy_expansion (z : ℂ) (H : ℕ) :
    ‖∑ k ∈ range H, z ^ k‖ ^ 2 =
      ∑ k ∈ range H, ∑ l ∈ range H, (z ^ k * conj (z ^ l)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, map_sum, sum_mul]
  simp only [mul_sum, Complex.re_sum]

lemma fejer_hit {β : Type} [Fintype β] [Nonempty β] (z : β → ℂ) (hu : ∀ s, ‖z s‖ = 1)
    (H : ℕ) (hp : 0 < H) (hb : ∀ h : ℕ, 0 < h → h < H →
      4 * (H : ℝ) * ‖∑ s, z s ^ h‖ ≤ Fintype.card β) :
    ∃ s, (H : ℝ) < 2 * ‖∑ k ∈ range H, z s ^ k‖ ^ 2 := by
  by_contra! hn
  have h := sum_le_sum (s := range H) fun k hk => sum_le_sum (s := range H) fun l hl =>
    cross_pair z hu H hb k l (mem_range.mp hk) (mem_range.mp hl)
  have e (k : ℕ) (hk : k ∈ range H) :
      (∑ l ∈ range H, ((if l = k then 4 * (H : ℝ) * Fintype.card β else 0) -
        Fintype.card β)) = 3 * H * (Fintype.card β : ℝ) := by
    rw [sum_sub_distrib, sum_ite_eq', if_pos hk, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul] at h
  have rev : (∑ s, ‖∑ k ∈ range H, z s ^ k‖ ^ 2) =
      ∑ k ∈ range H, ∑ l ∈ range H, ∑ s, (z s ^ k * conj (z s ^ l)).re := by
    simp only [energy_expansion]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_comm
  simp only [← mul_sum] at h
  rw [← rev] at h
  have he := sum_le_sum (s := (univ : Finset β)) fun s _ => hn s
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at he
  have ht := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) H)
  have hc : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (H : ℝ) ^ 2 * (Fintype.card β : ℝ) := by positivity
  linarith only [hpos, ht, h]


lemma unit_character {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _

lemma chord_sine {q : ℕ} [NeZero q] (x : ZMod q) (r : ℕ)
    (hl : r ≤ x.val) (hr : r ≤ q - x.val) :
    4 * (r : ℝ) ≤ (q : ℝ) * ‖ZMod.stdAddChar x - 1‖ := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hx : x.val < q := x.val_lt
  have hl' : (r : ℝ) ≤ x.val := by exact_mod_cast hl
  have hr' : (r : ℝ) + x.val ≤ q := by exact_mod_cast (show r + x.val ≤ q by omega)
  let y := (x.val : ℝ) / q
  have hyl : (r : ℝ) / q ≤ y := div_le_div_of_nonneg_right hl' hq.le
  have hyr : (r : ℝ) / q ≤ 1 - y := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hq, one_mul]
    exact hr'
  have hsin : 2 * ((r : ℝ) / q) ≤ Real.sin (Real.pi * y) := by
    rcases le_total (2*y) 1 with h | h
    · have h0 : 0 ≤ 2*y := by dsimp [y]; positivity
      have hh := Real.le_sin_mul h0 h
      rw [show Real.pi / 2 * (2 * y) = Real.pi * y by ring] at hh
      linarith
    · have h0 : 0 ≤ 2 * (1 - y) := mul_nonneg (by norm_num)
        ((by positivity : 0 ≤ (r : ℝ) / q).trans hyr)
      have hh := Real.le_sin_mul h0 (by linarith)
      rw [show Real.pi / 2 * (2 * (1 - y)) = Real.pi - Real.pi * y by ring,
        Real.sin_pi_sub] at hh
      linarith
  have he : ZMod.stdAddChar x =
      Complex.exp (Complex.I * ((2 * (Real.pi * y) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    dsimp [y]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← div_le_iff₀' hq, mul_div_assoc]
  exact (show 4 * ((r : ℝ) / q) ≤ 2 * Real.sin (Real.pi * y) by linarith).trans
    (Real.le_norm_self _)

lemma geom_bound {q : ℕ} [NeZero q] (x : ZMod q) (D r : ℕ)
    (hl : r ≤ x.val) (hr : r ≤ q - x.val) :
    2 * (r : ℝ) * ‖∑ k ∈ range D, ZMod.stdAddChar x ^ k‖ ≤ q := by
  let z := ZMod.stdAddChar x
  have h := mul_le_mul_of_nonneg_right (chord_sine x r hl hr)
    (norm_nonneg (∑ k ∈ range D, z ^ k))
  have h1 : ‖z - 1‖ * ‖∑ k ∈ range D, z ^ k‖ ≤ 2 := by
    rw [← norm_mul, mul_geom_sum]
    apply (norm_sub_le _ _).trans
    simp only [z, norm_pow, unit_character, one_pow, norm_one]
    norm_num
  change 2 * (r : ℝ) * ‖∑ k ∈ range D, z ^ k‖ ≤ q
  change 4 * (r : ℝ) * _ ≤ (q : ℝ) * ‖z - 1‖ * _ at h
  linear_combination (h + (q : ℝ) * h1) / 2


lemma centered_window {q : ℕ} [NeZero q] (R : ℕ) (hR : 0 < R) (hQ : 2 * R < q)
    (H : ℕ) (hH : (q : ℝ) ^ 2 ≤ (H : ℝ) * (R : ℝ) ^ 2)
    (y : ZMod q) (h : (H : ℝ) < 2 * ‖∑ k ∈ range H, ZMod.stdAddChar ((R : ZMod q) + y) ^ k‖ ^ 2) :
    0 < (-y).val ∧ (-y).val < 2 * R := by
  by_contra hn
  have hy : R ≤ ((R : ZMod q) + y).val ∧ R ≤ q - ((R : ZMod q) + y).val := by
    have hr : R < q := by omega
    by_cases hz : y = 0
    · rw [hz, add_zero, ZMod.val_natCast_of_lt hr]
      omega
    have hnz : NeZero y := ⟨hz⟩
    have hv := y.val_lt
    rw [ZMod.val_neg_of_ne_zero y] at hn
    have ht : (R : ZMod q).val + y.val < q := by
      rw [ZMod.val_natCast_of_lt hr]
      omega
    rw [ZMod.val_add_of_lt ht, ZMod.val_natCast_of_lt hr]
    omega
  have hb := geom_bound ((R : ZMod q) + y) H R hy.1 hy.2
  have h1 := (pow_le_pow_left₀ (by positivity) hb 2).trans hH
  have h2 := mul_lt_mul_of_pos_right h (show 0 < (R : ℝ) ^ 2 by positivity)
  have h3 : (0 : ℝ) ≤ (R : ℝ) ^ 2 * ‖∑ k ∈ range H, ZMod.stdAddChar ((R : ZMod q) + y) ^ k‖ ^ 2 :=
    by positivity
  linarith only [h1, h2, h3]

lemma character_product {α : Type} {q : ℕ} [NeZero q] (s : Finset α) (g : α → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/- The bound on q / R sets the bandwidth. The estimate on the row
correlations gives cancellation at every nonzero frequency below it. -/
lemma short_permutation {α : Type} [Fintype α] [DecidableEq α]
    {q N d R D : ℕ} [NeZero q] (c : ZMod q) (a : α → ZMod q) (v : α → ℕ)
    (hN : Fintype.card α = N) (hp : 0 < N) (hd : 24 ≤ d)
    (hv : Function.Injective v) (hD : ∀ j, v j < D)
    (hR : 0 < R) (hQ : 2 * R < q) (hH : q ^ 2 ≤ d ^ N * R ^ 2)
    (hc : ∀ h : ℕ, 0 < h → h < d ^ N → ∃ B : Finset α, N ≤ 2 * B.card ∧
      4 * (d : ℝ) ^ 8 * (∑ i ∈ B, ∑ j ∈ B, ‖∑ k ∈ range D,
        ZMod.stdAddChar ((h : ZMod q) * (a i - a j)) ^ k‖) ≤ (N : ℝ) ^ 3) :
    ∃ σ : Equiv.Perm α, 0 < (-(c + ∑ i, (v (σ i) : ZMod q) * a i)).val ∧
      (-(c + ∑ i, (v (σ i) : ZMod q) * a i)).val < 2 * R := by
  let Y := fun σ : Equiv.Perm α => c + ∑ i, (v (σ i) : ZMod q) * a i
  let Z := fun σ : Equiv.Perm α => ZMod.stdAddChar ((R : ZMod q) + Y σ)
  have he (h : ℕ) (h0 : 0 < h) (hh : h < d ^ N) :
      4 * ((d ^ N : ℕ) : ℝ) * ‖∑ σ, Z σ ^ h‖ ≤ (Fintype.card (Equiv.Perm α) : ℝ) := by
    let z := fun i => ZMod.stdAddChar ((h : ZMod q) * a i)
    obtain ⟨B, hB, hG⟩ := hc h h0 hh
    have hid (i j : α) :
        ZMod.stdAddChar ((h : ZMod q) * (a i - a j)) = z i * conj (z j) := by
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
        Complex.inv_eq_conj (unit_character _)]
    simp only [hid] at hG
    have hb := permutation_gain hN hp (d : ℝ) (by exact_mod_cast hd)
      (fun i j => z i ^ v j)
      (fun i j => by simp only [z, norm_pow, unit_character, one_pow]) B hB
      (small_rows hN B hB z v D (d : ℝ) hv hD hG)
    have heq (σ : Equiv.Perm α) :
        Z σ ^ h = ZMod.stdAddChar ((R : ZMod q) + c) ^ h * ∏ i, z i ^ v (σ i) := by
      dsimp [Z, Y, z]
      rw [← add_assoc, AddChar.map_add_eq_mul, mul_pow]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_sum, character_product]
      refine prod_congr rfl fun i _ => ?_
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm]
    simp only [heq, ← mul_sum, norm_mul, norm_pow, unit_character, one_pow, one_mul,
      Fintype.card_perm, hN, Nat.cast_pow]
    exact hb
  obtain ⟨σ, hσ⟩ := fejer_hit Z (fun _ => unit_character _) (d ^ N)
    (pow_pos (by omega) _) he
  exact ⟨σ, centered_window R hR hQ (d ^ N) (by exact_mod_cast hH) (Y σ) hσ⟩


/- Separate genuinely close pairs, for which we use the length D of the
sum, from the other pairs, for which the chord bound gives N / d ^ 9. -/
lemma gram_arithmetic {N D d : ℕ} (hd : 24 ≤ d) (hD : D ≤ d * N)
    (n a : ℕ) (hna : d ^ 10 * a ≤ N ^ 2) (hn : n ≤ N) :
    4 * ((n : ℝ) ^ 2 * N + (a : ℝ) * ((d : ℝ) ^ 9 * D)) ≤ (d : ℝ) * (N : ℝ) ^ 3 := by
  have hd' : (24 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (D : ℝ) ≤ (d : ℝ) * N := by exact_mod_cast hD
  have ha : (d : ℝ) ^ 10 * (a : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hna
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ 4 * ((N : ℝ) ^ 2 * N + (a : ℝ) * ((d : ℝ) ^ 9 * ((d : ℝ) * N))) := by gcongr
    _ = 4 * ((N : ℝ) ^ 3 + ((d : ℝ) ^ 10 * (a : ℝ)) * N) := by ring
    _ ≤ 4 * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 * N) := by gcongr
    _ = 8 * (N : ℝ) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma from_spacing {α : Type} [Fintype α] {N D d q : ℕ} [NeZero q]
    (hN : Fintype.card α = N) (hd : 24 ≤ d)
    (hD : D ≤ d * N) (B : Finset α) (x : α → α → ZMod q)
    (h : d ^ 10 * ((B ×ˢ B).filter fun p =>
        N * min (x p.1 p.2).val (q - (x p.1 p.2).val) < d ^ 9 * q).card ≤ N ^ 2) :
    4 * (d : ℝ) ^ 8 * (∑ i ∈ B, ∑ j ∈ B, ‖∑ k ∈ range D,
      ZMod.stdAddChar (x i j) ^ k‖) ≤ (N : ℝ) ^ 3 := by
  classical
  let P := fun p : α × α => N * min (x p.1 p.2).val (q - (x p.1 p.2).val) < d ^ 9 * q
  have hest (p : α × α) :
      (d : ℝ) ^ 9 * ‖∑ k ∈ range D, ZMod.stdAddChar (x p.1 p.2) ^ k‖ ≤
        N + if P p then (d : ℝ) ^ 9 * D else 0 := by
    split_ifs with hs
    · apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      simp [norm_pow]
    · rw [add_zero]
      let y := x p.1 p.2
      let m := min y.val (q - y.val)
      have hmq : d ^ 9 * q ≤ N * m := le_of_not_gt hs
      have hm : 0 < m := by
        by_contra! h0
        have hx : 0 < d ^ 9 * q := Nat.mul_pos (pow_pos (by omega) _) (NeZero.pos _)
        rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hmq
        omega
      have hg := geom_bound y D m (min_le_left _ _) (min_le_right _ _)
      apply le_of_mul_le_mul_left _ (show 0 < 2 * (m : ℝ) by positivity)
      have hmq' : (d : ℝ) ^ 9 * q ≤ (N : ℝ) * m := by exact_mod_cast hmq
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (d : ℝ)^9)).trans
        (hmq'.trans (by nlinarith only [show (0:ℝ) ≤ N * (m : ℝ) by positivity]))
  have hs := sum_le_sum (s := B ×ˢ B) fun p _ => hest p
  rw [← mul_sum, sum_add_distrib, sum_const, ← sum_filter, sum_const, card_product,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, ← sq, sum_product] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) by positivity)
  rw [← mul_assoc, mul_left_comm (d : ℝ) 4, ← pow_succ', mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans
    (gram_arithmetic hd hD B.card _ h ((card_le_univ B).trans hN.le))

/- Choose a most frequent residue at each step. This works on an arbitrary
finite set and incurs no discrepancy term. -/
lemma greedy_sieve {u : ℕ → ℕ} (hu : ∀ i, 1 < u i) (r : ℕ) (S : Finset ℕ) :
    ∃ b : ℕ → ℕ, ∃ T ⊆ S,
      (∀ j ∈ S, j ∉ T → ∃ i < r, j ≡ b i [MOD u i]) ∧
      (T.card : ℝ) ≤ S.card * ∏ i ∈ range r, (1 - 1 / (u i : ℝ)) := by
  induction r with
  | zero => exact ⟨fun _ => 0, S, Subset.rfl, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨b, T, hT, hcover, hcard⟩ := ih
    have hp := Nat.zero_lt_of_lt (hu r)
    have hp' : (0 : ℝ) < u r := by exact_mod_cast hp
    obtain ⟨a, ha, hbig⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := T) (t := range (u r)) (f := fun j => j % u r)
      (b := (T.card : ℝ) / u r)
      (fun j _ => mem_range.mpr (Nat.mod_lt j hp))
      ⟨0, mem_range.mpr hp⟩ (by rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp'.ne'])
    let V := T.filter fun j => ¬ j % u r = a
    refine ⟨Function.update b r a, V, (filter_subset _ _).trans hT, ?_, ?_⟩
    · intro j hj hjv
      by_cases hjt : j ∈ T
      · refine ⟨r, Nat.lt_succ_self _, ?_⟩
        have he : j % u r = a := of_not_not fun hne => hjv (mem_filter.mpr ⟨hjt, hne⟩)
        rw [Function.update_self]
        exact he.trans (Nat.mod_eq_of_lt (mem_range.mp ha)).symm
      · obtain ⟨i, hi, hji⟩ := hcover j hj hjt
        exact ⟨i, by omega, by rwa [Function.update_of_ne hi.ne]⟩
    · have hs : ((T.filter fun j => j % u r = a).card : ℝ) + V.card = T.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := T) (fun j => j % u r = a)
      rw [prod_range_succ, ← mul_assoc]
      have hn : (0 : ℝ) ≤ 1 - 1 / (u r : ℝ) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (hu r).le) hp'.le)
      apply le_trans _ (mul_le_mul_of_nonneg_right hcard hn)
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
      linarith

lemma pad_offsets {N D : ℕ} (hND : N ≤ D) {T : Finset ℕ} (hT : T ⊆ range D)
    (hcard : T.card ≤ N) :
    ∃ v : Fin N → ℕ, Function.Injective v ∧ (∀ j, v j < D) ∧ (∀ j ∈ T, ∃ i, v i = j) := by
  obtain ⟨U, hTU, hU, hc⟩ := exists_subsuperset_card_eq hT hcard (by simpa using hND)
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun j => mem_range.mp (hU (e j).property), ?_⟩
  intro j hj
  obtain ⟨i, hi⟩ := e.surjective ⟨j, hTU hj⟩
  exact ⟨i, congrArg Subtype.val hi⟩


lemma modEq_product {α : Type} {v : α → ℕ}
    (hc : ∀ i j, i ≠ j → Nat.Coprime (v i) (v j)) (s : Finset α) (x y : ℕ)
    (he : ∀ i ∈ s, x ≡ y [MOD v i]) : x ≡ y [MOD ∏ i ∈ s, v i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert i s hi ih =>
    rw [prod_insert hi]
    have cp : (v i).Coprime (∏ j ∈ s, v j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => hc _ _ (ne_of_mem_of_not_mem hj hi).symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨he i (mem_insert_self _ _), ih fun j hj => he _ (mem_insert_of_mem hj)⟩

lemma circle_dist {q : ℕ} [NeZero q] (x y : ZMod q) :
    min (x - y).val (q - (x-y).val) =
      min (Nat.dist x.val y.val) (q - Nat.dist x.val y.val) := by
  rcases le_or_gt y.val x.val with hy | hy
  · rw [ZMod.val_sub hy, Nat.dist_eq_sub_of_le_right hy]
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun h => hy.ne' (congrArg ZMod.val h))
  rw [show x - y = -(y-x) by abel, ZMod.neg_val, if_neg hne,
    ZMod.val_sub hy.le, Nat.dist_eq_sub_of_le hy.le]
  have h := y.val_lt
  omega

/- The normalized h-th multiples of the CRT idempotents are fractions
with the prescribed denominators. Their sum has fractional part h / q. -/
lemma fractional_rows {N q : ℕ} [NeZero q] (v a : Fin N → ℕ)
    (hq : q = ∏ i, v i) (hc : ∀ i j, i ≠ j → Nat.Coprime (v i) (v j))
    (ha : ∀ i j, a i ≡ (if i = j then 1 else 0) [MOD v j])
    (h : ℕ) (hh : h < q) :
    let x := fun i => ((h : ZMod q) * a i).val
    (∀ i, x i < q ∧ q ∣ v i * x i) ∧ (∑ i, x i) % q = h := by
  refine ⟨fun i => ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · have he : q ∣ v i * a i := by
      rw [hq]
      apply Nat.modEq_zero_iff_dvd.mp
      apply modEq_product hc
      intro j _
      by_cases hij : i = j
      · subst j
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [if_neg hij, mul_zero] using (ha i j).mul_left (v i)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul] at he
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_left_comm,
      he, mul_zero]
  · have hs : (∑ i, a i) ≡ 1 [MOD q] := by
      rw [hq]
      apply modEq_product hc
      intro j _
      simpa using (Nat.ModEq.sum (s := univ) (fun i _ => ha i j))
    have he : (∑ i, (a i : ZMod q)) = 1 := by
      simpa only [Nat.cast_sum, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs
    rw [← ZMod.val_natCast, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val, ← mul_sum, he, mul_one, ZMod.val_natCast_of_lt hh]

lemma fraction_spacing {N q d : ℕ} (v a : Fin N → ℕ)
    (hq : q = ∏ i, v i) (hc : ∀ i j, i ≠ j → Nat.Coprime (v i) (v j))
    (ha : ∀ i j, a i ≡ (if i = j then 1 else 0) [MOD v j])
    (hv : ∀ i, d ≤ v i)
    (hs : ∀ x : Fin N → ℕ, (∀ i, x i < q ∧ q ∣ v i * x i) →
      0 < (∑ i, x i) % q → (∑ i, x i) % q < d ^ N →
      ∃ B : Finset (Fin N), N ≤ 2 * B.card ∧
        d ^ 10 * ((B ×ˢ B).filter fun z =>
          let r := Nat.dist (x z.1) (x z.2)
          N * min r (q - r) < d ^ 10 * q).card ≤ N ^ 2)
    (h : ℕ) (hh : 0 < h) (hh' : h < d ^ N) :
    ∃ B : Finset (Fin N), N ≤ 2 * B.card ∧ d ^ 10 * ((B ×ˢ B).filter fun z =>
      let y := (h : ZMod q) * ((a z.1 : ZMod q) - (a z.2 : ZMod q))
      N * min y.val (q - y.val) < d ^ 10 * q).card ≤ N ^ 2 := by
  have hq' : h < q := by
    apply hh'.trans_le
    rw [hq]
    simpa using prod_le_prod' (s := (univ : Finset (Fin N)))
      (f := fun _ => d) (g := v) fun i _ => hv i
  have : NeZero q := ⟨(hh.trans hq').ne'⟩
  let x := fun i => ((h : ZMod q) * a i).val
  obtain ⟨hx, he⟩ := fractional_rows v a hq hc ha h hq'
  obtain ⟨B, hB, hb⟩ := hs x hx (he.symm ▸ hh) (by rw [he]; exact hh')
  refine ⟨B, hB, ?_⟩
  simpa only [x, mul_sub, circle_dist] using hb

/- A fixed sieve period p need not appear in the spacing problem.
Projection from modulus p*q to q can only shorten an integral distance. -/
lemma circle_project {q Q : ℕ} [NeZero q] [NeZero Q] (hd : q ∣ Q) (y : ZMod Q) :
    let x := ZMod.castHom hd (ZMod q) y
    min x.val (q - x.val) ≤ min y.val (Q - y.val) := by
  let F := ZMod.castHom hd (ZMod q)
  have hv (z : ZMod Q) : (F z).val ≤ z.val := by
    dsimp only [F]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
    exact Nat.mod_le _ _
  have hn {n : ℕ} [NeZero n] (z : ZMod n) :
      min z.val (n - z.val) = min z.val (-z).val := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [ZMod.neg_val, if_neg hz]
  change min (F y).val _ ≤ _
  rw [hn (F y), hn y, ← map_neg]
  exact min_le_min (hv y) (hv (-y))

lemma sieve_spacing {α : Type} {p q d : ℕ} (hp : 0 < p) (hp' : p ≤ d)
    (hq : 0 < q) (a : α → ℕ) (B : Finset α) (h : ℕ) (N : ℕ)
    (hb : d ^ 10 * ((B ×ˢ B).filter fun z =>
      let y := (h : ZMod q) * ((a z.1 : ZMod q) - (a z.2 : ZMod q))
      N * min y.val (q - y.val) < d ^ 10 * q).card ≤ N ^ 2) :
    d ^ 10 * ((B ×ˢ B).filter fun z =>
      let y := (h : ZMod (p*q)) * ((a z.1 : ZMod (p*q)) - (a z.2 : ZMod (p*q)))
      N * min y.val (p*q - y.val) < d ^ 9 * (p*q)).card ≤ N ^ 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (p*q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz, hy⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz, ?_⟩
  let y := (h : ZMod (p*q)) * ((a z.1 : ZMod (p*q)) - (a z.2 : ZMod (p*q)))
  let x := (h : ZMod q) * ((a z.1 : ZMod q) - (a z.2 : ZMod q))
  have hxy : min x.val (q - x.val) ≤ min y.val (p*q - y.val) := by
    have hcast := circle_project (dvd_mul_left q p) y
    simpa only [y, x, map_mul, map_sub, map_natCast] using hcast
  change N * min x.val (q - x.val) < d ^ 10 * q
  calc
    _ ≤ N * min y.val (p*q - y.val) := Nat.mul_le_mul_left _ hxy
    _ < d ^ 9 * (p*q) := hy
    _ ≤ d ^ 9 * (d*q) := by gcongr
    _ = _ := by rw [← mul_assoc, ← pow_succ]

lemma sieve_idempotents {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    {N r : ℕ} (ι : Fin N ↪ ℕ) (hi : ∀ i, r ≤ ι i) :
    ∃ a : Fin N → ℕ, (∀ i, (∏ j ∈ range r, u j) ∣ a i) ∧
      ∀ i j, a i ≡ (if i = j then 1 else 0) [MOD u (ι j)] := by
  let s := range r ∪ univ.image ι
  let b := fun i : Fin N => Nat.chineseRemainderOfFinset
    (fun j => if ι i = j then 1 else 0) u s
    (fun j _ => (Nat.zero_lt_of_lt (hu j)).ne') (fun i _ j _ hij => hc i j hij)
  refine ⟨fun i => (b i).val, fun i => Nat.modEq_zero_iff_dvd.mp (modEq_product hc _ _ _ ?_), ?_⟩
  · intro j hj
    have hne := ne_of_gt ((mem_range.mp hj).trans_le (hi i))
    simpa only [if_neg hne] using (b i).property j (mem_union_left _ hj)
  · intro i j
    simpa only [EmbeddingLike.apply_eq_iff_eq] using
      (b i).property (ι j) (mem_union_right _ (mem_image_of_mem ι (mem_univ j)))

lemma prescribed_centre {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    {N r : ℕ} (ι : Fin N → ℕ) (hi : ∀ i, r ≤ ι i) (b : ℕ → ℕ) :
    ∃ c : ℕ, (∀ i < r, c ≡ b i [MOD u i]) ∧ ∀ j, u (ι j) ∣ c := by
  let s := range r ∪ univ.image ι
  let f := fun i => if i < r then b i else 0
  obtain ⟨c, h⟩ := Nat.chineseRemainderOfFinset f u s
    (fun i _ => (Nat.zero_lt_of_lt (hu i)).ne') (fun i _ j _ hij => hc i j hij)
  refine ⟨c, fun i hir => ?_, fun j => ?_⟩
  · simpa only [f, if_pos hir] using h i (mem_union_left _ (mem_range.mpr hir))
  · apply Nat.modEq_zero_iff_dvd.mp
    simpa only [f, if_neg (not_lt.mpr (hi j))] using
      h (ι j) (mem_union_right _ (mem_image_of_mem ι (mem_univ j)))

lemma block_from_sum {u : ℕ → ℕ} {N r L x c : ℕ} (ι : Fin N → ℕ)
    (a v : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) (b : ℕ → ℕ)
    (hc : ∀ i < r, c ≡ b i [MOD u i]) (hc' : ∀ j, u (ι j) ∣ c)
    (ha : ∀ i, (∏ j ∈ range r, u j) ∣ a i)
    (ha' : ∀ i j, a i ≡ (if i = j then 1 else 0) [MOD u (ι j)])
    (hs : ∀ j ∈ Icc 1 L, (∃ i < r, j ≡ b i [MOD u i]) ∨ ∃ t, v t = j)
    (hx : ((∏ i ∈ range r, u i) * (∏ i, u (ι i))) ∣ x + (c + ∑ i, v (σ i) * a i)) :
    ∀ j ∈ Icc 1 L, ∃ i, u i ∣ x + j := by
  intro j hj
  rcases hs j hj with ⟨i, hi, hji⟩ | ⟨t, rfl⟩
  · have hui : u i ∣ ∏ l ∈ range r, u l := dvd_prod_of_mem u (mem_range.mpr hi)
    have hz : (∑ k, v (σ k) * a k) ≡ 0 [MOD u i] := by
      exact Nat.modEq_zero_iff_dvd.mpr
        (dvd_sum fun k _ => dvd_mul_of_dvd_right (hui.trans (ha k)) _)
    have hy : c + ∑ k, v (σ k) * a k ≡ j [MOD u i] := by
      simpa only [add_zero] using ((hc i hi).trans hji.symm).add hz
    have hd := (dvd_mul_of_dvd_left hui (∏ i, u (ι i))).trans hx
    exact ⟨i, Nat.modEq_zero_iff_dvd.mp ((hy.add_left x).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))⟩
  · let i := σ.symm t
    have hi : σ i = t := σ.apply_symm_apply _
    have hui : u (ι i) ∣ ∏ l, u (ι l) := dvd_prod_of_mem (fun l => u (ι l)) (mem_univ i)
    have hz : (∑ k, v (σ k) * a k) ≡ (∑ k, v (σ k) * (if k = i then 1 else 0))
        [MOD u (ι i)] :=
      Nat.ModEq.sum fun k _ => (ha' k i).mul_left _
    have hy : c + ∑ k, v (σ k) * a k ≡ v t [MOD u (ι i)] := by
      simpa [mul_ite, hi] using (Nat.modEq_zero_iff_dvd.mpr (hc' i)).add hz
    have hd := (dvd_mul_of_dvd_right hui (∏ i ∈ range r, u i)).trans hx
    exact ⟨ι i, Nat.modEq_zero_iff_dvd.mp ((hy.add_left x).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))⟩

lemma block_from_spacing {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) {N r L R d q : ℕ}
    (ι a : Fin N → ℕ) (hi : ∀ i, r ≤ ι i)
    (hq : q = (∏ i ∈ range r, u i) * (∏ i, u (ι i)))
    (ha : ∀ i, (∏ j ∈ range r, u j) ∣ a i)
    (ha' : ∀ i j, a i ≡ (if i = j then 1 else 0) [MOD u (ι j)])
    (hd : 24 ≤ d) (hsize : d ^ 21 ≤ N)
    (hR : 0 < R) (hQ : 2 * R < q) (hH : q ^ 2 ≤ d ^ N * R ^ 2)
    (hD : L + 1 ≤ d * N)
    (hcount : (L : ℝ) * ∏ i ∈ range r, (1 - 1 / (u i : ℝ)) ≤ N)
    (hsp : ∀ h : ℕ, 0 < h → h < d ^ N → ∃ B : Finset (Fin N), N ≤ 2 * B.card ∧
      d ^ 10 * ((B ×ˢ B).filter fun p =>
        let y := (h : ZMod q) * ((a p.1 : ZMod q) - (a p.2 : ZMod q))
        N * min y.val (q - y.val) < d ^ 9 * q).card ≤ N ^ 2) :
    ∃ x : ℕ, 0 < x ∧ x < 2 * R ∧ ∀ j ∈ Icc 1 L, ∃ i, u i ∣ x + j := by
  have hN : 0 < N := lt_of_lt_of_le (pow_pos (by omega) _) hsize
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨b, T, hT, hcover, hcard⟩ := greedy_sieve hu r (Icc 1 L)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have ht : T ⊆ range (d * N) := fun j hj =>
    mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (mem_Icc.mp (hT hj)).2) hD)
  obtain ⟨v, hv, hvD, hvT⟩ := pad_offsets (Nat.le_mul_of_pos_left N (by omega : 0 < d)) ht (Nat.cast_le.mp (hcard.trans hcount))
  obtain ⟨c, hp, ht'⟩ := prescribed_centre hu hc ι hi b
  obtain ⟨σ, hpos, hlt⟩ := short_permutation (q := q) (R := R) (c : ZMod q)
    (fun i => (a i : ZMod q)) v (Fintype.card_fin N) hN hd hv hvD hR hQ hH
    (fun h hh hh' => by
      obtain ⟨B, hB, hclose⟩ := hsp h hh hh'
      exact ⟨B, hB, from_spacing (Fintype.card_fin N) hd le_rfl B
        (fun i j => (h : ZMod q) * ((a i : ZMod q) - (a j : ZMod q))) hclose⟩)
  refine ⟨_, hpos, hlt, block_from_sum ι a v σ b hp ht' ha ha' ?_ ?_⟩
  · intro j hj
    by_cases hjT : j ∈ T
    · exact Or.inr (hvT _ hjT)
    · exact Or.inl (hcover j hj hjT)
  · rw [← hq, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, neg_add_cancel]


/- Positivity here follows already from the strict inequality at an index
where the enumerating function attains its minimum. -/
lemma admissible {u : ℕ → ℕ} (h : IsGood u) :
    (∀ i, 1 < u i) ∧ 0 < ∏' i : ℕ, (1 - 1 / (u i : ℝ)) := by
  have hpos : 0 < ∏' i : ℕ, (1 - 1 / (u i : ℝ)) := by
    obtain ⟨j, hj⟩ := Nat.sInf_mem (Set.range_nonempty (A u))
    have hm : A u j ≤ A u (j+1) := hj.le.trans (Nat.sInf_le (Set.mem_range_self _))
    obtain ⟨X, hx, hjx⟩ := ((h.2.2.2 1 one_pos).and (eventually_gt_atTop (A u j))).exists
    have hp := (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hm)).trans_lt (hx _ hjx)
    exact inv_pos.mp (pos_of_mul_pos_right hp (by positivity))
  refine ⟨fun i => ?_, hpos⟩
  have h1 : u i ≠ 1 := by
    intro he
    exact hpos.ne' (tprod_of_exists_eq_zero ⟨i, by simp [he]⟩)
  have h0 : u i ≠ 0 := by
    intro he
    have hc := h.2.1 i (i + 2) (by omega)
    have hge : i + 2 ≤ u (i + 2) := h.1.id_le (i + 2)
    simp [he, Nat.Coprime] at hc
    omega
  omega

lemma survivors_infinite {u : ℕ → ℕ} (h : IsGood u) : (ASet u).Infinite := by
  classical
  intro hf
  let f := fun n : ℕ => 1 / (n : ℝ)
  have hs : Summable ((Set.range u).indicator f) := by
    apply summable_subtype_iff_indicator.mp
    exact (Equiv.ofInjective u h.1.injective).summable_iff.mp h.2.2.1
  have ht := summable_subtype_iff_indicator.mp (hf.summable f)
  have h0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  apply not_summable_one_div_on_primes
  refine (hs.add ht).of_nonneg_of_le (Set.indicator_nonneg fun i _ => h0 i) ?_
  intro p
  have hR := Set.indicator_nonneg (s := Set.range u) (fun i _ => h0 i) p
  have hA := Set.indicator_nonneg (s := ASet u) (fun i _ => h0 i) p
  change _ ≤ (Set.range u).indicator f p + (ASet u).indicator f p
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {q : ℕ | q.Prime} from hp)]
    by_cases hpr : p ∈ Set.range u
    · rw [Set.indicator_of_mem hpr]
      exact le_add_of_nonneg_right hA
    · have hpa : p ∈ ASet u := by
        intro i hi
        exact hpr ⟨i, (hp.eq_one_or_self_of_dvd _ hi).resolve_left
          ((admissible h).1 i).ne'⟩
      rw [Set.indicator_of_mem hpa]
      exact le_add_of_nonneg_left hR
  · rw [Set.indicator_of_notMem (show p ∉ {q : ℕ | q.Prime} from hp)]
    exact add_nonneg hR hA

lemma prod_increasing {u : ℕ → ℕ} (hu : ∀ i, 1 < u i) :
    StrictMono (fun n => ∏ i ∈ range n, u i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [prod_range_succ]
  exact lt_mul_of_one_lt_right (prod_pos fun i _ => Nat.zero_lt_of_lt (hu i)) (hu n)

lemma covered_gap {u : ℕ → ℕ} (h : IsGood u) {x L : ℕ} (hx : 0 < x)
    (hc : ∀ j ∈ Icc 1 L, ∃ i, u i ∣ x + j) :
    ∃ k, A u k ≤ x ∧ L ≤ A u (k + 1) - A u k := by
  classical
  have hi : (Set.ofPred fun n => n ∈ ASet u).Infinite := survivors_infinite h
  have hm : StrictMono (A u) := Nat.nth_strictMono hi
  have hex : ∃ j, x < A u j := ⟨x+1, (Nat.lt_succ_self _).trans_le (hm.id_le _)⟩
  have hlt := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    have h1 : 1 ∈ ASet u := fun i hi => ((admissible h).1 i).ne' (Nat.eq_one_of_dvd_one hi)
    obtain ⟨l, hl⟩ := Nat.subset_range_nth (p := fun n => n ∈ ASet u) h1
    have h0 : A u 0 ≤ 1 := (hm.monotone (Nat.zero_le l)).trans_eq hl
    intro he
    rw [he] at hlt
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hleft : A u k ≤ x := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  rw [hk] at hlt
  change x < A u (k+1) at hlt
  have hright : x + L < A u (k + 1) := by
    by_contra! hn
    obtain ⟨i, hi'⟩ := hc (A u (k+1) - x) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_of_le hlt.le] at hi'
    exact Nat.nth_mem_of_infinite hi (k+1) i hi'
  exact ⟨k, hleft, by omega⟩

lemma eventually_no_cover {u : ℕ → ℕ} (h : IsGood u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t' : ℕ in atTop, ∀ x L : ℕ, 0 < x → x < 2 * ∏ i ∈ range t', u i →
      (∀ j ∈ Icc 1 L, ∃ i, u i ∣ x + j) →
      (L : ℝ) < (1 + ε) * ((t' : ℝ) + 1) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ := by
  obtain ⟨hu, hρ⟩ := admissible h
  let P := fun n => ∏ i ∈ range n, u i
  have hP : StrictMono P := prod_increasing hu
  have ht : Tendsto (fun n => P (n+1)) atTop atTop :=
    hP.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (h.2.2.2 ε he)] with n hn
  intro x L hx hx' hc
  obtain ⟨k, hk, hl⟩ := covered_gap h hx hc
  have hxP : x < P (n+1) := by
    apply hx'.trans_le
    simp only [P, prod_range_succ, mul_comm _ (u n)]
    exact Nat.mul_le_mul_right _ (hu n)
  have htx : t u (P (n+1)) ≤ n+1 := by
    refine csSup_le ⟨n+1, show P (n+1) ≤ P (n+1) from le_rfl⟩ fun i hi => ?_
    exact hP.le_iff_le.mp hi
  have hlen : (L : ℝ) ≤ (A u (k+1) : ℝ) - A u k := by
    rw [le_sub_iff_add_le]
    have hm : A u k < A u (k+1) := Nat.nth_strictMono (survivors_infinite h) (Nat.lt_succ_self k)
    exact_mod_cast (show L + A u k ≤ A u (k+1) by omega)
  apply (hlen.trans_lt (hn k (hk.trans_lt hxP))).trans_le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (inv_pos.mpr hρ).le
  exact_mod_cast htx


lemma modulus_cap {m d t A : ℕ} {u : ℕ → ℕ} (hd : 24 ≤ d)
    (ht : d ≤ t) (hpoly : u t ≤ t ^ m)
    (hA : (2 * A) ^ 4 ≤ d * (u t) ^ 4) : 2 * A ≤ t ^ (m + 1) := by
  calc
    2 * A ≤ d * u t := by
      apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (4:ℕ) ≠ 0)).mp
      rw [mul_pow d (u t)]
      exact hA.trans (Nat.mul_le_mul_right _ (le_self_pow₀ (by omega) (by decide : (4 : ℕ) ≠ 0)))
    _ ≤ t * t ^ m := Nat.mul_le_mul ht hpoly
    _ = _ := (pow_succ' _ _).symm

/- The first product uses N = k*t late moduli and the initial period p.
The prefix product R of length (k-1)*t has at least (k-2)*t factors
no smaller than u t. This suffices for the comparison q² ≤ d^N R². -/
lemma height_saving {m d k b t A p : ℕ} {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hmono : StrictMono u) (hm : 2 ≤ m) (hb : 21 ≤ b) (hk : 32 * b * m ≤ k)
    (hd : 24 ≤ d) (ht : 2 ≤ t) (ht' : t ≤ d ^ (2*b))
    (hp : p ≤ d) (hpoly : u t ≤ t ^ m) (hA : (2 * A) ^ 4 ≤ d * (u t) ^ 4)
    (v : Fin (k * t) → ℕ) (hv : ∀ i, v i ≤ 2 * A) :
    (p * ∏ i, v i) ^ 2 ≤ d ^ (k * t) * (∏ i ∈ range ((k - 1) * t), u i) ^ 2 := by
  let R := ∏ i ∈ range ((k - 1) * t), u i
  have hk0 : 2 ≤ k := by nlinarith
  have hd' : 1 ≤ d := by omega
  have hlo : u t ^ ((k - 2) * t) ≤ R := by
    have he : (k - 1) * t = t + (k - 2) * t := by
      rw [show k - 1 = 1 + (k - 2) by omega, add_mul, one_mul]
    dsimp [R]
    rw [he, prod_range_add]
    have hpos : 0 < ∏ i ∈ range t, u i := prod_pos fun i _ => Nat.zero_lt_of_lt (hu i)
    apply le_trans _ (Nat.le_mul_of_pos_left _ hpos)
    simpa only [prod_const, card_range] using
      (prod_le_prod' (s := range ((k-2)*t)) (f := fun _ => u t)
        (g := fun i => u (t+i)) fun i _ => hmono.monotone (Nat.le_add_right t i))
  have hupper : u t ≤ d ^ (2 * b * m) := by
    rw [pow_mul]
    exact hpoly.trans (Nat.pow_le_pow_left ht' m)
  have hvt : ∏ i, v i ≤ (2 * A) ^ (k * t) := by
    simpa using prod_le_prod' (s := (univ : Finset (Fin (k*t))))
      (f := v) (g := fun _ => 2*A) fun i _ => hv i
  have he : (k * t) * 4 = (8 * t) + ((k - 2) * t) * 4 := by
    have hk2 : k = 2 + (k - 2) := by omega
    calc
      _ = (2 + (k - 2)) * t * 4 := by exact congrArg (fun x => x * t * 4) hk2
      _ = _ := by ring
  have hbudget : 4 + k * t + (2 * b * m) * (8 * t) ≤ 2 * (k * t) := by
    have hbm : 1 ≤ b * m := Nat.mul_pos (by omega) (by omega)
    have hkt := Nat.mul_le_mul_right t (show 16 * (b * m) + 2 ≤ k by linarith only [hbm, hk])
    nlinarith only [ht, hkt]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp
  calc
    _ = p ^ 4 * (∏ i, v i) ^ 4 := by rw [← pow_mul, mul_pow]
    _ ≤ d ^ 4 * ((2 * A) ^ (k * t)) ^ 4 := by gcongr
    _ = d ^ 4 * ((2 * A) ^ 4) ^ (k * t) := by rw [← pow_mul, Nat.mul_comm (k*t), pow_mul]
    _ ≤ d ^ 4 * (d * (u t) ^ 4) ^ (k * t) := by gcongr
    _ = d ^ (4 + k*t) * (u t ^ (8*t) * (u t ^ ((k-2)*t)) ^ 4) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm 4 (k*t), he, pow_add (u t), pow_mul (u t) ((k - 2) * t) 4,
        pow_add d, mul_assoc]
    _ ≤ d ^ (4 + k*t) * ((d ^ (2*b*m)) ^ (8*t) * R ^ 4) := by gcongr
    _ = d ^ (4 + k*t + (2*b*m)*(8*t)) * R ^ 4 := by rw [pow_add d (4+k*t), pow_mul d (2*b*m) (8*t), mul_assoc (d ^ (4+k*t))]
    _ ≤ d ^ (2 * (k*t)) * R ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hbudget)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 (k*t)]

lemma height_lower {k t p : ℕ} {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hmono : StrictMono u) (hk : 1 ≤ k) (ht : 2 ≤ t) (hp : 0 < p)
    (ι : Fin (k * t) → ℕ) (hi : ∀ i, k * t ≤ ι i) :
    2 * (∏ i ∈ range ((k - 1) * t), u i) < p * (∏ i, u (ι i)) := by
  have hu' := prod_increasing hu
  have he : (k - 1) * t + 1 < k * t := by
    have h := Nat.le_mul_of_pos_left t hk
    rw [Nat.sub_mul, one_mul]
    omega
  calc
    _ ≤ ∏ i ∈ range ((k - 1) * t + 1), u i := by
      rw [prod_range_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (hu _)
    _ < ∏ i ∈ range (k * t), u i := hu' he
    _ ≤ u (k*t) ^ (k*t) := by
      simpa using prod_le_prod' (s := range (k*t)) (f := u) (g := fun _ => u (k*t))
        fun i h => hmono.monotone (mem_range.mp h).le
    _ ≤ ∏ i, u (ι i) := by
      simpa using prod_le_prod' (s := (univ : Finset (Fin (k*t)))) (f := fun _ => u (k*t))
        (g := fun i => u (ι i)) fun i _ => hmono.monotone (hi i)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hp


lemma pick_period {u : ℕ → ℕ} (hu : ∀ i, 1 < u i) {k : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) (he : ρ = ∏' i : ℕ, (1 - 1 / (u i : ℝ))) :
    ∃ r : ℕ, let b := ∏ i ∈ range r, (1 - 1 / (u i : ℝ))
             0 ≤ b ∧ b ≤ 1 ∧ (((k : ℝ) - 1/2) * ρ⁻¹) * b ≤ k - 1/4 := by
  let a := ((k : ℝ) - 1/2) * ρ⁻¹
  have hlim : a * ρ < k - 1/4 := by
    dsimp [a]
    rw [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
    linarith
  obtain ⟨r, hr⟩ : ∃ r, a * (∏ i ∈ range r, (1 - 1 / (u i : ℝ))) < k - 1/4 := by
    by_cases hs : Multipliable (fun i => (1 - 1 / (u i : ℝ)))
    · rw [he] at hlim
      exact ((hs.tendsto_prod_tprod_nat.const_mul a).eventually (gt_mem_nhds hlim)).exists
    · refine ⟨0, ?_⟩
      rw [he, tprod_eq_one_of_not_multipliable hs] at hlim
      simpa only [range_zero, prod_empty] using hlim
  have hnn (i : ℕ) : 0 ≤ 1 - 1 / (u i : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (hu i).le) (by positivity))
  exact ⟨r, prod_nonneg fun i _ => hnn i, prod_le_one (fun i _ => hnn i)
    (fun i _ => sub_le_self _ (by positivity)), hr.le⟩

lemma choose_length {k d t : ℕ} (hk : 1 ≤ k) (ht : 4 ≤ t)
    {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hh : (((k : ℝ) - 1/2) * ρ⁻¹) * b ≤ k - 1/4)
    (hd : ((k : ℝ) - 1/2) * ρ⁻¹ + 2 ≤ d) :
    ∃ L : ℕ, L + 1 ≤ d * (k * t) ∧ (L : ℝ) * b ≤ ((k*t : ℕ) : ℝ) ∧
      (1 + 1 / (4 * (k : ℝ))) * ((((k-1)*t : ℕ) : ℝ) + 1) * ρ⁻¹ ≤ (L : ℝ) := by
  let a := ((k : ℝ) - 1/2) * ρ⁻¹
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ha : 0 ≤ a := mul_nonneg (by linarith) (by positivity)
  let L := ⌈a * t⌉₊
  have hlo : a * t ≤ (L : ℝ) := Nat.le_ceil _
  have hup : (L : ℝ) < a * t + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨L, ?_, ?_, ?_⟩
  · change a + 2 ≤ (d : ℝ) at hd
    have h1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) t)
    have h2 : (d : ℝ) * t ≤ (d : ℝ) * ((k : ℝ) * t) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk') (by positivity)
    exact_mod_cast (show (L : ℝ) + 1 ≤ (d : ℝ) * ((k : ℝ) * t) by
      linarith only [h1, h2, ht', hup])
  · change a * b ≤ (k : ℝ) - 1/4 at hh
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right hup.le hb, ht', hb']
  · rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
    apply le_trans _ hlo
    dsimp [a]
    rw [mul_right_comm _ ρ⁻¹]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hupper : ((k : ℝ) - 1) * t + 1 ≤ (k : ℝ) * t := by linarith
    have hh' := mul_le_mul_of_nonneg_left hupper
      (show 0 ≤ 1 / (4 * (k : ℝ)) by positivity)
    have hke : (k : ℝ) ≠ 0 := by linarith
    rw [show 1 / (4 * (k : ℝ)) * (k * t : ℝ) = (t : ℝ) / 4 by field_simp] at hh'
    linarith only [hh', ht']


theorem main : H1 → H2 → OMA.R_Erdos1101_erdos_1101_parts_i_R1.H2 := by
  intro pool spread u good m hm poly
  obtain ⟨hu, hρ⟩ := admissible good
  let ρ := ∏' i : ℕ, (1 - 1 / (u i : ℝ))
  change 0 < ρ at hρ
  obtain ⟨b, k, hb0, hk, hspread⟩ := spread m hm
  have hk' : 2 ≤ k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  let ε : ℝ := 1 / (4 * (k : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r, hb, hb', hratio⟩ := pick_period (k := k) hu hρ rfl
  let p := ∏ i ∈ range r, u i
  have hp : 0 < p := prod_pos fun i _ => Nat.zero_lt_of_lt (hu i)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (eventually_no_cover good hε)
  obtain ⟨U, hU⟩ := eventually_atTop.mp poly
  obtain ⟨V, hV⟩ := eventually_atTop.mp hspread
  obtain ⟨C, hC⟩ := exists_nat_gt (((k : ℝ) - 1/2) * ρ⁻¹ + 2)
  obtain ⟨e,t',A,he,hA,ht,ht',hcost,f,hf⟩ :=
    pool u good.1 hu good.2.1 m hm poly k b (24 + C + V + U + Y + r + p) hk1 hb0
  let d := e ^ (32 * m)
  let N := k * t'
  let s := (k - 1) * t'
  have hed : e ≤ d := le_self_pow₀ (by omega) (by omega)
  have h21 : d ^ 21 ≤ t' := (Nat.pow_le_pow_right (by omega) hb0).trans ht
  have hdt : d ≤ t' := (le_self_pow₀ (by omega : 1 ≤ d) (by decide : 21 ≠ (0:ℕ))).trans h21
  have htn : t' ≤ N := Nat.le_mul_of_pos_left _ hk1
  have hts : t' ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  have hd : 24 ≤ d := by omega
  have hup : u t' ≤ t' ^ m := hU t' (by omega)
  have hcap : 2 * A ≤ t' ^ (m + 1) := modulus_cap hd hdt hup hcost
  let v := fun i => u (f i)
  have hv (i) : 1 < v i ∧ t' ≤ (v i).minFac ∧ A ≤ v i ∧ v i ≤ 2 * A :=
    ⟨hu _, (hf i).2⟩
  obtain ⟨g,hsel⟩ := hV e (by omega) t' ht ht' A hA hcap v
    (fun i j hij => good.2.1 _ _ (f.injective.ne hij)) hv
  let ι := g.trans f
  have hι (i) : N ≤ ι i := (hf (g i)).1
  have hri (i) : r ≤ ι i := (show r ≤ N by omega).trans (hι i)
  obtain ⟨a,ha,ha'⟩ := sieve_idempotents hu good.2.1 ι hri
  have hdv (i) : d ≤ v (g i) :=
    hdt.trans ((hv _).2.1.trans (Nat.minFac_le (Nat.zero_lt_of_lt (hv _).1)))
  have hsp := fraction_spacing (fun i => v (g i)) a rfl
    (fun i j hij => good.2.1 _ _ (ι.injective.ne hij)) ha' hdv hsel
  let q := p * ∏ i, v (g i)
  have hv0 : 0 < ∏ i, v (g i) := prod_pos fun i _ => Nat.zero_lt_of_lt (hv _).1
  let R := ∏ i ∈ range s, u i
  have hR : 0 < R := prod_pos fun i _ => Nat.zero_lt_of_lt (hu i)
  have hQ : 2*R < q := height_lower hu good.1 hk1 (by omega) hp ι hι
  have hH : q ^ 2 ≤ d ^ N * R ^ 2 :=
    height_saving hu good.1 hm hb0 hk hd (by omega) ht' (by omega : p ≤ d) hup hcost
      (fun i => v (g i)) (fun i => (hf (g i)).2.2.2)
  obtain ⟨L, hD, hcount, hlong⟩ := choose_length (d := d) (t := t') hk1 (by omega)
    hρ hb hb' hratio (hC.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨x, hx, hxr, hc⟩ := block_from_spacing hu good.2.1 (q := q) ι a
    hri rfl ha ha' hd (h21.trans htn) hR hQ hH hD hcount (by
      intro h hh hh'
      obtain ⟨B, hB, hclose⟩ := hsp h hh hh'
      exact ⟨B, hB, sieve_spacing hp (by omega) hv0 a B h N hclose⟩)
  exact (hY s (by omega) x L hx hxr hc).not_ge hlong

end OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R2
