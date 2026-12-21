import OMAReductions.R_Green17_green_17_variants_bklm_R2

/-!
Quantitative inverse theorem for the swap average over the ternary cube.
The target, Bernoulli moments and patch-sum identity come from the merged reduction
reductions/Green17.green_17.variants.bklm.R2.lean, credited to @survexman.
SPDX-License-Identifier: Apache-2.0

For the bounded prefix, the event that the free set is empty suffices. For the
unbounded tail, the product test gives an initial estimate with error one half.
A random cut produces two slices. Combining equally normalized slices with a
uniform fourth root of unity improves the error coefficient by a factor of four
fifths. The cost multiplying the expected squared product correlation is at most
eight per cut. Iteration and composition of the Bernoulli restrictions give the
stated threshold uniformly in the dimension.
-/

namespace InverseRestriction

private abbrev wt {n : ℕ} (α : ℝ) (J : Finset (Fin n)) :=
  α ^ J.card * (1 - α) ^ (n - J.card)

private def sub {n : ℕ} (J : Finset (Fin n)) (x z : 𝔽₃ n) : 𝔽₃ n :=
  fun i ↦ if i ∈ J then x i else z i

private noncomputable def swap {n : ℕ} (α : ℝ) (f : 𝔽₃ n → ℝ) :=
  ∑ J : Finset (Fin n), wt α J *
    ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
      f (sub J x z) * f (sub J y z) *
      f (sub J (fun i ↦ if s i then y i else x i) z) *
      f (sub J (fun i ↦ if s i then x i else y i) z)) / (54 : ℝ)^n)

private noncomputable def good {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) (J : Finset (Fin n)) :=
  {z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ, (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
      δ ≤ ‖(∑ w : 𝔽₃ n, (f (sub J w z) : ℂ) * ∏ i ∈ J, P i (w i)) / (3 : ℂ)^n‖}

private noncomputable def hit {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) :=
  ∑ J : Finset (Fin n), wt δ J * ((good δ f J).ncard / (3 : ℝ)^n)

private lemma four_le {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    a*b*c*d ≤ |a| := by
  apply (le_abs_self _).trans
  simp only [abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hd).trans <|
    (mul_le_of_le_one_right (by positivity) hc).trans (mul_le_of_le_one_right (abs_nonneg _) hb)

private lemma swap_mean {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    swap α f ≤ (∑ x, |f x|) / (3 : ℝ)^n := by
  have hw : ∀ J : Finset (Fin n), 0 ≤ wt α J :=
    fun J ↦ mul_nonneg (pow_nonneg hα _) (pow_nonneg (sub_nonneg.mpr hα1) _)
  have hh : ∀ J : Finset (Fin n),
    (∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ _y : 𝔽₃ n, ∑ _s : Fin n → Bool, |f (sub J x z)|) /
      (54:ℝ)^n = (∑ x, |f x|) / (3:ℝ)^n := by
    intro J
    have hp : (∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, |f (sub J x z)|) = 3^n * ∑ x, |f x| :=
      Green17BklmR1.sum_patch_eq J (fun x ↦ |f x|)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.mul_sum, hp]
    field_simp
    have hn : (54:ℝ)^n = 3^n * 2^n * 3^n * 3^n := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    rw [hn]
    simp only [ZMod.card, Nat.cast_ofNat]
    ring
  unfold swap
  calc
    _ ≤ ∑ J : Finset (Fin n), wt α J * ((∑ x, |f x|) / (3:ℝ)^n) := by
      apply Finset.sum_le_sum
      intro J _
      apply mul_le_mul_of_nonneg_left _ (hw J)
      rw [← hh J]
      apply div_le_div_of_nonneg_right _ (by positivity)
      repeat' apply Finset.sum_le_sum; intro _ _
      exact four_le (hf _) (hf _) (hf _)
    _ = _ := by rw [← Finset.sum_mul, (Green17BklmR1.bernoulli_subset_moments n α).1, one_mul]

private lemma empty_good {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) :
    good δ f ∅ = {z | δ ≤ |f z|} := by
  ext z
  have hz (w : 𝔽₃ n) : sub ∅ w z = z := by funext i; simp [sub]
  simp only [good, hz, Finset.prod_empty, mul_one,
    Finset.sum_const, Finset.card_univ, Green17BklmR1.card_F3, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, Set.mem_ofPred_eq]
  have hh : (3 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_left₀ _ hh, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨fun ⟨_,_,h⟩ ↦ h, fun h ↦ ⟨fun _ _ ↦ 0, by simp, h⟩⟩

private lemma mass_large {n : ℕ} {η δ : ℝ} (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hδ : 0 ≤ δ) (he : η ≤ (∑ x, |f x|) / (3:ℝ)^n) :
    η - δ ≤ (good δ f ∅).ncard / (3:ℝ)^n := by
  classical
  let A := Finset.univ.filter (fun x : 𝔽₃ n ↦ δ ≤ |f x|)
  have hA : (good δ f ∅).ncard = A.card := by
    rw [empty_good, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp [A]
  rw [hA, le_div_iff₀ (by positivity)]
  have hsum : (∑ x, |f x|) ≤ ∑ x : 𝔽₃ n, (δ + if x ∈ A then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ A
    · simp only [if_pos hx]; linarith [hf x]
    · have : ¬ δ ≤ |f x| := by simpa [A] using hx
      simp [hx]; linarith
  simp [Finset.sum_add_distrib] at hsum
  have := (le_div_iff₀ (by positivity : (0:ℝ) < 3^n)).mp he
  linarith

private lemma finite_prefix {n : ℕ} {δ η α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hδη : 4 * δ ≤ η) (hn : (n:ℝ)*δ ≤ 1/2)
    (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1) (he : η ≤ swap α f) : δ ≤ hit δ f := by
  have hp := mass_large f hf hδ.le (he.trans (swap_mean hα hα1 f hf))
  have hw : 1/2 ≤ (1-δ)^n := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) n
    simpa only [← sub_eq_add_neg] using (show (1:ℝ)/2 ≤ (1 + -δ)^n by linarith)
  have hg : 0 ≤ ((good δ f ∅).ncard : ℝ) / 3^n := by positivity
  calc
    δ ≤ wt δ (∅ : Finset (Fin n)) * ((good δ f ∅).ncard / (3:ℝ)^n) := by
      simp only [wt, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) hg]
    _ ≤ _ := by
      apply Finset.single_le_sum (f := fun J : Finset (Fin n) ↦
        wt δ J * ((good δ f J).ncard / (3:ℝ)^n)) _ (Finset.mem_univ _)
      intro J _
      have : 0 ≤ 1-δ := by linarith
      unfold wt
      positivity

end InverseRestriction
namespace ProductTest
open scoped ComplexConjugate BigOperators
private abbrev Cube (n : ℕ) := Fin n → ZMod 3
private abbrev Mask (n : ℕ) := Fin n → Bool
private noncomputable abbrev mean {A K : Type} [Fintype A] [AddCommMonoid K] [Module ℚ≥0 K]
    (f : A → K) := 𝔼 x, f x

private def choose {n : ℕ} (s : Mask n) (x y : Cube n) : Cube n :=
  fun i ↦ if s i then x i else y i

private def exchange {n : ℕ} (s : Mask n) : Cube n × Cube n ≃ Cube n × Cube n where
  toFun p := (choose s p.1 p.2, choose s p.2 p.1)
  invFun p := (choose s p.1 p.2, choose s p.2 p.1)
  left_inv p := by ext i <;> cases hs : s i <;> simp [choose, hs]
  right_inv p := by ext i <;> cases hs : s i <;> simp [choose, hs]

private def flip {n : ℕ} : Mask n ≃ Mask n where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

private noncomputable def mix {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) : ℂ :=
  mean fun s : Mask n ↦ u (choose s x y) * v (choose s y x)

private lemma mix_comm {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) :
    mix u v x y = mix v u x y := by
  apply Fintype.expect_equiv flip
  intro s
  have h (x y : Cube n) : choose (flip s) x y = choose s y x := by
    funext i
    cases hs : s i <;> simp [choose, flip, hs]
  simp [h, mul_comm]

private noncomputable def energy {A : Type} [Fintype A] (u : A → ℂ) := ∑ x, Complex.normSq (u x)
private noncomputable def pair {n : ℕ} (u v : Cube n → ℂ) :=
  ∑ p : Cube n × Cube n, Complex.normSq (mix u v p.1 p.2)

private lemma real_mean_sq {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean f ^ 2 ≤ mean (fun x ↦ f x ^ 2) := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x, f x) ^ 2 ≤ (Fintype.card A : ℝ) * ∑ x, f x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f))
  simp only [mean, Fintype.expect_eq_sum_div_card, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hc) hc).2
  nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

private lemma normSq_mean {A : Type} [Fintype A] [Nonempty A] (f : A → ℂ) :
    Complex.normSq (mean f) ≤ mean (fun x ↦ Complex.normSq (f x)) := by
  have hr := real_mean_sq (fun x ↦ (f x).re)
  have hi := real_mean_sq (fun x ↦ (f x).im)
  have hR : (mean f).re = mean (fun x ↦ (f x).re) := by
    simp [mean, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  have hI : (mean f).im = mean (fun x ↦ (f x).im) := by
    simp [mean, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  simp only [Complex.normSq_apply, ← sq, mean, Finset.expect_add_distrib, hR, hI] at *
  linarith

private lemma orbit_sum {n : ℕ} (s : Mask n) (F : Cube n → Cube n → ℝ) :
    (∑ p : Cube n × Cube n, F (choose s p.1 p.2) (choose s p.2 p.1)) =
    ∑ p : Cube n × Cube n, F p.1 p.2 := Fintype.sum_equiv (exchange s) _ _ (fun _ ↦ rfl)

private lemma mix_sym {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) :
    mix u v x y = mean (fun s : Mask n ↦
      (u (choose s x y) * v (choose s y x) + v (choose s x y) * u (choose s y x)) / 2) := by
  simp only [mean, ← Finset.expect_div, Finset.expect_add_distrib]
  change mix u v x y = (mix u v x y + mix v u x y) / 2
  rw [mix_comm v u]
  ring

private lemma pair_bound {n : ℕ} (u v : Cube n → ℂ) :
    2 * pair u v ≤ energy u * energy v + Complex.normSq (∑ x, u x * conj (v x)) := by
  let F (x y : Cube n) := (u x * v y + v x * u y) / 2
  have hb : pair u v ≤ ∑ p : Cube n × Cube n, Complex.normSq (F p.1 p.2) := by
    calc
      _ ≤ ∑ p : Cube n × Cube n, mean (fun s : Mask n ↦
            Complex.normSq (F (choose s p.1 p.2) (choose s p.2 p.1))) := by
        unfold pair
        apply Finset.sum_le_sum
        intro p _
        rw [mix_sym]
        exact normSq_mean _
      _ = _ := by
        unfold mean
        rw [← Finset.expect_sum_comm]
        simp only [orbit_sum _ (fun a b ↦ Complex.normSq (F a b)), Fintype.expect_const]
  have he : 2 * (∑ p : Cube n × Cube n, Complex.normSq (F p.1 p.2)) =
      energy u * energy v + Complex.normSq (∑ x, u x * conj (v x)) := by

    let t (x : Cube n) := u x * conj (v x)
    have hpoint (x y : Cube n) :
        4 * Complex.normSq (F x y) = Complex.normSq (u x) * Complex.normSq (v y) +
          Complex.normSq (v x) * Complex.normSq (u y) + 2 * (t x * conj (t y)).re := by
      have hc : u x * v y * conj (v x * u y) = t x * conj (t y) := by
        simp [t, mul_comm, mul_left_comm, mul_assoc]
      unfold F
      rw [Complex.normSq_div, Complex.normSq_add, hc, Complex.normSq_mul, Complex.normSq_mul]
      norm_num [Complex.normSq_ofNat]
      ring
    have hcross : ∑ x, ∑ y, (t x * conj (t y)).re = Complex.normSq (∑ x, t x) := by
      have hh := congrArg Complex.re (Complex.mul_conj (∑ x, t x))
      rw [Finset.sum_comm]
      simpa [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum] using hh
    have hh : 4 * (∑ p : Cube n × Cube n, Complex.normSq (F p.1 p.2)) =
        energy u * energy v + energy v * energy u + 2 * Complex.normSq (∑ x, t x) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, hpoint, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hcross, energy]
    dsimp [t] at hh
    linarith
  linarith

private lemma unit_energy {I : Type} [Fintype I] [DecidableEq I] (U : Matrix.unitaryGroup I ℂ)
    (v : I → ℂ) : energy ((U : Matrix I I ℂ).mulVec v) = energy v := by
  let M : Matrix I Unit ℂ := fun i _ ↦ v i
  have he (m : Matrix I Unit ℂ) : ((m.conjTranspose * m) () ()).re =
      energy (fun i ↦ m i ()) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re, energy]
  have hmat : ((U.val * M).conjTranspose * (U.val * M)) = M.conjTranspose * M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val.conjTranspose U.val M,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]
  have h := congrArg (fun m : Matrix Unit Unit ℂ ↦ (m () ()).re) hmat
  change (((U.val * M).conjTranspose * (U.val * M)) () ()).re = ((M.conjTranspose * M) () ()).re at h
  rw [he, he] at h
  exact h

private lemma row_energy {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (U : Matrix.unitaryGroup I ℂ) (v : Matrix I A ℂ) :
    ∑ i, energy ((U.val * v) i) = ∑ i, energy (v i) := by
  unfold energy
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset A))]
  apply Finset.sum_congr rfl
  intro x _
  exact unit_energy U (fun i ↦ v i x)

private lemma rows_orthogonal {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (v : Matrix I A ℂ) : ∃ U : Matrix.unitaryGroup I ℂ,
      ∀ i j, i ≠ j → ∑ x, (U.val * v) i x * conj ((U.val * v) j x) = 0 := by
  let H := Matrix.isHermitian_mul_conjTranspose_self v
  refine ⟨star H.eigenvectorUnitary, ?_⟩
  let U := star H.eigenvectorUnitary
  have h := H.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  have h' : (U.val * v) * (U.val * v).conjTranspose =
      Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) := by
    rw [Matrix.conjTranspose_mul]
    convert h using 1
    simp [U, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]
  intro i j hij
  have he := congrFun (congrFun h' i) j
  simpa [Matrix.mul_apply, Matrix.diagonal, hij, U, Complex.star_def, mul_comm] using he

private lemma mean_sum {I A : Type} [Fintype I] [Fintype A] (h : I → A → ℂ) :
    (mean fun a ↦ ∑ i, h i a) = ∑ i, mean (h i) := Finset.expect_sum_comm ..

private lemma mix_linear {n : ℕ} {I : Type} [Fintype I]
    (u : I → Cube n → ℂ) (w : I → ℂ) (v : Cube n → ℂ) (x y : Cube n) :
    mix (fun a ↦ ∑ i, w i * u i a) v x y = ∑ i, w i * mix (u i) v x y := by
  unfold mix
  simp only [Finset.sum_mul, mul_assoc, mean_sum, mean, Finset.mul_expect]

private lemma pair_rotate {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (v : Matrix I (Cube n) ℂ) :
    (∑ i, ∑ j, pair ((U.val * v) i) ((U.val * v) j)) = ∑ i, ∑ j, pair (v i) (v j) := by
  have oneSide (h : Cube n → ℂ) : (∑ i, pair ((U.val * v) i) h) = ∑ i, pair (v i) h := by
    unfold pair
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset I))
      (t := (Finset.univ : Finset (Cube n × Cube n)))]
    apply Finset.sum_congr rfl
    intro xy _
    change (∑ i, Complex.normSq (mix (fun x ↦ ∑ j, U.val i j * v j x) h xy.1 xy.2)) = _
    apply Eq.trans _ (unit_energy U (fun i ↦ mix (v i) h xy.1 xy.2))
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg Complex.normSq (mix_linear v (U.val i) h xy.1 xy.2)
  have ps (f g : Cube n → ℂ) : pair f g = pair g f := by simp only [pair, mix_comm f g]
  rw [Finset.sum_comm]
  simp_rw [oneSide]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [ps (v i)] using oneSide (v i)

private lemma sum_cons {A R : Type} [Fintype A] [AddCommMonoid R] {n : ℕ}
    (F : (Fin (n+1) → A) → R) :
    ∑ x, F x = ∑ a : A, ∑ y : Fin n → A, F (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type (fun v : A × (Fin n → A) ↦ F (Fin.cons v.1 v.2))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ A)).symm _ _ (fun x ↦ by simp)

private lemma mean_cons {n : ℕ} (F : Mask (n+1) → ℂ) :
    mean F = mean (fun a : Bool ↦ mean (fun s : Mask n ↦ F (Fin.cons a s))) := by
  simp only [mean, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
  rw [sum_cons F]
  congr 1
  simp [Mask, pow_succ]

private lemma choose_cons {n : ℕ} (s : Mask n) (a b : ZMod 3) (t : Bool) (x y : Cube n) :
    choose (Fin.cons t s) (Fin.cons a x) (Fin.cons b y) =
      Fin.cons (if t then a else b) (choose s x y) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [choose, Fin.cons_zero, Fin.cons_succ]

private def slices {n : ℕ} (f : Cube (n+1) → ℂ) : Matrix (ZMod 3) (Cube n) ℂ :=
  fun a x ↦ f (Fin.cons a x)

private lemma mix_cons {n : ℕ} (f : Cube (n+1) → ℂ) (a b : ZMod 3) (x y : Cube n) :
    mix f f (Fin.cons a x) (Fin.cons b y) = mix (slices f a) (slices f b) x y := by
  unfold mix
  rw [mean_cons]
  simp only [choose_cons]
  trans mean (fun _t : Bool ↦ mix (slices f a) (slices f b) x y)
  · apply Finset.expect_congr rfl
    intro t _
    cases t
    · exact mix_comm (slices f b) (slices f a) x y
    · rfl
  · exact Fintype.expect_const _

private lemma pair_cons {n : ℕ} (f : Cube (n+1) → ℂ) :
    pair f f = ∑ a, ∑ b, pair (slices f a) (slices f b) := by
  unfold pair
  simp only [Fintype.sum_prod_type]
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [sum_cons (fun y : Cube (n+1) ↦ _)]
  rw [Finset.sum_comm]
  simp only [mix_cons]

private noncomputable def testing {n : ℕ} (f : Cube n → ℂ) (M : ℝ) : Prop :=
  ∀ P : Fin n → ZMod 3 → ℂ, (∀ i, energy (P i) ≤ 1) →
    Complex.normSq (∑ x, f x * ∏ i, P i (x i)) ≤ M

private lemma row_test {n : ℕ} {f : Cube (n+1) → ℂ} {M : ℝ} (h : testing f M)
    (U : Matrix.unitaryGroup (ZMod 3) ℂ) (a : ZMod 3) :
    testing ((U.val * slices f) a) M := by
  intro P hP
  let Q : Fin (n+1) → ZMod 3 → ℂ := Fin.cons (α := fun _ ↦ ZMod 3 → ℂ) (U.val a) P
  have hu : energy (U.val a) = 1 := by
    have hh := congrFun (congrFun (Unitary.coe_mul_star_self U) a) a
    have hr := congrArg Complex.re hh
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.re_sum, energy, Matrix.one_apply] using hr
  have hQ : ∀ i, energy (Q i) ≤ 1 := by
    intro i
    exact Fin.cases (by simpa [Q] using hu.le) (fun j ↦ by simpa [Q] using hP j) i
  have ht := h Q hQ
  apply le_trans (le_of_eq ?_) ht
  congr 1
  rw [sum_cons]
  simp only [Fin.prod_univ_succ, Q, Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply,
    Finset.sum_mul, slices]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

/- Diagonalize the Gram matrix of the first-coordinate slices. The mixed estimate
controls the off-diagonal terms and induction handles the diagonal terms. -/
private lemma strong_product_test {n : ℕ} (f : Cube n → ℂ) (M : ℝ) (h : testing f M) :
    2 * pair f f ≤ energy f ^ 2 + M * energy f := by
  induction n with
  | zero =>
    have hh := h (fun _ _ ↦ 0) (by simp [energy])
    have hc (a : Cube 0) : a = default := Subsingleton.elim _ _
    simp [pair, energy, mix, mean, hc (choose _ _ _)] at hh ⊢
    let x0 : Cube 0 := fun _ ↦ 0
    have hfc (x : Cube 0) : f x = f x0 := congrArg f (Subsingleton.elim _ _)
    simp only [hfc] at hh ⊢
    calc
      _ = Complex.normSq (f x0) ^ 2 + Complex.normSq (f x0) * Complex.normSq (f x0) := by ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hh (Complex.normSq_nonneg _))
  | succ n ih =>
    obtain ⟨U, ho⟩ := rows_orthogonal (slices f)
    let v := U.val * slices f
    have he : energy f = ∑ i, energy (v i) := by
      dsimp only [v]
      rw [row_energy]
      exact sum_cons _
    have hp : pair f f = ∑ i, ∑ j, pair (v i) (v j) := by
      rw [pair_cons, ← pair_rotate U]
    rw [he, hp]
    have hij (i j : ZMod 3) : 2 * pair (v i) (v j) ≤ energy (v i) * energy (v j) +
        if i = j then M * energy (v i) else 0 := by
      by_cases h' : i = j
      · subst j
        simpa [sq] using ih (v i) (row_test h U i)
      · simpa [h', ho i j h', v] using pair_bound (v i) (v j)
    calc
      _ = ∑ i, ∑ j, 2 * pair (v i) (v j) := by simp [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hij i j))
      _ = _ := by simp [Finset.sum_add_distrib, sq, ← Finset.mul_sum, ← Finset.sum_mul]

private noncomputable def twonorm {n : ℕ} (f : Cube n → ℂ) : ℝ := mean (fun x ↦ Complex.normSq (f x))
private noncomputable def stat {n : ℕ} (f g : Cube n → ℂ) : ℝ :=
  mean (fun p : Cube n × Cube n ↦ Complex.normSq (mix f g p.1 p.2))

private def act {n : ℕ} (s : Mask n) (p : Cube n × Cube n) := exchange s p
private def toggle {n : ℕ} (s : Mask n) : Mask n ≃ Mask n where
  toFun t i := (s i == t i)
  invFun t i := (s i == t i)
  left_inv t := by funext i; change ((s i == (s i == t i)) = t i); cases s i <;> cases t i <;> rfl
  right_inv t := by funext i; change ((s i == (s i == t i)) = t i); cases s i <;> cases t i <;> rfl

private lemma act_comp {n : ℕ} (s t : Mask n) (p : Cube n × Cube n) :
    act t (act s p) = act (toggle s t) p := by
  ext i <;> cases hs : s i <;> cases ht : t i <;> simp [act, exchange, toggle, choose, hs, ht]

private noncomputable def pr {n : ℕ} (F : Cube n × Cube n → ℂ) (p : Cube n × Cube n) :=
  mean fun s : Mask n ↦ F (act s p)

private lemma pr_invar {n : ℕ} (F : Cube n × Cube n → ℂ) (s : Mask n) (p : Cube n × Cube n) :
    pr F (act s p) = pr F p := by
  unfold pr
  exact Fintype.expect_equiv (toggle s) _ _ (fun t ↦ congrArg F (act_comp s t p))

private lemma conj_mean {A : Type} [Fintype A] (f : A → ℂ) : conj (mean f) = mean (fun a ↦ conj (f a)) := by
  simp [mean, Fintype.expect_eq_sum_div_card]

private lemma re_mean {A : Type} [Fintype A] [Nonempty A] (f : A → ℂ) : (mean f).re = mean (fun a ↦ (f a).re) := by
  simp [mean, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

private lemma mean_comm {A B K : Type} [Fintype A] [Fintype B] [AddCommMonoid K] [Module ℚ≥0 K]
    (f : A → B → K) : (mean fun a ↦ mean (f a)) = mean (fun b ↦ mean (fun a ↦ f a b)) :=
  Finset.expect_comm ..

private lemma pr_energy {n : ℕ} (F : Cube n × Cube n → ℂ) :
    mean (fun p ↦ Complex.normSq (pr F p)) = (mean fun p ↦ conj (F p) * pr F p).re := by
  rw [re_mean]
  have hcross : (mean fun p ↦ conj (pr F p) * pr F p) = mean (fun p ↦ conj (F p) * pr F p) := by
    calc
      _ = mean (fun p ↦ mean (fun s ↦ conj (F (act s p)) * pr F p)) := by
        congr 1
        funext p
        calc
          _ = (mean fun s ↦ conj (F (act s p))) * pr F p := by rw [← conj_mean]; rfl
          _ = _ := Finset.expect_mul ..
      _ = mean (fun s ↦ mean (fun p ↦ conj (F (act s p)) * pr F p)) := mean_comm _
      _ = _ := by
        rw [← Fintype.expect_const (ι := Mask n) (mean fun p ↦ conj (F p) * pr F p)]
        apply Finset.expect_congr rfl
        intro s _
        apply Fintype.expect_equiv (exchange s)
        intro p
        change _ = conj (F (act s p)) * pr F (act s p)
        rw [pr_invar]
  have hh := congrArg Complex.re hcross
  simpa only [re_mean, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using hh

private lemma mixed_pr {n : ℕ} (u v : Cube n → ℂ) :
    stat u v = (mean fun p : Cube n × Cube n ↦
      conj (u p.1 * v p.2) * mix u v p.1 p.2).re := pr_energy (fun p ↦ u p.1 * v p.2)

private lemma normalized_test {n : ℕ} (f : Cube n → ℂ) (M : ℝ)
    (h : ∀ P : Fin n → ZMod 3 → ℂ, (∀ i, energy (P i) ≤ 3) →
       Complex.normSq (mean fun x ↦ f x * ∏ i, P i (x i)) ≤ M) :
    2 * stat f f ≤ twonorm f ^ 2 + M * twonorm f := by
  let d := (3:ℝ)^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : (Fintype.card (Cube n) : ℝ) = d := by simp [Cube,d]
  have ht : testing f (M*d) := by
    intro P hP
    let k : ℂ := Real.sqrt 3
    have hk : Complex.normSq k = 3 := by simp [k, Complex.normSq_ofReal, Real.mul_self_sqrt]
    let Q (i : Fin n) (a : ZMod 3) := k * P i a
    have hQ (i : Fin n) : energy (Q i) ≤ 3 := by
      simp only [Q, energy, Complex.normSq_mul, hk, ← Finset.mul_sum]
      linarith [show (∑ x, Complex.normSq (P i x)) ≤ 1 from hP i]
    have hh := h Q hQ
    simp only [mean, Fintype.expect_eq_sum_div_card, Q, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
    have he : (∑ x : Cube n, f x * (k ^ n * ∏ i, P i (x i))) =
        k ^ n * (∑ x, f x * ∏ i, P i (x i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [he, Complex.normSq_div, Complex.normSq_mul, map_pow, hk] at hh
    have hnorm : Complex.normSq (Fintype.card (Cube n) : ℂ) = d*d := by
      change Complex.normSq ((Fintype.card (Cube n) : ℝ) : ℂ) = _
      rw [Complex.normSq_ofReal, hc]
    rw [hnorm] at hh
    apply le_of_mul_le_mul_left (a := d) _ hd
    have := (div_le_iff₀ (mul_pos hd hd)).mp hh
    dsimp [d] at *
    linarith
  have hh := strong_product_test f (M*d) ht
  have hstat : stat f f = pair f f / (d*d) := by
    simp [stat, pair, mean, Fintype.expect_eq_sum_div_card, d]
  have htwo : twonorm f = energy f/d := by simp [twonorm, energy, mean, Fintype.expect_eq_sum_div_card, d]
  rw [hstat, htwo]
  field_simp
  nlinarith

private lemma mean_prod {A B K : Type} [Fintype A] [Fintype B] [Field K] [CharZero K]
    (F : A × B → K) : mean F = mean (fun a ↦ mean (fun b ↦ F (a,b))) := by
  simp [mean, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm]

private lemma mean_factors {A K : Type} [Fintype A] [Field K] [CharZero K] {n : ℕ}
    (P : Fin n → A → K) :
    (mean fun x : Fin n → A ↦ ∏ i, P i (x i)) = ∏ i, mean (P i) := by
  classical
  simp only [mean, Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow]

private lemma inner_bound {A : Type} [Fintype A] (f g : A → ℂ) :
    Complex.normSq (mean fun x ↦ f x * g x) ≤
      (mean fun x ↦ Complex.normSq (f x)) * mean (fun x ↦ Complex.normSq (g x)) := by
  have ha : ‖mean fun x ↦ f x * g x‖ ≤ mean fun x ↦ ‖f x‖ * ‖g x‖ := by
    simp only [mean, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa [norm_mul] using norm_sum_le (Finset.univ : Finset A) (fun x ↦ f x * g x)
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖)
  rw [← Complex.sq_norm]
  apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
  simp only [mean, Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (Fintype.card A : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Complex.sq_norm] using hb

private def probe {n : ℕ} (P : Fin n → ZMod 3 → ℂ) : Prop := ∀ i, energy (P i) ≤ 3
private noncomputable def corr {n : ℕ} (f : Cube n → ℂ) (P : Fin n → ZMod 3 → ℂ) :=
  Complex.normSq (mean fun x ↦ f x * ∏ i, P i (x i))

private lemma mnorm {P : ZMod 3 → ℂ} (h : energy P ≤ 3) :
    (mean fun x ↦ Complex.normSq (P x)) ≤ 1 := by
  simp [mean, Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀, energy] at *
  linarith

private lemma probe_norm {n : ℕ} {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    (mean fun x : Cube n ↦ Complex.normSq (∏ i, P i (x i))) ≤ 1 := by
  simp only [map_prod]
  rw [mean_factors (fun i a ↦ Complex.normSq (P i a))]
  exact Finset.prod_le_one (fun _ _ ↦ Finset.expect_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    (fun i _ ↦ mnorm (hp i))

private lemma corr_le {n : ℕ} (f : Cube n → ℂ) {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr f P ≤ twonorm f := (inner_bound f _).trans (mul_le_of_le_one_right
      (Finset.expect_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)) (probe_norm hp))

private noncomputable def score {n : ℕ} (f : Cube n → ℂ) : ℝ :=
  sSup ((corr f) '' {P | probe P})

private lemma corr_score {n : ℕ} (f : Cube n → ℂ) {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr f P ≤ score f := by
  unfold score
  apply le_csSup _ (Set.mem_image_of_mem _ hp)
  exact ⟨twonorm f, fun _ ⟨Q,hQ,h⟩ ↦ h ▸ corr_le f hQ⟩

private lemma score_le {n : ℕ} (f : Cube n → ℂ) {m : ℝ}
    (h : ∀ P, probe P → corr f P ≤ m) : score f ≤ m := by
  unfold score
  apply csSup_le
  · exact ⟨_,fun _ _ ↦ 0, by simp [probe, energy], rfl⟩
  · rintro _ ⟨P,hP,rfl⟩
    exact h P hP

private lemma score_sound {n : ℕ} (f : Cube n → ℂ) :
    2 * stat f f ≤ twonorm f ^ 2 + score f * twonorm f :=
  normalized_test f (score f) (fun _ ↦ corr_score f)

private def rest {n : ℕ} (s : Mask n) (z : Cube n) (f : Cube n → ℂ) :=
  fun x ↦ f (choose s x z)

private lemma split_mean {n : ℕ} (s : Mask n) (f : Cube n → ℂ) (P : Fin n → ZMod 3 → ℂ) :
    (mean fun x ↦ f x * ∏ i, P i (x i)) = mean (fun z : Cube n ↦
       (∏ i, if s i then 1 else P i (z i)) *
       mean (fun x : Cube n ↦ rest s z f x * ∏ i, if s i then P i (x i) else 1)) := by
  let F (p : Cube n × Cube n) := f p.1 * ∏ i, P i (p.1 i)
  have he : mean F = mean (fun p ↦ F (exchange s p)) :=
    (Fintype.expect_equiv (exchange s) _ _ (fun _ ↦ rfl)).symm
  rw [mean_prod F, mean_prod (fun p ↦ F (exchange s p))] at he
  simp only [F, Fintype.expect_const] at he
  rw [he, mean_comm]
  apply Finset.expect_congr rfl
  intro z _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  change f (choose s x z) * (∏ i, P i (choose s x z i)) = _ * (f (choose s x z) * _)
  rw [mul_left_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : s i <;> simp [choose, h]

private lemma masked_probe {n : ℕ} {P : Fin n → ZMod 3 → ℂ} (hp : probe P) (s : Mask n) :
    probe (fun i a ↦ if s i then P i a else 1) := by
  intro i
  cases hs : s i <;> simp [hs, energy]
  exact hp i

private lemma score_restr {n : ℕ} (f : Cube n → ℂ) (s : Mask n) :
    score f ≤ mean (fun z ↦ score (rest s z f)) := by
  apply score_le
  intro P hP
  unfold corr
  rw [split_mean s]
  apply (inner_bound _ _).trans
  have hfrozen : (mean fun z : Cube n ↦ Complex.normSq (∏ i, if s i then 1 else P i (z i))) ≤ 1 := by
    let Q (i : Fin n) (a : ZMod 3) : ℂ := if s i then 1 else P i a
    have hq : probe Q := by
      intro i
      by_cases hs : s i = true
      · simp [Q, hs, energy]
      · simpa [Q, hs] using hP i
    exact probe_norm (P := Q) hq
  apply le_trans (mul_le_of_le_one_left (Finset.expect_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)) hfrozen)
  apply Finset.expect_le_expect
  intro z _
  exact corr_score (rest s z f) (P := fun i a ↦ if s i then P i a else 1) (masked_probe hP s)

private lemma rest_corr {n : ℕ} (f : Cube n → ℂ) (s : Mask n) (z : Cube n)
    {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr (rest s z f) P ≤ Complex.normSq (mean fun x ↦
      rest s z f x * ∏ i, if s i then P i (x i) else 1) := by
  unfold corr
  rw [split_mean s]
  have e (w x : Cube n) : rest s w (rest s z f) x = rest s z f x := by
    unfold rest
    congr 1
    funext i
    cases hs : s i <;> simp [choose, hs]
  simp_rw [e]
  apply (inner_bound _ _).trans
  rw [show ∀ c : ℝ, (mean fun _ : Cube n ↦ c) = c from Fintype.expect_const]
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  let Q (i : Fin n) (a : ZMod 3) : ℂ := if s i then 1 else P i a
  have hq : probe Q := by
    intro i
    by_cases hs : s i = true
    · simp [Q, hs, energy]
    · simpa [Q, hs] using hp i
  exact probe_norm (P := Q) hq
private noncomputable def mass {n : ℕ} {A : Type} [Fintype A]
    (p : A → ℝ) (F : (Fin n → A) → ℝ) : ℝ :=
  ∑ x, (∏ i, (p (x i) : ℝ)) * F x

private noncomputable def uniform (A : Type) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

private lemma mass_uniform {n : ℕ} {A : Type} [Fintype A] (F : (Fin n → A) → ℝ) :
    mass (uniform A) F = 𝔼 x, F x := by
  simp [mass, uniform, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, ← Finset.mul_sum]

private lemma mass_pair {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (F : (Fin n → A) → (Fin n → B) → ℝ) :
    (mass p fun x ↦ mass q (F x)) =
    mass (fun t : A × B ↦ p t.1 * q t.2) (fun t ↦ F (fun i ↦ (t i).1) (fun i ↦ (t i).2)) := by
  classical
  unfold mass
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ B)
  symm
  calc
    _ = ∑ t : (Fin n → A) × (Fin n → B), (∏ i, (p (t.1 i) : ℝ)) *
          ((∏ i, (q (t.2 i) : ℝ)) * F t.1 t.2) := by
      apply Fintype.sum_equiv e
      intro t
      simp [e, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

private noncomputable def pushed {A B : Type} [Fintype A] [DecidableEq B]
    (p : A → ℝ) (u : A → B) (b : B) := ∑ a, if u a = b then p a else 0

private lemma mass_map {n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (u : A → B) (F : (Fin n → B) → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass (pushed p u) F := by
  classical
  unfold mass pushed
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let y : (Fin n → B) := fun i ↦ u (x i)
  change _ = ∑ b : (Fin n → B), (∏ i, if y i = b i then (p (x i) : ℝ) else 0) * F b
  simp_rw [Fintype.prod_ite_zero, ← funext_iff, ite_mul, zero_mul]
  simp [y]

private noncomputable def coin (p : ℝ) (b : Bool) := if b then p else 1-p
private noncomputable def weight (p : ℝ) {n : ℕ} (J : Finset (Fin n)) :=
  p ^ J.card * (1-p) ^ (n-J.card)

private def encode {n : ℕ} : Finset (Fin n) ≃ Mask n where
  toFun J i := decide (i ∈ J)
  invFun s := Finset.univ.filter (fun i ↦ s i = true)
  left_inv J := by ext i; simp
  right_inv s := by funext i; simp

private lemma coin_subsets {n : ℕ} (p : ℝ) (F : Mask n → ℝ) :
    mass (coin p) F = ∑ J : Finset (Fin n), weight p J * F (encode J) := by
  classical
  symm
  apply Fintype.sum_equiv encode
  intro J
  congr 1
  have hf : Finset.univ.filter (fun i : Fin n ↦ i ∉ J) = Jᶜ := by ext; simp
  change _ = ∏ i : Fin n, if decide (i ∈ J) then p else 1-p
  simp [weight, Finset.prod_ite, hf, Finset.card_compl]

private noncomputable def rr {n : ℕ} (p : ℝ) (F : (Cube n → ℂ) → ℝ) (f : Cube n → ℂ) :=
  mass (coin p) (fun s ↦ mean (fun z ↦ F (rest s z f)))

private def joint : (Bool × ZMod 3) × (Bool × ZMod 3) → Bool × ZMod 3
  | ((s,a),(t,b)) => (s && t, if s then b else a)

/- Successive independent restrictions retain each coordinate with probability p*q. -/
private lemma rr_comp {n : ℕ} (p q : ℝ) (F : (Cube n → ℂ) → ℝ) (f : Cube n → ℂ) :
    rr p (rr q F) f = rr (p*q) F f := by
  let μ (r : ℝ) (v : Bool × ZMod 3) := coin r v.1 * uniform (ZMod 3) v.2
  have h (x : Bool × ZMod 3) :
      pushed (fun t : (Bool × ZMod 3) × (Bool × ZMod 3) ↦ μ p t.1 * μ q t.2) joint x =
      μ (p*q) x := by
    obtain ⟨s,a⟩ := x
    cases s <;> simp [pushed, Fintype.sum_prod_type, joint, μ, coin,
      uniform, ZMod.card, Prod.ext_iff, Finset.sum_add_distrib]
    all_goals ring
  let F' (x : Fin n → Bool × ZMod 3) := F (rest (fun i ↦ (x i).1) (fun i ↦ (x i).2) f)
  have packed (r : ℝ) (G : (Cube n → ℂ) → ℝ) (g : Cube n → ℂ) :
      rr r G g = mass (μ r) (fun t ↦ G (rest (fun i ↦ (t i).1) (fun i ↦ (t i).2) g)) := by
    unfold rr
    simp_rw [show ∀ H : Cube n → ℝ, mean H = mass (uniform _) H from fun H ↦ (mass_uniform H).symm]
    exact mass_pair ..
  rw [packed p, packed (p*q)]
  simp_rw [packed q]
  rw [mass_pair]
  have he (x : Fin n → (Bool × ZMod 3) × (Bool × ZMod 3)) :
      rest (fun i ↦ (x i).2.1) (fun i ↦ (x i).2.2)
        (rest (fun i ↦ (x i).1.1) (fun i ↦ (x i).1.2) f) = rest
        (fun i ↦ (joint (x i)).1) (fun i ↦ (joint (x i)).2) f := by
    funext y
    unfold rest
    congr 1
    funext i
    have helper (s t : Bool) (a b c : ZMod 3) :
        (if s then (if t then c else b) else a) =
          (if (joint ((s,a),(t,b))).1 then c else (joint ((s,a),(t,b))).2) := by
      cases s <;> cases t <;> rfl
    exact helper _ _ _ _ _
  simp_rw [he]
  exact (mass_map _ joint F').trans (congrArg (fun density ↦ mass density F') (funext h))

private lemma rr_mono {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {F G : (Cube n → ℂ) → ℝ} (h : ∀ g, F g ≤ G g) (f : Cube n → ℂ) :
    rr p F f ≤ rr p G f := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left
  · exact Finset.expect_le_expect (fun z _ ↦ h _)
  · apply Finset.prod_nonneg
    intro i _
    cases hb : s i <;> simp [coin, h0, sub_nonneg.mpr h1]

private lemma rr_const {n : ℕ} (p c : ℝ) (f : Cube n → ℂ) : rr p (fun _ ↦ c) f = c := by
  simp [rr, mean, coin_subsets, ← Finset.sum_mul,
    show (∑ J : Finset (Fin n), weight p J) = 1 from (Green17BklmR1.bernoulli_subset_moments n p).1]

private lemma score_thin {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (f : Cube n → ℂ) : rr p score f ≤ rr (p*q) score f := by
  rw [← rr_comp]
  apply rr_mono hp hp1
  intro g
  rw [← rr_const q (score g) g]
  unfold rr
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left
  · change (mean fun _ : Cube n ↦ score g) ≤ _
    rw [show (mean fun _ : Cube n ↦ score g) = score g from Fintype.expect_const _]
    exact score_restr g s
  · apply Finset.prod_nonneg
    intro i _
    cases hb : s i <;> simp [coin, hq, sub_nonneg.mpr hq1]

private def realLift {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℂ := f x

private lemma real_stat {n : ℕ} (f : Cube n → ℝ) :
    stat (realLift f) (realLift f) = mean (fun x ↦ mean (fun y ↦ mean (fun s : Mask n ↦
      f x * f y * f (choose s y x) * f (choose s x y)))) := by
  rw [mixed_pr, mean_prod, re_mean]
  apply Finset.expect_congr rfl
  intro x _
  rw [re_mean]
  apply Finset.expect_congr rfl
  intro y _
  unfold mix
  rw [show ∀ (c : ℂ) (g : Mask n → ℂ), c * mean g = mean (fun s ↦ c * g s) from
    fun c g ↦ Finset.mul_expect _ _ _, re_mean]
  apply Finset.expect_congr rfl
  intro s _
  simp [realLift, mul_assoc, mul_comm, mul_left_comm]

private lemma encode_choose {n : ℕ} (J : Finset (Fin n)) (x z : Cube n) :
    choose (encode J) x z = InverseRestriction.sub J x z := by
  funext i
  simp [choose, encode, InverseRestriction.sub]

private lemma rr_stat {n : ℕ} (α : ℝ) (f : Cube n → ℝ) :
    InverseRestriction.swap α f = rr α (fun g ↦ stat g g) (realLift f) := by
  unfold InverseRestriction.swap rr
  rw [coin_subsets]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  have e (z) : rest (encode J) z (realLift f) =
      realLift (fun x ↦ f (InverseRestriction.sub J x z)) := by
    funext x
    simp [rest, realLift, encode_choose]
  simp_rw [e, real_stat]
  simp only [mean, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num
  rfl

private lemma rr_score_good {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    rr d score (realLift f) ≤ InverseRestriction.hit d f + d^2 := by
  classical
  unfold rr InverseRestriction.hit
  rw [coin_subsets]
  have hc : (∑ J : Finset (Fin n), weight d J) = 1 := (Green17BklmR1.bernoulli_subset_moments n d).1
  have hinner (J : Finset (Fin n)) : (mean fun z ↦ score (rest (encode J) z (realLift f))) ≤
      (InverseRestriction.good d f J).ncard / (3:ℝ)^n + d^2 := by
    let A := Finset.univ.filter (fun x ↦ x ∈ InverseRestriction.good d f J)
    have ha : (InverseRestriction.good d f J).ncard = A.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext
      simp [A]
    calc
      _ ≤ mean (fun z : Cube n ↦ (if z ∈ A then 1 else 0) + d^2) := by
        apply Finset.expect_le_expect
        intro z _
        by_cases hz : z ∈ A
        · simp only [if_pos hz]
          have hu : twonorm (rest (encode J) z (realLift f)) ≤ 1 := by
            rw [← Fintype.expect_const (ι := Cube n) (1:ℝ)]
            apply Finset.expect_le_expect
            intro x _
            change Complex.normSq (f _) ≤ 1
            rw [Complex.normSq_ofReal, ← sq]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hf _) 2
          exact (score_le _ (fun _ ↦ corr_le _)).trans (by linarith [sq_nonneg d])
        · simp only [if_neg hz, zero_add]
          apply score_le
          intro P hP
          apply (rest_corr (realLift f) (encode J) z (P := P) hP).trans
          rw [← Complex.sq_norm]
          apply pow_le_pow_left₀ (norm_nonneg _)
          apply le_of_not_ge
          intro hp
          apply hz
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, P, ?_, ?_⟩
          · intro i
            simpa only [Complex.sq_norm, energy, ZMod.card] using hP i
          · unfold rest at hp
            simp_rw [encode_choose] at hp
            simpa [mean, Fintype.expect_eq_sum_div_card, Cube, encode,
              realLift, Finset.prod_ite, InverseRestriction.sub] using hp
      _ = _ := by
        simp [mean, Finset.expect_add_distrib,
          Fintype.expect_eq_sum_div_card, ha, Cube]
  calc
    _ ≤ ∑ J : Finset (Fin n), weight d J * (((InverseRestriction.good d f J).ncard:ℝ)/3^n+d^2) := by
      apply Finset.sum_le_sum
      intro J _
      exact mul_le_mul_of_nonneg_left (hinner J) (mul_nonneg (pow_nonneg hd _) (pow_nonneg (sub_nonneg.mpr hd1) _))
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc, one_mul]; rfl

private lemma mean_pair {A K : Type} [Fintype A] [Field K] [CharZero K] (F : A → A → K) :
    (mean fun x ↦ mean (F x)) = mean (fun p : A × A ↦ F p.1 p.2) := (mean_prod (fun p : A × A ↦ F p.1 p.2)).symm

private lemma mean_choose {n : ℕ} {K : Type} [Field K] [CharZero K] (s : Mask n) (F : Cube n → K) :
    (mean fun x : Cube n ↦ mean fun z : Cube n ↦ F (choose s x z)) = mean F := by
  rw [mean_pair]
  have hh := Fintype.expect_equiv (exchange s)
    (fun p : Cube n × Cube n ↦ F (choose s p.1 p.2)) (fun p ↦ F p.1) (fun _ ↦ rfl)
  apply hh.trans
  change (mean (fun p : Cube n × Cube n ↦ F p.1)) = mean F
  rw [mean_prod (fun p : Cube n × Cube n ↦ F p.1)]
  simp only [mean, Fintype.expect_const]

private noncomputable def gram {n : ℕ} (s : Mask n) (u : Cube n → ℂ) (x y : Cube n) :=
  mean fun z : Cube n ↦ conj (u (choose s z x)) * u (choose s z y)

/- For a fixed cut, the mixed fourth moment is an inner product of two Gram matrices. -/
private lemma stat_gram {n : ℕ} (a b : Cube n → ℂ) : stat a b =
    (mean fun s : Mask n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦
      gram s a x y * conj (gram s b x y)).re := by
  rw [mixed_pr]
  apply congrArg Complex.re
  let V (s : Mask n) (x y : Cube n) :=
    conj (a x * b y) * (a (choose s x y) * b (choose s y x))
  have hs : (mean fun p : Cube n × Cube n ↦ conj (a p.1 * b p.2) * mix a b p.1 p.2) =
      mean (fun s : Mask n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦ V s x y) := by
    unfold mix
    simp only [mean, Finset.mul_expect]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro s _
    exact mean_prod _
  rw [hs]
  apply Finset.expect_congr rfl
  intro s _
  have hV (z w x y : Cube n) : V s (choose s z x) (choose s w y) =
      (conj (a (choose s z x)) * a (choose s z y)) *
        conj (conj (b (choose s w x)) * b (choose s w y)) := by
    have h (u v x y : Cube n) : choose s (choose s u x) (choose s v y) = choose s u y := by
      funext i
      cases hi : s i <;> simp [choose, hi]
    simp [V, h, mul_assoc, mul_comm, mul_left_comm]
  let G (x y z w : Cube n) := V s (choose s z x) (choose s w y)
  have ha (x y : Cube n) : gram s a x y * conj (gram s b x y) =
      mean (fun z ↦ mean (fun w ↦ G x y z w)) := by
    unfold gram
    rw [conj_mean, Fintype.expect_mul_expect]
    exact congrArg mean (funext (fun z ↦ congrArg mean (funext (fun w ↦ (hV z w x y).symm))))
  simp_rw [ha]
  have hab (x y z : Cube n) : (mean fun w ↦ G x y z w) = mean (fun w ↦ V s (choose s z x) (choose s w y)) := rfl
  simp_rw [hab]
  have htail (a : Cube n) : (mean fun y : Cube n ↦ mean fun w : Cube n ↦ V s a (choose s w y)) =
      mean (V s a) := by rw [mean_comm]; exact mean_choose s (V s a)
  symm
  calc
    _ = mean (fun x : Cube n ↦ mean fun z : Cube n ↦ mean (V s (choose s z x))) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [mean_comm (fun y z ↦ mean fun w ↦ V s (choose s z x) (choose s w y))]
      simp only [htail]
    _ = _ := by rw [mean_comm]; exact mean_choose s (fun a ↦ mean (V s a))

private lemma stat_mixed_le {n : ℕ} (a b : Cube n → ℂ) :
    2 * stat a b ≤ stat a a + stat b b := by
  simp only [stat_gram, re_mean, mean, Finset.mul_expect, ← Finset.expect_add_distrib]
  repeat' apply Finset.expect_le_expect; intro _ _
  rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re]
  rename_i s _ x _ y _
  have hh := Complex.normSq_nonneg (gram s a x y - gram s b x y)
  rw [Complex.normSq_sub] at hh
  linarith

private noncomputable def innerC {n : ℕ} (a b : Cube n → ℂ) := mean (fun x ↦ conj (a x) * b x)

private lemma cut_inner {n : ℕ} (f : Cube n → ℂ) : (mean fun s : Mask n ↦ mean fun z : Cube n ↦
    mean fun w : Cube n ↦ Complex.normSq (innerC (rest s z f) (rest s w f))) = stat f f := by
  rw [stat_gram]
  simp only [re_mean, Complex.mul_conj, Complex.ofReal_re]
  rfl

private lemma cut_norm {n : ℕ} (s : Mask n) (f : Cube n → ℂ) :
    (mean fun z ↦ twonorm (rest s z f)) = twonorm f := by
  unfold twonorm rest
  rw [mean_comm (fun z x ↦ Complex.normSq (f (choose s x z)))]
  exact mean_choose s (fun x ↦ Complex.normSq (f x))

private def localMask {n : ℕ} (r s : Mask n) : Mask n := fun i ↦ if r i then s i else true

set_option maxHeartbeats 700000 in
private lemma cut_mix {n : ℕ} (f : Cube n → ℂ) (r : Mask n) :
    stat f f ≤ mean (fun z : Cube n ↦ mean fun w : Cube n ↦ stat (rest r z f) (rest r w f)) := by
  let G (p : Cube n × Cube n) := f p.1 * f p.2
  let L (p : Cube n × Cube n) := mean (fun s : Mask n ↦ G (act (localMask r s) p))
  have hinv (p : Cube n × Cube n) : pr L p = pr G p := by
    unfold pr L
    rw [mean_comm]
    trans mean (fun _ : Mask n ↦ mean (fun t : Mask n ↦ G (act t p)))
    · apply Finset.expect_congr rfl
      intro s _
      exact Fintype.expect_equiv (toggle (localMask r s)) _ _ (fun t ↦ by
        rw [act_comp]; congr 2; funext i; simp [toggle, eq_comm])
    · exact Fintype.expect_const _
  have he : stat f f ≤ mean (fun p ↦ Complex.normSq (L p)) := by
    change (mean fun p ↦ Complex.normSq (pr G p)) ≤ _
    calc
      _ ≤ mean (fun p ↦ mean (fun s ↦ Complex.normSq (L (act s p)))) := by
        apply Finset.expect_le_expect
        intro p _
        rw [← hinv]
        exact normSq_mean _
      _ = _ := by
        rw [mean_comm, ← Fintype.expect_const (ι := Mask n) (mean fun p ↦ Complex.normSq (L p))]
        apply Finset.expect_congr rfl
        intro s _
        exact Fintype.expect_equiv (exchange s) _ _ (fun _ ↦ rfl)
  apply he.trans_eq
  have h (z w x y : Cube n) : mix (rest r z f) (rest r w f) x y =
      L (choose r x z,choose r y w) := by
    apply Finset.expect_congr rfl
    intro s _
    unfold rest G
    congr 2 <;> funext i <;> cases hr : r i <;> cases hs : s i <;> simp [act,exchange,localMask,choose,hr,hs]
  unfold stat
  simp_rw [mean_prod (fun p : Cube n × Cube n ↦ Complex.normSq (mix _ _ p.1 p.2)), h]
  rw [mean_prod (fun p ↦ Complex.normSq (L p))]
  symm
  calc
    _ = mean (fun z : Cube n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦
          Complex.normSq (L (choose r x z,y))) := by
      apply Finset.expect_congr rfl
      intro z _
      rw [mean_comm (fun w x ↦ mean fun y ↦ Complex.normSq (L (choose r x z, choose r y w)))]
      apply Finset.expect_congr rfl
      intro x _
      rw [mean_comm]
      exact mean_choose r (fun y ↦ Complex.normSq (L (choose r x z,y)))
    _ = _ := by rw [mean_comm]; exact mean_choose r (fun x ↦ mean fun y ↦ Complex.normSq (L (x,y)))

private def phase : Bool × Bool → ℂ
  | (false,false) => 1
  | (false,true) => -1
  | (true,false) => Complex.I
  | (true,true) => -Complex.I

private lemma phase_unit (j : Bool × Bool) : Complex.normSq (phase j) = 1 := by
  obtain ⟨x,y⟩ := j
  cases x <;> cases y <;> simp [phase]

private lemma phase_quad (x y z : ℂ) :
    (mean fun j ↦ Complex.normSq (x + 2 * phase j * y + (phase j)^2 * z)) =
    Complex.normSq x + 4 * Complex.normSq y + Complex.normSq z := by
  simp [mean, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    phase, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma phase_second (x : ℝ) (y : ℂ) : (mean fun j ↦ (x + 2 * ((phase j)*y).re)^2) =
    x^2 + 2 * Complex.normSq y := by
  simp [mean, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, phase,
    Complex.normSq_apply, Complex.mul_re]
  ring

private def blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) (x : Cube n) := a x + c * b x
private def scale {n : ℕ} (c : ℂ) (a : Cube n → ℂ) (x : Cube n) := c * a x

private lemma mix_blend_left {n : ℕ} (c : ℂ) (a b h : Cube n → ℂ) (x y : Cube n) :
    mix (blend c a b) h x y = mix a h x y + c * mix b h x y := by
  simp only [mix, blend, mean, add_mul, mul_assoc, Finset.expect_add_distrib, Finset.mul_expect]

private lemma mix_blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) (x y : Cube n) :
    mix (blend c a b) (blend c a b) x y = mix a a x y + 2*c*mix a b x y + c^2 * mix b b x y := by
  rw [mix_blend_left, mix_comm a, mix_comm b, mix_blend_left, mix_blend_left, mix_comm b a]
  ring

private lemma stat_blend {n : ℕ} (a b : Cube n → ℂ) :
    (mean fun j ↦ stat (blend (phase j) a b) (blend (phase j) a b)) =
    stat a a + 4*stat a b + stat b b := by
  unfold stat
  rw [mean_comm]
  simp only [mix_blend, phase_quad, mean, ← Finset.mul_expect, Finset.expect_add_distrib]

private lemma norm_blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) : twonorm (blend c a b) =
    twonorm a + Complex.normSq c * twonorm b + 2 * (c * innerC a b).re := by
  have h (u v : ℂ) : Complex.normSq (u + c*v) = Complex.normSq u +
      Complex.normSq c * Complex.normSq v + 2*(c*(conj u*v)).re := by
    rw [Complex.normSq_add, Complex.normSq_mul]
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have he : (mean fun x ↦ (c * (conj (a x) * b x)).re) = (c * innerC a b).re := by
    rw [← re_mean]
    exact congrArg Complex.re (Finset.mul_expect _ _ _).symm
  simp only [twonorm, blend, h, mean, Finset.expect_add_distrib, ← Finset.mul_expect]
  unfold mean at he
  rw [he]

private lemma norm_blend_second {n : ℕ} (a b : Cube n → ℂ) :
    (mean fun j ↦ twonorm (blend (phase j) a b)^2) =
    (twonorm a + twonorm b)^2 + 2*Complex.normSq (innerC a b) := by
  simp only [norm_blend, phase_unit, one_mul, phase_second]

private lemma norm_add_le (x y : ℂ) : Complex.normSq (x+y) ≤ 2*(Complex.normSq x + Complex.normSq y) := by
  rw [Complex.normSq_add]
  have h := Complex.normSq_nonneg (x-y)
  rw [Complex.normSq_sub] at h
  linarith

private lemma blend_bound {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) :
    twonorm (blend c a b) ≤ 2 * (twonorm a + Complex.normSq c * twonorm b) := by
  simp only [twonorm, mean, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  simpa only [blend, Complex.normSq_mul] using norm_add_le (a x) (c * b x)

private lemma norm_scale {n : ℕ} (c : ℂ) (a : Cube n → ℂ) :
    twonorm (scale c a) = Complex.normSq c * twonorm a := by
  simp only [twonorm, scale, mean, Complex.normSq_mul, Finset.mul_expect]

private lemma mix_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) (x y : Cube n) :
    mix (scale c a) (scale d b) x y = (c*d) * mix a b x y := by
  unfold mix scale
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro s _
  ring

private lemma stat_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) :
    stat (scale c a) (scale d b) = (Complex.normSq c * Complex.normSq d) * stat a b := by
  simp only [stat, mix_scale, Complex.normSq_mul, mean, Finset.mul_expect]

private lemma inner_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) :
    innerC (scale c a) (scale d b) = (conj c*d)*innerC a b := by
  unfold innerC scale
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp [mul_comm,mul_assoc,mul_left_comm]

private lemma norm_nn {n : ℕ} (f : Cube n → ℂ) : 0 ≤ twonorm f :=
  Finset.expect_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)

private lemma score_nn {n : ℕ} (f : Cube n → ℂ) : 0 ≤ score f :=
  (Complex.normSq_nonneg _).trans (corr_score f (P := fun _ _ ↦ 0) (by simp [probe,energy]))

private lemma rs_nn {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Cube n → ℂ) :
    0 ≤ rr p score f := (rr_const p 0 f) ▸ rr_mono h0 h1 (fun g ↦ score_nn g) f

private lemma score_linear {n : ℕ} (p q : ℂ) (a b : Cube n → ℂ) :
    score (fun x ↦ p*a x + q*b x) ≤
      2*Complex.normSq p * score a + 2*Complex.normSq q * score b := by
  apply score_le
  intro P hP
  let v (f : Cube n → ℂ) := mean fun x ↦ f x * ∏ i, P i (x i)
  have ha := corr_score a hP
  have hb := corr_score b hP
  change Complex.normSq (v a) ≤ score a at ha
  change Complex.normSq (v b) ≤ score b at hb
  have he : v (fun x ↦ p*a x + q*b x) = p*v a + q*v b := by
    simp [v, mean, add_mul, mul_assoc, Finset.expect_add_distrib, Finset.mul_expect]
  change Complex.normSq (v _) ≤ _
  rw [he]
  have hx := norm_add_le (p * v a) (q * v b)
  simp only [Complex.normSq_mul] at hx
  nlinarith [mul_le_mul_of_nonneg_left ha (Complex.normSq_nonneg p),
    mul_le_mul_of_nonneg_left hb (Complex.normSq_nonneg q)]

private lemma rs_linear {n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p q : ℂ) (a b : Cube n → ℂ) :
    rr r score (fun x ↦ p*a x + q*b x) ≤
    2*Complex.normSq p * rr r score a + 2*Complex.normSq q * rr r score b := by
  simp only [rr, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_left_comm (2 * Complex.normSq p), mul_left_comm (2 * Complex.normSq q), ← mul_add]
  apply mul_le_mul_of_nonneg_left
  · simp only [mean, Finset.mul_expect, ← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro z _
    exact score_linear p q (rest s z a) (rest s z b)
  · apply Finset.prod_nonneg
    intro i _
    cases hs : s i <;> simp [coin, h0,sub_nonneg.mpr h1]

/- For equal-energy rows the four phases cancel the terms of odd phase degree.
The surviving mixed swap term is bounded by the induction hypothesis on the sum. -/
private lemma balanced_step {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (a b : Cube n → ℂ) (h : twonorm a = twonorm b) :
    6*stat a b ≤ H*(4*twonorm a^2 + 2*Complex.normSq (innerC a b)) +
      8*K*twonorm a*(rr p score a + rr p score b) := by
  have hpoint (j) : stat (blend (phase j) a b) (blend (phase j) a b) ≤
      H*twonorm (blend (phase j) a b)^2 + 8*K*twonorm a*(rr p score a + rr p score b) := by
    apply (ih _).trans
    apply add_le_add (le_refl _)
    have hn := blend_bound (phase j) a b
    simp only [phase_unit, one_mul, ← h] at hn
    have hs := rs_linear hp hp1 1 (phase j) a b
    simp only [Complex.normSq_one, phase_unit, mul_one, one_mul] at hs
    change rr p score (blend (phase j) a b) ≤ _ at hs
    have hh := mul_le_mul hn hs (rs_nn hp hp1 _) (by nlinarith [norm_nn a])
    nlinarith [mul_le_mul_of_nonneg_left hh hK]
  have hb := Finset.expect_le_expect (s := Finset.univ) (fun j _ ↦ hpoint j)
  change (mean fun j ↦ stat (blend (phase j) a b) (blend (phase j) a b)) ≤ _ at hb
  rw [stat_blend] at hb
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at hb
  have hm := norm_blend_second a b
  unfold mean at hm
  rw [hm, ← h] at hb
  nlinarith [stat_mixed_le a b]

private lemma zero_norm {n : ℕ} {a : Cube n → ℂ} (ha : twonorm a = 0) : a = 0 := by
  simp [twonorm, mean, Fintype.expect_eq_sum_div_card] at ha
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ Finset.univ) ↦ Complex.normSq_nonneg (a x))).mp ha
  funext x
  simpa using h x (Finset.mem_univ _)

private lemma slices_step {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (a b : Cube n → ℂ) :
    6*stat a b ≤ H*(4*(twonorm a * twonorm b) + 2*Complex.normSq (innerC a b)) +
      16*K*(twonorm b * rr p score a + twonorm a * rr p score b) := by
  have hz (x : Cube n → ℂ) : stat 0 x = 0 ∧ stat x 0 = 0 := by simp [stat, mix, mean]
  have rhs : 0 ≤ H*(4*(twonorm a * twonorm b) + 2*Complex.normSq (innerC a b)) +
      16*K*(twonorm b * rr p score a + twonorm a * rr p score b) :=
    add_nonneg (mul_nonneg hH (add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (norm_nn a) (norm_nn b)))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))))
      (mul_nonneg (mul_nonneg (by norm_num) hK) (add_nonneg
        (mul_nonneg (norm_nn b) (rs_nn hp hp1 a)) (mul_nonneg (norm_nn a) (rs_nn hp hp1 b))))
  rcases (norm_nn a).eq_or_lt with h | ha
  · exact le_trans (by rw [zero_norm h.symm, (hz b).1, mul_zero]) rhs
  rcases (norm_nn b).eq_or_lt with h | hb
  · exact le_trans (by rw [zero_norm h.symm, (hz a).2, mul_zero]) rhs
  let c : ℂ := Real.sqrt (twonorm b)
  let d : ℂ := Real.sqrt (twonorm a)
  have hc : Complex.normSq c = twonorm b := by simp [c, Complex.normSq_ofReal, Real.mul_self_sqrt hb.le]
  have hd : Complex.normSq d = twonorm a := by simp [d, Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]
  have h := balanced_step hp hp1 hK ih (scale c a) (scale d b) (by rw [norm_scale,norm_scale,hc,hd,mul_comm])
  have hscale (v : Cube n → ℂ) (k : ℂ) : rr p score (scale k v) ≤ 2*Complex.normSq k * rr p score v := by
    change rr p score (fun x ↦ k*v x) ≤ _
    simpa only [zero_mul, add_zero, Complex.normSq_zero, mul_zero] using rs_linear hp hp1 k 0 v v
  have hm := add_le_add (hscale a c) (hscale b d)
  rw [hc,hd] at hm
  simp only [stat_scale, norm_scale, inner_scale, Complex.normSq_mul, Complex.normSq_conj,hc,hd] at h
  apply le_of_mul_le_mul_left (a := twonorm b * twonorm a) _ (mul_pos hb ha)
  nlinarith only [h, mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*K*(twonorm b*twonorm a) by positivity)]

private noncomputable def cutAvg {n : ℕ} (f : Cube n → ℂ)
    (F : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) : ℝ :=
  mean fun s : Mask n ↦ mean fun z : Cube n ↦ mean fun w : Cube n ↦ F (rest s z f) (rest s w f)

private lemma cut_le {n : ℕ} (f : Cube n → ℂ) {F G : (Cube n → ℂ) → (Cube n → ℂ) → ℝ}
    (h : ∀ a b, F a b ≤ G a b) : cutAvg f F ≤ cutAvg f G := by
  repeat' apply Finset.expect_le_expect; intro _ _
  exact h _ _

private lemma cut_add {n : ℕ} (f : Cube n → ℂ) (F G : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ F a b + G a b) = cutAvg f F + cutAvg f G := by
  simp only [cutAvg,mean,Finset.expect_add_distrib]

private lemma cut_mul {n : ℕ} (f : Cube n → ℂ) (k : ℝ) (F : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ k * F a b) = k * cutAvg f F := by
  simp only [cutAvg,mean,Finset.mul_expect]

private lemma rr_half {n : ℕ} (f : Cube n → ℂ) (F : (Cube n → ℂ) → ℝ) :
    rr (1/2) F f = mean (fun s ↦ mean (fun z ↦ F (rest s z f))) := by
  have hc : coin (1/2) = uniform Bool := by funext b; cases b <;> norm_num [uniform,coin]
  exact (congrArg (fun p ↦ mass p (fun s ↦ mean (fun z ↦ F (rest s z f)))) hc).trans (mass_uniform _)

private lemma cut_prod {n : ℕ} (f : Cube n → ℂ) (F G : (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ F a * G b) = mean (fun s : Mask n ↦
      (mean fun z ↦ F (rest s z f)) * mean (fun w ↦ G (rest s w f))) := by
  simp only [cutAvg, mean, Fintype.expect_mul_expect]

private lemma norm_product_avg {n : ℕ} (f : Cube n → ℂ) (F : (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ twonorm b * F a) = twonorm f * rr (1/2) F f ∧
    cutAvg f (fun a b ↦ twonorm a * F b) = twonorm f * rr (1/2) F f := by
  constructor
  · simp_rw [mul_comm (twonorm _) (F _)]
    rw [cut_prod, rr_half]
    simp_rw [cut_norm]
    unfold mean
    rw [← Finset.expect_mul, mul_comm]
  · rw [cut_prod, rr_half]
    simp_rw [cut_norm]
    exact (Finset.mul_expect ..).symm

private lemma rr_score_ge {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (g : Cube n → ℂ) :
    score g ≤ rr q score g := by
  rw [← rr_const q (score g) g]
  unfold rr
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left
  · change (mean fun _ : Cube n ↦ score g) ≤ _
    rw [show (mean fun _ : Cube n ↦ score g) = score g from Fintype.expect_const _]
    exact score_restr g s
  · apply Finset.prod_nonneg
    intro i _
    cases hs : s i <;> simp [coin, hq, sub_nonneg.mpr hq1]

/- Average the two-slice inequality over the cut and both frozen assignments. -/
private lemma improvement {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H)
    (hH1 : H ≤ 1/2) (hK : 0 ≤ K)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (f : Cube n → ℂ) :
    stat f f ≤ ((4/5)*H)*twonorm f^2 + (8*K)*twonorm f*rr ((1/2)*p) score f := by
  have hb := cut_le f (slices_step hp hp1 hK hH ih)
  simp only [cut_mul,cut_add] at hb
  have hs : stat f f ≤ cutAvg f stat := by
    rw [← Fintype.expect_const (ι := Mask n) (stat f f)]
    exact Finset.expect_le_expect (fun s _ ↦ cut_mix f s)
  have hn : cutAvg f (fun a b ↦ twonorm a * twonorm b) = twonorm f ^ 2 := by
    rw [cut_prod]
    simp only [cut_norm, mean, Fintype.expect_const, sq]
  rw [hn, show cutAvg f (fun a b ↦ Complex.normSq (innerC a b)) = stat f f from cut_inner f,
    (norm_product_avg f (rr p score)).1, (norm_product_avg f (rr p score)).2, rr_comp] at hb
  have hm : 0 ≤ K * twonorm f * rr ((1/2)*p) score f :=
    mul_nonneg (mul_nonneg hK (norm_nn _)) (rs_nn (by positivity) (by linarith) _)
  have he : 0 ≤ stat f f := Finset.expect_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hH1) he]

private lemma iterated {n : ℕ} (t : ℕ) (f : Cube n → ℂ) :
    stat f f ≤ ((1/2)*(4/5)^t)*twonorm f^2 +
      (8:ℝ)^t * twonorm f * rr ((1/2)^t) score f := by
  induction t generalizing f with
  | zero =>
    have h := score_sound f
    have hm := mul_le_mul_of_nonneg_right (rr_score_ge (by norm_num : (0:ℝ) ≤ 1) le_rfl f) (norm_nn f)
    simp
    nlinarith [mul_nonneg (score_nn f) (norm_nn f)]
  | succ t ih =>
    have ht : (4/5 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs := improvement (p := (1/2:ℝ)^t) (H := (1/2:ℝ)*(4/5)^t) (K := (8:ℝ)^t)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (by linarith) (by positivity) ih f
    simp only [pow_succ']
    convert hs using 1
    ring

private lemma bounded_norm {n : ℕ} (f : Cube n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : twonorm f ≤ 1 := by
  rw [← Fintype.expect_const (ι := Cube n) (1:ℝ)]
  apply Finset.expect_le_expect
  intro x _
  simpa only [Complex.sq_norm, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2

private lemma restricted_iteration {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) (t : ℕ) :
    InverseRestriction.swap α f ≤ (1/2)*(4/5)^t + (8:ℝ)^t *
      rr (α*(1/2)^t) score (realLift f) := by
  let H := (1/2:ℝ)*(4/5)^t
  let K := (8:ℝ)^t
  let p := (1/2:ℝ)^t
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h (s : Mask n) (z : Cube n) : let g := rest s z (realLift f)
      stat g g ≤ H + K * rr p score g := by
    intro g
    have hu : twonorm g ≤ 1 := bounded_norm g (fun x ↦ by simpa [g, rest,realLift] using hf (choose s x z))
    have hx := iterated t g
    change stat g g ≤ H*twonorm g^2+K*twonorm g*rr p score g at hx
    apply hx.trans
    apply add_le_add (mul_le_of_le_one_right hH (by simpa using pow_le_pow_left₀ (norm_nn g) hu 2))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hu) (rs_nn hp hp1 _)
  rw [rr_stat]
  change _ ≤ H + K * rr (α*p) score (realLift f)
  rw [← rr_comp, ← rr_const α H (realLift f)]
  simp only [rr, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_left_comm K, ← mul_add]
  apply mul_le_mul_of_nonneg_left
  · simp only [mean, Finset.mul_expect, ← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro z _
    simpa only [rr,mass,mean,Finset.mul_expect] using h s z
  · apply Finset.prod_nonneg
    intro i _
    cases hi : s i <;> simp [coin, hα, sub_nonneg.mpr hα1]

private lemma prefix_decay {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : 4*η⁻¹ ≤ t) :
    (4/5 : ℝ)^t ≤ η := by
  have hh := one_add_mul_le_pow (a := (1/4:ℝ)) (by norm_num) t
  norm_num at hh
  have h' : η⁻¹ ≤ (5/4:ℝ)^t := by linarith
  have hi := inv_anti₀ (inv_pos.mpr hη) h'
  simpa [← inv_pow] using hi

private lemma threshold_bound {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hη1 : η ≤ 1)
    {t : ℕ} (ht : (t:ℝ) ≤ 4*η⁻¹+1) :
    Real.exp (-((20+α⁻¹) * η ^ (-(20+α⁻¹)))) ≤ α*η / (4*(8:ℝ)^t) := by
  let C := 20 + α⁻¹
  have hC : 1 ≤ C := by dsimp [C]; linarith [inv_pos.mpr hα]
  have hu : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hp : η⁻¹ ≤ η ^ (-C) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by linarith)
  have hex : (3:ℝ)*t + 4*η⁻¹ + α⁻¹ ≤ C * η ^ (-C) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by linarith))
    dsimp [C]
    nlinarith [mul_nonneg (inv_pos.mpr hα).le (sub_nonneg.mpr hu)]
  have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h8 : (8:ℝ)^t ≤ Real.exp (3*t) := by
    rw [mul_comm (3:ℝ), Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) htwo 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hh : (8:ℝ)^t * (4*η⁻¹) * α⁻¹ ≤ Real.exp (C * η ^ (-C)) := by
    apply le_trans _ (Real.exp_le_exp.mpr hex)
    rw [Real.exp_add, Real.exp_add]
    apply mul_le_mul _ (le_trans (by linarith) (Real.add_one_le_exp (α⁻¹))) (inv_pos.mpr hα).le (by positivity)
    exact mul_le_mul h8 (by linarith [Real.add_one_le_exp (4*η⁻¹)]) (by positivity) (Real.exp_pos _).le
  change Real.exp (-(C * η ^ (-C))) ≤ _
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hh (mul_pos hα hη).le
  field_simp at hm ⊢
  linarith

end ProductTest

open InverseRestriction ProductTest in
theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R2.H2 := by
  intro α hα hα1
  refine ⟨20+α⁻¹, by linarith [inv_pos.mpr hα], ?_⟩
  intro η hη hη1
  let t := ⌈4*η⁻¹⌉₊
  have ht0 : 4*η⁻¹ ≤ t := Nat.le_ceil _
  have ht1 : (t:ℝ) ≤ 4*η⁻¹+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*η⁻¹)).le
  let δ := α*η / (4*(8:ℝ)^t)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hk : (1:ℝ) ≤ 8^t := one_le_pow₀ (by norm_num)
  have hd4 : 4*(8:ℝ)^t*δ = α*η := by dsimp [δ]; field_simp
  have hd1 : δ ≤ 1/2 := by nlinarith [mul_le_mul hα1 hη1 hη.le zero_le_one, mul_nonneg (sub_nonneg.mpr hk) hd.le]
  refine ⟨δ, threshold_bound hα hη hη1 ht1, hd1, ?_⟩
  intro n f hf hs
  change η ≤ swap α f at hs
  change δ ≤ hit δ f
  by_cases hn : (n : ℝ)*δ ≤ 1/2
  · have hδη : 4*δ ≤ η := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hd.le, mul_le_of_le_one_left hη.le hα1]
    exact finite_prefix hα.le hα1 hd hd1 hδη hn f hf hs
  let p := α*(1/2:ℝ)^t
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := mul_le_one₀ hα1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hdp : δ ≤ p := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 8) t
    dsimp [p,δ]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le hη1) (by positivity : (0:ℝ) ≤ 2^t)]
  have ht := score_thin hp.le hp1 (div_nonneg hd.le hp.le) ((div_le_one hp).mpr hdp) (realLift f)
  rw [mul_div_cancel₀ _ hp.ne'] at ht
  have ha := restricted_iteration α hα.le hα1 f hf t
  have hb := prefix_decay hη t ht0
  have hc := rr_score_good hd.le (by linarith) f hf
  have hfinal : η/2 ≤ (8:ℝ)^t * (hit δ f + δ^2) := by
    have hu := mul_le_mul_of_nonneg_left (ht.trans hc) (by positivity : 0 ≤ (8:ℝ)^t)
    change _ ≤ (8:ℝ)^t * _ at hu
    dsimp only [p] at hu
    linarith
  by_contra! hn
  have hδ2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ 1-δ)]
  have hl := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hn hδ2) (by positivity : (0:ℝ) < 8^t)
  nlinarith [mul_le_of_le_one_left hη.le hα1]
