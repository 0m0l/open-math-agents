import OMAStatements.S_mo_347468

open OMA.S_mo_347468

namespace OMA.P_mo_347468

noncomputable def gen (n : ℕ) (i : Fin n) : CliffordAlgebra (negDefQ n) :=
  CliffordAlgebra.ι (negDefQ n) (Pi.single i 1)

lemma negDefQ_single (n : ℕ) (i : Fin n) :
    negDefQ n (Pi.single i (1 : ℝ)) = -1 := by
  simp [negDefQ, Pi.single_apply]

lemma negDefQ_single_add (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    negDefQ n (Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) = -2 := by
  simp only [negDefQ, neg_apply, QuadraticMap.weightedSumSquares_apply, one_smul]
  have hterm : ∀ k : Fin n,
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) *
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) =
      (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
    intro k
    by_cases hi : k = i
    · subst hi; simp [Pi.single_apply, hij]
    · by_cases hj : k = j
      · subst hj; simp [Pi.single_apply, hi]
      · simp [Pi.single_apply, hi, hj]
  have hsum : ∑ k : Fin n,
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) *
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) = 2 := by
    calc ∑ k : Fin n,
            ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) *
            ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k)
        = ∑ k : Fin n, ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun k _ => hterm k
      _ = 1 + 1 := by rw [Finset.sum_add_distrib]; simp
      _ = 2 := by norm_num
  change -(∑ k : Fin n,
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k) *
      ((Pi.single (M := fun _ => ℝ) i 1 + Pi.single (M := fun _ => ℝ) j 1) k)) = -2
  rw [hsum]

lemma gen_sq (n : ℕ) (i : Fin n) : gen n i * gen n i = -1 := by
  rw [gen, CliffordAlgebra.ι_sq_scalar, negDefQ_single, map_neg, map_one]

lemma gen_anti (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    gen n i * gen n j = -(gen n j * gen n i) := by
  have h1 : (gen n i + gen n j) * (gen n i + gen n j) = -2 := by
    dsimp only [gen]
    rw [← map_add, CliffordAlgebra.ι_sq_scalar, negDefQ_single_add n hij, map_neg, map_ofNat]
  rw [add_mul, mul_add, mul_add, gen_sq, gen_sq] at h1
  have h2 : gen n i * gen n j + gen n j * gen n i = 0 := by
    have htwo : (-2 : CliffordAlgebra (negDefQ n)) = -1 + -1 := by norm_num
    rw [htwo] at h1
    have h3 : (-1 + -1) + (gen n i * gen n j + gen n j * gen n i) = (-1 + -1) + 0 := by
      calc (-1 + -1) + (gen n i * gen n j + gen n j * gen n i)
          = (-1 + gen n i * gen n j) + (gen n j * gen n i + -1) := by abel
        _ = -1 + -1 := h1
        _ = (-1 + -1) + 0 := (add_zero _).symm
    exact add_left_cancel h3
  exact eq_neg_of_add_eq_zero_left h2

noncomputable def vecMap {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] (g : Fin n → A) :
    (Fin n → ℝ) →ₗ[ℝ] A where
  toFun v := ∑ i : Fin n, v i • g i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

lemma vecMap_sq_eq {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (g : Fin n → A)
    (hsq : ∀ i, g i * g i = -1)
    (hanti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (v : Fin n → ℝ) :
    vecMap g v * vecMap g v = algebraMap ℝ A (negDefQ n v) := by
  have hdiag : ∀ i, (v i * v i) • (g i * g i) = -((v i * v i) • (1 : A)) := by
    intro i; rw [hsq i, smul_neg]
  have hoff_zero :
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : A) else (v i * v j) • (g i * g j)) = 0 := by
    set S : A :=
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : A) else (v i * v j) • (g i * g j))
    have hneg : S = -S := by
      calc S
          = ∑ j : Fin n, ∑ i : Fin n,
              (if i = j then (0 : A) else (v i * v j) • (g i * g j)) := by
              rw [Finset.sum_comm]
        _ = ∑ j : Fin n, ∑ i : Fin n,
              -(if j = i then (0 : A) else (v j * v i) • (g j * g i)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              by_cases h : i = j
              · subst h; simp
              · have h' : j ≠ i := Ne.symm h
                simp only [if_neg h, if_neg h', mul_comm (v i) (v j), hanti i j h, smul_neg]
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    have htwo : (2 : ℝ) • S = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    have hscaled := congrArg ((2⁻¹ : ℝ) • ·) htwo
    simpa [smul_smul] using hscaled
  have hmul : vecMap g v * vecMap g v =
      ∑ i : Fin n, ∑ j : Fin n, (v i * v j) • (g i * g j) := by
    simp only [vecMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hmul]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, (v i * v j) • (g i * g j) =
      (∑ i : Fin n, (v i * v i) • (g i * g i)) +
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else (v i * v j) • (g i * g j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (v i * v i) • (g i * g i) =
        ∑ j : Fin n, if i = j then (v i * v j) • (g i * g j) else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h]
  rw [hsplit, hoff_zero, add_zero]
  simp only [negDefQ, neg_apply, QuadraticMap.weightedSumSquares_apply,
    one_smul, map_neg, map_sum, Algebra.algebraMap_eq_smul_one, Finset.sum_neg_distrib,
    hdiag]

noncomputable def liftFromGens {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (g : Fin n → A)
    (hsq : ∀ i, g i * g i = -1)
    (hanti : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    CliffordAlgebra (negDefQ n) →ₐ[ℝ] A :=
  CliffordAlgebra.lift (negDefQ n) ⟨vecMap g, vecMap_sq_eq g hsq hanti⟩

lemma liftFromGens_gen {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (g : Fin n → A)
    (hsq : ∀ i, g i * g i = -1)
    (hanti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (i : Fin n) :
    liftFromGens g hsq hanti (gen n i) = g i := by
  simp [liftFromGens, gen, vecMap, CliffordAlgebra.lift_ι_apply, Pi.single_apply]

lemma hom_ext_gen {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {f g : CliffordAlgebra (negDefQ n) →ₐ[ℝ] A}
    (h : ∀ i : Fin n, f (gen n i) = g (gen n i)) :
    f = g := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  change f (CliffordAlgebra.ι (negDefQ n) v) = g (CliffordAlgebra.ι (negDefQ n) v)
  rw [hv, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul]
  exact congrArg (v i • ·) (h i)

def vol8 {A : Type*} [Ring A] (f : Fin 8 → A) : A :=
  f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))))

lemma vol8_mul_self {A : Type*} [Ring A] (f : Fin 8 → A)
    (hsq : ∀ i, f i * f i = -1)
    (hanti : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) :
    vol8 f * vol8 f = 1 := by
  have sq1 : ∀ (i : Fin 8) (x : A), f i * (f i * x) = -x := by
    intro i x
    rw [← mul_assoc, hsq i, neg_mul, one_mul]
  have hpair : ∀ (x : A) (i : Fin 8),
      (x * f i = -(f i * x)) →
      (f i * x) * (f i * x) = x * x := by
    intro x i hx
    calc (f i * x) * (f i * x)
        = f i * ((x * f i) * x) := by simp only [mul_assoc]
      _ = f i * ((-(f i * x)) * x) := by rw [hx]
      _ = -(f i * (f i * (x * x))) := by simp only [neg_mul, mul_neg, mul_assoc]
      _ = x * x := by rw [sq1 i, neg_neg]
  have h_odd_mul : ∀ (i j : Fin 8) (x : A), i ≠ j → x * f i = f i * x →
      (f j * x) * f i = -(f i * (f j * x)) := by
    intro i j x hij hi
    rw [mul_assoc, hi, ← mul_assoc, hanti j i (Ne.symm hij), neg_mul, mul_assoc]
  have hsq_even : ∀ (i : Fin 8) (x : A), x * f i = f i * x →
      (f i * x) * (f i * x) = -(x * x) := by
    intro i x hx
    calc (f i * x) * (f i * x)
        = f i * ((x * f i) * x) := by simp only [mul_assoc]
      _ = f i * ((f i * x) * x) := by rw [hx]
      _ = f i * (f i * (x * x)) := by simp only [mul_assoc]
      _ = -(x * x) := sq1 i _
  have hc6 : ∀ i : Fin 8, i ≠ 7 → f 7 * f i = -(f i * f 7) := fun i h => hanti 7 i (Ne.symm h)
  have hc5 : ∀ i : Fin 8, i ≠ 6 → i ≠ 7 → (f 6 * f 7) * f i = f i * (f 6 * f 7) := by
    intro i h6 h7
    rw [mul_assoc, hc6 i h7, mul_neg, ← mul_assoc, hanti 6 i (Ne.symm h6), neg_mul, neg_neg,
      mul_assoc]
  have hc4 : ∀ i : Fin 8, i ≠ 5 → i ≠ 6 → i ≠ 7 →
      (f 5 * (f 6 * f 7)) * f i = -(f i * (f 5 * (f 6 * f 7))) :=
    fun i h5 h6 h7 => h_odd_mul i 5 _ h5 (hc5 i h6 h7)
  have hc3 : ∀ i : Fin 8, i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      (f 4 * (f 5 * (f 6 * f 7))) * f i = f i * (f 4 * (f 5 * (f 6 * f 7))) := by
    intro i h4 h5 h6 h7
    rw [mul_assoc, hc4 i h5 h6 h7, mul_neg, ← mul_assoc, hanti 4 i (Ne.symm h4), neg_mul, neg_neg,
      mul_assoc]
  have hc2 : ∀ i : Fin 8, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      (f 3 * (f 4 * (f 5 * (f 6 * f 7)))) * f i = -(f i * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))) :=
    fun i h3 h4 h5 h6 h7 => h_odd_mul i 3 _ h3 (hc3 i h4 h5 h6 h7)
  have hc1 : ∀ i : Fin 8, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))) * f i =
      f i * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))) := by
    intro i h2 h3 h4 h5 h6 h7
    rw [mul_assoc, hc2 i h3 h4 h5 h6 h7, mul_neg, ← mul_assoc, hanti 2 i (Ne.symm h2), neg_mul,
      neg_neg, mul_assoc]
  have hc0 : ∀ i : Fin 8, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7)))))) * f i =
      -(f i * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))))) :=
    fun i h1 h2 h3 h4 h5 h6 h7 => h_odd_mul i 1 _ h1 (hc1 i h2 h3 h4 h5 h6 h7)
  have h7 : f 7 * f 7 = -1 := hsq 7
  have h6 : (f 6 * f 7) * (f 6 * f 7) = -1 := by
    rw [hpair _ 6 (hc6 6 (by decide)), h7]
  have h5 : (f 5 * (f 6 * f 7)) * (f 5 * (f 6 * f 7)) = 1 := by
    rw [hsq_even 5 _ (hc5 5 (by decide) (by decide)), h6, neg_neg]
  have h4 : (f 4 * (f 5 * (f 6 * f 7))) * (f 4 * (f 5 * (f 6 * f 7))) = 1 := by
    rw [hpair _ 4 (hc4 4 (by decide) (by decide) (by decide)), h5]
  have h3 : (f 3 * (f 4 * (f 5 * (f 6 * f 7)))) * (f 3 * (f 4 * (f 5 * (f 6 * f 7)))) = -1 := by
    rw [hsq_even 3 _ (hc3 3 (by decide) (by decide) (by decide) (by decide)), h4]
  have h2 : (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))) *
      (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7))))) = -1 := by
    rw [hpair _ 2 (hc2 2 (by decide) (by decide) (by decide) (by decide) (by decide)), h3]
  have h1 : (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7)))))) *
      (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * f 7)))))) = 1 := by
    rw [hsq_even 1 _ (hc1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      h2, neg_neg]
  unfold vol8
  rw [hpair _ 0 (hc0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)), h1]

lemma vol8_mul_gen {A : Type*} [Ring A] (f : Fin 8 → A)
    (hanti : ∀ i j, i ≠ j → f i * f j = -(f j * f i))
    (k : Fin 8) :
    vol8 f * f k = -(f k * vol8 f) := by
  have step_ne : ∀ (i : Fin 8) (x : A), i ≠ k → x * f k = -(f k * x) →
      (f i * x) * f k = f k * (f i * x) := by
    intro i x hik hx
    rw [mul_assoc, hx, mul_neg, ← mul_assoc, hanti i k hik, neg_mul, neg_neg, mul_assoc]
  have step_ne' : ∀ (i : Fin 8) (x : A), i ≠ k → x * f k = f k * x →
      (f i * x) * f k = -(f k * (f i * x)) := by
    intro i x hik hx
    rw [mul_assoc, hx, ← mul_assoc, hanti i k hik, neg_mul, mul_assoc]
  have step_eq : ∀ {x : A}, x * f k = -(f k * x) →
      (f k * x) * f k = -(f k * (f k * x)) := by
    intro x hx
    rw [mul_assoc, hx, mul_neg]
  have step_eq' : ∀ {x : A}, x * f k = f k * x →
      (f k * x) * f k = f k * (f k * x) := by
    intro x hx
    rw [mul_assoc, hx]
  unfold vol8
  fin_cases k
  · have h6 : (f 6 * f 7) * f 0 = f 0 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 0 (by decide))
    have h5 := step_ne' 5 _ (by decide) h6
    have h4 := step_ne 4 _ (by decide) h5
    have h3 := step_ne' 3 _ (by decide) h4
    have h2 := step_ne 2 _ (by decide) h3
    have h1 := step_ne' 1 _ (by decide) h2
    exact step_eq h1
  · have h6 : (f 6 * f 7) * f 1 = f 1 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 1 (by decide))
    have h5 := step_ne' 5 _ (by decide) h6
    have h4 := step_ne 4 _ (by decide) h5
    have h3 := step_ne' 3 _ (by decide) h4
    have h2 := step_ne 2 _ (by decide) h3
    have h1 := step_eq' h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 2 = f 2 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 2 (by decide))
    have h5 := step_ne' 5 _ (by decide) h6
    have h4 := step_ne 4 _ (by decide) h5
    have h3 := step_ne' 3 _ (by decide) h4
    have h2 := step_eq h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 3 = f 3 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 3 (by decide))
    have h5 := step_ne' 5 _ (by decide) h6
    have h4 := step_ne 4 _ (by decide) h5
    have h3 := step_eq' h4
    have h2 := step_ne' 2 _ (by decide) h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 4 = f 4 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 4 (by decide))
    have h5 := step_ne' 5 _ (by decide) h6
    have h4 := step_eq h5
    have h3 := step_ne 3 _ (by decide) h4
    have h2 := step_ne' 2 _ (by decide) h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 5 = f 5 * (f 6 * f 7) := step_ne 6 _ (by decide) (hanti 7 5 (by decide))
    have h5 := step_eq' h6
    have h4 := step_ne' 4 _ (by decide) h5
    have h3 := step_ne 3 _ (by decide) h4
    have h2 := step_ne' 2 _ (by decide) h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 6 = -(f 6 * (f 6 * f 7)) := step_eq (hanti 7 6 (by decide))
    have h5 := step_ne 5 _ (by decide) h6
    have h4 := step_ne' 4 _ (by decide) h5
    have h3 := step_ne 3 _ (by decide) h4
    have h2 := step_ne' 2 _ (by decide) h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1
  · have h6 : (f 6 * f 7) * f 7 = -(f 7 * (f 6 * f 7)) := by
      calc (f 6 * f 7) * f 7
          = (-(f 7 * f 6)) * f 7 := by rw [hanti 6 7 (by decide)]
        _ = -(f 7 * (f 6 * f 7)) := by rw [neg_mul, mul_assoc]
    have h5 := step_ne 5 _ (by decide) h6
    have h4 := step_ne' 4 _ (by decide) h5
    have h3 := step_ne 3 _ (by decide) h4
    have h2 := step_ne' 2 _ (by decide) h3
    have h1 := step_ne 1 _ (by decide) h2
    exact step_ne' 0 _ (by decide) h1

lemma mul_vol8_of_anticomm {A : Type*} [Ring A] (f : Fin 8 → A) (a : A)
    (h : ∀ j : Fin 8, a * f j = -(f j * a)) :
    a * vol8 f = vol8 f * a := by
  have step : ∀ (i : Fin 8) (x : A), a * x = -(x * a) → a * (f i * x) = (f i * x) * a := by
    intro i x hx
    rw [← mul_assoc, h i, neg_mul, mul_assoc, hx, mul_neg, neg_neg, ← mul_assoc]
  have step' : ∀ (i : Fin 8) (x : A), a * x = x * a → a * (f i * x) = -((f i * x) * a) := by
    intro i x hx
    rw [← mul_assoc, h i, neg_mul, mul_assoc, hx, ← mul_assoc]
  unfold vol8
  exact step 0 _ (step' 1 _ (step 2 _ (step' 3 _ (step 4 _ (step' 5 _ (step 6 _ (h 7)))))))

lemma map_vol8 {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (f : Fin 8 → A) :
    φ (vol8 f) = vol8 (fun j => φ (f j)) := by
  simp [vol8, map_mul]

end OMA.P_mo_347468

theorem OMA.solution : type_of% @OMA.S_mo_347468.main := by
  intro n
  let ClN := CliffordAlgebra (negDefQ n)
  let Cl8 := CliffordAlgebra (negDefQ 8)
  let ClN8 := CliffordAlgebra (negDefQ (n + 8))
  let T := TensorProduct ℝ ClN Cl8
  have htmul_mul : ∀ (a₁ a₂ : ClN) (b₁ b₂ : Cl8),
      TensorProduct.tmul ℝ a₁ b₁ * TensorProduct.tmul ℝ a₂ b₂ =
      TensorProduct.tmul ℝ (a₁ * a₂) (b₁ * b₂) :=
    fun a₁ a₂ b₁ b₂ => Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂
  let ω : Cl8 := OMA.P_mo_347468.vol8 (OMA.P_mo_347468.gen 8)
  have hω_sq : ω * ω = 1 :=
    OMA.P_mo_347468.vol8_mul_self _ (OMA.P_mo_347468.gen_sq 8)
      (fun i j h => OMA.P_mo_347468.gen_anti 8 h)
  have hω_anti : ∀ k : Fin 8, ω * OMA.P_mo_347468.gen 8 k = -(OMA.P_mo_347468.gen 8 k * ω) :=
    OMA.P_mo_347468.vol8_mul_gen _ (fun i j h => OMA.P_mo_347468.gen_anti 8 h)
  let φGens : Fin (n + 8) → T :=
    Fin.addCases
      (fun i : Fin n => TensorProduct.tmul ℝ (OMA.P_mo_347468.gen n i) ω)
      (fun j : Fin 8 => TensorProduct.tmul ℝ (1 : ClN) (OMA.P_mo_347468.gen 8 j))
  have hφ_sq : ∀ k : Fin (n + 8), φGens k * φGens k = -1 := by
    refine Fin.addCases ?_ ?_
    · intro i
      simp only [φGens, Fin.addCases_left, htmul_mul, hω_sq]
      rw [OMA.P_mo_347468.gen_sq, TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]
    · intro j
      simp only [φGens, Fin.addCases_right, htmul_mul, one_mul]
      rw [OMA.P_mo_347468.gen_sq, TensorProduct.tmul_neg, Algebra.TensorProduct.one_def]
  have hφ_anti : ∀ k l : Fin (n + 8), k ≠ l → φGens k * φGens l = -(φGens l * φGens k) := by
    intro k l
    refine Fin.addCases (motive := fun k => ∀ l, k ≠ l → φGens k * φGens l = -(φGens l * φGens k))
      ?_ ?_ k l
    · intro i l
      refine Fin.addCases
        (motive := fun l => Fin.castAdd 8 i ≠ l →
          φGens (Fin.castAdd 8 i) * φGens l = -(φGens l * φGens (Fin.castAdd 8 i)))
        ?_ ?_ l
      · intro i' hne
        have hi : i ≠ i' := fun h => hne (congrArg (Fin.castAdd 8) h)
        simp only [φGens, Fin.addCases_left, htmul_mul,
          OMA.P_mo_347468.gen_anti n hi, TensorProduct.neg_tmul]
      · intro j _
        simp only [φGens, Fin.addCases_left, Fin.addCases_right,
          htmul_mul, mul_one, one_mul, hω_anti j, TensorProduct.tmul_neg]
    · intro j l
      refine Fin.addCases
        (motive := fun l => Fin.natAdd n j ≠ l →
          φGens (Fin.natAdd n j) * φGens l = -(φGens l * φGens (Fin.natAdd n j)))
        ?_ ?_ l
      · intro i _
        have h' : OMA.P_mo_347468.gen 8 j * ω = -(ω * OMA.P_mo_347468.gen 8 j) := by
          rw [hω_anti j, neg_neg]
        simp only [φGens, Fin.addCases_left, Fin.addCases_right,
          htmul_mul, one_mul, mul_one, h', TensorProduct.tmul_neg]
      · intro j' hne
        have hj : j ≠ j' := fun h => hne (congrArg (Fin.natAdd n) h)
        simp only [φGens, Fin.addCases_right, htmul_mul, one_mul,
          OMA.P_mo_347468.gen_anti 8 hj, TensorProduct.tmul_neg]
  let φ : ClN8 →ₐ[ℝ] T := OMA.P_mo_347468.liftFromGens φGens hφ_sq hφ_anti
  let gR : Fin 8 → ClN8 := fun j => OMA.P_mo_347468.gen (n + 8) (Fin.natAdd n j)
  let Ω : ClN8 := OMA.P_mo_347468.vol8 gR
  have hgR_sq : ∀ j : Fin 8, gR j * gR j = -1 := fun j => OMA.P_mo_347468.gen_sq (n + 8) _
  have hgR_anti : ∀ j₁ j₂ : Fin 8, j₁ ≠ j₂ → gR j₁ * gR j₂ = -(gR j₂ * gR j₁) := by
    intro j₁ j₂ hj
    exact OMA.P_mo_347468.gen_anti (n + 8) (fun h => hj (by
      have := congrArg Fin.val h
      simp at this
      exact Fin.ext this))
  have hΩ_sq : Ω * Ω = 1 := OMA.P_mo_347468.vol8_mul_self gR hgR_sq hgR_anti
  have hΩ_anti : ∀ j : Fin 8, Ω * gR j = -(gR j * Ω) := OMA.P_mo_347468.vol8_mul_gen gR hgR_anti
  have hcast_ne_nat : ∀ (i : Fin n) (j : Fin 8), Fin.castAdd 8 i ≠ Fin.natAdd n j := by
    intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  have hL_comm_Ω : ∀ i : Fin n,
      OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i) * Ω =
      Ω * OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i) := fun i =>
    OMA.P_mo_347468.mul_vol8_of_anticomm gR _ (fun j =>
      OMA.P_mo_347468.gen_anti (n + 8) (hcast_ne_nat i j))
  let gL : Fin n → ClN8 := fun i => OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i) * Ω
  have hgL_mul : ∀ i₁ i₂ : Fin n, gL i₁ * gL i₂ =
      OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i₁) *
      OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i₂) := by
    intro i₁ i₂
    dsimp only [gL]
    rw [mul_assoc, ← mul_assoc Ω, ← hL_comm_Ω i₂, mul_assoc, hΩ_sq, mul_one]
  have hgL_sq : ∀ i : Fin n, gL i * gL i = -1 := by
    intro i
    rw [hgL_mul, OMA.P_mo_347468.gen_sq]
  have hgL_anti : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → gL i₁ * gL i₂ = -(gL i₂ * gL i₁) := by
    intro i₁ i₂ hi
    have hne : Fin.castAdd 8 i₁ ≠ Fin.castAdd 8 i₂ := fun h => hi (by
      have := congrArg Fin.val h
      simp at this
      exact Fin.ext this)
    rw [hgL_mul, hgL_mul, OMA.P_mo_347468.gen_anti (n + 8) hne]
  let ψL : ClN →ₐ[ℝ] ClN8 := OMA.P_mo_347468.liftFromGens gL hgL_sq hgL_anti
  let ψR : Cl8 →ₐ[ℝ] ClN8 := OMA.P_mo_347468.liftFromGens gR hgR_sq hgR_anti
  have hgLR_comm : ∀ (i : Fin n) (j : Fin 8), Commute (gL i) (gR j) := by
    intro i j
    change gL i * gR j = gR j * gL i
    dsimp only [gL]
    rw [mul_assoc, hΩ_anti j, mul_neg, ← mul_assoc,
      OMA.P_mo_347468.gen_anti (n + 8) (hcast_ne_nat i j), neg_mul, neg_neg, mul_assoc]
  have hcomm_gen_all : ∀ (i : Fin n) (y : Cl8), Commute (gL i) (ψR y) := by
    intro i y
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r (gL i) |>.symm
    | ι v =>
      have hv : v = ∑ j : Fin 8, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      rw [hv, map_sum, map_sum]
      refine Commute.sum_right _ _ _ fun j _ => ?_
      rw [map_smul, map_smul]
      have : ψR (OMA.P_mo_347468.gen 8 j) = gR j :=
        OMA.P_mo_347468.liftFromGens_gen gR hgR_sq hgR_anti j
      change Commute (gL i) (v j • ψR (OMA.P_mo_347468.gen 8 j))
      rw [this]
      exact (hgLR_comm i j).smul_right (v j)
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_right hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_right hb
  have hcomm_all : ∀ (x : ClN) (y : Cl8), Commute (ψL x) (ψR y) := by
    intro x y
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r (ψR y)
    | ι v =>
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      rw [hv, map_sum, map_sum]
      refine Commute.sum_left _ _ _ fun i _ => ?_
      rw [map_smul, map_smul]
      have : ψL (OMA.P_mo_347468.gen n i) = gL i :=
        OMA.P_mo_347468.liftFromGens_gen gL hgL_sq hgL_anti i
      change Commute (v i • ψL (OMA.P_mo_347468.gen n i)) (ψR y)
      rw [this]
      exact (hcomm_gen_all i y).smul_left (v i)
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_left hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_left hb
  let ψ : T →ₐ[ℝ] ClN8 := Algebra.TensorProduct.lift ψL ψR hcomm_all
  have hψ_tmul : ∀ (a : ClN) (b : Cl8), ψ (TensorProduct.tmul ℝ a b) = ψL a * ψR b :=
    fun _ _ => rfl
  have hψL_gen : ∀ i : Fin n, ψL (OMA.P_mo_347468.gen n i) = gL i :=
    OMA.P_mo_347468.liftFromGens_gen gL hgL_sq hgL_anti
  have hψR_gen : ∀ j : Fin 8, ψR (OMA.P_mo_347468.gen 8 j) = gR j :=
    OMA.P_mo_347468.liftFromGens_gen gR hgR_sq hgR_anti
  have hψR_ω : ψR ω = Ω := by
    change ψR (OMA.P_mo_347468.vol8 (OMA.P_mo_347468.gen 8)) = OMA.P_mo_347468.vol8 gR
    rw [OMA.P_mo_347468.map_vol8]
    congr 1
    funext j
    exact hψR_gen j
  have hφ_gL : ∀ i : Fin n,
      φ (OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i)) =
      TensorProduct.tmul ℝ (OMA.P_mo_347468.gen n i) ω := by
    intro i
    dsimp only [φ]
    rw [OMA.P_mo_347468.liftFromGens_gen]
    simp [φGens]
  have hφ_gR : ∀ j : Fin 8, φ (gR j) = TensorProduct.tmul ℝ (1 : ClN) (OMA.P_mo_347468.gen 8 j) := by
    intro j
    dsimp only [φ, gR]
    rw [OMA.P_mo_347468.liftFromGens_gen]
    simp [φGens]
  have hφ_Ω : φ Ω = TensorProduct.tmul ℝ (1 : ClN) ω := by
    change φ (OMA.P_mo_347468.vol8 gR) = TensorProduct.tmul ℝ (1 : ClN) (OMA.P_mo_347468.vol8 _)
    rw [OMA.P_mo_347468.map_vol8]
    simp only [hφ_gR, OMA.P_mo_347468.vol8, htmul_mul, one_mul]
  have hψφ : ψ.comp φ = AlgHom.id ℝ ClN8 := by
    apply OMA.P_mo_347468.hom_ext_gen
    refine Fin.addCases ?_ ?_
    · intro i
      change ψ (φ (OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i))) =
        OMA.P_mo_347468.gen (n + 8) (Fin.castAdd 8 i)
      rw [hφ_gL, hψ_tmul, hψL_gen, hψR_ω]
      dsimp only [gL]
      rw [mul_assoc, hΩ_sq, mul_one]
    · intro j
      change ψ (φ (gR j)) = gR j
      rw [hφ_gR, hψ_tmul, map_one, one_mul, hψR_gen]
  have hφψ : φ.comp ψ = AlgHom.id ℝ T := by
    apply Algebra.TensorProduct.ext
    · apply OMA.P_mo_347468.hom_ext_gen
      intro i
      change φ (ψ (TensorProduct.tmul ℝ (OMA.P_mo_347468.gen n i) 1)) =
        TensorProduct.tmul ℝ (OMA.P_mo_347468.gen n i) 1
      rw [hψ_tmul, map_one, mul_one, hψL_gen]
      dsimp only [gL]
      rw [map_mul, hφ_gL, hφ_Ω, htmul_mul, mul_one, hω_sq]
    · apply OMA.P_mo_347468.hom_ext_gen
      intro j
      change φ (ψ (TensorProduct.tmul ℝ (1 : ClN) (OMA.P_mo_347468.gen 8 j))) =
        TensorProduct.tmul ℝ (1 : ClN) (OMA.P_mo_347468.gen 8 j)
      rw [hψ_tmul, map_one, one_mul, hψR_gen, hφ_gR]
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ⟩
