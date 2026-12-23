import OMAStatements.S_mo_311079
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

namespace OMA.P_mo_311079

open Matrix

private def E {K : Type} [Field K] {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

private lemma E_apply {K : Type} [Field K] {m : ℕ} (i j a b : Fin m) :
    (E i j : Matrix (Fin m) (Fin m) K) a b = if a = i ∧ b = j then 1 else 0 := rfl

private lemma E_mul_E {K : Type} [Field K] {m : ℕ} (i j k l : Fin m) :
    (E i j : Matrix (Fin m) (Fin m) K) * E k l = if j = k then E i l else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [E_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, E_apply]
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = l
      · subst hb
        simp only [true_and, and_true, ↓reduceIte]
        have hterm : ∀ x : Fin m,
            (if x = j then (1 : K) else 0) * (if x = j then 1 else 0) =
            if x = j then 1 else 0 := by
          intro x
          by_cases hx : x = j <;> simp [hx]
        simp_rw [hterm]
        simp
      · simp only [hb, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ => by simp
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => by simp
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = j
    · subst hx; simp [hjk]
    · simp [hx]

private lemma sum_E_diag {K : Type} [Field K] {m : ℕ} :
    (∑ i : Fin m, (E i i : Matrix (Fin m) (Fin m) K)) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [E_apply]
  by_cases hab : a = b
  · subst hab
    have hterm : ∀ x : Fin m, (if a = x ∧ a = x then (1 : K) else 0) = if x = a then 1 else 0 := by
      intro x
      by_cases hx : x = a
      · subst hx; simp
      · have hx' : a ≠ x := Ne.symm hx
        simp [hx, hx']
    simp_rw [hterm]
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : a = x
    · subst hx; simp [Ne.symm hab]
    · simp [hx]

private lemma matrix_decomp_E {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    A = ∑ i : Fin m, ∑ j : Fin m, A i j • (E i j : Matrix (Fin m) (Fin m) K) := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, A i j * (if a = i ∧ b = j then 1 else 0)) =
      if i = a then A a b else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      have ht : ∀ j : Fin m, A i j * (if i = i ∧ b = j then 1 else 0) =
          if j = b then A i b else 0 := by
        intro j
        by_cases hj : j = b
        · subst hj; simp
        · have hj' : b ≠ j := Ne.symm hj
          simp [hj, hj']
      rw [Finset.sum_congr rfl fun j _ => ht j, Finset.sum_ite_eq']
      simp
    · have hne : a ≠ i := Ne.symm hi
      simp [hi, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq']
  simp

section Part1

private lemma diagonal_injective {K : Type} [Field K] (m : ℕ) :
    Function.Injective (Matrix.diagonal : (Fin m → K) → Matrix (Fin m) (Fin m) K) := by
  intro f g h
  funext i
  have hi := congr_fun (congr_fun h i) i
  simpa [Matrix.diagonal_apply_eq] using hi

private lemma diagonal_masa {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    (∀ f : Fin m → K, A * Matrix.diagonal f = Matrix.diagonal f * A) ↔
    ∃ g : Fin m → K, A = Matrix.diagonal g := by
  constructor
  · intro hcomm
    refine ⟨fun i => A i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      let f : Fin m → K := fun k => if k = i then 1 else 0
      have h := congr_fun (congr_fun (hcomm f) i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, f, ↓reduceIte, one_mul,
        if_neg (Ne.symm hij), mul_zero] at h
      exact h.symm
  · rintro ⟨g, rfl⟩ f
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm (g i) (f i)

private lemma matrix_noncommutative {K : Type} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    ∃ A B : Matrix (Fin m) (Fin m) K, A * B ≠ B * A := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i0, i1] at hv
  refine ⟨E i0 i1, E i1 i0, ?_⟩
  intro h
  rw [E_mul_E, E_mul_E, if_pos rfl, if_pos rfl] at h
  have h00 := congr_fun (congr_fun h i0) i0
  simp [E_apply, h01] at h00

private lemma matrix_center_scalar {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) K) :
    (∀ B : Matrix (Fin m) (Fin m) K, A * B = B * A) ↔
    ∃ c : K, A = c • (1 : Matrix (Fin m) (Fin m) K) := by
  constructor
  · intro hcomm
    obtain ⟨g, rfl⟩ := (diagonal_masa A).mp (fun f => hcomm (Matrix.diagonal f))
    let i0 : Fin m := ⟨0, hm⟩
    refine ⟨g i0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have h := congr_fun (congr_fun (hcomm (E i i0)) i) i0
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, E_apply, and_self, ↓reduceIte,
        mul_one, one_mul] at h
      simp [h]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · rintro ⟨c, rfl⟩ B
    simp

end Part1

section Part2

private def ι_alg {K : Type} [Field K] (m k : ℕ) :
    (Fin m → K) →ₐ[K] (Fin m × Fin k → K) where
  toFun f p := f p.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def Φ_alg {K : Type} [Field K] (m k : ℕ) :
    Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K where
  toFun A := Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0
  map_one' := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j1 = j2
    · subst hj; simp
    · simp [hj]
  map_mul' A B := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    by_cases hj : j1 = j2
    · subst hj
      simp only [↓reduceIte]
      have hinner : ∀ x : Fin m,
          (∑ y : Fin k, (if j1 = y then A i1 x else 0) * (if y = j1 then B x i2 else 0)) =
          A i1 x * B x i2 := by
        intro x
        have ht : ∀ y : Fin k,
            (if j1 = y then A i1 x else 0) * (if y = j1 then B x i2 else 0) =
            if y = j1 then A i1 x * B x i2 else 0 := by
          intro y
          by_cases hy : y = j1
          · subst hy; simp
          · have hy' : j1 ≠ y := Ne.symm hy
            simp [hy, hy']
        simp_rw [ht]
        simp
      simp_rw [hinner]
    · simp only [hj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : j1 = y
      · subst hy; simp [hj]
      · simp [hy]
  map_zero' := by
    ext p q
    simp [Matrix.of_apply]
  map_add' A B := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply]
    by_cases h : p.2 = q.2 <;> simp [h]
  commutes' r := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hj : j1 = j2
    · subst hj; simp
    · simp [hj]

private lemma Φ_alg_apply {K : Type} [Field K] (m k : ℕ) (A : Matrix (Fin m) (Fin m) K)
    (p q : Fin m × Fin k) :
    Φ_alg m k A p q = if p.2 = q.2 then A p.1 q.1 else 0 := rfl

private lemma part2_uhf_compat {K : Type} [Field K] [StarRing K] (m k : ℕ) (hk : 1 ≤ k) :
    ∃ (ι : (Fin m → K) →ₐ[K] (Fin m × Fin k → K))
      (Φ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K),
      Function.Injective ι ∧
      Function.Injective Φ ∧
      (∀ f p, ι f p = f p.1) ∧
      (∀ A p q, Φ A p q = if p.2 = q.2 then A p.1 q.1 else 0) ∧
      (∀ f, Φ (Matrix.diagonal f) = Matrix.diagonal (ι f)) ∧
      (∀ A, Φ A.conjTranspose = (Φ A).conjTranspose) := by
  let j0 : Fin k := ⟨0, hk⟩
  refine ⟨ι_alg m k, Φ_alg m k, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro f g h
    funext i
    exact congr_fun h (i, j0)
  · intro A B h
    ext i1 i2
    have h0 := congr_fun (congr_fun h (i1, j0)) (i2, j0)
    rw [Φ_alg_apply, Φ_alg_apply, if_pos rfl, if_pos rfl] at h0
    exact h0
  · intro f
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    rw [Φ_alg_apply, Matrix.diagonal_apply]
    change (if j1 = j2 then Matrix.diagonal f i1 i2 else 0) =
      if (i1, j1) = (i2, j2) then f i1 else 0
    simp only [Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hj : j1 = j2
    · subst hj; simp
    · simp [hj]
  · intro A
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    rw [Φ_alg_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Φ_alg_apply]
    by_cases hj : j1 = j2
    · subst hj; simp
    · have hj' : j2 ≠ j1 := Ne.symm hj
      simp [hj, hj']

end Part2

section Part3

private lemma part3_unique_trace {K : Type} [Field K] [CharZero K] (m : ℕ) (hm : 1 ≤ m) :
    let τ : Matrix (Fin m) (Fin m) K → K := fun A => (m : K)⁻¹ * Matrix.trace A
    (∀ A B : Matrix (Fin m) (Fin m) K, τ (A * B) = τ (B * A)) ∧
    τ 1 = 1 ∧
    (∀ f : Fin m → K, τ (Matrix.diagonal f) = (m : K)⁻¹ * ∑ i : Fin m, f i) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ∀ A : Matrix (Fin m) (Fin m) K,
        ((m * k : ℕ) : K)⁻¹ *
          Matrix.trace (fun (p q : Fin m × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) =
        τ A) ∧
    (∀ φ : Matrix (Fin m) (Fin m) K →ₗ[K] K,
      (∀ A B : Matrix (Fin m) (Fin m) K, φ (A * B) = φ (B * A)) → φ 1 = 1 → ∀ A, φ A = τ A) := by
  intro τ
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    dsimp only [τ]
    rw [Matrix.trace_mul_comm]
  · simp only [τ, Matrix.trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ hm0
  · intro f
    simp only [τ, Matrix.trace_diagonal]
  · intro k hk A
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr : Matrix.trace (fun (p q : Fin m × Fin k) => if p.2 = q.2 then A p.1 q.1 else 0) =
        (k : K) * Matrix.trace A := by
      change (∑ p : Fin m × Fin k, if p.2 = p.2 then A p.1 p.1 else 0) = (k : K) * Matrix.trace A
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      rfl
    dsimp only [τ]
    rw [htr, Nat.cast_mul, mul_inv, mul_assoc (m : K)⁻¹, ← mul_assoc (k : K)⁻¹,
      inv_mul_cancel₀ hk0, one_mul]
  · intro φ htr h1 A
    have hE_off : ∀ i j : Fin m, i ≠ j → φ (E i j) = 0 := by
      intro i j hij
      have hmul1 : (E i i : Matrix (Fin m) (Fin m) K) * E i j = E i j := by
        rw [E_mul_E, if_pos rfl]
      have hmul2 : (E i j : Matrix (Fin m) (Fin m) K) * E i i = 0 := by
        rw [E_mul_E, if_neg (Ne.symm hij)]
      rw [← hmul1, htr, hmul2, map_zero]
    have hE_diag_eq : ∀ i j : Fin m, φ (E i i) = φ (E j j) := by
      intro i j
      have h1' : (E i j : Matrix (Fin m) (Fin m) K) * E j i = E i i := by
        rw [E_mul_E, if_pos rfl]
      have h2' : (E j i : Matrix (Fin m) (Fin m) K) * E i j = E j j := by
        rw [E_mul_E, if_pos rfl]
      rw [← h1', htr, h2']
    let i0 : Fin m := ⟨0, hm⟩
    have hE_diag_val : ∀ i : Fin m, φ (E i i) = (m : K)⁻¹ := by
      intro i
      have hsum : (m : K) * φ (E i0 i0) = 1 := by
        have h := congr_arg φ (sum_E_diag (K := K) (m := m))
        rw [map_sum, h1] at h
        have hconst : ∑ x : Fin m, φ (E x x) = (m : K) * φ (E i0 i0) := by
          have heq : ∀ x : Fin m, φ (E x x) = φ (E i0 i0) := fun x => hE_diag_eq x i0
          simp_rw [heq]
          simp [nsmul_eq_mul]
        rw [hconst] at h
        exact h
      rw [hE_diag_eq i i0]
      exact eq_inv_of_mul_eq_one_right hsum
    conv_lhs => rw [matrix_decomp_E A]
    rw [map_sum]
    have hrow : ∀ i : Fin m,
        φ (∑ j : Fin m, A i j • (E i j : Matrix (Fin m) (Fin m) K)) = A i i * (m : K)⁻¹ := by
      intro i
      rw [map_sum]
      have hterm : ∀ j : Fin m,
          φ (A i j • (E i j : Matrix (Fin m) (Fin m) K)) =
          if j = i then A i i * (m : K)⁻¹ else 0 := by
        intro j
        rw [map_smul, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [hE_diag_val]
        · simp [hji, hE_off i j (Ne.symm hji)]
      simp_rw [hterm]
      simp
    simp_rw [hrow]
    simp only [τ, Matrix.trace, Matrix.diag_apply]
    rw [← Finset.sum_mul, mul_comm]

end Part3

section Part4

private lemma matrix_algHom_injective {K : Type} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    (ψ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K) :
    Function.Injective ψ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  rw [eq_bot_iff]
  intro A hA
  rw [RingHom.mem_ker] at hA
  change ψ A = 0 at hA
  rw [Submodule.mem_bot]
  by_contra hAne
  have hex : ∃ i j : Fin m, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAne
    ext i j
    exact hall i j
  obtain ⟨i0, j0, hAij⟩ := hex
  have hsum : (∑ k : Fin m, (E k i0 : Matrix (Fin m) (Fin m) K) * A * E j0 k) = A i0 j0 • 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ k : Fin m,
        (((E k i0 : Matrix (Fin m) (Fin m) K) * A * (E j0 k : Matrix (Fin m) (Fin m) K)) :
          Matrix (Fin m) (Fin m) K) a b =
        if k = a ∧ k = b then A i0 j0 else 0 := by
      intro k
      let M : Matrix (Fin m) (Fin m) K := (E k i0 : Matrix (Fin m) (Fin m) K) * A
      change ((M * (E j0 k : Matrix (Fin m) (Fin m) K)) : Matrix (Fin m) (Fin m) K) a b = _
      rw [Matrix.mul_apply]
      have h1 : ∀ x : Fin m,
          M a x * (E j0 k : Matrix (Fin m) (Fin m) K) x b =
          if x = j0 ∧ b = k then M a j0 else 0 := by
        intro x
        simp only [E_apply]
        by_cases hx : x = j0
        · subst hx
          by_cases hb : b = k <;> simp [hb]
        · simp [hx]
      simp_rw [h1]
      have h2 : (∑ x : Fin m, if x = j0 ∧ b = k then M a j0 else 0) =
          if b = k then M a j0 else 0 := by
        by_cases hb : b = k <;> simp [hb]
      rw [h2]
      have h3 : M a j0 = if a = k then A i0 j0 else 0 := by
        change ((E k i0 : Matrix (Fin m) (Fin m) K) * A) a j0 = _
        rw [Matrix.mul_apply]
        have ht : ∀ y : Fin m, (E k i0 : Matrix (Fin m) (Fin m) K) a y * A y j0 =
            if y = i0 ∧ a = k then A i0 j0 else 0 := by
          intro y
          simp only [E_apply]
          by_cases hy : y = i0
          · subst hy
            by_cases ha : a = k <;> simp [ha]
          · simp [hy]
        simp_rw [ht]
        by_cases ha : a = k <;> simp [ha]
      rw [h3]
      by_cases hka : k = a
      · subst hka
        by_cases hkb : k = b
        · subst hkb; simp
        · have hbk : b ≠ k := Ne.symm hkb
          simp [hkb, hbk]
      · have hak : a ≠ k := Ne.symm hka
        simp [hka, hak]
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    · simp only [hab, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
  have h0 : ψ (A i0 j0 • (1 : Matrix (Fin m) (Fin m) K)) = 0 := by
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, map_mul, hA, mul_zero, zero_mul]
  rw [map_smul, map_one] at h0
  have h00 := congr_fun (congr_fun h0 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00
  exact hAij h00

private lemma matrix_algHom_iff_dvd {K : Type} [Field K] (m n : ℕ) (hm : 1 ≤ m) :
    Nonempty (Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K) ↔ m ∣ n := by
  constructor
  · rintro ⟨ψ⟩
    let i0 : Fin m := ⟨0, hm⟩
    let p : Fin m → (Fin n → K) →ₗ[K] (Fin n → K) := fun i => Matrix.mulVecLin (ψ (E i i))
    let u : Fin m → (Fin n → K) →ₗ[K] (Fin n → K) := fun i => Matrix.mulVecLin (ψ (E i i0))
    let v : Fin m → (Fin n → K) →ₗ[K] (Fin n → K) := fun i => Matrix.mulVecLin (ψ (E i0 i))
    let W : Fin m → Submodule K (Fin n → K) := fun i => LinearMap.range (p i)
    have hp_mul : ∀ i j : Fin m, (p i).comp (p j) = if i = j then p i else 0 := by
      intro i j
      ext x k
      simp only [p, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [← map_mul, E_mul_E]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hpu : ∀ i : Fin m, (u i).comp (v i) = p i := by
      intro i
      ext x k
      simp only [p, u, v, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [← map_mul, E_mul_E, if_pos rfl]
    have hvp : ∀ i : Fin m, (v i).comp (u i) = p i0 := by
      intro i
      ext x k
      simp only [p, u, v, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [← map_mul, E_mul_E, if_pos rfl]
    have hp_sum : ∀ x : Fin n → K, (∑ i : Fin m, p i x) = x := by
      intro x
      have h1 : (∑ i : Fin m, ψ (E i i)) = 1 := by
        rw [← map_sum, sum_E_diag, map_one]
      have h2 : (∑ i : Fin m, p i x) = Matrix.mulVecLin (∑ i : Fin m, ψ (E i i)) x := by
        simp only [p, Matrix.mulVecLin_apply, Matrix.sum_mulVec]
      rw [h2, h1, Matrix.mulVecLin_apply, Matrix.one_mulVec]
    have hW_equiv : ∀ i : Fin m, W i ≃ₗ[K] W i0 := fun i =>
      { toFun := fun w => ⟨v i w.1, by
          refine ⟨v i w.1, ?_⟩
          simp only [p, v, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          rw [← map_mul, E_mul_E, if_pos rfl]⟩
        invFun := fun w => ⟨u i w.1, by
          refine ⟨u i w.1, ?_⟩
          simp only [p, u, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          rw [← map_mul, E_mul_E, if_pos rfl]⟩
        map_add' := fun x y => Subtype.ext (map_add (v i) x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul (v i) r x.1)
        left_inv := fun w => by
          apply Subtype.ext
          change (u i) ((v i) w.1) = w.1
          obtain ⟨y, hy⟩ := w.2
          have h1 := LinearMap.congr_fun (hpu i) w.1
          have h2 := LinearMap.congr_fun (hp_mul i i) y
          simp only [↓reduceIte, LinearMap.comp_apply] at h1 h2
          rw [h1, ← hy, h2]
        right_inv := fun w => by
          apply Subtype.ext
          change (v i) ((u i) w.1) = w.1
          obtain ⟨y, hy⟩ := w.2
          have h1 := LinearMap.congr_fun (hvp i) w.1
          have h2 := LinearMap.congr_fun (hp_mul i0 i0) y
          simp only [↓reduceIte, LinearMap.comp_apply] at h1 h2
          rw [h1, ← hy, h2] }
    let e_decomp : (Fin n → K) ≃ₗ[K] (∀ i : Fin m, W i) :=
      { toFun := fun x i => ⟨p i x, x, rfl⟩
        invFun := fun w => ∑ i : Fin m, (w i).1
        map_add' := fun x y => by
          funext i
          exact Subtype.ext (map_add (p i) x y)
        map_smul' := fun r x => by
          funext i
          exact Subtype.ext (map_smul (p i) r x)
        left_inv := fun x => hp_sum x
        right_inv := fun w => by
          funext j
          apply Subtype.ext
          simp only [map_sum]
          have hterm : ∀ i : Fin m, p j (w i).1 = if i = j then (w j).1 else 0 := by
            intro i
            obtain ⟨y, hy⟩ := (w i).2
            rw [← hy]
            have h := LinearMap.congr_fun (hp_mul j i) y
            simp only [LinearMap.comp_apply] at h
            rw [h]
            by_cases hij : i = j
            · subst hij; simp [hy]
            · simp [hij, Ne.symm hij]
          simp_rw [hterm]
          simp }
    have hdim : n = m * Module.finrank K (W i0) := by
      have h1 : Module.finrank K (Fin n → K) = Module.finrank K (∀ i : Fin m, W i) :=
        e_decomp.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at h1
      have h2 : ∀ i : Fin m, Module.finrank K (W i) = Module.finrank K (W i0) :=
        fun i => (hW_equiv i).finrank_eq
      simp_rw [h2] at h1
      simpa [smul_eq_mul] using h1
    exact ⟨Module.finrank K (W i0), hdim⟩
  · rintro ⟨k, hk⟩
    let eqv : Fin n ≃ Fin m × Fin k :=
      (finCongr hk).trans finProdFinEquiv.symm
    let ψ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun A => Matrix.of fun a b => Φ_alg m k A (eqv a) (eqv b)
        map_one' := by
          ext a b
          simp only [Matrix.of_apply, map_one, Matrix.one_apply, eqv.apply_eq_iff_eq]
        map_mul' := fun A B => by
          ext a b
          simp only [Matrix.of_apply, map_mul, Matrix.mul_apply]
          exact (Equiv.sum_comp eqv fun x => Φ_alg m k A (eqv a) x * Φ_alg m k B x (eqv b)).symm
        map_zero' := by
          ext a b
          simp [Matrix.of_apply]
        map_add' := fun A B => by
          ext a b
          simp [Matrix.of_apply]
        commutes' := fun r => by
          ext a b
          simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
            Matrix.smul_apply, Matrix.one_apply, eqv.apply_eq_iff_eq, smul_eq_mul] }
    exact ⟨ψ⟩

end Part4

end OMA.P_mo_311079

open OMA.P_mo_311079 in
theorem OMA.solution : type_of% @OMA.S_mo_311079.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m
    exact ⟨diagonal_injective m, diagonal_masa, matrix_noncommutative, matrix_center_scalar⟩
  · intro K _ _ m k hk
    exact part2_uhf_compat m k hk
  · intro K _ _ m hm
    exact part3_unique_trace m hm
  · intro K _ m n hm hn
    exact ⟨matrix_algHom_injective hn, matrix_algHom_iff_dvd m n hm⟩
