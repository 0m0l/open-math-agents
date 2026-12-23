import OMAStatements.S_mo_196006
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.P_mo_196006

open OMA.S_mo_196006

/-! ### Basic entry evaluation helpers for `eLast`, `unipotentEmbed`, `leviEmbed` -/

private theorem vecMul_eLast {n : Nat} {R : Type} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    Matrix.vecMul (eLast n R) A j = A (Fin.last n) j := by
  simp only [Matrix.vecMul, dotProduct, eLast]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private theorem unipotentEmbed_castSucc_castSucc {n : Nat} {R : Type} [Zero R] [One R]
    (v : Fin n → R) (i j : Fin n) :
    unipotentEmbed v i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [unipotentEmbed, i.isLt, j.isLt]

private theorem unipotentEmbed_castSucc_last {n : Nat} {R : Type} [Zero R] [One R]
    (v : Fin n → R) (i : Fin n) :
    unipotentEmbed v i.castSucc (Fin.last n) = v i := by
  simp [unipotentEmbed, i.isLt]

private theorem unipotentEmbed_last {n : Nat} {R : Type} [Zero R] [One R]
    (v : Fin n → R) (j : Fin (n + 1)) :
    unipotentEmbed v (Fin.last n) j = eLast n R j := by
  simp [unipotentEmbed]

private theorem leviEmbed_castSucc_castSucc {n : Nat} {R : Type} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leviEmbed A i.castSucc j.castSucc = A i j := by
  simp [leviEmbed, i.isLt, j.isLt]

private theorem leviEmbed_castSucc_last {n : Nat} {R : Type} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    leviEmbed A i.castSucc (Fin.last n) = 0 := by
  simp [leviEmbed, i.isLt]

private theorem leviEmbed_last {n : Nat} {R : Type} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (j : Fin (n + 1)) :
    leviEmbed A (Fin.last n) j = eLast n R j := by
  simp [leviEmbed]

/-! ### Part 1: Mirabolic subgroup closure -/

theorem mirabolic_one (n : Nat) (R : Type) [CommRing R] :
    IsMirabolic (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  refine ⟨?_, isUnit_one⟩
  intro j
  simp only [Matrix.one_apply, eLast]
  by_cases h : j = Fin.last n
  · subst h; simp
  · have h' : Fin.last n ≠ j := fun heq => h heq.symm
    simp [h, h']

theorem mirabolic_mul {n : Nat} {R : Type} [CommRing R]
    {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : IsMirabolic M) (hN : IsMirabolic N) :
    IsMirabolic (M * N) := by
  refine ⟨?_, hM.2.mul hN.2⟩
  intro j
  rw [Matrix.mul_apply]
  have hrow : (∑ k : Fin (n + 1), M (Fin.last n) k * N k j) =
      Matrix.vecMul (eLast n R) N j := by
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hM.1 k]
  rw [hrow, vecMul_eLast, hN.1 j]

theorem mirabolic_inv {n : Nat} {R : Type} [CommRing R]
    {M Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : IsMirabolic M) (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    IsMirabolic Minv := by
  refine ⟨?_, ⟨⟨Minv, M, h2, h1⟩, rfl⟩⟩
  intro j
  have hmul : (M * Minv) (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j := by
    rw [h1]
  rw [Matrix.mul_apply] at hmul
  have hrow : (∑ k : Fin (n + 1), M (Fin.last n) k * Minv k j) =
      Matrix.vecMul (eLast n R) Minv j := by
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hM.1 k]
  rw [hrow, vecMul_eLast] at hmul
  rw [hmul, (mirabolic_one n R).1 j]

/-! ### Part 2: Semidirect product `P_{n+1}(R) ≅ R^n ⋊ GL_n(R)` -/

theorem unipotentEmbed_zero (n : Nat) (R : Type) [CommRing R] :
    unipotentEmbed (0 : Fin n → R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [unipotentEmbed_last, (mirabolic_one n R).1 j]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unipotentEmbed_castSucc_last]
      simp [Fin.castSucc_ne_last]
    · rw [unipotentEmbed_castSucc_castSucc]
      simp [Matrix.one_apply]

theorem unipotentEmbed_add {n : Nat} {R : Type} [CommRing R] (v w : Fin n → R) :
    unipotentEmbed (v + w) = unipotentEmbed v * unipotentEmbed w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [unipotentEmbed_last, unipotentEmbed_last, unipotentEmbed_last]
    have hz : (∑ k : Fin n, unipotentEmbed v (Fin.last n) k.castSucc * unipotentEmbed w k.castSucc j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k _
      rw [unipotentEmbed_last]
      simp [eLast, Fin.castSucc_ne_last]
    rw [hz, zero_add]
    simp [eLast]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unipotentEmbed_castSucc_last, unipotentEmbed_castSucc_last, unipotentEmbed_last]
      have hs : (∑ k : Fin n, unipotentEmbed v i'.castSucc k.castSucc *
          unipotentEmbed w k.castSucc (Fin.last n)) = w i' := by
        rw [Finset.sum_eq_single i']
        · rw [unipotentEmbed_castSucc_castSucc, if_pos rfl, one_mul, unipotentEmbed_castSucc_last]
        · intro k _ hk
          rw [unipotentEmbed_castSucc_castSucc, if_neg (Ne.symm hk), zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hs]
      simp [eLast, add_comm]
    · rw [unipotentEmbed_castSucc_castSucc, unipotentEmbed_castSucc_last, unipotentEmbed_last]
      have hs : (∑ k : Fin n, unipotentEmbed v i'.castSucc k.castSucc *
          unipotentEmbed w k.castSucc j'.castSucc) = if i' = j' then 1 else 0 := by
        rw [Finset.sum_eq_single i']
        · rw [unipotentEmbed_castSucc_castSucc, if_pos rfl, one_mul,
              unipotentEmbed_castSucc_castSucc]
        · intro k _ hk
          rw [unipotentEmbed_castSucc_castSucc, if_neg (Ne.symm hk), zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hs]
      simp [eLast, Fin.castSucc_ne_last]

theorem unipotentEmbed_mirabolic {n : Nat} {R : Type} [CommRing R] (v : Fin n → R) :
    IsMirabolic (unipotentEmbed v) := by
  refine ⟨fun j => unipotentEmbed_last v j, ?_⟩
  have h1 : unipotentEmbed v * unipotentEmbed (-v) = 1 := by
    rw [← unipotentEmbed_add, add_neg_cancel, unipotentEmbed_zero]
  have h2 : unipotentEmbed (-v) * unipotentEmbed v = 1 := by
    rw [← unipotentEmbed_add, neg_add_cancel, unipotentEmbed_zero]
  exact ⟨⟨unipotentEmbed v, unipotentEmbed (-v), h1, h2⟩, rfl⟩

theorem unipotentEmbed_injective {n : Nat} {R : Type} [CommRing R]
    {v w : Fin n → R} (h : unipotentEmbed v = unipotentEmbed w) : v = w := by
  funext i
  have hi := congrFun (congrFun h i.castSucc) (Fin.last n)
  rw [unipotentEmbed_castSucc_last, unipotentEmbed_castSucc_last] at hi
  exact hi

theorem leviEmbed_one (n : Nat) (R : Type) [CommRing R] :
    leviEmbed (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [leviEmbed_last, (mirabolic_one n R).1 j]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [leviEmbed_castSucc_last]
      simp [Fin.castSucc_ne_last]
    · rw [leviEmbed_castSucc_castSucc]
      simp [Matrix.one_apply]

theorem leviEmbed_mul {n : Nat} {R : Type} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    leviEmbed (A * B) = leviEmbed A * leviEmbed B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [leviEmbed_last, leviEmbed_last, leviEmbed_last]
    have hz : (∑ k : Fin n, leviEmbed A (Fin.last n) k.castSucc * leviEmbed B k.castSucc j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k _
      rw [leviEmbed_last]
      simp [eLast, Fin.castSucc_ne_last]
    rw [hz, zero_add]
    simp [eLast]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [leviEmbed_castSucc_last, leviEmbed_castSucc_last, leviEmbed_last]
      have hz : (∑ k : Fin n, leviEmbed A i'.castSucc k.castSucc *
          leviEmbed B k.castSucc (Fin.last n)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k _
        rw [leviEmbed_castSucc_last, mul_zero]
      rw [hz, zero_add, zero_mul]
    · rw [leviEmbed_castSucc_castSucc, leviEmbed_castSucc_last, leviEmbed_last, zero_mul, add_zero]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [leviEmbed_castSucc_castSucc, leviEmbed_castSucc_castSucc]

theorem leviEmbed_mirabolic {n : Nat} {R : Type} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) :
    IsMirabolic (leviEmbed A) := by
  refine ⟨fun j => leviEmbed_last A j, ?_⟩
  rcases hA with ⟨u, rfl⟩
  have h1 : leviEmbed u.val * leviEmbed u.inv = 1 := by
    rw [← leviEmbed_mul, u.val_inv, leviEmbed_one]
  have h2 : leviEmbed u.inv * leviEmbed u.val = 1 := by
    rw [← leviEmbed_mul, u.inv_val, leviEmbed_one]
  exact ⟨⟨leviEmbed u.val, leviEmbed u.inv, h1, h2⟩, rfl⟩

theorem leviEmbed_injective {n : Nat} {R : Type} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (h : leviEmbed A = leviEmbed B) : A = B := by
  ext i j
  have hij := congrFun (congrFun h i.castSucc) j.castSucc
  rw [leviEmbed_castSucc_castSucc, leviEmbed_castSucc_castSucc] at hij
  exact hij

private theorem unipotentEmbed_mul_leviEmbed_castSucc_castSucc {n : Nat} {R : Type} [CommRing R]
    (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (unipotentEmbed v * leviEmbed A) i.castSucc j.castSucc = A i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, unipotentEmbed_castSucc_last, leviEmbed_last]
  have hlast : eLast n R j.castSucc = 0 := by simp [eLast, Fin.castSucc_ne_last]
  rw [hlast, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [unipotentEmbed_castSucc_castSucc, if_pos rfl, one_mul, leviEmbed_castSucc_castSucc]
  · intro k _ hk
    rw [unipotentEmbed_castSucc_castSucc, if_neg (Ne.symm hk), zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem unipotentEmbed_mul_leviEmbed_castSucc_last {n : Nat} {R : Type} [CommRing R]
    (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (unipotentEmbed v * leviEmbed A) i.castSucc (Fin.last n) = v i := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, unipotentEmbed_castSucc_last, leviEmbed_last]
  have hz : (∑ k : Fin n, unipotentEmbed v i.castSucc k.castSucc *
      leviEmbed A k.castSucc (Fin.last n)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _
    rw [leviEmbed_castSucc_last, mul_zero]
  rw [hz, zero_add]
  simp [eLast]

private theorem leviEmbed_mul_unipotentEmbed {n : Nat} {R : Type} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    leviEmbed A * unipotentEmbed v = unipotentEmbed (Matrix.mulVec A v) * leviEmbed A := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ k : Fin (n + 1), leviEmbed A (Fin.last n) k * unipotentEmbed v k j) =
        Matrix.vecMul (eLast n R) (unipotentEmbed v) j := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => by rw [leviEmbed_last])
    have hR : (∑ k : Fin (n + 1), unipotentEmbed (Matrix.mulVec A v) (Fin.last n) k *
        leviEmbed A k j) = Matrix.vecMul (eLast n R) (leviEmbed A) j := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => by rw [unipotentEmbed_last])
    rw [hL, hR, vecMul_eLast, vecMul_eLast, unipotentEmbed_last, leviEmbed_last]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unipotentEmbed_mul_leviEmbed_castSucc_last]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, leviEmbed_castSucc_last, zero_mul, add_zero]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [leviEmbed_castSucc_castSucc, unipotentEmbed_castSucc_last]
    · rw [unipotentEmbed_mul_leviEmbed_castSucc_castSucc]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, leviEmbed_castSucc_last, zero_mul, add_zero]
      rw [Finset.sum_eq_single j']
      · rw [leviEmbed_castSucc_castSucc, unipotentEmbed_castSucc_castSucc, if_pos rfl, mul_one]
      · intro k _ hk
        rw [unipotentEmbed_castSucc_castSucc, if_neg hk, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))

theorem leviEmbed_conj_unipotentEmbed {n : Nat} {R : Type} [CommRing R]
    (A Ainv : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (h1 : A * Ainv = 1) :
    leviEmbed A * unipotentEmbed v * leviEmbed Ainv = unipotentEmbed (Matrix.mulVec A v) := by
  rw [leviEmbed_mul_unipotentEmbed, Matrix.mul_assoc, ← leviEmbed_mul, h1, leviEmbed_one,
      Matrix.mul_one]

theorem mirabolic_iff_unique_decomp {n : Nat} {R : Type} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolic M ↔
      ∃ (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R),
        IsUnit A ∧ M = unipotentEmbed v * leviEmbed A ∧
        ∀ (v' : Fin n → R) (A' : Matrix (Fin n) (Fin n) R),
          M = unipotentEmbed v' * leviEmbed A' → v' = v ∧ A' = A := by
  constructor
  · intro hM
    let v : Fin n → R := fun i => M i.castSucc (Fin.last n)
    let A : Matrix (Fin n) (Fin n) R := fun i j => M i.castSucc j.castSucc
    have hEq : M = unipotentEmbed v * leviEmbed A := by
      ext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [hM.1 j, Matrix.mul_apply]
        have hR : (∑ k : Fin (n + 1), unipotentEmbed v (Fin.last n) k * leviEmbed A k j) =
            Matrix.vecMul (eLast n R) (leviEmbed A) j := by
          simp only [Matrix.vecMul, dotProduct]
          refine Finset.sum_congr rfl (fun k _ => by rw [unipotentEmbed_last])
        rw [hR, vecMul_eLast, leviEmbed_last]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [unipotentEmbed_mul_leviEmbed_castSucc_last]
        · rw [unipotentEmbed_mul_leviEmbed_castSucc_castSucc]
    have hUnitA : IsUnit A := by
      rcases hM.2 with ⟨u, hu⟩
      have hMinv : IsMirabolic u.inv := by
        have h1 : M * u.inv = 1 := by rw [← hu]; exact u.val_inv
        have h2 : u.inv * M = 1 := by rw [← hu]; exact u.inv_val
        exact mirabolic_inv hM h1 h2
      let B : Matrix (Fin n) (Fin n) R := fun i j => u.inv i.castSucc j.castSucc
      have hAB : A * B = 1 := by
        ext i j
        have h1 : (M * u.inv) i.castSucc j.castSucc =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
          rw [← hu, u.val_inv]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hMinv.1 j.castSucc] at h1
        have hz : eLast n R j.castSucc = 0 := by simp [eLast, Fin.castSucc_ne_last]
        rw [hz, mul_zero, add_zero] at h1
        rw [Matrix.mul_apply]
        simpa [A, B, Matrix.one_apply] using h1
      have hBA : B * A = 1 := by
        ext i j
        have h2 : (u.inv * M) i.castSucc j.castSucc =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
          rw [← hu, u.inv_val]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hM.1 j.castSucc] at h2
        have hz : eLast n R j.castSucc = 0 := by simp [eLast, Fin.castSucc_ne_last]
        rw [hz, mul_zero, add_zero] at h2
        rw [Matrix.mul_apply]
        simpa [A, B, Matrix.one_apply] using h2
      exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
    refine ⟨v, A, hUnitA, hEq, ?_⟩
    intro v' A' hM'
    constructor
    · funext i
      have hi := congrFun (congrFun hM' i.castSucc) (Fin.last n)
      rw [unipotentEmbed_mul_leviEmbed_castSucc_last] at hi
      exact hi.symm
    · ext i j
      have hij := congrFun (congrFun hM' i.castSucc) j.castSucc
      rw [unipotentEmbed_mul_leviEmbed_castSucc_castSucc] at hij
      exact hij.symm
  · rintro ⟨v, A, hUnitA, rfl, _⟩
    exact mirabolic_mul (unipotentEmbed_mirabolic v) (leviEmbed_mirabolic hUnitA)

/-! ### Part 3: Two-orbit transitivity miracle on `(K^{n+1})*` -/

theorem vecMul_ne_zero_of_isUnit {n : Nat} {K : Type} [Field K]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ξ : Fin (n + 1) → K)
    (hA : IsUnit A) (hξ : ξ ≠ 0) : Matrix.vecMul ξ A ≠ 0 := by
  intro h0
  rcases hA with ⟨u, rfl⟩
  have h1 : Matrix.vecMul (Matrix.vecMul ξ u.val) u.inv = ξ := by
    rw [Matrix.vecMul_vecMul, u.val_inv, Matrix.vecMul_one]
  rw [h0, Matrix.zero_vecMul] at h1
  exact hξ h1.symm

/-- Involution swapping indices `k` and `Fin.last n` in `Fin (n + 1)`. -/
private def swapIdx {n : Nat} (k : Fin (n + 1)) (j : Fin (n + 1)) : Fin (n + 1) :=
  if j = k then Fin.last n else if j = Fin.last n then k else j

private theorem swapIdx_involutive {n : Nat} (k j : Fin (n + 1)) :
    swapIdx k (swapIdx k j) = j := by
  unfold swapIdx
  by_cases hjk : j = k
  · subst hjk
    by_cases hkl : j = Fin.last n
    · subst hkl; simp
    · simp [Ne.symm hkl]
  · by_cases hjl : j = Fin.last n
    · subst hjl; simp [hjk]
    · simp [hjk, hjl]

private def swapMat {n : Nat} {K : Type} [Zero K] [One K] (k : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if i = swapIdx k j then 1 else 0

private theorem swapMat_mul_self {n : Nat} {K : Type} [Field K] (k : Fin (n + 1)) :
    (swapMat k : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * swapMat k = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (swapIdx k i)]
  · simp only [swapMat, swapIdx_involutive, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : swapIdx k i ≠ swapIdx k j := by
        intro h
        have := congrArg (swapIdx k) h
        rw [swapIdx_involutive, swapIdx_involutive] at this
        exact hij this
      simp [hij, hne]
  · intro r _ hr
    have hne : i ≠ swapIdx k r := by
      intro h
      apply hr
      rw [h, swapIdx_involutive]
    simp [swapMat, hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem vecMul_swapMat_last {n : Nat} {K : Type} [Field K]
    (ξ : Fin (n + 1) → K) (k : Fin (n + 1)) :
    Matrix.vecMul ξ (swapMat k) (Fin.last n) = ξ k := by
  simp only [Matrix.vecMul, dotProduct, swapMat]
  have hlast : swapIdx k (Fin.last n) = k := by
    unfold swapIdx
    by_cases h : Fin.last n = k
    · simp [h]
    · simp [h]
  rw [hlast, Finset.sum_eq_single k]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def scaleLastMat {n : Nat} {K : Type} [Zero K] [One K] (c : K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if i = j then (if i = Fin.last n then c else 1) else 0

private theorem scaleLastMat_mul {n : Nat} {K : Type} [Field K] (c d : K) :
    (scaleLastMat c : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * scaleLastMat d =
      scaleLastMat (c * d) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [scaleLastMat]
    by_cases hij : i = j
    · subst hij
      by_cases hil : i = Fin.last n
      · subst hil; simp
      · simp [hil]
    · simp [hij]
  · intro r _ hr
    simp [scaleLastMat, Ne.symm hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem scaleLastMat_one {n : Nat} {K : Type} [Field K] :
    (scaleLastMat (1 : K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := by
  ext i j
  simp [scaleLastMat, Matrix.one_apply]

private theorem vecMul_scaleLastMat_last {n : Nat} {K : Type} [Field K]
    (ξ : Fin (n + 1) → K) (c : K) :
    Matrix.vecMul ξ (scaleLastMat c) (Fin.last n) = ξ (Fin.last n) * c := by
  simp only [Matrix.vecMul, dotProduct, scaleLastMat]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def shearLastMat {n : Nat} {K : Type} [Zero K] [One K] [Add K]
    (w : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => (if i = j then 1 else 0) + (if i = Fin.last n ∧ j ≠ Fin.last n then w j else 0)

private theorem shearLastMat_mul_neg {n : Nat} {K : Type} [Field K] (w : Fin (n + 1) → K) :
    (shearLastMat w : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * shearLastMat (-w) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hil : i = Fin.last n
  · subst hil
    by_cases hjl : j = Fin.last n
    · subst hjl
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [shearLastMat]
      · intro r _ hr
        simp [shearLastMat, hr, Ne.symm hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsum : (∑ r : Fin (n + 1), shearLastMat w (Fin.last n) r * shearLastMat (-w) r j) =
          shearLastMat w (Fin.last n) (Fin.last n) * shearLastMat (-w) (Fin.last n) j +
          shearLastMat w (Fin.last n) j * shearLastMat (-w) j j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Fin.last n, j} : Finset (Fin (n + 1))))]
        · rw [Finset.sum_pair (Ne.symm hjl)]
        · intro r _ hr
          have hr1 : r ≠ Fin.last n := fun h => hr (by simp [h])
          have hr2 : r ≠ j := fun h => hr (by simp [h])
          simp [shearLastMat, hr1, hr2]
      rw [hsum]
      simp [shearLastMat, hjl, Ne.symm hjl]
  · rw [Finset.sum_eq_single i]
    · simp [shearLastMat, hil, Matrix.one_apply]
    · intro r _ hr
      simp [shearLastMat, hil, Ne.symm hr]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem vecMul_shearLastMat_neg {n : Nat} {K : Type} [Field K]
    (w : Fin (n + 1) → K) (hw : w (Fin.last n) = 1) :
    Matrix.vecMul w (shearLastMat (-w)) = eLast n K := by
  funext j
  simp only [Matrix.vecMul, dotProduct, eLast]
  by_cases hjl : j = Fin.last n
  · subst hjl
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [shearLastMat, hw]
    · intro r _ hr
      simp [shearLastMat, hr]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hsum : (∑ r : Fin (n + 1), w r * shearLastMat (-w) r j) =
        w (Fin.last n) * shearLastMat (-w) (Fin.last n) j +
        w j * shearLastMat (-w) j j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Fin.last n, j} : Finset (Fin (n + 1))))]
      · rw [Finset.sum_pair (Ne.symm hjl)]
      · intro r _ hr
        have hr1 : r ≠ Fin.last n := fun h => hr (by simp [h])
        have hr2 : r ≠ j := fun h => hr (by simp [h])
        simp [shearLastMat, hr1, hr2]
    rw [hsum]
    simp [shearLastMat, hjl, Ne.symm hjl, hw]

private theorem exists_unit_vecMul_eq_eLast {n : Nat} {K : Type} [Field K]
    (ξ : Fin (n + 1) → K) (hξ : ξ ≠ 0) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUnit A ∧ Matrix.vecMul ξ A = eLast n K := by
  have hk : ∃ k : Fin (n + 1), ξ k ≠ 0 := by
    by_contra h
    apply hξ
    funext k
    by_contra hxk
    exact h ⟨k, hxk⟩
  rcases hk with ⟨k, hxk⟩
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K := swapMat k
  have hS : IsUnit S := ⟨⟨S, S, swapMat_mul_self k, swapMat_mul_self k⟩, rfl⟩
  let ξ₁ := Matrix.vecMul ξ S
  have hc : ξ₁ (Fin.last n) ≠ 0 := by
    simp only [ξ₁, S]
    rw [vecMul_swapMat_last]
    exact hxk
  let c := ξ₁ (Fin.last n)
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) K := scaleLastMat c⁻¹
  have hD : IsUnit D := by
    refine ⟨⟨D, scaleLastMat c, ?_, ?_⟩, rfl⟩
    · rw [scaleLastMat_mul, inv_mul_cancel₀ hc, scaleLastMat_one]
    · rw [scaleLastMat_mul, mul_inv_cancel₀ hc, scaleLastMat_one]
  let w := Matrix.vecMul ξ₁ D
  have hw : w (Fin.last n) = 1 := by
    simp only [w, D]
    rw [vecMul_scaleLastMat_last]
    exact mul_inv_cancel₀ hc
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) K := shearLastMat (-w)
  have hT : IsUnit T := by
    have h1 : shearLastMat w * T = 1 := shearLastMat_mul_neg w
    have h2 : T * shearLastMat w = 1 := by
      have hneg := shearLastMat_mul_neg (-w)
      simpa [T, neg_neg] using hneg
    exact ⟨⟨T, shearLastMat w, h2, h1⟩, rfl⟩
  refine ⟨S * D * T, (hS.mul hD).mul hT, ?_⟩
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact vecMul_shearLastMat_neg w hw

theorem gl_transitive_nonzero_covectors {n : Nat} {K : Type} [Field K]
    (ξ η : Fin (n + 1) → K) (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUnit A ∧ Matrix.vecMul ξ A = η := by
  obtain ⟨A₁, ⟨u₁, rfl⟩, hA₁⟩ := exists_unit_vecMul_eq_eLast ξ hξ
  obtain ⟨A₂, ⟨u₂, rfl⟩, hA₂⟩ := exists_unit_vecMul_eq_eLast η hη
  refine ⟨u₁.val * u₂.inv, ⟨u₁ * u₂⁻¹, rfl⟩, ?_⟩
  rw [← Matrix.vecMul_vecMul, hA₁, ← hA₂, Matrix.vecMul_vecMul, u₂.val_inv, Matrix.vecMul_one]

/-! ### Part 4: Recursive stabilizer miracle -/

theorem stabilizer_eLast_iff_mirabolic {n : Nat} {R : Type} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hA : IsUnit A) :
    Matrix.vecMul (eLast n R) A = eLast n R ↔ IsMirabolic A := by
  constructor
  · intro h
    refine ⟨fun j => ?_, hA⟩
    rw [← vecMul_eLast A j, h]
  · intro hM
    funext j
    rw [vecMul_eLast, hM.1 j]

end OMA.P_mo_196006

theorem OMA.solution : type_of% @OMA.S_mo_196006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _
    exact ⟨OMA.P_mo_196006.mirabolic_one n R,
      fun _ _ hM hN => OMA.P_mo_196006.mirabolic_mul hM hN,
      fun _ _ hM h1 h2 => OMA.P_mo_196006.mirabolic_inv hM h1 h2⟩
  · intro n R _
    exact ⟨OMA.P_mo_196006.unipotentEmbed_zero n R,
      fun v w => OMA.P_mo_196006.unipotentEmbed_add v w,
      fun v => OMA.P_mo_196006.unipotentEmbed_mirabolic v,
      fun _ _ h => OMA.P_mo_196006.unipotentEmbed_injective h,
      OMA.P_mo_196006.leviEmbed_one n R,
      fun A B => OMA.P_mo_196006.leviEmbed_mul A B,
      fun _ hA => OMA.P_mo_196006.leviEmbed_mirabolic hA,
      fun _ _ h => OMA.P_mo_196006.leviEmbed_injective h,
      fun A Ainv v h1 => OMA.P_mo_196006.leviEmbed_conj_unipotentEmbed A Ainv v h1,
      fun M => OMA.P_mo_196006.mirabolic_iff_unique_decomp M⟩
  · intro n K _
    exact ⟨fun A ξ hA hξ => OMA.P_mo_196006.vecMul_ne_zero_of_isUnit A ξ hA hξ,
      fun ξ η hξ hη => OMA.P_mo_196006.gl_transitive_nonzero_covectors ξ η hξ hη⟩
  · intro n R _ A hA
    exact OMA.P_mo_196006.stabilizer_eLast_iff_mirabolic A hA
