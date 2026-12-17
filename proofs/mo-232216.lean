import OMAStatements.S_mo_232216
import Mathlib

namespace OMA.S_mo_232216
open scoped Kronecker
open Matrix

noncomputable def pZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
noncomputable def pX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def pY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

lemma pZ_sq : pZ * pZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma pX_sq : pX * pX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pX, Matrix.mul_apply, Fin.sum_univ_two]
lemma pY_sq : pY * pY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pY, Matrix.mul_apply, Fin.sum_univ_two]
lemma pZX : pZ * pX = -(pX * pZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pX, Matrix.mul_apply, Fin.sum_univ_two]
lemma pZY : pZ * pY = -(pY * pZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pY, Matrix.mul_apply, Fin.sum_univ_two]
lemma pXY : pX * pY = -(pY * pX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pY, pX, Matrix.mul_apply, Fin.sum_univ_two]
lemma pZ_h : pZᴴ = pZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
lemma pX_h : pXᴴ = pX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
lemma pY_h : pYᴴ = pY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pY]

lemma kron_neg_r {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j; simp [Matrix.kroneckerMap_apply]
lemma kron_neg_l {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

def eqv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

noncomputable def RR (n : ℕ) :
    Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ ≃ₐ[ℂ]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (eqv n)

lemma RR_h (n : ℕ) (A : Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ) :
    (RR n A)ᴴ = RR n Aᴴ := by
  simp [RR]

noncomputable def Gm : (n : ℕ) → Fin (2 * n + 1) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => fun _ => 1
  | n + 1 => fun i =>
    if h : i.val < 2 * n + 1 then RR n (Gm n ⟨i.val, h⟩ ⊗ₖ pZ)
    else if i.val = 2 * n + 1 then RR n (1 ⊗ₖ pX) else RR n (1 ⊗ₖ pY)

lemma Gm_props (n : ℕ) : (∀ i, (Gm n i)ᴴ = Gm n i) ∧ (∀ i, Gm n i * Gm n i = 1) ∧
    (∀ i j, i ≠ j → Gm n i * Gm n j = -(Gm n j * Gm n i)) := by
  induction n with
  | zero =>
    refine ⟨fun i => by simp [Gm], fun i => by simp [Gm], fun i j hij => ?_⟩
    exact absurd (Fin.ext (by omega)) hij
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · simp only [Gm]
      split_ifs <;> simp [RR_h, Matrix.conjTranspose_kronecker, h1, pZ_h, pX_h, pY_h]
    · simp only [Gm]
      split_ifs <;> simp [← map_mul, ← Matrix.mul_kronecker_mul, h2, pZ_sq, pX_sq, pY_sq]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [Gm]
      split_ifs with hi hi2 hj hj2 hj hj2 hj hj2 <;>
        simp only [← map_mul, ← map_neg, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          Matrix.one_mul] <;> congr 1
      · rw [h3 _ _ (fun h => hv (by simpa using congrArg Fin.val h)), kron_neg_l]
      · rw [pZX, kron_neg_r]
      · rw [pZY, kron_neg_r]
      · rw [pZX, kron_neg_r, neg_neg]
      · omega
      · rw [pXY, kron_neg_r]
      · rw [pZY, kron_neg_r, neg_neg]
      · rw [pXY, kron_neg_r, neg_neg]
      · omega

lemma w_rank_half {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (B : Fin k → Matrix ι ι ℂ)
    (τ : Fin k → ℂ) (J : Matrix ι ι ℂ) (hJ : J * J = 1) (hJB : ∀ i, J * B i * J = τ i • B i)
    (hBB : ∀ i, B i * B i = 1)
    (hanti : ∀ i j, i ≠ j → τ j • (B i * B j) + τ i • (B j * B i) = 0)
    (hτ : ∑ i, τ i = 0) (ε : Fin k → ℂ) (hε : ∀ i, ε i * ε i = 1) :
    2 * (∑ i, ε i • B i).rank ≤ Fintype.card ι := by
  set X := ∑ i, ε i • B i with hX
  have hY : J * X * J = ∑ i, (ε i * τ i) • B i := by
    rw [hX, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hJB, smul_smul]
  have hXY : X * (J * X * J) = 0 := by
    rw [hY, hX, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    set S := ∑ i, ∑ j, (ε i * (ε j * τ j)) • (B i * B j) with hS
    have h2 : (2 : ℂ) • S = 0 := by
      have hsw : S = ∑ i, ∑ j, (ε j * (ε i * τ i)) • (B j * B i) := by
        rw [hS, Finset.sum_comm]
      have : (2 : ℂ) • S = ∑ i, ∑ j, (ε i * ε j) • (τ j • (B i * B j) + τ i • (B j * B i)) := by
        rw [two_smul]
        nth_rewrite 2 [hsw]
        rw [hS, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> ring
      rw [this]
      have : ∀ i, ∑ j, (ε i * ε j) • (τ j • (B i * B j) + τ i • (B j * B i)) =
          (2 * τ i) • (1 : Matrix ι ι ℂ) := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [hBB, hε, one_smul, ← add_smul, two_mul]
        · intro j _ hji
          rw [hanti i j (Ne.symm hji), smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_smul, ← Finset.mul_sum, hτ,
        mul_zero, zero_smul]
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hXY
  have hle : X.rank ≤ (J * X * J).rank := by
    have : X = J * (J * X * J) * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul, Matrix.mul_assoc, hJ,
        Matrix.mul_one]
    calc X.rank = (J * (J * X * J) * J).rank := by rw [← this]
      _ ≤ (J * (J * X * J)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (J * X * J).rank := Matrix.rank_mul_le_right _ _
  omega

lemma w_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (h : A * A = 1)
    (z : ℂ) (hz : z ∈ spectrum ℂ A) : ‖z‖ = 1 := by
  by_contra hne
  have hz2 : z ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hne
    have h1 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, show z ^ 2 = 1 by linear_combination h0, norm_one]
    nlinarith [norm_nonneg z]
  apply hz
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]
  refine ⟨⟨z • 1 - A, (z ^ 2 - 1)⁻¹ • (z • 1 + A), ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, sub_mul, mul_add, mul_add, h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [show (z * z) • (1 : Matrix ι ι ℂ) + z • A - (z • A + 1) = (z ^ 2 - 1) • (1 : Matrix ι ι ℂ) by
      rw [sub_smul, one_smul, pow_two]; abel]
    rw [smul_smul, inv_mul_cancel₀ hz2, one_smul]
  · rw [Matrix.smul_mul, add_mul, mul_sub, mul_sub, h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [show (z * z) • (1 : Matrix ι ι ℂ) - z • A + (z • A - 1) = (z ^ 2 - 1) • (1 : Matrix ι ι ℂ) by
      rw [sub_smul, one_smul, pow_two]; abel]
    rw [smul_smul, inv_mul_cancel₀ hz2, one_smul]

lemma w_small {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (hr : 0 < r) :
    N ≤ T.rank + smallCount T r := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' T)
  have h2 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' T)) ≤ smallCount T r := by
    unfold smallCount
    apply Submodule.finrank_mono
    rw [← Module.End.eigenspace_zero]
    exact le_iSup (fun z : {w : ℂ // ‖w‖ < r} =>
      Module.End.eigenspace (Matrix.toLin' T) z.val) ⟨0, by simpa using hr⟩
  have h3 : T.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' T)) := rfl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

noncomputable def Bm (n : ℕ) (i : Fin (4 * n)) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  if h : i.val < 2 * n then Gm n ⟨i.val, by omega⟩ ⊗ₖ 1 else 1 ⊗ₖ Gm n ⟨i.val - 2 * n, by omega⟩

noncomputable def Jm (n : ℕ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  1 ⊗ₖ Gm n ⟨2 * n, by omega⟩

noncomputable def τm (n : ℕ) (i : Fin (4 * n)) : ℂ := if i.val < 2 * n then 1 else -1

lemma Bm_props (n : ℕ) :
    Jm n * Jm n = 1 ∧ (∀ i, Jm n * Bm n i * Jm n = τm n i • Bm n i) ∧
    (∀ i, Bm n i * Bm n i = 1) ∧ (∀ i, (Bm n i)ᴴ = Bm n i) ∧
    (∀ i j, i ≠ j → τm n j • (Bm n i * Bm n j) + τm n i • (Bm n j * Bm n i) = 0) := by
  obtain ⟨h1, h2, h3⟩ := Gm_props n
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · simp [Jm, ← Matrix.mul_kronecker_mul, h2]
  · simp only [Jm, Bm, τm]
    split_ifs with hi
    · simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h2, one_smul]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
        h3 _ _ (fun h => by have := congrArg Fin.val h; simp at this; omega), neg_mul,
        Matrix.mul_assoc, h2, Matrix.mul_one, kron_neg_r, neg_smul, one_smul]
  · simp only [Bm]
    split_ifs <;> simp [← Matrix.mul_kronecker_mul, h2]
  · simp only [Bm]
    split_ifs <;> simp [Matrix.conjTranspose_kronecker, h1]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [Bm, τm]
    split_ifs with hi hj hj
    · rw [one_smul, one_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        h3 _ _ (fun h => hv (by simpa using congrArg Fin.val h)), kron_neg_l, neg_add_cancel]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      simp
    · simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      simp
    · rw [neg_smul, neg_smul, one_smul, one_smul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, h3 _ _ (fun h => hv (by
          have := congrArg Fin.val h; simp at this; omega)), kron_neg_r, neg_neg,
        Matrix.mul_one, add_neg_cancel]

lemma τm_sum (n : ℕ) : ∑ i, τm n i = 0 := by
  simp only [τm]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 * n then (1 : ℂ) else -1),
    show 4 * n = 2 * n + 2 * n by ring, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i _ => if_neg (by omega))]
  simp

theorem w_disproof : ¬ (∀ δ : ℝ, 0 < δ → ∀ ε' p : ℝ, 0 < ε' → 0 < p →
      ∃ δ' : ℝ, 0 < δ' ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 < k → ∀ N : ℕ, 0 < N →
        ∀ M : Fin k → Matrix (Fin N) (Fin N) ℂ,
          (∀ i, (M i).IsHermitian) →
          (∀ i, ∀ z ∈ spectrum ℂ (M i), δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1) →
          (1 - p) * (2 : ℝ) ^ k ≤
            (({s : Fin k → Bool | (smallCount (signedSum M s) δ' : ℝ) ≤ ε' * (N : ℝ)} :
              Set (Fin k → Bool)).ncard : ℝ)) := by
  intro H
  obtain ⟨δ', hδ', k₀, H⟩ := H 1 one_pos (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  set n := k₀ + 1 with hn
  let e : Fin (2 ^ n) × Fin (2 ^ n) ≃ Fin (2 ^ n * 2 ^ n) := finProdFinEquiv
  let RA := Matrix.reindexAlgEquiv ℂ ℂ e
  obtain ⟨hJ, hJB, hBB, hBh, hanti⟩ := Bm_props n
  have hNpos : 0 < 2 ^ n * 2 ^ n := by positivity
  have key := H (4 * n) (by omega) (by omega) (2 ^ n * 2 ^ n) hNpos (fun i => RA (Bm n i))
    (fun i => by
      show (RA (Bm n i))ᴴ = RA (Bm n i)
      simp only [RA, Matrix.coe_reindexAlgEquiv, Matrix.conjTranspose_reindex, hBh])
    (fun i z hz => by
      have := w_spec (RA (Bm n i)) (by rw [← map_mul, hBB, map_one]) z hz
      rw [this]; exact ⟨le_rfl, le_rfl⟩)
  have hempty : ({s : Fin (4 * n) → Bool | (smallCount (signedSum (fun i => RA (Bm n i)) s) δ' : ℝ)
      ≤ 1 / 4 * ((2 ^ n * 2 ^ n : ℕ) : ℝ)} : Set (Fin (4 * n) → Bool)) = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    let ε : Fin (4 * n) → ℂ := fun i => if s i = true then 1 else -1
    have hε : ∀ i, ε i * ε i = 1 := by intro i; simp only [ε]; split_ifs <;> norm_num
    have hrank := w_rank_half (Bm n) (τm n) (Jm n) hJ hJB hBB hanti (τm_sum n) ε hε
    have hss : signedSum (fun i => RA (Bm n i)) s =
        ((Real.sqrt ((4 * n : ℕ) : ℝ) : ℂ))⁻¹ • RA (∑ i, ε i • Bm n i) := by
      unfold signedSum
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ε]
      split_ifs <;> simp
    have hc : ((Real.sqrt ((4 * n : ℕ) : ℝ) : ℂ))⁻¹ ≠ 0 := by
      have : 0 < Real.sqrt ((4 * n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      exact inv_ne_zero (by exact_mod_cast this.ne')
    have hrk : (signedSum (fun i => RA (Bm n i)) s).rank = (∑ i, ε i • Bm n i).rank := by
      rw [hss, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
      simp only [RA, Matrix.coe_reindexAlgEquiv, Matrix.rank_reindex]
    have hsm := w_small (signedSum (fun i => RA (Bm n i)) s) δ' hδ'
    have hcard : Fintype.card (Fin (2 ^ n) × Fin (2 ^ n)) = 2 ^ n * 2 ^ n := by simp
    rw [hcard] at hrank
    have : 2 * (2 ^ n * 2 ^ n) ≤ 4 * smallCount (signedSum (fun i => RA (Bm n i)) s) δ' := by
      omega
    have h4 : (2 : ℝ) * ((2 ^ n * 2 ^ n : ℕ) : ℝ) ≤
        4 * (smallCount (signedSum (fun i => RA (Bm n i)) s) δ' : ℝ) := by exact_mod_cast this
    have h5 : (0 : ℝ) < ((2 ^ n * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hNpos
    linarith
  rw [hempty, Set.ncard_empty] at key
  have : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  push_cast at key
  linarith

end OMA.S_mo_232216

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := OMA.S_mo_232216.w_disproof
