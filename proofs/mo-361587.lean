import OMAStatements.S_mo_361587

open scoped BigOperators InnerProductSpace MatrixOrder
open Finset Matrix

namespace OMA.S_mo_361587

noncomputable section

private def extendByZero {α : Type*} [Zero α] {n : ℕ} (x : Fin n → α) (i : ℕ) : α :=
  if h : i < n then x ⟨i, h⟩ else 0

private theorem extend_at {α : Type*} [Zero α] {n : ℕ} (x : Fin n → α) (i : Fin n) :
    extendByZero x i = x i := by simp [extendByZero, i.isLt]

private theorem sum_fin_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i : Fin n, f i) = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, sum_range_succ, ← ih]; rfl

private def distancePower {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) (a b : ℕ) : ℝ :=
  |extendByZero x a - extendByZero x b| ^ δ

private theorem distance_symm {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) (a b : ℕ) :
    distancePower δ x a b = distancePower δ x b a := by
  unfold distancePower
  rw [abs_sub_comm]

private theorem distance_self {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin (n + 1) → ℝ) (a : ℕ) :
    distancePower δ x a a = 0 := by simp [distancePower, Real.zero_rpow hδ.ne']

private theorem distance_at {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    distancePower δ x i j = |x i - x j| ^ δ := by simp [distancePower, extend_at]

private def difference (D : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  (D (a + 1) b + D a (b + 1) - D a b - D (a + 1) (b + 1)) / 2

private def incrementGram {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => difference (distancePower δ x) i j

private theorem incrementGram_symm {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) (i j : Fin n) :
    incrementGram δ x i j = incrementGram δ x j i := by
  change difference (distancePower δ x) i j = difference (distancePower δ x) j i
  unfold difference
  rw [distance_symm δ x (j.val + 1) i, distance_symm δ x j (i.val + 1),
    distance_symm δ x j i, distance_symm δ x (j.val + 1) (i.val + 1)]
  ring

private theorem rpow_submodular {δ a b t : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    t ^ δ + (t + a + b) ^ δ ≤ (t + a) ^ δ + (t + b) ^ δ := by
  by_cases hab : a + b = 0
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    simp [ea, eb]
  have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hs : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have hs' : a / (a + b) + b / (a + b) = 1 := by rw [add_comm, hs]
  have hc := (Real.concaveOn_rpow hδ.le hδ₁.le).2
  have h₁ := hc (x := t) (y := t + a + b) ht (by positivity : 0 ≤ t + a + b)
    (a := b / (a + b)) (b := a / (a + b)) (by positivity) (by positivity) hs
  have h₂ := hc (x := t) (y := t + a + b) ht (by positivity : 0 ≤ t + a + b)
    (a := a / (a + b)) (b := b / (a + b)) (by positivity) (by positivity) hs'
  simp only [smul_eq_mul] at h₁ h₂
  have e₁ : b / (a + b) * t + a / (a + b) * (t + a + b) = t + a := by
    field_simp
    ring
  have e₂ : a / (a + b) * t + b / (a + b) * (t + a + b) = t + b := by
    field_simp
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  calc
    t ^ δ + (t + a + b) ^ δ =
        (b / (a + b) * t ^ δ + a / (a + b) * (t + a + b) ^ δ) +
        (a / (a + b) * t ^ δ + b / (a + b) * (t + a + b) ^ δ) := by
      linear_combination - t ^ δ * hs - (t + a + b) ^ δ * hs
    _ ≤ _ := add_le_add h₁ h₂

private theorem distance_ordered {n : ℕ} {δ : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {i j : Fin (n + 1)} (h : i ≤ j) :
    distancePower δ x i j = (x j - x i) ^ δ := by
  rw [distance_at, abs_of_nonpos (sub_nonpos.mpr (hx h)), neg_sub]

private theorem increment_le_zero_of_lt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) {i j : Fin n} (hij : i < j) :
    incrementGram δ x i j ≤ 0 := by
  have hi : i.castSucc ≤ i.succ := by change i.val ≤ i.val + 1; omega
  have hj : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
  have hij' : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  change (distancePower δ x i.succ j.castSucc + distancePower δ x i.castSucc j.succ -
    distancePower δ x i.castSucc j.castSucc - distancePower δ x i.succ j.succ) / 2 ≤ 0
  rw [distance_ordered hx hij', distance_ordered hx (hi.trans (hij'.trans hj)),
    distance_ordered hx (hi.trans hij'), distance_ordered hx (hij'.trans hj)]
  let a := x i.succ - x i.castSucc
  let b := x j.succ - x j.castSucc
  let t := x j.castSucc - x i.succ
  have h := rpow_submodular hδ hδ₁ (a := a) (b := b) (t := t)
    (sub_nonneg.mpr (hx hi)) (sub_nonneg.mpr (hx hj)) (sub_nonneg.mpr (hx hij'))
  have e₁ : t + a + b = x j.succ - x i.castSucc := by dsimp [t, a, b]; ring
  have e₂ : t + a = x j.castSucc - x i.castSucc := by dsimp [t, a]; ring
  have e₃ : t + b = x j.succ - x i.succ := by dsimp [t, b]; ring
  rw [e₁, e₂, e₃] at h
  dsimp [t] at h
  linarith

private theorem increment_le_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) {i j : Fin n} (hij : i ≠ j) :
    incrementGram δ x i j ≤ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact increment_le_zero_of_lt hδ hδ₁ hx h
  · rw [incrementGram_symm δ x i j]
    exact increment_le_zero_of_lt hδ hδ₁ hx h

private theorem sum_difference (D : ℕ → ℕ → ℝ) (a b : ℕ) :
    (∑ j ∈ range b, difference D a j) =
      (D (a + 1) 0 + D a b - D a 0 - D (a + 1) b) / 2 := by
  induction b with
  | zero => simp [difference]
  | succ b ih => rw [sum_range_succ, ih]; unfold difference; ring

private theorem sum_sum_difference (D : ℕ → ℕ → ℝ) (a b : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b, difference D i j) =
      (D a 0 + D 0 b - D 0 0 - D a b) / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, sum_difference]; ring

private theorem row_sum {n : ℕ} (δ : ℝ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) (i : Fin n) :
    (∑ j, incrementGram δ x i j) =
      ((x i.succ - x 0) ^ δ + (x (Fin.last n) - x i.castSucc) ^ δ -
        (x i.castSucc - x 0) ^ δ - (x (Fin.last n) - x i.succ) ^ δ) / 2 := by
  change (∑ j : Fin n, difference (distancePower δ x) i j) = _
  rw [sum_fin_range, sum_difference]
  change (distancePower δ x (i.succ : Fin (n + 1)) (0 : Fin (n + 1)) +
    distancePower δ x i.castSucc (Fin.last n) - distancePower δ x i.castSucc (0 : Fin (n + 1)) -
    distancePower δ x i.succ (Fin.last n)) / 2 = _
  rw [distance_symm δ x i.succ (0 : Fin (n + 1)),
    distance_symm δ x i.castSucc (0 : Fin (n + 1))]
  rw [distance_ordered hx (Fin.zero_le i.succ), distance_ordered hx (Fin.le_last i.castSucc),
    distance_ordered hx (Fin.zero_le i.castSucc), distance_ordered hx (Fin.le_last i.succ)]

private theorem row_sum_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (i : Fin n) :
    0 ≤ ∑ j, incrementGram δ x i j := by
  rw [row_sum δ hx i]
  have hi : i.castSucc ≤ i.succ := by change i.val ≤ i.val + 1; omega
  have ha := Real.rpow_le_rpow (sub_nonneg.mpr (hx (Fin.zero_le i.castSucc)))
    (sub_le_sub_right (hx hi) (x 0)) hδ.le
  have hb := Real.rpow_le_rpow (sub_nonneg.mpr (hx (Fin.le_last i.succ)))
    (sub_le_sub_left (hx hi) (x (Fin.last n))) hδ.le
  linarith

private theorem row_sum_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (i : Fin n) :
    0 < ∑ j, incrementGram δ x i j := by
  rw [row_sum δ hx.monotone i]
  have hi : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  have ha := Real.rpow_lt_rpow (sub_nonneg.mpr (hx.monotone (Fin.zero_le i.castSucc)))
    (sub_lt_sub_right (hx hi) (x 0)) hδ
  have hb := Real.rpow_lt_rpow (sub_nonneg.mpr (hx.monotone (Fin.le_last i.succ)))
    (sub_lt_sub_left (hx hi) (x (Fin.last n))) hδ
  linarith

private theorem gram_isHermitian {n : ℕ} (δ : ℝ) (x : Fin (n + 1) → ℝ) :
    (incrementGram δ x).IsHermitian := by
  ext i j
  change star (incrementGram δ x j i) = incrementGram δ x i j
  simpa using incrementGram_symm δ x j i

private theorem row_square_bound {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, G i j = G j i) (hoff : ∀ i j, i ≠ j → G i j ≤ 0) (a : Fin n → ℝ) :
    (∑ i, (∑ j, G i j) * a i ^ 2) ≤ star a ⬝ᵥ G *ᵥ a := by
  have hswap : (∑ i, ∑ j, G i j * a j ^ 2) = ∑ i, ∑ j, G i j * a i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym j i]
  have hpoint (i j : Fin n) : G i j * (a i ^ 2 + a j ^ 2) ≤ 2 * (a i * (G i j * a j)) := by
    rcases eq_or_ne i j with rfl | hne
    · apply le_of_eq
      ring
    have h := mul_le_mul_of_nonpos_left (show 2 * a i * a j ≤ a i ^ 2 + a j ^ 2 by
      nlinarith [sq_nonneg (a i - a j)]) (hoff i j hne)
    linear_combination h
  have h : 2 * (∑ i, (∑ j, G i j) * a i ^ 2) ≤ 2 * (star a ⬝ᵥ G *ᵥ a) := calc
    _ = ∑ i, ∑ j, G i j * (a i ^ 2 + a j ^ 2) := by
      simp only [mul_add, sum_add_distrib, hswap, sum_mul, two_mul]
    _ ≤ ∑ i, ∑ j, 2 * (a i * (G i j * a j)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
    _ = _ := by simp [dotProduct, Matrix.mulVec, mul_sum]
  linarith

private theorem gram_posSemidef {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) : (incrementGram δ x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian δ x)
  intro a
  have hs : 0 ≤ ∑ i, (∑ j, incrementGram δ x i j) * a i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (row_sum_nonneg hδ hx i) (sq_nonneg _)
  exact hs.trans (row_square_bound _ (incrementGram_symm δ x)
    (fun _ _ => increment_le_zero hδ hδ₁ hx) a)

private theorem gram_posDef {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) : (incrementGram δ x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian δ x)
  intro a ha
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hs : 0 < ∑ i, (∑ j, incrementGram δ x i j) * a i ^ 2 := by
    apply sum_pos' (fun j _ => mul_nonneg (row_sum_nonneg hδ hx.monotone j) (sq_nonneg _))
    exact ⟨i, mem_univ _, mul_pos (row_sum_pos hδ hx i) (sq_pos_of_ne_zero hi)⟩
  exact hs.trans_le (row_square_bound _ (incrementGram_symm δ x)
    (fun _ _ => increment_le_zero hδ hδ₁ hx.monotone) a)

private theorem realize_gram {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin n), Matrix.gram ℝ v = G := by
  let S := CFC.sqrt G
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).1
  have hsquare : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  refine ⟨fun i => WithLp.toLp 2 (S i), ?_⟩
  ext i j
  change ⟪WithLp.toLp 2 (S i), WithLp.toLp 2 (S j)⟫_ℝ = G i j
  rw [← hsquare, Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact sum_congr rfl fun k _ => by
    have hjk : S j k = S k j := by simpa using hS.apply k j
    rw [hjk, mul_comm]

private theorem realize_distances {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (x : Fin (n + 1) → ℝ) (hx : Monotone x) :
    ∃ ξ : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      ∀ i j, |x i - x j| ^ δ = ‖ξ i - ξ j‖ ^ 2 := by
  obtain ⟨v, hv⟩ := realize_gram (gram_posSemidef hδ hδ₁ hx)
  let ξ : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun i => ∑ a ∈ range i.val, extendByZero v a
  have hinner (i j : Fin (n + 1)) : ⟪ξ i, ξ j⟫_ℝ =
      (distancePower δ x i 0 + distancePower δ x 0 j - distancePower δ x 0 0 -
        distancePower δ x i j) / 2 := by
    simp only [ξ, sum_inner, inner_sum]
    rw [← sum_sum_difference (distancePower δ x) i j, sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    let a' : Fin n := ⟨a, by have := mem_range.mp ha; have := i.isLt; omega⟩
    let b' : Fin n := ⟨b, by have := mem_range.mp hb; have := j.isLt; omega⟩
    change ⟪extendByZero v a', extendByZero v b'⟫_ℝ = _
    rw [extend_at, extend_at]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a' b') hv
  refine ⟨ξ, fun i j => ?_⟩
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hinner i i, hinner j j, hinner i j, ← distance_at]
  rw [distance_self hδ x i, distance_self hδ x j, distance_self hδ x 0,
    distance_symm δ x i 0, distance_symm δ x j 0]
  ring

private theorem pad_norm {m s : ℕ} (h : m ≤ s) (v w : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (fun i : Fin s => extendByZero v.ofLp i) : EuclideanSpace ℝ (Fin s)) -
        WithLp.toLp 2 (fun i : Fin s => extendByZero w.ofLp i)‖ ^ 2 = ‖v - w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin s, ‖extendByZero v.ofLp i - extendByZero w.ofLp i‖ ^ 2) =
    ∑ i : Fin m, ‖v.ofLp i - w.ofLp i‖ ^ 2
  simp_rw [← extend_at v.ofLp, ← extend_at w.ofLp]
  let f (i : ℕ) := ‖extendByZero v.ofLp i - extendByZero w.ofLp i‖ ^ 2
  change (∑ i : Fin s, f i) = ∑ i : Fin m, f i
  rw [sum_fin_range f s, sum_fin_range f m]
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have hi' : ¬ i < m := fun hlt => hi (mem_range.mpr hlt)
  simp [f, extendByZero, hi']

private theorem inner_increments {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) : ⟪b - a, d - c⟫_ℝ =
      (‖b - c‖ ^ 2 + ‖a - d‖ ^ 2 - ‖a - c‖ ^ 2 - ‖b - d‖ ^ 2) / 2 := by
  simp only [inner_sub_left, inner_sub_right, norm_sub_sq_real]
  ring

private theorem dimension_lower {n s : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (ξ : Fin (n + 1) → EuclideanSpace ℝ (Fin s))
    (hξ : ∀ i j, |x i - x j| ^ δ = ‖ξ i - ξ j‖ ^ 2) : n ≤ s := by
  let v : Fin n → EuclideanSpace ℝ (Fin s) := fun i => ξ i.succ - ξ i.castSucc
  have hG : Matrix.gram ℝ v = incrementGram δ x := by
    ext i j
    rw [Matrix.gram_apply, show v i = ξ i.succ - ξ i.castSucc from rfl,
      show v j = ξ j.succ - ξ j.castSucc from rfl, inner_increments,
      ← hξ, ← hξ, ← hξ, ← hξ]
    change _ = (distancePower δ x i.succ j.castSucc + distancePower δ x i.castSucc j.succ -
      distancePower δ x i.castSucc j.castSucc - distancePower δ x i.succ j.succ) / 2
    simp only [distance_at]
  have hd : (Matrix.gram ℝ v).PosDef := hG.symm ▸ gram_posDef hδ hδ₁ hx
  have hli := Matrix.posDef_gram_iff_linearIndependent.mp hd
  simpa using hli.fintype_card_le_finrank

end

end OMA.S_mo_361587

open OMA.S_mo_361587 in
theorem OMA.solution : type_of% @OMA.S_mo_361587.main := by
  intro n s δ hn hδ hδ₁
  cases n with
  | zero => omega
  | succ n =>
    change n ≤ s ↔ _
    constructor
    · intro hs x
      let σ := Tuple.sort x
      let y := x ∘ σ
      have hsort : Monotone y := Tuple.monotone_sort x
      obtain ⟨ξ, hξ⟩ := realize_distances hδ hδ₁ y hsort
      refine ⟨fun i => WithLp.toLp 2 (fun j => extendByZero (ξ (σ.symm i)).ofLp j), ?_⟩
      intro i j
      rw [pad_norm hs]
      simpa [y, Function.comp_def] using hξ (σ.symm i) (σ.symm j)
    · intro h
      let x : Fin (n + 1) → ℝ := fun i => i.val
      have hmono : StrictMono x := by
        intro i j hij
        change (i.val : ℝ) < (j.val : ℝ)
        exact_mod_cast (show i.val < j.val from hij)
      obtain ⟨ξ, hξ⟩ := h x
      exact dimension_lower hδ hδ₁ hmono ξ hξ
