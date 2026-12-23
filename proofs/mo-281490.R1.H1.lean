import OMAReductions.R_mo_281490_R1

-- Credit: @bigdegenenergy.

open scoped ContDiff BigOperators
open OMA.S_mo_281490 (E partialDir christoffel ricci)

private theorem coordPartial {n : ℕ} (b : ℝ → ℝ) (x : E n) (k i : Fin n)
    (hb : DifferentiableAt ℝ b (x i)) :
    partialDir k (fun y : E n => b (y i)) x = if k = i then deriv b (x i) else 0 := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := hb.hasDerivAt.comp_hasFDerivAt x P.hasFDerivAt
  change fderiv ℝ (b ∘ ⇑P) x (EuclideanSpace.single k 1) = _
  rw [h.fderiv]
  by_cases e : k = i <;> simp [P, EuclideanSpace.coe_proj, PiLp.single_apply, e, eq_comm]

private theorem diagPartial {n : ℕ} (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (x : E n) (k i j : Fin n) :
    partialDir k (fun y : E n => Matrix.diagonal (fun l => a l (y l)) i j) x =
      if i = j ∧ k = i then deriv (a i) (x i) else 0 := by
  by_cases e : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, true_and] using
      coordPartial (a i) x k i (ha i (x i))
  · simp [e, partialDir]

private noncomputable def profile {n : ℕ} (a : Fin n → ℝ → ℝ) (k : Fin n) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((a k u)⁻¹ * deriv (a k) u)

-- The only potentially nonzero Christoffel symbols have all three indices equal.
private theorem christoffelDiag {n : ℕ} (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (hp : ∀ i u, 0 < a i u)
    (x : E n) (k i j : Fin n) :
    christoffel (fun y : E n => Matrix.diagonal (fun l => a l (y l))) x k i j =
      if k = i ∧ k = j then profile a k (x k) else 0 := by
  have hinv : (Matrix.diagonal (fun l : Fin n => a l (x l)))⁻¹ =
      Matrix.diagonal (fun l : Fin n => (a l (x l))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext l m
    by_cases e : l = m
    · subst m
      simp [(hp l (x l)).ne']
    · simp [e]
  unfold christoffel
  simp only [hinv, diagPartial a ha]
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.diagonal_apply_eq]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp_all [profile, ne_comm]
  · intro m _ hm
    simp [Matrix.diagonal_apply_ne' _ hm]
  · simp

private theorem ricciDiag {n : ℕ} (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hp : ∀ i u, 0 < a i u)
    (x : E n) (i j : Fin n) :
    ricci (fun y : E n => Matrix.diagonal (fun l => a l (y l))) x i j = 0 := by
  have hd : ∀ i, Differentiable ℝ (a i) := fun i => (ha i).differentiable (by simp)
  have hprof (k : Fin n) : Differentiable ℝ (profile a k) := by
    have h₂ : ContDiff ℝ 2 (a k) := contDiff_infty.mp (ha k) 2
    intro u
    exact (differentiableAt_const _).mul (((hd k u).inv (hp k u).ne').mul
      (h₂.differentiable_deriv_two u))
  unfold ricci
  simp only [christoffelDiag a hd hp, eq_self, true_and, and_true]
  have hlin : (∑ k : Fin n, partialDir k
      (fun y : E n => if k = i ∧ k = j then profile a k (y k) else 0) x) =
      (∑ k : Fin n, partialDir j
      (fun y : E n => if k = i then profile a k (y k) else 0) x) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst i
      by_cases hkj : k = j
      · subst j; simp
      · simp only [hkj, eq_self, and_false, if_false, if_true]
        rw [coordPartial _ x j k (hprof k (x k))]
        simp [Ne.symm hkj, partialDir]
    · simp [hki, partialDir]
  have hquad : (∑ k : Fin n, ∑ l : Fin n,
      (if k = l then profile a k (x k) else 0) *
      (if l = i ∧ l = j then profile a l (x l) else 0)) =
      (∑ k : Fin n, ∑ l : Fin n,
      (if k = j ∧ k = l then profile a k (x k) else 0) *
      (if l = i ∧ l = k then profile a l (x l) else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    by_cases e : k = l
    · subst l
      by_cases h : k = j <;> simp [h]
    · simp [e]
  rw [hlin, hquad, sub_self, zero_add, sub_self]

theorem OMA.solution : OMA.R_mo_281490_R1.H1 := by
  intro n T hT g hsep he t ht x
  ext i j
  have hz (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun r => g r x i j) 0 (Set.Icc 0 T) s := by
    obtain ⟨a, ha, hp, hg⟩ := hsep s hs
    have hg' : g s = fun y : E n => Matrix.diagonal (fun l => a l (y l)) := funext hg
    simpa [hg', ricciDiag a ha hp] using he s hs x i j
  let c : ℝ := g 0 x i j
  refine eq_of_derivWithin_eq (f := fun r => g r x i j) (g := Function.const ℝ c)
    (a := 0) (b := T) ?_ (differentiableOn_const c) ?_ rfl t ht
  · intro s hs
    exact (hz s hs).differentiableWithinAt
  · intro s hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [(hz s hs').derivWithin (uniqueDiffOn_Icc hT s hs'), derivWithin_const]
    rfl
