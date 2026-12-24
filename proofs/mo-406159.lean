import OMAStatements.S_mo_406159
import Mathlib

-- Problem: mo-406159
-- Upstream: https://mathoverflow.net/questions/406159
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.cyc {α M : Type*} [Fintype α] [LinearOrder α] [AddCommGroup M]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (τ : Equiv.Perm α)
    (ha : τ a = b) (hb : τ b = c) (hc : τ c = a) (h3 : τ * τ * τ = 1)
    (f : Equiv.Perm α → M) (h : ∀ σ, f σ + f (σ * τ) + f (σ * τ * τ) = 0) :
    ∑ σ, f σ = 0 := by
  classical
  let χ : Equiv.Perm α → Prop := fun σ => σ a < σ b ∧ σ a < σ c
  have h3' : ∀ σ : Equiv.Perm α, σ * τ * τ * τ = σ := by
    intro σ
    rw [mul_assoc, mul_assoc, ← mul_assoc τ τ τ, h3, mul_one]
  have e1 : ∀ σ, f σ = (if χ σ then f σ else 0) + (if χ (σ * τ) then f σ else 0)
      + (if χ (σ * τ * τ) then f σ else 0) := by
    intro σ
    have h1 : σ a ≠ σ b := fun h => hab (σ.injective h)
    have h2 : σ a ≠ σ c := fun h => hac (σ.injective h)
    have h4 : σ b ≠ σ c := fun h => hbc (σ.injective h)
    simp only [χ, Equiv.Perm.mul_apply, ha, hb, hc]
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
      first
        | (exfalso; exact lt_irrefl _ (h1.trans (h4.trans h2)))
        | (exfalso; exact lt_irrefl _ (h1.trans (h2.trans h4)))
        | simp [h1, h2, h4, h1.not_gt, h2.not_gt, h4.not_gt]
  have e2 : ∑ σ, (if χ (σ * τ) then f σ else 0) = ∑ σ, (if χ σ then f (σ * τ * τ) else 0) := by
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => if χ σ then f (σ * τ * τ) else 0)]
    simp only [Equiv.coe_mulRight, h3']
  have e3 : ∑ σ, (if χ (σ * τ * τ) then f σ else 0) = ∑ σ, (if χ σ then f (σ * τ) else 0) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (τ * τ)) (fun σ => if χ σ then f (σ * τ) else 0)]
    simp only [Equiv.coe_mulRight, ← mul_assoc, h3']
  rw [Finset.sum_congr rfl (fun σ _ => e1 σ), Finset.sum_add_distrib, Finset.sum_add_distrib,
    e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · rw [← h σ]; abel
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_406159.main := by
  intro R L _ _ _ k hk P hP v
  classical
  let a : Fin k → Fin (2 * k) := fun j => ⟨2 * j.val, by omega⟩
  let b : Fin k → Fin (2 * k) := fun j => ⟨2 * j.val + 1, by omega⟩
  have haa : ∀ i j, i ≠ j → a i ≠ a j := by
    intro i j h h'
    apply h
    have := congrArg Fin.val h'
    simp only [a] at this
    exact Fin.ext (by omega)
  have hbb : ∀ i j, i ≠ j → b i ≠ b j := by
    intro i j h h'
    apply h
    have := congrArg Fin.val h'
    simp only [b] at this
    exact Fin.ext (by omega)
  have hab : ∀ i j, a i ≠ b j := by
    intro i j h'
    have := congrArg Fin.val h'
    simp only [a, b] at this
    omega
  let o : Fin k := ⟨0, hk⟩
  let w : Equiv.Perm (Fin (2 * k)) → Fin k → L := fun σ j => ⁅v (σ (a j)), v (σ (b j))⁆
  let x : Equiv.Perm (Fin (2 * k)) → Fin k → L := fun σ =>
    Function.update (w σ) o (v (σ (b o)))
  let T : Fin k → Equiv.Perm (Fin (2 * k)) → R := fun i σ =>
    (Equiv.Perm.sign σ : ℤ) • P (Function.update (x σ) i ⁅v (σ (a o)), x σ i⁆)
  have hT : ∑ i, ∑ σ, T i σ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [T]
    rw [← Finset.smul_sum, hP, smul_zero]
  have hi : ∀ i, i ≠ o → ∑ σ, T i σ = 0 := by
    intro i hio
    have n1 := haa o i hio.symm
    have n2 := hab o i
    have n3 := hab i i
    let τ : Equiv.Perm (Fin (2 * k)) := Equiv.swap (a o) (a i) * Equiv.swap (a i) (b i)
    have t1 : τ (a o) = a i := by
      simp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne n1 n2, Equiv.swap_apply_left]
    have t2 : τ (a i) = b i := by
      simp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n2.symm n3.symm]
    have t3 : τ (b i) = a o := by
      simp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    have t4 : ∀ y, y ≠ a o → y ≠ a i → y ≠ b i → τ y = y := by
      intro y h1 h2 h3
      simp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have ts : Equiv.Perm.sign τ = 1 := by
      simp only [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap n1, Equiv.Perm.sign_swap n3]
      decide
    have t5 : τ * τ * τ = 1 := by
      ext1 y
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases h1 : y = a o
      · rw [h1, t1, t2, t3]
      by_cases h2 : y = a i
      · rw [h2, t2, t3, t1]
      by_cases h3 : y = b i
      · rw [h3, t3, t1, t2]
      rw [t4 y h1 h2 h3, t4 y h1 h2 h3, t4 y h1 h2 h3]
    have xu : ∀ σ Y, Function.update (x (σ * τ)) i Y = Function.update (x σ) i Y := by
      intro σ Y
      funext j
      by_cases hj : j = i
      · subst hj; simp
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      by_cases hjo : j = o
      · simp only [x, hjo, Function.update_self, Equiv.Perm.mul_apply]
        rw [t4 _ (hab _ _).symm (hab _ _).symm (hbb _ _ hio.symm)]
      · simp only [x, w, Function.update_of_ne hjo, Equiv.Perm.mul_apply]
        rw [t4 _ (haa _ _ hjo) (haa _ _ hj) (hab _ _),
          t4 _ (hab _ _).symm (hab _ _).symm (hbb _ _ hj)]
    have xi : ∀ σ, x σ i = ⁅v (σ (a i)), v (σ (b i))⁆ := by
      intro σ
      simp only [x, w, Function.update_of_ne hio]
    refine OMA.cyc (a o) (a i) (b i) n1 n2 n3 τ t1 t2 t3 t5 _ fun σ => ?_
    simp only [T, xu, xi, Equiv.Perm.sign_mul, ts, mul_one, Equiv.Perm.mul_apply, t1, t2, t3]
    rw [← smul_add, ← smul_add, ← P.map_update_add, ← P.map_update_add, lie_jacobi,
      P.map_update_zero, smul_zero]
  rw [Finset.sum_eq_single o (fun i _ h => hi i h) (fun h => absurd (Finset.mem_univ o) h)] at hT
  rw [← hT]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : Function.update (x σ) o ⁅v (σ (a o)), x σ o⁆ = w σ := by
    simp only [x, Function.update_self, Function.update_idem]
    exact Function.update_eq_self o (w σ)
  simp only [T]
  rw [this]
