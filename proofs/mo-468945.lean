import OMAStatements.S_mo_468945

open OMA.S_mo_468945

private lemma add_mem_symIcc_two_mul {n : ℕ} {x y : ℤ} (hx : x ∈ symIcc n) (hy : y ∈ symIcc n) :
    x + y ∈ symIcc (2 * n) := by
  simp only [symIcc, Finset.mem_Icc] at hx hy ⊢
  omega

private lemma neg_mem_symIcc {n : ℕ} {x : ℤ} (hx : x ∈ symIcc n) : -x ∈ symIcc n := by
  simp only [symIcc, Finset.mem_Icc] at hx ⊢
  omega

theorem OMA.solution : type_of% @OMA.S_mo_468945.main := by
  intro a b n
  constructor
  · intro t₁ t₂ t₃
    let E (J k L : ℤ) : ℂ :=
      Complex.exp (Complex.I * J * t₁) * Complex.exp (Complex.I * k * t₂) *
        Complex.exp (Complex.I * L * t₃)
    have hE : ∀ j₁ j₂ k l₁ l₂ : ℤ,
        E (j₁ + j₂) k (l₁ + l₂) =
        E j₁ k l₁ * (Complex.exp (Complex.I * j₂ * t₁) * Complex.exp (Complex.I * l₂ * t₃)) := by
      intro j₁ j₂ k l₁ l₂
      simp only [E]
      have h1 : Complex.exp (Complex.I * ↑(j₁ + j₂) * t₁) =
          Complex.exp (Complex.I * j₁ * t₁) * Complex.exp (Complex.I * j₂ * t₁) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (Complex.I * ↑(l₁ + l₂) * t₃) =
          Complex.exp (Complex.I * l₁ * t₃) * Complex.exp (Complex.I * l₂ * t₃) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    change polyA a n t₁ t₂ t₃ * polyB b n t₁ t₃ =
      ∑ J ∈ symIcc (2 * n), ∑ k ∈ symIcc n, ∑ L ∈ symIcc (2 * n), coeffC a b n J k L * E J k L
    have hrhs :
        (∑ J ∈ symIcc (2 * n), ∑ k ∈ symIcc n, ∑ L ∈ symIcc (2 * n),
          coeffC a b n J k L * E J k L) =
        ∑ k ∈ symIcc n, ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n, ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
          a j₁ k l₁ * b j₂ l₂ * E (j₁ + j₂) k (l₁ + l₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [coeffC, Finset.sum_mul, ite_mul, zero_mul]
      conv_lhs =>
        arg 2; ext J
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      conv_lhs =>
        arg 2; ext J
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
      conv_lhs =>
        arg 2; ext J
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
      conv_lhs =>
        arg 2; ext J
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ hl₂ => ?_
      have hJ : j₁ + j₂ ∈ symIcc (2 * n) := add_mem_symIcc_two_mul hj₁ hj₂
      have hL : l₁ + l₂ ∈ symIcc (2 * n) := add_mem_symIcc_two_mul hl₁ hl₂
      have hinner : ∀ J ∈ symIcc (2 * n),
          (∑ L ∈ symIcc (2 * n), if j₁ + j₂ = J ∧ l₁ + l₂ = L then
            a j₁ k l₁ * b j₂ l₂ * E J k L else 0) =
          if j₁ + j₂ = J then a j₁ k l₁ * b j₂ l₂ * E J k (l₁ + l₂) else 0 := by
        intro J _
        by_cases h : j₁ + j₂ = J
        · simp [h, hL]
        · simp [h]
      rw [Finset.sum_congr rfl hinner]
      simp [hJ]
    rw [hrhs]
    unfold polyA polyB
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [hE]
    ring
  · intro J k
    unfold coeffC
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
    have hnl₁ : -l₁ ∈ symIcc n := neg_mem_symIcc hl₁
    have hinner : ∀ j₂ ∈ symIcc n,
        (∑ l₂ ∈ symIcc n, if j₁ + j₂ = J ∧ l₁ + l₂ = 0 then a j₁ k l₁ * b j₂ l₂ else 0) =
        if j₁ + j₂ = J then a j₁ k l₁ * b j₂ (-l₁) else 0 := by
      intro j₂ _
      by_cases h : j₁ + j₂ = J
      · simp only [h, true_and]
        have heq : ∀ l₂ : ℤ, (l₁ + l₂ = 0) ↔ l₂ = -l₁ := fun l₂ => by omega
        simp_rw [heq]
        simp [hnl₁]
      · simp [h]
    rw [Finset.sum_congr rfl hinner]
    have heq2 : ∀ j₂ : ℤ, (j₁ + j₂ = J) ↔ j₂ = J - j₁ := fun j₂ => by omega
    simp_rw [heq2]
    simp
