import OMAStatements.S_mo_468831

open Matrix MvPolynomial OMA.S_mo_468831

private theorem outer_product_of_minors {K : Type*} [Field K] {r s : ℕ}
    (F : (Fin r × Fin r) → (Fin s × Fin s) → K)
    (h : ∀ i i' j j', F i j * F i' j' = F i j' * F i' j) :
    ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
      ∀ i j, F i j = B i.1 i.2 * D j.1 j.2 := by
  by_cases hzero : ∀ i j, F i j = 0
  · exact ⟨0, 0, fun i j ↦ by simp [hzero i j]⟩
  · push Not at hzero
    obtain ⟨i₀, j₀, hpivot⟩ := hzero
    refine ⟨fun a b ↦ F (a, b) j₀, fun c d ↦ F i₀ (c, d) / F i₀ j₀, ?_⟩
    intro i j
    change F i j = F i j₀ * (F i₀ j / F i₀ j₀)
    rw [← mul_div_assoc, eq_div_iff hpivot]
    exact h i i₀ j j₀

private theorem mem_zeroLocus_equations {K : Type*} [Field K] {r s : ℕ}
    (A : Matrix (Position r s) (Position r s) K) (x : Variables r s → K) :
    let P : Matrix (Position r s) (Position r s) K := fun i j ↦ x (.inl (i, j))
    let Q : Matrix (Position r s) (Position r s) K := fun i j ↦ x (.inr (i, j))
    let F := flatten (Q * A * P)
    x ∈ zeroLocus K (Ideal.span (equations A)) ↔
      P * Q = 1 ∧ Q * P = 1 ∧
      ∀ i i' j j', F i j * F i' j' = F i j' * F i' j := by
  intro P Q F
  let R := MvPolynomial (Variables r s) K
  let P₀ : Matrix (Position r s) (Position r s) R := fun i j ↦ X (.inl (i, j))
  let Q₀ : Matrix (Position r s) (Position r s) R := fun i j ↦ X (.inr (i, j))
  let F₀ := flatten (Q₀ * A.map C * P₀)
  let f : Matrix (Position r s) (Position r s) R →+*
      Matrix (Position r s) (Position r s) K := (aeval x).toRingHom.mapMatrix
  have hP : f P₀ = P := Matrix.ext fun i j ↦ aeval_X x (.inl (i, j))
  have hQ : f Q₀ = Q := Matrix.ext fun i j ↦ aeval_X x (.inr (i, j))
  have hA : f (A.map C) = A := Matrix.ext fun i j ↦ aeval_C x (A i j)
  have hPQ (i j) : aeval x ((P₀ * Q₀ - 1) i j) = (P * Q - 1) i j := by
    change f (P₀ * Q₀ - 1) i j = _
    rw [map_sub, map_mul, hP, hQ, map_one]
  have hQP (i j) : aeval x ((Q₀ * P₀ - 1) i j) = (Q * P - 1) i j := by
    change f (Q₀ * P₀ - 1) i j = _
    rw [map_sub, map_mul, hP, hQ, map_one]
  have hF (i j) : aeval x (F₀ i j) = F i j := by
    change flatten (f (Q₀ * A.map C * P₀)) i j = _
    rw [map_mul, map_mul, hP, hQ, hA]
  rw [zeroLocus_span]
  change (∀ p ∈ equations A, aeval x p = 0) ↔ _
  constructor
  · intro hx
    refine ⟨sub_eq_zero.mp (Matrix.ext ?_), sub_eq_zero.mp (Matrix.ext ?_), ?_⟩
    · intro i j
      simpa only [hPQ, Matrix.zero_apply] using
        hx ((P₀ * Q₀ - 1) i j) (Or.inl ⟨i, j, rfl⟩)
    · intro i j
      simpa only [hQP, Matrix.zero_apply] using
        hx ((Q₀ * P₀ - 1) i j) (Or.inr (Or.inl ⟨i, j, rfl⟩))
    · intro i i' j j'
      have h := hx (F₀ i j * F₀ i' j' - F₀ i j' * F₀ i' j)
        (Or.inr (Or.inr ⟨i, i', j, j', rfl⟩))
      simpa only [map_sub, map_mul, hF, sub_eq_zero] using h
  · rintro ⟨hpq, hqp, hminor⟩ p hp
    change (∃ i j, p = (P₀ * Q₀ - 1) i j) ∨ (∃ i j, p = (Q₀ * P₀ - 1) i j) ∨
      ∃ i i' j j', p = F₀ i j * F₀ i' j' - F₀ i j' * F₀ i' j at hp
    rcases hp with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, j', rfl⟩
    · rw [hPQ, hpq, sub_self, Matrix.zero_apply]
    · rw [hQP, hqp, sub_self, Matrix.zero_apply]
    · simp only [map_sub, map_mul, hF, sub_eq_zero, hminor]

theorem OMA.solution : type_of% @OMA.S_mo_468831.main := by
  intro K _ n A r s e _ _ A' splits
  have h : splits ↔ (zeroLocus K (Ideal.span (equations A'))).Nonempty := by
    constructor
    · rintro ⟨P, B, D, hsplit⟩
      let x : Variables r s → K :=
        Sum.elim (fun ij ↦ (P : Matrix _ _ K) ij.1 ij.2)
          (fun ij ↦ (↑P⁻¹ : Matrix _ _ K) ij.1 ij.2)
      refine ⟨x, (mem_zeroLocus_equations A' x).mpr ?_⟩
      refine ⟨P.val_inv, P.inv_val, ?_⟩
      intro i i' j j'
      change flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j *
          flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i' j' =
        flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j' *
          flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i' j
      rw [hsplit i j, hsplit i' j', hsplit i j', hsplit i' j]
      ac_rfl
    · rintro ⟨x, hx⟩
      let P : Matrix (Position r s) (Position r s) K := fun i j ↦ x (.inl (i, j))
      let Q : Matrix (Position r s) (Position r s) K := fun i j ↦ x (.inr (i, j))
      obtain ⟨hpq, hqp, hminor⟩ := (mem_zeroLocus_equations A' x).mp hx
      exact ⟨⟨P, Q, hpq, hqp⟩, outer_product_of_minors (flatten (Q * A' * P)) hminor⟩
  refine ⟨h, ?_⟩
  intro hK
  rw [h, Set.nonempty_iff_ne_empty]
  constructor
  · intro hnonempty htop
    exact hnonempty (htop ▸ zeroLocus_top)
  · intro hproper hempty
    apply hproper
    apply Ideal.radical_eq_top.mp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hempty, vanishingIdeal_empty]
