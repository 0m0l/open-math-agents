import OMAStatements.S_arxiv_2609_30242

-- Credit: @deetilya

open OMA.S_arxiv_2609_30242

private theorem quantumE_above {R : Type*} [CommRing R] (z q : ℕ → R)
    (k : ℕ) (i : ℤ) (h : (k : ℤ) < i) : quantumE z q k i = 0 := by
  rcases k with _ | _ | k
  · have h₀ : i ≠ 0 := by omega
    simp [quantumE, h₀]
  · have h₀ : i ≠ 0 := by omega
    have h₁ : i ≠ 1 := by omega
    simp [quantumE, h₀, h₁]
  · have hi : (k : ℤ) + 2 < i := by omega
    simp [quantumE, hi]

private theorem diagonal_step (n k : ℕ) :
    E n (k + 2) ((k + 2 : ℕ) : ℤ) =
      coord Variable.z (k + 1) * E n (k + 1) ((k + 1 : ℕ) : ℤ) +
      coord Variable.q k * E n k (k : ℤ) := by
  unfold E
  rw [quantumE]
  have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
  have h₁ : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have h₂ : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
  rw [if_neg (by omega : ¬ ((k : ℤ) + 2 < ((k + 2 : ℕ) : ℤ))),
    quantumE_above _ _ _ _ (by omega), h₁, h₂, zero_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242.main := by
  intro n hn
  let φ := Ideal.Quotient.mk (relations n)
  let d (k : ℕ) := φ (E n k (k : ℤ))
  have qUnit (k : ℕ) (hk : k < n) : IsUnit (φ (coord Variable.q k)) := by
    let i : Fin n := ⟨k, hk⟩
    have hrel : MvPolynomial.X (Variable.q i) * MvPolynomial.X (Variable.qInv i) - 1
        ∈ relations n := by
      apply Ideal.subset_span
      exact Or.inr ⟨i, rfl⟩
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hrel
    change φ _ = 0 at hzero
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hzero
    simpa only [coord, dif_pos hk] using
      IsUnit.of_mul_eq_one (φ (MvPolynomial.X (Variable.qInv i))) hzero
  have adjacent (k : ℕ) (hk : k < n) : IsCoprime (d k) (d (k + 1)) := by
    induction k with
    | zero =>
      have h : d 0 = 1 := by simp [d, E, quantumE]
      rw [h]
      exact isCoprime_one_left
    | succ k ih =>
      obtain ⟨a, b, hab⟩ := ih (by omega)
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp (qUnit k (by omega))
      have hstep : d (k + 2) = φ (coord Variable.z (k + 1)) * d (k + 1) +
          φ (coord Variable.q k) * d k := by
        simp only [d, diagonal_step, map_add, map_mul]
      refine ⟨b - a * u * φ (coord Variable.z (k + 1)), a * u, ?_⟩
      rw [hstep]
      linear_combination hab + a * d k * hu
  have hlast : d n = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Or.inl (Or.inl (Set.mem_insert _ _)))
  have h := adjacent (n - 1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), hlast] at h
  exact isCoprime_zero_right.mp h
