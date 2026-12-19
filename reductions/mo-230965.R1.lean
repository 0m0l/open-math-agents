import OMAStatements.S_mo_230965

/- Credit: @bigdegenenergy. -/
namespace OMA.R_mo_230965_R1

open scoped TensorProduct BigOperators
open OMA.S_mo_230965 (CoordRing jacobianMatrix minorIdeal)

/-- Plane hypersurface case: the two entries in the single relation on the
pulled-back differentials generate a nonzero ideal. Its order is the sole
possible torsion exponent. Zero order is allowed. -/
def H1 : Prop :=
  ∀ (F : Fin 1 → MvPolynomial (Fin 2) ℂ)
    (O : Type) [CommRing O] [IsLocalRing O] [Algebra (CoordRing F) O]
    (hdom : IsDomain O),
    @IsDiscreteValuationRing O _ hdom →
    Ideal.span (Set.range (jacobianMatrix F O 0)) ≠ ⊥ →
    ∃ n : ℕ,
      Ideal.span (Set.range (jacobianMatrix F O 0)) = (IsLocalRing.maximalIdeal O) ^ n ∧
      Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
        O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) ∧
      Module.finrank (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O ⊗[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ])) =
        (if n = 0 then 1 else 2) ∧
      (∀ m : ℕ, Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
          O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ m)) → m = n)

/-- Complement within the plane: presentations not given by a single equation. -/
def H2 : Prop :=
  ∀ {s : ℕ} (F : Fin s → MvPolynomial (Fin 2) ℂ)
    (O : Type) [CommRing O] [IsLocalRing O] [Algebra (CoordRing F) O]
    (hdom : IsDomain O),
    s ≠ 1 → @IsDiscreteValuationRing O _ hdom →
    minorIdeal (jacobianMatrix F O) 1 ≠ ⊥ →
    minorIdeal (jacobianMatrix F O) 2 = ⊥ →
    ∃ n : ℕ,
      minorIdeal (jacobianMatrix F O) 1 = (IsLocalRing.maximalIdeal O) ^ n ∧
      Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
        O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) ∧
      Module.finrank (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O ⊗[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ])) =
        (if n = 0 then 1 else 2) ∧
      (∀ m : ℕ, Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
          O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ m)) → m = n)

/-- Complement away from plane presentations. -/
def H3 : Prop :=
  ∀ {r s : ℕ} (F : Fin s → MvPolynomial (Fin (r + 1)) ℂ)
    (O : Type) [CommRing O] [IsLocalRing O] [Algebra (CoordRing F) O]
    (hdom : IsDomain O),
    r ≠ 1 → @IsDiscreteValuationRing O _ hdom →
    minorIdeal (jacobianMatrix F O) r ≠ ⊥ →
    minorIdeal (jacobianMatrix F O) (r + 1) = ⊥ →
    ∃ d : Fin r → ℕ,
      Monotone d ∧
      Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
        O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) ∧
      (∀ k : ℕ, k ≤ r → minorIdeal (jacobianMatrix F O) k =
        (IsLocalRing.maximalIdeal O) ^ (∑ i : Fin r with i.1 < k, d i)) ∧
      Module.finrank (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O ⊗[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ])) =
        1 + (Finset.univ.filter (fun i : Fin r => 0 < d i)).card ∧
      ((∀ i : Fin r, d i = 0) ↔ minorIdeal (jacobianMatrix F O) r = ⊤) ∧
      (∀ d' : Fin r → ℕ, Monotone d' →
        Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
          O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d' i))) → d' = d)

section

private theorem minor_zero {a b : ℕ} {O : Type} [CommRing O]
    (A : Matrix (Fin a) (Fin b) O) : minorIdeal A 0 = ⊤ := by
  apply (Ideal.eq_top_iff_one _).2
  apply Ideal.subset_span
  exact ⟨Fin.elim0, Fin.elim0, by simp⟩

private theorem minor_single_row {b : ℕ} {O : Type} [CommRing O]
    (A : Matrix (Fin 1) (Fin b) O) : minorIdeal A 1 = Ideal.span (Set.range (A 0)) := by
  unfold minorIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨row, col, hx⟩
    refine ⟨col 0, ?_⟩
    simpa [Matrix.det_fin_one, Subsingleton.elim (row 0) 0] using hx.symm
  · rintro ⟨j, rfl⟩
    exact ⟨fun _ => 0, fun _ => j, by simp⟩

private theorem single_factor {O : Type} [CommRing O] (I : Fin 1 → Ideal O) :
    Nonempty ((∀ i : Fin 1, O ⧸ I i) ≃ₗ[O] (O ⧸ I 0)) := by
  refine ⟨{ toFun := fun f => f 0
            invFun := fun x i => (congrArg (fun j => O ⧸ I j) (Subsingleton.elim 0 i)) ▸ x
            left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }⟩
  · intros
    rfl
  · intros
    rfl
  · intro f
    funext i
    rw [Subsingleton.elim i 0]
  · intro x
    rfl

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_230965.main := by
  intro h1 h2 h3 r s F O _ _ _ hdom hdvr hr hnext
  by_cases hp : r = 1
  · subst r
    have plane : ∃ n : ℕ,
        minorIdeal (jacobianMatrix F O) 1 = (IsLocalRing.maximalIdeal O) ^ n ∧
        Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
          O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) ∧
        Module.finrank (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField O ⊗[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ])) =
          (if n = 0 then 1 else 2) ∧
        (∀ m : ℕ, Nonempty ((O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O]
            O × (O ⧸ (IsLocalRing.maximalIdeal O) ^ m)) → m = n) := by
      by_cases hs : s = 1
      · subst s
        rw [minor_single_row] at hr ⊢
        exact h1 F O hdom hdvr hr
      · exact h2 F O hdom hs hdvr hr hnext
    obtain ⟨n, hn, ⟨e⟩, hdim, hunique⟩ := plane
    obtain ⟨f⟩ := single_factor (fun _ => (IsLocalRing.maximalIdeal O) ^ n)
    refine ⟨fun _ => n, monotone_const, ⟨e.trans ((LinearEquiv.refl O O).prodCongr f.symm)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp [minor_zero]
      · simpa [Finset.sum_filter, Fin.sum_univ_one] using hn
    · rw [hdim]
      by_cases hz : n = 0
      · simp [hz]
      · simp [hz, Nat.pos_of_ne_zero hz, Finset.filter_true_of_mem]
    · rw [hn]
      constructor
      · intro h
        simp [h 0]
      · intro h i
        by_contra hne
        have hle : (IsLocalRing.maximalIdeal O) ^ n ≤ IsLocalRing.maximalIdeal O :=
          Ideal.pow_le_self hne
        rw [h] at hle
        exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_le_iff.mp hle)
    · rintro d' _ ⟨e'⟩
      obtain ⟨f'⟩ := single_factor (fun i => (IsLocalRing.maximalIdeal O) ^ d' i)
      have h := hunique (d' 0) ⟨e'.trans ((LinearEquiv.refl O O).prodCongr f')⟩
      funext i
      simpa [Subsingleton.elim i 0] using h
  · exact h3 F O hdom hp hdvr hr hnext

end

end OMA.R_mo_230965_R1
