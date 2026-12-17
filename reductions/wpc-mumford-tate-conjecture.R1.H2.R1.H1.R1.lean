import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H2_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_wpc_mumford_tate_conjecture

private lemma exists_traceless_hodge_endo {n : ℕ} (hn : 0 < n)
    (H : ℂ → Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : ∀ z : ℂ, z ≠ 0 → M * H z = H z * M)
    (hnonscalar : ¬ ∃ c : ℝ, M = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ M₀ : Matrix (Fin n) (Fin n) ℝ,
      M₀ ≠ 0 ∧ M₀.trace = 0 ∧ ∀ z : ℂ, z ≠ 0 → M₀ * H z = H z * M₀ := by
  let c : ℝ := M.trace / (n : ℝ)
  let M₀ : Matrix (Fin n) (Fin n) ℝ := M - c • (1 : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨M₀, ?_, ?_, ?_⟩
  · intro h0
    apply hnonscalar
    exact ⟨c, sub_eq_zero.mp h0⟩
  · dsimp only [M₀, c]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    field_simp [hn0]
    ring
  · intro z hz
    dsimp only [M₀]
    rw [sub_mul, mul_sub, hcomm z hz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Deligne-type inclusion `G_ℓ° ⊆ MT_ℓ` for abelian varieties of dimension `g ≥ 2` admitting a
nonzero traceless Hodge endomorphism. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ),
    2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
        M ≠ 0 ∧ M.trace = 0 ∧
        ∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        ∀ M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]),
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M →
          isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M

/-- Reverse inclusion `MT_ℓ ⊆ G_ℓ°` for abelian varieties of dimension `g ≥ 2` admitting a nonzero
traceless Hodge endomorphism. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ),
    2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
        M ≠ 0 ∧ M.trace = 0 ∧
        ∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        ∀ M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]),
          isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M →
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1.H1 := by
  intro hSub hSup K _ _ _ A _ _ _ _ ℓ _ g hg P hEndo hMon hMT
  obtain ⟨M, hcomm, hnonscalar⟩ := hEndo
  have htr := exists_traceless_hodge_endo (by omega : 0 < 2 * g) (hodgeMatrix P.periods)
    hcomm hnonscalar
  ext X
  exact ⟨hSub K A ℓ g hg P htr hMon hMT X, hSup K A ℓ g hg P htr hMon hMT X⟩

end OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1
