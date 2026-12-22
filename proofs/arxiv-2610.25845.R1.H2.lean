import OMAReductions.R_arxiv_2610_25845_R1
open MvPolynomial
namespace Arxiv261025845Proof

noncomputable section
variable (R : Type) [CommRing R]
abbrev P := MvPolynomial ℕ R
abbrev I : Ideal (P R) := Ideal.span {X 0}
abbrev Q := P R ⧸ I R

def f : P R →ₐ[R] Q R :=
  (Ideal.Quotient.mkₐ R (I R)).comp (rename Nat.succ)

def g0 : P R →ₐ[R] P R := aeval (fun n : ℕ => if n = 0 then 0 else X (n-1))
lemma g0kills : ∀ a ∈ I R, g0 R a = 0 := by
  have h : I R ≤ RingHom.ker (g0 R).toRingHom := by
    apply Ideal.span_le.mpr
    simp [g0]
  exact fun a ha => h ha

def g : Q R →ₐ[R] P R := Ideal.Quotient.liftₐ _ (g0 R) (g0kills R)

theorem result : Nonempty (P R ≃ₐ[R] Q R) := by
  refine ⟨AlgEquiv.ofAlgHom (f R) (g R) ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro n
    change (f R) ((g0 R) (X n)) = Ideal.Quotient.mk (I R) (X n)
    cases n with
    | zero =>
      have hz : X 0 ∈ I R := Ideal.subset_span (by simp)
      simp [g0, Ideal.Quotient.eq_zero_iff_mem.mpr hz]
    | succ n =>
      simp [g0, f]
  · apply MvPolynomial.algHom_ext
    intro n
    change (g0 R) (rename Nat.succ (X n)) = X n
    simp [g0]

end
end Arxiv261025845Proof

-- Step arxiv-2610.25845.R1.H2
-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_arxiv_2610_25845_R1.H2 := by
  intro R _
  exact Arxiv261025845Proof.result R
