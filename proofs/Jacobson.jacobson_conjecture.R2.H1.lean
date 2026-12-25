import OMAReductions.R_Jacobson_jacobson_conjecture_R2
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Radical

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Jacobson_jacobson_conjecture_R2.H1 := by
  intro R _ _ _ _
  let J : Ideal R := Ring.jacobson R
  change (⨅ n : ℕ, J ^ n) = (0 : Ideal R)
  have step (n : ℕ) : J ^ (n + 1) = J • (J ^ n : Submodule R R) := by
    rw [Ideal.IsTwoSided.pow_succ, Ideal.smul_eq_mul]
  have decreasing : Antitone (fun n : ℕ => J ^ n) := by
    apply antitone_nat_of_succ_le
    intro n
    change J ^ (n + 1) ≤ J ^ n
    rw [step]
    exact Submodule.smul_le_right
  -- The descending chain of left ideals stabilizes.
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (R := R) (M := R) (⟨fun n => J ^ n, decreasing⟩ : ℕ →o (Submodule R R)ᵒᵈ)
  have stable : J ^ n = J ^ (n + 1) := hn (n + 1) (Nat.le_succ n)
  -- Nakayama's lemma forces the stabilized ideal to vanish.
  have hzero : J ^ n = (⊥ : Ideal R) :=
    (IsNoetherian.noetherian (J ^ n : Submodule R R)).eq_bot_of_le_jacobson_smul
      (le_of_eq (stable.trans (step n)))
  change (⨅ k : ℕ, J ^ k) = (⊥ : Ideal R)
  exact le_bot_iff.mp ((iInf_le (fun k : ℕ => J ^ k) n).trans_eq hzero)
