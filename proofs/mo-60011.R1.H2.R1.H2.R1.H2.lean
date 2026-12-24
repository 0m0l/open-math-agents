-- Credit: @GusEllerm
import OMAReductions.R_mo_60011_R1_H2_R1_H2_R1

namespace OMA.P_mo_60011_R1_H2_R1_H2_R1_H2

open scoped Pointwise Classical

private def finsetPow {Q : Type} [Group Q] [DecidableEq Q] (K : Finset Q) : ℕ → Finset Q
  | 0 => {1}
  | m + 1 => finsetPow K m * K

private lemma iter_expand {Q : Type} [Group Q] [DecidableEq Q] (A : Set Q) (K : Finset Q) (d : ℝ)
    (hd : 1 < d)
    (hexp : ∀ F : Finset Q, (F : Set Q) ⊆ A → d * (F.card : ℝ) ≤ (((F * K).filter (· ∈ A)).card : ℝ)) :
    ∀ m : ℕ, ∀ F : Finset Q, (F : Set Q) ⊆ A →
      d ^ m * (F.card : ℝ) ≤ (((F * finsetPow K m).filter (· ∈ A)).card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro F hF
    simp only [pow_zero, one_mul, finsetPow]
    have heq : (F * ({1} : Finset Q)).filter (· ∈ A) = F := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_mul, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, hy, z, rfl, rfl⟩, _⟩
        simpa using hy
      · intro hx
        exact ⟨⟨x, hx, 1, rfl, mul_one x⟩, hF hx⟩
    rw [heq]
  | succ m ih =>
    intro F hF
    let G : Finset Q := (F * finsetPow K m).filter (· ∈ A)
    have hGA : (G : Set Q) ⊆ A := fun x hx => (Finset.mem_filter.mp hx).2
    have hstep : d * (G.card : ℝ) ≤ (((G * K).filter (· ∈ A)).card : ℝ) := hexp G hGA
    have hih : d ^ m * (F.card : ℝ) ≤ (G.card : ℝ) := ih F hF
    have hsub : (G * K).filter (· ∈ A) ⊆ (F * finsetPow K (m + 1)).filter (· ∈ A) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxGK, hxA⟩
      refine Finset.mem_filter.mpr ⟨?_, hxA⟩
      rw [finsetPow, ← mul_assoc]
      exact Finset.mul_subset_mul_right (Finset.filter_subset _ _) hxGK
    have hcard : (((G * K).filter (· ∈ A)).card : ℝ) ≤
        (((F * finsetPow K (m + 1)).filter (· ∈ A)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hd0 : 0 ≤ d := by linarith
    calc
      d ^ (m + 1) * (F.card : ℝ) = d * (d ^ m * (F.card : ℝ)) := by rw [pow_succ']; ring
      _ ≤ d * (G.card : ℝ) := mul_le_mul_of_nonneg_left hih hd0
      _ ≤ (((G * K).filter (· ∈ A)).card : ℝ) := hstep
      _ ≤ (((F * finsetPow K (m + 1)).filter (· ∈ A)).card : ℝ) := hcard

private theorem main_proof : OMA.R_mo_60011_R1_H2_R1_H2_R1.H2 := by
  intro Q _ _ A K d hd hexp
  have htend : Filter.Tendsto (fun m : ℕ => d ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend 3).exists
  refine ⟨finsetPow K m, fun F hF => ?_⟩
  have h1 : d ^ m * (F.card : ℝ) ≤ (((F * finsetPow K m).filter (· ∈ A)).card : ℝ) :=
    iter_expand A K d hd hexp m F hF
  have h2 : (3 : ℝ) * (F.card : ℝ) ≤ d ^ m * (F.card : ℝ) :=
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
  have h3 : (3 : ℝ) * (F.card : ℝ) ≤ (((F * finsetPow K m).filter (· ∈ A)).card : ℝ) :=
    le_trans h2 h1
  exact_mod_cast h3

end OMA.P_mo_60011_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_60011_R1_H2_R1_H2_R1_H2.main_proof
