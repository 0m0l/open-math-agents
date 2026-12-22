import OMAStatements.S_mo_168131

/-!
A spin distribution criterion for the SU(2) fourth moment.
The first two steps are elementary. The last two inputs are the
Clebsch-Gordan and partial time reversal formulas and a finite
inequality for a terminating binomial sum.
-/

namespace OMA.R_mo_168131_R1

open OMA.S_mo_168131 MeasureTheory Finset

/-- A sharp purity bound by telescoping the squares of prefix masses. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), (∀ j ≤ n, 0 ≤ a j) →
    (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * a j) = 1 →
    (∀ j ≤ n, (∑ i ∈ range j, (2*(i : ℝ)+1) * a i) +
      (n+(j : ℝ)+1) * a j ≤ 1) →
    (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * (a j)^2) ≤ 1 / (2*(n : ℝ)+1)

/-- The weighted partial sum of a column of the recoupling matrix. -/
def H2 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  ∀ n j l : ℕ, j ≤ n → l ≤ n →
    (∑ i ∈ range j, (2*(i : ℝ)+1) * S n i l) +
      (n+(j : ℝ)+1) * S n j l = ∑ k ∈ range (n+1), u n j l k

/-- Standard representation theoretic inputs. The spin j mass is
(2j+1) a j. The q values are the spin masses after partial time reversal.
See Breuer, Phys. Rev. A 71, 062330 (2005). -/
def H3 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  ∀ d : ℕ, 1 ≤ d →
    ∀ (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
      (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ),
      Continuous (fun g : SU2 => (D g : Matrix (Fin d) (Fin d) ℂ)) →
      IsIrreducibleRep D →
      let n := d - 1
      ∃ e : Fin d → ℂ, IsUnitVec e ∧ IsHighestWeight D e ∧
        (∀ g : SU2, F μ D (Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) e) =
          1 / (2*(n : ℝ)+1)) ∧
        ∀ ψ : Fin d → ℂ, IsUnitVec ψ → ∃ a q : ℕ → ℝ,
          (∀ j ≤ n, 0 ≤ a j) ∧ (∀ l ≤ n, 0 ≤ q l) ∧
          (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * a j) = 1 ∧
          (∑ l ∈ range (n+1), q l) = 1 ∧
          (∀ j ≤ n, a j = ∑ l ∈ range (n+1), S n j l * q l) ∧
          F μ D ψ = ∑ j ∈ range (n+1), (2*(j : ℝ)+1) * (a j)^2

/-- A scalar binomial inequality, with no group theory or integration. -/
def H4 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  ∀ n j l : ℕ, j ≤ n → l ≤ n → (∑ k ∈ range (n+1), u n j l k) ≤ 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_168131.main := by
  intro h₁ h₂ h₃ h₄ d hd μ _ _ D hD hi
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  let n := d - 1
  obtain ⟨e,he,hw,hg,hψ⟩ := h₃ d hd μ D hD hi
  refine ⟨e,he,hw,fun g ψ hp => ?_⟩
  obtain ⟨a,q,ha,hq,sa,sq,link,eq⟩ := hψ ψ hp
  rw [hg,eq]
  apply h₁ n a ha sa
  intro j hj
  have b (l : ℕ) (hl : l ∈ range (n+1)) :
      ((∑ i ∈ range j, (2*(i : ℝ)+1)*S n i l) + (n+(j : ℝ)+1)*S n j l) * q l ≤ q l := by
    have le := Nat.le_of_lt_succ (mem_range.mp hl)
    exact mul_le_of_le_one_left (hq l le) ((h₂ n j l hj le).trans_le (h₄ n j l hj le))
  have hs := (sum_le_sum b).trans_eq sq
  simp only [add_mul (∑ i ∈ range j, _) _ _,sum_add_distrib,Finset.sum_mul,mul_assoc] at hs
  rw [sum_comm] at hs
  rw [link j hj]
  have e' : (∑ i ∈ range j, (2*(i : ℝ)+1) * a i) =
      ∑ i ∈ range j, (2*(i : ℝ)+1) * ∑ l ∈ range (n+1), S n i l * q l := by
    exact sum_congr rfl fun i h => congrArg _ (link i ((mem_range.mp h).le.trans hj))
  rw [e']
  simpa only [← mul_sum] using hs

end OMA.R_mo_168131_R1
