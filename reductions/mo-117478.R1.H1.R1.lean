import OMAReductions.R_mo_117478_R1

/-!
# Half-space reflection and exterior rearrangement

For the exterior Gagliardo–Nirenberg question of MathOverflow 117478,
formalized and first reduced by @RGerhardt-Pressmind. The first step asks
for the sharp whole-space constant and its half-space inequality. A regularized
even reflection and the Sobolev inequality establish this step. The remaining
step asks for nonnegative radially decreasing tests on the half-space
approximating exterior moments, with no increase in gradient energy in the limit.
-/
namespace OMA.R_mo_117478_R1_H1_R1
open MeasureTheory OMA.S_mo_117478 Filter
open scoped Topology

def H1 : Prop :=
  let adm (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0≤C ∧
    ∀ u : Space→ℝ, ContDiff ℝ q u → HasCompactSupport u →
      (∫ x in s,(u x)^4) ≤ C*den (∫ x in s,(u x)^2) (∫ x in s,‖fderiv ℝ u x‖^2)}
  ∀ q, 1≤q → ∃ c : ℝ, IsLeast (adm q Set.univ) c ∧ 2*c ∈ adm q half

def H2 : Prop := ∀ (q : WithTop ℕ∞), 1≤q →
  ∀ u : Space→ℝ, ContDiff ℝ q u → HasCompactSupport u → ∀ δ : ℝ, 0 < δ →
    ∃ v : Space→ℝ, ContDiff ℝ q v ∧ HasCompactSupport v ∧
      (∀ x y : Space, ‖x‖ ≤ ‖y‖ → 0 ≤ v y ∧ v y ≤ v x) ∧
      (∫ x in exterior,(u x)^4) ≤ (∫ x in half,(v x)^4)+δ ∧
      (∫ x in half,(v x)^2) ≤ (∫ x in exterior,(u x)^2)+δ ∧
      (∫ x in half,‖fderiv ℝ v x‖^2) ≤ (∫ x in exterior,‖fderiv ℝ u x‖^2)+δ

theorem main : H1 → H2 → OMA.R_mo_117478_R1.H1 := by
  intro plane rearrange
  let adm (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0≤C ∧
    ∀ u : Space→ℝ, ContDiff ℝ q u → HasCompactSupport u →
      (∫ x in s,(u x)^4) ≤ C*den (∫ x in s,(u x)^2) (∫ x in s,‖fderiv ℝ u x‖^2)}
  have allq (q : WithTop ℕ∞) (hq : 1≤q) :
      ∃ c : ℝ, IsLeast (adm q Set.univ) c ∧ 2*c∈adm q exterior := by
    obtain ⟨c,least,halfBound⟩ := plane q hq
    refine ⟨c,least,halfBound.1,?_⟩
    intro u hu compact
    let M := ∫ x in exterior,(u x)^2
    let E := ∫ x in exterior,‖fderiv ℝ u x‖^2
    let F := ∫ x in exterior,(u x)^4
    let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    have small : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have mon {a b A B : ℝ} (ha : a≤A) (hb : b≤B) : den a b ≤ den A B :=
      mul_le_mul (Real.sqrt_le_sqrt ha) (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hb) 3)
        (by positivity) (Real.sqrt_nonneg _)
    have hM : Tendsto (fun n=>M+d n) atTop (𝓝 M) := by simpa using tendsto_const_nhds.add small
    have hE : Tendsto (fun n=>E+d n) atTop (𝓝 E) := by simpa using tendsto_const_nhds.add small
    have hD : Tendsto (fun n=>den (M+d n) (E+d n)) atTop (𝓝 (den M E)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hM).mul
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hE).pow 3)
    have lim : Tendsto (fun n=>2*c*den (M+d n) (E+d n)+d n) atTop (𝓝 (2*c*den M E)) := by
      simpa using (tendsto_const_nhds.mul hD).add small
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=F)) lim
    intro n
    obtain ⟨v,hv,vc,_,f,m,e⟩ := rearrange q hq u hu compact (d n) (by dsimp [d]; positivity)
    have compare := (halfBound.2 v hv vc).trans (mul_le_mul_of_nonneg_left (mon m e) halfBound.1)
    exact f.trans (add_le_add compare le_rfl)
  exact allq _ (by simp)

end OMA.R_mo_117478_R1_H1_R1
