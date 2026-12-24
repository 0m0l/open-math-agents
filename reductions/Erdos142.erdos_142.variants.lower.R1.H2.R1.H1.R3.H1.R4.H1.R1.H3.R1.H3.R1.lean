import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1
import Mathlib

/-! Split the translated chart comparison into a proved structured case
and the complementary case with the original inverse hypothesis. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1

open Real Set MvPolynomial
open scoped BigOperators NNReal

/-- Degree one at small mean deficit and all degrees for masks with a
positive degree-one chart decomposition. -/
def H1 : Prop :=
  let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
      d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
        (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
  let S := fun (N : ℕ) [NeZero N] (s : ℕ) (b : ℝ) (f J : ZMod N → ℝ) (g : ℝ) =>
    (s = 1 ∧ -(exp (-(5*b/2))/4) ≤ (𝔼 x, (f x-g))) ∨
      ∃ (m : ℕ) (W : Fin m → ZMod N → ℝ), (m : ℝ) ≤ exp (2*b) ∧
        (∀ j, A 1 N (2*b+3) (W j)) ∧ ∀ x, J x = exp b * ∑ j, W j x
  ∀ (N : ℕ) [NeZero N] (s : ℕ) (b e : ℝ), 1 ≤ s → 2 ≤ b → 0 ≤ e →
    exp ((b+2)^3) ≤ (N : ℝ) → ∀ (f J : ZMod N → ℝ) (g : ℝ), 0 ≤ g →
    (∀ x, f x ≤ exp b) → (∀ x, J x ∈ Icc 0 (exp b)) → S N s b f J g →
    (∀ v, A s N ((b+2)^3) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((b+2)^3))) →
    ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ exp (-b)*N ∧ ∀ h ∉ E, ∀ v,
      A (s-1) N b v → (𝔼 x, (f x-(1+e)*g)*J (x+h)*v (h+x)) ≤ exp (-b)

/-- The complementary region, with the inverse estimates unchanged. -/
def H2 : Prop :=
  let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
      d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
        (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
  let S := fun (N : ℕ) [NeZero N] (s : ℕ) (b : ℝ) (f J : ZMod N → ℝ) (g : ℝ) =>
    (s = 1 ∧ -(exp (-(5*b/2))/4) ≤ (𝔼 x, (f x-g))) ∨
      ∃ (m : ℕ) (W : Fin m → ZMod N → ℝ), (m : ℝ) ≤ exp (2*b) ∧
        (∀ j, A 1 N (2*b+3) (W j)) ∧ ∀ x, J x = exp b * ∑ j, W j x
  let I := fun s : ℕ => ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
    ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
      (fun _ m g => 𝔼 h, m fun x => g x * star (g (x+h))) (s+1) f
    exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) → let r := (p+C)^C
    ∃ v, A s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x*(v x : ℂ)‖
  (∀ s ≥ 2, I s) → ∀ s ≥ 1, ∀ e ∈ Ioo (0 : ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (b : ℝ), 2 ≤ b → Odd N → exp ((b+2)^C) ≤ N →
    ∀ (f J : ZMod N → ℝ) (g : ℝ),
    (∀ x, f x ∈ Icc 0 (exp b)) → (∀ x, J x ∈ Icc 0 (exp b)) → g ∈ Icc 1 (exp b) →
    (∀ v, A s N ((b+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((b+2)^C))) →
    ¬ S N s b f J g → ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ exp (-b)*N ∧ ∀ h ∉ E, ∀ v,
      A (s-1) N b v → (𝔼 x, (f x-(1+e)*g)*J (x+h)*v (h+x)) ≤ exp (-b)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1.H3 := by
  classical
  let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
      d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
        (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
  let S := fun (N : ℕ) [NeZero N] (s : ℕ) (b : ℝ) (f J : ZMod N → ℝ) (g : ℝ) =>
    (s = 1 ∧ -(exp (-(5*b/2))/4) ≤ (𝔼 x, (f x-g))) ∨
      ∃ (m : ℕ) (W : Fin m → ZMod N → ℝ), (m : ℝ) ≤ exp (2*b) ∧
        (∀ j, A 1 N (2*b+3) (W j)) ∧ ∀ x, J x = exp b * ∑ j, W j x
  intro first rest inverse s hs e he
  obtain ⟨D, hD, hRemaining⟩ := rest inverse s hs e he
  let C := max 3 D
  refine ⟨C, hD.trans (le_max_right _ _), ?_⟩
  intro N _ b hb ho hN f J g hf hJ hg hUpper
  change (∀ v, A s N ((b+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((b+2)^C))) at hUpper
  have compareAt (p : ℝ) (hp : p ≤ (b+2)^C) (v : ZMod N → ℝ) (hv : A s N p v) :
      (𝔼 x, (f x-g)*v x) ≤ exp (-p) := by
    obtain ⟨d,w,P,B,L,hw,hi,hP,hB,hBox,hLip,hCost,hVal⟩ := hv
    exact (hUpper v ⟨d,w,P,B,L,hw,hi,hP,hB,hBox,hLip,hCost.trans hp,hVal⟩).trans
      (exp_le_exp.mpr (neg_le_neg hp))
  have hBase : 1 ≤ b+2 := by linarith
  by_cases hCase : S N s b f J g
  · have hBudget := pow_le_pow_right₀ hBase (le_max_left 3 D)
    exact first N s b e hs hb he.1.le ((exp_le_exp.mpr hBudget).trans hN)
      f J g (by linarith [hg.1]) (fun x => (hf x).2) hJ hCase (compareAt _ hBudget)
  · have hBudget := pow_le_pow_right₀ hBase (le_max_right 3 D)
    exact hRemaining N b hb ho ((exp_le_exp.mpr hBudget).trans hN) f J g hf hJ hg
      (compareAt _ hBudget) hCase

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1
