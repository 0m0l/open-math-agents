import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2

/-! An ordinate pair criterion in a dyadic window. A repeated zero
contributes extra diagonal mass. A simple zero off the line contributes
an extra ordered pair with its reflection, even at arbitrarily fine resolution. -/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1

open ZetaZeros
open scoped Classical

/-- Finite windows and the symmetry of the support across the critical line. -/
def H1 : Prop :=
  ∀ T : ℝ, 0 < T → ∃ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) ∧
    ∀ z ∈ Z, z.re ≠ 1/2 → ∃ w ∈ Z, w ≠ z ∧ w.im = z.im ∧ 0 < analyticOrderNatAt riemannZeta w

/-- A microscopic second moment, including the diagonal. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ L : ℝ, ∀ T : ℝ, L ≤ T →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) →
      j * (∑ z ∈ Z, analyticOrderNatAt riemannZeta z * (∑ w ∈ Z.filter (fun w => |w.im - z.im| ≤ 1/T), analyticOrderNatAt riemannZeta w)) ≤ (j+1) * ∑ z ∈ Z, analyticOrderNatAt riemannZeta z

private lemma charge (Z : Finset ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (symm : ∀ z ∈ Z, z.re ≠ 1/2 → ∃ w ∈ Z, w ≠ z ∧ w.im = z.im ∧ 0 < analyticOrderNatAt riemannZeta w)
    (z : ℂ) (hz : z ∈ Z) :
    2 * analyticOrderNatAt riemannZeta z ≤ (if z.re = 1/2 ∧ analyticOrderNatAt riemannZeta z = 1 then 1 else 0) + analyticOrderNatAt riemannZeta z * (∑ w ∈ Z.filter (fun w => |w.im - z.im| ≤ δ), analyticOrderNatAt riemannZeta w) := by
  let S := Z.filter (fun w => |w.im - z.im| ≤ δ)
  have mem : z ∈ S := Finset.mem_filter.mpr ⟨hz, by simpa using hd⟩
  have diag : analyticOrderNatAt riemannZeta z ≤ (∑ w ∈ Z.filter (fun w => |w.im - z.im| ≤ δ), analyticOrderNatAt riemannZeta w) :=
    Finset.single_le_sum (f := analyticOrderNatAt riemannZeta) (fun _ _ => Nat.zero_le _) mem
  by_cases h : analyticOrderNatAt riemannZeta z = 1
  · by_cases line : z.re = 1/2
    · rw [if_pos ⟨line, h⟩, h, one_mul]
      omega
    obtain ⟨w, hw, ne, eq, pos⟩ := symm z hz line
    have mw : w ∈ S := Finset.mem_filter.mpr ⟨hw, by simpa [eq] using hd⟩
    have pair : analyticOrderNatAt riemannZeta w + analyticOrderNatAt riemannZeta z ≤ (∑ w ∈ Z.filter (fun w => |w.im - z.im| ≤ δ), analyticOrderNatAt riemannZeta w) := by
      have sub : ({w,z} : Finset ℂ) ⊆ S := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mw
        · exact mem
      simpa [ne, S] using Finset.sum_le_sum_of_subset sub (f := analyticOrderNatAt riemannZeta)
    rw [h, one_mul]
    omega
  by_cases zero : analyticOrderNatAt riemannZeta z = 0
  · simp [zero]
  exact le_add_left (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R2.H2 := by
  intro windows moment j hj
  obtain ⟨L, bound⟩ := moment j hj
  refine ⟨max L 1, fun T hT => ?_⟩
  obtain ⟨hl, ht⟩ := max_le_iff.mp hT
  have pos : 0 < T := by linarith
  obtain ⟨Z, hZ, hs⟩ := windows T pos
  have b := bound T hl Z hZ
  have c := Finset.sum_le_sum (charge Z (1/T) (by positivity) hs)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole] at c
  have hn : N riemannZeta T (2*T) = ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    unfold N Complex.zeroCountOn
    rw [← hZ, finsum_mem_coe_finset]
  have ho (e : ENat) : e.toNat = 1 ↔ e = 1 := by
    cases e with
    | top => simp
    | coe n => simp
  have ns : Ns riemannZeta T (2*T) =
      (Z.filter fun z => z.re = 1/2 ∧ analyticOrderNatAt riemannZeta z = 1).card := by
    unfold Ns
    rw [← hZ]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, analyticOrderNatAt, ho]
  rw [hn, ns, Nat.sub_mul, one_mul, tsub_le_iff_right]
  simp only [Nat.cast_id] at c
  have d := Nat.mul_le_mul_left j c
  rw [mul_add, ← mul_assoc, mul_comm j 2, mul_assoc] at d
  rw [add_mul, one_mul] at b
  omega

end OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1
