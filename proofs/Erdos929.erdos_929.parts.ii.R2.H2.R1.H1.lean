import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial

/-! A prime above the primorial cutoff lies in any long gap near the left
boundary. Reflection in the period handles the right boundary. -/

private theorem boundaryPrime {x k a b : ℕ} (hx : 0 < x) (hk : 2 * x ≤ k)
    (ha : a ≤ k) (hgap : k < b - a) :
    ∃ p, a < p ∧ p < b ∧ p.Coprime (primorial x) := by
  let z := max a x
  have hz : z ≠ 0 := Nat.ne_of_gt (hx.trans_le (le_max_right a x))
  obtain ⟨p, hp, hzp, hpz⟩ := Nat.exists_prime_lt_and_le_two_mul z hz
  have hpmax : 2 * z ≤ a + k := by
    dsimp [z]
    rcases le_total a x with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have hxp : x < p := (le_max_right a x).trans_lt hzp
  exact ⟨p, (le_max_left a x).trans_lt hzp, by omega,
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hxp) (hp.dvd_primorial_iff.mp h))⟩

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1.H1 := by
  intro x k a b hx hk ha hb hbad hside
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Ioc.mp hb
  by_contra! hgap
  rcases hside with hleft | hright
  · obtain ⟨p, hap, hpb, hp⟩ := boundaryPrime hx hk hleft hgap
    exact hbad p (Finset.mem_Ioo.mpr ⟨hap, hpb⟩) hp
  · set P := primorial x
    change P ≤ b + k at hright
    have haP : a ≤ P := ha'.2
    have hbP : b ≤ P + 1 := hb'.2
    by_cases hle : b ≤ P
    · have href : k < (P - a) - (P - b) := by omega
      obtain ⟨p, hp₁, hp₂, hp⟩ :=
        boundaryPrime hx hk (a := P - b) (b := P - a) (by omega) href
      have hpP : p ≤ P := by omega
      have heq : P - (P - p) = p := by omega
      have hcop : (P - p).Coprime P := by
        apply Nat.Coprime.symm
        apply (Nat.coprime_sub_self_left (Nat.sub_le P p)).mp
        rw [heq]
        exact (Nat.coprime_sub_self_right hpP).mpr hp
      exact hbad (P - p) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hcop
    · have hp : P - (P - 1) = 1 := by omega
      have hcop : (P - 1).Coprime P := by
        apply Nat.Coprime.symm
        apply (Nat.coprime_sub_self_left (Nat.sub_le P 1)).mp
        rw [hp]
        simp
      exact hbad (P - 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hcop
