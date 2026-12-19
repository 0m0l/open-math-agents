import OMAStatements.S_mo_286608
import Mathlib

open Matrix OMA.S_mo_286608

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  obtain ⟨k, rfl⟩ := ht.elim (fun h => h.1) (fun h => h.1)
  let c : ℂ := hA.eigenvalues k
  let E := fun w : Fin (n+1) → ℂ => A *ᵥ w = c • w
  have scale {w} (h : E w) (a : ℂ) : E (a • w) := by
    change A *ᵥ (a • w) = c • (a • w)
    rw [Matrix.mulVec_smul, show A *ᵥ w = c • w from h, smul_comm]
  have sub {u w} (hu : E u) (hw : E w) : E (u-w) := by
    change A *ᵥ (u-w) = c • (u-w)
    rw [Matrix.mulVec_sub, show A *ᵥ u = c • u from hu, show A *ᵥ w = c • w from hw, smul_sub]
  constructor
  · intro H
    have inj0 {w} (hw : E w) (hz : w 0 = 0) : w = 0 := by
      by_contra hn
      apply hn
      ext i
      have q := H w hn hw i 0
      simpa [hz] using q
    let u : Fin (n+1) → ℂ := ⇑(hA.eigenvectorBasis k)
    have hu : E u := hA.mulVec_eigenvectorBasis k
    have hnu : u ≠ 0 := by
      intro hz
      apply hA.eigenvectorBasis.toBasis.ne_zero k
      ext i
      exact congrFun hz i
    have hn : u 0 ≠ 0 := fun h => hnu (inj0 hu h)
    let v := (u 0)⁻¹ • u
    have hv := scale hu (u 0)⁻¹
    have hv0 : v 0 = 1 := by simp [v, hn]
    refine ⟨v, hv, hv0, ?_, ?_⟩
    · intro i
      have hnv : v ≠ 0 := by intro h; simp [h] at hv0
      simpa [hv0] using H v hnv hv i 0
    · intro w hw hw0
      apply sub_eq_zero.mp
      apply inj0 (sub hw hv)
      simp [hw0, hv0]
      grind
  · rintro ⟨v, hv, hv0, hf, hu⟩ w hw he
    let z := w - w 0 • v
    have hz : E z := sub he (scale hv (w 0))
    have hz0 : z 0 = 0 := by simp [z, hv0]
    have he' : E (v - z) := sub hv hz
    have heq := hu (v-z) he' (by simp [hv0, hz0])
    have hzero : z = 0 := by simpa using sub_eq_self.mp heq
    have hw' : w = w 0 • v := sub_eq_zero.mp hzero
    intro i j
    conv_lhs => rw [hw']
    conv_rhs => rw [hw']
    simp [norm_mul, hf]
