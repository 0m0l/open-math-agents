import OMAStatements.S_mo_169091
import Mathlib

open scoped Pointwise
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hc hi
  let K := sphere (0 : ℝ × V) 1
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _) 
  let D : Set (WeakDual ℝ X × K) := {p | 0 ≤ p.2.val.1 ∧ p.2.val.1 • p.1 - T p.2.val.2 ∈ C}
  have hd : IsClosed D := by
    exact (isClosed_le (continuous_const : Continuous (fun _ : WeakDual ℝ X × K => (0:ℝ))) (show Continuous (fun p : WeakDual ℝ X × K => p.2.val.1) by fun_prop)).inter (hC.preimage (f := fun p : WeakDual ℝ X × K => p.2.val.1 • p.1 - T p.2.val.2) (by fun_prop))
  convert isClosedMap_fst_of_compactSpace D hd using 1
  ext x
  constructor
  · rintro ⟨c, h, _, ⟨v, rfl⟩, rfl⟩
    let a := ‖((1 : ℝ), v)‖⁻¹
    have hn : 0 < ‖((1 : ℝ), v)‖ := norm_pos_iff.mpr (by intro e; have := congrArg Prod.fst e; norm_num at this)
    have ha : 0 < a := inv_pos.mpr hn
    have hk : a • ((1 : ℝ), v) ∈ K := by
      change dist _ 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact inv_mul_cancel₀ hn.ne'
    refine ⟨⟨c + T v, ⟨_, hk⟩⟩, ?_, rfl⟩
    change 0 ≤ a * 1 ∧ (a * 1) • (c + T v) - T (a • v) ∈ C
    simpa [smul_add] using And.intro ha.le (hc a ha c h)
  · rintro ⟨⟨y, ⟨⟨r,v⟩, hk⟩⟩, h, rfl⟩
    change 0 ≤ r ∧ r • y - T v ∈ C at h
    have hr : 0 < r := by
      rcases h.1.eq_or_lt with e | e
      · subst r
        have hm : -T v ∈ C := by simpa using h.2
        have he := hi _ hm ⟨-v, by simp⟩
        have hv : v = 0 := hT (by simpa using he)
        subst v
        change dist ((0 : ℝ), (0 : V)) 0 = 1 at hk
        simpa using hk
      · exact e
    refine Set.mem_add.mpr ⟨_, hc r⁻¹ (inv_pos.mpr hr) _ h.2, _, ⟨r⁻¹ • v, rfl⟩, ?_⟩
    simp [smul_sub, smul_smul, hr.ne']
