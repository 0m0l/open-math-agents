import OMAStatements.S_mo_250532
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M Γ _ _ _ iso sep
  let D := fun x y : M => ⨅ g : Γ, dist x (g • y)
  have bound (x y : M) (g : Γ) : D x y ≤ dist x (g • y) := by
    refine ciInf_le ?_ g
    exact ⟨0, by rintro _ ⟨a, rfl⟩; exact dist_nonneg⟩
  have basic (x y : M) : D x y ≤ dist x y := by
    simpa only [one_smul] using bound x y 1
  have nn (x y : M) : 0 ≤ D x y := le_ciInf fun _ => dist_nonneg
  have flip (x y : M) : D x y ≤ D y x := by
    refine le_ciInf fun g => (bound x y g⁻¹).trans ?_
    rw [← iso g x (g⁻¹ • y), smul_inv_smul, dist_comm]
  have sym (x y : M) : D x y = D y x := le_antisymm (flip x y) (flip y x)
  have tri (x y z : M) : D x z ≤ D x y + D y z := by
    apply sub_le_iff_le_add.mp
    refine le_ciInf fun g => sub_le_iff_le_add.mpr ?_
    apply sub_le_iff_le_add'.mp
    refine le_ciInf fun h => sub_le_iff_le_add'.mpr ?_
    refine (bound x z (g * h)).trans ?_
    rw [mul_smul, ← iso g y (h • z)]
    exact dist_triangle _ _ _
  let q := Quotient.mk (MulAction.orbitRel Γ M)
  have zero (x : M) : D (q x).out x = 0 := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q x))))
    apply le_antisymm _ (nn _ _)
    exact (bound _ _ g).trans (by rw [hg, dist_self])
  let d := fun u v : MulAction.orbitRel.Quotient Γ M => D u.out v.out
  have mk (x y : M) : d (q x) (q y) = D x y := by
    change D (q x).out (q y).out = D x y
    have hx := zero x
    have hy := zero y
    have hx' := sym x (q x).out
    have hy' := sym y (q y).out
    linarith only [hx, hy, hx', hy', tri (q x).out x (q y).out,
      tri x y (q y).out, tri x (q x).out y, tri (q x).out (q y).out y]
  refine ⟨d, fun u => le_antisymm ((basic u.out u.out).trans (dist_self _).le)
    (nn _ _), fun _ _ => nn _ _, fun _ _ => sym _ _, fun _ _ _ => tri _ _ _,
    mk, ?_⟩
  intro x
  obtain ⟨r, hr, gap⟩ := sep x
  refine ⟨r / 4, by linarith, ?_, ?_⟩
  · intro y hy z hz
    rw [mk]
    apply le_antisymm (basic y z)
    refine le_ciInf fun g => ?_
    by_cases h : g = 1
    · simp [h]
    rw [Metric.mem_ball] at hy hz
    linarith only [hy, hz, gap g h, dist_triangle y x z, dist_comm x z,
      dist_triangle (g • x) (g • z) x, iso g x z, dist_triangle (g • z) y x,
      dist_comm y (g • z)]
  · intro w
    constructor
    · intro hw
      obtain ⟨z, rfl⟩ := Quotient.exists_rep w
      rw [mk] at hw
      have ex : ∃ g : Γ, dist x (g • z) < r / 4 := by
        by_contra! h
        exact hw.not_ge (le_ciInf h)
      obtain ⟨g, hg⟩ := ex
      refine ⟨g • z, Metric.mem_ball.mpr (by rwa [dist_comm]), Quotient.sound ?_⟩
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    · rintro ⟨y, hy, rfl⟩
      rw [mk]
      exact (basic x y).trans_lt (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
