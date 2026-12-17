import OMAStatements.S_mo_422022

open OMA.S_mo_422022

theorem OMA.solution : type_of% @OMA.S_mo_422022.main := by
  constructor
  · intro A _ a a' b hb
    funext x y
    simp only [Pairing, hb]
    rw [mul_comm y x, mul_comm (b y) (b x)]
    exact mul_div_mul_right_eq_div _ _ _
  · intro G A V _ _ _ _ _ _ _ π hπ ι hi hs hc ρ hSchur T a ha hT hmul g h R hR hRm z
    have tleft (u : π.ker) (v : G) : T ((u : G) * v) = ρ u * T v := by
      have hu : π (u : G) = 1 := u.property
      simpa [hu, (ha.1 (π v)).1, hT] using (hmul (u : G) v).symm
    have tright (v : G) (u : π.ker) : T (v * (u : G)) = T v * ρ u := by
      have hu : π (u : G) = 1 := u.property
      simpa [hu, (ha.1 (π v)).2, hT] using (hmul v (u : G)).symm
    have hm (u : π.ker) : π (u : G) ∈ Subgroup.zpowers (π g) := by
      have hu : π (u : G) = 1 := u.property
      rw [hu]
      exact Subgroup.one_mem _
    have gm : π g ∈ Subgroup.zpowers (π g) := Subgroup.mem_zpowers _
    have rleft (u : π.ker) : R ((u : G) * g) = ρ u * R g := by
      rw [hRm _ _ (hm u) gm, hR]
    have rright (u : π.ker) : R (g * (u : G)) = R g * ρ u := by
      rw [hRm _ _ gm (hm u), hR]
    have Hcomm : ∀ u : π.ker, Commute ((T g)⁻¹ * R g) (ρ u) := by
      intro u
      let v : π.ker := ⟨g * (u : G) * g⁻¹, by
        change π (g * (u : G) * g⁻¹) = 1
        have hu : π (u : G) = 1 := u.property
        simp [hu]⟩
      have huv : g * (u : G) = (v : G) * g := by
        change g * (u : G) = g * (u : G) * g⁻¹ * g
        group
      have ht : T g * ρ u = ρ v * T g := by
        rw [← tright, huv, tleft]
      have hr : R g * ρ u = ρ v * R g := by
        rw [← rright, huv, rleft]
      have ht' : (T g)⁻¹ * ρ v = ρ u * (T g)⁻¹ := by
        apply (mul_left_cancel (a := T g))
        rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, ht]
        simp [mul_assoc]
      show (T g)⁻¹ * R g * ρ u = ρ u * ((T g)⁻¹ * R g)
      rw [mul_assoc, hr, ← mul_assoc, ht', mul_assoc]
    obtain ⟨d, hd⟩ := hSchur _ Hcomm
    have rd : R g = T g * ι d := inv_mul_eq_iff_eq_mul.mp hd
    let c : G := h * g * h⁻¹
    have pc : π c = π g := by
      dsimp [c]
      simp [mul_comm, mul_left_comm]
    let k : π.ker := ⟨c * g⁻¹, by
      change π (c * g⁻¹) = 1
      simp [pc]⟩
    have kg : (k : G) * g = c := by
      change c * g⁻¹ * g = c
      group
    have rc : R c = T c * ι d := by
      rw [← kg, rleft, tleft, rd, mul_assoc]
    have ch : c * h = h * g := by
      dsimp [c]
      group
    have hct : T c * T h = ι (Pairing a (π g) (π h)) * (T h * T g) := by
      rw [hmul c h, pc, ch, hmul h g, ← mul_assoc, ← map_mul]
      simp [Pairing]
    have hconj : (T h)⁻¹ * R c * T h = ι (Pairing a (π g) (π h)) * R g := by
      have hct' : (T h)⁻¹ * T c * T h = ι (Pairing a (π g) (π h)) * T g := by
        rw [mul_assoc, hct, ← mul_assoc, ← (hc _ (T h)⁻¹).eq, mul_assoc, inv_mul_cancel_left]
      calc
        (T h)⁻¹ * R c * T h = ((T h)⁻¹ * T c * T h) * ι d := by
          rw [rc]
          simp only [mul_assoc]
          rw [(hc d (T h)).eq]
        _ = ι (Pairing a (π g) (π h)) * R g := by rw [hct', rd, mul_assoc]
    change ((T h)⁻¹ * R c * T h = ι z * R g) ↔ _
    rw [hconj]
    constructor
    · intro hz
      exact (hi (mul_right_cancel hz)).symm
    · intro hz
      rw [hz]
