import OMAStatements.S_mo_376294
open OMA.S_mo_376294

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f br hf hp hs hfour
  let t (m : M) (l : L) : L := br m (f l) * l
  have teq (m : M) (l : L) : f (t m l) = m * f l * m⁻¹ := by
    change f (br m (f l) * l) = _
    rw [map_mul, hf]
    group
  have tpeif (l k : L) : t (f l) k = l * k * l⁻¹ := by
    change br (f l) (f k) * k = _
    rw [hp]
    group
  have bcomp (m n z : M) :
      br (m * n) z = br m (n * z * n⁻¹) * br n z := by
    have h₁ : n * (n⁻¹ * m * n) = m * n := by group
    have h₂ : n * (n⁻¹ * m * n) * n⁻¹ = m := by group
    have h := hfour n (n⁻¹ * m * n) z
    rw [h₂, h₁] at h
    exact h
  have tcomp (m n : M) (l : L) : t (m * n) l = t m (t n l) := by
    change br (m * n) (f l) * l = br m (f (t n l)) * (br n (f l) * l)
    rw [teq, bcomp, mul_assoc]
  have bone (z : M) : br 1 z = 1 := by
    have h : br 1 z = br 1 z * br 1 z := by
      simpa only [one_mul, inv_one, mul_one] using hfour 1 1 z
    exact mul_left_cancel (show br 1 z * br 1 z = br 1 z * 1 by
      simpa only [mul_one] using h.symm)
  have tone (l : L) : t 1 l = l := by
    change br 1 (f l) * l = l
    rw [bone, one_mul]
  have bsecond (m x y : M) :
      br m (x * y) = br m x * br (x * m * x⁻¹) (x * y * x⁻¹) := by
    rw [hs (x * y) m, hfour x y m, mul_inv_rev, ← hs x m,
      ← hs (x * y * x⁻¹) (x * m * x⁻¹)]
  have tmul (m : M) (l k : L) : t m (l * k) = t m l * t m k := by
    let x := f l
    have hc : (x * m * x⁻¹) * x = x * m := by group
    have hconj : t (x * m * x⁻¹) (t x k) = t x (t m k) := by
      rw [← tcomp, ← tcomp, hc]
    have hb : br (x * m * x⁻¹) (x * f k * x⁻¹) * (l * k) = l * t m k := by
      calc
        _ = t (x * m * x⁻¹) (t x k) * l := by
          change _ = (br (x * m * x⁻¹) (f (t x k)) * t x k) * l
          rw [teq x k, tpeif l k]
          group
        _ = _ := by
          rw [hconj, tpeif l (t m k)]
          group
    change br m (f (l * k)) * (l * k) = (br m (f l) * l) * t m k
    rw [map_mul, bsecond]
    change (br m x * br (x * m * x⁻¹) (x * f k * x⁻¹)) * (l * k) =
      (br m x * l) * t m k
    rw [mul_assoc, hb, ← mul_assoc]
  let a (m : M) : MulAut L :=
    { toFun := t m
      invFun := t m⁻¹
      left_inv := fun l => by rw [← tcomp, inv_mul_cancel, tone]
      right_inv := fun l => by rw [← tcomp, mul_inv_cancel, tone]
      map_mul' := tmul m }
  let φ : M →* MulAut L :=
    { toFun := a
      map_one' := by
        apply MulEquiv.ext
        intro l
        exact tone l
      map_mul' := by
        intro m n
        apply MulEquiv.ext
        intro l
        exact tcomp m n l }
  exact ⟨φ, fun _ _ => rfl, teq, tpeif⟩
