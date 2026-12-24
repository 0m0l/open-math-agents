import OMAStatements.S_mo_286796

open OMA.S_mo_286796

namespace OMA.P_mo_286796

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [DecidableEq F] [CharP F 3]

lemma three_eq : (3 : F) = 0 := by
  have := CharP.cast_eq_zero F 3
  exact_mod_cast this

lemma ha1 : (model F).toAffine.a₁ = 0 := rfl
lemma ha2 : (model F).toAffine.a₂ = 0 := rfl
lemma ha3 : (model F).toAffine.a₃ = 1 := rfl
lemma ha4 : (model F).toAffine.a₄ = 0 := rfl
lemma ha6 : (model F).toAffine.a₆ = -7 := rfl

lemma ns_iff (x y : F) :
    (model F).toAffine.Nonsingular x y ↔ (y - 1) ^ 2 = x ^ 3 ∧ y - 1 ≠ 0 := by
  rw [nonsingular_iff, equation_iff, ha1, ha2, ha3, ha4, ha6]
  have h3 := three_eq (F := F)
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨by linear_combination he + (-y - 2) * h3, fun h => ?_⟩
    rcases hn with hn | hn
    · apply hn; linear_combination (-x ^ 2) * h3
    · apply hn; linear_combination (-1 : F) * h + y * h3
  · rintro ⟨he, hn⟩
    refine ⟨by linear_combination he + (y + 2) * h3, Or.inr fun h => hn ?_⟩
    linear_combination (-1 : F) * h + y * h3

lemma pt (u : F) (hu : u ≠ 0) : (model F).toAffine.Nonsingular (1 / u ^ 2) (1 / u ^ 3 + 1) := by
  rw [ns_iff]
  refine ⟨?_, by simpa using hu⟩
  field_simp
  ring

lemma param {x y : F} (h : (model F).toAffine.Nonsingular x y) :
    ∃ u : F, u ≠ 0 ∧ x = 1 / u ^ 2 ∧ y = 1 / u ^ 3 + 1 := by
  rw [ns_iff] at h
  obtain ⟨he, hY⟩ := h
  have hx : x ≠ 0 := by
    rintro rfl
    apply hY
    have : (y - 1) ^ 2 = 0 := by rw [he]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  refine ⟨x / (y - 1), div_ne_zero hx hY, ?_, ?_⟩
  · rw [div_pow, one_div_div, he]
    field_simp
  · rw [div_pow, one_div_div, ← he]
    field_simp
    ring

lemma gval (u : F) (hu : u ≠ 0) : 1 / u ^ 2 / (1 / u ^ 3 + 1 - 1) = u := by
  field_simp
  ring

def g : (model F).toAffine.Point → F
  | .zero => 0
  | .some x y _ => x / (y - 1)

lemma g_some (x y : F) (h : (model F).toAffine.Nonsingular x y) :
    g (.some x y h) = x / (y - 1) := rfl

lemma g_zero : g (0 : (model F).toAffine.Point) = 0 := rfl

lemma g_add (P Q : (model F).toAffine.Point) : g (P + Q) = g P + g Q := by
  have h3 := three_eq (F := F)
  rcases P with _ | ⟨x1, y1, h1⟩
  · show g (0 + Q) = g 0 + g Q
    rw [zero_add, g_zero, zero_add]
  rcases Q with _ | ⟨x2, y2, h2⟩
  · show g (Point.some x1 y1 h1 + 0) = g (Point.some x1 y1 h1) + g 0
    rw [add_zero, g_zero, add_zero]
  by_cases hxy : x1 = x2 ∧ y1 = (model F).toAffine.negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, g_zero, g_some, g_some]
    obtain ⟨hx, hy⟩ := hxy
    simp only [negY, ha1, ha3] at hy
    have : y1 - 1 = -(y2 - 1) := by linear_combination hy - h3
    rw [this, hx, div_neg]
    ring
  rw [Point.add_some hxy, g_some, g_some, g_some]
  by_cases hx : x1 = x2
  · have hy : y1 ≠ (model F).toAffine.negY x2 y2 := fun h => hxy ⟨hx, h⟩
    have hyy : y1 = y2 := Y_eq_of_Y_ne h1.1 h2.1 hx hy
    subst hx hyy
    have hL : (model F).toAffine.slope x1 x1 y1 y1 = 0 := by
      rw [slope_of_Y_ne rfl hy, ha1, ha2, ha4, h3]
      simp
    rw [hL]
    simp only [addY, negY, negAddY, addX, ha1, ha2, ha3]
    rw [← add_div, ← neg_div_neg_eq]
    congr 1
    · ring
    · linear_combination h3
  · rw [slope_of_X_ne hx]
    obtain ⟨u1, hu1, rfl, rfl⟩ := param h1
    obtain ⟨u2, hu2, rfl, rfl⟩ := param h2
    rw [gval u1 hu1, gval u2 hu2]
    have hs : u1 + u2 ≠ 0 := by
      intro hs
      apply hx
      rw [show u2 = -u1 by linear_combination hs]
      ring
    have hd : 1 / u1 ^ 2 - 1 / u2 ^ 2 ≠ 0 := sub_ne_zero.mpr hx
    have hden : u1 * u2 * (u1 + u2) ≠ 0 := mul_ne_zero (mul_ne_zero hu1 hu2) hs
    have hL : (1 / u1 ^ 3 + 1 - (1 / u2 ^ 3 + 1)) / (1 / u1 ^ 2 - 1 / u2 ^ 2) =
        (u1 ^ 2 + u1 * u2 + u2 ^ 2) / (u1 * u2 * (u1 + u2)) := by
      rw [div_eq_div_iff hd hden]
      field_simp
      ring
    rw [hL]
    have hX : (model F).toAffine.addX (1 / u1 ^ 2) (1 / u2 ^ 2)
        ((u1 ^ 2 + u1 * u2 + u2 ^ 2) / (u1 * u2 * (u1 + u2))) = 1 / (u1 + u2) ^ 2 := by
      simp only [addX, ha1, ha2]
      field_simp
      ring
    have key : -((u1 ^ 2 + u1 * u2 + u2 ^ 2) / (u1 * u2 * (u1 + u2)) *
        (1 / (u1 + u2) ^ 2 - 1 / u1 ^ 2)) - 1 / u1 ^ 3 = 1 / (u1 + u2) ^ 3 := by
      field_simp
      ring
    have hY : (model F).toAffine.addY (1 / u1 ^ 2) (1 / u2 ^ 2) (1 / u1 ^ 3 + 1)
        ((u1 ^ 2 + u1 * u2 + u2 ^ 2) / (u1 * u2 * (u1 + u2))) = 1 / (u1 + u2) ^ 3 + 1 := by
      simp only [addY, negY, negAddY, ha1, ha3]
      rw [hX]
      linear_combination key - h3
    rw [hX, hY, gval _ hs]

def ghom : (model F).toAffine.Point →+ F := AddMonoidHom.mk' g g_add

lemma ghom_bij : Function.Bijective (ghom (F := F)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · exfalso
      obtain ⟨u, hu, rfl, rfl⟩ := param h
      change g (Point.some _ _ h) = 0 at hP
      rw [g_some, gval u hu] at hP
      exact hu hP
  · intro t
    by_cases ht : t = 0
    · exact ⟨0, by rw [ht]; rfl⟩
    · refine ⟨Point.some _ _ (pt t ht), ?_⟩
      change g (Point.some _ _ (pt t ht)) = t
      rw [g_some, gval t ht]

end OMA.P_mo_286796

theorem OMA.solution : type_of% @OMA.S_mo_286796.main := by
  refine ⟨?_, ?_⟩
  · rw [show Nat.gcd 3 27 = 3 by norm_num]
    exact Nat.prime_three.prime.squarefree
  · intro F _ _ _
    let e := AddEquiv.ofBijective (OMA.P_mo_286796.ghom (F := F)) OMA.P_mo_286796.ghom_bij
    refine ⟨⟨e⟩, fun P => ?_⟩
    apply e.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul]
    have h3 := OMA.P_mo_286796.three_eq (F := F)
    simp [h3]
