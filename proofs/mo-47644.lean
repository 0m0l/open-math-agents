import OMAStatements.S_mo_47644

/-! Zero forces the raw enrichment order to collapse. On rays use an order with a least element and compose two nonidentity values to that least element. -/
open OMA.S_mo_47644
open scoped InnerProductSpace
namespace EnrichmentExample
private abbrev flatOrder : PartialOrder ℂ where
  le x y := x = 0 ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans := by rintro a b c (h|rfl) h' <;> first | exact Or.inl h | exact h'
  le_antisymm := by rintro a b (ha|ha) (hb|hb) <;> grind
private noncomputable def op (a b : ℂ) : ℂ := if a = 1 then b else if b = 1 then a else 0
private noncomputable def base : ComplexBase where
  order := flatOrder
  tensor := op
  unit := 1
  assoc := by
    intro a b c
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hc : c = 1 <;> simp_all [op]
  unit_left := by simp [op]
  unit_right := by intro a; by_cases ha : a = 1 <;> simp [op,ha]
  mono := by
    intro a b c d hab hcd
    change a = 0 ∨ a = b at hab
    change c = 0 ∨ c = d at hcd
    change op a c = 0 ∨ op a c = op b d
    rcases hab with rfl|rfl
    · left; by_cases h : c = 1 <;> simp [op,h]
    rcases hcd with rfl|rfl
    · left; by_cases h : a = 1 <;> simp [op,h]
    · exact Or.inr rfl

private lemma rayOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : Projectivization ℂ H) : rayHom x y = 1 ↔ x = y := by
  
  constructor
  · intro h
    have h' : ‖⟪x.rep, y.rep⟫_ℂ‖ / (‖x.rep‖ * ‖y.rep‖) = (1:ℝ) := by
      unfold rayHom at h
      exact_mod_cast h
    obtain ⟨r,_,he⟩ := (norm_inner_eq_norm_iff x.rep_nonzero y.rep_nonzero).mp (eq_of_div_eq_one h')
    apply Eq.symm
    conv_lhs => rw [← y.mk_rep]
    conv_rhs => rw [← x.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨r,he.symm⟩
  · rintro rfl
    unfold rayHom
    simp [inner_self_eq_norm_sq_to_K, sq, x.rep_nonzero]

end EnrichmentExample
open EnrichmentExample

theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  constructor
  · rintro ⟨C,hi,hc⟩
    have hu : C.order.le C.unit 0 := by simpa using hi 0
    have h0 : C.order.le 0 (C.tensor 0 0) := by
      simpa only [C.unit_left] using C.mono C.unit 0 0 0 hu (C.order.le_refl 0)
    have bot (a : ℂ) : C.order.le 0 a := C.order.le_trans _ _ _ h0 (by
      simpa [RCLike.inner_apply] using hc 1 0 a)
    have eu := C.order.le_antisymm _ _ hu (bot C.unit)
    have h : C.order.le 1 0 := by
      have ht : C.order.le (C.tensor 0 1) 0 := by simpa [RCLike.inner_apply] using hc 0 1 1
      rwa [show C.tensor 0 1 = 1 by simpa only [eu] using C.unit_left 1] at ht
    exact one_ne_zero (C.order.le_antisymm _ _ h (bot 1))
  · refine ⟨base, ?_⟩
    intro H _ _ _
    constructor
    · intro x; exact Or.inr ((rayOne x x).mpr rfl).symm
    · intro x y z
      change op (rayHom x y) (rayHom y z) = 0 ∨ op (rayHom x y) (rayHom y z) = rayHom x z
      by_cases hxy : rayHom x y = 1
      · obtain rfl := (rayOne x y).mp hxy; simp [op, hxy]
      by_cases hyz : rayHom y z = 1
      · obtain rfl := (rayOne y z).mp hyz
        simp [op,hxy,hyz]
      · simp [op,hxy,hyz]
