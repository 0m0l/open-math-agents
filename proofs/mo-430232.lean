import OMAStatements.S_mo_430232
open OMA.S_mo_430232
open scoped BigOperators
namespace OMAAux_S_mo_430232

theorem main_aux : ∀ {α G : Type*} [Finite α] [Group G] (letter : α → G),
    Function.Surjective (evalWord letter) →
    (Language.IsRegular {w | evalWord letter w = 1} ↔ Finite G)  := by
  intro α G _ _ letter hsurj
  set ev := OMA.S_mo_430232.evalWord letter with hev
  have hmul : ∀ u v : List α, ev (u ++ v) = ev u * ev v := by
    intro u v
    simp [hev, OMA.S_mo_430232.evalWord]
  set L : Language α := {w | ev w = 1} with hL
  set φ : G → Language α := fun g => ({w | ev w = g⁻¹} : Set (List α)) with hφ
  have hq : L.leftQuotient = φ ∘ ev := by
    funext u
    ext v
    change ev (u ++ v) = 1 ↔ ev v = (ev u)⁻¹
    rw [hmul, mul_eq_one_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
  have hinj : Function.Injective φ := by
    intro g h hgh
    obtain ⟨w, hw⟩ := hsurj g⁻¹
    have h1 : w ∈ φ g := hw
    rw [hgh] at h1
    exact inv_injective (hw.symm.trans h1)
  rw [Language.isRegular_iff_finite_range_leftQuotient, hq, Function.Surjective.range_comp hsurj]
  constructor
  · intro h
    have := h.to_subtype
    exact Finite.of_injective (fun g => (⟨φ g, g, rfl⟩ : Set.range φ))
      fun a b hab => hinj (Subtype.ext_iff.1 hab)
  · intro h
    exact Set.finite_range φ
end OMAAux_S_mo_430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by exact @OMAAux_S_mo_430232.main_aux
