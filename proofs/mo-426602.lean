import OMAStatements.S_mo_426602

open OMA.S_mo_426602
open scoped ENNReal
open Set

namespace OMA.P_mo_426602

theorem endpoints (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞)
    (hc : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ a, m u a = a) (hr : ∀ a, m a u = a) :
    u = 0 ∨ u = ∞ := by
  by_contra! h
  have h0 : 0 < u := bot_lt_iff_ne_bot.mpr h.1
  have ht : u < ∞ := lt_top_iff_ne_top.mpr h.2
  have cL (x : ℝ≥0∞) : Continuous (m x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have cR (x : ℝ≥0∞) : Continuous (fun y => m y x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  let U : Set ℝ≥0∞ := {x | ∃ y, m x y = u ∧ m y x = u}
  let V : Set ℝ≥0∞ :=
    {x | m x 0 < u} ∩ {x | u < m x ∞} ∩
      {x | m 0 x < u} ∩ {x | u < m ∞ x}
  have hV : IsOpen V :=
    (((isOpen_lt (cR 0) continuous_const).inter
      (isOpen_lt continuous_const (cR ∞))).inter
      (isOpen_lt (cL 0) continuous_const)).inter
      (isOpen_lt continuous_const (cL ∞))
  have huV : u ∈ V := by
    simp [V, hl, hr, h0, ht]
  have hVU : V ⊆ U := by
    intro x hx
    change ((m x 0 < u ∧ u < m x ∞) ∧ m 0 x < u) ∧ u < m ∞ x at hx
    obtain ⟨r, hxr⟩ := intermediate_value_univ 0 ∞ (cL x)
      (show u ∈ Icc (m x 0) (m x ∞) from ⟨hx.1.1.1.le, hx.1.1.2.le⟩)
    obtain ⟨l, hlx⟩ := intermediate_value_univ 0 ∞ (cR x)
      (show u ∈ Icc (m 0 x) (m ∞ x) from ⟨hx.1.2.le, hx.2.le⟩)
    change m l x = u at hlx
    have hlr : l = r := by
      calc
        l = m l u := (hr l).symm
        _ = m l (m x r) := by rw [hxr]
        _ = m (m l x) r := (ha l x r).symm
        _ = r := by rw [hlx, hl]
    exact ⟨r, hxr, hlr ▸ hlx⟩
  have hUclosed : IsClosed U := by
    have he : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | m p.1 p.2 = u ∧ m p.2 p.1 = u} :=
      (isClosed_eq hc continuous_const).inter
        (isClosed_eq (hc.comp continuous_swap) continuous_const)
    have heq : U = Prod.fst '' {p : ℝ≥0∞ × ℝ≥0∞ | m p.1 p.2 = u ∧ m p.2 p.1 = u} := by
      ext x
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨(x,y), hy, rfl⟩
      · rintro ⟨⟨a,b⟩, hab, rfl⟩
        exact ⟨b, hab⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ he
  have hUopen : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨y, hxy, hyx⟩ := hx
    refine ⟨(m y) ⁻¹' V, ?_, hV.preimage (cL y), ?_⟩
    · intro z hz
      obtain ⟨w, hyzw, hwyz⟩ := hVU hz
      have hz' : m x (m y z) = z := by rw [← ha, hxy, hl]
      refine ⟨m w y, ?_, ?_⟩
      · calc
          m z (m w y) = m (m x (m y z)) (m w y) := by rw [hz']
          _ = m x (m (m y z) (m w y)) := ha _ _ _
          _ = m x (m (m (m y z) w) y) := by rw [ha (m y z) w y]
          _ = u := by rw [hyzw, hl, hxy]
      · rw [ha, hwyz]
    · change m y x ∈ V
      rw [hyx]
      exact huV
  have hall : U = univ := IsClopen.eq_univ ⟨hUclosed, hUopen⟩ ⟨u, u, hl u, hr u⟩
  have hz : (0 : ℝ≥0∞) ∈ U := hall.symm ▸ mem_univ _
  obtain ⟨y, hzy, hyz⟩ := hz
  have hinj : Function.Injective (m 0) := by
    intro a b hab
    have he := congrArg (m y) hab
    simpa only [← ha, hyz, hl] using he
  rcases (cL 0).strictMono_of_inj_boundedOrder' hinj with hm | hm
  · have hh := hm h0
    rw [hr] at hh
    exact (not_lt_of_ge bot_le) hh
  · have hh := hm ht
    rw [hr] at hh
    exact (not_lt_of_ge bot_le) hh

def intervalOp (x y : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) + y - 2 * x * y, by
    have hx := x.property
    have hy := y.property
    change 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 at hx
    change 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 at hy
    constructor
    · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2),
        mul_nonneg (sub_nonneg.mpr hx.2) hy.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
        mul_nonneg hx.1 hy.1]⟩

theorem exampleOp :
    ∃ m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
      Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) ∧
      (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a b, m a b = m b a) ∧
      (∀ a, m 0 a = a) ∧ m ∞ ∞ = 0 ∧ (∀ a, m 1 a = 1) := by
  let e := ENNReal.orderIsoUnitIntervalBirational
  have ce : Continuous e := e.toHomeomorph.continuous
  have cs : Continuous e.symm := e.toHomeomorph.symm.continuous
  have h0 : (e 0 : ℝ) = 0 := by simp [e]
  have ht : (e ∞ : ℝ) = 1 := by simp [e]
  have h1 : (e 1 : ℝ) = 1 / 2 := by norm_num [e, ENNReal.toReal_inv]
  let m := fun a b => e.symm (intervalOp (e a) (e b))
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply cs.comp
    apply Continuous.subtype_mk
    change Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ =>
      ((e p.1 : ℝ) + e p.2 - 2 * (e p.1 : ℝ) * e p.2))
    fun_prop
  · intro a b c
    apply e.injective
    simp only [m, e.apply_symm_apply]
    apply Subtype.ext
    change ((e a : ℝ) + e b - 2 * (e a : ℝ) * e b) + e c -
      2 * ((e a : ℝ) + e b - 2 * (e a : ℝ) * e b) * e c =
      (e a : ℝ) + ((e b : ℝ) + e c - 2 * (e b : ℝ) * e c) -
      2 * (e a : ℝ) * ((e b : ℝ) + e c - 2 * (e b : ℝ) * e c)
    ring
  · intro a b
    apply e.injective
    simp only [m, e.apply_symm_apply]
    apply Subtype.ext
    change (e a : ℝ) + e b - 2 * (e a : ℝ) * e b =
      (e b : ℝ) + e a - 2 * (e b : ℝ) * e a
    ring
  · intro a
    apply e.injective
    simp only [m, e.apply_symm_apply]
    apply Subtype.ext
    change (e 0 : ℝ) + e a - 2 * (e 0 : ℝ) * e a = e a
    rw [h0]
    ring
  · apply e.injective
    simp only [m, e.apply_symm_apply]
    apply Subtype.ext
    change (e ∞ : ℝ) + e ∞ - 2 * (e ∞ : ℝ) * e ∞ = e 0
    rw [ht, h0]
    norm_num
  · intro a
    apply e.injective
    simp only [m, e.apply_symm_apply]
    apply Subtype.ext
    change (e 1 : ℝ) + e a - 2 * (e 1 : ℝ) * e a = e 1
    rw [h1]
    ring

end OMA.P_mo_426602

theorem OMA.solution : type_of% @OMA.S_mo_426602.main :=
  ⟨OMA.P_mo_426602.endpoints, OMA.P_mo_426602.exampleOp⟩
