import OMAStatements.S_mo_319532
import Mathlib

namespace OMA.Helper319532
open OMA.S_mo_319532

theorem mz {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom' A B) :
    f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  simpa using h

theorem ms {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom' A B) (x y : A) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  have h := f.map_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem keyEq (a : ℤ) (b : ZMod 2) : 2 * a = 0 ↔ ∃ f : ZMod 2, ((0 : ℤ), f) = (a, b) := by
  constructor
  · intro h
    have : a = 0 := by omega
    exact ⟨b, by simp [this]⟩
  · rintro ⟨f, hf⟩
    have := congrArg Prod.fst hf
    simp at this
    omega

def exD : PrequantDiagram (ℤ × ZMod 2) ℤ ℤ (ℤ × ZMod 2) (ZMod 2) Unit where
  realMap := ⟨fun c => 2 * c.1, by intro x y; simp [mul_add]⟩
  deRham := ⟨id, fun _ _ => rfl⟩
  curv := ⟨fun c => 2 * c.1, by intro x y; simp [mul_add]⟩
  c1 := ⟨id, fun _ _ => rfl⟩
  inclFlat := ⟨fun b => ((0 : ℤ), b), by intro x y; ext <;> simp⟩
  bockstein := ⟨fun b => ((0 : ℤ), b), by intro x y; ext <;> simp⟩
  inclTorus := ⟨fun _ => 0, by intro x y; simp⟩
  chern_weil := fun _ => rfl
  weil_kostant := by
    intro ω c h
    exact ⟨c, h.symm, rfl⟩
  c1_inclFlat := fun _ => rfl
  inclFlat_inj := fun _ _ h => congrArg Prod.snd h
  exact_flat_curv := by
    rintro ⟨a, b⟩
    exact keyEq a b
  inclTorus_inj := fun _ _ _ => rfl
  exact_torus_bock := by
    intro f
    constructor
    · intro h
      exact ⟨(), (congrArg Prod.snd h).symm⟩
    · rintro ⟨t, rfl⟩
      rfl
  exact_bock_real := by
    rintro ⟨a, b⟩
    exact keyEq a b

end OMA.Helper319532

open OMA.Helper319532 in
theorem OMA.solution : type_of% @OMA.S_mo_319532.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D ω
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨D.c1.toFun x, by rw [← D.chern_weil, hx]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, -⟩ := D.weil_kostant ω c hc.symm
      exact ⟨x, hx⟩
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D
    refine ⟨?_, ?_⟩
    · constructor
      · intro hinj f
        apply hinj
        rw [mz]
        exact (D.exact_bock_real _).2 ⟨f, rfl⟩
      · intro hb c₁ c₂ h
        have h0 : D.realMap.toFun (c₁ - c₂) = 0 := by rw [ms, h, sub_self]
        obtain ⟨f, hf⟩ := (D.exact_bock_real _).1 h0
        rw [hb f] at hf
        exact (sub_eq_zero.mp hf.symm)
    · intro x₀ c
      constructor
      · rintro ⟨x, hx, hc⟩
        rw [← hx, D.chern_weil, hc]
      · intro h
        obtain ⟨x, hx, hc⟩ := D.weil_kostant _ c h.symm
        exact ⟨x, hx, hc⟩
  · intro H2Z H2R Ω2cl Hhat2 Flat GaugeTorus _ _ _ _ _ _ D x₀
    have curvF : ∀ f, D.curv.toFun (D.inclFlat.toFun f) = 0 :=
      fun f => (D.exact_flat_curv _).2 ⟨f, rfl⟩
    have hB : ∀ x : Hhat2, D.curv.toFun x = D.curv.toFun x₀ ↔
        ∃ f : Flat, x = x₀ + D.inclFlat.toFun f := by
      intro x
      constructor
      · intro h
        have h0 : D.curv.toFun (x - x₀) = 0 := by rw [ms, h, sub_self]
        obtain ⟨f, hf⟩ := (D.exact_flat_curv _).1 h0
        exact ⟨f, by rw [hf]; abel⟩
      · rintro ⟨f, rfl⟩
        rw [D.curv.map_add, curvF, add_zero]
    refine ⟨?_, hB, ?_, ?_⟩
    · intro f₁ f₂ h
      exact D.inclFlat_inj _ _ (add_left_cancel h)
    · intro t₁ t₂ h
      exact D.inclTorus_inj _ _ (D.inclFlat_inj _ _ (add_left_cancel h))
    · intro x
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨f, rfl⟩ := (hB x).1 h1
        rw [D.c1.map_add, D.c1_inclFlat] at h2
        have hb : D.bockstein.toFun f = 0 := by
          have := congrArg (fun z => z - D.c1.toFun x₀) h2
          simpa using this
        obtain ⟨t, rfl⟩ := (D.exact_torus_bock f).1 hb
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨(hB _).2 ⟨_, rfl⟩, ?_⟩
        rw [D.c1.map_add, D.c1_inclFlat, (D.exact_torus_bock _).2 ⟨t, rfl⟩, add_zero]
  · refine ⟨ℤ × ZMod 2, ℤ, ℤ, ℤ × ZMod 2, ZMod 2, Unit, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, exD, 1, 0,
      ((0 : ℤ), 0), ((0 : ℤ), 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := h ((0 : ℤ), 0) ((0 : ℤ), 1) rfl
      have h2 := congrArg Prod.snd this
      exact absurd h2 (by decide)
    · rintro ⟨x, hx⟩
      have : 2 * x.1 = 1 := hx
      omega
    · rfl
    · rfl
    · intro h
      exact absurd (congrArg Prod.snd h) (by decide)
    · intro h
      exact absurd (congrArg Prod.snd h) (by decide)
