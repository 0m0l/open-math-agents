import OMAStatements.S_mo_425165
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_425165

namespace NullRotation

abbrev E := Fin 3 → ℝ

def T (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := ![x 0 - 2 * t * x 1 - 2 * t ^ 2 * x 2, x 1 + 2 * t * x 2, x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring

def line : Submodule ℝ E where
  carrier := {x | x 1 = 0 ∧ x 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  smul_mem' := by
    rintro c x ⟨a,b⟩
    simp [a,b]

def D (x : E) : E := T 1 x - x

lemma full (W : Submodule ℝ E) (hd : ∀ x ∈ W, D x ∈ W)
    (x : E) (hx : x ∈ W) (h : x 2 ≠ 0) : W = ⊤ := by
  have a : D x 2 = 0 := by simp [D,T]
  have b : D x 1 ≠ 0 := by simp [D,T,h]
  have c : D (D x) 0 ≠ 0 := by
    change T 1 (D x) 0 - D x 0 ≠ 0
    simp [T,a,b]
  have d : D (D x) 1 = 0 := by
    change T 1 (D x) 1 - D x 1 = 0
    simp [T,a]
  have e : D (D x) 2 = 0 := by simp [D,T]
  have h₁ : ∀ y : E, y 2 = 0 → y 1 = 0 → y ∈ W := by
    intro y hy hz
    have eq : (y 0 / D (D x) 0) • D (D x) = y := by
      funext i
      fin_cases i
      · exact div_mul_cancel₀ _ c
      · simp [d,hz]
      · simp [e,hy]
    exact eq ▸ W.smul_mem (y 0 / D (D x) 0) (hd _ (hd _ hx))
  have h₂ : ∀ y : E, y 2 = 0 → y ∈ W := by
    intro y hy
    apply (W.sub_mem_iff_left (W.smul_mem (y 1 / D x 1) (hd _ hx))).mp
    apply h₁
    · simp [a,hy]
    · simp [div_mul_cancel₀ _ b]
  apply Submodule.eq_top_iff'.mpr
  intro y
  apply (W.sub_mem_iff_left (W.smul_mem (y 2 / x 2) hx)).mp
  apply h₂
  simp [div_mul_cancel₀ _ h]

end NullRotation

open NullRotation

theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  constructor
  · intro V _ _ B pos W w hw orth
    by_contra hn
    exact (pos w hn).ne' (orth w hw)
  refine ⟨T, ?_, ⟨?_, ?_⟩, ⟨line, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t x y
    simp [lorentzForm,T]
    ring
  · ext x i
    fin_cases i <;> simp [T]
  · intro s t
    ext x i
    fin_cases i <;> simp [T] <;> ring
  · apply line.ne_bot_iff.mpr
    refine ⟨![1,0,0], ⟨rfl,rfl⟩, ?_⟩
    intro eq
    have h := congrFun eq 0
    simpa using h
  · intro eq
    have h : (![0,0,1] : E) ∈ line := eq.symm ▸ Submodule.mem_top
    have h' : (1 : ℝ) = 0 := h.2
    exact one_ne_zero h'
  · rintro t v ⟨a,b⟩
    change T t v 1 = 0 ∧ T t v 2 = 0
    simp [T,a,b]
  · rintro v ⟨a,b⟩
    simp [lorentzForm,a,b]
  · intro W inv nd hn
    have hd : ∀ x ∈ W, D x ∈ W := fun x hx => W.sub_mem (inv 1 x hx) hx
    by_cases h : ∃ x ∈ W, x 2 ≠ 0
    · obtain ⟨x,hx,h⟩ := h
      exact full W hd x hx h
    have hz : ∀ x ∈ W, x 2 = 0 := by
      intro x hx
      by_contra he
      exact h ⟨x,hx,he⟩
    exfalso
    apply hn
    apply W.eq_bot_iff.mpr
    intro x hx
    have he : D x = 0 := by
      apply nd _ (hd _ hx)
      intro y hy
      simp [lorentzForm,D,T,hz x hx,hz y hy]
    have hm := congrFun he 0
    simp [D,T,hz x hx] at hm
    apply nd _ hx
    intro y hy
    simp [lorentzForm,hz x hx,hz y hy,hm]
