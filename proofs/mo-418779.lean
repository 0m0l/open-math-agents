import OMAStatements.S_mo_418779
import Mathlib

namespace OMA.S_mo_418779.Aux

open CategoryTheory OMA.S_mo_418779

/-- Two objects, only identities. -/
def AObj : Type := Fin 2

instance : DecidableEq AObj := inferInstanceAs (DecidableEq (Fin 2))

instance : Category.{0} AObj where
  Hom x y := PLift ((x : Fin 2) = (y : Fin 2))
  id x := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance : Groupoid.{0} AObj where
  inv f := ⟨f.down.symm⟩

/-- One object, morphisms the group of order two. -/
def BObj : Type := Unit

instance : Category.{0} BObj where
  Hom _ _ := Fin 2
  id _ := (0 : Fin 2)
  comp f g := (f : Fin 2) + (g : Fin 2)
  id_comp := by intro X Y f; change (0 : Fin 2) + f = f; revert f; decide
  comp_id := by intro X Y f; change f + (0 : Fin 2) = f; revert f; decide
  assoc := by
    intro W X Y Z f g h
    change ((f : Fin 2) + g) + h = f + (g + h)
    revert f g h; decide

instance : Groupoid.{0} BObj where
  inv f := (f : Fin 2)
  inv_comp := fun {X Y} f => (by decide : ∀ a : Fin 2, a + a = 0) f
  comp_inv := fun {X Y} f => (by decide : ∀ a : Fin 2, a + a = 0) f

def arrA : Fin 2 ≃ ArrowIndex AObj where
  toFun i := ⟨(i : AObj), (i : AObj), ⟨rfl⟩⟩
  invFun e := (e.1 : Fin 2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, y, ⟨h⟩⟩
    have h' : x = y := h
    subst h'
    rfl

def arrB : Fin 2 ≃ ArrowIndex BObj where
  toFun i := ⟨(), (), (i : Fin 2)⟩
  invFun e := (e.2.2 : Fin 2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, y, f⟩
    rfl

def GA : TwoArrowGroupoid := ⟨AObj, arrA⟩
def GB : TwoArrowGroupoid := ⟨BObj, arrB⟩

def a0 : AObj := (0 : Fin 2)
def a1 : AObj := (1 : Fin 2)

lemma neA (i j : Fin 2) (hij : i ≠ j) : ¬ ((GA.arrows i).1 = (GA.arrows j).1) :=
  fun h => hij (h : (i : Fin 2) = j)

lemma regA (f : Fin 2 → ℂ) : regular GA f = !![f 0, 0; 0, f 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [regular] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | exact absurd h (neA _ _ (by decide))

lemma regB (f : Fin 2 → ℂ) : regular GB f = !![f 0, f 1; f 1, f 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [regular] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h

end OMA.S_mo_418779.Aux

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_418779.main := by
  open OMA.S_mo_418779 OMA.S_mo_418779.Aux CategoryTheory in
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hsdef
  have hs : s * s = 1 / 2 := by
    have : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hsdef, ← Complex.ofReal_mul, this]; push_cast; ring
  have hstar : (starRingEnd ℂ) s = s := by
    rw [hsdef]; simp
  refine ⟨GA, GB, ?_, !![s, s; s, -s], ?_, ?_⟩
  · rintro ⟨e⟩
    have e' : AObj ≌ BObj := e
    obtain ⟨g, _⟩ := e'.functor.map_surjective (X := a0) (Y := a1)
      (show e'.functor.obj a0 ⟶ e'.functor.obj a1 from (0 : Fin 2))
    exact absurd g.down (by decide)
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hstar] <;>
      linear_combination 2 * hs
  · ext N
    constructor
    · rintro ⟨M, ⟨f, rfl⟩, rfl⟩
      refine ⟨![(f 0 + f 1) / 2, (f 0 - f 1) / 2], ?_⟩
      rw [regB, regA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hstar]
      · linear_combination (-(f 0 + f 1)) * hs
      · linear_combination (-(f 0 - f 1)) * hs
      · linear_combination (-(f 0 - f 1)) * hs
      · linear_combination (-(f 0 + f 1)) * hs
    · rintro ⟨g, rfl⟩
      refine ⟨regular GA ![g 0 + g 1, g 0 - g 1], ⟨_, rfl⟩, ?_⟩
      rw [regB, regA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hstar]
      · linear_combination (2 * g 0) * hs
      · linear_combination (2 * g 1) * hs
      · linear_combination (2 * g 1) * hs
      · linear_combination (2 * g 0) * hs
