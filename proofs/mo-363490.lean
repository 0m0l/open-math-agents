import OMAStatements.S_mo_363490
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

open OMA.S_mo_363490

namespace OMA.P_mo_363490

open LinearMap

variable {R V U : Type} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

theorem bilin_ext {f g : V →ₗ[R] U →ₗ[R] R}
    (h : ∀ x y, f x y = g x y) : f = g :=
  LinearMap.ext fun x => LinearMap.ext (h x)

theorem alt_ext {f g : altBilin R V}
    (h : ∀ x y, f.1 x y = g.1 x y) : f = g :=
  Subtype.ext (bilin_ext h)

theorem skew (f : altBilin R V) (x y : V) : f.1 y x = -f.1 x y := by
  have h := f.2 (x + y)
  simp only [map_add, add_apply, f.2 x, f.2 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def split (f : altBilin R (V × U)) :
    altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U :=
  (⟨f.1.compl₁₂ (inl R V U) (inl R V U), fun x => f.2 (x, 0)⟩,
   f.1.compl₁₂ (inl R V U) (inr R V U),
   ⟨f.1.compl₁₂ (inr R V U) (inr R V U), fun x => f.2 (0, x)⟩)

def join (t : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U) :
    altBilin R (V × U) :=
  ⟨t.1.1.compl₁₂ (fst R V U) (fst R V U) +
   t.2.1.compl₁₂ (fst R V U) (snd R V U) -
   t.2.1.flip.compl₁₂ (snd R V U) (fst R V U) +
   t.2.2.1.compl₁₂ (snd R V U) (snd R V U), by
     intro x
     change t.1.1 x.1 x.1 + t.2.1 x.1 x.2 - t.2.1 x.1 x.2 + t.2.2.1 x.2 x.2 = 0
     rw [t.1.2 x.1, t.2.2.2 x.2, zero_add, sub_self, add_zero]⟩

theorem join_split (f : altBilin R (V × U)) : join (split f) = f := by
  apply alt_ext
  intro x y
  change f.1 (x.1, 0) (y.1, 0) + f.1 (x.1, 0) (0, y.2) -
    f.1 (y.1, 0) (0, x.2) + f.1 (0, x.2) (0, y.2) = f.1 x y
  have hx : (x.1, (0 : U)) + ((0 : V), x.2) = x := by simp
  have hy : (y.1, (0 : U)) + ((0 : V), y.2) = y := by simp
  conv_rhs => rw [← hx, ← hy]
  simp only [map_add, add_apply, skew f (y.1, 0) (0, x.2)]
  abel

theorem split_join (t : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U) :
    split (join t) = t := by
  apply Prod.ext
  · apply alt_ext
    intro x y
    change t.1.1 x y + t.2.1 x 0 - t.2.1 y 0 + t.2.2.1 0 0 = t.1.1 x y
    simp
  · apply Prod.ext
    · apply bilin_ext
      intro x y
      change t.1.1 x 0 + t.2.1 x y - t.2.1 0 0 + t.2.2.1 0 y = t.2.1 x y
      simp
    · apply alt_ext
      intro x y
      change t.1.1 0 0 + t.2.1 0 y - t.2.1 0 x + t.2.2.1 x y = t.2.2.1 x y
      simp

def equiv : altBilin R (V × U) ≃ₗ[R]
    altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U where
  toFun := split
  invFun := join
  left_inv := join_split
  right_inv := split_join
  map_add' _ _ := Prod.ext (alt_ext fun _ _ => rfl)
    (Prod.ext (bilin_ext fun _ _ => rfl) (alt_ext fun _ _ => rfl))
  map_smul' _ _ := Prod.ext (alt_ext fun _ _ => rfl)
    (Prod.ext (bilin_ext fun _ _ => rfl) (alt_ext fun _ _ => rfl))

end OMA.P_mo_363490

open OMA.P_mo_363490

theorem OMA.solution : type_of% @OMA.S_mo_363490.main := by
  intro R _ V _ _ U _ _ H ρV ρU
  refine ⟨equiv, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro h ω
  apply Prod.ext
  · apply alt_ext
    intro x y
    change ω.1 (ρV h x, ρU h 0) (ρV h y, ρU h 0) =
      ω.1 (ρV h x, 0) (ρV h y, 0)
    rw [map_zero]
  · apply Prod.ext
    · apply bilin_ext
      intro x y
      change ω.1 (ρV h x, ρU h 0) (ρV h 0, ρU h y) =
        ω.1 (ρV h x, 0) (0, ρU h y)
      rw [map_zero, map_zero]
    · apply alt_ext
      intro x y
      change ω.1 (ρV h 0, ρU h x) (ρV h 0, ρU h y) =
        ω.1 (0, ρU h x) (0, ρU h y)
      rw [map_zero]
