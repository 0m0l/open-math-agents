import OMAStatements.S_mo_127980
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

section
variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasBinaryBiproducts T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T]

lemma x5_split_dist (Y : T) (k : Y ⟶ Y ⊞ Y) (p : Y ⊞ Y ⟶ Y) (φ : Y ⊞ Y ≅ Y ⊞ Y)
    (h1 : biprod.inl ≫ φ.hom = k) (h2 : φ.hom ≫ p = biprod.snd) :
    Triangle.mk p (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y) (-(shiftFunctor T (1 : ℤ)).map k)
      ∈ distinguishedTriangles (C := T) := by
  have hp : p = φ.inv ≫ biprod.snd := by rw [← h2, Iso.inv_hom_id_assoc]
  subst h1 hp
  have hk : Triangle.mk (biprod.inl ≫ φ.hom) (φ.inv ≫ biprod.snd) (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y) ∈ distinguishedTriangles (C := T) :=
    isomorphic_distinguished _ (binaryBiproductTriangle_distinguished Y Y) _
      (Triangle.isoMk _ _ (Iso.refl _) φ.symm (Iso.refl _)
        (show (biprod.inl ≫ φ.hom) ≫ φ.inv = 𝟙 Y ≫ biprod.inl by simp)
        (show (φ.inv ≫ biprod.snd) ≫ 𝟙 Y = φ.inv ≫ biprod.snd by simp)
        (show (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y) ≫ (shiftFunctor T (1 : ℤ)).map (𝟙 Y) =
          𝟙 Y ≫ 0 by simp))
  exact rot_of_distTriang _ hk

lemma x5_key [IsTriangulated T] (X Y : T) (f g fi : X ⟶ Y) (Ci : T) (vi : Y ⟶ Ci)
    (wi : Ci ⟶ (shiftFunctor T (1 : ℤ)).obj X)
    (hT : Triangle.mk fi vi wi ∈ distinguishedTriangles (C := T))
    (p : Y ⊞ Y ⟶ Y) (k : Y ⟶ Y ⊞ Y)
    (hk : Triangle.mk p (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y) (-(shiftFunctor T (1 : ℤ)).map k)
      ∈ distinguishedTriangles (C := T))
    (hp : biprod.lift f g ≫ p = fi) (D : T) (a : Y ⊞ Y ⟶ D) (b : D ⟶ (shiftFunctor T (1 : ℤ)).obj X)
    (hD : Triangle.mk (biprod.lift f g) a b ∈ distinguishedTriangles (C := T)) :
    ∃ (u : D ⟶ Ci) (z : Ci ⟶ (shiftFunctor T (1 : ℤ)).obj Y),
      Triangle.mk u z ((-(shiftFunctor T (1 : ℤ)).map k) ≫ (shiftFunctor T (1 : ℤ)).map a)
        ∈ distinguishedTriangles (C := T) ∧
      a ≫ u = p ≫ vi ∧ u ≫ wi = b ∧ vi ≫ z = 0 ∧
      wi ≫ (shiftFunctor T (1 : ℤ)).map (biprod.lift f g) = z ≫ (-(shiftFunctor T (1 : ℤ)).map k) := by
  let o := Triangulated.someOctahedron hp hD hk hT
  exact ⟨o.m₁, o.m₃, o.mem, o.comm₁, o.comm₂, o.comm₃, o.comm₄⟩

/-- the shear automorphism -/
noncomputable def x5_phi (Y : T) : Y ⊞ Y ≅ Y ⊞ Y where
  hom := biprod.desc (biprod.lift (𝟙 Y) (-𝟙 Y)) biprod.inl
  inv := biprod.desc biprod.inr (biprod.lift (-𝟙 Y) (𝟙 Y))
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

end

theorem OMA.solution : type_of% @OMA.S_mo_127980.main := by
  intro T _ _ _ _ _ _ _ _ X Y f g C v w hT
  obtain ⟨D, a, b, hD⟩ := distinguished_cocone_triangle (biprod.lift f g)
  refine ⟨D, a, b, hD, fun i => ?_⟩
  fin_cases i
  · exact x5_key X Y f g f (C 0) (v 0) (w 0) (hT 0) biprod.fst biprod.inr
      (x5_split_dist Y _ _ (biprod.braiding Y Y) (by ext <;> simp) (by simp)) (by simp) D a b hD
  · exact x5_key X Y f g g (C 1) (v 1) (w 1) (hT 1) biprod.snd biprod.inl
      (x5_split_dist Y _ _ (Iso.refl _) (by simp) (by simp)) (by simp) D a b hD
  · exact x5_key X Y f g (f + g) (C 2) (v 2) (w 2) (hT 2) (biprod.desc (𝟙 Y) (𝟙 Y))
      (biprod.lift (𝟙 Y) (-𝟙 Y))
      (x5_split_dist Y _ _ (x5_phi Y) (by simp [x5_phi]) (by ext <;> simp [x5_phi])) (by simp) D a b hD
