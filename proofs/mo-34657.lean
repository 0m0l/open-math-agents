import OMAStatements.S_mo_34657
import Mathlib

-- Problem: universal functors according to Cohn (MathOverflow 34657)
-- map f is the unique factorization of F(f.op, 1)(ρ A') through ρ A. Bifunctorial naturality,
-- functoriality and uniqueness all follow from the uniqueness of universal factorizations.

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_34657.main := by
  intro L K _ _ F U₀ ρ H
  let mp : ∀ {A A' : L}, (A ⟶ A') → (U₀ A ⟶ U₀ A') := fun {A A'} f =>
    (H A (U₀ A') (F.map (X := (op A', U₀ A')) (Y := (op A, U₀ A'))
      (f.op, 𝟙 (U₀ A')) (ρ A'))).exists.choose
  have hmp : ∀ {A A' : L} (f : A ⟶ A'),
      F.map (X := (op A, U₀ A)) (Y := (op A, U₀ A')) (𝟙 (op A), mp f) (ρ A) =
        F.map (X := (op A', U₀ A')) (Y := (op A, U₀ A')) (f.op, 𝟙 (U₀ A')) (ρ A') :=
    fun {A A'} f => (H A (U₀ A') _).exists.choose_spec
  have uniq : ∀ (A : L) (B : K) (h h' : U₀ A ⟶ B),
      F.map (X := (op A, U₀ A)) (Y := (op A, B)) (𝟙 (op A), h) (ρ A) =
        F.map (X := (op A, U₀ A)) (Y := (op A, B)) (𝟙 (op A), h') (ρ A) → h = h' :=
    fun A B h h' e => (H A B _).unique e rfl
  have key : ∀ {X Y Z : Lᵒᵖ × K} (p : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z), p ≫ q = r →
      ∀ x, F.map q (F.map p x) = F.map r x := by
    intro X Y Z p q r hr x
    rw [← hr, FunctorToTypes.map_comp_apply]
  have nat : ∀ {A A' : L} {B B' : K} (f : A ⟶ A') (g : B ⟶ B') (h : U₀ A' ⟶ B),
      F.map (X := (op A', B)) (Y := (op A, B')) (f.op, g)
          (F.map (X := (op A', U₀ A')) (Y := (op A', B)) (𝟙 (op A'), h) (ρ A')) =
        F.map (X := (op A, U₀ A)) (Y := (op A, B')) (𝟙 (op A), mp f ≫ h ≫ g) (ρ A) := by
    intro A A' B B' f g h
    calc F.map (X := (op A', B)) (Y := (op A, B')) (f.op, g)
          (F.map (X := (op A', U₀ A')) (Y := (op A', B)) (𝟙 (op A'), h) (ρ A'))
        = F.map (X := (op A', U₀ A')) (Y := (op A, B')) (f.op, h ≫ g) (ρ A') :=
          key _ _ _ (by simp) _
      _ = F.map (X := (op A, U₀ A')) (Y := (op A, B')) (𝟙 (op A), h ≫ g)
          (F.map (X := (op A', U₀ A')) (Y := (op A, U₀ A')) (f.op, 𝟙 (U₀ A')) (ρ A')) :=
          (key _ _ _ (by simp) _).symm
      _ = F.map (X := (op A, U₀ A')) (Y := (op A, B')) (𝟙 (op A), h ≫ g)
          (F.map (X := (op A, U₀ A)) (Y := (op A, U₀ A')) (𝟙 (op A), mp f) (ρ A)) := by
          rw [hmp f]
      _ = F.map (X := (op A, U₀ A)) (Y := (op A, B')) (𝟙 (op A), mp f ≫ h ≫ g) (ρ A) :=
          key _ _ _ (by simp) _
  refine ⟨@mp, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A
    apply uniq
    rw [hmp]
    rfl
  · intro A B C f g
    apply uniq
    rw [hmp]
    have h1 := nat f (𝟙 (U₀ C)) (mp g)
    rw [hmp g, Category.comp_id] at h1
    rw [← h1]
    exact (key _ _ _ (by simp) _).symm
  · intro A A' f
    exact hmp f
  · intro A A' B B' f g h
    exact nat f g h
  · rintro y ⟨-, -, hy3, -⟩
    funext A A' f
    apply uniq
    rw [hy3 f, hmp f]
