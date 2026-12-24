import OMAStatements.S_mo_245543

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_245543_R1

open OMA.S_mo_245543
open scoped BigOperators

/-- Degree-one curve case, with the orthogonal projection fixed by the given embedding
sections and the Chern representative required to agree pointwise. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (A : Atlas 1 X) (G : Frames 1 X), ComplexAtlas A → BundleData A G →
    ∀ (d : ℕ) (F : X → E 1 × E 1 → E d),
    (∀ i z, z ∈ (A i).target → ∀ u : E 1,
      DifferentiableAt ℂ (F i) (z, u) ∧
      ∀ t : ℂ, F i (z, t • u) = t • F i (z, u)) →
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E 1,
      F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))) →
    (∀ x y (u v : E 1), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
      F x (A x x, u) = t • F y (A y y, v) →
        x = y ∧ ∃ b : ℂ, u = b • v) →
    (∀ (x : X) (u : E 1), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
      ∀ (v : E 1 × E 1) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
        v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u) →
    let s := fun x : X => F x (A x x, fun _ => (1 : ℂ))
    let P : X → Mat d := fun x => Matrix.of fun a b =>
      (star (s x a) * s x b) / (∑ k, star (s x k) * s x k)
    ∃ f : Form 1 2 X, Projection A G P ∧ SmoothForm A f ∧
      (∀ x v, f x (A x x) v = chernForm A P 1 x v) ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v : Fin 2 → E 1,
          (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
          (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
            (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 < (f x (A x x) v).re)

/-- The complementary cases: either a different admissible triple, or no degree-one
embedding witness for the given line bundle on a curve. -/
def H2 : Prop :=
  ∀ (n r p : ℕ), 1 ≤ p → p ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G →
      ¬ (n = 1 ∧ r = 1 ∧ p = 1 ∧
        ∃ (d : ℕ) (F : X → E n × E r → E d),
          (∀ i z, z ∈ (A i).target → ∀ u : E r,
            DifferentiableAt ℂ (F i) (z, u) ∧
            ∀ t : ℂ, F i (z, t • u) = t • F i (z, u)) ∧
          (∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E r,
            F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))) ∧
          (∀ x y (u v : E r), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
            F x (A x x, u) = t • F y (A y y, v) →
              x = y ∧ ∃ b : ℂ, u = b • v) ∧
          (∀ (x : X) (u : E r), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
            ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
              v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u)) →
      PositiveRepresentative A G p

/- In the degree-one branch the pointwise identity makes the difference exact with
   zero primitive. In the other branch the negation is precisely the input to H2. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_245543.main := by
  classical
  intro hcurve hrem n r p hp hpmax X _ _ _ _ A hA hbase G hG
  by_cases h : n = 1 ∧ r = 1 ∧ p = 1 ∧
      ∃ (d : ℕ) (F : X → E n × E r → E d),
        (∀ i z, z ∈ (A i).target → ∀ u : E r,
          DifferentiableAt ℂ (F i) (z, u) ∧
          ∀ t : ℂ, F i (z, t • u) = t • F i (z, u)) ∧
        (∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E r,
          F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))) ∧
        (∀ x y (u v : E r), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
          F x (A x x, u) = t • F y (A y y, v) →
            x = y ∧ ∃ b : ℂ, u = b • v) ∧
        (∀ (x : X) (u : E r), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
          ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
            v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u)
  · rcases h with ⟨rfl, rfl, rfl, d, F, hF, hglue, hsep, himm⟩
    rcases hcurve X A G hA hG.1 d F hF hglue hsep himm with ⟨f, hP, hf, heq, hpos⟩
    refine ⟨d, _, f, hP, hf, ?_, hpos⟩
    refine ⟨0, ⟨fun i => contDiffOn_const, ?_⟩, ?_⟩
    · intro i j x hi hj
      ext v <;> rfl
    · intro x v
      simp [heq x v, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · exact hrem n r p hp hpmax X A hA hbase G hG h

end OMA.R_mo_245543_R1
