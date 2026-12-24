import Mathlib

/-!
Source: https://mathoverflow.net/questions/88698

The inequality description of the polytope is arbitrary. A row with normal
`a i` applied to the gradient at `x` is the directional derivative at `x`
in direction `a i`. For an open domain the zero extension is just a
representation of functions on the domain, with no regularity imposed across
its boundary.

Here is a dual characterization of all extreme points. For each finite list
of normalized differentiable test functions, record the directional
derivatives of the tests at every constraint and attach the slack of that
constraint as a cost. Use both signs of the derivative tuple with the same
cost, and allow a vertical vector to increase cost. Extremality holds exactly
when every tuple of test values at a point can be approximated by finite
nonnegative combinations of these vectors whose total cost tends to zero.
The tests need not satisfy the gradient inequalities. No continuity of the
gradient or positive lower bound on the nonzero slacks is assumed.
-/

namespace OMA.S_mo_88698

abbrev Coordinates (d : ℕ) := Fin d → ℝ

def Normalized {d : ℕ} (Ω : Set (Coordinates d)) :
    Submodule ℝ (Coordinates d → ℝ) where
  carrier := {f | f 0 = 0 ∧ (∀ x ∉ Ω, f x = 0) ∧ ∀ x ∈ Ω, DifferentiableAt ℝ f x}
  zero_mem' := by
    refine ⟨rfl, fun _ _ => rfl, fun x _ => ?_⟩
    exact differentiableAt_const 0
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf0, hfo, hfd⟩ := hf
    obtain ⟨hg0, hgo, hgd⟩ := hg
    refine ⟨by simp [hf0, hg0], fun x hx => by simp [hfo x hx, hgo x hx], ?_⟩
    exact fun x hx => (hfd x hx).add (hgd x hx)
  smul_mem' := by
    intro c f hf
    obtain ⟨hf0, hfo, hfd⟩ := hf
    refine ⟨by simp [hf0], fun x hx => by simp [hfo x hx], ?_⟩
    exact fun x hx => (hfd x hx).const_smul c

def evaluate {d : ℕ} {Ω : Set (Coordinates d)} (x : Ω) :
    Normalized Ω →ₗ[ℝ] ℝ where
  toFun f := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def direction {d : ℕ} {Ω : Set (Coordinates d)} (x : Ω)
    (a : Coordinates d) : Normalized Ω →ₗ[ℝ] ℝ where
  toFun f := fderiv ℝ f.val x.val a
  map_add' f g := by
    change fderiv ℝ (f.val + g.val) x.val a = _
    rw [fderiv_add (f.property.2.2 x.val x.property) (g.property.2.2 x.val x.property)]
    rfl
  map_smul' c f := by
    change fderiv ℝ (c • f.val) x.val a = _
    rw [fderiv_const_smul (f.property.2.2 x.val x.property) c]
    rfl

def feasible {J V : Type*} [AddCommGroup V] [Module ℝ V]
    (row : J → V →ₗ[ℝ] ℝ) (bound : J → ℝ) : Set V :=
  {f | ∀ j, row j f ≤ bound j}

abbrev Record (n : ℕ) := Coordinates n × ℝ

def records {J V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (row : J → V →ₗ[ℝ] ℝ) (slack : J → ℝ) (tests : Fin n → V) : Set (Record n) :=
  insert (0, 1) {p | ∃ j,
    p = (fun i => row j (tests i), slack j) ∨
    p = (fun i => -row j (tests i), slack j)}

theorem main :
    ∀ (d m : ℕ) (Ω : Set (Coordinates d)), IsOpen Ω → 0 ∈ Ω →
    ∀ (a : Fin m → Coordinates d) (b : Fin m → ℝ) (u : Normalized Ω),
      let row : Ω × Fin m → Normalized Ω →ₗ[ℝ] ℝ := fun j => direction j.1 (a j.2)
      let bound : Ω × Fin m → ℝ := fun j => b j.2
      u ∈ feasible row bound →
        (u ∈ Set.extremePoints ℝ (feasible row bound) ↔
          ∀ (x : Ω) (n : ℕ) (tests : Fin n → Normalized Ω),
            ((fun i => evaluate x (tests i)), 0) ∈
              closure (PointedCone.hull ℝ
                (records row (fun j => bound j - row j u) tests) : Set (Record n))) := by
  sorry

end OMA.S_mo_88698
