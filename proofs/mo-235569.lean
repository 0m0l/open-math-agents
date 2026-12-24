import OMAStatements.S_mo_235569
import Mathlib
-- Credit: @pankajarm

def OMA.x235569_eq (A : Type) [Ring A] (u : Aˣ) : A ≃+ A where
  toFun x := x * u
  invFun x := x * (↑u⁻¹ : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := add_mul x y _

theorem OMA.x235569_gen (A : Type) [Ring A] (α β : A → A) :
    (∃ f : A ≃+ A,
        (∀ a x : A, f (a * x) = a * f x) ∧
        (∀ x b : A, f (x * α b) = f x * β b)) ↔
      (∃ u : Aˣ, ∀ b : A, β b = (↑u⁻¹ : A) * α b * (u : A)) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have hf : ∀ x, f x = x * f 1 := fun x => by rw [← hl, mul_one]
    obtain ⟨v, hv⟩ := f.surjective 1
    have hvw : v * f 1 = 1 := by rw [← hf, hv]
    have hwv : f 1 * v = 1 := by
      apply f.injective
      rw [hf (f 1 * v), mul_assoc, hvw, mul_one, hf 1, one_mul]
    let u : Aˣ := ⟨f 1, v, hwv, hvw⟩
    refine ⟨u, fun b => ?_⟩
    have h1 := hr 1 b
    rw [one_mul, hf (α b)] at h1
    show β b = v * α b * f 1
    rw [mul_assoc, h1, ← mul_assoc, hvw, one_mul]
  · rintro ⟨u, hu⟩
    refine ⟨OMA.x235569_eq A u, fun a x => ?_, fun x b => ?_⟩
    · show a * x * u = a * (x * u)
      rw [mul_assoc]
    · show x * α b * u = x * u * β b
      rw [hu b]
      simp only [← mul_assoc, Units.mul_inv_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  refine ⟨OMA.x235569_gen A α β, OMA.x235569_gen A (fun b => b) α, ?_⟩
  intro Φ
  refine ⟨fun x c y => ?_, fun a x y => ?_, fun x y b => ?_, ?_⟩
  · show x * α c * α y = x * α (c * y)
    rw [map_mul, mul_assoc]
  · show a * x * α y = a * (x * α y)
    rw [mul_assoc]
  · show x * α (y * β b) = x * α y * α (β b)
    rw [map_mul, mul_assoc]
  · intro M _ B hB
    refine ⟨B.flip 1, fun x y => ?_, fun g hg => ?_⟩
    · show B (x * α y) 1 = B x y
      rw [hB, mul_one]
    · ext z
      show g z = B z 1
      have := hg z 1
      have h1 : Φ z 1 = z := by show z * α 1 = z; rw [map_one, mul_one]
      rw [h1] at this
      exact this
