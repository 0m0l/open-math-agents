import OMAStatements.S_mo_135107
import Mathlib

-- Problem: mo-135107
-- Upstream: https://mathoverflow.net/questions/135107
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_135107.main := by
  intro A E Γ _ _ _ i π hi hr _ s hs
  have hz (a : A) : π (i a) = 1 := by
    change i a ∈ π.ker
    rw [← hr]
    exact ⟨a, rfl⟩
  have hc (g : Γ) (a : A) : ∃ b, i b = s g * i a * (s g)⁻¹ := by
    change s g * i a * (s g)⁻¹ ∈ i.range
    rw [hr, MonoidHom.mem_ker]
    simp [hz]
  choose f hf using hc
  have h1 (a : A) : f 1 a = a := hi (by simp [hf])
  have hm (g h : Γ) (a : A) : f (g * h) a = f g (f h a) := by
    apply hi
    simp [hf, mul_assoc]
  let φ : Γ →* MulAut A :=
    { toFun := fun g =>
        { toFun := f g
          invFun := f g⁻¹
          left_inv := fun a => by rw [← hm, inv_mul_cancel, h1]
          right_inv := fun a => by rw [← hm, mul_inv_cancel, h1]
          map_mul' := fun a b => by
            apply hi
            simp [hf, mul_assoc] }
      map_one' := DFunLike.ext _ _ h1
      map_mul' := fun g h => DFunLike.ext _ _ (hm g h) }
  refine ⟨φ, hf, ?_⟩
  let F : A ⋊[φ] Γ →* E := SemidirectProduct.lift i s (fun g => DFunLike.ext _ _ (hf g))
  have hinj : Function.Injective F := by
    rintro ⟨a,g⟩ ⟨b,h⟩ he
    change i a * s g = i b * s h at he
    have gh := congrArg π he
    simp only [map_mul, hz, hs, one_mul] at gh
    subst h
    obtain rfl := hi (mul_right_cancel he)
    rfl
  have hsurj : Function.Surjective F := by
    intro x
    have hx : x * (s (π x))⁻¹ ∈ i.range := by
      rw [hr, MonoidHom.mem_ker]
      simp [hs]
    obtain ⟨a, ha⟩ := hx
    refine ⟨⟨a, π x⟩, ?_⟩
    change i a * s (π x) = x
    rw [ha, inv_mul_cancel_right]
  exact ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩, fun _ _ => rfl⟩
