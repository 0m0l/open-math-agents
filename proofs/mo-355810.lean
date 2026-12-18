import OMAStatements.S_mo_355810
import Mathlib

-- Problem: mo-355810
-- Upstream: https://mathoverflow.net/questions/355810
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_355810

theorem plane {R : Type} [CommRing R] (x y a b : R) (h : a * x + b * y = 1) :
    Nonempty (((R × R) ⧸ Submodule.span R ({(x, y)} : Set (R × R))) ≃ₗ[R] R) := by
  let d : (R × R) →ₗ[R] R :=
    { toFun := fun p => x * p.2 - y * p.1
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hs : Function.Surjective d := by
    intro t
    refine ⟨(-b * t, a * t), ?_⟩
    change x * (a * t) - y * (-b * t) = t
    linear_combination t * h
  have hk : Submodule.span R ({(x, y)} : Set (R × R)) = LinearMap.ker d := by
    ext ⟨u, v⟩
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    change _ ↔ x * v - y * u = 0
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨rfl, rfl⟩ : c * x = u ∧ c * y = v := Prod.mk.inj hc
      ring
    · intro he
      refine ⟨a * u + b * v, Prod.ext ?_ ?_⟩
      · change (a * u + b * v) * x = u
        linear_combination u * h + b * he
      · change (a * u + b * v) * y = v
        linear_combination v * h - a * he
  rw [hk]
  exact ⟨d.quotKerEquivOfSurjective hs⟩

theorem descend {A : Type} [CommRing A] (f x y : A)
    (h : Ideal.span ({f, x, y} : Set A) = ⊤) :
    let I := Ideal.span ({f} : Set A)
    let R := A ⧸ I
    let p := Ideal.Quotient.mk I
    Nonempty (((R × R) ⧸ Submodule.span R ({(p x, p y)} : Set (R × R))) ≃ₗ[R] R) := by
  intro I R p
  have hm : (1 : A) ∈ Ideal.span ({f, x, y} : Set A) := by rw [h]; trivial
  obtain ⟨c, z, hz, e⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
  have hf : p f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply plane (p x) (p y) (p a) (p b)
  simpa only [map_one, map_add, map_mul, hf, mul_zero, zero_add] using congrArg p e.symm

end OMA.Aux_mo_355810

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  intro k _ q f A ι I R π h
  exact OMA.Aux_mo_355810.descend (ι f) (ι (MvPolynomial.pderiv 0 f))
    (ι (MvPolynomial.pderiv 1 f)) h
