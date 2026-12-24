import OMAStatements.S_mo_7097

open OMA.S_mo_7097

namespace OMA.P_mo_7097

abbrev G := Equiv.Perm (Fin 4)
abbrev E := EuclideanSpace ℂ (Fin 1)
abbrev L := E ≃ₗᵢ[ℂ] E

def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 0 2 * Equiv.swap 1 3
def g : G := a * b * a⁻¹ * b⁻¹

lemma g_ne : g ≠ 1 := by decide
lemma g_sq : g * g = 1 := by decide
lemma g_inv : g⁻¹ = g := by decide

def H : Subgroup G where
  carrier := {x | x = 1 ∨ x = g}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x = 1 ∨ x = g at hx
    change y = 1 ∨ y = g at hy
    change x * y = 1 ∨ x * y = g
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [g_sq]
  inv_mem' := by
    intro x hx
    change x = 1 ∨ x = g at hx
    change x⁻¹ = 1 ∨ x⁻¹ = g
    rcases hx with rfl | rfl <;> simp [g_inv]

lemma neg_sq : (LinearIsometryEquiv.neg ℂ : L) * LinearIsometryEquiv.neg ℂ = 1 := by
  apply LinearIsometryEquiv.ext
  intro v
  simp

lemma act (f : L) (v : E) :
    (f v) 0 = v 0 * (f (EuclideanSpace.single 0 1)) 0 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [EuclideanSpace.single_apply, smul_eq_mul]
  calc
    (f v) 0 = (f (v 0 • EuclideanSpace.single 0 1)) 0 :=
      congrArg (fun w : E => (f w) 0) hv
    _ = _ := by rw [map_smul]; rfl

lemma l_comm (f k : L) : f * k = k * f := by
  apply LinearIsometryEquiv.ext
  intro v
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (f (k v)) 0 = (k (f v)) 0
  rw [act f (k v), act k v, act k (f v), act f v]
  ring

end OMA.P_mo_7097

open OMA.P_mo_7097

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro h
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let ρ : H →* L :=
    { toFun := fun x => if (x : G) = 1 then 1 else LinearIsometryEquiv.neg ℂ
      map_one' := by simp
      map_mul' := by
        intro x y
        change (if (x : G) * (y : G) = 1 then (1 : L) else LinearIsometryEquiv.neg ℂ) =
          (if (x : G) = 1 then 1 else LinearIsometryEquiv.neg ℂ) *
          (if (y : G) = 1 then 1 else LinearIsometryEquiv.neg ℂ)
        have hx : (x : G) = 1 ∨ (x : G) = g := x.property
        have hy : (y : G) = 1 ∨ (y : G) = g := y.property
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          simp [hx, hy, g_ne, g_sq, neg_sq] }
  obtain ⟨π, _, U, hU⟩ := h G H 1 ρ
  have hp : π g = 1 := by
    simp only [g, map_mul, map_inv]
    rw [l_comm (π a) (π b)]
    group
  let x : H := ⟨g, Or.inr rfl⟩
  have hr : ρ x = LinearIsometryEquiv.neg ℂ := by
    change (if g = 1 then (1 : L) else LinearIsometryEquiv.neg ℂ) = _
    simp [g_ne]
  let e : E := EuclideanSpace.single 0 1
  have he : U e = -(U e) := by
    have hh := hU x e
    change U (π g e) = ρ x (U e) at hh
    rw [hp, hr] at hh
    simpa using hh
  have hz : U e = 0 := by
    apply PiLp.ext
    intro i
    have hi : (U e) i = -((U e) i) := by
      simpa using congrArg (fun v : E => v i) he
    simpa using (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hi))
  have hz' : e = 0 := U.injective (by simpa using hz)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa [e, EuclideanSpace.single_apply] using congrArg (fun v : E => v 0) hz')
