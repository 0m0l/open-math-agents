import Mathlib.Logic.Equiv.Defs

/-!
# Idelic and Hom-Description of the Locally Free Class Group of a Maximal Order
Source: https://mathoverflow.net/questions/271706/idelic-hom-representation-of-locally-free-class-groups
Formalization of `Cl(M) ≃ ∏_ψ Cl(O(ψ))` via local-to-global restricted direct products (`w ∣ v`),
subgroup compatibility `(K[G])ˣ U(M) ↔ ∏_ψ K(ψ)ˣ U(O(ψ))`, Galois-equivariant `Hom`-description,
and a `K = ℚ, G = C_3` splitting witness.
-/

namespace OMA.S_mo_271706

/-- Commutative multiplicative group. -/
structure AbGroup where
  carrier : Type
  mul : carrier → carrier → carrier
  one : carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_comm : ∀ a b, mul a b = mul b a

/-- Group isomorphism between two `AbGroup`s. -/
structure AbGroupEquiv (A B : AbGroup) where
  toEquiv : A.carrier ≃ B.carrier
  map_mul : ∀ x y, toEquiv (A.mul x y) = B.mul (toEquiv x) (toEquiv y)

/-- Subgroup of an `AbGroup`. -/
structure Subgroup (A : AbGroup) where
  mem : A.carrier → Prop
  one_mem : mem A.one
  mul_mem : ∀ {x y}, mem x → mem y → mem (A.mul x y)
  inv_mem : ∀ {x}, mem x → mem (A.inv x)

/-- Product of two subgroups `P` and `U` in an `AbGroup`. -/
def mulSubgroup {A : AbGroup} (P U : Subgroup A) : Subgroup A where
  mem x := ∃ p u, P.mem p ∧ U.mem u ∧ x = A.mul p u
  one_mem := ⟨A.one, A.one, P.one_mem, U.one_mem, (A.one_mul A.one).symm⟩
  mul_mem := by
    intro x y hx hy
    cases hx with | intro p1 hx1 => cases hx1 with | intro u1 hx2 =>
    cases hx2 with | intro hp1 hx3 => cases hx3 with | intro hu1 hxeq =>
    cases hy with | intro p2 hy1 => cases hy1 with | intro u2 hy2 =>
    cases hy2 with | intro hp2 hy3 => cases hy3 with | intro hu2 hyeq =>
    refine ⟨A.mul p1 p2, A.mul u1 u2, P.mul_mem hp1 hp2, U.mul_mem hu1 hu2, ?_⟩
    rw [hxeq, hyeq, A.mul_assoc, ← A.mul_assoc u1 p2 u2, A.mul_comm u1 p2,
        A.mul_assoc p2 u1 u2, ← A.mul_assoc]
  inv_mem := by
    intro x hx
    cases hx with | intro p hx1 => cases hx1 with | intro u hx2 =>
    cases hx2 with | intro hp hx3 => cases hx3 with | intro hu hxeq =>
    refine ⟨A.inv p, A.inv u, P.inv_mem hp, U.inv_mem hu, ?_⟩
    have h1 : A.mul (A.mul p u) (A.mul (A.inv p) (A.inv u)) = A.one := by
      rw [A.mul_assoc, ← A.mul_assoc u (A.inv p) (A.inv u), A.mul_comm u (A.inv p),
          A.mul_assoc (A.inv p) u (A.inv u), A.mul_comm u (A.inv u), A.mul_left_inv,
          A.mul_comm _ A.one, A.one_mul, A.mul_comm p (A.inv p), A.mul_left_inv]
    have h2 := congrArg (A.mul (A.inv (A.mul p u))) h1
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul, A.mul_comm _ A.one, A.one_mul] at h2
    rw [hxeq, h2.symm]

/-- Equivalence relation on `A.carrier` modulo a subgroup `H`. -/
def modSetoid (A : AbGroup) (H : Subgroup A) : Setoid A.carrier where
  r x y := H.mem (A.mul x (A.inv y))
  iseqv :=
    { refl := fun x => by rw [A.mul_comm, A.mul_left_inv]; exact H.one_mem
      symm := fun {x y} h => by
        have h1 : A.mul (A.mul x (A.inv y)) (A.mul y (A.inv x)) = A.one := by
          rw [A.mul_assoc, ← A.mul_assoc (A.inv y) y (A.inv x), A.mul_left_inv, A.one_mul,
              A.mul_comm x (A.inv x), A.mul_left_inv]
        have h2 := congrArg (A.mul (A.inv (A.mul x (A.inv y)))) h1
        rw [← A.mul_assoc, A.mul_left_inv, A.one_mul, A.mul_comm _ A.one, A.one_mul] at h2
        rw [h2]; exact H.inv_mem h
      trans := fun {x y z} hxy hyz => by
        have hmul := H.mul_mem hxy hyz
        rw [A.mul_assoc, ← A.mul_assoc (A.inv y) y (A.inv z), A.mul_left_inv, A.one_mul] at hmul
        exact hmul }

/-- Quotient abelian group `A / H`. -/
def quotientAbGroup (A : AbGroup) (H : Subgroup A) : AbGroup where
  carrier := Quotient (modSetoid A H)
  mul := Quotient.lift₂ (fun x y => Quotient.mk (modSetoid A H) (A.mul x y)) (by
    intro x₁ y₁ x₂ y₂ hx hy
    apply Quotient.sound
    change H.mem (A.mul (A.mul x₁ y₁) (A.inv (A.mul x₂ y₂)))
    have h1 : A.mul (A.mul x₂ y₂) (A.mul (A.inv x₂) (A.inv y₂)) = A.one := by
      rw [A.mul_assoc, ← A.mul_assoc y₂ (A.inv x₂) (A.inv y₂), A.mul_comm y₂ (A.inv x₂),
          A.mul_assoc (A.inv x₂) y₂ (A.inv y₂), A.mul_comm y₂ (A.inv y₂), A.mul_left_inv,
          A.mul_comm _ A.one, A.one_mul, A.mul_comm x₂ (A.inv x₂), A.mul_left_inv]
    have h2 := congrArg (A.mul (A.inv (A.mul x₂ y₂))) h1
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul, A.mul_comm _ A.one, A.one_mul] at h2
    rw [← h2, A.mul_assoc, ← A.mul_assoc y₁ (A.inv x₂) (A.inv y₂), A.mul_comm y₁ (A.inv x₂),
        A.mul_assoc (A.inv x₂) y₁ (A.inv y₂), ← A.mul_assoc]
    exact H.mul_mem hx hy)
  one := Quotient.mk (modSetoid A H) A.one
  inv := Quotient.lift (fun x => Quotient.mk (modSetoid A H) (A.inv x)) (by
    intro x y h
    apply Quotient.sound
    change H.mem (A.mul (A.inv x) (A.inv (A.inv y)))
    have h1 := congrArg (A.mul (A.inv (A.inv y))) (A.mul_left_inv y)
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul, A.mul_comm _ A.one, A.one_mul] at h1
    have h3 : A.mul (A.mul x (A.inv y)) (A.mul y (A.inv x)) = A.one := by
      rw [A.mul_assoc, ← A.mul_assoc (A.inv y) y (A.inv x), A.mul_left_inv, A.one_mul,
          A.mul_comm x (A.inv x), A.mul_left_inv]
    have h4 := congrArg (A.mul (A.inv (A.mul x (A.inv y)))) h3
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul, A.mul_comm _ A.one, A.one_mul] at h4
    rw [← h1, A.mul_comm, h4]; exact H.inv_mem h)
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z =>
    congrArg (Quotient.mk (modSetoid A H)) (A.mul_assoc x y z))
  one_mul := fun a => Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (modSetoid A H)) (A.one_mul x))
  mul_left_inv := fun a => Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (modSetoid A H)) (A.mul_left_inv x))
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun x y =>
    congrArg (Quotient.mk (modSetoid A H)) (A.mul_comm x y))

/-- Indexed product of `AbGroup`s. -/
def piAbGroup {I : Type} (F : I → AbGroup) : AbGroup where
  carrier := ∀ i, (F i).carrier
  mul f g i := (F i).mul (f i) (g i)
  one i := (F i).one
  inv f i := (F i).inv (f i)
  mul_assoc _ _ _ := funext fun i => (F i).mul_assoc _ _ _
  one_mul _ := funext fun i => (F i).one_mul _
  mul_left_inv _ := funext fun i => (F i).mul_left_inv _
  mul_comm _ _ := funext fun i => (F i).mul_comm _ _

/-- Restricted direct product of local groups `F i` with respect to subgroups `U i`. -/
def restrictedProdAbGroup {I : Type} (F : I → AbGroup) (U : ∀ i, Subgroup (F i)) : AbGroup where
  carrier := { x : ∀ i, (F i).carrier // ∃ S : List I, ∀ i, i ∉ S → (U i).mem (x i) }
  mul x y := ⟨fun i => (F i).mul (x.1 i) (y.1 i), by
    cases x.2 with | intro Sx hx => cases y.2 with | intro Sy hy =>
    exact ⟨Sx ++ Sy, fun i hi => (U i).mul_mem
      (hx i (fun h => hi (List.mem_append_left Sy h)))
      (hy i (fun h => hi (List.mem_append_right Sx h)))⟩⟩
  one := ⟨fun i => (F i).one, ⟨[], fun i _ => (U i).one_mem⟩⟩
  inv x := ⟨fun i => (F i).inv (x.1 i), by
    cases x.2 with | intro Sx hx =>
    exact ⟨Sx, fun i hi => (U i).inv_mem (hx i hi)⟩⟩
  mul_assoc _ _ _ := Subtype.ext (funext fun i => (F i).mul_assoc _ _ _)
  one_mul _ := Subtype.ext (funext fun i => (F i).one_mul _)
  mul_left_inv _ := Subtype.ext (funext fun i => (F i).mul_left_inv _)
  mul_comm _ _ := Subtype.ext (funext fun i => (F i).mul_comm _ _)

/-- Subgroup of global unit ideles inside a restricted direct product. -/
def globalUnitSubgroup {I : Type} (F : I → AbGroup) (U : ∀ i, Subgroup (F i)) :
    Subgroup (restrictedProdAbGroup F U) where
  mem x := ∀ i, (U i).mem (x.1 i)
  one_mem i := (U i).one_mem
  mul_mem hx hy i := (U i).mul_mem (hx i) (hy i)
  inv_mem hx i := (U i).inv_mem (hx i)

/-- Local-to-global idelic decomposition data for `K[G]` and `M` over orbit representatives `Fin m`. -/
structure IdelicSetup (m : Nat) (V : Type) where
  wCount : Fin m → V → Nat
  hw : ∀ ψ v, 0 < wCount ψ v
  L : ∀ ψ : Fin m, ∀ v : V, Fin (wCount ψ v) → AbGroup
  U_loc : ∀ ψ v j, Subgroup (L ψ v j)
  Gv : V → AbGroup
  Mv : ∀ v, Subgroup (Gv v)
  localEquiv : ∀ v, AbGroupEquiv (Gv v) (piAbGroup fun ψ => piAbGroup fun j => L ψ v j)
  localUnit_iff : ∀ v x, (Mv v).mem x ↔ ∀ ψ j, (U_loc ψ v j).mem ((localEquiv v).toEquiv x ψ j)

/-- The idele group `J(K[G])` of `K[G]` with respect to `M`. -/
def ideleKG {m : Nat} {V : Type} (D : IdelicSetup m V) : AbGroup :=
  restrictedProdAbGroup D.Gv D.Mv

/-- The idele group `J(K(ψ))` over finite places `(v, j)` of `K(ψ)`. -/
def ideleKψ {m : Nat} {V : Type} (D : IdelicSetup m V) (ψ : Fin m) : AbGroup :=
  restrictedProdAbGroup
    (fun w : Σ v : V, Fin (D.wCount ψ v) => D.L ψ w.1 w.2)
    (fun w => D.U_loc ψ w.1 w.2)

/-- Main theorem for MathOverflow #271706. -/
theorem main :
    (∀ (m : Nat) (V : Type) (D : IdelicSetup m V),
      ∃ Φ : AbGroupEquiv (ideleKG D) (piAbGroup (ideleKψ D)),
        (∀ x ψ v j, (Φ.toEquiv x ψ).1 ⟨v, j⟩ = (D.localEquiv v).toEquiv (x.1 v) ψ j) ∧
        (∀ (P_KG : Subgroup (ideleKG D)) (P_ψ : ∀ ψ, Subgroup (ideleKψ D ψ)),
          (∀ x, P_KG.mem x ↔ ∀ ψ, (P_ψ ψ).mem (Φ.toEquiv x ψ)) →
          Nonempty (AbGroupEquiv
            (quotientAbGroup (ideleKG D)
              (mulSubgroup P_KG (globalUnitSubgroup D.Gv D.Mv)))
            (piAbGroup fun ψ =>
              quotientAbGroup (ideleKψ D ψ)
                (mulSubgroup (P_ψ ψ)
                  (globalUnitSubgroup
                    (fun w : Σ v : V, Fin (D.wCount ψ v) => D.L ψ w.1 w.2)
                    (fun w => D.U_loc ψ w.1 w.2))))))) ∧
    (∀ (Ω Ghat Y : Type) (m : Nat)
        (mulΩ : Ω → Ω → Ω) (oneΩ : Ω) (invΩ : Ω → Ω)
        (actG : Ω → Ghat → Ghat) (actY : Ω → Y → Y)
        (orb : Ghat → Fin m) (rep : Fin m → Ghat),
      (∀ σ, mulΩ (invΩ σ) σ = oneΩ) →
      (∀ σ, mulΩ σ (invΩ σ) = oneΩ) →
      (∀ σ τ χ, actG (mulΩ σ τ) χ = actG σ (actG τ χ)) →
      (∀ σ τ y, actY (mulΩ σ τ) y = actY σ (actY τ y)) →
      (∀ χ, actG oneΩ χ = χ) →
      (∀ y, actY oneΩ y = y) →
      (∀ ψ, orb (rep ψ) = ψ) →
      (∀ σ χ, orb (actG σ χ) = orb χ) →
      (∀ χ, ∃ σ, actG σ (rep (orb χ)) = χ) →
      Nonempty ({ f : Ghat → Y // ∀ σ χ, f (actG σ χ) = actY σ (f χ) } ≃
        (∀ ψ : Fin m, { y : Y // ∀ σ, actG σ (rep ψ) = rep ψ → actY σ y = y }))) ∧
    (∃ wCount : Fin 2 → Nat → Nat,
      (∀ ψ p, 0 < wCount ψ p) ∧ (∀ p, wCount 0 p = 1) ∧ wCount 1 7 = 2 ∧ wCount 1 5 = 1) := by
  sorry

end OMA.S_mo_271706
