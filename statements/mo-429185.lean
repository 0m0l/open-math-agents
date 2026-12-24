import Mathlib

/-!
# A technical question about a paper by Gross-Hacking-Keel

Source: https://mathoverflow.net/questions/429185
Credit: @bufoproover

Do the left squares of (2.11) and (2.12) in Birational geometry of cluster
algebras commute with the identity on the embedded torus? In (2.11), the
objection is that the exchange character restricts to 1, not to 0, so the
exchange binomial restricts to 2 and the mutation factor does not disappear.
The question asks about the same discrepancy in (2.12).

Use a characteristic-zero coefficient field and the fixed lattice and seed
data of the paper. The finite index set is `I`, `Iuf` is its unfrozen subset,
and the mutation index ranges over `Iuf`. The bases `e`, `euf`, and `ec`
represent the bases of `N`, `Nuf`, and `Ncirc` respectively. The last basis
has vectors `d i • e i` in `N`, with positive weights of greatest common
divisor 1. The pairing is rational-valued and skew-symmetric, with the
integrality conditions on `Nuf × Ncirc` and `N × (Nuf ∩ Ncirc)`.
The lattices of characters in the two squares are `M° = Hom(Ncirc, ℤ)`
and `N`. The two restrictions on characters are restriction to `Kcirc`,
the part of `Ncirc` orthogonal to `Nuf ∩ Ncirc`, and passage to `N / Nuf`.
All characters in each source lattice are tested.

The two paths are compared on the coordinate algebras. The mutation
pullback is taken in the localization in which its exchange binomial
is invertible, so its exponent can be any integer. In (2.11) the exchange
character is `{e_k, −}` and the exponent at `m` is `−m(d_k e_k)`.
In (2.12) the exchange character is `e_k` and the exponent at `n` is
`−{n, d_k e_k}`. The expected answer is that each exchange character
restricts to 1 and the path through mutation multiplies each restricted
character by 2 to the corresponding exponent. Thus the identity square
in (2.11) does not commute, and the identity square in (2.12) commutes
exactly when its exponent vanishes on all of `N`.
-/

namespace OMA.S_mo_429185

def orthogonalIn {N : Type*} [AddCommGroup N]
    (U C : Submodule ℤ N) (B : N →ₗ[ℤ] N →ₗ[ℤ] ℚ) : Submodule ℤ C :=
  ⨅ u : (U ⊓ C : Submodule ℤ N), LinearMap.ker ((B (u : N)).comp C.subtype)

def restrictDual {C : Type*} [AddCommGroup C] (D : Submodule ℤ C) :
    Module.Dual ℤ C →+ Module.Dual ℤ D where
  toFun m := m.comp D.subtype
  map_zero' := by
    apply LinearMap.ext
    intro x
    rfl
  map_add' := by
    intro m n
    apply LinearMap.ext
    intro x
    rfl

def leftSquare (F : Type*) [Field F] {L Q : Type*}
    [AddCommGroup L] [AddCommGroup Q]
    (r : L →+ Q) (v : L) (a : L → ℤ) (identityCondition : Prop) : Prop :=
  let R := AddMonoidAlgebra F L
  let T := AddMonoidAlgebra F Q
  let b : R := 1 + AddMonoidAlgebra.single v 1
  let S := Localization.Away b
  let j : R →+* S := algebraMap R S
  ∃ (u : Sˣ) (ρ : S →+* T),
    (u : S) = j b ∧
    (∀ (m : L) (c : F),
      ρ (j (AddMonoidAlgebra.single m c)) = AddMonoidAlgebra.single (r m) c) ∧
    ρ (j (AddMonoidAlgebra.single v 1)) = 1 ∧
    (let alongMutation : L → T := fun m =>
       ρ (j (AddMonoidAlgebra.single m 1) * ((u ^ (a m) : Sˣ) : S))
     (∀ m : L,
       alongMutation m = AddMonoidAlgebra.single (r m) ((2 : F) ^ (a m))) ∧
     ((∀ m : L, alongMutation m = AddMonoidAlgebra.single (r m) 1) ↔
       identityCondition))

theorem main :
    ∀ (F : Type*) [Field F] [CharZero F]
      (I : Type*) [Fintype I] (Iuf : Set I)
      (N : Type*) [AddCommGroup N]
      (Nuf Ncirc : Submodule ℤ N)
      (e : Module.Basis I ℤ N) (euf : Module.Basis Iuf ℤ Nuf)
      (ec : Module.Basis I ℤ Ncirc)
      (d : I → ℕ),
      (∀ i, 0 < d i) →
      (∀ a : ℕ, (∀ i, a ∣ d i) → a ∣ 1) →
      (∀ i : Iuf, (euf i : N) = e i.1) →
      (∀ i : I, (ec i : N) = d i • e i) →
      ∀ (B : N →ₗ[ℤ] N →ₗ[ℤ] ℚ),
        (∀ x y : N, B x y = -B y x) →
        (∀ (x : Nuf) (y : Ncirc), ∃ z : ℤ, (z : ℚ) = B (x : N) (y : N)) →
        (∀ (x : N) (y : (Nuf ⊓ Ncirc : Submodule ℤ N)),
          ∃ z : ℤ, (z : ℚ) = B x (y : N)) →
        ∀ k : Iuf,
          ∃ (v : Module.Dual ℤ Ncirc) (aX : Module.Dual ℤ N),
            (∀ x : Ncirc, (v x : ℚ) = B (e k.1) (x : N)) ∧
            (∀ n : N, (aX n : ℚ) = -B n (ec k.1 : N)) ∧
            leftSquare F (restrictDual (orthogonalIn Nuf Ncirc B)) v
              (fun m => -(m (ec k.1))) False ∧
            leftSquare F Nuf.mkQ.toAddMonoidHom (e k.1) (fun n => aX n)
              (∀ n : N, B n (e k.1) = 0) := by
  sorry

end OMA.S_mo_429185
