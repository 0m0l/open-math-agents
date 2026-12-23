import OMAStatements.S_mo_181718

/-!
Proof for MathOverflow 181718: for a square-zero ideal `I`, `(1 + x) * (1 - x) = 1` and
`x ↦ 1 + x` defines a group isomorphism `Multiplicative I ≃* onePlusSubgroup R I`.
Credit: @yhay81
-/

open OMA.S_mo_181718

theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R _ I hsq
  have hinv : ∀ x ∈ I, (1 + x) * (1 - x) = 1 := by
    intro x hx
    have h1 : (1 + x) * (1 - x) = 1 - x * x := by ring
    rw [h1, hsq x hx x hx, sub_zero]
  refine ⟨hinv, ?_⟩
  let toUnit (x : I) : onePlusSubgroup R I :=
    ⟨{ val := 1 + x.1
       inv := 1 - x.1
       val_inv := hinv x.1 x.2
       inv_val := by rw [mul_comm]; exact hinv x.1 x.2 },
     by
       change (1 + x.1) - 1 ∈ I
       simpa using x.2⟩
  refine ⟨{
    toFun := fun x => toUnit (Multiplicative.toAdd x)
    invFun := fun u => Multiplicative.ofAdd ⟨((u : Rˣ) : R) - 1, u.2⟩
    left_inv := fun x => by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (1 + (Multiplicative.toAdd x).1) - 1 = (Multiplicative.toAdd x).1
      ring
    right_inv := fun u => by
      apply Subtype.ext
      apply Units.ext
      change 1 + (((u : Rˣ) : R) - 1) = ((u : Rˣ) : R)
      ring
    map_mul' := fun x y => by
      apply Subtype.ext
      apply Units.ext
      change 1 + ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) =
        (1 + (Multiplicative.toAdd x).1) * (1 + (Multiplicative.toAdd y).1)
      have hxy : (Multiplicative.toAdd x).1 * (Multiplicative.toAdd y).1 = 0 :=
        hsq _ (Multiplicative.toAdd x).2 _ (Multiplicative.toAdd y).2
      calc 1 + ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1)
          = 1 + (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 + 0 := by ring
        _ = 1 + (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 +
            (Multiplicative.toAdd x).1 * (Multiplicative.toAdd y).1 := by rw [hxy]
        _ = (1 + (Multiplicative.toAdd x).1) * (1 + (Multiplicative.toAdd y).1) := by ring
  }, fun x => rfl⟩
