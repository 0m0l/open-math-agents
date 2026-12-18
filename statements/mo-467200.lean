import Mathlib

namespace OMA.S_mo_467200

abbrev CechAlexander (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (n : ℕ) :=
  PiTensorProduct R (fun _ : Fin (n + 1) => A)

abbrev TotalComplex (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :=
  DirectSum ℕ (CechAlexander R A)

def splice {A : Type*} [Mul A] {p q : ℕ}
    (f : Fin (p + 1) → A) (g : Fin (q + 1) → A) (k : Fin (p + q + 1)) : A :=
  if hlt : k.1 < p then f ⟨k.1, by omega⟩
  else if heq : k.1 = p then f ⟨p, by omega⟩ * g ⟨0, by omega⟩
  else g ⟨k.1 - p, by omega⟩

theorem main : ∀ (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A],
    ∃ (d : TotalComplex R A →ₗ[R] TotalComplex R A)
      (mul : TotalComplex R A →ₗ[R] TotalComplex R A →ₗ[R] TotalComplex R A),
      let ι := DirectSum.lof R ℕ (CechAlexander R A)
      let unit : TotalComplex R A := ι 0 (PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))
      (∀ (n : ℕ) (f : Fin (n + 1) → A),
        d (ι n (PiTensorProduct.tprod R f)) =
          ι (n + 1) (∑ k : Fin (n + 2),
            ((-1 : ℤ) ^ (k : ℕ) : R) • PiTensorProduct.tprod R (k.insertNth (1 : A) f))) ∧
      (∀ x : TotalComplex R A, d (d x) = 0) ∧
      (∀ (p q : ℕ) (f : Fin (p + 1) → A) (g : Fin (q + 1) → A),
        mul (ι p (PiTensorProduct.tprod R f)) (ι q (PiTensorProduct.tprod R g)) =
          ι (p + q) (PiTensorProduct.tprod R (splice f g))) ∧
      (∀ x y z : TotalComplex R A, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x : TotalComplex R A, mul unit x = x) ∧
      (∀ x : TotalComplex R A, mul x unit = x) ∧
      (∀ (p q : ℕ) (x : CechAlexander R A p) (y : CechAlexander R A q),
        d (mul (ι p x) (ι q y)) =
          mul (d (ι p x)) (ι q y) + ((-1 : ℤ) ^ p : R) • mul (ι p x) (d (ι q y))) ∧
      (∀ (d' : TotalComplex R A →ₗ[R] TotalComplex R A)
         (mul' : TotalComplex R A →ₗ[R] TotalComplex R A →ₗ[R] TotalComplex R A),
        (∀ (n : ℕ) (f : Fin (n + 1) → A),
          d' (ι n (PiTensorProduct.tprod R f)) =
            ι (n + 1) (∑ k : Fin (n + 2),
              ((-1 : ℤ) ^ (k : ℕ) : R) • PiTensorProduct.tprod R (k.insertNth (1 : A) f))) →
        (∀ (p q : ℕ) (f : Fin (p + 1) → A) (g : Fin (q + 1) → A),
          mul' (ι p (PiTensorProduct.tprod R f)) (ι q (PiTensorProduct.tprod R g)) =
            ι (p + q) (PiTensorProduct.tprod R (splice f g))) →
        d' = d ∧ mul' = mul) := by
  sorry

end OMA.S_mo_467200
