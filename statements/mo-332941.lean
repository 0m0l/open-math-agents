import Mathlib

/-!
Source: https://mathoverflow.net/questions/332941
Credit: @Kay0k1

Exact classification and unique extension of morphisms of the multiplicative
group G_m (coordinate Hopf algebra R[T, T^-1] = AddMonoidAlgebra R Z) over
any integral domain R:
(1) Every unit u in (AddMonoidAlgebra R Z)^x is a single monomial r * T^n for
    r in R^x and n in Z;
(2) Every normalized unit (counit sum = 1, i.e., a group-scheme homomorphism
    G_m -> G_m) equals T^n for a unique n in Z;
(3) Unique extension from any integral domain base change R ->+* S (such as
    localization R ->+* R_s on a dense open D(s) or R ->+* Frac(R)): every
    normalized unit u in S[T, T^-1]^x extends uniquely to a normalized unit
    v in R[T, T^-1]^x mapping to u under the induced ring homomorphism.
Covers the split torus G_m case of extending semiabelian homomorphisms; does
not prove the general abelian-variety Neron mapping property over normal schemes.
-/

namespace OMA.S_mo_332941

open AddMonoidAlgebra

theorem main :
  (∀ {R : Type*} [CommRing R] [IsDomain R] (u : (AddMonoidAlgebra R ℤ)ˣ),
    ∃ (r : Rˣ) (n : ℤ), (u : AddMonoidAlgebra R ℤ) = single n (r : R)) ∧
  (∀ {R : Type*} [CommRing R] [IsDomain R] (u : (AddMonoidAlgebra R ℤ)ˣ),
    (u : AddMonoidAlgebra R ℤ).coeff.sum (fun _ c => c) = 1 →
    ∃! n : ℤ, (u : AddMonoidAlgebra R ℤ) = single n (1 : R)) ∧
  (∀ {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (ι : R →+* S) (u : (AddMonoidAlgebra S ℤ)ˣ),
    (u : AddMonoidAlgebra S ℤ).coeff.sum (fun _ c => c) = 1 →
    ∃! v : (AddMonoidAlgebra R ℤ)ˣ,
      (v : AddMonoidAlgebra R ℤ).coeff.sum (fun _ c => c) = 1 ∧
      AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp ι)
        (AddMonoidAlgebra.of S ℤ) (fun _ _ => Commute.all _ _) (v : AddMonoidAlgebra R ℤ) =
        (u : AddMonoidAlgebra S ℤ)) := by
  sorry

end OMA.S_mo_332941
