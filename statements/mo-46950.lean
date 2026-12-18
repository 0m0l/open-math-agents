import Mathlib

/-!
# Group rings of infinite products of groups

Source: https://mathoverflow.net/questions/46950
Credit: @zarnab222-dev

The question recalls: for the case of a finite family, we have R[G x H] = R[G][H], and for commutative R we have
R[G x H] = R[G] (x) R[H]; it then asks for a construction that works for infinite products.
This states both recalled isomorphisms for arbitrary groups G, H: a ring isomorphism
R[G x H] = (R[G])[H] for every ring R, and an R-algebra isomorphism R[G x H] = R[G] (x)_R R[H] for every
commutative ring R. Group rings are Mathlib's MonoidAlgebra and the tensor product is over R.
-/

namespace OMA.S_mo_46950

theorem main :
    (∀ (R G H : Type) [Ring R] [Group G] [Group H],
      Nonempty (MonoidAlgebra R (G × H) ≃+* MonoidAlgebra (MonoidAlgebra R G) H)) ∧
    (∀ (R G H : Type) [CommRing R] [Group G] [Group H],
      Nonempty (MonoidAlgebra R (G × H) ≃ₐ[R]
        TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H))) := by
  sorry

end OMA.S_mo_46950
