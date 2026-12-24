import Mathlib.Logic.ExistsUnique

/-!
Source: https://mathoverflow.net/questions/456412
Credit: @Kay0k1

Strict completeness for fixed-object dg categories over F2 (hence
also the strict dg case of the higher multiplications). We use
integer cohomological grading, so differential has degree one.
Addition is encoded by the elementary abelian two-group laws;
the sign in Leibniz disappears. Associativity and units transport
along equalities of degrees. The diagram may be any small graph,
with no finiteness or nonemptiness assumption. The result supplies
a dg category, projections and unique factorization of every strict
cone. Diagrams with relations are included by forgetting the relations.
This is strict completeness, not completeness after localization
at quasi-equivalences, nor a claim about variable object sets.
-/

namespace OMA.S_mo_456412

structure DG (O : Type) where
  H : O → O → Int → Type
  z : ∀ {x y n}, H x y n
  add : ∀ {x y n}, H x y n → H x y n → H x y n
  unit : ∀ x, H x x 0
  mul : ∀ {x y w n m}, H x y n → H y w m → H x w (n+m)
  d : ∀ {x y n}, H x y n → H x y (n+1)
  az : ∀ {x y n} (a : H x y n), add a z = a
  aa : ∀ {x y n} (a : H x y n), add a a = z
  ac : ∀ {x y n} (a b : H x y n), add a b = add b a
  asoc : ∀ {x y n} (a b c : H x y n), add (add a b) c = add a (add b c)
  dl : ∀ {x y n} (a b : H x y n), d (add a b) = add (d a) (d b)
  dd : ∀ {x y n} (a : H x y n), d (d a) = z
  left : ∀ {x y w n m} (a b : H x y n) (c : H y w m),
    mul (add a b) c = add (mul a c) (mul b c)
  right : ∀ {x y w n m} (a : H x y n) (b c : H y w m),
    mul a (add b c) = add (mul a b) (mul a c)
  lu : ∀ {x y n} (a : H x y n), ((Int.zero_add n) ▸ mul (unit x) a : H x y n) = a
  ru : ∀ {x y n} (a : H x y n), ((Int.add_zero n) ▸ mul a (unit y) : H x y n) = a
  assoc : ∀ {x y w t n m k} (a : H x y n) (b : H y w m) (c : H w t k),
    ((Int.add_assoc n m k) ▸ mul (mul a b) c : H x t (n+(m+k))) = mul a (mul b c)
  deriv : ∀ {x y w n m} (a : H x y n) (b : H y w m),
    d (mul a b) = add ((show n+1+m = n+m+1 by omega) ▸ mul (d a) b)
      ((Int.add_assoc n m 1).symm ▸ mul a (d b))

variable {O : Type}

structure Map (A B : DG O) where
  f : ∀ {x y n}, A.H x y n → B.H x y n
  zero : ∀ x y n, f (A.z (x := x) (y := y) (n := n)) = B.z
  add : ∀ {x y n} (a b : A.H x y n), f (A.add a b) = B.add (f a) (f b)
  unit : ∀ x, f (A.unit x) = B.unit x
  mul : ∀ {x y w n m} (a : A.H x y n) (b : A.H y w m),
    f (A.mul a b) = B.mul (f a) (f b)
  d : ∀ {x y n} (a : A.H x y n), f (A.d a) = B.d (f a)

def Cone {I : Type} {D : I → DG O} {E : I → I → Type}
    (F : ∀ i j, E i j → Map (D i) (D j)) {A : DG O} (p : ∀ i, Map A (D i)) : Prop :=
  ∀ i j e x y n (a : A.H x y n), (F i j e).f ((p i).f a) = (p j).f a

theorem main :
    ∀ (X I : Type) (D : I → DG X) (E : I → I → Type)
      (F : ∀ i j, E i j → Map (D i) (D j)),
      ∃ (L : DG X) (p : ∀ i, Map L (D i)), Cone F p ∧
        ∀ (A : DG X) (q : ∀ i, Map A (D i)), Cone F q →
          ∃! u : Map A L, ∀ i x y n (a : A.H x y n), (p i).f (u.f a) = (q i).f a := by
  sorry

end OMA.S_mo_456412
