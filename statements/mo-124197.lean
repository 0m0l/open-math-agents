import Mathlib.Init

/-!
# A kernel for the McKay tensor product (MathOverflow 124197)

Work in the six-functor calculus of isomorphism classes of complexes, not
Grothendieck groups. The four factors are Y (the resolution) and three
copies of [M/G]. Thus complexes on the last three factors carry three
independent equivariant actions. On the first two copies Q is the inverse
McKay kernel and on the last P is the forward universal-family kernel.

For every pair of inputs the transported tensor is a single integral
transform on the equivariant triple product. Its kernel is obtained by
pulling Q,Q,P to the fourfold product, deriving their tensor product and
integrating out Y. This kernel is independent of the inputs.

The statement is uniform in the kernel calculus. up means derived pullback
along a projection forgetting factors, down derived pushforward (including
invariants on forgotten quotient factors), mul derived tensor. One can work
in quasi-coherent complexes to allow nonproper projections. We use only
projection identities, flat base change on product squares, and tensor laws.
The equality is at object-isomorphism level, without choosing natural
isomorphisms or enhancements.
-/

namespace OMA.S_mo_124197

abbrev Shape := Bool × Bool × Bool × Bool
abbrev y : Shape := (true,false,false,false)
abbrev a : Shape := (false,true,false,false)
abbrev b : Shape := (false,false,true,false)
abbrev c : Shape := (false,false,false,true)
abbrev ya : Shape := (true,true,false,false)
abbrev yb : Shape := (true,false,true,false)
abbrev yc : Shape := (true,false,false,true)
abbrev yab : Shape := (true,true,true,false)
abbrev abc : Shape := (false,true,true,true)
abbrev full : Shape := (true,true,true,true)

abbrev meet (i j : Shape) : Shape :=
  (i.1 && j.1, i.2.1 && j.2.1, i.2.2.1 && j.2.2.1, i.2.2.2 && j.2.2.2)
abbrev join (i j : Shape) : Shape :=
  (i.1 || j.1, i.2.1 || j.2.1, i.2.2.1 || j.2.2.1, i.2.2.2 || j.2.2.2)

structure Calc where
  D : Shape → Type
  up : ∀ i j, meet i j = i → D i → D j
  down : ∀ i j, meet i j = i → D j → D i
  mul : ∀ {i}, D i → D i → D i
  assoc : ∀ {i} (u v w : D i), mul (mul u v) w = mul u (mul v w)
  comm : ∀ {i} (u v : D i), mul u v = mul v u
  pull : ∀ {i j k} {ij : meet i j = i} {jk : meet j k = j} (ik : meet i k = i)
      (u : D i), up j k jk (up i j ij u) = up i k ik u
  push : ∀ {i j k} {ij : meet i j = i} {jk : meet j k = j} (ik : meet i k = i)
      (u : D k), down i j ij (down j k jk u) = down i k ik u
  tensor : ∀ {i j} {ij : meet i j = i} (u v : D i),
      up i j ij (mul u v) = mul (up i j ij u) (up i j ij v)
  proj : ∀ {i j} {ij : meet i j = i} (u : D j) (v : D i),
      mul (down i j ij u) v = down i j ij (mul u (up i j ij v))
  base : ∀ {i j k l} {ij : meet i j = i} {ik : meet i k = i}
      (jl : meet j l = j) (kl : meet k l = k) (_ : meet j k = i) (_ : join j k = l)
      (u : D j), up i k ik (down i j ij u) = down k l kl (up j l jl u)

abbrev kernel (C : Calc) (Q₁ : C.D ya) (Q₂ : C.D yb) (P : C.D yc) : C.D abc :=
  C.down abc full rfl (C.mul
    (C.mul (C.up ya full rfl Q₁) (C.up yb full rfl Q₂)) (C.up yc full rfl P))

theorem main : ∀ (C : Calc) (Q₁ : C.D ya) (Q₂ : C.D yb) (P : C.D yc)
    (A : C.D a) (B : C.D b),
    C.down c yc rfl (C.mul (C.up y yc rfl (C.mul
      (C.down y ya rfl (C.mul (C.up a ya rfl A) Q₁))
      (C.down y yb rfl (C.mul (C.up b yb rfl B) Q₂)))) P) =
    C.down c abc rfl (C.mul (kernel C Q₁ Q₂ P)
      (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) := by
  sorry

end OMA.S_mo_124197
