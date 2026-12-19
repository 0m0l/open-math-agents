import Mathlib

/-!
# Action of Lusztig braid group operators on the locally finite part
Source: https://mathoverflow.net/questions/476796

The question asks whether the individual cyclic adjoint modules in the Peter–Weyl
decomposition are invariant under Lusztig's braid operators. The answer is no
already for the split Drinfel'd–Jimbo quantum group of type A₁ over ℚ at the
non-root-of-unity parameter q = 3.

We present U₃(sl₂) with its two root generators and its mutually inverse toral
generators K and K⁻¹. With Δ(E) = E ⊗ 1 + K ⊗ E and
Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F, the indicated operators are the left adjoint actions
of these four algebra generators. Their smallest stable submodule containing
K⁻¹ is therefore the cyclic adjoint module. Its generator corresponds to twice
the fundamental dominant weight, which is the simple root in type A₁. The
theorem asserts local finiteness and excludes K from that module. The simple
Lusztig braid operator acts by the simple reflection on the torus, so K is
precisely the image of K⁻¹ under this operator. The source page has no answer.
-/

namespace OMA.S_mo_476796

inductive Generator
  | e | f | k | kinv
  deriving DecidableEq

abbrev Free := FreeAlgebra ℚ Generator

def freeGen (g : Generator) : Free := FreeAlgebra.ι ℚ g

inductive Relations : Free → Free → Prop
  | k_kinv : Relations (freeGen .k * freeGen .kinv) 1
  | kinv_k : Relations (freeGen .kinv * freeGen .k) 1
  | k_e : Relations (freeGen .k * freeGen .e) (9 • (freeGen .e * freeGen .k) : Free)
  | k_f : Relations (freeGen .k * freeGen .f) ((1 / 9 : ℚ) • (freeGen .f * freeGen .k))
  | e_f : Relations (freeGen .e * freeGen .f - freeGen .f * freeGen .e)
      ((3 / 8 : ℚ) • (freeGen .k - freeGen .kinv))

abbrev QuantumGroup := RingQuot Relations

def gen (g : Generator) : QuantumGroup := RingQuot.mkAlgHom ℚ Relations (freeGen g)

def adj (g : Generator) (x : QuantumGroup) : QuantumGroup :=
  match g with
  | .e => gen .e * x - gen .k * x * gen .kinv * gen .e
  | .f => (gen .f * x - x * gen .f) * gen .k
  | .k => gen .k * x * gen .kinv
  | .kinv => gen .kinv * x * gen .k

def Cyclic : Submodule ℚ QuantumGroup :=
  sInf {V : Submodule ℚ QuantumGroup |
    gen .kinv ∈ V ∧ ∀ g x, x ∈ V → adj g x ∈ V}

theorem main : Module.Finite ℚ Cyclic ∧ gen .k ∉ Cyclic := by
  sorry

end OMA.S_mo_476796
