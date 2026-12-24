import Mathlib.LinearAlgebra.Span.Basic

/-!
Source: https://mathoverflow.net/questions/291063
Credit: @Kay0k1

The relative derived Hom interpretation, in syzygy coordinates. Use
the exact structure of K-split sequences of (g,K)-modules and a relative
projective resolution P of the trivial module, for example the induced
relative Chevalley-Eilenberg resolution. In degree n write N,P,M for
terms n+1,n,n-1, and Z for the nth syzygy. The differential P to M
factors as q followed by j. At degree zero take M zero, Z trivial.

The family of operators indexed by I includes both the infinitesimal
and K actions; only intertwining is needed. A chain map into V[n] is
a cocycle, and chain homotopy is addition of a boundary. We identify
these Hom classes bijectively with maps Z to V modulo restrictions
of maps M to V, constructing descent through a merely linear splitting
and proving equivariance without assuming an equivariant splitting.

This computes the resolution model of relative derived Hom. The
construction and relative projectivity of the standard resolution and
the induction adjunction with alternating K-cochains are not formalized.
-/

namespace OMA.S_mo_291063

variable {F I N P Z M V : Type} [Field F]
  [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P]
  [AddCommGroup Z] [Module F Z] [AddCommGroup M] [Module F M]
  [AddCommGroup V] [Module F V]

def Inter (a : I → P →ₗ[F] P) (b : I → V →ₗ[F] V) (f : P →ₗ[F] V) : Prop :=
  ∀ i x, f (a i x) = b i (f x)

abbrev Maps (a : I → P →ₗ[F] P) (b : I → V →ₗ[F] V) :=
  {f : P →ₗ[F] V // Inter a b f}

abbrev Cycles (a : I → P →ₗ[F] P) (b : I → V →ₗ[F] V) (d : N →ₗ[F] P) :=
  {f : P →ₗ[F] V // Inter a b f ∧ ∀ y, f (d y) = 0}

def Homotopic (m : I → M →ₗ[F] M) (b : I → V →ₗ[F] V)
    (d : P →ₗ[F] M) (f g : P →ₗ[F] V) : Prop :=
  ∃ h : Maps m b, ∀ x, f x = g x + h.val (d x)

theorem main :
    ∀ (F I N P Z M V : Type) [Field F]
      [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P]
      [AddCommGroup Z] [Module F Z] [AddCommGroup M] [Module F M]
      [AddCommGroup V] [Module F V]
      (a : I → P →ₗ[F] P) (z : I → Z →ₗ[F] Z)
      (m : I → M →ₗ[F] M) (b : I → V →ₗ[F] V)
      (d : N →ₗ[F] P) (q : P →ₗ[F] Z) (j : Z →ₗ[F] M),
      Inter a z q → Inter z m j → Function.Injective j →
      (∀ x, q x = 0 ↔ ∃ y, d y = x) →
      (∃ s : Z →ₗ[F] P, ∀ x, q (s x) = x) →
      ∃ e : Maps z b ≃ Cycles a b d,
        (∀ f x, (e f).val x = f.val (q x)) ∧
        (∀ f g : Maps z b, Homotopic m b j f.val g.val ↔
          Homotopic m b (j.comp q) (e f).val (e g).val) ∧
        Nonempty (Quot (fun f g : Maps z b => Homotopic m b j f.val g.val) ≃
          Quot (fun f g : Cycles a b d => Homotopic m b (j.comp q) f.val g.val)) := by
  sorry

end OMA.S_mo_291063
