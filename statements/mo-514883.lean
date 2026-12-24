import Mathlib

/-!
# Restrictions of Free Group Automorphisms to Characteristic Subgroups

Source: https://mathoverflow.net/questions/514883
Credit: @kent234535

Let $F$ be a finitely generated free group, $\varphi \in \operatorname{Aut}(F)$, and
$N \le F$ a finite-index characteristic subgroup. Can qualitative properties of
$\varphi|_N^{\mathrm{ab}}$ (such as its eigenvalues or having finite order) be
inferred from those of $\varphi^{\mathrm{ab}}$ (for instance, if $(\varphi^{\mathrm{ab}})^k = I$)?

Formalization notes:
* We state the concrete universal test case where $\varphi^{\mathrm{ab}} = \mathrm{id}$
  (so $M = I$ satisfies $M^1 = I$ and has all eigenvalues equal to $1$): for every
  rank $n$, every automorphism $\varphi$ of `FreeGroup (Fin n)` with
  `Abelianization.map φ.toMonoidHom = MonoidHom.id _`, and every finite-index
  characteristic subgroup `N`, any restriction `φN : N →* N` of `φ` satisfies either
  that `Abelianization.map φN` has finite order (some positive iterate is `id`), or
  that every real eigenvalue of its dual on `Additive (Abelianization N) →+ ℝ` has
  absolute value `≤ 1`.
* We disprove this statement in the proof file (with `n = 3`, $\varphi \in IA(F_3)$,
  and $N = \ker(F_3 \to (\mathbb{Z}/2\mathbb{Z})^3)$, obtaining eigenvalue $3 + 2\sqrt{2} > 1$
  and infinite order). The open-ended follow-up question asking how strong additional
  assumptions on $\varphi$ must be is outside scope.
-/

namespace OMA.S_mo_514883

theorem main :
    ∀ (n : ℕ) (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)),
      Abelianization.map φ.toMonoidHom = MonoidHom.id _ →
      ∀ (N : Subgroup (FreeGroup (Fin n))) [N.Characteristic] [N.FiniteIndex],
        ∀ (φN : N →* N), (∀ x : N, (φN x : FreeGroup (Fin n)) = φ x) →
          (∃ m : ℕ, 0 < m ∧ ∀ x : Abelianization N, (Abelianization.map φN)^[m] x = x) ∨
          (∀ (v : Additive (Abelianization N) →+ ℝ) (lam : ℝ),
            v ≠ 0 →
            (∀ x : Additive (Abelianization N),
              v ((Abelianization.map φN).toAdditive x) = lam * v x) →
            |lam| ≤ 1) := by
  sorry

end OMA.S_mo_514883
