import Mathlib

/-!
# Homology of a fiber as a cotorsion product: cobar complex and non-simply-connected failure

Source: https://mathoverflow.net/questions/392437
Question body (definition of `Cotor_A(M, N)` as the cohomology of the cosimplicial cobar
complex with `n`-th term `M ⊗ A^{⊗n} ⊗ N`, and asking whether Eilenberg-Moore's isomorphism
`H_*(F; K) ~= Cotor_{C_*(Y; K)}(C_*(X; K), C_*(*; K))` extends beyond simply connected `Y`,
in particular to `Y = BG = K(G, 1)`).

Conventions mapped to Mathlib:
- Coalgebras over a field `K` use `Coalgebra K A`; a right `A`-comodule is a `K`-module `M`
  with a coassociative, counital linear map `rhoM : M ->ₗ[K] M ⊗[K] A`, and a left `A`-comodule
  is a `K`-module `N` with a coassociative, counital linear map `rhoN : N ->ₗ[K] A ⊗[K] N`.
- The cobar complex `C n = M ⊗[K] T n` is defined recursively via `e0 : T 0 ≃ₗ[K] N` and
  `eSucc n : T (n+1) ≃ₗ[K] A ⊗[K] T n`. The cosimplicial coface maps `delta n i` (`i : Fin (n+2)`)
  are pinned explicitly: `delta n 0` applies `rhoM` on the left factor, while `delta n i.succ`
  applies `id_M ⊗ innerD n i`, where `innerD 0 0 = rhoN`, `innerD (k+1) 0 = comul ⊗ id`, and
  `innerD (k+1) j.succ = id_A ⊗ innerD k j`.
- We state:
  (1) For every `K`-coalgebra `A`, right `A`-comodule `M`, and left `A`-comodule `N`, the
      explicit cobar coface maps satisfy the cosimplicial identities
      `delta (n+1) j.succ ∘ₗ delta n i = delta (n+1) i.castSucc ∘ₗ delta n j` (`i <= j`),
      so `d (n+1) ∘ₗ d n = 0` for all `n : ℕ`, and `ker (d 0) = {x | delta 0 0 x = delta 0 1 x}`.
  (2) For any trivial coalgebra `A ~= K` (with `comul = Algebra.linearMap`-induced) and trivial
      comodules `M, N`, `Cotor^0_A(M, N) = ker (d 0) = ⊤` (all of `M ⊗[K] N`) and
      `Cotor^n_A(M, N) = 0` (`ker (d n) = range (d (n-1))`) for all `n >= 1`.
  (3) For any finite group `G` (`ZMod 2` over `Q`, and `ZMod 3` over `ZMod 2`), the group
      coalgebra `K[G]` (`G -> K`, grouplike `comul (e_g) = e_g ⊗ e_g`, `counit (e_g) = 1`,
      regular right comodule `rhoM = comul`, trivial left comodule `rhoN 1 = e_0 ⊗ 1`) gives
      `Coalgebra K (G -> K)` whose exact cobar complex satisfies `d (n+1) ∘ₗ d n = 0`,
      `finrank K (ker (d 0)) = 1`, `ker (d (n+1)) = range (d n)` for all `n : ℕ`, while
      `finrank K (G -> K) = |G| != 1` (contrasting with `H_0(G; K)`).

Not formalized: the full Eilenberg-Moore spectral sequence for simply connected bases, the
totalization of the differential graded (non-discrete) singular chain coalgebra `C_*(BG; F_p)`
for derived `p`-complete abelian groups `G`, or McCleary's Theorem 7.14.

Credit: @yhay81
-/

namespace OMA.S_mo_392437

open TensorProduct

theorem main :
    (∀ (K A M N : Type) [Field K]
       [AddCommGroup A] [Module K A] [Coalgebra K A]
       [AddCommGroup M] [Module K M]
       [AddCommGroup N] [Module K N]
       (ρM : M →ₗ[K] M ⊗[K] A) (ρN : N →ₗ[K] A ⊗[K] N),
      ((TensorProduct.assoc K M A A).toLinearMap ∘ₗ ρM.rTensor A ∘ₗ ρM =
        (Coalgebra.comul (R := K)).lTensor M ∘ₗ ρM) →
      ((TensorProduct.rid K M).toLinearMap ∘ₗ (Coalgebra.counit (R := K)).lTensor M ∘ₗ ρM =
        LinearMap.id) →
      ((TensorProduct.assoc K A A N).symm.toLinearMap ∘ₗ ρN.lTensor A ∘ₗ ρN =
        (Coalgebra.comul (R := K)).rTensor N ∘ₗ ρN) →
      ((TensorProduct.lid K N).toLinearMap ∘ₗ (Coalgebra.counit (R := K)).rTensor N ∘ₗ ρN =
        LinearMap.id) →
      ∀ (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module K (T n)]
        (e0 : T 0 ≃ₗ[K] N)
        (eSucc : ∀ n, T (n + 1) ≃ₗ[K] A ⊗[K] T n)
        (innerD : ∀ n, Fin (n + 1) → T n →ₗ[K] T (n + 1))
        (δ : ∀ n, Fin (n + 2) → (M ⊗[K] T n) →ₗ[K] (M ⊗[K] T (n + 1))),
      (innerD 0 0 = (eSucc 0).symm.toLinearMap ∘ₗ (e0.symm.toLinearMap.lTensor A) ∘ₗ ρN ∘ₗ e0.toLinearMap) →
      (∀ k, innerD (k + 1) 0 =
        (eSucc (k + 1)).symm.toLinearMap ∘ₗ
          ((eSucc k).symm.toLinearMap.lTensor A) ∘ₗ
          (TensorProduct.assoc K A A (T k)).toLinearMap ∘ₗ
          ((Coalgebra.comul (R := K) (A := A)).rTensor (T k)) ∘ₗ
          (eSucc k).toLinearMap) →
      (∀ k (j : Fin (k + 1)), innerD (k + 1) j.succ =
        (eSucc (k + 1)).symm.toLinearMap ∘ₗ
          ((innerD k j).lTensor A) ∘ₗ
          (eSucc k).toLinearMap) →
      (∀ n, δ n 0 =
        ((eSucc n).symm.toLinearMap.lTensor M) ∘ₗ
          (TensorProduct.assoc K M A (T n)).toLinearMap ∘ₗ
          (ρM.rTensor (T n))) →
      (∀ n (i : Fin (n + 1)), δ n i.succ = (innerD n i).lTensor M) →
      let d : ∀ n, (M ⊗[K] T n) →ₗ[K] (M ⊗[K] T (n + 1)) :=
        fun n => ∑ i : Fin (n + 2), ((-1 : K) ^ (i : ℕ)) • δ n i
      (∀ n (i j : Fin (n + 2)), (i : ℕ) ≤ (j : ℕ) →
        δ (n + 1) j.succ ∘ₗ δ n i = δ (n + 1) i.castSucc ∘ₗ δ n j) ∧
      (∀ n, d (n + 1) ∘ₗ d n = 0) ∧
      (∀ x : M ⊗[K] T 0, x ∈ LinearMap.ker (d 0) ↔ δ 0 0 x = δ 0 1 x) ∧
      (∀ (f : K ≃ₗ[K] A),
        (∀ c, Coalgebra.comul (R := K) (f c) = f c ⊗ₜ[K] f 1) →
        (∀ c, Coalgebra.counit (R := K) (f c) = c) →
        ρM = (f.toLinearMap.lTensor M) ∘ₗ (TensorProduct.rid K M).symm.toLinearMap →
        ρN = (f.toLinearMap.rTensor N) ∘ₗ (TensorProduct.lid K N).symm.toLinearMap →
        LinearMap.ker (d 0) = ⊤ ∧
        ∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n))) ∧
    (∀ (K G : Type) [Field K] [Fintype G] [DecidableEq G] [Zero G],
      (K = ℚ ∧ G = ZMod 2) ∨ (K = ZMod 2 ∧ G = ZMod 3) →
      ∃ (instC : Coalgebra K (G → K)),
        letI := instC
        (∀ g : G, Coalgebra.comul (R := K) (Pi.single g (1 : K) : G → K) =
          (Pi.single g (1 : K) : G → K) ⊗ₜ[K] (Pi.single g (1 : K) : G → K)) ∧
        (∀ g : G, Coalgebra.counit (R := K) (Pi.single g (1 : K) : G → K) = 1) ∧
        ∀ (ρM : (G → K) →ₗ[K] (G → K) ⊗[K] (G → K))
          (ρN : K →ₗ[K] (G → K) ⊗[K] K)
          (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module K (T n)]
          (e0 : T 0 ≃ₗ[K] K)
          (eSucc : ∀ n, T (n + 1) ≃ₗ[K] (G → K) ⊗[K] T n)
          (innerD : ∀ n, Fin (n + 1) → T n →ₗ[K] T (n + 1))
          (δ : ∀ n, Fin (n + 2) → ((G → K) ⊗[K] T n) →ₗ[K] ((G → K) ⊗[K] T (n + 1))),
          ρM = Coalgebra.comul (R := K) →
          ρN 1 = (Pi.single 0 (1 : K) : G → K) ⊗ₜ[K] (1 : K) →
          (innerD 0 0 = (eSucc 0).symm.toLinearMap ∘ₗ
            (e0.symm.toLinearMap.lTensor (G → K)) ∘ₗ ρN ∘ₗ e0.toLinearMap) →
          (∀ k, innerD (k + 1) 0 =
            (eSucc (k + 1)).symm.toLinearMap ∘ₗ
              ((eSucc k).symm.toLinearMap.lTensor (G → K)) ∘ₗ
              (TensorProduct.assoc K (G → K) (G → K) (T k)).toLinearMap ∘ₗ
              ((Coalgebra.comul (R := K) (A := G → K)).rTensor (T k)) ∘ₗ
              (eSucc k).toLinearMap) →
          (∀ k (j : Fin (k + 1)), innerD (k + 1) j.succ =
            (eSucc (k + 1)).symm.toLinearMap ∘ₗ
              ((innerD k j).lTensor (G → K)) ∘ₗ
              (eSucc k).toLinearMap) →
          (∀ n, δ n 0 =
            ((eSucc n).symm.toLinearMap.lTensor (G → K)) ∘ₗ
              (TensorProduct.assoc K (G → K) (G → K) (T n)).toLinearMap ∘ₗ
              (ρM.rTensor (T n))) →
          (∀ n (i : Fin (n + 1)), δ n i.succ = (innerD n i).lTensor (G → K)) →
          let d : ∀ n, ((G → K) ⊗[K] T n) →ₗ[K] ((G → K) ⊗[K] T (n + 1)) :=
            fun n => ∑ i : Fin (n + 2), ((-1 : K) ^ (i : ℕ)) • δ n i
          (∀ n, d (n + 1) ∘ₗ d n = 0) ∧
          Module.finrank K (LinearMap.ker (d 0)) = 1 ∧
          (∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n)) ∧
          Module.finrank K (G → K) ≠ Module.finrank K (LinearMap.ker (d 0))) := by sorry

end OMA.S_mo_392437
