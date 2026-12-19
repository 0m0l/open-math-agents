import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# mo-225740: Geometric Interpretation of the Iwahori–Hecke Algebra of a Weyl Group

For type $A_{n-1}$ (Weyl group $W = S_n$), the Iwahori–Hecke algebra $\mathcal{H}_n(q)$
admits a canonical geometric realization over any finite field $\mathbb{F}_q$ as the
$\mathrm{GL}_n(\mathbb{F}_q)$-equivariant convolution algebra of incidence operators
$T_{s_i}$ on the complete flag variety $\mathrm{Fl}_n(\mathbb{F}_q) = \mathrm{GL}_n(\mathbb{F}_q)/B$.

We formalize:
1. Complete flags in $F^n$ and the natural $\mathrm{GL}_n(F)$-action.
2. The geometric incidence operators $T_{s_i} \in \mathrm{End}_{\mathbb{Z}}(\mathbb{Z}[\mathrm{Fl}_n(F)])$.
3. $\mathrm{GL}_n(F)$-equivariance, the quadratic relation $T_{s_i}^2 = (q - 1) T_{s_i} + q \cdot 1$,
   far commutation, and the braid relation $T_{s_i} T_{s_{i+1}} T_{s_i} = T_{s_{i+1}} T_{s_i} T_{s_{i+1}}$.
4. For $n = 2$ ($\mathrm{Fl}_2(F) \cong \mathbb{P}^1(F)$), the exact rank-$2$ isomorphism:
   every $\mathrm{GL}_2(F)$-equivariant endomorphism of $\mathbb{Z}[\mathrm{Fl}_2(F)]$ is
   uniquely a $\mathbb{Z}$-linear combination $a \cdot 1 + b \cdot T_{s_0}$.
5. Specialization at $q = 1$: the adjacent transpositions in $\mathbb{Z}[S_n]$ satisfy the
   exact same relations with $q = 1$.
-/

namespace OMA.S_mo_225740

/-- A complete flag $0 = V_0 \subset V_1 \subset \cdots \subset V_n = F^n$ in $F^n$. -/
structure CompleteFlag (F : Type*) [Field F] (n : ℕ) where
  subspace : Fin (n + 1) → Submodule F (Fin n → F)
  mono : Monotone subspace
  finrank_eq : ∀ k : Fin (n + 1), Module.finrank F (subspace k) = k.val

/-- Natural left action of $\mathrm{GL}_n(F)$ on complete flags. -/
def flagAction {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (V : CompleteFlag F n) : CompleteFlag F n where
  subspace k := Submodule.map g.toLinearMap (V.subspace k)
  mono _ _ h := Submodule.map_mono (V.mono h)
  finrank_eq k := by
    rw [LinearEquiv.finrank_map_eq, V.finrank_eq]

/-- Two complete flags are $s_i$-adjacent if they agree at every step except $i + 1$,
where their subspaces differ. -/
def AdjFlag {F : Type*} [Field F] {n : ℕ} (i : Fin (n - 1))
    (V W : CompleteFlag F n) : Prop :=
  (∀ k : Fin (n + 1), k.val ≠ i.val + 1 → V.subspace k = W.subspace k) ∧
    V.subspace ⟨i.val + 1, by omega⟩ ≠ W.subspace ⟨i.val + 1, by omega⟩

/-- The finite set of flags $s_i$-adjacent to $V$. -/
noncomputable def adjFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin (n - 1)) (V : CompleteFlag F n) : Finset (CompleteFlag F n) :=
  haveI : Finite (CompleteFlag F n) :=
    Finite.of_injective
      (fun U : CompleteFlag F n => fun k : Fin (n + 1) => (U.subspace k : Set (Fin n → F)))
      (fun U W h => by
        cases U; cases W; congr 1; funext k; exact SetLike.coe_injective (congrFun h k))
  (Set.toFinite {W : CompleteFlag F n | AdjFlag i V W}).toFinset

/-- The geometric Iwahori–Hecke incidence operator $T_{s_i}$ on $\mathbb{Z}[\mathrm{Fl}_n(F)]$. -/
noncomputable def heckeOp {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin (n - 1)) : Module.End ℤ (CompleteFlag F n → ℤ) where
  toFun f V := ∑ W ∈ adjFinset i V, f W
  map_add' f g := by
    funext V
    exact Finset.sum_add_distrib
  map_smul' c f := by
    funext V
    simpa [Pi.smul_apply, smul_eq_mul] using (Finset.mul_sum (adjFinset i V) f c).symm

/-- Action of $\mathrm{GL}_n(F)$ on functions $\mathrm{Fl}_n(F) \to \mathbb{Z}$ by pullback. -/
def flagPullback {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) : Module.End ℤ (CompleteFlag F n → ℤ) where
  toFun f V := f (flagAction g V)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Adjacent transposition $s_i = (i, i+1)$ in the Weyl group algebra $\mathbb{Z}[S_n]$. -/
noncomputable def weylGen (n : ℕ) (i : Fin (n - 1)) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.of ℤ (Equiv.Perm (Fin n))
    (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)

/-- Geometric realization of the type-$A_{n-1}$ Iwahori–Hecke algebra on complete flags
over a finite field $\mathbb{F}_q$, exact rank-$2$ equivalence on $\mathbb{P}^1(\mathbb{F}_q)$,
and specialization at $q = 1$ to the Weyl group algebra $\mathbb{Z}[S_n]$. -/
theorem main :
    (∀ (F : Type*) [Field F] [Fintype F] (n : ℕ),
      let q : ℤ := (Fintype.card F : ℤ)
      (∀ (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (i : Fin (n - 1)),
        heckeOp (F := F) i ∘ₗ flagPullback g = flagPullback g ∘ₗ heckeOp (F := F) i) ∧
      (∀ i : Fin (n - 1),
        heckeOp (F := F) i * heckeOp (F := F) i =
          (q - 1) • heckeOp (F := F) i + q • (1 : Module.End ℤ (CompleteFlag F n → ℤ))) ∧
      (∀ i j : Fin (n - 1), i.val + 1 < j.val →
        heckeOp (F := F) i * heckeOp (F := F) j = heckeOp (F := F) j * heckeOp (F := F) i) ∧
      (∀ i j : Fin (n - 1), j.val = i.val + 1 →
        heckeOp (F := F) i * heckeOp (F := F) j * heckeOp (F := F) i =
          heckeOp (F := F) j * heckeOp (F := F) i * heckeOp (F := F) j)) ∧
    (∀ (F : Type*) [Field F] [Fintype F] (Φ : Module.End ℤ (CompleteFlag F 2 → ℤ)),
      (∀ g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), Φ ∘ₗ flagPullback g = flagPullback g ∘ₗ Φ) →
      ∃! ab : ℤ × ℤ,
        Φ = ab.1 • (1 : Module.End ℤ (CompleteFlag F 2 → ℤ)) +
          ab.2 • heckeOp (F := F) (n := 2) ⟨0, by decide⟩) ∧
    (∀ (n : ℕ),
      (∀ i : Fin (n - 1),
        weylGen n i * weylGen n i =
          ((1 : ℤ) - 1) • weylGen n i + (1 : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))) ∧
      (∀ i j : Fin (n - 1), i.val + 1 < j.val →
        weylGen n i * weylGen n j = weylGen n j * weylGen n i) ∧
      (∀ i j : Fin (n - 1), j.val = i.val + 1 →
        weylGen n i * weylGen n j * weylGen n i =
          weylGen n j * weylGen n i * weylGen n j)) := by
  sorry

end OMA.S_mo_225740
