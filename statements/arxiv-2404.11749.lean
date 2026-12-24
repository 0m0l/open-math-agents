import Mathlib

/-!
# Closure properties of the Weyl-twisted category O^w for quantum affine Borel algebras

Source: https://arxiv.org/abs/2404.11749 (Section 2.1, Proposition `prop:Borel def`;
Section 4.1, Definition `def:category Ow` and Lemma `lemma:tensor Ow` in `Weyl_Borel.tex`).

Statement: Let `g` be a finite-dimensional Lie algebra of rank `n` with symmetrizable
nondegenerate Cartan matrix `C` on `I = Fin n`, affine Cartan matrix `Ĉ` on
`Î = Fin (n + 1)` extending `C` with positive symmetrizer `d`, and parameter `q ∈ ℂˣ`
not a root of unity. Let `Uqb` be the quantum affine Borel algebra presented by
generators `e_i, k_i^{±1}` (`i ∈ Î`) and the defining relations of `prop:Borel def`.
For any Weyl group element `w` acting as a `ℤ`-linear automorphism of the weight lattice
`P = Fin n → ℤ` (in the fundamental weight basis, with simple roots `α_j = fun i => C i j`),
the category `O^w` of `Uqb`-modules admitting a weight space decomposition
`V = ⨁_{ω} V_ω` (`V_ω = {v | ∀ i ∈ I, k_i • v = ω i • v}`) with finite-dimensional weight
spaces and weights contained in a finite union `⋃_{a ∈ A} (a · w(Λ_-))` (where
`Λ_- = ⨁_{j ∈ I} ℕ (-α_j)`) contains the trivial module and is closed under:
1. `Uqb`-submodules,
2. quotients by `Uqb`-submodules, and
3. tensor products `V ⊗[ℂ] W` equipped with any `Uqb`-action where each Cartan generator
   `k_i` acts by the group-like coproduct `k_i ⊗ k_i`.

Conventions mapped to Mathlib:
- Weights of a `Uqb`-module are encoded as tuples `ω : Fin n → ℂˣ` giving the joint
  eigenvalues of `k_i` (`i ∈ I`). Since `q` is not a root of unity and `d_i > 0`, the
  embedding `wtOfP : (Fin n → ℤ) → (Fin n → ℂˣ)`, `λ ↦ fun i => (q ^ d i) ^ λ i`, is
  injective, so arbitrary complex weights (modulo `(2πi / log q_i)ℤ`) are handled faithfully
  without branch-cut choices.
- The weight space decomposition `V = ⨁_ω V_ω` is expressed directly via
  `DirectSum.IsInternal (weightSpace ρ)` (which is equivalent to `iSup = ⊤` together with
  linear independence of distinct joint eigenspaces).
- For `Uqb`-module closure, submodules are `Submodule ℂ V` invariant under `ρ(Uqb)` (so
  both submodule and quotient carry canonical `Uqb`-module structures).
- For tensor products, closure is proved for every `ℂ`-algebra homomorphism
  `ρT : Uqb →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W)` satisfying
  `ρT (k i) = TensorProduct.map (ρV (k i)) (ρW (k i))` for all `i ∈ I` (which covers the
  standard Drinfeld-Jimbo coproduct `Δ(k_i) = k_i ⊗ k_i`, `Δ(e_i) = e_i ⊗ 1 + k_i ⊗ e_i`).
- Not stated: the inductive-limit construction of Theorem `thm:inductive system` and the
  explicit construction of the `q`-Serre-compatible coproduct on `e_i`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_11749

/-- `q`-integer `[k]_x = (x^k - x^{-k}) / (x - x^{-1})` in `ℂ`. -/
noncomputable def qInt (x : ℂˣ) (k : ℤ) : ℂ :=
  ((x : ℂ) ^ k - (x : ℂ) ^ (-k)) / ((x : ℂ) - (x : ℂ)⁻¹)

/-- `q`-factorial `[m]_x! = ∏_{r=1}^m [r]_x`. -/
noncomputable def qFact (x : ℂˣ) (m : ℕ) : ℂ :=
  ∏ r ∈ Finset.Icc 1 m, qInt x (r : ℤ)

/-- Generators of the quantum affine Borel algebra `U_q(b̂)` on `Î = Fin (n + 1)`. -/
inductive BGen (n : ℕ) : Type
  | e (i : Fin (n + 1))
  | k (i : Fin (n + 1))
  | kInv (i : Fin (n + 1))

/-- Defining relations of `U_q(b̂)` from Proposition `prop:Borel def`. -/
inductive BRel {n : ℕ} (Chat : Fin (n + 1) → Fin (n + 1) → ℤ) (d : Fin (n + 1) → ℕ) (q : ℂˣ) :
    FreeAlgebra ℂ (BGen n) → FreeAlgebra ℂ (BGen n) → Prop
  | k_kInv (i : Fin (n + 1)) :
      BRel Chat d q (FreeAlgebra.ι ℂ (.k i) * FreeAlgebra.ι ℂ (.kInv i)) 1
  | kInv_k (i : Fin (n + 1)) :
      BRel Chat d q (FreeAlgebra.ι ℂ (.kInv i) * FreeAlgebra.ι ℂ (.k i)) 1
  | k_comm (i j : Fin (n + 1)) :
      BRel Chat d q (FreeAlgebra.ι ℂ (.k i) * FreeAlgebra.ι ℂ (.k j))
        (FreeAlgebra.ι ℂ (.k j) * FreeAlgebra.ι ℂ (.k i))
  | k_e (i j : Fin (n + 1)) :
      BRel Chat d q (FreeAlgebra.ι ℂ (.k i) * FreeAlgebra.ι ℂ (.e j))
        (((q ^ d i : ℂˣ) : ℂ) ^ Chat i j • (FreeAlgebra.ι ℂ (.e j) * FreeAlgebra.ι ℂ (.k i)))
  | serre (i j : Fin (n + 1)) (hij : i ≠ j) :
      BRel Chat d q
        (∑ r : Fin ((1 - Chat i j).toNat + 1),
          ((-1 : ℂ) ^ r.val *
            (qFact (q ^ d i) ((1 - Chat i j).toNat - r.val) * qFact (q ^ d i) r.val)⁻¹) •
            (FreeAlgebra.ι ℂ (BGen.e i) ^ ((1 - Chat i j).toNat - r.val) *
              FreeAlgebra.ι ℂ (BGen.e j) *
              FreeAlgebra.ι ℂ (BGen.e i) ^ r.val))
        0

/-- The quantum affine Borel algebra `U_q(b̂)`. -/
abbrev Uqb {n : ℕ} (Chat : Fin (n + 1) → Fin (n + 1) → ℤ) (d : Fin (n + 1) → ℕ) (q : ℂˣ) :=
  RingQuot (BRel Chat d q)

/-- Image of the Cartan generator `k_i` in `U_q(b̂)`. -/
def kGen {n : ℕ} (Chat : Fin (n + 1) → Fin (n + 1) → ℤ) (d : Fin (n + 1) → ℕ) (q : ℂˣ)
    (i : Fin n) : Uqb Chat d q :=
  RingQuot.mkAlgHom ℂ (BRel Chat d q) (FreeAlgebra.ι ℂ (.k i.castSucc))

/-- Weight lattice character map `P = (Fin n → ℤ) → (Fin n → ℂˣ)` sending `λ ↦ (q_i^{λ_i})_i`. -/
def wtOfP {n : ℕ} (d : Fin (n + 1) → ℕ) (q : ℂˣ) (lam : Fin n → ℤ) : Fin n → ℂˣ :=
  fun i => (q ^ d i.castSucc) ^ lam i

/-- The `ω`-weight space of a `U_q(b̂)`-module `(V, ρ)`. -/
def weightSpace {n : ℕ} {Chat : Fin (n + 1) → Fin (n + 1) → ℤ} {d : Fin (n + 1) → ℕ} {q : ℂˣ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) (ω : Fin n → ℂˣ) : Submodule ℂ V where
  carrier := {v | ∀ i : Fin n, ρ (kGen Chat d q i) v = (ω i : ℂ) • v}
  add_mem' ha hb i := by simp only [map_add, ha i, hb i, smul_add]
  zero_mem' i := by simp only [map_zero, smul_zero]
  smul_mem' c v ha i := by
    rw [LinearMap.map_smul, ha i, smul_comm]

/-- Element `c ∈ ℕ^I` embedded as the negative root combination `-∑_j c_j α_j ∈ P`. -/
def negRootCombo {n : ℕ} (C : Fin n → Fin n → ℤ) (c : Fin n → ℕ) : Fin n → ℤ :=
  fun i => -∑ j : Fin n, (c j : ℤ) * C i j

/-- Membership of a `U_q(b̂)`-module `(V, ρ)` in the Weyl-twisted category `O^w`. -/
def InCatOw {n : ℕ} (C : Fin n → Fin n → ℤ) (Chat : Fin (n + 1) → Fin (n + 1) → ℤ)
    (d : Fin (n + 1) → ℕ) (q : ℂˣ) (w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) : Prop :=
  DirectSum.IsInternal (weightSpace ρ) ∧
  (∀ ω : Fin n → ℂˣ, Module.Finite ℂ (weightSpace ρ ω)) ∧
  ∃ A : Finset (Fin n → ℂˣ), ∀ ω : Fin n → ℂˣ, weightSpace ρ ω ≠ ⊥ →
    ∃ a ∈ A, ∃ c : Fin n → ℕ, ω = a * wtOfP d q (w (negRootCombo C c))

/-- Induced `U_q(b̂)`-action on an invariant subspace `N`. -/
def subAction {n : ℕ} {Chat : Fin (n + 1) → Fin (n + 1) → ℤ} {d : Fin (n + 1) → ℕ} {q : ℂˣ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V)
    (N : Submodule ℂ V) (hN : ∀ u : Uqb Chat d q, ∀ v ∈ N, ρ u v ∈ N) :
    Uqb Chat d q →ₐ[ℂ] Module.End ℂ N where
  toFun u := (ρ u).restrict (hN u)
  map_one' := by ext v; simp [map_one]
  map_mul' u v := by ext x; simp [map_mul]
  map_zero' := by ext v; simp [map_zero]
  map_add' u v := by ext x; simp [map_add]
  commutes' c := by ext x; simp [AlgHom.commutes]

/-- Induced `U_q(b̂)`-action on a quotient `V ⧸ N` by an invariant subspace `N`. -/
def quotAction {n : ℕ} {Chat : Fin (n + 1) → Fin (n + 1) → ℤ} {d : Fin (n + 1) → ℕ} {q : ℂˣ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V)
    (N : Submodule ℂ V) (hN : ∀ u : Uqb Chat d q, ∀ v ∈ N, ρ u v ∈ N) :
    Uqb Chat d q →ₐ[ℂ] Module.End ℂ (V ⧸ N) where
  toFun u := Submodule.mapQ N N (ρ u) fun v hv => hN u v hv
  map_one' := by
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp [Submodule.mapQ_apply, map_one]
  map_mul' u v := by
    apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp [Submodule.mapQ_apply, map_mul]
  map_zero' := by
    apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp [map_zero]
  map_add' u v := by
    apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp [Submodule.mapQ_apply, map_add]
  commutes' c := by
    apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp [Submodule.mapQ_apply, AlgHom.commutes]

/-- Lemma `lemma:tensor Ow`: for each `w ∈ W`, the category `O^w` contains the trivial
module and is closed under submodules, quotients, and tensor products. -/
theorem main :
    ∀ (n : ℕ) (C : Fin n → Fin n → ℤ) (Chat : Fin (n + 1) → Fin (n + 1) → ℤ)
      (d : Fin (n + 1) → ℕ) (q : ℂˣ) (w : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
      (∀ i : Fin (n + 1), 0 < d i) →
      (∀ m : ℕ, 0 < m → (q : ℂ) ^ m ≠ 1) →
      Function.Injective (fun x : Fin n → ℤ => fun i : Fin n => ∑ j : Fin n, C i j * x j) →
      (∀ (ρtriv : Uqb Chat d q →ₐ[ℂ] Module.End ℂ ℂ),
        (∀ i : Fin n, ρtriv (kGen Chat d q i) = LinearMap.id) →
        InCatOw C Chat d q w ρtriv) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (ρV : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V),
        InCatOw C Chat d q w ρV →
        ∀ (N : Submodule ℂ V) (hN : ∀ u : Uqb Chat d q, ∀ v ∈ N, ρV u v ∈ N),
          InCatOw C Chat d q w (subAction ρV N hN) ∧
          InCatOw C Chat d q w (quotAction ρV N hN)) ∧
      (∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ρV : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V)
        (ρW : Uqb Chat d q →ₐ[ℂ] Module.End ℂ W)
        (ρT : Uqb Chat d q →ₐ[ℂ] Module.End ℂ (TensorProduct ℂ V W)),
        InCatOw C Chat d q w ρV →
        InCatOw C Chat d q w ρW →
        (∀ i : Fin n, ρT (kGen Chat d q i) = TensorProduct.map (ρV (kGen Chat d q i)) (ρW (kGen Chat d q i))) →
        InCatOw C Chat d q w ρT) := by
  sorry

end OMA.S_arxiv_2404_11749
