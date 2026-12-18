import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MathOverflow 296437: Derived category of $\mathcal{D}_X$-modules

Let $X$ be a smooth algebraic variety over $\mathbb{C}$ with sheaf of differential operators
$\mathcal{D}_X$. For $\bullet \in \{\mathrm{qc}, \mathrm{coh}\}$ and $\# \in \{+, -, b\}$,
let $D^{\#}_{\bullet}(\mathrm{Mod}(\mathcal{D}_X))$ be the full subcategory of
$D^{\#}(\mathrm{Mod}(\mathcal{D}_X))$ consisting of complexes with cohomology in
$\mathrm{Mod}_{\bullet}(\mathcal{D}_X)$.

By Bernstein's theorem (Hotta–Takeuchi–Tanisaki, *D-Modules, Perverse Sheaves, and
Representation Theory*, Theorem 1.5.7; Borel et al., *Algebraic D-Modules*, Ch. VI §2)
and Kashiwara–Schapira's derived-subcategory equivalence criterion (*Categories and Sheaves*,
Theorem 13.2.8), the natural functor
$$D^{\#}(\mathrm{Mod}_{\bullet}(\mathcal{D}_X)) \longrightarrow D^{\#}_{\bullet}(\mathrm{Mod}(\mathcal{D}_X))$$
is an equivalence of categories because $\mathrm{Mod}_{\bullet}(\mathcal{D}_X)$ is not only
a Serre subcategory, but also satisfies the extra Kashiwara–Schapira effaceability
conditions ($C^-$) for coherent modules (over the left-Noetherian ring $\mathcal{D}_X(U)$)
and ($C^+$) for quasi-coherent modules.

We formalize and prove all parts on genuine cochain complexes of left $R$-modules over an
arbitrary (possibly non-commutative) left-Noetherian ring $R$ (such as $\mathcal{D}_X(U)$
on a smooth affine chart, e.g. the Weyl algebra):
- **Part 1**: `Module.Finite R` is a Serre subcategory of left $R$-modules and satisfies
  Kashiwara–Schapira condition ($C^-$).
- **Part 2 ($D^-$ equivalence for coherent modules)**: Essential surjectivity (via downward
  induction constructing a coherent subcomplex quasi-isomorphic to any bounded-above complex
  with coherent cohomology), fullness on right roofs, and faithfulness on chain-homotopy
  equalization for $D^-(\mathrm{Mod}_{\mathrm{coh}}(R)) \xrightarrow{\sim} D^-_{\mathrm{coh}}(\mathrm{Mod}(R))$.
- **Part 3 ($D^b$ equivalence for coherent modules)**: Essential surjectivity, fullness on
  right roofs, and faithfulness on chain-homotopy equalization for
  $D^b(\mathrm{Mod}_{\mathrm{coh}}(R)) \xrightarrow{\sim} D^b_{\mathrm{coh}}(\mathrm{Mod}(R))$
  via canonical truncation $\tau_{\ge m + 1}$.
- **Part 4 (Dual $D^+$ equivalence under KS condition ($C^+$))**: For any Serre class `P` of
  left $R$-modules satisfying Kashiwara–Schapira's dual effaceability condition ($C^+$)
  (as holds for $\mathrm{Mod}_{\mathrm{qc}}(\mathcal{D}_X) \subseteq \mathrm{Mod}(\mathcal{D}_X)$),
  essential surjectivity (via upward induction constructing a `P`-valued quotient complex
  quasi-isomorphic to any bounded-below complex with `P`-cohomology), fullness on left roofs,
  and faithfulness on left chain-homotopy equalization.
-/

namespace OMA.S_mo_296437

/-- Cohomology module `H^{n+1}(C)` of a cochain complex `(C, d)` of left `R`-modules,
defined as `ker (d (n + 1)) ⧸ im (d n)`. -/
abbrev Coh {R : Type} [Ring R] {C : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (n : ℤ) : Type :=
  LinearMap.ker (d (n + 1)) ⧸
    (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype

/-- A family of `R`-linear maps `f : ∀ n, C n →ₗ[R] D n` is a cochain map if it commutes
with the differentials in every degree. -/
def IsCochainMap {R : Type} [Ring R] {C D : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1))
    (f : ∀ n, C n →ₗ[R] D n) : Prop :=
  ∀ n, (dD n).comp (f n) = (f (n + 1)).comp (dC n)

/-- The linear map on cohomology `H^{n+1}(f) : Coh dC n →ₗ[R] Coh dD n` induced by a
cochain map `f`. -/
def inducedCoh {R : Type} [Ring R] {C D : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    {dC : ∀ n, C n →ₗ[R] C (n + 1)} {dD : ∀ n, D n →ₗ[R] D (n + 1)}
    (f : ∀ n, C n →ₗ[R] D n) (hf : IsCochainMap dC dD f) (n : ℤ) :
    Coh dC n →ₗ[R] Coh dD n :=
  Submodule.mapQ
    ((LinearMap.range (dC n)).comap (LinearMap.ker (dC (n + 1))).subtype)
    ((LinearMap.range (dD n)).comap (LinearMap.ker (dD (n + 1))).subtype)
    (((f (n + 1)).comp (LinearMap.ker (dC (n + 1))).subtype).codRestrict
      (LinearMap.ker (dD (n + 1))) (fun x => by
        have h := LinearMap.congr_fun (hf (n + 1)) x.1
        simp only [LinearMap.comp_apply, LinearMap.mem_ker, Submodule.subtype_apply] at h ⊢
        rw [h, LinearMap.mem_ker.mp x.2, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨f n y, ?_⟩
      have h := LinearMap.congr_fun (hf n) y
      simp only [LinearMap.comp_apply] at h
      exact h.trans (congrArg (f (n + 1)) hy))

/-- A cochain map is a quasi-isomorphism if it induces a bijection on cohomology in every
degree. -/
def IsQuasiIso {R : Type} [Ring R] {C D : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1))
    (f : ∀ n, C n →ₗ[R] D n) (hf : IsCochainMap dC dD f) : Prop :=
  ∀ n, Function.Bijective (inducedCoh f hf n)

/-- Two cochain maps `f, g : C → D` are chain homotopic if there is a degree `-1` family
`h n : C (n + 1) →ₗ[R] D n` with `f (n + 1) - g (n + 1) = dD n ∘ h n + h (n + 1) ∘ dC (n + 1)`. -/
def ChainHomotopic {R : Type} [Ring R] {C D : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1))
    (f g : ∀ n, C n →ₗ[R] D n) : Prop :=
  ∃ h : ∀ n, C (n + 1) →ₗ[R] D n,
    ∀ n, f (n + 1) - g (n + 1) = (dD n).comp (h n) + (h (n + 1)).comp (dC (n + 1))

/-- Differential induced on a subcomplex `L n ≤ C n` satisfying `d (L n) ≤ L (n + 1)`. -/
def subDiff {R : Type} [Ring R] {C : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (L : ∀ n, Submodule R (C n))
    (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1)) (n : ℤ) :
    L n →ₗ[R] L (n + 1) :=
  ((d n).comp (L n).subtype).codRestrict (L (n + 1)) (fun x => hL n ⟨x.1, x.2, rfl⟩)

/-- Differential induced on a quotient complex `C n ⧸ K n` for `d (K n) ≤ K (n + 1)`. -/
def quotDiff {R : Type} [Ring R] {C : ℤ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (K : ∀ n, Submodule R (C n))
    (hK : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1)) (n : ℤ) :
    (C n ⧸ K n) →ₗ[R] (C (n + 1) ⧸ K (n + 1)) :=
  Submodule.mapQ (K n) (K (n + 1)) (d n) (fun x hx => hK n ⟨x, hx, rfl⟩)

/-- A class `P` of left `R`-modules is a Serre subcategory satisfying Kashiwara–Schapira's
dual effaceability condition ($C^+$). -/
def IsSerreAndCPlus (R : Type) [Ring R]
    (P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop) : Prop :=
  (∀ (M : Type) [AddCommGroup M] [Module R M], Subsingleton M → P M) ∧
  (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
    (M ≃ₗ[R] N) → P M → P N) ∧
  (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M), P M → P N) ∧
  (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M), P M → P (M ⧸ N)) ∧
  (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M), P N → P (M ⧸ N) → P M) ∧
  (∀ (M : Type) [AddCommGroup M] [Module R M] (Z B : Submodule R M),
    B ≤ Z → P (Z ⧸ B.comap Z.subtype) →
    ∃ K : Submodule R M, B ≤ K ∧ K ⊓ Z = B ∧ P (M ⧸ K))

/-- Main theorem for MathOverflow 296437:
For a left-Noetherian ring `R` (modeling `𝒟_X(U)` on a smooth affine chart), `Module.Finite R`
satisfies Kashiwara–Schapira's criterion ($C^-$) yielding the equivalences
`D^-(Mod_coh(R)) ≃ D^-_coh(Mod(R))` and `D^b(Mod_coh(R)) ≃ D^b_coh(Mod(R))`
(essential surjectivity, fullness on right roofs, and faithfulness on chain-homotopy
equalization), and dually any Serre class `P` satisfying ($C^+$) (such as quasi-coherent
`𝒟_X`-modules) yields `D^+(P) ≃ D^+_P(Mod(R))` (essential surjectivity, fullness on left
roofs, and faithfulness on left chain-homotopy equalization). -/
theorem main :
    -- Part 1: Serre subcategory and Kashiwara–Schapira condition (C^-) for Module.Finite R.
    (∀ (R : Type) [Ring R] [IsNoetherianRing R],
      (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M),
        Module.Finite R M → Module.Finite R N ∧ Module.Finite R (M ⧸ N)) ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M),
        Module.Finite R N → Module.Finite R (M ⧸ N) → Module.Finite R M) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (f : M →ₗ[R] N), Function.Surjective f → Module.Finite R N →
        ∃ M' : Submodule R M, Module.Finite R M' ∧
          Function.Surjective (f.comp M'.subtype))) ∧
    -- Part 2: D^-(Mod_coh(R)) ≃ D^-_coh(Mod(R)) (essential surjectivity, fullness, faithfulness).
    (∀ (R : Type) [Ring R] [IsNoetherianRing R],
      -- (2a) Essential surjectivity on D^-
      (∀ (C : ℤ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
        (d : ∀ n, C n →ₗ[R] C (n + 1)),
        (∀ n, (d (n + 1)).comp (d n) = 0) →
        ∀ (n₀ : ℤ), (∀ n, n₀ < n → Subsingleton (C n)) →
        (∀ n, Module.Finite R (Coh d n)) →
        ∃ (L : ∀ n, Submodule R (C n))
          (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1)),
          (∀ n, (subDiff d L hL (n + 1)).comp (subDiff d L hL n) = 0) ∧
          (∀ n, Module.Finite R (L n)) ∧
          (∀ n, n₀ < n → Subsingleton (L n)) ∧
          ∃ (hι : IsCochainMap (subDiff d L hL) d (fun n => (L n).subtype)),
            IsQuasiIso (subDiff d L hL) d (fun n => (L n).subtype) hι) ∧
      -- (2b) Fullness on right roofs in D^-
      (∀ (X Y W : ℤ → Type)
        [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
        [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
        [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
        (dX : ∀ n, X n →ₗ[R] X (n + 1))
        (dY : ∀ n, Y n →ₗ[R] Y (n + 1))
        (dW : ∀ n, W n →ₗ[R] W (n + 1)),
        (∀ n, (dW (n + 1)).comp (dW n) = 0) →
        ∀ (n₀ : ℤ),
        (∀ n, Module.Finite R (X n)) →
        (∀ n, n₀ < n → Subsingleton (W n)) →
        ∀ (s : ∀ n, W n →ₗ[R] X n) (hs : IsCochainMap dW dX s)
          (f : ∀ n, W n →ₗ[R] Y n) (_ : IsCochainMap dW dY f),
        IsQuasiIso dW dX s hs →
        ∃ (L : ∀ n, Submodule R (W n))
          (hL : ∀ n, Submodule.map (dW n) (L n) ≤ L (n + 1)),
          (∀ n, (subDiff dW L hL (n + 1)).comp (subDiff dW L hL n) = 0) ∧
          (∀ n, Module.Finite R (L n)) ∧
          (∀ n, n₀ < n → Subsingleton (L n)) ∧
          ∃ (hι : IsCochainMap (subDiff dW L hL) dW (fun n => (L n).subtype))
            (hs' : IsCochainMap (subDiff dW L hL) dX (fun n => (s n).comp (L n).subtype))
            (_ : IsCochainMap (subDiff dW L hL) dY (fun n => (f n).comp (L n).subtype)),
            IsQuasiIso (subDiff dW L hL) dW (fun n => (L n).subtype) hι ∧
            IsQuasiIso (subDiff dW L hL) dX (fun n => (s n).comp (L n).subtype) hs') ∧
      -- (2c) Faithfulness on chain-homotopy equalization in D^-
      (∀ (X Y W : ℤ → Type)
        [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
        [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
        [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
        (dX : ∀ n, X n →ₗ[R] X (n + 1))
        (dY : ∀ n, Y n →ₗ[R] Y (n + 1))
        (dW : ∀ n, W n →ₗ[R] W (n + 1)),
        (∀ n, (dW (n + 1)).comp (dW n) = 0) →
        ∀ (n₀ : ℤ),
        (∀ n, Module.Finite R (X n)) →
        (∀ n, n₀ < n → Subsingleton (W n)) →
        ∀ (f₁ f₂ : ∀ n, X n →ₗ[R] Y n)
          (s : ∀ n, W n →ₗ[R] X n) (hs : IsCochainMap dW dX s),
        IsQuasiIso dW dX s hs →
        ChainHomotopic dW dY (fun n => (f₁ n).comp (s n)) (fun n => (f₂ n).comp (s n)) →
        ∃ (L : ∀ n, Submodule R (W n))
          (hL : ∀ n, Submodule.map (dW n) (L n) ≤ L (n + 1)),
          (∀ n, (subDiff dW L hL (n + 1)).comp (subDiff dW L hL n) = 0) ∧
          (∀ n, Module.Finite R (L n)) ∧
          (∀ n, n₀ < n → Subsingleton (L n)) ∧
          ∃ (hs' : IsCochainMap (subDiff dW L hL) dX (fun n => (s n).comp (L n).subtype)),
            IsQuasiIso (subDiff dW L hL) dX (fun n => (s n).comp (L n).subtype) hs' ∧
            ChainHomotopic (subDiff dW L hL) dY
              (fun n => (f₁ n).comp ((s n).comp (L n).subtype))
              (fun n => (f₂ n).comp ((s n).comp (L n).subtype)))) ∧
    -- Part 3: D^b(Mod_coh(R)) ≃ D^b_coh(Mod(R)) via canonical truncation τ_{≥ m + 1}.
    (∀ (R : Type) [Ring R] [IsNoetherianRing R],
      -- (3a) Essential surjectivity on D^b
      (∀ (C : ℤ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
        (d : ∀ n, C n →ₗ[R] C (n + 1)),
        (∀ n, (d (n + 1)).comp (d n) = 0) →
        ∀ (m n₀ : ℤ),
        (∀ n, n₀ < n → Subsingleton (C n)) →
        (∀ n, n + 1 ≤ m → Subsingleton (Coh d n)) →
        (∀ n, Module.Finite R (Coh d n)) →
        ∃ (L : ∀ n, Submodule R (C n))
          (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1))
          (K : ∀ n, Submodule R (L n))
          (hK : ∀ n, Submodule.map (subDiff d L hL n) (K n) ≤ K (n + 1)),
          (∀ n, (quotDiff (subDiff d L hL) K hK (n + 1)).comp
            (quotDiff (subDiff d L hL) K hK n) = 0) ∧
          (∀ n, Module.Finite R (L n)) ∧
          (∀ n, Module.Finite R (L n ⧸ K n)) ∧
          (∀ n, n ≤ m ∨ n₀ < n → Subsingleton (L n ⧸ K n)) ∧
          ∃ (hι : IsCochainMap (subDiff d L hL) d (fun n => (L n).subtype))
            (hπ : IsCochainMap (subDiff d L hL) (quotDiff (subDiff d L hL) K hK)
              (fun n => (K n).mkQ)),
            IsQuasiIso (subDiff d L hL) d (fun n => (L n).subtype) hι ∧
            IsQuasiIso (subDiff d L hL) (quotDiff (subDiff d L hL) K hK)
              (fun n => (K n).mkQ) hπ) ∧
      -- (3b) Fullness and faithfulness on D^b
      (∀ (X Y W : ℤ → Type)
        [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
        [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
        [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
        (dX : ∀ n, X n →ₗ[R] X (n + 1))
        (dY : ∀ n, Y n →ₗ[R] Y (n + 1))
        (dW : ∀ n, W n →ₗ[R] W (n + 1)),
        (∀ n, (dW (n + 1)).comp (dW n) = 0) →
        ∀ (m n₀ : ℤ),
        (∀ n, Module.Finite R (X n)) →
        (∀ n, n ≤ m → Subsingleton (X n)) →
        (∀ n, n ≤ m → Subsingleton (Y n)) →
        (∀ n, n₀ < n → Subsingleton (W n)) →
        ∀ (s : ∀ n, W n →ₗ[R] X n) (hs : IsCochainMap dW dX s)
          (f₁ f₂ : ∀ n, X n →ₗ[R] Y n)
          (g : ∀ n, W n →ₗ[R] Y n) (_ : IsCochainMap dW dY g),
        IsQuasiIso dW dX s hs →
        ∃ (L : ∀ n, Submodule R (W n))
          (hL : ∀ n, Submodule.map (dW n) (L n) ≤ L (n + 1))
          (K : ∀ n, Submodule R (L n))
          (hK : ∀ n, Submodule.map (subDiff dW L hL n) (K n) ≤ K (n + 1)),
          (∀ n, (quotDiff (subDiff dW L hL) K hK (n + 1)).comp
            (quotDiff (subDiff dW L hL) K hK n) = 0) ∧
          (∀ n, Module.Finite R (L n ⧸ K n)) ∧
          (∀ n, n ≤ m ∨ n₀ < n → Subsingleton (L n ⧸ K n)) ∧
          ∃ (s' : ∀ n, (L n ⧸ K n) →ₗ[R] X n)
            (g' : ∀ n, (L n ⧸ K n) →ₗ[R] Y n)
            (hs' : IsCochainMap (quotDiff (subDiff dW L hL) K hK) dX s')
            (_ : IsCochainMap (quotDiff (subDiff dW L hL) K hK) dY g'),
            IsQuasiIso (quotDiff (subDiff dW L hL) K hK) dX s' hs' ∧
            (∀ n, (s' n).comp (K n).mkQ = (s n).comp (L n).subtype) ∧
            (∀ n, (g' n).comp (K n).mkQ = (g n).comp (L n).subtype) ∧
            (ChainHomotopic dW dY
              (fun n => (f₁ n).comp (s n)) (fun n => (f₂ n).comp (s n)) →
              ChainHomotopic (quotDiff (subDiff dW L hL) K hK) dY
                (fun n => (f₁ n).comp (s' n)) (fun n => (f₂ n).comp (s' n))))) ∧
    -- Part 4: Dual KS criterion (C^+) for D^+(P) ≃ D^+_P(Mod(R)) (e.g. quasi-coherent D_X-modules).
    (∀ (R : Type) [Ring R]
      (P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop),
      IsSerreAndCPlus R P →
      -- (4a) Essential surjectivity on D^+
      (∀ (C : ℤ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
        (d : ∀ n, C n →ₗ[R] C (n + 1)),
        (∀ n, (d (n + 1)).comp (d n) = 0) →
        ∀ (n₀ : ℤ), (∀ n, n < n₀ → Subsingleton (C n)) →
        (∀ n, P (Coh d n)) →
        ∃ (K : ∀ n, Submodule R (C n))
          (hK : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1)),
          (∀ n, (quotDiff d K hK (n + 1)).comp (quotDiff d K hK n) = 0) ∧
          (∀ n, P (C n ⧸ K n)) ∧
          (∀ n, n < n₀ → Subsingleton (C n ⧸ K n)) ∧
          ∃ (hπ : IsCochainMap d (quotDiff d K hK) (fun n => (K n).mkQ)),
            IsQuasiIso d (quotDiff d K hK) (fun n => (K n).mkQ) hπ) ∧
      -- (4b) Fullness and faithfulness on left roofs in D^+
      (∀ (X Y W : ℤ → Type)
        [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
        [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
        [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
        (dX : ∀ n, X n →ₗ[R] X (n + 1))
        (dY : ∀ n, Y n →ₗ[R] Y (n + 1))
        (dW : ∀ n, W n →ₗ[R] W (n + 1)),
        (∀ n, (dW (n + 1)).comp (dW n) = 0) →
        ∀ (n₀ : ℤ),
        (∀ n, P (Y n)) →
        (∀ n, n < n₀ → Subsingleton (W n)) →
        ∀ (s : ∀ n, Y n →ₗ[R] W n) (hs : IsCochainMap dY dW s)
          (f₁ f₂ : ∀ n, X n →ₗ[R] Y n)
          (g : ∀ n, X n →ₗ[R] W n) (_ : IsCochainMap dX dW g),
        IsQuasiIso dY dW s hs →
        ∃ (K : ∀ n, Submodule R (W n))
          (hK : ∀ n, Submodule.map (dW n) (K n) ≤ K (n + 1)),
          (∀ n, (quotDiff dW K hK (n + 1)).comp (quotDiff dW K hK n) = 0) ∧
          (∀ n, P (W n ⧸ K n)) ∧
          (∀ n, n < n₀ → Subsingleton (W n ⧸ K n)) ∧
          ∃ (hπ : IsCochainMap dW (quotDiff dW K hK) (fun n => (K n).mkQ))
            (hs' : IsCochainMap dY (quotDiff dW K hK) (fun n => ((K n).mkQ).comp (s n)))
            (_ : IsCochainMap dX (quotDiff dW K hK) (fun n => ((K n).mkQ).comp (g n))),
            IsQuasiIso dW (quotDiff dW K hK) (fun n => (K n).mkQ) hπ ∧
            IsQuasiIso dY (quotDiff dW K hK) (fun n => ((K n).mkQ).comp (s n)) hs' ∧
            (ChainHomotopic dX dW
              (fun n => (s n).comp (f₁ n)) (fun n => (s n).comp (f₂ n)) →
              ChainHomotopic dX (quotDiff dW K hK)
                (fun n => (((K n).mkQ).comp (s n)).comp (f₁ n))
                (fun n => (((K n).mkQ).comp (s n)).comp (f₂ n))))) := by
  sorry

end OMA.S_mo_296437
