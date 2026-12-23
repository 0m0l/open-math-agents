import Mathlib.Logic.Basic

namespace OMA.S_mo_271788

/-- A cohomology class in `H^*(T^k; Z) ≅ Λ^*(Z^k)`, represented by its
    integer coefficients on the `2^k` exterior basis classes `u_I` indexed by
    subsets `I : Fin k → Bool`. -/
def TorusCohom (k : Nat) : Type :=
  (Fin k → Bool) → Int

/-- Extend a subset `I` of `Fin k` to `Fin (k + 1)` by assigning `b` to the
    top coordinate `k`. -/
def snocBool {k : Nat} (I : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then I ⟨i.val, h⟩ else b

/-- Sum an integer-valued function over all `2^k` subsets of `Fin k`. -/
def sumOverSubsets : (k : Nat) → ((Fin k → Bool) → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | k + 1, g =>
    sumOverSubsets k (fun I => g (snocBool I false)) +
    sumOverSubsets k (fun I => g (snocBool I true))

/-- The `a × 1` component of a class in `H^*(T^{k+1}; Z) ≅ H^*(T^k; Z) ⊗ Λ^*(u_k)`. -/
def evenPart {k : Nat} (x : TorusCohom (k + 1)) : TorusCohom k :=
  fun I => x (snocBool I false)

/-- The `b × u_k` component of a class in `H^*(T^{k+1}; Z) ≅ H^*(T^k; Z) ⊗ Λ^*(u_k)`. -/
def oddPart {k : Nat} (x : TorusCohom (k + 1)) : TorusCohom k :=
  fun I => x (snocBool I true)

/-- Geometric framework for the Farrell-Hsiang / Novikov codimension-1 splitting
    proof of Novikov's conjecture for `π_1(M) = Z^k`:
    closed oriented manifolds with reference maps `f : M → T^k`, ordinary
    Hirzebruch signature, projection `T^{k+1} → T^k`, transverse codimension-1
    submanifolds `N = (p_2 ∘ f)^{-1}(pt)`, and Farrell-Hsiang splitting. -/
structure HigherSignatureSystem where
  Manifold : Type
  HomotopyEquiv : Manifold → Manifold → Prop
  signature : Manifold → Int
  RefMap : Nat → Manifold → Type
  comp : {k : Nat} → {M M' : Manifold} → HomotopyEquiv M' M → RefMap k M → RefMap k M'
  proj : {k : Nat} → {M : Manifold} → RefMap (k + 1) M → RefMap k M
  cutManifold : {k : Nat} → {M : Manifold} → RefMap (k + 1) M → Manifold
  cutMap : {k : Nat} → {M : Manifold} → (f : RefMap (k + 1) M) → RefMap k (cutManifold f)
  basisHigherSig : {k : Nat} → (M : Manifold) → RefMap k M → (Fin k → Bool) → Int
  signature_homotopy_invariant :
    ∀ {M M' : Manifold}, HomotopyEquiv M' M → signature M' = signature M
  basis_zero_eq_signature :
    ∀ (M : Manifold) (f : RefMap 0 M) (I : Fin 0 → Bool),
      basisHigherSig M f I = signature M
  proj_naturality :
    ∀ {k : Nat} {M M' : Manifold} (h : HomotopyEquiv M' M) (f : RefMap (k + 1) M),
      proj (comp h f) = comp h (proj f)
  basis_even_proj :
    ∀ {k : Nat} (M : Manifold) (f : RefMap (k + 1) M) (I : Fin k → Bool),
      basisHigherSig M f (snocBool I false) = basisHigherSig M (proj f) I
  basis_odd_cut :
    ∀ {k : Nat} (M : Manifold) (f : RefMap (k + 1) M) (I : Fin k → Bool),
      basisHigherSig M f (snocBool I true) = basisHigherSig (cutManifold f) (cutMap f) I
  codim1_splitting :
    ∀ {k : Nat} {M M' : Manifold} (h : HomotopyEquiv M' M) (f : RefMap (k + 1) M),
      ∃ hN : HomotopyEquiv (cutManifold (comp h f)) (cutManifold f),
        cutMap (comp h f) = comp hN (cutMap f)

/-- The higher signature `σ_x(M, f) = ⟨L(M) ⌣ f^*(x), [M]⟩` expanded over the
    exterior basis of `H^*(T^k; Z)`. -/
def HigherSignatureSystem.higherSig (S : HigherSignatureSystem) {k : Nat}
    (M : S.Manifold) (f : S.RefMap k M) (x : TorusCohom k) : Int :=
  sumOverSubsets k (fun I => x I * S.basisHigherSig M f I)

/-- MathOverflow 271788 (Novikov's conjecture for `π_1(M) = Z^k`):
    For any `HigherSignatureSystem`:
    1. Codimension-1 decomposition: for `f : M → T^{k+1}` and `x ∈ H^*(T^{k+1}; Z)`,
       `σ_x(M, f) = σ_{even(x)}(M, p_1 ∘ f) + σ_{odd(x)}(N, p_1 ∘ f|_N)`.
    2. Linearity: `σ_x(M, f)` is additive and homogeneous in `x ∈ H^*(T^k; Z)`.
    3. Oriented homotopy invariance of all higher signatures for `π_1(M) = Z^k`:
       for every `k : Nat`, every orientation-preserving homotopy equivalence
       `h : M' → M`, every `f : M → T^k`, and every `x ∈ H^*(T^k; Z)`,
       `σ_x(M', f ∘ h) = σ_x(M, f)`. -/
theorem main :
    (∀ (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
       (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)),
       S.higherSig M f x =
         S.higherSig M (S.proj f) (evenPart x) +
         S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x)) ∧
    (∀ (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
       (f : S.RefMap k M) (x y : TorusCohom k) (c : Int),
       S.higherSig M f (fun I => x I + y I) = S.higherSig M f x + S.higherSig M f y ∧
       S.higherSig M f (fun I => c * x I) = c * S.higherSig M f x) ∧
    (∀ (S : HigherSignatureSystem) (k : Nat) (M M' : S.Manifold)
       (h : S.HomotopyEquiv M' M) (f : S.RefMap k M) (x : TorusCohom k),
       S.higherSig M' (S.comp h f) x = S.higherSig M f x) := by
  sorry

end OMA.S_mo_271788
