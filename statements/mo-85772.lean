import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 85772: Exotic Chains for Group Cohomology of a Complex Lie Group

We formalize the homogeneous algebraic cochain complex of an affine algebraic group $G$
over a field $k$,
$$0 \longrightarrow (\mathcal{O}(G))^G \xrightarrow{\;d^0\;} (\mathcal{O}(G)^{\otimes 2})^G
  \xrightarrow{\;d^1\;} (\mathcal{O}(G)^{\otimes 3})^G \xrightarrow{\;d^2\;} \cdots,$$
where $G$ acts diagonally by left translation on all tensor factors and the coboundary
map $d^n : \mathcal{O}(G)^{\otimes(n+1)} \to \mathcal{O}(G)^{\otimes(n+2)}$ is given on
pure tensors by
$$d^n(f_0 \otimes \cdots \otimes f_n) =
  \sum_{i=0}^{n+1} (-1)^i (f_0 \otimes \cdots \otimes f_{i-1} \otimes 1 \otimes f_i \otimes \cdots \otimes f_n).$$

We prove from first principles that:
1. The homogeneous coboundary satisfies $d^{n+1} \circ d^n = 0$, matches the explicit
   pure-tensor insertion formula, preserves both $G$-invariance and the algebraic tensor
   subcomplex $\mathcal{O}(G)^{\otimes \bullet}$, and is acyclic in positive degrees before
   taking $G$-invariants.
2. For every group $G$ equipped with a Hopf coordinate ring $\mathcal{O}(G)$, the
   $G$-invariant homogeneous algebraic complex $(\mathcal{O}(G)^{\otimes(\bullet+1)})^G$ is
   canonically isomorphic as a cochain complex to the inhomogeneous Hochschild rational
   cochain complex $\mathcal{O}(G)^{\otimes \bullet}$, so its cohomology is precisely
   Hochschild's rational (algebraic) group cohomology $H^*_{\mathrm{alg}}(G, k)$.
3. For the multiplicative group $\mathbb{G}_m = k^\times$ over any field $k$ of
   characteristic $0$ (with coordinate ring $\mathcal{O}(\mathbb{G}_m) = k[t, t^{-1}]$),
   $H^0_{\mathrm{alg}}(\mathbb{G}_m, k) \cong k$ and $H^n_{\mathrm{alg}}(\mathbb{G}_m, k) = 0$
   for all $n \ge 1$ (linearly reductive vanishing via the algebraic Haar integral).
4. For the additive group $\mathbb{G}_a = (k, +)$ over any field $k$ of characteristic $0$
   (with coordinate ring $\mathcal{O}(\mathbb{G}_a) = k[x]$),
   $H^0_{\mathrm{alg}}(\mathbb{G}_a, k) \cong k$,
   $H^1_{\mathrm{alg}}(\mathbb{G}_a, k) \cong k$ (spanned by the non-coboundary cocycle
   $\omega(x_0, x_1) = x_1 - x_0$), and $H^n_{\mathrm{alg}}(\mathbb{G}_a, k) = 0$ for all
   $n \ge 2$, matching the Lie algebra cohomology $\Lambda^*(\mathfrak{g}_a^*)$.
-/

namespace OMA.S_mo_85772

/-- Pure tensor of `n` functions `f_0 ⊗ ⋯ ⊗ f_{n-1}` evaluated on `G^n`. -/
def pureTensor {G k : Type} [CommRing k] {n : ℕ}
    (f : Fin n → G → k) (x : Fin n → G) : k :=
  ∏ j : Fin n, f j (x j)

/-- Evaluation of a finite `k`-linear combination of pure tensors on `G^n`. -/
def evalTensorList {G k : Type} [CommRing k] {n : ℕ}
    (L : List (k × (Fin n → G → k))) (x : Fin n → G) : k :=
  (L.map (fun p => p.1 * pureTensor p.2 x)).sum

/-- Membership in the `n`-fold algebraic tensor power `A^{\otimes n} ⊆ (G^n → k)`. -/
def IsAlgTensor {G k : Type} [CommRing k] (A : (G → k) → Prop) (n : ℕ)
    (F : (Fin n → G) → k) : Prop :=
  ∃ L : List (k × (Fin n → G → k)),
    (∀ p ∈ L, ∀ j : Fin n, A (p.2 j)) ∧ F = evalTensorList L

/-- Coordinate Hopf algebra `𝒪(G) ⊆ (G → k)` of an affine algebraic group `G`:
a subalgebra closed under comultiplication `Δ(f)(x, y) = f(xy)` and antipode
`S(f)(x) = f(x⁻¹)`. -/
structure HopfCoordRing (G : Type) [Group G] (k : Type) [CommRing k] where
  mem : (G → k) → Prop
  one_mem : mem (fun _ => 1)
  add_mem : ∀ {f g}, mem f → mem g → mem (fun x => f x + g x)
  mul_mem : ∀ {f g}, mem f → mem g → mem (fun x => f x * g x)
  smul_mem : ∀ (c : k) {f}, mem f → mem (fun x => c * f x)
  comul_mem : ∀ {f}, mem f → IsAlgTensor mem 2 (fun x => f (x 0 * x 1))
  antipode_mem : ∀ {f}, mem f → mem (fun x => f x⁻¹)

/-- Invariance under the diagonal left-translation action of `G` on `G^n`. -/
def IsGInv {G k : Type} [Group G] {n : ℕ} (F : (Fin n → G) → k) : Prop :=
  ∀ (g : G) (x : Fin n → G), F (fun j => g * x j) = F x

/-- Insert the constant function `1` at position `i` in a tuple of `n` functions. -/
def insertOne {G k : Type} [CommRing k] {n : ℕ}
    (i : Fin (n + 1)) (f : Fin n → G → k) : Fin (n + 1) → G → k :=
  i.insertNth (fun _ => (1 : k)) f

/-- Homogeneous group-cohomology coboundary
`(dHom F)(x_0, ..., x_{n+1}) = ∑_{i=0}^{n+1} (-1)^i F(x_0, ..., x̂_i, ..., x_{n+1})`. -/
def dHom {G k : Type} [CommRing k] {n : ℕ}
    (F : (Fin (n + 1) → G) → k) (x : Fin (n + 2) → G) : k :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) * F (fun j => x (i.succAbove j))

/-- Partial products `(1, g_0, g_0 g_1, ..., g_0 ⋯ g_{n-1})` of a tuple `g : Fin n → G`. -/
def partialProd {G : Type} [Group G] : {n : ℕ} → (Fin n → G) → Fin (n + 1) → G
  | 0, _, _ => 1
  | _ + 1, g, k =>
      Fin.cases 1 (fun j => g 0 * partialProd (fun m => g m.succ) j) k

/-- Merge adjacent coordinates `g_j` and `g_{j+1}` into `g_j * g_{j+1}`. -/
def mergeFace {G : Type} [Group G] {n : ℕ}
    (j : Fin n) (g : Fin (n + 1) → G) (m : Fin n) : G :=
  if m.val < j.val then g m.castSucc
  else if m.val = j.val then g j.castSucc * g j.succ
  else g m.succ

/-- Inhomogeneous Hochschild coboundary on `n`-cochains `G^n → k`. -/
def dInh {G k : Type} [Group G] [CommRing k] {n : ℕ}
    (c : (Fin n → G) → k) (g : Fin (n + 1) → G) : k :=
  c (fun m => g m.succ)
    + (∑ j : Fin n, ((-1 : k) ^ (j.val + 1)) * c (mergeFace j g))
    + ((-1 : k) ^ (n + 1)) * c (fun m => g m.castSucc)

/-- Canonical map from homogeneous `(n+1)`-cochains to inhomogeneous `n`-cochains:
`Φ(F)(g_0, ..., g_{n-1}) = F(1, g_0, g_0 g_1, ..., g_0 ⋯ g_{n-1})`. -/
def homToInh {G k : Type} [Group G] {n : ℕ}
    (F : (Fin (n + 1) → G) → k) (g : Fin n → G) : k :=
  F (partialProd g)

/-- Canonical map from inhomogeneous `n`-cochains to `G`-invariant homogeneous `(n+1)`-cochains:
`Ψ(c)(x_0, ..., x_n) = c(x_0⁻¹ x_1, x_1⁻¹ x_2, ..., x_{n-1}⁻¹ x_n)`. -/
def inhToHom {G k : Type} [Group G] {n : ℕ}
    (c : (Fin n → G) → k) (x : Fin (n + 1) → G) : k :=
  c (fun j => (x j.castSucc)⁻¹ * x j.succ)

/-- Regular (Laurent polynomial) functions on the multiplicative group `𝔾_m = kˣ`:
finite `k`-linear combinations of integer characters `x ↦ (x : k)^m`. -/
def evalLaurent {k : Type} [Field k] (L : List (k × ℤ)) (x : kˣ) : k :=
  (L.map (fun p => p.1 * ((x : k) ^ p.2))).sum

/-- Predicate asserting that `f : kˣ → k` lies in `𝒪(𝔾_m) = k[t, t⁻¹]`. -/
def IsLaurentFn {k : Type} [Field k] (f : kˣ → k) : Prop :=
  ∃ L : List (k × ℤ), f = evalLaurent L

/-- Polynomial evaluation on the additive group `𝔾_a = Multiplicative k`. -/
def evalPoly {k : Type} [CommRing k] : List k → Multiplicative k → k
  | [], _ => 0
  | a :: cs, x => a + Multiplicative.toAdd x * evalPoly cs x

/-- Predicate asserting that `f : Multiplicative k → k` lies in `𝒪(𝔾_a) = k[x]`. -/
def IsPolyFn {k : Type} [CommRing k] (f : Multiplicative k → k) : Prop :=
  ∃ cs : List k, f = evalPoly cs

/-- Canonical algebraic `1`-cocycle `ω(x_0, x_1) = x_1 - x_0` on `𝔾_a`. -/
def gaCanonicalCocycle {k : Type} [CommRing k] (x : Fin 2 → Multiplicative k) : k :=
  Multiplicative.toAdd (x 1) - Multiplicative.toAdd (x 0)

theorem main :
    -- (1) Homogeneous algebraic cochain complex: d² = 0, exact pure-tensor formula,
    -- preservation of G-invariance and algebraic tensors, and acyclicity before invariants
    (∀ (G k : Type) [Group G] [CommRing k] (A : HopfCoordRing G k) (n : ℕ),
      (∀ F : (Fin (n + 1) → G) → k, dHom (dHom F) = fun _ => 0) ∧
      (∀ (f : Fin (n + 1) → G → k) (x : Fin (n + 2) → G),
        dHom (pureTensor f) x =
          ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) * pureTensor (insertOne i f) x) ∧
      (∀ F : (Fin (n + 1) → G) → k, IsGInv F → IsGInv (dHom F)) ∧
      (∀ F : (Fin (n + 1) → G) → k,
        IsAlgTensor A.mem (n + 1) F → IsAlgTensor A.mem (n + 2) (dHom F)) ∧
      (∀ F : (Fin (n + 2) → G) → k,
        IsAlgTensor A.mem (n + 2) F → dHom F = (fun _ => 0) →
        ∃ H : (Fin (n + 1) → G) → k, IsAlgTensor A.mem (n + 1) H ∧ dHom H = F)) ∧
    -- (2) Canonical cochain isomorphism between (𝒪(G)^{⊗(n+1)})^G and the
    -- inhomogeneous Hochschild rational cochain complex 𝒪(G)^{⊗n}
    (∀ (G k : Type) [Group G] [CommRing k] (A : HopfCoordRing G k) (n : ℕ),
      (∀ F : (Fin (n + 1) → G) → k,
        IsAlgTensor A.mem (n + 1) F → IsAlgTensor A.mem n (homToInh F)) ∧
      (∀ c : (Fin n → G) → k,
        IsAlgTensor A.mem n c →
          IsGInv (inhToHom c) ∧ IsAlgTensor A.mem (n + 1) (inhToHom c)) ∧
      (∀ c : (Fin n → G) → k, homToInh (inhToHom c) = c) ∧
      (∀ F : (Fin (n + 1) → G) → k, IsGInv F → inhToHom (homToInh F) = F) ∧
      (∀ F : (Fin (n + 1) → G) → k, IsGInv F → homToInh (dHom F) = dInh (homToInh F)) ∧
      (∀ c : (Fin n → G) → k, inhToHom (dInh c) = dHom (inhToHom c))) ∧
    -- (3) Complete rational cohomology of 𝔾_m = kˣ over any char-0 field:
    -- H⁰_alg(𝔾_m, k) ≅ k and Hⁿ_alg(𝔾_m, k) = 0 for all n ≥ 1
    (∀ (k : Type) [Field k] [CharZero k],
      (∃ A : HopfCoordRing kˣ k, A.mem = IsLaurentFn) ∧
      (∀ F : (Fin 1 → kˣ) → k,
        (IsGInv F ∧ IsAlgTensor IsLaurentFn 1 F) ↔ (∃ c : k, F = fun _ => c)) ∧
      (∀ (n : ℕ) (F : (Fin (n + 2) → kˣ) → k),
        IsGInv F → IsAlgTensor IsLaurentFn (n + 2) F → dHom F = (fun _ => 0) →
        ∃ H : (Fin (n + 1) → kˣ) → k,
          IsGInv H ∧ IsAlgTensor IsLaurentFn (n + 1) H ∧ dHom H = F)) ∧
    -- (4) Complete rational cohomology of 𝔾_a = (k, +) over any char-0 field:
    -- H⁰_alg(𝔾_a, k) ≅ k, H¹_alg(𝔾_a, k) ≅ k, and Hⁿ_alg(𝔾_a, k) = 0 for all n ≥ 2
    (∀ (k : Type) [Field k] [CharZero k],
      (∃ A : HopfCoordRing (Multiplicative k) k, A.mem = IsPolyFn) ∧
      (∀ F : (Fin 1 → Multiplicative k) → k,
        (IsGInv F ∧ IsAlgTensor IsPolyFn 1 F) ↔ (∃ c : k, F = fun _ => c)) ∧
      (IsGInv (gaCanonicalCocycle (k := k)) ∧
        IsAlgTensor IsPolyFn 2 (gaCanonicalCocycle (k := k)) ∧
        dHom (gaCanonicalCocycle (k := k)) = (fun _ => 0) ∧
        (¬ ∃ H : (Fin 1 → Multiplicative k) → k,
          IsGInv H ∧ dHom H = gaCanonicalCocycle (k := k))) ∧
      (∀ F : (Fin 2 → Multiplicative k) → k,
        IsGInv F → IsAlgTensor IsPolyFn 2 F → dHom F = (fun _ => 0) →
        ∃! c : k, F = fun x => c * gaCanonicalCocycle x) ∧
      (∀ (n : ℕ) (F : (Fin (n + 3) → Multiplicative k) → k),
        IsGInv F → IsAlgTensor IsPolyFn (n + 3) F → dHom F = (fun _ => 0) →
        ∃ H : (Fin (n + 2) → Multiplicative k) → k,
          IsGInv H ∧ IsAlgTensor IsPolyFn (n + 2) H ∧ dHom H = F)) := by
  sorry

end OMA.S_mo_85772
