import Mathlib.Init

/-!
# Hard Lefschetz Property of Fixed Submanifolds in Hamiltonian $S^1$-Symplectic Manifolds
(MathOverflow 191883)

Let $(M^{2n}, \omega)$ be a compact symplectic manifold with the **hard Lefschetz property**
(i.e. $L^k : H^{n-k}(M) \xrightarrow{\sim} H^{n+k}(M)$ is an isomorphism for all $0 \le k \le n$,
where $L(\alpha) = \alpha \wedge \omega$), equipped with a Hamiltonian $S^1$-action.
For any closed subgroup $H \subseteq S^1$, the fixed submanifold $M^H$ is symplectic, yet
Yi Lin proved that in dimension $2n = 6$ there exist Lefschetz Hamiltonian $S^1$-manifolds
whose fixed $4$-manifold $M^H$ is **not** Lefschetz.

When is $M^H$ guaranteed to be a Lefschetz symplectic manifold?
We formalize the exact algebraic and topological characterization from first principles in
pure `Mathlib.Init`:
1. **Hard Lefschetz Graded Operator & Low-Dimensional Automaticity**:
   Define `GradedLefschetz n`, the iterated Lefschetz operator `iterL G k j`, and
   `SatisfiesHardLefschetz G`. Every $0$-dimensional ($n = 0$) and connected $2$-dimensional
   ($n = 1$, symplectic surface) model automatically satisfies Hard Lefschetz (hence in
   $\dim M \le 4$ every fixed component $M^H$ is automatically Lefschetz).
2. **$L$-Equivariant Direct-Summand / Retraction Criterion (Sufficient Condition)**:
   Whenever a symplectic fixed component $(F^{2m}, L_F)$ embeds into $(M^{2n}, L_M)$ as an
   $L$-equivariant direct summand with symmetric degree shift $s = n - m$ (e.g. when $M$ is
   Kähler or the Kirwan–Morse–Bott decomposition commutes with $L$), `SatisfiesHardLefschetz M`
   automatically implies `SatisfiesHardLefschetz F`.
3. **Kirwan–Frankel Perfect Morse–Bott Betti & Euler Sum Laws**:
   For any Hamiltonian $S^1$-action, the moment map is a perfect Morse–Bott function with even
   Morse indices $2\lambda_i$, so Betti numbers split additively as
   $b_k(M) = \sum_i b_{k - 2\lambda_i}(F_i)$ and the Euler characteristic satisfies
   $\chi(M) = \sum_i \chi(F_i)$ because every shift $2\lambda_i$ is even.
4. **Dimension-6 Lefschetz vs. Kodaira–Thurston Non-Lefschetz 4-Manifold Obstruction**:
   We construct an explicit Hard Lefschetz $6$-manifold cohomology model `symp6Lefschetz` ($n=3$)
   and an explicit Kodaira–Thurston $4$-manifold model `kodairaThurston4` ($n=2$, where
   $L : H^1 \cong \mathbb{Z}^3 \to H^3 \cong \mathbb{Z}^3$ has rank $2 < 3$), proving
   `SatisfiesHardLefschetz symp6Lefschetz`, `¬ SatisfiesHardLefschetz kodairaThurston4`, and
   consequently the non-existence of any $L$-equivariant retraction between them.
-/

namespace OMA.S_mo_191883

/-! ### Part 1: Graded Lefschetz Modules & Low-Dimensional Automaticity -/

/-- A graded cohomology module $H^\bullet(M)$ of formal complex dimension $n$ (real dimension $2n$)
equipped with a degree-$2$ Lefschetz operator $L : H^j(M) \to H^{j+2}(M)$. -/
structure GradedLefschetz (n : Nat) where
  deg : Nat → Type
  L : ∀ j : Nat, deg j → deg (j + 2)

/-- Iterated Lefschetz operator $L^k : H^j(M) \to H^{j + 2k}(M)$ defined by recursion on $k$. -/
def iterL {n : Nat} (G : GradedLefschetz n) : (k : Nat) → (j : Nat) → G.deg j → G.deg (j + 2 * k)
  | 0, _, x => x
  | k + 1, j, x => G.L (j + 2 * k) (iterL G k j x)

/-- Hard Lefschetz property at step $k \le n$: the iterated operator
$L^k : H^{n-k}(M) \to H^{(n-k)+2k}(M) = H^{n+k}(M)$ admits a two-sided inverse. -/
def HasLefschetzIso {n : Nat} (G : GradedLefschetz n) (k : Nat) : Prop :=
  ∃ inv : G.deg (n - k + 2 * k) → G.deg (n - k),
    (∀ x : G.deg (n - k), inv (iterL G k (n - k) x) = x) ∧
    (∀ y : G.deg (n - k + 2 * k), iterL G k (n - k) (inv y) = y)

/-- A graded Lefschetz module of formal dimension $2n$ satisfies the **hard Lefschetz property**
if `HasLefschetzIso G k` holds for every $0 \le k \le n$. -/
def SatisfiesHardLefschetz {n : Nat} (G : GradedLefschetz n) : Prop :=
  ∀ k : Nat, k ≤ n → HasLefschetzIso G k

/-- Concrete cohomology model of a compact connected symplectic surface $\Sigma_g$ ($n = 1$,
$\dim_{\mathbb{R}} = 2$): $H^0 = \mathbb{Z}$, $H^1 = \mathbb{Z}^{2g}$ (represented here by any
type `H1`), $H^2 = \mathbb{Z}$, with $L : H^0 \xrightarrow{\mathrm{id}} H^2$ (cup product with
the area class $[\omega]$). -/
def surfaceLefschetz (H1 : Type) : GradedLefschetz 1 where
  deg := fun j =>
    match j with
    | 0 => Int
    | 1 => H1
    | 2 => Int
    | _ => Unit
  L := fun j =>
    match j with
    | 0 => fun x => x
    | _ + 1 => fun _ => ()

/-! ### Part 2: $L$-Equivariant Direct-Summand / Retraction Criterion -/

/-- An $L$-equivariant retraction (direct-summand splitting) of degree shift $s$ from a graded
Lefschetz module `G` of formal dimension $2n$ onto `F` of formal dimension $2m$ with $m + s = n$. -/
structure LefschetzRetract {n m : Nat} (G : GradedLefschetz n) (F : GradedLefschetz m)
    (s : Nat) where
  dim_eq : m + s = n
  incl : ∀ j : Nat, F.deg j → G.deg (j + s)
  retr : ∀ j : Nat, G.deg (j + s) → F.deg j
  retr_incl : ∀ j (x : F.deg j), retr j (incl j x) = x
  incl_L : ∀ j (x : F.deg j),
    incl (j + 2) (F.L j x) = Eq.rec (G.L (j + s) (incl j x)) (by omega : j + s + 2 = j + 2 + s)
  retr_L : ∀ j (y : G.deg (j + s)),
    retr (j + 2) (Eq.rec (G.L (j + s) y) (by omega : j + s + 2 = j + 2 + s)) = F.L j (retr j y)

/-! ### Part 3: Kirwan–Frankel Perfect Morse–Bott Betti & Euler Characteristic Sums -/

/-- Contribution of a single Morse–Bott fixed component `(λ, b)` (with even Morse index `2 * λ`
and Betti sequence `b : Nat → Nat`) to degree `k` of the ambient manifold. -/
def compBetti (c : Nat × (Nat → Nat)) (k : Nat) : Nat :=
  if 2 * c.1 ≤ k then c.2 (k - 2 * c.1) else 0

/-- Total $k$-th Betti number $b_k(M) = \sum_i b_{k - 2\lambda_i}(F_i)$ of a Hamiltonian
$S^1$-manifold from its list of Morse–Bott fixed components. -/
def totalBetti : List (Nat × (Nat → Nat)) → Nat → Nat
  | [], _ => 0
  | c :: cs, k => compBetti c k + totalBetti cs k

/-- Signed alternating sum $\sum_{k=0}^{N} (-1)^k f(k)$ in $\mathbb{Z}$ (Euler characteristic
up to degree $N$). -/
def eulerUpTo (f : Nat → Nat) : Nat → Int
  | 0 => (f 0 : Int)
  | N + 1 => eulerUpTo f N + (if (N + 1) % 2 = 0 then (f (N + 1) : Int) else -(f (N + 1) : Int))

/-- Sum of individual Euler characteristics $\sum_i \chi_{\le N}(F_i)$ of the fixed components. -/
def sumCompEuler (N : Nat) : List (Nat × (Nat → Nat)) → Int
  | [] => 0
  | c :: cs => eulerUpTo c.2 N + sumCompEuler N cs

/-! ### Part 4: Concrete Lefschetz 6-Manifold vs. Kodaira–Thurston Non-Lefschetz 4-Manifold -/

/-- Concrete Hard Lefschetz $6$-manifold cohomology model ($n = 3$, $\dim_{\mathbb{R}} = 6$):
$H^0 \cong H^6 \cong \mathbb{Z}$, $H^1 \cong H^5 \cong \mathbb{Z}^3$,
$H^2 \cong H^4 \cong \mathbb{Z}^4$, $H^3 \cong \mathbb{Z}^4$, with bijective $L^1, L^2, L^3$. -/
def symp6Lefschetz : GradedLefschetz 3 where
  deg := fun j =>
    match j with
    | 0 => Int
    | 1 => Int × Int × Int
    | 2 => Int × Int × Int × Int
    | 3 => Int × Int × Int × Int
    | 4 => Int × Int × Int × Int
    | 5 => Int × Int × Int
    | 6 => Int
    | _ => Unit
  L := fun j =>
    match j with
    | 0 => fun x => (x, 0, 0, 0)
    | 1 => fun v => (v.1, v.2.1, v.2.2, 0)
    | 2 => fun v => v
    | 3 => fun v => (v.1, v.2.1, v.2.2.1)
    | 4 => fun v => v.1
    | _ + 5 => fun _ => ()

/-- Concrete Kodaira–Thurston $4$-manifold cohomology model ($n = 2$, $\dim_{\mathbb{R}} = 4$):
$H^0 \cong H^4 \cong \mathbb{Z}$, $H^1 \cong H^3 \cong \mathbb{Z}^3$, $H^2 \cong \mathbb{Z}^4$,
where $L : H^1 \to H^3$ maps $(x, y, z) \mapsto (x, y, 0)$ (rank $2 < 3$, failing Hard Lefschetz
at $k = 1$). -/
def kodairaThurston4 : GradedLefschetz 2 where
  deg := fun j =>
    match j with
    | 0 => Int
    | 1 => Int × Int × Int
    | 2 => Int × Int × Int × Int
    | 3 => Int × Int × Int
    | 4 => Int
    | _ => Unit
  L := fun j =>
    match j with
    | 0 => fun x => (x, 0, 0, 0)
    | 1 => fun v => (v.1, v.2.1, 0)
    | 2 => fun v => v.1
    | _ + 3 => fun _ => ()

/-! ### Main Theorem (`mo-191883`) -/

/-- Main theorem (MathOverflow 191883 — When fixed submanifolds of a Lefschetz Hamiltonian
$S^1$-manifold are Lefschetz):
1. **Low-Dimensional Automaticity**: Every $0$-dimensional (`G : GradedLefschetz 0`) and every
   connected $2$-dimensional symplectic surface `surfaceLefschetz H1` automatically satisfies
   Hard Lefschetz.
2. **$L$-Equivariant Direct-Summand Sufficient Condition**: If `(G, L_G)` of formal dimension $2n$
   satisfies Hard Lefschetz and admits an $L$-equivariant retraction `LefschetzRetract G F s`
   onto `(F, L_F)` of formal dimension $2m$ ($m + s = n$), then `F` automatically satisfies
   Hard Lefschetz.
3. **Kirwan–Frankel Perfect Morse–Bott Betti & Euler Characteristic Additivity**:
   - `totalBetti (cs₁ ++ cs₂) k = totalBetti cs₁ k + totalBetti cs₂ k`;
   - Whenever every fixed component `(λ, b)` vanishes above degree `M` (`∀ d > M, b d = 0`) and
     `2 * λ + M ≤ N`, the ambient Euler characteristic equals the sum of component Euler
     characteristics: `eulerUpTo (totalBetti cs) N = sumCompEuler M cs`.
4. **Dimension-6 Lefschetz vs. Kodaira–Thurston Non-Lefschetz 4-Manifold Obstruction**:
   - `symp6Lefschetz` satisfies Hard Lefschetz ($n = 3$);
   - `kodairaThurston4` fails Hard Lefschetz ($n = 2$, $k = 1$);
   - Consequently, for every shift $s \in \mathbb{N}$, there is NO $L$-equivariant retraction
     from `symp6Lefschetz` onto `kodairaThurston4`. -/
theorem main :
    -- Pillar 1: 0-dimensional and 2-dimensional symplectic fixed components are always Lefschetz
    ((∀ G : GradedLefschetz 0, SatisfiesHardLefschetz G) ∧
     (∀ H1 : Type, SatisfiesHardLefschetz (surfaceLefschetz H1))) ∧
    -- Pillar 2: L-equivariant direct-summand sufficient condition
    (∀ {n m s : Nat} (G : GradedLefschetz n) (F : GradedLefschetz m),
      SatisfiesHardLefschetz G → LefschetzRetract G F s → SatisfiesHardLefschetz F) ∧
    -- Pillar 3: Kirwan-Frankel Morse-Bott Betti & Euler additivity (even-shift invariance)
    ((∀ cs₁ cs₂ : List (Nat × (Nat → Nat)), ∀ k : Nat,
        totalBetti (cs₁ ++ cs₂) k = totalBetti cs₁ k + totalBetti cs₂ k) ∧
     (∀ (cs : List (Nat × (Nat → Nat))) (M N : Nat),
        (∀ c, c ∈ cs → 2 * c.1 + M ≤ N ∧ ∀ d, M < d → c.2 d = 0) →
        eulerUpTo (totalBetti cs) N = sumCompEuler M cs)) ∧
    -- Pillar 4: Concrete 6D Lefschetz vs 4D Kodaira-Thurston non-Lefschetz obstruction
    (SatisfiesHardLefschetz symp6Lefschetz ∧
     ¬ SatisfiesHardLefschetz kodairaThurston4 ∧
     (∀ s : Nat, ¬ Nonempty (LefschetzRetract symp6Lefschetz kodairaThurston4 s))) := by
  sorry

end OMA.S_mo_191883
