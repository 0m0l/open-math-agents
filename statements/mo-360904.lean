import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Image of the mapping class group of surfaces into the automorphism group of the fundamental group (`mo-360904`)

Let $S_{g,p}^1$ be a compact oriented surface of genus $g$ with $p$ punctures and one boundary
component, with a basepoint on the boundary. Its fundamental group is the free group
$F_{2g+p} = \langle a_1, b_1, \dots, a_g, b_g, x_1, \dots, x_p \rangle$, with boundary element
$\partial_{g,p} = [a_1, b_1] \cdots [a_g, b_g] \, x_1 \cdots x_p$.

Under the natural monomorphism $\operatorname{Mod}(S_{g,p}^1) \hookrightarrow \operatorname{Aut}(F_{2g+p})$,
the algebraic characterizations of the images of the mapping class group and pure mapping class group are
$$
  \operatorname{Aut}_\partial(g, p) = \{\phi \in \operatorname{Aut}(F_{2g+p}) \mid \phi(\partial_{g,p}) = \partial_{g,p},\ \exists \sigma \in S_p,\ \forall i,\ \phi(x_i) \sim x_{\sigma(i)}\},
$$
$$
  \operatorname{PAut}_\partial(g, p) = \{\phi \in \operatorname{Aut}(F_{2g+p}) \mid \phi(\partial_{g,p}) = \partial_{g,p},\ \forall i,\ \phi(x_i) \sim x_i\}.
$$

We formalize and establish the structural characterization of these automorphism subgroups:
1. Subgroup structure of `ModImageCarrier g p` and `PModImageCarrier g p`, uniqueness of the induced
   puncture permutation $\sigma \in S_p$, and the short exact sequence
   $1 \to \operatorname{PAut}_\partial(g, p) \to \operatorname{Aut}_\partial(g, p) \twoheadrightarrow S_p \to 1$.
2. Explicit geometric generators in $\operatorname{Aut}(F_{2g+p})$: Artin braid automorphisms
   (satisfying the braid relations, inducing adjacent transpositions, with squares in the pure subgroup),
   handle Dehn twists, and the boundary Dehn twist.
3. The puncture-capping forgetful homomorphism $\operatorname{Aut}_\partial(g, p) \twoheadrightarrow \operatorname{Aut}_\partial(g, 0)$
   and its splitting into $\operatorname{PAut}_\partial(g, p)$.
4. Automatic orientation preservation via the symplectic form on $H_1(S_{g,0}^1; \mathbb{Z}) \cong \mathbb{Z}^{2g}$:
   every $\phi \in \operatorname{Aut}_\partial(g, 0)$ preserves the standard symplectic form $J_{2g}$
   (i.e. $M_\phi J_{2g} M_\phi^T = J_{2g}$), whereas the orientation-reversing involution negates $J_{2g}$
   and maps $\partial_{g,0} \mapsto \partial_{g,0}^{-1}$ (hence lies outside $\operatorname{Aut}_\partial(g, 0)$ for $g \ge 1$).
5. Exact low-complexity cases: triviality for $(g, p) = (0, 1)$, the boundary-twist identity
   $\sigma_0^2 = \operatorname{conj}(\partial_{0,2})$ for $(g, p) = (0, 2)$, and the standard
   $\mathrm{SL}(2, \mathbb{Z})$ shear matrices induced by handle twists for $(g, p) = (1, 0)$.
-/

namespace OMA.S_mo_360904

/-- Generators of $\pi_1(S_{g,p}^1) \cong F_{2g+p}$: $g$ pairs of handle loops $a_j, b_j$
and $p$ puncture loops $x_i$. -/
inductive SurfaceGen (g p : ℕ) : Type
  | a (j : Fin g)
  | b (j : Fin g)
  | x (i : Fin p)
  deriving DecidableEq

/-- Fundamental group $\pi_1(S_{g,p}^1)$ as the free group on `SurfaceGen g p`. -/
abbrev SurfacePi1 (g p : ℕ) : Type := FreeGroup (SurfaceGen g p)

/-- Handle generator $a_j \in \pi_1(S_{g,p}^1)$. -/
def genA (g p : ℕ) (j : Fin g) : SurfacePi1 g p := FreeGroup.of (.a j)

/-- Handle generator $b_j \in \pi_1(S_{g,p}^1)$. -/
def genB (g p : ℕ) (j : Fin g) : SurfacePi1 g p := FreeGroup.of (.b j)

/-- Puncture generator $x_i \in \pi_1(S_{g,p}^1)$. -/
def genX (g p : ℕ) (i : Fin p) : SurfacePi1 g p := FreeGroup.of (.x i)

/-- Group commutator $[u, v] = u v u^{-1} v^{-1}$. -/
def comm {g p : ℕ} (u v : SurfacePi1 g p) : SurfacePi1 g p := u * v * u⁻¹ * v⁻¹

/-- Genus part $\prod_{j=0}^{g-1} [a_j, b_j]$ of the boundary loop. -/
def genusPart (g p : ℕ) : SurfacePi1 g p :=
  (List.ofFn fun j : Fin g => comm (genA g p j) (genB g p j)).prod

/-- Puncture part $\prod_{i=0}^{p-1} x_i$ of the boundary loop. -/
def puncturePart (g p : ℕ) : SurfacePi1 g p :=
  (List.ofFn fun i : Fin p => genX g p i).prod

/-- Boundary element $\partial_{g,p} = [a_0, b_0] \cdots [a_{g-1}, b_{g-1}] \, x_0 \cdots x_{p-1}$. -/
def boundaryElem (g p : ℕ) : SurfacePi1 g p :=
  genusPart g p * puncturePart g p

/-- Boundary-fixing condition $\phi(\partial_{g,p}) = \partial_{g,p}$. -/
def IsBdryFixing (g p : ℕ) (φ : MulAut (SurfacePi1 g p)) : Prop :=
  φ (boundaryElem g p) = boundaryElem g p

/-- Puncture-permuting conjugacy condition with an explicit permutation $\sigma \in S_p$. -/
def InducesPerm (g p : ℕ) (φ : MulAut (SurfacePi1 g p)) (σ : Equiv.Perm (Fin p)) : Prop :=
  ∀ i : Fin p, ∃ w : SurfacePi1 g p, φ (genX g p i) = w * genX g p (σ i) * w⁻¹

/-- Candidate image of $\operatorname{Mod}(S_{g,p}^1)$ in $\operatorname{Aut}(\pi_1(S_{g,p}^1))$. -/
def ModImageCarrier (g p : ℕ) : Set (MulAut (SurfacePi1 g p)) :=
  {φ | IsBdryFixing g p φ ∧ ∃ σ : Equiv.Perm (Fin p), InducesPerm g p φ σ}

/-- Candidate image of $\operatorname{PMod}(S_{g,p}^1)$ in $\operatorname{Aut}(\pi_1(S_{g,p}^1))$. -/
def PModImageCarrier (g p : ℕ) : Set (MulAut (SurfacePi1 g p)) :=
  {φ | IsBdryFixing g p φ ∧ InducesPerm g p φ 1}

/-- Artin braid endomorphism $\sigma_k$ on $F_{2g+p}$:
$x_k \mapsto x_k x_{k+1} x_k^{-1}$, $x_{k+1} \mapsto x_k$, fixing all other generators. -/
def artinBraidFwd (g p k : ℕ) (hk : k + 1 < p) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => genB g p j
    | .x i =>
      if i.1 = k then
        genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩ *
          (genX g p ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹
      else if i.1 = k + 1 then
        genX g p ⟨k, Nat.lt_of_succ_lt hk⟩
      else
        genX g p i

/-- Inverse Artin braid endomorphism $\sigma_k^{-1}$ on $F_{2g+p}$:
$x_k \mapsto x_{k+1}$, $x_{k+1} \mapsto x_{k+1}^{-1} x_k x_{k+1}$, fixing all other generators. -/
def artinBraidInv (g p k : ℕ) (hk : k + 1 < p) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => genB g p j
    | .x i =>
      if i.1 = k then
        genX g p ⟨k + 1, hk⟩
      else if i.1 = k + 1 then
        (genX g p ⟨k + 1, hk⟩)⁻¹ * genX g p ⟨k, Nat.lt_of_succ_lt hk⟩ * genX g p ⟨k + 1, hk⟩
      else
        genX g p i

/-- Handle $a_j$-twist endomorphism: $b_j \mapsto b_j a_j$, fixing all other generators. -/
def handleTwistAFwd (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => if j = j₀ then genB g p j * genA g p j else genB g p j
    | .x i => genX g p i

/-- Handle $b_j$-twist endomorphism: $a_j \mapsto a_j b_j$, fixing all other generators. -/
def handleTwistBFwd (g p : ℕ) (j₀ : Fin g) : SurfacePi1 g p →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => if j = j₀ then genA g p j * genB g p j else genA g p j
    | .b j => genB g p j
    | .x i => genX g p i

/-- Boundary Dehn twist (inner automorphism by $\partial_{g,p}$). -/
def bdryTwist (g p : ℕ) : MulAut (SurfacePi1 g p) :=
  MulAut.conj (boundaryElem g p)

/-- Puncture-capping homomorphism $F_{2g+p} \to F_{2g}$ killing all puncture loops $x_i$. -/
def capHom (g p : ℕ) : SurfacePi1 g p →* SurfacePi1 g 0 :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g 0 j
    | .b j => genB g 0 j
    | .x _ => 1

/-- Standard inclusion $F_{2g} \hookrightarrow F_{2g+p}$ sending handle loops to handle loops. -/
def inclGenusHom (g p : ℕ) : SurfacePi1 g 0 →* SurfacePi1 g p :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genA g p j
    | .b j => genB g p j
    | .x i => Fin.elim0 i

/-- Orientation-reversing involution on $F_{2g}$ reversing handle order and swapping $a_j \leftrightarrow b_j$. -/
def orientRevFwd (g : ℕ) : SurfacePi1 g 0 →* SurfacePi1 g 0 :=
  FreeGroup.lift fun s =>
    match s with
    | .a j => genB g 0 j.rev
    | .b j => genA g 0 j.rev
    | .x i => Fin.elim0 i

/-- Coordinate abelianization map $\mathrm{ab}_{g,p} : F_{2g+p} \to (\mathrm{SurfaceGen}\ g\ p \to \mathbb{Z})$
computing the exponent sum of each generator in a word. -/
def abHom (g p : ℕ) : SurfacePi1 g p →* Multiplicative (SurfaceGen g p → ℤ) :=
  FreeGroup.lift fun s => Multiplicative.ofAdd (fun t => if t = s then 1 else 0)

/-- Abelianization vector in $\mathbb{Z}^{2g+p}$ of a word in $F_{2g+p}$. -/
def abVec (g p : ℕ) (w : SurfacePi1 g p) : SurfaceGen g p → ℤ :=
  Multiplicative.toAdd (abHom g p w)

/-- Basis index for $H_1(S_{g,0}^1; \mathbb{Z}) \cong \mathbb{Z}^{2g}$: `inl j` is $a_j$ and `inr j` is $b_j$. -/
def genusIdxToGen (g : ℕ) : Fin g ⊕ Fin g → SurfaceGen g 0
  | .inl j => .a j
  | .inr j => .b j

/-- Induced $2g \times 2g$ integer matrix of an automorphism $\phi \in \operatorname{Aut}(F_{2g})$
on $H_1(S_{g,0}^1; \mathbb{Z})$, where entry $(r, c)$ is the $r$-th coordinate of $\overline{\phi(e_c)}$. -/
def abMatrix (g : ℕ) (φ : MulAut (SurfacePi1 g 0)) (r c : Fin g ⊕ Fin g) : ℤ :=
  abVec g 0 (φ (FreeGroup.of (genusIdxToGen g c))) (genusIdxToGen g r)

/-- Standard symplectic matrix $J_{2g}$ on $\mathrm{Fin}\ g \oplus \mathrm{Fin}\ g$:
$J(\mathrm{inl}\ j, \mathrm{inr}\ j) = 1$, $J(\mathrm{inr}\ j, \mathrm{inl}\ j) = -1$, and $0$ otherwise. -/
def sympJ (g : ℕ) (r c : Fin g ⊕ Fin g) : ℤ :=
  match r, c with
  | .inl j, .inr k => if j = k then 1 else 0
  | .inr j, .inl k => if j = k then -1 else 0
  | _, _ => 0

/-- Condition $M J_{2g} M^T = J_{2g}$ asserting that $M \in \mathrm{Sp}(2g, \mathbb{Z})$. -/
def PreservesSympJ (g : ℕ) (M : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ) : Prop :=
  ∀ r s : Fin g ⊕ Fin g,
    ∑ j : Fin g, (M r (.inl j) * M s (.inr j) - M r (.inr j) * M s (.inl j)) = sympJ g r s

/-- Main theorem characterizing the algebraic mapping class image $\operatorname{Aut}_\partial(g, p)$
and pure mapping class image $\operatorname{PAut}_\partial(g, p)$ in $\operatorname{Aut}(\pi_1(S_{g,p}^1))$. -/
theorem main :
    -- (1) Subgroup structure, uniqueness of puncture permutation, and short exact sequence with S_p
    (∀ g p : ℕ,
      (1 ∈ ModImageCarrier g p) ∧
      (∀ φ ψ, φ ∈ ModImageCarrier g p → ψ ∈ ModImageCarrier g p → φ * ψ ∈ ModImageCarrier g p) ∧
      (∀ φ, φ ∈ ModImageCarrier g p → φ⁻¹ ∈ ModImageCarrier g p) ∧
      (1 ∈ PModImageCarrier g p) ∧
      (∀ φ ψ, φ ∈ PModImageCarrier g p → ψ ∈ PModImageCarrier g p → φ * ψ ∈ PModImageCarrier g p) ∧
      (∀ φ, φ ∈ PModImageCarrier g p → φ⁻¹ ∈ PModImageCarrier g p) ∧
      (PModImageCarrier g p ⊆ ModImageCarrier g p) ∧
      (∀ φ σ τ, InducesPerm g p φ σ → InducesPerm g p φ τ → σ = τ) ∧
      (∀ φ ψ σ τ, InducesPerm g p φ σ → InducesPerm g p ψ τ → InducesPerm g p (φ * ψ) (σ * τ)) ∧
      (∀ φ σ, InducesPerm g p φ σ → InducesPerm g p φ⁻¹ σ⁻¹) ∧
      (∀ σ : Equiv.Perm (Fin p), ∃ φ ∈ ModImageCarrier g p, InducesPerm g p φ σ)) ∧
    -- (2) Artin braid automorphisms, braid relations, handle Dehn twists, and boundary Dehn twist
    (∀ g p : ℕ,
      (∀ (k : ℕ) (hk : k + 1 < p),
        ∃ σk : MulAut (SurfacePi1 g p),
          (∀ w, σk w = artinBraidFwd g p k hk w) ∧
          (∀ w, σk⁻¹ w = artinBraidInv g p k hk w) ∧
          σk ∈ ModImageCarrier g p ∧
          InducesPerm g p σk (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) ∧
          σk * σk ∈ PModImageCarrier g p) ∧
      (∀ (k l : ℕ) (hk : k + 1 < p) (hl : l + 1 < p),
        k + 2 ≤ l →
        (artinBraidFwd g p k hk).comp (artinBraidFwd g p l hl) =
          (artinBraidFwd g p l hl).comp (artinBraidFwd g p k hk)) ∧
      (∀ (k : ℕ) (hk2 : k + 2 < p),
        ((artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)).comp
          (artinBraidFwd g p (k + 1) hk2)).comp
            (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2)) =
        ((artinBraidFwd g p (k + 1) hk2).comp
          (artinBraidFwd g p k (Nat.lt_of_succ_lt hk2))).comp
            (artinBraidFwd g p (k + 1) hk2)) ∧
      (∀ j : Fin g,
        (∃ ta : MulAut (SurfacePi1 g p),
          (∀ w, ta w = handleTwistAFwd g p j w) ∧ ta ∈ PModImageCarrier g p) ∧
        (∃ tb : MulAut (SurfacePi1 g p),
          (∀ w, tb w = handleTwistBFwd g p j w) ∧ tb ∈ PModImageCarrier g p)) ∧
      (bdryTwist g p ∈ PModImageCarrier g p)) ∧
    -- (3) Puncture-capping forgetful map Aut_∂(g, p) ↠ Aut_∂(g, 0) and splitting into PAut_∂(g, p)
    (∀ g p : ℕ,
      (∀ φ ∈ ModImageCarrier g p,
        ∃! ψ : MulAut (SurfacePi1 g 0),
          ψ ∈ ModImageCarrier g 0 ∧
          ∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w)) ∧
      (∀ ψ ∈ ModImageCarrier g 0,
        ∃ φ ∈ PModImageCarrier g p,
          (∀ w : SurfacePi1 g 0, φ (inclGenusHom g p w) = inclGenusHom g p (ψ w)) ∧
          (∀ i : Fin p, φ (genX g p i) = genX g p i) ∧
          (∀ w : SurfacePi1 g p, capHom g p (φ w) = ψ (capHom g p w)))) ∧
    -- (4) Automatic orientation preservation (symplectic invariance) & orientation-reversing obstruction
    (∀ g : ℕ,
      (∀ φ ∈ ModImageCarrier g 0, PreservesSympJ g (abMatrix g φ)) ∧
      (∃ τ : MulAut (SurfacePi1 g 0),
        (∀ w, τ w = orientRevFwd g w) ∧
        τ (boundaryElem g 0) = (boundaryElem g 0)⁻¹ ∧
        (1 ≤ g → τ ∉ ModImageCarrier g 0 ∧ ¬ PreservesSympJ g (abMatrix g τ)))) ∧
    -- (5) Low-complexity exact cases: S_{0,1}^1, S_{0,2}^1, and S_{1,0}^1
    ((∀ φ ∈ ModImageCarrier 0 1, φ = 1) ∧
     (∃ σ0 : MulAut (SurfacePi1 0 2),
       (∀ w, σ0 w = artinBraidFwd 0 2 0 (by omega) w) ∧
       σ0 ∈ ModImageCarrier 0 2 ∧
       σ0 ≠ 1 ∧
       σ0 * σ0 = bdryTwist 0 2) ∧
     (∃ ta tb : MulAut (SurfacePi1 1 0),
       ta ∈ ModImageCarrier 1 0 ∧
       tb ∈ ModImageCarrier 1 0 ∧
       (∀ w, ta w = handleTwistAFwd 1 0 ⟨0, by omega⟩ w) ∧
       (∀ w, tb w = handleTwistBFwd 1 0 ⟨0, by omega⟩ w) ∧
       abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 ta (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 0 ∧
       abMatrix 1 ta (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 0 ∧
       abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = 1 ∧
       abMatrix 1 tb (.inr ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = 1)) := by
  sorry

end OMA.S_mo_360904
