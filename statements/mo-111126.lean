import Mathlib

/-!
# Are the canonical actions on Schubert cells linearizable?

Source: https://mathoverflow.net/questions/111126

Let `G ⊆ GL_m(k)` be a split reductive (in particular semisimple) linear algebraic group over a
characteristic-zero field `k`, with Borel subgroup `B ⊆ G`, standard parabolic subgroup `P ⊆ G`,
and Schubert cell `C = B w P / P ⊆ G / P`.

Let `Q ⊆ G` be the largest standard parabolic subgroup of `G` stabilizing `C` (or more generally
any standard parabolic subgroup stabilizing `C`), and let `L' = u L_Q u⁻¹` (`u ∈ U_Q`) be any Levi
subgroup of `Q`. We formalize and prove the affirmative answer:
1. There is a unique largest standard parabolic subgroup `Q_max = P_{J_max}` stabilizing `C`,
   characterized by `P_J` stabilizing `C` iff `J ⊆ J_max`.
2. For every standard parabolic `Q = P_J` stabilizing `C` (in particular `Q_max`) and every Levi
   subgroup `L' = u₀ L_J u₀⁻¹` (`u₀ ∈ U_J`) of `Q`, the action of `L'` on `C` is algebraically
   linearizable: there exist an algebraic linear representation `ρ : L' →* End_k(k^d)` (with
   matrix entries polynomial in the entries of `l` and `l⁻¹`) and a polynomial automorphism
   `ψ : k^d ≃ k^d` (both `ψ` and `ψ.symm` regular polynomial maps) such that `bruhatChart ∘ ψ` is
   an `L'`-equivariant bijection `k^d ≃ C` intertwining `ρ` with the canonical `L'`-action on `C`.
-/

namespace OMA.S_mo_111126

/-- Truncated matrix exponential on `m × m` matrices over a characteristic-zero field. -/
noncomputable def expMat {k : Type*} [Field k] {m : ℕ} (A : Matrix (Fin m) (Fin m) k) :
    Matrix (Fin m) (Fin m) k :=
  ∑ r ∈ Finset.range m, ((Nat.factorial r : k)⁻¹) • A ^ r

/-- Evaluation of an integer character `α : Fin r → ℤ` on a split torus element `x : Fin r → kˣ`. -/
def evalChar {k : Type*} [Field k] {r : ℕ} (α : Fin r → ℤ) (x : Fin r → kˣ) : k :=
  ∏ i : Fin r, (x i : k) ^ (α i)

/-- A map between affine spaces `(I → k) → (J → k)` is a regular polynomial morphism. -/
def IsPolyMap {k : Type*} [CommRing k] {I J : Type*} (f : (I → k) → (J → k)) : Prop :=
  ∀ j : J, ∃ p : MvPolynomial I k, ∀ x : I → k, f x j = MvPolynomial.eval x p

/-- A finite-dimensional representation of a matrix subgroup `L ≤ GL_m(k)` is algebraic (regular):
each matrix entry of `ρ l` is a polynomial in the matrix entries of `l` and `l⁻¹`. -/
def IsAlgebraicRep {k : Type*} [CommRing k] {m : ℕ} {I : Type*} [DecidableEq I]
    (L : Subgroup (Matrix.GeneralLinearGroup (Fin m) k))
    (ρ : L →* Module.End k (I → k)) : Prop :=
  ∀ a b : I, ∃ p : MvPolynomial (Fin m × Fin m ⊕ Fin m × Fin m) k,
    ∀ l : L,
      ρ l (Pi.single b (1 : k)) a =
        MvPolynomial.eval
          (Sum.elim
            (fun ij => (l.1 : Matrix (Fin m) (Fin m) k) ij.1 ij.2)
            (fun ij => ((l.1)⁻¹ : Matrix (Fin m) (Fin m) k) ij.1 ij.2))
          p

/-- Conjugation by `g ∈ GL_m(k)` normalizes a split torus `torus` with induced character-lattice
automorphism `w`. -/
def HasWeylAction {k : Type*} [Field k] {m r : ℕ}
    (torus : (Fin r → kˣ) →* Matrix.GeneralLinearGroup (Fin m) k)
    (g : Matrix.GeneralLinearGroup (Fin m) k)
    (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) : Prop :=
  ∀ x : Fin r → kˣ, ∃ y : Fin r → kˣ,
    g * torus x * g⁻¹ = torus y ∧
      ∀ α : Fin r → ℤ, evalChar α y = evalChar (w.symm α) x

/-- A split reductive (in particular semisimple) linear algebraic group `G ⊆ GL_m(k)` of torus
rank `r` with `s` simple roots, equipped with its split maximal torus, root system, Chevalley root
vectors, and simple Weyl representatives. -/
structure SplitReductiveGroup (k : Type) [Field k] [CharZero k] (m r s : ℕ) where
  G : Subgroup (Matrix.GeneralLinearGroup (Fin m) k)
  torus : (Fin r → kˣ) →* Matrix.GeneralLinearGroup (Fin m) k
  torus_inj : Function.Injective torus
  torus_mem : ∀ x, torus x ∈ G
  roots : Finset (Fin r → ℤ)
  posRoots : Finset (Fin r → ℤ)
  simple : Fin s → (Fin r → ℤ)
  zero_not_mem_roots : (0 : Fin r → ℤ) ∉ roots
  neg_mem_roots : ∀ α ∈ roots, -α ∈ roots
  posRoots_sub : posRoots ⊆ roots
  posRoots_disj : ∀ α ∈ posRoots, -α ∉ posRoots
  roots_dichotomy : ∀ α ∈ roots, α ∈ posRoots ∨ -α ∈ posRoots
  simple_mem_pos : ∀ j : Fin s, simple j ∈ posRoots
  simple_linIndep :
    LinearIndependent ℝ (fun j : Fin s => (fun i : Fin r => (simple j i : ℝ)))
  posRoots_nonneg_comb :
    ∀ α ∈ posRoots, ∃ c : Fin s → ℕ, α = ∑ j : Fin s, (c j : ℤ) • simple j
  coroot : Fin s → ((Fin r → ℤ) →+ ℤ)
  coroot_self : ∀ j : Fin s, coroot j (simple j) = 2
  simpleRefl : Fin s → (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)
  simpleRefl_eq : ∀ j : Fin s, ∀ α : Fin r → ℤ,
    simpleRefl j α = α - (coroot j α) • simple j
  simpleRefl_mem_roots : ∀ j : Fin s, ∀ α ∈ roots, simpleRefl j α ∈ roots
  simpleRefl_posRoots : ∀ j : Fin s, ∀ α ∈ posRoots, α ≠ simple j → simpleRefl j α ∈ posRoots
  X : (Fin r → ℤ) → Matrix (Fin m) (Fin m) k
  X_ne_zero : ∀ α ∈ roots, X α ≠ 0
  X_torus_conj : ∀ α ∈ roots, ∀ x : Fin r → kˣ,
    (torus x : Matrix (Fin m) (Fin m) k) * X α * ((torus x)⁻¹ : Matrix (Fin m) (Fin m) k) =
      evalChar α x • X α
  pos_assoc_nilp : ∀ f : Fin m → Matrix (Fin m) (Fin m) k,
    (∀ i : Fin m, f i ∈ Submodule.span k (X '' (posRoots : Set (Fin r → ℤ)))) →
      (List.ofFn f).prod = 0
  neg_assoc_nilp : ∀ f : Fin m → Matrix (Fin m) (Fin m) k,
    (∀ i : Fin m, f i ∈ Submodule.span k (X '' ((posRoots.image Neg.neg) : Set (Fin r → ℤ)))) →
      (List.ofFn f).prod = 0
  X_bracket : ∀ α ∈ roots, ∀ β ∈ roots, α + β ≠ 0 →
    (α + β ∈ roots → ∃ c : k, X α * X β - X β * X α = c • X (α + β)) ∧
    (α + β ∉ roots → X α * X β - X β * X α = 0)
  root_mem_G : ∀ α ∈ roots, ∀ t : k,
    ∃ g ∈ G, (g : Matrix (Fin m) (Fin m) k) = expMat (t • X α)
  sRep : Fin s → Matrix.GeneralLinearGroup (Fin m) k
  sRep_mem : ∀ j : Fin s, sRep j ∈ G
  sRep_conj_torus : ∀ j : Fin s, HasWeylAction torus (sRep j) (simpleRefl j)
  sRep_conj_X : ∀ j : Fin s, ∀ α ∈ roots, ∃ c : kˣ,
    (sRep j : Matrix (Fin m) (Fin m) k) * X α * ((sRep j)⁻¹ : Matrix (Fin m) (Fin m) k) =
      (c : k) • X (simpleRefl j α)
  sRep_mem_sl2 : ∀ j : Fin s, sRep j ∈ Subgroup.closure
    (Set.range torus ∪
      { g : Matrix.GeneralLinearGroup (Fin m) k | ∃ t : k,
        (g : Matrix (Fin m) (Fin m) k) = expMat (t • X (simple j)) ∨
        (g : Matrix (Fin m) (Fin m) k) = expMat (t • X (-simple j)) })

namespace SplitReductiveGroup

variable {k : Type} [Field k] [CharZero k] {m r s : ℕ}
variable (G : SplitReductiveGroup k m r s)

/-- Roots of the standard Levi subgroup associated to a subset `I` of simple roots. -/
noncomputable def leviRoots (I : Finset (Fin s)) : Finset (Fin r → ℤ) :=
  @Finset.filter _ (fun α => ∃ c : Fin s → ℤ, (∀ j, j ∉ I → c j = 0) ∧
    α = ∑ j : Fin s, c j • G.simple j) (Classical.decPred _) G.roots

/-- Roots of the unipotent radical `U_I` of the standard parabolic `P_I`. -/
noncomputable def radRoots (I : Finset (Fin s)) : Finset (Fin r → ℤ) :=
  G.posRoots \ G.leviRoots I

/-- Roots of the opposite unipotent radical `U_I⁻` of the standard parabolic `P_I`. -/
noncomputable def oppRadRoots (I : Finset (Fin s)) : Finset (Fin r → ℤ) :=
  (G.radRoots I).image Neg.neg

/-- Standard Levi subgroup `L_I ≤ G` containing the split maximal torus. -/
noncomputable def levi (I : Finset (Fin s)) : Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  Subgroup.closure
    (Set.range G.torus ∪
      { g : Matrix.GeneralLinearGroup (Fin m) k |
        ∃ α ∈ G.leviRoots I, ∃ t : k, (g : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α) })

/-- Unipotent radical `U_I` of the standard parabolic `P_I`. -/
noncomputable def radSubgroup (I : Finset (Fin s)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  Subgroup.closure
    { g : Matrix.GeneralLinearGroup (Fin m) k |
      ∃ α ∈ G.radRoots I, ∃ t : k, (g : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α) }

/-- Opposite unipotent radical `U_I⁻` of the standard parabolic `P_I`. -/
noncomputable def oppRadSubgroup (I : Finset (Fin s)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  Subgroup.closure
    { g : Matrix.GeneralLinearGroup (Fin m) k |
      ∃ α ∈ G.oppRadRoots I, ∃ t : k, (g : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α) }

/-- Standard parabolic subgroup `P_I = L_I ⊔ U_I`. -/
noncomputable def parabolic (I : Finset (Fin s)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  G.levi I ⊔ G.radSubgroup I

/-- Standard Borel subgroup `B = P_∅ = T ⊔ U`. -/
noncomputable def borel : Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  G.parabolic ∅

/-- Parabolic Weyl subgroup `W_I` generated by `{simpleRefl j | j ∈ I}`. -/
def weylSubgroup (I : Finset (Fin s)) : Subgroup ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
  Subgroup.closure (G.simpleRefl '' (I : Set (Fin s)))

/-- Subgroup of `N_G(T)` generated by the maximal torus and simple Weyl representatives. -/
def weylNormalizer : Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  Subgroup.closure (Set.range G.torus ∪ Set.range G.sRep)

/-- Standard BN-pair Bruhat / big-cell axioms for all standard parabolics of `G`. -/
def HasStandardBruhat : Prop :=
  (∀ I : Finset (Fin s), G.oppRadSubgroup I ⊓ G.parabolic I = ⊥) ∧
  (∀ (I : Finset (Fin s)) (n : Matrix.GeneralLinearGroup (Fin m) k)
    (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
      n ∈ G.parabolic I → HasWeylAction G.torus n w → w ∈ G.weylSubgroup I)

/-- Height of a positive root as the sum of its simple-root coefficients. -/
noncomputable def rootHeight (α : Fin r → ℤ) : ℕ :=
  if h : α ∈ G.posRoots then
    ∑ j : Fin s, Classical.choose (G.posRoots_nonneg_comb α h) j
  else 0

/-- Root subgroup element `x_α(t) = exp(t X_α) ∈ G`. -/
noncomputable def rootElem (α : Fin r → ℤ) (t : k) : Matrix.GeneralLinearGroup (Fin m) k :=
  if h : α ∈ G.roots then Classical.choose (G.root_mem_G α h t) else 1

/-- The Schubert cell `C = B n_w P_I / P_I ⊆ G / P_I`. -/
def schubertCell (I : Finset (Fin s)) (n_w : Matrix.GeneralLinearGroup (Fin m) k) :
    Set (Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) :=
  { q | ∃ b ∈ G.borel, q = ↑(b * n_w) }

/-- The set of positive roots `Φ_w = {γ ∈ Φ⁺ | w⁻¹(γ) ∈ Φ(U_I⁻)}` parametrizing `C`. -/
noncomputable def cellRoots (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :
    Finset (Fin r → ℤ) :=
  @Finset.filter _ (fun γ => w.symm γ ∈ G.oppRadRoots I) (Classical.decPred _) G.posRoots

/-- Fixed nondecreasing-height listing of `cellRoots I w`. -/
noncomputable def bruhatList (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :
    List (Fin r → ℤ) :=
  ((G.cellRoots I w).toList).mergeSort (fun a b => G.rootHeight a ≤ G.rootHeight b)

/-- Ordered product of root subgroup elements for the Bruhat affine chart of `C`. -/
noncomputable def bruhatElem (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
    (c : G.cellRoots I w → k) : Matrix.GeneralLinearGroup (Fin m) k :=
  ((G.bruhatList I w).map
    (fun γ => if h : γ ∈ G.cellRoots I w then G.rootElem γ (c ⟨γ, h⟩) else 1)).prod

/-- Canonical Bruhat affine-space chart `(Φ_w → k) → G / P_I` onto the Schubert cell `C`. -/
noncomputable def bruhatChart (I : Finset (Fin s)) (n_w : Matrix.GeneralLinearGroup (Fin m) k)
    (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (c : G.cellRoots I w → k) :
    Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I :=
  ↑(G.bruhatElem I w c * n_w)

/-- A standard parabolic `P_J` stabilizes the Schubert cell `C = B n_w P_I / P_I`. -/
def StabilizesCell (J I : Finset (Fin s)) (n_w : Matrix.GeneralLinearGroup (Fin m) k) : Prop :=
  ∀ g ∈ G.parabolic J, ∀ q ∈ G.schubertCell I n_w, g • q ∈ G.schubertCell I n_w

/-- Conjugated Levi subgroup `u₀ L_J u₀⁻¹` of `P_J` (for `u₀ ∈ U_J`). -/
noncomputable def conjLevi (J : Finset (Fin s)) (u₀ : Matrix.GeneralLinearGroup (Fin m) k) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  (G.levi J).map (MulAut.conj u₀).toMonoidHom

end SplitReductiveGroup

/-- Every Levi subgroup of every standard parabolic stabilizing a Schubert cell `C = B w P / P`
(in particular the unique largest stabilizing parabolic `Q_max`) acts algebraically linearizably
on `C`. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (m r s : ℕ)
      (G : SplitReductiveGroup k m r s),
      G.HasStandardBruhat →
      ∀ (I : Finset (Fin s)) (n_w : Matrix.GeneralLinearGroup (Fin m) k)
        (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
        n_w ∈ G.weylNormalizer →
        HasWeylAction G.torus n_w w →
        (∃ J_max : Finset (Fin s),
          ∀ J : Finset (Fin s), G.StabilizesCell J I n_w ↔ J ⊆ J_max) ∧
        (∀ (J : Finset (Fin s)), G.StabilizesCell J I n_w →
          ∀ u₀ ∈ G.radSubgroup J,
            ∃ (ρ : G.conjLevi J u₀ →* Module.End k (G.cellRoots I w → k))
              (ψ : (G.cellRoots I w → k) ≃ (G.cellRoots I w → k)),
              IsAlgebraicRep (G.conjLevi J u₀) ρ ∧
              IsPolyMap ψ ∧
              IsPolyMap ψ.symm ∧
              Set.BijOn (fun v => G.bruhatChart I n_w w (ψ v)) Set.univ
                (G.schubertCell I n_w) ∧
              ∀ (l : G.conjLevi J u₀) (v : G.cellRoots I w → k),
                (l : Matrix.GeneralLinearGroup (Fin m) k) • G.bruhatChart I n_w w (ψ v) =
                  G.bruhatChart I n_w w (ψ (ρ l v))) := by
  sorry

end OMA.S_mo_111126
