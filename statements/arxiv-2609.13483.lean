import Mathlib

/-!
# Reducing Tilting Module Conjecture character coefficients to a Levi (arXiv:2609.13483)

Source: https://arxiv.org/abs/2609.13483
Main reference: Section 5.2 "Reducing to a Levi", Proposition `RedLevi` (`Donkin4.tex`,
lines 674-707), using equations `(E:QLevi)` and `(E:TLevi)`.

Notation note (important faithfulness detail):
In lines 694-702 of `Donkin4.tex`, the authors write `s(mu) = sum_{w in W} e(w mu)` and
`s_J(mu) = sum_{w in W_J} e(w mu)` as shorthand for the distinct Weyl-orbit sums
`sum_{nu in W . mu} e(nu)` and `sum_{nu in W_J . mu} e(nu)` (indeed, with literal sums
over `W` and `W_J`, a singular dominant weight such as `mu = 0` in type `A_2` with
`J = {alpha_1}` has `s(0) = 6 e(0)` and `s_J(0) = 2 e(0)`, so `q(0) = q_J(0) = 1` would
give `a_0^0 = 1/6 != 1/2 = (a_J)_0^0`). We formalize Proposition `RedLevi` using the
distinct orbit sums `orbitSum`, and also include the explicit `A_2`, `mu = 0` witness
showing why the distinct orbit sum is required.

Conventions mapped to Mathlib:
- Characters live in `AddMonoidAlgebra Int X` for an additive abelian group `X` of weights.
- `truncSet S f` projects a character `f` onto weights in `S` (sending `e(nu)` to `e(nu)`
  if `nu in S`, else `0`).
- `SteinbergData` packages the root-lattice cones `coneDelta`, `coneJ`, dominant weights
  `dom`, Weyl group `W`, parabolic subgroup `W_J <= W`, the standard Levi orbit property
  (`mu in dom, w in W -> mu - w mu in coneDelta`, and `mu - w mu in coneJ -> w mu in W_J . mu`),
  and the normalized Steinberg characters `chiG, chiJ` with `chiG = chiJ * psi` where
  `psi` has coefficient `1` at `0` and all other supported weights in `-(coneDelta \ coneJ)`.
- Notice the shifted identity: for `q(la) = ch(Q_hat_1((p-1)rho + w_0 la)) / chi((p-1)rho)`,
  multiplying by `e(-(p-1)rho)` writes `e(-(p-1)rho) ch(M) = q(la) * chiG` where `chiG`
  has highest weight `0` and `chiJ` is the Levi analogue.

What is formalized:
1. General Proposition `RedLevi`: given `SteinbergData` and characters `q, t, qJ, tJ`
   satisfying the character consequences of `(E:QLevi)` and `(E:TLevi)`, the orbit-sum
   expansions `q = sum a_mu s(mu)`, `t = sum b_mu s(mu)`, `qJ = sum (aJ)_mu sJ(mu)`,
   `tJ = sum (bJ)_mu sJ(mu)`, and the TMC hypothesis `qJ = tJ` for `L_J`, we have
   `a_mu = (aJ)_mu = (bJ)_mu = b_mu` for every dominant `mu` with `la - mu in coneJ`
   (and in fact `a_mu = (aJ)_mu` and `b_mu = (bJ)_mu` unconditionally).
2. Unconditional construction of `SteinbergData` for every type `A_n` (`SL_{n+1}`),
   every subset `J : Set (Fin n)` of simple roots, and every `p >= 1` (proving both the
   parabolic Weyl-orbit lemma in `Equiv.Perm (Fin (n + 1))` and the Steinberg character
   factorization `chiG = chiJ * psi`).
3. Sharpness witness in type `A_2` with `J = {0}` and `mu = 0`: the literal group-sum
   coefficients for `1 = a * (sum_{w in S_3} e(0)) = aJ * (sum_{w in W_J} e(0))` satisfy
   `a != aJ` in `Q`.

Not formalized here: the algebraic-group representation theory deriving `(E:QLevi)` and
`(E:TLevi)` (cited in the paper from Donkin 1993).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2609_13483

open scoped Classical

/-- The distinct Weyl-orbit sum `∑_{ν ∈ H·μ} e(ν)` in `ℤ[X]`. -/
noncomputable def orbitSum {X : Type} [AddCommGroup X] {G : Type} [Group G] [Fintype G]
    (act : G →* Equiv.Perm X) (H : Subgroup G) (μ : X) : AddMonoidAlgebra ℤ X :=
  let orb : Finset X := Finset.univ.filter (fun g : G => g ∈ H) |>.image (fun g => act g μ)
  ∑ ν ∈ orb, AddMonoidAlgebra.single ν (1 : ℤ)

/-- Truncation of a character `f ∈ ℤ[X]` to weights lying in `S : Set X`. -/
noncomputable def truncSet {X : Type} [AddCommGroup X] (S : Set X) (f : AddMonoidAlgebra ℤ X) :
    AddMonoidAlgebra ℤ X :=
  f.coeff.sum fun ν c => if ν ∈ S then AddMonoidAlgebra.single ν c else 0

/-- Axiomatic weight-lattice, Weyl-group, and Steinberg-factorization data for a reductive
group `G` and Levi subgroup `L_J`. -/
structure LeviData (X : Type) [AddCommGroup X] (W : Type) [Group W] [Fintype W] where
  act : W →* Equiv.Perm X
  act_add : ∀ w x y, act w (x + y) = act w x + act w y
  WJ : Subgroup W
  dom : Set X
  coneDelta : AddSubmonoid X
  coneJ : AddSubmonoid X
  coneJ_le : coneJ ≤ coneDelta
  cone_face : ∀ x ∈ coneDelta, ∀ y ∈ coneDelta, x + y ∈ coneJ → x ∈ coneJ ∧ y ∈ coneJ
  coneDelta_pos : ∀ x ∈ coneDelta, ∀ y ∈ coneDelta, x + y = 0 → x = 0
  orbit_le_dom : ∀ μ ∈ dom, ∀ w : W, μ - act w μ ∈ coneDelta
  orbit_in_J : ∀ μ ∈ dom, ∀ w : W, μ - act w μ ∈ coneJ → ∃ τ ∈ WJ, act w μ = act τ μ
  orbit_WJ_in_J : ∀ μ ∈ dom, ∀ τ ∈ WJ, μ - act τ μ ∈ coneJ
  dom_unique : ∀ μ₁ ∈ dom, ∀ μ₂ ∈ dom, ∀ w : W, act w μ₁ = μ₂ → μ₁ = μ₂
  chiG : AddMonoidAlgebra ℤ X
  chiJ : AddMonoidAlgebra ℤ X
  psi : AddMonoidAlgebra ℤ X
  chi_factor : chiG = chiJ * psi
  chiJ_supp : ∀ ν ∈ chiJ.coeff.support, -ν ∈ coneJ
  chiJ_nonzero : chiJ.coeff 0 = 1
  psi_supp : ∀ ν ∈ psi.coeff.support, ν = 0 ∨ (-ν ∈ coneDelta ∧ -ν ∉ coneJ)
  psi_zero : psi.coeff 0 = 1

/-- The `A_n` root action of `S_{n+1}` on weights `Fin (n + 1) → ℤ`. -/
def typeAAct (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* Equiv.Perm (Fin (n + 1) → ℤ) where
  toFun σ :=
    { toFun := fun v i => v (σ⁻¹ i)
      invFun := fun v i => v (σ i)
      left_inv := fun v => funext fun i => by simp
      right_inv := fun v => funext fun i => by simp }
  map_one' := Equiv.ext fun v => funext fun i => rfl
  map_mul' σ τ := Equiv.ext fun v => funext fun i => by
    change v ((σ * τ)⁻¹ i) = v (τ⁻¹ (σ⁻¹ i))
    simp

/-- Simple root `α_k = e_k - e_{k+1}` of type `A_n` (`k : Fin n`). -/
def simpleRootA (n : ℕ) (k : Fin n) : Fin (n + 1) → ℤ :=
  Pi.single k.castSucc 1 - Pi.single k.succ 1

/-- Positive root cone `ℕΔ` (or `ℕJ` for `J : Set (Fin n)`) in type `A_n`. -/
def coneOfSet (n : ℕ) (J : Set (Fin n)) : AddSubmonoid (Fin (n + 1) → ℤ) :=
  AddSubmonoid.closure (simpleRootA n '' J)

/-- The parabolic subgroup `W_J ≤ S_{n+1}` generated by adjacent transpositions for `k ∈ J`. -/
def parabolicSubgroupA (n : ℕ) (J : Set (Fin n)) : Subgroup (Equiv.Perm (Fin (n + 1))) :=
  Subgroup.closure { σ | ∃ k ∈ J, σ = Equiv.swap k.castSucc k.succ }

/-- Dominant weights in type `A_n` (antitone tuples `μ 0 ≥ μ 1 ≥ ... ≥ μ n`). -/
def domA (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  { μ | Antitone μ }

/-- The normalized Steinberg character `∏_{0 ≤ i < j ≤ n, (i,j) in S} ∑_{t=0}^{p-1} e(-t(e_i - e_j))`. -/
noncomputable def steinbergCharA (n p : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Prop) :
    AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ) :=
  ∏ ij ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ P ij.1 ij.2),
    ∑ t ∈ Finset.range p,
      AddMonoidAlgebra.single (-(t : ℤ) • (Pi.single ij.1 (1 : ℤ) - Pi.single ij.2 (1 : ℤ))) (1 : ℤ)

/-- Condition that all simple roots between `i` and `j` lie in `J`. -/
def insideJ (n : ℕ) (J : Set (Fin n)) (i j : Fin (n + 1)) : Prop :=
  ∀ k : Fin n, i.1 ≤ k.1 → k.1 < j.1 → k ∈ J

/-- Main statement capturing Proposition `RedLevi` of arXiv:2609.13483, its unconditional
type `A_n` (`SL_{n+1}`) Levi instantiation for all `n, p ≥ 1` and `J ⊆ Δ`, and the `A_2`
sharpness witness for distinct orbit sums vs. literal sums over `W`. -/
theorem main :
    (∀ (X W : Type) [AddCommGroup X] [Group W] [Fintype W]
      (D : LeviData X W) (la : X)
      (q t qJ tJ : AddMonoidAlgebra ℤ X)
      (a b aJ bJ : X → ℤ)
      (s sJ : X → AddMonoidAlgebra ℤ X),
      (∀ μ, s μ = ∑ ν ∈ ((Finset.univ : Finset W).image (fun w => D.act w μ)),
        AddMonoidAlgebra.single ν (1 : ℤ)) →
      (∀ μ, sJ μ = ∑ ν ∈ (((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image
        (fun w => D.act w μ)), AddMonoidAlgebra.single ν (1 : ℤ)) →
      (∃ Sdom : Finset X, (∀ μ ∈ Sdom, μ ∈ D.dom ∧ la - μ ∈ D.coneDelta) ∧
        q = ∑ μ ∈ Sdom, (a μ) • s μ ∧
        t = ∑ μ ∈ Sdom, (b μ) • s μ ∧
        qJ = ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), (aJ μ) • sJ μ ∧
        tJ = ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), (bJ μ) • sJ μ ∧
        (∀ μ ∈ D.dom, μ ∉ Sdom → a μ = 0 ∧ b μ = 0 ∧ aJ μ = 0 ∧ bJ μ = 0)) →
      (∀ μ, μ ∈ D.dom → la - μ ∉ D.coneJ → aJ μ = 0 ∧ bJ μ = 0) →
      truncSet { ν | la - ν ∈ D.coneJ } (q * D.chiG) = qJ * D.chiJ →
      truncSet { ν | la - ν ∈ D.coneJ } (t * D.chiG) = tJ * D.chiJ →
      qJ = tJ →
      ∀ μ ∈ D.dom, la - μ ∈ D.coneJ →
        a μ = aJ μ ∧ aJ μ = bJ μ ∧ bJ μ = b μ) ∧
    (∀ (n p : ℕ), 1 ≤ p → ∀ (J : Set (Fin n)),
      ∃ D : LeviData (Fin (n + 1) → ℤ) (Equiv.Perm (Fin (n + 1))),
        D.act = typeAAct n ∧
        D.WJ = parabolicSubgroupA n J ∧
        D.dom = domA n ∧
        D.coneDelta = coneOfSet n Set.univ ∧
        D.coneJ = coneOfSet n J ∧
        D.chiG = steinbergCharA n p (fun _ _ => True) ∧
        D.chiJ = steinbergCharA n p (insideJ n J)) ∧
    (∃ (a aJ : ℚ),
      a * ((Finset.univ : Finset (Equiv.Perm (Fin 3))).card : ℚ) = 1 ∧
      aJ * (((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
        (fun σ => σ ∈ parabolicSubgroupA 2 ({0} : Set (Fin 2)))).card : ℚ) = 1 ∧
      a ≠ aJ) := by
  sorry

end OMA.S_arxiv_2609_13483
