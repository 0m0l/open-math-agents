import Mathlib

/-!
# Lusztig correspondence and unipotent support

Source: https://mathoverflow.net/questions/371937

For a connected reductive algebraic group `G` over `K = overline{𝔽_p}` defined over `𝔽_q`
(`q = p^r`, `r ≥ 1`), Lusztig associates to an irreducible complex representation `π` of `G^F`
its unipotent support `mathscr{O}_π`, the unique maximal unipotent conjugacy class of `G` (in
the Zariski closure order `mathscr{O}_1 ⊆ overline{mathscr{O}_2}`) on whose `𝔽_q`-rational points
the character of `π` is nontrivial (with nonvanishing average). For two irreducible
representations `ρ` and `σ` in the same Lusztig series `mathcal{E}(G^F, s)` satisfying
`mathscr{O}_ρ ⊆ overline{mathscr{O}_σ}`, the main question asks whether the unipotent supports of
their images `𝔏(ρ)` and `𝔏(σ)` under the Lusztig correspondence
`𝔏 : mathcal{E}(G^F, s) → mathcal{E}(C_{G*}(s)^{F*}, 1)` must be comparable in the closure order
(one contained in the Zariski closure of the other).

Formalization notes:
* We state the closure-order comparability question for split connected reductive linear
  algebraic groups `G ≤ GL(n, K)` defined over `𝔽_q` (`q = p^r`) in split root-datum self-duality
  (`G* = G`) and regular split-Levi Lusztig series `mathcal{E}(G^F, s)` whose dual centralizer
  `L = C_G(s)` is an `F`-stable Levi subgroup of an `F`-stable parabolic subgroup `P = L ⋉ U`.
* In this setting, the semisimple element `s ∈ T^F ∩ Z(L)^F` pairs with a linear character
  `θ : L^F →* ℂˣ` in `mathcal{E}(L^F, s)`, principal-series unipotent characters `ψ` of `L^F`
  are irreducible constituents of `Ind_{(B ∩ L)^F}^{L^F}(1) = R_T^L(1)`, and the inverse of the
  Lusztig correspondence `𝔏` sends `ψ ∈ mathcal{E}(L^F, 1)` to the Harish-Chandra induced
  character `R_L^G(θ · ψ) = Ind_{P^F}^{G^F}(infl_{L^F}^{P^F}(θ · ψ)) ∈ mathcal{E}(G^F, s)`
  (Digne–Michel, *Representations of Finite Groups of Lie Type*, Prop. 8.26 and Thm. 13.25).
-/

open scoped BigOperators

namespace OMA.S_mo_371937

/-- Abbreviation for the general linear group `GL(n, K)`. -/
abbrev GLn (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  Matrix.GeneralLinearGroup (Fin n) K

/-- Closed-embedding coordinates `(g_{i,j}, det(g⁻¹))` of `g ∈ GL(n, K)` in `𝔸^{n²+1}(K)`. -/
def glCoords {n : ℕ} {K : Type*} [CommRing K] (g : GLn n K) :
    (Fin n × Fin n) ⊕ Unit → K
  | Sum.inl idx => (g : Matrix (Fin n) (Fin n) K) idx.1 idx.2
  | Sum.inr () => ((g⁻¹ : GLn n K) : Matrix (Fin n) (Fin n) K).det

/-- A subset `S ⊆ GL(n, K)` is Zariski-closed if it is the common zero locus of a family of
regular functions on `GL(n, K)`. -/
def IsZariskiClosed {n : ℕ} {K : Type*} [CommRing K] (S : Set (GLn n K)) : Prop :=
  ∃ P : Set (MvPolynomial ((Fin n × Fin n) ⊕ Unit) K),
    S = {g : GLn n K | ∀ f ∈ P, MvPolynomial.eval (glCoords g) f = 0}

/-- The relative Zariski closure of a subset `S ⊆ H` inside a subgroup `H ≤ GL(n, K)`. -/
def zariskiClosure {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    (S : Set H) : Set H :=
  {x : H | ∀ f : MvPolynomial ((Fin n × Fin n) ⊕ Unit) K,
    (∀ y ∈ S, MvPolynomial.eval (glCoords y.1) f = 0) →
      MvPolynomial.eval (glCoords x.1) f = 0}

/-- A subgroup `H ≤ GL(n, K)` is Zariski-connected if it cannot be partitioned into two nonempty
disjoint relatively Zariski-closed subsets. -/
def IsZariskiConnected {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K)) : Prop :=
  ∀ C₁ C₂ : Set (GLn n K), IsZariskiClosed C₁ → IsZariskiClosed C₂ →
    (H : Set (GLn n K)) ⊆ C₁ ∪ C₂ →
    (H : Set (GLn n K)) ∩ (C₁ ∩ C₂) = ∅ →
    (H : Set (GLn n K)) ∩ C₁ = ∅ ∨ (H : Set (GLn n K)) ∩ C₂ = ∅

/-- An element `g ∈ GL(n, K)` is unipotent if `(g - 1)^n = 0`. -/
def IsUnipotent {n : ℕ} {K : Type*} [CommRing K] (g : GLn n K) : Prop :=
  ((g : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0

/-- A subgroup `H ≤ GL(n, K)` is a connected reductive linear algebraic group if it is
Zariski-closed, Zariski-connected, and has trivial unipotent radical. -/
def IsConnectedReductive {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K)) : Prop :=
  IsZariskiClosed (H : Set (GLn n K)) ∧
  IsZariskiConnected H ∧
  ∀ U : Subgroup (GLn n K), U ≤ H →
    IsZariskiClosed (U : Set (GLn n K)) →
    IsZariskiConnected U →
    (∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
    (∀ u ∈ U, IsUnipotent u) →
    U = ⊥

/-- A subgroup `B ≤ GL(n, K)` is a Borel subgroup of `H ≤ GL(n, K)` if it is a maximal
Zariski-closed, Zariski-connected, solvable subgroup of `H`. -/
def IsBorelSubgroup {n : ℕ} {K : Type*} [CommRing K]
    (H B : Subgroup (GLn n K)) : Prop :=
  B ≤ H ∧
  IsZariskiClosed (B : Set (GLn n K)) ∧
  IsZariskiConnected B ∧
  Group.IsSolvable B ∧
  ∀ B' : Subgroup (GLn n K), B ≤ B' → B' ≤ H →
    IsZariskiClosed (B' : Set (GLn n K)) →
    IsZariskiConnected B' →
    Group.IsSolvable B' →
    B' = B

/-- The standard `p^r`-Frobenius group endomorphism of `GL(n, K)` in characteristic `p`. -/
def glFrob (n p : ℕ) [Fact p.Prime] (r : ℕ) (K : Type*) [CommRing K] [CharP K p] :
    GLn n K →* GLn n K :=
  Matrix.GeneralLinearGroup.map ((frobenius K p) ^ r)

/-- A subgroup `H ≤ GL(n, K)` is `p^r`-Frobenius stable (`𝔽_{p^r}`-rational). -/
def IsFrobStable {n p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [CommRing K] [CharP K p]
    (H : Subgroup (GLn n K)) : Prop :=
  ∀ g : GLn n K, g ∈ H ↔ glFrob n p r K g ∈ H

/-- The finite group `H^F` of `p^r`-Frobenius fixed points of `H ≤ GL(n, K)`. -/
def frobFixed {n p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [CommRing K] [CharP K p]
    (H : Subgroup (GLn n K)) : Subgroup H :=
  MonoidHom.eqLocus ((glFrob n p r K).comp H.subtype) H.subtype

/-- A homomorphism `τ : (Fin d → Kˣ) →* GL(n, K)` is an `𝔽_{p^r}`-split maximal torus of `G` if
it is injective, its regular coordinates are Laurent monomials, it intertwines `p^r`-Frobenius,
and its image `T = τ.range` is Zariski-closed, lies in `G`, and equals its centralizer in `G`. -/
def IsSplitMaximalTorus {n d p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [Field K] [CharP K p]
    (G T : Subgroup (GLn n K)) (τ : (Fin d → Kˣ) →* GLn n K) : Prop :=
  Function.Injective τ ∧
  T = τ.range ∧
  T ≤ G ∧
  IsZariskiClosed (T : Set (GLn n K)) ∧
  IsZariskiConnected T ∧
  (∀ i j : Fin n,
    (∀ t : Fin d → Kˣ, ((τ t : GLn n K) : Matrix (Fin n) (Fin n) K) i j = 0) ∨
    (∃ (c : K) (m : Fin d → ℤ), ∀ t : Fin d → Kˣ,
      ((τ t : GLn n K) : Matrix (Fin n) (Fin n) K) i j = c * ∏ k : Fin d, (t k : K) ^ (m k))) ∧
  (∀ t : Fin d → Kˣ, glFrob n p r K (τ t) = τ (fun k => t k ^ (p ^ r))) ∧
  ∀ g ∈ G, (∀ t ∈ T, g * t = t * g) → g ∈ T

/-- A nontrivial additive one-parameter subgroup `u : 𝔾_a(K) → GL(n, K)` with polynomial matrix
entries. -/
def IsPolyOneParamSubgroup {n : ℕ} {K : Type*} [CommRing K]
    (u : Multiplicative K →* GLn n K) : Prop :=
  (∃ x : K, u (Multiplicative.ofAdd x) ≠ 1) ∧
  ∀ i j : Fin n, ∃ P : Polynomial K, ∀ x : K,
    ((u (Multiplicative.ofAdd x) : GLn n K) : Matrix (Fin n) (Fin n) K) i j = P.eval x

/-- A nonzero weight `a : Fin d → ℤ` is a root of `(G, τ)`. -/
def IsRoot {n d : ℕ} {K : Type*} [Field K] (G : Subgroup (GLn n K))
    (τ : (Fin d → Kˣ) →* GLn n K) (a : Fin d → ℤ) : Prop :=
  a ≠ 0 ∧ ∃ u : Multiplicative K →* GLn n K,
    IsPolyOneParamSubgroup u ∧
    (∀ x : K, u (Multiplicative.ofAdd x) ∈ G) ∧
    ∀ (t : Fin d → Kˣ) (x : K),
      τ t * u (Multiplicative.ofAdd x) * (τ t)⁻¹ =
        u (Multiplicative.ofAdd ((∏ k : Fin d, (t k : K) ^ (a k)) * x))

/-- A root–coroot pair `(a, b)` of `(G, τ)` witnessed by a polynomial homomorphism
`φ : SL(2, K) →* G`. -/
def IsRootCorootPair {n d : ℕ} {K : Type*} [Field K] (G : Subgroup (GLn n K))
    (τ : (Fin d → Kˣ) →* GLn n K) (a b : Fin d → ℤ) : Prop :=
  a ≠ 0 ∧
  (∑ k : Fin d, a k * b k = 2) ∧
  ∃ (φ : Matrix.SpecialLinearGroup (Fin 2) K →* GLn n K)
    (u : Multiplicative K →* GLn n K),
    (∀ m, φ m ∈ G) ∧
    IsPolyOneParamSubgroup u ∧
    (∀ (m : Matrix.SpecialLinearGroup (Fin 2) K) (x : K),
      (m : Matrix (Fin 2) (Fin 2) K) = Matrix.of ![![1, x], ![0, 1]] →
        φ m = u (Multiplicative.ofAdd x)) ∧
    (∀ (m : Matrix.SpecialLinearGroup (Fin 2) K) (c : Kˣ),
      (m : Matrix (Fin 2) (Fin 2) K) = Matrix.of ![![(c : K), 0], ![0, ((c⁻¹ : Kˣ) : K)]] →
        φ m = τ (fun k => c ^ (b k))) ∧
    ∀ (t : Fin d → Kˣ) (x : K),
      τ t * u (Multiplicative.ofAdd x) * (τ t)⁻¹ =
        u (Multiplicative.ofAdd ((∏ k : Fin d, (t k : K) ^ (a k)) * x))

/-- An `𝔽_{p^r}`-rational split connected reductive group `G` in root-datum self-duality via
`(T, τ)`, equipped with an `𝔽_{p^r}`-stable Borel subgroup `B ≥ T` and an `𝔽_{p^r}`-stable
parabolic subgroup `P = L ⋉ U ≥ B` with Levi factor `L ≥ T` and unipotent radical `U`. -/
def IsSelfDualSplitLeviDatum {n d p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [Field K] [CharP K p]
    (G B T P L U : Subgroup (GLn n K)) (τ : (Fin d → Kˣ) →* GLn n K) : Prop :=
  1 ≤ r ∧
  IsConnectedReductive G ∧ IsFrobStable r G ∧
  IsBorelSubgroup G B ∧ IsFrobStable r B ∧
  IsSplitMaximalTorus r G T τ ∧ T ≤ B ∧
  (∀ a : Fin d → ℤ, IsRoot G τ a → IsRootCorootPair G τ a a) ∧
  B ≤ P ∧ P ≤ G ∧ IsZariskiClosed (P : Set (GLn n K)) ∧ IsFrobStable r P ∧
  T ≤ L ∧ L ≤ P ∧ IsConnectedReductive L ∧ IsFrobStable r L ∧
  IsBorelSubgroup L (B ⊓ L) ∧
  U ≤ P ∧ IsZariskiClosed (U : Set (GLn n K)) ∧ IsZariskiConnected U ∧ IsFrobStable r U ∧
  (∀ x ∈ P, ∀ u ∈ U, x * u * x⁻¹ ∈ U) ∧
  (∀ u ∈ U, IsUnipotent u) ∧
  (∀ x ∈ P, ∃ l ∈ L, ∃ u ∈ U, x = l * u) ∧
  L ⊓ U = ⊥

/-- A semisimple element `s ∈ T^F` with full centralizer `C_G(s) = L` paired under standard
split torus duality with a linear character `θ : L^F →* ℂˣ` defining the Lusztig series
`mathcal{E}(G^F, s)`. -/
def IsRegularLeviSeriesPair {n d p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [Field K] [CharP K p]
    (G L : Subgroup (GLn n K)) (τ : (Fin d → Kˣ) →* GLn n K)
    (s : GLn n K) (θ : frobFixed r L →* ℂˣ) : Prop :=
  (∀ g ∈ G, g ∈ L ↔ g * s = s * g) ∧
  (∀ l : frobFixed r L, IsUnipotent l.1.1 → θ l = 1) ∧
  ∃ (g₀ : Kˣ) (ω : ℂˣ) (e : Fin d → ℕ),
    (g₀ : K) ^ (p ^ r) = (g₀ : K) ∧
    (∀ c : Kˣ, (c : K) ^ (p ^ r) = (c : K) → ∃ m : ℕ, g₀ ^ m = c) ∧
    orderOf ω = p ^ r - 1 ∧
    s = τ (fun k => g₀ ^ (e k)) ∧
    ∀ (a : Fin d → ℕ) (l : frobFixed r L),
      l.1.1 = τ (fun k => g₀ ^ (a k)) →
        θ l = ω ^ (∑ k : Fin d, e k * a k)

/-- The `H`-conjugacy class of `u ∈ H`. -/
def conjClass {H : Type*} [Group H] (u : H) : Set H :=
  {v : H | ∃ g : H, v = g * u * g⁻¹}

/-- A subset `O ⊆ H` is a unipotent conjugacy class of `H ≤ GL(n, K)`. -/
def IsUnipotentClass {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    (O : Set H) : Prop :=
  ∃ u : H, IsUnipotent u.1 ∧ O = conjClass u

/-- A function `χ : Γ → ℂ` is an irreducible complex character of a group `Γ` if it is the trace
character of a finite-dimensional irreducible complex representation of `Γ`. -/
def IsIrreducibleCharacter {Γ : Type*} [Group Γ] (χ : Γ → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (π : Representation ℂ Γ V),
    IsSimpleOrder (Submodule (MonoidAlgebra ℂ Γ) π.asModule) ∧
    ∀ g : Γ, χ g = LinearMap.trace ℂ V (π g)

/-- An irreducible character `ψ` of `L^F` is a principal-series unipotent character if it occurs
with nonzero multiplicity in the induced Borel character `Ind_{B_L^F}^{L^F}(1) = R_T^L(1)`. -/
def IsPrincipalUnipotentCharacter {n p : ℕ} [Fact p.Prime] (r : ℕ)
    {K : Type*} [Field K] [CharP K p] (L BL : Subgroup (GLn n K))
    (ψ : frobFixed r L → ℂ) : Prop :=
  open scoped Classical in
  IsIrreducibleCharacter ψ ∧
  (∑ᶠ l : frobFixed r L,
    starRingEnd ℂ (ψ l) *
      ∑ᶠ x : frobFixed r L, if (x.1.1 * l.1.1 * x.1.1⁻¹) ∈ BL then (1 : ℂ) else 0) ≠ 0

/-- Harish-Chandra parabolic induction `R_L^G(φ) = Ind_{P^F}^{G^F}(infl_{L^F}^{P^F}(φ))` of a
class function `φ : L^F → ℂ` across `P = L ⋉ U`. -/
noncomputable def harishChandraInd {n p : ℕ} [Fact p.Prime] (r : ℕ)
    {K : Type*} [Field K] [CharP K p] (G P L U : Subgroup (GLn n K))
    (φ : frobFixed r L → ℂ) (g : frobFixed r G) : ℂ :=
  open scoped Classical in
  ((Nat.card (frobFixed r P) : ℂ)⁻¹) *
    ∑ᶠ x : frobFixed r G,
      ∑ᶠ l : frobFixed r L,
        if (∃ u : frobFixed r U, x.1.1 * g.1.1 * x.1.1⁻¹ = l.1.1 * u.1.1) then φ l else 0

/-- Lusztig's unipotent support `mathscr{O}_χ` of an irreducible character `χ` of `H^F`: a
unipotent conjugacy class `O` of `H` on whose `F`-fixed points `χ` has nonzero sum, such that
every unipotent conjugacy class `O'` of `H` on whose `F`-fixed points `χ` is not identically zero
is contained in the Zariski closure `overline{O}`. -/
def IsUnipotentSupport {n p : ℕ} [Fact p.Prime] (r : ℕ) {K : Type*} [Field K] [CharP K p]
    (H : Subgroup (GLn n K)) (χ : frobFixed r H → ℂ) (O : Set H) : Prop :=
  open scoped Classical in
  IsUnipotentClass H O ∧
  (∑ᶠ u : frobFixed r H, if (u : H) ∈ O then χ u else 0) ≠ 0 ∧
  ∀ O' : Set H, IsUnipotentClass H O' →
    (∃ u : frobFixed r H, (u : H) ∈ O' ∧ χ u ≠ 0) →
    O' ⊆ zariskiClosure H O

/-- For any two irreducible representations `ρ` and `σ` in the same split-Levi Lusztig series
`mathcal{E}(G^F, s)` with unipotent supports satisfying `mathscr{O}_ρ ⊆ overline{mathscr{O}_σ}`,
must one of the unipotent supports of their Lusztig correspondents `𝔏(ρ)` and `𝔏(σ)` in
`mathcal{E}(C_{G*}(s)^F, 1)` be contained in the Zariski closure of the other? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (r n d : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (G B T P L U : Subgroup (GLn n K)) (τ : (Fin d → Kˣ) →* GLn n K)
      (s : GLn n K) (θ : frobFixed r L →* ℂˣ)
      (ψρ ψσ : frobFixed r L → ℂ)
      (Oρ Oσ : Set G) (OLρ OLσ : Set L),
      IsSelfDualSplitLeviDatum r G B T P L U τ →
      IsRegularLeviSeriesPair r G L τ s θ →
      IsPrincipalUnipotentCharacter r L (B ⊓ L) ψρ →
      IsPrincipalUnipotentCharacter r L (B ⊓ L) ψσ →
      let ρ := harishChandraInd r G P L U (fun l => (θ l : ℂ) * ψρ l)
      let σ := harishChandraInd r G P L U (fun l => (θ l : ℂ) * ψσ l)
      IsIrreducibleCharacter ρ →
      IsIrreducibleCharacter σ →
      IsUnipotentSupport r G ρ Oρ →
      IsUnipotentSupport r G σ Oσ →
      IsUnipotentSupport r L ψρ OLρ →
      IsUnipotentSupport r L ψσ OLσ →
      Oρ ⊆ zariskiClosure G Oσ →
      OLρ ⊆ zariskiClosure L OLσ ∨ OLσ ⊆ zariskiClosure L OLρ := by
  sorry

end OMA.S_mo_371937
