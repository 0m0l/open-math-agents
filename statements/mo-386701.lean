import Mathlib

/-!
# Haar mesure on $\mathrm{GL}_{d}(F)$

Source: https://mathoverflow.net/questions/386701 (M masa, 17 March 2021)
Credit: @sobrien032

Question (MathOverflow 386701, M masa, 17 March 2021). Let $F$ be a $\mathfrak{p}$-adic field and
$\mathscr{O}_{F}$ its valuation ring. For any measurable subset of $M_{d}(F)$ such as
$A = (a_{ij} + t^{\alpha_{ij}}\mathscr{O}_{F})_{1 \le i,j \le d}$, we define
$\mu_{M_{d}(F)}(A) = (1/q)^{\sum_{i,j}\alpha_{ij}}$, where $t$ is a uniformizer of $F$ and $q$ is
the order of the residue field of $F$. "I want to know a relation between $\mu_{M_{d}(F)}$ and a
left (or right) Haar measure on $\mathrm{GL}_{d}(F)$. Let $\mu$ be the left Haar measure on
$\mathrm{GL}_{d}(F)$ such that $\mu(\mathrm{GL}_{d}(\mathscr{O})) = 1$. The measurable subset $A$
on $M_{d}(F)$ as above, when $A \subset \mathrm{GL}_{d}(F)$, what is the relationship between the
value of $\mu(A)$ and $\mu_{M_{d}(F)}(A)$?"

`main` states the exact relation (noted up to the normalization constant in a comment by Bugs Bunny
on the question page): $\mu$ is also right-invariant (so $\mathrm{GL}_{d}(F)$ is unimodular), for
every measurable subset $S \subseteq \mathrm{GL}_{d}(F)$ we have
$$\mu(S) = \left(\prod_{k=1}^{d} (1 - q^{-k})\right)^{-1}
  \int_{S} |\det x|_{F}^{-d}\, d\mu_{M_{d}(F)}(x),$$
and whenever a box $A = (a_{ij} + t^{\alpha_{ij}}\mathscr{O}_{F})$ is contained in
$\mathrm{GL}_{d}(F)$, $|\det x|_{F} = |\det a|_{F}$ is constant on $A$ and hence
$$\mu(A) = \left(\prod_{k=1}^{d} (1 - q^{-k})\right)^{-1} |\det a|_{F}^{-d}\, \mu_{M_{d}(F)}(A).$$

Conventions and definitions:
* A $\mathfrak{p}$-adic field is formalized using Mathlib's `IsNonarchimedeanLocalField F`, the
  standard class of non-archimedean local fields (locally compact, non-discrete valuated fields,
  covering both finite extensions of $\mathbb{Q}_{p}$ and finite extensions of
  $\mathbb{F}_{p}((T))$; the formula is identical in all characteristics). Its valuation ring is
  `𝒪[F]`, its maximal ideal is `IsLocalRing.maximalIdeal 𝒪[F]`, and its finite residue field has
  cardinality `q = Nat.card (IsLocalRing.ResidueField ↥𝒪[F])`.
* A uniformizer of $F$ is an element `t : 𝒪[F]` generating the maximal ideal of `𝒪[F]`.
* `normalizedAbs F` is the normalized absolute value $|x|_{F}$ on $F$: $0$ at $0$ and
  $q^{\mathrm{log}(e(v(x)))}$ for $x \ne 0$, where $e : \mathrm{ValueGroupWithZero}\ F \simeq^{*o}
  \mathbb{Z}^{m0}$ is the unique order-preserving isomorphism (`valueGroupWithZeroIsoInt F`), so
  $|t|_{F} = q^{-1}$ for every uniformizer $t$.
* `matrixBox a t α` is the affine box
  $\{ M \in M_{d}(F) \mid \forall i,j,\, M_{ij} \in a_{ij} + t^{\alpha_{ij}}\mathscr{O}_{F} \}$,
  allowing arbitrary integer exponents $\alpha_{ij} \in \mathbb{Z}$.
* `glNormalizationConst F d` is $\left(\prod_{k=1}^{d} (1 - q^{-k})\right)^{-1}$ in $\mathbb{R}_{\ge 0}^{\infty}$.
* $M_{d}(F)$ is equipped with its Borel $\sigma$-algebra (`BorelSpace`), and
  $\mathrm{GL}_{d}(F) = \mathrm{Matrix.GeneralLinearGroup}\ (\mathrm{Fin}\ d)\ F$ inherits the
  subspace measurable space via `Units.instMeasurableSpace`. The compact open subgroup
  $\mathrm{GL}_{d}(\mathscr{O}_{F}) \subseteq \mathrm{GL}_{d}(F)$ is
  `Set.range (Matrix.GeneralLinearGroup.map 𝒪[F].subtype)`.
* $\mu_{M_{d}(F)}$ is any Borel additive Haar measure on $M_{d}(F)$ normalized by
  $\mu_{M_{d}(F)}(M_{d}(\mathscr{O}_{F})) = 1$; the first conjunct of `main` records that it
  agrees with the question's formula $(1/q)^{\sum_{i,j}\alpha_{ij}}$ on every box.
* The statement holds for all $d : \mathbb{N}$ (including the degenerate case $d = 0$, where the
  empty product is $1$ and both spaces are singletons of measure $1$). Nothing from the question
  was dropped.
-/

namespace OMA.S_mo_386701

open MeasureTheory ValuativeRel
open scoped ENNReal

open Classical in
/-- The normalized absolute value on a non-archimedean local field `F`, satisfying `|0| = 0` and
`|t| = q⁻¹` for every uniformizer `t`, where `q` is the cardinality of the residue field. -/
noncomputable def normalizedAbs (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : F) : ℝ :=
  if x = 0 then 0
  else (Nat.card (IsLocalRing.ResidueField ↥𝒪[F]) : ℝ) ^
    WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (ValuativeRel.valuation F x))

/-- The affine box in `M_d(F)` whose `(i, j)`-entry ranges over `a i j + t ^ (α i j) * 𝒪[F]`. -/
def matrixBox {F : Type*} [Field F] [ValuativeRel F] {d : ℕ}
    (a : Matrix (Fin d) (Fin d) F) (t : F) (α : Fin d → Fin d → ℤ) :
    Set (Matrix (Fin d) (Fin d) F) :=
  { M | ∀ i j, ∃ r : 𝒪[F], M i j = a i j + t ^ α i j * (r : F) }

/-- The normalization constant `(∏_{k=1}^d (1 - q⁻ᵏ))⁻¹` converting the unnormalized multiplicative
Haar measure `|det x|⁻ᵈ dμ_{M_d(F)}(x)` to the Haar measure giving `GL_d(𝒪[F])` mass `1`. -/
noncomputable def glNormalizationConst (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((∏ k ∈ Finset.Icc 1 d,
      (1 - (Nat.card (IsLocalRing.ResidueField ↥𝒪[F]) : ℝ)⁻¹ ^ k))⁻¹)

/-- Exact relation between the normalized additive Haar measure on `M_d(F)` and the normalized
left (equivalently right) Haar measure on `GL_d(F)` for a non-archimedean local field `F`, both
on general measurable subsets and on boxes `A = (a_{ij} + t^{α_{ij}} 𝒪_F) ⊆ GL_d(F)`. -/
theorem main :
    ∀ (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (d : ℕ)
      [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
      [BorelSpace (Matrix (Fin d) (Fin d) F)]
      (t : 𝒪[F]),
      IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t} →
      ∀ (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
        (μ : Measure (Matrix.GeneralLinearGroup (Fin d) F)) [μ.IsHaarMeasure],
        μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1 →
        μ (Set.range (Matrix.GeneralLinearGroup.map 𝒪[F].subtype)) = 1 →
        (∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
          μM (matrixBox a (t : F) α) =
            ENNReal.ofReal ((Nat.card (IsLocalRing.ResidueField ↥𝒪[F]) : ℝ)⁻¹ ^
              (∑ i, ∑ j, α i j))) ∧
        μ.IsMulRightInvariant ∧
        (∀ (S : Set (Matrix.GeneralLinearGroup (Fin d) F)),
          MeasurableSet S →
          μ S = glNormalizationConst F d *
            ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM) ∧
        (∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
          matrixBox a (t : F) α ⊆
            Set.range (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) →
          μ (Units.val ⁻¹' matrixBox a (t : F) α) =
            glNormalizationConst F d * ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) *
              μM (matrixBox a (t : F) α)) := by
  sorry

end OMA.S_mo_386701
