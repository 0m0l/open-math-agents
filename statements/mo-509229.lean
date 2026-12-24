import Mathlib

/-!
# Hochschild-Serre Spectral Sequence from the Explicit Bar Complex Filtration (MO 509229)

Given a short exact sequence of groups `1 → K →[ι] G →[π] Q → 1`, consider the normalized bar
complex `C_•(G)` (free abelian group on tuples `[x₁|⋯|xₙ]` with `xᵢ ∈ G \ {1}`) filtered by
`ℱ_i C_n(G)` spanned by tuples `[x₁|⋯|xₙ]` having at least `n - i` entries in `K` (equivalently,
at most `i` entries outside `K`).

We formalize:
1. The normalized bar complex `BarChainCoeff Γ M n` with coefficients in a left `Γ`-module `M`
   (specializing to trivial `ℤ` coefficients as `BarChain Γ n`) and its homology `BarHomologyCoeff`.
2. The increasing filtration `filtSub ι i n` on `BarChain G n` and its associated spectral sequence
   `SpecPage ι r p q = Z^r_{p,q} / (Z^{r-1}_{p-1,q+1} + B^{r-1}_{p,q})`.
3. The theorem that `ℱ_i C_•(G)` is a bounded subcomplex filtration of `C_•(G)`, that conjugation
   induces a unique left `Q`-action `qAct q` on `H_q(K)`, that the `E²`-page satisfies
   `E²_{p,q} ≃ₗ[ℤ] H_p(Q; H_q(K))` for all `p, q : ℕ`, and that the spectral sequence stabilizes
   and converges to the associated graded of `H_{p+q}(G)`.
-/

namespace OMA.S_mo_509229

open Classical

universe u v

/-- Normalized `n`-tuples in a group `Γ`: functions `Fin n → Γ` with no entry equal to `1`. -/
abbrev NormTuple (Γ : Type u) [One Γ] (n : ℕ) : Type u :=
  { x : Fin n → Γ // ∀ i : Fin n, x i ≠ 1 }

/-- The `n`-th chain group of the normalized bar complex of `Γ` with coefficients in `M`. -/
abbrev BarChainCoeff (Γ : Type u) [One Γ] (M : Type v) [AddCommGroup M] (n : ℕ) :
    Type (max u v) :=
  NormTuple Γ n →₀ M

/-- The `n`-th chain group of the normalized bar complex of `Γ` with trivial `ℤ` coefficients. -/
abbrev BarChain (Γ : Type u) [One Γ] (n : ℕ) : Type u :=
  BarChainCoeff Γ ℤ n

/-- Embedding a coefficient `m : M` at a tuple `x : Fin n → Γ`, vanishing if any entry is `1`. -/
noncomputable def mkBarCoeffLM {Γ : Type u} [One Γ] {M : Type v} [AddCommGroup M] {n : ℕ}
    (x : Fin n → Γ) : M →ₗ[ℤ] BarChainCoeff Γ M n :=
  if h : ∀ i : Fin n, x i ≠ 1 then Finsupp.lsingle ⟨x, h⟩ else 0

/-- Face `0` of `[x₀|⋯|xₙ]`: drop the first entry `x₀`. -/
def barFace0 {Γ : Type u} {n : ℕ} (x : Fin (n + 1) → Γ) : Fin n → Γ :=
  fun i => x i.succ

/-- Inner face `r + 1` of `[x₀|⋯|xₙ]`: multiply `x_r` and `x_{r+1}`. -/
def barFaceInner {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) (r : Fin n) : Fin n → Γ :=
  fun j =>
    if j.1 < r.1 then x j.castSucc
    else if j.1 = r.1 then x r.castSucc * x r.succ
    else x j.succ

/-- Last face `n + 1` of `[x₀|⋯|xₙ]`: drop the last entry `xₙ`. -/
def barFaceLast {Γ : Type u} {n : ℕ} (x : Fin (n + 1) → Γ) : Fin n → Γ :=
  fun i => x i.castSucc

/-- The normalized bar differential `∂ : C_{n+1}(Γ; M) → C_n(Γ; M)` for a left `Γ`-module `M`,
given by `[x₁|⋯|x_{n+1}] ⊗ m ↦ [x₂|⋯|x_{n+1}] ⊗ m + ∑_{i=1}^n (-1)^i [⋯|x_i x_{i+1}|⋯] ⊗ m
+ (-1)^{n+1} [x₁|⋯|x_n] ⊗ (x_{n+1} · m)`. -/
noncomputable def barDiffCoeff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) :
    BarChainCoeff Γ M (n + 1) →ₗ[ℤ] BarChainCoeff Γ M n :=
  Finsupp.lsum ℤ fun x =>
    mkBarCoeffLM (barFace0 x.1) +
    (∑ r : Fin n, ((-1 : ℤ) ^ (r.1 + 1)) • mkBarCoeffLM (barFaceInner x.1 r)) +
    ((-1 : ℤ) ^ (n + 1)) • (mkBarCoeffLM (barFaceLast x.1)).comp (act (x.1 (Fin.last n)))

/-- Outgoing bar differential in degree `n`, defined as `0` for `n = 0`. -/
noncomputable def barDiffOutCoeff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) :
    (n : ℕ) → BarChainCoeff Γ M n →ₗ[ℤ] BarChainCoeff Γ M (n - 1)
  | 0 => 0
  | n + 1 => barDiffCoeff act n

/-- The normalized bar differential with trivial `ℤ` coefficients. -/
noncomputable abbrev barDiff (Γ : Type u) [Group Γ] (n : ℕ) :
    BarChain Γ (n + 1) →ₗ[ℤ] BarChain Γ n :=
  barDiffCoeff (1 : Γ →* Module.End ℤ ℤ) n

/-- Outgoing normalized bar differential with trivial `ℤ` coefficients. -/
noncomputable abbrev barDiffOut (Γ : Type u) [Group Γ] (n : ℕ) :
    BarChain Γ n →ₗ[ℤ] BarChain Γ (n - 1) :=
  barDiffOutCoeff (1 : Γ →* Module.End ℤ ℤ) n

/-- Group homology `H_n(Γ; M)` computed by the normalized bar complex. -/
noncomputable abbrev BarHomologyCoeff (Γ : Type u) [Group Γ] (M : Type v) [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) : Type (max u v) :=
  LinearMap.ker (barDiffOutCoeff act n) ⧸
    (LinearMap.range (barDiffCoeff act n)).comap (LinearMap.ker (barDiffOutCoeff act n)).subtype

/-- Group homology `H_n(Γ; ℤ)` with trivial integral coefficients. -/
noncomputable abbrev BarHomology (Γ : Type u) [Group Γ] (n : ℕ) : Type u :=
  BarHomologyCoeff Γ ℤ (1 : Γ →* Module.End ℤ ℤ) n

/-- Conjugation function on `K` by `g ∈ G` via `Function.invFun ι`. -/
noncomputable def conjKFun {K G : Type u} [Group K] [Group G] (ι : K →* G) (g : G) (k : K) : K :=
  Function.invFun ι (g * ι k * g⁻¹)

/-- Chain-level conjugation action of `g ∈ G` on `BarChain K q`. -/
noncomputable def conjBarChain {K G : Type u} [Group K] [Group G] (ι : K →* G) (g : G) (q : ℕ) :
    BarChain K q →ₗ[ℤ] BarChain K q :=
  Finsupp.lsum ℤ fun x => mkBarCoeffLM (fun j => conjKFun ι g (x.1 j))

/-- Number of entries of a normalized `n`-tuple in `G` that lie in the image of `ι : K →* G`. -/
noncomputable def countInK {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : NormTuple G n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => x.1 j ∈ ι.range).card

/-- The filtration submodule `ℱ_i C_n(G)` generated by normalized `n`-tuples `[x₁|⋯|xₙ]` with
at least `n - i` of the `xⱼ` lying in `K` (and `⊥` for `i < 0`). -/
noncomputable def filtSub {K G : Type u} [Group K] [Group G] (ι : K →* G) (i : ℤ) (n : ℕ) :
    Submodule ℤ (BarChain G n) :=
  Submodule.span ℤ
    { v : BarChain G n | ∃ x : NormTuple G n,
        (n : ℤ) - i ≤ (countInK ι x : ℤ) ∧ v = Finsupp.single x 1 }

/-- The `r`-th approximate cycles `Z^r_{p, n-p} = { x ∈ ℱ_p C_n(G) | ∂x ∈ ℱ_{p-r} C_{n-1}(G) }`. -/
noncomputable def specZ {K G : Type u} [Group K] [Group G] (ι : K →* G)
    (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (BarChain G n) :=
  filtSub ι p n ⊓ (filtSub ι (p - (r : ℤ)) (n - 1)).comap (barDiffOut G n)

/-- The `r`-th approximate boundaries `B^r_{p, n-p} = ℱ_p C_n(G) ∩ ∂(ℱ_{p+r} C_{n+1}(G))`. -/
noncomputable def specB {K G : Type u} [Group K] [Group G] (ι : K →* G)
    (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (BarChain G n) :=
  filtSub ι p n ⊓ (filtSub ι (p + (r : ℤ)) (n + 1)).map (barDiff G n)

/-- The `r`-th page `E^r_{p,q} = Z^r_{p,q} / (Z^{r-1}_{p-1,q+1} + B^{r-1}_{p,q})` of the
spectral sequence associated to the filtration `filtSub ι`. -/
noncomputable abbrev SpecPage {K G : Type u} [Group K] [Group G] (ι : K →* G)
    (r p q : ℕ) : Type u :=
  specZ ι r (p : ℤ) (p + q) ⧸
    ((specZ ι (r - 1) ((p : ℤ) - 1) (p + q) ⊔ specB ι (r - 1) (p : ℤ) (p + q)).comap
      (specZ ι r (p : ℤ) (p + q)).subtype)

/-- Filtration induced on `H_n(G)` by `ℱ_p C_n(G)`. -/
noncomputable def homFiltSub {K G : Type u} [Group K] [Group G] (ι : K →* G)
    (p : ℤ) (n : ℕ) : Submodule ℤ (BarHomology G n) :=
  ((filtSub ι p n).comap (LinearMap.ker (barDiffOut G n)).subtype).map
    (Submodule.mkQ _)

/-- Associated graded piece `gr_p H_{p+q}(G) = F_p H_{p+q}(G) / F_{p-1} H_{p+q}(G)`. -/
noncomputable abbrev HomGraded {K G : Type u} [Group K] [Group G] (ι : K →* G)
    (p q : ℕ) : Type u :=
  homFiltSub ι (p : ℤ) (p + q) ⧸
    (homFiltSub ι ((p : ℤ) - 1) (p + q)).comap (homFiltSub ι (p : ℤ) (p + q)).subtype

/-- Predicate asserting that `qAct` is the left conjugation action of `Q` on `H_q(K)`. -/
def IsConjugationAction {K G Q : Type u} [Group K] [Group G] [Group Q]
    (ι : K →* G) (π : G →* Q) (q : ℕ) (qAct : Q →* Module.End ℤ (BarHomology K q)) : Prop :=
  ∀ (g : G) (z : LinearMap.ker (barDiffOut K q))
      (hz : conjBarChain ι g q z.1 ∈ LinearMap.ker (barDiffOut K q)),
    qAct (π g) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨conjBarChain ι g q z.1, hz⟩

/-- For any short exact sequence of groups `1 → K →[ι] G →[π] Q → 1`:
1. `C_•(G)` is a chain complex (`∂ ∘ ∂ = 0`) and `ℱ_i C_•(G)` is a bounded subcomplex filtration
   (`ℱ_{-1} C_n = 0`, `ℱ_n C_n = C_n`, `∂(ℱ_i C_{n+1}) ⊆ ℱ_i C_n`).
2. Conjugation induces a unique left `Q`-action `qAct q` on `H_q(K)` for each `q : ℕ`.
3. The spectral sequence of the filtration `ℱ_• C_•(G)` has `E²`-page
   `E²_{p,q} ≃ₗ[ℤ] H_p(Q; H_q(K))` for all `p, q : ℕ`.
4. The spectral sequence stabilizes for `r ≥ p + q + 2` to `gr_p H_{p+q}(G)`. -/
theorem main :
    ∀ {K G Q : Type u} [Group K] [Group G] [Group Q]
      (ι : K →* G) (π : G →* Q),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker →
      (∀ n : ℕ, (barDiff G n).comp (barDiff G (n + 1)) = 0) ∧
      (∀ (i : ℤ) (n : ℕ), (filtSub ι i (n + 1)).map (barDiff G n) ≤ filtSub ι i n) ∧
      (∀ n : ℕ, filtSub ι (-1) n = ⊥ ∧ filtSub ι (n : ℤ) n = ⊤) ∧
      (∃ qAct : (q : ℕ) → Q →* Module.End ℤ (BarHomology K q),
        (∀ q : ℕ, IsConjugationAction ι π q (qAct q)) ∧
        (∀ (q : ℕ) (act' : Q →* Module.End ℤ (BarHomology K q)),
          IsConjugationAction ι π q act' → act' = qAct q) ∧
        (∀ p q : ℕ,
          Nonempty (SpecPage ι 2 p q ≃ₗ[ℤ] BarHomologyCoeff Q (BarHomology K q) (qAct q) p)) ∧
        (∀ p q r : ℕ, p + q + 2 ≤ r →
          Nonempty (SpecPage ι r p q ≃ₗ[ℤ] HomGraded ι p q))) := by sorry

end OMA.S_mo_509229
