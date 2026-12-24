import Mathlib

/-!
# Weak Leopoldt Conjecture for the Split Prime $\mathbb{Z}_p$-extension

Source: https://mathoverflow.net/questions/307620/weak-leopoldt-conjecture-for-the-split-prime-mathbbz-p-extension
Credit: @chenyangsu

The question (kdt, 2018). Let `K` be an imaginary quadratic field and `F / K` a finite extension
in which the prime number `p` splits completely. Fix a prime `β` of `F` above `p`. The split prime
`ℤ_p`-extension `F_∞ / F` is the one attached to `β`. Is there a proof of the weak Leopoldt
conjecture for `F_∞ / F`, as Iwasawa (Ann. of Math. 98, 1973) proved for the cyclotomic
`ℤ_p`-extension of every number field? We state the conjecture itself: it holds for every such
`p`, `K`, `F` and `β`.

## The split prime `ℤ_p`-extension

Let `w = β ∩ 𝓞_K`, a prime of `K` above `p`. Since `p` splits completely in `F`, it splits in `K`.
There is a unique `ℤ_p`-extension `K_∞ / K` unramified outside `w`, and the split prime
`ℤ_p`-extension of `F` is the compositum `F_∞ = F · K_∞`. This is the standard definition
(J. Coates, Classical algebraic Iwasawa theory, AWS 2018 project outline; de Shalit, Iwasawa
theory of elliptic curves with complex multiplication). Read literally, a `ℤ_p`-extension of `F`
ramified only at `β` exists only when `F = K`: if `[F : K] ≥ 2`, a unit of infinite order has
nonzero `p`-adic logarithm in `F_β = ℚ_p`. The two readings agree when `F = K`.

`K_∞` is encoded by its finite layers `K_n` inside a fixed algebraic closure `Ω` of `F`. The
layers are nested, `K_n / K` is cyclic Galois of degree `p ^ n`, and every nonzero prime of `K_n`
not lying over `w` is unramified over `K`. `K` is totally complex, so no infinite place ramifies.
The union of any such tower is a `ℤ_p`-extension of `K` unramified outside `w`. Such an extension
exists and is unique: the `ℤ_p`-rank of the Galois group of the maximal abelian pro-`p` extension
of `K` unramified outside `w` is `1`, because the units of `K` are finite. So the statement
quantifies over every such tower, and only one exists. The layers of `F_∞ / F` are exactly the
fields `F · K_n`, `n ≥ 0`.

## The weak Leopoldt conjecture

For a `ℤ_p`-extension `F_∞ = ⋃ F_n` of a number field `F`, the weak Leopoldt conjecture
(`H^2(G_S(F_∞), ℚ_p/ℤ_p) = 0` with `S` the primes above `p` and the infinite places, equivalently
`rank_Λ X_S(F_∞) = r_2(F)`) is equivalent to the Leopoldt defects `δ(F_n)` being bounded in `n`.
See Neukirch, Schmidt and Wingberg, Cohomology of Number Fields, 10.3.22 to 10.3.25, and Kleine,
Documenta Math. 27 (2022) 2275 to 2299, introduction. We state the conjecture in this
finite-layer form.

The Leopoldt defect of a number field `L` is `δ(L) = rank_ℤ 𝓞_L^× - rank_{ℤ_p} cl(𝓞_L^×)`.
Here `cl(𝓞_L^×)` is the closure of the global units in `∏_{v ∣ p} 𝓞_{L_v}^×`. The `ℤ_p`-rank
equals the rank of the `p`-adic regulator matrix `(log_p σ(ε))`, where `σ` runs over the ring
homomorphisms `L → ℂ_p` and `ε` over the units that are principal units at every place above `p`.
These units form a subgroup of finite index, so the rank does not change. Each `σ` extends
continuously to the completion `L_v` at the place `v ∣ p` that it induces. The `p`-adic logarithm
maps `∏_{v ∣ p} U_v^1` to `L ⊗ ℚ_p` with finite kernel. The map `L ⊗ ℚ_p → ℂ_p^{Hom(L, ℂ_p)}`
becomes an isomorphism after tensoring with `ℂ_p`. Hence the `ℤ_p`-rank of `cl(𝓞_L^×)` is the
`ℂ_p`-dimension of the span of the vectors `(log_p σ(ε))_σ`. This is the classical form of the
defect, whose vanishing is Leopoldt's conjecture (Washington, Introduction to Cyclotomic Fields,
section 5.5). Here `log_p` is the Mercator series, which converges on `‖x - 1‖ < 1`.

Coates (AWS 2018) also considers a `w`-adic analogue, which uses only the places above `w`.
That analogue implies the statement below, since the closure at the places above `w` has
`ℤ_p`-rank at most the rank at all places above `p`. The form stated here is the standard weak
Leopoldt conjecture that the question asks about.

Status: open when `F / K` is not abelian. When `F / K` is abelian, every `F · K_n` is abelian over
`K`, and Leopoldt's conjecture holds for it by Baker and Brumer.
-/

namespace OMA.S_mo_307620

open NumberField

/-- The `p`-adic logarithm on `ℂ_[p]`, given by the Mercator series
`log x = ∑_{k ≥ 0} (-1)^k (x - 1)^(k+1) / (k+1)`. The series converges when `‖x - 1‖ < 1`,
and it is only used in that range. -/
noncomputable def padicLog (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (-1) ^ k * (x - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])

/-- The global units of `L` that are principal units at every `p`-adic embedding, that is,
`‖σ u - 1‖ < 1` for every ring homomorphism `σ : L → ℂ_[p]`. For a number field `L` they
form a subgroup of finite index in `(𝓞 L)ˣ`. -/
def principalUnits (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] : Set (𝓞 L)ˣ :=
  {u | ∀ σ : L →+* ℂ_[p], ‖σ (u : L) - 1‖ < 1}

/-- The vector `(log_p σ(u))_σ`, indexed by the ring homomorphisms `σ : L → ℂ_[p]`. -/
noncomputable def logVector (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] (u : (𝓞 L)ˣ) :
    (L →+* ℂ_[p]) → ℂ_[p] :=
  fun σ => padicLog p (σ (u : L))

/-- The `ℤ_p`-rank of the closure of the global units of `L` in `∏_{v ∣ p} 𝓞_{L_v}^×`. It is
computed as the rank of the `p`-adic regulator matrix: the `ℂ_[p]`-dimension of the span of the
vectors `(log_p σ(u))_σ` over the principal global units `u`. -/
noncomputable def padicUnitRank (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] : ℕ :=
  Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (logVector p L '' principalUnits p L))

/-- The Leopoldt defect `δ(L) = rank_ℤ 𝓞_L^× - rank_{ℤ_p} cl(𝓞_L^×)` of a number field `L`
at `p`. Leopoldt's conjecture for `L` and `p` says that `δ(L) = 0`. -/
noncomputable def leopoldtDefect (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] : ℕ :=
  Module.finrank ℤ (Additive (𝓞 L)ˣ) - padicUnitRank p L

/-- The rational prime `p` splits completely in the number field `F`: every prime of `𝓞 F`
above `p` has ramification index `1` and inertia degree `1` over `ℤ`. -/
def SplitsCompletely (p : ℕ) (F : Type*) [Field F] : Prop :=
  ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P →
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

/-- `Kn` lists the finite layers `K = K_0 ⊆ K_1 ⊆ ⋯` of a `ℤ_p`-extension of the number field `K`
that is unramified outside the prime `w` of `K`. Each `K_n / K` is cyclic Galois of degree
`p ^ n`, and every nonzero prime of `K_n` not lying over `w` is unramified over `K`. -/
def IsZpTowerUnramifiedOutside (p : ℕ) (K : Type*) [Field K] (w : Ideal (𝓞 K))
    {Ω : Type*} [Field Ω] [Algebra K Ω] (Kn : ℕ → IntermediateField K Ω) : Prop :=
  (∀ n, Kn n ≤ Kn (n + 1)) ∧
  (∀ n, IsGalois K (Kn n)) ∧
  (∀ n, IsCyclic ((Kn n) ≃ₐ[K] (Kn n))) ∧
  (∀ n, Module.finrank K (Kn n) = p ^ n) ∧
  (∀ n, ∀ P : Ideal (𝓞 (Kn n)), P.IsPrime → P ≠ ⊥ → P.under (𝓞 K) ≠ w →
      P.ramificationIdx (𝓞 K) = 1)

/-- Weak Leopoldt for the split prime `ℤ_p`-extension. Let `K` be imaginary quadratic, `F / K`
finite with `p` split completely in `F`, `β` a prime of `F` above `p`, and `w = β ∩ 𝓞_K`. Let
`K_n` be the layers of the `ℤ_p`-extension of `K` unramified outside `w`. Then the Leopoldt
defects of the layers `F · K_n` of `F_∞ = F · K_∞` are bounded. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
      (F : Type) [Field F] [NumberField F] [Algebra K F],
      Module.finrank ℚ K = 2 → IsTotallyComplex K → SplitsCompletely p F →
      ∀ β : Ideal (𝓞 F), β.IsPrime → (p : 𝓞 F) ∈ β →
      ∀ Kn : ℕ → IntermediateField K (AlgebraicClosure F),
        IsZpTowerUnramifiedOutside p K (β.under (𝓞 K)) Kn →
        ∃ C : ℕ, ∀ n : ℕ,
          leopoldtDefect p
            ↥((IsScalarTower.toAlgHom K F (AlgebraicClosure F)).fieldRange ⊔ Kn n) ≤ C := by
  sorry

end OMA.S_mo_307620
