import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# MO 495169: A Possible Refinement of Landweber's Filtration Theorem

MathOverflow question 495169 asks whether, for a finite complex `X`, the Landweber filtration
of its Brown-Peterson homology `BP_*(X)` by `BP_*BP`-subcomodules with quotients `BP_*/I_{n_i}`
can always be arranged to be reverse-ordered by height (`n_0 ≥ n_1 ≥ ... ≥ n_{m-1}`).

The answer is **no**. Working over the Brown-Peterson coefficient ring
`BP_* = ℤ_{(p)}[v_1, v_2, ...]` for any prime `p`, with Landweber invariant prime ideals
`I_0 = (0)` and `I_n = (p, v_1, ..., v_{n-1})`, we formalize:
1. The strict ascending chain of prime, `BP_*BP`-invariant ideals `I_0 < I_1 < I_2 < ...`,
   together with a nontrivial Landweber right unit satisfying `η_R(v_1) = v_1 + p t_1`.
2. For every `n ≥ 1`, the invariant ideal `I_{n+1}` (realized topologically for `n = 1, p ≥ 3`
   as `BP_*(fib(S^0 -> V(1)))`) admits a canonical strictly increasing Landweber filtration of
   length `n + 1` with heights `0 < 1 < ... < n` and steps `I_0 < I_1 < ... < I_{n+1}`.
3. General obstruction theorem: any `p`-torsion-free `BP_*`-module admitting a reverse-ordered
   Landweber filtration of length `m` must have all heights equal to `0` and must be a free
   `BP_*`-module of rank `m`.
4. Definitive negative answer: for every `n ≥ 1`, `I_{n+1}` is `p`-torsion-free, is not a free
   `BP_*`-module of any finite rank `m`, and therefore admits no reverse-ordered Landweber
   filtration of any finite length `m` (even as a `BP_*`-module, hence a fortiori not by
   `BP_*BP`-subcomodules).
5. Length-2 splitting criterion: any `BP_*`-module admitting a reverse-ordered Landweber
   filtration of length `2` with heights `(1, 0)` necessarily splits as `(BP_*/I_1) × BP_*`
   and has nonzero `p`-torsion.
-/

namespace OMA.S_mo_495169

/-- The `p`-local integers `ℤ_{(p)} ⊂ ℚ`, consisting of rationals whose reduced denominator
is not divisible by `p`. -/
def ZLoc (p : ℕ) (hp : Nat.Prime p) : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb h := by
    have hdvd : p ∣ a.den * b.den := dvd_trans h (Rat.mul_den_dvd a b)
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := by
    change ¬ p ∣ (1 : ℚ).den
    simpa using hp.not_dvd_one
  add_mem' {a b} ha hb h := by
    have hdvd : p ∣ a.den * b.den := dvd_trans h (Rat.add_den_dvd a b)
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    simpa using hp.not_dvd_one
  neg_mem' {a} ha := by
    change ¬ p ∣ (-a).den
    simpa using ha

/-- The Brown-Peterson coefficient ring `BP_* = ℤ_{(p)}[v_1, v_2, ...]`. -/
abbrev BPStar (p : ℕ) (hp : Nat.Prime p) : Type :=
  MvPolynomial ℕ (ZLoc p hp)

/-- The standard sequence of generators `v_0 = p` and `v_{k+1} = X k` in `BP_*`. -/
noncomputable def vGen (p : ℕ) (hp : Nat.Prime p) : ℕ → BPStar p hp
  | 0 => (p : BPStar p hp)
  | k + 1 => MvPolynomial.X k

/-- The `n`-th Landweber invariant prime ideal `I_n = (v_0, ..., v_{n-1}) = (p, v_1, ..., v_{n-1})`
with `I_0 = (0)`. -/
noncomputable def landweberIdeal (p : ℕ) (hp : Nat.Prime p) (n : ℕ) : Ideal (BPStar p hp) :=
  Ideal.span (vGen p hp '' Set.Iio n)

/-- The Brown-Peterson Hopf algebroid `BP_*BP = BP_*[t_1, t_2, ...]`. -/
abbrev BPBP (p : ℕ) (hp : Nat.Prime p) : Type :=
  MvPolynomial ℕ (BPStar p hp)

/-- The left unit `η_L : BP_* →+* BP_*BP`. -/
noncomputable abbrev etaL (p : ℕ) (hp : Nat.Prime p) : BPStar p hp →+* BPBP p hp :=
  MvPolynomial.C

/-- A ring homomorphism `η_R : BP_* →+* BP_*BP` satisfies the Landweber right-unit congruence
if `η_R(v_k) ≡ η_L(v_k) (mod I_k · BP_*BP)` for every `k : ℕ`. -/
def IsLandweberRightUnit (p : ℕ) (hp : Nat.Prime p) (ηR : BPStar p hp →+* BPBP p hp) : Prop :=
  ∀ k : ℕ, ηR (vGen p hp k) - etaL p hp (vGen p hp k) ∈
    Ideal.map (etaL p hp) (landweberIdeal p hp k)

/-- An ideal `J ⊆ BP_*` is invariant under the right unit `η_R` (a `BP_*BP`-subcomodule of `BP_*`)
if `η_R(J) ⊆ J · BP_*BP`. -/
def IsInvariantIdeal (p : ℕ) (hp : Nat.Prime p)
    (ηR : BPStar p hp →+* BPBP p hp) (J : Ideal (BPStar p hp)) : Prop :=
  ∀ x ∈ J, ηR x ∈ Ideal.map (etaL p hp) J

/-- Successive quotient `N₂ / (N₁ ∩ N₂)` of two submodules `N₁, N₂ ≤ M`. -/
abbrev SubmoduleQuot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N₁ N₂ : Submodule R M) : Type _ :=
  ↥N₂ ⧸ N₁.comap N₂.subtype

/-- A finite Landweber filtration of length `m` on a `BP_*`-module `M`: a monotone chain
`0 = F 0 ≤ F 1 ≤ ... ≤ F m = M` whose successive quotients `F (i+1) / F i` are isomorphic
as `BP_*`-modules to `BP_* / I_{height i}`. -/
structure LandweberFiltration (p : ℕ) (hp : Nat.Prime p)
    (M : Type*) [AddCommGroup M] [Module (BPStar p hp) M] (m : ℕ) where
  F : Fin (m + 1) → Submodule (BPStar p hp) M
  bot_eq : F 0 = ⊥
  top_eq : F (Fin.last m) = ⊤
  mono : Monotone F
  height : Fin m → ℕ
  quotEquiv : ∀ i : Fin m,
    SubmoduleQuot (F i.castSucc) (F i.succ) ≃ₗ[BPStar p hp]
      (BPStar p hp ⧸ landweberIdeal p hp (height i))

/-- A Landweber filtration is reverse-ordered by height if `height i ≥ height j` for `i ≤ j`. -/
def LandweberFiltration.IsReverseOrdered {p : ℕ} {hp : Nat.Prime p}
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M] {m : ℕ}
    (fil : LandweberFiltration p hp M m) : Prop :=
  ∀ i j : Fin m, i ≤ j → fil.height j ≤ fil.height i

/-- A Landweber filtration is strictly increasing by height if `height i < height j` for `i < j`. -/
def LandweberFiltration.IsStrictlyIncreasing {p : ℕ} {hp : Nat.Prime p}
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M] {m : ℕ}
    (fil : LandweberFiltration p hp M m) : Prop :=
  ∀ i j : Fin m, i < j → fil.height i < fil.height j

/-- A `BP_*`-module `M` is `p`-torsion-free if multiplication by `p` is injective on `M`. -/
def IsPTorsionFree (p : ℕ) (hp : Nat.Prime p)
    (M : Type*) [AddCommGroup M] [Module (BPStar p hp) M] : Prop :=
  ∀ x : M, (p : BPStar p hp) • x = 0 → x = 0

/-- Complete refutation of the reverse-ordered Landweber filtration question (MO 495169). -/
theorem main :
    ∀ (p : ℕ) (hp : Nat.Prime p),
      (∀ k : ℕ, (landweberIdeal p hp k).IsPrime ∧
        landweberIdeal p hp k < landweberIdeal p hp (k + 1) ∧
        ∀ ηR, IsLandweberRightUnit p hp ηR → IsInvariantIdeal p hp ηR (landweberIdeal p hp k)) ∧
      (∃ ηR : BPStar p hp →+* BPBP p hp,
        IsLandweberRightUnit p hp ηR ∧
        ηR (vGen p hp 1) = etaL p hp (vGen p hp 1) + etaL p hp (vGen p hp 0) * MvPolynomial.X 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ fil : LandweberFiltration p hp (landweberIdeal p hp (n + 1)) (n + 1),
          fil.IsStrictlyIncreasing ∧
          ∀ i : Fin (n + 1), fil.height i = i.val ∧
            ∀ x : landweberIdeal p hp (n + 1),
              x ∈ fil.F i.castSucc ↔ x.1 ∈ landweberIdeal p hp i.val) ∧
      (∀ (M : Type) [AddCommGroup M] [Module (BPStar p hp) M],
        IsPTorsionFree p hp M →
        ∀ (m : ℕ) (fil : LandweberFiltration p hp M m),
          fil.IsReverseOrdered →
          (∀ i : Fin m, fil.height i = 0) ∧
          Nonempty (M ≃ₗ[BPStar p hp] (Fin m → BPStar p hp))) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsPTorsionFree p hp (landweberIdeal p hp (n + 1)) ∧
        (∀ m : ℕ, IsEmpty (landweberIdeal p hp (n + 1) ≃ₗ[BPStar p hp] (Fin m → BPStar p hp))) ∧
        (∀ (m : ℕ) (fil : LandweberFiltration p hp (landweberIdeal p hp (n + 1)) m),
          ¬ fil.IsReverseOrdered)) ∧
      (∀ (M : Type) [AddCommGroup M] [Module (BPStar p hp) M]
        (fil : LandweberFiltration p hp M 2),
        fil.height 0 = 1 → fil.height 1 = 0 →
        Nonempty (M ≃ₗ[BPStar p hp] ((BPStar p hp ⧸ landweberIdeal p hp 1) × BPStar p hp)) ∧
        ¬ IsPTorsionFree p hp M) := by
  sorry

end OMA.S_mo_495169
