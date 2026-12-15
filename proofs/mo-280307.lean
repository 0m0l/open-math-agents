import OMAStatements.S_mo_280307
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

namespace Mathoverflow280307

universe u

open CategoryTheory

/-! ### Section 1: Public algebraic, homological, and combinatorial definitions -/

/-- The `K`-algebra `A_n` of `n x n` upper triangular matrices over a field `K`. -/
def UpperTriangular (K : Type u) [Field K] (n : ℕ) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M : Matrix (Fin n) (Fin n) K | ∀ i j : Fin n, j < i → M i j = 0}
  mul_mem' {A B} hA hB i j hij :=
    Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
      (lt_or_ge k i).elim
        (fun hki => (congrArg (· * B k j) (hA i k hki)).trans (zero_mul (B k j)))
        (fun hik => (congrArg (A i k * ·) (hB k j (lt_of_lt_of_le hij hik))).trans (mul_zero _))
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_gt hij)
  add_mem' hA hB i j hij := (congrArg₂ (· + ·) (hA i j hij) (hB i j hij)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c _ _ hij := Matrix.diagonal_apply_ne (fun _ => c) (ne_of_gt hij)

/-- The homogeneous linear Nakayama algebra `B_{n, l} = A_n / J^l`, where `J` is the Jacobson
radical of `A_n = UpperTriangular K n`. -/
abbrev NakayamaAlgebra (K : Type u) [Field K] (n l : ℕ) : Type u :=
  UpperTriangular K n ⧸ (Ring.jacobson (UpperTriangular K n)) ^ l

/-- The left global dimension of a ring `R` of finite global dimension: the least `g : ℕ` such
that every `R`-module has projective dimension at most `g`. -/
noncomputable def globalDim (R : Type u) [Ring R] : ℕ :=
  sInf {g : ℕ | ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M g}

/-- An `R`-module `M` is indecomposable if it is nontrivial and admits no decomposition
`M ≃ₗ[R] P × Q` with both `P` and `Q` nontrivial. -/
def IsIndecomposableModule (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q],
      Nonempty ((P × Q) ≃ₗ[R] M) → Subsingleton P ∨ Subsingleton Q

/-- A finitely generated `R`-module `M` is basic (multiplicity-free) with `m` summands if it is
isomorphic to a direct sum of `m` pairwise non-isomorphic finitely generated indecomposable
`R`-modules. -/
def IsBasicWithSummands (R : Type u) [Ring R] (m : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Fin m → ModuleCat.{u} R,
    (∀ i : Fin m, Module.Finite R (S i) ∧ IsIndecomposableModule R (S i)) ∧
    (∀ i j : Fin m, i ≠ j → IsEmpty ((S i : Type u) ≃ₗ[R] (S j : Type u))) ∧
    Nonempty (((i : Fin m) → (S i : Type u)) ≃ₗ[R] M)

/-- A finitely generated `R`-module `M` is basic (multiplicity-free) if it satisfies
`IsBasicWithSummands R m M` for some `m : ℕ`. -/
def IsBasicModule (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ m : ℕ, IsBasicWithSummands R m M

/-- A basic generalised tilting module over `B_{n, l}`: a basic finitely generated module with
`n` pairwise non-isomorphic indecomposable direct summands and `Ext^i(M, M) = 0` for all
`1 <= i <= globalDim B_{n, l}`. -/
def IsGeneralisedTilting (K : Type u) [Field K] (n l : ℕ)
    (M : ModuleCat.{u} (NakayamaAlgebra K n l)) : Prop :=
  IsBasicWithSummands (NakayamaAlgebra K n l) n M ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ globalDim (NakayamaAlgebra K n l) →
      Subsingleton (Abelian.Ext.{u} M M i)

/-- The linear-isomorphism equivalence relation on basic generalised tilting `B_{n, l}`-modules. -/
def tiltingSetoid (K : Type u) [Field K] (n l : ℕ) :
    Setoid {M : ModuleCat.{u} (NakayamaAlgebra K n l) // IsGeneralisedTilting K n l M} where
  r X Y := Nonempty ((X.1 : Type u) ≃ₗ[NakayamaAlgebra K n l] (Y.1 : Type u))
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The number `b_{n, l}` of isomorphism classes of basic generalised tilting modules over
`B_{n, l} = A_n / J^l`. -/
noncomputable def b (K : Type u) [Field K] (n l : ℕ) : ℕ :=
  Nat.card (Quotient (tiltingSetoid K n l))

/-- Membership `T in add(M)`: `T` is a direct summand of a finite direct sum `M^d`. -/
def IsInAdd (R : Type u) [Ring R] (M T : Type u)
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] : Prop :=
  ∃ (d : ℕ) (f : T →ₗ[R] (Fin d → M)) (g : (Fin d → M) →ₗ[R] T),
    g.comp f = LinearMap.id

/-- Existence of a finite exact coresolution `0 -> X -> T_0 -> T_1 -> ... -> T_m -> 0` of length
`m` with every `T_j in add(M)`. -/
def HasAddCoresolutionOfLen (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] :
    ℕ → ∀ (X : Type u) [AddCommGroup X] [Module R X], Prop
  | 0, X, _, _ => IsInAdd R M X
  | m + 1, X, _, _ =>
      ∃ (T C : ModuleCat.{u} R) (f : X →ₗ[R] (T : Type u)) (p : (T : Type u) →ₗ[R] (C : Type u)),
        IsInAdd R M (T : Type u) ∧
        Function.Injective f ∧
        Function.Surjective p ∧
        p.comp f = 0 ∧
        (∀ y : (T : Type u), p y = 0 → ∃ x : X, f x = y) ∧
        HasAddCoresolutionOfLen R M m (C : Type u)

/-- A Miyashita tilting module (Miyashita, *Math. Z.* **193** (1986), 113-146): a finitely
generated `R`-module `M` of finite projective dimension satisfying `Ext^i_R(M, M) = 0` for all
`i >= 1` and admitting a finite exact `add(M)`-coresolution of the regular module `R`. -/
def IsMiyashitaTilting (R : Type u) [Ring R] (M : ModuleCat.{u} R) : Prop :=
  Module.Finite R M ∧
    (∃ d : ℕ, HasProjectiveDimensionLE M d) ∧
    (∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{u} M M i)) ∧
    ∃ m : ℕ, HasAddCoresolutionOfLen R M m R

/-- The Fuss-Catalan-Raney number `R_p(m, k) = m * C(p * k + m, k) / (p * k + m)` for `k >= 1`,
with `R_p(m, 0) = 1` and `R_p(0, k + 1) = 0`. -/
def raney (p m k : ℕ) : ℕ :=
  if k = 0 then 1 else m * Nat.choose (p * k + m) k / (p * k + m)

/-- The `m`-th Catalan number `C_m = C(2m, m) / (m + 1)`. -/
def catalanNumber (m : ℕ) : ℕ :=
  Nat.choose (2 * m) m / (m + 1)

/-- The Fuss-Catalan formal power series `F_p(Z) = sum_{k >= 0} R_p(1, k) Z^k` in `ℤ⟦Z⟧`,
characterized by `F_p(Z) = 1 + Z * F_p(Z)^p`. -/
def fussCatalanSeries (p : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (raney p 1 k : ℤ)

/-- The bivariate generating function
`G_q(X, Y) = sum_{r >= 0} sum_{s >= 0} b_{q(r + s + 1) + r, r + s + 1} X^r Y^s`
encoded in `(ℤ⟦X⟧)⟦Y⟧` (with constant term `b_{q, 1} = 1` at `r = s = 0`). -/
noncomputable def tiltingGF (K : Type u) [Field K] (q : ℕ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun s =>
    PowerSeries.mk fun r =>
      if r = 0 ∧ s = 0 then 1 else (b K (q * (r + s + 1) + r) (r + s + 1) : ℤ)

/-- Two-block height capacity `H_{q, r}(i, j)` for an arc `(i, j)` with `0 <= i < j < l`, where
`n = q * l + r`: equal to `2q` if `j <= r`, `2q - 1` if `i <= r < j`, and `2q - 2` if `r < i`. -/
def arcCap (q r i j : ℕ) : ℕ :=
  if j ≤ r then 2 * q else if i ≤ r then 2 * q - 1 else 2 * q - 2

/-- Pairwise compatibility of two distinct height-labelled arcs `(i₁, j₁, h₁)` and `(i₂, j₂, h₂)`
(`i₁ < j₁`, `i₂ < j₂`): distinct underlying arcs, no crossing `i₁ < i₂ < j₁ < j₂`, weakly
increasing height at shared left or right endpoints (`h(i, j₁) <= h(i, j₂)` for `j₁ < j₂` and
`h(i₁, j) <= h(i₂, j)` for `i₁ < i₂`), and strictly decreasing height along serial pairs
(`h(i₂, j₂) < h(i₁, j₁)` when `j₁ = i₂`). -/
def ArcCompat (e₁ e₂ : ℕ × ℕ × ℕ) : Prop :=
  (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) ∧
    ¬(e₁.1 < e₂.1 ∧ e₂.1 < e₁.2.1 ∧ e₁.2.1 < e₂.2.1) ∧
    ¬(e₂.1 < e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 < e₁.2.1) ∧
    (e₁.1 = e₂.1 → e₁.2.1 < e₂.2.1 → e₁.2.2 ≤ e₂.2.2) ∧
    (e₂.1 = e₁.1 → e₂.2.1 < e₁.2.1 → e₂.2.2 ≤ e₁.2.2) ∧
    (e₁.2.1 = e₂.2.1 → e₁.1 < e₂.1 → e₁.2.2 ≤ e₂.2.2) ∧
    (e₂.2.1 = e₁.2.1 → e₂.1 < e₁.1 → e₂.2.2 ≤ e₁.2.2) ∧
    (e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2) ∧
    (e₂.2.1 = e₁.1 → e₁.2.2 < e₂.2.2)

/-- The finite type of capacity-graded noncrossing spanning trees on `{0, ..., l - 1}` associated
to `B_{n, l}`: sets of `l - 1` pairwise compatible labelled arcs `(i, j, h)` with `0 <= i < j < l`
and `0 <= h <= arcCap (n / l) (n % l) i j`. -/
def GradedNoncrossingTree (n l : ℕ) : Type :=
  {T : Finset (ℕ × ℕ × ℕ) //
    T.card = l - 1 ∧
      (∀ e ∈ T, e.1 < e.2.1 ∧ e.2.1 < l ∧ e.2.2 ≤ arcCap (n / l) (n % l) e.1 e.2.1) ∧
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂}

/-- Defining specification of the Hofstadter-type complementary sequence OEIS `A022941` (1-indexed):
`a(1) = 1`, `a(2) = 2`, `a` strictly increasing on `n >= 1`, and `a(n) = a(n - 1) + c(n - 2)` for
all `n >= 3`, where `c` is the strictly increasing enumeration of the positive integers not in the
range of `a`. -/
def IsA022941 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ StrictMonoOn a (Set.Ici 1) ∧
    ∃ c : ℕ → ℕ,
      StrictMonoOn c (Set.Ici 1) ∧
      (∀ m : ℕ, 1 ≤ m → ((∃ k : ℕ, 1 ≤ k ∧ c k = m) ↔ ¬∃ k : ℕ, 1 ≤ k ∧ a k = m)) ∧
      ∀ n : ℕ, 3 ≤ n → a n = a (n - 1) + c (n - 2)

/-! ### Section 2: Jacobson radical and radical powers of `UpperTriangular K n` -/

open Finset
open ModuleCat (of ofHom hom_ext mono_iff_injective epi_iff_surjective)
open PowerSeries (mk coeff coeff_mk coeff_mul coeff_succ_X_mul coeff_zero_X_mul coeff_C coeff_C_mul)
open Module (Finite Projective finrank compHom)
open LinearMap (congr_fun ker snd fst inl inr coprod proj)
open Submodule (mul_mem_mul mem_top mul_le mkQ)
open Nat (choose_succ_succ choose_one_right choose_zero_right choose card_Icc)
open Nat (mul_add_div mul_add_mod div_eq_of_lt mod_eq_of_lt add_one_ne_zero succ_ne_zero)
open Nat (le_add_right le_add_left reduceMul reduceAdd reduceSub)
private abbrev Nak (K : Type u) [Field K] (n l : ℕ) := NakayamaAlgebra K n l
private abbrev UT (K : Type u) [Field K] (n : ℕ) := UpperTriangular K n

private lemma mem_upperTriangular_iff {K : Type u} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} :
    M ∈ UT K n ↔ ∀ i j : Fin n, j < i → M i j = 0 :=
  Iff.rfl

private def matSingle {K : Type u} [Field K] {n : ℕ} (i j : Fin n) (c : K) :
    Matrix (Fin n) (Fin n) K :=
  fun a b => if a = i ∧ b = j then c else 0

private def utSingle {K : Type u} [Field K] {n : ℕ} (i j : Fin n) (hij : i ≤ j) (c : K) :
    UT K n :=
  ⟨matSingle i j c, fun _ _ hab =>
    if_neg (by rintro ⟨rfl, rfl⟩; exact not_lt_of_ge hij hab)⟩

private lemma utSingle_mul_utSingle {K : Type u} [Field K] {n : ℕ}
    (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) (c d : K) :
    utSingle i j hij c * utSingle j k hjk d = utSingle i k (le_trans hij hjk) (c * d) := by
  apply Subtype.ext
  ext a b
  change (∑ m : Fin n, matSingle i j c a m * matSingle j k d m b) = matSingle i k (c * d) a b
  rw [sum_eq_single j]
  · simp only [matSingle]
    by_cases ha : a = i <;> by_cases hb : b = k <;> simp [ha, hb]
  · intro m _ hmj; simp [matSingle, hmj]
  · intro hj; exact absurd (mem_univ j) hj

private lemma utSingle_mul_utSingle_ne {K : Type u} [Field K] {n : ℕ}
    (i j j' k : Fin n) (hij : i ≤ j) (hjk : j' ≤ k) (hjj : j ≠ j') (c d : K) :
    utSingle i j hij c * utSingle j' k hjk d = 0 := by
  apply Subtype.ext
  ext a b; change (∑ m : Fin n, matSingle i j c a m * matSingle j' k d m b) = 0
  refine sum_eq_zero fun m _ => ?_
  by_cases hmj : m = j
  · subst hmj; simp [matSingle, hjj]
  · simp [matSingle, hmj]

private def diagIdl (K : Type u) [Field K] (n d : ℕ) : Ideal (UT K n) where
  carrier := {M : UT K n | ∀ i j : Fin n, j.1 < i.1 + d → M.1 i j = 0}
  add_mem' {A B} hA hB i j hij := by
    change A.1 i j + B.1 i j = 0; rw [hA i j hij, hB i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' A {B} hB i j hij := by
    change ∑ k : Fin n, A.1 i k * B.1 k j = 0
    refine sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [A.2 i k hki, zero_mul]
    · have hik : i.1 ≤ k.1 := Fin.not_lt.mp hki
      rw [hB k j (by omega), mul_zero]

private lemma diagStepIdeal_mul_right {K : Type u} [Field K] {n d : ℕ}
    {A : UT K n} (hA : A ∈ diagIdl K n d) (B : UT K n) :
    A * B ∈ diagIdl K n d := by
  intro i j hij; change ∑ k : Fin n, A.1 i k * B.1 k j = 0
  refine sum_eq_zero fun k _ => ?_
  by_cases hkj : j < k
  · rw [B.2 k j hkj, mul_zero]
  · have hjk : k.1 ≤ j.1 := Fin.not_lt.mp hkj
    rw [hA i k (by omega), zero_mul]

private lemma diagStepIdeal_isTwoSided (K : Type u) [Field K] (n d : ℕ) :
    (diagIdl K n d).IsTwoSided :=
  ⟨fun B hA => diagStepIdeal_mul_right hA B⟩

private lemma diagStepIdeal_zero (K : Type u) [Field K] (n : ℕ) :
    diagIdl K n 0 = ⊤ := by
  ext M; simp only [mem_top, iff_true]; intro i j hij
  exact M.2 i j (Fin.lt_def.mpr (by omega))

private lemma diagStepIdeal_eq_bot_of_le {K : Type u} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    diagIdl K n d = ⊥ := by
  ext M; simp only [Submodule.mem_bot]
  refine ⟨fun h => Subtype.ext (Matrix.ext fun i j => h i j (by omega)), ?_⟩
  rintro rfl _ _ _
  rfl

private lemma ut_decomp {K : Type u} [Field K] {n : ℕ} (M : UT K n) :
    M = ∑ p : Fin n × Fin n, if h : p.1 ≤ p.2 then utSingle p.1 p.2 h (M.1 p.1 p.2) else 0 := by
  apply Subtype.ext
  ext i j
  have hcoe : ∀ S : Finset (Fin n × Fin n), ∀ f : Fin n × Fin n → UT K n,
        (∑ p ∈ S, f p).1 = ∑ p ∈ S, (f p).1 := fun S f => map_sum (UT K n).val f S
  rw [hcoe, Matrix.sum_apply, sum_eq_single (i, j)]
  · by_cases hij : i ≤ j
    · simp [hij, utSingle, matSingle]
    · rw [dif_neg hij]; exact M.2 i j (lt_of_not_ge hij)
  · intro p _ hp
    by_cases h : p.1 ≤ p.2
    · rw [dif_pos h]; change matSingle p.1 p.2 (M.1 p.1 p.2) i j = 0
      rw [matSingle, if_neg]; rintro ⟨rfl, rfl⟩; exact hp rfl
    · rw [dif_neg h]; rfl
  · intro h; exact absurd (mem_univ (i, j)) h

private lemma utSingle_mem_diagStepIdeal_one {K : Type u} [Field K] {n : ℕ}
    {i j : Fin n} (hij : i < j) (c : K) :
    utSingle i j (le_of_lt hij) c ∈ diagIdl K n 1 := by
  intro a b hab; change matSingle i j c a b = 0; rw [matSingle, if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hij (Fin.not_lt.mpr (by omega))

private lemma utSingle_mem_pow_diagStepIdeal_one {K : Type u} [Field K] {n : ℕ} :
    ∀ (d : ℕ) {i j : Fin n} (h : i.1 + d ≤ j.1) (c : K),
      utSingle i j (Fin.le_def.mpr (by omega)) c ∈ (diagIdl K n 1) ^ d
  | 0, i, j, _, c => by
      change utSingle i j _ c ∈ (1 : Ideal (UT K n)); rw [Ideal.one_eq_top]; exact mem_top
  | d + 1, i, j, h, c => by
      change utSingle i j _ c ∈ (diagIdl K n 1) ^ d * diagIdl K n 1
      let mid : Fin n := ⟨i.1 + d, by omega⟩
      have h1 : i.1 + d ≤ mid.1 := le_rfl
      have h2 : mid < j := Fin.lt_def.mpr (show i.1 + d < j.1 by omega)
      have heq : utSingle i j (Fin.le_def.mpr (by omega)) c =
          utSingle i mid (Fin.le_def.mpr (le_add_right i.1 d)) 1 *
            utSingle mid j (le_of_lt h2) c := by
        rw [utSingle_mul_utSingle, one_mul]
      rw [heq]
      exact mul_mem_mul (utSingle_mem_pow_diagStepIdeal_one d h1 1)
        (utSingle_mem_diagStepIdeal_one h2 c)

private lemma diagStepIdeal_one_pow (K : Type u) [Field K] (n : ℕ) :
    ∀ l : ℕ, (diagIdl K n 1) ^ l = diagIdl K n l
  | 0 => by
      change (1 : Ideal (UT K n)) = diagIdl K n 0; rw [Ideal.one_eq_top, diagStepIdeal_zero]
  | l + 1 => by
      apply le_antisymm
      · change (diagIdl K n 1) ^ l * diagIdl K n 1 ≤ diagIdl K n (l + 1)
        rw [diagStepIdeal_one_pow K n l, mul_le]; intro A hA B hB i j hij
        change ∑ k : Fin n, A.1 i k * B.1 k j = 0
        refine sum_eq_zero fun k _ => ?_
        by_cases hkl : k.1 < i.1 + l
        · rw [hA i k hkl, zero_mul]
        · rw [hB k j (by omega), mul_zero]
      · intro M hM; rw [ut_decomp M]
        refine Submodule.sum_mem _ fun p _ => ?_
        by_cases hp : p.1 ≤ p.2
        · rw [dif_pos hp]
          by_cases hlt : p.2.1 < p.1.1 + (l + 1)
          · have hz : M.1 p.1 p.2 = 0 := hM p.1 p.2 hlt
            have h0 : utSingle p.1 p.2 hp (M.1 p.1 p.2) = 0 := by
              apply Subtype.ext
              ext a b; simp [utSingle, matSingle, hz]
            rw [h0]; exact Submodule.zero_mem _
          · exact utSingle_mem_pow_diagStepIdeal_one (l + 1) (by omega) (M.1 p.1 p.2)
        · rw [dif_neg hp]; exact Submodule.zero_mem _

private lemma isUnit_one_sub_of_pow_eq_zero {R : Type u} [Ring R] {x : R}
    (m : ℕ) (hm : x ^ m = 0) : IsUnit (1 - x) := by
  have h1 : ∀ k : ℕ, (1 - x) * ∑ j ∈ range k, x ^ j = 1 - x ^ k := fun k => by
    induction k with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul, sub_add_sub_cancel]
  have h2 : ∀ k : ℕ, (∑ j ∈ range k, x ^ j) * (1 - x) = 1 - x ^ k := fun k => by
    induction k with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ, mul_sub, mul_one, sub_add_sub_cancel]
  exact ⟨⟨1 - x, ∑ k ∈ range m, x ^ k,
    by rw [h1 m, hm, sub_zero], by rw [h2 m, hm, sub_zero]⟩, rfl⟩

private def utDiagHom (K : Type u) [Field K] (n : ℕ) :
    UT K n →+* (Fin n → K) where
  toFun M i := M.1 i i
  map_one' := funext fun i => Matrix.one_apply_eq i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := funext fun i => by
    change (A.1 * B.1) i i = A.1 i i * B.1 i i
    rw [Matrix.mul_apply, sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [A.2 i k hlt, zero_mul]
      · rw [B.2 k i hgt, mul_zero]
    · intro hi; exact absurd (mem_univ i) hi

private lemma utDiagHom_surjective (K : Type u) [Field K] (n : ℕ) :
    Function.Surjective (utDiagHom K n) := fun d =>
  ⟨⟨Matrix.diagonal d, fun _ _ hij => Matrix.diagonal_apply_ne d (ne_of_gt hij)⟩,
   funext fun i => Matrix.diagonal_apply_eq d i⟩

private lemma jacobson_pi_field (K : Type u) [Field K] (n : ℕ) :
    Ring.jacobson (Fin n → K) = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  funext i
  let π : (Fin n → K) →+* K := Pi.evalRingHom (fun _ => K) i
  have hsurj : RingHomSurjective π := ⟨fun c => ⟨fun _ => c, rfl⟩⟩
  have hmem : π f ∈ Ring.jacobson K := (Ring.le_comap_jacobson π) hf
  have hbot : Ring.jacobson K = ⊥ := by
    have hlt : Ring.jacobson K < ⊤ := Ring.jacobson_lt_top K
    rcases Ideal.eq_bot_or_top (Ring.jacobson K) with hb | ht
    · exact hb
    · exact absurd ht (ne_of_lt hlt)
  rw [hbot] at hmem; exact hmem

private lemma jacobson_upperTriangular (K : Type u) [Field K] (n : ℕ) :
    Ring.jacobson (UT K n) = diagIdl K n 1 := by
  apply le_antisymm
  · have hsurj : RingHomSurjective (utDiagHom K n) := ⟨utDiagHom_surjective K n⟩; intro M hM
    have h0 : utDiagHom K n M = 0 := by
      have hm := (Ring.le_comap_jacobson (utDiagHom K n)) hM
      change utDiagHom K n M ∈ Ring.jacobson (Fin n → K) at hm; rwa [jacobson_pi_field] at hm
    intro i j hij
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
    · exact M.2 i j (Fin.lt_def.mpr hlt)
    · have hij' : i = j := Fin.ext heq.symm; subst hij'; exact congrFun h0 i
  · intro x hx; rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Submodule.mem_sInf.mpr fun m hm => ?_
    by_contra hxm
    have htop : m ⊔ Submodule.span (UT K n) {x} = ⊤ := by
      have hlt : m < m ⊔ Submodule.span (UT K n) {x} :=
        lt_of_le_of_ne le_sup_left fun h =>
          hxm (h ▸ (le_sup_right : Submodule.span _ {x} ≤ _) (Submodule.subset_span rfl))
      exact (@Ideal.IsMaximal.out _ _ m hm).2 _ hlt
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (htop.symm ▸ (mem_top : (1 : UT K n) ∈ ⊤))
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have hmem : y * x ∈ diagIdl K n 1 := Submodule.smul_mem _ y hx
    have hpow : (y * x) ^ n = 0 := by
      have hp : (y * x) ^ n ∈ (diagIdl K n 1) ^ n := by
        have hpn : ∀ d : ℕ, (y * x) ^ d ∈ (diagIdl K n 1) ^ d := fun d => by
          induction d with
          | zero =>
            change (1 : UT K n) ∈ (1 : Ideal _); rw [Ideal.one_eq_top]; exact mem_top
          | succ d ih =>
            rw [pow_succ]; exact mul_mem_mul ih hmem
        exact hpn n
      rwa [diagStepIdeal_one_pow, diagStepIdeal_eq_bot_of_le le_rfl, Submodule.mem_bot] at hp
    have ha_eq : a = 1 - y * x := eq_sub_of_add_eq hab
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_pow_eq_zero n hpow
    have h1 : (1 : UT K n) ∈ m := by
      have : u.inv * a ∈ m := Submodule.smul_mem m u.inv ha; rwa [ha_eq, ← hu, u.inv_val] at this
    exact (@Ideal.IsMaximal.out _ _ m hm).1
      (eq_top_iff.mpr fun r _ => by simpa using Submodule.smul_mem m r h1)

private lemma jacobson_pow_eq (K : Type u) [Field K] (n l : ℕ) :
    (Ring.jacobson (UT K n)) ^ l = diagIdl K n l := by
  rw [jacobson_upperTriangular, diagStepIdeal_one_pow]

private lemma mem_jacobson_pow_iff {K : Type u} [Field K] {n l : ℕ}
    {M : UT K n} :
    M ∈ (Ring.jacobson (UT K n)) ^ l ↔
      ∀ i j : Fin n, j.1 < i.1 + l → M.1 i j = 0 := by
  rw [jacobson_pow_eq]
  rfl

private abbrev nMk {K : Type u} [Field K] {n l : ℕ} :
    UT K n →+* Nak K n l :=
  Ideal.Quotient.mk ((Ring.jacobson (UT K n)) ^ l)

private lemma nMk_surj {K : Type u} [Field K] {n l : ℕ} :
    Function.Surjective (nMk (K := K) (n := n) (l := l)) :=
  Ideal.Quotient.mk_surjective

private lemma nakMk_eq_zero_iff {K : Type u} [Field K] {n l : ℕ} {M : UT K n} :
    nMk (l := l) M = 0 ↔ ∀ i j : Fin n, j.1 < i.1 + l → M.1 i j = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_jacobson_pow_iff]

private def rIdx {n : ℕ} (a : ℕ) (ha : a < n) : Fin n :=
  ⟨n - 1 - a, by omega⟩

private lemma revIdx_le_iff {n a b : ℕ} (ha : a < n) (hb : b < n) :
    rIdx a ha ≤ rIdx b hb ↔ b ≤ a := by
  simp only [rIdx, Fin.le_def]; omega

private lemma revIdx_inj {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : rIdx a ha = rIdx b hb) : a = b := by
  have hv : n - 1 - a = n - 1 - b := congrArg Fin.val h; omega

private def nakIdem {K : Type u} [Field K] {n l : ℕ} (a : ℕ) (ha : a < n) :
    Nak K n l :=
  nMk (utSingle (rIdx a ha) (rIdx a ha) le_rfl 1)

private def nakArrow {K : Type u} [Field K] {n l : ℕ} (a : ℕ) (ha : a + 1 < n) :
    Nak K n l :=
  nMk (utSingle (rIdx (a + 1) ha) (rIdx a (by omega))
    ((revIdx_le_iff ha (by omega)).mpr (Nat.le_succ a)) 1)

private def nPath {K : Type u} [Field K] {n l : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Nak K n l :=
  nMk (utSingle (rIdx b hb) (rIdx a (by omega))
    ((revIdx_le_iff hb (by omega)).mpr hab) 1)

private lemma nakPath_self {K : Type u} [Field K] {n l : ℕ} (a : ℕ) (ha : a < n) :
    nPath (K := K) (l := l) a a le_rfl ha = nakIdem a ha :=
  rfl

private lemma nakPath_succ {K : Type u} [Field K] {n l : ℕ} (a : ℕ) (ha : a + 1 < n) :
    nPath (K := K) (l := l) a (a + 1) (Nat.le_succ a) ha = nakArrow a ha :=
  rfl

private lemma nakPath_mul_nakPath {K : Type u} [Field K] {n l : ℕ}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) :
    nPath (K := K) (l := l) b c hbc hc * nPath a b hab (by omega) =
      nPath a c (le_trans hab hbc) hc := by
  simp only [nPath, ← map_mul, utSingle_mul_utSingle, one_mul]

private lemma nakPath_mul_nakPath_ne {K : Type u} [Field K] {n l : ℕ}
    {a b b' c : ℕ} (hab : a ≤ b) (hbc : b' ≤ c) (hb : b < n) (hc : c < n) (hne : b ≠ b') :
    nPath (K := K) (l := l) b' c hbc hc * nPath a b hab hb = 0 := by
  simp only [nPath, ← map_mul]
  have hr : rIdx b' (by omega) ≠ rIdx b hb := fun h => hne (revIdx_inj hb (by omega) h.symm)
  rw [utSingle_mul_utSingle_ne _ _ _ _ _ _ hr, map_zero]

private lemma nakPath_eq_zero_of_ge {K : Type u} [Field K] {n l a b : ℕ}
    (hab : a ≤ b) (hb : b < n) (hl : l ≤ b - a) :
    nPath (K := K) (l := l) a b hab hb = 0 := by
  rw [nPath, nakMk_eq_zero_iff]; intro i j hij
  change matSingle (rIdx b hb) (rIdx a (by omega)) (1 : K) i j = 0
  rw [matSingle, if_neg]
  rintro ⟨rfl, hj⟩
  rw [hj] at hij; simp only [rIdx] at hij; omega

private lemma nakPath_ne_zero_of_lt {K : Type u} [Field K] {n l a b : ℕ}
    (hab : a ≤ b) (hb : b < n) (hl : b - a < l) :
    nPath (K := K) (l := l) a b hab hb ≠ 0 := by
  rw [nPath, ne_eq, nakMk_eq_zero_iff]; intro h
  have h1 := h (rIdx b hb) (rIdx a (by omega)) (by simp only [rIdx]; omega)
  simp [utSingle, matSingle] at h1

private lemma nakIdem_mul_self {K : Type u} [Field K] {n l a : ℕ} (ha : a < n) :
    nakIdem (K := K) (l := l) a ha * nakIdem a ha = nakIdem a ha :=
  nakPath_mul_nakPath le_rfl le_rfl ha

private lemma nakIdem_mul_ne {K : Type u} [Field K] {n l a b : ℕ}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    nakIdem (K := K) (l := l) a ha * nakIdem b hb = 0 :=
  nakPath_mul_nakPath_ne le_rfl le_rfl hb ha hne.symm

private lemma sum_nakIdem {K : Type u} [Field K] {n l : ℕ} :
    (∑ a : Fin n, nakIdem (K := K) (l := l) a.1 a.2) = 1 := by
  have hone : (∑ a : Fin n, utSingle (K := K) (rIdx a.1 a.2) (rIdx a.1 a.2) le_rfl 1) = 1 := by
    apply Subtype.ext
    ext i j
    have hcoe : (∑ a : Fin n, utSingle (K := K) (rIdx a.1 a.2) (rIdx a.1 a.2) le_rfl 1).1 =
      ∑ a : Fin n, matSingle (rIdx a.1 a.2) (rIdx a.1 a.2) (1 : K) :=
      map_sum (UT K n).val _ _
    change (∑ a : Fin n, utSingle (K := K) (rIdx a.1 a.2) (rIdx a.1 a.2) le_rfl 1).1 i j =
      (1 : Matrix (Fin n) (Fin n) K) i j
    rw [hcoe, Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      let a0 : Fin n := ⟨n - 1 - i.1, by omega⟩
      have ha0 : rIdx a0.1 a0.2 = i := Fin.ext (by simp only [rIdx, a0]; omega)
      rw [sum_eq_single a0]
      · simp [matSingle, ha0]
      · intro a _ hne
        have hr : i ≠ rIdx a.1 a.2 := fun h =>
          hne (Fin.ext (revIdx_inj (a := a.1) (b := a0.1) a.2 a0.2 (h.symm.trans ha0.symm)))
        simp [matSingle, hr]
      · intro h; exact absurd (mem_univ a0) h
    · rw [Matrix.one_apply_ne hij]
      refine sum_eq_zero fun a _ => ?_
      rw [matSingle, if_neg]
      rintro ⟨rfl, h⟩
      exact hij h.symm
  simp only [nakIdem, ← map_sum, hone, map_one]

private lemma nakScalar_def {K : Type u} [Field K] {n l : ℕ} (c : K) :
    algebraMap K (Nak K n l) c = nMk (algebraMap K (UT K n) c) :=
  rfl

private lemma nakElem_decomp {K : Type u} [Field K] {n l : ℕ} (r : Nak K n l) :
    ∃ M : UT K n, r = nMk M ∧ r = ∑ p : Fin n × Fin n, if h : p.1.1 ≤ p.2.1 then
          algebraMap K (Nak K n l) (M.1 (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)) *
            nPath p.1.1 p.2.1 h p.2.2
        else 0 := by
  obtain ⟨M, rfl⟩ := nMk_surj r; refine ⟨M, rfl, ?_⟩
  have hM : M = ∑ p : Fin n × Fin n, if h : p.1.1 ≤ p.2.1 then
        algebraMap K (UT K n) (M.1 (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)) *
          utSingle (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)
            ((revIdx_le_iff p.2.2 p.1.2).mpr h) 1
      else 0 := by
    apply Subtype.ext
    ext i j
    let term : Fin n × Fin n → UT K n := fun p =>
      if h : p.1.1 ≤ p.2.1 then
        algebraMap K (UT K n) (M.1 (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)) *
          utSingle (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)
            ((revIdx_le_iff p.2.2 p.1.2).mpr h) 1
      else 0
    have hcoe : (∑ p : Fin n × Fin n, term p).1 = ∑ p : Fin n × Fin n, (term p).1 :=
      map_sum (UT K n).val term univ
    change M.1 i j = (∑ p : Fin n × Fin n, term p).1 i j; rw [hcoe, Matrix.sum_apply]
    let p0 : Fin n × Fin n := (⟨n - 1 - j.1, by omega⟩, ⟨n - 1 - i.1, by omega⟩)
    have hp0_1 : rIdx p0.1.1 p0.1.2 = j := Fin.ext (by simp only [rIdx, p0]; omega)
    have hp0_2 : rIdx p0.2.1 p0.2.2 = i := Fin.ext (by simp only [rIdx, p0]; omega)
    rw [sum_eq_single p0]
    · dsimp only [term]
      by_cases hij : i ≤ j
      · have hp : p0.1.1 ≤ p0.2.1 := by
          have := Fin.le_def.mp hij; simp only [p0]; omega
        rw [dif_pos hp, ← Algebra.smul_def]; simp [utSingle, matSingle, hp0_1, hp0_2]
      · have hp : ¬p0.1.1 ≤ p0.2.1 := by
          have := Fin.lt_def.mp (lt_of_not_ge hij); simp only [p0]; omega
        rw [dif_neg hp]; exact M.2 i j (lt_of_not_ge hij)
    · intro p _ hne; dsimp only [term]
      by_cases hp : p.1.1 ≤ p.2.1
      · rw [dif_pos hp, ← Algebra.smul_def]
        change M.1 _ _ * matSingle (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2) (1 : K) i j = 0
        rw [matSingle, if_neg, mul_zero]
        rintro ⟨hi, hj⟩
        apply hne
        exact Prod.ext
          (Fin.ext (revIdx_inj (a := p.1.1) (b := p0.1.1) p.1.2 p0.1.2 (hj.symm.trans hp0_1.symm)))
          (Fin.ext (revIdx_inj (a := p.2.1) (b := p0.2.1) p.2.2 p0.2.2 (hi.symm.trans hp0_2.symm)))
      · rw [dif_neg hp]; rfl
    · intro h; exact absurd (mem_univ p0) h
  conv_lhs => rw [hM]
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1.1 ≤ p.2.1
  · simp only [dif_pos hp, map_mul, nakScalar_def, nPath]
  · simp only [dif_neg hp, map_zero]

/-! ### Section 3: Uniserial interval modules and Krull-Schmidt classification -/

private abbrev IntIdx (n a b : ℕ) : Type :=
  {t : Fin n // a ≤ t.1 ∧ t.1 ≤ b}

private def IntMod (K : Type u) (n l a b : ℕ) : Type u :=
  let _ := l
  IntIdx n a b → K

private instance instAddCommGroupIntMod (K : Type u) [Field K] (n l a b : ℕ) :
    AddCommGroup (IntMod K n l a b) :=
  Pi.addCommGroup

private def utActInt {K : Type u} [Field K] {n l a b : ℕ}
    (M : UT K n) (v : IntMod K n l a b) : IntMod K n l a b :=
  fun s => ∑ t : IntIdx n a b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t

private lemma utActInt_zero_of_mem {K : Type u} [Field K] {n l a b : ℕ} (hlen : b - a < l)
    {M : UT K n} (hM : M ∈ (Ring.jacobson (UT K n)) ^ l)
    (v : IntMod K n l a b) :
    utActInt M v = 0 := by
  rw [mem_jacobson_pow_iff] at hM
  funext s
  refine sum_eq_zero fun t _ => ?_
  have h1 : (rIdx t.1.1 t.1.2).1 < (rIdx s.1.1 s.1.2).1 + l := by
    simp only [rIdx]; have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2; omega
  rw [hM _ _ h1, zero_mul]

private lemma utActInt_mul {K : Type u} [Field K] {n l a b : ℕ}
    (A B : UT K n) (v : IntMod K n l a b) :
    utActInt (A * B) v = utActInt A (utActInt B v) := by
  funext s
  simp only [utActInt, mul_sum]
  have hmul : ∀ t : IntIdx n a b, (A * B).1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) =
        ∑ m : IntIdx n a b, A.1 (rIdx s.1.1 s.1.2) (rIdx m.1.1 m.1.2) *
            B.1 (rIdx m.1.1 m.1.2) (rIdx t.1.1 t.1.2) := by
    intro t; change ∑ k : Fin n, A.1 (rIdx s.1.1 s.1.2) k * B.1 k (rIdx t.1.1 t.1.2) = _
    let emb : IntIdx n a b → Fin n := fun m => rIdx m.1.1 m.1.2
    have hinj : Function.Injective emb := fun m₁ m₂ hm =>
      Subtype.ext (Fin.ext (revIdx_inj m₁.1.2 m₂.1.2 hm))
    rw [← sum_image (f := fun k =>
      A.1 (rIdx s.1.1 s.1.2) k * B.1 k (rIdx t.1.1 t.1.2))
      (fun m₁ _ m₂ _ h => hinj h)]
    symm
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    by_cases h1 : k < rIdx s.1.1 s.1.2
    · rw [A.2 _ _ h1, zero_mul]
    · by_cases h2 : rIdx t.1.1 t.1.2 < k
      · rw [B.2 _ _ h2, mul_zero]
      · exfalso
        apply hk; rw [mem_image]; have hs' : n - 1 - s.1.1 ≤ k.1 := Fin.not_lt.mp h1
        have ht' : k.1 ≤ n - 1 - t.1.1 := Fin.not_lt.mp h2
        have hklt := k.2; have hslt := s.1.2; have htlt := t.1.2
        have hta : a ≤ t.1.1 := t.2.1; have hsb : s.1.1 ≤ b := s.2.2
        let m : IntIdx n a b :=
          ⟨⟨n - 1 - k.1, by omega⟩, ⟨show a ≤ n - 1 - k.1 by omega, show n - 1 - k.1 ≤ b by omega⟩⟩
        exact ⟨m, mem_univ m, Fin.ext (by simp only [emb, rIdx, m]; omega)⟩
  simp_rw [hmul, sum_mul, mul_assoc]
  exact sum_comm

private def nakSmulInt {K : Type u} [Field K] {n l a b : ℕ} (hlen : b - a < l)
    (r : Nak K n l) (v : IntMod K n l a b) : IntMod K n l a b :=
  Quotient.liftOn' r (fun M => utActInt M v) fun A B hAB => by
    have hmem : A - B ∈ (Ring.jacobson (UT K n)) ^ l :=
      (Submodule.quotientRel_def _).mp hAB
    have hz : utActInt (A - B) v = 0 := utActInt_zero_of_mem hlen hmem v
    funext s
    have hzs : (utActInt (A - B) v) s = 0 := congrFun hz s
    have hsub : (utActInt (A - B) v) s = utActInt A v s - utActInt B v s := by
      simp only [utActInt, ← sum_sub_distrib, ← sub_mul]
      rfl
    exact sub_eq_zero.mp (hsub.symm.trans hzs)

private structure IPar (n l : ℕ) where
  a : ℕ
  b : ℕ
  hab : a ≤ b
  hb : b < n
  hlen : b - a < l

private lemma ipar_ext {n l : ℕ} {I₁ I₂ : IPar n l}
    (ha : I₁.a = I₂.a) (hb : I₁.b = I₂.b) : I₁ = I₂ := by
  cases I₁; cases I₂; cases ha; cases hb; rfl

private instance instDecidableEqIntervalParam (n l : ℕ) : DecidableEq (IPar n l) :=
  fun I₁ I₂ =>
    if h : I₁.a = I₂.a ∧ I₁.b = I₂.b then
      isTrue (ipar_ext h.1 h.2)
    else
      isFalse fun heq => h ⟨congrArg IPar.a heq, congrArg IPar.b heq⟩

private def allIntervals (n l : ℕ) : Finset (IPar n l) :=
  (univ : Finset (Fin n × Fin n)).biUnion fun p =>
    if h : p.1.1 ≤ p.2.1 ∧ p.2.1 - p.1.1 < l then
      {⟨p.1.1, p.2.1, h.1, p.2.2, h.2⟩}
    else ∅

private lemma mem_allIntervals {n l : ℕ} (I : IPar n l) : I ∈ allIntervals n l := by
  rw [allIntervals, mem_biUnion]
  refine ⟨(⟨I.a, by have := I.hab; have := I.hb; omega⟩, ⟨I.b, I.hb⟩), mem_univ _, ?_⟩
  rw [dif_pos ⟨I.hab, I.hlen⟩, mem_singleton]

private instance instFintypeIntervalParam (n l : ℕ) : Fintype (IPar n l) :=
  ⟨allIntervals n l, mem_allIntervals⟩

private def IMod (K : Type u) (n l : ℕ) (I : IPar n l) : Type u :=
  IntMod K n l I.a I.b

private instance instAddCommGroupIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    AddCommGroup (IMod K n l I) :=
  Pi.addCommGroup

private instance instModuleNakIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    Module (Nak K n l) (IMod K n l I) where
  smul r v := nakSmulInt I.hlen r v
  one_smul v := by
    funext s
    change utActInt 1 v s = v s; simp only [utActInt]
    rw [sum_eq_single s]
    · change (1 : Matrix (Fin n) (Fin n) K) _ _ * v s = v s; simp
    · intro t _ hts
      have hr : rIdx s.1.1 s.1.2 ≠ rIdx t.1.1 t.1.2 := fun h =>
        hts (Subtype.ext (Fin.ext (revIdx_inj (a := s.1.1) (b := t.1.1) s.1.2 t.1.2 h))).symm
      change (1 : Matrix (Fin n) (Fin n) K) _ _ * v t = 0; rw [Matrix.one_apply_ne hr, zero_mul]
    · intro h; exact absurd (mem_univ s) h
  mul_smul r₁ r₂ v := by
    obtain ⟨A, rfl⟩ := nMk_surj r₁; obtain ⟨B, rfl⟩ := nMk_surj r₂; exact utActInt_mul A B v
  smul_zero r := by
    obtain ⟨A, rfl⟩ := nMk_surj r
    funext s
    change ∑ t : IntIdx n I.a I.b, A.1 _ _ * (0 : K) = 0; simp
  smul_add r v₁ v₂ := by
    obtain ⟨A, rfl⟩ := nMk_surj r
    funext s
    change (∑ t : IntIdx n I.a I.b, A.1 _ _ * (v₁ t + v₂ t)) = _
    simp only [mul_add, sum_add_distrib]
    rfl
  add_smul r₁ r₂ v := by
    obtain ⟨A, rfl⟩ := nMk_surj r₁; obtain ⟨B, rfl⟩ := nMk_surj r₂
    funext s
    change (∑ t : IntIdx n I.a I.b, (A.1 _ _ + B.1 _ _) * v t) = _
    simp only [add_mul, sum_add_distrib]
    rfl
  zero_smul v := by
    funext s
    change (∑ t : IntIdx n I.a I.b, (0 : K) * v t) = 0; simp

private instance instModuleKIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    Module K (IMod K n l I) :=
  Pi.module _ _ K

private instance instIsScalarTowerIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    IsScalarTower K (Nak K n l) (IMod K n l I) :=
  ⟨fun c r v => by
    obtain ⟨A, rfl⟩ := nMk_surj r
    funext s
    change (∑ t : IntIdx n I.a I.b, (c * A.1 _ _) * v t) =
      c * ∑ t : IntIdx n I.a I.b, A.1 _ _ * v t
    simp only [mul_sum, mul_assoc]⟩

private def imodBasis {K : Type u} [Field K] {n l : ℕ} (I : IPar n l)
    (t : ℕ) (_ : I.a ≤ t) (_ : t ≤ I.b) : IMod K n l I :=
  fun s => if s.1.1 = t then 1 else 0

private lemma nakPath_smul_imod {K : Type u} [Field K] {n l : ℕ} (I : IPar n l)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < n) (v : IMod K n l I) (s : IntIdx n I.a I.b) :
    (nPath (K := K) (l := l) p q hpq hq • v) s =
      if s.1.1 = q then
        if hp : I.a ≤ p ∧ p ≤ I.b then v ⟨⟨p, by omega⟩, hp⟩ else 0
      else 0 := by
  change (∑ t : IntIdx n I.a I.b, matSingle (rIdx q hq) (rIdx p (by omega)) (1 : K)
      (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t) = _
  by_cases hsq : s.1.1 = q
  · rw [if_pos hsq]
    have hrs : rIdx s.1.1 s.1.2 = rIdx q hq := Fin.ext (by simp only [rIdx, hsq])
    by_cases hp : I.a ≤ p ∧ p ≤ I.b
    · rw [dif_pos hp]
      let tp : IntIdx n I.a I.b := ⟨⟨p, by omega⟩, hp⟩
      rw [sum_eq_single tp]
      · have hrt : rIdx tp.1.1 tp.1.2 = rIdx p (by omega) := rfl
        rw [matSingle, if_pos ⟨hrs, hrt⟩, one_mul]
      · intro t _ hne
        have hrt : rIdx t.1.1 t.1.2 ≠ rIdx p (by omega) := fun h =>
          hne (Subtype.ext (Fin.ext (revIdx_inj (a := t.1.1) (b := p) t.1.2 (by omega) h)))
        simp [matSingle, hrt]
      · intro h; exact absurd (mem_univ tp) h
    · rw [dif_neg hp]
      refine sum_eq_zero fun t _ => ?_
      have hrt : rIdx t.1.1 t.1.2 ≠ rIdx p (by omega) := fun h =>
        hp (by
          have heq := revIdx_inj (a := t.1.1) (b := p) t.1.2 (by omega) h
          rw [← heq]; exact t.2)
      simp [matSingle, hrt]
  · rw [if_neg hsq]
    have hrs : rIdx s.1.1 s.1.2 ≠ rIdx q hq := fun h =>
      hsq (revIdx_inj (a := s.1.1) (b := q) s.1.2 hq h)
    refine sum_eq_zero fun _ _ => ?_
    simp [matSingle, hrs]

private lemma nakPath_smul_top {K : Type u} [Field K] {n l : ℕ} (I : IPar n l)
    {t : ℕ} (hat : I.a ≤ t) (htb : t ≤ I.b) :
    nPath (K := K) (l := l) I.a t hat (lt_of_le_of_lt htb I.hb) •
      imodBasis (K := K) I I.a le_rfl I.hab = imodBasis (K := K) I t hat htb := by
  funext s
  rw [nakPath_smul_imod]
  by_cases hst : s.1.1 = t
  · simp [imodBasis, hst, I.hab]
  · simp [imodBasis, hst]

private lemma imod_eq_sum_basis {K : Type u} [Field K] {n l : ℕ} (I : IPar n l)
    (v : IMod K n l I) :
    v = ∑ s : IntIdx n I.a I.b, (algebraMap K (Nak K n l) (v s) *
        nPath I.a s.1.1 s.2.1 s.1.2) • imodBasis I I.a le_rfl I.hab := by
  funext u
  have hterm : ∀ s : IntIdx n I.a I.b, (algebraMap K (Nak K n l) (v s) *
        nPath I.a s.1.1 s.2.1 s.1.2) • imodBasis (K := K) I I.a le_rfl I.hab =
      v s • imodBasis (K := K) I s.1.1 s.2.1 s.2.2 := fun s => by
    rw [mul_smul, nakPath_smul_top I s.2.1 s.2.2, algebraMap_smul (Nak K n l) (v s)]
  have hsum : (∑ s : IntIdx n I.a I.b, (algebraMap K (Nak K n l) (v s) *
        nPath I.a s.1.1 s.2.1 s.1.2) • imodBasis (K := K) I I.a le_rfl I.hab) =
      ∑ s : IntIdx n I.a I.b, v s • imodBasis (K := K) I s.1.1 s.2.1 s.2.2 :=
    sum_congr rfl fun s _ => hterm s
  have h1 : (∑ s : IntIdx n I.a I.b, (algebraMap K (Nak K n l) (v s) *
        nPath I.a s.1.1 s.2.1 s.1.2) • imodBasis (K := K) I I.a le_rfl I.hab) u =
      ∑ s : IntIdx n I.a I.b, (v s • imodBasis (K := K) I s.1.1 s.2.1 s.2.2) u :=
    (congrFun hsum u).trans (sum_apply u univ _)
  refine Eq.trans ?_ h1.symm
  rw [sum_eq_single u]
  · change v u = v u * (if u.1.1 = u.1.1 then (1 : K) else 0)
    simp
  · intro s _ hsu
    have hne : u.1.1 ≠ s.1.1 := fun h => hsu (Subtype.ext (Fin.ext h)).symm
    change v s * (if u.1.1 = s.1.1 then (1 : K) else 0) = 0
    simp [hne]
  · intro h; exact absurd (mem_univ u) h

private lemma imod_cyclic {K : Type u} [Field K] {n l : ℕ} (I : IPar n l)
    (v : IMod K n l I) :
    ∃ r : Nak K n l, r • imodBasis (K := K) I I.a le_rfl I.hab = v := by
  refine ⟨∑ s : IntIdx n I.a I.b, algebraMap K (Nak K n l) (v s) * nPath I.a s.1.1 s.2.1 s.1.2, ?_⟩
  rw [sum_smul]; exact (imod_eq_sum_basis I v).symm

private instance instModuleFiniteIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    Finite (Nak K n l) (IMod K n l I) :=
  ⟨⟨{imodBasis (K := K) I I.a le_rfl I.hab}, by
    rw [eq_top_iff]; intro v _; obtain ⟨r, rfl⟩ := imod_cyclic I v
    exact Submodule.smul_mem _ r
      (Submodule.subset_span (mem_coe.mpr (mem_singleton_self _)))⟩⟩

private instance instModuleFiniteKIMod (K : Type u) [Field K] (n l : ℕ) (I : IPar n l) :
    Finite K (IMod K n l I) :=
  inferInstanceAs (Finite K (IntIdx n I.a I.b → K))

private lemma linearMap_nak_to_K {K : Type u} [Field K] {n l : ℕ}
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (Nak K n l) M] [Module (Nak K n l) N] [Module K M] [Module K N]
    [IsScalarTower K (Nak K n l) M] [IsScalarTower K (Nak K n l) N]
    (f : M →ₗ[Nak K n l] N) (c : K) (x : M) :
    f (c • x) = c • f x := by
  rw [← algebraMap_smul (Nak K n l) c x, f.map_smul, algebraMap_smul (Nak K n l) c (f x)]

/-! #### Homomorphisms and indecomposability of interval modules -/

private def imodStdHom {K : Type u} [Field K] {n l : ℕ} (I J : IPar n l)
    (h1 : J.a ≤ I.a) (h3 : J.b ≤ I.b) :
    IMod K n l I →ₗ[Nak K n l] IMod K n l J where
  toFun v s := if hs : I.a ≤ s.1.1 then v ⟨s.1, ⟨hs, le_trans s.2.2 h3⟩⟩ else 0
  map_add' v₁ v₂ := funext fun s => by
    change (if hs : I.a ≤ s.1.1 then v₁ _ + v₂ _ else 0) =
      (if hs : I.a ≤ s.1.1 then v₁ _ else 0) + (if hs : I.a ≤ s.1.1 then v₂ _ else 0)
    by_cases hs : I.a ≤ s.1.1 <;> simp [hs]
  map_smul' r v := by
    obtain ⟨M, rfl⟩ := nMk_surj r
    funext s
    change (if hs : I.a ≤ s.1.1 then
        ∑ t : IntIdx n I.a I.b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t
      else 0) =
      ∑ u : IntIdx n J.a J.b, M.1 (rIdx s.1.1 s.1.2) (rIdx u.1.1 u.1.2) *
          (if hu : I.a ≤ u.1.1 then v ⟨u.1, ⟨hu, le_trans u.2.2 h3⟩⟩ else 0)
    by_cases hs : I.a ≤ s.1.1
    · rw [dif_pos hs]
      have hterm : ∀ u : IntIdx n J.a J.b, M.1 (rIdx s.1.1 s.1.2) (rIdx u.1.1 u.1.2) *
            (if hu : I.a ≤ u.1.1 then v ⟨u.1, ⟨hu, le_trans u.2.2 h3⟩⟩ else 0) =
          if hu : I.a ≤ u.1.1 then
            M.1 (rIdx s.1.1 s.1.2) (rIdx u.1.1 u.1.2) * v ⟨u.1, ⟨hu, le_trans u.2.2 h3⟩⟩
          else 0 := fun u => by split_ifs <;> simp
      simp_rw [hterm]
      let g : Fin n → K := fun k =>
        if hk : I.a ≤ k.1 ∧ k.1 ≤ J.b then
          M.1 (rIdx s.1.1 s.1.2) (rIdx k.1 k.2) * v ⟨k, ⟨hk.1, le_trans hk.2 h3⟩⟩
        else 0
      have hlhs :
          (∑ u : IntIdx n J.a J.b, if hu : I.a ≤ u.1.1 then
              M.1 (rIdx s.1.1 s.1.2) (rIdx u.1.1 u.1.2) * v ⟨u.1, ⟨hu, le_trans u.2.2 h3⟩⟩
            else 0) =
          ∑ k ∈ univ.filter (fun k : Fin n => I.a ≤ k.1 ∧ k.1 ≤ J.b), g k := by
        have hg1 : ∀ u : IntIdx n J.a J.b, (if hu : I.a ≤ u.1.1 then
              M.1 (rIdx s.1.1 s.1.2) (rIdx u.1.1 u.1.2) * v ⟨u.1, ⟨hu, le_trans u.2.2 h3⟩⟩
            else 0) = if I.a ≤ u.1.1 then g u.1 else 0 := fun u => by
          by_cases hu : I.a ≤ u.1.1
          · simp only [hu, ↓reduceDIte, ↓reduceIte, g, u.2.2, and_self]
          · simp only [hu, ↓reduceDIte, ↓reduceIte]
        simp_rw [hg1, ← sum_filter]
        refine sum_bij (fun u _ => u.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u hu; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2, u.2.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk; have hk' := (mem_filter.mp hk).2
          exact ⟨⟨k, ⟨le_trans h1 hk'.1, hk'.2⟩⟩, mem_filter.mpr ⟨mem_univ _, hk'.1⟩, rfl⟩
      have hrhs :
          (∑ t : IntIdx n I.a I.b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t) =
          ∑ k ∈ univ.filter (fun k : Fin n => I.a ≤ k.1 ∧ k.1 ≤ J.b), g k := by
        have hg2 : ∀ t : IntIdx n I.a I.b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t =
            if t.1.1 ≤ J.b then g t.1 else 0 := fun t => by
          by_cases ht : t.1.1 ≤ J.b
          · simp only [ht, ↓reduceIte, g, t.2.1, and_self, ↓reduceDIte]
          · rw [if_neg ht, M.2 _ _ (by simp only [rIdx, Fin.lt_def]; have := s.2.2; omega),
              zero_mul]
        simp_rw [hg2, ← sum_filter]
        refine sum_bij (fun t _ => t.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht; exact mem_filter.mpr ⟨mem_univ _, t.2.1, (mem_filter.mp ht).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk; have hk' := (mem_filter.mp hk).2
          exact ⟨⟨k, ⟨hk'.1, le_trans hk'.2 h3⟩⟩, mem_filter.mpr ⟨mem_univ _, hk'.2⟩, rfl⟩
      exact hrhs.trans hlhs.symm
    · rw [dif_neg hs]
      symm
      refine sum_eq_zero fun u _ => ?_
      by_cases hu : I.a ≤ u.1.1
      · rw [dif_pos hu, M.2 _ _ (by simp only [rIdx, Fin.lt_def]; omega), zero_mul]
      · rw [dif_neg hu, mul_zero]

private lemma imod_scalar_smul {K : Type u} [Field K] {n l : ℕ} {I : IPar n l}
    (c : K) (v : IMod K n l I) :
    algebraMap K (Nak K n l) c • v = c • v :=
  algebraMap_smul (Nak K n l) c v

private lemma imod_smul_comm {K : Type u} [Field K] {n l : ℕ} {I : IPar n l}
    (r : Nak K n l) (c : K) (v : IMod K n l I) :
    r • (c • v) = c • (r • v) := by
  obtain ⟨M, rfl⟩ := nMk_surj r
  funext s
  change (∑ t : IntIdx n I.a I.b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * (c * v t)) =
    c * ∑ t : IntIdx n I.a I.b, M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by rw [← mul_assoc, mul_comm _ c, mul_assoc]

private lemma imod_hom_eq_zero {K : Type u} [Field K] {n l : ℕ} (I J : IPar n l)
    (f : IMod K n l I →ₗ[Nak K n l] IMod K n l J)
    (h : ¬(J.a ≤ I.a ∧ I.a ≤ J.b ∧ J.b ≤ I.b)) : f = 0 := by
  let v₀ : IMod K n l I := imodBasis (K := K) I I.a le_rfl I.hab
  have ha_lt : I.a < n := lt_of_le_of_lt I.hab I.hb
  have hsupp : ∀ s : IntIdx n J.a J.b, s.1.1 ≠ I.a → f v₀ s = 0 := fun s hne => by
    have h1 : (nPath (K := K) (l := l) I.a I.a le_rfl ha_lt • f v₀) s = f v₀ s :=
      congrFun ((f.map_smul _ v₀).symm.trans (congrArg f (nakPath_smul_top I le_rfl I.hab))) s
    rw [nakPath_smul_imod, if_neg hne] at h1; exact h1.symm
  have hfv_zero : f v₀ = 0 := by
    by_cases h12 : J.a ≤ I.a ∧ I.a ≤ J.b
    · have hib1 : I.b + 1 ≤ J.b := by omega
      have hb1_lt : I.b + 1 < n := lt_of_le_of_lt hib1 J.hb
      have hle1 : I.a ≤ I.b + 1 := Nat.le_succ_of_le I.hab
      have hkill : nPath (K := K) (l := l) I.a (I.b + 1) hle1 hb1_lt • v₀ = 0 := funext fun s =>
        (nakPath_smul_imod (K := K) (l := l) I hle1 hb1_lt v₀ s).trans
          (if_neg (by have := s.2.2; omega))
      have hfk : (nPath (K := K) (l := l) I.a (I.b + 1) hle1 hb1_lt • f v₀)
          ⟨⟨I.b + 1, hb1_lt⟩, ⟨le_trans h12.1 hle1, hib1⟩⟩ = 0 := by
        rw [← f.map_smul, hkill, f.map_zero]; rfl
      rw [nakPath_smul_imod, if_pos rfl, dif_pos h12] at hfk
      exact funext fun s => if hs : s.1.1 = I.a then
        (congrArg (f v₀) (Subtype.ext (Fin.ext hs) : s = ⟨⟨I.a, ha_lt⟩, h12⟩)).trans hfk
      else hsupp s hs
    · exact funext fun s => hsupp s fun hs => h12 ⟨hs ▸ s.2.1, hs ▸ s.2.2⟩
  ext v; obtain ⟨r, rfl⟩ := imod_cyclic I v; rw [f.map_smul, hfv_zero, smul_zero]; rfl

private lemma imod_hom_eq {K : Type u} [Field K] {n l : ℕ} (I J : IPar n l)
    (f : IMod K n l I →ₗ[Nak K n l] IMod K n l J) :
    if h : J.a ≤ I.a ∧ I.a ≤ J.b ∧ J.b ≤ I.b then
      ∃ c : K, ∀ v : IMod K n l I, f v = c • imodStdHom I J h.1 h.2.2 v
    else f = 0 := by
  let v₀ : IMod K n l I := imodBasis (K := K) I I.a le_rfl I.hab
  have ha_lt : I.a < n := lt_of_le_of_lt I.hab I.hb
  have hidem : nakIdem (K := K) (l := l) I.a ha_lt • v₀ = v₀ :=
    nakPath_smul_top I le_rfl I.hab
  have hfv₀ : nakIdem (K := K) (l := l) I.a ha_lt • f v₀ = f v₀ := by
    rw [← f.map_smul, hidem]
  have hsupp : ∀ s : IntIdx n J.a J.b, s.1.1 ≠ I.a → f v₀ s = 0 := by
    intro s hne
    have h1 : (nPath (K := K) (l := l) I.a I.a le_rfl ha_lt • f v₀) s = f v₀ s :=
      congrFun hfv₀ s
    rw [nakPath_smul_imod, if_neg hne] at h1; exact h1.symm
  by_cases h : J.a ≤ I.a ∧ I.a ≤ J.b ∧ J.b ≤ I.b
  · rw [dif_pos h]
    let s₀ : IntIdx n J.a J.b := ⟨⟨I.a, ha_lt⟩, ⟨h.1, h.2.1⟩⟩
    let c₀ : K := f v₀ s₀
    have hbase : f v₀ = c₀ • imodStdHom I J h.1 h.2.2 v₀ := by
      funext s
      by_cases hs : s.1.1 = I.a
      · have hss : s = s₀ := Subtype.ext (Fin.ext hs); rw [hss]
        change c₀ = c₀ * (if h0 : I.a ≤ I.a then v₀ _ else 0)
        rw [dif_pos le_rfl]
        change c₀ = c₀ * (if I.a = I.a then (1 : K) else 0)
        rw [if_pos rfl, mul_one]
      · rw [hsupp s hs]
        change (0 : K) = c₀ * (if h0 : I.a ≤ s.1.1 then v₀ _ else 0)
        split_ifs with h0
        · change (0 : K) = c₀ * (if s.1.1 = I.a then (1 : K) else 0)
          rw [if_neg hs, mul_zero]
        · rw [mul_zero]
    refine ⟨c₀, fun v => ?_⟩
    obtain ⟨r, rfl⟩ := imod_cyclic I v
    have hms := (imodStdHom (K := K) (l := l) I J h.1 h.2.2).map_smul r v₀
    exact (f.map_smul r v₀).trans ((congrArg (r • ·) hbase).trans
      ((imod_smul_comm (K := K) r c₀ _).trans (congrArg (c₀ • ·) hms.symm)))
  · rw [dif_neg h]; exact imod_hom_eq_zero I J f h

private lemma imod_nontrivial (K : Type u) [Field K] {n l : ℕ} (I : IPar n l) :
    Nontrivial (IMod K n l I) :=
  ⟨0, imodBasis (K := K) I I.a le_rfl I.hab, fun h => by
    have h1 : (0 : K) = if I.a = I.a then 1 else 0 :=
      congrFun h ⟨⟨I.a, lt_of_le_of_lt I.hab I.hb⟩, ⟨le_rfl, I.hab⟩⟩
    simp at h1⟩

private lemma imod_indecomposable (K : Type u) [Field K] {n l : ℕ} (I : IPar n l) :
    IsIndecomposableModule (Nak K n l) (IMod K n l I) := by
  refine ⟨imod_nontrivial K I, fun P Q _ _ _ _ ⟨e⟩ => ?_⟩
  let p : IMod K n l I →ₗ[Nak K n l] IMod K n l I :=
    e.toLinearMap.comp ((inl _ P Q).comp ((fst _ P Q).comp e.symm.toLinearMap))
  have hcond : I.a ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ I.b := ⟨le_rfl, I.hab, le_rfl⟩
  have hp := imod_hom_eq I I p; rw [dif_pos hcond] at hp; obtain ⟨c, hc⟩ := hp
  have hstd : ∀ v : IMod K n l I, imodStdHom I I le_rfl le_rfl v = v := fun v =>
    funext fun s => dif_pos s.2.1
  have hpc : ∀ v, p v = c • v := fun v => (hc v).trans (congrArg (c • ·) (hstd v))
  have hidem_p : ∀ v, p (p v) = p v := fun v => by
    change e ((e.symm (e ((e.symm v).1, 0))).1, 0) = e ((e.symm v).1, 0); rw [e.symm_apply_apply]
  let v₀ := imodBasis (K := K) I I.a le_rfl I.hab
  have hv₀ : v₀ ⟨⟨I.a, lt_of_le_of_lt I.hab I.hb⟩, ⟨le_rfl, I.hab⟩⟩ = 1 := if_pos rfl
  have hcc : c * c = c := by
    have h1 := hidem_p v₀; rw [hpc, hpc, smul_smul] at h1
    have h2 := congrFun h1 ⟨⟨I.a, lt_of_le_of_lt I.hab I.hb⟩, ⟨le_rfl, I.hab⟩⟩
    change (c * c) * v₀ _ = c * v₀ _ at h2; rw [hv₀, mul_one, mul_one] at h2; exact h2
  have hc01 : c = 0 ∨ c = 1 :=
    (mul_eq_zero.mp (by rw [mul_sub, hcc, mul_one, sub_self] : c * (c - 1) = 0)).imp
      id sub_eq_zero.mp
  rcases hc01 with rfl | rfl
  · left
    refine Subsingleton.intro fun x y => ?_
    have hx : p (e (x, 0)) = 0 := by rw [hpc, zero_smul]
    have hy : p (e (y, 0)) = 0 := by rw [hpc, zero_smul]
    have hx' : e (x, 0) = p (e (x, 0)) := by
      simp [p]
    have hy' : e (y, 0) = p (e (y, 0)) := by
      simp [p]
    have heq : (x, (0 : Q)) = (y, (0 : Q)) := e.injective ((hx'.trans hx).trans (hy'.trans hy).symm)
    exact congrArg Prod.fst heq
  · right
    refine Subsingleton.intro fun x y => ?_
    have hx : p (e (0, x)) = e (0, x) := by rw [hpc, one_smul]
    have hy : p (e (0, y)) = e (0, y) := by rw [hpc, one_smul]
    have hx' : p (e (0, x)) = 0 := by simp [p]
    have hy' : p (e (0, y)) = 0 := by simp [p]
    have heq : ((0 : P), x) = ((0 : P), y) :=
      e.injective ((hx.symm.trans hx').trans (hy.symm.trans hy').symm)
    exact congrArg Prod.snd heq

private lemma imod_iso_iff {K : Type u} [Field K] {n l : ℕ} (I J : IPar n l) :
    Nonempty (IMod K n l I ≃ₗ[Nak K n l] IMod K n l J) ↔ I = J := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  have h1 := imod_hom_eq I J e.toLinearMap; have h2 := imod_hom_eq J I e.symm.toLinearMap
  by_cases hc1 : J.a ≤ I.a ∧ I.a ≤ J.b ∧ J.b ≤ I.b
  · by_cases hc2 : I.a ≤ J.a ∧ J.a ≤ I.b ∧ I.b ≤ J.b
    · exact ipar_ext (le_antisymm hc2.1 hc1.1) (le_antisymm hc2.2.2 hc1.2.2)
    · rw [dif_neg hc2] at h2; have ⟨x, y, hxy⟩ := imod_nontrivial K J
      exact absurd (e.symm.injective (by
        change e.symm.toLinearMap x = e.symm.toLinearMap y
        rw [h2]; rfl)) hxy
  · rw [dif_neg hc1] at h1; have ⟨x, y, hxy⟩ := imod_nontrivial K I
    exact absurd (e.injective (by
      change e.toLinearMap x = e.toLinearMap y
      rw [h1]; rfl)) hxy

/-! #### Indecomposable projective modules `P(a) = M(a, min(a + l - 1, n - 1))` -/

private def projParam {n l : ℕ} (hl : 1 ≤ l) (a : ℕ) (ha : a < n) : IPar n l where
  a := a
  b := min (a + l - 1) (n - 1)
  hab := by omega
  hb := by omega
  hlen := by omega

private noncomputable def regularDecomp (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l) :
    Nak K n l ≃ₗ[Nak K n l]
      ((a : Fin n) → IMod K n l (projParam hl a.1 a.2)) := by
  let toF : Nak K n l →ₗ[Nak K n l]
      ((a : Fin n) → IMod K n l (projParam hl a.1 a.2)) :=
    LinearMap.pi fun a =>
      (LinearMap.toSpanSingleton (Nak K n l)
        (IMod K n l (projParam hl a.1 a.2))
        (imodBasis (projParam hl a.1 a.2) a.1 le_rfl (projParam hl a.1 a.2).hab))
  let invF : ((a : Fin n) → IMod K n l (projParam hl a.1 a.2)) → Nak K n l :=
    fun f => ∑ a : Fin n, ∑ s : IntIdx n a.1 (min (a.1 + l - 1) (n - 1)),
      algebraMap K (Nak K n l) (f a s) * nPath a.1 s.1.1 s.2.1 s.1.2
  have hright : ∀ f, toF (invF f) = f := by
    intro f
    funext a u
    change (invF f • imodBasis (K := K) (projParam hl a.1 a.2) a.1 le_rfl _) u = f a u
    have hsm : ∀ (a' : Fin n) (s : IntIdx n a'.1 (min (a'.1 + l - 1) (n - 1))),
        ((algebraMap K (Nak K n l) (f a' s) * nPath a'.1 s.1.1 s.2.1 s.1.2) •
          imodBasis (K := K) (projParam hl a.1 a.2) a.1 le_rfl (projParam hl a.1 a.2).hab) u =
        f a' s * (nPath (K := K) (l := l) a'.1 s.1.1 s.2.1 s.1.2 •
          imodBasis (K := K) (projParam hl a.1 a.2) a.1 le_rfl (projParam hl a.1 a.2).hab) u :=
      fun a' s => by
        rw [mul_smul, algebraMap_smul (Nak K n l) (f a' s)]
        rfl
    have happ : ∀ {ι : Type} (S : Finset ι) (g : ι → IMod K n l (projParam hl a.1 a.2)),
        (∑ i ∈ S, g i) u = ∑ i ∈ S, g i u := fun S g => sum_apply u S g
    simp only [invF, sum_smul, happ, hsm]
    rw [sum_eq_single a]
    · have hptop : ∀ s : IntIdx n a.1 (min (a.1 + l - 1) (n - 1)),
          nPath (K := K) (l := l) a.1 s.1.1 s.2.1 s.1.2 •
            imodBasis (K := K) (projParam hl a.1 a.2) a.1 le_rfl (projParam hl a.1 a.2).hab =
          imodBasis (K := K) (projParam hl a.1 a.2) s.1.1 s.2.1 s.2.2 :=
        fun s => nakPath_smul_top (K := K) (l := l) (projParam hl a.1 a.2) s.2.1 s.2.2
      refine (sum_eq_single u ?_ ?_).trans ?_
      · intro s _ hsu; rw [hptop s]
        change f a s * (if u.1.1 = s.1.1 then (1 : K) else 0) = 0
        rw [if_neg (fun h => hsu (Subtype.ext (Fin.ext h)).symm), mul_zero]
      · intro h; exact absurd (mem_univ u) h
      · rw [hptop u]
        change f a u * (if u.1.1 = u.1.1 then (1 : K) else 0) = f a u
        simp
    · intro a' _ hne
      refine sum_eq_zero fun s _ => ?_
      rw [nakPath_smul_imod]
      by_cases hus : u.1.1 = s.1.1
      · rw [if_pos hus]
        by_cases hp : (projParam hl a.1 a.2).a ≤ a'.1 ∧ a'.1 ≤ (projParam hl a.1 a.2).b
        · rw [dif_pos hp]
          change f a' s * (if a'.1 = a.1 then (1 : K) else 0) = 0
          rw [if_neg (fun h : a'.1 = a.1 => hne (Fin.ext h)), mul_zero]
        · rw [dif_neg hp, mul_zero]
      · rw [if_neg hus, mul_zero]
    · intro h; exact absurd (mem_univ a) h
  have hleft : ∀ r, invF (toF r) = r := by
    intro r; obtain ⟨M, rfl, hdec⟩ := nakElem_decomp r
    have htoF : ∀ (a : Fin n) (s : IntIdx n a.1 (min (a.1 + l - 1) (n - 1))),
        toF (nMk M) a s = M.1 (rIdx s.1.1 s.1.2) (rIdx a.1 a.2) := by
      intro a s
      change (∑ t : IntIdx n a.1 (min (a.1 + l - 1) (n - 1)),
        M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * (if t.1.1 = a.1 then 1 else 0)) = _
      let ta : IntIdx n a.1 (min (a.1 + l - 1) (n - 1)) :=
        ⟨a, ⟨le_rfl, (projParam hl a.1 a.2).hab⟩⟩
      rw [sum_eq_single ta]
      · simp [ta]
      · intro t _ hne
        have hta : t.1.1 ≠ a.1 := fun h => hne (Subtype.ext (Fin.ext h))
        simp [hta]
      · intro h; exact absurd (mem_univ ta) h
    conv_rhs => rw [hdec]
    simp only [invF, htoF]; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    symm
    let g : Fin n → Nak K n l := fun b =>
      if h : a.1 ≤ b.1 ∧ b.1 ≤ min (a.1 + l - 1) (n - 1) then
        algebraMap K (Nak K n l) (M.1 (rIdx b.1 b.2) (rIdx a.1 a.2)) * nPath a.1 b.1 h.1 b.2
      else 0
    have hkill : ∀ b : Fin n, (if h : a.1 ≤ b.1 then
          algebraMap K (Nak K n l) (M.1 (rIdx b.1 b.2) (rIdx a.1 a.2)) * nPath a.1 b.1 h b.2
        else 0) = if a.1 ≤ b.1 ∧ b.1 ≤ min (a.1 + l - 1) (n - 1) then g b else 0 := by
      intro b
      by_cases hab : a.1 ≤ b.1
      · by_cases hbl : b.1 ≤ min (a.1 + l - 1) (n - 1)
        · simp only [hab, hbl, and_self, ↓reduceDIte, ↓reduceIte, g]
        · have hb2 := b.2
          rw [dif_pos hab, if_neg (fun h => hbl h.2),
            nakPath_eq_zero_of_ge hab hb2 (by omega), mul_zero]
      · simp only [hab, false_and, ↓reduceDIte, ↓reduceIte]
    simp_rw [hkill, ← sum_filter]
    refine sum_bij (fun b hb => ⟨b, (mem_filter.mp hb).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro s _; exact ⟨s.1, mem_filter.mpr ⟨mem_univ _, s.2⟩, rfl⟩
    · intro b hb; dsimp only [g]; rw [dif_pos (mem_filter.mp hb).2]
  exact LinearEquiv.ofBijective toF
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

private lemma projective_projParam (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (a : ℕ) (ha : a < n) :
    Projective (Nak K n l) (IMod K n l (projParam hl a ha)) := by
  let af : Fin n := ⟨a, ha⟩
  let e := regularDecomp (n := n) (l := l) K hl
  let p : Nak K n l →ₗ[Nak K n l] IMod K n l (projParam hl a ha) :=
    (proj af).comp e.toLinearMap
  let s : IMod K n l (projParam hl a ha) →ₗ[Nak K n l] Nak K n l :=
    e.symm.toLinearMap.comp (LinearMap.single (Nak K n l)
      (fun i : Fin n => IMod K n l (projParam hl i.1 i.2)) af)
  refine Module.Projective.of_split s p ?_
  ext v; simp [p, s, af]

private lemma catProjective_projParam (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (a : ℕ) (ha : a < n) :
    Projective (of (Nak K n l) (IMod K n l (projParam hl a ha))) := by
  have := projective_projParam K hl a ha
  infer_instance

/-! #### Krull-Schmidt decomposition and multiplicity uniqueness -/

private lemma nakDecomp_smul {K : Type u} [Field K] {n l : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    {r : Nak K n l} {M : UT K n}
    (hdec : r = ∑ p : Fin n × Fin n, if h : p.1.1 ≤ p.2.1 then
        algebraMap K (Nak K n l) (M.1 (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)) *
          nPath p.1.1 p.2.1 h p.2.2
      else 0) (x : N) :
    r • x = ∑ p₁ : Fin n, ∑ p₂ : Fin n, (if h : p₁.1 ≤ p₂.1 then
        algebraMap K (Nak K n l) (M.1 (rIdx p₂.1 p₂.2) (rIdx p₁.1 p₁.2)) * nPath p₁.1 p₂.1 h p₂.2
      else 0) • x := by
  have h1 : (∑ p : Fin n × Fin n, if h : p.1.1 ≤ p.2.1 then
        algebraMap K (Nak K n l) (M.1 (rIdx p.2.1 p.2.2) (rIdx p.1.1 p.1.2)) *
          nPath p.1.1 p.2.1 h p.2.2
      else 0) • x = _ := sum_smul.trans (Fintype.sum_prod_type _)
  exact (congrArg (· • x) hdec).trans h1

private lemma nak_algMap_comm {K : Type u} [Field K] {n l : ℕ}
    (c : K) (r : Nak K n l) :
    r * algebraMap K (Nak K n l) c =
      algebraMap K (Nak K n l) c * r :=
  (Algebra.commutes c r).symm

private lemma nak_retract_smul {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hkillN : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < n), k + 1 ≤ v - u →
      ∀ x : N, nPath (K := K) (l := l) u v huv hv • x = 0)
    (hbk : a + k < n) (φ : N →+ K) (hφ_smul : ∀ (c : K) (z : N),
      φ (algebraMap K (Nak K n l) c • z) = c * φ z)
    (r : Nak K n l) (z : N) (s : IntIdx n a (a + k)) :
    φ (nPath (K := K) (l := l) s.1.1 (a + k) s.2.2 hbk • (r • z)) =
      ∑ t : IntIdx n a (a + k), (nakElem_decomp r).choose.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) *
          φ (nPath (K := K) (l := l) t.1.1 (a + k) t.2.2 hbk • z) := by
  let A := (nakElem_decomp r).choose
  have hdec : r = _ := (nakElem_decomp r).choose_spec.2
  rw [nakDecomp_smul hdec z, sum_comm, smul_sum, map_sum, sum_eq_single s.1]
  · rw [smul_sum, map_sum]
    have hsplit : ∀ p₁ : Fin n, φ (nPath (K := K) (l := l) s.1.1 (a + k) s.2.2 hbk •
          ((if h : p₁.1 ≤ s.1.1 then
            algebraMap K (Nak K n l) (A.1 (rIdx s.1.1 s.1.2) (rIdx p₁.1 p₁.2)) *
              nPath p₁.1 s.1.1 h s.1.2
          else 0) • z)) =
        if hp : a ≤ p₁.1 ∧ p₁.1 ≤ a + k then
          A.1 (rIdx s.1.1 s.1.2) (rIdx p₁.1 p₁.2) *
            φ (nPath (K := K) (l := l) p₁.1 (a + k) hp.2 hbk • z)
        else 0 := fun p₁ => by
      by_cases h : p₁.1 ≤ s.1.1
      · rw [dif_pos h, ← mul_smul, ← mul_assoc, nak_algMap_comm, mul_assoc,
          nakPath_mul_nakPath h s.2.2 hbk, mul_smul, hφ_smul]
        by_cases ha_p : a ≤ p₁.1
        · rw [dif_pos ⟨ha_p, le_trans h s.2.2⟩]
        · rw [dif_neg (fun hp => ha_p hp.1),
            hkillN p₁.1 (a + k) (le_trans h s.2.2) hbk (by omega) z, map_zero, mul_zero]
      · rw [dif_neg h, zero_smul, smul_zero, map_zero]
        by_cases hp : a ≤ p₁.1 ∧ p₁.1 ≤ a + k
        · rw [dif_pos hp, A.2 _ _ (by simp only [rIdx, Fin.lt_def]; omega), zero_mul]
        · rw [dif_neg hp]
    rw [sum_congr rfl fun p₁ _ => hsplit p₁, ← sum_subset (subset_univ
        (univ.filter fun p : Fin n => a ≤ p.1 ∧ p.1 ≤ a + k))
        fun p _ hp => dif_neg fun h => hp (mem_filter.mpr ⟨mem_univ _, h⟩)]
    exact sum_bij (fun p hpf => ⟨p, (mem_filter.mp hpf).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun t _ => ⟨t.1, mem_filter.mpr ⟨mem_univ _, t.2⟩, rfl⟩)
      (fun p hpf => dif_pos (mem_filter.mp hpf).2)
  · intro p₂ _ hne; rw [smul_sum, map_sum]
    refine sum_eq_zero fun p₁ _ => ?_
    by_cases h : p₁.1 ≤ p₂.1
    · rw [dif_pos h, ← mul_smul, ← mul_assoc, nak_algMap_comm, mul_assoc,
        nakPath_mul_nakPath_ne h s.2.2 p₂.2 hbk (fun he => hne (Fin.ext he)),
        mul_zero, zero_smul, map_zero]
    · rw [dif_neg h, zero_smul, smul_zero, map_zero]
  · intro hs; exact absurd (mem_univ s.1) hs

private lemma nak_build_retract {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hkillN : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < n), k + 1 ≤ v - u →
      ∀ x : N, nPath (K := K) (l := l) u v huv hv • x = 0)
    (hbk : a + k < n) (hkl : a + k - a < l) (φ : N →+ K) (hφ_smul : ∀ (c : K) (z : N),
      φ (algebraMap K (Nak K n l) c • z) = c * φ z) :
    ∃ π : N →ₗ[Nak K n l] IMod K n l ⟨a, a + k, le_add_right a k, hbk, hkl⟩,
      ∀ (z : N) (s : IntIdx n a (a + k)),
        π z s = φ (nPath (K := K) (l := l) s.1.1 (a + k) s.2.2 hbk • z) := by
  let I : IPar n l := ⟨a, a + k, le_add_right a k, hbk, hkl⟩
  refine ⟨{
    toFun := fun z s => φ (nPath (K := K) (l := l) s.1.1 (a + k) s.2.2 hbk • z)
    map_add' := fun z₁ z₂ => funext fun s => by
      change φ (nPath s.1.1 (a + k) s.2.2 hbk • (z₁ + z₂)) =
        φ (nPath s.1.1 (a + k) s.2.2 hbk • z₁) + φ (nPath s.1.1 (a + k) s.2.2 hbk • z₂)
      rw [smul_add, map_add]
    map_smul' := fun r z => funext fun s => by
      have hM : r = nMk (nakElem_decomp r).choose := (nakElem_decomp r).choose_spec.1
      have hr := nak_retract_smul hkillN hbk φ hφ_smul r z s
      conv_rhs => rw [hM]
      exact hr }, fun _ _ => rfl⟩

private lemma algMap_smul_comm {K R N : Type u} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup N] [Module R N] (c d : K) (x : N) :
    algebraMap K R c • (algebraMap K R d • x) = algebraMap K R d • (algebraMap K R c • x) := by
  rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]

private lemma nak_section_step {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hkillN : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < n), k + 1 ≤ v - u →
      ∀ x : N, nPath (K := K) (l := l) u v huv hv • x = 0)
    (M : UT K n) (x₀ : N) (t : IntIdx n a (a + k)) (q : Fin n) :
    (if h : t.1.1 ≤ q.1 then
      algebraMap K (Nak K n l) (M.1 (rIdx q.1 q.2) (rIdx t.1.1 t.1.2)) * nPath t.1.1 q.1 h q.2
    else 0) • (nPath (K := K) (l := l) a t.1.1 t.2.1 t.1.2 • x₀) =
    if hq' : a ≤ q.1 ∧ q.1 ≤ a + k then
      algebraMap K (Nak K n l) (M.1 (rIdx q.1 q.2) (rIdx t.1.1 t.1.2)) •
        (nPath (K := K) (l := l) a q.1 hq'.1 q.2 • x₀)
    else 0 := by
  by_cases h : t.1.1 ≤ q.1
  · rw [dif_pos h, mul_smul]
    have hp : nPath (K := K) (l := l) t.1.1 q.1 h q.2 •
        (nPath (K := K) (l := l) a t.1.1 t.2.1 t.1.2 • x₀) =
        nPath (K := K) (l := l) a q.1 (le_trans t.2.1 h) q.2 • x₀ := by
      rw [← mul_smul, nakPath_mul_nakPath t.2.1 h q.2]
    rw [hp]
    by_cases hqb : q.1 ≤ a + k
    · rw [dif_pos ⟨le_trans t.2.1 h, hqb⟩]
    · rw [dif_neg (fun hq' => hqb hq'.2),
        hkillN a q.1 (le_trans t.2.1 h) q.2 (by omega) x₀, smul_zero]
  · rw [dif_neg h, zero_smul]
    by_cases hq' : a ≤ q.1 ∧ q.1 ≤ a + k
    · rw [dif_pos hq', M.2 _ _ (by simp only [rIdx, Fin.lt_def]; omega), map_zero, zero_smul]
    · rw [dif_neg hq']

private lemma nak_section_ne {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (M : UT K n) (x₀ : N) (t : IntIdx n a (a + k)) (p₁ q : Fin n) (hne : p₁ ≠ t.1) :
    (if h : p₁.1 ≤ q.1 then
      algebraMap K (Nak K n l) (M.1 (rIdx q.1 q.2) (rIdx p₁.1 p₁.2)) * nPath p₁.1 q.1 h q.2
    else 0) • (nPath (K := K) (l := l) a t.1.1 t.2.1 t.1.2 • x₀) = 0 := by
  by_cases h : p₁.1 ≤ q.1
  · rw [dif_pos h, mul_smul]
    have hz : nPath (K := K) (l := l) p₁.1 q.1 h q.2 •
        (nPath (K := K) (l := l) a t.1.1 t.2.1 t.1.2 • x₀) = 0 := by
      rw [← mul_smul, nakPath_mul_nakPath_ne t.2.1 h t.1.2 q.2 (fun hv => hne (Fin.ext hv.symm)),
        zero_smul]
    rw [hz, smul_zero]
  · rw [dif_neg h, zero_smul]

private lemma nak_section_smul {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hkillN : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < n), k + 1 ≤ v - u →
      ∀ x : N, nPath (K := K) (l := l) u v huv hv • x = 0)
    (hbk : a + k < n) (hkl : a + k - a < l) (x₀ : N) (r : Nak K n l)
    (v : IMod K n l ⟨a, a + k, le_add_right a k, hbk, hkl⟩) :
    (∑ s : IntIdx n a (a + k), algebraMap K (Nak K n l) ((r • v) s) •
        (nPath (K := K) (l := l) a s.1.1 s.2.1 s.1.2 • x₀)) =
    r • ∑ s : IntIdx n a (a + k), algebraMap K (Nak K n l) (v s) •
        (nPath (K := K) (l := l) a s.1.1 s.2.1 s.1.2 • x₀) := by
  let B := Nak K n l
  let M := (nakElem_decomp r).choose
  have hMr : r = nMk M := (nakElem_decomp r).choose_spec.1
  have hdec : r = _ := (nakElem_decomp r).choose_spec.2
  have hval : ∀ s : IntIdx n a (a + k), (r • v) s =
      ∑ t : IntIdx n a (a + k), M.1 (rIdx s.1.1 s.1.2) (rIdx t.1.1 t.1.2) * v t := fun s => by
    conv_lhs => rw [hMr]
    rfl
  simp_rw [hval, map_sum, sum_smul, map_mul, mul_smul]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun x _ => algMap_smul_comm _ (v t) _,
    ← mul_smul, nak_algMap_comm, mul_smul, ← smul_sum]
  congr 1
  rw [nakDecomp_smul hdec _, sum_eq_single t.1]
  · rw [sum_congr rfl fun q _ => nak_section_step hkillN M x₀ t q, ← sum_subset (subset_univ
        (univ.filter fun q : Fin n => a ≤ q.1 ∧ q.1 ≤ a + k))
        fun q _ hqf => dif_neg fun h => hqf (mem_filter.mpr ⟨mem_univ _, h⟩)]
    exact sum_bij (fun (s : IntIdx n a (a + k)) _ => s.1)
      (fun s _ => mem_filter.mpr ⟨mem_univ _, s.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hqf => ⟨⟨q, (mem_filter.mp hqf).2⟩, mem_univ _, rfl⟩)
      (fun s _ => by rw [dif_pos s.2])
  · exact fun p₁ _ hne => sum_eq_zero fun q _ => nak_section_ne M x₀ t p₁ q hne
  · intro h; exact absurd (mem_univ t.1) h

private lemma finrank_prod_of_equiv {K R A C N : Type u} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup A] [Module K A] [Module R A] [IsScalarTower K R A]
    [AddCommGroup C] [Module K C] [Module R C] [IsScalarTower K R C]
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N] [Finite K N]
    (e : (A × C) ≃ₗ[R] N) :
    Finite K C ∧ finrank K A + finrank K C = finrank K N := by
  let eK := e.restrictScalars K
  have _ : Finite K A := Module.Finite.of_surjective
    ((fst K A C).comp eK.symm.toLinearMap) fun a => ⟨eK (a, 0), by simp⟩
  have hC : Finite K C := Module.Finite.of_surjective
    ((snd K A C).comp eK.symm.toLinearMap) fun c => ⟨eK (0, c), by simp⟩
  exact ⟨hC, by rw [← Module.finrank_prod]; exact LinearEquiv.finrank_eq eK⟩

private def piConsSplitEquiv {R N : Type u} [Ring R] [AddCommGroup N] [Module R N]
    {α : Type} (F : α → Type u) [∀ x, AddCommGroup (F x)] [∀ x, Module R (F x)]
    (I : α) {m : ℕ} (f' : Fin m → α) {C : Type u} [AddCommGroup C] [Module R C]
    (e' : ((j : Fin m) → F (f' j)) ≃ₗ[R] C) (eS : (F I × C) ≃ₗ[R] N) :
    ((i : Fin (m + 1)) → F (Fin.cons (α := fun _ => α) I f' i)) ≃ₗ[R] N :=
  ({ toFun := fun g => (g 0, fun j => g j.succ)
     invFun := fun p => Fin.cons p.1 p.2
     left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    ((i : Fin (m + 1)) → F (Fin.cons (α := fun _ => α) I f' i)) ≃ₗ[R]
      (F I × ((j : Fin m) → F (f' j)))).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl R (F I)) e').trans eS)

private lemma exists_functional_eq_one {K N : Type u} [Field K] [AddCommGroup N] [Module K N]
    {y₀ : N} (hy₀ : y₀ ≠ 0) : ∃ φ : N →ₗ[K] K, φ y₀ = 1 := by
  let bN := Module.Basis.ofVectorSpace K N
  have hne : bN.repr y₀ ≠ 0 := fun h => hy₀ (bN.repr.injective (h.trans (map_zero bN.repr).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, bN.repr y₀ i₀ ≠ 0 := by
    by_contra hall; exact hne (Finsupp.ext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
  exact ⟨{ toFun := fun z => (bN.repr y₀ i₀)⁻¹ * bN.repr z i₀
           map_add' := fun _ _ => by simp [mul_add]
           map_smul' := fun c z => by
             simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
             ring }, inv_mul_cancel₀ hi₀⟩

private lemma nak_build_split {K : Type u} [Field K] {n l a k : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hkillN : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < n), k + 1 ≤ v - u →
      ∀ x : N, nPath (K := K) (l := l) u v huv hv • x = 0)
    (hbk : a + k < n) (hkl : a + k - a < l) (x₀ : N) (φ : N →+ K) (hφ_smul : ∀ (c : K) (z : N),
      φ (algebraMap K (Nak K n l) c • z) = c * φ z)
    (hφ : φ (nPath (K := K) (l := l) a (a + k) (le_add_right a k) hbk • x₀) = 1) :
    ∃ (π : N →ₗ[Nak K n l] IMod K n l ⟨a, a + k, le_add_right a k, hbk, hkl⟩)
      (σ : IMod K n l ⟨a, a + k, le_add_right a k, hbk, hkl⟩ →ₗ[Nak K n l] N),
      π.comp σ = LinearMap.id := by
  let I : IPar n l := ⟨a, a + k, le_add_right a k, hbk, hkl⟩
  obtain ⟨π, hπ_app⟩ := nak_build_retract hkillN hbk hkl φ hφ_smul
  let σ : IMod K n l I →ₗ[Nak K n l] N :=
    { toFun := fun v => ∑ s : IntIdx n a (a + k),
        algebraMap K (Nak K n l) (v s) • (nPath (K := K) (l := l) a s.1.1 s.2.1 s.1.2 • x₀)
      map_add' := fun v₁ v₂ => by
        change (∑ s : IntIdx n a (a + k), algebraMap K _ (v₁ s + v₂ s) • _) = _
        simp only [map_add, add_smul, sum_add_distrib]
      map_smul' := nak_section_smul hkillN hbk hkl x₀ }
  have ha_lt : a < n := lt_of_le_of_lt I.hab hbk
  let sa : IntIdx n a (a + k) := ⟨⟨a, ha_lt⟩, ⟨le_rfl, I.hab⟩⟩
  have hπσ_v₀ : π (σ (imodBasis I a le_rfl I.hab)) sa = 1 := by
    rw [hπ_app]
    have hsum : σ (imodBasis I a le_rfl I.hab) =
        nPath (K := K) (l := l) a a le_rfl ha_lt • x₀ := by
      change (∑ s : IntIdx n a (a + k), _) = _
      rw [sum_eq_single sa]
      · change algebraMap K _ (if a = a then (1 : K) else 0) • _ = _
        rw [if_pos rfl, map_one, one_smul]
      · intro s _ hne
        have hsa : s.1.1 ≠ a := fun h => hne (Subtype.ext (Fin.ext h))
        change algebraMap K _ (if s.1.1 = a then (1 : K) else 0) • _ = 0
        rw [if_neg hsa, map_zero, zero_smul]
      · intro h; exact absurd (mem_univ sa) h
    rw [hsum, ← mul_smul, nakPath_mul_nakPath le_rfl I.hab hbk]; exact hφ
  refine ⟨π, σ, ?_⟩
  have hend := imod_hom_eq I I (π.comp σ); rw [dif_pos ⟨le_rfl, I.hab, le_rfl⟩] at hend
  obtain ⟨c, hc⟩ := hend
  have hc1 : c = 1 := by
    have h1 := congrFun (hc (imodBasis I a le_rfl I.hab)) sa
    rw [LinearMap.comp_apply, hπσ_v₀] at h1
    change (1 : K) = c * (if _ : a ≤ a then if a = a then (1 : K) else 0 else 0) at h1
    rw [dif_pos le_rfl, if_pos rfl, mul_one] at h1; exact h1.symm
  exact LinearMap.ext fun v => funext fun s => by
    have h1 := congrFun (hc v) s; rw [hc1, one_smul] at h1; exact h1.trans (dif_pos s.2.1)

private def linearEquivOfRetract {R : Type u} [Ring R] {A N : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup N] [Module R N]
    (π : N →ₗ[R] A) (σ : A →ₗ[R] N) (hπσ : π.comp σ = LinearMap.id) :
    (A × ker π) ≃ₗ[R] N :=
  have hps : ∀ a : A, π (σ a) = a := fun a => congr_fun hπσ a
  { toFun := fun p => σ p.1 + p.2.1
    invFun := fun z => (π z, ⟨z - σ (π z), by
      change π (z - σ (π z)) = 0; rw [π.map_sub, hps (π z), sub_self]⟩)
    left_inv := fun p => Prod.ext
      (by change π (σ p.1 + p.2.1) = p.1; rw [π.map_add, hps p.1, p.2.2, add_zero])
      (Subtype.ext (by
        change (σ p.1 + p.2.1) - σ (π (σ p.1 + p.2.1)) = p.2.1
        rw [π.map_add, hps p.1, p.2.2, add_zero, add_sub_cancel_left]))
    right_inv := fun z => add_sub_cancel (σ (π z)) z
    map_add' := fun p q => by
      change σ (p.1 + q.1) + (p.2.1 + q.2.1) = (σ p.1 + p.2.1) + (σ q.1 + q.2.1)
      rw [σ.map_add, add_add_add_comm]
    map_smul' := fun r p => by
      change σ (r • p.1) + r • p.2.1 = r • (σ p.1 + p.2.1)
      rw [σ.map_smul, smul_add] }

private lemma nak_module_decomp (K : Type u) [Field K] (n l : ℕ) (hl : 1 ≤ l) :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module (Nak K n l) M],
      (∀ (a b : ℕ) (hab : a ≤ b) (hb : b < n), d ≤ b - a →
        ∀ x : M, nPath (K := K) (l := l) a b hab hb • x = 0) →
      d ≤ l →
      Finite (Nak K n l) M →
      ∃ (m : ℕ) (f : Fin m → IPar n l),
        Nonempty (((i : Fin m) → IMod K n l (f i)) ≃ₗ[Nak K n l] M) := by
  intro d
  induction d with
  | zero =>
    intro M _ _ hkill _ _
    have hsub : Subsingleton M := Subsingleton.intro fun x y => by
      have hz : ∀ z : M, z = 0 := fun z => by
        rw [← one_smul (Nak K n l) z, ← sum_nakIdem, sum_smul]
        exact sum_eq_zero fun a _ => hkill a.1 a.1 le_rfl a.2 (Nat.zero_le _) z
      rw [hz x, hz y]
    refine ⟨0, Fin.elim0, ⟨{
      toFun := fun _ => 0
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun g => funext fun i => Fin.elim0 i
      right_inv := fun x => Subsingleton.elim 0 x
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm }⟩⟩
  | succ k ih =>
    intro M _ _ hkill hkl hfin
    let _ : Module K M := compHom M (algebraMap K (Nak K n l))
    have _ : IsScalarTower K (Nak K n l) M :=
      ⟨fun c r x => by
        rw [Algebra.smul_def, mul_smul]
        rfl⟩
    have _ : Finite K (Nak K n l) := by
      have e := regularDecomp (n := n) (l := l) K hl
      let eK : Nak K n l ≃ₗ[K]
          ((a : Fin n) → IMod K n l (projParam hl a.1 a.2)) :=
        { toFun := e.toFun
          invFun := e.invFun
          left_inv := e.left_inv
          right_inv := e.right_inv
          map_add' := e.map_add'
          map_smul' := linearMap_nak_to_K e.toLinearMap }
      exact Module.Finite.equiv eK.symm
    have _ : Finite K M := Module.Finite.trans (Nak K n l) M
    suffices hstep : ∀ (dim : ℕ) (N : Type u) [AddCommGroup N]
        [Module (Nak K n l) N] [Module K N]
        [IsScalarTower K (Nak K n l) N] [Finite K N],
        finrank K N = dim →
        Finite (Nak K n l) N →
        (∀ (a b : ℕ) (hab : a ≤ b) (hb : b < n), k + 1 ≤ b - a →
          ∀ x : N, nPath (K := K) (l := l) a b hab hb • x = 0) →
        ∃ (m : ℕ) (f : Fin m → IPar n l),
          Nonempty (((i : Fin m) → IMod K n l (f i)) ≃ₗ[Nak K n l] N) from
      hstep (finrank K M) M rfl hfin hkill
    intro dim
    induction dim using Nat.strong_induction_on with
    | h dim ih_dim =>
      intro N _ _ _ _ _ hdim hfinN hkillN
      by_cases hex : ∃ (a : ℕ) (hbk : a + k < n) (x : N),
          nPath (K := K) (l := l) a (a + k) (le_add_right a k) hbk • x ≠ 0
      · obtain ⟨a, hbk, x₀, hx₀⟩ := hex
        let I : IPar n l := ⟨a, a + k, le_add_right a k, hbk, by omega⟩
        let y₀ : N := nPath (K := K) (l := l) a (a + k) (le_add_right a k) hbk • x₀
        obtain ⟨φ, hφ⟩ := exists_functional_eq_one (K := K) hx₀
        obtain ⟨π, σ, hπσ_id⟩ := nak_build_split hkillN hbk I.hlen x₀ φ.toAddMonoidHom
          (fun c z => by rw [algebraMap_smul]; exact (φ.map_smul c z).trans (smul_eq_mul _ _)) hφ
        let Ksub := ker π
        let splitEquiv : (IMod K n l I × Ksub) ≃ₗ[Nak K n l] N :=
          linearEquivOfRetract π σ hπσ_id
        have hpos : 0 < finrank K (IMod K n l I) :=
          Module.finrank_pos_iff.mpr (imod_nontrivial K I)
        obtain ⟨hfinK_K, heq⟩ := finrank_prod_of_equiv (K := K) splitEquiv
        have hdimK : finrank K Ksub < dim := by omega
        have hfinK : Finite (Nak K n l) Ksub :=
          Module.Finite.of_surjective
            ((snd _ (IMod K n l I) Ksub).comp splitEquiv.symm.toLinearMap)
            (fun y => ⟨splitEquiv (0, y), by
              change (splitEquiv.symm (splitEquiv (0, y))).2 = y
              rw [splitEquiv.symm_apply_apply]⟩)
        have hkillK : ∀ (a' b' : ℕ) (hab' : a' ≤ b') (hb' : b' < n), k + 1 ≤ b' - a' →
            ∀ y : Ksub, nPath (K := K) (l := l) a' b' hab' hb' • y = 0 :=
          fun a' b' hab' hb' hlen' y => Subtype.ext (hkillN a' b' hab' hb' hlen' y.1)
        obtain ⟨m', f', ⟨e'⟩⟩ :=
          ih_dim (finrank K Ksub) hdimK Ksub rfl hfinK hkillK
        exact ⟨m' + 1, Fin.cons I f', ⟨piConsSplitEquiv (IMod K n l) I f' e' splitEquiv⟩⟩
      · apply ih N _ (by omega) hfinN
        intro a b hab hb hklen z
        rcases eq_or_lt_of_le hklen with heq | hlt
        · have hba : b = a + k := by omega
          subst hba
          by_contra hnz
          exact hex ⟨a, hb, z, hnz⟩
        · exact hkillN a b hab hb (by omega) z

private lemma exists_interval_decomp (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (M : Type u) [AddCommGroup M] [Module (Nak K n l) M] [Finite (Nak K n l) M] :
    ∃ (m : ℕ) (f : Fin m → IPar n l),
      Nonempty (((i : Fin m) → IMod K n l (f i)) ≃ₗ[Nak K n l] M) :=
  nak_module_decomp K n l hl l M
    (fun a b hab hb hlen x => by rw [nakPath_eq_zero_of_ge hab hb hlen, zero_smul])
    le_rfl inferInstance

private noncomputable def pathRank (K : Type u) [Field K] {n l : ℕ}
    (M : Type u) [AddCommGroup M] [Module (Nak K n l) M] (a b : ℕ) : ℕ :=
  if h : a ≤ b ∧ b < n then
    let _ : Module K M := compHom M (algebraMap K (Nak K n l))
    let pMap : M →ₗ[K] M :=
      { toFun := fun x => nPath (K := K) (l := l) a b h.1 h.2 • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    finrank K (LinearMap.range pMap)
  else 0

private lemma pathRank_congr {K : Type u} [Field K] {n l : ℕ}
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (Nak K n l) M] [Module (Nak K n l) N] (e : M ≃ₗ[Nak K n l] N) (a b : ℕ) :
    pathRank (n := n) (l := l) K M a b = pathRank (n := n) (l := l) K N a b := by
  simp only [pathRank]
  by_cases h : a ≤ b ∧ b < n
  · rw [dif_pos h, dif_pos h]
    let _ : Module K M := compHom M (algebraMap K (Nak K n l))
    let _ : Module K N := compHom N (algebraMap K (Nak K n l))
    let pM : M →ₗ[K] M :=
      { toFun := fun x => nPath (K := K) (l := l) a b h.1 h.2 • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    let pN : N →ₗ[K] N :=
      { toFun := fun x => nPath (K := K) (l := l) a b h.1 h.2 • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    let eRange : LinearMap.range pM ≃ₗ[K] LinearMap.range pN :=
      { toFun := fun y => ⟨e y.1, by
          obtain ⟨x, hx⟩ := y.2
          exact ⟨e x, by rw [← hx]; exact (e.map_smul _ x).symm⟩⟩
        invFun := fun z => ⟨e.symm z.1, by
          obtain ⟨x, hx⟩ := z.2
          exact ⟨e.symm x, by rw [← hx]; exact (e.symm.map_smul _ x).symm⟩⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
        map_add' := fun y₁ y₂ => Subtype.ext (e.map_add y₁.1 y₂.1)
        map_smul' := fun c y => Subtype.ext (e.map_smul (algebraMap K _ c) y.1) }
    exact LinearEquiv.finrank_eq eRange
  · rw [dif_neg h, dif_neg h]

private lemma pathRank_imod (K : Type u) [Field K] {n l : ℕ} (I : IPar n l)
    (a b : ℕ) :
    pathRank (n := n) (l := l) K (IMod K n l I) a b =
      if I.a ≤ a ∧ a ≤ b ∧ b ≤ I.b then 1 else 0 := by
  simp only [pathRank]
  by_cases h : a ≤ b ∧ b < n
  · rw [dif_pos h]
    let instKI : Module K (IMod K n l I) :=
      compHom (IMod K n l I) (algebraMap K (Nak K n l))
    let pMap : IMod K n l I →ₗ[K] IMod K n l I :=
      { toFun := fun v => nPath (K := K) (l := l) a b h.1 h.2 • v
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    change finrank K (LinearMap.range pMap) = _
    by_cases hI : I.a ≤ a ∧ a ≤ b ∧ b ≤ I.b
    · rw [if_pos hI]; have haI : I.a ≤ a ∧ a ≤ I.b := ⟨hI.1, le_trans hI.2.1 hI.2.2⟩
      let vb : IMod K n l I := imodBasis (K := K) I b (le_trans hI.1 hI.2.1) hI.2.2
      have hsc : ∀ (c : K) (w : IMod K n l I) (s : IntIdx n I.a I.b),
          (c • w) s = c * w s := fun c w s =>
        congrFun (imod_scalar_smul (K := K) (l := l) c w) s
      have hform : ∀ v, pMap v = v ⟨⟨a, by omega⟩, haI⟩ • vb := fun v => by
        funext s
        rw [hsc]
        change (nPath (K := K) (l := l) a b h.1 h.2 • v) s =
          v ⟨⟨a, by omega⟩, haI⟩ * (if s.1.1 = b then 1 else 0)
        rw [nakPath_smul_imod]
        by_cases hsb : s.1.1 = b
        · simp [hsb, haI]
        · simp [hsb]
      let eK : K ≃ₗ[K] LinearMap.range pMap :=
        { toFun := fun c => ⟨c • vb, ⟨c • imodBasis (K := K) I a haI.1 haI.2, by
            rw [hform]; refine congrArg (· • vb) ?_
            rw [hsc]
            change c * (if a = a then (1 : K) else 0) = c
            rw [if_pos rfl, mul_one]⟩⟩
          invFun := fun y => y.1 ⟨⟨b, h.2⟩, ⟨le_trans hI.1 hI.2.1, hI.2.2⟩⟩
          left_inv := fun c => by
            dsimp only; rw [hsc]
            change c * (if b = b then (1 : K) else 0) = c
            simp
          right_inv := fun y => Subtype.ext (by
            obtain ⟨v, hv⟩ := y.2; change y.1 ⟨⟨b, h.2⟩, ⟨le_trans hI.1 hI.2.1, hI.2.2⟩⟩ • vb = y.1
            rw [← hv, hform]
            refine congrArg (· • vb) ?_
            rw [hsc]
            change v ⟨⟨a, by omega⟩, haI⟩ * (if b = b then (1 : K) else 0) = _
            simp)
          map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ vb)
          map_smul' := fun c₁ c₂ => Subtype.ext (mul_smul c₁ c₂ vb) }
      have hfk1 : finrank K K = 1 := by
        rw [Module.finrank_eq_card_basis (Module.Basis.singleton Unit K), Fintype.card_unit]
      rw [← LinearEquiv.finrank_eq eK, hfk1]
    · rw [if_neg hI]
      have hsub : Subsingleton (LinearMap.range pMap) := by
        have hzero : ∀ y : LinearMap.range pMap, y.1 = 0 := by
          rintro ⟨_, v, rfl⟩
          funext s
          change (nPath (K := K) (l := l) a b h.1 h.2 • v) s = 0; rw [nakPath_smul_imod]
          by_cases hsb : s.1.1 = b
          · rw [if_pos hsb]
            exact dif_neg fun ha => hI ⟨ha.1, h.1, hsb ▸ s.2.2⟩
          · rw [if_neg hsb]
        exact ⟨fun x y => Subtype.ext ((hzero x).trans (hzero y).symm)⟩
      exact Module.finrank_zero_of_subsingleton
  · rw [dif_neg h, if_neg]
    rintro ⟨_, hab, hbi⟩
    exact h ⟨hab, lt_of_le_of_lt hbi I.hb⟩

private lemma pathRank_prod (K : Type u) [Field K] {n l : ℕ}
    (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module (Nak K n l) M] [Module (Nak K n l) N]
    (hM : let _ : Module K M := compHom M (algebraMap K (Nak K n l))
          Finite K M)
    (hN : let _ : Module K N := compHom N (algebraMap K (Nak K n l))
          Finite K N)
    (a b : ℕ) :
    pathRank (n := n) (l := l) K (M × N) a b =
      pathRank (n := n) (l := l) K M a b + pathRank (n := n) (l := l) K N a b := by
  simp only [pathRank]
  by_cases h : a ≤ b ∧ b < n
  · rw [dif_pos h, dif_pos h, dif_pos h]
    let _ : Module K M := compHom M (algebraMap K (Nak K n l))
    let _ : Module K N := compHom N (algebraMap K (Nak K n l))
    let _ : Module K (M × N) := compHom (M × N) (algebraMap K (Nak K n l))
    have _ : Finite K M := hM; have _ : Finite K N := hN
    let pM : M →ₗ[K] M :=
      { toFun := fun v => nPath (K := K) (l := l) a b h.1 h.2 • v
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    let pN : N →ₗ[K] N :=
      { toFun := fun v => nPath (K := K) (l := l) a b h.1 h.2 • v
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    let pMN : (M × N) →ₗ[K] (M × N) :=
      { toFun := fun v => nPath (K := K) (l := l) a b h.1 h.2 • v
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change nPath (K := K) (l := l) a b h.1 h.2 • (algebraMap K (Nak K n l) c • x) =
            algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a b h.1 h.2 • x)
          rw [← mul_smul, ← mul_smul, Algebra.commutes c] }
    let pr : LinearMap.range pMN →ₗ[K] LinearMap.range pN :=
      { toFun := fun y => ⟨y.1.2, ⟨y.2.choose.2, congrArg Prod.snd y.2.choose_spec⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective pr := fun ⟨w, v, hv⟩ =>
      ⟨⟨(0, w), (0, v), Prod.ext (smul_zero _) hv⟩, rfl⟩
    let eKer : LinearMap.range pM ≃ₗ[K] ker pr :=
      { toFun := fun y =>
          ⟨⟨(y.1, 0), (y.2.choose, 0), Prod.ext y.2.choose_spec (smul_zero _)⟩, rfl⟩
        invFun := fun g => ⟨g.1.1.1, ⟨g.1.2.choose.1, congrArg Prod.fst g.1.2.choose_spec⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun g => Subtype.ext (Subtype.ext (Prod.ext rfl
          (congrArg Subtype.val g.2).symm))
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
        map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm)) }
    have _ : Finite K (M × N) := inferInstance
    have _ : Finite K (LinearMap.range pM) := inferInstance
    have _ : Finite K (LinearMap.range pN) := inferInstance
    have _ : Finite K (LinearMap.range pMN) := inferInstance
    have hrk := (LinearMap.finrank_range_add_finrank_ker pr).symm
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)),
      ← LinearEquiv.finrank_eq eKer, add_comm] at hrk
    exact hrk
  · simp [h]

private lemma pathRank_pi (K : Type u) [Field K] {n l m : ℕ} (f : Fin m → IPar n l)
    (a b : ℕ) :
    pathRank (n := n) (l := l) K ((i : Fin m) → IMod K n l (f i)) a b =
      ∑ i : Fin m, pathRank (n := n) (l := l) K (IMod K n l (f i)) a b := by
  have hfin : ∀ {d : ℕ} (g : Fin d → IPar n l),
      let _ : Module K ((i : Fin d) → IMod K n l (g i)) :=
        compHom _ (algebraMap K (Nak K n l))
      Finite K ((i : Fin d) → IMod K n l (g i)) := fun {d} g => by
    let P := (i : Fin d) → IMod K n l (g i)
    let inst1 : Module K P := inferInstance
    let inst2 : Module K P := compHom P (algebraMap K (Nak K n l))
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top K P _ _ inst1 inferInstance
    exact @Module.Finite.of_fg_top K P _ _ inst2 ⟨s, by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ @Submodule.span K P _ _ inst1 s := hs ▸ @mem_top K P _ _ inst1 x
    exact @Submodule.span_induction K P _ _ inst1 (s : Set P)
      (fun z _ => z ∈ @Submodule.span K P _ _ inst2 (s : Set P))
      (fun y hy => @Submodule.subset_span K P _ _ inst2 _ _ hy)
      (@Submodule.zero_mem K P _ _ inst2 _)
      (fun _ _ _ _ h1 h2 => @Submodule.add_mem K P _ _ inst2 _ _ _ h1 h2)
      (fun c y _ hy => by
        have heq : @SMul.smul K P inst2.toSMul c y = @SMul.smul K P inst1.toSMul c y :=
          funext fun i => imod_scalar_smul (K := K) (l := l) c (y i)
        have hm := (@Submodule.span K P _ _ inst2 (s : Set P)).smul_mem c hy
        change @SMul.smul K P inst2.toSMul c y ∈ _ at hm; rwa [heq] at hm) x hx⟩
  have hfin1 : ∀ I : IPar n l,
      let _ : Module K (IMod K n l I) :=
        compHom _ (algebraMap K (Nak K n l))
      Finite K (IMod K n l I) := fun I => by
    let M := IMod K n l I
    let inst1 : Module K M := inferInstance
    let inst2 : Module K M := compHom M (algebraMap K (Nak K n l))
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top K M _ _ inst1 inferInstance
    exact @Module.Finite.of_fg_top K M _ _ inst2 ⟨s, by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ @Submodule.span K M _ _ inst1 s := hs ▸ @mem_top K M _ _ inst1 x
    exact @Submodule.span_induction K M _ _ inst1 (s : Set M)
      (fun z _ => z ∈ @Submodule.span K M _ _ inst2 (s : Set M))
      (fun y hy => @Submodule.subset_span K M _ _ inst2 _ _ hy)
      (@Submodule.zero_mem K M _ _ inst2 _)
      (fun _ _ _ _ h1 h2 => @Submodule.add_mem K M _ _ inst2 _ _ _ h1 h2)
      (fun c y _ hy => by
        have heq : @SMul.smul K M inst2.toSMul c y = @SMul.smul K M inst1.toSMul c y :=
          imod_scalar_smul (K := K) (l := l) c y
        have hm := (@Submodule.span K M _ _ inst2 (s : Set M)).smul_mem c hy
        change @SMul.smul K M inst2.toSMul c y ∈ _ at hm; rwa [heq] at hm) x hx⟩
  induction m with
  | zero =>
    simp only [pathRank, univ_eq_empty, sum_empty]
    split_ifs
    · let _ : Module K ((i : Fin 0) → IMod K n l (f i)) :=
        compHom _ (algebraMap K (Nak K n l))
      exact Module.finrank_zero_of_subsingleton
    · rfl
  | succ d ih =>
    let e : ((i : Fin (d + 1)) → IMod K n l (f i)) ≃ₗ[Nak K n l]
        (IMod K n l (f 0) × ((i : Fin d) → IMod K n l (f i.succ))) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [pathRank_congr e, pathRank_prod K _ _ (hfin1 (f 0)) (hfin (fun i => f i.succ)),
      ih (fun i => f i.succ), Fin.sum_univ_succ]

private lemma card_eq_of_pi_iso {K : Type u} [Field K] {n l m₁ m₂ : ℕ}
    {f₁ : Fin m₁ → IPar n l} {f₂ : Fin m₂ → IPar n l}
    (e : ((i : Fin m₁) → IMod K n l (f₁ i)) ≃ₗ[Nak K n l]
      ((j : Fin m₂) → IMod K n l (f₂ j)))
    (I : IPar n l) :
    (univ.filter fun i : Fin m₁ => f₁ i = I).card =
      (univ.filter fun j : Fin m₂ => f₂ j = I).card := by
  have rk_formula : ∀ {m : ℕ} (f : Fin m → IPar n l),
      ((univ.filter fun i : Fin m => f i = I).card : ℤ) =
        (pathRank (n := n) (l := l) K ((i : Fin m) → IMod K n l (f i)) I.a I.b : ℤ) -
        (if I.a = 0 then 0
          else (pathRank (n := n) (l := l) K ((i : Fin m) → IMod K n l (f i)) (I.a - 1) I.b : ℤ)) -
        (pathRank (n := n) (l := l) K ((i : Fin m) → IMod K n l (f i)) I.a (I.b + 1) : ℤ) +
        (if I.a = 0 then 0
          else (pathRank (n := n) (l := l) K ((i : Fin m) → IMod K n l (f i)) (I.a - 1) (I.b +
            1) : ℤ)) := by
    intro m f
    have hcard : ((univ.filter fun i : Fin m => f i = I).card : ℤ) =
        ∑ i : Fin m, if f i = I then (1 : ℤ) else 0 := by
      simp [sum_boole]
    rw [hcard]
    by_cases ha0 : I.a = 0
    · simp only [if_pos ha0, sub_zero, add_zero, pathRank_pi, pathRank_imod, Nat.cast_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h2 : I.a ≤ I.b := I.hab; have h3 : I.a ≤ I.b + 1 := Nat.le_succ_of_le I.hab
      by_cases hfi : f i = I
      · subst hfi; simp [h2, h3]
      · rw [if_neg hfi]
        by_cases h1 : (f i).a ≤ I.a
        · have hne : (f i).b ≠ I.b := fun hb => hfi (ipar_ext (by omega) hb)
          by_cases hbi : I.b ≤ (f i).b
          · have hbi1 : I.b + 1 ≤ (f i).b := by omega
            simp [h1, h2, h3, hbi, hbi1]
          · have hbi1 : ¬(I.b + 1 ≤ (f i).b) := by omega
            simp [hbi, hbi1]
        · simp [h1]
    · simp only [if_neg ha0, pathRank_pi, pathRank_imod, Nat.cast_sum]
      have hsum : ∀ (A B C D : Fin m → ℤ), (∑ i, A i) - (∑ i, B i) - (∑ i, C i) + (∑ i, D i) =
            ∑ i, (A i - B i - C i + D i) := fun A B C D => by
        simp only [← sum_sub_distrib, ← sum_add_distrib]
      rw [hsum]
      refine sum_congr rfl fun i _ => ?_
      have pA : (f i).a ≤ I.a ↔ (f i).a = I.a ∨ (f i).a ≤ I.a - 1 := by omega
      have pB : I.b ≤ (f i).b ↔ (f i).b = I.b ∨ I.b + 1 ≤ (f i).b := by omega
      have h2 : I.a ≤ I.b := I.hab
      have h2' : I.a - 1 ≤ I.b := by omega
      have h3 : I.a ≤ I.b + 1 := by omega
      have h3' : I.a - 1 ≤ I.b + 1 := by omega
      by_cases ha_eq : (f i).a = I.a
      · have hna : ¬((f i).a ≤ I.a - 1) := by omega
        have ha_le : (f i).a ≤ I.a := le_of_eq ha_eq
        by_cases hb_eq : (f i).b = I.b
        · have hfi : f i = I := ipar_ext ha_eq hb_eq
          have hnb : ¬(I.b + 1 ≤ I.b) := by omega
          have hna' : ¬(I.a ≤ I.a - 1) := by omega
          simp [hfi, hna', hnb, h2, h3]
        · have hfi : f i ≠ I := fun h => hb_eq (congrArg IPar.b h)
          by_cases hb1 : I.b + 1 ≤ (f i).b
          · have hb_le : I.b ≤ (f i).b := by omega
            simp [hfi, ha_le, hna, hb_le, hb1, h2, h3]
          · have hb_nle : ¬(I.b ≤ (f i).b) := by omega
            simp [hfi, hna, hb_nle, hb1]
      · have hfi : f i ≠ I := fun h => ha_eq (congrArg IPar.a h)
        by_cases ha1 : (f i).a ≤ I.a - 1
        · have ha_le : (f i).a ≤ I.a := by omega
          by_cases hb1 : I.b + 1 ≤ (f i).b
          · have hb_le : I.b ≤ (f i).b := by omega
            simp [hfi, ha_le, ha1, hb_le, hb1, h2, h2', h3, h3']
          · by_cases hb_le : I.b ≤ (f i).b
            · simp [hfi, ha_le, ha1, hb_le, hb1, h2, h2']
            · simp [hfi, hb_le, hb1]
        · have ha_nle : ¬((f i).a ≤ I.a) := by omega
          simp [hfi, ha_nle, ha1]
  have heq : ((univ.filter fun i : Fin m₁ => f₁ i = I).card : ℤ) =
      ((univ.filter fun j : Fin m₂ => f₂ j = I).card : ℤ) := by
    rw [rk_formula f₁, rk_formula f₂]; simp only [pathRank_congr e]
  exact Int.ofNat.inj heq

private lemma exists_imod_of_indecomposable {K : Type u} [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (M : Type u) [AddCommGroup M] [Module (Nak K n l) M] [Finite (Nak K n l) M]
    (hind : IsIndecomposableModule (Nak K n l) M) :
    ∃ I : IPar n l, Nonempty (IMod K n l I ≃ₗ[Nak K n l] M) := by
  obtain ⟨m, f, ⟨e⟩⟩ := exists_interval_decomp (n := n) (l := l) K hl M
  rcases m with _ | m
  · exfalso
    have ⟨x, y, hxy⟩ := hind.1; exact hxy (e.symm.injective (Subsingleton.elim _ _))
  · rcases m with _ | m
    · let e0 : IMod K n l (f 0) ≃ₗ[Nak K n l] ((i : Fin 1) → IMod K n l (f i)) :=
        { toFun := fun v i => Eq.rec (motive := fun j _ => IMod K n l (f j)) v (Fin.eq_zero i).symm
          invFun := fun g => g 0
          left_inv := fun _ => rfl
          right_inv := fun _ => funext fun i => by cases Fin.eq_zero i; rfl
          map_add' := fun _ _ => funext fun i => by cases Fin.eq_zero i; rfl
          map_smul' := fun _ _ => funext fun i => by cases Fin.eq_zero i; rfl }
      exact ⟨f 0, ⟨e0.trans e⟩⟩
    · exfalso
      let split : (IMod K n l (f 0) × ((j : Fin (m + 1)) → IMod K n l (f j.succ)))
          ≃ₗ[Nak K n l] ((i : Fin (m + 2)) → IMod K n l (f i)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun g => (g 0, fun j => g j.succ)
          left_inv := fun _ => rfl
          right_inv := fun g => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_smul' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      rcases hind.2 _ _ ⟨split.trans e⟩ with h1 | h2
      · have ⟨x, y, hxy⟩ := imod_nontrivial K (f 0); exact hxy (h1.elim x y)
      · have ⟨x, y, hxy⟩ := imod_nontrivial K (f 1)
        let g₁ : (j : Fin (m + 1)) → IMod K n l (f j.succ) :=
          fun j => if h : j = 0 then h ▸ x else 0
        let g₂ : (j : Fin (m + 1)) → IMod K n l (f j.succ) :=
          fun j => if h : j = 0 then h ▸ y else 0
        have hg := congrFun (h2.elim g₁ g₂) 0; simp only [g₁, g₂, ↓reduceDIte] at hg; exact hxy hg

private def setMod (K : Type u) (n l : ℕ) (S : Finset (IPar n l)) : Type u :=
  (I : S) → IMod K n l I.1

private instance instAddCommGroupSetMod (K : Type u) [Field K] (n l : ℕ)
    (S : Finset (IPar n l)) : AddCommGroup (setMod K n l S) :=
  Pi.addCommGroup

private instance instModuleSetMod (K : Type u) [Field K] (n l : ℕ)
    (S : Finset (IPar n l)) : Module (Nak K n l) (setMod K n l S) :=
  Pi.module _ _ _

private lemma setMod_iso_pi_fin (K : Type u) [Field K] {n l : ℕ}
    (S : Finset (IPar n l)) :
    ∃ f : Fin S.card → IPar n l, Function.Injective f ∧ (∀ I, I ∈ S ↔ ∃ i, f i = I) ∧
      Nonempty (setMod K n l S ≃ₗ[Nak K n l]
        ((i : Fin S.card) → IMod K n l (f i))) := by
  let eqv : Fin S.card ≃ {x // x ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i => (eqv i).1, fun i j h => eqv.injective (Subtype.ext h),
    fun I => ⟨fun hI => ⟨eqv.symm ⟨I, hI⟩, congrArg Subtype.val (eqv.apply_symm_apply ⟨I, hI⟩)⟩,
      by rintro ⟨i, rfl⟩; exact (eqv i).2⟩,
    ⟨{ toFun := fun g i => g (eqv i)
       invFun := fun h s =>
         cast (congrArg (IMod K n l) (congrArg Subtype.val (eqv.apply_symm_apply s)))
           (h (eqv.symm s))
       left_inv := fun g => funext fun s => by
         dsimp only
         have hcast : ∀ (t : {x // x ∈ S}) (ht : t = s) (hv : t.1 = s.1),
             cast (congrArg (IMod K n l) hv) (g t) = g s := by
           rintro t rfl _; rfl
         exact hcast _ (eqv.apply_symm_apply s)
           (congrArg Subtype.val (eqv.apply_symm_apply s))
       right_inv := fun h => funext fun i => by
         dsimp only
         have hcast : ∀ (j : Fin S.card) (hj : j = i) (hval : (eqv j).1 = (eqv i).1),
             cast (congrArg (IMod K n l) hval) (h j) = h i := by
           rintro j rfl _; rfl
         exact hcast _ (eqv.symm_apply_apply i)
           (congrArg Subtype.val (eqv.apply_symm_apply (eqv i)))
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }⟩⟩

private lemma setMod_isBasicWithSummands (K : Type u) [Field K] {n l : ℕ}
    (S : Finset (IPar n l)) :
    IsBasicWithSummands (Nak K n l) S.card (setMod K n l S) := by
  obtain ⟨f, hfinj, _, ⟨e⟩⟩ := setMod_iso_pi_fin K S
  refine ⟨fun i => of (Nak K n l) (IMod K n l (f i)),
    fun i => ⟨inferInstance, imod_indecomposable K (f i)⟩,
    fun i j hij => ⟨fun eij => hij (hfinj ((imod_iso_iff (f i) (f j)).mp ⟨eij⟩))⟩,
    ⟨e.symm⟩⟩

private lemma setMod_iso_iff {K : Type u} [Field K] {n l : ℕ}
    (S₁ S₂ : Finset (IPar n l)) :
    Nonempty (setMod K n l S₁ ≃ₗ[Nak K n l] setMod K n l S₂) ↔ S₁ = S₂ := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨f₁, hf₁, hmem₁, ⟨e₁⟩⟩ := setMod_iso_pi_fin K S₁
  obtain ⟨f₂, hf₂, hmem₂, ⟨e₂⟩⟩ := setMod_iso_pi_fin K S₂; have e' := e₁.symm.trans (e.trans e₂)
  ext I; have hc := card_eq_of_pi_iso e' I; rw [hmem₁, hmem₂]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · have hpos : 0 < (univ.filter fun j : Fin S₂.card => f₂ j = I).card := by
      rw [← hc]; exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    obtain ⟨j, hj⟩ := card_pos.mp hpos; exact ⟨j, (mem_filter.mp hj).2⟩
  · have hpos : 0 < (univ.filter fun i : Fin S₁.card => f₁ i = I).card := by
      rw [hc]; exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    obtain ⟨i, hi⟩ := card_pos.mp hpos; exact ⟨i, (mem_filter.mp hi).2⟩

private lemma isBasicWithSummands_iff_setMod {K : Type u} [Field K] {n l m : ℕ} (hl : 1 ≤ l)
    (M : Type u) [AddCommGroup M] [Module (Nak K n l) M] :
    IsBasicWithSummands (Nak K n l) m M ↔
      ∃ S : Finset (IPar n l), S.card = m ∧ Nonempty (setMod K n l S ≃ₗ[Nak K n l] M) := by
  refine ⟨fun ⟨F, hF, hpair, ⟨eM⟩⟩ => ?_, ?_⟩
  · have hex : ∀ i : Fin m, ∃ I : IPar n l,
        Nonempty (IMod K n l I ≃ₗ[Nak K n l] (F i : Type u)) := fun i => by
      have _ : Finite (Nak K n l) (F i) := (hF i).1
      exact exists_imod_of_indecomposable hl (F i) (hF i).2
    choose f hf using hex
    have hfinj : Function.Injective f := fun i j hij => by
      by_contra hne
      have ei := (hf i).some; have ej := (hf j).some
      have eij : (F i : Type u) ≃ₗ[Nak K n l] (F j : Type u) :=
        ei.symm.trans (hij ▸ ej)
      exact (hpair i j hne).false eij
    let S : Finset (IPar n l) := univ.image f
    have hcard : S.card = m := by
      rw [card_image_of_injective _ hfinj, card_fin]
    let inv : {x // x ∈ S} → Fin m := fun s => Classical.choose (mem_image.mp s.2)
    have hinv : ∀ s : {x // x ∈ S}, f (inv s) = s.1 := fun s =>
      (Classical.choose_spec (mem_image.mp s.2)).2
    have ePi : setMod K n l S ≃ₗ[Nak K n l] ((i : Fin m) → (F i : Type u)) :=
      { toFun := fun g i => (hf i).some (g ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
        invFun := fun h s =>
          cast (congrArg (IMod K n l) (hinv s)) ((hf (inv s)).some.symm (h (inv s)))
        left_inv := fun g => funext fun s => by
          dsimp only
          let j := inv s
          let t : {x // x ∈ S} := ⟨f j, mem_image_of_mem f (mem_univ j)⟩
          have h1 : (hf j).some.symm ((hf j).some (g t)) = g t :=
            (hf j).some.symm_apply_apply (g t)
          change cast (congrArg (IMod K n l) (hinv s))
              ((hf j).some.symm ((hf j).some (g t))) = g s
          rw [h1]
          have hcast : ∀ (u : {x // x ∈ S}) (hu : u = s) (hv : u.1 = s.1),
              cast (congrArg (IMod K n l) hv) (g u) = g s := by
            rintro u rfl _; rfl
          exact hcast t (Subtype.ext (hinv s)) (hinv s)
        right_inv := fun h => funext fun i => by
          dsimp only
          let si : {x // x ∈ S} := ⟨f i, mem_image_of_mem f (mem_univ i)⟩
          have hi : inv si = i := hfinj (hinv si)
          have hcast : ∀ (j : Fin m) (hj : j = i) (hv : f j = f i),
              (hf i).some (cast (congrArg (IMod K n l) hv) ((hf j).some.symm (h j))) = h i := by
            rintro j rfl _
            exact (hf j).some.apply_symm_apply (h j)
          exact hcast (inv si) hi (hinv si)
        map_add' := fun _ _ => funext fun i => (hf i).some.map_add _ _
        map_smul' := fun r _ => funext fun i => (hf i).some.map_smul r _ }
    exact ⟨S, hcard, ⟨ePi.trans eM⟩⟩
  · rintro ⟨S, rfl, ⟨e⟩⟩
    obtain ⟨F, hF, hpair, ⟨eS⟩⟩ := setMod_isBasicWithSummands K S
    exact ⟨F, hF, hpair, ⟨eS.trans e⟩⟩

/-! ### Section 4: Minimal projective resolutions, `Ext` classification, and global dimension -/

private lemma mkShortExact {R : Type u} [Ring R]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (hfg : g.comp f = 0)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ y : Y, g y = 0 → ∃ x : X, f x = y) :
    (ShortComplex.moduleCatMk f g hfg).ShortExact :=
  { exact := (ShortComplex.moduleCat_exact_iff _).mpr hex
    mono_f := (mono_iff_injective (ofHom f)).mpr hf
    epi_g := (epi_iff_surjective (ofHom g)).mpr hg }

private lemma ext_one_subsingleton_iff {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y 1) ↔
      ∀ φ : S.X₁ ⟶ Y, ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = φ := by
  refine ⟨fun hsub φ => ?_, fun hsurj => ?_⟩
  · have h0 : hS.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1) = 0 := hsub.elim _ _
    obtain ⟨α, hα⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ φ) (add_zero 1) h0
    refine ⟨Abelian.Ext.homEquiv₀ α, ?_⟩
    apply (Abelian.Ext.mk₀_bijective (X := S.X₁) (Y := Y)).1
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]; exact hα
  · refine Subsingleton.intro fun e₁ e₂ => ?_
    apply sub_eq_zero.mp
    have hp : ∀ z : Abelian.Ext.{u} S.X₂ Y 1, z = 0 := fun _ =>
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨α, hα⟩ :=
      Abelian.Ext.contravariant_sequence_exact₃ hS Y (e₁ - e₂) (hp _) (add_zero 1)
    obtain ⟨ψ, hψ⟩ := hsurj (Abelian.Ext.homEquiv₀ α)
    have hα' : α = Abelian.Ext.mk₀ (S.f ≫ ψ) := by
      rw [hψ, Abelian.Ext.mk₀_homEquiv₀_apply]
    rw [← hα, hα', ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      hS.extClass_comp, Abelian.Ext.zero_comp]

private lemma ext_succ_succ_subsingleton_iff {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) (k : ℕ) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y (k + 2)) ↔
      Subsingleton (Abelian.Ext.{u} S.X₁ Y (k + 1)) := by
  have hdeg : 1 + (k + 1) = k + 2 := add_comm 1 (k + 1)
  let hmap : Abelian.Ext.{u} S.X₁ Y (k + 1) →+ Abelian.Ext.{u} S.X₃ Y (k + 2) :=
    hS.extClass.precomp Y hdeg
  have hsurj : Function.Surjective hmap := fun e =>
    Abelian.Ext.contravariant_sequence_exact₃ hS Y e
      (Abelian.Ext.eq_zero_of_projective _) hdeg
  have hinj : Function.Injective hmap := by
    intro a b hab; apply sub_eq_zero.mp
    have h0 : hS.extClass.comp (a - b) hdeg = 0 := by
      change hmap (a - b) = 0; rw [map_sub, hab, sub_self]
    obtain ⟨β, hβ⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (a - b) hdeg h0
    rw [Abelian.Ext.eq_zero_of_projective β, Abelian.Ext.comp_zero] at hβ; exact hβ.symm
  exact (Equiv.ofBijective hmap ⟨hinj, hsurj⟩).subsingleton_congr.symm

private def syzParam {n l : ℕ} (I : IPar n l)
    (hnp : I.b < min (I.a + l - 1) (n - 1)) : IPar n l where
  a := I.b + 1
  b := min (I.a + l - 1) (n - 1)
  hab := by omega
  hb := by have := I.hb; omega
  hlen := by have := I.hab; omega

private lemma imod_eq_projParam_of_not_lt {n l : ℕ} (hl : 1 ≤ l) (I : IPar n l)
    (h : ¬I.b < min (I.a + l - 1) (n - 1)) :
    I = projParam hl I.a (lt_of_le_of_lt I.hab I.hb) :=
  ipar_ext rfl (by
    dsimp [projParam]
    have := I.hb; have := I.hlen; omega)

private noncomputable def syzShortComplex (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (I : IPar n l) (hnp : I.b < min (I.a + l - 1) (n - 1)) :
    ShortComplex (ModuleCat.{u} (Nak K n l)) :=
  let P := projParam hl I.a (lt_of_le_of_lt I.hab I.hb)
  let Ω := syzParam I hnp
  let f := imodStdHom (K := K) Ω P (by dsimp [Ω, P, syzParam, projParam]; have := I.hab; omega)
    le_rfl
  let g := imodStdHom (K := K) P I le_rfl (le_of_lt hnp)
  ShortComplex.moduleCatMk f g (LinearMap.ext fun v => funext fun s => by
    change (if hs : I.a ≤ s.1.1 then
      (if hs' : I.b + 1 ≤ s.1.1 then v _ else 0) else 0) = 0
    rw [dif_pos s.2.1, dif_neg (by have := s.2.2; omega)])

private lemma syzShortComplex_shortExact (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (I : IPar n l) (hnp : I.b < min (I.a + l - 1) (n - 1)) :
    (syzShortComplex K hl I hnp).ShortExact := by
  dsimp only [syzShortComplex]
  refine mkShortExact _ _ _ ?_ ?_ ?_
  · intro v₁ v₂ h
    funext s
    have hs1 : I.b + 1 ≤ s.1.1 := s.2.1; have hIab : I.a ≤ I.b := I.hab
    have hs := congrFun h ⟨s.1, ⟨show I.a ≤ s.1.1 by omega, s.2.2⟩⟩
    change (if h1 : I.b + 1 ≤ s.1.1 then v₁ _ else 0) =
      (if h1 : I.b + 1 ≤ s.1.1 then v₂ _ else 0) at hs
    rwa [dif_pos hs1, dif_pos hs1] at hs
  · intro w
    refine ⟨fun s => if hs : s.1.1 ≤ I.b then w ⟨s.1, ⟨s.2.1, hs⟩⟩ else 0, funext fun u => ?_⟩
    change (if h1 : I.a ≤ u.1.1 then (if h2 : u.1.1 ≤ I.b then w _ else 0) else 0) = w u
    rw [dif_pos u.2.1, dif_pos u.2.2]
  · intro y hy; have hIab : I.a ≤ I.b := I.hab
    refine ⟨fun s => y ⟨s.1, ⟨le_trans hIab (Nat.le_of_succ_le s.2.1), s.2.2⟩⟩, funext fun u => ?_⟩
    change (if h1 : I.b + 1 ≤ u.1.1 then y _ else 0) = y u
    by_cases h1 : I.b + 1 ≤ u.1.1
    · rw [dif_pos h1]
    · rw [dif_neg h1]; have hu1 : I.a ≤ u.1.1 := u.2.1
      have hub : u.1.1 ≤ I.b := by omega
      have hyu := congrFun hy ⟨u.1, ⟨hu1, hub⟩⟩
      change (if h2 : I.a ≤ u.1.1 then y _ else 0) = 0 at hyu
      rw [dif_pos hu1] at hyu; exact hyu.symm

private def extNonzero {n l : ℕ} : IPar n l → IPar n l → ℕ → Prop
  | _, _, 0 => False
  | I, J, 1 =>
      if I.b < min (I.a + l - 1) (n - 1) then
        I.a < J.a ∧ J.a ≤ I.b + 1 ∧ I.b + 1 ≤ J.b ∧ J.b ≤ min (I.a + l - 1) (n - 1)
      else False
  | I, J, k + 2 =>
      if hnp : I.b < min (I.a + l - 1) (n - 1) then
        extNonzero (syzParam I hnp) J (k + 1)
      else False

private lemma ext_imod_subsingleton_iff (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (I J : IPar n l) :
    ∀ k : ℕ, 1 ≤ k →
      (Subsingleton (Abelian.Ext.{u}
        (of (Nak K n l) (IMod K n l I))
        (of (Nak K n l) (IMod K n l J)) k) ↔
        ¬extNonzero I J k)
  | 1, _ => by
      by_cases hnp : I.b < min (I.a + l - 1) (n - 1)
      · simp only [extNonzero, if_pos hnp]; have hS := syzShortComplex_shortExact K hl I hnp
        have _ : Projective (syzShortComplex K hl I hnp).X₂ :=
          catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
        change Subsingleton (Abelian.Ext.{u} (syzShortComplex K hl I hnp).X₃ _ 1) ↔ _
        rw [ext_one_subsingleton_iff hS]
        let P := projParam hl I.a (lt_of_le_of_lt I.hab I.hb)
        let Ω := syzParam I hnp
        let ι := imodStdHom (K := K) Ω P
          (by dsimp [Ω, P, syzParam, projParam]; have := I.hab; omega)
          le_rfl
        refine ⟨fun hsurj ⟨h1, h2, h3, h4⟩ => ?_, fun hnot φ => ?_⟩
        · have hΩJ : J.a ≤ Ω.a ∧ Ω.a ≤ J.b ∧ J.b ≤ Ω.b := ⟨h2, h3, h4⟩
          let φ₀ := imodStdHom (K := K) Ω J h2 h4
          obtain ⟨ψ, hψ⟩ := hsurj (ofHom φ₀)
          have hψ_zero : ψ.hom = 0 := by
            have hh := imod_hom_eq P J ψ.hom
            rw [dif_neg (fun hp => not_lt_of_ge hp.1 h1)] at hh
            exact hh
          have hφ0 : φ₀ (imodBasis (K := K) Ω Ω.a le_rfl Ω.hab) = 0 := by
            have h1 := congrArg (fun f : (syzShortComplex K hl I hnp).X₁ ⟶ _ =>
              f.hom (imodBasis (K := K) Ω Ω.a le_rfl Ω.hab)) hψ
            change ψ.hom (ι (imodBasis (K := K) Ω Ω.a le_rfl Ω.hab)) =
              φ₀ (imodBasis (K := K) Ω Ω.a le_rfl Ω.hab) at h1
            rw [hψ_zero] at h1; exact h1.symm
          have hv := congrFun hφ0 ⟨⟨Ω.a, lt_of_le_of_lt Ω.hab Ω.hb⟩, ⟨h2, h3⟩⟩
          change (if hs : Ω.a ≤ Ω.a then imodBasis (K := K) Ω Ω.a le_rfl Ω.hab _ else 0) = 0 at hv
          simp [imodBasis] at hv
        · have hh := imod_hom_eq Ω J φ.hom
          by_cases hΩJ : J.a ≤ Ω.a ∧ Ω.a ≤ J.b ∧ J.b ≤ Ω.b
          · rw [dif_pos hΩJ] at hh; obtain ⟨c, hc⟩ := hh
            have hJa : J.a ≤ I.a := by
              by_contra hlt
              exact hnot ⟨lt_of_not_ge hlt, hΩJ.1, hΩJ.2.1, hΩJ.2.2⟩
            let ψ₀ : IMod K n l P →ₗ[Nak K n l] IMod K n l J :=
              { toFun := fun v => c • imodStdHom P J hJa hΩJ.2.2 v
                map_add' := fun x y => by rw [map_add, smul_add]
                map_smul' := fun r x =>
                  (congrArg (c • ·)
                    ((imodStdHom (K := K) (l := l) P J hJa hΩJ.2.2).map_smul r x)).trans
                    (imod_smul_comm (K := K) r c _).symm }
            refine ⟨ofHom ψ₀, hom_ext (LinearMap.ext fun v => ?_)⟩
            change ψ₀ (ι v) = φ.hom v
            have hcv : φ.hom v = c • imodStdHom Ω J hΩJ.1 hΩJ.2.2 v := hc v; rw [hcv]
            funext s
            change c * (if h1 : I.a ≤ s.1.1 then
                (if h2 : I.b + 1 ≤ s.1.1 then v _ else 0) else 0) =
              c * (if h2 : I.b + 1 ≤ s.1.1 then v _ else 0)
            congr 1
            by_cases h2 : I.b + 1 ≤ s.1.1
            · have h1 : I.a ≤ s.1.1 := by have := I.hab; omega
              simp only [h1, h2, ↓reduceDIte]
            · split_ifs with h1 <;> rfl
          · rw [dif_neg hΩJ] at hh
            refine ⟨0, hom_ext (LinearMap.ext fun v => ?_)⟩
            change (0 : IMod K n l J) = φ.hom v; rw [hh]; rfl
      · simp only [extNonzero, if_neg hnp, not_false_eq_true, iff_true]
        rw [imod_eq_projParam_of_not_lt hl I hnp]
        have _ := catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
        exact Subsingleton.intro fun _ _ =>
          (Abelian.Ext.eq_zero_of_projective _).trans (Abelian.Ext.eq_zero_of_projective _).symm
  | k + 2, _ => by
      by_cases hnp : I.b < min (I.a + l - 1) (n - 1)
      · simp only [extNonzero, dif_pos hnp]; have hS := syzShortComplex_shortExact K hl I hnp
        have _ : Projective (syzShortComplex K hl I hnp).X₂ :=
          catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
        exact (ext_succ_succ_subsingleton_iff hS _ k).trans
          (ext_imod_subsingleton_iff K hl (syzParam I hnp) J (k + 1) (Nat.succ_pos k))
      · simp only [extNonzero, dif_neg hnp, not_false_eq_true, iff_true]
        rw [imod_eq_projParam_of_not_lt hl I hnp]
        have _ := catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
        exact ⟨fun _ _ =>
          (Abelian.Ext.eq_zero_of_projective _).trans (Abelian.Ext.eq_zero_of_projective _).symm⟩

/-! #### Exact global dimension of `NakayamaAlgebra K n l` -/

private def gldimF (n l : ℕ) : ℕ :=
  if l ∣ n - 1 then 2 * ((n - 1) / l) else 2 * ((n - 1) / l) + 1

private lemma hasProjDimLE_of_shortExact {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (g : ℕ)
    (h1 : HasProjectiveDimensionLE S.X₁ g) (h3 : HasProjectiveDimensionLE S.X₃ g) :
    HasProjectiveDimensionLE S.X₂ g := by
  change HasProjectiveDimensionLT _ _; rw [hasProjectiveDimensionLT_iff]; intro i hi Y e
  have he3 : (Abelian.Ext.mk₀ S.f).comp e (zero_add i) = 0 :=
    Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (g + 1) hi
  obtain ⟨e₃, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS Y e he3
  rw [Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₃ (g + 1) hi, Abelian.Ext.comp_zero]

private lemma hasProjDimLE_succ_of_proj {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂] (g : ℕ)
    (h1 : HasProjectiveDimensionLE S.X₁ g) :
    HasProjectiveDimensionLE S.X₃ (g + 1) := by
  change HasProjectiveDimensionLT _ _; rw [hasProjectiveDimensionLT_iff]; intro i hi Y e
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨e₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y e
    (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 (k + 1))
  have he₁ : e₁ = 0 :=
    Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₁ (g + 1) (by omega)
  rw [he₁, Abelian.Ext.comp_zero]

private lemma hasProjDimLE_of_iso {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
    (e : (X : Type u) ≃ₗ[R] (Y : Type u)) (g : ℕ)
    (hX : HasProjectiveDimensionLE X g) : HasProjectiveDimensionLE Y g := by
  let iso : X ≅ Y :=
    { hom := ofHom e.toLinearMap
      inv := ofHom e.symm.toLinearMap
      hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
      inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply) }
  change HasProjectiveDimensionLT _ _; rw [hasProjectiveDimensionLT_iff]; intro i hi Z α
  have h0 : (Abelian.Ext.mk₀ iso.hom).comp α (zero_add i) = 0 :=
    Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (g + 1) hi
  have h1 := congrArg (fun β => (Abelian.Ext.mk₀ iso.inv).comp β (zero_add i)) h0
  rw [Abelian.Ext.comp_zero, Abelian.Ext.mk₀_comp_mk₀_assoc, iso.inv_hom_id,
    Abelian.Ext.mk₀_id_comp] at h1
  exact h1

private lemma hasProjDimLE_proj {R : Type u} [Ring R] (X : ModuleCat.{u} R) [Projective X]
    (g : ℕ) : HasProjectiveDimensionLE X g := by
  change HasProjectiveDimensionLT _ _; rw [hasProjectiveDimensionLT_iff]; intro i hi _ e
  have : i ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero this; exact Abelian.Ext.eq_zero_of_projective e

private def imodPd (n l : ℕ) (I : IPar n l) : ℕ :=
  if hnp : I.b < min (I.a + l - 1) (n - 1) then
    1 + imodPd n l (syzParam I hnp)
  else 0
termination_by n - I.b
decreasing_by
  dsimp [syzParam]; have := I.hb; omega

private lemma imod_hasProjDimLE (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (I : IPar n l) :
    HasProjectiveDimensionLE
      (of (Nak K n l) (IMod K n l I)) (imodPd n l I) := by
  by_cases hnp : I.b < min (I.a + l - 1) (n - 1)
  · have heq : imodPd n l I = imodPd n l (syzParam I hnp) + 1 := by
      rw [imodPd, dif_pos hnp, add_comm]
    rw [heq]; have hS := syzShortComplex_shortExact K hl I hnp
    have _ : Projective (syzShortComplex K hl I hnp).X₂ :=
      catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
    exact hasProjDimLE_succ_of_proj hS _ (imod_hasProjDimLE K hl (syzParam I hnp))
  · have heq : imodPd n l I = 0 := by rw [imodPd, dif_neg hnp]
    rw [heq, imod_eq_projParam_of_not_lt hl I hnp]
    have _ := catProjective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
    exact hasProjDimLE_proj _ 0
termination_by n - I.b
decreasing_by
  dsimp [syzParam]; have := I.hb; omega

private lemma imodPd_le_gldim {n l : ℕ} (hl : 2 ≤ l) (I : IPar n l) :
    imodPd n l I ≤ gldimF n l := by
  have h2 : ∀ (m : ℕ) (J : IPar n l), n - J.b = m → imodPd n l J ≤
        (if l ∣ (n - 1 - J.a) then 2 * ((n - 1 - J.a) / l)
         else 2 * ((n - 1 - J.a) / l) + 1) ∧
      (J.b + 1 < n → imodPd n l J ≤
        (if l ∣ (n - 1 - (J.b + 1)) then 2 * ((n - 1 - (J.b + 1)) / l) + 1
         else 2 * ((n - 1 - (J.b + 1)) / l) + 2)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro J hm
      by_cases hnp : J.b < min (J.a + l - 1) (n - 1)
      · have hdec : n - (syzParam J hnp).b < m := by
          rw [← hm]; dsimp [syzParam]; have := J.hb; omega
        obtain ⟨ih1, ih2⟩ := ih _ hdec (syzParam J hnp) rfl
        have hpd : imodPd n l J = 1 + imodPd n l (syzParam J hnp) := by
          rw [imodPd, dif_pos hnp]
        have hpart2 : imodPd n l J ≤
            (if l ∣ (n - 1 - (J.b + 1)) then 2 * ((n - 1 - (J.b + 1)) / l) + 1
             else 2 * ((n - 1 - (J.b + 1)) / l) + 2) := by
          rw [hpd]
          change imodPd n l (syzParam J hnp) ≤
            if l ∣ (n - 1 - (J.b + 1)) then 2 * ((n - 1 - (J.b + 1)) / l)
            else 2 * ((n - 1 - (J.b + 1)) / l) + 1 at ih1
          split_ifs at ih1 ⊢ <;> omega
        refine ⟨?_, fun _ => hpart2⟩
        by_cases hcap : J.a + l - 1 < n - 1
        · have hb' : (syzParam J hnp).b = J.a + l - 1 := min_eq_left (le_of_lt hcap)
          have hbound := ih2 (by rw [hb']; omega)
          rw [hb'] at hbound
          have hdiv : (n - 1 - J.a) / l = (n - 1 - J.a - l) / l + 1 := by
            conv_lhs => rw [show n - 1 - J.a = (n - 1 - J.a - l) + l by omega]
            exact Nat.add_div_right _ (by omega)
          have heq2 : n - 1 - (J.a + l - 1 + 1) = n - 1 - J.a - l := by
            have := lt_of_le_of_lt (Nat.zero_le _) J.hlen; omega
          rw [heq2] at hbound
          have hd_iff : l ∣ (n - 1 - J.a - l) ↔ l ∣ (n - 1 - J.a) := by
            conv_rhs => rw [show n - 1 - J.a = (n - 1 - J.a - l) + l by omega]
            exact Nat.dvd_add_self_right.symm
          by_cases hd : l ∣ (n - 1 - J.a)
          · rw [if_pos (hd_iff.mpr hd)] at hbound; rw [if_pos hd, hdiv, hpd]; omega
          · rw [if_neg (mt hd_iff.mp hd)] at hbound; rw [if_neg hd, hdiv, hpd]; omega
        · have h0 : imodPd n l (syzParam J hnp) = 0 := by
            rw [imodPd, dif_neg (by dsimp [syzParam]; omega)]
          rw [hpd, h0, add_zero]
          have hpos : 0 < n - 1 - J.a := by have := J.hab; omega
          by_cases hd : l ∣ (n - 1 - J.a)
          · rw [if_pos hd]
            have hq : 1 ≤ (n - 1 - J.a) / l :=
              Nat.div_pos (Nat.le_of_dvd hpos hd) (by omega)
            omega
          · rw [if_neg hd]; omega
      · rw [imodPd, dif_neg hnp]
        exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have hI := (h2 (n - I.b) I rfl).1
  change _ ≤ if l ∣ (n - 1) then 2 * ((n - 1) / l) else 2 * ((n - 1) / l) + 1
  by_cases hq : (n - 1 - I.a) / l < (n - 1) / l
  · split_ifs at hI ⊢ <;> omega
  · have hqeq : (n - 1 - I.a) / l = (n - 1) / l :=
      le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _)) (not_lt.mp hq)
    by_cases hdv : l ∣ (n - 1)
    · have heq : n - 1 - I.a = n - 1 := by
        have h1 := (Nat.div_add_mod (n - 1 - I.a) l).symm
        have h2 : l * ((n - 1) / l) = n - 1 := Nat.mul_div_cancel' hdv; rw [hqeq, h2] at h1; omega
      rw [heq] at hI; exact hI
    · rw [if_neg hdv, ← hqeq]
      split_ifs at hI <;> omega

private lemma projective_finsupp_of_projective {R : Type u} [Ring R] (ι : Type u)
    (P : Type u) [AddCommGroup P] [Module R P] [Projective R P] :
    Projective R (ι →₀ P) := by
  refine Module.Projective.of_lifting_property fun {E F _ _ _ _} f g hf => ?_
  have hlift : ∀ i : ι, ∃ h : P →ₗ[R] E, f.comp h = g.comp (Finsupp.lsingle i) := fun i =>
    Module.projective_lifting_property f (g.comp (Finsupp.lsingle i)) hf
  choose h hh using hlift
  refine ⟨Finsupp.lsum ℕ h, ?_⟩
  ext i x; simpa using congr_fun (hh i) x

private lemma hasProjDimLE_finsupp_imod (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (ι : Type u) (I : IPar n l) :
    HasProjectiveDimensionLE
      (of (Nak K n l) (ι →₀ IMod K n l I)) (imodPd n l I) := by
  by_cases hnp : I.b < min (I.a + l - 1) (n - 1)
  · have heq : imodPd n l I = imodPd n l (syzParam I hnp) + 1 := by
      rw [imodPd, dif_pos hnp, add_comm]
    rw [heq]
    let P := projParam hl I.a (lt_of_le_of_lt I.hab I.hb)
    let Ω := syzParam I hnp
    let f₀ := imodStdHom (K := K) Ω P
      (by dsimp [Ω, P, syzParam, projParam]; have := I.hab; omega) le_rfl
    let g₀ := imodStdHom (K := K) P I le_rfl (le_of_lt hnp)
    have hS₀ := syzShortComplex_shortExact K hl I hnp
    have hf₀ : Function.Injective f₀ :=
      (mono_iff_injective (syzShortComplex K hl I hnp).f).mp hS₀.mono_f
    have hg₀ : Function.Surjective g₀ :=
      (epi_iff_surjective (syzShortComplex K hl I hnp).g).mp hS₀.epi_g
    have hex₀ : ∀ y, g₀ y = 0 → ∃ x, f₀ x = y :=
      (ShortComplex.moduleCat_exact_iff _).mp hS₀.exact
    let f := Finsupp.mapRange.linearMap (R := Nak K n l) (α := ι) f₀
    let g := Finsupp.mapRange.linearMap (R := Nak K n l) (α := ι) g₀
    have hfg : g.comp f = 0 := by
      ext i v j; change g₀ (f₀ ((Finsupp.single i v) j)) = 0
      have h0 : g₀.comp f₀ = 0 :=
        congrArg ModuleCat.Hom.hom (syzShortComplex K hl I hnp).zero
      exact congr_fun h0 _
    have hf : Function.Injective f := fun x₁ x₂ h =>
      Finsupp.ext fun j => hf₀ (Finsupp.ext_iff.mp h j)
    have hg : Function.Surjective g := by
      intro z
      classical
      have hlift : ∀ y : IMod K n l I, ∃ w : IMod K n l P, g₀ w = y ∧ (y = 0 → w = 0) :=
        fun y => if hy : y = 0 then ⟨0, by rw [hy, map_zero], fun _ => rfl⟩
          else ⟨(hg₀ y).choose, (hg₀ y).choose_spec, fun h => absurd h hy⟩
      choose lift hlift_eq hlift_zero using hlift
      refine ⟨Finsupp.onFinset z.support (fun j => lift (z j))
        (fun j hj => Finsupp.mem_support_iff.mpr fun hz => hj (hlift_zero _ hz)),
        Finsupp.ext fun j => hlift_eq (z j)⟩
    have hex : ∀ y, g y = 0 → ∃ x, f x = y := by
      intro y hy
      classical
      have hpre : ∀ j, ∃ w : IMod K n l Ω, f₀ w = y j := fun j =>
        hex₀ (y j) (Finsupp.ext_iff.mp hy j)
      choose pre hpre_eq using hpre
      refine ⟨Finsupp.onFinset y.support pre (fun j hj =>
        Finsupp.mem_support_iff.mpr fun hz => hj (hf₀ (by rw [hpre_eq, hz, map_zero]))),
        Finsupp.ext fun j => hpre_eq j⟩
    have hS := mkShortExact f g hfg hf hg hex
    have _ : Projective (Nak K n l) (IMod K n l P) :=
      projective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
    have _ : Projective (Nak K n l) (ι →₀ IMod K n l P) :=
      projective_finsupp_of_projective ι _
    have _ : Projective (ShortComplex.moduleCatMk f g hfg).X₂ :=
      inferInstanceAs (Projective (of (Nak K n l) (ι →₀ IMod K n l P)))
    exact hasProjDimLE_succ_of_proj hS _ (hasProjDimLE_finsupp_imod K hl ι Ω)
  · have heq : imodPd n l I = 0 := by rw [imodPd, dif_neg hnp]
    rw [heq, imod_eq_projParam_of_not_lt hl I hnp]
    have _ : Projective (Nak K n l)
        (IMod K n l (projParam hl I.a (lt_of_le_of_lt I.hab I.hb))) :=
      projective_projParam K hl I.a (lt_of_le_of_lt I.hab I.hb)
    have _ : Projective (Nak K n l)
        (ι →₀ IMod K n l (projParam hl I.a (lt_of_le_of_lt I.hab I.hb))) :=
      projective_finsupp_of_projective ι _
    exact hasProjDimLE_proj _ 0
termination_by n - I.b
decreasing_by
  dsimp [syzParam]; have := I.hb; omega

private lemma hasProjDimLE_pi_fin {R : Type u} [Ring R] (g : ℕ) :
    ∀ (m : ℕ) (F : Fin m → ModuleCat.{u} R),
      (∀ i, HasProjectiveDimensionLE (F i) g) →
      HasProjectiveDimensionLE (of R ((i : Fin m) → (F i : Type u))) g
  | 0, F, _ => by
      have h0 : HasProjectiveDimensionLT
          (of R ((i : Fin 0) → (F i : Type u))) 0 := by
        refine Limits.IsZero.hasProjectiveDimensionLT_zero ?_
        rw [Limits.IsZero.iff_id_eq_zero]
        exact hom_ext (LinearMap.ext fun x => funext fun i => Fin.elim0 i)
      exact hasProjectiveDimensionLT_of_ge _ 0 (g + 1) (Nat.zero_le _)
  | m + 1, F, hF => by
      let tail := (i : Fin m) → (F i.succ : Type u)
      let f : (F 0 : Type u) →ₗ[R] ((F 0 : Type u) × tail) := inl R _ _
      let p : ((F 0 : Type u) × tail) →ₗ[R] tail := snd R _ _
      have hS := mkShortExact f p (LinearMap.ext fun _ => rfl)
        (fun _ _ h => congrArg Prod.fst h)
        (fun y => ⟨(0, y), rfl⟩)
        (fun y hy => ⟨y.1, Prod.ext rfl hy.symm⟩)
      have hprod : HasProjectiveDimensionLE (of R ((F 0 : Type u) × tail)) g :=
        hasProjDimLE_of_shortExact hS g (hF 0)
          (hasProjDimLE_pi_fin g m (fun i => F i.succ) (fun i => hF i.succ))
      let e : ((F 0 : Type u) × tail) ≃ₗ[R] ((i : Fin (m + 1)) → (F i : Type u)) :=
        { toFun := fun q => Fin.cons q.1 q.2
          invFun := fun h => (h 0, fun i => h i.succ)
          left_inv := fun _ => rfl
          right_inv := fun h => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_smul' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      exact hasProjDimLE_of_iso e g hprod

private def radIdeal (K : Type u) [Field K] (n l : ℕ) : Ideal (Nak K n l) :=
  Ideal.map (nMk (K := K) (n := n) (l := l)) (diagIdl K n 1)

private lemma radIdeal_isTwoSided (K : Type u) [Field K] (n l : ℕ) :
    (radIdeal K n l).IsTwoSided :=
  ⟨fun {x} y hx => by
    obtain ⟨B, rfl⟩ := nMk_surj y
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hu) hx
    rintro _ ⟨A, hA, rfl⟩
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (diagStepIdeal_mul_right hA B)⟩

private lemma radIdeal_pow_l (K : Type u) [Field K] (n l : ℕ) :
    (radIdeal K n l) ^ l = ⊥ := by
  let hsubD : ∀ d : ℕ, Submodule (Nak K n l) (Nak K n l) := fun d =>
    { carrier := {r | ∃ M ∈ diagIdl K n d, nMk M = r}
      zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
      add_mem' := fun ⟨A, hA, hrA⟩ ⟨B, hB, hrB⟩ =>
        ⟨A + B, Submodule.add_mem _ hA hB, by rw [map_add, hrA, hrB]⟩
      smul_mem' := fun s _ ⟨A, hA, hrA⟩ => by
        obtain ⟨S, rfl⟩ := nMk_surj s
        exact ⟨S * A, Ideal.mul_mem_left _ S hA, by rw [smul_eq_mul, map_mul, hrA]⟩ }
  have hmap_eq : ∀ d : ℕ, (radIdeal K n l) ^ d ≤ hsubD d := fun d => by
    induction d with
    | zero =>
      intro r _; obtain ⟨M, rfl⟩ := nMk_surj r
      exact ⟨M, by rw [diagStepIdeal_zero]; exact mem_top, rfl⟩
    | succ d ih =>
      change (radIdeal K n l) ^ d * radIdeal K n l ≤ hsubD (d + 1)
      refine Submodule.mul_le.mpr fun a ha b hb => ?_
      obtain ⟨A, hA, rfl⟩ := ih ha
      have hle1 : radIdeal K n l ≤ hsubD 1 :=
        Ideal.map_le_iff_le_comap.mpr fun B hB => ⟨B, hB, rfl⟩
      obtain ⟨B, hB, rfl⟩ := hle1 hb; refine ⟨A * B, ?_, map_mul nMk A B⟩
      rw [← diagStepIdeal_one_pow] at hA ⊢; change A * B ∈ (diagIdl K n 1) ^ d * diagIdl K n 1
      exact mul_mem_mul hA hB
  rw [eq_bot_iff]; intro r hr; obtain ⟨M, hM, rfl⟩ := hmap_eq l hr; exact nakMk_eq_zero_iff.mpr hM

private def simpleParam {n l : ℕ} (hl : 1 ≤ l) (a : Fin n) : IPar n l :=
  ⟨a.1, a.1, le_rfl, a.2, by omega⟩

private lemma semisimple_decomp_abstract {K R N : Type u} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup N] [Module R N] {n : ℕ}
    (idem : Fin n → R) (hsum : ∑ a : Fin n, idem a = 1)
    (hidem : ∀ a : Fin n, idem a * idem a = idem a)
    (horth : ∀ a b : Fin n, a ≠ b → idem a * idem b = 0) (χ : Fin n → R → K)
    (hact : ∀ (a : Fin n) (r : R) (x : N), idem a • x = x → r • x = algebraMap K R (χ a r) • x)
    (S : Fin n → Type u) [∀ a, AddCommGroup (S a)] [∀ a, Module R (S a)]
    (ev : ∀ a, S a →+ K) (cst : ∀ a, K → S a) (hcst0 : ∀ a, cst a 0 = 0)
    (hev_cst : ∀ a c, ev a (cst a c) = c) (hcst_ev : ∀ a v, cst a (ev a v) = v)
    (hev_smul : ∀ a (r : R) (v : S a), ev a (r • v) = χ a r * ev a v) :
    ∃ ι : Fin n → Type u, Nonempty (((a : Fin n) → (ι a →₀ S a)) ≃ₗ[R] N) := by
  let _ : Module K N := compHom N (algebraMap K R)
  let Va : Fin n → Submodule K N := fun a =>
    { carrier := {x : N | idem a • x = x}
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => by change idem a • (x + y) = x + y; rw [smul_add, hx, hy]
      smul_mem' := fun c {x} hx => by
        change idem a • (algebraMap K R c • x) = algebraMap K R c • x
        rw [← mul_smul, ← Algebra.commutes c (idem a), mul_smul, hx] }
  choose ι ba _ using fun a : Fin n =>
    (⟨_, Module.Basis.ofVectorSpace K (Va a), trivial⟩ :
      ∃ (ι : Type u) (_ : Module.Basis ι K (Va a)), True)
  let toF : ((a : Fin n) → (ι a →₀ S a)) → N := fun g =>
    ∑ a : Fin n, ((ba a).repr.symm ((g a).mapRange (ev a) (map_zero _))).1
  let fromF : N → ((a : Fin n) → (ι a →₀ S a)) := fun x a =>
    ((ba a).repr ⟨idem a • x, by
      change idem a • (idem a • x) = _; rw [← mul_smul, hidem]⟩).mapRange (cst a) (hcst0 a)
  refine ⟨ι, ⟨{
    toFun := toF
    invFun := fromF
    map_add' := fun g₁ g₂ => by
      dsimp only [toF]; rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      have h : ((g₁ + g₂) a).mapRange (ev a) (map_zero _) =
          (g₁ a).mapRange (ev a) (map_zero _) + (g₂ a).mapRange (ev a) (map_zero _) :=
        Finsupp.ext fun j => map_add (ev a) (g₁ a j) (g₂ a j)
      rw [h, map_add]; rfl
    map_smul' := fun r g => by
      dsimp only [toF, RingHom.id_apply]; rw [smul_sum]
      refine sum_congr rfl fun a _ => ?_
      set y := (ba a).repr.symm ((g a).mapRange (ev a) (map_zero _)); rw [hact a r y.1 y.2]
      have h : ((r • g) a).mapRange (ev a) (map_zero _) =
          χ a r • (g a).mapRange (ev a) (map_zero _) :=
        Finsupp.ext fun j => hev_smul a r (g a j)
      rw [h, map_smul]; rfl
    left_inv := fun g => funext fun a => by
      dsimp only [fromF, toF]
      have hproj : idem a •
          (∑ b : Fin n, ((ba b).repr.symm ((g b).mapRange (ev b) (map_zero _))).1) =
          ((ba a).repr.symm ((g a).mapRange (ev a) (map_zero _))).1 := by
        rw [smul_sum, sum_eq_single a]
        · exact ((ba a).repr.symm _).2
        · intro b _ hne; set y := (ba b).repr.symm ((g b).mapRange (ev b) (map_zero _))
          rw [← y.2, ← mul_smul, horth a b hne.symm, zero_smul]
        · exact fun h => absurd (mem_univ a) h
      have hsub : (⟨idem a •
          ∑ b : Fin n, ((ba b).repr.symm ((g b).mapRange (ev b) (map_zero _))).1,
          by change idem a • (idem a • _) = _; rw [← mul_smul, hidem]⟩ : Va a) =
          (ba a).repr.symm ((g a).mapRange (ev a) (map_zero _)) := Subtype.ext hproj
      rw [hsub, LinearEquiv.apply_symm_apply]
      exact Finsupp.ext fun j => hcst_ev a (g a j)
    right_inv := fun x => by
      dsimp only [toF, fromF]
      have hcomp : ∀ a : Fin n, (((ba a).repr ⟨idem a • x, by
            change idem a • (idem a • x) = _; rw [← mul_smul, hidem]⟩).mapRange
            (cst a) (hcst0 a)).mapRange (ev a) (map_zero _) =
          (ba a).repr ⟨idem a • x, by
            change idem a • (idem a • x) = _; rw [← mul_smul, hidem]⟩ :=
        fun a => Finsupp.ext fun j => hev_cst a _
      simp_rw [hcomp, LinearEquiv.symm_apply_apply, ← sum_smul, hsum, one_smul] }⟩⟩

private lemma radIdeal_kill_term {K : Type u} [Field K] {n l : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N] {x : N}
    (hpath0 : ∀ {u v : ℕ} (hlt : u < v) (hv : v < n),
      nPath (K := K) (l := l) u v (le_of_lt hlt) hv • x = 0)
    (a p₁ q : Fin n) (c : K) (hx : nakIdem (K := K) (l := l) a.1 a.2 • x = x)
    (h : p₁.1 ≤ q.1) (hne : ¬(p₁ = a ∧ q = a)) :
    (algebraMap K (Nak K n l) c * nPath p₁.1 q.1 h q.2) • x = 0 := by
  rw [mul_smul]
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [hpath0 hlt q.2, smul_zero]
  · have hpq : p₁ = q := Fin.ext heq; subst hpq
    have hpa : p₁.1 ≠ a.1 := fun hv => hne ⟨Fin.ext hv, Fin.ext hv⟩
    have hid : nPath (K := K) (l := l) p₁.1 p₁.1 h p₁.2 = nakIdem p₁.1 p₁.2 := rfl
    have hz : nakIdem (K := K) (l := l) p₁.1 p₁.2 • x = 0 := by
      rw [← hx, ← mul_smul, nakIdem_mul_ne p₁.2 a.2 hpa, zero_smul]
    rw [hid, hz, smul_zero]

private lemma radIdeal_kill_idem_smul {K : Type u} [Field K] {n l : ℕ}
    {N : Type u} [AddCommGroup N] [Module (Nak K n l) N]
    (hann : ∀ r ∈ radIdeal K n l, ∀ x : N, r • x = 0) (r : Nak K n l)
    (a : Fin n) (x : N) (hx : nakIdem (K := K) (l := l) a.1 a.2 • x = x) :
    r • x = algebraMap K (Nak K n l)
      ((nakElem_decomp r).choose.1 (rIdx a.1 a.2) (rIdx a.1 a.2)) • x := by
  let M := (nakElem_decomp r).choose
  have hdec : r = _ := (nakElem_decomp r).choose_spec.2
  have hpath0 : ∀ {u v : ℕ} (hlt : u < v) (hv : v < n),
      nPath (K := K) (l := l) u v (le_of_lt hlt) hv • x = 0 := fun hlt hv =>
    hann _ (Ideal.mem_map_of_mem _ (utSingle_mem_diagStepIdeal_one
      (Fin.lt_def.mpr (by simp only [rIdx]; omega)) 1)) x
  rw [nakDecomp_smul hdec x, sum_eq_single a]
  · rw [sum_eq_single a]
    · rw [dif_pos le_rfl, mul_smul]; exact congrArg (_ • ·) hx
    · intro q _ hne
      by_cases h : a.1 ≤ q.1
      · rw [dif_pos h]; exact radIdeal_kill_term hpath0 a a q _ hx h fun g => hne g.2
      · rw [dif_neg h, zero_smul]
    · exact fun h => absurd (mem_univ a) h
  · intro p₁ _ hne
    refine sum_eq_zero fun q _ => ?_
    by_cases h : p₁.1 ≤ q.1
    · rw [dif_pos h]; exact radIdeal_kill_term hpath0 a p₁ q _ hx h fun g => hne g.1
    · rw [dif_neg h, zero_smul]
  · exact fun h => absurd (mem_univ a) h

private lemma simple_nak_smul {K : Type u} [Field K] {n l : ℕ} (hl1 : 1 ≤ l)
    (r : Nak K n l) (a : Fin n) (v : IMod K n l (simpleParam hl1 a)) :
    (r • v) ⟨a, ⟨le_rfl, le_rfl⟩⟩ =
      (nakElem_decomp r).choose.1 (rIdx a.1 a.2) (rIdx a.1 a.2) * v ⟨a, ⟨le_rfl, le_rfl⟩⟩ := by
  let M := (nakElem_decomp r).choose
  have hr : r = nMk M := (nakElem_decomp r).choose_spec.1
  let pt : IntIdx n a.1 a.1 := ⟨a, ⟨le_rfl, le_rfl⟩⟩
  conv_lhs => rw [hr]
  change (∑ t : IntIdx n a.1 a.1, M.1 (rIdx a.1 a.2) (rIdx t.1.1 t.1.2) * v t) = _
  rw [sum_eq_single pt]; · rfl
  · exact fun t _ hne => absurd (Subtype.ext (Fin.ext (le_antisymm t.2.2 t.2.1))) hne
  · exact fun h => absurd (mem_univ pt) h

private lemma rad_annihilated_equiv (K : Type u) [Field K] {n l : ℕ} (hl1 : 1 ≤ l)
    (N : Type u) [AddCommGroup N] [Module (Nak K n l) N]
    (hann : ∀ r ∈ radIdeal K n l, ∀ x : N, r • x = 0) :
    ∃ ι : Fin n → Type u, Nonempty (((a : Fin n) → (ι a →₀ IMod K n l (simpleParam hl1 a)))
      ≃ₗ[Nak K n l] N) :=
  semisimple_decomp_abstract
    (fun a : Fin n => nakIdem (K := K) (l := l) a.1 a.2) (sum_nakIdem (K := K) (n := n) (l := l))
    (fun a => nakIdem_mul_self a.2) (fun a b hne => nakIdem_mul_ne a.2 b.2 (Fin.val_ne_of_ne hne))
    (fun a r => (nakElem_decomp r).choose.1 (rIdx a.1 a.2) (rIdx a.1 a.2))
    (fun a r x hx => radIdeal_kill_idem_smul hann r a x hx)
    (fun a => IMod K n l (simpleParam hl1 a))
    (fun a => { toFun := fun v => v ⟨a, ⟨le_rfl, le_rfl⟩⟩, map_zero' := rfl,
                map_add' := fun _ _ => rfl })
    (fun _ c _ => c) (fun _ => rfl) (fun _ _ => rfl) (fun a v => funext fun s => by
      have hs : s = ⟨a, ⟨le_rfl, le_rfl⟩⟩ := Subtype.ext (Fin.ext (le_antisymm s.2.2 s.2.1))
      rw [hs]; rfl)
    (fun a r v => simple_nak_smul hl1 r a v)

private lemma hasProjDimLE_of_rad_annihilated (K : Type u) [Field K] {n l : ℕ} (hl : 2 ≤ l)
    (N : Type u) [AddCommGroup N] [Module (Nak K n l) N]
    (hann : ∀ r ∈ radIdeal K n l, ∀ x : N, r • x = 0) :
    HasProjectiveDimensionLE (of (Nak K n l) N) (gldimF n l) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨ι, ⟨eN⟩⟩ := rad_annihilated_equiv K hl1 N hann
  refine hasProjDimLE_of_iso eN _ (hasProjDimLE_pi_fin (gldimF n l) n
    (fun a => of (Nak K n l) (ι a →₀ IMod K n l (simpleParam hl1 a)))
    fun a => ?_)
  have _ := hasProjDimLE_finsupp_imod K hl1 (ι a) (simpleParam hl1 a)
  exact hasProjectiveDimensionLT_of_ge _ (imodPd n l (simpleParam hl1 a) + 1)
    (gldimF n l + 1) (Nat.succ_le_succ (imodPd_le_gldim hl (simpleParam hl1 a)))

private lemma ideal_pow_succ_smul_top {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (J : Ideal R) [J.IsTwoSided] (k : ℕ) :
    ((J ^ (k + 1)) • (⊤ : Submodule R M)) = J • ((J ^ k) • (⊤ : Submodule R M)) := by
  have hmul : ∀ (A C : Ideal R) (N : Submodule R M), (A * C) • N = A • (C • N) := fun A C N =>
    le_antisymm
      (Submodule.smul_le.mpr fun ac hac x hx =>
        Submodule.mul_induction_on hac
          (fun a ha c hc => (mul_smul a c x) ▸
            Submodule.smul_mem_smul ha (Submodule.smul_mem_smul hc hx))
          (fun u v hu hv => (add_smul u v x).symm ▸ Submodule.add_mem _ hu hv))
      (Submodule.smul_le.mpr fun a ha y hy =>
        Submodule.smul_induction_on hy
          (fun c hc x hx => (mul_smul a c x).symm ▸ Submodule.smul_mem_smul (mul_mem_mul ha hc) hx)
          (fun u v hu hv => (smul_add a u v).symm ▸ Submodule.add_mem _ hu hv))
  have hpow : ∀ m : ℕ, (J ^ (m + 1) : Ideal R) = J * J ^ m := fun m => by
    induction m with
    | zero =>
      change (1 : Ideal R) * J = J * (1 : Ideal R); rw [Ideal.one_eq_top]
      exact le_antisymm
        (Submodule.mul_le.mpr fun r _ j hj => (mul_one (r * j)) ▸
          mul_mem_mul (J.mul_mem_left r hj) mem_top)
        (Submodule.mul_le.mpr fun j hj r _ => (one_mul (j * r)) ▸
          mul_mem_mul mem_top (Ideal.mul_mem_right r J hj))
    | succ d ih =>
      change (J ^ (d + 1) : Ideal R) * J = J * ((J ^ d : Ideal R) * J); rw [ih]
      exact le_antisymm
        (Submodule.mul_le.mpr fun ab hab c hc => Submodule.mul_induction_on hab
          (fun a ha b hb => (mul_assoc a b c) ▸ mul_mem_mul ha (mul_mem_mul hb hc))
          (fun u v hu hv => (add_mul u v c).symm ▸ Submodule.add_mem _ hu hv))
        (Submodule.mul_le.mpr fun a ha bc hbc => Submodule.mul_induction_on hbc
          (fun b hb c hc => (mul_assoc a b c).symm ▸ mul_mem_mul (mul_mem_mul ha hb) hc)
          (fun u v hu hv => (mul_add a u v).symm ▸ Submodule.add_mem _ hu hv))
  rw [hpow k, hmul]

private lemma radIdeal_pow_succ_smul (K : Type u) [Field K] {n l : ℕ}
    (M : ModuleCat.{u} (Nak K n l)) (k : ℕ) :
    ((radIdeal K n l ^ (k + 1)) • (⊤ : Submodule (Nak K n l) M)) =
      radIdeal K n l • ((radIdeal K n l ^ k) • (⊤ : Submodule (Nak K n l) M)) := by
  have _ : (radIdeal K n l).IsTwoSided := radIdeal_isTwoSided K n l
  exact ideal_pow_succ_smul_top (radIdeal K n l) k

private lemma hasProjDimLE_rad_step (K : Type u) [Field K] {n l : ℕ} (hl : 2 ≤ l)
    (M : ModuleCat.{u} (Nak K n l)) (k : ℕ)
    (h1 : HasProjectiveDimensionLE (of (Nak K n l)
      ↥((radIdeal K n l ^ (k + 1)) • (⊤ : Submodule (Nak K n l) M)))
      (gldimF n l)) :
    HasProjectiveDimensionLE (of (Nak K n l)
      ↥((radIdeal K n l ^ k) • (⊤ : Submodule (Nak K n l) M)))
      (gldimF n l) := by
  let J : Ideal (Nak K n l) := radIdeal K n l
  have _ : J.IsTwoSided := radIdeal_isTwoSided K n l
  let N₁ : Submodule (Nak K n l) M := (J ^ (k + 1)) • ⊤
  let N₂ : Submodule (Nak K n l) M := (J ^ k) • ⊤
  have hN₁_eq : N₁ = J • N₂ := radIdeal_pow_succ_smul K M k
  have hle : N₁ ≤ N₂ := by
    rw [hN₁_eq]; exact Submodule.smul_le.mpr fun r _ y hy => Submodule.smul_mem N₂ r hy
  let inc : N₁ →ₗ[Nak K n l] N₂ := Submodule.inclusion hle
  let quot := N₂ ⧸ N₁.comap N₂.subtype
  let pr : N₂ →ₗ[Nak K n l] quot := mkQ (N₁.comap N₂.subtype)
  have hS := mkShortExact inc pr
    (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).mpr x.2)
    (Submodule.inclusion_injective hle) (Submodule.mkQ_surjective (N₁.comap N₂.subtype))
    (fun y hy => ⟨⟨y.1, (Submodule.Quotient.mk_eq_zero (N₁.comap N₂.subtype)).mp hy⟩, rfl⟩)
  have hann : ∀ r ∈ J, ∀ q : quot, r • q = 0 := fun r hr q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← pr.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change r • y.1 ∈ N₁; rw [hN₁_eq]; exact Submodule.smul_mem_smul hr y.2
  exact hasProjDimLE_of_shortExact hS _ h1 (hasProjDimLE_of_rad_annihilated K hl quot hann)

private lemma hasProjDimLE_all (K : Type u) [Field K] {n l : ℕ} (hl : 2 ≤ l)
    (M : ModuleCat.{u} (Nak K n l)) :
    HasProjectiveDimensionLE M (gldimF n l) := by
  let J := radIdeal K n l
  have _ : J.IsTwoSided := radIdeal_isTwoSided K n l
  suffices hfilt : ∀ t : ℕ, t ≤ l → HasProjectiveDimensionLE
        (of (Nak K n l)
          ↥((J ^ (l - t)) • (⊤ : Submodule (Nak K n l) M)))
        (gldimF n l) by
    have htop_eq : (J ^ (l - l)) • (⊤ : Submodule (Nak K n l) M) = ⊤ :=
      eq_top_iff.mpr fun x _ => by
        rw [Nat.sub_self, ← one_smul (Nak K n l) x]; refine Submodule.smul_mem_smul ?_ mem_top
        change (1 : Nak K n l) ∈ (1 : Ideal _); rw [Ideal.one_eq_top]; exact mem_top
    let fTop : of (Nak K n l)
        ↥((J ^ (l - l)) • (⊤ : Submodule (Nak K n l) M)) ⟶ M :=
      ofHom (Submodule.subtype _)
    let gTop : M ⟶ of (Nak K n l)
        ↥((J ^ (l - l)) • (⊤ : Submodule (Nak K n l) M)) := ofHom
      { toFun := fun x => ⟨x, htop_eq.symm ▸ mem_top⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hgf : gTop ≫ fTop = 𝟙 M := hom_ext (LinearMap.ext fun _ => rfl)
    have hfl := hfilt l le_rfl; change HasProjectiveDimensionLT _ _ at hfl
    have _ : HasProjectiveDimensionLT (of (Nak K n l)
        ↥((J ^ (l - l)) • (⊤ : Submodule (Nak K n l) M)))
        (gldimF n l + 1) := hfl
    change HasProjectiveDimensionLT M _; rw [hasProjectiveDimensionLT_iff]; intro i hi Z α
    have h0 : (Abelian.Ext.mk₀ fTop).comp α (zero_add i) = 0 :=
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (gldimF n l + 1) hi
    have h1 := congrArg (fun β => (Abelian.Ext.mk₀ gTop).comp β (zero_add i)) h0
    rw [Abelian.Ext.comp_zero, Abelian.Ext.mk₀_comp_mk₀_assoc, hgf, Abelian.Ext.mk₀_id_comp] at h1
    exact h1
  intro t
  induction t with
  | zero =>
    intro _
    have hbot_eq : (J ^ (l - 0)) • (⊤ : Submodule (Nak K n l) M) = ⊥ := by
      rw [Nat.sub_zero, radIdeal_pow_l]
      exact eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr _ _ => by
        have hr0 : r = 0 := hr; rw [hr0, zero_smul]; exact Submodule.zero_mem _)
    have h0 : HasProjectiveDimensionLT
        (of (Nak K n l)
          ↥((J ^ (l - 0)) • (⊤ : Submodule (Nak K n l) M))) 0 := by
      refine Limits.IsZero.hasProjectiveDimensionLT_zero ?_
      rw [Limits.IsZero.iff_id_eq_zero]
      exact hom_ext (LinearMap.ext fun x => Subtype.ext (by
        have hx : x.1 ∈ (⊥ : Submodule (Nak K n l) M) := hbot_eq ▸ x.2
        exact hx))
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  | succ t ih =>
    intro htl
    have heq : l - t = (l - (t + 1)) + 1 := by omega
    have h1 := ih (Nat.le_of_succ_le htl); rw [heq] at h1
    exact hasProjDimLE_rad_step K hl M (l - (t + 1)) h1

private lemma exists_extNonzero_gldim {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) :
    ∃ I J : IPar n l, extNonzero I J (gldimF n l) := by
  have hl_pos : 0 < l := lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.le_succ 1) hl)
  have hstep : ∀ (q a : ℕ) (ha : a + q * l < n), (q * l = n - 1 - a → 1 ≤ q →
        extNonzero (⟨a, a, le_rfl, by have := Nat.zero_le (q * l); omega,
          (Nat.sub_self a).symm ▸ hl_pos⟩ : IPar n l)
          ⟨n - 1, n - 1, le_rfl, by have := Nat.zero_le (q * l); omega,
            (Nat.sub_self _).symm ▸ hl_pos⟩ (2 * q)) ∧
      (∀ _ : q * l < n - 1 - a, n - 1 - a < (q + 1) * l →
        extNonzero (⟨a, a, le_rfl, by have := Nat.zero_le (q * l); omega,
          (Nat.sub_self a).symm ▸ hl_pos⟩ : IPar n l)
          ⟨a + q * l + 1, a + q * l + 1, le_rfl,
            by have := Nat.zero_le (q * l); omega,
            (Nat.sub_self _).symm ▸ hl_pos⟩ (2 * q + 1)) := by
    intro q
    induction q with
    | zero =>
      intro a ha
      refine ⟨fun _ hq => by omega, fun hlt hgt => ?_⟩
      simp only [zero_mul, add_zero] at hlt hgt ⊢
      have hnp : a < min (a + l - 1) (n - 1) := by omega
      simp only [extNonzero, if_pos hnp]; omega
    | succ q ih =>
      intro a ha; have hmul : (q + 1) * l = q * l + l := Nat.succ_mul q l
      have hql_nn : 0 ≤ q * l := Nat.zero_le _
      have hnp1 : a < min (a + l - 1) (n - 1) := by omega
      let Ω1 : IPar n l :=
        syzParam ⟨a, a, le_rfl, by omega, (Nat.sub_self a).symm ▸ hl_pos⟩ hnp1
      have hΩ1a : Ω1.a = a + 1 := rfl
      have hΩ1b : Ω1.b = a + l - 1 := min_eq_left (show a + l - 1 ≤ n - 1 by omega)
      have hnp2 : Ω1.b < min (Ω1.a + l - 1) (n - 1) := by rw [hΩ1a, hΩ1b]; omega
      let Ω2 : IPar n l := syzParam Ω1 hnp2
      refine ⟨fun heq _ => ?_, fun hlt hgt => ?_⟩
      · rcases q with _ | q'
        · simp only [zero_add, one_mul] at heq ha
          have hext1 : extNonzero Ω1 ⟨n - 1, n - 1, le_rfl, by omega, by omega⟩ 1 := by
            rw [extNonzero, if_pos hnp2]; dsimp only; rw [hΩ1a, hΩ1b]; omega
          simpa only [reduceMul, extNonzero, dif_pos hnp1] using hext1
        · have hΩ2 : Ω2 = ⟨a + l, a + l, le_rfl, by omega, by omega⟩ :=
            ipar_ext (by dsimp [Ω2, syzParam]; rw [hΩ1b]; omega)
              (by dsimp [Ω2, syzParam]; rw [hΩ1a]; omega)
          have hrec := (ih (a + l) (by omega)).1 (by omega) (by omega)
          rw [← hΩ2] at hrec
          have h2 : 2 * (q' + 1) = (2 * q' + 1) + 1 := by omega
          change extNonzero _ _ (2 * (q' + 1) + 2)
          rw [extNonzero, dif_pos hnp1, h2, extNonzero, dif_pos hnp2]; rwa [← h2]
      · have hΩ2 : Ω2 = ⟨a + l, a + l, le_rfl, by omega, by omega⟩ :=
          ipar_ext (by dsimp [Ω2, syzParam]; rw [hΩ1b]; omega)
            (by dsimp [Ω2, syzParam]; rw [hΩ1a]; omega)
        have hrec := (ih (a + l) (by omega)).2 (by omega) (by
          rw [Nat.succ_mul] at hgt ⊢; omega)
        have hJeq : (⟨a + l + q * l + 1, a + l + q * l + 1, le_rfl,
            by omega, (Nat.sub_self _).symm ▸ hl_pos⟩ : IPar n l) =
            ⟨a + (q + 1) * l + 1, a + (q + 1) * l + 1, le_rfl,
              by omega, (Nat.sub_self _).symm ▸ hl_pos⟩ :=
          ipar_ext (by dsimp only; rw [Nat.succ_mul]; omega)
            (by dsimp only; rw [Nat.succ_mul]; omega)
        rw [← hΩ2, hJeq] at hrec; change extNonzero _ _ ((2 * q + 1) + 2)
        rw [extNonzero, dif_pos hnp1, extNonzero, dif_pos hnp2]; exact hrec
  let q := (n - 1) / l
  have hql : q * l ≤ n - 1 := Nat.div_mul_le_self (n - 1) l
  have hstep0 := hstep q 0 (by omega)
  by_cases hd : l ∣ n - 1
  · have hq1 : 1 ≤ q := Nat.div_pos (by
      rcases eq_or_lt_of_le hln with rfl | hlt
      · exfalso
        exact not_lt_of_ge (Nat.le_of_dvd (show 0 < l - 1 by omega) hd)
          (show l - 1 < l by omega)
      · omega) (by omega)
    have heq : q * l = n - 1 := Nat.div_mul_cancel hd
    have hw := hstep0.1 (by omega) hq1
    rw [gldimF, if_pos hd]; exact ⟨_, _, hw⟩
  · have hlt : q * l < n - 1 :=
      lt_of_le_of_ne hql fun h => hd ⟨q, by rw [mul_comm, h]⟩
    have hgt : n - 1 < (q + 1) * l := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (n - 1) (by omega)
    have hw := hstep0.2 (by omega) (by omega)
    rw [gldimF, if_neg hd]; exact ⟨_, _, hw⟩

/-- **Theorem 1 (Exact global dimension of `B_{n, l}`).** For every field `K` and all integers
`2 <= l <= n`, the global dimension of `B_{n, l} = A_n / J^l` is finite and equals
`2 * ((n - 1) / l)` if `l | (n - 1)` and `2 * ((n - 1) / l) + 1` otherwise (matching Proposition
6.8 of Chan, Iyama, and Marczinzik, *Adv. Math.* **345** (2019), 222-262). -/
theorem globalDim_nakayamaAlgebra (K : Type u) [Field K] (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    (∀ M : ModuleCat.{u} (NakayamaAlgebra K n l),
      HasProjectiveDimensionLE M (globalDim (NakayamaAlgebra K n l))) ∧
    globalDim (NakayamaAlgebra K n l) =
      if l ∣ n - 1 then 2 * ((n - 1) / l) else 2 * ((n - 1) / l) + 1 := by
  let S : Set ℕ :=
    {g : ℕ | ∀ M : ModuleCat.{u} (Nak K n l), HasProjectiveDimensionLE M g}
  have hmem : gldimF n l ∈ S := hasProjDimLE_all K hl
  have hle : sInf S ≤ gldimF n l := Nat.sInf_le hmem
  have hsInf_mem : sInf S ∈ S := Nat.sInf_mem ⟨gldimF n l, hmem⟩
  have hge : gldimF n l ≤ sInf S := by
    by_contra hlt
    have hlt' : sInf S + 1 ≤ gldimF n l := by omega
    obtain ⟨I, J, hnz⟩ := exists_extNonzero_gldim hl hln
    have hpd : HasProjectiveDimensionLE
        (of (Nak K n l) (IMod K n l I)) (sInf S) := hsInf_mem _
    have hsub : Subsingleton (Abelian.Ext.{u}
        (of (Nak K n l) (IMod K n l I))
        (of (Nak K n l) (IMod K n l J)) (gldimF n l)) :=
      ⟨fun e₁ e₂ =>
        (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₁ (sInf S + 1) hlt').trans
          (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₂ (sInf S + 1) hlt').symm⟩
    have hg1 : 1 ≤ gldimF n l := by
      dsimp [gldimF]
      by_cases hd : l ∣ n - 1
      · rw [if_pos hd]
        have hlt_ln : l < n := by
          rcases eq_or_lt_of_le hln with rfl | h
          · exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
          · exact h
        have hq : 1 ≤ (n - 1) / l := Nat.div_pos (by omega) (by omega)
        omega
      · rw [if_neg hd]; omega
    exact ((ext_imod_subsingleton_iff K (by omega) I J (gldimF n l) hg1).mp hsub) hnz
  have heq : globalDim (Nak K n l) = gldimF n l := le_antisymm hle hge; exact ⟨hsInf_mem, heq⟩

/-! ### Section 5: Miyashita tilting equivalence and capacity-graded noncrossing trees -/

private lemma ext_subsingleton_of_retract {R : Type u} [Ring R]
    {A X B Y : ModuleCat.{u} R} (iA : A ⟶ X) (pA : X ⟶ A) (hA : iA ≫ pA = 𝟙 A)
    (iB : B ⟶ Y) (pB : Y ⟶ B) (hB : iB ≫ pB = 𝟙 B) (k : ℕ)
    (hsub : Subsingleton (Abelian.Ext.{u} X Y k)) :
    Subsingleton (Abelian.Ext.{u} A B k) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hzero : ∀ e : Abelian.Ext.{u} A B k, e = 0 := fun e => by
    let mid : Abelian.Ext.{u} X Y k :=
      ((Abelian.Ext.mk₀ pA).comp e (zero_add k)).comp (Abelian.Ext.mk₀ iB) (add_zero k)
    have hmid : mid = 0 := hsub.elim mid 0
    have h1 : ((Abelian.Ext.mk₀ iA).comp mid (zero_add k)).comp
        (Abelian.Ext.mk₀ pB) (add_zero k) = 0 := by
      rw [hmid, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]
    have h2 : (Abelian.Ext.mk₀ iA).comp mid (zero_add k) =
        e.comp (Abelian.Ext.mk₀ iB) (add_zero k) := by
      dsimp only [mid]
      rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc, hA,
        Abelian.Ext.mk₀_id_comp]
    rw [h2, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hB,
      Abelian.Ext.comp_mk₀_id] at h1
    exact h1
  rw [hzero e₁, hzero e₂]

private lemma ext_ss_congr {R : Type u} [Ring R]
    {A X B Y : Type u} [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X]
    [AddCommGroup B] [Module R B] [AddCommGroup Y] [Module R Y]
    (eA : A ≃ₗ[R] X) (eB : B ≃ₗ[R] Y) (k : ℕ) :
    Subsingleton (Abelian.Ext.{u} (of R A) (of R B) k) ↔
      Subsingleton (Abelian.Ext.{u} (of R X) (of R Y) k) :=
  ⟨ext_subsingleton_of_retract (ofHom eA.symm.toLinearMap)
      (ofHom eA.toLinearMap) (hom_ext (LinearMap.ext eA.apply_symm_apply))
      (ofHom eB.symm.toLinearMap) (ofHom eB.toLinearMap)
      (hom_ext (LinearMap.ext eB.apply_symm_apply)) k,
   ext_subsingleton_of_retract (ofHom eA.toLinearMap)
      (ofHom eA.symm.toLinearMap) (hom_ext (LinearMap.ext eA.symm_apply_apply))
      (ofHom eB.toLinearMap) (ofHom eB.symm.toLinearMap)
      (hom_ext (LinearMap.ext eB.symm_apply_apply)) k⟩

private lemma ext_subsingleton_of_shortExact_left {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (Y : ModuleCat.{u} R) (k : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{u} S.X₁ Y k))
    (h3 : Subsingleton (Abelian.Ext.{u} S.X₃ Y k)) :
    Subsingleton (Abelian.Ext.{u} S.X₂ Y k) := by
  refine ⟨fun e₁ e₂ => sub_eq_zero.mp ?_⟩
  have hpre : (Abelian.Ext.mk₀ S.f).comp (e₁ - e₂) (zero_add k) = 0 := h1.elim _ 0
  obtain ⟨e₃, he₃⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS Y (e₁ - e₂) hpre
  rw [h3.elim e₃ 0, Abelian.Ext.comp_zero] at he₃; exact he₃.symm

private lemma ext_subsingleton_of_shortExact_right {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (k : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{u} X S.X₁ k))
    (h3 : Subsingleton (Abelian.Ext.{u} X S.X₃ k)) :
    Subsingleton (Abelian.Ext.{u} X S.X₂ k) := by
  refine ⟨fun e₁ e₂ => sub_eq_zero.mp ?_⟩
  have hpost : (e₁ - e₂).comp (Abelian.Ext.mk₀ S.g) (add_zero k) = 0 := h3.elim _ 0
  obtain ⟨e₀, he₀⟩ := Abelian.Ext.covariant_sequence_exact₂ X hS (e₁ - e₂) hpost
  rw [h1.elim e₀ 0, Abelian.Ext.zero_comp] at he₀; exact he₀.symm

private lemma prod_shortExact {R : Type u} [Ring R]
    (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    (ShortComplex.moduleCatMk (inl R A B) (snd R A B)
      (LinearMap.ext fun _ => rfl)).ShortExact :=
  mkShortExact _ _ _
    (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
    (fun ab h => ⟨ab.1, Prod.ext rfl h.symm⟩)

private lemma ext_prod_left_subsingleton {R : Type u} [Ring R]
    (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (Y : ModuleCat.{u} R) (k : ℕ)
    (hA : Subsingleton (Abelian.Ext.{u} (of R A) Y k))
    (hB : Subsingleton (Abelian.Ext.{u} (of R B) Y k)) :
    Subsingleton (Abelian.Ext.{u} (of R (A × B)) Y k) :=
  ext_subsingleton_of_shortExact_left (prod_shortExact A B) Y k hA hB

private lemma ext_prod_right_subsingleton {R : Type u} [Ring R]
    (X : ModuleCat.{u} R)
    (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (k : ℕ)
    (hA : Subsingleton (Abelian.Ext.{u} X (of R A) k))
    (hB : Subsingleton (Abelian.Ext.{u} X (of R B) k)) :
    Subsingleton (Abelian.Ext.{u} X (of R (A × B)) k) :=
  ext_subsingleton_of_shortExact_right X (prod_shortExact A B) k hA hB

private lemma ext_punit_left_subsingleton {R : Type u} [Ring R]
    (Y : ModuleCat.{u} R) (k : ℕ) :
    Subsingleton (Abelian.Ext.{u} (of R PUnit.{u + 1}) Y k) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hz : (0 : of R PUnit.{u + 1} ⟶ of R PUnit.{u + 1}) = 𝟙 _ :=
    hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h : ∀ e : Abelian.Ext.{u} (of R PUnit.{u + 1}) Y k, e = 0 := fun e => by
    rw [← Abelian.Ext.mk₀_id_comp e, ← hz, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  rw [h e₁, h e₂]

private lemma ext_punit_right_subsingleton {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) (k : ℕ) :
    Subsingleton (Abelian.Ext.{u} X (of R PUnit.{u + 1}) k) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hz : (0 : of R PUnit.{u + 1} ⟶ of R PUnit.{u + 1}) = 𝟙 _ :=
    hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h : ∀ e : Abelian.Ext.{u} X (of R PUnit.{u + 1}) k, e = 0 := fun e => by
    rw [← Abelian.Ext.comp_mk₀_id e, ← hz, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  rw [h e₁, h e₂]

private lemma ext_pi_subsingleton_iff {R : Type u} [Ring R]
    {ι κ : Type} [Finite ι] [Finite κ]
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (G : κ → Type u) [∀ j, AddCommGroup (G j)] [∀ j, Module R (G j)] (k : ℕ) :
    Subsingleton (Abelian.Ext.{u}
      (of R ((i : ι) → F i)) (of R ((j : κ) → G j)) k) ↔
      ∀ (i : ι) (j : κ),
        Subsingleton (Abelian.Ext.{u} (of R (F i)) (of R (G j)) k) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine ⟨fun hsub i j => ?_, fun hall => ?_⟩
  · let inF : F i →ₗ[R] ((a : ι) → F a) := LinearMap.single R F i
    let prF : ((a : ι) → F a) →ₗ[R] F i := proj i
    let inG : G j →ₗ[R] ((b : κ) → G b) := LinearMap.single R G j
    let prG : ((b : κ) → G b) →ₗ[R] G j := proj j
    exact ext_subsingleton_of_retract
      (ofHom inF) (ofHom prF) (by ext x; simp [inF, prF])
      (ofHom inG) (ofHom prG) (by ext y; simp [inG, prG]) k hsub
  · have hleft : ∀ (A : Finset ι) (Y : ModuleCat.{u} R),
        (∀ i ∈ A, Subsingleton (Abelian.Ext.{u} (of R (F i)) Y k)) →
        Subsingleton (Abelian.Ext.{u} (of R ((i : A) → F i.1)) Y k) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro Y _
        let e : ((i : (∅ : Finset ι)) → F i.1) ≃ₗ[R] PUnit.{u + 1} :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ i => False.elim (notMem_empty i.1 i.2)
            left_inv := fun f => funext fun i => False.elim (notMem_empty i.1 i.2)
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact (ext_ss_congr e (LinearEquiv.refl R Y) k).mpr
          (ext_punit_left_subsingleton Y k)
      | @insert a s has ih =>
        intro Y hY
        let e : ((i : (insert a s : Finset ι)) → F i.1) ≃ₗ[R]
            (F a × ((i : s) → F i.1)) :=
          { toFun := fun f => (f ⟨a, mem_insert_self a s⟩,
              fun i => f ⟨i.1, mem_insert_of_mem i.2⟩)
            invFun := fun p i =>
              if h : i.1 = a then Eq.rec (motive := fun x _ => F x) p.1 h.symm
              else p.2 ⟨i.1, (mem_insert.mp i.2).resolve_left h⟩
            left_inv := fun f => funext fun i => by
              cases i with
              | mk x hx =>
                by_cases h : x = a
                · subst h; simp
                · simp [h]
            right_inv := fun p => Prod.ext (by simp)
              (funext fun i => dif_neg (fun h : i.1 = a => has (h ▸ i.2)))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact (ext_ss_congr e (LinearEquiv.refl R Y) k).mpr
          (ext_prod_left_subsingleton (F a) ((i : s) → F i.1) Y k
            (hY a (mem_insert_self a s))
            (ih Y fun i hi => hY i (mem_insert_of_mem hi)))
    have hright : ∀ (X : ModuleCat.{u} R) (B : Finset κ),
        (∀ j ∈ B, Subsingleton (Abelian.Ext.{u} X (of R (G j)) k)) →
        Subsingleton (Abelian.Ext.{u} X (of R ((j : B) → G j.1)) k) := by
      intro X B
      induction B using Finset.induction_on with
      | empty =>
        intro _
        let e : ((j : (∅ : Finset κ)) → G j.1) ≃ₗ[R] PUnit.{u + 1} :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ j => False.elim (notMem_empty j.1 j.2)
            left_inv := fun f => funext fun j => False.elim (notMem_empty j.1 j.2)
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact (ext_ss_congr (LinearEquiv.refl R X) e k).mpr
          (ext_punit_right_subsingleton X k)
      | @insert b s hbs ih =>
        intro hX
        let e : ((j : (insert b s : Finset κ)) → G j.1) ≃ₗ[R]
            (G b × ((j : s) → G j.1)) :=
          { toFun := fun f => (f ⟨b, mem_insert_self b s⟩,
              fun j => f ⟨j.1, mem_insert_of_mem j.2⟩)
            invFun := fun p j =>
              if h : j.1 = b then Eq.rec (motive := fun x _ => G x) p.1 h.symm
              else p.2 ⟨j.1, (mem_insert.mp j.2).resolve_left h⟩
            left_inv := fun f => funext fun j => by
              cases j with
              | mk x hx =>
                by_cases h : x = b
                · subst h; simp
                · simp [h]
            right_inv := fun p => Prod.ext (by simp)
              (funext fun j => dif_neg (fun h : j.1 = b => hbs (h ▸ j.2)))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact (ext_ss_congr (LinearEquiv.refl R X) e k).mpr
          (ext_prod_right_subsingleton X (G b) ((j : s) → G j.1) k
            (hX b (mem_insert_self b s))
            (ih fun j hj => hX j (mem_insert_of_mem hj)))
    let eF : ((i : ι) → F i) ≃ₗ[R] ((i : (univ : Finset ι)) → F i.1) :=
      { toFun := fun f i => f i.1
        invFun := fun f i => f ⟨i, mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eG : ((j : κ) → G j) ≃ₗ[R] ((j : (univ : Finset κ)) → G j.1) :=
      { toFun := fun f j => f j.1
        invFun := fun f j => f ⟨j, mem_univ j⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (ext_ss_congr eF eG k).mpr
      (hleft univ _ fun i _ => hright _ univ fun j _ => hall i j)

private lemma ext_setMod_subsingleton_iff (K : Type u) [Field K] {n l : ℕ} (hl : 1 ≤ l)
    (S₁ S₂ : Finset (IPar n l)) {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (Abelian.Ext.{u}
      (of (Nak K n l) (setMod K n l S₁))
      (of (Nak K n l) (setMod K n l S₂)) k) ↔
      ∀ I ∈ S₁, ∀ J ∈ S₂, ¬extNonzero I J k := by
  refine (ext_pi_subsingleton_iff
    (fun i : S₁ => IMod K n l i.1) (fun j : S₂ => IMod K n l j.1) k).trans ?_
  refine ⟨fun h I hI J hJ =>
      (ext_imod_subsingleton_iff K hl I J k hk).mp (h ⟨I, hI⟩ ⟨J, hJ⟩),
    fun h i j => (ext_imod_subsingleton_iff K hl i.1 j.1 k hk).mpr (h i.1 i.2 j.1 j.2)⟩

private lemma not_extNonzero_of_gt_gldim {n l : ℕ} (hl : 2 ≤ l)
    (I J : IPar n l) {k : ℕ} (hk : gldimF n l < k) :
    ¬extNonzero I J k := by
  have hsub : Subsingleton (Abelian.Ext.{0}
      (of (Nak ℚ n l) (IMod ℚ n l I))
      (of (Nak ℚ n l) (IMod ℚ n l J)) k) := by
    have _ : HasProjectiveDimensionLE
        (of (Nak ℚ n l) (IMod ℚ n l I)) (gldimF n l) :=
      hasProjDimLE_all ℚ hl _
    exact ⟨fun e₁ e₂ =>
      (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₁ (gldimF n l + 1) hk).trans
        (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e₂ (gldimF n l + 1) hk).symm⟩
  exact (ext_imod_subsingleton_iff ℚ (by omega) I J k (by omega)).mp hsub

private def IsTiltingSet (n l : ℕ) (S : Finset (IPar n l)) : Prop :=
  S.card = n ∧ ∀ I ∈ S, ∀ J ∈ S, ∀ k : ℕ, 1 ≤ k → ¬extNonzero I J k

private lemma isGeneralisedTilting_iff_tiltingSet (K : Type u) [Field K] {n l : ℕ}
    (hl : 2 ≤ l) (hln : l ≤ n) (M : ModuleCat.{u} (Nak K n l)) :
    IsGeneralisedTilting K n l M ↔
      ∃ S : Finset (IPar n l), IsTiltingSet n l S ∧
        Nonempty (setMod K n l S ≃ₗ[Nak K n l] (M : Type u)) := by
  have hg : globalDim (Nak K n l) = gldimF n l :=
    (globalDim_nakayamaAlgebra K n l hl hln).2
  refine ⟨fun ⟨hbas, hext⟩ => ?_, fun ⟨S, ⟨hcard, hort⟩, ⟨e⟩⟩ => ?_⟩
  · obtain ⟨S, hcard, ⟨e⟩⟩ := (isBasicWithSummands_iff_setMod (by omega) M).mp hbas
    refine ⟨S, ⟨hcard, fun I hI J hJ k hk => ?_⟩, ⟨e⟩⟩
    by_cases hkg : k ≤ gldimF n l
    · have hsub : Subsingleton (Abelian.Ext.{u}
          (of (Nak K n l) (setMod K n l S))
          (of (Nak K n l) (setMod K n l S)) k) :=
        (ext_ss_congr e e k).mpr (hext k hk (hg ▸ hkg))
      exact (ext_setMod_subsingleton_iff K (by omega) S S hk).mp hsub I hI J hJ
    · exact not_extNonzero_of_gt_gldim hl I J (lt_of_not_ge hkg)
  · refine ⟨(isBasicWithSummands_iff_setMod (by omega) M).mpr ⟨S, hcard, ⟨e⟩⟩,
      fun k hk _ => (ext_ss_congr e e k).mp
        ((ext_setMod_subsingleton_iff K (by omega) S S hk).mpr
          fun I hI J hJ => hort I hI J hJ k hk)⟩

private noncomputable def tiltingQuotientEquivTiltingSet (K : Type u) [Field K] {n l : ℕ}
    (hl : 2 ≤ l) (hln : l ≤ n) :
    Quotient (tiltingSetoid K n l) ≃ {S : Finset (IPar n l) // IsTiltingSet n l S} := by
  have hex : ∀ X : {M : ModuleCat.{u} (Nak K n l) // IsGeneralisedTilting K n l M},
      ∃ S : {S : Finset (IPar n l) // IsTiltingSet n l S},
        Nonempty (setMod K n l S.1 ≃ₗ[Nak K n l] (X.1 : Type u)) := fun X => by
    obtain ⟨S, hS, he⟩ := (isGeneralisedTilting_iff_tiltingSet K hl hln X.1).mp X.2
    exact ⟨⟨S, hS⟩, he⟩
  refine
    { toFun := Quotient.lift (fun X => Classical.choose (hex X)) fun X Y ⟨eXY⟩ =>
        Subtype.ext ((setMod_iso_iff _ _).mp
          ⟨((Classical.choose_spec (hex X)).some.trans eXY).trans
            (Classical.choose_spec (hex Y)).some.symm⟩)
      invFun := fun S => Quotient.mk (tiltingSetoid K n l)
        ⟨of (Nak K n l) (setMod K n l S.1), (isGeneralisedTilting_iff_tiltingSet K hl hln _).mpr
            ⟨S.1, S.2, ⟨LinearEquiv.refl _ _⟩⟩⟩
      left_inv := Quotient.ind fun X => Quotient.sound
        (Classical.choose_spec (hex X))
      right_inv := fun S => Subtype.ext ((setMod_iso_iff _ _).mp
        (Classical.choose_spec (hex _))) }

/-! #### Residue-height bijection from tilting sets to `GradedNoncrossingTree n l` -/

private def isPI {n : ℕ} (l : ℕ) (I : IPar n l) : Prop :=
  I.b + 1 = I.a + l

private instance instDecidableIsProjInj {n l : ℕ} (I : IPar n l) :
    Decidable (isPI l I) :=
  inferInstanceAs (Decidable (I.b + 1 = I.a + l))

private def piSet (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) : Finset (IPar n l) :=
  (range (n - l + 1)).attach.map
    ⟨fun a => ⟨a.1, a.1 + l - 1, by omega,
        by have := mem_range.mp a.2; omega, by omega⟩,
     fun a₁ a₂ h => Subtype.ext (congrArg IPar.a h)⟩

private lemma card_projInjSet {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) :
    (piSet n l hl hln).card = n - l + 1 := by
  simp [piSet]

private lemma mem_piSet {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) (I : IPar n l) :
    I ∈ piSet n l hl hln ↔ isPI l I := by
  simp only [piSet, mem_map, mem_attach, true_and, Subtype.exists, mem_range, isPI]
  refine ⟨?_, fun h => ⟨I.a, by have := I.hb; omega,
    ipar_ext rfl (by change I.a + l - 1 = I.b; omega)⟩⟩
  rintro ⟨a, _, rfl⟩
  change a + l - 1 + 1 = a + l; omega

private lemma not_extNonzero_of_projInj_left {n l : ℕ} {I : IPar n l}
    (hI : isPI l I) (J : IPar n l) :
    ∀ k : ℕ, 1 ≤ k → ¬extNonzero I J k
  | 1, _ => by
      have hnp : ¬(I.b < min (I.a + l - 1) (n - 1)) := by
        rw [isPI] at hI; have := I.hb; omega
      simp [extNonzero, hnp]
  | k + 2, _ => by
      have hnp : ¬(I.b < min (I.a + l - 1) (n - 1)) := by
        rw [isPI] at hI; have := I.hb; omega
      simp [extNonzero, hnp]

private lemma not_extNonzero_of_projInj_right {n l : ℕ} (I : IPar n l)
    {J : IPar n l} (hJ : isPI l J) :
    ∀ k : ℕ, ¬extNonzero I J k
  | 0 => id
  | 1 => by
      rw [extNonzero]
      split_ifs with hnp
      · rw [isPI] at hJ; omega
      · exact id
  | k + 2 => by
      rw [extNonzero]
      split_ifs with hnp
      · exact not_extNonzero_of_projInj_right (syzParam I hnp) hJ (k + 1)
      · exact id

private def IsValidArc (n l : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 < e.2.1 ∧ e.2.1 < l ∧ e.2.2 ≤ arcCap (n / l) (n % l) e.1 e.2.1

private lemma fromArc_bounds {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) {e : ℕ × ℕ × ℕ}
    (he : IsValidArc n l e) :
    let u := e.2.2 / 2
    if e.2.2 % 2 = 0 then u * l + e.1 ≤ u * l + e.2.1 - 1 ∧ u * l + e.2.1 - 1 < n
    else u * l + e.2.1 ≤ (u + 1) * l + e.1 - 1 ∧ (u + 1) * l + e.1 - 1 < n := by
  rcases e with ⟨x, y, h⟩
  dsimp only [IsValidArc, arcCap] at he ⊢; obtain ⟨hxy, hyl, hcap⟩ := he
  have hdiv : n = (n / l) * l + n % l := by rw [mul_comm]; exact (Nat.div_add_mod n l).symm
  have hmod : n % l < l := Nat.mod_lt n (by omega)
  have hq1 : 1 ≤ n / l := Nat.div_pos hln (by omega)
  have hnn : 0 ≤ (h / 2) * l := Nat.zero_le _
  have hnn1 : (h / 2 + 1) * l = (h / 2) * l + l := by rw [Nat.add_mul, one_mul]
  split_ifs with hpar
  · refine ⟨by omega, ?_⟩
    by_cases hyr : y ≤ n % l
    · rw [if_pos hyr] at hcap
      have hu : h / 2 ≤ n / l := by omega
      have hmul : (h / 2) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hu; omega
    · rw [if_neg hyr] at hcap
      have hu : h / 2 + 1 ≤ n / l := by split_ifs at hcap <;> omega
      have hmul : (h / 2 + 1) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hu; omega
  · refine ⟨by omega, ?_⟩
    by_cases hxr : x ≤ n % l
    · have hu : h / 2 + 1 ≤ n / l := by split_ifs at hcap <;> omega
      have hmul : (h / 2 + 1) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hu; omega
    · have hyr : ¬(y ≤ n % l) := by omega
      rw [if_neg hyr, if_neg hxr] at hcap
      have hu : h / 2 + 2 ≤ n / l := by omega
      have hmul : (h / 2 + 2) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hu
      have hmul' : (h / 2) * l + l + l ≤ (n / l) * l := by
        rwa [show h / 2 + 2 = (h / 2 + 1) + 1 by omega, Nat.add_mul, one_mul, hnn1] at hmul
      omega

private def fromArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) (e : ℕ × ℕ × ℕ)
    (he : IsValidArc n l e) : IPar n l :=
  let hb := fromArc_bounds hl hln he
  if hpar : e.2.2 % 2 = 0 then
    ⟨(e.2.2 / 2) * l + e.1, (e.2.2 / 2) * l + e.2.1 - 1,
      by simp only [hpar, ↓reduceIte] at hb; exact hb.1,
      by simp only [hpar, ↓reduceIte] at hb; exact hb.2,
      by have := he.1; have := he.2.1; omega⟩
  else
    ⟨(e.2.2 / 2) * l + e.2.1, (e.2.2 / 2 + 1) * l + e.1 - 1,
      by simp only [hpar, ↓reduceIte] at hb; exact hb.1,
      by simp only [hpar, ↓reduceIte] at hb; exact hb.2,
      by have := he.1; have := he.2.1; rw [Nat.add_mul, one_mul]; omega⟩

private lemma fromArc_not_projInj {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    (e : ℕ × ℕ × ℕ) (he : IsValidArc n l e) :
    ¬isPI l (fromArc hl hln e he) := by
  obtain ⟨hxy, hyl, _⟩ := he; have hnn : 0 ≤ (e.2.2 / 2) * l := Nat.zero_le _
  have hnn1 : (e.2.2 / 2 + 1) * l = (e.2.2 / 2) * l + l := by rw [Nat.add_mul, one_mul]
  unfold fromArc isPI
  split_ifs <;> dsimp <;> omega

private def toArc {n l : ℕ} (I : IPar n l) : ℕ × ℕ × ℕ :=
  if I.a / l = (I.b + 1) / l then
    (I.a % l, (I.b + 1) % l, 2 * (I.a / l))
  else
    ((I.b + 1) % l, I.a % l, 2 * (I.a / l) + 1)

private lemma toArc_valid {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    (I : IPar n l) (hI : ¬isPI l I) :
    IsValidArc n l (toArc I) := by
  rw [isPI] at hI
  have hda : I.a = (I.a / l) * l + I.a % l := by
    rw [mul_comm]; exact (Nat.div_add_mod I.a l).symm
  have hdb : I.b + 1 = ((I.b + 1) / l) * l + (I.b + 1) % l := by
    rw [mul_comm]; exact (Nat.div_add_mod (I.b + 1) l).symm
  have hdn : n = (n / l) * l + n % l := by
    rw [mul_comm]; exact (Nat.div_add_mod n l).symm
  have hma : I.a % l < l := Nat.mod_lt I.a (by omega)
  have hmb : (I.b + 1) % l < l := Nat.mod_lt (I.b + 1) (by omega)
  have hmn : n % l < l := Nat.mod_lt n (by omega)
  have hq1 : 1 ≤ n / l := Nat.div_pos hln (by omega)
  have hlen : I.b + 1 < I.a + l := by have := I.hlen; have := I.hab; omega
  have hbn : I.b + 1 ≤ n := I.hb
  unfold toArc IsValidArc arcCap
  by_cases huv : I.a / l = (I.b + 1) / l
  · simp only [huv, ↓reduceIte]
    refine ⟨by rw [huv] at hda; have := I.hab; omega, hmb, ?_⟩
    have hle : (I.b + 1) / l ≤ n / l := Nat.div_le_div_right hbn
    have hmul : ((I.b + 1) / l) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hle
    split_ifs with hbr hmr
    · omega
    · have hne : (I.b + 1) / l ≠ n / l := fun heq => by rw [heq] at hdb; omega
      omega
    · have hne : (I.b + 1) / l ≠ n / l := fun heq => by rw [heq] at hdb; omega
      omega
  · simp only [huv, ↓reduceIte]
    have hv : (I.b + 1) / l = I.a / l + 1 := by
      have h1 : I.a / l ≤ (I.b + 1) / l := Nat.div_le_div_right (by have := I.hab; omega)
      have h2 : (I.b + 1) / l ≤ I.a / l + 1 := by
        have := Nat.div_le_div_right (c := l) (le_of_lt hlen)
        rwa [Nat.add_div_right _ (by omega)] at this
      omega
    have hmulv : ((I.b + 1) / l) * l = (I.a / l) * l + l := by
      rw [hv, Nat.add_mul, one_mul]
    refine ⟨by omega, hma, ?_⟩
    have hle : I.a / l + 1 ≤ n / l := by
      rw [← hv]; exact Nat.div_le_div_right hbn
    split_ifs with har hbr
    · omega
    · omega
    · have hne : I.a / l + 1 ≠ n / l := fun heq => by
        rw [← hv] at heq; rw [heq] at hdb; omega
      omega

private lemma fromArc_toArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    (I : IPar n l) (hI : ¬isPI l I) :
    fromArc hl hln (toArc I) (toArc_valid hl hln I hI) = I := by
  have hda : I.a = (I.a / l) * l + I.a % l := by
    rw [mul_comm]; exact (Nat.div_add_mod I.a l).symm
  have hdb : I.b + 1 = ((I.b + 1) / l) * l + (I.b + 1) % l := by
    rw [mul_comm]; exact (Nat.div_add_mod (I.b + 1) l).symm
  have hlen : I.b + 1 < I.a + l := by
    rw [isPI] at hI; have := I.hlen; have := I.hab; omega
  have hnn : 0 ≤ (I.a / l) * l := Nat.zero_le _
  by_cases huv : I.a / l = (I.b + 1) / l
  · have hta : toArc I = (I.a % l, (I.b + 1) % l, 2 * (I.a / l)) := if_pos huv
    have hpar : (toArc I).2.2 % 2 = 0 := by rw [hta]; exact Nat.mul_mod_right 2 _
    have hdiv2 : (2 * (I.a / l)) / 2 = I.a / l := Nat.mul_div_right _ (by omega)
    apply ipar_ext
    · rw [fromArc, dif_pos hpar]; dsimp only; rw [hta]; dsimp only; rw [hdiv2]; omega
    · rw [fromArc, dif_pos hpar]; dsimp only; rw [hta]; dsimp only; rw [hdiv2]
      rw [← huv] at hdb; omega
  · have hv : (I.b + 1) / l = I.a / l + 1 := by
      have h1 : I.a / l ≤ (I.b + 1) / l := Nat.div_le_div_right (by have := I.hab; omega)
      have h2 : (I.b + 1) / l ≤ I.a / l + 1 := by
        have := Nat.div_le_div_right (c := l) (le_of_lt hlen)
        rwa [Nat.add_div_right _ (by omega)] at this
      omega
    have hta : toArc I = ((I.b + 1) % l, I.a % l, 2 * (I.a / l) + 1) := if_neg huv
    have hpar : ¬((toArc I).2.2 % 2 = 0) := by rw [hta]; simp [Nat.add_mod]
    have hdiv2 : (2 * (I.a / l) + 1) / 2 = I.a / l := by omega
    apply ipar_ext
    · rw [fromArc, dif_neg hpar]; dsimp only; rw [hta]; dsimp only; rw [hdiv2]; omega
    · rw [fromArc, dif_neg hpar]; dsimp only; rw [hta]; dsimp only; rw [hdiv2]
      rw [hv] at hdb; rw [Nat.add_mul, one_mul] at hdb ⊢; omega

private lemma toArc_fromArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    (e : ℕ × ℕ × ℕ) (he : IsValidArc n l e) :
    toArc (fromArc hl hln e he) = e := by
  rcases e with ⟨x, y, h⟩
  dsimp only [IsValidArc] at he; obtain ⟨hxy, hyl, _⟩ := he; have hxl : x < l := lt_trans hxy hyl
  have hdiv_add : ∀ u z : ℕ, z < l → (u * l + z) / l = u ∧ (u * l + z) % l = z := fun u z hz => by
    rw [mul_comm u l]
    exact ⟨by rw [mul_add_div (by omega), div_eq_of_lt hz, add_zero],
      by rw [mul_add_mod, mod_eq_of_lt hz]⟩
  have hnn : 0 ≤ (h / 2) * l := Nat.zero_le _
  have hhd : 2 * (h / 2) + h % 2 = h := Nat.div_add_mod h 2
  have hhm : h % 2 < 2 := Nat.mod_lt h (by omega)
  unfold fromArc toArc
  by_cases hpar : h % 2 = 0
  · simp only [hpar, ↓reduceDIte]
    have hbp1 : (h / 2) * l + y - 1 + 1 = (h / 2) * l + y := by omega
    rw [hbp1, (hdiv_add (h / 2) x hxl).1, (hdiv_add (h / 2) x hxl).2,
      (hdiv_add (h / 2) y hyl).1, (hdiv_add (h / 2) y hyl).2, if_pos rfl]
    have hh0 : 2 * (h / 2) = h := by omega
    exact Prod.ext rfl (Prod.ext rfl hh0)
  · simp only [hpar, ↓reduceDIte]
    have hbp1 : (h / 2 + 1) * l + x - 1 + 1 = (h / 2 + 1) * l + x := by
      rw [Nat.add_mul, one_mul]; omega
    rw [hbp1, (hdiv_add (h / 2) y hyl).1, (hdiv_add (h / 2) y hyl).2,
      (hdiv_add (h / 2 + 1) x hxl).1, (hdiv_add (h / 2 + 1) x hxl).2, if_neg (by omega)]
    have hh1 : 2 * (h / 2) + 1 = h := by omega
    exact Prod.ext rfl (Prod.ext rfl hh1)

private lemma syzParam_fromArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    {e : ℕ × ℕ × ℕ} (he : IsValidArc n l e)
    (he' : IsValidArc n l (e.1, e.2.1, e.2.2 + 1)) :
    ∃ hnp : (fromArc hl hln e he).b < min ((fromArc hl hln e he).a + l - 1) (n - 1),
      syzParam (fromArc hl hln e he) hnp = fromArc hl hln (e.1, e.2.1, e.2.2 + 1) he' := by
  rcases e with ⟨x, y, h⟩
  dsimp only [IsValidArc] at he he'; have hxy : x < y := he.1; have hyl : y < l := he.2.1
  have hnn : 0 ≤ (h / 2) * l := Nat.zero_le _
  have hI' := fromArc_bounds hl hln (e := (x, y, h + 1)) he'; dsimp only at hI' he' ⊢
  by_cases hpar : h % 2 = 0
  · have hpar' : ¬((h + 1) % 2 = 0) := by omega
    have hdiv' : (h + 1) / 2 = h / 2 := by omega
    simp only [hpar', ↓reduceIte, hdiv'] at hI'
    have hnp : (fromArc hl hln (x, y, h) he).b <
        min ((fromArc hl hln (x, y, h) he).a + l - 1) (n - 1) := by
      simp only [fromArc, hpar, ↓reduceDIte]; rw [Nat.add_mul, one_mul] at hI'; omega
    refine ⟨hnp, ipar_ext ?_ ?_⟩ <;>
      simp only [syzParam, fromArc, hpar, hpar', ↓reduceDIte, hdiv']
    · omega
    · rw [Nat.add_mul, one_mul] at hI' ⊢; omega
  · have hpar' : (h + 1) % 2 = 0 := by omega
    have hdiv' : (h + 1) / 2 = h / 2 + 1 := by omega
    simp only [hpar', ↓reduceIte, hdiv'] at hI'
    have hnp : (fromArc hl hln (x, y, h) he).b <
        min ((fromArc hl hln (x, y, h) he).a + l - 1) (n - 1) := by
      simp only [fromArc, hpar, ↓reduceDIte]; rw [Nat.add_mul, one_mul] at hI' ⊢; omega
    refine ⟨hnp, ipar_ext ?_ ?_⟩ <;>
      simp only [syzParam, fromArc, hpar, hpar', ↓reduceDIte, hdiv'] <;>
      rw [Nat.add_mul, one_mul] at hI' ⊢ <;> omega

private lemma extNonzero_one_fromArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    {e₁ e₂ : ℕ × ℕ × ℕ} (he₁ : IsValidArc n l e₁) (he₂ : IsValidArc n l e₂) :
    extNonzero (fromArc hl hln e₁ he₁) (fromArc hl hln e₂ he₂) 1 ↔
      (e₂.2.2 = e₁.2.2 ∧ e₁.1 < e₂.1 ∧ e₂.1 ≤ e₁.2.1 ∧ e₁.2.1 < e₂.2.1) ∨
      (e₂.2.2 = e₁.2.2 + 1 ∧ e₂.1 ≤ e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 ≤ e₁.2.1) := by
  rcases e₁ with ⟨x₁, y₁, h₁⟩
  rcases e₂ with ⟨x₂, y₂, h₂⟩
  dsimp only [IsValidArc] at he₁ he₂; have h1x : x₁ < y₁ := he₁.1; have h1y : y₁ < l := he₁.2.1
  have h2x : x₂ < y₂ := he₂.1; have h2y : y₂ < l := he₂.2.1
  have hb₁ := (fromArc hl hln (x₁, y₁, h₁) he₁).hb
  have hb₂ := (fromArc hl hln (x₂, y₂, h₂) he₂).hb
  have hmul_iff : ∀ a b : ℕ, a < b → a * l + l ≤ b * l := fun a b hab => by
    have := Nat.mul_le_mul_right l (show a + 1 ≤ b by omega)
    rwa [Nat.add_mul, one_mul] at this
  have hmul_eq : ∀ a b : ℕ, a * l < b * l + l → b * l < a * l + l → a = b := fun a b h1 h2 => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmul_iff a b h; omega
    · have := hmul_iff b a h; omega
  have hd1 : 2 * (h₁ / 2) + h₁ % 2 = h₁ := Nat.div_add_mod h₁ 2
  have hd2 : 2 * (h₂ / 2) + h₂ % 2 = h₂ := Nat.div_add_mod h₂ 2
  have hm1 : h₁ % 2 < 2 := Nat.mod_lt h₁ (by omega)
  have hm2 : h₂ % 2 < 2 := Nat.mod_lt h₂ (by omega)
  rw [extNonzero]
  by_cases hp₁ : h₁ % 2 = 0 <;> by_cases hp₂ : h₂ % 2 = 0 <;>
    simp only [fromArc, hp₁, hp₂, ↓reduceDIte, Nat.add_mul, one_mul] at hb₁ hb₂ ⊢ <;>
    (have hn1 : 0 ≤ (h₁ / 2) * l := Nat.zero_le _
     have hn2 : 0 ≤ (h₂ / 2) * l := Nat.zero_le _
     have hu_subst : ∀ {a b : ℕ}, a = b → a * l = b * l := fun h => congrArg (· * l) h)
  · split_ifs with hnp
    · refine ⟨fun ⟨ha, hb, hc, _⟩ => ?_, ?_⟩
      · have hu := hmul_eq (h₁ / 2) (h₂ / 2) (by omega) (by omega)
        have hmul := hu_subst hu
        have hh : h₂ = h₁ := by have h2 := congrArg (2 * ·) hu; omega
        left; exact ⟨hh, by omega, by omega, by omega⟩
      · rintro (⟨hh, _, _, _⟩ | ⟨hh, _⟩)
        · have := hu_subst (congrArg (· / 2) hh); omega
        · omega
    · refine ⟨False.elim, ?_⟩
      rintro (⟨hh, _, _, _⟩ | ⟨hh, _⟩)
      · have := hu_subst (congrArg (· / 2) hh); omega
      · omega
  · split_ifs with hnp
    · refine ⟨fun ⟨ha, hb, _, hd⟩ => ?_, ?_⟩
      · have hu := hmul_eq (h₁ / 2) (h₂ / 2) (by omega) (by omega)
        have hmul := hu_subst hu
        have hh : h₂ = h₁ + 1 := by have h2 := congrArg (2 * ·) hu; omega
        right; exact ⟨hh, by omega, by omega, by omega⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _, _, _⟩)
        · omega
        · have := hu_subst (show h₂ / 2 = h₁ / 2 by omega); omega
    · refine ⟨False.elim, ?_⟩
      rintro (⟨hh, _⟩ | ⟨hh, _, _, _⟩)
      · omega
      · have := hu_subst (show h₂ / 2 = h₁ / 2 by omega); omega
  · split_ifs with hnp
    · refine ⟨fun ⟨ha, hb, hc, hd⟩ => ?_, ?_⟩
      · have hu : h₂ / 2 = h₁ / 2 + 1 := hmul_eq (h₂ / 2) (h₁ / 2 + 1)
          (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega)
        have : (h₂ / 2) * l = (h₁ / 2) * l + l := by rw [hu, Nat.add_mul, one_mul]
        right; omega
      · rintro (⟨hh, _⟩ | ⟨hh, _, _, _⟩)
        · omega
        · have hu : h₂ / 2 = h₁ / 2 + 1 := by omega
          have : (h₂ / 2) * l = (h₁ / 2) * l + l := by rw [hu, Nat.add_mul, one_mul]
          omega
    · refine ⟨False.elim, ?_⟩
      rintro (⟨hh, _⟩ | ⟨hh, _, _, _⟩)
      · omega
      · have hu : h₂ / 2 = h₁ / 2 + 1 := by omega
        have : (h₂ / 2) * l = (h₁ / 2) * l + l := by rw [hu, Nat.add_mul, one_mul]
        omega
  · split_ifs with hnp
    · refine ⟨fun ⟨ha, hb, hc, hd⟩ => ?_, ?_⟩
      · have hu := hmul_eq (h₁ / 2) (h₂ / 2) (by omega) (by omega)
        have hmul := hu_subst hu
        have hh : h₂ = h₁ := by have h2 := congrArg (2 * ·) hu; omega
        left; exact ⟨hh, by omega, by omega, by omega⟩
      · rintro (⟨hh, _, _, _⟩ | ⟨hh, _⟩)
        · have := hu_subst (congrArg (· / 2) hh); omega
        · omega
    · refine ⟨False.elim, ?_⟩
      rintro (⟨hh, _, _, _⟩ | ⟨hh, _⟩)
      · have := hu_subst (congrArg (· / 2) hh); omega
      · omega

private lemma extNonzero_fromArc {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    {e₁ e₂ : ℕ × ℕ × ℕ} (he₁ : IsValidArc n l e₁) (he₂ : IsValidArc n l e₂) :
    ∀ k : ℕ, 1 ≤ k → (extNonzero (fromArc hl hln e₁ he₁) (fromArc hl hln e₂ he₂) k ↔
        (e₂.2.2 + 1 = e₁.2.2 + k ∧ e₁.1 < e₂.1 ∧ e₂.1 ≤ e₁.2.1 ∧ e₁.2.1 < e₂.2.1) ∨
        (e₂.2.2 = e₁.2.2 + k ∧ e₂.1 ≤ e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 ≤ e₁.2.1))
  | 1, _ => by
      simpa [show ∀ a b : ℕ, a + 1 = b + 1 ↔ a = b from fun _ _ => by omega] using
        extNonzero_one_fromArc hl hln he₁ he₂
  | k + 2, _ => by
      by_cases hnext : e₁.2.2 + 1 ≤ arcCap (n / l) (n % l) e₁.1 e₁.2.1
      · have he₁' : IsValidArc n l (e₁.1, e₁.2.1, e₁.2.2 + 1) := ⟨he₁.1, he₁.2.1, hnext⟩
        obtain ⟨hnp, hsyz⟩ := syzParam_fromArc hl hln he₁ he₁'
        rw [extNonzero, dif_pos hnp, hsyz, extNonzero_fromArc hl hln he₁' he₂ (k + 1) (by omega)]
        dsimp only
        exact ⟨fun h => h.imp (fun _ => by omega) (fun _ => by omega),
          fun h => h.imp (fun _ => by omega) (fun _ => by omega)⟩
      · -- vanishes; and the RHS is also `False` by the two-block capacity inequality.
        have hlhs : ¬extNonzero (fromArc hl hln e₁ he₁) (fromArc hl hln e₂ he₂) (k + 2) := by
          rw [extNonzero]
          split_ifs with hnp
          · have hbend : (syzParam (fromArc hl hln e₁ he₁) hnp).b = n - 1 := by
              rcases e₁ with ⟨x₁, y₁, h₁⟩
              have hdn : n = (n / l) * l + n % l := by
                rw [mul_comm]; exact (Nat.div_add_mod n l).symm
              have hmn : n % l < l := Nat.mod_lt n (by omega)
              have hq1 : 1 ≤ n / l := Nat.div_pos hln (by omega)
              have hcap : h₁ = arcCap (n / l) (n % l) x₁ y₁ :=
                le_antisymm he₁.2.2 (by dsimp at hnext; omega)
              have h1x := he₁.1; have h1y := he₁.2.1
              dsimp only [syzParam, fromArc, arcCap] at hnp hcap ⊢
              by_cases hp : h₁ % 2 = 0
              · simp only [hp, ↓reduceDIte] at hnp ⊢
                have hgt : n ≤ (h₁ / 2 + 1) * l + x₁ := by
                  by_cases hyr : y₁ ≤ n % l
                  · rw [if_pos hyr] at hcap
                    have hu : h₁ / 2 = n / l := by omega
                    rw [hu, Nat.add_mul, one_mul]; omega
                  · rw [if_neg hyr] at hcap
                    by_cases hxr : x₁ ≤ n % l
                    · rw [if_pos hxr] at hcap; omega
                    · rw [if_neg hxr] at hcap
                      have hu : h₁ / 2 + 1 = n / l := by omega
                      rw [hu]; omega
                rw [Nat.add_mul, one_mul] at hgt; omega
              · simp only [hp, ↓reduceDIte] at hnp ⊢
                have hgt : n ≤ (h₁ / 2 + 1) * l + y₁ := by
                  by_cases hyr : y₁ ≤ n % l
                  · rw [if_pos hyr] at hcap; omega
                  · rw [if_neg hyr] at hcap
                    by_cases hxr : x₁ ≤ n % l
                    · rw [if_pos hxr] at hcap
                      have hu : h₁ / 2 + 1 = n / l := by omega
                      rw [hu]; omega
                    · rw [if_neg hxr] at hcap; omega
                rw [Nat.add_mul, one_mul] at hgt; omega
            have hnp2 : ¬((syzParam (fromArc hl hln e₁ he₁) hnp).b <
                min ((syzParam (fromArc hl hln e₁ he₁) hnp).a + l - 1) (n - 1)) := by
              rw [hbend]; omega
            cases k <;> simp [extNonzero, hnp2]
          · exact id
        have hrhs : ¬((e₂.2.2 + 1 = e₁.2.2 + (k + 2) ∧
              e₁.1 < e₂.1 ∧ e₂.1 ≤ e₁.2.1 ∧ e₁.2.1 < e₂.2.1) ∨
            (e₂.2.2 = e₁.2.2 + (k + 2) ∧ e₂.1 ≤ e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 ≤ e₁.2.1)) := by
          have hc₁ := he₁.2.2; have hc₂ := he₂.2.2
          have hq1 : 1 ≤ n / l := Nat.div_pos hln (by omega)
          dsimp only [arcCap] at hc₁ hc₂ hnext
          rintro (⟨hh, _, _, _⟩ | ⟨hh, _, _, _⟩) <;>
            split_ifs at hc₁ hc₂ hnext <;> omega
        exact iff_of_false hlhs hrhs

private lemma mutual_ext_zero_iff_arcCompat {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    {e₁ e₂ : ℕ × ℕ × ℕ} (he₁ : IsValidArc n l e₁) (he₂ : IsValidArc n l e₂) (hne : e₁ ≠ e₂) :
    (∀ k : ℕ, 1 ≤ k → ¬extNonzero (fromArc hl hln e₁ he₁) (fromArc hl hln e₂ he₂) k ∧
      ¬extNonzero (fromArc hl hln e₂ he₂) (fromArc hl hln e₁ he₁) k) ↔
    ArcCompat e₁ e₂ := by
  have hpair :
      (∀ k : ℕ, 1 ≤ k → ¬extNonzero (fromArc hl hln e₁ he₁) (fromArc hl hln e₂ he₂) k ∧
        ¬extNonzero (fromArc hl hln e₂ he₂) (fromArc hl hln e₁ he₁) k) ↔
      (e₁.2.2 ≤ e₂.2.2 → ¬(e₁.1 < e₂.1 ∧ e₂.1 ≤ e₁.2.1 ∧ e₁.2.1 < e₂.2.1)) ∧
      (e₁.2.2 < e₂.2.2 → ¬(e₂.1 ≤ e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 ≤ e₁.2.1)) ∧
      (e₂.2.2 ≤ e₁.2.2 → ¬(e₂.1 < e₁.1 ∧ e₁.1 ≤ e₂.2.1 ∧ e₂.2.1 < e₁.2.1)) ∧
      (e₂.2.2 < e₁.2.2 → ¬(e₁.1 ≤ e₂.1 ∧ e₂.1 < e₁.2.1 ∧ e₁.2.1 ≤ e₂.2.1)) := by
    refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ k hk => ⟨?_, ?_⟩⟩
    · intro hle hc
      exact (h (e₂.2.2 - e₁.2.2 + 1) (by omega)).1
        ((extNonzero_fromArc hl hln he₁ he₂ _ (by omega)).mpr (Or.inl ⟨by omega, hc⟩))
    · intro hlt hc
      exact (h (e₂.2.2 - e₁.2.2) (by omega)).1
        ((extNonzero_fromArc hl hln he₁ he₂ _ (by omega)).mpr (Or.inr ⟨by omega, hc⟩))
    · intro hle hc
      exact (h (e₁.2.2 - e₂.2.2 + 1) (by omega)).2
        ((extNonzero_fromArc hl hln he₂ he₁ _ (by omega)).mpr (Or.inl ⟨by omega, hc⟩))
    · intro hlt hc
      exact (h (e₁.2.2 - e₂.2.2) (by omega)).2
        ((extNonzero_fromArc hl hln he₂ he₁ _ (by omega)).mpr (Or.inr ⟨by omega, hc⟩))
    · rw [extNonzero_fromArc hl hln he₁ he₂ k hk]
      rintro (⟨hh, hc⟩ | ⟨hh, hc⟩)
      · exact h1 (by omega) hc
      · exact h2 (by omega) hc
    · rw [extNonzero_fromArc hl hln he₂ he₁ k hk]
      rintro (⟨hh, hc⟩ | ⟨hh, hc⟩)
      · exact h3 (by omega) hc
      · exact h4 (by omega) hc
  rw [hpair]
  rcases e₁ with ⟨x₁, y₁, h₁⟩
  rcases e₂ with ⟨x₂, y₂, h₂⟩
  have h1x : x₁ < y₁ := he₁.1; have h2x : x₂ < y₂ := he₂.1
  unfold ArcCompat
  dsimp only at *
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨hd, hc1, hc2, hl1, hl2, hr1, hr2, hs1, hs2⟩ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; have hx : x₁ = x₂ := congrArg Prod.fst heq
      have hy : y₁ = y₂ := congrArg Prod.snd heq; subst hx; subst hy
      have hh : h₁ ≠ h₂ := fun hh => hne (by subst hh; rfl)
      rcases lt_or_gt_of_ne hh with hlt | hlt
      · exact h2 hlt ⟨le_rfl, h1x, le_rfl⟩
      · exact h4 hlt ⟨le_rfl, h1x, le_rfl⟩
    · intro ⟨a, b, c⟩
      rcases le_or_gt h₁ h₂ with h | h
      · exact h1 h ⟨a, le_of_lt b, c⟩
      · exact h4 h ⟨le_of_lt a, b, le_of_lt c⟩
    · intro ⟨a, b, c⟩
      rcases le_or_gt h₂ h₁ with h | h
      · exact h3 h ⟨a, le_of_lt b, c⟩
      · exact h2 h ⟨le_of_lt a, b, le_of_lt c⟩
    · intro hx hy; by_contra h; exact h4 (by omega) ⟨by omega, by omega, by omega⟩
    · intro hx hy; by_contra h; exact h2 (by omega) ⟨by omega, by omega, by omega⟩
    · intro hy hx; by_contra h; exact h4 (by omega) ⟨by omega, by omega, by omega⟩
    · intro hy hx; by_contra h; exact h2 (by omega) ⟨by omega, by omega, by omega⟩
    · intro hs; by_contra h; exact h1 (by omega) ⟨by omega, by omega, by omega⟩
    · intro hs; by_contra h; exact h3 (by omega) ⟨by omega, by omega, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hle ⟨a, b, c⟩
      rcases lt_or_eq_of_le b with hlt | heq
      · exact hc1 ⟨a, hlt, c⟩
      · exact absurd (hs1 heq.symm) (by omega)
    · intro hlt ⟨a, b, c⟩
      rcases lt_or_eq_of_le a with ha | rfl
      · rcases lt_or_eq_of_le c with hc | rfl
        · exact hc2 ⟨ha, b, hc⟩
        · exact absurd (hr2 rfl ha) (by omega)
      · rcases lt_or_eq_of_le c with hc | rfl
        · exact absurd (hl2 rfl hc) (by omega)
        · exact hd rfl
    · intro hle ⟨a, b, c⟩
      rcases lt_or_eq_of_le b with hlt | heq
      · exact hc2 ⟨a, hlt, c⟩
      · exact absurd (hs2 heq.symm) (by omega)
    · intro hlt ⟨a, b, c⟩
      rcases lt_or_eq_of_le a with ha | rfl
      · rcases lt_or_eq_of_le c with hc | rfl
        · exact hc1 ⟨ha, b, hc⟩
        · exact absurd (hr1 rfl ha) (by omega)
      · rcases lt_or_eq_of_le c with hc | rfl
        · exact absurd (hl1 rfl hc) (by omega)
        · exact hd rfl

private lemma not_extNonzero_self {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n)
    (I : IPar n l) {k : ℕ} (hk : 1 ≤ k) :
    ¬extNonzero I I k := by
  by_cases hI : isPI l I
  · exact not_extNonzero_of_projInj_left hI I k hk
  · have hv := toArc_valid hl hln I hI; have heq := fromArc_toArc hl hln I hI
    conv => enter [1, 1]; rw [← heq]
    conv => enter [1, 2]; rw [← heq]
    rw [extNonzero_fromArc hl hln hv hv k hk]; omega

/-! #### Acyclicity, edge bound, and spanning-tree connectivity for `ArcCompat` sets -/

private lemma arc_symm {e₁ e₂ : ℕ × ℕ × ℕ} (h : ArcCompat e₁ e₂) : ArcCompat e₂ e₁ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; exact ⟨h0.symm, h2, h1, h4, h3, h6, h5, h8, h7⟩

private def ArcAdj (T : Finset (ℕ × ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ h : ℕ, (u, v, h) ∈ T ∨ (v, u, h) ∈ T

private lemma arcAdj_symm {T : Finset (ℕ × ℕ × ℕ)} {u v : ℕ} (h : ArcAdj T u v) :
    ArcAdj T v u :=
  let ⟨c, hc⟩ := h; ⟨c, hc.symm⟩

private lemma arcAdj_ne {T : Finset (ℕ × ℕ × ℕ)} (hord : ∀ e ∈ T, e.1 < e.2.1)
    {u v : ℕ} (h : ArcAdj T u v) : u ≠ v := by
  rcases h with ⟨c, h | h⟩
  · exact ne_of_lt (hord _ h)
  · exact ne_of_gt (hord _ h)

private inductive ArcReach (T : Finset (ℕ × ℕ × ℕ)) : ℕ → ℕ → Prop
  | refl (u : ℕ) : ArcReach T u u
  | step {u v w : ℕ} : ArcAdj T u v → ArcReach T v w → ArcReach T u w

private lemma reach_trans {T : Finset (ℕ × ℕ × ℕ)} {u v w : ℕ}
    (h1 : ArcReach T u v) (h2 : ArcReach T v w) : ArcReach T u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact ArcReach.step hadj (ih h2)

private lemma arcReach_symm {T : Finset (ℕ × ℕ × ℕ)} {u v : ℕ}
    (h : ArcReach T u v) : ArcReach T v u := by
  induction h with
  | refl u => exact ArcReach.refl u
  | step hadj _ ih => exact reach_trans ih (ArcReach.step (arcAdj_symm hadj) (ArcReach.refl _))

private lemma no_cross_edge {T : Finset (ℕ × ℕ × ℕ)}
    (hord : ∀ e ∈ T, e.1 < e.2.1) (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    {a b h₀ u v : ℕ} (he₀ : (a, b, h₀) ∈ T) (hu : a < u ∧ u < b)
    (hadj : ArcAdj T u v) : a ≤ v ∧ v ≤ b := by
  rcases hadj with ⟨h, hmem | hmem⟩
  · have hne : (a, b, h₀) ≠ (u, v, h) := fun heq => by
      have := congrArg Prod.fst heq; dsimp only at this; omega
    have hc := (hcomp _ he₀ _ hmem hne).2.1; have huv : u < v := hord _ hmem; dsimp only at hc
    by_contra hout; exact hc ⟨hu.1, hu.2, by omega⟩
  · have hne : (a, b, h₀) ≠ (v, u, h) := fun heq => by
      have := congrArg (fun p => p.2.1) heq; dsimp only at this; omega
    have hc := (hcomp _ he₀ _ hmem hne).2.2.1; have hvu : v < u := hord _ hmem; dsimp only at hc
    by_contra hout; exact hc ⟨by omega, hu.1, hu.2⟩

private lemma arcReach_exists_simple_path {T : Finset (ℕ × ℕ × ℕ)} {u v : ℕ}
    (h : ArcReach T u v) :
    ∃ p : List ℕ, p.Nodup ∧ p.IsChain (ArcAdj T) ∧ p.head? = some u ∧ p.getLast? = some v := by
  induction h with
  | refl x =>
    exact ⟨[x], List.nodup_singleton x, List.isChain_singleton x, rfl, rfl⟩
  | @step x y z hadj _ ih =>
    obtain ⟨p, hnd, hch, hhd, hlast⟩ := ih
    by_cases hx : x ∈ p
    · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
      have hnd₂ : (x :: p₂).Nodup := (List.nodup_append.mp hnd).2.1
      have hch₂ : (x :: p₂).IsChain (ArcAdj T) := List.IsChain.right_of_append hch
      have hlast₂ : (x :: p₂).getLast? = some z := by
        rwa [List.getLast?_append_of_ne_nil p₁ (List.cons_ne_nil x p₂)] at hlast
      exact ⟨x :: p₂, hnd₂, hch₂, rfl, hlast₂⟩
    · cases p with
      | nil => simp at hhd
      | cons w ws =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        exact ⟨x :: w :: ws, List.nodup_cons.mpr ⟨hx, hnd⟩,
          List.isChain_cons_cons.mpr ⟨hadj, hch⟩, rfl, by simpa using hlast⟩

private lemma arcCompat_no_chord_cycle {T : Finset (ℕ × ℕ × ℕ)}
    (hord : ∀ e ∈ T, e.1 < e.2.1) (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    {k u w hw : ℕ} (hk : 2 ≤ k) (hew : (u, w, hw) ∈ T)
    (f : Fin (k + 1) → ℕ) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = u) (hfk : f ⟨k, by omega⟩ = w)
    (hf1 : u < f ⟨1, by omega⟩ ∧ f ⟨1, by omega⟩ < w)
    (hstep : ∀ j : ℕ, (hj : j < k) → ArcAdj T (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩)) :
    False := by
  have hinj : ∀ i j : ℕ, (hi : i ≤ k) → (hj : j ≤ k) → f ⟨i, by omega⟩ = f ⟨j, by omega⟩ → i = j :=
    fun _ _ _ _ h => congrArg Fin.val (hfinj h)
  have hall_in : ∀ i : ℕ, (hi : 1 ≤ i ∧ i < k) → u < f ⟨i, by omega⟩ ∧ f ⟨i, by omega⟩ < w := by
    intro i ⟨hi1, hik⟩
    induction i with
    | zero => omega
    | succ j ihj =>
      by_cases hj0 : j = 0
      · subst hj0; exact hf1
      · have hbd := no_cross_edge hord hcomp hew (ihj (by omega) (by omega)) (hstep j (by omega))
        have h1 : f ⟨j + 1, by omega⟩ ≠ u := fun h => by
          have := hinj (j + 1) 0 (by omega) (by omega) (h.trans hf0.symm); omega
        have h2 : f ⟨j + 1, by omega⟩ ≠ w := fun h => by
          have := hinj (j + 1) k (by omega) le_rfl (h.trans hfk.symm); omega
        omega
  have hmono : ∀ i : ℕ, (hi : i < k) → f ⟨i, by omega⟩ < f ⟨i + 1, by omega⟩ := by
    intro i hi
    induction i with
    | zero => simpa only [hf0] using hf1.1
    | succ j ihj =>
      have hprev := ihj (by omega)
      have hne_s := arcAdj_ne hord (hstep (j + 1) hi)
      by_contra hnot
      have hback : f ⟨j + 1 + 1, by omega⟩ < f ⟨j + 1, by omega⟩ := by omega
      have hback2 : f ⟨j + 2, by omega⟩ < f ⟨j + 1, by omega⟩ := hback
      have hjp1 := hall_in (j + 1) ⟨by omega, hi⟩
      rcases hstep j (by omega) with ⟨h₁, he₁ | he₁⟩
      · by_cases hbet : f ⟨j, by omega⟩ < f ⟨j + 2, by omega⟩
        · have htrap : ∀ t : ℕ, (ht : j + 2 ≤ t ∧ t ≤ k) →
              f ⟨j, by omega⟩ < f ⟨t, by omega⟩ ∧ f ⟨t, by omega⟩ < f ⟨j + 1, by omega⟩ := by
            intro t ⟨ht1, htk⟩
            induction t with
            | zero => omega
            | succ s ihs =>
              by_cases hs : s + 1 = j + 2
              · have hfeq : f ⟨s + 1, by omega⟩ = f ⟨j + 2, by omega⟩ :=
                  congrArg f (Fin.ext hs)
                rw [hfeq]; exact ⟨hbet, hback⟩
              · have hbd := no_cross_edge hord hcomp he₁ (ihs (by omega) (by omega))
                  (hstep s (by omega))
                have n1 : f ⟨s + 1, by omega⟩ ≠ f ⟨j, by omega⟩ := fun h => by
                  have := hinj (s + 1) j (by omega) (by omega) h; omega
                have n2 : f ⟨s + 1, by omega⟩ ≠ f ⟨j + 1, by omega⟩ := fun h => by
                  have := hinj (s + 1) (j + 1) (by omega) (by omega) h; omega
                omega
          have hkw := (htrap k ⟨by omega, le_rfl⟩).2
          rw [hfk] at hkw; omega
        · have hnj : f ⟨j + 2, by omega⟩ ≠ f ⟨j, by omega⟩ := fun h => by
            have := hinj (j + 2) j (by omega) (by omega) h; omega
          have hltj : f ⟨j + 2, by omega⟩ < f ⟨j, by omega⟩ := by omega
          have hjp2 : u < f ⟨j + 2, by omega⟩ := by
            by_cases hlk : j + 2 = k
            · have : f ⟨j + 2, by omega⟩ = w := (congrArg f (Fin.ext hlk)).trans hfk
              omega
            · exact (hall_in (j + 2) ⟨by omega, by omega⟩).1
          rcases hstep (j + 1) hi with ⟨h₂, he₂ | he₂⟩
          · exact absurd (hord _ he₂ : f ⟨j + 1, _⟩ < f ⟨j + 2, _⟩) (by omega)
          · have htrap : ∀ d : ℕ, (hd : d ≤ j) → f ⟨j + 2, by omega⟩ < f ⟨j - d, by omega⟩ ∧
                f ⟨j - d, by omega⟩ < f ⟨j + 1, by omega⟩ := by
              intro d hd
              induction d with
              | zero => simp only [Nat.sub_zero]; exact ⟨hltj, hprev⟩
              | succ d' ihd =>
                have hadj_b : ArcAdj T (f ⟨j - d', by omega⟩) (f ⟨j - (d' + 1), by omega⟩) := by
                  have := arcAdj_symm (hstep (j - (d' + 1)) (by omega))
                  have heqf : (⟨j - (d' + 1) + 1, by omega⟩ : Fin (k + 1)) =
                      ⟨j - d', by omega⟩ := Fin.ext (show j - (d' + 1) + 1 = j - d' by omega)
                  rwa [heqf] at this
                have hbd := no_cross_edge hord hcomp he₂ (ihd (by omega)) hadj_b
                have n1 : f ⟨j - (d' + 1), by omega⟩ ≠ f ⟨j + 2, by omega⟩ := fun h => by
                  have := hinj (j - (d' + 1)) (j + 2) (by omega) (by omega) h; omega
                have n2 : f ⟨j - (d' + 1), by omega⟩ ≠ f ⟨j + 1, by omega⟩ := fun h => by
                  have := hinj (j - (d' + 1)) (j + 1) (by omega) (by omega) h; omega
                exact ⟨lt_of_le_of_ne hbd.1 n1.symm, lt_of_le_of_ne hbd.2 n2⟩
            have h0 := (htrap j le_rfl).1
            have hf0' : f ⟨j - j, by omega⟩ = u :=
              (congrArg f (Fin.ext (Nat.sub_self j))).trans hf0
            rw [hf0'] at h0; omega
      · exact absurd (hord _ he₁ : f ⟨j + 1, _⟩ < f ⟨j, _⟩) (not_lt_of_ge (le_of_lt hprev))
  have hedge : ∀ i : ℕ, (hi : i < k) →
      ∃ c : ℕ, (f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩, c) ∈ T := fun i hi => by
    rcases hstep i hi with ⟨c, hc | hc⟩
    · exact ⟨c, hc⟩
    · exact absurd (hord _ hc) (not_lt_of_ge (le_of_lt (hmono i hi)))
  choose c hc using hedge
  have hc0 : c 0 (by omega) ≤ hw := by
    have h0 := hc 0 (by omega)
    have hne : (f ⟨0, by omega⟩, f ⟨1, by omega⟩, c 0 (by omega)) ≠ (u, w, hw) := fun h => by
      exact ne_of_lt hf1.2 (congrArg (fun q => q.2.1) h)
    exact (hcomp _ h0 _ hew hne).2.2.2.1 hf0 hf1.2
  have hwk : hw ≤ c (k - 1) (by omega) := by
    have hlk := hc (k - 1) (by omega)
    have hgt : u < f ⟨k - 1, by omega⟩ := (hall_in (k - 1) ⟨by omega, by omega⟩).1
    have hfk' : f ⟨k - 1 + 1, by omega⟩ = w :=
      (congrArg f (Fin.ext (show k - 1 + 1 = k by omega))).trans hfk
    have hne : (u, w, hw) ≠
        (f ⟨k - 1, by omega⟩, f ⟨k - 1 + 1, by omega⟩, c (k - 1) (by omega)) := fun h => by
      have := congrArg Prod.fst h; omega
    exact (hcomp _ hew _ hlk hne).2.2.2.2.2.1 hfk'.symm hgt
  have hdesc : ∀ m : ℕ, (hm : 1 ≤ m ∧ m < k) → c m hm.2 < c 0 (by omega) := by
    intro m ⟨hm1, hmk⟩
    induction m with
    | zero => omega
    | succ d ihd =>
      have hser : c (d + 1) hmk < c d (by omega) := by
        have h12 := hmono d (by omega)
        have hne : (f ⟨d, by omega⟩, f ⟨d + 1, by omega⟩, c d (by omega)) ≠
            (f ⟨d + 1, by omega⟩, f ⟨d + 2, by omega⟩, c (d + 1) hmk) := fun h => by
          have := congrArg Prod.fst h; omega
        exact (hcomp _ (hc d (by omega)) _ (hc (d + 1) hmk) hne).2.2.2.2.2.2.2.1 rfl
      by_cases hd0 : d = 0
      · subst hd0; exact hser
      · exact lt_trans hser (ihd (by omega) (by omega))
  have := hdesc (k - 1) ⟨by omega, by omega⟩
  omega

private lemma arcCompat_not_reach_erase {T : Finset (ℕ × ℕ × ℕ)}
    (hord : ∀ e ∈ T, e.1 < e.2.1) (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    {a b h₀ : ℕ} (he₀ : (a, b, h₀) ∈ T) :
    ¬ArcReach (T.erase (a, b, h₀)) a b := by
  intro hreach; have hab : a < b := hord _ he₀
  obtain ⟨p, hnd, hch, hhd, hlast⟩ := arcReach_exists_simple_path hreach
  let T' := T.erase (a, b, h₀)
  have hsub : ∀ {u v}, ArcAdj T' u v → ArcAdj T u v := fun ⟨c, hc⟩ =>
    ⟨c, hc.imp mem_of_mem_erase mem_of_mem_erase⟩
  have hno_ab : ¬ArcAdj T' a b := by
    rintro ⟨c, hc | hc⟩
    · exact (hcomp _ (mem_of_mem_erase hc) _ he₀ (mem_erase.mp hc).1).1 rfl
    · exact not_lt_of_gt hab (hord _ (mem_of_mem_erase hc))
  have hlen_ge : 3 ≤ p.length := by
    rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at hhd
    · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast; omega
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq] at hhd hlast
      subst hhd; subst hlast; exact absurd (List.isChain_cons_cons.mp hch).1 hno_ab
    · simp
  let m := p.length
  let k := m - 1
  have hk2 : 2 ≤ k := by omega
  have hm : m = k + 1 := by omega
  have hstep : ∀ i : ℕ, (hi : i < k) → ArcAdj T (p[i]'(by omega)) (p[i + 1]'(by omega)) :=
    fun i hi => hsub (List.IsChain.getElem hch i (by omega))
  have hp0 : p[0]'(by omega) = a := by
    cases p with | nil => simp at hhd | cons x xs => simpa using hhd
  have hpk : p[k]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hcyc : ∀ j : Fin (k + 1), ArcAdj T (p[j.1]'(by omega))
        (p[(j.1 + 1) % (k + 1)]'(lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))) :=
    fun j => by
    by_cases hj : j.1 < k
    · have hm1 : (j.1 + 1) % (k + 1) = j.1 + 1 := mod_eq_of_lt (by omega)
      simpa only [hm1] using hstep j.1 hj
    · have hjk : j.1 = k := by omega
      simp only [hjk, Nat.mod_self, hpk, hp0]; exact ⟨h₀, Or.inr he₀⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_min_image (univ : Finset (Fin (k + 1)))
    (fun j => p[j.1]'(by omega)) univ_nonempty
  have hmin : ∀ j : Fin (k + 1), p[i₀.1]'(by omega) ≤ p[j.1]'(by omega) :=
    fun j => hi₀ j (mem_univ j)
  let fwd : Fin (k + 1) → Fin (k + 1) := fun j =>
    ⟨(i₀.1 + j.1) % (k + 1), Nat.mod_lt _ (by omega)⟩
  let bwd : Fin (k + 1) → Fin (k + 1) := fun j =>
    ⟨(i₀.1 + (k + 1 - j.1) % (k + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
  have hmod_inj : ∀ a₁ a₂ : Fin (k + 1),
      (i₀.1 + a₁.1) % (k + 1) = (i₀.1 + a₂.1) % (k + 1) → a₁ = a₂ := fun a₁ a₂ heq => by
    apply Fin.ext; have := i₀.2; have := a₁.2; have := a₂.2
    have hnorm : ∀ x < k + 1, (i₀.1 + x) % (k + 1) =
        if i₀.1 + x < k + 1 then i₀.1 + x else i₀.1 + x - (k + 1) := fun x hx => by
      split_ifs with h
      · exact mod_eq_of_lt h
      · conv_lhs => rw [show i₀.1 + x = (k + 1) + (i₀.1 + x - (k + 1)) by omega]
        rw [Nat.add_mod_left, mod_eq_of_lt (by omega)]
    rw [hnorm a₁.1 a₁.2, hnorm a₂.1 a₂.2] at heq
    split_ifs at heq <;> omega
  have hfwd_inj : Function.Injective (fun j : Fin (k + 1) => p[(fwd j).1]'(by omega)) :=
    fun j₁ j₂ h => hmod_inj j₁ j₂ ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hbwd_inj : Function.Injective (fun j : Fin (k + 1) => p[(bwd j).1]'(by omega)) := by
    intro j₁ j₂ h
    have hm_eq := hmod_inj ⟨(k + 1 - j₁.1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      ⟨(k + 1 - j₂.1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hv : (k + 1 - j₁.1) % (k + 1) = (k + 1 - j₂.1) % (k + 1) := congrArg Fin.val hm_eq
    apply Fin.ext
    by_cases z1 : j₁.1 = 0 <;> by_cases z2 : j₂.1 = 0
    · omega
    · rw [z1, Nat.sub_zero, Nat.mod_self, mod_eq_of_lt (by omega)] at hv; omega
    · rw [z2, Nat.sub_zero, Nat.mod_self, mod_eq_of_lt (by omega)] at hv; omega
    · rw [mod_eq_of_lt (by omega), mod_eq_of_lt (by omega)] at hv; omega
  let u := p[i₀.1]'(by omega)
  have hfwd0 : p[(fwd ⟨0, by omega⟩).1]'(by omega) = u := by
    simp [fwd, u, mod_eq_of_lt i₀.2]
  have hbwd0 : p[(bwd ⟨0, by omega⟩).1]'(by omega) = u := by
    simp [bwd, u, mod_eq_of_lt i₀.2]
  have hfwd_step : ∀ j : ℕ, (hj : j < k) → ArcAdj T (p[(fwd ⟨j, by omega⟩).1]'(by omega))
        (p[(fwd ⟨j + 1, by omega⟩).1]'(by omega)) := fun j hj => by
    have := hcyc (fwd ⟨j, by omega⟩)
    simpa only [fwd, Nat.mod_add_mod, Nat.add_assoc] using this
  have hbwd_step : ∀ j : ℕ, (hj : j < k) → ArcAdj T (p[(bwd ⟨j, by omega⟩).1]'(by omega))
        (p[(bwd ⟨j + 1, by omega⟩).1]'(by omega)) := fun j hj => by
    have := arcAdj_symm (hcyc (bwd ⟨j + 1, by omega⟩))
    have hidx : ((bwd ⟨j + 1, by omega⟩).1 + 1) % (k + 1) = (bwd ⟨j, by omega⟩).1 := by
      dsimp only [bwd]
      rw [mod_eq_of_lt (show k + 1 - (j + 1) < k + 1 by omega), Nat.mod_add_mod,
        show i₀.1 + (k + 1 - (j + 1)) + 1 = i₀.1 + (k + 1 - j) by omega, Nat.add_mod_mod]
    simpa only [hidx] using this
  have hfb : bwd ⟨1, by omega⟩ = fwd ⟨k, by omega⟩ := by
    apply Fin.ext; simp [bwd, fwd, mod_eq_of_lt (show k < k + 1 by omega)]
  have hbf : bwd ⟨k, by omega⟩ = fwd ⟨1, by omega⟩ := by
    apply Fin.ext
    simp [bwd, fwd, show k + 1 - k = 1 by omega, mod_eq_of_lt (show 1 < k + 1 by omega)]
  let v₁ := p[(fwd ⟨1, by omega⟩).1]'(by omega)
  let v₂ := p[(fwd ⟨k, by omega⟩).1]'(by omega)
  have hv_ne : v₁ ≠ v₂ := fun h => by
    have : 1 = k := congrArg Fin.val (hfwd_inj h); omega
  have hu1 : u < v₁ := lt_of_le_of_ne (hmin _) fun h =>
    arcAdj_ne hord (hfwd_step 0 (by omega)) (hfwd0.trans h)
  have hu2 : u < v₂ := lt_of_le_of_ne (hmin _) fun h =>
    arcAdj_ne hord (hbwd_step 0 (by omega)) (hbwd0.trans (by simpa only [hfb] using h))
  rcases lt_or_gt_of_ne hv_ne with h12 | h21
  · obtain ⟨hw, hew⟩ : ∃ hw, (u, v₂, hw) ∈ T := by
      have hadj : ArcAdj T u v₂ := by
        simpa only [hbwd0, hfb] using hbwd_step 0 (by omega)
      rcases hadj with ⟨c, hc | hc⟩
      · exact ⟨c, hc⟩
      · exact absurd (hord _ hc : v₂ < u) (not_lt_of_gt hu2)
    exact arcCompat_no_chord_cycle hord hcomp hk2 hew
      (fun j => p[(fwd j).1]'(by omega)) hfwd_inj hfwd0 rfl ⟨hu1, h12⟩ hfwd_step
  · obtain ⟨hw, hew⟩ : ∃ hw, (u, v₁, hw) ∈ T := by
      have hadj : ArcAdj T u v₁ := by simpa only [hfwd0] using hfwd_step 0 (by omega)
      rcases hadj with ⟨c, hc | hc⟩
      · exact ⟨c, hc⟩
      · exact absurd (hord _ hc : v₁ < u) (not_lt_of_gt hu1)
    exact arcCompat_no_chord_cycle hord hcomp hk2 hew
      (fun j => p[(bwd j).1]'(by omega)) hbwd_inj hbwd0 (by simp [hbf, v₁])
      ⟨by simpa only [hfb] using hu2, by simpa only [hfb] using h21⟩ hbwd_step

private lemma arcReach_insert_iff {T : Finset (ℕ × ℕ × ℕ)} {a b h u v : ℕ} :
    ArcReach (insert (a, b, h) T) u v ↔
      ArcReach T u v ∨ (ArcReach T u a ∧ ArcReach T b v) ∨ (ArcReach T u b ∧ ArcReach T a v) := by
  refine ⟨fun hr => ?_, ?_⟩
  · induction hr with
    | refl x => exact Or.inl (ArcReach.refl x)
    | @step x y z hadj _ ih =>
      rcases hadj with ⟨c, hc | hc⟩
      · rcases mem_insert.mp hc with heq | hmem
        · have hx : x = a := congrArg Prod.fst heq
          have hy : y = b := congrArg (fun p => p.2.1) heq
          subst hx; subst hy
          rcases ih with h1 | ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨ArcReach.refl x, h1⟩)
          · exact Or.inr (Or.inl ⟨ArcReach.refl x, h2⟩)
          · exact Or.inl h2
        · have hs : ArcAdj T x y := ⟨c, Or.inl hmem⟩
          exact ih.imp (ArcReach.step hs)
            (Or.imp (fun ⟨p, q⟩ => ⟨ArcReach.step hs p, q⟩)
              (fun ⟨p, q⟩ => ⟨ArcReach.step hs p, q⟩))
      · rcases mem_insert.mp hc with heq | hmem
        · have hy : y = a := congrArg Prod.fst heq
          have hx : x = b := congrArg (fun p => p.2.1) heq
          subst hx; subst hy
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨ArcReach.refl x, h1⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨ArcReach.refl x, h2⟩)
        · have hs : ArcAdj T x y := ⟨c, Or.inr hmem⟩
          exact ih.imp (ArcReach.step hs)
            (Or.imp (fun ⟨p, q⟩ => ⟨ArcReach.step hs p, q⟩)
              (fun ⟨p, q⟩ => ⟨ArcReach.step hs p, q⟩))
  · have hmono : ∀ {x y}, ArcReach T x y → ArcReach (insert (a, b, h) T) x y := by
      intro x y hxy
      induction hxy with
      | refl z => exact ArcReach.refl z
      | step hadj _ ih =>
        exact ArcReach.step (let ⟨c, hc⟩ := hadj
          ⟨c, hc.imp mem_insert_of_mem mem_insert_of_mem⟩) ih
    have hab : ArcAdj (insert (a, b, h) T) a b := ⟨h, Or.inl (mem_insert_self _ _)⟩
    rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono h1
    · exact reach_trans (hmono h1) (ArcReach.step hab (hmono h2))
    · exact reach_trans (hmono h1) (ArcReach.step (arcAdj_symm hab) (hmono h2))

private lemma arc_forest {V : Finset ℕ} (hV : V.Nonempty)
    {T : Finset (ℕ × ℕ × ℕ)}
    (hend : ∀ e ∈ T, e.1 ∈ V ∧ e.2.1 ∈ V) (hord : ∀ e ∈ T, e.1 < e.2.1)
    (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂) :
    T.card ≤ V.card - 1 ∧ (T.card = V.card - 1 ↔ ∀ u ∈ V, ∀ v ∈ V, ArcReach T u v) := by
  classical
  let reps (S : Finset (ℕ × ℕ × ℕ)) : Finset ℕ :=
    V.filter fun u => ∀ v ∈ V, ArcReach S u v → u ≤ v
  have hcomp_eq : ∀ S : Finset (ℕ × ℕ × ℕ), (∀ e ∈ S, e.1 ∈ V ∧ e.2.1 ∈ V) →
      (∀ e ∈ S, e.1 < e.2.1) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ArcCompat e₁ e₂) →
      S.card + (reps S).card = V.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ _
      have hreps : reps ∅ = V := filter_true_of_mem fun u _ v _ hr => by
        cases hr with
        | refl => exact le_rfl
        | step hadj _ => rcases hadj with ⟨_, h | h⟩ <;> exact absurd h (notMem_empty _)
      rw [card_empty, zero_add, hreps]
    | @insert e S heS ih =>
      intro hSe hSo hSc
      rcases e with ⟨a, b, h⟩
      have hsub_e : ∀ x ∈ S, x.1 ∈ V ∧ x.2.1 ∈ V :=
        fun x hx => hSe x (mem_insert_of_mem hx)
      have hsub_o : ∀ x ∈ S, x.1 < x.2.1 := fun x hx => hSo x (mem_insert_of_mem hx)
      have hsub_c : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ArcCompat x y := fun x hx y hy hxy =>
        hSc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
      have hih := ih hsub_e hsub_o hsub_c
      have hbridge : ¬ArcReach S a b := by
        have h1 := arcCompat_not_reach_erase hSo hSc (mem_insert_self (a, b, h) S)
        rwa [erase_insert heS] at h1
      have haV : a ∈ V := (hSe _ (mem_insert_self _ _)).1
      have hbV : b ∈ V := (hSe _ (mem_insert_self _ _)).2
      let ca := V.filter fun v => ArcReach S a v
      let cb := V.filter fun v => ArcReach S b v
      let ra := ca.min' ⟨a, mem_filter.mpr ⟨haV, ArcReach.refl a⟩⟩
      let rb := cb.min' ⟨b, mem_filter.mpr ⟨hbV, ArcReach.refl b⟩⟩
      have hra : ra ∈ V ∧ ArcReach S a ra ∧ ∀ v ∈ V, ArcReach S a v → ra ≤ v :=
        ⟨(mem_filter.mp (min'_mem ca _)).1, (mem_filter.mp (min'_mem ca _)).2,
         fun v hv hr => min'_le ca v (mem_filter.mpr ⟨hv, hr⟩)⟩
      have hrb : rb ∈ V ∧ ArcReach S b rb ∧ ∀ v ∈ V, ArcReach S b v → rb ≤ v :=
        ⟨(mem_filter.mp (min'_mem cb _)).1, (mem_filter.mp (min'_mem cb _)).2,
         fun v hv hr => min'_le cb v (mem_filter.mpr ⟨hv, hr⟩)⟩
      have hra_ne_rb : ra ≠ rb := fun heq =>
        hbridge (reach_trans hra.2.1 (heq ▸ arcReach_symm hrb.2.1))
      let rmax := max ra rb
      have hrmax_mem : rmax ∈ reps S := by
        rcases le_total ra rb with hle | hle
        · rw [show rmax = rb from max_eq_right hle]
          exact mem_filter.mpr ⟨hrb.1, fun v hv hr =>
            hrb.2.2 v hv (reach_trans hrb.2.1 hr)⟩
        · rw [show rmax = ra from max_eq_left hle]
          exact mem_filter.mpr ⟨hra.1, fun v hv hr =>
            hra.2.2 v hv (reach_trans hra.2.1 hr)⟩
      have hreps_eq : reps (insert (a, b, h) S) = (reps S).erase rmax := by
        ext u; simp only [reps, mem_erase, mem_filter]
        refine ⟨fun ⟨huV, hmin⟩ => ⟨?_, huV, fun v hv hr =>
            hmin v hv (arcReach_insert_iff.mpr (Or.inl hr))⟩,
          fun ⟨hne, huV, hmin⟩ => ⟨huV, fun v hv hr => ?_⟩⟩
        · rintro rfl
          rcases lt_or_gt_of_ne hra_ne_rb with hlt | hlt
          · have hrm : rmax = rb := max_eq_right (le_of_lt hlt)
            have hreach_ab : ArcReach (insert (a, b, h) S) rb ra :=
              arcReach_insert_iff.mpr (Or.inr (Or.inr ⟨arcReach_symm hrb.2.1, hra.2.1⟩))
            have := hmin ra hra.1 (hrm ▸ hreach_ab); omega
          · have hrm : rmax = ra := max_eq_left (le_of_lt hlt)
            have hreach_ba : ArcReach (insert (a, b, h) S) ra rb :=
              arcReach_insert_iff.mpr (Or.inr (Or.inl ⟨arcReach_symm hra.2.1, hrb.2.1⟩))
            have := hmin rb hrb.1 (hrm ▸ hreach_ba); omega
        · rcases arcReach_insert_iff.mp hr with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hmin v hv h1
          · have hua : u = ra := le_antisymm (hmin ra hra.1 (reach_trans h1 hra.2.1))
              (hra.2.2 u huV (arcReach_symm h1))
            have hrab : ra < rb := lt_of_le_of_ne
              (by by_contra hgt; exact hne (hua.trans (max_eq_left (by omega)).symm)) hra_ne_rb
            exact le_trans (hua ▸ le_of_lt hrab) (hrb.2.2 v hv h2)
          · have hub : u = rb := le_antisymm (hmin rb hrb.1 (reach_trans h1 hrb.2.1))
              (hrb.2.2 u huV (arcReach_symm h1))
            have hrba : rb < ra := lt_of_le_of_ne
              (by by_contra hgt; exact hne (hub.trans (max_eq_right (by omega)).symm))
              hra_ne_rb.symm
            exact le_trans (hub ▸ le_of_lt hrba) (hra.2.2 v hv h2)
      rw [card_insert_of_notMem heS, hreps_eq, card_erase_of_mem hrmax_mem]
      have hpos : 1 ≤ (reps S).card := card_pos.mpr ⟨rmax, hrmax_mem⟩; omega
  have heq := hcomp_eq T hend hord hcomp
  have hmin_rep : ∀ u ∈ V, ∃ r ∈ reps T, ArcReach T u r := fun u hu => by
    let cu := V.filter fun v => ArcReach T u v
    have hcu : cu.Nonempty := ⟨u, mem_filter.mpr ⟨hu, ArcReach.refl u⟩⟩
    let r := cu.min' hcu
    have hr := mem_filter.mp (min'_mem cu hcu)
    exact ⟨r, mem_filter.mpr ⟨hr.1, fun v hv hrv =>
      min'_le cu v (mem_filter.mpr ⟨hv, reach_trans hr.2 hrv⟩)⟩, hr.2⟩
  obtain ⟨u₀, hu₀⟩ := hV; obtain ⟨r₀, hr₀, _⟩ := hmin_rep u₀ hu₀
  have hreps_pos : 1 ≤ (reps T).card := card_pos.mpr ⟨r₀, hr₀⟩
  refine ⟨by omega, ⟨fun hcard u hu v hv => ?_, fun hconn => ?_⟩⟩
  · have hc1 : (reps T).card = 1 := by omega
    obtain ⟨ru, hru, hur⟩ := hmin_rep u hu; obtain ⟨rv, hrv, hvr⟩ := hmin_rep v hv
    have hruv : ru = rv := card_le_one.mp (le_of_eq hc1) ru hru rv hrv
    exact reach_trans hur (hruv ▸ arcReach_symm hvr)
  · have hc1 : (reps T).card ≤ 1 := card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
      have h1 := mem_filter.mp hr₁; have h2 := mem_filter.mp hr₂
      exact le_antisymm (h1.2 r₂ h2.1 (hconn r₁ h1.1 r₂ h2.1))
        (h2.2 r₁ h1.1 (hconn r₂ h2.1 r₁ h1.1))
    omega

private noncomputable def tiltEquiv {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) :
    {S : Finset (IPar n l) // IsTiltingSet n l S} ≃ GradedNoncrossingTree n l := by
  let PI := piSet n l hl hln
  have hPI_card : PI.card = n - l + 1 := card_projInjSet hl hln
  let toTree : ∀ S : {S : Finset (IPar n l) // IsTiltingSet n l S},
      GradedNoncrossingTree n l := fun ⟨S, hcard, hort⟩ => by
    let S_pi := S.filter (isPI l)
    let S_np := S.filter (fun I => ¬isPI l I)
    have hsplit : S_pi.card + S_np.card = n :=
      (card_filter_add_card_filter_not (s := S) (isPI l)).trans hcard
    have hpi_le : S_pi.card ≤ n - l + 1 := by
      rw [← hPI_card]
      exact card_le_card fun I hI =>
        (mem_piSet hl hln I).mpr (mem_filter.mp hI).2
    let T := S_np.image toArc
    have hinj_on : ∀ I₁ ∈ S_np, ∀ I₂ ∈ S_np, toArc I₁ = toArc I₂ → I₁ = I₂ :=
      fun I₁ h1 I₂ h2 heq => by
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
        have : fromArc hl hln (toArc I₁) (toArc_valid hl hln I₁ h1') =
            fromArc hl hln (toArc I₂) (toArc_valid hl hln I₂ h2') := by
          congr 1
        rwa [fromArc_toArc hl hln I₁ h1', fromArc_toArc hl hln I₂ h2'] at this
    have hT_card_eq : T.card = S_np.card := card_image_of_injOn hinj_on
    have hT_val : ∀ e ∈ T, IsValidArc n l e := fun e he => by
      obtain ⟨I, hI, rfl⟩ := mem_image.mp he; exact toArc_valid hl hln I (mem_filter.mp hI).2
    have hT_comp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
      obtain ⟨I₁, hI₁, rfl⟩ := mem_image.mp h1; obtain ⟨I₂, hI₂, rfl⟩ := mem_image.mp h2
      have hm₁ := mem_filter.mp hI₁; have hm₂ := mem_filter.mp hI₂
      refine (mutual_ext_zero_iff_arcCompat hl hln
        (toArc_valid hl hln I₁ hm₁.2) (toArc_valid hl hln I₂ hm₂.2) hne).mp fun k hk => ?_
      rw [fromArc_toArc hl hln I₁ hm₁.2, fromArc_toArc hl hln I₂ hm₂.2]
      exact ⟨hort I₁ hm₁.1 I₂ hm₂.1 k hk, hort I₂ hm₂.1 I₁ hm₁.1 k hk⟩
    have hT_le : T.card ≤ l - 1 := by
      have hf := (arc_forest (V := range l) ⟨0, mem_range.mpr (by omega)⟩
        (fun e he => ⟨mem_range.mpr (lt_trans (hT_val e he).1 (hT_val e he).2.1),
          mem_range.mpr (hT_val e he).2.1⟩)
        (fun e he => (hT_val e he).1) hT_comp).1
      rwa [card_range] at hf
    exact ⟨T, by omega, hT_val, hT_comp⟩
  let fromTree : GradedNoncrossingTree n l →
      {S : Finset (IPar n l) // IsTiltingSet n l S} := fun ⟨T, hTcard, hTval0,
        hTcomp⟩ => by
    have hTval : ∀ e ∈ T, IsValidArc n l e := hTval0
    let S_np : Finset (IPar n l) :=
      T.attach.image fun e => fromArc hl hln e.1 (hTval e.1 e.2)
    have hnp_card : S_np.card = T.card := by
      rw [card_image_of_injective, card_attach]; intro e₁ e₂ heq; apply Subtype.ext
      have := congrArg toArc heq; rwa [toArc_fromArc, toArc_fromArc] at this
    have hdisj : Disjoint PI S_np := disjoint_left.mpr fun I hI hnp => by
      obtain ⟨e, _, rfl⟩ := mem_image.mp hnp
      exact fromArc_not_projInj hl hln e.1 (hTval e.1 e.2)
        ((mem_piSet hl hln _).mp hI)
    refine ⟨PI ∪ S_np, ⟨?_, ?_⟩⟩
    · rw [card_union_of_disjoint hdisj, hPI_card, hnp_card, hTcard]; omega
    · intro I hI J hJ k hk
      rcases mem_union.mp hI with hIp | hInp
      · exact not_extNonzero_of_projInj_left ((mem_piSet hl hln I).mp hIp) J k hk
      · rcases mem_union.mp hJ with hJp | hJnp
        · exact not_extNonzero_of_projInj_right I ((mem_piSet hl hln J).mp hJp) k
        · obtain ⟨e₁, _, rfl⟩ := mem_image.mp hInp; obtain ⟨e₂, _, rfl⟩ := mem_image.mp hJnp
          by_cases heq : e₁.1 = e₂.1
          · have hsame : fromArc hl hln e₁.1 (hTval e₁.1 e₁.2) =
                fromArc hl hln e₂.1 (hTval e₂.1 e₂.2) := by
              cases e₁; cases e₂; dsimp at heq; subst heq; rfl
            rw [hsame]; exact not_extNonzero_self hl hln _ hk
          · exact ((mutual_ext_zero_iff_arcCompat hl hln
              (hTval e₁.1 e₁.2) (hTval e₂.1 e₂.2) heq).mpr
              (hTcomp e₁.1 e₁.2 e₂.1 e₂.2 heq) k hk).1
  refine
    { toFun := toTree
      invFun := fromTree
      left_inv := fun ⟨S, hcard, hort⟩ => by
        apply Subtype.ext; dsimp only [toTree, fromTree]
        have hpi_eq : S.filter (isPI l) = PI := by
          have hsub : S.filter (isPI l) ⊆ PI := fun I hI =>
            (mem_piSet hl hln I).mpr (mem_filter.mp hI).2
          have hTcard : (toTree ⟨S, hcard, hort⟩).1.card = l - 1 :=
            (toTree ⟨S, hcard, hort⟩).2.1
          have hnp_le : (S.filter fun I => ¬isPI l I).card ≤ l - 1 := by
            have hinj_on : ∀ I₁ ∈ S.filter (fun I => ¬isPI l I),
                ∀ I₂ ∈ S.filter (fun I => ¬isPI l I),
                toArc I₁ = toArc I₂ → I₁ = I₂ := fun I₁ h1 I₂ h2 heq => by
              have : fromArc hl hln (toArc I₁)
                  (toArc_valid hl hln I₁ (mem_filter.mp h1).2) =
                  fromArc hl hln (toArc I₂)
                  (toArc_valid hl hln I₂ (mem_filter.mp h2).2) := by congr 1
              rwa [fromArc_toArc hl hln I₁ (mem_filter.mp h1).2,
                fromArc_toArc hl hln I₂ (mem_filter.mp h2).2] at this
            have hc : (toTree ⟨S, hcard, hort⟩).1.card =
                (S.filter fun I => ¬isPI l I).card :=
              card_image_of_injOn hinj_on
            omega
          have hsplit :=
            (card_filter_add_card_filter_not (s := S) (isPI l)).trans hcard
          exact eq_of_subset_of_card_le hsub (by omega)
        ext I; simp only [mem_union, mem_image, mem_attach, true_and, Subtype.exists]
        by_cases hI : isPI l I
        · have hmemPI : I ∈ PI := (mem_piSet hl hln I).mpr hI
          have hmemS : I ∈ S := (mem_filter.mp (hpi_eq ▸ hmemPI)).1; simp [hmemPI, hmemS]
        · have hnotPI : I ∉ PI := fun h => hI ((mem_piSet hl hln I).mp h)
          simp only [hnotPI, false_or]
          refine ⟨?_, fun hIS => ⟨toArc I, ⟨I, mem_filter.mpr ⟨hIS, hI⟩, rfl⟩,
            fromArc_toArc hl hln I hI⟩⟩
          rintro ⟨e, he, rfl⟩
          obtain ⟨J, hJ, rfl⟩ := he; rw [fromArc_toArc hl hln J (mem_filter.mp hJ).2]
          exact (mem_filter.mp hJ).1
      right_inv := fun ⟨T, hTcard, hTval, hTcomp⟩ => by
        apply Subtype.ext; dsimp only [toTree, fromTree]
        ext e; simp only [mem_image, mem_filter, mem_union, mem_attach, true_and, Subtype.exists]
        refine ⟨?_, fun he => ⟨fromArc hl hln e (hTval e he),
          ⟨Or.inr ⟨e, he, rfl⟩, fromArc_not_projInj hl hln e (hTval e he)⟩,
          toArc_fromArc hl hln e (hTval e he)⟩⟩
        rintro ⟨I, ⟨hIp | ⟨e', he', rfl⟩, hInp⟩, rfl⟩
        · exact absurd ((mem_piSet hl hln I).mp hIp) hInp
        · rwa [toArc_fromArc hl hln e' (hTval e' he')] }

private lemma finite_gradedNoncrossingTree (n l : ℕ) : Finite (GradedNoncrossingTree n l) := by
  let box : Finset (ℕ × ℕ × ℕ) :=
    (range l).product ((range l).product (range (2 * (n / l) + 1)))
  have hsub : ∀ T : GradedNoncrossingTree n l, T.1 ∈ box.powerset := fun T =>
    mem_powerset.mpr fun e he => by
      obtain ⟨h1, h2, h3⟩ := T.2.2.1 e he
      have hcap : arcCap (n / l) (n % l) e.1 e.2.1 ≤ 2 * (n / l) := by
        dsimp [arcCap]; split_ifs <;> omega
      exact mem_product.mpr ⟨mem_range.mpr (lt_trans h1 h2),
        mem_product.mpr ⟨mem_range.mpr h2, mem_range.mpr (by omega)⟩⟩
  exact Finite.of_injective (fun T : GradedNoncrossingTree n l =>
    (⟨T.1, hsub T⟩ : {S // S ∈ box.powerset}))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : {S // S ∈ box.powerset} → _) h)

/-- **Theorem 3a (Finiteness and tree bijection for generalised tilting modules).** For every
field `K` and all integers `2 <= l <= n`, the set of isomorphism classes of basic generalised
tilting modules over `B_{n, l} = A_n / J^l` is finite and sits in bijection with the capacity-graded
noncrossing spanning trees `GradedNoncrossingTree n l`; hence `b_{n, l}` equals
`Nat.card (GradedNoncrossingTree n l)` and is independent of the ground field `K`. -/
theorem b_eq_card_gradedNoncrossingTrees (K : Type u) [Field K] (n l : ℕ)
    (hl : 2 ≤ l) (hln : l ≤ n) :
    Finite (Quotient (tiltingSetoid K n l)) ∧
    Nonempty (Quotient (tiltingSetoid K n l) ≃ GradedNoncrossingTree n l) ∧
    b K n l = Nat.card (GradedNoncrossingTree n l) := by
  have _ : Finite (GradedNoncrossingTree n l) := finite_gradedNoncrossingTree n l
  let e : Quotient (tiltingSetoid K n l) ≃ GradedNoncrossingTree n l :=
    (tiltingQuotientEquivTiltingSet K hl hln).trans (tiltEquiv hl hln)
  exact ⟨Finite.of_equiv _ e.symm, ⟨e⟩, Nat.card_congr e⟩

/-- Field-independence of `b_{n, l}` across arbitrary fields in possibly distinct universes. -/
theorem b_field_independent.{u₁, u₂} (K : Type u₁) [Field K] (L : Type u₂) [Field L]
    (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    b K n l = b L n l :=
  (b_eq_card_gradedNoncrossingTrees K n l hl hln).2.2.trans
    (b_eq_card_gradedNoncrossingTrees L n l hl hln).2.2.symm

/-! #### Full Miyashita tilting equivalence (`isGeneralisedTilting_iff_isMiyashitaTilting`) -/

private def ModSES (R : Type u) [Ring R] (X Y Z : Type u)
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] : Prop :=
  ∃ (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z),
    Function.Injective f ∧ Function.Surjective g ∧ g.comp f = 0 ∧
    ∀ y : Y, g y = 0 → ∃ x : X, f x = y

private lemma modSES_split {R : Type u} [Ring R] {X Y Z : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (hses : ModSES R X Y Z)
    (hext : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R Z) (ModuleCat.of R X) 1)) :
    Nonempty ((X × Z) ≃ₗ[R] Y) := by
  obtain ⟨f, g, hf, hg, hfg, hex⟩ := hses; have hS := mkShortExact f g hfg hf hg hex
  have h0 : (Abelian.Ext.mk₀ (𝟙 (of R Z))).comp hS.extClass (zero_add 1) = 0 :=
    hext.elim _ 0
  obtain ⟨β, hβ⟩ :=
    Abelian.Ext.covariant_sequence_exact₃ (of R Z) hS _ (zero_add 1) h0
  let s : Z →ₗ[R] Y := (Abelian.Ext.homEquiv₀ β).hom
  have hgs : ∀ z : Z, g (s z) = z := by
    have h1 : Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ β ≫ ofHom g) =
        Abelian.Ext.mk₀ (𝟙 (of R Z)) := by
      exact (Abelian.Ext.mk₀_comp_mk₀ (Abelian.Ext.homEquiv₀ β) (ofHom g)).symm.trans
        (by rw [Abelian.Ext.mk₀_homEquiv₀_apply]; exact hβ)
    have h2 := congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 h1)
    exact fun z => congr_fun h2 z
  have hgf : ∀ x : X, g (f x) = 0 := fun x => congr_fun hfg x
  let toY : (X × Z) →ₗ[R] Y :=
    { toFun := fun p => f p.1 + s p.2
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_assoc, add_left_comm]
      map_smul' := fun r p => by simp [smul_add] }
  refine ⟨LinearEquiv.ofBijective toY ⟨fun p₁ p₂ h => ?_, fun y => ?_⟩⟩
  · have hgz : p₁.2 = p₂.2 := by
      have := congrArg g h
      simpa only [toY, LinearMap.coe_mk, AddHom.coe_mk, map_add, hgf, zero_add, hgs] using this
    have h0 : f p₁.1 + s p₁.2 = f p₂.1 + s p₂.2 := h; rw [← hgz] at h0
    have hfx : f p₁.1 = f p₂.1 := add_right_cancel h0; exact Prod.ext (hf hfx) hgz
  · obtain ⟨x, hx⟩ := hex (y - s (g y)) (by rw [map_sub, hgs, sub_self])
    exact ⟨(x, g y), by change f x + s (g y) = y; rw [hx, sub_add_cancel]⟩

private lemma modSES_pushout_split {R : Type u} [Ring R] {Z W Y T Z' : Type u}
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
    [AddCommGroup Y] [Module R Y] [AddCommGroup T] [Module R T] [AddCommGroup Z'] [Module R Z']
    (h1 : ModSES R Z W Y) (h2 : ModSES R Z T Z')
    (hext : Subsingleton (Abelian.Ext.{u} (of R Y) (of R T) 1)) :
    ModSES R W (T × Y) Z' := by
  obtain ⟨ι, π, hι, hπ, hπι, hex1⟩ := h1; obtain ⟨f, p, hf, hp, hpf, hex2⟩ := h2
  let d : Z →ₗ[R] (T × W) := f.prod (-ι)
  let K : Submodule R (T × W) := LinearMap.range d
  let U := (T × W) ⧸ K
  let mk : (T × W) →ₗ[R] U := mkQ K
  have hπ_van : K ≤ ker (π.comp (snd R T W)) := by
    rintro _ ⟨z, rfl⟩
    change π (-ι z) = 0; have h0z : π (ι z) = 0 := congr_fun hπι z; rw [map_neg, h0z, neg_zero]
  have hp_van : K ≤ ker (p.comp (fst R T W)) := by
    rintro _ ⟨z, rfl⟩
    exact congr_fun hpf z
  let inT : T →ₗ[R] U := mk.comp (inl R T W)
  let prY : U →ₗ[R] Y := Submodule.liftQ K (π.comp (snd R T W)) hπ_van
  have hsesTUY : ModSES R T U Y := by
    refine ⟨inT, prY, fun t₁ t₂ h => ?_, fun y => ?_,
      LinearMap.ext fun _ => π.map_zero, fun u hu => ?_⟩
    · have hsub : (t₁ - t₂, (0 : W)) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp
        (show inT (t₁ - t₂) = 0 by rw [map_sub, sub_eq_zero.mpr h])
      obtain ⟨z, hz⟩ := hsub
      have hz0 : z = 0 := hι (by
        have : -ι z = 0 := congrArg Prod.snd hz
        rw [neg_eq_zero.mp this, map_zero])
      have ht : t₁ - t₂ = 0 := by
        have := (congrArg Prod.fst hz).symm; rwa [hz0, map_zero] at this
      exact sub_eq_zero.mp ht
    · obtain ⟨w, rfl⟩ := hπ y; exact ⟨mk (0, w), rfl⟩
    · obtain ⟨⟨t, w⟩, rfl⟩ := Submodule.mkQ_surjective K u; obtain ⟨z, rfl⟩ := hex1 w hu
      refine ⟨t + f z, ?_⟩
      apply (Submodule.Quotient.eq K).mpr
      exact ⟨z, Prod.ext (by simp [d]) (by simp [d])⟩
  obtain ⟨eU⟩ := modSES_split hsesTUY hext
  let inW : W →ₗ[R] U := mk.comp (inr R T W)
  let prZ' : U →ₗ[R] Z' := Submodule.liftQ K (p.comp (fst R T W)) hp_van
  refine ⟨eU.symm.toLinearMap.comp inW, prZ'.comp eU.toLinearMap, fun w₁ w₂ h => ?_, fun z' => ?_,
    LinearMap.ext fun w => by
      change prZ' (eU (eU.symm (inW w))) = 0
      rw [eU.apply_symm_apply]; exact p.map_zero,
    fun ty hty => ?_⟩
  · have h' : inW w₁ = inW w₂ := eU.symm.injective h
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero K).mp
      (show inW (w₁ - w₂) = 0 by rw [map_sub, sub_eq_zero.mpr h'])
    have hz0 : z = 0 := hf ((congrArg Prod.fst hz).trans f.map_zero.symm)
    have hw : w₁ - w₂ = 0 := by
      have : -ι z = w₁ - w₂ := congrArg Prod.snd hz
      rw [hz0, map_zero, neg_zero] at this; exact this.symm
    exact sub_eq_zero.mp hw
  · obtain ⟨t, rfl⟩ := hp z'
    exact ⟨eU.symm (mk (t, 0)), by
      change prZ' (eU (eU.symm (mk (t, 0)))) = p t
      rw [eU.apply_symm_apply]; rfl⟩
  · obtain ⟨⟨t, w⟩, htw⟩ := Submodule.mkQ_surjective K (eU ty)
    have hpt : p t = 0 := by change prZ' (eU ty) = 0 at hty; rw [← htw] at hty; exact hty
    obtain ⟨z, rfl⟩ := hex2 t hpt; refine ⟨w + ι z, eU.injective ?_⟩
    change eU (eU.symm (inW (w + ι z))) = eU ty; rw [eU.apply_symm_apply, ← htw]
    exact (Submodule.Quotient.eq K).mpr ⟨-z, Prod.ext (by simp [d]) (by simp [d])⟩

private lemma modSES_comp_coker {R : Type u} [Ring R] {A B C D E : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
    (h1 : ModSES R A B C) (h2 : ModSES R B D E) :
    ∃ Q : ModuleCat.{u} R, ModSES R A D Q ∧ ModSES R C Q E := by
  obtain ⟨f₁, p₁, hf₁, hp₁, hp₁f₁, hex1⟩ := h1; obtain ⟨f₂, p₂, hf₂, hp₂, hp₂f₂, hex2⟩ := h2
  let K : Submodule R D := LinearMap.range (f₂.comp f₁)
  let Q := D ⧸ K
  have hses1 : ModSES R A D Q :=
    ⟨f₂.comp f₁, mkQ K, hf₂.comp hf₁, Submodule.mkQ_surjective K,
      LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero K).mpr ⟨a, rfl⟩,
      fun d hd => (Submodule.Quotient.mk_eq_zero K).mp hd⟩
  have hker1 : ker p₁ ≤ ker ((mkQ K).comp f₂) := fun b hb => by
    obtain ⟨a, rfl⟩ := hex1 b hb; exact (Submodule.Quotient.mk_eq_zero K).mpr ⟨a, rfl⟩
  let eC : (B ⧸ ker p₁) ≃ₗ[R] C := LinearMap.quotKerEquivOfSurjective p₁ hp₁
  let inC : C →ₗ[R] Q :=
    (Submodule.liftQ (ker p₁) ((mkQ K).comp f₂) hker1).comp eC.symm.toLinearMap
  have hinC : ∀ b : B, inC (p₁ b) = mkQ K (f₂ b) := fun b => by
    have he : eC.symm (p₁ b) = mkQ (ker p₁) b :=
      eC.injective (eC.apply_symm_apply (p₁ b))
    simp [inC, he]
  have hker2 : K ≤ ker p₂ := by
    rintro _ ⟨a, rfl⟩
    exact congr_fun hp₂f₂ (f₁ a)
  let prE : Q →ₗ[R] E := Submodule.liftQ K p₂ hker2
  refine ⟨of R Q, hses1, ⟨inC, prE, fun c₁ c₂ h => ?_, fun e => ?_,
    LinearMap.ext fun c => ?_, fun q hq => ?_⟩⟩
  · obtain ⟨b₁, rfl⟩ := hp₁ c₁; obtain ⟨b₂, rfl⟩ := hp₁ c₂; rw [hinC, hinC] at h
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero K).mp (by
      change mkQ K (f₂ b₁ - f₂ b₂) = 0
      rw [map_sub, sub_eq_zero.mpr h])
    have hb : b₁ - b₂ = f₁ a := hf₂ (ha.trans (f₂.map_sub b₁ b₂).symm).symm
    exact sub_eq_zero.mp (by rw [← map_sub, hb]; exact congr_fun hp₁f₁ a)
  · obtain ⟨d, rfl⟩ := hp₂ e; exact ⟨mkQ K d, rfl⟩
  · obtain ⟨b, rfl⟩ := hp₁ c; change prE (inC (p₁ b)) = 0; rw [hinC]; exact congr_fun hp₂f₂ b
  · obtain ⟨d, rfl⟩ := Submodule.mkQ_surjective K q; obtain ⟨b, rfl⟩ := hex2 d hq
    exact ⟨p₁ b, hinC b⟩

/-! #### Closure properties of the coresolved right-orthogonal subcategory `InCores M` -/

private lemma isInAdd_self {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    IsInAdd R M M :=
  ⟨1, LinearMap.single R (fun _ : Fin 1 => M) 0, proj 0, LinearMap.ext fun _ => rfl⟩

private lemma isInAdd_of_retract {R : Type u} [Ring R] {M T S : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [AddCommGroup S] [Module R S]
    (hT : IsInAdd R M T) (i : S →ₗ[R] T) (p : T →ₗ[R] S) (hip : p.comp i = LinearMap.id) :
    IsInAdd R M S := by
  obtain ⟨d, f, g, hfg⟩ := hT
  exact ⟨d, f.comp i, p.comp g, LinearMap.ext fun s => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact (congrArg p (congr_fun hfg (i s) : g (f (i s)) = i s)).trans
      (congr_fun hip s)⟩

private lemma isInAdd_prod {R : Type u} [Ring R] {M A B : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : IsInAdd R M A) (hB : IsInAdd R M B) : IsInAdd R M (A × B) := by
  obtain ⟨d₁, f₁, g₁, h₁⟩ := hA; obtain ⟨d₂, f₂, g₂, h₂⟩ := hB
  refine ⟨d₁ + d₂,
    { toFun := fun p => Fin.addCases (f₁ p.1) (f₂ p.2)
      map_add' := fun p q => funext fun i => by
        cases i using Fin.addCases <;> simp [Fin.addCases_left, Fin.addCases_right]
      map_smul' := fun r p => funext fun i => by
        cases i using Fin.addCases <;> simp [Fin.addCases_left, Fin.addCases_right] },
    { toFun := fun h => (g₁ (fun i => h (Fin.castAdd d₂ i)), g₂ (fun j => h (Fin.natAdd d₁ j)))
      map_add' := fun _ _ => Prod.ext (map_add g₁ _ _) (map_add g₂ _ _)
      map_smul' := fun r _ => Prod.ext (map_smul g₁ r _) (map_smul g₂ r _) },
    LinearMap.ext fun p => Prod.ext
      (by simpa [Fin.addCases_left] using congr_fun h₁ p.1)
      (by simpa [Fin.addCases_right] using congr_fun h₂ p.2)⟩

private lemma isInAdd_punit {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    IsInAdd R M PUnit.{u + 1} :=
  ⟨0, 0, 0, LinearMap.ext fun _ => rfl⟩

private lemma ext_isInAdd_right {R : Type u} [Ring R] {M X T : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X] [AddCommGroup T] [Module R T]
    (hT : IsInAdd R M T) {k : ℕ}
    (hX : Subsingleton (Abelian.Ext.{u} (of R X) (of R M) k)) :
    Subsingleton (Abelian.Ext.{u} (of R X) (of R T) k) := by
  obtain ⟨d, f, g, hfg⟩ := hT
  have hpi : Subsingleton (Abelian.Ext.{u}
      (of R ((_ : Fin 1) → X)) (of R ((_ : Fin d) → M)) k) :=
    (ext_pi_subsingleton_iff (fun _ : Fin 1 => X) (fun _ : Fin d => M) k).mpr fun _ _ => hX
  let e1 : X ≃ₗ[R] (Fin 1 → X) :=
    { toFun := fun x _ => x
      invFun := fun h => h 0
      left_inv := fun _ => rfl
      right_inv := fun h => funext fun i => Subsingleton.elim 0 i ▸ rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpi' := (ext_ss_congr e1 (LinearEquiv.refl R (Fin d → M)) k).mpr hpi
  exact ext_subsingleton_of_retract (𝟙 _) (𝟙 _) (Category.id_comp _)
    (ofHom f) (ofHom g) (hom_ext (LinearMap.ext fun t => congr_fun hfg t)) k hpi'

private lemma hasAddCores_of_iso {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] :
    ∀ {m : ℕ} {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
      (X ≃ₗ[R] Y) → HasAddCoresolutionOfLen R M m X → HasAddCoresolutionOfLen R M m Y
  | 0, _, _, _, _, _, _, e, hX =>
      isInAdd_of_retract hX e.symm.toLinearMap e.toLinearMap (LinearMap.ext e.apply_symm_apply)
  | m + 1, _, _, _, _, _, _, e, ⟨T, C, f, p, hT, hf, hp, hpf, hex, hC⟩ =>
      ⟨T, C, f.comp e.symm.toLinearMap, p, hT, hf.comp e.symm.injective, hp,
        LinearMap.ext fun y => congr_fun hpf (e.symm y),
        fun t ht => let ⟨x, hx⟩ := hex t ht; ⟨e x, by simpa using hx⟩, hC⟩

private def HasSCores (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ℕ → ∀ (X : Type u) [AddCommGroup X] [Module R X], Prop
  | 0, X, _, _ => IsInAdd R M X
  | m + 1, X, _, _ =>
      (∀ k : ℕ, 1 ≤ k → Subsingleton (Abelian.Ext.{u} (of R X) (of R M) k)) ∧
      ∃ (T C : ModuleCat.{u} R),
        IsInAdd R M (T : Type u) ∧ ModSES R X (T : Type u) (C : Type u) ∧
        HasSCores R M m (C : Type u)

private lemma hasStrongCores_ext_zero {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] (hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R M) (of R M) k)) :
    ∀ {m : ℕ} {X : Type u} [AddCommGroup X] [Module R X],
      HasSCores R M m X →
      ∀ k : ℕ, 1 ≤ k → Subsingleton (Abelian.Ext.{u} (of R X) (of R M) k)
  | 0, _, _, _, hX, k, hk => by
      obtain ⟨d, f, g, hfg⟩ := hX
      have hpi : Subsingleton (Abelian.Ext.{u}
          (of R ((_ : Fin d) → M)) (of R ((_ : Fin 1) → M)) k) :=
        (ext_pi_subsingleton_iff (fun _ : Fin d => M) (fun _ : Fin 1 => M) k).mpr
          fun _ _ => hort k hk
      let e1 : M ≃ₗ[R] (Fin 1 → M) :=
        { toFun := fun x _ => x, invFun := fun h => h 0, left_inv := fun _ => rfl,
          right_inv := fun h => funext fun i => Subsingleton.elim 0 i ▸ rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hpi' := (ext_ss_congr (LinearEquiv.refl R _) e1 k).mpr hpi
      exact ext_subsingleton_of_retract (ofHom f) (ofHom g)
        (hom_ext (LinearMap.ext fun t => congr_fun hfg t))
        (𝟙 _) (𝟙 _) (Category.id_comp _) k hpi'
  | _ + 1, _, _, _, hX, k, hk => hX.1 k hk

private lemma hasStrongCores_to_addCores {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] :
    ∀ {m : ℕ} {X : Type u} [AddCommGroup X] [Module R X],
      HasSCores R M m X → HasAddCoresolutionOfLen R M m X
  | 0, _, _, _, hX => hX
  | _ + 1, _, _, _, ⟨_, T, C, hT, ⟨f, p, hf, hp, hpf, hex⟩, hC⟩ =>
      ⟨T, C, f, p, hT, hf, hp, hpf, hex, hasStrongCores_to_addCores hC⟩

private lemma hasStrongCores_of_iso {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] :
    ∀ {m : ℕ} {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
      (X ≃ₗ[R] Y) → HasSCores R M m X → HasSCores R M m Y
  | 0, _, _, _, _, _, _, e, hX =>
      isInAdd_of_retract hX e.symm.toLinearMap e.toLinearMap (LinearMap.ext e.apply_symm_apply)
  | _ + 1, _, _, _, _, _, _, e, ⟨hext, T, C, hT, ⟨f, p, hf, hp, hpf, hex⟩, hC⟩ =>
      ⟨fun k hk => (ext_ss_congr e (LinearEquiv.refl R M) k).mp (hext k hk),
       T, C, hT, ⟨f.comp e.symm.toLinearMap, p, hf.comp e.symm.injective, hp,
         LinearMap.ext fun y => congr_fun hpf (e.symm y),
         fun t ht => let ⟨x, hx⟩ := hex t ht; ⟨e x, by simpa using hx⟩⟩, hC⟩

private lemma hasStrongCores_prod_left {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] (hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R M) (of R M) k))
    {A Y : Type u} [AddCommGroup A] [Module R A] [AddCommGroup Y] [Module R Y]
    (hA : IsInAdd R M A) {m : ℕ} (hY : HasSCores R M m Y) :
    HasSCores R M m (A × Y) := by
  have hA0 : HasSCores R M 0 A := hA
  rcases m with _ | m'
  · exact isInAdd_prod hA hY
  · obtain ⟨hYext, T, C, hT, ⟨f, p, hf, hp, hpf, hex⟩, hC⟩ := hY
    refine ⟨fun k hk => ext_prod_left_subsingleton A Y (of R M) k
        (hasStrongCores_ext_zero hort hA0 k hk) (hYext k hk),
      of R (A × ↥T), C, isInAdd_prod hA hT,
      ⟨{ toFun := fun q => (q.1, f q.2), map_add' := fun _ _ => by simp,
         map_smul' := fun _ _ => by simp },
       p.comp (snd R A T),
       fun q₁ q₂ h => by
         change (q₁.1, f q₁.2) = (q₂.1, f q₂.2) at h
         exact Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2),
       fun c => let ⟨t, ht⟩ := hp c; ⟨(0, t), ht⟩,
       LinearMap.ext fun q => congr_fun hpf q.2,
       fun at' hat => let ⟨y, hy⟩ := hex at'.2 hat; ⟨(at'.1, y), Prod.ext rfl hy⟩⟩, hC⟩

private lemma hasStrongCores_ext {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] (hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R M) (of R M) k)) :
    ∀ (s mZ mY : ℕ), mZ + mY ≤ s →
      ∀ {Z W Y : Type u} [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
        [AddCommGroup Y] [Module R Y],
        ModSES R Z W Y → HasSCores R M mZ Z → HasSCores R M mY Y →
        HasSCores R M (max mZ mY) W := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro mZ mY hs Z W Y _ _ _ _ _ _ hses hZ hY; have hYext := hasStrongCores_ext_zero hort hY
    have hWext : ∀ k : ℕ, 1 ≤ k →
        Subsingleton (Abelian.Ext.{u} (of R W) (of R M) k) := fun k hk => by
      obtain ⟨f, g, hf, hg, hfg, hex⟩ := hses
      exact ext_subsingleton_of_shortExact_left (mkShortExact f g hfg hf hg hex)
        (of R M) k (hasStrongCores_ext_zero hort hZ k hk) (hYext k hk)
    rcases mZ with _ | mZ'
    · rw [Nat.zero_max]; obtain ⟨e⟩ := modSES_split hses (ext_isInAdd_right hZ (hYext 1 le_rfl))
      exact hasStrongCores_of_iso e (hasStrongCores_prod_left hort hZ hY)
    · obtain ⟨_, TZ, CZ, hTZ, hsesZ, hCZ⟩ := hZ
      have hpush : ModSES R W (↥TZ × Y) ↥CZ :=
        modSES_pushout_split hses hsesZ (ext_isInAdd_right hTZ (hYext 1 le_rfl))
      rcases mY with _ | mY'
      · rw [Nat.max_zero]; exact ⟨hWext, of R (↥TZ × Y), CZ, isInAdd_prod hTZ hY, hpush, hCZ⟩
      · obtain ⟨_, TY, CY, hTY, ⟨fY, pY, hfY, hpY, hpfY, hexY⟩, hCY⟩ := hY
        have hsesTY : ModSES R (↥TZ × Y) (↥TZ × ↥TY) ↥CY :=
          ⟨{ toFun := fun q => (q.1, fY q.2), map_add' := fun _ _ => by simp,
             map_smul' := fun _ _ => by simp },
           pY.comp (snd R ↥TZ ↥TY),
           fun q₁ q₂ h => by
             change (q₁.1, fY q₁.2) = (q₂.1, fY q₂.2) at h
             exact Prod.ext (Prod.mk.inj h).1 (hfY (Prod.mk.inj h).2),
           fun c => let ⟨t, ht⟩ := hpY c; ⟨(0, t), ht⟩,
           LinearMap.ext fun q => congr_fun hpfY q.2,
           fun qt hqt => let ⟨y, hy⟩ := hexY qt.2 hqt; ⟨(qt.1, y), Prod.ext rfl hy⟩⟩
        obtain ⟨Q, hWQ, hQ⟩ := modSES_comp_coker hpush hsesTY
        have hQcor : HasSCores R M (max mZ' mY') ↥Q :=
          ih (mZ' + mY') (by omega) mZ' mY' le_rfl hQ hCZ hCY
        rw [Nat.succ_max_succ]
        exact ⟨hWext, of R (↥TZ × ↥TY), Q, isInAdd_prod hTZ hTY, hWQ, hQcor⟩

private lemma hasStrongCores_ker {R : Type u} [Ring R] {M X Y Z : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R M) (of R M) k))
    {mY mZ : ℕ} (hses : ModSES R X Y Z)
    (hY : HasSCores R M mY Y) (hZ : HasSCores R M mZ Z) :
    ∃ m : ℕ, HasSCores R M m X := by
  have hXext : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R X) (of R M) k) := fun k hk => by
    obtain ⟨f, g, hf, hg, hfg, hex⟩ := hses; have hS := mkShortExact f g hfg hf hg hex
    refine ⟨fun e₁ e₂ => sub_eq_zero.mp ?_⟩
    have hdeg : 1 + k = k + 1 := add_comm 1 k
    have h0 : hS.extClass.comp (e₁ - e₂) hdeg = 0 :=
      (hasStrongCores_ext_zero hort hZ (k + 1) (by omega)).elim _ 0
    obtain ⟨β, hβ⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hS (of R M) (e₁ - e₂) hdeg h0
    have hβ0 : β = 0 := (hasStrongCores_ext_zero hort hY k hk).elim β 0
    rw [hβ0, Abelian.Ext.comp_zero] at hβ; exact hβ.symm
  rcases mY with _ | mY'
  · exact ⟨mZ + 1, hXext, of R Y, of R Z, hY, hses, hZ⟩
  · obtain ⟨_, TY, CY, hTY, hsesY, hCY⟩ := hY; obtain ⟨Q, hXQ, hQ⟩ := modSES_comp_coker hses hsesY
    exact ⟨max mZ mY' + 1, hXext, TY, Q, hTY, hXQ,
      hasStrongCores_ext hort _ mZ mY' le_rfl hQ hZ hCY⟩

private lemma hasStrongCores_pi {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of R M) (of R M) k))
    {ι : Type u} [Finite ι] (F : ι → Type u)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (hF : ∀ i : ι, ∃ m : ℕ, HasSCores R M m (F i)) :
    ∃ m : ℕ, HasSCores R M m ((i : ι) → F i) := by
  cases nonempty_fintype ι
  classical
  have hfin : ∀ A : Finset ι, ∃ m : ℕ, HasSCores R M m ((i : A) → F i.1) := fun A => by
    induction A using Finset.induction_on with
    | empty =>
      let e : PUnit.{u + 1} ≃ₗ[R] ((i : (∅ : Finset ι)) → F i.1) :=
        { toFun := fun _ i => False.elim (notMem_empty i.1 i.2),
          invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
          right_inv := fun _ => funext fun i => False.elim (notMem_empty i.1 i.2),
          map_add' := fun _ _ => funext fun i => False.elim (notMem_empty i.1 i.2),
          map_smul' := fun _ _ => funext fun i => False.elim (notMem_empty i.1 i.2) }
      exact ⟨0, hasStrongCores_of_iso e (isInAdd_punit M)⟩
    | @insert a s has ih =>
      obtain ⟨ma, hma⟩ := hF a; obtain ⟨ms, hms⟩ := ih
      have hses : ModSES R (F a) (F a × ((i : s) → F i.1)) ((i : s) → F i.1) :=
        ⟨inl R _ _, snd R _ _, fun _ _ h => congrArg Prod.fst h, fun b => ⟨(0, b), rfl⟩,
          LinearMap.ext fun _ => rfl, fun ab h => ⟨ab.1, Prod.ext rfl h.symm⟩⟩
      let e : (F a × ((i : s) → F i.1)) ≃ₗ[R] ((i : (insert a s : Finset ι)) → F i.1) :=
        { toFun := fun p i =>
            if h : i.1 = a then Eq.rec (motive := fun x _ => F x) p.1 h.symm
            else p.2 ⟨i.1, (mem_insert.mp i.2).resolve_left h⟩,
          invFun := fun f => (f ⟨a, mem_insert_self a s⟩, fun i => f ⟨i.1, mem_insert_of_mem i.2⟩),
          left_inv := fun p => Prod.ext (by simp)
            (funext fun i => dif_neg (fun h : i.1 = a => has (h ▸ i.2))),
          right_inv := fun _ => funext fun i => by
            cases i with | mk x hx => by_cases h : x = a; · subst h; simp
                                      · simp [h],
          map_add' := fun _ _ => funext fun i => by
            cases i with | mk x hx => by_cases h : x = a; · subst h; simp
                                      · simp [h],
          map_smul' := fun _ _ => funext fun i => by
            cases i with | mk x hx => by_cases h : x = a; · subst h; simp
                                      · simp [h] }
      exact ⟨max ma ms,
        hasStrongCores_of_iso e (hasStrongCores_ext hort _ ma ms le_rfl hses hma hms)⟩
  obtain ⟨m, hm⟩ := hfin univ
  let e : ((i : (univ : Finset ι)) → F i.1) ≃ₗ[R] ((i : ι) → F i) :=
    { toFun := fun f i => f ⟨i, mem_univ i⟩, invFun := fun f i => f i.1,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ⟨m, hasStrongCores_of_iso e hm⟩

private lemma imod_interval_ses (K : Type u) [Field K] {n l u v w : ℕ}
    (huv : u < v) (hvw : v < w) (hwn : w ≤ n) (hlen : w - u ≤ l) :
    ModSES (Nak K n l)
      (IMod K n l ⟨v, w - 1, by omega, by omega, by omega⟩)
      (IMod K n l ⟨u, w - 1, by omega, by omega, by omega⟩)
      (IMod K n l ⟨u, v - 1, by omega, by omega, by omega⟩) := by
  let I₁ : IPar n l := ⟨v, w - 1, by omega, by omega, by omega⟩
  let I₂ : IPar n l := ⟨u, w - 1, by omega, by omega, by omega⟩
  let I₃ : IPar n l := ⟨u, v - 1, by omega, by omega, by omega⟩
  refine ⟨imodStdHom I₁ I₂ (le_of_lt huv) le_rfl,
    imodStdHom I₂ I₃ le_rfl (show v - 1 ≤ w - 1 by omega),
    fun x₁ x₂ h => funext fun s => ?_,
    fun z => ⟨fun s => if hs : s.1.1 ≤ v - 1 then z ⟨s.1, ⟨s.2.1, hs⟩⟩ else 0, funext fun s => ?_⟩,
    LinearMap.ext fun x => funext fun s => ?_,
    fun y hy => ⟨fun s => y ⟨s.1, ⟨le_trans (le_of_lt huv) s.2.1, s.2.2⟩⟩, funext fun s => ?_⟩⟩
  · have hs := congrFun h ⟨s.1, ⟨le_trans (le_of_lt huv) s.2.1, s.2.2⟩⟩
    change (if h1 : v ≤ s.1.1 then x₁ _ else 0) = (if h1 : v ≤ s.1.1 then x₂ _ else 0) at hs
    rwa [dif_pos s.2.1, dif_pos s.2.1] at hs
  · change (if h1 : u ≤ s.1.1 then (if h2 : s.1.1 ≤ v - 1 then z _ else 0) else 0) = z s
    rw [dif_pos s.2.1, dif_pos s.2.2]
  · change (if h1 : u ≤ s.1.1 then (if h2 : v ≤ s.1.1 then x _ else 0) else 0) = 0
    have hs2 : s.1.1 ≤ v - 1 := s.2.2
    rw [dif_pos s.2.1, dif_neg (by omega)]
  · change (if h1 : v ≤ s.1.1 then y _ else 0) = y s
    by_cases h1 : v ≤ s.1.1
    · rw [dif_pos h1]
    · rw [dif_neg h1]; have hs1 : u ≤ s.1.1 := s.2.1
      have hys := congrFun hy ⟨s.1, ⟨hs1, show s.1.1 ≤ v - 1 by omega⟩⟩
      change (if h2 : u ≤ s.1.1 then y _ else 0) = 0 at hys
      rw [dif_pos hs1] at hys; exact hys.symm

private lemma tiltingSet_hasAddCores_regular (K : Type u) [Field K] {n l : ℕ}
    (hl : 2 ≤ l) (hln : l ≤ n) {S : Finset (IPar n l)} (hS : IsTiltingSet n l S) :
    ∃ m : ℕ, HasAddCoresolutionOfLen (Nak K n l)
      (setMod K n l S) m (Nak K n l) := by
  let B := Nak K n l
  let MS := setMod K n l S
  have hort : ∀ k : ℕ, 1 ≤ k →
      Subsingleton (Abelian.Ext.{u} (of B MS) (of B MS) k) :=
    fun k hk => (ext_setMod_subsingleton_iff K (by omega) S S hk).mpr
      fun I hI J hJ => hS.2 I hI J hJ k hk
  have hmem_cor : ∀ I ∈ S, HasSCores B MS 0 (IMod K n l I) := fun I hI =>
    isInAdd_of_retract (isInAdd_self MS)
      (LinearMap.single B (fun s : {x // x ∈ S} => IMod K n l s.1) ⟨I, hI⟩)
      (proj (R := B) (φ := fun s : {x // x ∈ S} => IMod K n l s.1) ⟨I, hI⟩)
      (LinearMap.ext fun v => by
        classical
        change (if (⟨I, hI⟩ : {x // x ∈ S}) = ⟨I, hI⟩ then v else 0) = v
        rw [if_pos rfl])
  let tree : GradedNoncrossingTree n l := tiltEquiv hl hln ⟨S, hS.1, hS.2⟩
  have htree_eq : tree.1 = (S.filter fun I => ¬isPI l I).image toArc := by
    ext e; simp [tree, tiltEquiv]
  have hPI_mem : ∀ I : IPar n l, isPI l I → I ∈ S := fun I hI => by
    have hsplit := card_filter_add_card_filter_not (s := S) (isPI l)
    have hle_np : (S.filter fun J => ¬isPI l J).card ≤ l - 1 := by
      have hcard : tree.1.card = (S.filter fun J => ¬isPI l J).card := by
        rw [htree_eq]
        refine card_image_of_injOn fun J₁ h1 J₂ h2 heq => ?_
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
        have hf : fromArc hl hln (toArc J₁) (toArc_valid hl hln J₁ h1') =
            fromArc hl hln (toArc J₂) (toArc_valid hl hln J₂ h2') := by congr 1
        rwa [fromArc_toArc hl hln J₁ h1', fromArc_toArc hl hln J₂ h2'] at hf
      rw [← hcard, tree.2.1]
    have hsub : S.filter (isPI l) ⊆ piSet n l hl hln := fun J hJ =>
      (mem_piSet hl hln J).mpr (mem_filter.mp hJ).2
    have hcp := card_projInjSet hl hln
    have heq := eq_of_subset_of_card_le hsub (by have := hS.1; omega)
    exact (mem_filter.mp (heq.symm ▸ (mem_piSet hl hln I).mpr hI)).1
  have harc_mem : ∀ (e : ℕ × ℕ × ℕ) (he : e ∈ tree.1),
      fromArc hl hln e (tree.2.2.1 e he) ∈ S := fun e he => by
    obtain ⟨I, hI, rfl⟩ := mem_image.mp (htree_eq ▸ he)
    rw [fromArc_toArc hl hln I (mem_filter.mp hI).2]; exact (mem_filter.mp hI).1
  have hshift : ∀ (d x y h : ℕ) (hv : IsValidArc n l (x, y, h)),
      arcCap (n / l) (n % l) x y - h ≤ d →
      (∃ m, HasSCores B MS m (IMod K n l (fromArc hl hln (x, y, h) hv))) →
      ∃ m, HasSCores B MS m
        (IMod K n l (fromArc hl hln (x, y, arcCap (n / l) (n % l) x y)
          ⟨hv.1, hv.2.1, le_rfl⟩)) := by
    intro d
    induction d with
    | zero =>
      intro x y h hv hd hcor
      have hh : h = arcCap (n / l) (n % l) x y := le_antisymm hv.2.2 (by omega)
      subst hh; exact hcor
    | succ d ih =>
      intro x y h hv hd ⟨m, hm⟩
      by_cases htop : h = arcCap (n / l) (n % l) x y
      · subst htop; exact ⟨m, hm⟩
      · have hv' : IsValidArc n l (x, y, h + 1) := ⟨hv.1, hv.2.1,
        Nat.succ_le_of_lt (lt_of_le_of_ne hv.2.2 htop)⟩
        obtain ⟨hnp, hsyz⟩ := syzParam_fromArc hl hln hv hv'
        let I := fromArc hl hln (x, y, h) hv
        have hI_pi : I.a + l ≤ n := by
          have hb' := (fromArc hl hln (x, y, h + 1) hv').hb; have := hv.1; have := hv.2.1
          dsimp only [I, fromArc] at hb' ⊢
          by_cases hp : h % 2 = 0
          · have hp' : ¬((h + 1) % 2 = 0) := by omega
            have hd' : (h + 1) / 2 = h / 2 := by omega
            simp only [hp, hp', ↓reduceDIte, hd', Nat.add_mul, one_mul] at hb' ⊢; omega
          · have hp' : (h + 1) % 2 = 0 := by omega
            have hd' : (h + 1) / 2 = h / 2 + 1 := by omega
            simp only [hp, hp', ↓reduceDIte, hd', Nat.add_mul, one_mul] at hb' ⊢; omega
        let P : IPar n l := ⟨I.a, I.a + l - 1, by omega, by omega, by omega⟩
        have hP_cor : HasSCores B MS 0 (IMod K n l P) :=
          hmem_cor P (hPI_mem P (by dsimp [isPI, P]; omega))
        have hIb_lt : I.b + 1 < I.a + l := by
          have : I.b < min (I.a + l - 1) (n - 1) := hnp; omega
        have hses : ModSES B (IMod K n l (fromArc hl hln (x, y, h + 1) hv'))
            (IMod K n l P) (IMod K n l I) := by
          have h1 := imod_interval_ses K (n := n) (l := l)
            (u := I.a) (v := I.b + 1) (w := I.a + l)
            (Nat.lt_succ_of_le I.hab) hIb_lt hI_pi (Nat.add_sub_cancel_left I.a l).le
          have hI1 : (⟨I.b + 1, I.a + l - 1, by omega, by omega, by have := I.hab; omega⟩ :
              IPar n l) = fromArc hl hln (x, y, h + 1) hv' := by
            rw [← hsyz]
            refine ipar_ext rfl ?_
            dsimp only [syzParam]
            exact (min_eq_left (show I.a + l - 1 ≤ n - 1 by omega)).symm
          have hI3 : (⟨I.a, I.b + 1 - 1, I.hab, I.hb, I.hlen⟩ :
              IPar n l) = I := ipar_ext rfl rfl
          rw [hI1, hI3] at h1; exact h1
        exact ih x y (h + 1) hv' (by omega) (hasStrongCores_ker hort hses hP_cor hm)
  let q := n / l; let r := n % l
  have hdn : n = q * l + r := by rw [mul_comm]; exact (Nat.div_add_mod n l).symm
  have hrl : r < l := Nat.mod_lt n (by omega)
  have hq1 : 1 ≤ q := Nat.div_pos hln (by omega)
  let τ : ℕ → ℕ := fun z => if z ≤ r then q * l + z else (q - 1) * l + z
  have hql : q * l = (q - 1) * l + l := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, one_mul]
  have hτ_bounds : ∀ z < l, n - l + 1 ≤ τ z ∧ τ z ≤ n ∧ (τ z = n ↔ z = r) := fun z hz => by
    dsimp only [τ]; split_ifs <;> omega
  have hτ_inj : ∀ z₁ < l, ∀ z₂ < l, τ z₁ = τ z₂ → z₁ = z₂ := fun z₁ h1 z₂ h2 heq => by
    dsimp only [τ] at heq; split_ifs at heq <;> omega
  have htop_edge : ∀ {z₁ z₂ : ℕ}, z₁ < l → z₂ < l → ArcAdj tree.1 z₁ z₂ →
      ∀ (hlo : min (τ z₁) (τ z₂) ≤ max (τ z₁) (τ z₂) - 1)
        (hhi : max (τ z₁) (τ z₂) - 1 < n)
        (hlen : max (τ z₁) (τ z₂) - 1 - min (τ z₁) (τ z₂) < l),
        ∃ m : ℕ, HasSCores B MS m (IMod K n l ⟨_, _, hlo, hhi, hlen⟩) := by
    suffices hdir : ∀ {x y h : ℕ}, (x, y, h) ∈ tree.1 →
        ∀ (hlo : min (τ x) (τ y) ≤ max (τ x) (τ y) - 1)
          (hhi : max (τ x) (τ y) - 1 < n)
          (hlen : max (τ x) (τ y) - 1 - min (τ x) (τ y) < l),
          ∃ m : ℕ, HasSCores B MS m (IMod K n l ⟨_, _, hlo, hhi, hlen⟩) by
      rintro z₁ z₂ _ _ ⟨h, hh | hh⟩ hlo hhi hlen
      · exact hdir hh hlo hhi hlen
      · obtain ⟨m, hm⟩ := hdir hh (by rwa [min_comm, max_comm]) (by rwa [max_comm])
          (by rwa [min_comm, max_comm])
        refine ⟨m, ?_⟩
        have heqI : (⟨min (τ z₂) (τ z₁), max (τ z₂) (τ z₁) - 1,
            by rwa [min_comm, max_comm], by rwa [max_comm],
            by rwa [min_comm, max_comm]⟩ : IPar n l) = ⟨_, _, hlo, hhi, hlen⟩ :=
          ipar_ext (min_comm _ _) (by dsimp only; rw [max_comm])
        rwa [← heqI]
    intro x y h he hlo hhi hlen; have hv := tree.2.2.1 (x, y, h) he
    obtain ⟨m, hm⟩ := hshift _ x y h hv le_rfl ⟨0, hmem_cor _ (harc_mem (x, y, h) he)⟩
    have hxy : x < y := hv.1; have hyl : y < l := hv.2.1
    have hIeq : fromArc hl hln (x, y, arcCap q r x y) ⟨hxy, hyl, le_rfl⟩ =
        ⟨min (τ x) (τ y), max (τ x) (τ y) - 1, hlo, hhi, hlen⟩ := by
      apply ipar_ext <;> dsimp only [fromArc, arcCap, τ]
      · by_cases hyr : y ≤ r
        · have hxr : x ≤ r := le_trans (le_of_lt hxy) hyr
          simp only [hyr, hxr, ↓reduceIte, show (2 * q) % 2 = 0 by omega, ↓reduceDIte,
            show 2 * q / 2 = q by omega]; omega
        · by_cases hxr : x ≤ r
          · simp only [hyr, hxr, ↓reduceIte, show ¬((2 * q - 1) % 2 = 0) by omega, ↓reduceDIte,
              show (2 * q - 1) / 2 = q - 1 by omega]; omega
          · simp only [hyr, hxr, ↓reduceIte, show (2 * q - 2) % 2 = 0 by omega, ↓reduceDIte,
              show (2 * q - 2) / 2 = q - 1 by omega]; omega
      · by_cases hyr : y ≤ r
        · have hxr : x ≤ r := le_trans (le_of_lt hxy) hyr
          simp only [hyr, hxr, ↓reduceIte, show (2 * q) % 2 = 0 by omega, ↓reduceDIte,
            show 2 * q / 2 = q by omega]; omega
        · by_cases hxr : x ≤ r
          · simp only [hyr, hxr, ↓reduceIte, show ¬((2 * q - 1) % 2 = 0) by omega, ↓reduceDIte,
              show (2 * q - 1) / 2 = q - 1 by omega, show q - 1 + 1 = q by omega]; omega
          · simp only [hyr, hxr, ↓reduceIte, show (2 * q - 2) % 2 = 0 by omega, ↓reduceDIte,
              show (2 * q - 2) / 2 = q - 1 by omega]; omega
    exact ⟨m, hIeq ▸ hm⟩
  have hconn : ∀ u ∈ range l, ∀ v ∈ range l, ArcReach tree.1 u v :=
    (arc_forest (V := range l) ⟨0, mem_range.mpr (by omega)⟩
      (fun e he => ⟨mem_range.mpr (lt_trans (tree.2.2.1 e he).1 (tree.2.2.1 e he).2.1),
        mem_range.mpr (tree.2.2.1 e he).2.1⟩)
      (fun e he => (tree.2.2.1 e he).1) tree.2.2.2).2.mp
      (by rw [card_range]; exact tree.2.1)
  have hpath : ∀ (w : List ℕ), w.Nodup → w.IsChain (ArcAdj tree.1) →
      (∀ x ∈ w, x < l) → w.getLast? = some r →
      ∀ u (hu : u < l) (hur : u ≠ r), w.head? = some u →
      ∀ (hlo : τ u ≤ n - 1) (hhi : n - 1 < n) (hlen : n - 1 - τ u < l),
        ∃ m : ℕ, HasSCores B MS m (IMod K n l ⟨τ u, n - 1, hlo, hhi, hlen⟩) := by
    intro w
    induction w with
    | nil => intro _ _ _ _ _ _ _ h; simp at h
    | cons a ws ih =>
      intro hwnd hwch hwl hwlast u hul hur hwu hlo hhi hlen
      simp only [List.head?_cons, Option.some.injEq] at hwu; subst hwu; have hba := hτ_bounds a hul
      have ha_lt : τ a < n := lt_of_le_of_ne hba.2.1 (mt hba.2.2.mp hur)
      cases ws with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hwlast; exact absurd hwlast hur
      | cons v vs =>
        have hadj : ArcAdj tree.1 a v := (List.isChain_cons_cons.mp hwch).1
        have hvl : v < l := hwl v (List.mem_cons_of_mem a List.mem_cons_self)
        have hbv := hτ_bounds v hvl
        have hav_ne : τ a ≠ τ v := fun h =>
          (List.nodup_cons.mp hwnd).1 (hτ_inj a hul v hvl h ▸ List.mem_cons_self)
        by_cases hvr : v = r
        · have hτr : τ v = n := hbv.2.2.mpr hvr
          obtain ⟨me, hme⟩ := htop_edge hul hvl hadj (by omega) (by omega) (by omega)
          have heqI : (⟨min (τ a) (τ v), max (τ a) (τ v) - 1,
              by omega, by omega, by omega⟩ : IPar n l) = ⟨τ a, n - 1, hlo, hhi, hlen⟩ :=
            ipar_ext (by dsimp only; omega) (by dsimp only; omega)
          exact ⟨me, heqI ▸ hme⟩
        · have hv_lt : τ v < n := lt_of_le_of_ne hbv.2.1 (mt hbv.2.2.mp hvr)
          obtain ⟨mv, hmv⟩ := ih (List.nodup_cons.mp hwnd).2
            (List.isChain_cons_cons.mp hwch).2
            (fun x hx => hwl x (List.mem_cons_of_mem a hx))
            (by simpa using hwlast) v hvl hvr rfl (by omega) hhi (by omega)
          obtain ⟨me, hme⟩ := htop_edge hul hvl hadj (by omega) (by omega) (by omega)
          rcases lt_or_gt_of_ne hav_ne with hlt | hgt
          · have hses := imod_interval_ses K (l := l) (u := τ a) (v := τ v) (w := n)
              hlt hv_lt le_rfl (by have := hba.1; have := hln; omega)
            have heqE : (⟨min (τ a) (τ v), max (τ a) (τ v) - 1,
                by omega, by omega, by have := hba.1; have := hln; omega⟩ : IPar n l) =
                ⟨τ a, τ v - 1, by omega, by omega, by have := hba.1; have := hln; omega⟩ :=
              ipar_ext (min_eq_left (le_of_lt hlt))
                (by dsimp only; rw [max_eq_right (le_of_lt hlt)])
            exact ⟨max mv me, hasStrongCores_ext hort _ mv me le_rfl hses hmv (heqE ▸ hme)⟩
          · have hses := imod_interval_ses K (l := l) (u := τ v) (v := τ a) (w := n)
              hgt ha_lt le_rfl (by have := hbv.1; have := hln; omega)
            have heqE : (⟨min (τ a) (τ v), max (τ a) (τ v) - 1,
                by omega, by omega, by have := hbv.1; have := hln; omega⟩ : IPar n l) =
                ⟨τ v, τ a - 1, by omega, by omega, by have := hbv.1; have := hln; omega⟩ :=
              ipar_ext (min_eq_right (le_of_lt hgt))
                (by dsimp only; rw [max_eq_left (le_of_lt hgt)])
            exact hasStrongCores_ker hort hses hmv (heqE ▸ hme)
  have hproj_all : ∀ a : Fin n,
      ∃ m : ℕ, HasSCores B MS m (IMod K n l (projParam (by omega) a.1 a.2)) := fun a => by
    by_cases hpi : a.1 + l ≤ n
    · exact ⟨0, hmem_cor _ (hPI_mem _ (by dsimp [isPI, projParam]; have := a.2; omega))⟩
    · let z := a.1 % l
      have hzl : z < l := Nat.mod_lt a.1 (by omega)
      have hda : a.1 = (a.1 / l) * l + z := by rw [mul_comm]; exact (Nat.div_add_mod a.1 l).symm
      have haz : τ z = a.1 := by
        dsimp only [τ]; have ha2 := a.2
        have h1 : a.1 / l ≤ q := Nat.div_le_div_right (le_of_lt ha2)
        by_cases hzr : z ≤ r
        · rw [if_pos hzr]
          have hqeq : a.1 / l = q := by
            by_contra hne
            have h2 : (a.1 / l + 1) * l ≤ q * l := Nat.mul_le_mul_right l (by omega)
            rw [Nat.add_mul, one_mul] at h2; omega
          rw [← hqeq]; omega
        · rw [if_neg hzr]
          have hne_q : a.1 / l ≠ q := fun h => by rw [h] at hda; omega
          have hqeq : a.1 / l = q - 1 := by
            by_contra hne
            have h2 : (a.1 / l + 2) * l ≤ q * l := Nat.mul_le_mul_right l (by omega)
            have h2' : (a.1 / l) * l + 2 * l ≤ q * l := by rwa [Nat.add_mul] at h2
            omega
          rw [← hqeq]; omega
      have hzr : z ≠ r := fun h => by
        have := (hτ_bounds z hzl).2.2.mpr h; rw [haz] at this; have := a.2; omega
      obtain ⟨w, hwnd, hwch, hwhd, hwlast⟩ := arcReach_exists_simple_path
        (hconn z (mem_range.mpr hzl) r (mem_range.mpr hrl))
      have hwl : ∀ x ∈ w, x < l := fun x hx => by
        rcases eq_or_ne x z with rfl | hxz
        · exact hzl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hi0 : 0 < i := by
            by_contra h0
            have hi' : i = 0 := by omega
            subst hi'
            cases w with | nil => simp at hi | cons c cs =>
              simp only [List.head?_cons, Option.some.injEq] at hwhd; exact hxz hwhd
          have hadj : ArcAdj tree.1 (w[i - 1]'(by omega)) (w[i]'hi) := by
            simpa [show i - 1 + 1 = i by omega] using List.IsChain.getElem hwch (i - 1) (by omega)
          rcases hadj with ⟨_, hc | hc⟩
          · exact (tree.2.2.1 _ hc).2.1
          · exact lt_trans (tree.2.2.1 _ hc).1 (tree.2.2.1 _ hc).2.1
      have ha2 := a.2
      obtain ⟨m, hm⟩ := hpath w hwnd hwch hwl hwlast z hzl hzr hwhd
        (by omega) (by omega) (by omega)
      have heqP : (⟨τ z, n - 1, by omega, by omega, by omega⟩ : IPar n l) =
          projParam (by omega) a.1 a.2 :=
        ipar_ext haz (by dsimp [projParam]; omega)
      exact ⟨m, heqP ▸ hm⟩
  obtain ⟨m, hm⟩ := hasStrongCores_pi hort
    (fun a : ULift.{u} (Fin n) => IMod K n l (projParam (by omega) a.down.1 a.down.2))
    (fun a => hproj_all a.down)
  let eLift : ((a : ULift.{u} (Fin n)) → IMod K n l (projParam (by omega) a.down.1 a.down.2))
      ≃ₗ[B] ((a : Fin n) → IMod K n l (projParam (by omega) a.1 a.2)) :=
    { toFun := fun f a => f (ULift.up a), invFun := fun g a => g a.down,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hm := hasStrongCores_of_iso eLift hm
  exact ⟨m, hasStrongCores_to_addCores
    (hasStrongCores_of_iso (regularDecomp (n := n) (l := l) K (by omega)).symm hm)⟩

private def nakIdemEnd (K : Type u) [Field K] {n l : ℕ}
    (W : Type u) [AddCommGroup W] [Module (Nak K n l) W] (a : Fin n) :
    let _ : Module K W := compHom W (algebraMap K (Nak K n l))
    W →ₗ[K] W :=
  let _ : Module K W := compHom W (algebraMap K (Nak K n l))
  { toFun := fun x => nPath (K := K) (l := l) a.1 a.1 le_rfl a.2 • x,
    map_add' := fun x y => smul_add _ x y,
    map_smul' := fun c x => by
      change nPath (K := K) (l := l) a.1 a.1 le_rfl a.2 • (algebraMap K (Nak K n l) c • x) =
        algebraMap K (Nak K n l) c • (nPath (K := K) (l := l) a.1 a.1 le_rfl a.2 • x)
      rw [← mul_smul, ← mul_smul, ← nak_algMap_comm c] }

private lemma finrank_exact_of_surj {K : Type u} [Field K]
    {A B C : Type u} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Finite K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (p : B →ₗ[K] C) (hf : Function.Injective f) (hp : Function.Surjective p)
    (hker : ker p = LinearMap.range f) :
    finrank K B = finrank K A + finrank K C := by
  have h0 := (LinearMap.finrank_range_add_finrank_ker p).symm
  have h1 : finrank K (LinearMap.range p) = finrank K C :=
    LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hp))
  have h2 : finrank K (ker p) = finrank K A := by
    rw [hker]; exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf)).symm
  omega

private lemma pathRank_of_modSES (K : Type u) [Field K] {n l : ℕ}
    (X Y Z : Type u) [AddCommGroup X] [Module (Nak K n l) X]
    [AddCommGroup Y] [Module (Nak K n l) Y] [AddCommGroup Z] [Module (Nak K n l) Z]
    [Finite (Nak K n l) Y] (a : Fin n) (hses : ModSES (Nak K n l) X Y Z) :
    pathRank (n := n) (l := l) K Y a.1 a.1 =
      pathRank (n := n) (l := l) K X a.1 a.1 + pathRank (n := n) (l := l) K Z a.1 a.1 := by
  let B := Nak K n l
  obtain ⟨f, p, hf, hp, hpf, hex⟩ := hses; have ha : a.1 ≤ a.1 ∧ a.1 < n := ⟨le_rfl, a.2⟩
  let _ : Module K X := compHom X (algebraMap K B)
  let _ : Module K Y := compHom Y (algebraMap K B)
  let _ : Module K Z := compHom Z (algebraMap K B)
  have _ : IsScalarTower K B Y := ⟨fun c r y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : Finite K Y := Module.Finite.trans B Y
  let pX := nakIdemEnd (n := n) (l := l) K X a
  let pY := nakIdemEnd (n := n) (l := l) K Y a
  let pZ := nakIdemEnd (n := n) (l := l) K Z a
  let fR : LinearMap.range pX →ₗ[K] LinearMap.range pY :=
    { toFun := fun x => ⟨f x.1, let ⟨x₀, hx⟩ := x.2
        ⟨f x₀, (f.map_smul _ x₀).symm.trans (congrArg f hx)⟩⟩,
      map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1),
      map_smul' := fun c x => Subtype.ext (f.map_smul (algebraMap K B c) x.1) }
  let pR : LinearMap.range pY →ₗ[K] LinearMap.range pZ :=
    { toFun := fun y => ⟨p y.1, let ⟨y₀, hy⟩ := y.2
        ⟨p y₀, (p.map_smul _ y₀).symm.trans (congrArg p hy)⟩⟩,
      map_add' := fun x y => Subtype.ext (p.map_add x.1 y.1),
      map_smul' := fun c x => Subtype.ext (p.map_smul (algebraMap K B c) x.1) }
  have hfR : Function.Injective fR := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hpR : Function.Surjective pR := fun z =>
    let ⟨z₀, hz⟩ := z.2; let ⟨y₀, hy₀⟩ := hp z₀
    ⟨⟨pY y₀, ⟨y₀, rfl⟩⟩, Subtype.ext ((p.map_smul _ y₀).trans (hy₀.symm ▸ hz))⟩
  have hkerR : ker pR = LinearMap.range fR := Submodule.ext fun y =>
    ⟨fun hy => by
      obtain ⟨x, hx⟩ := hex y.1 (congrArg Subtype.val hy); obtain ⟨y₀, hy₀⟩ := y.2
      have hidem : nPath (K := K) (l := l) a.1 a.1 le_rfl a.2 • y.1 = y.1 := by
        rw [← hy₀]; exact (mul_smul _ _ y₀).symm.trans
          (congrArg (· • y₀) (nakPath_mul_nakPath le_rfl le_rfl a.2))
      exact ⟨⟨pX x, ⟨x, rfl⟩⟩, Subtype.ext ((f.map_smul _ x).trans ((congrArg _ hx).trans hidem))⟩,
     by rintro ⟨x, rfl⟩; exact Subtype.ext (congr_fun hpf x.1)⟩
  have hdim := finrank_exact_of_surj fR pR hfR hpR hkerR
  rw [pathRank, dif_pos ha, pathRank, dif_pos ha, pathRank, dif_pos ha]; exact hdim

private lemma isInAdd_setMod_decomp (K : Type u) [Field K] {n l : ℕ} (hl1 : 1 ≤ l)
    (S : Finset (IPar n l)) (T : Type u) [AddCommGroup T] [Module (Nak K n l) T]
    (hT : IsInAdd (Nak K n l) (setMod K n l S) T) :
    Finite (Nak K n l) T ∧ ∃ (k : ℕ) (fn : Fin k → IPar n l), (∀ i : Fin k, fn i ∈ S) ∧
        Nonempty (((i : Fin k) → IMod K n l (fn i)) ≃ₗ[Nak K n l] T) := by
  let B := Nak K n l
  obtain ⟨d, f, g, hfg⟩ := hT; obtain ⟨fs, _, hfs_mem, ⟨eS⟩⟩ := setMod_iso_pi_fin K S
  have _ : Finite B (setMod K n l S) := Module.Finite.equiv eS.symm
  have hfinT : Finite B T :=
    Module.Finite.of_surjective g fun t => ⟨f t, congr_fun hfg t⟩
  obtain ⟨k, fn, ⟨eT⟩⟩ := exists_interval_decomp (n := n) K hl1 T
  refine ⟨hfinT, k, fn, fun i => ?_, ⟨eT⟩⟩
  let Kker := ker g
  let eSplit : (T × Kker) ≃ₗ[B] (Fin d → setMod K n l S) := linearEquivOfRetract g f hfg
  have _ : Finite B Kker := Module.Finite.of_surjective
    ((snd B T Kker).comp eSplit.symm.toLinearMap)
    fun y => ⟨eSplit (0, y), by simp⟩
  obtain ⟨mk, fk, ⟨eK⟩⟩ := exists_interval_decomp (n := n) K hl1 Kker
  let fL : Fin (k + mk) → IPar n l := Fin.addCases fn fk
  have heqL : ∀ j : Fin k, fL (Fin.castAdd mk j) = fn j := Fin.addCases_left
  have heqR : ∀ j : Fin mk, fL (Fin.natAdd k j) = fk j := Fin.addCases_right
  have hrec_add : ∀ {I J : IPar n l} (h : I = J) (x y : IMod K n l I),
      h ▸ (x + y) = (h ▸ x) + (h ▸ y) := fun h _ _ => by cases h; rfl
  have hrec_smul : ∀ {I J : IPar n l} (h : I = J) (r : B) (x : IMod K n l I),
      h ▸ (r • x) = r • (h ▸ x) := fun h _ _ => by cases h; rfl
  let eL : ((j : Fin (k + mk)) → IMod K n l (fL j)) ≃ₗ[B] (T × Kker) :=
    { toFun := fun h => (eT (fun j => heqL j ▸ h (Fin.castAdd mk j)),
        eK (fun j => heqR j ▸ h (Fin.natAdd k j))),
      invFun := fun q j => Fin.addCases (motive := fun j => IMod K n l (fL j))
        (fun i => (heqL i).symm ▸ eT.symm q.1 i)
        (fun i => (heqR i).symm ▸ eK.symm q.2 i) j,
      left_inv := fun h => funext fun j => by
        cases j using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, eT.symm_apply_apply]
          exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
        | right i =>
          simp only [Fin.addCases_right, eK.symm_apply_apply]
          exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _)),
      right_inv := fun q => Prod.ext
        (by dsimp only
            exact (congrArg eT (funext fun i => by
              simp only [Fin.addCases_left]
              exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _)))).trans
              (eT.apply_symm_apply q.1))
        (by dsimp only
            exact (congrArg eK (funext fun i => by
              simp only [Fin.addCases_right]
              exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _)))).trans
              (eK.apply_symm_apply q.2)),
      map_add' := fun h₁ h₂ => Prod.ext
        (by change eT _ = eT _ + eT _; rw [← map_add eT]
            exact congrArg eT (funext fun i => hrec_add (heqL i) _ _))
        (by change eK _ = eK _ + eK _; rw [← map_add eK]
            exact congrArg eK (funext fun i => hrec_add (heqR i) _ _)),
      map_smul' := fun r h => Prod.ext
        (by change eT _ = r • eT _; rw [← map_smul eT]
            exact congrArg eT (funext fun i => hrec_smul (heqL i) r _))
        (by change eK _ = r • eK _; rw [← map_smul eK]
            exact congrArg eK (funext fun i => hrec_smul (heqR i) r _)) }
  let fR : Fin d × Fin S.card → IPar n l := fun p => fs p.2
  let eFin := Fintype.equivFin (Fin d × Fin S.card)
  have heR : ∀ (a : Fin d) (b : Fin S.card), fR (eFin.symm (eFin (a, b))) = fs b :=
    fun a b => congrArg (fun p => fs p.2) (eFin.symm_apply_apply (a, b))
  let eR : ((j : Fin (Fintype.card (Fin d × Fin S.card))) → IMod K n l (fR (eFin.symm j)))
      ≃ₗ[B] (Fin d → setMod K n l S) :=
    { toFun := fun h a => eS.symm (fun b => heR a b ▸ h (eFin (a, b))),
      invFun := fun y j => eS (y (eFin.symm j).1) (eFin.symm j).2,
      left_inv := fun h => funext fun j => by
        dsimp only; rw [eS.apply_symm_apply]
        exact eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq h (eFin.apply_symm_apply j))),
      right_inv := fun y => funext fun a => by
        dsimp only
        refine (congrArg eS.symm (funext fun b => ?_)).trans (eS.symm_apply_apply (y a))
        exact eq_of_heq ((eqRec_heq _ _).trans (by rw [eFin.symm_apply_apply (a, b)])),
      map_add' := fun h₁ h₂ => funext fun a => by
        change eS.symm _ = eS.symm _ + eS.symm _; rw [← map_add eS.symm]
        exact congrArg eS.symm (funext fun b => hrec_add (heR a b) _ _),
      map_smul' := fun r h => funext fun a => by
        change eS.symm _ = r • eS.symm _; rw [← map_smul eS.symm]
        exact congrArg eS.symm (funext fun b => hrec_smul (heR a b) r _) }
  have hmult := card_eq_of_pi_iso (eL.trans (eSplit.trans eR.symm)) (fn i)
  have hpos : 0 < (univ.filter fun j : Fin (k + mk) => fL j = fn i).card :=
    card_pos.mpr ⟨Fin.castAdd mk i, mem_filter.mpr ⟨mem_univ _, Fin.addCases_left i⟩⟩
  rw [hmult] at hpos; obtain ⟨j, hj⟩ := card_pos.mp hpos
  exact (hfs_mem (fn i)).mpr ⟨(eFin.symm j).2, (mem_filter.mp hj).2⟩

private lemma projInjSet_subset_of_cores (K : Type u) [Field K] {n l : ℕ}
    (hl : 2 ≤ l) (hln : l ≤ n) (S : Finset (IPar n l))
    {m₀ : ℕ} (hcor : HasAddCoresolutionOfLen (Nak K n l) (setMod K n l S) m₀
      (Nak K n l)) :
    piSet n l hl hln ⊆ S := by
  let B := Nak K n l
  have hl1 : 1 ≤ l := by omega
  intro I hI; have hpi : I.b + 1 = I.a + l := (mem_piSet hl hln I).mp hI
  obtain ⟨T₀, _, _, hT₀, f, hf⟩ : ∃ (T₀ : Type u) (_ : AddCommGroup T₀) (_ : Module B T₀),
      IsInAdd B (setMod K n l S) T₀ ∧ ∃ f : B →ₗ[B] T₀, Function.Injective f := by
    rcases m₀ with _ | _
    · exact ⟨B, inferInstance, inferInstance, hcor, LinearMap.id, Function.injective_id⟩
    · obtain ⟨T₀, _, f, _, hT₀, hf, _, _, _, _⟩ := hcor
      exact ⟨T₀, inferInstance, inferInstance, hT₀, f, hf⟩
  obtain ⟨_, k, fn, hfnS, ⟨eT⟩⟩ := isInAdd_setMod_decomp (n := n) (l := l) K hl1 S T₀ hT₀
  have ha_lt : I.a < n := lt_of_le_of_lt I.hab I.hb
  have hnz : nPath (K := K) (l := l) I.a I.b I.hab I.hb ≠ 0 := fun h0 => by
    have h1 : (nPath (K := K) (l := l) I.a I.b I.hab I.hb •
        imodBasis (K := K) I I.a le_rfl I.hab) ⟨⟨I.b, I.hb⟩, ⟨I.hab, le_rfl⟩⟩ = 0 := by
      rw [h0, zero_smul]; rfl
    rw [nakPath_smul_top I I.hab le_rfl] at h1
    change (if I.b = I.b then (1 : K) else 0) = 0 at h1
    rw [if_pos rfl] at h1; exact one_ne_zero h1
  have hfnz : eT.symm (f (nPath I.a I.b I.hab I.hb)) ≠ 0 := fun h0 =>
    hnz (hf ((eT.symm.injective (h0.trans eT.symm.map_zero.symm)).trans f.map_zero.symm))
  have hsmul : eT.symm (f (nPath I.a I.b I.hab I.hb)) =
      nPath (K := K) (l := l) I.a I.b I.hab I.hb • eT.symm (f 1) := by
    rw [← eT.symm.map_smul, ← f.map_smul, smul_eq_mul, mul_one]
  rw [hsmul] at hfnz
  obtain ⟨i, hi⟩ : ∃ i : Fin k,
      nPath (K := K) (l := l) I.a I.b I.hab I.hb • (eT.symm (f 1) i) ≠ 0 := by
    by_contra hall
    exact hfnz (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
  obtain ⟨s, hs⟩ : ∃ s : IntIdx n (fn i).a (fn i).b,
      (nPath (K := K) (l := l) I.a I.b I.hab I.hb • (eT.symm (f 1) i)) s ≠ 0 := by
    by_contra hall
    exact hi (funext fun s => Classical.not_not.mp fun h => hall ⟨s, h⟩)
  rw [nakPath_smul_imod] at hs
  by_cases hsb : s.1.1 = I.b
  · rw [if_pos hsb] at hs
    by_cases ha_in : (fn i).a ≤ I.a ∧ I.a ≤ (fn i).b
    · have := s.2.2; have := (fn i).hlen
      have hIeq : fn i = I := ipar_ext (by omega) (by omega)
      exact hIeq ▸ hfnS i
    · rw [dif_neg ha_in] at hs; exact absurd rfl hs
  · rw [if_neg hsb] at hs; exact absurd rfl hs

private lemma card_eq_n_of_miyashita_setMod (K : Type u) [Field K] {n l : ℕ}
    (hl : 2 ≤ l) (hln : l ≤ n) (S : Finset (IPar n l))
    (hort : ∀ I ∈ S, ∀ J ∈ S, ∀ k : ℕ, 1 ≤ k → ¬extNonzero I J k)
    {m₀ : ℕ} (hcor : HasAddCoresolutionOfLen (Nak K n l)
      (setMod K n l S) m₀ (Nak K n l)) :
    S.card = n := by
  let B := Nak K n l
  have hl1 : 1 ≤ l := by omega
  have _ : Finite K B := by
    have e := regularDecomp (n := n) (l := l) K hl1
    let eK : B ≃ₗ[K] ((a : Fin n) → IMod K n l (projParam hl1 a.1 a.2)) :=
      { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
        map_add' := e.map_add', map_smul' := linearMap_nak_to_K e.toLinearMap }
    exact Module.Finite.equiv eK.symm
  have hadd_decomp := isInAdd_setMod_decomp (n := n) (l := l) K hl1 S
  have hPI_sub : piSet n l hl hln ⊆ S := projInjSet_subset_of_cores K hl hln S hcor
  let S_pi := S.filter (isPI l)
  let S_np := S.filter (fun I => ¬isPI l I)
  have hsplit : S_pi.card + S_np.card = S.card :=
    card_filter_add_card_filter_not (s := S) (isPI l)
  have hpi_eq : S_pi = piSet n l hl hln :=
    Subset.antisymm
      (fun I hI => (mem_piSet hl hln I).mpr (mem_filter.mp hI).2)
      (fun I hI => mem_filter.mpr ⟨hPI_sub hI, (mem_piSet hl hln I).mp hI⟩)
  let T := S_np.image toArc
  have hinj_on : ∀ I₁ ∈ S_np, ∀ I₂ ∈ S_np, toArc I₁ = toArc I₂ → I₁ = I₂ :=
    fun I₁ h1 I₂ h2 heq => by
      have : fromArc hl hln (toArc I₁) (toArc_valid hl hln I₁ (mem_filter.mp h1).2) =
          fromArc hl hln (toArc I₂) (toArc_valid hl hln I₂ (mem_filter.mp h2).2) := by
        congr 1
      rwa [fromArc_toArc hl hln I₁ (mem_filter.mp h1).2,
        fromArc_toArc hl hln I₂ (mem_filter.mp h2).2] at this
  have hTcard : T.card = S_np.card := card_image_of_injOn hinj_on
  have hTval : ∀ e ∈ T, IsValidArc n l e := fun e he => by
    obtain ⟨I, hI, rfl⟩ := mem_image.mp he; exact toArc_valid hl hln I (mem_filter.mp hI).2
  have hTcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
    obtain ⟨I₁, hI₁, rfl⟩ := mem_image.mp h1; obtain ⟨I₂, hI₂, rfl⟩ := mem_image.mp h2
    have hm₁ := mem_filter.mp hI₁; have hm₂ := mem_filter.mp hI₂
    refine (mutual_ext_zero_iff_arcCompat hl hln
      (toArc_valid hl hln I₁ hm₁.2) (toArc_valid hl hln I₂ hm₂.2) hne).mp fun k hk => ?_
    rw [fromArc_toArc hl hln I₁ hm₁.2, fromArc_toArc hl hln I₂ hm₂.2]
    exact ⟨hort I₁ hm₁.1 I₂ hm₂.1 k hk, hort I₂ hm₂.1 I₁ hm₁.1 k hk⟩
  have hforest := arc_forest (V := range l)
    ⟨0, mem_range.mpr (by omega)⟩
    (fun e he => ⟨mem_range.mpr (lt_trans (hTval e he).1 (hTval e he).2.1),
      mem_range.mpr (hTval e he).2.1⟩)
    (fun e he => (hTval e he).1) hTcomp
  rw [card_range] at hforest; have hrk_ses := pathRank_of_modSES (n := n) (l := l) K
  classical
  let χ : ℕ → ℤ := fun z => if ArcReach T z (n % l) then 1 else 0
  let lam : ∀ (X : Type u) [AddCommGroup X] [Module B X], ℤ := fun X _ _ =>
    ∑ a : Fin n, (χ (a.1 % l) - χ ((a.1 + 1) % l)) * (pathRank (n := n) (l := l) K X a.1 a.1 : ℤ)
  have htele : ∀ u d : ℕ, (∑ j ∈ range d, (χ ((u + j) % l) - χ ((u + j + 1) % l))) =
        χ (u % l) - χ ((u + d) % l) := fun u d => by
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, ih]; ring
  have hlam_imod : ∀ I : IPar n l,
      lam (IMod K n l I) = χ (I.a % l) - χ ((I.b + 1) % l) := fun I => by
    dsimp only [lam]
    simp_rw [pathRank_imod]
    have hsimp : ∀ a : Fin n, (χ (a.1 % l) - χ ((a.1 + 1) % l)) *
          (Nat.cast (R := ℤ) (if I.a ≤ a.1 ∧ a.1 ≤ a.1 ∧ a.1 ≤ I.b then 1 else 0)) =
        if I.a ≤ a.1 ∧ a.1 ≤ I.b then χ (a.1 % l) - χ ((a.1 + 1) % l) else 0 := fun a => by
      by_cases h : I.a ≤ a.1 ∧ a.1 ≤ I.b
      · rw [if_pos ⟨h.1, le_rfl, h.2⟩, if_pos h, Nat.cast_one, mul_one]
      · rw [if_neg fun g => h ⟨g.1, g.2.2⟩, if_neg h, Nat.cast_zero, mul_zero]
    trans (∑ a : Fin n, if I.a ≤ a.1 ∧ a.1 ≤ I.b then χ (a.1 % l) - χ ((a.1 + 1) % l) else 0)
    · exact sum_congr rfl fun a _ => hsimp a
    rw [← sum_filter]
    have hbij : (∑ a ∈ univ.filter (fun a : Fin n => I.a ≤ a.1 ∧ a.1 ≤ I.b),
        (χ (a.1 % l) - χ ((a.1 + 1) % l))) =
      ∑ j ∈ range (I.b + 1 - I.a), (χ ((I.a + j) % l) - χ ((I.a + j + 1) % l)) := by
      symm
      refine sum_bij (fun j hj => ⟨I.a + j, by
          have := mem_range.mp hj; have := I.hb; omega⟩)
        (fun j hj => mem_filter.mpr ⟨mem_univ _,
          by have := mem_range.mp hj; dsimp only; omega⟩)
        (fun j₁ _ j₂ _ h => by have : I.a + j₁ = I.a + j₂ := congrArg Fin.val h; omega)
        (fun a ha => by
          have h := (mem_filter.mp ha).2
          exact ⟨a.1 - I.a, mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, htele, show I.a + (I.b + 1 - I.a) = I.b + 1 by have := I.hab; omega]
  have hlam_S : ∀ I ∈ S, lam (IMod K n l I) = 0 := fun I hI => by
    rw [hlam_imod]
    by_cases hpi : isPI l I
    · rw [isPI] at hpi; rw [hpi, Nat.add_mod_right, sub_self]
    · have heT : toArc I ∈ T := mem_image_of_mem toArc (mem_filter.mpr ⟨hI, hpi⟩)
      have hadj : ArcAdj T (I.a % l) ((I.b + 1) % l) := by
        dsimp only [toArc] at heT
        split_ifs at heT
        · exact ⟨_, Or.inl heT⟩
        · exact ⟨_, Or.inr heT⟩
      have hiff : ArcReach T (I.a % l) (n % l) ↔ ArcReach T ((I.b + 1) % l) (n % l) :=
        ⟨ArcReach.step (arcAdj_symm hadj), ArcReach.step hadj⟩
      dsimp only [χ]
      by_cases hr : ArcReach T (I.a % l) (n % l)
      · rw [if_pos hr, if_pos (hiff.mp hr), sub_self]
      · rw [if_neg hr, if_neg (mt hiff.mpr hr), sub_self]
  have hlam_add : ∀ (Y : Type u) [AddCommGroup Y] [Module B Y],
      IsInAdd B (setMod K n l S) Y → lam Y = 0 := fun Y _ _ hY => by
    obtain ⟨_, k, fn, hfnS, ⟨eY⟩⟩ := hadd_decomp Y hY
    have heq : lam Y = ∑ i : Fin k, lam (IMod K n l (fn i)) := by
      dsimp only [lam]
      simp_rw [← pathRank_congr eY, pathRank_pi, Nat.cast_sum, mul_sum]
      exact sum_comm
    rw [heq]
    exact sum_eq_zero fun i _ => hlam_S (fn i) (hfnS i)
  have hlam_cor : ∀ (m : ℕ) (X : Type u) [AddCommGroup X] [Module B X],
      HasAddCoresolutionOfLen B (setMod K n l S) m X → lam X = 0 := by
    intro m
    induction m with
    | zero => intro X _ _ hX; exact hlam_add X hX
    | succ m ih =>
      intro X _ _ ⟨Y, Z, f, p, hY, hf, hp, hpf, hex, hZ⟩
      have _ : Finite B Y := (hadd_decomp Y hY).1
      have hses : lam Y = lam X + lam Z := by
        dsimp only [lam]; rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [hrk_ses X Y Z a ⟨f, p, hf, hp, hpf, hex⟩, Nat.cast_add, mul_add]
      have := hlam_add Y hY; have := ih Z hZ; omega
  have hlamB0 : lam B = 0 := hlam_cor m₀ B hcor
  have hlamB_sum : lam B = ∑ a : Fin n, lam (IMod K n l (projParam hl1 a.1 a.2)) := by
    have e := regularDecomp (n := n) (l := l) K hl1; dsimp only [lam]
    have hrk : ∀ a : Fin n, pathRank (n := n) (l := l) K B a.1 a.1 =
        ∑ i : Fin n, pathRank K (IMod K n l (projParam hl1 i.1 i.2)) a.1 a.1 :=
      fun a => (pathRank_congr e a.1 a.1).trans (pathRank_pi K _ a.1 a.1)
    simp_rw [hrk, Nat.cast_sum, mul_sum]
    exact sum_comm
  have hterm_le : ∀ a : Fin n, lam (IMod K n l (projParam hl1 a.1 a.2)) ≤ 0 := fun a => by
    rw [hlam_imod]; dsimp only [projParam]
    by_cases hcap : a.1 + l ≤ n
    · rw [show min (a.1 + l - 1) (n - 1) + 1 = a.1 + l by omega, Nat.add_mod_right, sub_self]
    · have ha2 := a.2
      rw [show min (a.1 + l - 1) (n - 1) + 1 = n by omega]
      have h1 : χ (n % l) = 1 := if_pos (ArcReach.refl (n % l)); rw [h1]
      dsimp only [χ]; split_ifs <;> omega
  have hterm_zero : ∀ a : Fin n, lam (IMod K n l (projParam hl1 a.1 a.2)) = 0 := fun a => by
    by_contra hne
    have hlt : lam (IMod K n l (projParam hl1 a.1 a.2)) < 0 :=
      lt_of_le_of_ne (hterm_le a) hne
    have hsum_lt : (∑ a' : Fin n, lam (IMod K n l (projParam hl1 a'.1 a'.2))) < 0 :=
      (sum_lt_sum (fun a' _ => hterm_le a') ⟨a, mem_univ a, hlt⟩).trans_eq
        sum_const_zero
    omega
  have hreach_r : ∀ z < l, ArcReach T z (n % l) := fun z hzl => by
    by_cases hzr : z = n % l
    · rw [hzr]; exact ArcReach.refl _
    · let q := n / l; let r := n % l
      have hrl : r < l := Nat.mod_lt n (by omega)
      have hdn : n = q * l + r := by rw [mul_comm]; exact (Nat.div_add_mod n l).symm
      have hq1 : 1 ≤ q := Nat.div_pos hln (by omega)
      have hql : q * l = (q - 1) * l + l := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, one_mul]
      let a₀ : ℕ := if z ≤ r then q * l + z else (q - 1) * l + z
      have ha₀_lt : a₀ < n := by dsimp [a₀]; split_ifs <;> omega
      have ha₀_gt : n < a₀ + l := by dsimp [a₀]; split_ifs <;> omega
      have ha₀_mod : a₀ % l = z := by
        dsimp only [a₀]
        split_ifs
        · rw [mul_comm, mul_add_mod, mod_eq_of_lt hzl]
        · rw [mul_comm, mul_add_mod, mod_eq_of_lt hzl]
      have hz0 := hterm_zero ⟨a₀, ha₀_lt⟩; rw [hlam_imod] at hz0; dsimp only [projParam] at hz0
      rw [show min (a₀ + l - 1) (n - 1) + 1 = n by omega, ha₀_mod] at hz0
      have h1 : χ (n % l) = 1 := if_pos (ArcReach.refl (n % l)); rw [h1] at hz0
      dsimp only [χ] at hz0
      by_contra hnr
      rw [if_neg hnr] at hz0; omega
  have hT_eq : T.card = l - 1 := hforest.2.mpr fun u hu v hv =>
    reach_trans (hreach_r u (mem_range.mp hu))
      (arcReach_symm (hreach_r v (mem_range.mp hv)))
  have hpi_card : S_pi.card = n - l + 1 := by rw [hpi_eq, card_projInjSet hl hln]
  omega

/-- **Theorem 2 (Equivalence with Miyashita tilting modules).** For every field `K`, all integers
`2 <= l <= n`, and every `B_{n, l}`-module `M`, `M` is a basic generalised tilting module (basic
finitely generated with `n` summands and `Ext^i(M, M) = 0` for `1 <= i <= globalDim B_{n, l}`) if
and only if `M` is basic and a Miyashita tilting module (finitely generated, finite projective
dimension, `Ext^i(M, M) = 0` for all `i >= 1`, and admitting a finite exact `add(M)`-coresolution
of the regular module `B_{n, l}`). -/
theorem isGeneralisedTilting_iff_isMiyashitaTilting (K : Type u) [Field K] (n l : ℕ)
    (hl : 2 ≤ l) (hln : l ≤ n) (M : ModuleCat.{u} (NakayamaAlgebra K n l)) :
    IsGeneralisedTilting K n l M ↔
      IsBasicModule (NakayamaAlgebra K n l) M ∧
        IsMiyashitaTilting (NakayamaAlgebra K n l) M := by
  let B := Nak K n l
  have htrans_add : ∀ {M₁ M₂ : Type u} [AddCommGroup M₁] [Module B M₁]
      [AddCommGroup M₂] [Module B M₂] (e : M₁ ≃ₗ[B] M₂)
      {m : ℕ} {X : Type u} [AddCommGroup X] [Module B X],
      HasAddCoresolutionOfLen B M₁ m X → HasAddCoresolutionOfLen B M₂ m X := by
    intro M₁ M₂ _ _ _ _ e m
    have hadd_e : ∀ {T : Type u} [AddCommGroup T] [Module B T],
        IsInAdd B M₁ T → IsInAdd B M₂ T := fun ⟨d, f, g, hfg⟩ =>
      let liftE : (Fin d → _) →ₗ[B] (Fin d → _) :=
        { toFun := fun h i => e (h i),
          map_add' := fun _ _ => funext fun i => e.map_add _ _,
          map_smul' := fun r h => funext fun i => e.map_smul r (h i) }
      let liftEsym : (Fin d → _) →ₗ[B] (Fin d → _) :=
        { toFun := fun h i => e.symm (h i),
          map_add' := fun _ _ => funext fun i => e.symm.map_add _ _,
          map_smul' := fun r h => funext fun i => e.symm.map_smul r (h i) }
      ⟨d, liftE.comp f, g.comp liftEsym, LinearMap.ext fun t => by
        change g (fun i => e.symm (e (f t i))) = t
        simp only [e.symm_apply_apply]; exact congr_fun hfg t⟩
    induction m with
    | zero => intro X _ _ hX; exact hadd_e hX
    | succ m ih =>
      intro X _ _ ⟨T, C, f, p, hT, hf, hp, hpf, hex, hC⟩
      exact ⟨T, C, f, p, hadd_e hT, hf, hp, hpf, hex, ih hC⟩
  refine ⟨fun hgt => ?_, fun ⟨⟨m, hbas⟩, ⟨_, _, hext, m₀, hcor⟩⟩ => ?_⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := (isGeneralisedTilting_iff_tiltingSet K hl hln M).mp hgt
    obtain ⟨fs, _, _, ⟨eS⟩⟩ := setMod_iso_pi_fin K S
    have hfinM : Finite B M := Module.Finite.equiv (eS.symm.trans e)
    have hpd : HasProjectiveDimensionLE M (globalDim B) :=
      (globalDim_nakayamaAlgebra K n l hl hln).1 M
    have hext_all : ∀ k : ℕ, 1 ≤ k → Subsingleton (Abelian.Ext.{u} M M k) := fun k hk =>
      (ext_ss_congr e e k).mp
        ((ext_setMod_subsingleton_iff K (by omega) S S hk).mpr
          fun I hI J hJ => hS.2 I hI J hJ k hk)
    obtain ⟨mc, hmc⟩ := tiltingSet_hasAddCores_regular K hl hln hS
    exact ⟨⟨n, hgt.1⟩, hfinM, ⟨globalDim B, hpd⟩, hext_all, mc, htrans_add e hmc⟩
  · obtain ⟨S, _, ⟨e⟩⟩ := (isBasicWithSummands_iff_setMod (by omega) M).mp hbas
    have hort : ∀ I ∈ S, ∀ J ∈ S, ∀ k : ℕ, 1 ≤ k → ¬extNonzero I J k := fun I hI J hJ k hk =>
      (ext_setMod_subsingleton_iff K (by omega) S S hk).mp
        ((ext_ss_congr e e k).mpr (hext k hk)) I hI J hJ
    have hcard : S.card = n :=
      card_eq_n_of_miyashita_setMod K hl hln S hort (htrans_add e.symm hcor)
    exact (isGeneralisedTilting_iff_tiltingSet K hl hln M).mpr ⟨S, ⟨hcard, hort⟩, ⟨e⟩⟩

/-! ### Section 6: Catalan bridge decomposition, Raney algebra, and generating function -/

private noncomputable def tSet (q r L R a b : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) := by
  classical
  let box : Finset (ℕ × ℕ × ℕ) :=
    (Icc L R).product ((Icc L R).product (range (2 * q + 1)))
  exact box.powerset.filter fun T =>
    T.card = R - L ∧ (∀ e ∈ T, L ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ R ∧ e.2.2 ≤ arcCap q r e.1 e.2.1 ∧
        (e.1 = L → e.2.2 ≤ a) ∧ (e.2.1 = R → b ≤ e.2.2)) ∧
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂

private lemma mem_tSet {q r L R a b : ℕ} {T : Finset (ℕ × ℕ × ℕ)} :
    T ∈ tSet q r L R a b ↔
      T.card = R - L ∧ (∀ e ∈ T, L ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ R ∧ e.2.2 ≤ arcCap q r e.1 e.2.1 ∧
          (e.1 = L → e.2.2 ≤ a) ∧ (e.2.1 = R → b ≤ e.2.2)) ∧
        ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂ := by
  classical
  simp only [tSet, mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun e he => ?_, h⟩⟩
  obtain ⟨h1, h2, h3, h4, _, _⟩ := h.2.1 e he
  have hcap : arcCap q r e.1 e.2.1 ≤ 2 * q := by dsimp [arcCap]; split_ifs <;> omega
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1, le_trans (le_of_lt h2) h3⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨le_trans h1 (le_of_lt h2), h3⟩, mem_range.mpr (by omega)⟩⟩

private lemma card_treeSet_self (q r L a b : ℕ) : (tSet q r L L a b).card = 1 := by
  have heq : tSet q r L L a b = {∅} := by
    ext T; rw [mem_tSet, mem_singleton]
    refine ⟨fun h => card_eq_zero.mp (by have := h.1; omega), ?_⟩
    rintro rfl; simp
  rw [heq, card_singleton]

private lemma card_gradedNoncrossingTree_eq_treeSet {n l : ℕ} (hl : 2 ≤ l) :
    Nat.card (GradedNoncrossingTree n l) =
      (tSet (n / l) (n % l) 0 (l - 1) (2 * (n / l)) 0).card := by
  let S := tSet (n / l) (n % l) 0 (l - 1) (2 * (n / l)) 0
  have hmem : ∀ T : Finset (ℕ × ℕ × ℕ), (T.card = l - 1 ∧
        (∀ e ∈ T, e.1 < e.2.1 ∧ e.2.1 < l ∧ e.2.2 ≤ arcCap (n / l) (n % l) e.1 e.2.1) ∧
        ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂) ↔ T ∈ S := fun T => by
    rw [mem_tSet, Nat.sub_zero]
    refine ⟨fun ⟨hc, hv, hcp⟩ => ⟨hc, fun e he => ?_, hcp⟩,
      fun ⟨hc, hv, hcp⟩ => ⟨hc, fun e he => ?_, hcp⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hv e he
      have hcap : arcCap (n / l) (n % l) e.1 e.2.1 ≤ 2 * (n / l) := by
        dsimp [arcCap]; split_ifs <;> omega
      exact ⟨Nat.zero_le _, h1, by omega, h3, fun _ => by omega, fun _ => Nat.zero_le _⟩
    · obtain ⟨_, h1, h2, h3, _, _⟩ := hv e he
      exact ⟨h1, by omega, h3⟩
  let eqv : GradedNoncrossingTree n l ≃ {T // T ∈ S} :=
    { toFun := fun ⟨T, hT⟩ => ⟨T, (hmem T).mp hT⟩
      invFun := fun ⟨T, hT⟩ => ⟨T, (hmem T).mpr hT⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr eqv).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))

private lemma no_escape_arc {T S : Finset (ℕ × ℕ × ℕ)} (hST : S ⊆ T)
    (hord : ∀ e ∈ T, e.1 < e.2.1) (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    {a b c x y : ℕ} (he : (a, b, c) ∈ T) (hx : a < x ∧ x < b)
    (hreach : ArcReach S x y) (hna : ¬ArcReach S x a) (hnb : ¬ArcReach S x b) :
    a < y ∧ y < b := by
  induction hreach with
  | refl => exact hx
  | @step u v z hadj _ ih =>
    have hT : ArcAdj T u v := let ⟨h, hh⟩ := hadj; ⟨h, hh.imp (fun m => hST m) (fun m => hST m)⟩
    have hbd := no_cross_edge hord hcomp he hx hT
    have hva : v ≠ a := fun h => hna (h ▸ ArcReach.step hadj (ArcReach.refl v))
    have hvb : v ≠ b := fun h => hnb (h ▸ ArcReach.step hadj (ArcReach.refl v))
    exact ih ⟨by omega, by omega⟩
      (fun h => hna (ArcReach.step hadj h)) (fun h => hnb (ArcReach.step hadj h))

private lemma chord_partition {T : Finset (ℕ × ℕ × ℕ)} {L R u w h₀ : ℕ}
    (hcard : T.card = R - L) (hend : ∀ e ∈ T, L ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ R)
    (hcomp : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂) (he₀ : (u, w, h₀) ∈ T)
    (hno_over : ∀ e ∈ T, ¬(e.1 < u ∧ w ≤ e.2.1) ∧ ¬(e.1 ≤ u ∧ w < e.2.1)) :
    ∃ K : ℕ, u ≤ K ∧ K < w ∧ (∀ e ∈ T.erase (u, w, h₀),
        (e.2.1 ≤ u) ∨ (u ≤ e.1 ∧ e.2.1 ≤ K) ∨ (K + 1 ≤ e.1 ∧ e.2.1 ≤ w) ∨ (w ≤ e.1)) ∧
      (∀ K' : ℕ, u ≤ K' → K' < w → (∀ e ∈ T.erase (u, w, h₀),
          (e.2.1 ≤ u) ∨ (u ≤ e.1 ∧ e.2.1 ≤ K') ∨ (K' + 1 ≤ e.1 ∧ e.2.1 ≤ w) ∨ (w ≤ e.1)) →
        K' = K) := by
  classical
  have hord : ∀ e ∈ T, e.1 < e.2.1 := fun e he => (hend e he).2.1
  obtain ⟨huL, huw, hwR⟩ := hend _ he₀
  have hconn : ∀ x ∈ Icc L R, ∀ y ∈ Icc L R, ArcReach T x y :=
    (arc_forest (V := Icc L R)
      ⟨L, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun e he => ⟨mem_Icc.mpr ⟨(hend e he).1, by have := hend e he; omega⟩,
        mem_Icc.mpr ⟨by have := hend e he; omega, (hend e he).2.2⟩⟩)
      hord hcomp).2.mp (by rw [card_Icc]; omega)
  let T' := T.erase (u, w, h₀)
  have hT'sub : T' ⊆ T := erase_subset _ _
  have hbridge : ¬ArcReach T' u w := arcCompat_not_reach_erase hord hcomp he₀
  have hsplit : ∀ x ∈ Icc u w, ArcReach T' x u ∨ ArcReach T' x w := fun x hx => by
    have hT : ArcReach (insert (u, w, h₀) T') x u := by
      rw [insert_erase he₀]
      exact hconn x (mem_Icc.mpr ⟨le_trans huL (mem_Icc.mp hx).1,
        le_trans (mem_Icc.mp hx).2 hwR⟩) u (mem_Icc.mpr ⟨huL, by omega⟩)
    rcases arcReach_insert_iff.mp hT with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h1
  classical
  let Cu := (Icc u w).filter fun x => ArcReach T' x u
  have hCu_ne : Cu.Nonempty :=
    ⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_of_lt huw⟩, ArcReach.refl u⟩⟩
  let K := Cu.max' hCu_ne
  have hK := mem_filter.mp (max'_mem Cu hCu_ne); have huK : u ≤ K := (mem_Icc.mp hK.1).1
  have hKw : K < w := lt_of_le_of_ne (mem_Icc.mp hK.1).2 fun h =>
    hbridge (arcReach_symm (h ▸ hK.2))
  have hbelow : ∀ y : ℕ, u ≤ y → y ≤ K → ArcReach T' y u := by
    intro y huy hyK
    rcases eq_or_lt_of_le huy with rfl | hyu
    · exact ArcReach.refl u
    · rcases eq_or_lt_of_le hyK with rfl | hyK'
      · exact hK.2
      · rcases hsplit y (mem_Icc.mpr ⟨huy, by omega⟩) with h | hyw
        · exact h
        · exfalso
          obtain ⟨p, hnd, hch, hhd, hlast⟩ := arcReach_exists_simple_path hK.2
          have hwalk : ∀ (s : List ℕ), s.Nodup → s.IsChain (ArcAdj T') → s.getLast? = some u →
              ∀ x, s.head? = some x → y < x → x < w → ArcReach T' x u →
              False := by
            intro s
            induction s with
            | nil => intro _ _ _ _ h; simp at h
            | cons x ss ih =>
              intro hsnd hsch hsl x₀ hhx hyx hxw hxu
              simp only [List.head?_cons, Option.some.injEq] at hhx; subst hhx
              cases ss with
              | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hsl; omega
              | cons z zs =>
                have hxz := (List.isChain_cons_cons.mp hsch).1
                have hzu : ArcReach T' z u := reach_trans (ArcReach.step (arcAdj_symm hxz)
                  (ArcReach.refl _)) hxu
                have hbd := no_cross_edge hord hcomp he₀ ⟨by omega, hxw⟩
                  (let ⟨c, hc⟩ := hxz; ⟨c, hc.imp (fun m => hT'sub m) (fun m => hT'sub m)⟩)
                have hzw : z < w := lt_of_le_of_ne hbd.2 fun h =>
                  hbridge (arcReach_symm (h ▸ hzu))
                have hzy : z ≠ y := fun h =>
                  hbridge (reach_trans (arcReach_symm (h ▸ hzu)) hyw)
                by_cases hyz : y < z
                · exact ih (List.nodup_cons.mp hsnd).2 (List.isChain_cons_cons.mp hsch).2
                    (by simpa using hsl) z rfl hyz hzw hzu
                · rcases hxz with ⟨c, hc | hc⟩
                  · have hxz' : x < z := hord _ (hT'sub hc); omega
                  · have htrap := no_escape_arc hT'sub hord hcomp (hT'sub hc) ⟨by omega, hyx⟩ hyw
                      (fun h => hbridge (reach_trans (arcReach_symm (reach_trans h hzu)) hyw))
                      (fun h => hbridge (reach_trans (arcReach_symm (reach_trans h hxu)) hyw))
                    omega
          exact hwalk p hnd hch hlast K hhd hyK' hKw hK.2
  have habove : ∀ y : ℕ, K + 1 ≤ y → y ≤ w → ArcReach T' y w := fun y hKy hyw =>
    (hsplit y (mem_Icc.mpr ⟨by omega, hyw⟩)).resolve_left fun hyu =>
      not_lt_of_ge (le_max' Cu y
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hyw⟩, hyu⟩)) (by omega)
  have hpart : ∀ e ∈ T',
      (e.2.1 ≤ u) ∨ (u ≤ e.1 ∧ e.2.1 ≤ K) ∨ (K + 1 ≤ e.1 ∧ e.2.1 ≤ w) ∨ (w ≤ e.1) := by
    intro e he; have heT : e ∈ T := hT'sub he
    have hne : (u, w, h₀) ≠ e := (mem_erase.mp he).1.symm; have hcp := hcomp _ he₀ _ heT hne
    have he12 : e.1 < e.2.1 := hord e heT; have hno := hno_over e heT
    by_cases h1 : e.2.1 ≤ u
    · exact Or.inl h1
    · by_cases h4 : w ≤ e.1
      · exact Or.inr (Or.inr (Or.inr h4))
      · have hu1 : u ≤ e.1 := by
          by_contra hlt
          by_cases h2w : e.2.1 < w
          · exact hcp.2.2.1 ⟨by omega, by omega, h2w⟩
          · exact hno.1 ⟨by omega, by omega⟩
        have h2w : e.2.1 ≤ w := by
          by_contra hgt
          rcases eq_or_lt_of_le hu1 with heq | hlt
          · exact hno.2 ⟨le_of_eq heq.symm, by omega⟩
          · exact hcp.2.1 ⟨hlt, lt_of_not_ge h4, lt_of_not_ge hgt⟩
        have hadj : ArcAdj T' e.1 e.2.1 := ⟨e.2.2, Or.inl (by rcases e with ⟨_, _, _⟩; exact he)⟩
        by_cases h1K : e.1 ≤ K
        · have h2K : e.2.1 ≤ K := by
            by_contra hgt
            exact hbridge (reach_trans (arcReach_symm (hbelow e.1 hu1 h1K))
              (ArcReach.step hadj (habove e.2.1 (by omega) h2w)))
          exact Or.inr (Or.inl ⟨hu1, h2K⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2w⟩))
  refine ⟨K, huK, hKw, hpart, fun K' huK' hK'w hpart' => ?_⟩
  have hstay : ∀ {x y : ℕ}, ArcReach T' x y → (x ≤ K' ↔ y ≤ K') := by
    intro x y hr
    induction hr with
    | refl => exact Iff.rfl
    | @step a b z hadj _ ih =>
      have hab : a ≤ K' ↔ b ≤ K' := by
        rcases hadj with ⟨c, hc | hc⟩
        · have ho : a < b := hord _ (hT'sub hc)
          rcases hpart' (a, b, c) hc with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;> (dsimp at h; omega)
        · have ho : b < a := hord _ (hT'sub hc)
          rcases hpart' (b, a, c) hc with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;> (dsimp at h; omega)
      exact hab.trans ih
  have h1 : K ≤ K' := (hstay hK.2).mpr huK'
  have h2 : ¬(K + 1 ≤ K') := fun hle =>
    not_lt_of_ge ((hstay (habove (K + 1) le_rfl (by omega))).mp hle) hK'w
  omega

private def tDP (q r L R a b : ℕ) : ℕ :=
  if _ : L < R then
    (Icc (L + 1) R).attach.sum fun M =>
      ∑ h₀ ∈ Icc (if M.1 = R then b else 0) (min a (arcCap q r L M.1)),
        ((Ico L M.1).attach.sum fun K =>
          tDP q r L K.1 h₀ 0 * tDP q r (K.1 + 1) M.1 (2 * q) h₀) *
        (if h₀ = 0 then (if M.1 = R then 1 else 0) else tDP q r M.1 R (h₀ - 1) b)
  else 1
termination_by R - L
decreasing_by
  · have := mem_Icc.mp M.2; have := mem_Ico.mp K.2; omega
  · have := mem_Icc.mp M.2; have := mem_Ico.mp K.2; omega
  · have := mem_Icc.mp M.2; omega

private lemma treeDP_of_lt {q r L R a b : ℕ} (hLR : L < R) :
    tDP q r L R a b =
      ∑ M ∈ Icc (L + 1) R, ∑ h₀ ∈ Icc (if M = R then b else 0) (min a (arcCap q r L M)),
          (∑ K ∈ Ico L M, tDP q r L K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀) *
          (if h₀ = 0 then (if M = R then 1 else 0) else tDP q r M R (h₀ - 1) b) := by
  conv_lhs => rw [tDP]
  rw [dif_pos hLR]
  refine (sum_attach (Icc (L + 1) R) fun M =>
    ∑ h₀ ∈ Icc (if M = R then b else 0) (min a (arcCap q r L M)), ((Ico L M).attach.sum fun K =>
        tDP q r L K.1 h₀ 0 * tDP q r (K.1 + 1) M (2 * q) h₀) *
      (if h₀ = 0 then (if M = R then 1 else 0) else tDP q r M R (h₀ - 1) b)).trans ?_
  exact sum_congr rfl fun M _ => sum_congr rfl fun h₀ _ => congrArg (· * _)
    (sum_attach (Ico L M) fun K =>
      tDP q r L K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀)

private lemma arcCompat_sep {e₁ e₂ : ℕ × ℕ × ℕ} (o1 : e₁.1 < e₁.2.1) (o2 : e₂.1 < e₂.2.1)
    (hle : e₁.2.1 ≤ e₂.1) (hch : e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2) : ArcCompat e₁ e₂ :=
  ⟨fun h => by have := congrArg Prod.fst h; omega, by omega, by omega, by omega, by omega,
    by omega, by omega, hch, by omega⟩

private lemma insert_union3_treeSet {q r L R a b : ℕ} {e₀ : ℕ × ℕ × ℕ}
    {T₁ T₂ T₃ : Finset (ℕ × ℕ × ℕ)} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hc : T₁.card + T₂.card + T₃.card + 1 = R - L)
    (hb1 : ∀ e ∈ T₁, e.1 < e.2.1 ∧ e.2.1 ≤ m₁)
    (hb2 : ∀ e ∈ T₂, m₁ ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ m₂)
    (hb3 : ∀ e ∈ T₃, m₂ ≤ e.1 ∧ e.1 < e.2.1) (hnot : e₀ ∉ T₁ ∪ T₂ ∪ T₃)
    (hbd : ∀ e ∈ insert e₀ (T₁ ∪ T₂ ∪ T₃), L ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ R ∧
      e.2.2 ≤ arcCap q r e.1 e.2.1 ∧ (e.1 = L → e.2.2 ≤ a) ∧ (e.2.1 = R → b ≤ e.2.2))
    (he0 : ∀ e ∈ T₁ ∪ T₂ ∪ T₃, ArcCompat e₀ e)
    (h12 : ∀ e₁ ∈ T₁, ∀ e₂ ∈ T₂, e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2)
    (h23 : ∀ e₁ ∈ T₂, ∀ e₂ ∈ T₃, e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2)
    (h13 : ∀ e₁ ∈ T₁, ∀ e₂ ∈ T₃, e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2)
    (hp1 : ∀ e₁ ∈ T₁, ∀ e₂ ∈ T₁, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    (hp2 : ∀ e₁ ∈ T₂, ∀ e₂ ∈ T₂, e₁ ≠ e₂ → ArcCompat e₁ e₂)
    (hp3 : ∀ e₁ ∈ T₃, ∀ e₂ ∈ T₃, e₁ ≠ e₂ → ArcCompat e₁ e₂) :
    insert e₀ (T₁ ∪ T₂ ∪ T₃) ∈ tSet q r L R a b := by
  refine mem_tSet.mpr ⟨?_, hbd, fun e₁ he₁ e₂ he₂ hne => ?_⟩
  · rw [card_insert_of_notMem hnot, card_union_of_disjoint
      (disjoint_union_left.mpr
        ⟨disjoint_left.mpr fun e g1 g3 => by have := hb1 e g1; have := hb3 e g3; omega,
         disjoint_left.mpr fun e g2 g3 => by have := hb2 e g2; have := hb3 e g3; omega⟩),
      card_union_of_disjoint
        (disjoint_left.mpr fun e g1 g2 => by have := hb1 e g1; have := hb2 e g2; omega)]
    exact hc
  · rcases mem_insert.mp he₁ with rfl | hm₁
    · exact he0 e₂ ((mem_insert.mp he₂).resolve_left hne.symm)
    · rcases mem_insert.mp he₂ with rfl | hm₂
      · exact arc_symm (he0 e₁ hm₁)
      · simp only [mem_union] at hm₁ hm₂
        rcases hm₁ with (g1 | g2) | g3 <;> rcases hm₂ with (k1 | k2) | k3
        · exact hp1 e₁ g1 e₂ k1 hne
        · exact arcCompat_sep (hb1 e₁ g1).1 (hb2 e₂ k2).2.1
            (le_trans (hb1 e₁ g1).2 (hb2 e₂ k2).1) (h12 e₁ g1 e₂ k2)
        · exact arcCompat_sep (hb1 e₁ g1).1 (hb3 e₂ k3).2
            (le_trans (hb1 e₁ g1).2 (le_trans hm (hb3 e₂ k3).1)) (h13 e₁ g1 e₂ k3)
        · exact arc_symm (arcCompat_sep (hb1 e₂ k1).1 (hb2 e₁ g2).2.1
            (le_trans (hb1 e₂ k1).2 (hb2 e₁ g2).1) (h12 e₂ k1 e₁ g2))
        · exact hp2 e₁ g2 e₂ k2 hne
        · exact arcCompat_sep (hb2 e₁ g2).2.1 (hb3 e₂ k3).2
            (le_trans (hb2 e₁ g2).2.2 (hb3 e₂ k3).1) (h23 e₁ g2 e₂ k3)
        · exact arc_symm (arcCompat_sep (hb1 e₂ k1).1 (hb3 e₁ g3).2
            (le_trans (hb1 e₂ k1).2 (le_trans hm (hb3 e₁ g3).1)) (h13 e₂ k1 e₁ g3))
        · exact arc_symm (arcCompat_sep (hb2 e₂ k2).2.1 (hb3 e₁ g3).2
            (le_trans (hb2 e₂ k2).2.2 (hb3 e₁ g3).1) (h23 e₂ k2 e₁ g3))
        · exact hp3 e₁ g3 e₂ k3 hne

private lemma glue_left_mem_treeSet {q r L R a b M h₀ K : ℕ}
    (hLM : L + 1 ≤ M) (hMR : M ≤ R)
    (hhlo : (if M = R then b else 0) ≤ h₀) (hhhi : h₀ ≤ min a (arcCap q r L M))
    (hLK : L ≤ K) (hKM : K < M) (hh0M : h₀ = 0 → M = R)
    {T₁ T₂ T₃ : Finset (ℕ × ℕ × ℕ)} (hT₁ : T₁ ∈ tSet q r L K h₀ 0)
    (hT₂ : T₂ ∈ tSet q r (K + 1) M (2 * q) h₀) (hT₃ : T₃ ∈ tSet q r M R (h₀ - 1) b) :
    insert (L, M, h₀) (T₁ ∪ T₂ ∪ T₃) ∈ tSet q r L R a b := by
  obtain ⟨c1, b1, p1⟩ := mem_tSet.mp hT₁; obtain ⟨c2, b2, p2⟩ := mem_tSet.mp hT₂
  obtain ⟨c3, b3, p3⟩ := mem_tSet.mp hT₃
  refine insert_union3_treeSet (m₁ := K) (m₂ := M) (le_of_lt hKM) (by omega)
    (fun e h => ⟨(b1 e h).2.1, (b1 e h).2.2.1⟩)
    (fun e h => ⟨by have := (b2 e h).1; omega, (b2 e h).2.1, (b2 e h).2.2.1⟩)
    (fun e h => ⟨(b3 e h).1, (b3 e h).2.1⟩)
    (by
      simp only [mem_union, not_or]
      exact ⟨⟨fun h => by have := b1 _ h; dsimp at this; omega,
          fun h => by have := b2 _ h; dsimp at this; omega⟩,
          fun h => by have := b3 _ h; dsimp at this; omega⟩)
    (fun e he => ?_) (fun e hm => ?_)
    (fun e₁ g1 e₂ g2 _ => by have := b1 e₁ g1; have := b2 e₂ g2; omega) (fun e₁ g2 e₂ g3 _ => by
      have q1 := b2 e₁ g2; have q2 := b3 e₂ g3
      have : 0 < h₀ := Classical.not_not.mp fun hz => by have := hh0M (by omega); omega
      have := q1.2.2.2.2.2 (by omega); have := q2.2.2.2.2.1 (by omega); omega)
    (fun e₁ g1 e₂ g3 _ => by have := b1 e₁ g1; have := b3 e₂ g3; omega) p1 p2 p3
  · rcases mem_insert.mp he with rfl | hm
    · exact ⟨le_rfl, Nat.lt_of_succ_le hLM, hMR, le_trans hhhi (min_le_right _ _),
        fun _ => le_trans hhhi (min_le_left _ _), fun h => by rwa [if_pos h] at hhlo⟩
    · simp only [mem_union] at hm; rcases hm with (h | h) | h
      · obtain ⟨q1, q2, _, q4, q5, _⟩ := b1 e h
        exact ⟨q1, q2, by omega, q4,
          fun hL => le_trans (q5 hL) (le_trans hhhi (min_le_left _ _)), fun _ => by omega⟩
      · obtain ⟨_, q2, q3, q4, _, q6⟩ := b2 e h
        exact ⟨by omega, q2, by omega, q4, fun _ => by omega, fun hR => by
          have hM : M = R := by omega
          rw [if_pos hM] at hhlo; exact le_trans hhlo (q6 (hR.trans hM.symm))⟩
      · obtain ⟨_, q2, q3, q4, _, q6⟩ := b3 e h
        exact ⟨by omega, q2, q3, q4, fun _ => by omega, q6⟩
  · simp only [mem_union] at hm; rcases hm with (h | h) | h
    · have q1 := b1 e h
      exact ⟨by dsimp; intro g; have := congrArg Prod.snd g; omega, by dsimp; omega,
        by dsimp; omega, by dsimp; omega, fun g _ => q1.2.2.2.2.1 g, by dsimp; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · have q1 := b2 e h
      exact ⟨by dsimp; intro g; have := congrArg Prod.fst g; omega, by dsimp; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega, fun g _ => q1.2.2.2.2.2 g.symm,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · have q1 := b3 e h
      have : 0 < h₀ := Classical.not_not.mp fun hz => by have := hh0M (by omega); omega
      exact arcCompat_sep (by dsimp; omega) q1.2.1 (by dsimp; omega) fun g => by
        have := q1.2.2.2.2.1 g.symm; dsimp at *; omega

private lemma subforest_Icc {X : Finset (ℕ × ℕ × ℕ)} {A B : ℕ} (hAB : A ≤ B)
    (hb : ∀ e ∈ X, A ≤ e.1 ∧ e.1 < e.2.1 ∧ e.2.1 ≤ B)
    (hc : ∀ e₁ ∈ X, ∀ e₂ ∈ X, e₁ ≠ e₂ → ArcCompat e₁ e₂) :
    X.card ≤ B - A ∧ (X.card = B - A → ∀ u ∈ Icc A B, ∀ v ∈ Icc A B, ArcReach X u v) := by
  have hf := arc_forest (V := Icc A B) ⟨A, mem_Icc.mpr ⟨le_rfl, hAB⟩⟩
    (fun e he => by
      obtain ⟨h1, h2, h3⟩ := hb e he
      exact ⟨mem_Icc.mpr ⟨h1, by omega⟩, mem_Icc.mpr ⟨by omega, h3⟩⟩)
    (fun e he => (hb e he).2.1) hc
  rw [card_Icc] at hf; exact ⟨by omega, fun h => hf.2.mp (by omega)⟩

private lemma erase_split3 {U : Finset (ℕ × ℕ × ℕ)} {P₁ P₂ P₃ : ℕ × ℕ × ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hpart : ∀ e ∈ U, P₁ e ∨ P₂ e ∨ P₃ e) :
    U = U.filter P₁ ∪ U.filter P₂ ∪ U.filter P₃ ∧
      U.card ≤ (U.filter P₁).card + (U.filter P₂).card + (U.filter P₃).card := by
  have hU : U = U.filter P₁ ∪ U.filter P₂ ∪ U.filter P₃ := by
    ext e; simp only [mem_union, mem_filter]
    refine ⟨fun he => ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    rcases hpart e he with h | h | h
    · exact Or.inl (Or.inl ⟨he, h⟩)
    · exact Or.inl (Or.inr ⟨he, h⟩)
    · exact Or.inr ⟨he, h⟩
  refine ⟨hU, ?_⟩
  conv_lhs => rw [hU]
  exact le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)

private lemma triple_glue_inj {S₁ S₂ S₃ : Finset (Finset (ℕ × ℕ × ℕ))} {e₀ : ℕ × ℕ × ℕ}
    {P₁ P₂ P₃ : ℕ × ℕ × ℕ → Prop}
    (hn1 : ∀ X ∈ S₁, e₀ ∉ X) (hn2 : ∀ X ∈ S₂, e₀ ∉ X) (hn3 : ∀ X ∈ S₃, e₀ ∉ X)
    (ht1 : ∀ X ∈ S₁, ∀ e ∈ X, P₁ e ∧ ¬P₂ e ∧ ¬P₃ e) (ht2 : ∀ X ∈ S₂, ∀ e ∈ X, ¬P₁ e ∧ P₂ e ∧ ¬P₃ e)
    (ht3 : ∀ X ∈ S₃, ∀ e ∈ X, ¬P₁ e ∧ ¬P₂ e ∧ P₃ e)
    {p₁ p₂ : Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ × ℕ)}
    (hp₁ : p₁ ∈ S₁.product (S₂.product S₃)) (hp₂ : p₂ ∈ S₁.product (S₂.product S₃))
    (heq : insert e₀ (p₁.1 ∪ p₁.2.1 ∪ p₁.2.2) = insert e₀ (p₂.1 ∪ p₂.2.1 ∪ p₂.2.2)) :
    p₁ = p₂ := by
  classical
  have hrec : ∀ p ∈ S₁.product (S₂.product S₃),
      let U := (insert e₀ (p.1 ∪ p.2.1 ∪ p.2.2)).erase e₀
      p.1 = U.filter P₁ ∧ p.2.1 = U.filter P₂ ∧ p.2.2 = U.filter P₃ := fun p hp => by
    obtain ⟨m1, m23⟩ := mem_product.mp hp; obtain ⟨m2, m3⟩ := mem_product.mp m23
    have hnot : e₀ ∉ p.1 ∪ p.2.1 ∪ p.2.2 := by
      simp only [mem_union, not_or]; exact ⟨⟨hn1 _ m1, hn2 _ m2⟩, hn3 _ m3⟩
    refine ⟨?_, ?_, ?_⟩ <;> ext e <;>
      simp only [erase_insert hnot, mem_filter, mem_union]
    · exact ⟨fun h => ⟨Or.inl (Or.inl h), (ht1 _ m1 e h).1⟩, by
        rintro ⟨(h | h) | h, hp⟩
        · exact h
        · exact absurd hp (ht2 _ m2 e h).1
        · exact absurd hp (ht3 _ m3 e h).1⟩
    · exact ⟨fun h => ⟨Or.inl (Or.inr h), (ht2 _ m2 e h).2.1⟩, by
        rintro ⟨(h | h) | h, hp⟩
        · exact absurd hp (ht1 _ m1 e h).2.1
        · exact h
        · exact absurd hp (ht3 _ m3 e h).2.1⟩
    · exact ⟨fun h => ⟨Or.inr h, (ht3 _ m3 e h).2.2⟩, by
        rintro ⟨(h | h) | h, hp⟩
        · exact absurd hp (ht1 _ m1 e h).2.2
        · exact absurd hp (ht2 _ m2 e h).2.2
        · exact h⟩
  have r1 := hrec p₁ hp₁; have r2 := hrec p₂ hp₂; dsimp only at r1 r2; rw [heq] at r1
  exact Prod.ext (r1.1.trans r2.1.symm)
    (Prod.ext (r1.2.1.trans r2.2.1.symm) (r1.2.2.trans r2.2.2.symm))

private lemma card_triple_biUnion {α : Type*} [DecidableEq α] (S : Finset α)
    (A : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → Finset ℕ) (piece : ℕ → ℕ → ℕ → Finset α)
    (hcov : S = (A.biUnion fun M => (B M).biUnion fun c => (C M).image fun K => (M, c, K)).biUnion
      fun t => piece t.1 t.2.1 t.2.2)
    (hdisj : ∀ t₁ ∈ A.biUnion (fun M => (B M).biUnion fun c => (C M).image fun K => (M, c, K)),
      ∀ t₂ ∈ A.biUnion (fun M => (B M).biUnion fun c => (C M).image fun K => (M, c, K)),
      t₁ ≠ t₂ → Disjoint (piece t₁.1 t₁.2.1 t₁.2.2) (piece t₂.1 t₂.2.1 t₂.2.2)) :
    S.card = ∑ M ∈ A, ∑ c ∈ B M, ∑ K ∈ C M, (piece M c K).card := by
  conv_lhs => rw [hcov]
  rw [card_biUnion hdisj, sum_biUnion fun M₁ _ M₂ _ hne =>
    disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_biUnion, mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
      exact hne (congrArg Prod.fst heq).symm]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_biUnion fun c₁ _ c₂ _ hne => disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_image] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
    exact hne (congrArg (fun p => p.2.1) heq).symm]
  exact sum_congr rfl fun c _ =>
    sum_image fun _ _ _ _ h => congrArg (fun p => p.2.2) h

private lemma card_tSet (q r : ℕ) :
    ∀ (span L R a b : ℕ), R - L ≤ span → L ≤ R → (tSet q r L R a b).card = tDP q r L R a b := by
  classical
  intro span
  induction span using Nat.strong_induction_on with
  | h span ih =>
    intro L R a b hspan hLR
    rcases eq_or_lt_of_le hLR with rfl | hlt
    · rw [card_treeSet_self, tDP, dif_neg (lt_irrefl L)]
    · rw [treeDP_of_lt hlt]
      let piece (M h₀ K : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
        (tSet q r L R a b).filter fun T =>
          (L, M, h₀) ∈ T ∧ (∀ e ∈ T, e.1 = L → e.2.1 ≤ M) ∧
          (∀ e ∈ T.erase (L, M, h₀), (e.2.1 ≤ K) ∨ (K + 1 ≤ e.1 ∧ e.2.1 ≤ M) ∨ (M ≤ e.1))
      have hpiece_card : ∀ M ∈ Icc (L + 1) R,
          ∀ h₀ ∈ Icc (if M = R then b else 0) (min a (arcCap q r L M)),
          ∀ K ∈ Ico L M, (piece M h₀ K).card =
            tDP q r L K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀ *
              (if h₀ = 0 then (if M = R then 1 else 0) else tDP q r M R (h₀ - 1) b) := by
        intro M hM h₀ hh₀ K hK
        obtain ⟨hLM, hMR⟩ := mem_Icc.mp hM; obtain ⟨hhlo, hhhi⟩ := mem_Icc.mp hh₀
        obtain ⟨hLK, hKM⟩ := mem_Ico.mp hK
        have hsub : ∀ {T : Finset (ℕ × ℕ × ℕ)}, T ∈ tSet q r L R a b →
            (L, M, h₀) ∈ T →
            (∀ e ∈ T.erase (L, M, h₀), (e.2.1 ≤ K) ∨ (K + 1 ≤ e.1 ∧ e.2.1 ≤ M) ∨ (M ≤ e.1)) →
            let U := T.erase (L, M, h₀)
            ((U.filter fun e => e.2.1 ≤ K).card = K - L ∧
             (U.filter fun e => K + 1 ≤ e.1 ∧ e.2.1 ≤ M).card = M - (K + 1) ∧
             (U.filter fun e => M ≤ e.1).card = R - M) ∧
            (∀ u ∈ Icc M R, ∀ v ∈ Icc M R,
              ArcReach (U.filter fun e => M ≤ e.1) u v) := fun {T} hTs he₀ hpart => by
          have hs := mem_tSet.mp hTs
          have hcm : ∀ {P : ℕ × ℕ × ℕ → Prop} [DecidablePred P],
              ∀ e₁ ∈ (T.erase (L, M, h₀)).filter P, ∀ e₂ ∈ (T.erase (L, M, h₀)).filter P,
                e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun _ h1 _ h2 =>
            hs.2.2 _ (mem_of_mem_erase (mem_filter.mp h1).1)
              _ (mem_of_mem_erase (mem_filter.mp h2).1)
          have f1 := (subforest_Icc (X := (T.erase (L, M, h₀)).filter fun e => e.2.1 ≤ K) hLK
            (fun e he => by
              have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
              exact ⟨hb.1, hb.2.1, hm.2⟩) hcm).1
          have f2 := (subforest_Icc
            (X := (T.erase (L, M, h₀)).filter fun e => K + 1 ≤ e.1 ∧ e.2.1 ≤ M)
            (show K + 1 ≤ M by omega) (fun e he => by
              have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
              exact ⟨hm.2.1, hb.2.1, hm.2.2⟩) hcm).1
          have f3 := subforest_Icc (X := (T.erase (L, M, h₀)).filter fun e => M ≤ e.1) hMR
            (fun e he => by
              have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
              exact ⟨hm.2, hb.2.1, hb.2.2.1⟩) hcm
          have hle := (erase_split3 hpart).2; rw [card_erase_of_mem he₀, hs.1] at hle
          exact ⟨⟨by omega, by omega, by omega⟩, f3.2 (by omega)⟩
        by_cases hbad : h₀ = 0 ∧ M ≠ R
        · rw [if_pos hbad.1, if_neg hbad.2, mul_zero]
          refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun T hT => ?_)
          obtain ⟨hTs, he₀, _, hpart⟩ := mem_filter.mp hT
          have hc3 := (hsub hTs he₀ hpart).2 M (mem_Icc.mpr ⟨le_rfl, hMR⟩)
            R (mem_Icc.mpr ⟨hMR, le_rfl⟩)
          have hs := mem_tSet.mp hTs
          cases hc3 with
          | refl => exact hbad.2 rfl
          | @step _ v _ hadj _ =>
            rcases hadj with ⟨c, hc | hc⟩
            · have heT := mem_of_mem_erase (mem_filter.mp hc).1
              have hlt_c := (hs.2.2 _ he₀ _ heT fun h => by
                have := congrArg Prod.fst h; omega).2.2.2.2.2.2.2.1 rfl
              dsimp at hlt_c; omega
            · have hm := (mem_filter.mp hc).2
              have ho := (hs.2.1 _ (mem_of_mem_erase (mem_filter.mp hc).1)).2.1
              dsimp at hm ho; omega
        · have hh0M : h₀ = 0 → M = R := fun hz => Classical.not_not.mp fun hne => hbad ⟨hz, hne⟩
          let S₁ := tSet q r L K h₀ 0
          let S₂ := tSet q r (K + 1) M (2 * q) h₀
          let S₃ := tSet q r M R (h₀ - 1) b
          have hrhs : (if h₀ = 0 then (if M = R then 1 else 0) else tDP q r M R (h₀ - 1) b) =
              S₃.card := by
            by_cases hz : h₀ = 0
            · have hMe := hh0M hz; subst hMe; simp [hz, S₃, card_treeSet_self]
            · rw [if_neg hz, ih (R - M) (by omega) M R (h₀ - 1) b le_rfl hMR]
          rw [← ih (K - L) (by omega) L K h₀ 0 le_rfl hLK,
            ← ih (M - (K + 1)) (by omega) (K + 1) M (2 * q) h₀ le_rfl (by omega),
            hrhs, mul_assoc, ← card_product, ← card_product]
          refine (card_bij (fun p _ => insert (L, M, h₀) (p.1 ∪ p.2.1 ∪ p.2.2))
            (fun p hp => ?_) (fun _ hp₁ _ hp₂ heq => ?_) (fun T hT => ?_)).symm
          · obtain ⟨h1, h23⟩ := mem_product.mp hp; obtain ⟨h2, h3⟩ := mem_product.mp h23
            have hmem := glue_left_mem_treeSet hLM hMR hhlo hhhi hLK hKM hh0M h1 h2 h3
            rw [mem_tSet] at h1 h2 h3
            have hnot : (L, M, h₀) ∉ p.1 ∪ p.2.1 ∪ p.2.2 := by
              simp only [mem_union, not_or]
              exact ⟨⟨fun h => by have := h1.2.1 _ h; dsimp at this; omega,
                fun h => by have := h2.2.1 _ h; dsimp at this; omega⟩,
                fun h => by have := h3.2.1 _ h; dsimp at this; omega⟩
            refine mem_filter.mpr ⟨hmem, mem_insert_self _ _, fun e he _ => ?_, fun e he => ?_⟩
            · rcases mem_insert.mp he with rfl | hm
              · exact le_rfl
              · simp only [mem_union] at hm
                rcases hm with (g | g) | g
                · have := h1.2.1 e g; omega
                · have := h2.2.1 e g; omega
                · have := h3.2.1 e g; omega
            · rw [erase_insert hnot, mem_union, mem_union] at he
              rcases he with (g | g) | g
              · exact Or.inl (h1.2.1 e g).2.2.1
              · exact Or.inr (Or.inl ⟨(h2.2.1 e g).1, (h2.2.1 e g).2.2.1⟩)
              · exact Or.inr (Or.inr (h3.2.1 e g).1)
          · exact triple_glue_inj
              (P₁ := fun e => e.2.1 ≤ K) (P₂ := fun e => K + 1 ≤ e.1 ∧ e.2.1 ≤ M)
              (P₃ := fun e => M ≤ e.1)
              (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
              (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
              (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
              (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega)
              (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega)
              (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega) hp₁ hp₂ heq
          · obtain ⟨hTs, he₀, _, hpart⟩ := mem_filter.mp hT
            obtain ⟨⟨c1, c2, c3⟩, _⟩ := hsub hTs he₀ hpart; have hs := mem_tSet.mp hTs
            have hcm : ∀ {P : ℕ × ℕ × ℕ → Prop} [DecidablePred P],
                ∀ e₁ ∈ (T.erase (L, M, h₀)).filter P, ∀ e₂ ∈ (T.erase (L, M, h₀)).filter P,
                  e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun _ h1 _ h2 =>
              hs.2.2 _ (mem_of_mem_erase (mem_filter.mp h1).1)
                _ (mem_of_mem_erase (mem_filter.mp h2).1)
            refine ⟨(_, _, _), mem_product.mpr ⟨mem_tSet.mpr ⟨c1, fun e he => by
              obtain ⟨he', hle⟩ := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase he')
              exact ⟨hb.1, hb.2.1, hle, hb.2.2.2.1, fun hL =>
                (hs.2.2 e (mem_of_mem_erase he') _ he₀
                  (mem_erase.mp he').1).2.2.2.1 hL (lt_of_le_of_lt hle hKM),
                fun _ => Nat.zero_le _⟩, hcm⟩,
              mem_product.mpr ⟨mem_tSet.mpr ⟨c2, fun e he => by
                obtain ⟨he', h1, h2⟩ := mem_filter.mp he
                have hb := hs.2.1 e (mem_of_mem_erase he')
                have : arcCap q r e.1 e.2.1 ≤ 2 * q := by dsimp [arcCap]; split_ifs <;> omega
                exact ⟨h1, hb.2.1, h2, hb.2.2.2.1, fun _ => by omega, fun hMe =>
                  (hs.2.2 _ he₀ e (mem_of_mem_erase he')
                    (mem_erase.mp he').1.symm).2.2.2.2.2.1 hMe.symm (by omega)⟩, hcm⟩,
              mem_tSet.mpr ⟨c3, fun e he => by
                obtain ⟨he', hge⟩ := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase he')
                refine ⟨hge, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun hMe => ?_, hb.2.2.2.2.2⟩
                have := (hs.2.2 _ he₀ e (mem_of_mem_erase he')
                  (mem_erase.mp he').1.symm).2.2.2.2.2.2.2.1 hMe.symm
                dsimp at this; omega, hcm⟩⟩⟩,
              by
                change insert (L, M, h₀) (((T.erase (L, M, h₀)).filter fun e => e.2.1 ≤ K) ∪
                  ((T.erase (L, M, h₀)).filter fun e => K + 1 ≤ e.1 ∧ e.2.1 ≤ M) ∪
                  ((T.erase (L, M, h₀)).filter fun e => M ≤ e.1)) = T
                simp only [Finset.ext_iff, mem_insert, mem_union, mem_filter, mem_erase]
                refine fun e => ⟨?_, fun h => by
                  by_cases heq : e = (L, M, h₀)
                  · exact Or.inl heq
                  · rcases hpart e (mem_erase.mpr ⟨heq, h⟩) with g | g | g
                    · exact Or.inr (Or.inl (Or.inl ⟨⟨heq, h⟩, g⟩))
                    · exact Or.inr (Or.inl (Or.inr ⟨⟨heq, h⟩, g⟩))
                    · exact Or.inr (Or.inr ⟨⟨heq, h⟩, g⟩)⟩
                rintro (rfl | ((⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩)); exacts [he₀, h, h, h]⟩
      rw [card_triple_biUnion _ (Icc (L + 1) R)
        (fun M => Icc (if M = R then b else 0) (min a (arcCap q r L M)))
        (fun M => Ico L M) piece ?_ ?_]
      · exact sum_congr rfl fun M hM => sum_congr rfl fun h₀ hh₀ => by
          rw [sum_mul]; exact sum_congr rfl fun K hK => hpiece_card M hM h₀ hh₀ K hK
      · ext T; simp only [mem_biUnion, mem_image]
        refine ⟨fun hT => ?_, fun ⟨_, _, hTp⟩ => (mem_filter.mp hTp).1⟩
        have hTs := mem_tSet.mp hT
        have heL_ne : (T.filter fun e => e.1 = L).Nonempty := by
          have hc := (subforest_Icc (le_of_lt hlt)
            (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
            hTs.2.2).2 hTs.1 L (mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
            R (mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩)
          cases hc with
          | refl => omega
          | @step _ v _ hadj _ =>
            rcases hadj with ⟨c, hc | hc⟩
            · exact ⟨(L, v, c), mem_filter.mpr ⟨hc, rfl⟩⟩
            · have := hTs.2.1 _ hc; dsimp at this; omega
        obtain ⟨⟨L₀, M, h₀⟩, he₀L, hmax⟩ :=
          exists_max_image _ (fun e => e.2.1) heL_ne
        obtain ⟨he₀T, hL₀⟩ := mem_filter.mp he₀L; dsimp at hL₀; rw [hL₀] at he₀T
        have hb₀ := hTs.2.1 _ he₀T
        have hmaxM : ∀ e ∈ T, e.1 = L → e.2.1 ≤ M := fun e he h =>
          hmax e (mem_filter.mpr ⟨he, h⟩)
        obtain ⟨K, hLK, hKM, hcp, _⟩ := chord_partition hTs.1
          (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
          hTs.2.2 he₀T (fun e he => ⟨by have := (hTs.2.1 e he).1; omega,
            fun ⟨h1, h2⟩ => not_lt_of_ge (hmaxM e he (le_antisymm h1 (hTs.2.1 e he).1)) h2⟩)
        refine ⟨(M, h₀, K), ⟨M, mem_Icc.mpr ⟨by dsimp at hb₀; omega, hb₀.2.2.1⟩,
          h₀, mem_Icc.mpr ⟨by split_ifs with hMR; exacts [hb₀.2.2.2.2.2 hMR, Nat.zero_le _],
            le_min (hb₀.2.2.2.2.1 rfl) hb₀.2.2.2.1⟩, K, mem_Ico.mpr ⟨hLK, hKM⟩, rfl⟩,
          mem_filter.mpr ⟨hT, he₀T, hmaxM, fun e he => ?_⟩⟩
        rcases hcp e he with h0 | ⟨_, h1⟩ | h2 | h3
        · have := hTs.2.1 e (mem_of_mem_erase he); omega
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · rintro ⟨M₁, c₁, K₁⟩ ht₁ ⟨M₂, c₂, K₂⟩ ht₂ hne
        refine disjoint_left.mpr fun T h1 h2 => hne ?_
        obtain ⟨hTs, he1, hm1, hp1⟩ := mem_filter.mp h1
        obtain ⟨_, he2, hm2, hp2⟩ := mem_filter.mp h2; rw [mem_tSet] at hTs
        obtain rfl : M₁ = M₂ := le_antisymm (hm2 _ he1 rfl) (hm1 _ he2 rfl)
        obtain rfl : c₁ = c₂ := Classical.not_not.mp fun hcne =>
          (hTs.2.2 _ he1 _ he2 fun h => hcne (congrArg (fun p => p.2.2) h)).1 rfl
        obtain ⟨_, _, _, _, huniq⟩ := chord_partition hTs.1
          (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
          hTs.2.2 he1 (fun e he => ⟨by have := (hTs.2.1 e he).1; omega,
            fun ⟨g1, g2⟩ => not_lt_of_ge (hm1 e he (le_antisymm g1 (hTs.2.1 e he).1)) g2⟩)
        have hbd : ∀ {k₀}, (M₁, c₁, k₀) ∈ (Icc (L + 1) R).biUnion (fun M =>
            (Icc (if M = R then b else 0) (min a (arcCap q r L M))).biUnion fun c =>
              (Ico L M).image fun K => (M, c, K)) → L ≤ k₀ ∧ k₀ < M₁ := fun ht => by
          simp only [mem_biUnion, mem_image, mem_Ico] at ht; obtain ⟨_, _, _, _, _, hk, heq⟩ := ht
          have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun p => p.2.2) heq
          dsimp only at h1 h2; omega
        rw [huniq K₁ (hbd ht₁).1 (hbd ht₁).2 fun e he => Or.inr ((hp1 e he).imp
            (fun h => ⟨(hTs.2.1 e (mem_of_mem_erase he)).1, h⟩) id),
          huniq K₂ (hbd ht₂).1 (hbd ht₂).2 fun e he => Or.inr ((hp2 e he).imp
            (fun h => ⟨(hTs.2.1 e (mem_of_mem_erase he)).1, h⟩) id)]

private lemma tDP_rdec {q r L R a b : ℕ} (hlt : L < R) :
    tDP q r L R a b =
      ∑ M ∈ Icc L (R - 1), ∑ h₀ ∈ Icc b (min (if M = L then a else 2 * q) (arcCap q r M R)),
          (if h₀ = 2 * q then (if M = L then 1 else 0) else tDP q r L M a (h₀ + 1)) *
          (∑ K ∈ Ico M R, tDP q r M K h₀ 0 * tDP q r (K + 1) R (2 * q) h₀) := by
  classical
  rw [← card_tSet q r (R - L) L R a b le_rfl (le_of_lt hlt)]
  let piece (M h₀ K : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
    (tSet q r L R a b).filter fun T =>
      (M, R, h₀) ∈ T ∧ (∀ e ∈ T, e.2.1 = R → M ≤ e.1) ∧
      (∀ e ∈ T.erase (M, R, h₀), (e.2.1 ≤ M) ∨ (M ≤ e.1 ∧ e.2.1 ≤ K) ∨ (K + 1 ≤ e.1))
  have hpiece : ∀ M ∈ Icc L (R - 1),
      ∀ h₀ ∈ Icc b (min (if M = L then a else 2 * q) (arcCap q r M R)),
      ∀ K ∈ Ico M R, (piece M h₀ K).card =
        (if h₀ = 2 * q then (if M = L then 1 else 0) else tDP q r L M a (h₀ + 1)) *
          (tDP q r M K h₀ 0 * tDP q r (K + 1) R (2 * q) h₀) := by
    intro M hM h₀ hh₀ K hK
    obtain ⟨hLM, hMR⟩ := mem_Icc.mp hM; obtain ⟨hhlo, hhhi⟩ := mem_Icc.mp hh₀
    obtain ⟨hMK, hKR⟩ := mem_Ico.mp hK
    have hsub : ∀ {T : Finset (ℕ × ℕ × ℕ)}, T ∈ tSet q r L R a b → (M, R, h₀) ∈ T →
        (∀ e ∈ T.erase (M, R, h₀), (e.2.1 ≤ M) ∨ (M ≤ e.1 ∧ e.2.1 ≤ K) ∨ (K + 1 ≤ e.1)) →
        let U := T.erase (M, R, h₀)
        ((U.filter fun e => e.2.1 ≤ M).card = M - L ∧
         (U.filter fun e => M ≤ e.1 ∧ e.2.1 ≤ K).card = K - M ∧
         (U.filter fun e => K + 1 ≤ e.1).card = R - (K + 1)) ∧
        (∀ u ∈ Icc L M, ∀ v ∈ Icc L M,
          ArcReach (U.filter fun e => e.2.1 ≤ M) u v) := fun {T} hTs he₀ hpart => by
      have hs := mem_tSet.mp hTs
      have hcm : ∀ {P : ℕ × ℕ × ℕ → Prop} [DecidablePred P],
          ∀ e₁ ∈ (T.erase (M, R, h₀)).filter P, ∀ e₂ ∈ (T.erase (M, R, h₀)).filter P,
            e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun _ h1 _ h2 =>
        hs.2.2 _ (mem_of_mem_erase (mem_filter.mp h1).1)
          _ (mem_of_mem_erase (mem_filter.mp h2).1)
      have f1 := subforest_Icc (X := (T.erase (M, R, h₀)).filter fun e => e.2.1 ≤ M) hLM
        (fun e he => by
          have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
          exact ⟨hb.1, hb.2.1, hm.2⟩) hcm
      have f2 := (subforest_Icc (X := (T.erase (M, R, h₀)).filter fun e => M ≤ e.1 ∧ e.2.1 ≤ K)
        hMK (fun e he => by
          have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
          exact ⟨hm.2.1, hb.2.1, hm.2.2⟩) hcm).1
      have f3 := (subforest_Icc (X := (T.erase (M, R, h₀)).filter fun e => K + 1 ≤ e.1)
        (show K + 1 ≤ R by omega) (fun e he => by
          have hm := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase hm.1)
          exact ⟨hm.2, hb.2.1, hb.2.2.1⟩) hcm).1
      have hle := (erase_split3 hpart).2; rw [card_erase_of_mem he₀, hs.1] at hle
      exact ⟨⟨by omega, by omega, by omega⟩, f1.2 (by omega)⟩
    by_cases hbad : h₀ = 2 * q ∧ M ≠ L
    · rw [if_pos hbad.1, if_neg hbad.2, zero_mul]
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun T hT => ?_)
      obtain ⟨hTs, he₀, _, hpart⟩ := mem_filter.mp hT; have hs := mem_tSet.mp hTs
      cases (hsub hTs he₀ hpart).2 M (mem_Icc.mpr ⟨hLM, le_rfl⟩)
        L (mem_Icc.mpr ⟨le_rfl, hLM⟩) with
      | refl => exact hbad.2 rfl
      | @step _ v _ hadj _ =>
        rcases hadj with ⟨c, hc | hc⟩
        · have hm := (mem_filter.mp hc).2
          have ho := (hs.2.1 _ (mem_of_mem_erase (mem_filter.mp hc).1)).2.1; dsimp at hm ho; omega
        · have heT := mem_of_mem_erase (mem_filter.mp hc).1
          have hlt_c := (hs.2.2 _ heT _ he₀ fun h => by
            have := congrArg (fun p => p.2.1) h; dsimp at this; omega).2.2.2.2.2.2.2.1 rfl
          have hc_cap := (hs.2.1 _ heT).2.2.2.1
          have : arcCap q r v M ≤ 2 * q := by dsimp [arcCap]; split_ifs <;> omega
          dsimp at hlt_c hc_cap; omega
    · have hhML : h₀ = 2 * q → M = L := fun hz => Classical.not_not.mp fun hne => hbad ⟨hz, hne⟩
      let S₁ := tSet q r L M a (h₀ + 1)
      let S₂ := tSet q r M K h₀ 0
      let S₃ := tSet q r (K + 1) R (2 * q) h₀
      have hlhs : (if h₀ = 2 * q then (if M = L then 1 else 0) else tDP q r L M a (h₀ + 1)) =
          S₁.card := by
        by_cases hz : h₀ = 2 * q
        · have hMe := hhML hz; subst hMe; simp [hz, S₁, card_treeSet_self]
        · rw [if_neg hz, card_tSet q r (M - L) L M a (h₀ + 1) le_rfl hLM]
      rw [hlhs, ← card_tSet q r (K - M) M K h₀ 0 le_rfl hMK,
        ← card_tSet q r (R - (K + 1)) (K + 1) R (2 * q) h₀ le_rfl (by omega),
        ← card_product, ← card_product]
      refine (card_bij (fun p _ => insert (M, R, h₀) (p.1 ∪ p.2.1 ∪ p.2.2))
        (fun p hp => ?_) (fun _ hp₁ _ hp₂ heq => ?_) (fun T hT => ?_)).symm
      · have h1 := mem_tSet.mp (mem_product.mp hp).1
        have h2 := mem_tSet.mp (mem_product.mp (mem_product.mp hp).2).1
        have h3 := mem_tSet.mp (mem_product.mp (mem_product.mp hp).2).2
        have hnot : (M, R, h₀) ∉ p.1 ∪ p.2.1 ∪ p.2.2 := by
          simp only [mem_union, not_or]
          exact ⟨⟨fun h => by have := h1.2.1 _ h; dsimp at this; omega,
            fun h => by have := h2.2.1 _ h; dsimp at this; omega⟩,
            fun h => by have := h3.2.1 _ h; dsimp at this; omega⟩
        refine mem_filter.mpr ⟨insert_union3_treeSet (m₁ := M) (m₂ := K) hMK
          (by rw [h1.1, h2.1, h3.1]; omega) (fun e g => ⟨(h1.2.1 e g).2.1, (h1.2.1 e g).2.2.1⟩)
          (fun e g => ⟨(h2.2.1 e g).1, (h2.2.1 e g).2.1, (h2.2.1 e g).2.2.1⟩)
          (fun e g => ⟨by have := (h3.2.1 e g).1; omega, (h3.2.1 e g).2.1⟩) hnot
          (fun e he => ?_) (fun e hm => ?_)
          (fun e₁ g1 e₂ g2 _ => by
            have := (h1.2.1 e₁ g1).2.2.2.2.2 (by have := h1.2.1 e₁ g1; have := h2.2.1 e₂ g2; omega)
            have := (h2.2.1 e₂ g2).2.2.2.2.1 (by have := h1.2.1 e₁ g1; have := h2.2.1 e₂ g2; omega)
            omega)
          (fun e₁ g2 e₂ g3 _ => by have := h2.2.1 e₁ g2; have := h3.2.1 e₂ g3; omega)
          (fun e₁ g1 e₂ g3 _ => by have := h1.2.1 e₁ g1; have := h3.2.1 e₂ g3; omega)
          h1.2.2 h2.2.2 h3.2.2, mem_insert_self _ _, fun e he _ => ?_, fun e he => ?_⟩
        · rcases mem_insert.mp he with rfl | hm
          · exact ⟨hLM, lt_of_le_of_lt hMR (Nat.sub_lt (by omega) Nat.one_pos), le_rfl,
              le_trans hhhi (min_le_right _ _),
              fun hML => by have := le_trans hhhi (min_le_left _ _); rwa [if_pos hML] at this,
              fun _ => hhlo⟩
          · simp only [mem_union] at hm; rcases hm with (g | g) | g
            · obtain ⟨q1, q2, _, q4, q5, _⟩ := h1.2.1 e g
              exact ⟨q1, q2, by omega, q4, q5, fun _ => by omega⟩
            · obtain ⟨_, q2, _, q4, q5, _⟩ := h2.2.1 e g
              exact ⟨by omega, q2, by omega, q4, fun hEL => by
                have hML : M = L := by omega
                have := le_trans hhhi (min_le_left _ _); rw [if_pos hML] at this
                exact le_trans (q5 (hEL.trans hML.symm)) this, fun _ => by omega⟩
            · obtain ⟨_, q2, q3, q4, _, q6⟩ := h3.2.1 e g
              exact ⟨by omega, q2, q3, q4, fun _ => by omega, fun hER => le_trans hhlo (q6 hER)⟩
        · simp only [mem_union] at hm; rcases hm with (g | g) | g
          · have q1 := h1.2.1 e g
            exact arc_symm (arcCompat_sep q1.2.1 (by dsimp; omega) (by dsimp; omega)
              fun h => by have := q1.2.2.2.2.2 h; dsimp at *; omega)
          · have q1 := h2.2.1 e g
            exact ⟨by dsimp; intro h; have := congrArg Prod.snd h; omega, by dsimp; omega,
              by dsimp; omega, by dsimp; omega, fun h _ => q1.2.2.2.2.1 h, by dsimp; omega,
              by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
          · have q1 := h3.2.1 e g
            exact ⟨by dsimp; intro h; have := congrArg Prod.fst h; omega, by dsimp; omega,
              by dsimp; omega, by dsimp; omega, by dsimp; omega, fun h _ => q1.2.2.2.2.2 h.symm,
              by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        · rcases mem_insert.mp he with rfl | hm
          · exact le_rfl
          · simp only [mem_union] at hm; rcases hm with (g | g) | g
            · have := h1.2.1 e g; omega
            · have := h2.2.1 e g; omega
            · have := h3.2.1 e g; omega
        · rw [erase_insert hnot, mem_union, mem_union] at he
          rcases he with (g | g) | g
          · exact Or.inl (h1.2.1 e g).2.2.1
          · exact Or.inr (Or.inl ⟨(h2.2.1 e g).1, (h2.2.1 e g).2.2.1⟩)
          · exact Or.inr (Or.inr (h3.2.1 e g).1)
      · exact triple_glue_inj
          (P₁ := fun e => e.2.1 ≤ M) (P₂ := fun e => M ≤ e.1 ∧ e.2.1 ≤ K)
          (P₃ := fun e => K + 1 ≤ e.1)
          (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
          (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
          (fun _ hX h => by have := (mem_tSet.mp hX).2.1 _ h; dsimp at this; omega)
          (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega)
          (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega)
          (fun _ hX e h => by have := (mem_tSet.mp hX).2.1 e h; omega) hp₁ hp₂ heq
      · obtain ⟨hTs, he₀, _, hpart⟩ := mem_filter.mp hT
        obtain ⟨⟨c1, c2, c3⟩, _⟩ := hsub hTs he₀ hpart; have hs := mem_tSet.mp hTs
        have hcm : ∀ {P : ℕ × ℕ × ℕ → Prop} [DecidablePred P],
            ∀ e₁ ∈ (T.erase (M, R, h₀)).filter P, ∀ e₂ ∈ (T.erase (M, R, h₀)).filter P,
              e₁ ≠ e₂ → ArcCompat e₁ e₂ := fun _ h1 _ h2 =>
          hs.2.2 _ (mem_of_mem_erase (mem_filter.mp h1).1)
            _ (mem_of_mem_erase (mem_filter.mp h2).1)
        refine ⟨(_, _, _), mem_product.mpr ⟨mem_tSet.mpr ⟨c1, fun e he => by
          obtain ⟨he', hle⟩ := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase he')
          refine ⟨hb.1, hb.2.1, hle, hb.2.2.2.1, hb.2.2.2.2.1, fun hEM => ?_⟩
          have := (hs.2.2 e (mem_of_mem_erase he') _ he₀
            (mem_erase.mp he').1).2.2.2.2.2.2.2.1 hEM
          dsimp at this; omega, hcm⟩,
          mem_product.mpr ⟨mem_tSet.mpr ⟨c2, fun e he => by
            obtain ⟨he', h1, h2⟩ := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase he')
            exact ⟨h1, hb.2.1, h2, hb.2.2.2.1, fun hEM =>
              (hs.2.2 e (mem_of_mem_erase he') _ he₀
                (mem_erase.mp he').1).2.2.2.1 hEM (lt_of_le_of_lt h2 hKR),
              fun _ => Nat.zero_le _⟩, hcm⟩,
          mem_tSet.mpr ⟨c3, fun e he => by
            obtain ⟨he', hge⟩ := mem_filter.mp he; have hb := hs.2.1 e (mem_of_mem_erase he')
            have : arcCap q r e.1 e.2.1 ≤ 2 * q := by dsimp [arcCap]; split_ifs <;> omega
            exact ⟨hge, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun _ => by omega, fun hER =>
              (hs.2.2 _ he₀ e (mem_of_mem_erase he')
                (mem_erase.mp he').1.symm).2.2.2.2.2.1 hER.symm (by omega)⟩, hcm⟩⟩⟩,
          by
            change insert (M, R, h₀) (((T.erase (M, R, h₀)).filter fun e => e.2.1 ≤ M) ∪
              ((T.erase (M, R, h₀)).filter fun e => M ≤ e.1 ∧ e.2.1 ≤ K) ∪
              ((T.erase (M, R, h₀)).filter fun e => K + 1 ≤ e.1)) = T
            simp only [Finset.ext_iff, mem_insert, mem_union, mem_filter, mem_erase]
            refine fun e => ⟨?_, fun h => by
              by_cases heq : e = (M, R, h₀)
              · exact Or.inl heq
              · rcases hpart e (mem_erase.mpr ⟨heq, h⟩) with g | g | g
                · exact Or.inr (Or.inl (Or.inl ⟨⟨heq, h⟩, g⟩))
                · exact Or.inr (Or.inl (Or.inr ⟨⟨heq, h⟩, g⟩))
                · exact Or.inr (Or.inr ⟨⟨heq, h⟩, g⟩)⟩
            rintro (rfl | ((⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩)); exacts [he₀, h, h, h]⟩
  rw [card_triple_biUnion _ (Icc L (R - 1))
    (fun M => Icc b (min (if M = L then a else 2 * q) (arcCap q r M R)))
    (fun M => Ico M R) piece ?_ ?_]
  · exact sum_congr rfl fun M hM => sum_congr rfl fun h₀ hh₀ => by
      rw [mul_sum]; exact sum_congr rfl fun K hK => hpiece M hM h₀ hh₀ K hK
  · ext T; simp only [mem_biUnion, mem_image]
    refine ⟨fun hT => ?_, fun ⟨_, _, hTp⟩ => (mem_filter.mp hTp).1⟩
    have hTs := mem_tSet.mp hT
    have heR_ne : (T.filter fun e => e.2.1 = R).Nonempty := by
      have hc := (subforest_Icc (le_of_lt hlt)
        (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
        hTs.2.2).2 hTs.1 R (mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩)
        L (mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
      cases hc with
      | refl => omega
      | @step _ v _ hadj _ =>
        rcases hadj with ⟨c, hc | hc⟩
        · have := hTs.2.1 _ hc; dsimp at this; omega
        · exact ⟨(v, R, c), mem_filter.mpr ⟨hc, rfl⟩⟩
    obtain ⟨⟨M, R₀, h₀⟩, he₀R, hmin⟩ := exists_min_image _ (fun e => e.1) heR_ne
    obtain ⟨he₀T, hR₀⟩ := mem_filter.mp he₀R; dsimp at hR₀; rw [hR₀] at he₀T
    have hb₀ := hTs.2.1 _ he₀T
    have hminM : ∀ e ∈ T, e.2.1 = R → M ≤ e.1 := fun e he h =>
      hmin e (mem_filter.mpr ⟨he, h⟩)
    obtain ⟨K, hMK, hKR, hcp, _⟩ := chord_partition hTs.1
      (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
      hTs.2.2 he₀T (fun e he =>
        ⟨fun ⟨g1, g2⟩ => not_lt_of_ge (hminM e he (le_antisymm (hTs.2.1 e he).2.2.1 g2)) g1,
         by have := (hTs.2.1 e he).2.2.1; omega⟩)
    have hcap : arcCap q r M R ≤ 2 * q := by dsimp [arcCap]; split_ifs <;> omega
    refine ⟨(M, h₀, K), ⟨M, mem_Icc.mpr ⟨hb₀.1, by dsimp at hb₀; omega⟩,
      h₀, mem_Icc.mpr ⟨hb₀.2.2.2.2.2 rfl, le_min (by
        split_ifs with hML; exacts [hb₀.2.2.2.2.1 hML, le_trans hb₀.2.2.2.1 hcap]) hb₀.2.2.2.1⟩,
      K, mem_Ico.mpr ⟨hMK, hKR⟩, rfl⟩,
      mem_filter.mpr ⟨hT, he₀T, hminM, fun e he => ?_⟩⟩
    rcases hcp e he with h0 | h1 | ⟨h2, _⟩ | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · have := hTs.2.1 e (mem_of_mem_erase he); omega
  · rintro ⟨M₁, c₁, K₁⟩ ht₁ ⟨M₂, c₂, K₂⟩ ht₂ hne
    refine disjoint_left.mpr fun T h1 h2 => hne ?_
    obtain ⟨hTs, he1, hm1, hp1⟩ := mem_filter.mp h1; obtain ⟨_, he2, hm2, hp2⟩ := mem_filter.mp h2
    rw [mem_tSet] at hTs; obtain rfl : M₁ = M₂ := le_antisymm (hm1 _ he2 rfl) (hm2 _ he1 rfl)
    obtain rfl : c₁ = c₂ := Classical.not_not.mp fun hcne =>
      (hTs.2.2 _ he1 _ he2 fun h => hcne (congrArg (fun p => p.2.2) h)).1 rfl
    obtain ⟨_, _, _, _, huniq⟩ := chord_partition hTs.1
      (fun e he => ⟨(hTs.2.1 e he).1, (hTs.2.1 e he).2.1, (hTs.2.1 e he).2.2.1⟩)
      hTs.2.2 he1 (fun e he =>
        ⟨fun ⟨g1, g2⟩ => not_lt_of_ge (hm1 e he (le_antisymm (hTs.2.1 e he).2.2.1 g2)) g1,
         by have := (hTs.2.1 e he).2.2.1; omega⟩)
    have hbd : ∀ {k₀}, (M₁, c₁, k₀) ∈ (Icc L (R - 1)).biUnion (fun M =>
        (Icc b (min (if M = L then a else 2 * q) (arcCap q r M R))).biUnion fun c =>
          (Ico M R).image fun K => (M, c, K)) → M₁ ≤ k₀ ∧ k₀ < R := fun ht => by
      simp only [mem_biUnion, mem_image, mem_Ico] at ht; obtain ⟨_, _, _, _, _, hk, heq⟩ := ht
      have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2; omega
    rw [huniq K₁ (hbd ht₁).1 (hbd ht₁).2 fun e he => (hp1 e he).imp id (Or.imp id fun h =>
        Or.inl ⟨h, (hTs.2.1 e (mem_of_mem_erase he)).2.2.1⟩),
      huniq K₂ (hbd ht₂).1 (hbd ht₂).2 fun e he => (hp2 e he).imp id (Or.imp id fun h =>
        Or.inl ⟨h, (hTs.2.1 e (mem_of_mem_erase he)).2.2.1⟩)]

private lemma treeDP_shift (q d : ℕ) :
    ∀ (span r L R a b : ℕ), R - L ≤ span →
      tDP q (r + d) (L + d) (R + d) a b = tDP q r L R a b := by
  intro span
  induction span using Nat.strong_induction_on with
  | h span ih =>
    intro r L R a b hspan
    by_cases hlt : L < R
    · have hlt' : L + d < R + d := by omega
      conv_lhs => rw [treeDP_of_lt hlt']
      conv_rhs => rw [treeDP_of_lt hlt]
      refine sum_bij (fun M _ => M - d)
        (fun M hM => mem_Icc.mpr ⟨by have := (mem_Icc.mp hM).1; omega,
          by have := (mem_Icc.mp hM).2; omega⟩)
        (fun M₁ h1 M₂ h2 h => by
          have := (mem_Icc.mp h1).1; have := (mem_Icc.mp h2).1; omega)
        (fun M hM => ⟨M + d, mem_Icc.mpr ⟨by have := (mem_Icc.mp hM).1; omega,
          by have := (mem_Icc.mp hM).2; omega⟩, Nat.add_sub_cancel M d⟩)
        fun M hM => ?_
      have hMd : M - d + d = M := by have := (mem_Icc.mp hM).1; omega
      have hcap : arcCap q (r + d) (L + d) M = arcCap q r L (M - d) := by
        dsimp [arcCap]; split_ifs <;> omega
      have hcond : (M = R + d) ↔ (M - d = R) := by omega
      simp only [hcap, hcond]
      refine sum_congr rfl fun h₀ _ => ?_
      congr 1
      · refine sum_bij (fun K _ => K - d)
          (fun K hK => mem_Ico.mpr ⟨by have := (mem_Ico.mp hK).1; omega,
            by have := (mem_Ico.mp hK).1; have := (mem_Ico.mp hK).2; omega⟩)
          (fun K₁ h1 K₂ h2 h => by
            have := (mem_Ico.mp h1).1; have := (mem_Ico.mp h2).1; omega)
          (fun K hK => ⟨K + d, mem_Ico.mpr ⟨by have := (mem_Ico.mp hK).1; omega,
            by have := (mem_Ico.mp hK).2; omega⟩, Nat.add_sub_cancel K d⟩)
          fun K hK => ?_
        have hK1 := (mem_Ico.mp hK).1; have hK2 := (mem_Ico.mp hK).2
        have h1 : tDP q (r + d) (L + d) K h₀ 0 = tDP q r L (K - d) h₀ 0 := by
          conv_lhs => rw [show K = (K - d) + d by omega]
          exact ih (K - d - L) (by have := (mem_Icc.mp hM).2; omega) r L (K - d) h₀ 0 le_rfl
        have h2 : tDP q (r + d) (K + 1) M (2 * q) h₀ =
            tDP q r (K - d + 1) (M - d) (2 * q) h₀ := by
          conv_lhs => rw [show K + 1 = (K - d + 1) + d by omega, ← hMd]
          exact ih (M - d - (K - d + 1)) (by have := (mem_Icc.mp hM).2; omega)
            r (K - d + 1) (M - d) (2 * q) h₀ le_rfl
        rw [h1, h2]
      · by_cases hz : h₀ = 0
        · simp only [hz, ↓reduceIte]
        · simp only [hz, ↓reduceIte]
          conv_lhs => rw [← hMd]
          exact ih (R - (M - d)) (by have := (mem_Icc.mp hM).1; omega)
            r (M - d) R (h₀ - 1) b le_rfl
    · rw [tDP, dif_neg (by omega), tDP, dif_neg hlt]

/-! #### Fuss-Catalan-Raney identities and homogeneous `treeDP` evaluation -/

private lemma raney_zR (p m : ℕ) : raney p m 0 = 1 := rfl

private lemma raney_zM (p k : ℕ) : raney p 0 (k + 1) = 0 := by
  simp [raney]

private lemma raney_succ_eq_sub (p m k : ℕ) :
    raney p m (k + 1) =
      choose (p * (k + 1) + m) (k + 1) - p * choose (p * (k + 1) + m - 1) k ∧
    p * choose (p * (k + 1) + m - 1) k ≤ choose (p * (k + 1) + m) (k + 1) ∧
    (p * (k + 1) + m) * raney p m (k + 1) = m * choose (p * (k + 1) + m) (k + 1) := by
  let N := p * (k + 1) + m
  by_cases hN : N = 0
  · have hp : p = 0 := (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hN).1).resolve_right (by omega)
    have hm : m = 0 := by dsimp [N] at hN; omega
    subst hp; subst hm; simp [raney]
  · have hN1 : N - 1 + 1 = N := by omega
    have habs : N * choose (N - 1) k = choose N (k + 1) * (k + 1) := by
      have := Nat.add_one_mul_choose_eq (N - 1) k; rwa [hN1] at this
    have hmul_p : N * (p * choose (N - 1) k) = (p * (k + 1)) * choose N (k + 1) := by
      calc N * (p * choose (N - 1) k)
          = p * (N * choose (N - 1) k) := by ring
        _ = p * (choose N (k + 1) * (k + 1)) := by rw [habs]
        _ = (p * (k + 1)) * choose N (k + 1) := by ring
    have hle : p * choose (N - 1) k ≤ choose N (k + 1) := by
      have : N * (p * choose (N - 1) k) ≤ N * choose N (k + 1) := by
        rw [hmul_p]; exact Nat.mul_le_mul_right _ (by dsimp [N]; omega)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hsub : m * choose N (k + 1) = N * (choose N (k + 1) - p * choose (N - 1)
      k) := by
      rw [Nat.mul_sub_left_distrib, hmul_p, ← Nat.sub_mul, show N - p * (k + 1) =
        m by dsimp [N]; omega]
    have hr : raney p m (k + 1) = choose N (k + 1) - p * choose (N - 1) k := by
      simp only [raney, add_one_ne_zero, ↓reduceIte]; change m * choose N (k + 1) / N = _
      rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨hr, hle, by rw [hr, ← hsub]⟩

private lemma raney_mul_eq (p m k : ℕ) :
    (p * k + m) * raney p m k = m * choose (p * k + m) k := by
  rcases k with _ | k
  · simp [raney]
  · exact (raney_succ_eq_sub p m k).2.2

private lemma raney_pascal (p m k : ℕ) :
    raney p (m + 1) (k + 1) = raney p m (k + 1) + raney p (m + p) k := by
  by_cases hp : p = 0
  · subst hp
    rcases k with _ | k
    · rcases m with _ | m <;> simp [raney]
    · have h1 := (raney_succ_eq_sub 0 (m + 1) (k + 1)).1
      have h2 := (raney_succ_eq_sub 0 m (k + 1)).1; have h3 := (raney_succ_eq_sub 0 m k).1
      simp only [zero_mul, zero_add, Nat.sub_zero] at h1 h2 h3
      rw [add_zero, h1, h2, h3, add_comm (choose m (k + 2)), choose_succ_succ]
  · rcases k with _ | k
    · have h1 := (raney_succ_eq_sub p (m + 1) 0).1; have h2 := (raney_succ_eq_sub p m 0).1
      simp only [zero_add, mul_one, choose_one_right, choose_zero_right, raney_zR] at h1 h2 ⊢
      omega
    · obtain ⟨e1, l1, _⟩ := raney_succ_eq_sub p (m + 1) (k + 1)
      obtain ⟨e2, l2, _⟩ := raney_succ_eq_sub p m (k + 1)
      obtain ⟨e3, l3, _⟩ := raney_succ_eq_sub p (m + p) k
      let N := p * (k + 2) + m
      have hN1 : p * (k + 1) + (m + p) = N := by dsimp [N]; ring
      have hNpos : 1 ≤ N := by dsimp [N]; omega
      rw [hN1] at e3 l3; change raney p (m + 1) (k + 2) = _
      have he1' : raney p (m + 1) (k + 2) =
          choose (N + 1) (k + 2) - p * choose N (k + 1) := e1
      have hpasc1 : choose (N + 1) (k + 2) =
          choose N (k + 1) + choose N (k + 2) := choose_succ_succ N (k + 1)
      have hpasc2 : choose N (k + 1) =
          choose (N - 1) k + choose (N - 1) (k + 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        exact choose_succ_succ (N - 1) k
      rw [he1', e2, e3, hpasc1]
      have hmul2 : p * choose N (k + 1) =
          p * choose (N - 1) k + p * choose (N - 1) (k + 1) := by
        rw [hpasc2, mul_add]
      change choose N (k + 1) + choose N (k + 2) - p * choose N (k + 1) =
        (choose N (k + 2) - p * choose (N - 1) (k + 1)) +
        (choose N (k + 1) - p * choose (N - 1) k)
      rw [hmul2]; have l2' : p * choose (N - 1) (k + 1) ≤ choose N (k + 2) := l2
      have l3' : p * choose (N - 1) k ≤ choose N (k + 1) := l3; omega

private lemma raney_self_eq_succ (p k : ℕ) : raney p p k = raney p 1 (k + 1) := by
  have := raney_pascal p 0 k; simpa [raney_zM] using this.symm

private lemma raney_conv (p : ℕ) :
    ∀ k a b : ℕ, (∑ j ∈ range (k + 1), raney p a j * raney p b (k - j)) = raney p (a + b) k := by
  intro k
  induction k with
  | zero => intro a b; simp [raney]
  | succ k ihk =>
    suffices hsum : ∀ s a b : ℕ, a + b = s →
        (∑ j ∈ range (k + 2), raney p a j * raney p b (k + 1 - j)) =
          raney p (a + b) (k + 1) from fun a b => hsum (a + b) a b rfl
    intro s
    induction s with
    | zero =>
      intro a b hs
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rw [add_zero, raney_zM]
      refine sum_eq_zero fun j hj => ?_
      rcases j with _ | j
      · simp [raney_zM]
      · simp [raney_zM]
    | succ s ihs =>
      intro a b hs
      rcases a with _ | a
      · simp only [zero_add]; rw [sum_range_succ']; simp [raney_zM, raney_zR]
      · rw [sum_range_succ']
        simp only [raney_zR, one_mul, Nat.sub_zero,
          show ∀ x : ℕ, k + 1 - (x + 1) = k - x from fun _ => by omega,
          raney_pascal p a, add_mul, sum_add_distrib]
        have h1 : (∑ x ∈ range (k + 1), raney p a (x + 1) * raney p b (k - x)) +
            raney p b (k + 1) = raney p (a + b) (k + 1) := by
          rw [← ihs a b (by omega)]
          conv_rhs => rw [sum_range_succ', raney_zR, one_mul, Nat.sub_zero]
          refine congrArg (· + raney p b (k + 1)) (sum_congr rfl fun x _ => ?_)
          rw [show k + 1 - (x + 1) = k - x by omega]
        rw [add_right_comm, h1, ihk (a + p) b, show a + 1 + b = (a + b) + 1 by omega,
          show a + p + b = a + b + p by omega, raney_pascal]

private lemma raney_diag_conv_shift (p : ℕ) :
    ∀ N a b : ℕ, (∑ w ∈ range (N + 1), raney (p + 2) (a + 1 + w) (N - w) * raney p (b + w) w) =
      (∑ w ∈ range (N + 1), raney (p + 2) (a + w) (N - w) * raney p (b + 1 + w) w) := by
  intro N
  induction N with
  | zero => intro a b; simp [raney]
  | succ N ih =>
    intro a b
    have hstep : ∀ s c d : ℕ, c + d = s →
        (∑ w ∈ range (N + 1), raney (p + 2) (c + w) (N - w) * raney p (d + w) w) =
        (∑ w ∈ range (N + 1), raney (p + 2) (s + w) (N - w) * raney p w w) := by
      intro s c d hcd
      induction d generalizing c with
      | zero => subst hcd; simp
      | succ d ihd =>
        have := (ih c d).symm
        rw [show d + 1 = d + 1 from rfl] at this
        exact this.trans (ihd (c + 1) (by omega))
    have hlhs :
        (∑ w ∈ range (N + 2), raney (p + 2) (a + 1 + w) (N + 1 - w) * raney p (b + w) w) =
        (∑ w ∈ range (N + 2), raney (p + 2) (a + w) (N + 1 - w) * raney p (b + w) w) +
        (∑ w ∈ range (N + 1), raney (p + 2) ((a + p + 2) + w) (N - w) * raney p (b + w) w) := by
      conv_lhs => rw [sum_range_succ]
      conv in (∑ w ∈ range (N + 2), raney (p + 2) (a + w) _ * _) =>
        rw [sum_range_succ]
      simp only [Nat.sub_self, raney_zR, one_mul]
      have hterm : ∀ w ∈ range (N + 1), raney (p + 2) (a + 1 + w) (N + 1 - w) * raney p (b + w) w =
            raney (p + 2) (a + w) (N + 1 - w) * raney p (b + w) w +
            raney (p + 2) (a + p + 2 + w) (N - w) * raney p (b + w) w := fun w hw => by
        have hw' := mem_range.mp hw
        rw [show N + 1 - w = (N - w) + 1 by omega, show a + 1 + w = (a + w) + 1 by omega,
          raney_pascal, show a + w + (p + 2) = a + p + 2 + w by omega, add_mul]
      rw [sum_congr rfl hterm, sum_add_distrib]; ring
    have hrhs :
        (∑ w ∈ range (N + 2), raney (p + 2) (a + w) (N + 1 - w) * raney p (b + 1 + w) w) =
        (∑ w ∈ range (N + 2), raney (p + 2) (a + w) (N + 1 - w) * raney p (b + w) w) +
        (∑ w ∈ range (N + 1),
          raney (p + 2) ((a + 1) + w) (N - w) * raney p ((b + p + 1) + w) w) := by
      conv_lhs => rw [sum_range_succ']
      conv in (∑ w ∈ range (N + 2), raney (p + 2) (a + w) _ * raney p (b + w) w) =>
        rw [sum_range_succ']
      simp only [raney_zR, mul_one, Nat.sub_zero, add_zero]
      have hterm : ∀ w ∈ range (N + 1),
          raney (p + 2) (a + (w + 1)) (N + 1 - (w + 1)) * raney p (b + 1 + (w + 1)) (w + 1) =
            raney (p + 2) (a + (w + 1)) (N + 1 - (w + 1)) * raney p (b + (w + 1)) (w + 1) +
            raney (p + 2) (a + 1 + w) (N - w) * raney p (b + p + 1 + w) w := fun w _ => by
        rw [show N + 1 - (w + 1) = N - w by omega,
          show b + 1 + (w + 1) = (b + (w + 1)) + 1 by omega,
          raney_pascal, show a + (w + 1) = a + 1 + w by omega,
          show b + (w + 1) + p = b + p + 1 + w by omega, mul_add]
      rw [sum_congr rfl hterm, sum_add_distrib]; ring
    rw [hlhs, hrhs, hstep (a + b + p + 2) (a + p + 2) b (by omega),
      hstep (a + b + p + 2) (a + 1) (b + p + 1) (by omega)]

private lemma sum_Ico_shift {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ k ∈ Ico a b, f k = ∑ j ∈ range (b - a), f (a + j) :=
  sum_bij (fun k _ => k - a)
    (fun _ hk => mem_range.mpr (by have := mem_Ico.mp hk; omega))
    (fun _ h1 _ h2 _ => by have := (mem_Ico.mp h1).1; have := (mem_Ico.mp h2).1; omega)
    (fun j hj => ⟨a + j, mem_Ico.mpr
      ⟨le_add_right _ _, by have := mem_range.mp hj; omega⟩, Nat.add_sub_cancel_left a j⟩)
    fun k hk => by rw [Nat.add_sub_of_le (mem_Ico.mp hk).1]

private lemma sum_Icc_shift {α : Type*} [AddCommMonoid α] {a b : ℕ} (h : a ≤ b) (f : ℕ → α) :
    ∑ k ∈ Icc a b, f k = ∑ j ∈ range (b - a + 1), f (a + j) := by
  rw [show Icc a b = Ico a (b + 1) by
    ext x; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_shift,
    show b + 1 - a = b - a + 1 by omega]

private lemma treeDP_homogeneous {q r C : ℕ} (hCq : C ≤ 2 * q) :
    ∀ (k L R : ℕ), R - L = k → L ≤ R → (∀ i j : ℕ, L ≤ i → i < j → j ≤ R → arcCap q r i j = C) →
      (∀ a ≤ C, tDP q r L R a 0 = raney (C + 2) (a + 1) k) ∧
      (∀ b ≤ C + 1, tDP q r L R (2 * q) b = raney (C + 2) (C + 1 - b) k) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L R hk hLR hcap
    rcases k with _ | k
    · obtain rfl : L = R := by omega
      exact ⟨fun _ _ => by rw [tDP, dif_neg (lt_irrefl L), raney_zR],
        fun _ _ => by rw [tDP, dif_neg (lt_irrefl L), raney_zR]⟩
    · have hlt : L < R := by omega
      have hconv : ∀ {u v c : ℕ}, L ≤ u → u < v → v ≤ R → v - u ≤ k + 1 → c ≤ C →
          (∑ K ∈ Ico u v, tDP q r u K c 0 * tDP q r (K + 1) v (2 * q) c) =
            raney (C + 2) (C + 2) (v - u - 1) := fun {u v c} hLu huv hvR hvu hc => by
        have hs : (∑ K ∈ Ico u v, tDP q r u K c 0 * tDP q r (K + 1) v (2 * q) c) =
            ∑ j ∈ range (v - u - 1 + 1),
              raney (C + 2) (c + 1) j * raney (C + 2) (C + 1 - c) (v - u - 1 - j) := by
          rw [sum_Ico_shift, show v - u = v - u - 1 + 1 by omega]
          refine sum_congr rfl fun j hj => ?_
          have := mem_range.mp hj
          rw [(ih j (by omega) u (u + j) (by omega) (by omega)
                fun x y g1 g2 g3 => hcap x y (by omega) g2 (by omega)).1 c hc,
              (ih (v - u - 1 - j) (by omega) (u + j + 1) v (by omega) (by omega)
                fun x y g1 g2 g3 => hcap x y (by omega) g2 (by omega)).2 c (by omega),
              show v - u - 1 + 1 - 1 - j = v - u - 1 - j by omega]
        rw [hs, raney_conv, show c + 1 + (C + 1 - c) = C + 2 by omega]
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · induction a with
        | zero =>
          rw [treeDP_of_lt hlt, sum_eq_single R]
          · simp only [↓reduceIte, hcap L R le_rfl hlt le_rfl, Nat.zero_min, Icc_self,
              sum_singleton, mul_one, hconv le_rfl hlt le_rfl (by omega) (Nat.zero_le C),
              show R - L - 1 = k by omega, raney_self_eq_succ]
          · exact fun M hM hMR => by
              simp [hcap L M le_rfl (by have := mem_Icc.mp hM; omega)
                (mem_Icc.mp hM).2, hMR]
          · exact fun h => absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) h
        | succ a iha =>
          rw [raney_pascal, ← iha (by omega), treeDP_of_lt hlt]
          conv in tDP q r L R a 0 => rw [treeDP_of_lt hlt]
          rw [sum_congr rfl fun M hM => by
            have hM' := mem_Icc.mp hM
            rw [ite_self, hcap L M le_rfl (by omega) hM'.2, min_eq_left ha,
              show Icc 0 (a + 1) = insert (a + 1) (Icc 0 a) by
                ext x; simp only [mem_Icc, mem_insert]; omega,
              sum_insert (by simp), add_comm, if_neg (add_one_ne_zero a),
              Nat.add_sub_cancel, hconv le_rfl (by omega) hM'.2 (by omega) ha,
              (ih (R - M) (by omega) M R rfl hM'.2
                fun x y g1 g2 g3 => hcap x y (by omega) g2 g3).1 a (by omega)],
            sum_add_distrib]
          congr 1
          · exact sum_congr rfl fun M hM => by
              have hM' := mem_Icc.mp hM
              rw [ite_self, hcap L M le_rfl (by omega) hM'.2, min_eq_left (by omega)]
          · rw [sum_Icc_shift (show L + 1 ≤ R by omega), show R - (L + 1) = k by omega,
              sum_congr rfl fun j hj => by
                have := mem_range.mp hj
                rw [show L + 1 + j - L - 1 = j by omega, show R - (L + 1 + j) = k - j by omega],
              raney_conv, show C + 2 + (a + 1) = a + 1 + (C + 2) by omega]
      · suffices hr : ∀ d ≤ C + 1, tDP q r L R (2 * q) (C + 1 - d) = raney (C + 2) d (k + 1) by
          simpa [show C + 1 - (C + 1 - b) = b by omega] using hr (C + 1 - b) (by omega)
        intro d; induction d with
        | zero =>
          intro _; rw [Nat.sub_zero, raney_zM, tDP_rdec hlt]
          exact sum_eq_zero fun M hM => by
            rw [ite_self, hcap M R (mem_Icc.mp hM).1
              (by have := mem_Icc.mp hM; omega) le_rfl, min_eq_right hCq,
              Icc_eq_empty (by omega), sum_empty]
        | succ d ihd =>
          intro hd; rw [raney_pascal, ← ihd (by omega), tDP_rdec hlt]
          conv in tDP q r L R (2 * q) (C + 1 - d) => rw [tDP_rdec hlt]
          rw [show C + 1 - (d + 1) = C - d by omega, show C + 1 - d = C - d + 1 by omega,
            sum_congr rfl fun M hM => by
              have hM' := mem_Icc.mp hM
              rw [ite_self, hcap M R hM'.1 (by omega) le_rfl, min_eq_right hCq,
                show Icc (C - d) C = insert (C - d) (Icc (C - d + 1) C) by
                  ext x; simp only [mem_Icc, mem_insert]; omega,
                sum_insert (by simp), add_comm,
                hconv hM'.1 (by omega) le_rfl (by omega) (by omega),
                show (if C - d = 2 * q then if M = L then 1 else 0
                      else tDP q r L M (2 * q) (C - d + 1)) = raney (C + 2) d (M - L) by
                  by_cases h2 : C - d = 2 * q
                  · obtain rfl : d = 0 := by omega
                    by_cases hML : M = L
                    · simp [h2, hML, raney_zR]
                    · rw [if_pos h2, if_neg hML, show M - L = (M - L - 1) + 1 by omega, raney_zM]
                  · rw [if_neg h2, (ih (M - L) (by omega) L M rfl hM'.1
                        fun x y g1 g2 g3 => hcap x y g1 g2 (by omega)).2 (C - d + 1) (by omega),
                      show C + 1 - (C - d + 1) = d by omega]],
            sum_add_distrib]
          congr 1
          · exact sum_congr rfl fun M hM => by
              have hM' := mem_Icc.mp hM
              rw [ite_self, hcap M R hM'.1 (by omega) le_rfl, min_eq_right hCq]
          · rw [sum_Icc_shift (show L ≤ R - 1 by omega), show R - 1 - L = k by omega,
            sum_congr rfl fun j hj => by
              have := mem_range.mp hj
              rw [Nat.add_sub_cancel_left, show R - (L + j) - 1 = k - j by omega], raney_conv]

private lemma tDP_homL {q r L R : ℕ} (hLR : L ≤ R) (hRr : R ≤ r) :
    (∀ a ≤ 2 * q, tDP q r L R a 0 = raney (2 * q + 2) (a + 1) (R - L)) ∧
    (∀ b ≤ 2 * q + 1, tDP q r L R (2 * q) b = raney (2 * q + 2) (2 * q + 1 - b) (R - L)) :=
  treeDP_homogeneous le_rfl (R - L) L R rfl hLR fun i j _ _ hj => by
    simp [arcCap, le_trans hj hRr]

private lemma tDP_homR {q r L R : ℕ} (hq : 1 ≤ q) (hrL : r < L) (hLR : L ≤ R) :
    (∀ a ≤ 2 * q - 2, tDP q r L R a 0 = raney (2 * q) (a + 1) (R - L)) ∧
    (∀ b ≤ 2 * q - 1, tDP q r L R (2 * q) b = raney (2 * q) (2 * q - 1 - b) (R - L)) := by
  simpa [show 2 * q - 2 + 2 = 2 * q by omega, show 2 * q - 2 + 1 = 2 * q - 1 by omega] using
    treeDP_homogeneous (q := q) (r := r) (C := 2 * q - 2) (by omega) (R - L) L R rfl hLR
      fun i j hLi hij _ => by
        dsimp [arcCap]; rw [if_neg (by omega), if_neg (by omega)]

/-! #### Bivariate formal power series equations and Theorem 4 -/

private lemma coeff_fcs_pow (p : ℕ) :
    ∀ m k : ℕ, coeff k (fussCatalanSeries p ^ m) = (raney p m k : ℤ)
  | 0, 0 => by simp [raney]
  | 0, k + 1 => by simp [raney]
  | m + 1, k => by
      rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (fussCatalanSeries p ^ m) * coeff j (fussCatalanSeries p))]
      simp_rw [coeff_fcs_pow p m, fussCatalanSeries, coeff_mk, ← Nat.cast_mul, ← Nat.cast_sum,
        raney_conv]

/-- Functional equation `F_p(Z) = 1 + Z * F_p(Z)^p` of the Fuss-Catalan power series in `ℤ⟦Z⟧`. -/
theorem fussCatalanSeries_eq (p : ℕ) :
    fussCatalanSeries p = 1 + PowerSeries.X * fussCatalanSeries p ^ p := by
  ext k
  rcases k with _ | k
  · simp [fussCatalanSeries, raney]
  · rw [map_add, PowerSeries.coeff_one, if_neg (succ_ne_zero k), zero_add,
      coeff_succ_X_mul, coeff_fcs_pow, fussCatalanSeries,
      coeff_mk, raney_self_eq_succ]

private noncomputable def bicoeff (r s : ℕ) (F : PowerSeries (PowerSeries ℤ)) : ℤ :=
  coeff r (coeff s F)

private lemma biseries_ext {F G : PowerSeries (PowerSeries ℤ)}
    (h : ∀ r s : ℕ, bicoeff r s F = bicoeff r s G) : F = G :=
  PowerSeries.ext fun s => PowerSeries.ext fun r => h r s

private noncomputable def liftX (f : PowerSeries ℤ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.C f

private noncomputable def liftY (g : PowerSeries ℤ) : PowerSeries (PowerSeries ℤ) :=
  mk fun s => PowerSeries.C (coeff s g)

private lemma liftX_pow (f : PowerSeries ℤ) (m : ℕ) : liftX f ^ m = liftX (f ^ m) := by
  simp [liftX, map_pow]

private lemma liftY_mul (g₁ g₂ : PowerSeries ℤ) :
    liftY (g₁ * g₂) = liftY g₁ * liftY g₂ := by
  apply biseries_ext; intro r s
  simp only [bicoeff, liftY, coeff_mk, coeff_mul, ← map_mul, ← map_sum]

private lemma liftY_one : liftY 1 = 1 := by
  apply biseries_ext; intro r s
  rcases s with _ | s <;> simp [bicoeff, liftY]

private lemma liftY_add (g₁ g₂ : PowerSeries ℤ) : liftY (g₁ + g₂) = liftY g₁ + liftY g₂ := by
  apply biseries_ext; intro r s; simp [bicoeff, liftY, map_add]

private lemma liftY_pow (g : PowerSeries ℤ) : ∀ m : ℕ, liftY g ^ m = liftY (g ^ m)
  | 0 => by rw [pow_zero, pow_zero, liftY_one]
  | m + 1 => by rw [pow_succ, pow_succ, liftY_pow g m, liftY_mul]

private lemma liftY_X : liftY PowerSeries.X = PowerSeries.X := by
  apply biseries_ext; intro r s
  rcases s with _ | (_ | s) <;> simp [bicoeff, liftY, PowerSeries.coeff_X]

private lemma bicoeff_mul_liftX (f : PowerSeries ℤ) (F : PowerSeries (PowerSeries ℤ))
    (r s : ℕ) :
    bicoeff r s (liftX f * F) =
      ∑ u ∈ range (r + 1), coeff u f * bicoeff (r - u) s F := by
  rw [bicoeff, liftX, coeff_C_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => coeff u f * coeff v (coeff s F))]
  rfl

private lemma bicoeff_mul_liftY (g : PowerSeries ℤ) (F : PowerSeries (PowerSeries ℤ))
    (r s : ℕ) :
    bicoeff r s (liftY g * F) =
      ∑ v ∈ range (s + 1), coeff v g * bicoeff r (s - v) F := by
  rw [bicoeff, liftY, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun v w =>
      coeff v (mk fun t => PowerSeries.C (coeff t g)) * coeff w F), map_sum]
  exact sum_congr rfl fun v _ => by rw [coeff_mk, coeff_C_mul]; rfl

private def fussInvCoeff (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => -((Icc 1 (k + 1)).attach.sum fun i =>
      (raney p 1 i.1 : ℤ) * fussInvCoeff p (k + 1 - i.1))
termination_by k => k
decreasing_by have := (mem_Icc.mp i.2).1; omega

private lemma isUnit_fussCatalanSeries (p : ℕ) : IsUnit (fussCatalanSeries p) := by
  let g : PowerSeries ℤ := mk (fussInvCoeff p)
  have hfg : fussCatalanSeries p * g = 1 := by
    ext k
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (fussCatalanSeries p) * coeff j g)]
    rcases k with _ | k
    · simp [g, fussCatalanSeries, raney, fussInvCoeff]
    · rw [PowerSeries.coeff_one, if_neg (succ_ne_zero k),
        show range (k + 1 + 1) = insert 0 (Icc 1 (k + 1)) by
          ext i; simp only [mem_range, mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
      simp only [g, fussCatalanSeries, coeff_mk, raney_zR, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [fussInvCoeff, ← sum_attach (Icc 1 (k + 1))]
      abel
  exact ⟨⟨fussCatalanSeries p, g, hfg, mul_comm g _ ▸ hfg⟩, rfl⟩

private lemma isUnit_liftX_fuss (p : ℕ) : IsUnit (liftX (fussCatalanSeries p)) :=
  (isUnit_fussCatalanSeries p).map PowerSeries.C

private lemma isUnit_liftY_fuss (p : ℕ) : IsUnit (liftY (fussCatalanSeries p)) := by
  obtain ⟨u, hu⟩ := isUnit_fussCatalanSeries p
  exact ⟨⟨liftY u.val, liftY u.inv, by rw [← liftY_mul, u.val_inv, liftY_one],
    by rw [← liftY_mul, u.inv_val, liftY_one]⟩, congrArg liftY hu⟩

private noncomputable def phiPlus (q a : ℕ) : PowerSeries (PowerSeries ℤ) :=
  mk fun s =>
    if s = 0 then 0 else mk fun r => (tDP q r 0 (r + s) a 0 : ℤ)

private noncomputable def phiFull (q a : ℕ) : PowerSeries (PowerSeries ℤ) :=
  mk fun s => mk fun r => (tDP q r 0 (r + s) a 0 : ℤ)

private noncomputable def psiPlus (q b : ℕ) : PowerSeries (PowerSeries ℤ) :=
  mk fun s =>
    if s = 0 then 0 else mk fun r => (tDP q r 0 (r + s) (2 * q) b : ℤ)

private lemma phiFull_eq {q a : ℕ} (ha : a ≤ 2 * q) :
    phiFull q a = liftX (fussCatalanSeries (2 * q + 2)) ^ (a + 1) + phiPlus q a := by
  apply biseries_ext; intro r s
  rcases s with _ | s
  · rw [liftX_pow]; simp [bicoeff, phiFull, phiPlus, liftX, coeff_fcs_pow,
      (tDP_homL (Nat.zero_le r) le_rfl).1 a ha]
  · rw [liftX_pow]
    change coeff r (coeff (s + 1) (phiFull q a)) =
      coeff r (coeff (s + 1)
        (PowerSeries.C (fussCatalanSeries (2 * q + 2) ^ (a + 1)) + phiPlus q a))
    rw [map_add, coeff_C, if_neg (succ_ne_zero s), zero_add]; simp [phiFull, phiPlus]

private lemma phiFull_top_eq {q : ℕ} (hq : 1 ≤ q) :
    phiFull q (2 * q) = liftX (fussCatalanSeries (2 * q + 2)) * phiFull q (2 * q - 1) := by
  have hplus : phiPlus q (2 * q) =
      liftX (fussCatalanSeries (2 * q + 2)) * phiPlus q (2 * q - 1) := by
    apply biseries_ext; intro r s; rw [bicoeff_mul_liftX]
    rcases s with _ | s
    · simp [bicoeff, phiPlus]
    · simp only [bicoeff, phiPlus, coeff_mk, add_one_ne_zero, ↓reduceIte,
        fussCatalanSeries, ← Nat.cast_mul, ← Nat.cast_sum, Nat.cast_inj]
      have hpos : 0 < r + (s + 1) := by omega
      conv_lhs => rw [treeDP_of_lt hpos]
      rw [show range (r + 1) = insert 0 (Icc 1 r) by
        ext u; simp only [mem_range, mem_insert, mem_Icc]; omega]
      rw [sum_insert (by simp), raney_zR, one_mul, Nat.sub_zero]
      conv in tDP q r 0 (r + (s + 1)) (2 * q - 1) 0 => rw [treeDP_of_lt hpos]
      have hIcc : Icc 1 (r + (s + 1)) =
          Icc 1 r ∪ Icc (r + 1) (r + (s + 1)) := by
        ext M; simp only [mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) (r + (s + 1))) :=
        disjoint_left.mpr fun _ h1 h2 => by
          have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
      rw [hIcc, sum_union hdisj, sum_union hdisj]
      have htail : ∀ M ∈ Icc (r + 1) (r + (s + 1)),
          min (2 * q) (arcCap q r 0 M) = min (2 * q - 1) (arcCap q r 0 M) := fun M hM => by
        have := (mem_Icc.mp hM).1
        dsimp [arcCap]; split_ifs <;> omega
      have heq_tail :
          (∑ M ∈ Icc (r + 1) (r + (s + 1)),
            ∑ h₀ ∈ Icc (if M = r + (s + 1) then 0 else 0) (min (2 * q) (arcCap q r 0 M)),
              (∑ K ∈ Ico 0 M, tDP q r 0 K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀) *
              (if h₀ = 0 then if M = r + (s + 1) then 1 else 0
               else tDP q r M (r + (s + 1)) (h₀ - 1) 0)) =
          ∑ M ∈ Icc (r + 1) (r + (s + 1)), ∑ h₀ ∈ Icc (if M = r + (s + 1) then 0 else 0)
                (min (2 * q - 1) (arcCap q r 0 M)),
              (∑ K ∈ Ico 0 M, tDP q r 0 K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀) *
              (if h₀ = 0 then if M = r + (s + 1) then 1 else 0
               else tDP q r M (r + (s + 1)) (h₀ - 1) 0) :=
        sum_congr rfl fun M hM => by rw [htail M hM]
      rw [heq_tail, add_right_comm, ← sum_add_distrib]; congr 1
      refine sum_congr rfl fun M hM => ?_
      have hM' := mem_Icc.mp hM
      have hcM : arcCap q r 0 M = 2 * q := by simp [arcCap, hM'.2]
      rw [ite_self, hcM, min_eq_left le_rfl, min_eq_left (by omega)]
      have hins : Icc 0 (2 * q) = insert (2 * q) (Icc 0 (2 * q - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega), add_comm]
      congr 1
      rw [if_neg (by omega)]
      congr 1
      · have hmid : (∑ K ∈ Ico 0 M, tDP q r 0 K (2 * q) 0 * tDP q r (K + 1) M (2 * q) (2 * q)) =
          ∑ K ∈ range (M - 1 + 1),
            raney (2 * q + 2) (2 * q + 1) K * raney (2 * q + 2) 1 (M - 1 - K) := by
          rw [show Ico 0 M = range (M - 1 + 1) by
            ext K; simp only [mem_Ico, mem_range]; omega]
          refine sum_congr rfl fun K hK => ?_
          have hK' := mem_range.mp hK
          rw [(tDP_homL (Nat.zero_le K) (by omega)).1 (2 * q) le_rfl, Nat.sub_zero,
            (tDP_homL (show K + 1 ≤ M by omega) hM'.2).2 (2 * q) (by omega),
            show 2 * q + 1 - 2 * q = 1 by omega, show M - (K + 1) = M - 1 - K by omega]
        rw [hmid, raney_conv, show 2 * q + 1 + 1 = 2 * q + 2 by omega, raney_self_eq_succ,
          show M - 1 + 1 = M by omega]
      · have hsh := treeDP_shift q M (r - M + (s + 1)) (r - M) 0 (r - M + (s + 1)) (2 * q - 1) 0
          le_rfl
        simpa [show r - M + M = r by omega, Nat.zero_add,
          show r - M + (s + 1) + M = r + (s + 1) by omega] using hsh
  rw [phiFull_eq le_rfl, phiFull_eq (by omega), mul_add, hplus, ← pow_succ',
    show 2 * q - 1 + 1 + 1 = 2 * q + 1 by omega]

private lemma sum_triangle_swap {s : ℕ} (F : ℕ → ℕ → ℕ) :
    (∑ m ∈ range (s + 1), ∑ v ∈ range (m + 1), F v m) =
      ∑ v ∈ range (s + 1), ∑ j ∈ range (s - v + 1), F v (v + j) := by
  symm
  calc (∑ v ∈ range (s + 1), ∑ j ∈ range (s - v + 1), F v (v + j))
      = ∑ v ∈ range (s + 1), ∑ m ∈ Icc v s, F v m :=
        sum_congr rfl fun v hv => sum_bij (fun j _ => v + j)
          (fun j hj => mem_Icc.mpr ⟨by omega,
            by have := mem_range.mp hj; have := mem_range.mp hv; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun m hm => ⟨m - v, mem_range.mpr (by have := mem_Icc.mp hm; omega),
            by have := mem_Icc.mp hm; omega⟩)
          (fun _ _ => rfl)
    _ = ∑ p ∈ (range (s + 1)).sigma (fun v => Icc v s), F p.1 p.2 :=
        (sum_sigma (range (s + 1)) (fun v => Icc v s)
          (fun p => F p.1 p.2)).symm
    _ = ∑ p ∈ (range (s + 1)).sigma (fun m => range (m + 1)), F p.2 p.1 :=
        sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by
            simp only [mem_sigma, mem_range, mem_Icc] at hp ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl)
          (fun p hp => ⟨⟨p.2, p.1⟩, by
            simp only [mem_sigma, mem_range, mem_Icc] at hp ⊢; omega, rfl⟩)
          (fun _ _ => rfl)
    _ = _ := sum_sigma (range (s + 1)) (fun m => range (m + 1))
        (fun p => F p.2 p.1)

private lemma sum_Icc_Ico_swap {r : ℕ} (F : ℕ → ℕ → ℕ) :
    (∑ m ∈ Icc 0 r, ∑ k ∈ Ico m r, F m k) =
      ∑ u ∈ range r, ∑ m ∈ range (u + 1), F m u := by
  calc (∑ m ∈ Icc 0 r, ∑ k ∈ Ico m r, F m k)
      = ∑ p ∈ (Icc 0 r).sigma (fun m => Ico m r), F p.1 p.2 :=
        (sum_sigma (Icc 0 r) (fun m => Ico m r) (fun p => F p.1 p.2)).symm
    _ = ∑ p ∈ (range r).sigma (fun u => range (u + 1)), F p.2 p.1 :=
        sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by
            simp only [mem_sigma, mem_Icc, mem_Ico, mem_range] at hp ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl)
          (fun p hp => ⟨⟨p.2, p.1⟩, by
            simp only [mem_sigma, mem_Icc, mem_Ico, mem_range] at hp ⊢; omega, rfl⟩)
          (fun _ _ => rfl)
    _ = _ := sum_sigma (range r) (fun u => range (u + 1))
        (fun p => F p.2 p.1)

private lemma phiPlus_eq {q a : ℕ} (hq : 1 ≤ q) (ha : a < 2 * q) :
    phiPlus q a =
      liftX (fussCatalanSeries (2 * q + 2)) * liftY (fussCatalanSeries (2 * q)) *
        (if a = 0 then 0 else phiPlus q (a - 1)) +
      liftX (fussCatalanSeries (2 * q + 2)) ^ (a + 1) * (liftY (fussCatalanSeries (2 * q)) - 1) +
      liftX PowerSeries.X * liftX (fussCatalanSeries (2 * q + 2)) ^ (a + 1) *
        liftY (fussCatalanSeries (2 * q)) ^ (a + 1) * psiPlus q a := by
  let A := liftX (fussCatalanSeries (2 * q + 2))
  let B := liftY (fussCatalanSeries (2 * q))
  let Pprev : PowerSeries (PowerSeries ℤ) := if a = 0 then 0 else phiPlus q (a - 1)
  have hraw : phiPlus q a =
      A * Pprev + PowerSeries.X * B ^ (2 * q - 1) * phiFull q a +
      liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a := by
    apply biseries_ext; intro r s
    rcases s with _ | s
    · have h1 : bicoeff r 0 (A * Pprev) = 0 := by
        rw [bicoeff_mul_liftX]
        refine sum_eq_zero fun u _ => ?_
        by_cases ha0 : a = 0 <;> simp [Pprev, ha0, bicoeff, phiPlus]
      have h2 : bicoeff r 0 (PowerSeries.X * B ^ (2 * q - 1) * phiFull q a) = 0 := by
        rw [mul_assoc]; simp [bicoeff]
      have h3 : bicoeff r 0 (liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a) = 0 := by
        have : liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a =
            liftX (PowerSeries.X * fussCatalanSeries (2 * q + 2) ^ (a + 1)) *
              (liftY (fussCatalanSeries (2 * q) ^ a) * psiPlus q a) := by
          simp only [A, B, liftY_pow, liftX, ← map_pow, map_mul, mul_assoc]
        rw [this, bicoeff_mul_liftX]
        refine sum_eq_zero fun u _ => ?_
        rw [bicoeff_mul_liftY]; simp [bicoeff, psiPlus]
      change bicoeff r 0 (phiPlus q a) =
        bicoeff r 0 (A * Pprev) + bicoeff r 0 (PowerSeries.X * B ^ (2 * q - 1) * phiFull q a) +
          bicoeff r 0 (liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a)
      rw [h1, h2, h3]; simp [bicoeff, phiPlus]
    · have hc1 : bicoeff r (s + 1) (A * Pprev) =
          ((if a = 0 then 0 else
            ∑ u ∈ range (r + 1),
              raney (2 * q + 2) 1 u * tDP q (r - u) 0 (r - u + (s + 1)) (a - 1) 0) : ℕ) := by
        rw [bicoeff_mul_liftX]
        by_cases ha0 : a = 0
        · simp [Pprev, ha0, bicoeff]
        · simp [Pprev, ha0, bicoeff, phiPlus, fussCatalanSeries]
      have hc2 : bicoeff r (s + 1) (PowerSeries.X * B ^ (2 * q - 1) * phiFull q a) =
          ((∑ v ∈ range (s + 1),
            raney (2 * q) (2 * q - 1) (s - v) * tDP q r 0 (r + v) a 0) : ℕ) := by
        rw [mul_assoc]
        change coeff r (coeff (s + 1)
          (PowerSeries.X * (B ^ (2 * q - 1) * phiFull q a))) = _
        rw [coeff_succ_X_mul]; change bicoeff r s (B ^ (2 * q - 1) * phiFull q a) = _
        rw [show B ^ (2 * q - 1) = liftY (fussCatalanSeries (2 * q) ^ (2 * q - 1)) from
          liftY_pow _ _, bicoeff_mul_liftY]
        simp only [coeff_fcs_pow, bicoeff, phiFull, coeff_mk, Nat.cast_sum, Nat.cast_mul]
        rw [← sum_range_reflect]
        refine sum_congr rfl fun v hv => ?_
        have := mem_range.mp hv
        simp only [Nat.add_sub_cancel, show s - (s - v) = v by omega]
      have hc3 : bicoeff r (s + 1) (liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a) =
          ((∑ u ∈ range r, ∑ v ∈ Icc 1 (s + 1),
            raney (2 * q + 2) (a + 1) u * raney (2 * q) a (s + 1 - v) *
              tDP q (r - 1 - u) 0 (r - 1 - u + v) (2 * q) a) : ℕ) := by
        have hrw : liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a =
            liftX (PowerSeries.X * fussCatalanSeries (2 * q + 2) ^ (a + 1)) *
              (liftY (fussCatalanSeries (2 * q) ^ a) * psiPlus q a) := by
          simp only [A, B, liftY_pow, liftX, ← map_pow, map_mul, mul_assoc]
        rw [hrw, bicoeff_mul_liftX, sum_range_succ']
        simp only [coeff_zero_X_mul, zero_mul, add_zero,
          coeff_succ_X_mul, coeff_fcs_pow, bicoeff_mul_liftY,
          Nat.cast_sum, Nat.cast_mul]
        refine sum_congr rfl fun u hu => ?_
        have hu' := mem_range.mp hu
        rw [show r - (u + 1) = r - 1 - u by omega, mul_sum, ← sum_range_reflect]
        have hs1 : s + 1 + 1 - 1 = s + 1 := rfl; rw [hs1, sum_range_succ']
        have hz0 : bicoeff (r - 1 - u) 0 (psiPlus q a) = 0 := by simp [bicoeff, psiPlus]
        rw [Nat.sub_zero, Nat.sub_self, hz0, mul_zero, mul_zero, add_zero]
        refine sum_bij (fun x _ => x + 1)
          (fun x hx => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hx; omega⟩)
          (fun _ _ _ _ h => Nat.succ.inj h)
          (fun v hv => ⟨v - 1, mem_range.mpr (by have := mem_Icc.mp hv; omega),
            by have := mem_Icc.mp hv; omega⟩) fun x hx => ?_
        have hx' := mem_range.mp hx
        rw [show s + 1 - (s + 1 - (x + 1)) = x + 1 by omega]
        simp only [bicoeff, psiPlus, coeff_mk, add_one_ne_zero, ↓reduceIte, mul_assoc]
      have hadd_bi : ∀ X Y : PowerSeries (PowerSeries ℤ),
          bicoeff r (s + 1) (X + Y) = bicoeff r (s + 1) X + bicoeff r (s + 1) Y :=
        fun _ _ => by simp [bicoeff]
      rw [hadd_bi, hadd_bi, hc1, hc2, hc3]
      simp only [bicoeff, phiPlus, coeff_mk, add_one_ne_zero, ↓reduceIte,
        ← Nat.cast_add, Nat.cast_inj]
      have hpos : 0 < r + (s + 1) := by omega
      conv_lhs => rw [treeDP_of_lt hpos]
      have hIcc : Icc 1 (r + (s + 1)) =
          Icc 1 r ∪ Icc (r + 1) (r + (s + 1)) := by
        ext M; simp only [mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) (r + (s + 1))) :=
        disjoint_left.mpr fun _ h1 h2 => by
          have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
      rw [hIcc, sum_union hdisj]
      let W (h₀ M : ℕ) : ℕ :=
        (∑ K ∈ Ico 0 M, tDP q r 0 K h₀ 0 * tDP q r (K + 1) M (2 * q) h₀) *
          (if h₀ = 0 then if M = r + (s + 1) then 1 else 0
           else tDP q r M (r + (s + 1)) (h₀ - 1) 0)
      let F (c : ℕ) (S : Finset ℕ) : ℕ :=
        ∑ M ∈ S, ∑ h₀ ∈ Icc (if M = r + (s + 1) then 0 else 0) (min c (arcCap q r 0 M)), W h₀ M
      have hpart1 : F a (Icc 1 r) + F a (Icc (r + 1) (r + (s + 1))) =
          (if a = 0 then 0 else ∑ u ∈ range (r + 1),
            raney (2 * q + 2) 1 u * tDP q (r - u) 0 (r - u + (s + 1)) (a - 1) 0) +
          (∑ M ∈ Icc (r + 1) (r + (s + 1)),
            (∑ K ∈ Ico 0 M, tDP q r 0 K a 0 * tDP q r (K + 1) M (2 * q) a) *
              raney (2 * q) a (r + (s + 1) - M)) := by
        have hright_a : ∀ M ∈ Icc (r + 1) (r + (s + 1)),
            (if a = 0 then if M = r + (s + 1) then 1 else 0
             else tDP q r M (r + (s + 1)) (a - 1) 0) =
            raney (2 * q) a (r + (s + 1) - M) := fun M hM => by
          have hM' := mem_Icc.mp hM
          rcases a with _ | a'
          · by_cases hMe : M = r + (s + 1)
            · simp [hMe, raney_zR]
            · rw [if_pos rfl, if_neg hMe,
                show r + (s + 1) - M = (r + (s + 1) - M - 1) + 1 by omega, raney_zM]
          · rw [if_neg (succ_ne_zero a'), Nat.add_sub_cancel,
              (tDP_homR hq (by omega) hM'.2).1 a' (by omega)]
        have hcapL : ∀ M ∈ Icc 1 r, min a (arcCap q r 0 M) = a := fun M hM => by
          have := (mem_Icc.mp hM).2; dsimp [arcCap]; rw [if_pos this]; omega
        have hcapR : ∀ M ∈ Icc (r + 1) (r + (s + 1)), min a (arcCap q r 0 M) = a :=
          fun M hM => by have := (mem_Icc.mp hM).1; dsimp [arcCap]; split_ifs <;> omega
        rcases a with _ | a'
        · simp only [↓reduceIte, zero_add]
          have hz1 : F 0 (Icc 1 r) = 0 := sum_eq_zero fun M hM => by
            have := (mem_Icc.mp hM).2; simp [W, show M ≠ r + (s + 1) by omega]
          rw [hz1, zero_add]
          refine sum_congr rfl fun M hM => ?_
          rw [ite_self, Nat.zero_min, Icc_self, sum_singleton]; dsimp only [W]; rw [← hright_a M hM]
        · simp only [add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hsp : ∀ S : Finset ℕ, (∀ M ∈ S, min (a' + 1) (arcCap q r 0 M) = a' + 1) →
              (∀ M ∈ S, min a' (arcCap q r 0 M) = a') →
              F (a' + 1) S = F a' S + ∑ M ∈ S, (∑ K ∈ Ico 0 M,
                tDP q r 0 K (a' + 1) 0 * tDP q r (K + 1) M (2 * q) (a' + 1)) *
                  tDP q r M (r + (s + 1)) a' 0 := fun S hc1 hc2 => by
            dsimp only [F]; rw [← sum_add_distrib]
            refine sum_congr rfl fun M hM => ?_
            rw [ite_self, hc1 M hM, hc2 M hM, show Icc 0 (a' + 1) = range (a' + 2) by
                ext x; simp only [mem_Icc, mem_range]; omega,
              show Icc 0 a' = range (a' + 1) by
                ext x; simp only [mem_Icc, mem_range]; omega,
              sum_range_succ]
            dsimp only [W]; rw [if_neg (add_one_ne_zero a'), Nat.add_sub_cancel]
          rw [hsp _ hcapL (fun M hM => by have := hcapL M hM; omega),
            hsp _ hcapR (fun M hM => by have := hcapR M hM; omega)]
          have hprev : F a' (Icc 1 r) + F a' (Icc (r + 1) (r + (s + 1))) =
              tDP q r 0 (r + (s + 1)) a' 0 := by
            dsimp only [F, W]; rw [← sum_union hdisj, ← hIcc]
            conv_rhs => rw [treeDP_of_lt hpos]
          have hLtop : (∑ M ∈ Icc 1 r, (∑ K ∈ Ico 0 M,
                tDP q r 0 K (a' + 1) 0 * tDP q r (K + 1) M (2 * q) (a' + 1)) *
              tDP q r M (r + (s + 1)) a' 0) =
              ∑ M ∈ Icc 1 r, raney (2 * q + 2) 1 M * tDP q (r - M) 0 (r - M + (s + 1)) a' 0 :=
            sum_congr rfl fun M hM => by
              have hM' := mem_Icc.mp hM; congr 1
              · rw [show Ico 0 M = range (M - 1 + 1) by
                    ext K; simp only [mem_Ico, mem_range]; omega,
                  sum_congr rfl fun K hK => by
                    have := mem_range.mp hK
                    rw [(tDP_homL (Nat.zero_le K) (by omega)).1 (a' + 1) (by omega), Nat.sub_zero,
                      (tDP_homL (show K + 1 ≤ M by omega) hM'.2).2 (a' + 1) (by omega),
                      show 2 * q + 1 - (a' + 1) = 2 * q - a' by omega,
                      show M - (K + 1) = M - 1 - K by omega],
                  raney_conv, show a' + 2 + (2 * q - a') = 2 * q + 2 by omega,
                  raney_self_eq_succ, show M - 1 + 1 = M by omega]
              · simpa [show r - M + M = r by omega, Nat.zero_add,
                  show r - M + (s + 1) + M = r + (s + 1) by omega] using
                  treeDP_shift q M (r - M + (s + 1)) (r - M) 0 (r - M + (s + 1)) a' 0 le_rfl
          have hrng : insert 0 (Icc 1 r) = range (r + 1) := by
            ext u; simp only [mem_insert, mem_Icc, mem_range]; omega
          rw [← hrng, sum_insert (by simp), raney_zR, one_mul, Nat.sub_zero,
            ← hLtop, ← hprev, show (∑ M ∈ Icc (r + 1) (r + (s + 1)),
              (∑ K ∈ Ico 0 M, tDP q r 0 K (a' + 1) 0 * tDP q r (K + 1) M (2 * q) (a' + 1)) *
                tDP q r M (r + (s + 1)) a' 0) = _ from sum_congr rfl fun M hM => by
              have h := hright_a M hM
              simp only [add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; rw [h]]; ring
      change F a (Icc 1 r) + F a (Icc (r + 1) (r + (s + 1))) = _; rw [hpart1, add_assoc]; congr 1
      have hsplitK :
          (∑ M ∈ Icc (r + 1) (r + (s + 1)),
            (∑ K ∈ Ico 0 M, tDP q r 0 K a 0 * tDP q r (K + 1) M (2 * q) a) *
            raney (2 * q) a (r + (s + 1) - M)) =
          (∑ M ∈ Icc (r + 1) (r + (s + 1)), (∑ K ∈ Ico r M, tDP q r 0 K a 0 *
              raney (2 * q) (2 * q - 1 - a) (M - (K + 1))) *
            raney (2 * q) a (r + (s + 1) - M)) +
          (∑ M ∈ Icc (r + 1) (r + (s + 1)), (∑ K ∈ range r, raney (2 * q + 2) (a + 1) K *
              tDP q (r - 1 - K) 0 (r - 1 - K + (M - r)) (2 * q) a) *
            raney (2 * q) a (r + (s + 1) - M)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun M hM => ?_
        have hM' := mem_Icc.mp hM
        have hKeq : Ico 0 M = Ico r M ∪ range r := by
          ext K; simp only [mem_Ico, mem_union, mem_range]; omega
        rw [hKeq, sum_union (disjoint_left.mpr fun _ g1 g2 => by
          have := mem_Ico.mp g1; have := mem_range.mp g2; omega), add_mul]
        congr 2
        · refine sum_congr rfl fun K hK => ?_
          have hK' := mem_Ico.mp hK
          rw [(tDP_homR hq (by omega) (by omega)).2 a (by omega)]
        · refine sum_congr rfl fun K hK => ?_
          have hK' := mem_range.mp hK
          rw [(tDP_homL (Nat.zero_le K) (by omega)).1 a (by omega), Nat.sub_zero]
          congr 1
          simpa [show r - 1 - K + (K + 1) = r by omega, Nat.zero_add,
            show r - 1 - K + (M - r) + (K + 1) = M by omega] using
            treeDP_shift q (K + 1) (M - (K + 1)) (r - 1 - K) 0 (r - 1 - K + (M - r)) (2 * q) a
              (by omega)
      rw [hsplitK]
      congr 1
      · -- apply `raney_conv (2 * q)`!
        have hreidx :
            (∑ M ∈ Icc (r + 1) (r + (s + 1)), (∑ K ∈ Ico r M, tDP q r 0 K a 0 *
                raney (2 * q) (2 * q - 1 - a) (M - (K + 1))) *
              raney (2 * q) a (r + (s + 1) - M)) =
            ∑ v ∈ range (s + 1), tDP q r 0 (r + v) a 0 * (∑ j ∈ range (s - v + 1),
                raney (2 * q) (2 * q - 1 - a) j * raney (2 * q) a (s - v - j)) := by
          have hMbij :
              (∑ M ∈ Icc (r + 1) (r + (s + 1)), (∑ K ∈ Ico r M, tDP q r 0 K a 0 *
                  raney (2 * q) (2 * q - 1 - a) (M - (K + 1))) *
                raney (2 * q) a (r + (s + 1) - M)) =
              ∑ m ∈ range (s + 1), ∑ v ∈ range (m + 1), tDP q r 0 (r + v) a 0 *
                  (raney (2 * q) (2 * q - 1 - a) (m - v) * raney (2 * q) a (s - m)) := by
            refine sum_bij (fun M _ => M - (r + 1))
              (fun M hM => mem_range.mpr (by have := mem_Icc.mp hM; omega))
              (fun M₁ h1 M₂ h2 h => by
                have := (mem_Icc.mp h1).1; have := (mem_Icc.mp h2).1; omega)
              (fun m hm => ⟨r + 1 + m, mem_Icc.mpr
                ⟨by omega, by have := mem_range.mp hm; omega⟩, by omega⟩)
              fun M hM => ?_
            have hM' := mem_Icc.mp hM; rw [sum_mul]
            refine sum_bij (fun K _ => K - r)
              (fun K hK => mem_range.mpr (by have := mem_Ico.mp hK; omega))
              (fun K₁ h1 K₂ h2 h => by
                have := (mem_Ico.mp h1).1; have := (mem_Ico.mp h2).1; omega)
              (fun v hv => ⟨r + v, mem_Ico.mpr
                ⟨by omega, by have := mem_range.mp hv; omega⟩, by omega⟩)
              fun K hK => by
                have hK' := mem_Ico.mp hK
                rw [show r + (K - r) = K by omega, show M - (K + 1) = M - (r + 1) - (K - r)
                  by omega,
                  show r + (s + 1) - M = s - (M - (r + 1)) by omega, mul_assoc]
          rw [hMbij, sum_triangle_swap (fun v m => tDP q r 0 (r + v) a 0 *
            (raney (2 * q) (2 * q - 1 - a) (m - v) * raney (2 * q) a (s - m)))]
          refine sum_congr rfl fun v _ => by
            rw [mul_sum]; refine sum_congr rfl fun j _ => by
              rw [Nat.add_sub_cancel_left, show s - (v + j) = s - v - j by omega]
        rw [hreidx]
        refine sum_congr rfl fun v _ => ?_
        rw [raney_conv, show 2 * q - 1 - a + a = 2 * q - 1 by omega, mul_comm]
      · simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        refine sum_bij (fun M _ => M - r)
          (fun M hM => mem_Icc.mpr (by have := mem_Icc.mp hM; omega))
          (fun M₁ h1 M₂ h2 h => by
            have := (mem_Icc.mp h1).1; have := (mem_Icc.mp h2).1; omega)
          (fun v hv => ⟨r + v, mem_Icc.mpr
            (by have := mem_Icc.mp hv; omega), Nat.add_sub_cancel_left r v⟩)
          fun M hM => by
            have := mem_Icc.mp hM
            rw [show r + (s + 1) - M = s + 1 - (M - r) by omega]; ring
  have hBeq : B = 1 + PowerSeries.X * B ^ (2 * q) := by
    have := congrArg liftY (fussCatalanSeries_eq (2 * q))
    rwa [liftY_add, liftY_one, liftY_mul, liftY_X, ← liftY_pow] at this
  have hBpow : B ^ (2 * q) = B * B ^ (2 * q - 1) := by
    conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ']
  have hYB0 : PowerSeries.X * B ^ (2 * q) = B - 1 := eq_sub_of_add_eq' hBeq.symm
  have hYB : B * (PowerSeries.X * B ^ (2 * q - 1)) = B - 1 := by
    rw [← mul_left_comm, ← hBpow, hYB0]
  have hmulB : B * (1 - PowerSeries.X * B ^ (2 * q - 1)) = 1 := by
    rw [mul_sub, mul_one, hYB, sub_sub_cancel]
  have hpf : phiFull q a = A ^ (a + 1) + phiPlus q a := phiFull_eq (le_of_lt ha)
  rw [hpf, mul_add] at hraw
  have hfact : (1 - PowerSeries.X * B ^ (2 * q - 1)) * phiPlus q a =
      A * Pprev + PowerSeries.X * B ^ (2 * q - 1) * A ^ (a + 1) +
      liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a := by
    rw [sub_mul, one_mul]
    exact sub_eq_of_eq_add (hraw.trans (by ring))
  have hres := congrArg (B * ·) hfact; rw [← mul_assoc, hmulB, one_mul] at hres; rw [hres]
  have hBa : B * B ^ a = B ^ (a + 1) := (pow_succ' B a).symm
  calc B * (A * Pprev + PowerSeries.X * B ^ (2 * q - 1) * A ^ (a + 1) +
          liftX PowerSeries.X * A ^ (a + 1) * B ^ a * psiPlus q a)
      = A * B * Pprev + A ^ (a + 1) * (B * (PowerSeries.X * B ^ (2 * q - 1))) +
          liftX PowerSeries.X * A ^ (a + 1) * (B * B ^ a) * psiPlus q a := by ring
    _ = _ := by rw [hYB, hBa]

private lemma psiPlus_eq {q b : ℕ} (hq : 1 ≤ q) (hb : b < 2 * q) :
    psiPlus q b =
      liftX (fussCatalanSeries (2 * q + 2)) * liftY (fussCatalanSeries (2 * q)) *
        (if b + 1 = 2 * q then 0 else psiPlus q (b + 1)) +
      PowerSeries.X * liftX (fussCatalanSeries (2 * q + 2)) ^ (2 * q + 1 - b) *
        liftY (fussCatalanSeries (2 * q)) ^ (2 * q - 1 - b) * phiFull q b := by
  let A := liftX (fussCatalanSeries (2 * q + 2))
  let B := liftY (fussCatalanSeries (2 * q))
  let Qnext : PowerSeries (PowerSeries ℤ) := if b + 1 = 2 * q then 0 else psiPlus q (b + 1)
  have hraw : psiPlus q b =
      B * Qnext + liftX PowerSeries.X * A ^ (2 * q + 1) * psiPlus q b +
      PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b := by
    apply biseries_ext; intro r s
    rcases s with _ | s
    · have h1 : bicoeff r 0 (B * Qnext) = 0 := by
        rw [bicoeff_mul_liftY]
        by_cases htop : b + 1 = 2 * q <;> simp [Qnext, htop, bicoeff, psiPlus]
      have h2 : bicoeff r 0 (liftX PowerSeries.X * A ^ (2 * q + 1) * psiPlus q b) = 0 := by
        rw [show liftX PowerSeries.X * A ^ (2 * q + 1) =
          liftX (PowerSeries.X * fussCatalanSeries (2 * q + 2) ^ (2 * q + 1)) by
            simp [A, liftX, map_mul], bicoeff_mul_liftX]
        simp [bicoeff, psiPlus]
      have h3 : bicoeff r 0
          (PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b) = 0 := by
        simp [mul_assoc, bicoeff]
      change bicoeff r 0 (psiPlus q b) =
        bicoeff r 0 (B * Qnext) +
          bicoeff r 0 (liftX PowerSeries.X * A ^ (2 * q + 1) * psiPlus q b) +
          bicoeff r 0 (PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b)
      rw [h1, h2, h3]; simp [bicoeff, psiPlus]
    · have hc1 : bicoeff r (s + 1) (B * Qnext) =
          ((if b + 1 = 2 * q then 0 else
            ∑ v ∈ range (s + 1),
              raney (2 * q) 1 v * tDP q r 0 (r + (s + 1 - v)) (2 * q) (b + 1)) : ℕ) := by
        rw [bicoeff_mul_liftY]
        by_cases htop : b + 1 = 2 * q
        · simp [Qnext, htop, bicoeff]
        · rw [sum_range_succ]
          simp only [Nat.sub_self, Qnext, if_neg htop, bicoeff, psiPlus, coeff_mk,
            ↓reduceIte, map_zero, mul_zero, add_zero, fussCatalanSeries,
            Nat.cast_sum, Nat.cast_mul]
          refine sum_congr rfl fun v hv => ?_
          have := mem_range.mp hv
          rw [if_neg (show s + 1 - v ≠ 0 by omega), coeff_mk]
      have hc2 : bicoeff r (s + 1) (liftX PowerSeries.X * A ^ (2 * q + 1) * psiPlus q b) =
          ((∑ u ∈ range r, raney (2 * q + 2) (2 * q + 1) u *
              tDP q (r - 1 - u) 0 (r - 1 - u + (s + 1)) (2 * q) b) : ℕ) := by
        rw [show liftX PowerSeries.X * A ^ (2 * q + 1) =
          liftX (PowerSeries.X * fussCatalanSeries (2 * q + 2) ^ (2 * q + 1)) by
            simp [A, liftX, map_mul], bicoeff_mul_liftX, sum_range_succ']
        simp only [coeff_zero_X_mul, zero_mul, add_zero,
          coeff_succ_X_mul, coeff_fcs_pow, bicoeff, psiPlus,
          coeff_mk, add_one_ne_zero, ↓reduceIte, Nat.cast_sum, Nat.cast_mul]
        refine sum_congr rfl fun u _ => by rw [show r - (u + 1) = r - 1 - u by omega]
      have hc3 : bicoeff r (s + 1)
          (PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b) =
          ((∑ u ∈ range (r + 1), ∑ v ∈ range (s + 1),
            raney (2 * q + 2) (2 * q - b) u * raney (2 * q) (2 * q - 1 - b) v *
              tDP q (r - u) 0 (r - u + (s - v)) b 0) : ℕ) := by
        have hrw : PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b =
            PowerSeries.X * (liftX (fussCatalanSeries (2 * q + 2) ^ (2 * q - b)) *
              (liftY (fussCatalanSeries (2 * q) ^ (2 * q - 1 - b)) * phiFull q b)) := by
          simp only [A, B, liftX_pow, liftY_pow, mul_assoc]
        rw [hrw]; change coeff r (coeff (s + 1) (PowerSeries.X * _)) = _; rw [coeff_succ_X_mul]
        change bicoeff r s _ = _; rw [bicoeff_mul_liftX]
        simp_rw [bicoeff_mul_liftY]
        simp only [coeff_fcs_pow, bicoeff, phiFull,
          coeff_mk, Nat.cast_sum, Nat.cast_mul, mul_sum, mul_assoc]
      have hadd_bi : ∀ X Y : PowerSeries (PowerSeries ℤ),
          bicoeff r (s + 1) (X + Y) = bicoeff r (s + 1) X + bicoeff r (s + 1) Y :=
        fun _ _ => by simp [bicoeff]
      rw [hadd_bi, hadd_bi, hc1, hc2, hc3]
      simp only [bicoeff, psiPlus, coeff_mk, add_one_ne_zero, ↓reduceIte,
        ← Nat.cast_add, Nat.cast_inj]
      let R := r + (s + 1)
      have hlt : 0 < R := by dsimp [R]; omega
      conv_lhs => rw [tDP_rdec hlt]
      have hIcc : Icc 0 (R - 1) = Icc 0 r ∪ Icc (r + 1) (R - 1) := by
        ext M; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 0 r) (Icc (r + 1) (R - 1)) :=
        disjoint_left.mpr fun _ h1 h2 => by
          have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
      have hcapL : ∀ M ∈ Icc 0 r, arcCap q r M R = 2 * q - 1 := fun M hM => by
        have := (mem_Icc.mp hM).2
        dsimp [arcCap, R]; rw [if_neg (by omega), if_pos this]
      have hcapR : ∀ M ∈ Icc (r + 1) (R - 1), arcCap q r M R = 2 * q - 2 := fun M hM => by
        have := (mem_Icc.mp hM).1
        dsimp [arcCap, R]; rw [if_neg (by omega), if_neg (by omega)]
      let V (h₀ M : ℕ) : ℕ :=
        (if h₀ = 2 * q then if M = 0 then 1 else 0 else tDP q r 0 M (2 * q) (h₀ + 1)) *
          (∑ K ∈ Ico M R, tDP q r M K h₀ 0 * tDP q r (K + 1) R (2 * q) h₀)
      let G (c : ℕ) (S : Finset ℕ) : ℕ :=
        ∑ M ∈ S, ∑ h₀ ∈ Icc c (min (if M = 0 then 2 * q else 2 * q) (arcCap q r M R)), V h₀ M
      have hslice : G b (Icc 0 (R - 1)) =
          (if b + 1 = 2 * q then 0 else ∑ v ∈ range (s + 1),
            raney (2 * q) 1 v * tDP q r 0 (r + (s + 1 - v)) (2 * q) (b + 1)) +
          (∑ M ∈ Icc 0 r, raney (2 * q + 2) (2 * q - b) M *
            (∑ K ∈ Ico M R, tDP q r M K b 0 * tDP q r (K + 1) R (2 * q) b)) := by
        have hleft_b : ∀ M ∈ Icc 0 r,
            tDP q r 0 M (2 * q) (b + 1) = raney (2 * q + 2) (2 * q - b) M := fun M hM => by
          rw [(tDP_homL (Nat.zero_le M) (mem_Icc.mp hM).2).2 (b + 1) (by omega),
            Nat.sub_zero, show 2 * q + 1 - (b + 1) = 2 * q - b by omega]
        have hins_of : ∀ {M k}, arcCap q r M R = k → b ≤ k → k ≤ 2 * q →
            Icc b (min (if M = 0 then 2 * q else 2 * q) (arcCap q r M R)) =
              insert b (Icc (b + 1)
                (min (if M = 0 then 2 * q else 2 * q) (arcCap q r M R))) := fun hk hbk hkq => by
          rw [ite_self, hk, min_eq_right hkq]
          ext x; simp only [mem_Icc, mem_insert]; omega
        by_cases htop : b + 1 = 2 * q
        · dsimp only [G]; rw [if_pos htop, zero_add, hIcc, sum_union hdisj,
            sum_eq_zero (s := Icc (r + 1) (R - 1)) fun M hM => by
              rw [ite_self, hcapR M hM, min_eq_right (by omega),
                Icc_eq_empty (by omega), sum_empty], add_zero]
          refine sum_congr rfl fun M hM => ?_
          rw [ite_self, hcapL M hM, min_eq_right (by omega), show 2 * q - 1 = b by omega,
            Icc_self, sum_singleton]
          dsimp only [V]; rw [if_neg (by omega), hleft_b M hM]
        · dsimp only [G]; rw [if_neg htop, hIcc, sum_union hdisj]
          change G b (Icc 0 r) + G b (Icc (r + 1) (R - 1)) = _
          have hspL : G b (Icc 0 r) = G (b + 1) (Icc 0 r) +
              ∑ M ∈ Icc 0 r, raney (2 * q + 2) (2 * q - b) M *
                (∑ K ∈ Ico M R, tDP q r M K b 0 * tDP q r (K + 1) R (2 * q) b) := by
            dsimp only [G]; rw [← sum_add_distrib]
            refine sum_congr rfl fun M hM => ?_
            rw [hins_of (hcapL M hM) (by omega) (by omega), sum_insert (by simp)]
            dsimp only [V]; rw [if_neg (by omega), hleft_b M hM, add_comm]
          have hspR : G b (Icc (r + 1) (R - 1)) = G (b + 1) (Icc (r + 1) (R - 1)) + ∑ v ∈ Icc 1 s,
                raney (2 * q) 1 v * tDP q r 0 (r + (s + 1 - v)) (2 * q) (b + 1) := by
            have h1 : G b (Icc (r + 1) (R - 1)) = G (b + 1) (Icc (r + 1) (R - 1)) +
                ∑ M ∈ Icc (r + 1) (R - 1),
                  tDP q r 0 M (2 * q) (b + 1) * raney (2 * q) 1 (R - M) := by
              dsimp only [G]; rw [← sum_add_distrib]
              refine sum_congr rfl fun M hM => ?_
              have hM' := mem_Icc.mp hM
              rw [hins_of (hcapR M hM) (by omega) (by omega), sum_insert (by simp)]
              dsimp only [V]; rw [if_neg (by omega), add_comm]; congr 2
              have hmid : (∑ K ∈ Ico M R, tDP q r M K b 0 * tDP q r (K + 1) R (2 * q) b) =
                  ∑ j ∈ range (R - 1 - M + 1),
                    raney (2 * q) (b + 1) j * raney (2 * q) (2 * q - 1 - b) (R - 1 - M - j) :=
                sum_bij (fun K _ => K - M)
                  (fun K hK => mem_range.mpr (by have := mem_Ico.mp hK; omega))
                  (fun _ g1 _ g2 _ => by
                    have := (mem_Ico.mp g1).1; have := (mem_Ico.mp g2).1; omega)
                  (fun j hj => ⟨M + j, mem_Ico.mpr
                    ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
                  fun K hK => by
                    have hK' := mem_Ico.mp hK
                    rw [(tDP_homR hq (by omega) hK'.1).1 b (by omega),
                      (tDP_homR hq (by omega) (by omega)).2 b (by omega),
                      show R - (K + 1) = R - 1 - M - (K - M) by omega]
              rw [hmid, raney_conv, show b + 1 + (2 * q - 1 - b) = 2 * q by omega,
                raney_self_eq_succ, show R - 1 - M + 1 = R - M by omega]
            rw [h1]; congr 1
            exact sum_bij (fun M _ => R - M)
              (fun M hM => mem_Icc.mpr (by have := mem_Icc.mp hM; dsimp [R] at *; omega))
              (fun _ g1 _ g2 _ => by
                have := (mem_Icc.mp g1).2; have := (mem_Icc.mp g2).2; omega)
              (fun v hv => ⟨R - v, mem_Icc.mpr
                (by have := mem_Icc.mp hv; dsimp [R] at *; omega),
                by have := mem_Icc.mp hv; dsimp [R] at *; omega⟩)
              fun M hM => by
                have := mem_Icc.mp hM
                rw [show r + (s + 1 - (R - M)) = M by dsimp [R] at *; omega, mul_comm]
          have hnext : G (b + 1) (Icc 0 r) + G (b + 1) (Icc (r + 1) (R - 1)) =
              tDP q r 0 R (2 * q) (b + 1) := by
            dsimp only [G, V]; rw [← sum_union hdisj, ← hIcc, ← tDP_rdec hlt]
          rw [hspL, hspR, show range (s + 1) = insert 0 (Icc 1 s) by
              ext v; simp only [mem_insert, mem_Icc, mem_range]; omega,
            sum_insert (by simp), raney_zR, one_mul, Nat.sub_zero]
          change _ = (tDP q r 0 R (2 * q) (b + 1) + _) + _; rw [← hnext]; ring
      change G b (Icc 0 (R - 1)) = _; rw [hslice, add_assoc]; congr 1
      have hspK :
          (∑ M ∈ Icc 0 r, raney (2 * q + 2) (2 * q - b) M *
            (∑ K ∈ Ico M R, tDP q r M K b 0 * tDP q r (K + 1) R (2 * q) b)) =
          (∑ M ∈ Icc 0 r, ∑ K ∈ Ico M r,
            raney (2 * q + 2) (2 * q - b) M * raney (2 * q + 2) (b + 1) (K - M) *
              tDP q (r - 1 - K) 0 (r - 1 - K + (s + 1)) (2 * q) b) +
          (∑ M ∈ Icc 0 r, ∑ K ∈ Ico r R,
            raney (2 * q + 2) (2 * q - b) M * raney (2 * q) (2 * q - 1 - b) (R - 1 - K) *
              tDP q (r - M) 0 (r - M + (K - r)) b 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun M hM => ?_
        have hM' := mem_Icc.mp hM
        have hKeq : Ico M R = Ico M r ∪ Ico r R := by
          ext K; simp only [mem_Ico, mem_union]; dsimp [R]; omega
        rw [hKeq, sum_union (disjoint_left.mpr fun _ g1 g2 => by
          have := mem_Ico.mp g1; have := mem_Ico.mp g2; omega),
          mul_add, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun K hK => ?_
          have hK' := mem_Ico.mp hK
          rw [(tDP_homL hK'.1 (by omega)).1 b (by omega), ← mul_assoc]
          congr 1
          simpa [show r - 1 - K + (K + 1) = r by omega, Nat.zero_add,
            show r - 1 - K + (s + 1) + (K + 1) = R by dsimp [R]; omega] using
            treeDP_shift q (K + 1) (R - (K + 1)) (r - 1 - K) 0 (r - 1 - K + (s + 1)) (2 * q) b
              (by dsimp [R]; omega)
        · refine sum_congr rfl fun K hK => ?_
          have hK' := mem_Ico.mp hK
          rw [(tDP_homR hq (by omega) (by omega)).2 b (by omega),
            show R - (K + 1) = R - 1 - K by omega]
          have hsh : tDP q r M K b 0 = tDP q (r - M) 0 (r - M + (K - r)) b 0 := by
            simpa [show r - M + M = r by omega, Nat.zero_add,
              show r - M + (K - r) + M = K by omega] using
              treeDP_shift q M (K - M) (r - M) 0 (r - M + (K - r)) b 0 (by omega)
          rw [hsh]; ring
      rw [hspK]
      congr 1
      · rw [sum_Icc_Ico_swap (fun M K => raney (2 * q + 2) (2 * q - b) M *
          raney (2 * q + 2) (b + 1) (K - M) * tDP q (r - 1 - K) 0 (r - 1 - K + (s + 1)) (2 * q) b)]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_mul, raney_conv, show 2 * q - b + (b + 1) = 2 * q + 1 by omega]
      · rw [show Icc 0 r = range (r + 1) by
          ext u; simp only [mem_Icc, mem_range]; omega]
        refine sum_congr rfl fun u _ => ?_
        refine sum_bij (fun K _ => R - 1 - K)
          (fun K hK => mem_range.mpr
            (by have := mem_Ico.mp hK; dsimp [R] at *; omega))
          (fun K₁ g1 K₂ g2 h => by
            have := (mem_Ico.mp g1).2; have := (mem_Ico.mp g2).2; omega)
          (fun v hv => ⟨R - 1 - v, mem_Ico.mpr
            (by have := mem_range.mp hv; dsimp [R] at *; omega),
            by have := mem_range.mp hv; dsimp [R] at *; omega⟩)
          fun K hK => by
            have := mem_Ico.mp hK
            rw [show s - (R - 1 - K) = K - r by dsimp [R] at *; omega]
  have hAeq : A = 1 + liftX PowerSeries.X * A ^ (2 * q + 2) := by
    have := congrArg liftX (fussCatalanSeries_eq (2 * q + 2))
    simpa [A, liftX, map_add, map_mul, map_pow] using this
  have hmulA : A * (1 - liftX PowerSeries.X * A ^ (2 * q + 1)) = 1 := by
    rw [mul_sub, mul_one, ← mul_left_comm, ← pow_succ',
      eq_sub_of_add_eq' hAeq.symm, sub_sub_cancel]
  have hfact : (1 - liftX PowerSeries.X * A ^ (2 * q + 1)) * psiPlus q b =
      B * Qnext + PowerSeries.X * A ^ (2 * q - b) * B ^ (2 * q - 1 - b) * phiFull q b := by
    rw [sub_mul, one_mul]; exact sub_eq_of_eq_add (hraw.trans (by ring))
  have hres := congrArg (A * ·) hfact; rw [← mul_assoc, hmulA, one_mul] at hres; rw [hres]
  have hAp : A ^ (2 * q + 1 - b) = A * A ^ (2 * q - b) := by
    rw [show 2 * q + 1 - b = (2 * q - b) + 1 by omega, pow_succ']
  dsimp only [A, B, Qnext] at hAp ⊢; rw [hAp]; ring

private lemma chebyshev_tail_geom {R : Type} [CommRing R] (A B P : R) (S : ℕ → R) (N : ℕ)
    (htop : S (N + 1) = 0) (h0 : S N = P)
    (hrec : ∀ a, 1 ≤ a → a ≤ N → A * B * S (a - 1) = (A + B) * S a - S (a + 1)) :
    ∀ d ≤ N, (A * B) ^ d * S (N - d) = (∑ j ∈ range (d + 1), A ^ j * B ^ (d - j)) * P := by
  have hgstep : ∀ m : ℕ, (∑ j ∈ range (m + 2), A ^ j * B ^ (m + 1 - j)) =
      B * (∑ j ∈ range (m + 1), A ^ j * B ^ (m - j)) + A ^ (m + 1) := fun m => by
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
    refine congrArg (· + A ^ (m + 1)) (sum_congr rfl fun j hj => ?_)
    have := mem_range.mp hj
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    rcases d with _ | (_ | d')
    · simp [h0]
    · rw [pow_one, hrec N (by omega) le_rfl, htop, sub_zero, h0, hgstep 0]; simp; ring
    · have h1 := congrArg ((A * B) ^ (d' + 1) * ·)
        (hrec (N - (d' + 1)) (by omega) (by omega))
      rw [show N - (d' + 1) - 1 = N - (d' + 2) by omega,
        show N - (d' + 1) + 1 = N - d' by omega, ← mul_assoc, ← pow_succ, mul_sub,
        mul_left_comm ((A * B) ^ (d' + 1)), ih (d' + 1) (by omega) (by omega),
        pow_succ' (A * B) d', mul_assoc (A * B), ih d' (by omega) (by omega)] at h1
      rw [h1, hgstep (d' + 1)]; set g1 := ∑ j ∈ range (d' + 2), A ^ j * B ^ (d' + 1 - j)
      have hg1 : g1 = B * (∑ j ∈ range (d' + 1), A ^ j * B ^ (d' - j)) + A ^ (d' + 1) :=
        hgstep d'
      calc (A + B) * (g1 * P) - A * B * ((∑ j ∈ range (d' + 1), A ^ j * B ^ (d' - j)) * P)
          = (B * g1 + A * g1 - A * B * (∑ j ∈ range (d' + 1), A ^ j * B ^ (d' - j))) * P :=
            by ring
        _ = (B * g1 + A ^ (d' + 2)) * P := by
            conv_lhs => arg 1; arg 1; arg 2; rw [hg1]
            rw [pow_succ' A (d' + 1)]; ring

/-- **Theorem 4 (Exact bivariate generating function identity).** For every field `K` and every
integer `q >= 1`, writing `A(X) = fussCatalanSeries (2 * q + 2)` and
`B(Y) = fussCatalanSeries (2 * q)`, the bivariate generating function
`G_q(X, Y) = sum_{r, s >= 0} b_{q(r + s + 1) + r, r + s + 1} X^r Y^s` in `(ℤ⟦X⟧)⟦Y⟧` satisfies
`(Y - X * A(X) * B(Y)) * G_q(X, Y) = B(Y) - A(X)`. -/
theorem generatingFunction_identity (K : Type u) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    (PowerSeries.X - PowerSeries.C PowerSeries.X *
        PowerSeries.C (fussCatalanSeries (2 * q + 2)) *
        PowerSeries.mk (fun s => PowerSeries.C (PowerSeries.coeff s (fussCatalanSeries (2 * q))))) *
      tiltingGF K q =
    PowerSeries.mk (fun s => PowerSeries.C (PowerSeries.coeff s (fussCatalanSeries (2 * q)))) -
      PowerSeries.C (fussCatalanSeries (2 * q + 2)) := by
  have hGF : tiltingGF K q = phiFull q (2 * q) := by
    apply biseries_ext; intro r s; simp only [bicoeff, tiltingGF, phiFull, coeff_mk]
    by_cases hrs : r = 0 ∧ s = 0
    · rw [if_pos hrs, hrs.1, hrs.2, add_zero, tDP, dif_neg (lt_irrefl 0)]; rfl
    · rw [if_neg hrs]
      have hl : 2 ≤ r + s + 1 := by omega
      have hln : r + s + 1 ≤ q * (r + s + 1) + r := by
        have := Nat.mul_le_mul_right (r + s + 1) hq; omega
      have hdiv : (q * (r + s + 1) + r) / (r + s + 1) = q := by
        rw [mul_comm, mul_add_div (by omega), div_eq_of_lt (by omega), add_zero]
      have hmod : (q * (r + s + 1) + r) % (r + s + 1) = r := by
        rw [mul_comm, mul_add_mod, mod_eq_of_lt (by omega)]
      rw [(b_eq_card_gradedNoncrossingTrees K _ _ hl hln).2.2,
        card_gradedNoncrossingTree_eq_treeSet hl, hdiv, hmod,
        show r + s + 1 - 1 = r + s by omega,
        card_tSet q r (r + s) 0 (r + s) (2 * q) 0 le_rfl (Nat.zero_le _)]
  let A := liftX (fussCatalanSeries (2 * q + 2))
  let B := liftY (fussCatalanSeries (2 * q))
  let X := liftX PowerSeries.X
  let Y : PowerSeries (PowerSeries ℤ) := PowerSeries.X
  have hAeq : A = 1 + X * A ^ (2 * q + 2) := by
    have := congrArg liftX (fussCatalanSeries_eq (2 * q + 2))
    simpa [A, X, liftX, map_add, map_mul, map_pow] using this
  have hBeq : B = 1 + Y * B ^ (2 * q) := by
    have := congrArg liftY (fussCatalanSeries_eq (2 * q))
    rwa [liftY_add, liftY_one, liftY_mul, liftY_X, ← liftY_pow] at this
  have hXA : X * A ^ (2 * q + 2) = A - 1 := eq_sub_of_add_eq' hAeq.symm
  have hYB : Y * B ^ (2 * q) = B - 1 := eq_sub_of_add_eq' hBeq.symm
  let S : ℕ → PowerSeries (PowerSeries ℤ) := fun a =>
    ∑ c ∈ Ico a (2 * q), phiFull q c
  have hS_step : ∀ a < 2 * q, S a = phiFull q a + S (a + 1) := fun a ha => by
    dsimp only [S]
    have : Ico a (2 * q) = insert a (Ico (a + 1) (2 * q)) := by
      ext c; simp only [mem_Ico, mem_insert]; omega
    rw [this, sum_insert (by simp)]
  have hS_top : S (2 * q) = 0 := by simp [S]
  have hpsi_closed : ∀ d : ℕ, d < 2 * q → psiPlus q (2 * q - 1 - d) =
        Y * A ^ (d + 2) * B ^ d * S (2 * q - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := psiPlus_eq hq (b := 2 * q - 1) (by omega)
      simp only [show 2 * q - 1 + 1 = 2 * q by omega, ↓reduceIte, mul_zero, zero_add,
        show 2 * q + 1 - (2 * q - 1) = 2 by omega, Nat.sub_self, pow_zero, mul_one] at h
      rw [Nat.sub_zero, h, hS_step (2 * q - 1) (by omega),
        show 2 * q - 1 + 1 = 2 * q by omega, hS_top, add_zero]
      simp [A, B, Y, pow_zero]
    | succ d ih =>
      intro hd
      let b := 2 * q - 1 - (d + 1)
      have hb : b < 2 * q := by omega
      have hbp : b + 1 = 2 * q - 1 - d := by omega
      have h := psiPlus_eq hq (b := b) hb
      change psiPlus q b = A * B * (if b + 1 = 2 * q then 0 else psiPlus q (b + 1)) +
        Y * A ^ (2 * q + 1 - b) * B ^ (2 * q - 1 - b) * phiFull q b at h
      rw [if_neg (by omega), hbp, ih (by omega),
        show 2 * q + 1 - b = d + 3 by omega, show 2 * q - 1 - b = d + 1 by omega] at h
      change psiPlus q b = Y * A ^ (d + 3) * B ^ (d + 1) * S b
      rw [hS_step b hb, hbp, h, show d + 3 = (d + 2) + 1 by omega, pow_succ, pow_succ]
      ring
  have hgod : ∀ a < 2 * q, phiFull q a = A * B * (if a = 0 then 1 else phiFull q (a - 1)) +
        (A - 1) * (B - 1) * S a := fun a ha => by
    have h1 := phiPlus_eq hq ha
    change phiPlus q a = A * B * (if a = 0 then 0 else phiPlus q (a - 1)) +
      A ^ (a + 1) * (B - 1) + X * A ^ (a + 1) * B ^ (a + 1) * psiPlus q a at h1
    have hpsi : psiPlus q a = Y * A ^ (2 * q + 1 - a) * B ^ (2 * q - 1 - a) * S a := by
      have := hpsi_closed (2 * q - 1 - a) (by omega)
      simpa [show 2 * q - 1 - (2 * q - 1 - a) = a by omega,
        show 2 * q - 1 - a + 2 = 2 * q + 1 - a by omega] using this
    have hprod : X * A ^ (a + 1) * B ^ (a + 1) * psiPlus q a =
        (A - 1) * (B - 1) * S a := by
      rw [hpsi]
      calc X * A ^ (a + 1) * B ^ (a + 1) *
              (Y * A ^ (2 * q + 1 - a) * B ^ (2 * q - 1 - a) * S a)
          = (X * (A ^ (a + 1) * A ^ (2 * q + 1 - a))) *
              (Y * (B ^ (a + 1) * B ^ (2 * q - 1 - a))) * S a := by ring
        _ = (A - 1) * (B - 1) * S a := by
            rw [← pow_add, ← pow_add, show a + 1 + (2 * q + 1 - a) = 2 * q + 2 by omega,
              show a + 1 + (2 * q - 1 - a) = 2 * q by omega, hXA, hYB]
    rw [hprod] at h1
    rcases a with _ | a'
    · simp only [↓reduceIte, mul_zero, zero_add, pow_one, mul_one] at h1 ⊢
      rw [phiFull_eq (Nat.zero_le _), pow_one, h1]; ring
    · simp only [add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢
      have hf1 := phiFull_eq (q := q) (a := a' + 1) (by omega)
      have hf0 := phiFull_eq (q := q) (a := a') (by omega)
      change phiFull q (a' + 1) = A ^ (a' + 2) + phiPlus q (a' + 1) at hf1
      change phiFull q a' = A ^ (a' + 1) + phiPlus q a' at hf0
      rw [hf1, hf0, h1, show a' + 2 = (a' + 1) + 1 by omega, pow_succ]; ring
  let geom : ℕ → PowerSeries (PowerSeries ℤ) := fun d =>
    ∑ j ∈ range (d + 1), A ^ j * B ^ (d - j)
  have hgeom_sub : ∀ d : ℕ, (A - B) * geom d = A ^ (d + 1) - B ^ (d + 1) := fun d => by
    induction d with
    | zero => simp [geom]
    | succ d ih =>
      have hrec : geom (d + 1) = B * geom d + A ^ (d + 1) := by
        dsimp only [geom]; rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]; congr 1
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [show d + 1 - j = (d - j) + 1 by omega, pow_succ]; ring
      rw [hrec, mul_add, ← mul_left_comm, ih, pow_succ' A (d + 1), pow_succ' B (d + 1)]; ring
  have hS_rec : ∀ a : ℕ, 1 ≤ a → a < 2 * q →
      A * B * S (a - 1) = (A + B) * S a - S (a + 1) := fun a ha1 ha2 => by
    have hg := hgod a ha2
    rw [if_neg (by omega), show phiFull q a = S a - S (a + 1) by
        rw [hS_step a ha2]; ring,
      show phiFull q (a - 1) = S (a - 1) - S a by
        rw [hS_step (a - 1) (by omega), show a - 1 + 1 = a by omega]; ring] at hg
    exact eq_of_sub_eq_zero (by
      calc A * B * S (a - 1) - ((A + B) * S a - S (a + 1))
          = -((S a - S (a + 1)) - (A * B * (S (a - 1) - S a) + (A - 1) * (B - 1) * S a)) := by
              ring
        _ = 0 := by rw [hg, sub_self, neg_zero])
  have hS_geom : ∀ d < 2 * q, (A * B) ^ d * S (2 * q - 1 - d) = geom d * phiFull q (2 * q - 1) :=
    fun d hd => chebyshev_tail_geom A B (phiFull q (2 * q - 1)) S (2 * q - 1)
      (by rw [show 2 * q - 1 + 1 = 2 * q by omega, hS_top])
      (by rw [hS_step (2 * q - 1) (by omega), show 2 * q - 1 + 1 = 2 * q by omega,
        hS_top, add_zero])
      (fun a ha1 ha2 => hS_rec a ha1 (by omega)) d (by omega)
  have hg0 := hgod 0 (by omega)
  simp only [↓reduceIte, mul_one] at hg0
  have h01 : phiFull q 0 = S 0 - S 1 := by rw [hS_step 0 (by omega)]; ring
  rw [h01] at hg0
  have hS0 : (A * B) ^ (2 * q - 1) * S 0 = geom (2 * q - 1) * phiFull q (2 * q - 1) := by
    simpa [Nat.sub_self] using hS_geom (2 * q - 1) (by omega)
  have hS1 : (A * B) ^ (2 * q - 1) * S 1 =
      (if 2 * q = 2 then A * B * phiFull q (2 * q - 1)
       else A * B * geom (2 * q - 2) * phiFull q (2 * q - 1)) := by
    by_cases hq1 : q = 1
    · subst hq1; simp [hS_step 1 (by omega), hS_top]
    · have h1e : 2 * q - 1 - (2 * q - 2) = 1 := by omega
      rw [if_neg (by omega), show 2 * q - 1 = (2 * q - 2) + 1 by omega, pow_succ',
        mul_assoc (A * B)]
      conv_lhs => arg 2; arg 2; rw [← h1e]
      rw [hS_geom (2 * q - 2) (by omega), ← mul_assoc (A * B) (geom (2 * q - 2)),
        show 2 * q - 2 + 1 = 2 * q - 1 by omega]
  have hS1_unif : (A - B) * ((A * B) ^ (2 * q - 1) * S 1) =
      A * B * (A ^ (2 * q - 1) - B ^ (2 * q - 1)) * phiFull q (2 * q - 1) := by
    rw [hS1]
    split_ifs with h2
    · rw [show 2 * q - 1 = 1 by omega, pow_one, pow_one]; ring
    · calc (A - B) * (A * B * geom (2 * q - 2) * phiFull q (2 * q - 1))
          = A * B * ((A - B) * geom (2 * q - 2)) * phiFull q (2 * q - 1) := by ring
        _ = _ := by rw [hgeom_sub, show 2 * q - 2 + 1 = 2 * q - 1 by omega]
  have hS0_unif : (A - B) * ((A * B) ^ (2 * q - 1) * S 0) =
      (A ^ (2 * q) - B ^ (2 * q)) * phiFull q (2 * q - 1) := by
    calc (A - B) * ((A * B) ^ (2 * q - 1) * S 0)
        = ((A - B) * geom (2 * q - 1)) * phiFull q (2 * q - 1) := by rw [hS0, mul_assoc]
      _ = _ := by rw [hgeom_sub, show 2 * q - 1 + 1 = 2 * q by omega]
  have hmaster : (A ^ (2 * q) * B ^ (2 * q)) * ((Y - X * A * B) * (A * phiFull q (2 * q - 1))) =
      (A ^ (2 * q) * B ^ (2 * q)) * (B - A) := by
    have heq0 := congrArg (fun Z => (A - B) * ((A * B) ^ (2 * q - 1) * Z)) hg0
    rw [mul_sub, mul_sub, hS0_unif, hS1_unif, mul_add, mul_add,
      show (A - B) * ((A * B) ^ (2 * q - 1) * ((A - 1) * (B - 1) * S 0)) =
        (A - 1) * (B - 1) * ((A - B) * ((A * B) ^ (2 * q - 1) * S 0)) by ring,
      hS0_unif, mul_pow,
      show A ^ (2 * q - 1) * B ^ (2 * q - 1) * (A * B) = A ^ (2 * q) * B ^ (2 * q) by
        conv_rhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ, pow_succ]
        ring] at heq0
    have hcoeff :
        (A ^ (2 * q) - B ^ (2 * q)) - A * B * (A ^ (2 * q - 1) - B ^ (2 * q - 1)) -
          (A - 1) * (B - 1) * (A ^ (2 * q) - B ^ (2 * q)) =
        B ^ (2 * q + 1) * (A - 1) - A ^ (2 * q + 1) * (B - 1) := by
      have hA2 : A ^ (2 * q) = A ^ (2 * q - 1) * A := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ]
      have hB2 : B ^ (2 * q) = B ^ (2 * q - 1) * B := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ]
      rw [pow_succ A (2 * q), pow_succ B (2 * q), hA2, hB2]; ring
    have heq1 : (B ^ (2 * q + 1) * (A - 1) - A ^ (2 * q + 1) * (B - 1)) *
        phiFull q (2 * q - 1) = (A - B) * (A ^ (2 * q) * B ^ (2 * q)) := by
      rw [← hcoeff]
      exact eq_of_sub_eq_zero (by
        calc ((A ^ (2 * q) - B ^ (2 * q)) - A * B * (A ^ (2 * q - 1) - B ^ (2 * q - 1)) -
                (A - 1) * (B - 1) * (A ^ (2 * q) - B ^ (2 * q))) * phiFull q (2 * q - 1) -
              (A - B) * (A ^ (2 * q) * B ^ (2 * q))
            = ((A ^ (2 * q) - B ^ (2 * q)) * phiFull q (2 * q - 1) -
                A * B * (A ^ (2 * q - 1) - B ^ (2 * q - 1)) * phiFull q (2 * q - 1)) -
              ((A - B) * (A ^ (2 * q) * B ^ (2 * q)) +
                (A - 1) * (B - 1) * ((A ^ (2 * q) - B ^ (2 * q)) * phiFull q (2 * q - 1))) := by
              ring
          _ = 0 := sub_eq_zero.mpr heq0)
    rw [← hYB, ← hXA, pow_succ A (2 * q), show A ^ (2 * q + 2) = A ^ (2 * q) * A * A by
        rw [show 2 * q + 2 = (2 * q + 1) + 1 from rfl, pow_succ, pow_succ],
      pow_succ B (2 * q)] at heq1
    exact eq_of_sub_eq_zero (by
      calc A ^ (2 * q) * B ^ (2 * q) * ((Y - X * A * B) * (A * phiFull q (2 * q - 1))) -
            A ^ (2 * q) * B ^ (2 * q) * (B - A)
          = -((B ^ (2 * q) * B * (X * (A ^ (2 * q) * A * A)) -
                A ^ (2 * q) * A * (Y * B ^ (2 * q))) * phiFull q (2 * q - 1) -
              (A - B) * (A ^ (2 * q) * B ^ (2 * q))) := by ring
        _ = 0 := by rw [sub_eq_zero.mpr heq1, neg_zero])
  have hu : IsUnit (A ^ (2 * q) * B ^ (2 * q)) :=
    ((isUnit_liftX_fuss (2 * q + 2)).pow (2 * q)).mul
      ((isUnit_liftY_fuss (2 * q)).pow (2 * q))
  have hfin : (Y - X * A * B) * phiFull q (2 * q) = B - A := by
    rw [phiFull_top_eq hq]; exact hu.mul_left_cancel hmaster
  rw [hGF]; exact hfin

/-! ### Section 7: Exact closed form, quasi-polynomiality, Fuss-Catalan families, and explicit
sequences (including both OEIS conjectures of Mare) -/

private noncomputable def raneyGF (q : ℕ) : PowerSeries (PowerSeries ℤ) :=
  mk fun s =>
    mk fun r =>
      ∑ k ∈ range (r + 1), ((raney (2 * q + 2) k (r - k) * raney (2 * q) (k + 1) (s + 1 + k) : ℤ) -
         (raney (2 * q + 2) (k + 1) (r - k) * raney (2 * q) k (s + 1 + k) : ℤ))

private lemma bicoeff_Y_mul (F : PowerSeries (PowerSeries ℤ)) (r s : ℕ) :
    bicoeff r s (PowerSeries.X * F) = if s = 0 then 0 else bicoeff r (s - 1) F := by
  rcases s with _ | s <;> simp [bicoeff]

private lemma bicoeff_CX_mul (F : PowerSeries (PowerSeries ℤ)) (r s : ℕ) :
    bicoeff r s (PowerSeries.C PowerSeries.X * F) =
      if r = 0 then 0 else bicoeff (r - 1) s F := by
  rcases r with _ | r <;> simp [bicoeff, coeff_C_mul]

private lemma raneyGF_identity (q : ℕ) :
    (PowerSeries.X - PowerSeries.C PowerSeries.X * liftX (fussCatalanSeries (2 * q + 2)) *
        liftY (fussCatalanSeries (2 * q))) * raneyGF q =
      liftY (fussCatalanSeries (2 * q)) - liftX (fussCatalanSeries (2 * q + 2)) := by
  apply biseries_ext; intro r s
  have hsub : ∀ U V : PowerSeries (PowerSeries ℤ),
      bicoeff r s (U - V) = bicoeff r s U - bicoeff r s V := fun _ _ => by simp [bicoeff, map_sub]
  rw [sub_mul, hsub, hsub,
    show PowerSeries.C PowerSeries.X * liftX (fussCatalanSeries (2 * q + 2)) *
        liftY (fussCatalanSeries (2 * q)) * raneyGF q =
      PowerSeries.C PowerSeries.X * (liftX (fussCatalanSeries (2 * q + 2)) *
          (liftY (fussCatalanSeries (2 * q)) * raneyGF q)) by simp only [mul_assoc]]
  rw [bicoeff_Y_mul, bicoeff_CX_mul]
  rcases r with _ | r'
  · simp only [↓reduceIte, sub_zero]
    rcases s with _ | s'
    · simp [bicoeff, liftX, liftY, fussCatalanSeries, raney_zR]
    · simp [bicoeff, raneyGF, liftX, liftY, fussCatalanSeries,
        PowerSeries.coeff_zero_eq_constantCoeff, raney_zR, raney_zM]
  · simp only [succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hprod : bicoeff r' s
        (liftX (fussCatalanSeries (2 * q + 2)) * (liftY (fussCatalanSeries (2 * q)) * raneyGF q)) =
        ∑ k ∈ range (r' + 1),
          ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 2) (s + 1 + k) : ℤ) -
           (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) (k + 1) (s + 1 + k) : ℤ)) := by
      rw [bicoeff_mul_liftX]
      simp_rw [bicoeff_mul_liftY]
      simp only [fussCatalanSeries, bicoeff, raneyGF, coeff_mk]
      have hswap_vk : ∀ m : ℕ, (∑ v ∈ range (s + 1), (raney (2 * q) 1 v : ℤ) * ∑ k ∈ range (m + 1),
              ((raney (2 * q + 2) k (m - k) * raney (2 * q) (k + 1) (s - v + 1 + k) : ℤ) -
               (raney (2 * q + 2) (k + 1) (m - k) * raney (2 * q) k (s - v + 1 + k) : ℤ))) =
          ∑ k ∈ range (m + 1), ((raney (2 * q + 2) k (m - k) : ℤ) * (∑ v ∈ range (s + 1),
                (raney (2 * q) 1 v * raney (2 * q) (k + 1) (s - v + 1 + k) : ℤ)) -
             (raney (2 * q + 2) (k + 1) (m - k) : ℤ) * (∑ v ∈ range (s + 1),
                (raney (2 * q) 1 v * raney (2 * q) k (s - v + 1 + k) : ℤ))) := fun m => by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
      have hV : ∀ k : ℕ, (fun d => ∑ v ∈ range (s + 1),
            (raney (2 * q) 1 v * raney (2 * q) d (s - v + 1 + k) : ℤ)) =
          fun d => (raney (2 * q) (d + 1) (s + 1 + k) : ℤ) -
            ∑ j ∈ range (k + 1),
              (raney (2 * q) 1 (s + 1 + j) * raney (2 * q) d (k - j) : ℤ) := fun k => by
        funext d
        have hc : (∑ v ∈ range ((s + 1) + (k + 1)),
            (raney (2 * q) 1 v * raney (2 * q) d (s + 1 + k - v) : ℤ)) =
            (raney (2 * q) (1 + d) (s + 1 + k) : ℤ) := by
          rw [show (s + 1) + (k + 1) = (s + 1 + k) + 1 by omega]
          exact_mod_cast raney_conv (2 * q) (s + 1 + k) 1 d
        rw [sum_range_add, add_comm 1 d] at hc
        have h1 : (∑ v ∈ range (s + 1),
            (raney (2 * q) 1 v * raney (2 * q) d (s - v + 1 + k) : ℤ)) =
            ∑ v ∈ range (s + 1), (raney (2 * q) 1 v * raney (2 * q) d (s + 1 + k - v) : ℤ) :=
          sum_congr rfl fun v hv => by
            have := mem_range.mp hv
            rw [show s - v + 1 + k = s + 1 + k - v by omega]
        have h2 : (∑ j ∈ range (k + 1),
            (raney (2 * q) 1 (s + 1 + j) * raney (2 * q) d (s + 1 + k - (s + 1 + j)) : ℤ)) =
            ∑ j ∈ range (k + 1), (raney (2 * q) 1 (s + 1 + j) * raney (2 * q) d (k - j) : ℤ) :=
          sum_congr rfl fun j _ => by
            rw [show s + 1 + k - (s + 1 + j) = k - j by omega]
        rw [h1, ← hc, h2]; ring
      let gY (k : ℕ) (d : ℕ) : ℤ :=
        ∑ v ∈ range (s + 1), (raney (2 * q) 1 v * raney (2 * q) d (s - v + 1 + k) : ℤ)
      have hstep1 :
          (∑ u ∈ range (r' + 1), ∑ v ∈ range (s + 1), (raney (2 * q + 2) 1 u : ℤ) *
              ((raney (2 * q) 1 v : ℤ) * ∑ k ∈ range (r' - u + 1),
                  ((raney (2 * q + 2) k (r' - u - k) * raney (2 * q) (k + 1) (s - v + 1 + k) : ℤ) -
                   (raney (2 * q + 2) (k + 1) (r' - u - k) *
                      raney (2 * q) k (s - v + 1 + k) : ℤ)))) =
          ∑ k ∈ range (r' + 1), ((raney (2 * q + 2) (k + 1) (r' - k) : ℤ) * gY k (k + 1) -
             (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) * gY k k) := by
        have htri : ∀ f : ℕ → ℕ → ℤ, (∑ u ∈ range (r' + 1), ∑ k ∈ range (r' - u + 1), f u k) =
            ∑ k ∈ range (r' + 1), ∑ u ∈ range (r' - k + 1), f u k := fun f => by
          rw [sum_sigma', sum_sigma']
          refine sum_bij (fun p _ => ⟨p.2, p.1⟩) (fun p hp => ?_)
            (fun p₁ _ p₂ _ h => by
              cases p₁; cases p₂; cases h; rfl)
            (fun p hp => ⟨⟨p.2, p.1⟩, ?_, rfl⟩) (fun _ _ => rfl)
          · simp only [mem_sigma, mem_range] at hp ⊢; omega
          · simp only [mem_sigma, mem_range] at hp ⊢; omega
        calc _ = ∑ u ∈ range (r' + 1), (raney (2 * q + 2) 1 u : ℤ) *
                ∑ k ∈ range (r' - u + 1), ((raney (2 * q + 2) k (r' - u - k) : ℤ) * gY k (k + 1) -
                   (raney (2 * q + 2) (k + 1) (r' - u - k) : ℤ) * gY k k) :=
              sum_congr rfl fun u _ => by
                rw [← mul_sum, hswap_vk (r' - u)]
          _ = ∑ k ∈ range (r' + 1), ∑ u ∈ range (r' - k + 1), (raney (2 * q + 2) 1 u : ℤ) *
                  ((raney (2 * q + 2) k (r' - u - k) : ℤ) * gY k (k + 1) -
                   (raney (2 * q + 2) (k + 1) (r' - u - k) : ℤ) * gY k k) := by
              simp_rw [mul_sum]; exact htri _
          _ = _ := sum_congr rfl fun k _ => by
              have hu : ∀ d : ℕ, (∑ u ∈ range (r' - k + 1),
                    (raney (2 * q + 2) 1 u * raney (2 * q + 2) d (r' - u - k) : ℤ)) =
                  (raney (2 * q + 2) (d + 1) (r' - k) : ℤ) := fun d => by
                rw [add_comm d 1]
                refine (sum_congr rfl fun u _ => by
                  rw [show r' - u - k = r' - k - u by omega]).trans ?_
                exact_mod_cast raney_conv (2 * q + 2) (r' - k) 1 d
              have hsp : (∑ u ∈ range (r' - k + 1), (raney (2 * q + 2) 1 u : ℤ) *
                    ((raney (2 * q + 2) k (r' - u - k) : ℤ) * gY k (k + 1) -
                     (raney (2 * q + 2) (k + 1) (r' - u - k) : ℤ) * gY k k)) =
                  (∑ u ∈ range (r' - k + 1),
                    (raney (2 * q + 2) 1 u * raney (2 * q + 2) k (r' - u - k) : ℤ)) * gY k (k + 1) -
                  (∑ u ∈ range (r' - k + 1),
                    (raney (2 * q + 2) 1 u * raney (2 * q + 2) (k + 1) (r' - u - k) : ℤ)) *
                    gY k k := by
                rw [sum_mul, sum_mul, ← sum_sub_distrib]
                exact sum_congr rfl fun _ _ => by ring
              rw [hsp, hu k, hu (k + 1)]
      rw [sum_congr rfl fun u _ => mul_sum .., hstep1]
      have hexp : ∀ k ∈ range (r' + 1), (raney (2 * q + 2) (k + 1) (r' - k) : ℤ) * gY k (k + 1) -
            (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) * gY k k =
          ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 2) (s + 1 + k) : ℤ) -
           (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) (k + 1) (s + 1 + k) : ℤ)) -
          ∑ j ∈ range (k + 1), (raney (2 * q) 1 (s + 1 + j) : ℤ) *
            ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 1) (k - j) : ℤ) -
             (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) k (k - j) : ℤ)) := fun k _ => by
        dsimp only [gY]
        rw [congrFun (hV k) (k + 1), congrFun (hV k) k, mul_sub, mul_sub, mul_sum, mul_sum]
        have hs2 :
            (∑ j ∈ range (k + 1), (raney (2 * q + 2) (k + 1) (r' - k) : ℤ) *
              (raney (2 * q) 1 (s + 1 + j) * raney (2 * q) (k + 1) (k - j) : ℤ)) -
            (∑ j ∈ range (k + 1), (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) *
              (raney (2 * q) 1 (s + 1 + j) * raney (2 * q) k (k - j) : ℤ)) =
            ∑ j ∈ range (k + 1), (raney (2 * q) 1 (s + 1 + j) : ℤ) *
              ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 1) (k - j) : ℤ) -
               (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) k (k - j) : ℤ)) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        rw [← hs2]; ring
      rw [sum_congr rfl hexp, sum_sub_distrib]
      suffices hbdry :
          (∑ k ∈ range (r' + 1), ∑ j ∈ range (k + 1), (raney (2 * q) 1 (s + 1 + j) : ℤ) *
              ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 1) (k - j) : ℤ) -
               (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) k (k - j) : ℤ))) = 0 by
        rw [hbdry, sub_zero]
      have hreindex :
          (∑ k ∈ range (r' + 1), ∑ j ∈ range (k + 1), (raney (2 * q) 1 (s + 1 + j) : ℤ) *
              ((raney (2 * q + 2) (k + 1) (r' - k) * raney (2 * q) (k + 1) (k - j) : ℤ) -
               (raney (2 * q + 2) (k + 2) (r' - k) * raney (2 * q) k (k - j) : ℤ))) =
          ∑ j ∈ range (r' + 1), (raney (2 * q) 1 (s + 1 + j) : ℤ) * ∑ w ∈ range (r' - j + 1),
              ((raney (2 * q + 2) (j + 1 + w) (r' - j - w) * raney (2 * q) (j + 1 + w) w : ℤ) -
               (raney (2 * q + 2) (j + 1 + 1 + w) (r' - j - w) * raney (2 * q) (j + w) w : ℤ)) := by
        simp_rw [mul_sum]
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun p hp => ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩)
          (fun p hp => ?_)
        · simp only [mem_sigma, mem_range] at hp ⊢; omega
        · simp only [mem_sigma, mem_range] at hp₁ hp₂
          have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
          have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact Sigma.ext (by omega) (by simp [h1])
        · simp only [mem_sigma, mem_range] at hp ⊢; omega
        · exact Sigma.ext rfl (by dsimp; simp)
        · simp only [mem_sigma, mem_range] at hp
          rw [show p.2 + 1 + (p.1 - p.2) = p.1 + 1 by omega,
            show p.2 + 1 + 1 + (p.1 - p.2) = p.1 + 2 by omega,
            show p.2 + (p.1 - p.2) = p.1 by omega,
            show r' - p.2 - (p.1 - p.2) = r' - p.1 by omega]
      rw [hreindex]
      refine sum_eq_zero fun j _ => ?_
      have hsh :
          (∑ w ∈ range (r' - j + 1),
            (raney (2 * q + 2) (j + 1 + 1 + w) (r' - j - w) * raney (2 * q) (j + w) w : ℤ)) =
          ∑ w ∈ range (r' - j + 1),
            (raney (2 * q + 2) (j + 1 + w) (r' - j - w) * raney (2 * q) (j + 1 + w) w : ℤ) := by
        exact_mod_cast raney_diag_conv_shift (2 * q) (r' - j) (j + 1) j
      rw [sum_sub_distrib, hsh, sub_self, mul_zero]
    rw [hprod]
    rcases s with _ | s'
    · simp only [↓reduceIte, zero_sub, bicoeff, liftY, liftX, fussCatalanSeries,
        coeff_mk, coeff_C, if_neg (succ_ne_zero r')]
      have h0 :
          (∑ k ∈ range (r' + 2),
            (raney (2 * q + 2) (k + 1) (r' + 1 - k) * raney (2 * q) k k : ℤ)) =
          ∑ k ∈ range (r' + 2),
            (raney (2 * q + 2) k (r' + 1 - k) * raney (2 * q) (k + 1) k : ℤ) := by
        have h00 := congrArg (Nat.cast : ℕ → ℤ) (raney_diag_conv_shift (2 * q) (r' + 1) 0 0)
        simp only [zero_add, Nat.cast_sum, Nat.cast_mul] at h00
        exact (sum_congr rfl fun k _ => by rw [add_comm k 1]).trans
          (h00.trans (sum_congr rfl fun k _ => by rw [add_comm 1 k]))
      have hdiff :
          (∑ k ∈ range (r' + 2),
            ((raney (2 * q + 2) k (r' + 1 - k) * raney (2 * q) (k + 1) k : ℤ) -
             (raney (2 * q + 2) (k + 1) (r' + 1 - k) * raney (2 * q) k k : ℤ))) = 0 := by
        rw [sum_sub_distrib, h0, sub_self]
      rw [sum_range_succ'] at hdiff
      simp only [raney_zM, raney_zR, Nat.sub_zero, Nat.cast_zero, Nat.cast_one,
        mul_one, zero_sub] at hdiff ⊢
      have hsc : (∑ k ∈ range (r' + 1), ((raney (2 * q + 2) (k + 1) (r' + 1 - (k + 1)) : ℤ) *
              (raney (2 * q) (k + 1 + 1) (k + 1) : ℤ) -
             (raney (2 * q + 2) (k + 1 + 1) (r' + 1 - (k + 1)) : ℤ) *
              (raney (2 * q) (k + 1) (k + 1) : ℤ))) =
          ∑ k ∈ range (r' + 1), ((raney (2 * q + 2) (k + 1) (r' - k) : ℤ) *
              (raney (2 * q) (k + 2) (0 + 1 + k) : ℤ) -
             (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) * (raney (2 * q) (k + 1) (0 + 1 + k) : ℤ)) :=
        sum_congr rfl fun k _ => by
          rw [show r' + 1 - (k + 1) = r' - k by omega, show 0 + 1 + k = k + 1 by omega]
      rw [hsc] at hdiff
      exact eq_of_sub_eq_zero (by
        calc -(∑ k ∈ range (r' + 1),
                ((raney (2 * q + 2) (k + 1) (r' - k) : ℤ) *
                  (raney (2 * q) (k + 2) (0 + 1 + k) : ℤ) -
                 (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) *
                  (raney (2 * q) (k + 1) (0 + 1 + k) : ℤ))) -
              (-(raney (2 * q + 2) 1 (r' + 1) : ℤ))
            = -((∑ k ∈ range (r' + 1), ((raney (2 * q + 2) (k + 1) (r' - k) : ℤ) *
                  (raney (2 * q) (k + 2) (0 + 1 + k) : ℤ) -
                 (raney (2 * q + 2) (k + 2) (r' - k) : ℤ) *
                  (raney (2 * q) (k + 1) (0 + 1 + k) : ℤ))) +
              (-(raney (2 * q + 2) 1 (r' + 1) : ℤ))) := by abel
          _ = 0 := by rw [hdiff, neg_zero])
    · have hlhs : bicoeff (r' + 1) (s' + 1) (liftY (fussCatalanSeries (2 * q))) -
          bicoeff (r' + 1) (s' + 1) (liftX (fussCatalanSeries (2 * q + 2))) = 0 := by
        simp only [bicoeff, liftY, liftX, coeff_mk]
        rw [coeff_C, if_neg (succ_ne_zero r'),
          coeff_C, if_neg (succ_ne_zero s'), map_zero, sub_self]
      rw [if_neg (succ_ne_zero s'), Nat.add_sub_cancel, hlhs]
      simp only [bicoeff, raneyGF, coeff_mk]; rw [sum_range_succ']
      simp only [Nat.sub_zero, raney_zM, Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero]
      refine sub_eq_zero.mpr (sum_congr rfl fun k _ => ?_)
      rw [show r' + 1 - (k + 1) = r' - k by omega, show s' + 1 + (k + 1) = s' + 1 + 1 + k by omega]

private lemma cancel_bivariate_kernel (U F G : PowerSeries (PowerSeries ℤ))
    (h : (PowerSeries.X - PowerSeries.C PowerSeries.X * U) * F =
         (PowerSeries.X - PowerSeries.C PowerSeries.X * U) * G) :
    F = G := by
  suffices hD : ∀ D : PowerSeries (PowerSeries ℤ),
      (PowerSeries.X - PowerSeries.C PowerSeries.X * U) * D = 0 →
      ∀ r s : ℕ, bicoeff r s D = 0 from
    biseries_ext fun r s => sub_eq_zero.mp (hD (F - G) (by rw [mul_sub, h, sub_self]) r s)
  intro D hD r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s
    have hsub : bicoeff r (s + 1) (PowerSeries.X * D) -
        bicoeff r (s + 1) (PowerSeries.C PowerSeries.X * (U * D)) = 0 := by
      have hc : bicoeff r (s + 1) ((PowerSeries.X - PowerSeries.C PowerSeries.X * U) * D) = 0 := by
        rw [hD]; rfl
      rw [sub_mul, mul_assoc] at hc; simpa only [bicoeff, map_sub] using hc
    rw [bicoeff_Y_mul, bicoeff_CX_mul] at hsub
    rcases r with _ | r'
    · simpa using hsub
    · simp only [succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hsub
      have hUD : bicoeff r' (s + 1) (U * D) = 0 := by
        simp only [bicoeff, coeff_mul, map_sum]
        refine sum_eq_zero fun p _ => sum_eq_zero fun w hw => ?_
        have hwlt : w.2 < r' + 1 := by have := mem_antidiagonal.mp hw; omega
        have hz : (coeff w.2) ((coeff p.2) D) = 0 := ih w.2 hwlt p.2; rw [hz, mul_zero]
      rwa [hUD, sub_zero] at hsub

private lemma tiltingGF_eq_raneyGF (K : Type u) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    tiltingGF K q = raneyGF q := by
  have h1 := generatingFunction_identity K q hq; have h2 := raneyGF_identity q
  change (PowerSeries.X - PowerSeries.C PowerSeries.X * liftX (fussCatalanSeries (2 * q + 2)) *
      liftY (fussCatalanSeries (2 * q))) * tiltingGF K q =
    liftY (fussCatalanSeries (2 * q)) - liftX (fussCatalanSeries (2 * q + 2)) at h1
  have heq := h1.trans h2.symm; simp only [mul_assoc] at heq
  exact cancel_bivariate_kernel _ _ _ heq

/-- **Theorem 5 (Complete exact Raney-number formula for `b_{n, l}`, resolving MathOverflow
280307).** For every field `K` and all integers `2 <= l <= n`, writing `q = n / l >= 1` and
`r = n % l in {0, ..., l - 1}`, the number `b_{n, l}` of isomorphism classes of basic generalised
tilting modules over the homogeneous linear Nakayama algebra `B_{n, l} = A_n / J^l` is
`sum_{k = 0}^r (R_{2q + 2}(k, r - k) R_{2q}(k + 1, l - r + k) -
R_{2q + 2}(k + 1, r - k) R_{2q}(k, l - r + k))`. -/
theorem mathoverflow_280307 (K : Type u) [Field K] (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    (b K n l : ℤ) =
      ∑ k ∈ Finset.range (n % l + 1),
        ((raney (2 * (n / l) + 2) k (n % l - k) *
            raney (2 * (n / l)) (k + 1) (l - n % l + k) : ℤ) -
         (raney (2 * (n / l) + 2) (k + 1) (n % l - k) *
            raney (2 * (n / l)) k (l - n % l + k) : ℤ)) := by
  have hq : 1 ≤ n / l := Nat.div_pos hln (by omega)
  have hr : n % l < l := Nat.mod_lt n (by omega)
  have hc := congrArg (bicoeff (n % l) (l - 1 - n % l)) (tiltingGF_eq_raneyGF K hq)
  simp only [bicoeff, tiltingGF, raneyGF, coeff_mk] at hc
  rw [if_neg (by omega), show n % l + (l - 1 - n % l) + 1 = l by omega,
    show n / l * l + n % l = n by rw [mul_comm]; exact Nat.div_add_mod n l] at hc
  refine hc.trans (sum_congr rfl fun k _ => ?_)
  rw [show l - 1 - n % l + 1 + k = l - n % l + k by omega]

/-! #### Theorem 6: Period-`l` polynomiality of `q |-> b_{q * l + r, l}` -/

private noncomputable def polyRaney (a c m k : ℕ) : Polynomial ℚ :=
  if k = 0 then 1
  else
    Polynomial.C ((m : ℚ) * ((Nat.factorial k : ℚ))⁻¹) * ∏ j ∈ range (k - 1),
        (Polynomial.C ((a * k : ℕ) : ℚ) * Polynomial.X +
          Polynomial.C (((c * k + m : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)))

private lemma polyRaney_eval (a c m k q : ℕ) :
    (polyRaney a c m k).eval (q : ℚ) = (raney (a * q + c) m k : ℚ) := by
  rcases k with _ | k'
  · simp [polyRaney, raney]
  · simp only [polyRaney, succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    let p := a * q + c
    let N := p * (k' + 1) + m
    have hfac_ne : (Nat.factorial (k' + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hN : N = 0
    · have hm0 : m = 0 := by dsimp [N] at hN; omega
      simp [hm0, raney_zM]
    · have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hdesc : (Nat.factorial (k' + 1) : ℚ) * (choose N (k' + 1) : ℚ) =
          (N : ℚ) * ∏ j ∈ range k', ((N : ℚ) - ((j + 1 : ℕ) : ℚ)) := by
        have hd : ∀ (M t : ℕ),
            (Nat.descFactorial M t : ℚ) = ∏ j ∈ range t, ((M : ℚ) - (j : ℚ)) := by
          intro M t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.descFactorial_succ, prod_range_succ, ← iht, mul_comm]
            by_cases hlt : M < t
            · rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), mul_zero,
                Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
            · rw [Nat.cast_mul, Nat.cast_sub (le_of_not_gt hlt)]
        have h1 : ((Nat.factorial (k' + 1) : ℚ) * (choose N (k' + 1) : ℚ)) =
            (Nat.descFactorial N (k' + 1) : ℚ) := by
          exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N (k' + 1)).symm
        rw [h1, hd N (k' + 1), prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, mul_comm (N : ℚ)]
      have hprod_eq :
          (∏ j ∈ range k', (((a * (k' + 1) : ℕ) : ℚ) * (q : ℚ) +
              (((c * (k' + 1) + m : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)))) =
          ∏ j ∈ range k', ((N : ℚ) - ((j + 1 : ℕ) : ℚ)) :=
        prod_congr rfl fun j _ => by dsimp [N, p]; push_cast; ring
      have hrm : (N : ℚ) * (raney p m (k' + 1) : ℚ) = (m : ℚ) * (choose N (k' + 1) : ℚ) := by
        exact_mod_cast raney_mul_eq p m (k' + 1)
      rw [hprod_eq]; apply mul_left_cancel₀ hN_ne; apply mul_left_cancel₀ hfac_ne
      calc (Nat.factorial (k' + 1) : ℚ) * ((N : ℚ) *
              ((m : ℚ) * (Nat.factorial (k' + 1) : ℚ)⁻¹ *
                ∏ j ∈ range k', ((N : ℚ) - ((j + 1 : ℕ) : ℚ))))
          = (m : ℚ) * ((Nat.factorial (k' + 1) : ℚ) * (Nat.factorial (k' + 1) : ℚ)⁻¹) *
              ((N : ℚ) * ∏ j ∈ range k', ((N : ℚ) - ((j + 1 : ℕ) : ℚ))) := by ring
        _ = (m : ℚ) * ((Nat.factorial (k' + 1) : ℚ) * (choose N (k' + 1) : ℚ)) := by
            rw [mul_inv_cancel₀ hfac_ne, mul_one, hdesc]
        _ = (Nat.factorial (k' + 1) : ℚ) * ((m : ℚ) * (choose N (k' + 1) : ℚ)) := by ring
        _ = (Nat.factorial (k' + 1) : ℚ) * ((N : ℚ) * (raney p m (k' + 1) : ℚ)) := by rw [hrm]

private lemma prod_linear_coeff (α : ℚ) (β : ℕ → ℚ) :
    ∀ t : ℕ, (∏ j ∈ range t, (Polynomial.C α * Polynomial.X + Polynomial.C (β j))).coeff t =
        α ^ t ∧
      ∀ d : ℕ, t < d →
        (∏ j ∈ range t, (Polynomial.C α * Polynomial.X + Polynomial.C (β j))).coeff d =
          0 := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp, fun d hd => ?_⟩
    rw [prod_range_zero, Polynomial.coeff_one, if_neg (by omega)]
  | succ t ih =>
    have hstep : ∀ (P : Polynomial ℚ) (b : ℚ) (d : ℕ),
        (P * (Polynomial.C α * Polynomial.X + Polynomial.C b)).coeff d =
          (if d = 0 then 0 else α * P.coeff (d - 1)) + b * P.coeff d := fun P b d => by
      rw [mul_add, Polynomial.coeff_add, ← mul_assoc, mul_comm P (Polynomial.C α), mul_assoc,
        Polynomial.coeff_C_mul, mul_comm P (Polynomial.C b), Polynomial.coeff_C_mul]
      rcases d with _ | d'
      · simp
      · simp [Polynomial.coeff_mul_X]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [prod_range_succ, hstep, if_neg (succ_ne_zero t), Nat.add_sub_cancel,
        ih.1, ih.2 (t + 1) (Nat.lt_succ_self t), mul_zero, add_zero, pow_succ']
    · rw [prod_range_succ, hstep, if_neg (by omega),
        ih.2 (d - 1) (by omega), ih.2 d (by omega), mul_zero, mul_zero, add_zero]

private lemma polyRaney_coeff (a c m k : ℕ) :
    (∀ d : ℕ, k - 1 < d → (polyRaney a c m k).coeff d = 0) ∧
    (1 ≤ k → (polyRaney a c m k).coeff (k - 1) =
      (m : ℚ) * ((Nat.factorial k : ℚ))⁻¹ * ((a * k : ℕ) : ℚ) ^ (k - 1)) := by
  rcases k with _ | k'
  · refine ⟨fun d hd => ?_, fun h => by omega⟩
    simp [polyRaney, Polynomial.coeff_one, show d ≠ 0 by omega]
  · obtain ⟨htop, hhi⟩ := prod_linear_coeff ((a * (k' + 1) : ℕ) : ℚ)
      (fun j => ((c * (k' + 1) + m : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) k'
    refine ⟨fun d hd => ?_, fun _ => ?_⟩
    · simp only [polyRaney, succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_C_mul]
      rw [hhi d (by omega), mul_zero]
    · simp only [polyRaney, succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Polynomial.coeff_C_mul, htop]

/-- **Theorem 6 (Quasi-polynomiality in `n` of period `l` and degree `l - 1`).** For every integer
`l >= 2` and every residue `0 <= r < l`, there is a rational polynomial `P_{l, r} in ℚ[Q]` of
exact degree `l - 1` and universal residue-independent leading coefficient
`(2l)^{l - 1} / l!` such that `b_{q * l + r, l} = P_{l, r}(q)` for every field `K` and every
integer `q >= 1`. -/
theorem b_quasiPolynomial (l r : ℕ) (hl : 2 ≤ l) (hr : r < l) :
    ∃ P : Polynomial ℚ,
      P.natDegree = l - 1 ∧
      P.leadingCoeff = (2 * (l : ℚ)) ^ (l - 1) / (Nat.factorial l : ℚ) ∧
      ∀ (K : Type u) [Field K] (q : ℕ), 1 ≤ q →
        (b K (q * l + r) l : ℚ) = P.eval (q : ℚ) := by
  let term (k : ℕ) : Polynomial ℚ :=
    polyRaney 2 2 k (r - k) * polyRaney 2 0 (k + 1) (l - r + k) -
      polyRaney 2 2 (k + 1) (r - k) * polyRaney 2 0 k (l - r + k)
  let P : Polynomial ℚ := ∑ k ∈ range (r + 1), term k
  have hprod_van : ∀ (F G : Polynomial ℚ) (dF dG d : ℕ),
      (∀ i, dF < i → F.coeff i = 0) → (∀ j, dG < j → G.coeff j = 0) →
      dF + dG < d → (F * G).coeff d = 0 := fun F G dF dG d hF hG hd => by
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    have hsum := mem_antidiagonal.mp hp
    by_cases h1 : dF < p.1
    · rw [hF p.1 h1, zero_mul]
    · rw [hG p.2 (by omega), mul_zero]
  have hlow : ∀ k ∈ range r, ∀ d : ℕ, l - 1 ≤ d → (term k).coeff d = 0 := fun k hk d hd => by
    have hkr : k < r := mem_range.mp hk
    have hsum_lt : (r - k - 1) + (l - r + k - 1) < d := by omega
    rw [Polynomial.coeff_sub, hprod_van _ _ _ _ d (polyRaney_coeff 2 2 k (r - k)).1
        (polyRaney_coeff 2 0 (k + 1) (l - r + k)).1 hsum_lt,
      hprod_van _ _ _ _ d (polyRaney_coeff 2 2 (k + 1) (r - k)).1
        (polyRaney_coeff 2 0 k (l - r + k)).1 hsum_lt, sub_zero]
  have htop_eq : term r = polyRaney 2 0 (r + 1) l - polyRaney 2 0 r l := by
    simp only [term, Nat.sub_self, show l - r + r = l by omega]
    simp [polyRaney]
  have hvan : ∀ d : ℕ, l - 1 < d → P.coeff d = 0 := fun d hd => by
    simp only [P, Polynomial.finsetSum_coeff]
    rw [sum_range_succ, sum_eq_zero fun k hk => hlow k hk d (le_of_lt hd),
      zero_add, htop_eq, Polynomial.coeff_sub, (polyRaney_coeff 2 0 (r + 1) l).1 d hd,
      (polyRaney_coeff 2 0 r l).1 d hd, sub_zero]
  have hlead : P.coeff (l - 1) = (2 * (l : ℚ)) ^ (l - 1) / (Nat.factorial l : ℚ) := by
    simp only [P, Polynomial.finsetSum_coeff]
    rw [sum_range_succ, sum_eq_zero fun k hk => hlow k hk (l - 1) le_rfl,
      zero_add, htop_eq, Polynomial.coeff_sub, (polyRaney_coeff 2 0 (r + 1) l).2 (by omega),
      (polyRaney_coeff 2 0 r l).2 (by omega)]
    push_cast; rw [div_eq_mul_inv]; ring
  have hlead_ne : P.coeff (l - 1) ≠ 0 := by
    rw [hlead]
    exact div_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Nat.cast_ne_zero.mpr (by omega))))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  have hdeg_le : P.natDegree ≤ l - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hvan
  have hdeg : P.natDegree = l - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hlead_ne)
  refine ⟨P, hdeg, by rw [Polynomial.leadingCoeff, hdeg, hlead], fun K _ q hq => ?_⟩
  have hln : l ≤ q * l + r := by have := Nat.mul_le_mul_right l hq; omega
  have hdiv : (q * l + r) / l = q := by
    rw [mul_comm, mul_add_div (by omega), div_eq_of_lt hr, add_zero]
  have hmod : (q * l + r) % l = r := by
    rw [mul_comm, mul_add_mod, mod_eq_of_lt hr]
  have h5 : (b K (q * l + r) l : ℚ) =
      ((b K (q * l + r) l : ℤ) : ℚ) := (Int.cast_natCast _).symm
  rw [h5, mathoverflow_280307 K (q * l + r) l hl hln, hdiv, hmod]
  simp only [P, term, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
    polyRaney_eval, add_zero]
  push_cast; rfl

/-! #### Theorem 7: Four single-binomial Fuss-Catalan families (`r in {0, 1, l - 2, l - 1}`) -/

private lemma mul_ch_succ (N k : ℕ) (hk : 1 ≤ k) :
    k * choose (N + 1) k = (N + 1) * choose N (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_comm (k' + 1), ← Nat.add_one_mul_choose_eq N k', mul_comm]

private lemma mul_ch_step (N k : ℕ) :
    (k + 1) * choose N (k + 1) = (N - k) * choose N k := by
  rw [mul_comm (k + 1), Nat.choose_succ_right_eq, mul_comm]

/-- **Theorem 7 (Four single-binomial Fuss-Catalan families).** For every field `K` and all
integers `q >= 1` and `l >= 2`:
- `b_{q l, l} = C(2 q l, l - 1) / l` (`r = 0`),
- `b_{q l + 1, l} = (2q + 1) C(2 q l, l - 2) / (l - 1)` (`r = 1`),
- `b_{q l + l - 2, l} = 2 q C(2(q + 1) l - 3, l - 2) / (l - 1)` (`r = l - 2`, for `l >= 3`),
- `b_{q l + l - 1, l} = C(2(q + 1) l - 2, l - 1) / l` (`r = l - 1`). -/
theorem b_fussCatalan_families (K : Type u) [Field K] (q l : ℕ) (hq : 1 ≤ q) (hl : 2 ≤ l) :
    b K (q * l) l = Nat.choose (2 * q * l) (l - 1) / l ∧
    b K (q * l + 1) l = (2 * q + 1) * Nat.choose (2 * q * l) (l - 2) / (l - 1) ∧
    (3 ≤ l → b K (q * l + l - 2) l =
      2 * q * Nat.choose (2 * (q + 1) * l - 3) (l - 2) / (l - 1)) ∧
    b K (q * l + l - 1) l = Nat.choose (2 * (q + 1) * l - 2) (l - 1) / l := by
  have hql : l ≤ q * l := by simpa using Nat.mul_le_mul_right l hq
  have hR1 : l * raney (2 * q) 1 l = choose (2 * q * l) (l - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * q * l + 1 by omega)
    calc (2 * q * l + 1) * (l * raney (2 * q) 1 l)
        = l * ((2 * q * l + 1) * raney (2 * q) 1 l) := by ring
      _ = l * (1 * choose (2 * q * l + 1) l) := by rw [raney_mul_eq (2 * q) 1 l]
      _ = (2 * q * l + 1) * choose (2 * q * l) (l - 1) := by
          rw [one_mul, mul_ch_succ (2 * q * l) l (by omega)]
  have h0 : b K (q * l) l = choose (2 * q * l) (l - 1) / l := by
    have hm := mathoverflow_280307 K (q * l) l hl hql
    rw [Nat.mul_mod_left, Nat.mul_div_left q (by omega), sum_range_one] at hm
    have hz : raney (2 * q) 0 l = 0 := by
      rw [show l = (l - 1) + 1 by omega]; exact raney_zM _ _
    simp only [Nat.sub_zero, add_zero, raney_zR, hz, Nat.cast_one, Nat.cast_zero,
      one_mul, mul_zero, sub_zero] at hm
    have hb : b K (q * l) l = raney (2 * q) 1 l := Int.ofNat.inj hm
    rw [hb, ← hR1, Nat.mul_div_cancel_left _ (by omega)]
  have h1 : b K (q * l + 1) l = (2 * q + 1) * choose (2 * q * l) (l - 2) / (l - 1) := by
    have hm := mathoverflow_280307 K (q * l + 1) l hl (by omega)
    have hdiv : (q * l + 1) / l = q := by
      rw [mul_comm, mul_add_div (by omega), div_eq_of_lt (by omega), add_zero]
    have hmod : (q * l + 1) % l = 1 := by
      rw [mul_comm, mul_add_mod, mod_eq_of_lt (by omega)]
    rw [hdiv, hmod, sum_range_succ, sum_range_one] at hm
    have hz1 : raney (2 * q) 0 (l - 1) = 0 := by
      rw [show l - 1 = (l - 2) + 1 by omega]; exact raney_zM _ _
    simp only [Nat.sub_zero, Nat.sub_self, add_zero, raney_zM, raney_zR, hz1,
      Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_zero, sub_self, zero_add,
      show l - 1 + 1 = l by omega] at hm
    have hR2 : l * raney (2 * q) 2 l = 2 * choose (2 * q * l + 1) (l - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * q * l + 2 by omega)
      calc (2 * q * l + 2) * (l * raney (2 * q) 2 l)
          = l * ((2 * q * l + 2) * raney (2 * q) 2 l) := by ring
        _ = 2 * (l * choose ((2 * q * l + 1) + 1) l) := by
            rw [raney_mul_eq (2 * q) 2 l]; ring
        _ = (2 * q * l + 2) * (2 * choose (2 * q * l + 1) (l - 1)) := by
            rw [mul_ch_succ (2 * q * l + 1) l (by omega)]; ring
    have hpasc : choose (2 * q * l + 1) (l - 1) =
        choose (2 * q * l) (l - 2) + choose (2 * q * l) (l - 1) := by
      have hp : choose (2 * q * l + 1) ((l - 2) + 1) =
          choose (2 * q * l) (l - 2) + choose (2 * q * l) ((l - 2) + 1) :=
        choose_succ_succ (2 * q * l) (l - 2)
      rwa [show (l - 2) + 1 = l - 1 by omega] at hp
    have hstep : (l - 1) * choose (2 * q * l) (l - 1) =
        (2 * q * l - (l - 2)) * choose (2 * q * l) (l - 2) := by
      conv_lhs => rw [show l - 1 = (l - 2) + 1 by omega]
      exact mul_ch_step (2 * q * l) (l - 2)
    have hmul : (l - 1) * b K (q * l + 1) l = (2 * q + 1) * choose (2 * q * l) (l - 2) := by
      apply Int.ofNat.inj
      apply mul_left_cancel₀ (show (l : ℤ) ≠ 0 by omega)
      have h1z : (l : ℤ) * (raney (2 * q) 1 l : ℤ) = (choose (2 * q * l) (l - 1) : ℤ) := by
        exact_mod_cast hR1
      have h2z : (l : ℤ) * (raney (2 * q) 2 l : ℤ) =
          2 * ((choose (2 * q * l) (l - 2) : ℤ) + (choose (2 * q * l) (l - 1) : ℤ)) := by
        rw [hpasc] at hR2; exact_mod_cast hR2
      have hsz : ((l - 1 : ℕ) : ℤ) * (choose (2 * q * l) (l - 1) : ℤ) =
          ((2 * q * l : ℕ) - ((l - 2 : ℕ) : ℤ)) * (choose (2 * q * l) (l - 2) : ℤ) := by
        have hle : l - 2 ≤ 2 * q * l := by
          have := Nat.mul_le_mul_right l hq; rw [mul_assoc]; omega
        have := congrArg (Nat.cast : ℕ → ℤ) hstep
        simpa only [Nat.cast_mul, Nat.cast_sub hle] using this
      simp only [Int.ofNat_eq_natCast, Nat.cast_mul]; rw [hm]
      calc (l : ℤ) * (((l - 1 : ℕ) : ℤ) * ((raney (2 * q) 2 l : ℤ) - (raney (2 * q) 1 l : ℤ)))
          = ((l - 1 : ℕ) : ℤ) * ((l : ℤ) * (raney (2 * q) 2 l : ℤ) -
              (l : ℤ) * (raney (2 * q) 1 l : ℤ)) := by ring
        _ = ((l - 1 : ℕ) : ℤ) * (choose (2 * q * l) (l - 1) : ℤ) +
              2 * ((l - 1 : ℕ) : ℤ) * (choose (2 * q * l) (l - 2) : ℤ) := by
            rw [h2z, h1z]; ring
        _ = (l : ℤ) * ((2 * (q : ℤ) + 1) * (choose (2 * q * l) (l - 2) : ℤ)) := by
            rw [hsz]; push_cast
            rw [Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_sub (show 2 ≤ l by omega)]
            push_cast; ring
    rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hG0 : coeff 0 (tiltingGF K q) =
      fussCatalanSeries (2 * q + 2) ^ (2 * q + 1) := by
    ext r; rw [coeff_fcs_pow]; simp only [tiltingGF, coeff_mk]
    rcases r with _ | r'
    · simp [raney]
    · rw [if_neg (by omega), add_zero]
      have hl' : 2 ≤ r' + 2 := by omega
      have hln' : r' + 2 ≤ q * (r' + 2) + (r' + 1) := by
        have := Nat.mul_le_mul_right (r' + 2) hq; omega
      have hdiv : (q * (r' + 2) + (r' + 1)) / (r' + 2) = q := by
        rw [mul_comm, mul_add_div (by omega), div_eq_of_lt (by omega), add_zero]
      have hmod : (q * (r' + 2) + (r' + 1)) % (r' + 2) = r' + 1 := by
        rw [mul_comm, mul_add_mod, mod_eq_of_lt (by omega)]
      rw [(b_eq_card_gradedNoncrossingTrees K _ _ hl' hln').2.2,
        card_gradedNoncrossingTree_eq_treeSet hl', hdiv, hmod,
        show r' + 2 - 1 = r' + 1 by omega,
        card_tSet q (r' + 1) (r' + 1) 0 (r' + 1) (2 * q) 0 (by omega) (by omega),
        (tDP_homL (Nat.zero_le _) le_rfl).1 (2 * q) le_rfl, Nat.sub_zero]
  have hlast : b K (q * l + l - 1) l = choose (2 * (q + 1) * l - 2) (l - 1) / l := by
    have hc := congrArg (coeff (l - 1)) hG0; rw [coeff_fcs_pow] at hc
    simp only [tiltingGF, coeff_mk] at hc
    rw [if_neg (show ¬(l - 1 = 0 ∧ True) by omega), add_zero, show l - 1 + 1 = l by omega,
      show q * l + (l - 1) = q * l + l - 1 by omega] at hc
    have hb : b K (q * l + l - 1) l = raney (2 * q + 2) (2 * q + 1) (l - 1) := Int.ofNat.inj hc
    let M := 2 * (q + 1) * l - 2
    have hN : (2 * q + 2) * (l - 1) + (2 * q + 1) = M + 1 := by
      have : 2 * (q + 1) * l = (2 * q + 2) * (l - 1) + (2 * q + 2) := by
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      dsimp [M]; omega
    have hmul : l * raney (2 * q + 2) (2 * q + 1) (l - 1) = choose M (l - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < M + 1 by omega)
      have hrm := raney_mul_eq (2 * q + 2) (2 * q + 1) (l - 1); rw [hN] at hrm
      have hch : (M + 1) * choose M (l - 1) =
          ((2 * q + 1) * l) * choose (M + 1) (l - 1) := by
        have h1 : (M + 1 - (l - 1)) * choose (M + 1) (l - 1) =
            l * choose (M + 1) l := by
          conv_rhs => rw [show l = (l - 1) + 1 by omega]
          exact (mul_ch_step (M + 1) (l - 1)).symm
        have h2 := mul_ch_succ M l (by omega)
        have hsub : M + 1 - (l - 1) = (2 * q + 1) * l := by
          have : 2 * (q + 1) * l = (2 * q + 1) * l + l := by ring
          dsimp [M]; omega
        rw [← hsub, h1, h2]
      calc (M + 1) * (l * raney (2 * q + 2) (2 * q + 1) (l - 1))
          = l * ((M + 1) * raney (2 * q + 2) (2 * q + 1) (l - 1)) := by ring
        _ = ((2 * q + 1) * l) * choose (M + 1) (l - 1) := by rw [hrm]; ring
        _ = (M + 1) * choose M (l - 1) := hch.symm
    rw [hb, ← hmul, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨h0, h1, fun hl3 => ?_, hlast⟩
  let A := fussCatalanSeries (2 * q + 2)
  have hY1 := congrArg (coeff 1) (generatingFunction_identity K q hq)
  rw [sub_mul, map_sub, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at hY1
  simp only [zero_add, mul_assoc, coeff_C_mul] at hY1
  have hBG1 : coeff 1
      (mk (fun s => PowerSeries.C (coeff s (fussCatalanSeries (2 * q)))) * tiltingGF K q) =
      coeff 1 (tiltingGF K q) + coeff 0 (tiltingGF K q) := by
    rw [coeff_mul, Nat.sum_antidiagonal_succ]; have hr0 : raney (2 * q) 1 0 = 1 := rfl
    have hr1 : raney (2 * q) 1 1 = 1 := by
      have := raney_mul_eq (2 * q) 1 1; simp only [mul_one, one_mul, choose_one_right] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) (this.trans (mul_one _).symm)
    simp [fussCatalanSeries, hr0, hr1]
  have hr1' : coeff 1 (fussCatalanSeries (2 * q)) = 1 := by
    simp only [fussCatalanSeries, coeff_mk]; have := raney_mul_eq (2 * q) 1 1
    simp only [mul_one, one_mul, choose_one_right] at this
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (by omega) (this.trans (mul_one _).symm)
  have hY1_rhs : coeff 1
      (mk (fun s => PowerSeries.C (coeff s (fussCatalanSeries (2 * q)))) -
        PowerSeries.C A) = 1 := by
    rw [map_sub, coeff_mk, hr1', map_one, coeff_C, if_neg one_ne_zero, sub_zero]
  rw [hBG1, hG0] at hY1
  have hY1' : A ^ (2 * q + 1) -
      PowerSeries.X * (A * (coeff 1 (tiltingGF K q) + A ^ (2 * q + 1))) = 1 :=
    hY1.trans hY1_rhs
  have hAeq : PowerSeries.X * A ^ (2 * q + 2) = A - 1 := by
    have := fussCatalanSeries_eq (2 * q + 2)
    change A = 1 + PowerSeries.X * A ^ (2 * q + 2) at this; exact eq_sub_of_add_eq' this.symm
  have hG1_A : A * (PowerSeries.X * coeff 1 (tiltingGF K q)) =
      A * (A ^ (2 * q) - 1) := by
    have hpow : PowerSeries.X * (A * A ^ (2 * q + 1)) = A - 1 := by
      rw [← pow_succ', hAeq]
    have hstep : PowerSeries.X * (A * coeff 1 (tiltingGF K q)) =
        A ^ (2 * q + 1) - A := by
      rw [mul_add, mul_add, hpow] at hY1'
      exact eq_of_sub_eq_zero (by
        calc PowerSeries.X * (A * coeff 1 (tiltingGF K q)) - (A ^ (2 * q + 1) - A)
            = -((A ^ (2 * q + 1) - (PowerSeries.X * (A * coeff 1 (tiltingGF K q)) +
                (A - 1))) - 1) := by ring
          _ = 0 := by rw [hY1', sub_self, neg_zero])
    calc A * (PowerSeries.X * coeff 1 (tiltingGF K q))
        = PowerSeries.X * (A * coeff 1 (tiltingGF K q)) := by ring
      _ = A ^ (2 * q + 1) - A := hstep
      _ = A * (A ^ (2 * q) - 1) := by rw [pow_succ']; ring
  have hG1 := (isUnit_fussCatalanSeries (2 * q + 2)).mul_left_cancel hG1_A
  have hc := congrArg (coeff (l - 1)) hG1
  rw [show l - 1 = (l - 2) + 1 by omega, coeff_succ_X_mul,
    show (l - 2) + 1 = l - 1 by omega, map_sub, coeff_fcs_pow,
    PowerSeries.coeff_one, if_neg (by omega), sub_zero] at hc
  simp only [tiltingGF, coeff_mk,
    if_neg (show ¬(l - 2 = 0 ∧ 1 = 0) by omega), show l - 2 + 1 + 1 = l by omega,
    show q * l + (l - 2) = q * l + l - 2 by omega] at hc
  have hb : b K (q * l + l - 2) l = raney (2 * q + 2) (2 * q) (l - 1) := Int.ofNat.inj hc
  let M := 2 * (q + 1) * l - 3
  have hN : (2 * q + 2) * (l - 1) + 2 * q = M + 1 := by
    have : 2 * (q + 1) * l = (2 * q + 2) * (l - 1) + (2 * q + 2) := by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    dsimp [M]; omega
  have hmul : (l - 1) * raney (2 * q + 2) (2 * q) (l - 1) = 2 * q * choose M (l - 2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < M + 1 by omega)
    have hrm := raney_mul_eq (2 * q + 2) (2 * q) (l - 1); rw [hN] at hrm
    calc (M + 1) * ((l - 1) * raney (2 * q + 2) (2 * q) (l - 1))
        = (l - 1) * ((M + 1) * raney (2 * q + 2) (2 * q) (l - 1)) := by ring
      _ = 2 * q * ((l - 1) * choose (M + 1) (l - 1)) := by rw [hrm]; ring
      _ = (M + 1) * (2 * q * choose M (l - 2)) := by
          rw [mul_ch_succ M (l - 1) (by omega), show l - 1 - 1 = l - 2 by omega]; ring
  rw [hb, ← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-! #### Theorem 8: All six explicit sequences and resolution of both OEIS conjectures -/

private lemma mul_cat (m : ℕ) : (m + 1) * catalanNumber m = choose (2 * m) m := by
  rcases m with _ | m'
  · simp [catalanNumber]
  · have h : (m' + 1) * choose (2 * (m' + 1)) (m' + 2) =
        (m' + 1) * ((m' + 1) * choose (2 * (m' + 1)) (m' + 1) / (m' + 2)) := by
      have hs := mul_ch_step (2 * (m' + 1)) (m' + 1)
      rw [show 2 * (m' + 1) - (m' + 1) = m' + 1 by omega] at hs
      rw [← hs, Nat.mul_div_cancel_left _ (by omega)]
    have hdiv : m' + 2 ∣ choose (2 * (m' + 1)) (m' + 1) := by
      have hs := mul_ch_step (2 * (m' + 1)) (m' + 1)
      rw [show 2 * (m' + 1) - (m' + 1) = m' + 1 by omega] at hs
      have hcop : Nat.Coprime (m' + 2) (m' + 1) :=
        Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (m' + 1))
      exact hcop.dvd_of_dvd_mul_left ⟨choose (2 * (m' + 1)) (m' + 2), hs.symm⟩
    exact Nat.mul_div_cancel' hdiv

/-- **Theorem 8a (Hereditary diagonal `l = n`).** For every field `K` and every `n >= 2`,
`b_{n, n} = C_n = C(2n, n) / (n + 1)` (recovering `A_n = B_{n, n}`). -/
theorem b_diag_catalan (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    b K n n = catalanNumber n := by
  have h := (b_fussCatalan_families K 1 n le_rfl hn).1; simp only [one_mul, mul_one] at h; rw [h]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0 < n by omega) (show 0 < n + 1 by omega))
  have h1 : n * (choose (2 * n) (n - 1) / n) = choose (2 * n) (n - 1) := by
    have hs := mul_ch_step (2 * n) (n - 1)
    rw [show n - 1 + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at hs
    have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    exact Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left ⟨choose (2 * n) n, hs.symm⟩)
  have hs := mul_ch_step (2 * n) (n - 1)
  rw [show n - 1 + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at hs
  calc n * (n + 1) * (choose (2 * n) (n - 1) / n)
      = (n + 1) * (n * (choose (2 * n) (n - 1) / n)) := by ring
    _ = n * choose (2 * n) n := by rw [h1, hs.symm]
    _ = n * (n + 1) * catalanNumber n := by rw [← mul_cat n]; ring

/-- **Theorem 8b (Radical-square-zero case `l = 2`).** For every field `K` and every `n >= 2`,
`b_{n, 2} = n`. -/
theorem b_two (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) : b K n 2 = n := by
  have hq : 1 ≤ n / 2 := Nat.div_pos hn (by omega)
  have hf := b_fussCatalan_families K (n / 2) 2 hq le_rfl
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with hr | hr
  · have hn' : n = n / 2 * 2 := by have := Nat.div_add_mod n 2; omega
    conv_lhs => rw [hn']
    rw [hf.1]; simp [show 2 * (n / 2) * 2 = 2 * n by omega]
  · have hn' : n = n / 2 * 2 + 1 := by have := Nat.div_add_mod n 2; omega
    conv_lhs => rw [hn']
    rw [hf.2.1]; simp; omega

private lemma choose_two_eq (m : ℕ) : 2 * choose m 2 = m * (m - 1) := by
  rcases m with _ | m'
  · simp
  · have h := mul_ch_succ m' 2 (by omega)
    simpa [mul_comm] using h

private lemma choose_three_eq (m : ℕ) : 6 * choose m 3 = m * (m - 1) * (m - 2) := by
  rcases m with _ | m'
  · simp
  · have h := mul_ch_succ m' 3 (by omega)
    calc 6 * choose (m' + 1) 3 = 2 * (3 * choose (m' + 1) 3) := by ring
      _ = (m' + 1) * (2 * choose m' 2) := by rw [h]; ring
      _ = (m' + 1) * m' * (m' - 1) := by rw [choose_two_eq m']; ring

/-- **Theorem 8c (Exact closed form for `l = 3`, second hexagonal numbers `n(2n - 1)/3`).** For
every field `K` and every `n >= 3`, `b_{n, 3} = n * (2 * n - 1) / 3` (which equals `n(2n - 1)/3`
for `n = 0, 2 (mod 3)` and `(n(2n - 1) - 1)/3 = (n - 1)(2n + 1)/3` for `n = 1 (mod 3)`). -/
theorem b_three (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    b K n 3 = n * (2 * n - 1) / 3 := by
  have hq : 1 ≤ n / 3 := Nat.div_pos hn (by omega)
  let q := n / 3
  have hf := b_fussCatalan_families K q 3 hq (by omega)
  have hdm : 3 * q + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · rw [show n = q * 3 by omega, hf.1]
    have hc := choose_two_eq (6 * q)
    have h1 : choose (2 * q * 3) 2 = 3 * (q * (6 * q - 1)) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
      rw [show 2 * q * 3 = 6 * q by ring, hc]; ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega),
      show q * 3 * (2 * (q * 3) - 1) = 3 * (q * (6 * q - 1)) by
        rw [show 2 * (q * 3) = 6 * q by ring]; ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [show n = q * 3 + 1 by omega, hf.2.1]
    simp only [reduceSub, choose_one_right]
    have h1 : (2 * q + 1) * (2 * q * 3) / 2 = q * (6 * q + 3) := by
      rw [show (2 * q + 1) * (2 * q * 3) = 2 * (q * (6 * q + 3)) by ring,
        Nat.mul_div_cancel_left _ (by omega)]
    have h2 : (q * 3 + 1) * (2 * (q * 3 + 1) - 1) = 3 * (q * (6 * q + 3)) + 1 := by
      rw [show 2 * (q * 3 + 1) - 1 = 6 * q + 1 by omega]; ring
    rw [h1, h2]; omega
  · have hne : n = q * 3 + 3 - 1 := by omega
    conv_lhs => rw [hne]
    rw [hf.2.2.2]; have hc := choose_two_eq (6 * q + 4)
    have h1 : choose (2 * (q + 1) * 3 - 2) 2 = 3 * ((3 * q + 2) * (2 * q + 1)) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
      rw [show 2 * (q + 1) * 3 - 2 = 6 * q + 4 by omega, hc,
        show 6 * q + 4 - 1 = 6 * q + 3 by omega]; ring
    have h2 : n * (2 * n - 1) = 3 * ((3 * q + 2) * (2 * q + 1)) := by
      rw [show n = 3 * q + 2 by omega, show 2 * (3 * q + 2) - 1 = 6 * q + 3 by omega]; ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega), h2, Nat.mul_div_cancel_left _ (by omega)]

private noncomputable def a022941State : ℕ → List ℕ × ℕ × ℕ
  | 0 => ([1, 2], 0, 2)
  | t + 1 =>
      let st := a022941State t
      have hex : ∃ m : ℕ, st.2.1 < m ∧ m ∉ st.1 := by
        classical
        refine ⟨st.2.1 + 1 + st.1.sum, by omega, fun hm => ?_⟩
        have := List.le_sum_of_mem hm; omega
      let cNext := by classical exact Nat.find hex
      let aNext := st.2.2 + cNext
      (st.1 ++ [aNext], cNext, aNext)

/-- Existence of the Hofstadter-type complementary sequence OEIS `A022941` (confirming non-vacuity
of `IsA022941`). -/
theorem exists_isA022941 : ∃ a : ℕ → ℕ, IsA022941 a := by
  classical
  let a : ℕ → ℕ
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | t + 3 => (a022941State (t + 1)).2.2
  let c : ℕ → ℕ
    | 0 => 0
    | t + 1 => (a022941State (t + 1)).2.1
  have hex_step : ∀ t : ℕ, ∃ m : ℕ, (a022941State t).2.1 < m ∧ m ∉ (a022941State t).1 :=
    fun t => ⟨(a022941State t).2.1 + 1 + (a022941State t).1.sum, by omega, fun hm => by
      have := List.le_sum_of_mem hm; omega⟩
  have hc_spec : ∀ t : ℕ, (a022941State t).2.1 < c (t + 1) ∧ c (t + 1) ∉ (a022941State t).1 ∧
      ∀ m : ℕ, (a022941State t).2.1 < m → m < c (t + 1) → m ∈ (a022941State t).1 := fun t => by
    have hs := Nat.find_spec (hex_step t)
    exact ⟨hs.1, hs.2, fun m h1 h2 =>
      Classical.not_not.mp fun hnm => Nat.find_min (hex_step t) h2 ⟨h1, hnm⟩⟩
  have ha_rec : ∀ n : ℕ, 3 ≤ n → a n = a (n - 1) + c (n - 2) := by
    intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
    rcases t with _ | t' <;> rfl
  have hc_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ c k := by
    intro k hk
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have := (hc_spec t).1; omega
  have hc_mono : StrictMonoOn c (Set.Ici 1) := by
    intro i hi j hj hij
    have hstep : ∀ k : ℕ, 1 ≤ k → c k < c (k + 1) := fun k hk => by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      exact (hc_spec (t + 1)).1
    induction j, hij using Nat.le_induction with
    | base => exact hstep i hi
    | succ m him ihm =>
      have hm1 : m ∈ Set.Ici 1 := le_trans hi (le_trans (Nat.le_succ i) him)
      exact lt_trans (ihm hm1) (hstep m hm1)
  have ha_mono : StrictMonoOn a (Set.Ici 1) := by
    have hstep : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1) := fun k hk => by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · change 1 < 2; omega
      · rw [ha_rec (k + 1) (by omega), show k + 1 - 1 = k by omega]
        have := hc_pos (k + 1 - 2) (by omega); omega
    intro i hi j hj hij
    induction j, hij using Nat.le_induction with
    | base => exact hstep i hi
    | succ m him ihm =>
      have hm1 : m ∈ Set.Ici 1 := le_trans hi (le_trans (Nat.le_succ i) him)
      exact lt_trans (ihm hm1) (hstep m hm1)
  have hlist : ∀ t m : ℕ, m ∈ (a022941State t).1 ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ t + 2 ∧ a j = m := by
    intro t
    induction t with
    | zero =>
      intro m; simp only [a022941State, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨1, le_rfl, by omega, rfl⟩
        · exact ⟨2, by omega, le_rfl, rfl⟩
      · rintro ⟨j, h1, h2, rfl⟩
        have : j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl <;> simp [a]
    | succ t iht =>
      intro m; change m ∈ (a022941State t).1 ++ [a (t + 3)] ↔ _
      rw [List.mem_append, iht, List.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (⟨j, h1, h2, hj⟩ | rfl)
        · exact ⟨j, h1, by omega, hj⟩
        · exact ⟨t + 3, by omega, le_rfl, rfl⟩
      · rintro ⟨j, h1, h2, rfl⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨j, h1, by omega, rfl⟩
  have hge_c : ∀ k : ℕ, 1 ≤ k → k ≤ c k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hc_pos 1 le_rfl
    | succ k hk ih =>
      have hlt : c k < c (k + 1) := hc_mono hk (show 1 ≤ k + 1 by omega) (Nat.lt_succ_self k)
      omega
  refine ⟨a, rfl, rfl, ha_mono, c, hc_mono, fun m hm => ⟨?_, fun hna => ?_⟩, ha_rec⟩
  · rintro ⟨k, hk, rfl⟩ ⟨j, hj, haj⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    by_cases hjt : j ≤ t + 2
    · exact (hc_spec t).2.1 ((hlist t _).mpr ⟨j, hj, hjt, haj⟩)
    · have ha3 : a (t + 3) ≤ a j :=
        if he : t + 3 = j then he ▸ le_rfl
        else le_of_lt (ha_mono (show 1 ≤ t + 3 by omega) hj (by omega))
      have ha2 : 1 ≤ a (t + 2) :=
        le_trans (show 1 ≤ a 1 from le_rfl)
          (le_of_lt (ha_mono (show 1 ≤ 1 from le_rfl) (show 1 ≤ t + 2 by omega) (by omega)))
      have hr := ha_rec (t + 3) (by omega)
      simp only [show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega] at hr
      omega
  · have hbig : m < c (m + 1) := by have := hge_c (m + 1) (by omega); omega
    have hexP : ∃ t, m ≤ c (t + 1) := ⟨m, le_of_lt hbig⟩
    let t := Nat.find hexP
    have ht : m ≤ c (t + 1) := Nat.find_spec hexP
    have hprev : (a022941State t).2.1 < m := by
      by_cases ht0 : t = 0
      · rw [ht0]; change 0 < m; omega
      · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hlt : c (t' + 1) < m := lt_of_not_ge (Nat.find_min hexP (show t' < t by omega))
        rw [ht']; exact hlt
    rcases eq_or_lt_of_le ht with heq | hlt
    · exact ⟨t + 1, by omega, heq.symm⟩
    · obtain ⟨j, h1, _, hj⟩ := (hlist t m).mp ((hc_spec t).2.2 m hprev hlt)
      exact absurd ⟨j, h1, hj⟩ hna

/-- **Theorem 8d (Refutation of Mare's first OEIS conjecture `b_{n, 3} = A022941(n)`).** For every
field `K` and every sequence `a` satisfying `IsA022941 a`, `b_{n, 3} = a(n)` holds for all
`3 <= n <= 10` (with common values `5, 9, 15, 22, 30, 40, 51, 63`), whereas at `n = 11` we have
`b_{11, 3} = 77` and `a(11) = 76`, so `b_{11, 3} != a(11)`. -/
theorem b_three_a022941 (K : Type u) [Field K] (a : ℕ → ℕ) (ha : IsA022941 a) :
    (∀ n : ℕ, 3 ≤ n → n ≤ 10 → b K n 3 = a n) ∧
    b K 11 3 = 77 ∧ a 11 = 76 ∧ b K 11 3 ≠ a 11 := by
  obtain ⟨ha1, ha2, hamono, c, hcmono, hcomp, harec⟩ := ha
  have hna : ∀ (m N : ℕ), 1 ≤ N → m < a N → (∀ j : ℕ, 1 ≤ j → j < N → a j ≠ m) →
      ¬∃ j : ℕ, 1 ≤ j ∧ a j = m := fun m N hN hlt hlow ⟨j, hj, heq⟩ => by
    by_cases hjN : j < N
    · exact hlow j hj hjN heq
    · have hle : a N ≤ a j :=
        if h : N = j then h ▸ le_rfl else le_of_lt (hamono hN hj (by omega))
      omega
  have hc_not : ∀ k : ℕ, 1 ≤ k → 1 ≤ c k → ¬∃ j : ℕ, 1 ≤ j ∧ a j = c k :=
    fun k hk hck => (hcomp (c k) hck).mp ⟨k, hk, rfl⟩
  have ha3_gt : 2 < a 3 := ha2 ▸ hamono (show 1 ≤ 2 by omega) (show 1 ≤ 3 by omega) (by omega)
  have hc1_pos : 1 ≤ c 1 := by have h3 := harec 3 le_rfl; simp only [reduceSub] at h3; omega
  have hc1_ge3 : 3 ≤ c 1 := by
    by_contra hlt
    have : c 1 = 1 ∨ c 1 = 2 := by omega
    rcases this with h | h
    · exact hc_not 1 le_rfl hc1_pos ⟨1, le_rfl, ha1.trans h.symm⟩
    · exact hc_not 1 le_rfl hc1_pos ⟨2, by omega, ha2.trans h.symm⟩
  have ha3_ge5 : 5 ≤ a 3 := by have h3 := harec 3 le_rfl; simp only [reduceSub] at h3; omega
  have hc1 : c 1 = 3 := by
    obtain ⟨i, hi, hi3⟩ := (hcomp 3 (by omega)).mpr (hna 3 3 (by omega) (by omega) fun j h1 h2 => by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> omega)
    by_cases h1 : i = 1
    · subst h1; exact hi3
    · have := hcmono (show 1 ≤ 1 from le_rfl) hi (by omega); omega
  have ha3 : a 3 = 5 := by rw [harec 3 le_rfl, ha2, hc1]
  have nextC : ∀ (k u v N : ℕ), 1 ≤ k → c k = u → u < v → 1 ≤ N →
      (∀ m : ℕ, u < m → m < v → ∃ j, 1 ≤ j ∧ a j = m) →
      v < a N → (∀ j : ℕ, 1 ≤ j → j < N → a j ≠ v) → c (k + 1) = v := by
    intro k u v N hk hck huv hN hmid hlt hlow
    obtain ⟨i, hi, hiv⟩ := (hcomp v (by omega)).mpr (hna v N hN hlt hlow)
    have hki : k < i := by
      by_contra hle
      have : c i ≤ c k := if h : i = k then h ▸ le_rfl else le_of_lt (hcmono hi hk (by omega))
      omega
    by_cases heq : i = k + 1
    · subst heq; exact hiv
    · have h1 : u < c (k + 1) := hck ▸ hcmono hk (show 1 ≤ k + 1 by omega) (Nat.lt_succ_self k)
      have h2 : c (k + 1) < v := hiv ▸ hcmono (show 1 ≤ k + 1 by omega) hi (by omega)
      exact absurd (hmid (c (k + 1)) h1 h2) (hc_not (k + 1) (by omega) (by omega))
  have hchk3 : ∀ v, v ≠ 1 → v ≠ 2 → v < 5 → ∀ j, 1 ≤ j → j < 3 → a j ≠ v :=
    fun v _ _ _ j h1 h2 => by
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> omega
  have hc2 : c 2 = 4 := nextC 1 3 4 3 le_rfl hc1 (by omega) (by omega) (by omega) (by omega)
    (hchk3 4 (by omega) (by omega) (by omega))
  have ha4 : a 4 = 9 := by rw [harec 4 (by omega), ha3, hc2]
  have hlow4 : ∀ v, v ≠ 1 → v ≠ 2 → v ≠ 5 → ∀ j, 1 ≤ j → j < 4 → a j ≠ v :=
    fun v _ _ _ j h1 h2 => by
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl <;> omega
  have hc3 : c 3 = 6 := nextC 2 4 6 4 (by omega) hc2 (by omega) (by omega)
    (fun m h1 h2 => ⟨3, by omega, by omega⟩) (by omega) (hlow4 6 (by omega) (by omega) (by omega))
  have ha5 : a 5 = 15 := by rw [harec 5 (by omega), ha4, hc3]
  have hc4 : c 4 = 7 := nextC 3 6 7 4 (by omega) hc3 (by omega) (by omega)
    (by omega) (by omega) (hlow4 7 (by omega) (by omega) (by omega))
  have ha6 : a 6 = 22 := by rw [harec 6 (by omega), ha5, hc4]
  have hc5 : c 5 = 8 := nextC 4 7 8 4 (by omega) hc4 (by omega) (by omega)
    (by omega) (by omega) (hlow4 8 (by omega) (by omega) (by omega))
  have ha7 : a 7 = 30 := by rw [harec 7 (by omega), ha6, hc5]
  have hlow5 : ∀ v, v ≠ 1 → v ≠ 2 → v ≠ 5 → v ≠ 9 → ∀ j, 1 ≤ j → j < 5 → a j ≠ v :=
    fun v _ _ _ _ j h1 h2 => by
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
  have hc6 : c 6 = 10 := nextC 5 8 10 5 (by omega) hc5 (by omega) (by omega)
    (fun m h1 h2 => ⟨4, by omega, by omega⟩) (by omega)
    (hlow5 10 (by omega) (by omega) (by omega) (by omega))
  have ha8 : a 8 = 40 := by rw [harec 8 (by omega), ha7, hc6]
  have hc7 : c 7 = 11 := nextC 6 10 11 5 (by omega) hc6 (by omega) (by omega)
    (by omega) (by omega) (hlow5 11 (by omega) (by omega) (by omega) (by omega))
  have ha9 : a 9 = 51 := by rw [harec 9 (by omega), ha8, hc7]
  have hc8 : c 8 = 12 := nextC 7 11 12 5 (by omega) hc7 (by omega) (by omega)
    (by omega) (by omega) (hlow5 12 (by omega) (by omega) (by omega) (by omega))
  have ha10 : a 10 = 63 := by rw [harec 10 (by omega), ha9, hc8]
  have hc9 : c 9 = 13 := nextC 8 12 13 5 (by omega) hc8 (by omega) (by omega)
    (by omega) (by omega) (hlow5 13 (by omega) (by omega) (by omega) (by omega))
  have ha11 : a 11 = 76 := by rw [harec 11 (by omega), ha10, hc9]
  have hb11 : b K 11 3 = 77 := by rw [b_three K 11 (by omega)]
  refine ⟨fun n h3 h10 => ?_, hb11, ha11, by omega⟩
  rw [b_three K n h3]
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Theorem 8e (Exact 4-periodic cubic quasi-polynomial for `l = 4`).** For every field `K` and
every `n >= 4`, `b_{n, 4}` equals `n(n - 1)(2n - 1) / 6` when `n = 0, 3 (mod 4)`,
`(n - 1)(n + 1)(2n - 3) / 6` when `n = 1 (mod 4)`, and `n(n - 2)(2n + 1) / 6` when
`n = 2 (mod 4)`. -/
theorem b_four (K : Type u) [Field K] (n : ℕ) (hn : 4 ≤ n) :
    b K n 4 =
      if n % 4 = 0 ∨ n % 4 = 3 then n * (n - 1) * (2 * n - 1) / 6
      else if n % 4 = 1 then (n - 1) * (n + 1) * (2 * n - 3) / 6
      else n * (n - 2) * (2 * n + 1) / 6 := by
  have hq : 1 ≤ n / 4 := Nat.div_pos hn (by omega)
  let q := n / 4
  have hf := b_fussCatalan_families K q 4 hq (by omega)
  have hdm : 4 * q + n % 4 = n := Nat.div_add_mod n 4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · rw [if_pos (Or.inl hr)]
    have hn' : n = q * 4 := by omega
    rw [hn', hf.1]; have hc := choose_three_eq (8 * q)
    have h1 : 6 * choose (2 * q * 4) 3 = 4 * (q * 4 * (q * 4 - 1) * (2 * (q * 4) - 1)) := by
      rw [show 2 * q * 4 = 8 * q by ring, hc, show 8 * q - 2 = 2 * (q * 4 - 1) by omega,
        show 2 * (q * 4) - 1 = 8 * q - 1 by omega]; ring
    obtain ⟨t, ht⟩ : 4 ∣ choose (2 * q * 4) 3 := by
      set C := choose (2 * q * 4) 3; set X := q * (q * 4 - 1) * (2 * (q * 4) - 1)
      have h24 : 6 * C = 16 * X := by
        calc 6 * C = 4 * (q * 4 * (q * 4 - 1) * (2 * (q * 4) - 1)) := h1
          _ = 16 * X := by dsimp [X]; ring
      exact ⟨C / 4, by omega⟩
    rw [ht, Nat.mul_div_cancel_left _ (by omega)]
    rw [ht] at h1
    have h6t : q * 4 * (q * 4 - 1) * (2 * (q * 4) - 1) = 6 * t := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by omega)
      calc 4 * (q * 4 * (q * 4 - 1) * (2 * (q * 4) - 1)) = 6 * (4 * t) := h1.symm
        _ = 4 * (6 * t) := by ring
    rw [h6t, Nat.mul_div_cancel_left _ (by omega)]
  · rw [if_neg (by omega), if_pos hr]
    have hn' : n = q * 4 + 1 := by omega
    rw [hn', hf.2.1]; have hc := choose_two_eq (8 * q)
    have h1 : choose (2 * q * 4) 2 = 4 * q * (8 * q - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
      rw [show 2 * q * 4 = 8 * q by ring, hc]; ring
    have h2 : (q * 4 + 1 - 1) * (q * 4 + 1 + 1) * (2 * (q * 4 + 1) - 3) =
        2 * ((2 * q + 1) * (4 * q * (8 * q - 1))) := by
      rw [show q * 4 + 1 - 1 = 4 * q by omega, show q * 4 + 1 + 1 = 2 * (2 * q + 1) by omega,
        show 2 * (q * 4 + 1) - 3 = 8 * q - 1 by omega]; ring
    rw [show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl, h1, h2]; omega
  · rw [if_neg (by omega), if_neg (by omega)]
    have hn' : n = q * 4 + 4 - 2 := by omega
    conv_lhs => rw [hn']
    rw [hf.2.2.1 (by omega)]
    have hc := choose_two_eq (8 * q + 5)
    have h1 : choose (2 * (q + 1) * 4 - 3) 2 = (8 * q + 5) * (4 * q + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
      rw [show 2 * (q + 1) * 4 - 3 = 8 * q + 5 by omega, hc,
        show 8 * q + 5 - 1 = 8 * q + 4 by omega]; ring
    have h2 : n * (n - 2) * (2 * n + 1) = 2 * (2 * q * ((8 * q + 5) * (4 * q + 2))) := by
      rw [show n = 4 * q + 2 by omega, show 4 * q + 2 - 2 = 4 * q by omega,
        show 2 * (4 * q + 2) + 1 = 8 * q + 5 by omega]; ring
    rw [show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl, h1, h2]; omega
  · rw [if_pos (Or.inr hr)]
    have hn' : n = q * 4 + 4 - 1 := by omega
    conv_lhs => rw [hn']
    rw [hf.2.2.2]; have hc := choose_three_eq (8 * q + 6)
    have h1 : 6 * choose (2 * (q + 1) * 4 - 2) 3 =
        4 * ((4 * q + 3) * (4 * q + 2) * (8 * q + 5)) := by
      rw [show 2 * (q + 1) * 4 - 2 = 8 * q + 6 by omega, hc,
        show 8 * q + 6 - 1 = 8 * q + 5 by omega, show 8 * q + 6 - 2 = 8 * q + 4 by omega]; ring
    have h2 : n * (n - 1) * (2 * n - 1) = (4 * q + 3) * (4 * q + 2) * (8 * q + 5) := by
      rw [show n = 4 * q + 3 by omega, show 4 * q + 3 - 1 = 4 * q + 2 by omega,
        show 2 * (4 * q + 3) - 1 = 8 * q + 5 by omega]
    set C := choose (2 * (q + 1) * 4 - 2) 3; set Y := (4 * q + 3) * (2 * q + 1) * (8 * q + 5)
    have h8 : 6 * C = 8 * Y := by
      calc 6 * C = 4 * ((4 * q + 3) * (4 * q + 2) * (8 * q + 5)) := h1
        _ = 8 * Y := by dsimp [Y]; ring
    have h2' : (4 * q + 3) * (4 * q + 2) * (8 * q + 5) = 2 * Y := by dsimp [Y]; ring
    rw [h2, h2']; omega

private lemma cat_succ (m : ℕ) :
    (m + 2) * catalanNumber (m + 1) = 2 * (2 * m + 1) * catalanNumber m := by
  have hc0 := mul_cat m; have hc1 := mul_cat (m + 1)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 1 by omega)
  have a1 := mul_ch_succ (2 * m + 1) (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at a1
  have a2 : choose (2 * m + 1) m = choose (2 * m) m +
      (if m = 0 then 0 else choose (2 * m) (m - 1)) := by
    rcases m with _ | m'
    · simp
    · simp [add_comm (choose (2 * (m' + 1)) (m' + 1)), choose_succ_succ]
  have a3 : (m + 1) * (if m = 0 then 0 else choose (2 * m) (m - 1)) =
      m * choose (2 * m) m := by
    rcases m with _ | m'
    · simp
    · simp only [succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hs := mul_ch_step (2 * m' + 2) m'
      rw [show 2 * m' + 2 - m' = m' + 2 by omega] at hs
      rw [show 2 * (m' + 1) = 2 * m' + 2 by ring]; exact hs.symm
  calc (m + 1) * ((m + 2) * catalanNumber (m + 1))
      = (m + 1) * choose (2 * m + 2) (m + 1) := by
          rw [hc1, show 2 * (m + 1) = 2 * m + 2 by ring]
    _ = 2 * (m + 1) * choose (2 * m + 1) m := by rw [a1]; ring
    _ = 2 * ((m + 1) * choose (2 * m) m + m * choose (2 * m) m) := by
          rw [a2, mul_assoc 2, mul_add, a3]
    _ = (m + 1) * (2 * (2 * m + 1) * catalanNumber m) := by rw [← hc0]; ring

private lemma raney_two_one (k : ℕ) : raney 2 1 k = catalanNumber k := by
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (show 0 < 2 * k + 1 by omega) (show 0 < k + 1 by omega))
  have hr := raney_mul_eq 2 1 k; have hc := mul_cat k; have hs := mul_ch_step (2 * k + 1) k
  rw [show 2 * k + 1 - k = k + 1 by omega] at hs
  have ha := mul_ch_succ (2 * k) (k + 1) (by omega)
  rw [Nat.add_sub_cancel] at ha
  calc (2 * k + 1) * (k + 1) * raney 2 1 k
      = (k + 1) * ((2 * k + 1) * raney 2 1 k) := by ring
    _ = (k + 1) * choose (2 * k + 1) (k + 1) := by rw [hr, one_mul, hs]
    _ = (2 * k + 1) * choose (2 * k) k := ha
    _ = (2 * k + 1) * (k + 1) * catalanNumber k := by rw [← hc]; ring

private lemma raney_two_catalan (k : ℕ) (hk : 1 ≤ k) :
    raney 2 1 k = catalanNumber k ∧
    raney 2 2 k = catalanNumber (k + 1) ∧
    (raney 2 3 k : ℤ) = (catalanNumber (k + 2) : ℤ) - (catalanNumber (k + 1) : ℤ) := by
  refine ⟨raney_two_one k, (raney_self_eq_succ 2 k).trans (raney_two_one (k + 1)), ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp := raney_pascal 2 1 (k' + 1)
  rw [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl, show k' + 1 + 1 = k' + 2 from rfl,
    raney_self_eq_succ 2 (k' + 2), raney_two_one, raney_two_one,
    show k' + 2 + 1 = k' + 1 + 2 from rfl] at hp
  exact eq_sub_of_add_eq' (by exact_mod_cast hp.symm)

/-- **Theorem 8f (Proof of Mare's second OEIS conjecture `b_{n, n - 1} = 3 C(2n - 2, n - 2)/(n + 1)`
= `C_n - C_{n - 1}` = OEIS `A071724(n - 1)`).** For every field `K` and every `n >= 3`,
`b_{n, n - 1} = 3 * C(2n - 2, n - 2) / (n + 1) = C_n - C_{n - 1}`. -/
theorem b_sub_one (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    b K n (n - 1) = 3 * Nat.choose (2 * n - 2) (n - 2) / (n + 1) ∧
    b K n (n - 1) = catalanNumber n - catalanNumber (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm := mathoverflow_280307 K (m + 3) (m + 2) (by omega) (by omega)
  have hdiv : (m + 3) / (m + 2) = 1 := by
    rw [show m + 3 = (m + 2) * 1 + 1 by ring, mul_add_div (by omega),
      div_eq_of_lt (by omega), add_zero]
  have hmod : (m + 3) % (m + 2) = 1 := by
    rw [show m + 3 = (m + 2) * 1 + 1 by ring, mul_add_mod, mod_eq_of_lt (by omega)]
  rw [hdiv, hmod, sum_range_succ, sum_range_one] at hm
  simp only [reduceMul, reduceAdd, Nat.sub_zero, Nat.sub_self, add_zero,
    show m + 2 - 1 = m + 1 by omega, raney_zR, raney_zM,
    Nat.cast_one, Nat.cast_zero, one_mul, mul_zero, zero_mul, sub_self, zero_add,
    raney_self_eq_succ 2 (m + 1 + 1), raney_two_one,
    show m + 1 + 1 = m + 2 from rfl] at hm
  have hrec := cat_succ (m + 2)
  have hle : catalanNumber (m + 2) ≤ catalanNumber (m + 3) :=
    Nat.le_of_mul_le_mul_left
      (by rw [hrec]; exact Nat.mul_le_mul_right _ (by omega)) (show 0 < m + 4 by omega)
  have hcat : b K (m + 3) (m + 2) = catalanNumber (m + 3) - catalanNumber (m + 2) := by
    apply Int.ofNat.inj; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_sub hle, hm]
  simp only [show m + 3 - 1 = m + 2 from rfl]
  refine ⟨?_, hcat⟩
  have hmul : (m + 4) * b K (m + 3) (m + 2) = 3 * choose (2 * m + 4) (m + 1) := by
    have h1 : (m + 4) * (catalanNumber (m + 3) - catalanNumber (m + 2)) =
        3 * ((m + 2) * catalanNumber (m + 2)) := by
      rw [Nat.mul_sub_left_distrib, hrec,
        show 2 * (2 * (m + 2) + 1) * catalanNumber (m + 2) - (m + 4) * catalanNumber (m + 2) =
          (2 * (2 * (m + 2) + 1) - (m + 4)) * catalanNumber (m + 2) from (Nat.sub_mul _ _ _).symm,
        show 2 * (2 * (m + 2) + 1) - (m + 4) = 3 * (m + 2) by omega, mul_assoc]
    have h2 : (m + 2) * choose (2 * m + 4) (m + 2) =
        (m + 3) * choose (2 * m + 4) (m + 1) := by
      have hs := mul_ch_step (2 * m + 4) (m + 1)
      rwa [show 2 * m + 4 - (m + 1) = m + 3 by omega] at hs
    have h3 := mul_cat (m + 2)
    rw [show 2 * (m + 2) = 2 * m + 4 by ring] at h3
    rw [hcat, h1]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 3 by omega)
    calc (m + 3) * (3 * ((m + 2) * catalanNumber (m + 2)))
        = 3 * ((m + 2) * ((m + 3) * catalanNumber (m + 2))) := by ring
      _ = (m + 3) * (3 * choose (2 * m + 4) (m + 1)) := by rw [h3, h2]; ring
  simp only [show 2 * (m + 3) - 2 = 2 * m + 4 by omega, show m + 3 - 2 = m + 1 by omega]
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- **Theorem 8g (Second subdiagonal `l = n - 2`).** For every field `K` and every `n >= 4`,
`b_{n, n - 2} = 2(n - 3)(17 n^2 - 48 n + 40) C(2n - 6, n - 3) / ((n - 2)(n - 1) n (n + 1))`
`= C_n - 2 C_{n - 1} + C_{n - 2} - 2 C_{n - 3}` (giving `4, 15, 52, 179, 620, 2167, 7644, ...`). -/
theorem b_sub_two (K : Type u) [Field K] (n : ℕ) (hn : 4 ≤ n) :
    b K n (n - 2) =
      2 * (n - 3) * (17 * n ^ 2 - 48 * n + 40) * Nat.choose (2 * n - 6) (n - 3) /
        ((n - 2) * (n - 1) * n * (n + 1)) ∧
    (b K n (n - 2) : ℤ) =
      (catalanNumber n : ℤ) - 2 * (catalanNumber (n - 1) : ℤ) +
        (catalanNumber (n - 2) : ℤ) - 2 * (catalanNumber (n - 3) : ℤ) := by
  have hcat : (b K n (n - 2) : ℤ) =
      (catalanNumber n : ℤ) - 2 * (catalanNumber (n - 1) : ℤ) +
        (catalanNumber (n - 2) : ℤ) - 2 * (catalanNumber (n - 3) : ℤ) := by
    by_cases hn4 : n = 4
    · subst hn4
      rw [b_two K 4 (by omega)]
      have c1 : catalanNumber 1 = 1 := by simp [catalanNumber]
      have c2 : catalanNumber 2 = 2 := by
        have h := cat_succ 1; rw [c1] at h; change 3 * catalanNumber 2 = 6 at h; omega
      have c3 : catalanNumber 3 = 5 := by
        have h := cat_succ 2; rw [c2] at h; change 4 * catalanNumber 3 = 20 at h; omega
      have c4 : catalanNumber 4 = 14 := by
        have h := cat_succ 3; rw [c3] at h; change 5 * catalanNumber 4 = 70 at h; omega
      simp only [reduceSub, c1, c2, c3, c4]; omega
    · have hm := mathoverflow_280307 K n (n - 2) (by omega) (by omega)
      have hdiv : n / (n - 2) = 1 := by
        conv_lhs => arg 1; rw [show n = (n - 2) * 1 + 2 by omega]
        rw [mul_add_div (by omega), div_eq_of_lt (by omega), add_zero]
      have hmod : n % (n - 2) = 2 := by
        conv_lhs => arg 1; rw [show n = (n - 2) * 1 + 2 by omega]
        rw [mul_add_mod, mod_eq_of_lt (by omega)]
      rw [hdiv, hmod, sum_range_succ, sum_range_succ, sum_range_one] at hm
      have hr41 : raney 4 1 1 = 1 := by
        have := raney_mul_eq 4 1 1; simp at this; omega
      have hr42 : raney 4 2 1 = 2 := by
        have := raney_mul_eq 4 2 1; simp at this; omega
      have hr20 : raney 2 0 (n - 2 - 2) = 0 := by
        rw [show n - 2 - 2 = (n - 5) + 1 by omega]; exact raney_zM 2 _
      simp only [reduceMul, reduceAdd, Nat.sub_zero, Nat.sub_self, add_zero,
        show 2 - 1 = 1 from rfl, raney_zM, raney_zR, hr20, hr41, hr42,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero,
        sub_self, zero_add, one_mul, show n - 2 - 2 + 1 = n - 3 by omega,
        show n - 2 - 2 + 2 = n - 2 by omega] at hm
      obtain ⟨g1, g2, _⟩ := raney_two_catalan (n - 3) (by omega)
      obtain ⟨_, f2, f3⟩ := raney_two_catalan (n - 2) (by omega)
      rw [show n - 3 + 1 = n - 2 by omega] at g2
      rw [show n - 2 + 1 = n - 1 by omega] at f2 f3
      rw [show n - 2 + 2 = n by omega] at f3
      rw [hm, g1, g2, f2, f3]; ring
  refine ⟨?_, hcat⟩
  have hmul : ((n - 2) * (n - 1) * n * (n + 1)) * b K n (n - 2) =
      2 * (n - 3) * (17 * n ^ 2 - 48 * n + 40) * choose (2 * n - 6) (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have s1 := cat_succ (m + 1); have s2 := cat_succ (m + 2); have s3 := cat_succ (m + 3)
    have s0 := mul_cat (m + 1)
    simp only [show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 1 = m + 3 by omega, show 2 * (m + 4) - 6 = 2 * (m + 1) by omega] at hcat ⊢
    apply Int.ofNat.inj
    have z0 : ((m + 2 : ℕ) : ℤ) * (catalanNumber (m + 1) : ℤ) =
        (choose (2 * (m + 1)) (m + 1) : ℤ) := by exact_mod_cast s0
    have z1 : ((m + 3 : ℕ) : ℤ) * (catalanNumber (m + 2) : ℤ) =
        (2 * (2 * (m + 1) + 1) : ℤ) * (catalanNumber (m + 1) : ℤ) := by exact_mod_cast s1
    have z2 : ((m + 4 : ℕ) : ℤ) * (catalanNumber (m + 3) : ℤ) =
        (2 * (2 * (m + 2) + 1) : ℤ) * (catalanNumber (m + 2) : ℤ) := by exact_mod_cast s2
    have z3 : ((m + 5 : ℕ) : ℤ) * (catalanNumber (m + 4) : ℤ) =
        (2 * (2 * (m + 3) + 1) : ℤ) * (catalanNumber (m + 3) : ℤ) := by exact_mod_cast s3
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (show 48 * (m + 4) ≤ 17 * (m + 4) ^ 2 by
        have : 17 * (m + 4) ^ 2 = 48 * (m + 4) + (17 * m ^ 2 + 88 * m + 80) := by ring
        omega)]
    rw [hcat]
    push_cast
    let c0 := (catalanNumber (m + 1) : ℤ)
    let c1 := (catalanNumber (m + 2) : ℤ)
    let c2 := (catalanNumber (m + 3) : ℤ)
    let c3 := (catalanNumber (m + 4) : ℤ)
    let B := (choose (2 * (m + 1)) (m + 1) : ℤ)
    let M : ℤ := m
    have hz0 : (M + 2) * c0 = B := by simpa [M, c0, B] using z0
    have hz1 : (M + 3) * c1 = 2 * (2 * M + 3) * c0 := by simpa [M, c1, c0] using (by
      calc ((m + 3 : ℕ) : ℤ) * (catalanNumber (m + 2) : ℤ)
          = (2 * (2 * (m + 1) + 1) : ℤ) * (catalanNumber (m + 1) : ℤ) := z1
        _ = 2 * (2 * (m : ℤ) + 3) * (catalanNumber (m + 1) : ℤ) := by ring)
    have hz2 : (M + 4) * c2 = 2 * (2 * M + 5) * c1 := by simpa [M, c2, c1] using (by
      calc ((m + 4 : ℕ) : ℤ) * (catalanNumber (m + 3) : ℤ)
          = (2 * (2 * (m + 2) + 1) : ℤ) * (catalanNumber (m + 2) : ℤ) := z2
        _ = 2 * (2 * (m : ℤ) + 5) * (catalanNumber (m + 2) : ℤ) := by ring)
    have hz3 : (M + 5) * c3 = 2 * (2 * M + 7) * c2 := by simpa [M, c3, c2] using (by
      calc ((m + 5 : ℕ) : ℤ) * (catalanNumber (m + 4) : ℤ)
          = (2 * (2 * (m + 3) + 1) : ℤ) * (catalanNumber (m + 3) : ℤ) := z3
        _ = 2 * (2 * (m : ℤ) + 7) * (catalanNumber (m + 3) : ℤ) := by ring)
    have t3 : (M + 2) * (M + 3) * (M + 4) * (M + 5) * c3 =
        8 * (2 * M + 7) * (2 * M + 5) * (2 * M + 3) * B := by
      calc (M + 2) * (M + 3) * (M + 4) * (M + 5) * c3
          = (M + 2) * (M + 3) * (M + 4) * ((M + 5) * c3) := by ring
        _ = 2 * (2 * M + 7) * (M + 2) * (M + 3) * ((M + 4) * c2) := by rw [hz3]; ring
        _ = 4 * (2 * M + 7) * (2 * M + 5) * (M + 2) * ((M + 3) * c1) := by rw [hz2]; ring
        _ = 8 * (2 * M + 7) * (2 * M + 5) * (2 * M + 3) * ((M + 2) * c0) := by rw [hz1]; ring
        _ = _ := by rw [hz0]
    have t2 : (M + 2) * (M + 3) * (M + 4) * (M + 5) * c2 =
        4 * (M + 5) * (2 * M + 5) * (2 * M + 3) * B := by
      calc (M + 2) * (M + 3) * (M + 4) * (M + 5) * c2
          = (M + 2) * (M + 3) * (M + 5) * ((M + 4) * c2) := by ring
        _ = 2 * (M + 5) * (2 * M + 5) * (M + 2) * ((M + 3) * c1) := by rw [hz2]; ring
        _ = 4 * (M + 5) * (2 * M + 5) * (2 * M + 3) * ((M + 2) * c0) := by rw [hz1]; ring
        _ = _ := by rw [hz0]
    have t1 : (M + 2) * (M + 3) * (M + 4) * (M + 5) * c1 =
        2 * (M + 4) * (M + 5) * (2 * M + 3) * B := by
      calc (M + 2) * (M + 3) * (M + 4) * (M + 5) * c1
          = (M + 2) * (M + 4) * (M + 5) * ((M + 3) * c1) := by ring
        _ = 2 * (M + 4) * (M + 5) * (2 * M + 3) * ((M + 2) * c0) := by rw [hz1]; ring
        _ = _ := by rw [hz0]
    have t0 : (M + 2) * (M + 3) * (M + 4) * (M + 5) * c0 = (M + 3) * (M + 4) * (M + 5) * B := by
      calc (M + 2) * (M + 3) * (M + 4) * (M + 5) * c0
          = (M + 3) * (M + 4) * (M + 5) * ((M + 2) * c0) := by ring
        _ = _ := by rw [hz0]
    change (M + 2) * (M + 3) * (M + 4) * (M + 5) * (c3 - 2 * c2 + c1 - 2 * c0) =
      2 * (M + 1) * (17 * (M + 4) ^ 2 - 48 * (M + 4) + 40) * B
    calc (M + 2) * (M + 3) * (M + 4) * (M + 5) * (c3 - 2 * c2 + c1 - 2 * c0)
        = (M + 2) * (M + 3) * (M + 4) * (M + 5) * c3 -
            2 * ((M + 2) * (M + 3) * (M + 4) * (M + 5) * c2) +
            (M + 2) * (M + 3) * (M + 4) * (M + 5) * c1 -
            2 * ((M + 2) * (M + 3) * (M + 4) * (M + 5) * c0) := by ring
      _ = 2 * (M + 1) * (17 * (M + 4) ^ 2 - 48 * (M + 4) + 40) * B := by
          rw [t3, t2, t1, t0]; ring
  have hpos : 0 < (n - 2) * (n - 1) * n * (n + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  rw [← hmul, Nat.mul_div_cancel_left _ hpos]

end Mathoverflow280307

theorem OMA.solution : type_of% @OMA.S_mo_280307.main :=
  fun K _ n hn => (Mathoverflow280307.b_sub_one K n hn).1
