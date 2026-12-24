import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1
import Mathlib

-- Reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H4.R1.H1.R1.H1.R1 of step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H4.R1.H1.R1.H1
-- Credit: @meishijin10086

/-
# Multilinear cross-order Mahler disjointness and Kronecker-power monomial embedding (AF Theorem 4.1)

Splits `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H4.R1.H1.R1.H1` (cross-order `ℚ`-linear disjointness
of finite families of integer fiber polynomials across power-independent Mahler orders `q_i ≥ 2`,
Adamczewski–Faverjon 2017, Theorem 4.1 and Section 6) into:
1. `H1` (multilinear cross-order Mahler disjointness for polynomial-growth regular systems):
   for regular polynomial `(q_i)`-Mahler systems `(D_i, M_i)` with natural coefficients of
   polynomial growth across power-independent orders `q_i ≥ 2` at multiplicatively independent
   rational points `β_i ∈ (0, 1)` satisfying the fiberwise orbit non-vanishing hypothesis, any
   families of integer multilinear forms on equal-order fibers `t : Set.range q` whose fiber values
   are `ℚ`-linearly independent have `ℚ`-linearly independent cross-order products.
2. `H2` (single-block Kronecker-power Mahler monomial embedding): for any single regular
   bounded-coefficient polynomial `q`-Mahler system `(Q, A)` at `β ∈ (0, 1)` and any degree bound
   `d : ℕ`, all monomials of total degree at most `d` in the basis series appear simultaneously as
   coordinates of a single regular polynomial-growth `q`-Mahler system `(D, M)` with natural
   coefficients.

`main` chooses a uniform degree bound `d_i` for each block `i : Fin r` across all fiber polynomials,
embeds all block monomials up to degree `d_i` into a single regular `(q_i)`-Mahler system via `H2`,
factors every multi-block fiber monomial over `Σ i : {i : Fin r // q i = t.1}, Fin (n i.1)` into a
product of single-block monomials, aggregates coefficients fiberwise into integer multilinear forms
`lam t k`, and applies `H1`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1_H1_R1

open Filter Polynomial
open scoped BigOperators Topology

private noncomputable def blockExp {α : Type*} {n : α → ℕ}
    (E : (Σ i : α, Fin (n i)) →₀ ℕ) (i : α) : Fin (n i) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun u => E ⟨i, u⟩

private lemma blockExp_apply {α : Type*} {n : α → ℕ}
    (E : (Σ i : α, Fin (n i)) →₀ ℕ) (i : α) (u : Fin (n i)) :
    blockExp E i u = E ⟨i, u⟩ := by
  simp [blockExp]

private lemma blockExp_sum_le {α : Type*} [Fintype α] {n : α → ℕ}
    (E : (Σ i : α, Fin (n i)) →₀ ℕ) (i : α) :
    ((blockExp E i).sum fun _ k => k) ≤ (E.sum fun _ k => k) := by
  classical
  have h1 : ((blockExp E i).sum fun _ k => k) = ∑ u : Fin (n i), E ⟨i, u⟩ := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact blockExp_apply E i u
  have h2 : (E.sum fun _ k => k) = ∑ i' : α, ∑ u : Fin (n i'), E ⟨i', u⟩ := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma]
  rw [h1, h2]
  exact Finset.single_le_sum (f := fun i' : α => ∑ u : Fin (n i'), E ⟨i', u⟩)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma aeval_eq_sum_prod_blocks {α : Type*} [Fintype α] {n : α → ℕ}
    (v : ∀ i : α, Fin (n i) → ℝ)
    (U : MvPolynomial (Σ i : α, Fin (n i)) ℤ) :
    MvPolynomial.aeval (fun p : Σ i : α, Fin (n i) => v p.1 p.2) U =
      ∑ E ∈ U.support, ((MvPolynomial.coeff E U : ℤ) : ℝ) *
        ∏ i : α, ∏ u : Fin (n i), (v i u) ^ (blockExp E i u) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum U]
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp only [blockExp_apply]

/-- Multilinear cross-order `ℚ`-linear disjointness for regular polynomial-growth `(q_i)`-Mahler
systems across power-independent transformation orders `q_i ≥ 2` (Adamczewski–Faverjon 2017,
Theorem 4.1 and Section 6). -/
def H1 : Prop :=
  ∀ (r : ℕ) (q N B d : Fin r → ℕ) (β : Fin r → ℚ)
    (a : ∀ i : Fin r, Fin (N i) → ℕ → ℕ)
    (D : Fin r → Polynomial ℚ)
    (M : ∀ i : Fin r, Matrix (Fin (N i)) (Fin (N i)) (Polynomial ℚ)),
    (∃ i j : Fin r, q i ≠ q j) →
    (∀ i j : Fin r, q i ≠ q j → ∀ u v : ℕ, 0 < u → 0 < v → q i ^ u ≠ q j ^ v) →
    (∀ i, 2 ≤ q i) →
    (∀ i, 0 < β i ∧ β i < 1) →
    LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
    (∀ t : Set.range q,
      ∀ (coeff : ({i : Fin r // q i = t.1} → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e => ‖coeff e‖ * (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e, (∏ i : {i : Fin r // q i = t.1}, (β i.1 : ℝ) ^ e i) ^ (t.1 ^ l) • coeff e) ≠ 0) →
    (∀ i j l, a i j l ≤ B i * (l + 1) ^ (d i)) →
    (∀ i (j : Fin (N i)) (z : ℝ), |z| < 1 →
      (Polynomial.aeval z (D i)) * (∑' l : ℕ, (a i j l : ℝ) * z ^ l) =
        ∑ k : Fin (N i), (Polynomial.aeval z (M i j k)) *
          (∑' l : ℕ, (a i k l : ℝ) * (z ^ (q i)) ^ l)) →
    (∀ i (l : ℕ),
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (D i) ≠ 0 ∧
      Polynomial.eval ((β i) ^ ((q i) ^ l)) (M i).det ≠ 0) →
    ∀ (m : Set.range q → ℕ)
      (lam : ∀ t : Set.range q, Fin (m t) →
        (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)) → ℤ),
      (∀ t : Set.range q, LinearIndependent ℚ (fun k : Fin (m t) =>
        ∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
          (lam t k α : ℝ) *
            ∏ i : {i : Fin r // q i = t.1},
              (∑' l : ℕ, (a i.1 (α i) l : ℝ) * (β i.1 : ℝ) ^ l))) →
      LinearIndependent ℚ (fun idx : (∀ t : Set.range q, Fin (m t)) =>
        ∏ t : Set.range q,
          ∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
            (lam t (idx t) α : ℝ) *
              ∏ i : {i : Fin r // q i = t.1},
                (∑' l : ℕ, (a i.1 (α i) l : ℝ) * (β i.1 : ℝ) ^ l))

/-- Single-block Kronecker-power Mahler monomial embedding: all monomials of total degree at most
`d` in a regular bounded-coefficient polynomial `q`-Mahler system embed simultaneously as
coordinates of a single regular polynomial-growth `q`-Mahler system with natural coefficients. -/
def H2 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (n B' : ℕ) (β : ℚ) (c : Fin n → ℕ → ℕ) (Q : Polynomial ℚ)
      (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ t l, c t l ≤ B') →
      (∀ (t : Fin n) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
          ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) Q ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) A.det ≠ 0) →
      ∀ d : ℕ,
        ∃ (N B : ℕ) (a : Fin N → ℕ → ℕ) (D : Polynomial ℚ)
          (M : Matrix (Fin N) (Fin N) (Polynomial ℚ)),
          (∀ j l, a j l ≤ B * (l + 1) ^ d) ∧
          (∀ (j : Fin N) (z : ℝ), |z| < 1 →
            (Polynomial.aeval z D) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
              ∑ k : Fin N, (Polynomial.aeval z (M j k)) *
                (∑' l : ℕ, (a k l : ℝ) * (z ^ q) ^ l)) ∧
          (∀ l : ℕ,
            Polynomial.eval (β ^ (q ^ l)) D ≠ 0 ∧
            Polynomial.eval (β ^ (q ^ l)) M.det ≠ 0) ∧
          (∀ e : Fin n →₀ ℕ, (e.sum fun _ k => k) ≤ d →
            ∃ j : Fin N, ∀ z : ℝ, |z| < 1 →
              (∏ t : Fin n, (∑' l : ℕ, (c t l : ℝ) * z ^ l) ^ (e t)) =
                ∑' l : ℕ, (a j l : ℝ) * z ^ l)

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1.H1 := by
  classical
  intro h1 h2 r q n B' β c Q A hne hsep hq2 hβ hlog horbit hbd _hind hmah hreg m P hPli
  let dmax : ℕ :=
    Finset.univ.sup fun t : Set.range q =>
      Finset.univ.sup fun k : Fin (m t) => (P t k).totalDegree
  let d : Fin r → ℕ := fun _ => dmax
  have hlin := fun i : Fin r =>
    h2 (q i) (hq2 i) (n i) (B' i) (β i) (c i) (Q i) (A i) (hβ i).1 (hβ i).2
      (hbd i) (hmah i) (hreg i) (d i)
  choose N B a D M ha_bd ha_mah ha_reg ha_mono using hlin
  have hβ_abs : ∀ i : Fin r, |(β i : ℝ)| < 1 := by
    intro i
    have h0 : (0 : ℝ) < (β i : ℝ) := by exact_mod_cast (hβ i).1
    have h1' : (β i : ℝ) < 1 := by exact_mod_cast (hβ i).2
    exact abs_lt.mpr ⟨by linarith, h1'⟩
  have hE_coord : ∀ (t : Set.range q) (k : Fin (m t))
      (E : (Σ i : {i : Fin r // q i = t.1}, Fin (n i.1)) →₀ ℕ),
      E ∈ (P t k).support →
      ∀ i : {i : Fin r // q i = t.1},
        ∃ j : Fin (N i.1),
          (∏ u : Fin (n i.1), (∑' l : ℕ, (c i.1 u l : ℝ) * (β i.1 : ℝ) ^ l) ^ (blockExp E i u)) =
            ∑' l : ℕ, (a i.1 j l : ℝ) * (β i.1 : ℝ) ^ l := by
    intro t k E hE i
    have hdeg1 : (E.sum fun _ s => s) ≤ (P t k).totalDegree := MvPolynomial.le_totalDegree hE
    have hdeg2 : (P t k).totalDegree ≤ Finset.univ.sup fun k' : Fin (m t) => (P t k').totalDegree :=
      Finset.le_sup (f := fun k' : Fin (m t) => (P t k').totalDegree) (Finset.mem_univ k)
    have hdeg3 : (Finset.univ.sup fun k' : Fin (m t) => (P t k').totalDegree) ≤ dmax :=
      Finset.le_sup
        (f := fun t' : Set.range q => Finset.univ.sup fun k' : Fin (m t') => (P t' k').totalDegree)
        (Finset.mem_univ t)
    have hble : ((blockExp E i).sum fun _ s => s) ≤ d i.1 :=
      (blockExp_sum_le E i).trans (hdeg1.trans (hdeg2.trans hdeg3))
    obtain ⟨j, hj⟩ := ha_mono i.1 (blockExp E i) hble
    exact ⟨j, hj (β i.1 : ℝ) (hβ_abs i.1)⟩
  choose αOf hαOf using hE_coord
  let lam : ∀ t : Set.range q, Fin (m t) →
      (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)) → ℤ :=
    fun t k α =>
      ∑ E ∈ (P t k).support.attach.filter (fun E => (fun i => αOf t k E.1 E.2 i) = α),
        MvPolynomial.coeff E.1 (P t k)
  have hfiber_eq : ∀ (t : Set.range q) (k : Fin (m t)),
      MvPolynomial.aeval
        (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) =>
          ∑' l : ℕ, (c p.1.1 p.2 l : ℝ) * (β p.1.1 : ℝ) ^ l) (P t k) =
      ∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
        (lam t k α : ℝ) *
          ∏ i : {i : Fin r // q i = t.1},
            (∑' l : ℕ, (a i.1 (α i) l : ℝ) * (β i.1 : ℝ) ^ l) := by
    intro t k
    rw [aeval_eq_sum_prod_blocks
      (fun (i : {i : Fin r // q i = t.1}) (u : Fin (n i.1)) =>
        ∑' l : ℕ, (c i.1 u l : ℝ) * (β i.1 : ℝ) ^ l) (P t k)]
    dsimp [lam]
    simp_rw [Int.cast_sum, Finset.sum_mul]
    have hinner :
        (∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
          ∑ E ∈ (P t k).support.attach.filter (fun E => (fun i => αOf t k E.1 E.2 i) = α),
            ((MvPolynomial.coeff E.1 (P t k) : ℤ) : ℝ) *
              ∏ i : {i : Fin r // q i = t.1},
                (∑' l : ℕ, (a i.1 (α i) l : ℝ) * (β i.1 : ℝ) ^ l)) =
        ∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
          ∑ E ∈ (P t k).support.attach.filter (fun E => (fun i => αOf t k E.1 E.2 i) = α),
            ((MvPolynomial.coeff E.1 (P t k) : ℤ) : ℝ) *
              ∏ i : {i : Fin r // q i = t.1},
                (∑' l : ℕ, (a i.1 (αOf t k E.1 E.2 i) l : ℝ) * (β i.1 : ℝ) ^ l) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun E hE => by
        rw [← (Finset.mem_filter.mp hE).2]
    rw [hinner, ← Finset.sum_biUnion]
    · have hbi : (Finset.univ.biUnion fun α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)) =>
          (P t k).support.attach.filter fun E => (fun i => αOf t k E.1 E.2 i) = α) =
          (P t k).support.attach := by
        ext E; simp
      rw [hbi, ← Finset.sum_attach (P t k).support]
      refine Finset.sum_congr rfl fun E _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact hαOf t k E.1 E.2 i
    · intro α₁ _ α₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_filter]
      intro E _ h1' h2'
      exact hne (h1'.symm.trans h2')
  have hval_li : ∀ t : Set.range q, LinearIndependent ℚ (fun k : Fin (m t) =>
      ∑ α : (∀ i : {i : Fin r // q i = t.1}, Fin (N i.1)),
        (lam t k α : ℝ) *
          ∏ i : {i : Fin r // q i = t.1},
            (∑' l : ℕ, (a i.1 (α i) l : ℝ) * (β i.1 : ℝ) ^ l)) := by
    intro t
    simpa only [← hfiber_eq t] using hPli t
  have hprod := h1 r q N B d β a D M hne hsep hq2 hβ hlog horbit ha_bd ha_mah ha_reg m lam hval_li
  simpa only [hfiber_eq] using hprod

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1_H1_R1
