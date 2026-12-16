import OMAStatements.S_erdos_374
import Mathlib

-- Reduction erdos-374.R1 of Erdős Problem 374
-- Credit: @PhantasticUniverse

/-!
# Reduction of Erdős Problem 374 following Yudin (arXiv:2610.01899)

Erdős Problem 374 asks whether `|D_6 ∩ {1, …, n}| ≫ n`, where `F(m)` is the least `k ≥ 2`
such that `m!` is the largest factor in a product of `k` distinct positive factorials forming a
perfect square, and `D_6 = {m : F(m) = 6}`.

Following Fedir Yudin (*Square products of factorials and a conjecture of Erdős and Graham*,
`arXiv:2610.01899`, October 2026), we restrict to integers `m = a * p ∈ [1, n]` where `a ≥ 2`
lies in the set
`R = {a ≥ 2 : ∀ c t, 1 ≤ t → t < a → ¬ IsSquare (a * t * c!)}`,
`p` is a prime with `p > a + 1` and `p > n^{1 - ε/2}`, and the squarefree part of `m - 1` has
a prime factor exceeding `n^{3ε}`.

For every such `m = a * p`, the Erdős–Graham identity
`(a - 1)! * a! * (p - 1)! * p! * (m - 1)! * m! = ((a - 1)! * (p - 1)! * (m - 1)! * m)^2`
gives `F(m) ≤ 6`.

This reduction splits `OMA.S_erdos_374.main` into three hypotheses:
* `H1` (Yudin Lemma 7.1): `R` has positive lower density (elementary).
* `H2` (Yudin Lemma 7.2 & Proposition 7.3): any positive-lower-density set `A ⊆ {a ≥ 2}`
  supplies `≫ n` integers `m = a * p ≤ n` with `a ∈ A`, `p` prime, `p > max (a + 1) (n^{1 - ε/2})`,
  and `s(m - 1)` having a prime factor `> n^{3ε}` (elementary via Chebyshev + Rankin's trick).
* `H3` (Yudin Corollary 6.2 & Section 7.1): for small fixed `ε > 0`, at most `o(n)` such integers
  `m = a * p` with `a ∈ R` admit a `< 6`-factor square factorial representation (proved in
  `arXiv:2610.01899` via Matomäki–Radziwiłł–Shao–Tao–Teräväinen, the Weil bound, and the large
  sieve, together with the `R`-obstruction ruling out unit-block representations).
-/

open scoped Classical

namespace OMA.R_erdos_374_R1

/-- Yudin Lemma 7.1: the set `R = {a ≥ 2 : ∀ c t, 1 ≤ t → t < a → ¬ IsSquare (a * t * c!)}`
has positive lower density. -/
def H1 : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Z : ℕ in Filter.atTop,
    κ * (Z : ℝ) ≤ (((Finset.Icc 2 Z).filter fun a =>
      ∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)).card : ℝ)

/-- Yudin Lemma 7.2 & Proposition 7.3: any set `A ⊆ ℕ` of integers `≥ 2` with positive lower
density supplies, for every sufficiently small `ε > 0`, at least `c * n` integers `m = a * p`
in `[1, n]` with `a ∈ A`, `p` prime, `a + 1 < p`, `n^{1 - ε/2} < p`, and `s(m - 1)` divisible by
a prime `q > n^{3ε}`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Z : ℕ in Filter.atTop,
      κ * (Z : ℝ) ≤ (((Finset.Icc 2 Z).filter fun a => a ∈ A).card : ℝ)) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ≤ (((Finset.Icc 1 n).filter fun m =>
          ∃ a p : ℕ, a ∈ A ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧
            (n : ℝ) ^ (1 - ε / 2) < (p : ℝ) ∧
            ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧
              Odd (padicValNat q (m - 1))).card : ℝ)

/-- Yudin Corollary 6.2 & Section 7.1: for every sufficiently small `ε > 0` and every `δ > 0`,
for all large `n`, at most `δ * n` integers `m = a * p ∈ [1, n]` with `a ∈ R`, `p` prime,
`a + 1 < p`, `n^{1 - ε/2} < p`, and `P(s(m - 1)) > n^{3ε}` admit a square product of
`k ∈ {2, 3, 4, 5}` distinct positive factorials ending at `m`. -/
def H3 : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in Filter.atTop,
      (((Finset.Icc 1 n).filter fun m =>
        ∃ a p : ℕ, 2 ≤ a ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧
          (n : ℝ) ^ (1 - ε / 2) < (p : ℝ) ∧
          (∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧
            Odd (padicValNat q (m - 1))) ∧
          (∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)) ∧
          (∃ k : ℕ, 2 ≤ k ∧ k < 6 ∧ ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 0 < f i) ∧
            (∃ _ : 0 < k, f ⟨k - 1, by omega⟩ = m) ∧ IsSquare (∏ i, (f i).factorial))).card : ℝ) ≤
        δ * (n : ℝ)

lemma exists_six_rep {a p : ℕ} (ha : 2 ≤ a) (hp : a + 1 < p) :
    2 ≤ 6 ∧ ∃ f : Fin 6 → ℕ, StrictMono f ∧ (∀ i, 0 < f i) ∧
      (∃ _ : 0 < 6, f ⟨6 - 1, by omega⟩ = a * p) ∧ IsSquare (∏ i, (f i).factorial) := by
  have hm_ge : p + 1 < a * p := by nlinarith
  let f : Fin 6 → ℕ := ![a - 1, a, p - 1, p, a * p - 1, a * p]
  refine ⟨by omega, f, ?_, ?_, ⟨by omega, by simp [f]⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i
    fin_cases i <;> simp [f] <;> omega
  · refine ⟨(a - 1).factorial * (p - 1).factorial * (a * p - 1).factorial * (a * p), ?_⟩
    have ha_fac : a.factorial = a * (a - 1).factorial := by
      cases a with | zero => omega | succ k => simp [Nat.factorial_succ]
    have hp_fac : p.factorial = p * (p - 1).factorial := by
      cases p with | zero => omega | succ k => simp [Nat.factorial_succ]
    have hm_fac : (a * p).factorial = (a * p) * (a * p - 1).factorial :=
      (Nat.mul_factorial_pred (by nlinarith : a * p ≠ 0)).symm
    simp only [Fin.prod_univ_six, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ha_fac, hp_fac, hm_fac]
    ring

lemma F_eq_six_of_not_lt_six {a p : ℕ} (ha : 2 ≤ a) (hp : a + 1 < p)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k < 6 ∧ ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 0 < f i) ∧
      (∃ _ : 0 < k, f ⟨k - 1, by omega⟩ = a * p) ∧ IsSquare (∏ i, (f i).factorial)) :
    OMA.S_erdos_374.F (a * p) = 6 := by
  have h6 := exists_six_rep ha hp
  have hle : OMA.S_erdos_374.F (a * p) ≤ 6 := Nat.sInf_le h6
  have hne : ({k : ℕ | 2 ≤ k ∧ ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 0 < f i) ∧
      (∃ h : 0 < k, f ⟨k - 1, by omega⟩ = a * p) ∧ IsSquare (∏ i, (f i).factorial)}).Nonempty :=
    ⟨6, h6⟩
  have hmem := Nat.sInf_mem hne
  by_contra hne6
  have hlt : OMA.S_erdos_374.F (a * p) < 6 := lt_of_le_of_ne hle hne6
  exact hno ⟨OMA.S_erdos_374.F (a * p), hmem.1, hlt, hmem.2⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_374.main := by
  intro h1 h2 h3
  set R : Set ℕ := {a : ℕ | 2 ≤ a ∧ ∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)}
  have hR_ge2 : ∀ a ∈ R, 2 ≤ a := fun _ ha => ha.1
  have hR_dens : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Z : ℕ in Filter.atTop,
      κ * (Z : ℝ) ≤ (((Finset.Icc 2 Z).filter fun a => a ∈ R).card : ℝ) := by
    obtain ⟨κ, hκ, hEv⟩ := h1
    refine ⟨κ, hκ, hEv.mono fun Z hZ => ?_⟩
    have hEq : ((Finset.Icc 2 Z).filter fun a => a ∈ R) =
        ((Finset.Icc 2 Z).filter fun a =>
          ∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, R, Set.mem_ofPred_eq]
      tauto
    rw [hEq]
    exact hZ
  obtain ⟨ε₀, hε₀, hSup⟩ := h2 R hR_ge2 (by convert hR_dens)
  obtain ⟨ε₁, hε₁, hExc⟩ := h3
  set ε : ℝ := min ε₀ ε₁
  have hε_pos : 0 < ε := lt_min hε₀ hε₁
  obtain ⟨c, hc, hEvSup⟩ := hSup ε hε_pos (min_le_left ε₀ ε₁)
  have hEvExc := hExc ε hε_pos (min_le_right ε₀ ε₁) (c / 2) (by linarith)
  refine ⟨c / 2, by linarith, ?_⟩
  filter_upwards [hEvSup, hEvExc] with n hS hE
  set Good := (Finset.Icc 1 n).filter fun m =>
    ∃ a p : ℕ, a ∈ R ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧
      (n : ℝ) ^ (1 - ε / 2) < (p : ℝ) ∧
      ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧
        Odd (padicValNat q (m - 1))
  set Bad := (Finset.Icc 1 n).filter fun m =>
    ∃ a p : ℕ, 2 ≤ a ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧
      (n : ℝ) ^ (1 - ε / 2) < (p : ℝ) ∧
      (∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧
        Odd (padicValNat q (m - 1))) ∧
      (∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)) ∧
      (∃ k : ℕ, 2 ≤ k ∧ k < 6 ∧ ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 0 < f i) ∧
        (∃ _ : 0 < k, f ⟨k - 1, by omega⟩ = m) ∧ IsSquare (∏ i, (f i).factorial))
  set D6 := (Finset.Icc 1 n).filter (fun m => OMA.S_erdos_374.F m = 6)
  have hsub : Good \ Bad ⊆ D6 := by
    intro m hm
    obtain ⟨hG, hnB⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hmIcc, a, p, haR, hp, rfl, hap, hpn, hq⟩ := Finset.mem_filter.mp hG
    refine Finset.mem_filter.mpr ⟨hmIcc, ?_⟩
    apply F_eq_six_of_not_lt_six haR.1 hap
    rintro ⟨k, hk2, hk6, f, hf_s, hf_p, hf_l, hf_sq⟩
    exact hnB (Finset.mem_filter.mpr ⟨hmIcc, a, p, haR.1, hp, rfl, hap, hpn, hq, haR.2,
      k, hk2, hk6, f, hf_s, hf_p, hf_l, hf_sq⟩)
  have hcard : (Good.card : ℝ) - (Bad.card : ℝ) ≤ (D6.card : ℝ) := by
    have h1 : Good.card ≤ (Good \ Bad).card + Bad.card := by
      have := Finset.card_sdiff_add_card_inter Good Bad
      have hle : (Good ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : (Good \ Bad).card ≤ D6.card := Finset.card_le_card hsub
    have h3 : Good.card ≤ D6.card + Bad.card := by omega
    have h3R : (Good.card : ℝ) ≤ (D6.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast h3
    linarith
  linarith

end OMA.R_erdos_374_R1
