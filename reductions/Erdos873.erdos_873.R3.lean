import FormalConjectures.ErdosProblems.«873»

/-!
# Small-term split and pairwise-lcm-growth reduction of Erdős Problem 873

Reduces `Erdos873.erdos_873` into two components:

1. `H1`: the counting decomposition. This holds for every strictly increasing positive sequence and
   every window length `k ≥ 2`.
   * If `X ≤ k`, then `F a X k = 0`, because `lcm ≥ a (i + k - 1) ≥ i + k ≥ k`.
   * Otherwise the windows counted by `F a X k` split into two groups. Fewer than
     `⌈X ^ δ⌉₊ - 1` windows start at a small term `a i < X ^ δ`, because `i + 1 ≤ a i`. The
     remaining windows are core windows for any shorter length `k₀ ≤ k`. A core window starts at
     a large term `X ^ δ ≤ a i` and satisfies the pairwise lcm growth inequality
     `a i * a (i + 1) < X * (a (i + 1) - a i)`. This inequality holds because
     `gcd (a i) (a (i + 1))` divides the gap `a (i + 1) - a i`, and `lcm (a i) (a (i + 1))`
     divides the window lcm, which is `< X`.
2. `H2`: the large-start, large-gap core. For every `δ > 0`, some `k₀` keeps the number of core
   windows at most `X ^ δ` for all `X ≥ 1`.

`main` chooses `δ = ε / 2` and boosts `k` to `max k₀ (max 2 ⌈2 ^ (2 / ε)⌉₊)`. Small `X` then
give `F = 0`. Large `X` satisfy `X ^ (ε / 2) ≥ 2`, so the total stays below
`2 · X ^ (ε / 2) ≤ X ^ ε`.

`H2` loses nothing. Its count is a subcount of `F a X k₀`, so `H2` follows from the target with
the same exponent.
-/

namespace OMA.R_Erdos873_erdos_873_R3

open scoped Classical

/-- A count bounded by a natural number that is below `Z` gives a strict `EReal` bound. -/
private theorem ereal_lt_of_le_nat {F : ℕ∞} {N : ℕ} {Z : ℝ} (hF : F ≤ (N : ℕ∞))
    (hN : (N : ℝ) < Z) : (F : EReal) < Z.toEReal := by
  have hF_ne_top : F ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hF
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hF_ne_top
  rw [← hr] at hF ⊢
  have hr_le : r ≤ N := Nat.cast_le.mp hF
  have hr_lt : (r : ℝ) < Z := lt_of_le_of_lt (by exact_mod_cast hr_le) hN
  change ((r : ℝ) : EReal) < ((Z : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr hr_lt

/-- Counting decomposition: for `k₀ ≤ k` and `k ≥ 2`, `F a X k` vanishes when `X ≤ k`. It is
always at most `(⌈X ^ δ⌉₊ - 1)` plus the number of `k₀`-core windows. A core window starts at a
term `≥ X ^ δ` and satisfies the pairwise lcm growth bound
`a i * a (i + 1) < X * (a (i + 1) - a i)`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (k₀ k : ℕ) (X δ : ℝ), 0 < a 0 → StrictMono a → k₀ ≤ k → 2 ≤ k → 0 < X →
    (X ≤ (k : ℝ) → Erdos873.F a X k = 0) ∧
    Erdos873.F a X k ≤ ((⌈X ^ δ⌉₊ - 1 + ((Finset.range ⌈X⌉₊).filter (fun i =>
        (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
        ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℕ∞)

/-- Large-start, large-gap core: for every `δ > 0`, some `k₀` makes the number of indices
`i < ⌈X⌉₊` with `lcm(a i, …, a (i + k₀ - 1)) < X`, `X ^ δ ≤ a i` and
`a i * a (i + 1) < X * (a (i + 1) - a i)` at most `X ^ δ`, for every `X ≥ 1`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (δ : ℝ), 0 < δ → 0 < a 0 → StrictMono a →
    ∃ k₀ : ℕ, ∀ X : ℝ, 1 ≤ X →
      ((((Finset.range ⌈X⌉₊).filter (fun i =>
        (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
        ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℝ) ≤ X ^ δ

theorem main : H1 → H2 → type_of% @Erdos873.erdos_873 := by
  intro h1 h2 a ε hε ha0 hmono
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨k₀, hk₀⟩ := h2 a (ε / 2) hδ ha0 hmono
  let T : ℕ := ⌈(2 : ℝ) ^ (2 / ε)⌉₊
  let K : ℕ := max k₀ (max 2 T)
  have hk₀K : k₀ ≤ K := le_max_left _ _
  have h2K : 2 ≤ K := le_trans (le_max_left 2 T) (le_max_right _ _)
  have hTK : T ≤ K := le_trans (le_max_right 2 T) (le_max_right _ _)
  refine ⟨K, fun X hX => ?_⟩
  have hXε : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  obtain ⟨hzero, hbound⟩ := h1 a k₀ K X (ε / 2) ha0 hmono hk₀K h2K hX
  by_cases hXK : X ≤ (K : ℝ)
  · rw [hzero hXK]
    have h0 : ((0 : ℕ∞) : EReal) = ((0 : ℝ) : EReal) := by simp
    rw [h0]
    exact EReal.coe_lt_coe_iff.mpr hXε
  · push Not at hXK
    have hTKR : (T : ℝ) ≤ (K : ℝ) := by exact_mod_cast hTK
    have hpow2 : (2 : ℝ) ^ (2 / ε) ≤ X := (Nat.le_ceil _).trans (hTKR.trans hXK.le)
    have hX1 : 1 ≤ X :=
      le_trans (Real.one_le_rpow (by norm_num) (by positivity)) hpow2
    have hY2 : 2 ≤ X ^ (ε / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hpow2 hδ.le
      rw [← Real.rpow_mul (by norm_num)] at h
      have he : 2 / ε * (ε / 2) = 1 := by field_simp
      rw [he, Real.rpow_one] at h
      exact h
    have hYY : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
      rw [← Real.rpow_add hX]; ring_nf
    have hcore := hk₀ X hX1
    apply ereal_lt_of_le_nat hbound
    have hceil1 : 1 ≤ ⌈X ^ (ε / 2)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
    have hsmall : ((⌈X ^ (ε / 2)⌉₊ - 1 : ℕ) : ℝ) < X ^ (ε / 2) := by
      rw [Nat.cast_sub hceil1, Nat.cast_one]
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ (ε / 2) by linarith)
      linarith
    rw [Nat.cast_add, hYY]
    nlinarith [hsmall, hcore, hY2]

end OMA.R_Erdos873_erdos_873_R3
