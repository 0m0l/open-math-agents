import OMAStatements.S_mo_398280

/-!
# Reduction of MathOverflow 398280: generation by weight-one Eisenstein series

We split the statement into four independent theorems:
- `H1`: Weight-2 modular forms on `Γ(N)` (`N ≥ 3`) are spanned by pairwise products of weight-1
  Eisenstein series.
- `H2`: Weight-3 modular forms on `Γ(N)` (`N ≥ 3`) are spanned by triple products of weight-1
  Eisenstein series.
- `H3`: Multiplication `M₂(Γ(N)) × Mₖ(Γ(N)) → Mₖ₊₂(Γ(N))` is surjective on `q`-expansions for
  all `N ≥ 3` and `k ≥ 2` (by Mumford's theorem on `X(N)`, since `deg(L²) = 2g - 2 + c ≥ 2g + 2`).
- `H4`: Existence of a weight-1 cusp form on `Γ(23)` outside the span of weight-1 Eisenstein series.

The reduction proves the graded multiplication closure of `degreeProducts N k` and performs
two-step induction from weights `2` and `3` to all weights `k ≥ 2`.
-/

namespace OMA.R_mo_398280_R1

open OMA.S_mo_398280 (level eis degreeProducts)

/-- Weight-2 modular forms on `Γ(N)` (`N ≥ 3`) have `q`-expansions in the span of pairwise
products of weight-1 Eisenstein series. -/
def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ f : ModularForm (level N) 2,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 2)

/-- Weight-3 modular forms on `Γ(N)` (`N ≥ 3`) have `q`-expansions in the span of triple
products of weight-1 Eisenstein series. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

/-- For `N ≥ 3` and `k ≥ 2`, every weight-`(k + 2)` modular form on `Γ(N)` has its `q`-expansion
in the span of products of `q`-expansions of weight-2 and weight-`k` modular forms on `Γ(N)`. -/
def H3 : Prop :=
  ∀ N k : ℕ, 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) ((k + 2 : ℕ) : ℤ),
    UpperHalfPlane.qExpansion (N : ℝ) f ∈
      Submodule.span ℂ {P : PowerSeries ℂ |
        ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) (k : ℤ)),
          P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h}

/-- There exists a weight-1 cusp form on `Γ(23)` whose `q`-expansion does not lie in the span
of weight-1 Eisenstein series. -/
def H4 : Prop :=
  ∃ f : CuspForm (level 23) 1,
    UpperHalfPlane.qExpansion 23 f ∉ Submodule.span ℂ (degreeProducts 23 1)

lemma mul_mem_degreeProducts {N a b : ℕ} {P Q : PowerSeries ℂ}
    (hP : P ∈ degreeProducts N a) (hQ : Q ∈ degreeProducts N b) :
    P * Q ∈ degreeProducts N (a + b) := by
  rcases hP with ⟨u, rfl⟩
  rcases hQ with ⟨v, rfl⟩
  refine ⟨Fin.addCases u v, ?_⟩
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [Fin.addCases_left]
  · apply Finset.prod_congr rfl
    intro j _
    simp [Fin.addCases_right]

lemma mul_mem_span_degreeProducts {N a b : ℕ} {P Q : PowerSeries ℂ}
    (hP : P ∈ Submodule.span ℂ (degreeProducts N a))
    (hQ : Q ∈ Submodule.span ℂ (degreeProducts N b)) :
    P * Q ∈ Submodule.span ℂ (degreeProducts N (a + b)) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    induction hQ using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (mul_mem_degreeProducts hx hy)
    | zero =>
      simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero =>
    simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

lemma all_weights_of_base_and_step (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ N k : ℕ, 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) (k : ℤ),
      UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N k) := by
  intro N k hN
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk f
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => exact h1 N hN f
    | 3 => exact h2 N hN f
    | m + 4 =>
      have hm : 2 ≤ m + 2 := by omega
      have hmem := h3 N (m + 2) hN hm f
      have hsub :
          Submodule.span ℂ {P : PowerSeries ℂ |
            ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) ((m + 2 : ℕ) : ℤ)),
              P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h} ≤
          Submodule.span ℂ (degreeProducts N (m + 4)) := by
        rw [Submodule.span_le]
        rintro P ⟨g, h, rfl⟩
        have hg : UpperHalfPlane.qExpansion (N : ℝ) g ∈ Submodule.span ℂ (degreeProducts N 2) :=
          h1 N hN g
        have hh : UpperHalfPlane.qExpansion (N : ℝ) h ∈ Submodule.span ℂ (degreeProducts N (m + 2)) :=
          ih (m + 2) (by omega) hm h
        have hmul := mul_mem_span_degreeProducts hg hh
        rwa [show 2 + (m + 2) = m + 4 by omega] at hmul
      exact hsub hmem

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_398280.main := by
  intro h1 h2 h3 h4
  exact ⟨all_weights_of_base_and_step h1 h2 h3, h4⟩

end OMA.R_mo_398280_R1
