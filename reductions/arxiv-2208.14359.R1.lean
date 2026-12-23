import OMAStatements.S_arxiv_2208_14359

-- Credit: @dynamicwebpaige

/-!
# Legendre Reduction of Conjecture C3 on Diophantine Approximation

Reduction of `OMA.S_arxiv_2208_14359.main` (Conjecture C3 on logarithmically normalized
Diophantine approximation of algebraic reals of degree greater than 2, arXiv:2208.14359)
into two disjoint regimes based on whether the approximating rational is a continued-fraction
convergent of `a`:

* `H1`: Sequences whose terms are never continued-fraction convergents of `a`
  (unconditionally provable via Legendre's theorem of 1798).
* `H2`: Sequences consisting exclusively of continued-fraction convergents of `a`
  (the open core of Conjecture C3).

Any approximating sequence `(A, B)` is partitioned into convergent indices and non-convergent
indices; handling the finite/infinite cases via tail shifts and `Nat.nth` monotone enumerations
combines `H1` and `H2` to establish `OMA.S_arxiv_2208_14359.main`.
-/

namespace OMA.R_arxiv_2208_14359_R1

open Filter

/-- Non-convergent regime: for any algebraic real `a` of degree greater than 2 and any sequence
`A n / B n → a` with positive denominators whose terms are never continued-fraction convergents
of `a`, the normalized error `|a - A n / B n| * B n ^ 2 * log (B n)` diverges to infinity. -/
def H1 : Prop :=
  ∀ a : ℝ, IsAlgebraic ℚ a → 2 < (minpoly ℚ a).natDegree →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Filter.Tendsto (OMA.S_arxiv_2208_14359.approximation A B) Filter.atTop (nhds a) →
        (∀ n, ¬ ∃ k : ℕ,
          OMA.S_arxiv_2208_14359.approximation A B n = (GenContFract.of a).convs k) →
          Filter.Tendsto (fun n : ℕ =>
            |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 *
              Real.log (B n : ℝ))
            Filter.atTop Filter.atTop

/-- Convergent regime: for any algebraic real `a` of degree greater than 2 and any sequence
`A n / B n → a` with positive denominators consisting solely of continued-fraction convergents
of `a`, the normalized error `|a - A n / B n| * B n ^ 2 * log (B n)` diverges to infinity. -/
def H2 : Prop :=
  ∀ a : ℝ, IsAlgebraic ℚ a → 2 < (minpoly ℚ a).natDegree →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Filter.Tendsto (OMA.S_arxiv_2208_14359.approximation A B) Filter.atTop (nhds a) →
        (∀ n, ∃ k : ℕ,
          OMA.S_arxiv_2208_14359.approximation A B n = (GenContFract.of a).convs k) →
          Filter.Tendsto (fun n : ℕ =>
            |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 *
              Real.log (B n : ℝ))
            Filter.atTop Filter.atTop

/-- If a finite set of natural numbers is given, all sufficiently large indices lie outside it. -/
lemma exists_forall_ge_not_mem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∉ S := by
  classical
  refine ⟨hS.toFinset.sup id + 1, fun n hn hmem => ?_⟩
  have hle : n ≤ hS.toFinset.sup id := Finset.le_sup (f := id) (hS.mem_toFinset.mpr hmem)
  omega

/-- Divergence of a shifted tail `n ↦ f (n + N)` implies divergence of `f`. -/
lemma tendsto_atTop_of_shift {f : ℕ → ℝ} (N : ℕ)
    (h : Tendsto (fun n : ℕ => f (n + N)) atTop atTop) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop] at h ⊢
  intro b
  obtain ⟨M, hM⟩ := h b
  refine ⟨M + N, fun n hn => ?_⟩
  have hsub : M ≤ n - N := by omega
  have hadd : n - N + N = n := by omega
  simpa [hadd] using hM (n - N) hsub

/-- If `ℕ` is partitioned by an infinite predicate `P` and its infinite complement `¬ P`, and
`f` diverges to `+∞` along both monotone enumerations `Nat.nth P` and `Nat.nth (¬ P ·)`, then
`f` diverges to `+∞` on all of `ℕ`. -/
lemma tendsto_atTop_of_infinite_partition {f : ℕ → ℝ} {P : ℕ → Prop}
    (hP : {n : ℕ | P n}.Infinite) (hnP : {n : ℕ | ¬ P n}.Infinite)
    (hfP : Tendsto (fun k : ℕ => f (Nat.nth P k)) atTop atTop)
    (hfnP : Tendsto (fun k : ℕ => f (Nat.nth (fun n => ¬ P n) k)) atTop atTop) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop] at hfP hfnP ⊢
  intro b
  obtain ⟨N₁, hN₁⟩ := hfP b
  obtain ⟨N₂, hN₂⟩ := hfnP b
  have hmonoP : StrictMono (Nat.nth P) := Nat.nth_strictMono hP
  have hmononP : StrictMono (Nat.nth (fun n => ¬ P n)) := Nat.nth_strictMono hnP
  refine ⟨max (Nat.nth P N₁) (Nat.nth (fun n => ¬ P n) N₂), fun n hn => ?_⟩
  by_cases hPn : P n
  · have hmem : n ∈ Set.range (Nat.nth P) := by
      rw [Nat.range_nth_of_infinite hP]
      exact hPn
    obtain ⟨k, hk⟩ := hmem
    have hle : Nat.nth P N₁ ≤ Nat.nth P k := hk.symm ▸ (le_max_left _ _).trans hn
    have hkge : N₁ ≤ k := hmonoP.le_iff_le.mp hle
    simpa [hk] using hN₁ k hkge
  · have hmem : n ∈ Set.range (Nat.nth (fun m => ¬ P m)) := by
      rw [Nat.range_nth_of_infinite hnP]
      exact hPn
    obtain ⟨k, hk⟩ := hmem
    have hle : Nat.nth (fun m => ¬ P m) N₂ ≤ Nat.nth (fun m => ¬ P m) k :=
      hk.symm ▸ (le_max_right _ _).trans hn
    have hkge : N₂ ≤ k := hmononP.le_iff_le.mp hle
    simpa [hk] using hN₂ k hkge

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_14359.main := by
  intro h1 h2 a halg hdeg A B hB hlim
  let P : ℕ → Prop := fun n =>
    ∃ k : ℕ, OMA.S_arxiv_2208_14359.approximation A B n = (GenContFract.of a).convs k
  let f : ℕ → ℝ := fun n =>
    |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ)
  change Tendsto f atTop atTop
  rcases Set.finite_or_infinite {n : ℕ | P n} with hPfin | hPinf
  · obtain ⟨N, hN⟩ := exists_forall_ge_not_mem_of_finite hPfin
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
      tendsto_add_atTop_nat N
    have hlim' : Tendsto
        (OMA.S_arxiv_2208_14359.approximation (fun n => A (n + N)) (fun n => B (n + N)))
        atTop (nhds a) :=
      hlim.comp hshift
    have htail : Tendsto (fun n : ℕ => f (n + N)) atTop atTop :=
      h1 a halg hdeg (fun n => A (n + N)) (fun n => B (n + N))
        (fun n => hB (n + N)) hlim' (fun n => hN (n + N) (Nat.le_add_left N n))
    exact tendsto_atTop_of_shift N htail
  · rcases Set.finite_or_infinite {n : ℕ | ¬ P n} with hnPfin | hnPinf
    · obtain ⟨N, hN⟩ := exists_forall_ge_not_mem_of_finite hnPfin
      have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
        tendsto_add_atTop_nat N
      have hlim' : Tendsto
          (OMA.S_arxiv_2208_14359.approximation (fun n => A (n + N)) (fun n => B (n + N)))
          atTop (nhds a) :=
        hlim.comp hshift
      have htail : Tendsto (fun n : ℕ => f (n + N)) atTop atTop :=
        h2 a halg hdeg (fun n => A (n + N)) (fun n => B (n + N))
          (fun n => hB (n + N)) hlim'
          (fun n => not_not.mp (hN (n + N) (Nat.le_add_left N n)))
      exact tendsto_atTop_of_shift N htail
    · have hmonoP : StrictMono (Nat.nth P) := Nat.nth_strictMono hPinf
      have hmononP : StrictMono (Nat.nth (fun n => ¬ P n)) := Nat.nth_strictMono hnPinf
      have hlimP : Tendsto
          (OMA.S_arxiv_2208_14359.approximation (fun k => A (Nat.nth P k))
            (fun k => B (Nat.nth P k)))
          atTop (nhds a) :=
        hlim.comp hmonoP.tendsto_atTop
      have hlimnP : Tendsto
          (OMA.S_arxiv_2208_14359.approximation (fun k => A (Nat.nth (fun n => ¬ P n) k))
            (fun k => B (Nat.nth (fun n => ¬ P n) k)))
          atTop (nhds a) :=
        hlim.comp hmononP.tendsto_atTop
      have hfP : Tendsto (fun k : ℕ => f (Nat.nth P k)) atTop atTop :=
        h2 a halg hdeg (fun k => A (Nat.nth P k)) (fun k => B (Nat.nth P k))
          (fun k => hB (Nat.nth P k)) hlimP (fun k => Nat.nth_mem_of_infinite hPinf k)
      have hfnP : Tendsto (fun k : ℕ => f (Nat.nth (fun n => ¬ P n) k)) atTop atTop :=
        h1 a halg hdeg (fun k => A (Nat.nth (fun n => ¬ P n) k))
          (fun k => B (Nat.nth (fun n => ¬ P n) k))
          (fun k => hB (Nat.nth (fun n => ¬ P n) k)) hlimnP
          (fun k => Nat.nth_mem_of_infinite hnPinf k)
      exact tendsto_atTop_of_infinite_partition hPinf hnPinf hfP hfnP

end OMA.R_arxiv_2208_14359_R1
