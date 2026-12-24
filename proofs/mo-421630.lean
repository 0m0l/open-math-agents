import OMAStatements.S_mo_421630
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Disproof of MathOverflow 421630 (two-axiom minimal-step proofs in Mendelson's Frege system)

We prove that in Mendelson's three-axiom propositional Frege system `F`, every minimal-step proof
`π` with `a(π) = 2` axiom lines has at most `3` lines in total (indeed, exactly `3` lines: two
axiom lines and one modus ponens line). Specifically:

1. For any two axiom instances `α₁, α₂` of `F` with `α₁.size ≤ α₂.size`, there is a formula `ψ`
   such that the at-most-three-element set `{α₁, α₂, ψ}` is closed under modus ponens.
2. In any valid proof `π` with `axiomCount π = 2`, every line of `π` asserts a formula in this
   at-most-three-element closure `{α₁, α₂, ψ}`.
3. In any minimal-step proof `π`, no two distinct lines assert the same formula (otherwise either
   truncating at the first occurrence or deleting the second occurrence and redirecting later modus
   ponens references yields a strictly shorter valid proof).

Hence every minimal-step proof `π` of a formula `τ` with `axiomCount π = 2` satisfies
`π.length = 3` and `minSteps τ = 3`, so no sequence `{τ_n}` of tautologies can satisfy both
`minSteps (τ_n) → ∞` and the existence of minimal-step proofs `π_n` with `axiomCount π_n = 2`.
-/

namespace Mathoverflow421630

open OMA.S_mo_421630

/-- Syntactic size (number of constructors) of a propositional formula. -/
def formulaSize : Formula → ℕ
  | .var _ => 1
  | .neg φ => formulaSize φ + 1
  | .imp φ ψ => formulaSize φ + formulaSize ψ + 1

lemma formulaSize_pos (φ : Formula) : 1 ≤ formulaSize φ := by
  cases φ <;> simp [formulaSize]

/-- A set of formulas is closed under modus ponens if it contains `χ` whenever it contains both `φ`
and `φ ⇒ χ`. -/
def MpClosed (S : Set Formula) : Prop :=
  ∀ ⦃φ χ : Formula⦄, φ ∈ S → Formula.imp φ χ ∈ S → χ ∈ S

/-- Any two axiom instances `α₁, α₂` of `F` with `formulaSize α₁ ≤ formulaSize α₂` are contained in
a modus-ponens-closed set `{α₁, α₂, ψ}` of cardinality at most `3`. -/
lemma exists_mpClosed_triple_of_axioms {α₁ α₂ : Formula} (h₁ : IsAxiom α₁) (h₂ : IsAxiom α₂)
    (hsz : formulaSize α₁ ≤ formulaSize α₂) :
    ∃ ψ : Formula, MpClosed ({α₁, α₂, ψ} : Set Formula) := by
  cases h₂ with
  | ax1 B C =>
    by_cases hB : B = α₁
    · subst hB
      refine ⟨.imp C B, ?_⟩
      intro φ χ hφ hφχ
      have hmin : formulaSize B ≤ formulaSize φ := by
        rcases hφ with rfl | rfl | rfl <;> simp [formulaSize] <;> omega
      rcases hφχ with hEq | hEq | hEq
      · exfalso
        have hlt : formulaSize φ < formulaSize B := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
      · cases hEq
        exact Or.inr (Or.inr rfl)
      · cases hEq
        exact Or.inl rfl
    · refine ⟨α₁, ?_⟩
      intro φ χ hφ hφχ
      have hmin : formulaSize α₁ ≤ formulaSize φ := by
        rcases hφ with rfl | rfl | rfl
        · exact le_rfl
        · exact hsz
        · exact le_rfl
      rcases hφχ with hEq | hEq | hEq
      · exfalso
        have hlt : formulaSize φ < formulaSize α₁ := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
      · cases hEq
        exfalso
        rcases hφ with hEq' | hEq' | hEq'
        · exact hB hEq'
        · have : formulaSize B < formulaSize (.imp B (.imp C B)) := by
            simp [formulaSize]
            omega
          rw [← hEq'] at this
          exact lt_irrefl _ this
        · exact hB hEq'
      · exfalso
        have hlt : formulaSize φ < formulaSize α₁ := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
  | ax2 B C D =>
    by_cases hX : Formula.imp B (.imp C D) = α₁
    · rw [← hX]
      refine ⟨.imp (.imp B C) (.imp B D), ?_⟩
      intro φ χ hφ hφχ
      have hBpos := formulaSize_pos B
      have hDpos := formulaSize_pos D
      have hmin : formulaSize (.imp B (.imp C D)) ≤ formulaSize φ := by
        rcases hφ with rfl | rfl | rfl <;> simp [formulaSize] <;> omega
      rcases hφχ with hEq | hEq | hEq
      · exfalso
        have hlt : formulaSize φ < formulaSize (.imp B (.imp C D)) := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
      · cases hEq
        exact Or.inr (Or.inr rfl)
      · cases hEq
        exfalso
        simp [formulaSize] at hmin
        omega
    · refine ⟨α₁, ?_⟩
      intro φ χ hφ hφχ
      have hmin : formulaSize α₁ ≤ formulaSize φ := by
        rcases hφ with rfl | rfl | rfl
        · exact le_rfl
        · exact hsz
        · exact le_rfl
      rcases hφχ with hEq | hEq | hEq
      · exfalso
        have hlt : formulaSize φ < formulaSize α₁ := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
      · cases hEq
        exfalso
        rcases hφ with hEq' | hEq' | hEq'
        · exact hX hEq'
        · have : formulaSize (.imp B (.imp C D)) <
              formulaSize (.imp (.imp B (.imp C D)) (.imp (.imp B C) (.imp B D))) := by
            simp [formulaSize]
            omega
          rw [← hEq'] at this
          exact lt_irrefl _ this
        · exact hX hEq'
      · exfalso
        have hlt : formulaSize φ < formulaSize α₁ := by
          rw [← hEq]
          simp [formulaSize]
          omega
        omega
  | ax3 B C =>
    refine ⟨α₁, ?_⟩
    intro φ χ hφ hφχ
    have hmin : formulaSize α₁ ≤ formulaSize φ := by
      rcases hφ with rfl | rfl | rfl
      · exact le_rfl
      · exact hsz
      · exact le_rfl
    rcases hφχ with hEq | hEq | hEq
    · exfalso
      have hlt : formulaSize φ < formulaSize α₁ := by
        rw [← hEq]
        simp [formulaSize]
        omega
      omega
    · cases hEq
      exfalso
      rcases hφ with hEq' | hEq' | hEq'
      · rw [← hEq'] at h₁
        cases h₁
      · have : formulaSize (.imp (.neg C) (.neg B)) <
            formulaSize (.imp (.imp (.neg C) (.neg B)) (.imp (.imp (.neg C) B) C)) := by
          simp [formulaSize]
          omega
        rw [← hEq'] at this
        exact lt_irrefl _ this
      · rw [← hEq'] at h₁
        cases h₁
    · exfalso
      have hlt : formulaSize φ < formulaSize α₁ := by
        rw [← hEq]
        simp [formulaSize]
        omega
      omega

/-- Extract the two axiom formulas (ordered by syntactic size) from a valid proof with
`axiomCount π = 2`. -/
lemma exists_ordered_axioms {π : List ProofStep} {τ : Formula}
    (hπ : IsValidProof π τ) (hax : axiomCount π = 2) :
    ∃ α₁ α₂ : Formula,
      IsAxiom α₁ ∧ IsAxiom α₂ ∧ formulaSize α₁ ≤ formulaSize α₂ ∧
        ∀ (i : ℕ) (φ : Formula), π[i]? = some (.ax φ) → φ = α₁ ∨ φ = α₂ := by
  have hlen : (π.filter ProofStep.isAxiom).length = 2 := by
    simpa [axiomCount, List.countP_eq_length_filter] using hax
  obtain ⟨s₁, s₂, hfilt⟩ : ∃ s₁ s₂ : ProofStep, π.filter ProofStep.isAxiom = [s₁, s₂] := by
    rcases hf : π.filter ProofStep.isAxiom with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, rest⟩⟩⟩ <;>
      simp [hf] at hlen
    exact ⟨s₁, s₂, rfl⟩
  have hmem₁ : s₁ ∈ π.filter ProofStep.isAxiom := by simp [hfilt]
  have hmem₂ : s₂ ∈ π.filter ProofStep.isAxiom := by simp [hfilt]
  obtain ⟨hs₁_in, hs₁_ax⟩ := List.mem_filter.mp hmem₁
  obtain ⟨hs₂_in, hs₂_ax⟩ := List.mem_filter.mp hmem₂
  obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem hs₁_in
  obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem hs₂_in
  rw [← he₁] at hs₁_ax hfilt
  rw [← he₂] at hs₂_ax hfilt
  cases hs₁ : π[i₁] with
  | mp _ _ _ => simp [hs₁, ProofStep.isAxiom] at hs₁_ax
  | ax β₁ =>
    cases hs₂ : π[i₂] with
    | mp _ _ _ => simp [hs₂, ProofStep.isAxiom] at hs₂_ax
    | ax β₂ =>
      have hβ₁ : IsAxiom β₁ := hπ.1 i₁ (.ax β₁) (by simp [hi₁, hs₁])
      have hβ₂ : IsAxiom β₂ := hπ.1 i₂ (.ax β₂) (by simp [hi₂, hs₂])
      have hcover : ∀ (i : ℕ) (φ : Formula), π[i]? = some (.ax φ) → φ = β₁ ∨ φ = β₂ := by
        intro i φ hi
        have hmem : ProofStep.ax φ ∈ π := List.mem_of_getElem? hi
        have hmemf : ProofStep.ax φ ∈ π.filter ProofStep.isAxiom :=
          List.mem_filter.mpr ⟨hmem, rfl⟩
        rw [hfilt, hs₁, hs₂] at hmemf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemf
        rcases hmemf with h | h
        · cases h
          exact Or.inl rfl
        · cases h
          exact Or.inr rfl
      rcases le_total (formulaSize β₁) (formulaSize β₂) with hle | hle
      · exact ⟨β₁, β₂, hβ₁, hβ₂, hle, hcover⟩
      · refine ⟨β₂, β₁, hβ₂, hβ₁, hle, fun i φ hi => (hcover i φ hi).symm⟩

/-- Every line of a valid proof `π` lies in any modus-ponens-closed set containing all axiom lines
of `π`. -/
lemma formula_mem_of_mpClosed {π : List ProofStep} {τ : Formula} {S : Set Formula}
    (hπ : IsValidProof π τ) (hS : MpClosed S)
    (hax : ∀ (i : ℕ) (φ : Formula), π[i]? = some (.ax φ) → φ ∈ S) :
    ∀ (i : ℕ) (s : ProofStep), π[i]? = some s → s.formula ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro s hi
    have hstep := hπ.1 i s hi
    cases s with
    | ax φ => exact hax i φ hi
    | mp φ u v =>
      rcases hstep with ⟨hu, hv, s₁, s₂, hs₁, hs₂, heq⟩
      have h₁ : s₁.formula ∈ S := ih u hu s₁ hs₁
      have h₂ : Formula.imp s₁.formula φ ∈ S := heq ▸ ih v hv s₂ hs₂
      exact hS h₁ h₂

/-- Index redirection map when deleting line `j` in favor of an earlier identical line `i < j`. -/
def remapIdx (i j k : ℕ) : ℕ :=
  if k < j then k else if k = j then i else k - 1

/-- Apply `remapIdx i j` to the premise indices of a proof line (preserving its formula). -/
def remapStep (i j : ℕ) : ProofStep → ProofStep
  | .ax φ => .ax φ
  | .mp φ u v => .mp φ (remapIdx i j u) (remapIdx i j v)

lemma remapStep_formula (i j : ℕ) (s : ProofStep) : (remapStep i j s).formula = s.formula := by
  cases s <;> rfl

/-- Deleting a duplicate line `j` (whose formula already appeared at line `i < j`) yields a strictly
shorter valid proof of `τ`. -/
lemma exists_shorter_proof_of_dup {π : List ProofStep} {τ : Formula}
    (hπ : IsValidProof π τ) {i j : ℕ} (hij : i < j) (hj : j < π.length)
    (hdup : π[i].formula = π[j].formula) :
    ∃ π' : List ProofStep, IsValidProof π' τ ∧ π'.length < π.length := by
  rcases hπ with ⟨hsteps, slast, hlast, hτ⟩
  have hne : π ≠ [] := by
    intro h
    simp [h] at hj
  have hlast_eq : π[π.length - 1] = slast := by
    rw [List.getLast?_eq_getElem?] at hlast
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hlast)
  by_cases hjlast : j = π.length - 1
  · refine ⟨π.take (i + 1), ⟨?_, ?_⟩, ?_⟩
    · intro k s hk
      have hki : k < i + 1 := by
        have hlt := (List.getElem?_eq_some_iff.mp hk).1
        rw [List.length_take] at hlt
        omega
      rw [List.getElem?_take_of_lt hki] at hk
      have hst := hsteps k s hk
      cases s with
      | ax φ => exact hst
      | mp φ u v =>
        rcases hst with ⟨hu, hv, s₁, s₂, hs₁, hs₂, heq⟩
        refine ⟨hu, hv, s₁, s₂, ?_, ?_, heq⟩
        · rwa [List.getElem?_take_of_lt (by omega)]
        · rwa [List.getElem?_take_of_lt (by omega)]
    · refine ⟨π[i], ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
        simp
      · rw [hdup]
        subst hjlast
        rw [hlast_eq, hτ]
    · rw [List.length_take]
      omega
  · let π' : List ProofStep := (π.eraseIdx j).map (remapStep i j)
    have hlen' : π'.length = π.length - 1 := by
      simp [π', List.length_eraseIdx, hj]
    have hlookup : ∀ k (hk : k < π.length),
        ∃ s' : ProofStep, π'[remapIdx i j k]? = some s' ∧ s'.formula = π[k].formula := by
      intro k hk
      by_cases hkj : k < j
      · have hr : remapIdx i j k = k := if_pos hkj
        rw [hr]
        have hk' : k < π'.length := by omega
        refine ⟨π'[k], List.getElem?_eq_getElem hk', ?_⟩
        simp [π', remapStep_formula, List.getElem_eraseIdx, hkj]
      · by_cases hkeq : k = j
        · have hr : remapIdx i j k = i := by simp [remapIdx, hkeq]
          rw [hr]
          have hi' : i < π'.length := by omega
          refine ⟨π'[i], List.getElem?_eq_getElem hi', ?_⟩
          simp [π', remapStep_formula, List.getElem_eraseIdx, hij, hkeq, hdup]
        · have hgt : j < k := by omega
          have hr : remapIdx i j k = k - 1 := by
            simp [remapIdx, show ¬ k < j by omega, hkeq]
          rw [hr]
          have hk' : k - 1 < π'.length := by omega
          have hnotlt : ¬ k - 1 < j := by omega
          have hidx : k - 1 + 1 = k := by omega
          refine ⟨π'[k - 1], List.getElem?_eq_getElem hk', ?_⟩
          simp [π', remapStep_formula, List.getElem_eraseIdx, hnotlt, hidx]
    refine ⟨π', ⟨?_, ?_⟩, by omega⟩
    · intro m s' hm
      have hm_lt : m < π'.length := (List.getElem?_eq_some_iff.mp hm).1
      have hs'_eq : π'[m] = s' := Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hm)
      by_cases hmj : m < j
      · have hm_orig : m < π.length := by omega
        have hmap : remapStep i j π[m] = s' := by
          rw [← hs'_eq]
          simp [π', List.getElem_eraseIdx, hmj]
        have hst := hsteps m π[m] (List.getElem?_eq_getElem hm_orig)
        cases hs : π[m] with
        | ax φ =>
          rw [hs] at hmap hst
          rw [← hmap]
          exact hst
        | mp φ u v =>
          rw [hs] at hmap hst
          rw [← hmap]
          rcases hst with ⟨hu, hv, s₁, s₂, hs₁, hs₂, heq⟩
          have hu_lt : u < π.length := by omega
          have hv_lt : v < π.length := by omega
          have hs₁_eq : π[u] = s₁ :=
            Option.some.inj ((List.getElem?_eq_getElem hu_lt).symm.trans hs₁)
          have hs₂_eq : π[v] = s₂ :=
            Option.some.inj ((List.getElem?_eq_getElem hv_lt).symm.trans hs₂)
          obtain ⟨t₁, ht₁, hft₁⟩ := hlookup u hu_lt
          obtain ⟨t₂, ht₂, hft₂⟩ := hlookup v hv_lt
          refine ⟨?_, ?_, t₁, t₂, ht₁, ht₂, ?_⟩
          · simp [remapIdx, show u < j by omega, hu]
          · simp [remapIdx, show v < j by omega, hv]
          · rw [hft₁, hft₂, hs₁_eq, hs₂_eq, heq]
      · have hm1_lt : m + 1 < π.length := by omega
        have hmap : remapStep i j π[m + 1] = s' := by
          rw [← hs'_eq]
          simp [π', List.getElem_eraseIdx, hmj]
        have hst := hsteps (m + 1) π[m + 1] (List.getElem?_eq_getElem hm1_lt)
        cases hs : π[m + 1] with
        | ax φ =>
          rw [hs] at hmap hst
          rw [← hmap]
          exact hst
        | mp φ u v =>
          rw [hs] at hmap hst
          rw [← hmap]
          rcases hst with ⟨hu, hv, s₁, s₂, hs₁, hs₂, heq⟩
          have hu_lt : u < π.length := by omega
          have hv_lt : v < π.length := by omega
          have hs₁_eq : π[u] = s₁ :=
            Option.some.inj ((List.getElem?_eq_getElem hu_lt).symm.trans hs₁)
          have hs₂_eq : π[v] = s₂ :=
            Option.some.inj ((List.getElem?_eq_getElem hv_lt).symm.trans hs₂)
          obtain ⟨t₁, ht₁, hft₁⟩ := hlookup u hu_lt
          obtain ⟨t₂, ht₂, hft₂⟩ := hlookup v hv_lt
          refine ⟨?_, ?_, t₁, t₂, ht₁, ht₂, ?_⟩
          · unfold remapIdx
            split_ifs <;> omega
          · unfold remapIdx
            split_ifs <;> omega
          · rw [hft₁, hft₂, hs₁_eq, hs₂_eq, heq]
    · have hlast_idx : π.length - 2 < π'.length := by omega
      have hnotlt : ¬ π.length - 2 < j := by omega
      have hidx : π.length - 2 + 1 = π.length - 1 := by omega
      refine ⟨π'[π.length - 2], ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, hlen', show π.length - 1 - 1 = π.length - 2 by omega]
        exact List.getElem?_eq_getElem hlast_idx
      · simp [π', remapStep_formula, List.getElem_eraseIdx, hnotlt, hidx, hlast_eq, hτ]

/-- Every minimal-step proof `π` of `τ` in `F` with `axiomCount π = 2` has length at most `3`
(and hence `minSteps τ ≤ 3`). -/
theorem length_le_three_of_minimal_axiomCount_two {π : List ProofStep} {τ : Formula}
    (hmin : IsMinimalProof π τ) (hax : axiomCount π = 2) :
    π.length ≤ 3 := by
  by_contra hgt
  replace hgt : 3 < π.length := Nat.lt_of_not_ge hgt
  obtain ⟨α₁, α₂, hα₁, hα₂, hsz, hcover⟩ := exists_ordered_axioms hmin.1 hax
  obtain ⟨ψ, hclosed⟩ := exists_mpClosed_triple_of_axioms hα₁ hα₂ hsz
  have hmem : ∀ k (hk : k < π.length),
      π[k].formula = α₁ ∨ π[k].formula = α₂ ∨ π[k].formula = ψ := by
    intro k hk
    refine formula_mem_of_mpClosed hmin.1 hclosed (fun i φ hi => ?_) k π[k]
      (List.getElem?_eq_getElem hk)
    rcases hcover i φ hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hne_pair : ∀ ⦃i j : ℕ⦄ (hij : i < j) (hj : j < π.length),
      π[i].formula ≠ π[j].formula := by
    intro i j hij hj hdup
    obtain ⟨π', hπ', hlt⟩ := exists_shorter_proof_of_dup hmin.1 hij hj hdup
    exact absurd (hmin.2 π' hπ') (not_le.mpr hlt)
  have h0 : 0 < π.length := by omega
  have h1 : 1 < π.length := by omega
  have h2 : 2 < π.length := by omega
  have h3 : 3 < π.length := by omega
  have h01 := hne_pair (show 0 < 1 by omega) h1
  have h02 := hne_pair (show 0 < 2 by omega) h2
  have h03 := hne_pair (show 0 < 3 by omega) h3
  have h12 := hne_pair (show 1 < 2 by omega) h2
  have h13 := hne_pair (show 1 < 3 by omega) h3
  have h23 := hne_pair (show 2 < 3 by omega) h3
  rcases hmem 0 h0 with e0 | e0 | e0 <;>
    rcases hmem 1 h1 with e1 | e1 | e1 <;>
    rcases hmem 2 h2 with e2 | e2 | e2 <;>
    rcases hmem 3 h3 with e3 | e3 | e3 <;>
    first
    | exact h01 (e0.trans e1.symm)
    | exact h02 (e0.trans e2.symm)
    | exact h03 (e0.trans e3.symm)
    | exact h12 (e1.trans e2.symm)
    | exact h13 (e1.trans e3.symm)
    | exact h23 (e2.trans e3.symm)

theorem minSteps_le_three_of_minimal_axiomCount_two {π : List ProofStep} {τ : Formula}
    (hmin : IsMinimalProof π τ) (hax : axiomCount π = 2) :
    minSteps τ ≤ 3 := by
  have hmem : π.length ∈ {k : ℕ | ∃ π' : List ProofStep, IsValidProof π' τ ∧ π'.length = k} :=
    ⟨π, hmin.1, rfl⟩
  exact (Nat.sInf_le hmem).trans (length_le_three_of_minimal_axiomCount_two hmin hax)

theorem not_main :
    ¬ (∃ τ : ℕ → Formula,
        (∀ n : ℕ, IsTautology (τ n)) ∧
        Filter.Tendsto (fun n : ℕ => minSteps (τ n)) Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, ∃ π : List ProofStep, IsMinimalProof π (τ n) ∧ axiomCount π = 2) := by
  rintro ⟨τ, -, hT, hπ⟩
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hT 4).exists
  obtain ⟨π, hmin, hax⟩ := hπ n
  have hle : minSteps (τ n) ≤ 3 := minSteps_le_three_of_minimal_axiomCount_two hmin hax
  omega

end Mathoverflow421630

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421630.main) :=
  Mathoverflow421630.not_main
