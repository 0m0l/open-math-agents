import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib

/-!
# The class number law from quadratic character sums

Dirichlet's quadratic excess counts the residues with each character sign in the
first half of one period. A primitive additive character average of this explicit
integer tests one prime-power precision at a time. The factor at two matters at
the prime three. The two hypotheses ask for a classical class number identity
and for modular cancellation in an integer sum with no class groups in its input.
Syxtek (@Atlascassiel), using Dirichlet's class number formula and Hall's order mass.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2

open CohenLenstraHeuristics Filter NumberField
open scoped Classical NumberField BigOperators Topology

/-- The finite quadratic excess identity, including both exceptional unit groups. -/
def H1 : Prop :=
  let E (d : ℤ) : ℕ :=
    let D := quadFundDisc d
    let two : ℤ := if D % 2 = 0 then 0 else if D % 8 = 1 then 1 else -1
    (∑ i ∈ Finset.range (D.natAbs / 2),
      let n := i+1
      let b := n.factorization 2
      two^b * jacobiSym D (n / 2^b)).natAbs
  let c (d : ℤ) : ℕ :=
    if d = -1 ∨ d = -3 then 1 else if quadFundDisc d % 2 = 0 then 2
    else if quadFundDisc d % 8 = 1 then 1 else 3
  ∀ (d : ℤ) (hs : Squarefree d) (hneg : d < 0),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    E d = c d * Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))

/-- Average the complement of the normalized primitive Ramanujan sum at one
precision. The two counts involve modular tests on an explicit character sum. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let E (d : ℤ) : ℕ :=
    let D := quadFundDisc d
    let two : ℤ := if D % 2 = 0 then 0 else if D % 8 = 1 then 1 else -1
    (∑ i ∈ Finset.range (D.natAbs / 2),
      let n := i+1
      let b := n.factorization 2
      two^b * jacobiSym D (n / 2^b)).natAbs
  let c (d : ℤ) : ℕ :=
    if d = -1 ∨ d = -3 then 1 else if quadFundDisc d % 2 = 0 then 2
    else if quadFundDisc d % 8 = 1 then 1 else 3
  let F (j X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter (fun d => ¬ c d * p^j ∣ E d)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  let w (r : ℕ) : ℝ := cohenLenstraWeight p 0 Unit /
    ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹)^i)
  ∀ j : ℕ, Tendsto (fun X => (p : ℝ) * F (j+1) X - F j X) atTop
    (𝓝 ((p : ℝ) * (∑ i ∈ Finset.range (j+1), w i) - ∑ i ∈ Finset.range j, w i))

private theorem adjacent_counts {ι : Type*} (s : Finset ι) (v : ι → ℕ) (j : ℕ) :
    (s.filter (fun d => v d = j)).card + (s.filter (fun d => v d < j)).card =
      (s.filter (fun d => v d < j+1)).card := by
  classical
  let t := s.filter (fun d => v d < j+1)
  have eq₁ : t.filter (fun d => v d = j) = s.filter (fun d => v d = j) := by
    ext d
    by_cases hd : d ∈ s
    · simp only [t, Finset.mem_filter, hd, true_and]
      omega
    · simp [t, hd]
  have eq₂ : t.filter (fun d => ¬v d = j) = s.filter (fun d => v d < j) := by
    ext d
    by_cases hd : d ∈ s
    · simp only [t, Finset.mem_filter, hd, true_and]
      omega
    · simp [t, hd]
  simpa only [eq₁,eq₂] using (Finset.card_filter_add_card_filter_not (s := t) (fun d => v d = j))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H1 := by
  intro identity moments p _ hp
  let E (d : ℤ) : ℕ :=
    let D := quadFundDisc d
    let two : ℤ := if D % 2 = 0 then 0 else if D % 8 = 1 then 1 else -1
    (∑ i ∈ Finset.range (D.natAbs / 2),
      let n := i+1
      let b := n.factorization 2
      two^b * jacobiSym D (n / 2^b)).natAbs
  let c (d : ℤ) : ℕ :=
    if d = -1 ∨ d = -3 then 1 else if quadFundDisc d % 2 = 0 then 2
    else if quadFundDisc d % 8 = 1 then 1 else 3
  let F (j X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter (fun d => ¬ c d * p^j ∣ E d)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  let w (r : ℕ) : ℝ := cohenLenstraWeight p 0 Unit /
    ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹)^i)
  let V (r : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r
  let rank (d : ℤ) := (E d / c d).factorization p
  let C (j X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter (fun d => rank d < j)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  have cpos (d : ℤ) : 0 < c d := by
    dsimp [c]
    split_ifs <;> decide
  have field_facts (X : ℕ) (d : ℤ) (hd : d ∈ imagQuadRadicandsUpTo X) :
      (∀ j, (¬ c d * p^j ∣ E d) ↔ rank d < j) ∧ (∀ j, V j d ↔ rank d = j) := by
    have mem := Finset.mem_filter.mp hd
    have neg : d < 0 := by have h := (Finset.mem_Icc.mp mem.1).2; omega
    have hsf : Squarefree d := mem.2.1
    let _ : Fact (Squarefree d) := ⟨hsf⟩
    let _ : Fact (d ≠ 1) := ⟨by omega⟩
    let n := Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))
    have hn : n ≠ 0 := Nat.card_pos.ne'
    have hnum : E d = c d * n := identity d hsf neg
    have hval : rank d = n.factorization p := by
      change (E d / c d).factorization p = _
      rw [hnum, Nat.mul_div_cancel_left _ (cpos d)]
    constructor
    · intro j
      rw [hval,hnum,Nat.mul_dvd_mul_iff_left (cpos d),
        (Fact.out : p.Prime).pow_dvd_iff_le_factorization hn,not_le]
    · intro j
      rw [hval]
      constructor
      · rintro ⟨_,_,h⟩
        exact h
      · intro h
        exact ⟨hsf,by omega,h⟩
  have eqF (j X : ℕ) : F j X = C j X := by
    have eqset := Finset.filter_congr (s := imagQuadRadicandsUpTo X)
      (fun d hd => (field_facts X d hd).1 j)
    unfold F C
    rw [eqset]
  have pos : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have cum (j : ℕ) : Tendsto (C j) atTop (𝓝 (∑ i ∈ Finset.range j, w i)) := by
    induction j with
    | zero => simp [C]
    | succ j ih =>
      have run := moments p hp j
      change Tendsto (fun X => (p:ℝ)*F (j+1) X-F j X) atTop
        (𝓝 ((p:ℝ)*(∑ i ∈ Finset.range (j+1), w i) - ∑ i ∈ Finset.range j, w i)) at run
      simp only [eqF] at run
      have l := (run.add ih).div_const (p:ℝ)
      simpa only [sub_add_cancel, mul_div_cancel_left₀ _ pos] using l
  intro j
  change Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (V j)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card) atTop (𝓝 (w j))
  have limit := (cum (j+1)).sub (cum j)
  rw [Finset.sum_range_succ, add_sub_cancel_left] at limit
  apply limit.congr
  intro X
  have eqset := Finset.filter_congr (s := imagQuadRadicandsUpTo X)
    (fun d hd => (field_facts X d hd).2 j)
  rw [eqset]
  have counts := adjacent_counts (imagQuadRadicandsUpTo X) rank j
  have countsR : (((imagQuadRadicandsUpTo X).filter (fun d => rank d = j)).card : ℝ) +
      (((imagQuadRadicandsUpTo X).filter (fun d => rank d < j)).card : ℝ) =
      (((imagQuadRadicandsUpTo X).filter (fun d => rank d < j+1)).card : ℝ) := by exact_mod_cast counts
  dsimp [C]
  rw [← sub_div, ← countsR, add_sub_cancel_right]

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2
