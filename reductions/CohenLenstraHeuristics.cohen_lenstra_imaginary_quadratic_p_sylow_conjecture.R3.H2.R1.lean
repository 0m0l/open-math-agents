import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3
import Mathlib

/-! # Two successive ranks and the effect of earlier ranks

The first field count fixes just the current and next ranks. The second uses
pairs of fields to test whether an earlier history changes that transition.
The partition kernel is due to Fulman and Kaplan. Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R1

open CohenLenstraHeuristics Filter
open scoped Classical BigOperators NumberField Topology

/-- At each level, the pair of successive ranks has the predicted signed frequency
when the earlier ranks are left unrestricted. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let K (i t : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let v (n : ℕ) := Nat.card (powMonoidHom (p^(n+1)) : A →* A).ker
    match i with
    | 0 => v 0 = p^t
    | n+1 => v (n+1) = v n * p^t
  let count (B : ℤ → Prop) (X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / (imagQuadRadicandsUpTo X).card
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p:ℝ)^(i+1))
  let prob (r s : ℕ) := (η r)^2 / ((p:ℝ)^(s*s) * (η s)^2 * η (r-s))
  ∀ (j r s : ℕ), s ≤ r → Tendsto (fun X =>
    count (fun d => K j r d ∧ K (j+1) s d) X - prob r s * count (K j r) X)
    atTop (𝓝 0)

/-- Within a given current rank, a fixed earlier history and the next rank
are asymptotically independent in the undivided pair counts. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ h : ℕ → ℕ, Antitone h →
  let K (i t : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let v (n : ℕ) := Nat.card (powMonoidHom (p^(n+1)) : A →* A).ker
    match i with
    | 0 => v 0 = p^t
    | n+1 => v (n+1) = v n * p^t
  let E (m : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    ∀ i < m, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker =
      p^(∑ u ∈ Finset.range (i+1), h u)
  let count (B : ℤ → Prop) (X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / (imagQuadRadicandsUpTo X).card
  ∀ j, Tendsto (fun X =>
    count (E (j+2)) X * count (K j (h j)) X -
    count (E (j+1)) X * count (fun d => K j (h j) d ∧ K (j+1) (h (j+1)) d) X)
    atTop (𝓝 0)

section

/-- E counts an extended history, F its prefix, M the broader current-rank
event, and Q the corresponding two-rank event. The estimate remains valid
when the current rank is rare or absent. -/
private theorem pair_count_square_bound (E F M Q k : ℝ) (hE : 0 ≤ E) (hF : E ≤ F)
    (hM : F ≤ M) (one : F ≤ 1) :
    (E-k*F)^2 ≤ (1+|k|) * (|E*M-F*Q| + |Q-k*M|) := by
  have f0 := hE.trans hF
  have m0 := f0.trans hM
  have c0 : 0 ≤ 1+|k| := by positivity
  have bounded : |E-k*F| ≤ (1+|k|)*M := by
    calc
      |E-k*F| ≤ |E|+|k*F| := abs_sub _ _
      _ = E + |k| * F := by rw [abs_mul,abs_of_nonneg hE,abs_of_nonneg f0]
      _ ≤ M + |k| * M := add_le_add (hF.trans hM) (mul_le_mul_of_nonneg_left hM (abs_nonneg _))
      _ = _ := by ring
  have cross : |M*(E-k*F)| ≤ |E*M-F*Q| + |Q-k*M| := by
    rw [show M*(E-k*F) = (E*M-F*Q) + F*(Q-k*M) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg f0]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) one) _
  calc
    (E-k*F)^2 = |E-k*F| * |E-k*F| := by rw [←pow_two,sq_abs]
    _ ≤ ((1+|k|)*M)*|E-k*F| := mul_le_mul_of_nonneg_right bounded (abs_nonneg _)
    _ = (1+|k|)*|M*(E-k*F)| := by rw [abs_mul,abs_of_nonneg m0,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left cross c0

/-- Conditional independence of the past, together with the calibration of
the current and next ranks, implies the whole fixed-history transition. -/
private theorem conditional_transition_of_pair_counts (E F M Q : ℕ → ℝ) (k : ℝ)
    (hE : ∀ X, 0 ≤ E X) (hF : ∀ X, E X ≤ F X) (hM : ∀ X, F X ≤ M X)
    (one : ∀ X, F X ≤ 1)
    (memory : Tendsto (fun X => E X*M X-F X*Q X) atTop (𝓝 0))
    (marginal : Tendsto (fun X => Q X-k*M X) atTop (𝓝 0)) :
    Tendsto (fun X => E X-k*F X) atTop (𝓝 0) := by
  have limit : Tendsto (fun X => (1+|k|) * (|E X*M X-F X*Q X| + |Q X-k*M X|))
      atTop (𝓝 0) := by
    simpa using (memory.abs.add marginal.abs).const_mul (1+|k|)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp limit (ε^2) (sq_pos_of_pos he)
  refine ⟨N,fun X hX => ?_⟩
  have h := hN X hX
  have b := pair_count_square_bound (E X) (F X) (M X) (Q X) k (hE X) (hF X) (hM X) (one X)
  rw [Real.dist_eq,sub_zero,abs_lt] at h
  rw [Real.dist_eq,sub_zero]
  nlinarith [sq_abs (E X-k*F X),abs_nonneg (E X-k*F X),h.2]


end

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H2 := by
  intro calibration history p _ hp h ant j
  let K (i t : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let v (n : ℕ) := Nat.card (powMonoidHom (p^(n+1)) : A →* A).ker
    match i with
    | 0 => v 0 = p^t
    | n+1 => v (n+1) = v n * p^t
  let E (m : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    ∀ i < m, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker =
      p^(∑ u ∈ Finset.range (i+1), h u)
  let count (B : ℤ → Prop) (X : ℕ) : ℝ :=
    (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / (imagQuadRadicandsUpTo X).card
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p:ℝ)^(i+1))
  let prob (r s : ℕ) := (η r)^2 / ((p:ℝ)^(s*s) * (η s)^2 * η (r-s))
  let r := h j
  let s := h (j+1)
  let M := count (K j r)
  let Q := count (fun d => K j r d ∧ K (j+1) s d)
  have monotoneCount {B C : ℤ → Prop} (sub : ∀ d, B d → C d) (X : ℕ) :
      count B X ≤ count C X := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (show (imagQuadRadicandsUpTo X).filter B ⊆
        (imagQuadRadicandsUpTo X).filter C from fun d hd =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,sub d (Finset.mem_filter.mp hd).2⟩)
  have shorter : ∀ d, E (j+2) d → E (j+1) d := by
    rintro d ⟨hs,hn,H⟩
    exact ⟨hs,hn,fun i hi => H i (by omega)⟩
  have contained : ∀ d, E (j+1) d → K j r d := by
    rintro d ⟨hs,hn,H⟩
    refine ⟨hs,hn,?_⟩
    dsimp only at H ⊢
    dsimp only [r]
    cases j with
    | zero => simpa using H 0 (by decide)
    | succ j =>
      have last := H (j+1) (by omega)
      have prior := H j (by omega)
      exact last.trans (by rw [Finset.sum_range_succ (n := j+1),pow_add,prior])
  have nonneg (X : ℕ) : 0 ≤ count (E (j+2)) X := by dsimp only [count]; positivity
  have unit (B : ℤ → Prop) (X : ℕ) : count B X ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_filter_le (imagQuadRadicandsUpTo X) B
  have pairLimit : Tendsto (fun X => count (E (j+2)) X*M X-count (E (j+1)) X*Q X)
      atTop (𝓝 0) := history p hp h ant j
  have calLimit : Tendsto (fun X => Q X-prob r s*M X) atTop (𝓝 0) :=
    calibration p hp j r s (ant (Nat.le_succ j))
  have result := conditional_transition_of_pair_counts (count (E (j+2))) (count (E (j+1)))
    M Q (prob r s) nonneg (monotoneCount shorter) (monotoneCount contained)
    (unit (E (j+1))) pairLimit calLimit
  let f (m X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (E m)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  have agrees (m X : ℕ) : f m X = count (E m) X := by
    exact congrArg (fun t : Finset ℤ => (t.card : ℝ)/(imagQuadRadicandsUpTo X).card)
      (@Finset.filter_congr_decidable ℤ (imagQuadRadicandsUpTo X) (E m)
        (fun d => inferInstanceAs (Decidable (E m d))) (fun d => Classical.propDecidable (E m d)))
  change Tendsto (fun X => f (j+2) X-prob r s*f (j+1) X) atTop (𝓝 0)
  simpa only [agrees] using result

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R1
