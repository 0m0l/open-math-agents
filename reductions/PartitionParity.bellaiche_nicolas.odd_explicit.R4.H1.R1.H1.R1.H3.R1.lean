import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1
import Mathlib

-- Reduction PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H3.R1 of step PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H3
-- Credit: @ordinarybob.

/-!
# Rectangle split of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H3`

Splits the certified fixed-point verification on `[13/20, 2] × [-60, 60]` into two disjoint
sub-rectangles so each kernel certificate stays compact and fast:

* `H1`: 4-zone (`M ≤ 16`) zero-freeness on `[13/20, 2] × [-40, 40]` and left-edge vertical
  integral bound `∫_0^40 ≤ 1.199 * 4π` (for `α = 18/25`, `λ = 1/130`).
* `H2`: Zone-4 (`M = 24`) zero-freeness on `[13/20, 2] × [40, 60]`, left-edge vertical
  integral tail bound `∫_40^60 ≤ 0.001 * 4π`, and top-edge bound `‖L'_k / L_k‖ ≤ 10` on `Im(s) = 60`.

`main` combines `H1` and `H2` by Schwarz conjugate symmetry `f(conj z) = conj (f z)` for
`Im(z) ∈ [-60, -40]` and additivity of the interval integral across `[0, 40]` and `[40, 60]`.
-/

open Finset Complex MeasureTheory
open scoped Real ComplexConjugate

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  let q : ℝ := 13/20
  let h (r M : ℕ) (s : ℂ) : ℂ := (∑ j ∈ range M, ((8*j+r : ℕ) : ℂ)^(-s)) +
    let B : ℂ := ((8*M+r : ℕ) : ℂ)
    B^(1-s)/(8*(s-1)) + B^(-s)/2 + (8*s/12)*B^(-s-1) - (512*s*(s+1)*(s+2)/720)*B^(-s-3)
  let m (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
    | 0 => h 1 M s + h 3 M s + h 5 M s + h 7 M s
    | 1 => h 1 M s - h 3 M s + h 5 M s - h 7 M s
    | 2 => h 1 M s - h 3 M s - h 5 M s + h 7 M s
    | 3 => h 1 M s + h 3 M s - h 5 M s - h 7 M s
  let f (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) (k : Fin 4) := if k = 0 then g else L k
  let P (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
    (∀ k z, 0 < z.re → DifferentiableAt ℂ (f L g k) z ∧ f L g k (conj z) = conj (f L g k z)) ∧
    (∀ z, 0 < z.re → z ≠ 1 → g z = (z-1)/(z+1) * L 0 z) ∧
    (∀ k (y : ℝ), 0 < (f L g k (2 + y*I)).re) ∧
    (∀ k z, q ≤ z.re → z.re ≤ 2 → z ≠ 1 →
      (|z.im| ≤ 12 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 65 else 26) ∧
      (|z.im| ≤ 40 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 66 else 60) ∧
      (|z.im| ≤ 60 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 112 else 106)) ∧
    (∀ z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ 60 → z ≠ 1 → ‖(z-1)⁻¹‖ ≤ 3 →
      ‖L 0 z‖ ≤ 200 ∧ ‖deriv (L 0) z‖ ≤ 2000) ∧
    (∀ x ∈ ([(4,4,19/10000,90/10000),(8,12,48/10000,231/10000),(12,20,76/10000,390/10000),
      (16,40,405/10000,2155/10000),(24,60,470/10000,2665/10000)] : List (ℕ×ℝ×ℝ×ℝ)),
      ∀ k z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ x.2.1 → z ≠ 1 →
        ‖L k z - m k x.1 z‖ ≤ x.2.2.1 ∧ ‖deriv (L k) z - deriv (m k x.1) z‖ ≤ x.2.2.2)
  ∀ L g, P L g →
    (∀ k z, z ∈ Set.Icc q 2 ×ℂ Set.Icc (-40 : ℝ) 40 → f L g k z ≠ 0) ∧
    (∫ t in (0 : ℝ)..40, ((18/25 : ℝ)^q * Real.exp ((1/130 : ℝ)*(q^2-t^2)) / ‖(q : ℂ)+(t : ℂ)*I‖) *
      ∑ k : Fin 4, ‖deriv (L k) ((q : ℂ)+(t : ℂ)*I) / L k ((q : ℂ)+(t : ℂ)*I)‖) ≤ 1199/1000*(4*π)

def H2 : Prop :=
  let q : ℝ := 13/20
  let h (r M : ℕ) (s : ℂ) : ℂ := (∑ j ∈ range M, ((8*j+r : ℕ) : ℂ)^(-s)) +
    let B : ℂ := ((8*M+r : ℕ) : ℂ)
    B^(1-s)/(8*(s-1)) + B^(-s)/2 + (8*s/12)*B^(-s-1) - (512*s*(s+1)*(s+2)/720)*B^(-s-3)
  let m (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
    | 0 => h 1 M s + h 3 M s + h 5 M s + h 7 M s
    | 1 => h 1 M s - h 3 M s + h 5 M s - h 7 M s
    | 2 => h 1 M s - h 3 M s - h 5 M s + h 7 M s
    | 3 => h 1 M s + h 3 M s - h 5 M s - h 7 M s
  let f (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) (k : Fin 4) := if k = 0 then g else L k
  let P (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
    (∀ k z, 0 < z.re → DifferentiableAt ℂ (f L g k) z ∧ f L g k (conj z) = conj (f L g k z)) ∧
    (∀ z, 0 < z.re → z ≠ 1 → g z = (z-1)/(z+1) * L 0 z) ∧
    (∀ k (y : ℝ), 0 < (f L g k (2 + y*I)).re) ∧
    (∀ k z, q ≤ z.re → z.re ≤ 2 → z ≠ 1 →
      (|z.im| ≤ 12 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 65 else 26) ∧
      (|z.im| ≤ 40 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 66 else 60) ∧
      (|z.im| ≤ 60 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 112 else 106)) ∧
    (∀ z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ 60 → z ≠ 1 → ‖(z-1)⁻¹‖ ≤ 3 →
      ‖L 0 z‖ ≤ 200 ∧ ‖deriv (L 0) z‖ ≤ 2000) ∧
    (∀ x ∈ ([(4,4,19/10000,90/10000),(8,12,48/10000,231/10000),(12,20,76/10000,390/10000),
      (16,40,405/10000,2155/10000),(24,60,470/10000,2665/10000)] : List (ℕ×ℝ×ℝ×ℝ)),
      ∀ k z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ x.2.1 → z ≠ 1 →
        ‖L k z - m k x.1 z‖ ≤ x.2.2.1 ∧ ‖deriv (L k) z - deriv (m k x.1) z‖ ≤ x.2.2.2)
  ∀ L g, P L g →
    (∀ k z, z ∈ Set.Icc q 2 ×ℂ Set.Icc (40 : ℝ) 60 → f L g k z ≠ 0) ∧
    (∫ t in (40 : ℝ)..60, ((18/25 : ℝ)^q * Real.exp ((1/130 : ℝ)*(q^2-t^2)) / ‖(q : ℂ)+(t : ℂ)*I‖) *
      ∑ k : Fin 4, ‖deriv (L k) ((q : ℂ)+(t : ℂ)*I) / L k ((q : ℂ)+(t : ℂ)*I)‖) ≤ 1/1000*(4*π) ∧
    ∀ k, ∀ σ ∈ Set.Icc q 2, ‖deriv (L k) ((σ : ℂ)+60*I) / L k ((σ : ℂ)+60*I)‖ ≤ 10

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H3]
  intro L g hP
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  have ⟨h_zf1, h_vert1⟩ := h1 L g hP
  have ⟨h_zf2, h_vert2, h_top⟩ := h2 L g hP
  have h_zf : ∀ k : Fin 4, ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60,
      (if k = 0 then g else L k) z ≠ 0 := by
    intro k z hz
    simp only [Complex.mem_reProdIm, Set.mem_Icc] at hz
    by_cases h40 : |z.im| ≤ 40
    · rw [abs_le] at h40
      exact h_zf1 k z ⟨hz.1, h40⟩
    · rcases le_or_gt 40 z.im with hhi | hlo
      · exact h_zf2 k z ⟨hz.1, hhi, hz.2.2⟩
      · have hneg : z.im ≤ -40 := by
          rcases le_total 0 z.im with h0 | h0
          · rw [abs_of_nonneg h0] at h40; linarith
          · rw [abs_of_nonpos h0] at h40; linarith
        have hcz : conj z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (40 : ℝ) 60 := by
          simp only [Complex.mem_reProdIm, Set.mem_Icc, Complex.conj_re, Complex.conj_im]
          exact ⟨hz.1, by linarith, by linarith [hz.2.1]⟩
        have hne := h_zf2 k (conj z) hcz
        have hconj_eq := (hP.1 k z (by linarith [hz.1.1])).2
        rw [hconj_eq] at hne
        intro h0; apply hne; rw [h0, map_zero]
  have h_vert : (∫ t in (0 : ℝ)..60,
      ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) * Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
        ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
      ∑ k : Fin 4, ‖deriv (L k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
        L k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤ 120 / 100 * (4 * π) := by
    let integrand : ℝ → ℝ := fun t =>
      ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) * Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
        ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
      ∑ k : Fin 4, ‖deriv (L k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
        L k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖
    have hg_d : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g s := fun {s} hs => by simpa using (hP.1 0 s hs).1
    have hLk_d : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L k) s := fun {k} hk {s} hs => by
      simpa [hk] using (hP.1 k s hs).1
    have hL0_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → L 0 s = ((s + 1) / (s - 1)) * g s := fun {s} hs hs1 => by
      have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      rw [hP.2.1 s hs hs1]; field_simp [hsm1, hsp1]
    have hU0 : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hL0_d : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L 0) s := fun {s} hs hs1 => by
      have hev : L 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g z := by
        filter_upwards [hU0.mem_nhds ⟨hs, hs1⟩] with z hz; exact hL0_eq hz.1 hz.2
      exact ((((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hs1)).mul (hg_d hs))).congr_of_eventuallyEq hev
    have hLk_diffOn : ∀ k : Fin 4, DifferentiableOn ℂ (L k) {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
      intro k z hz
      by_cases hk : k = 0
      · subst hk; exact (hL0_d hz.1 hz.2).differentiableWithinAt
      · exact (hLk_d hk hz.1).differentiableWithinAt
    have hcont : ContinuousOn integrand (Set.Icc (0 : ℝ) 60) := by
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      set s : ℂ := ((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I
      have hs_re : 0 < s.re := by simp [s]
      have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
      have hs_ne0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hpath : ContinuousAt (fun τ : ℝ => ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) t := by fun_prop
      have hK_cont : ContinuousAt (fun τ : ℝ =>
          (18 / 25 : ℝ) ^ (13 / 20 : ℝ) * Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) /
            ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) t :=
        ContinuousAt.div (by fun_prop) (continuous_norm.continuousAt.comp hpath) (norm_ne_zero_iff.mpr hs_ne0)
      have hsum_cont : ContinuousAt (fun τ : ℝ =>
          ∑ k : Fin 4, ‖deriv (L k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
            L k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) t := by
        have hterm : ∀ k : Fin 4, ContinuousAt (fun τ : ℝ =>
            ‖deriv (L k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
              L k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) t := fun k => by
          have hs_mem : s ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60 := by
            simp only [Complex.mem_reProdIm, Set.mem_Icc, s, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
              Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
            exact ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith [ht.1], ht.2⟩⟩
          have hLk_ne : L k s ≠ 0 := by
            by_cases hk : k = 0
            · subst hk
              have hg_ne : g s ≠ 0 := by simpa using h_zf 0 s hs_mem
              have heq := hP.2.1 s hs_re hs_ne1
              intro h0; apply hg_ne; rw [heq, h0, mul_zero]
            · simpa [hk] using h_zf k s hs_mem
          have hd_c : ContinuousAt (deriv (L k)) s :=
            ((hLk_diffOn k).deriv hU0).continuousOn.continuousAt (hU0.mem_nhds ⟨hs_re, hs_ne1⟩)
          have hf_c : ContinuousAt (L k) s :=
            (hLk_diffOn k).continuousOn.continuousAt (hU0.mem_nhds ⟨hs_re, hs_ne1⟩)
          exact continuous_norm.continuousAt.comp
            ((hd_c.comp (f := fun τ : ℝ => ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) hpath).div
              (hf_c.comp (f := fun τ : ℝ => ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) hpath) hLk_ne)
        simp only [Fin.sum_univ_four]
        exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
      exact hK_cont.mul hsum_cont
    have hint1 : IntervalIntegrable integrand volume (0 : ℝ) 40 :=
      (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable integrand volume (40 : ℝ) 60 :=
      (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
    have hsplit : (∫ t in (0 : ℝ)..60, integrand t) =
        (∫ t in (0 : ℝ)..40, integrand t) + (∫ t in (40 : ℝ)..60, integrand t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    change (∫ t in (0 : ℝ)..40, integrand t) ≤ 1199 / 1000 * (4 * π) at h_vert1
    change (∫ t in (40 : ℝ)..60, integrand t) ≤ 1 / 1000 * (4 * π) at h_vert2
    change (∫ t in (0 : ℝ)..60, integrand t) ≤ 120 / 100 * (4 * π)
    rw [hsplit]
    linarith [h_vert1, h_vert2]
  exact ⟨h_zf, h_vert, h_top⟩

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1_H3_R1
