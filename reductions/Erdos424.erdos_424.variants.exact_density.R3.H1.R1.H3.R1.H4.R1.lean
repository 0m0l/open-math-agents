import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Reduction R1 of R3.H1.R1.H3.R1.H4: decomposes PropD_D ∧ L29a ∧ L29b into L11 (H1), L11 -> PropD_D_bad ∧ L27_045 (H2), PropD_D_bad -> L29a (H3), and (PropD_D ∧ L27_045) -> L29b (H4).
-/

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1

open Finset MeasureTheory
open Real (log logb smoothTransition sqrt exp)
open scoped Classical

def H1 : Prop :=
  let A := Erdos424.generatedSet
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  ∃ c > (0 : ℝ), ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧
      c ≤ ∑ s ∈ S, (1 : ℝ) / s

def H2 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let L := fun x y : ℝ => log (y / x)
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / L lo hi
  let Adm := fun (η N lo hi : ℝ) => 3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ L lo hi ∧ L lo hi ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let bad := fun (S : Finset ℕ) (n : ℕ) => ∑ s ∈ S with s ∣ n, if F n ≠ F (n / s) then (1 : ℝ) else 0
  let Y := fun lo : ℝ => lo ^ (0.45 : ℝ)
  (∃ c > (0 : ℝ), ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧ c ≤ m S) →
  (∀ η > 0, ∀ C3 : ℕ, ∀ e > 0, ∃ N0, ∀ lo hi, Adm η N0 lo hi →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ log lo ^ C3 → E lo hi (fun n => if F (n + h) ≠ F n then 1 else 0) ≤ e) ∧
    (∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ exp (sqrt (log lo)) → E lo hi (bad S) ≤ e)) ∧
  (∀ η c e, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0,
    ∀ β ε ε' Nε, 0 ≤ ε → 0 ≤ ε' → (∀ a b, Adm η Nε a b → E a b F ≤ β + ε) →
    ∀ lo hi, Adm η N0 lo hi → L lo hi ≤ 4 * η * log lo → β - ε' ≤ E lo hi F → Nε ≤ lo ^ (1 / 2 : ℝ) →
    ∀ (ρ : ℕ) (S : Finset ℕ), (ρ = 53 ∨ ρ = 23) →
    (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y lo ≤ s ∧ (s : ℝ) ≤ Y lo ^ (1.01 : ℝ) ∧ R (Y lo ^ (0.01 : ℝ)) s) →
    c / 100 ≤ m S → E lo hi (bad S) / m S ≤ ε + ε' + e)

def H3 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let L := fun x y : ℝ => log (y / x)
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / L lo hi
  let Adm := fun (η N lo hi : ℝ) => 3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ L lo hi ∧ L lo hi ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let gw := fun x : ℝ => if 0 < x then smoothTransition (logb 2 x) - smoothTransition (logb 2 x - 1) else 0
  let nit := fun (n : ℕ) (t : ℝ) => Complex.exp (-(t * log n : ℝ) * Complex.I)
  let Fp := fun N t : ℝ => ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t
  let K := fun lo : ℝ => log lo ^ 200000
  (∀ η > 0, ∀ C3 : ℕ, ∀ e > 0, ∃ N0, ∀ lo hi, Adm η N0 lo hi →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ log lo ^ C3 → E lo hi (fun n => if F (n + h) ≠ F n then 1 else 0) ≤ e) ∧
    (∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ exp (sqrt (log lo)) → E lo hi (fun n => ∑ s ∈ S with s ∣ n, if F n ≠ F (n / s) then 1 else 0) ≤ e)) →
  ∀ η c e, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0, ∀ lo hi, Adm η N0 lo hi →
    ∀ (ρ : ℕ) (S : Finset ℕ), (ρ = 53 ∨ ρ = 23) →
    (∀ s ∈ S, K lo < s ∧ (s : ℝ) ≤ K lo ^ 200 ∧ R (K lo) s ∧ s ∈ A ∧ s % 54 = ρ ∧ K lo ^ 100 ≤ s) →
    c ≤ m S →
    ∑ k ∈ (range (⌈hi⌉₊ + 1)).filter (fun k => 4 * lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ hi),
      ∫ t in Set.Icc (-((2 : ℝ) ^ k / K lo ^ 200)) ((2 : ℝ) ^ k / K lo ^ 200),
        ‖Fp (2 ^ k) t - ((m S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤ e * L lo hi

def H4 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let L := fun x y : ℝ => log (y / x)
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / L lo hi
  let Adm := fun (η N lo hi : ℝ) => 3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ L lo hi ∧ L lo hi ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let gw := fun x : ℝ => if 0 < x then smoothTransition (logb 2 x) - smoothTransition (logb 2 x - 1) else 0
  let nit := fun (n : ℕ) (t : ℝ) => Complex.exp (-(t * log n : ℝ) * Complex.I)
  let Fp := fun N t : ℝ => ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t
  let Y := fun lo : ℝ => lo ^ (0.45 : ℝ)
  let Cnd := fun (η c N0 β ε ε' Nε lo hi : ℝ) (ρ : ℕ) (S : Finset ℕ) =>
    0 ≤ ε ∧ 0 ≤ ε' ∧ (∀ a b, Adm η Nε a b → E a b F ≤ β + ε) ∧
    Adm η N0 lo hi ∧ L lo hi ≤ 4 * η * log lo ∧ β - ε' ≤ E lo hi F ∧ Nε ≤ lo ^ (1 / 2 : ℝ) ∧
    (ρ = 53 ∨ ρ = 23) ∧ c / 100 ≤ m S ∧
    ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y lo ≤ s ∧ (s : ℝ) ≤ Y lo ^ (1.01 : ℝ) ∧ R (Y lo ^ (0.01 : ℝ)) s
  (∀ η > 0, ∀ C3 : ℕ, ∀ e > 0, ∃ N0, ∀ lo hi, Adm η N0 lo hi →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ log lo ^ C3 → E lo hi (fun n => if F (n + h) ≠ F n then 1 else 0) ≤ e) →
  (∀ η c e, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0,
    ∀ β ε ε' Nε lo hi ρ S, Cnd η c N0 β ε ε' Nε lo hi ρ S →
    E lo hi (fun n => ∑ s ∈ S with s ∣ n, if F n ≠ F (n / s) then 1 else 0) / m S ≤ ε + ε' + e) →
  ∀ η c, 0 < η → η ≤ 1 / 1000 → 0 < c → ∃ C > 0, ∀ e > 0, ∃ N0,
    ∀ β ε ε' Nε lo hi ρ S, Cnd η c N0 β ε ε' Nε lo hi ρ S →
    ∑ k ∈ (range (⌈hi⌉₊ + 1)).filter (fun k => 4 * lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ hi),
      ∫ t in Set.Icc (-((2 : ℝ) ^ k / (log lo ^ 200000) ^ 200)) ((2 : ℝ) ^ k / (log lo ^ 200000) ^ 200),
        ‖Fp (2 ^ k) t - ((m S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤ (C * (ε + ε') + e) * L lo hi

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨hD_bad, h27⟩ := h2 h1
  have hD : ∀ η > (0 : ℝ), ∀ C3 : ℕ, ∀ e > (0 : ℝ), ∃ N0 : ℝ, ∀ lo hi : ℝ,
      (3 ≤ lo ∧ lo < hi ∧ N0 ≤ lo ∧ η * log lo ≤ log (hi / lo) ∧ log (hi / lo) ≤ 8 * η * log lo) →
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ log lo ^ C3 →
        (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (if (if 1 ≤ n + h ∧ 3 * (n + h) ∉ Erdos424.generatedSet then (1 : ℝ) else 0) ≠
          (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) then (1 : ℝ) else 0) / n) / log (hi / lo) ≤ e := by
    intro η hη C3 e he
    obtain ⟨N0, hN0⟩ := hD_bad η hη C3 e he
    exact ⟨N0, fun lo hi hAdm => (hN0 lo hi hAdm).1⟩
  have h29a := h3 hD_bad
  have h27' : ∀ η c e : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0 : ℝ,
      ∀ (β ε ε' Nε lo hi : ℝ) (ρ : ℕ) (S : Finset ℕ),
      (0 ≤ ε ∧ 0 ≤ ε' ∧
        (∀ a b : ℝ, (3 ≤ a ∧ a < b ∧ Nε ≤ a ∧ η * log a ≤ log (b / a) ∧ log (b / a) ≤ 8 * η * log a) →
          (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / log (b / a) ≤ β + ε) ∧
        (3 ≤ lo ∧ lo < hi ∧ N0 ≤ lo ∧ η * log lo ≤ log (hi / lo) ∧ log (hi / lo) ≤ 8 * η * log lo) ∧
        log (hi / lo) ≤ 4 * η * log lo ∧
        β - ε' ≤ (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / log (hi / lo) ∧
        Nε ≤ lo ^ (1 / 2 : ℝ) ∧
        (ρ = 53 ∨ ρ = 23) ∧ c / 100 ≤ ∑ s ∈ S, (1 : ℝ) / s ∧
        ∀ s ∈ S, s ∈ Erdos424.generatedSet ∧ s % 54 = ρ ∧ lo ^ (0.45 : ℝ) ≤ s ∧
          (s : ℝ) ≤ (lo ^ (0.45 : ℝ)) ^ (1.01 : ℝ) ∧
          (∀ p : ℕ, p.Prime → p ∣ s → (lo ^ (0.45 : ℝ)) ^ (0.01 : ℝ) < p)) →
      ((∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊,
        (∑ s ∈ S with s ∣ n,
          if (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) ≠
             (if 1 ≤ n / s ∧ 3 * (n / s) ∉ Erdos424.generatedSet then (1 : ℝ) else 0) then (1 : ℝ) else 0) / n) / log (hi / lo)) /
        (∑ s ∈ S, (1 : ℝ) / s) ≤ ε + ε' + e := by
    intro η c e hη hη1 hc he
    obtain ⟨N0, hN0⟩ := h27 η c e hη hη1 hc he
    refine ⟨N0, fun β ε ε' Nε lo hi ρ S hcnd => ?_⟩
    obtain ⟨hε, hε', hext, hAdm, hlen, hβ, hNε, hρ, hSmass, hSm⟩ := hcnd
    convert hN0 β ε ε' Nε hε hε' hext lo hi hAdm hlen hβ hNε ρ S hρ hSm hSmass
    all_goals congr!
  have h29b_raw := h4 hD h27'
  refine ⟨hD, h29a, ?_⟩
  intro η c hη hη1 hc
  obtain ⟨C, hC, h29b⟩ := h29b_raw η c hη hη1 hc
  refine ⟨C, hC, fun e he => ?_⟩
  obtain ⟨N0, hN0⟩ := h29b e he
  refine ⟨N0, fun β ε ε' Nε hε hε' hext lo hi hAdm hlen hβ hNε ρ S hρ hSm hSmass => ?_⟩
  exact hN0 β ε ε' Nε lo hi ρ S ⟨hε, hε', hext, hAdm, hlen, hβ, hNε, hρ, hSmass, hSm⟩

end OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1
