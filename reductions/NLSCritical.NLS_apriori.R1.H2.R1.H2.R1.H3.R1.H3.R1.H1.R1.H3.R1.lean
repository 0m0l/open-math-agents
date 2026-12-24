import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3.R1` of the frequency-localized
interaction Morawetz core `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3`
(Killip-Visan 2012, Section 5).
Credit: @ssydyc2

- `H1` (Interaction Morawetz identity + mass-mass, good term `BI`, and gradient Hessian bounds,
  Killip-Visan Prop 5.1 and Lemmas 5.3-5.5).
- `H2` (Momentum bracket error bounds, Killip-Visan Lemma 5.6).
- `H3` (Mass bracket error bounds, Killip-Visan Lemma 5.7).
- `H4` (Smallness eq. (5.6) from tightness and Gaussian `Phi` vs Littlewood-Paley `Pgt` `L^4` comparison).
- `main`: chooses `J₀`, `ε`, `J`, `η`, `η_IM`, `c_f` in the exact Killip-Visan order, absorbs `BI`
  and `||u_hi||_{L^4}^4`, and converts `Pgt` back to `Phi (c_f * N₀)`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

open MeasureTheory Set FourierTransform NLSCritical

/-- Perturbed interaction Morawetz identity plus mass-mass, good term `BI`, and Hessian bounds (KV Prop 5.1, Lem 5.3-5.5). -/
def H1 : Prop :=
  let R3:=EuclideanSpace ℝ (Fin 3); let e (j:Fin 3):=EuclideanSpace.single j (1:ℝ)
  let st:=Real.smoothTransition; let D:=fderiv ℝ; let ex:=Real.exp; let lg:=Real.log
  let g2 (g:R3→ℂ) x:=∑ j, ‖D g x (e j)‖^2; let q (g:R3→ℂ) x:=((‖g x‖^4:ℝ):ℂ)*g x
  ∀ E C_DD : ℝ, 0 < E → 0 < C_DD → ∀ R : ℝ → ℝ, (∀ η > (0:ℝ), 1 ≤ R η) → ∃ C_1 > (0:ℝ), ∃ η_1 > (0:ℝ),
  ∀ l > (0:ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b K : ℝ, -l ≤ a → a < b → b ≤ l → 0 ≤ K →
  (∀ t ∈ Icc (-l) l, (4/5)*E ≤ energy (s.u t) ∧ energy (s.u t) ≤ (6/5)*E) →
  ∀ n : ℤ, ∀ J₀ J η : ℝ, 4 ≤ J₀ → 2*J₀ ≤ J → 0 < η → η ≤ min 1 η_1 →
  let I := Icc a b; let M := (2:ℝ)^n; let Rm := (ex J * M)⁻¹; let u := s.u; let MK := M^(-3:ℤ)+K
  let Pgt (g:R3→ℂ) := fourierInv (λ ξ => ((1 - st ((4 - ‖M⁻¹ • ξ‖^2)/3) : ℝ) : ℂ) * fourier g ξ)
  let ar r := if r ≤ Rm then 1 else (J-1)⁻¹ * ∫ τ in Icc (lg (r/Rm)) J, st τ * st (J-τ)
  let ga (x:R3) := (ar ‖x‖ / ‖x‖) • x
  let la (x:R3) := (2*ar ‖x‖ - if ‖x‖ ≤ Rm then 0 else (J-1)⁻¹*st (lg (‖x‖/Rm))*st (J-lg (‖x‖/Rm))) / ‖x‖
  let uh t := Pgt (u t); let ef t x := Pgt (q (u t)) x - q (uh t) x
  (∀ t ∈ I, ∃ x₁ : R3, ∃ N₁ > (0:ℝ), 12*R η_1/N₁ ≤ Rm ∧
    (∫ y in {y | R η_1/N₁ ≤ ‖y - x₁‖}, ((1/2)*g2 (u t) y + (1/6)*‖u t y‖^6) ≤ η_1) ∧
    (∫ ξ in {ξ | ‖ξ‖ ≤ N₁/R η_1 ∨ R η_1*N₁ ≤ ‖ξ‖}, ‖ξ‖^2 * ‖fourier (u t) ξ‖^2 ≤ η_1)) →
  (∀ t ∈ I, ∃ x₀ : R3, (∫ x, g2 (λ y => u t y - uh t y) x) + M^2*(∫ x, ‖uh t x‖^2) + (∫ x in {x | Rm/2 < ‖x - x₀‖}, g2 (uh t) x) ≤ η^2) →
  (∀ ρ > (0:ℝ), ρ ≤ M⁻¹ → ∫ t in I, (⨆ x : R3, ∫ y in {y | ‖y - x‖ ≤ ρ}, ‖uh t y‖^2) ≤ C_DD*ρ*MK) →
  let BI := ∫ t in I, ∫ x, ∫ y in {y | ‖x - y‖ ≤ ex (J-J₀)*Rm}, (4/3)*la (x-y)*‖uh t x‖^6*‖uh t y‖^2
  0 ≤ BI ∧ 8*Real.pi*(∫ t in I, ∫ x, ‖uh t x‖^4) + BI ≤ C_1*((η^2 + J₀^2/J + η^2*ex (2*J)/J)*MK + J₀⁻¹*BI) +
  2*|∫ t in I, ∫ x, ∫ y, ‖uh t y‖^2 * ∑ k, ga (x-y) k * (D (ef t) x (e k)*star (uh t x) - D (uh t) x (e k)*star (ef t x)).re| +
  4*|∫ t in I, ∫ x, ∫ y, (ef t y * star (uh t y)).im * ∑ k, ga (x-y) k * (D (uh t) x (e k)*star (uh t x)).im|

/-- Momentum bracket error bounds in the frequency-localized interaction Morawetz identity (KV Lemma 5.6). -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e (j : Fin 3) := EuclideanSpace.single j (1 : ℝ)
  let st := Real.smoothTransition; let D := fderiv ℝ; let ex := Real.exp; let lg := Real.log
  let φ (ξ : R3) := st ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E C_L C_DD : ℝ, 0 < E → 0 < C_L → 0 < C_DD → ∃ C_2 > (0 : ℝ),
  ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b K : ℝ, -l ≤ a → a < b → b ≤ l → 0 ≤ K →
  (∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) →
  ∀ n : ℤ, ∀ J₀ J ε η : ℝ, 4 ≤ J₀ → 2 * J₀ ≤ J → 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
    let I := Icc a b; let M := (2 : ℝ) ^ n; let Rm := (ex J * M)⁻¹
    let Pgt (g : R3 → ℂ) := fourierInv (fun ξ => ((1 - φ (M⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
    let ar (r : ℝ) := if r ≤ Rm then 1 else (J - 1)⁻¹ * ∫ τ in Icc (lg (r / Rm)) J, st τ * st (J - τ)
    let ga (x : R3) := (ar ‖x‖ / ‖x‖) • x
    let la (x : R3) := (2 * ar ‖x‖ - if ‖x‖ ≤ Rm then 0 else (J - 1)⁻¹ * st (lg (‖x‖ / Rm)) * st (J - lg (‖x‖ / Rm))) / ‖x‖
    let uh t := Pgt (s.u t)
    let ef t x := Pgt (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x - ((‖uh t x‖ ^ 4 : ℝ) : ℂ) * uh t x
    (∀ t ∈ I, (∫ x, ∑ j, ‖D (fun y => s.u t y - uh t y) x (e j)‖ ^ 2) + M ^ 2 * (∫ x, ‖uh t x‖ ^ 2) ≤ η ^ 2) →
    (∀ m : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ m) →
      ∑ k ∈ S, ∑ j, ∫ t in I, (∫ y, ‖D (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ m) ^ 3 * K)) →
    (∀ ρ > (0 : ℝ), ρ ≤ M⁻¹ → ∫ t in I, (⨆ x : R3, ∫ y in {y | ‖y - x‖ ≤ ρ}, ‖uh t y‖ ^ 2) ≤ C_DD * ρ * (M ^ (-3 : ℤ) + K)) →
    2 * |∫ t in I, ∫ x, ∫ y, ‖uh t y‖ ^ 2 * ∑ k, ga (x - y) k * (D (ef t) x (e k) * star (uh t x) - D (uh t) x (e k) * star (ef t x)).re| ≤
    C_2 * (ε * (∫ t in I, ∫ x, ∫ y in {y | ‖x - y‖ ≤ ex (J - J₀) * Rm}, (4 / 3) * la (x - y) * ‖uh t x‖ ^ 6 * ‖uh t y‖ ^ 2) +
      η * (∫ t in I, ∫ x, ‖uh t x‖ ^ 4) + (ε⁻¹ * η + ε * J₀ ^ 2 / J) * (M ^ (-3 : ℤ) + K))

/-- Mass bracket error bounds in the frequency-localized interaction Morawetz identity (KV Lemma 5.7). -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let st := Real.smoothTransition; let D := fderiv ℝ; let ex := Real.exp; let lg := Real.log
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ =>
    ((st ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) - st ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier g ξ)
  ∀ E C_L : ℝ, 0 < E → 0 < C_L → ∃ C_3 > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b K : ℝ, -l ≤ a → a < b → b ≤ l → 0 ≤ K →
    (∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) →
    ∀ n : ℤ, ∀ J η : ℝ, 8 ≤ J → 0 < η → η ≤ 1 →
      let I := Icc a b; let M := (2 : ℝ) ^ n; let Rm := (ex J * M)⁻¹
      let Pgt (g : R3 → ℂ) := fourierInv (fun ξ => ((1 - st ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier g ξ)
      let ar (r : ℝ) := if r ≤ Rm then 1 else (J - 1)⁻¹ * ∫ τ in Icc (lg (r / Rm)) J, st τ * st (J - τ)
      let ga (x : R3) := (ar ‖x‖ / ‖x‖) • x
      let uh t := Pgt (s.u t)
      let ef t x := Pgt (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x - ((‖uh t x‖ ^ 4 : ℝ) : ℂ) * uh t x
      (∀ t ∈ I, (∫ x, ∑ j, ‖D (fun y => s.u t y - uh t y) x (e j)‖ ^ 2) + M ^ 2 * (∫ x, ‖uh t x‖ ^ 2) ≤ η ^ 2) →
      (∀ m : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ m) →
        ∑ k ∈ S, ∑ j, ∫ t in I, (∫ y, ‖D (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ m) ^ 3 * K)) →
      4 * |∫ t in I, ∫ x, ∫ y, (ef t y * star (uh t y)).im * ∑ k, ga (x - y) k * (D (uh t) x (e k) * star (uh t x)).im| ≤
      C_3 * η ^ (1 / 4 : ℝ) * ((∫ t in I, ∫ x, ‖uh t x‖ ^ 4) + M ^ (-3 : ℤ) + K)

/-- Smallness eq. (5.6) from simultaneous tightness and `Phi` vs `Pgt` `L^4` comparison. -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let st := Real.smoothTransition; let D := fderiv ℝ
  let Phi (M : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * fourier g ξ)
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ =>
    ((st ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) - st ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier g ξ)
  let Pgt (n : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ => ((1 - st ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier g ξ)
  ∀ E C_L : ℝ, 0 < E → 0 < C_L → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∃ C_4 > (0 : ℝ),
    ∀ J η c_max : ℝ, 8 ≤ J → 0 < η → η ≤ 1 → 0 < c_max →
      ∃ η_IM > (0 : ℝ), ∃ c_f > (0 : ℝ), c_f ≤ c_max ∧
        ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
          let I := Icc a b; let K := ∫ t in I, (N t)⁻¹
          (∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) →
          (∀ η' ≥ η_IM, ∀ t ∈ I, ∃ x : R3,
            (∫ y in {y | R η' / N t ≤ ‖y - x‖}, ((1 / 2) * (∑ j, ‖D (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η') ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η' ∨ R η' * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η')) →
          (∀ n : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
            ∑ k ∈ S, ∑ j, ∫ t in I, (∫ y, ‖D (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
          ∃ n : ℤ, let M := (2 : ℝ) ^ n; let uh t := Pgt n (s.u t)
            (c_f / 2) * N₀ ≤ M ∧ M ≤ c_f * N₀ ∧
            (∀ t ∈ I, ∃ x₀ : R3, (∫ x, ∑ j, ‖D (fun y => s.u t y - uh t y) x (e j)‖ ^ 2) +
              M ^ 2 * (∫ x, ‖uh t x‖ ^ 2) + (∫ x in {x | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖}, ∑ j, ‖D (uh t) x (e j)‖ ^ 2) ≤ η ^ 2) ∧
            ∫ t in I, ∫ x, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4 ≤ 16 * (∫ t in I, ∫ x, ‖uh t x‖ ^ 4) + C_4 * η ^ 2 * (M ^ (-3 : ℤ) + K)

section Main
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 E hE R hR δ hδ c_max hc_max C_L hC_L C_DD hC_DD
  obtain ⟨C_1, hC_1, η_1, hη_1, hbulk⟩ := h1 E C_DD hE hC_DD R hR
  obtain ⟨C_2, hC_2, hpbr⟩ := h2 E C_L C_DD hE hC_L hC_DD
  obtain ⟨C_3, hC_3, hmbr⟩ := h3 E C_L hE hC_L
  obtain ⟨C_4, hC_4, hetas⟩ := h4 E C_L hE hC_L R hR
  -- Step 1: Choose J₀ and ε to absorb BI
  set J₀ : ℝ := max 4 (4 * C_1)
  have hJ₀_ge4 : 4 ≤ J₀ := le_max_left _ _
  have hJ₀_pos : 0 < J₀ := by linarith only [hJ₀_ge4]
  have hC1_J₀ : C_1 * J₀⁻¹ ≤ 1 / 4 := by
    have h1' : 4 * C_1 ≤ J₀ := le_max_right _ _
    rw [mul_inv_le_iff₀ hJ₀_pos]; linarith only [h1']
  set ε : ℝ := min 1 (4 * C_2)⁻¹
  have hε_pos : 0 < ε := lt_min one_pos (inv_pos.mpr (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hC2_ε : C_2 * ε ≤ 1 / 4 := by
    have h1' : ε ≤ (4 * C_2)⁻¹ := min_le_right _ _
    have h2' : C_2 * (4 * C_2)⁻¹ = 1 / 4 := by field_simp [hC_2.ne']
    nlinarith only [h1', h2', hC_2]
  -- Target smallness α for coefficient of (M^(-3) + K) before multiplying by 16 / (4 * π) + C_4
  set α : ℝ := min 1 (δ / (17 * (1 + C_4)))
  have hα_pos : 0 < α := lt_min one_pos (div_pos hδ (by positivity))
  -- Step 2: Choose J ≥ 2 * J₀ large enough that (C_1 + C_2 * ε) * J₀^2 / J ≤ α / 4
  set J : ℝ := max (2 * J₀) (4 * (C_1 + C_2) * J₀ ^ 2 / α)
  have hJ_ge : 2 * J₀ ≤ J := le_max_left _ _
  have hJ_ge8 : 8 ≤ J := by linarith only [hJ₀_ge4, hJ_ge]
  have hJ_pos : 0 < J := by linarith only [hJ_ge8]
  have hJ_term : (C_1 + C_2 * ε) * (J₀ ^ 2 / J) ≤ α / 4 := by
    have h1' : 4 * (C_1 + C_2) * J₀ ^ 2 / α ≤ J := le_max_right _ _
    have h2' : (C_1 + C_2 * ε) ≤ C_1 + C_2 := by nlinarith only [hC_2, hε_le1]
    have h3' : 4 * (C_1 + C_2 * ε) * J₀ ^ 2 ≤ α * J := by
      have hm := (div_le_iff₀ hα_pos).mp h1'
      have hJ02 : 0 ≤ J₀ ^ 2 := by positivity
      nlinarith only [hm, h2', hJ02]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4)]
    have h4' : (C_1 + C_2 * ε) * (J₀ ^ 2 / J) * 4 = (4 * (C_1 + C_2 * ε) * J₀ ^ 2) / J := by ring
    rw [h4', div_le_iff₀ hJ_pos]
    linarith only [h3']
  -- Step 3: Choose η ∈ (0, min 1 η_1] small enough for L4 absorption AND prefactors ≤ α / 4
  set B_η : ℝ := max (max 1 η_1⁻¹) (4 * (C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1) / α)
  have hBη_ge1 : 1 ≤ B_η := (le_max_left 1 η_1⁻¹).trans (le_max_left _ _)
  have hBη_pos : 0 < B_η := lt_of_lt_of_le one_pos hBη_ge1
  set η : ℝ := (B_η ^ 4)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_le1 : η ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ hBη_ge1
  have hη_le_η1 : η ≤ η_1 := by
    have h1' : η_1⁻¹ ≤ B_η := (le_max_right 1 η_1⁻¹).trans (le_max_left _ _)
    have h2' : B_η ≤ B_η ^ 4 := by
      have h3' : 1 ≤ B_η ^ 3 := one_le_pow₀ hBη_ge1
      have : B_η ^ 4 = B_η * B_η ^ 3 := by ring
      rw [this]; nlinarith only [hBη_ge1, h3']
    have h3' : η_1⁻¹ ≤ B_η ^ 4 := h1'.trans h2'
    calc η = (B_η ^ 4)⁻¹ := rfl
      _ ≤ (η_1⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hη_1) h3'
      _ = η_1 := inv_inv η_1
  have hη14 : η ^ (1 / 4 : ℝ) = B_η⁻¹ := by
    dsimp only [η]
    rw [Real.inv_rpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast B_η 4, ← Real.rpow_mul hBη_pos.le]
    norm_num
  have hη_le_η14 : η ≤ η ^ (1 / 4 : ℝ) := by
    rw [hη14]; dsimp only [η]
    have h3' : 1 ≤ B_η ^ 3 := one_le_pow₀ hBη_ge1
    have h2' : B_η ≤ B_η ^ 4 := by
      have : B_η ^ 4 = B_η * B_η ^ 3 := by ring
      rw [this]; nlinarith only [hBη_ge1, h3']
    exact inv_anti₀ hBη_pos h2'
  have hη2_le_η : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_le1]
  have hBη_bound : (C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1) * η ^ (1 / 4 : ℝ) ≤ α / 4 := by
    rw [hη14]
    have h1' : 4 * (C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1) / α ≤ B_η := le_max_right _ _
    have hm := (div_le_iff₀ hα_pos).mp h1'
    rw [mul_inv_le_iff₀ hBη_pos]
    linarith only [hm]
  -- Step 4: Obtain η_IM and c_f from H4 with c_max' = min c_max (12 * exp J * R η_1)⁻¹
  have hRη1_pos : 0 < R η_1 := lt_of_lt_of_le one_pos (hR η_1 hη_1)
  set c_max' : ℝ := min c_max (12 * Real.exp J * R η_1)⁻¹
  have hc_max'_pos : 0 < c_max' := lt_min hc_max (inv_pos.mpr (by positivity))
  obtain ⟨η_IM, hη_IM, c_f, hcf_pos, hcf_le', h4_app⟩ := hetas J η c_max' hJ_ge8 hη_pos hη_le1 hc_max'_pos
  have hcf_le : c_f ≤ c_max := hcf_le'.trans (min_le_left _ _)
  have hcf_le_R : c_f ≤ (12 * Real.exp J * R η_1)⁻¹ := hcf_le'.trans (min_le_right _ _)
  set C_IM : ℝ := (8 / c_f ^ 3) * δ
  have hC_IM_pos : 0 < C_IM := by positivity
  refine ⟨min η_IM η_1, lt_min hη_IM hη_1, c_f, hcf_pos, hcf_le, C_IM, hC_IM_pos, ?_⟩
  intro l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge
  dsimp only
  intro hE_lo hE_hi hEcon htight hA_all hDD_all
  set K : ℝ := ∫ t in Icc a b, (N t)⁻¹
  have hK_nonneg : 0 ≤ K :=
    setIntegral_nonneg measurableSet_Icc (fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht)))
  have hE_all : ∀ t ∈ Icc (-l) l, (4 / 5) * E ≤ energy (s.u t) ∧ energy (s.u t) ≤ (6 / 5) * E := fun t ht => by
    rw [hEcon t ht]; exact ⟨hE_lo, hE_hi⟩
  have hE_hi_all : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E := fun t ht => (hE_all t ht).2
  obtain ⟨n, hM_lo, hM_hi, hetas_n, hphi_le⟩ :=
    h4_app l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_hi_all (fun η' hη' => htight η' ((min_le_left _ _).trans hη')) hA_all
  set M : ℝ := (2 : ℝ) ^ n
  have hM_pos : 0 < M := by positivity
  have htight1 : ∀ t ∈ Icc a b, ∃ x₁ : EuclideanSpace ℝ (Fin 3), ∃ N₁ > (0 : ℝ), 12 * R η_1 / N₁ ≤ (Real.exp J * M)⁻¹ ∧
      (∫ y in {y | R η_1 / N₁ ≤ ‖y - x₁‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η_1) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N₁ / R η_1 ∨ R η_1 * N₁ ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η_1) := by
    intro t ht
    obtain ⟨x₁, hx₁_sp, hx₁_fr⟩ := htight η_1 (min_le_right _ _) t ht
    have hNt_pos : 0 < N t := lt_of_lt_of_le hN₀ (hN_ge t ht)
    have hRm_ge : 12 * R η_1 / N t ≤ (Real.exp J * M)⁻¹ := by
      rw [div_le_iff₀ hNt_pos, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < Real.exp J * M)]
      have h1' : Real.exp J * M ≤ Real.exp J * (c_f * N₀) := mul_le_mul_of_nonneg_left hM_hi (Real.exp_pos J).le
      have h2' : 12 * R η_1 * (Real.exp J * c_f) ≤ 1 := by
        have hm' := mul_le_mul_of_nonneg_left hcf_le_R (by positivity : 0 ≤ 12 * Real.exp J * R η_1)
        have hEq : 12 * Real.exp J * R η_1 * (12 * Real.exp J * R η_1)⁻¹ = 1 :=
          mul_inv_cancel₀ (by positivity)
        linarith only [hm', hEq]
      calc (12 * R η_1) * (Real.exp J * M)
          ≤ (12 * R η_1) * (Real.exp J * (c_f * N₀)) := mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = (12 * R η_1 * (Real.exp J * c_f)) * N₀ := by ring
        _ ≤ 1 * N₀ := mul_le_mul_of_nonneg_right h2' hN₀.le
        _ = N₀ := one_mul _
        _ ≤ N t := hN_ge t ht
    exact ⟨x₁, N t, hNt_pos, hRm_ge, hx₁_sp, hx₁_fr⟩
  have hetas_2 : ∀ t ∈ Icc a b,
      (∫ x : EuclideanSpace ℝ (Fin 3), ∑ j : Fin 3,
        ‖fderiv ℝ (fun y => s.u t y - fourierInv (fun ξ =>
          ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) x
          (EuclideanSpace.single j 1)‖ ^ 2) +
      M ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 3),
        ‖fourierInv (fun ξ => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u t) ξ) x‖ ^ 2) ≤ η ^ 2 := by
    intro t ht
    obtain ⟨x₀, hx₀⟩ := hetas_n t ht
    have htail_nonneg : 0 ≤ ∫ x in {x : EuclideanSpace ℝ (Fin 3) | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖},
        ∑ j : Fin 3, ‖fderiv ℝ (fourierInv (fun ξ =>
          ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ)) x
          (EuclideanSpace.single j 1)‖ ^ 2 :=
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith only [hx₀, htail_nonneg]
  have h1_res := hbulk l hl s a b K ha hab hb hK_nonneg hE_all n J₀ J η hJ₀_ge4 hJ_ge hη_pos (le_min hη_le1 hη_le_η1)
    htight1 hetas_n (hDD_all n)
  have h2_res := hpbr l hl s a b K ha hab hb hK_nonneg hE_hi_all n J₀ J ε η hJ₀_ge4 hJ_ge hε_pos hε_le1 hη_pos hη_le1
    hetas_2 hA_all (hDD_all n)
  have h3_res := hmbr l hl s a b K ha hab hb hK_nonneg hE_hi_all n J η hJ_ge8 hη_pos hη_le1
    hetas_2 hA_all
  dsimp only at h1_res h2_res h3_res
  set L4 := ∫ t in Icc a b, ∫ x : EuclideanSpace ℝ (Fin 3),
    ‖fourierInv (fun ξ => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
      fourier (s.u t) ξ) x‖ ^ 4
  have hL4_nonneg : 0 ≤ L4 := integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  set MK := M ^ (-3 : ℤ) + K
  have hMK_nonneg : 0 ≤ MK := by positivity
  -- Combine h1_res, h2_res, h3_res and absorb BI and L4
  have hBI_nonneg := h1_res.1
  have h1_ineq := h1_res.2
  set BI := ∫ t in Icc a b, ∫ x : EuclideanSpace ℝ (Fin 3),
    ∫ y in {y : EuclideanSpace ℝ (Fin 3) | ‖x - y‖ ≤ Real.exp (J - J₀) * (Real.exp J * M)⁻¹},
      (4 / 3) * ((2 * (if ‖x - y‖ ≤ (Real.exp J * M)⁻¹ then 1 else (J - 1)⁻¹ *
        ∫ τ in Icc (Real.log (‖x - y‖ / (Real.exp J * M)⁻¹)) J, Real.smoothTransition τ * Real.smoothTransition (J - τ)) -
        if ‖x - y‖ ≤ (Real.exp J * M)⁻¹ then 0 else (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖x - y‖ / (Real.exp J * M)⁻¹)) *
          Real.smoothTransition (J - Real.log (‖x - y‖ / (Real.exp J * M)⁻¹))) / ‖x - y‖) *
      ‖fourierInv (fun ξ => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 6 *
      ‖fourierInv (fun ξ => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y‖ ^ 2
  have hBI_abs : C_1 * (J₀⁻¹ * BI) + C_2 * (ε * BI) ≤ (1 / 2) * BI := by
    have h1a : C_1 * (J₀⁻¹ * BI) = (C_1 * J₀⁻¹) * BI := by ring
    have h2a : C_2 * (ε * BI) = (C_2 * ε) * BI := by ring
    have hBI0 : 0 ≤ BI := hBI_nonneg
    nlinarith only [hC1_J₀, hC2_ε, hBI0, h1a, h2a]
  have hL4_coeff : C_2 * η + C_3 * η ^ (1 / 4 : ℝ) ≤ 1 := by
    have h1' : C_2 * η ≤ C_2 * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hη_le_η14 hC_2.le
    have h2' : C_2 + C_3 ≤ C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1 := by
      have : 0 ≤ C_1 * (1 + Real.exp (2 * J) / J) := by positivity
      have : 0 ≤ C_2 * ε⁻¹ := by positivity
      linarith only [hC_4, ‹0 ≤ C_1 * (1 + Real.exp (2 * J) / J)›, ‹0 ≤ C_2 * ε⁻¹›]
    have h3' : 0 ≤ η ^ (1 / 4 : ℝ) := by positivity
    have hα_le1 : α ≤ 1 := min_le_left _ _
    nlinarith only [h1', h2', h3', hBη_bound, hα_le1]
  have hMK_coeff : C_1 * (η ^ 2 + J₀ ^ 2 / J + η ^ 2 * Real.exp (2 * J) / J) +
      C_2 * (ε⁻¹ * η + ε * J₀ ^ 2 / J) + C_3 * η ^ (1 / 4 : ℝ) ≤ α := by
    have hη2_le : η ^ 2 ≤ η ^ (1 / 4 : ℝ) := hη2_le_η.trans hη_le_η14
    have hJsplit : C_1 * (J₀ ^ 2 / J) + C_2 * (ε * J₀ ^ 2 / J) = (C_1 + C_2 * ε) * (J₀ ^ 2 / J) := by ring
    have hηpart : C_1 * (η ^ 2 + η ^ 2 * Real.exp (2 * J) / J) + C_2 * (ε⁻¹ * η) + C_3 * η ^ (1 / 4 : ℝ) ≤
        (C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1) * η ^ (1 / 4 : ℝ) := by
      have h1a : C_1 * (η ^ 2 + η ^ 2 * Real.exp (2 * J) / J) = C_1 * (1 + Real.exp (2 * J) / J) * η ^ 2 := by ring
      have h1b : C_1 * (1 + Real.exp (2 * J) / J) * η ^ 2 ≤ C_1 * (1 + Real.exp (2 * J) / J) * η ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hη2_le (by positivity)
      have h2b : C_2 * (ε⁻¹ * η) ≤ C_2 * (1 + ε⁻¹) * η ^ (1 / 4 : ℝ) := by
        have : C_2 * (ε⁻¹ * η) = (C_2 * ε⁻¹) * η := by ring
        rw [this]
        calc (C_2 * ε⁻¹) * η ≤ (C_2 * ε⁻¹) * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hη_le_η14 (by positivity)
          _ ≤ (C_2 * (1 + ε⁻¹)) * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith only [hC_2]) (by positivity)
      have h3b : 0 ≤ (C_4 + 1) * η ^ (1 / 4 : ℝ) := by positivity
      linarith only [h1a, h1b, h2b, h3b]
    linarith only [hJsplit, hJ_term, hηpart, hBη_bound, hα_pos]
  have hpi : 2 < Real.pi := by linarith only [Real.pi_gt_three]
  have hL4_bound : L4 ≤ α * MK := by
    have hsum : 8 * Real.pi * L4 ≤ (C_2 * η + C_3 * η ^ (1 / 4 : ℝ)) * L4 +
        (C_1 * (η ^ 2 + J₀ ^ 2 / J + η ^ 2 * Real.exp (2 * J) / J) +
          C_2 * (ε⁻¹ * η + ε * J₀ ^ 2 / J) + C_3 * η ^ (1 / 4 : ℝ)) * MK := by
      have hBI0 : 0 ≤ BI := hBI_nonneg
      have h1' : 8 * Real.pi * L4 + BI ≤ C_1 * ((η ^ 2 + J₀ ^ 2 / J + η ^ 2 * Real.exp (2 * J) / J) * MK + J₀⁻¹ * BI) +
          C_2 * (ε * BI + η * L4 + (ε⁻¹ * η + ε * J₀ ^ 2 / J) * MK) + C_3 * η ^ (1 / 4 : ℝ) * (L4 + MK) := by
        have h3' : C_3 * η ^ (1 / 4 : ℝ) * (L4 + M ^ (-3 : ℤ) + K) = C_3 * η ^ (1 / 4 : ℝ) * (L4 + MK) := by
          dsimp only [MK]; ring
        exact h1_ineq.trans (add_le_add (add_le_add le_rfl h2_res) (h3_res.trans_eq h3'))
      nlinarith only [h1', hBI_abs, hBI0]
    have h1' : (C_2 * η + C_3 * η ^ (1 / 4 : ℝ)) * L4 ≤ 1 * L4 := mul_le_mul_of_nonneg_right hL4_coeff hL4_nonneg
    have h2' : (C_1 * (η ^ 2 + J₀ ^ 2 / J + η ^ 2 * Real.exp (2 * J) / J) +
        C_2 * (ε⁻¹ * η + ε * J₀ ^ 2 / J) + C_3 * η ^ (1 / 4 : ℝ)) * MK ≤ α * MK :=
      mul_le_mul_of_nonneg_right hMK_coeff hMK_nonneg
    nlinarith only [hsum, h1', h2', hpi, hL4_nonneg, hMK_nonneg, hα_pos]
  -- Convert Pgt back to Phi (c_f * N₀) and scale by N₀^3
  have hPhi_bound : ∫ t in Icc a b, ∫ x : EuclideanSpace ℝ (Fin 3),
      ‖fourierInv (fun ξ => ((1 - Real.exp (-(‖ξ‖ ^ 2 / (c_f * N₀) ^ 2)) : ℝ) : ℂ) *
        fourier (s.u t) ξ) x‖ ^ 4 ≤ δ * MK := by
    have hC4η : C_4 * η ^ 2 ≤ α / 4 := by
      have h1' : C_4 * η ^ 2 ≤ C_4 * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (hη2_le_η.trans hη_le_η14) hC_4.le
      have h2' : C_4 ≤ C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1 := by
        have : 0 ≤ C_1 * (1 + Real.exp (2 * J) / J) := by positivity
        have : 0 ≤ C_2 * (1 + ε⁻¹) := by positivity
        linarith only [hC_3, ‹0 ≤ C_1 * (1 + Real.exp (2 * J) / J)›, ‹0 ≤ C_2 * (1 + ε⁻¹)›]
      have h3' : C_4 * η ^ (1 / 4 : ℝ) ≤ α / 4 := by
        calc C_4 * η ^ (1 / 4 : ℝ)
            ≤ (C_1 * (1 + Real.exp (2 * J) / J) + C_2 * (1 + ε⁻¹) + C_3 + C_4 + 1) * η ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h2' (by positivity)
          _ ≤ α / 4 := hBη_bound
      linarith only [h1', h3']
    have hα_δ : 16 * α + α / 4 ≤ δ := by
      have h1' : α ≤ δ / (17 * (1 + C_4)) := min_le_right _ _
      have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 17 * (1 + C_4))).mp h1'
      nlinarith only [h2', hC_4, hα_pos]
    calc ∫ t in Icc a b, ∫ x, _
        ≤ 16 * L4 + C_4 * η ^ 2 * MK := hphi_le
      _ ≤ 16 * (α * MK) + (α / 4) * MK := add_le_add (by linarith only [hL4_bound]) (mul_le_mul_of_nonneg_right hC4η hMK_nonneg)
      _ = (16 * α + α / 4) * MK := by ring
      _ ≤ δ * MK := mul_le_mul_of_nonneg_right hα_δ hMK_nonneg
  -- Scale by N₀^3 and use N₀^3 * M^(-3) ≤ 8 / c_f^3
  have hN0M : N₀ ^ 3 * M ^ (-3 : ℤ) ≤ 8 / c_f ^ 3 := by
    have hcube : ((c_f / 2) * N₀) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM_lo 3
    have hMz : M ^ (-3 : ℤ) = (M ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
    rw [hMz]
    rw [mul_inv_le_iff₀ (by positivity : 0 < M ^ 3)]
    have hEq : 8 / c_f ^ 3 * ((c_f / 2) * N₀) ^ 3 = N₀ ^ 3 := by field_simp [hcf_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 8 / c_f ^ 3)
    linarith only [hEq, hmul]
  have hscale := mul_le_mul_of_nonneg_left hPhi_bound (by positivity : 0 ≤ N₀ ^ 3)
  have hRHS : N₀ ^ 3 * (δ * MK) ≤ C_IM + δ * (N₀ ^ 3 * K) := by
    dsimp only [MK, C_IM]
    have h1' : N₀ ^ 3 * (δ * (M ^ (-3 : ℤ) + K)) = δ * (N₀ ^ 3 * M ^ (-3 : ℤ)) + δ * (N₀ ^ 3 * K) := by ring
    rw [h1']
    have h2' := mul_le_mul_of_nonneg_left hN0M hδ.le
    linarith only [h2']
  exact hscale.trans hRHS
end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
