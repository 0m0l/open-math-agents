import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4`
(MRT Lemma A.5 `le:Halappl`)

We use inclusion-exclusion on `Scond` (`2^J ≤ C₀ * (log X)^(1/40000)`) to reduce `le:Halappl` to:
1. (`H1`) **MRT Lemma A.4 (Distance lower bound)**: for `t ∈ T₁`, `|t' - t| ≤ (log X)^(1/16) / 2`,
   and `𝒜 ⊆ Jset`, `D(g_𝒜 f, p^{it'}; X)^2 ≥ (605/10000) log log X - C`.
2. (`H2`) **Halász's theorem with `1 / (ω_{[P_U, Q_U]}(m) + 1)` weight (MR Lemma 3)**:
   for any completely multiplicative 1-bounded `g`, `‖∑_{m ∈ [Z, 2Z]} (g m / (ω_U m + 1)) m^{-(1+it)}‖
   ≤ C * (log Q_U / log P_U) * (exp(-M) * (M + 1) + (log X)^(-1/10))`.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-- MRT Lemma A.4: pretentious distance lower bound for `g_𝒜 f` near `t ∈ T₁`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj := fun j : ℕ => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj := fun j : ℕ => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ X →
    let dF := fun s : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * s * Real.log (p : ℝ))).re) / (p : ℝ)
    (∀ s : ℝ, |s| ≤ X → dF t₁ ≤ dF s) →
    ∀ t : ℝ, t ∈ (if (1 / 8 : ℝ) * Real.log (Real.log X) ≤ dF t₁ then Set.Icc (-T) T
      else {s ∈ Set.Icc (-T) T | Real.log X ^ (1 / 16 : ℝ) < |s - t₁|}) →
    ∀ 𝒜 : Finset ℕ, 𝒜 ⊆ Jset →
    let gSub : ℕ → ℂ := fun n => if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n → ¬ (Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j) then 1 else 0
    ∀ t' : ℝ, |t' - t| ≤ Real.log X ^ (1 / 16 : ℝ) / 2 →
    (605 / 10000 : ℝ) * Real.log (Real.log X) - C ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (gSub p * f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ)

/-- MR Lemma 3: Halász bound with `1 / (ω_{[P_U, Q_U]}(m) + 1)` weight for completely multiplicative `g`. -/
def H2 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X Z M t : ℝ, X₁ ≤ X →
    let PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU := Real.exp (Real.log X / Real.log (Real.log X))
    let om := fun m => ((Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p => p.Prime ∧ p ∣ m)).card
    X / QU ≤ Z → Z ≤ X → 0 ≤ M → |t| ≤ X / 2 →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    (∀ t' : ℝ, |t' - t| ≤ Real.log X ^ (1 / 16 : ℝ) / 2 →
      M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (g p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ‖∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, (g m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
      C * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ))

lemma Jset_mem_iff {X Q₁ : ℝ} (hX : Real.exp 16 ≤ X) (hlQ : 1 ≤ Real.log Q₁) (j : ℕ) :
    j ∈ (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X))) ↔
    1 ≤ j ∧ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)) := by
  have hlX16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hX
  have hsq4 : 4 ≤ Real.sqrt (Real.log X) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hlX16
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj1, _⟩, hQ⟩; exact ⟨hj1, hQ⟩
  · rintro ⟨hj1, hQ⟩
    refine ⟨⟨hj1, ?_⟩, hQ⟩
    rw [Nat.le_floor_iff (by linarith)]
    by_cases hj : j = 1
    · subst hj; norm_num; linarith
    · have hj2 : 2 ≤ j := by omega
      have hQ' : Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) ≤
          Real.exp (Real.sqrt (Real.log X)) := by simpa [hj] using hQ
      have hlog := Real.exp_le_exp.1 hQ'
      have h1 : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
        calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ (by exact_mod_cast hj1) (by omega)
      have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ hlQ
      nlinarith

/-- Sharp `2^J` bound: `2^J ≤ 2^(2^10000) * (log X)^(1/40000)` (in fact `2^J = (log X)^o(1)`). -/
lemma two_pow_Jset_card_sharp {X Q₁ : ℝ} (hX : Real.exp 16 ≤ X) (hlQ : 1 ≤ Real.log Q₁) :
    let Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)))
    (2 : ℝ) ^ Jset.card ≤ (2 : ℝ) ^ (2 ^ 10000) * Real.log X ^ (1 / 40000 : ℝ) := by
  dsimp only
  set Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)))
  have hlX16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hX
  have hlX0 : 0 < Real.log X := by linarith
  have hrpow1 : 1 ≤ Real.log X ^ (1 / 40000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hsmall : Jset.card ≤ 2 ^ 10000
  · calc (2 : ℝ) ^ Jset.card ≤ (2 : ℝ) ^ (2 ^ 10000) := pow_le_pow_right₀ (by norm_num) hsmall
      _ ≤ (2 : ℝ) ^ (2 ^ 10000) * Real.log X ^ (1 / 40000 : ℝ) :=
          le_mul_of_one_le_right (by positivity) hrpow1
  · push_neg at hsmall
    have hne : Jset.Nonempty := Finset.card_pos.1 (by omega)
    set M := Jset.max' hne
    have hM_mem : M ∈ Jset := Finset.max'_mem Jset hne
    have hcard_le : Jset.card ≤ M := by
      have hsub : Jset ⊆ Finset.Icc 1 M := fun j hj =>
        Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1, Finset.le_max' Jset j hj⟩
      have := Finset.card_le_card hsub; simpa [Nat.card_Icc] using this
    have hM_ge : 2 ^ 10000 ≤ M := by omega
    have hM_ne1 : M ≠ 1 := by
      have : 2 ≤ 2 ^ 10000 := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ 10000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    have hQ := (Finset.mem_filter.1 hM_mem).2
    rw [if_neg hM_ne1] at hQ
    have hlogQ := Real.exp_le_exp.1 hQ
    have h1 : (1 : ℝ) ≤ Real.log Q₁ ^ M := one_le_pow₀ hlQ
    have hMpow : ((2 : ℝ) ^ 10000) ^ (4 * M) ≤ Real.sqrt (Real.log X) := by
      have h1' : ((2 : ℝ) ^ 10000) ^ (4 * M) ≤ (M : ℝ) ^ (4 * M) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM_ge) (4 * M)
      have h2' : (M : ℝ) ^ (4 * M) ≤ (M : ℝ) ^ (4 * M + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M)) (by omega)
      have h3' : (M : ℝ) ^ (4 * M + 2) ≤ (M : ℝ) ^ (4 * M + 2) * Real.log Q₁ ^ M :=
        le_mul_of_one_le_right (by positivity) h1
      linarith
    have h2M_pow : ((2 : ℝ) ^ M) ^ 40000 ≤ Real.sqrt (Real.log X) := by
      have heq : ((2 : ℝ) ^ M) ^ 40000 = ((2 : ℝ) ^ 10000) ^ (4 * M) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [heq]; exact hMpow
    have h2M_le : (2 : ℝ) ^ M ≤ Real.log X ^ (1 / 40000 : ℝ) := by
      have hsq_le : Real.sqrt (Real.log X) ≤ Real.log X := by
        rw [Real.sqrt_le_left hlX0.le]; nlinarith
      have h1 := Real.rpow_le_rpow (by positivity) (h2M_pow.trans hsq_le) (by norm_num : (0 : ℝ) ≤ 1 / 40000)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    calc (2 : ℝ) ^ Jset.card ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hcard_le
      _ ≤ Real.log X ^ (1 / 40000 : ℝ) := h2M_le
      _ ≤ (2 : ℝ) ^ (2 ^ 10000) * Real.log X ^ (1 / 40000 : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ 10000) := one_le_pow₀ (by norm_num)
          nlinarith

lemma incl_excl_Scond {X P₁ Q₁ : ℝ} (hX : Real.exp 16 ≤ X) (hlQ : 1 ≤ Real.log Q₁) (n : ℕ) :
    let Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)))
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
      (if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
        ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
           (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
       then (1 : ℂ) else 0) =
      Scond.indicator (fun _ => (1 : ℂ)) n := by
  classical
  dsimp only
  set Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)))
  set Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
  set B : Finset ℕ := Jset.filter (fun j => ∀ p : ℕ, p.Prime → p ∣ n →
    ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
       (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))) with hBdef
  have hg : ∀ 𝒜 ∈ Jset.powerset,
      (if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
        ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
           (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
       then (1 : ℂ) else 0) = if 𝒜 ⊆ B then (1 : ℂ) else 0 := by
    intro 𝒜 h𝒜
    have h𝒜sub : 𝒜 ⊆ Jset := Finset.mem_powerset.1 h𝒜
    simp only [hBdef, Finset.subset_iff, Finset.mem_filter]
    by_cases h : ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
        ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
           (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
    · rw [if_pos h, if_pos (fun j hj => ⟨h𝒜sub hj, h j hj⟩)]
    · rw [if_neg h, if_neg (fun h' => h (fun j hj => (h' hj).2))]
  rw [Finset.sum_congr rfl fun 𝒜 h𝒜 => by rw [hg 𝒜 h𝒜]]
  have hsubB : B.powerset ⊆ Jset.powerset := Finset.powerset_mono.2 (Finset.filter_subset _ _)
  have hsum : ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card * (if 𝒜 ⊆ B then (1 : ℂ) else 0) =
      ∑ 𝒜 ∈ B.powerset, (-1 : ℂ) ^ 𝒜.card := by
    rw [← Finset.sum_subset hsubB]
    · refine Finset.sum_congr rfl fun 𝒜 h𝒜 => by rw [if_pos (Finset.mem_powerset.1 h𝒜), mul_one]
    · intro 𝒜 _ h𝒜B; rw [Finset.mem_powerset] at h𝒜B; rw [if_neg h𝒜B, mul_zero]
  rw [hsum]
  have hB_empty : B = ∅ ↔ n ∈ Scond := by
    simp only [hBdef, Finset.filter_eq_empty_iff, Scond, Set.mem_setOf_eq]
    constructor
    · intro h j hj1 hQ
      have hjmem : j ∈ Jset := (Jset_mem_iff hX hlQ j).2 ⟨hj1, hQ⟩
      have := h hjmem; push_neg at this; exact this
    · intro h j hj
      obtain ⟨hj1, hQ⟩ := (Jset_mem_iff hX hlQ j).1 hj
      push_neg; exact h j hj1 hQ
  by_cases hBe : B = ∅
  · rw [hBe, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
    rw [Set.indicator_of_mem (hB_empty.1 hBe)]
  · rw [Set.indicator_of_notMem (fun hn => hBe (hB_empty.2 hn))]
    have hpow := Finset.sum_powerset_neg_one_pow_card (x := B)
    have hcast : (∑ 𝒜 ∈ B.powerset, (-1 : ℤ) ^ 𝒜.card : ℤ) = 0 := by simpa [hBe] using hpow
    have : (∑ 𝒜 ∈ B.powerset, (-1 : ℂ) ^ 𝒜.card) = ((∑ 𝒜 ∈ B.powerset, (-1 : ℤ) ^ 𝒜.card : ℤ) : ℂ) := by
      push_cast; rfl
    rw [this, hcast, Int.cast_zero]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hDist⟩ ⟨C₂, X₁₂, hC₂, hHal⟩
  -- Choose X₁ huge enough so (605/10000) log log X - C₁ ≥ 0 and log log X ≤ (log X)^(1/20000)
  set X_big := Real.exp (Real.exp (max (200 * C₁ + 1000000) 1000000))
  refine ⟨C₂ * (2 : ℝ) ^ (2 ^ 10000) * (2 * Real.exp C₁ + 1), max P₀₁ 3, max (max X₁₁ X₁₂) X_big, by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX Pj Qj Scond PU QU HU IU omegaU f hf1 hfm hfb t₁ ht₁ ht₁_min M₀ T₁ RUp v hv t ht
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXbig : X_big ≤ X := le_trans (le_max_right _ _) hX
  have hP01 : P₀₁ ≤ P₁ := le_trans (le_max_left _ _) hP₀
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hlogX_ge : Real.exp (max (200 * C₁ + 1000000) 1000000) ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hXbig
  have hllX_ge : max (200 * C₁ + 1000000) 1000000 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp (max _ _)]; exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hllX_1e6 : (1000000 : ℝ) ≤ Real.log (Real.log X) := le_trans (le_max_right _ _) hllX_ge
  have hllX_C1 : 200 * C₁ + 1000000 ≤ Real.log (Real.log X) := le_trans (le_max_left _ _) hllX_ge
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hXe16 : Real.exp 16 ≤ X := by
    have h1 : (16 : ℝ) ≤ Real.log X := by
      have : (16 : ℝ) ≤ Real.exp 1000000 := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
      exact this.trans ((Real.exp_le_exp.2 (le_max_right _ _)).trans hlogX_ge)
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXbig
    rw [← Real.exp_log hX0]; exact Real.exp_le_exp.2 h1
  have hlQ1 : 1 ≤ Real.log Q₁ := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  set Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
    Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
  let gSub : Finset ℕ → ℕ → ℂ := fun 𝒜 n =>
    if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n → ¬ (Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j) then 1 else 0
  -- Rewrite RUp v t via inclusion-exclusion on Scond
  set Z : ℝ := X * Real.exp (-(v : ℝ) / HU)
  have hIE_sum : RUp v t = ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
      ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, (gSub 𝒜 m * f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)) := by
    simp only [RUp, Z]
    have hpt : ∀ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
        (Scond.indicator f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)) =
        ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
          ((gSub 𝒜 m * f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
      intro m _
      have hIE := incl_excl_Scond (P₁ := P₁) hXe16 hlQ1 m
      have hS_ind : Scond.indicator f m = Scond.indicator (fun _ => (1 : ℂ)) m * f m := by
        by_cases hm : m ∈ Scond <;> simp [hm]
      rw [hS_ind, ← hIE, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun 𝒜 _ => by simp only [gSub, Pj, Qj]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun 𝒜 _ => by
      rw [Finset.mul_sum, show 2 * (X * Real.exp (-(v : ℝ) / HU)) = 2 * X * Real.exp (-(v : ℝ) / HU) by ring]
  -- Check Z ∈ [X / QU, X] and |t| ≤ X / 2
  have hZ_lo : X / QU ≤ Z := by
    simp only [Z]
    have hHU_pos : 0 < HU := Real.rpow_pos_of_pos hlogX_pos _
    have hv_le : (v : ℝ) / HU ≤ Real.log QU := by
      rw [div_le_iff₀ hHU_pos]
      have hv2 : (v : ℝ) ≤ (⌊HU * Real.log QU⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).2
      have hlogQU0 : 0 ≤ Real.log QU := by simp only [QU, Real.log_exp]; positivity
      have htr := hv2.trans (Nat.floor_le (mul_nonneg hHU_pos.le hlogQU0))
      linarith
    have h1 : Real.exp (-Real.log QU) ≤ Real.exp (-(v : ℝ) / HU) := by
      apply Real.exp_le_exp.2; rw [neg_div]; linarith
    rw [Real.exp_neg, Real.exp_log (Real.exp_pos _)] at h1
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXbig
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 hX0.le
  have hZ_hi : Z ≤ X := by
    have h1 : Real.exp (-(v : ℝ) / HU) ≤ 1 := Real.exp_le_one_iff.2 (by
      have hHU_pos : 0 < HU := Real.rpow_pos_of_pos hlogX_pos _
      rw [neg_div]; exact neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) hHU_pos.le))
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXbig
    calc Z = X * Real.exp (-(v : ℝ) / HU) := rfl
      _ ≤ X * 1 := mul_le_mul_of_nonneg_left h1 hX0.le
      _ = X := mul_one X
  have ht_abs : |t| ≤ X / 2 := by
    have htT : t ∈ Set.Icc (-T) T := by
      by_cases hM : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ M₀
      · simp only [T₁, if_pos hM] at ht; exact ht
      · simp only [T₁, if_neg hM] at ht; exact ht.1
    exact (abs_le.2 htT).trans hTX
  -- Apply H1 + H2 to each 𝒜 ∈ Jset.powerset with M = (605/10000) log log X - C₁
  set M : ℝ := (605 / 10000 : ℝ) * Real.log (Real.log X) - C₁
  have hM0 : 0 ≤ M := by simp only [M]; linarith
  have h𝒜_bd : ∀ 𝒜 ∈ Jset.powerset,
      ‖∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, (gSub 𝒜 m * f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        C₂ * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
    intro 𝒜 h𝒜
    have hg1 : gSub 𝒜 1 * f 1 = 1 := by
      rw [hf1, mul_one]; simp only [gSub]; rw [if_pos]
      intro j _ p hp hdvd; exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le.2 hp.one_lt)
    have hgmul : ∀ m n : ℕ, (gSub 𝒜 (m * n) * f (m * n)) = (gSub 𝒜 m * f m) * (gSub 𝒜 n * f n) := by
      intro m n
      have hgm : gSub 𝒜 (m * n) = gSub 𝒜 m * gSub 𝒜 n := by
        simp only [gSub]
        by_cases h1 : ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ m → ¬ (Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j)
        · by_cases h2 : ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n → ¬ (Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j)
          · rw [if_pos h1, if_pos h2, mul_one, if_pos]
            intro j hj p hp hdvd; rcases hp.dvd_mul.1 hdvd with hm | hn
            · exact h1 j hj p hp hm
            · exact h2 j hj p hp hn
          · rw [if_pos h1, if_neg h2, mul_zero, if_neg]
            intro h12; exact h2 fun j hj p hp hn => h12 j hj p hp (dvd_mul_of_dvd_right hn m)
        · rw [if_neg h1, zero_mul, if_neg]
          intro h12; exact h1 fun j hj p hp hm => h12 j hj p hp (dvd_mul_of_dvd_left hm n)
      rw [hgm, hfm m n]; ring
    have hgb : ∀ n : ℕ, ‖gSub 𝒜 n * f n‖ ≤ 1 := by
      intro n; rw [norm_mul]
      have h1 : ‖gSub 𝒜 n‖ ≤ 1 := by simp only [gSub]; split_ifs <;> simp
      exact (mul_le_mul h1 (hfb n) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hdist_all : ∀ t' : ℝ, |t' - t| ≤ Real.log X ^ (1 / 16 : ℝ) / 2 →
        M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (gSub 𝒜 p * f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ) :=
      fun t' ht' => hDist X P₁ Q₁ T hX11 hP01 hlogQ hPQ hQX hT1 hTX f hf1 hfm hfb t₁ ht₁ ht₁_min t ht 𝒜 (Finset.mem_powerset.1 h𝒜) t' ht'
    exact hHal X Z M t hX12 hZ_lo hZ_hi hM0 ht_abs (fun n => gSub 𝒜 n * f n) hg1 hgmul hgb hdist_all
  -- Bound (log X)^(1/40000) * (exp(-M) * (M + 1) + (log X)^(-1/10)) ≤ (2 * exp C₁ + 1) / (log X)^(604/10000)
  have hllX_le : Real.log (Real.log X) + 1 ≤ Real.log X ^ (1 / 20000 : ℝ) := by
    set u := Real.log X ^ (1 / 40000 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hlogX_pos _
    have hu_sq : u * u = Real.log X ^ (1 / 20000 : ℝ) := by simp only [u, ← Real.rpow_add hlogX_pos]; norm_num
    have hlogu : Real.log u ≤ u := by
      have := Real.add_one_le_exp (Real.log u); rw [Real.exp_log hu_pos] at this; linarith
    have hlogu_eq : Real.log u = (1 / 40000 : ℝ) * Real.log (Real.log X) := by simp only [u, Real.log_rpow hlogX_pos]
    have hu_ge : (100000 : ℝ) ≤ u := by
      have h1 : Real.exp 25 ≤ u := by
        calc Real.exp 25 = (Real.exp 1000000) ^ (1 / 40000 : ℝ) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
          _ ≤ Real.log X ^ (1 / 40000 : ℝ) :=
              Real.rpow_le_rpow (Real.exp_pos _).le ((Real.exp_le_exp.2 (le_max_right _ _)).trans hlogX_ge) (by norm_num)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h25 : (100000 : ℝ) ≤ Real.exp 25 := by
        calc (100000 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
          _ ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) h2e 25
          _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    rw [← hu_sq]; nlinarith
  have hM_term : Real.log X ^ (1 / 40000 : ℝ) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) ≤
      (2 * Real.exp C₁ + 1) / Real.log X ^ (604 / 10000 : ℝ) := by
    have hexpM : Real.exp (-M) = Real.exp C₁ * Real.log X ^ (-(605 / 10000 : ℝ)) := by
      simp only [M, neg_sub, Real.exp_sub, Real.rpow_def_of_pos hlogX_pos, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    have hM1 : M + 1 ≤ Real.log (Real.log X) + 1 := by simp only [M]; linarith
    have hlogX_gt1 : 1 ≤ Real.log X :=
      le_trans (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) ((Real.exp_le_exp.2 (le_max_right _ _)).trans hlogX_ge)
    have h1 : Real.log X ^ (1 / 40000 : ℝ) * (Real.exp (-M) * (M + 1)) ≤
        Real.exp C₁ / Real.log X ^ (604 / 10000 : ℝ) := by
      rw [hexpM]
      calc Real.log X ^ (1 / 40000 : ℝ) * (Real.exp C₁ * Real.log X ^ (-(605 / 10000 : ℝ)) * (M + 1))
          ≤ Real.log X ^ (1 / 40000 : ℝ) * (Real.exp C₁ * Real.log X ^ (-(605 / 10000 : ℝ)) * Real.log X ^ (1 / 20000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM1.trans hllX_le) (by positivity)) (by positivity)
        _ = Real.exp C₁ * (Real.log X ^ (1 / 40000 : ℝ) * Real.log X ^ (1 / 20000 : ℝ) * Real.log X ^ (-(605 / 10000 : ℝ))) := by ring
        _ = Real.exp C₁ * Real.log X ^ (-(60425 / 1000000 : ℝ)) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; congr 2; norm_num
        _ ≤ Real.exp C₁ * Real.log X ^ (-(604 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogX_gt1 (by norm_num)) (Real.exp_pos _).le
        _ = Real.exp C₁ / Real.log X ^ (604 / 10000 : ℝ) := by rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv]
    have h2 : Real.log X ^ (1 / 40000 : ℝ) * (1 / Real.log X ^ (1 / 16 : ℝ)) ≤ 1 / Real.log X ^ (604 / 10000 : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _) (Real.rpow_pos_of_pos hlogX_pos _),
        one_mul, ← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogX_gt1 (by norm_num)
    have h3 : Real.exp C₁ / Real.log X ^ (604 / 10000 : ℝ) + 1 / Real.log X ^ (604 / 10000 : ℝ) ≤
        (2 * Real.exp C₁ + 1) / Real.log X ^ (604 / 10000 : ℝ) := by
      rw [← add_div]; gcongr; linarith [Real.exp_pos C₁]
    linarith [mul_add (Real.log X ^ (1 / 40000 : ℝ)) (Real.exp (-M) * (M + 1)) (1 / Real.log X ^ (1 / 16 : ℝ))]
  rw [hIE_sum]
  have hlog_rat_nn : 0 ≤ Real.log QU / Real.log PU := by
    simp only [QU, PU, Real.log_exp]; positivity
  calc ‖∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
          ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, (gSub 𝒜 m * f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))‖
      ≤ ∑ 𝒜 ∈ Jset.powerset, ‖(-1 : ℂ) ^ 𝒜.card *
          ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, (gSub 𝒜 m * f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _𝒜 ∈ Jset.powerset,
          C₂ * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
        refine Finset.sum_le_sum fun 𝒜 h𝒜 => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact h𝒜_bd 𝒜 h𝒜
    _ = (2 : ℝ) ^ Jset.card * (C₂ * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((2 : ℝ) ^ (2 ^ 10000) * Real.log X ^ (1 / 40000 : ℝ)) *
          (C₂ * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ))) := by
        gcongr; exact two_pow_Jset_card_sharp hXe16 hlQ1
    _ = C₂ * (2 : ℝ) ^ (2 ^ 10000) * (Real.log QU / Real.log PU) *
          (Real.log X ^ (1 / 40000 : ℝ) * (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ))) := by ring
    _ ≤ C₂ * (2 : ℝ) ^ (2 ^ 10000) * (Real.log QU / Real.log PU) *
          ((2 * Real.exp C₁ + 1) / Real.log X ^ (604 / 10000 : ℝ)) := by gcongr
    _ = C₂ * (2 : ℝ) ^ (2 ^ 10000) * (2 * Real.exp C₁ + 1) *
          (Real.log QU / (Real.log X ^ (604 / 10000 : ℝ) * Real.log PU)) := by ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
