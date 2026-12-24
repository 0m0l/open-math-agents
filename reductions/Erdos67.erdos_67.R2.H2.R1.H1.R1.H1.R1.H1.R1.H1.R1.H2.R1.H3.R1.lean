import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3` (MRT `eq:T0claim`)

Following Appendix A of Matomäki–Radziwiłł–Tao (arXiv:1503.05121, v3, Lemmas A.6 and A.7),
we reduce the near-peak pointwise bound on `T₀` (`|t - t₁| ≤ (log X)^(1/16)`, `M₀ < (1/8) log log X`)
to two ingredients:
1. (`H1`) **Renormalization (`le:renorm`)**: for every `u ∈ [X/2, 2X]` and every subset `𝒜` of
   active indices `j`, `∑_{n ≤ u} g_𝒜(n) f(n) n^{-it}` equals
   `(u^{i(t₁ - t)} / (1 + i(t₁ - t))) * ∑_{n ≤ u} g_𝒜(n) f(n) n^{-it₁} + O(u / (log X)^(1/10))`.
2. (`H2`) **Halász-style bound at `t₁` (`eq:normclaim`)**: for every `u ∈ [X/2, 2X]`,
   `‖∑_{n ≤ u} 1_{S_cond}(n) f(n) n^{-it₁}‖ ≪ u * (exp(-M₀ / 2) + (log X)^(-1/16))`.
`main` proves the cardinality bound `2^J ≤ 2^20 * (log X)^(1/32)`, inclusion-exclusion for `1_{S_cond}`,
and Abel summation from `∑_{n ≤ u} a_n n^{-it}` to `∑_{⌈X⌉₊ ≤ n ≤ ⌊2X⌋₊} a_n n^{-(1+it)}`.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-- MRT Lemma A.7 (`le:renorm`): renormalization from `t` to `t₁` for each `𝒜 ⊆ Jset`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ u : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X / 2 ≤ u → u ≤ 2 * X →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ X →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)
    M₀ < (1 / 8 : ℝ) * Real.log (Real.log X) →
    ∀ t : ℝ, |t| ≤ X / 2 → |t - t₁| ≤ Real.log X ^ (1 / 16 : ℝ) →
    let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j =>
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)))
    ∀ 𝒜 : Finset ℕ, 𝒜 ⊆ Jset →
    let gSub : ℕ → ℂ := fun n =>
      if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
        ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
           (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
      then 1 else 0
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gSub n * f n * (n : ℂ) ^ (-Complex.I * t)) -
      ((u : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t))) *
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gSub n * f n * (n : ℂ) ^ (-Complex.I * t₁))‖ ≤
      C * u / Real.log X ^ (2 / 25 : ℝ)

/-- MRT `eq:normclaim`: Halász-style bound at `t₁` for `S_cond.indicator f`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ u : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X / 2 ≤ u → u ≤ 2 * X →
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ 3 * X / 4 →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)
    M₀ < (1 / 8 : ℝ) * Real.log (Real.log X) →
    (∀ t : ℝ, |t| ≤ X →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁)‖ ≤
      C * u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ))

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
      have hj_le : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
        have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ hj1R (by omega)
      have hpow1 : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ hlQ
      nlinarith

lemma two_pow_Jset_card_le {X Q₁ : ℝ} (hX : Real.exp 16 ≤ X) (hlQ : 1 ≤ Real.log Q₁) :
    ((2 : ℝ) ^ ((Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)))).card) ≤
      (2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ) := by
  set Jset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j : ℕ =>
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)))
  have hlX16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hX
  have h1r : (1 : ℝ) ≤ Real.log X ^ (1 / 64 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hcard : Jset.card ≤ 256
  · calc (2 : ℝ) ^ Jset.card
        ≤ (2 : ℝ) ^ 256 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ (2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ) := by nlinarith
  · push_neg at hcard
    have hne : Jset.Nonempty := Finset.card_pos.1 (by omega)
    set M := Jset.max' hne
    have hM_mem : M ∈ Jset := Finset.max'_mem _ hne
    have hsub : Jset ⊆ Finset.Icc 1 M := fun j hj => by
      rw [Finset.mem_Icc]
      exact ⟨((Jset_mem_iff hX hlQ j).1 hj).1, Finset.le_max' _ _ hj⟩
    have hcard_le : Jset.card ≤ M := by
      simpa using Finset.card_le_card hsub
    have hM256 : 256 ≤ M := by omega
    have hMne1 : M ≠ 1 := by omega
    have hQM : Real.exp ((M : ℝ) ^ (4 * M + 2) * Real.log Q₁ ^ M) ≤
        Real.exp (Real.sqrt (Real.log X)) := by
      have := ((Jset_mem_iff hX hlQ M).1 hM_mem).2
      simpa [hMne1] using this
    have hlog := Real.exp_le_exp.1 hQM
    have hpow1 : (1 : ℝ) ≤ Real.log Q₁ ^ M := one_le_pow₀ hlQ
    have h256M : (256 : ℝ) ^ (4 * M) ≤ (M : ℝ) ^ (4 * M + 2) := by
      have h256 : (256 : ℝ) ≤ M := by exact_mod_cast (by omega : 256 ≤ M)
      calc (256 : ℝ) ^ (4 * M) ≤ (M : ℝ) ^ (4 * M) := pow_le_pow_left₀ (by norm_num) h256 _
        _ ≤ (M : ℝ) ^ (4 * M + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2_32M : ((2 : ℝ) ^ M) ^ 32 ≤ Real.sqrt (Real.log X) := by
      have heq : ((2 : ℝ) ^ M) ^ 32 = (256 : ℝ) ^ (4 * M) := by
        rw [← pow_mul, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]; ring
      rw [heq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 256) (4 * M)]
    have h2M_le : (2 : ℝ) ^ M ≤ Real.log X ^ (1 / 64 : ℝ) := by
      have hr : Real.log X ^ (1 / 64 : ℝ) = (Real.sqrt (Real.log X)) ^ (1 / 32 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hr]
      have h1 : (((2 : ℝ) ^ M) ^ (32 : ℝ)) ^ (1 / 32 : ℝ) ≤ (Real.sqrt (Real.log X)) ^ (1 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using h2_32M) (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    calc (2 : ℝ) ^ Jset.card
        ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hcard_le
      _ ≤ Real.log X ^ (1 / 64 : ℝ) := h2M_le
      _ ≤ (2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ) := by nlinarith

lemma incl_excl_Scond {X P₁ Q₁ : ℝ} (hX : Real.exp 16 ≤ X) (hlQ : 1 ≤ Real.log Q₁) (n : ℕ) :
    let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j =>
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
  set Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j =>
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
      have := h hjmem
      push_neg at this
      exact this
    · intro h j hj
      obtain ⟨hj1, hQ⟩ := (Jset_mem_iff hX hlQ j).1 hj
      push_neg
      exact h j hj1 hQ
  by_cases hBe : B = ∅
  · rw [hBe, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
    rw [Set.indicator_of_mem (hB_empty.1 hBe)]
  · rw [Set.indicator_of_notMem (fun hn => hBe (hB_empty.2 hn))]
    have hpow := Finset.sum_powerset_neg_one_pow_card (x := B)
    have hcast : (∑ 𝒜 ∈ B.powerset, (-1 : ℤ) ^ 𝒜.card : ℤ) = 0 := by simpa [hBe] using hpow
    have : (∑ 𝒜 ∈ B.powerset, (-1 : ℂ) ^ 𝒜.card) = ((∑ 𝒜 ∈ B.powerset, (-1 : ℤ) ^ 𝒜.card : ℤ) : ℂ) := by
      push_cast; rfl
    rw [this, hcast, Int.cast_zero]

lemma abel_sum_Icc (a : ℕ → ℂ) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (hBA : B ≤ 2 * A)
    (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ m : ℕ, A - 1 ≤ m → m ≤ B → ‖∑ n ∈ Finset.Icc 1 m, a n‖ ≤ K * m) :
    ‖∑ n ∈ Finset.Icc A B, a n * (n : ℂ)⁻¹‖ ≤ 4 * K := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, a n
  have ha_eq : ∀ n : ℕ, 1 ≤ n → a n = S n - S (n - 1) := by
    intro n hn; simp only [S]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]; ring
  have htel : ∑ n ∈ Finset.Icc A B, a n * (n : ℂ)⁻¹ =
      S B * (B : ℂ)⁻¹ - S (A - 1) * (A : ℂ)⁻¹ +
        ∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹) := by
    clear hBA hS
    induction B, hAB using Nat.le_induction with
    | base => simp [ha_eq A hA, sub_mul]
    | succ k hAk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp),
        ha_eq (k + 1) hk1, Nat.add_sub_cancel]; ring
  rw [htel]
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have h1 : ‖S B * (B : ℂ)⁻¹‖ ≤ K := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc ‖S B‖ * (B : ℝ)⁻¹ ≤ (K * B) * (B : ℝ)⁻¹ := by gcongr; exact hS B (by omega) le_rfl
      _ = K := by field_simp
  have h2 : ‖S (A - 1) * (A : ℂ)⁻¹‖ ≤ K := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hAm : ((A - 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast Nat.sub_le A 1
    calc ‖S (A - 1)‖ * (A : ℝ)⁻¹ ≤ (K * (A - 1 : ℕ)) * (A : ℝ)⁻¹ := by
          gcongr; exact hS (A - 1) le_rfl (by omega)
      _ ≤ (K * A) * (A : ℝ)⁻¹ := by gcongr
      _ = K := by field_simp
  have h3 : ‖∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖ ≤ 2 * K := by
    have hterm : ∀ n ∈ Finset.Ico A B,
        ‖S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖ ≤ K * (1 / (n : ℝ)) := by
      intro n hn; rw [Finset.mem_Ico] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hdiff : ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹) =
          ((1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; simp [one_div]
      have hnn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        have : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [norm_mul, hdiff, Complex.norm_real, Real.norm_of_nonneg hnn]
      have hSn := hS n (by omega) (by omega)
      have heq : (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * n = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn0 (by exact_mod_cast Nat.le_succ n)
      calc ‖S n‖ * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ (K * n) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = K * ((1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * n) := by ring
        _ = K * (1 / ((n + 1 : ℕ) : ℝ)) := by rw [heq]
        _ ≤ K * (1 / (n : ℝ)) := by gcongr
    have hbound_harm : ∑ n ∈ Finset.Ico A B, (1 : ℝ) / (n : ℝ) ≤ 2 := by
      have hBAR : (B : ℝ) ≤ 2 * A := by exact_mod_cast hBA
      calc ∑ n ∈ Finset.Ico A B, (1 : ℝ) / (n : ℝ)
          ≤ ∑ _n ∈ Finset.Ico A B, (1 : ℝ) / (A : ℝ) := by
            refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hA0 (by exact_mod_cast (Finset.mem_Ico.1 hn).1)
        _ = ((Finset.Ico A B).card : ℝ) * (1 / (A : ℝ)) := by simp
        _ ≤ (B : ℝ) * (1 / (A : ℝ)) := by
            have : (Finset.Ico A B).card ≤ B := by simp
            gcongr
        _ ≤ (2 * A) * (1 / (A : ℝ)) := by gcongr
        _ = 2 := by field_simp
    calc ‖∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖
        ≤ ∑ n ∈ Finset.Ico A B, ‖S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico A B, K * (1 / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = K * ∑ n ∈ Finset.Ico A B, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ K * 2 := by gcongr
      _ = 2 * K := by ring
  calc ‖S B * (B : ℂ)⁻¹ - S (A - 1) * (A : ℂ)⁻¹ +
          ∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖
      ≤ ‖S B * (B : ℂ)⁻¹ - S (A - 1) * (A : ℂ)⁻¹‖ +
          ‖∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖ := norm_add_le _ _
    _ ≤ ‖S B * (B : ℂ)⁻¹‖ + ‖S (A - 1) * (A : ℂ)⁻¹‖ +
          ‖∑ n ∈ Finset.Ico A B, S n * ((n : ℂ)⁻¹ - ((n + 1 : ℕ) : ℂ)⁻¹)‖ := by
        linarith [norm_sub_le (S B * (B : ℂ)⁻¹) (S (A - 1) * (A : ℂ)⁻¹)]
    _ ≤ K + K + 2 * K := by linarith
    _ = 4 * K := by ring

lemma cpow_split (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + Complex.I * t)) = (n : ℂ) ^ (-Complex.I * t) * (n : ℂ)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0]
  have he : Complex.log (n : ℂ) * -(1 + Complex.I * t) =
      Complex.log (n : ℂ) * (-Complex.I * t) + (-Complex.log (n : ℂ)) := by ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_log hn0]

lemma norm_shift_factor (u : ℝ) (hu : 0 < u) (s : ℝ) :
    ‖(u : ℂ) ^ (Complex.I * s) / (1 + Complex.I * s)‖ ≤ 2 / (1 + |s|) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hnum : ‖(u : ℂ) ^ (Complex.I * s)‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log hu.le]
    have : (Real.log u : ℂ) * (Complex.I * s) = ↑(Real.log u * s) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hden : (1 + |s|) / 2 ≤ ‖(1 : ℂ) + Complex.I * s‖ := by
    have hsq : ‖(1 : ℂ) + Complex.I * s‖ ^ 2 = 1 + s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hnn : 0 ≤ ‖(1 : ℂ) + Complex.I * s‖ := norm_nonneg _
    have hle : ((1 + |s|) / 2) ^ 2 ≤ 1 + s ^ 2 := by
      have : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith [sq_nonneg (1 - |s|)]
    nlinarith [sq_nonneg ((1 + |s|) / 2 - ‖(1 : ℂ) + Complex.I * s‖)]
  rw [norm_div, hnum]
  calc 1 / ‖(1 : ℂ) + Complex.I * s‖
      ≤ 1 / ((1 + |s|) / 2) := one_div_le_one_div_of_le (by positivity) hden
    _ = 2 / (1 + |s|) := by field_simp

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hRen⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hHal⟩
  set C : ℝ := 4 * (2 * C₂ + C₁ * (2 : ℝ) ^ 256) with hCdef
  refine ⟨C, max (max P₀₁ P₀₂) 3, max (max X₁₁ X₁₂) (Real.exp 16), by positivity,
    fun X P₁ Q₁ hX hP₀ hlogQ hPQ hQX => ?_⟩
  intro S f hf1 hfm hfb t₁ ht₁ M₀ hM₀lt ht₁_min t ht_abs ht_diff
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe16 : Real.exp 16 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hXe16
  have hX4 : 4 ≤ X := le_trans (by have := Real.add_one_le_exp (16 : ℝ); linarith) hXe16
  have hP01 : P₀₁ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP02 : P₀₂ ≤ P₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hlQ1 : 1 ≤ Real.log Q₁ := by
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hQ3)
  have hlX16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hXe16
  set Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j =>
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)))
  set Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
    (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
  have hS_eq : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) =
      (Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t)) * (n : ℂ)⁻¹ := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : X ≤ (n : ℝ) := Nat.ceil_le.1 hn.1
    have hn2 : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).1 hn.2
    have hn0 : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) hn.1
    rw [cpow_split n hn0 t]
    have hmem : n ∈ S ↔ n ∈ Scond := by
      simp only [S, Scond, Set.mem_setOf_eq]
      exact ⟨fun h => h.2.2, fun h => ⟨hn1, hn2, h⟩⟩
    by_cases h : n ∈ Scond
    · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem (fun hs => h (hmem.1 hs)), Set.indicator_of_notMem h]; simp
  rw [Finset.sum_congr rfl hS_eq]
  set K : ℝ := (2 * C₂ + C₁ * (2 : ℝ) ^ 256) *
    (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / Real.log X ^ (1 / 16 : ℝ)) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hA1 : 1 ≤ ⌈X⌉₊ := Nat.ceil_pos.2 hX0
  have hAB : ⌈X⌉₊ ≤ ⌊2 * X⌋₊ := by
    have h1 : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0.le).le
    have h2 : 2 * X - 1 ≤ (⌊2 * X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (2 * X)]
    exact_mod_cast (by linarith : (⌈X⌉₊ : ℝ) ≤ (⌊2 * X⌋₊ : ℝ))
  have hBA : ⌊2 * X⌋₊ ≤ 2 * ⌈X⌉₊ := by
    have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h3 : (⌊2 * X⌋₊ : ℝ) ≤ ((2 * ⌈X⌉₊ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  refine (abel_sum_Icc (fun n => Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t))
    ⌈X⌉₊ ⌊2 * X⌋₊ hA1 hAB hBA K hK0 ?_).trans (le_of_eq (by rw [hCdef, hKdef]; ring))
  intro m hm1 hm2
  have hm_lo : X / 2 ≤ (m : ℝ) := by
    have h1 : ((⌈X⌉₊ - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
    have h2 : X - 1 ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by
      have : (⌈X⌉₊ : ℝ) = ((⌈X⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hA1).symm
      linarith [Nat.le_ceil X]
    linarith
  have hm_hi : (m : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hm2) (Nat.floor_le (by linarith))
  have hm0 : (0 : ℝ) < m := by linarith
  have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  let gSub : Finset ℕ → ℕ → ℂ := fun 𝒜 n =>
    if ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
      ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
         (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
    then 1 else 0
  have hIE : ∀ s : ℝ, ∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * s) =
      ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
        ∑ n ∈ Finset.Icc 1 m, gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * s) := by
    intro s
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hterm : ∑ 𝒜 ∈ Jset.powerset,
        (-1 : ℂ) ^ 𝒜.card * (gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * s)) =
        (∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card * gSub 𝒜 n) *
          (f n * (n : ℂ) ^ (-Complex.I * s)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun 𝒜 _ => by ring
    have hIE1 := incl_excl_Scond (P₁ := P₁) hXe16 hlQ1 n
    dsimp only at hIE1
    rw [hterm]
    change Scond.indicator f n * (n : ℂ) ^ (-Complex.I * s) =
      (∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card * gSub 𝒜 n) * (f n * (n : ℂ) ^ (-Complex.I * s))
    rw [show (∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card * gSub 𝒜 n) =
        Scond.indicator (fun _ => (1 : ℂ)) n from hIE1]
    by_cases hn : n ∈ Scond <;> simp [Set.indicator, hn]
  set α : ℂ := ((m : ℝ) : ℂ) ^ (Complex.I * (t₁ - t)) / (1 + Complex.I * (t₁ - t)) with hαdef
  have hdiff_eq :
      (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t)) -
        α * (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁)) =
      ∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
        ((∑ n ∈ Finset.Icc 1 m, gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * t)) -
          α * (∑ n ∈ Finset.Icc 1 m, gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * t₁))) := by
    rw [hIE t, hIE t₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun 𝒜 _ => by ring
  have hdiff_bd :
      ‖(∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t)) -
        α * (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁))‖ ≤
      C₁ * (2 : ℝ) ^ 256 * (1 / Real.log X ^ (1 / 16 : ℝ)) * m := by
    rw [hdiff_eq]
    have hsum_le :
        ‖∑ 𝒜 ∈ Jset.powerset, (-1 : ℂ) ^ 𝒜.card *
          ((∑ n ∈ Finset.Icc 1 m, gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * t)) -
            α * (∑ n ∈ Finset.Icc 1 m, gSub 𝒜 n * f n * (n : ℂ) ^ (-Complex.I * t₁)))‖ ≤
        ∑ _𝒜 ∈ Jset.powerset, (C₁ * (m : ℝ) / Real.log X ^ (2 / 25 : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝒜 h𝒜 => ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h1 := hRen X P₁ Q₁ (m : ℝ) hX11 hP01 hlogQ hPQ hQX hm_lo hm_hi f hf1 hfm hfb t₁ ht₁ hM₀lt t ht_abs ht_diff 𝒜 (Finset.mem_powerset.1 h𝒜)
      simpa [hfl, hαdef, gSub] using h1
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow := two_pow_Jset_card_le hXe16 hlQ1
    have hexp_log : Real.log X ^ (1 / 64 : ℝ) / Real.log X ^ (2 / 25 : ℝ) ≤
        1 / Real.log X ^ (1 / 16 : ℝ) := by
      have hl0 : 0 < Real.log X := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hl0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (2 : ℝ) ^ Jset.card * (C₁ * m / Real.log X ^ (2 / 25 : ℝ))
        ≤ ((2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ)) * (C₁ * m / Real.log X ^ (2 / 25 : ℝ)) := by gcongr
      _ = C₁ * (2 : ℝ) ^ 256 * (Real.log X ^ (1 / 64 : ℝ) / Real.log X ^ (2 / 25 : ℝ)) * m := by ring
      _ ≤ C₁ * (2 : ℝ) ^ 256 * (1 / Real.log X ^ (1 / 16 : ℝ)) * m := by gcongr
  have hmain_bd :
      ‖α * (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁))‖ ≤
      2 * C₂ * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / Real.log X ^ (1 / 16 : ℝ)) * m := by
    rw [norm_mul]
    have hα_bd : ‖α‖ ≤ 2 / (1 + |t - t₁|) := by
      simpa [hαdef, abs_sub_comm] using norm_shift_factor (m : ℝ) hm0 (t₁ - t)
    have ht₁_34 : |t₁| ≤ 3 * X / 4 := by
      have hlog_le : Real.log X ^ (1 / 16 : ℝ) ≤ X / 4 := by
        have hl1 : (1 : ℝ) ≤ Real.log X := by linarith
        have h1 : Real.log X ^ (1 / 16 : ℝ) ≤ Real.log X := by
          have := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : (1 / 16 : ℝ) ≤ 1)
          simpa using this
        have h2 : 4 * Real.log X ≤ X := by
          have h4 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log X) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h4
          rw [Real.exp_log hX0] at h4
          nlinarith [sq_nonneg (Real.log X)]
        linarith
      have htri1 : |t₁| ≤ |t| + |t - t₁| := by
        have : |t₁| = |t - (t - t₁)| := by ring_nf
        rw [this]; exact abs_sub t (t - t₁)
      linarith
    have h2 := hHal X P₁ Q₁ (m : ℝ) hX12 hP02 hlogQ hPQ hQX hm_lo hm_hi f hf1 hfm hfb t₁ ht₁_34 hM₀lt ht₁_min
    rw [hfl] at h2
    calc ‖α‖ * ‖∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁)‖
        ≤ (2 / (1 + |t - t₁|)) * (C₂ * m * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ))) := by gcongr
      _ = 2 * C₂ * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) +
            (1 / (1 + |t - t₁|)) * (1 / Real.log X ^ (1 / 16 : ℝ))) * m := by ring
      _ ≤ 2 * C₂ * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / Real.log X ^ (1 / 16 : ℝ)) * m := by
          have h1s : 1 / (1 + |t - t₁|) ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg (t - t₁)]) (by positivity)
          have hlog0 : 0 ≤ 1 / Real.log X ^ (1 / 16 : ℝ) := by positivity
          have : (1 / (1 + |t - t₁|)) * (1 / Real.log X ^ (1 / 16 : ℝ)) ≤ 1 * (1 / Real.log X ^ (1 / 16 : ℝ)) := by gcongr
          rw [one_mul] at this
          gcongr
  have htri := norm_le_norm_sub_add
    (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t))
    (α * (∑ n ∈ Finset.Icc 1 m, Scond.indicator f n * (n : ℂ) ^ (-Complex.I * t₁)))
  have hcomb :
      C₁ * (2 : ℝ) ^ 256 * (1 / Real.log X ^ (1 / 16 : ℝ)) * m +
        2 * C₂ * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / Real.log X ^ (1 / 16 : ℝ)) * m ≤
      K * m := by
    rw [hKdef]
    have hnn1 : 0 ≤ Real.exp (-M₀ / 2) / (1 + |t - t₁|) := by positivity
    nlinarith [mul_nonneg hnn1 hm0.le]
  linarith

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
