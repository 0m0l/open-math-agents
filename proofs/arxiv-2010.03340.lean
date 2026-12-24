import OMAStatements.S_arxiv_2010_03340
import Mathlib

open OMA.S_arxiv_2010_03340 in
theorem OMA.arxiv2010_03340_inf (mean : ℝ → ℝ) (L : ℕ) (η : ℝ) (hL : 0 < L)
    (hmono : Monotone mean) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, mean (timeGrid L η n) - mean (timeGrid L η 0) ≤ c * (n : ℝ)) :
    {n : ℕ | mean (timeGrid L η (n + 1)) - mean (timeGrid L η n) ≤ c + 1}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hbig : ∀ n, N < n → c + 1 < mean (timeGrid L η (n + 1)) - mean (timeGrid L η n) := by
    intro n hn
    by_contra h
    push Not at h
    exact absurd (hN h) (by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hgrid : ∀ a b : ℕ, a ≤ b → timeGrid L η a ≤ timeGrid L η b := by
    intro a b hab
    unfold timeGrid
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have := div_le_div_of_nonneg_right this hLr.le
    linarith
  have hgrow : ∀ m : ℕ, mean (timeGrid L η (N + 1)) + m * (c + 1) ≤
      mean (timeGrid L η (N + 1 + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hbig (N + 1 + m) (by omega)
      rw [show N + 1 + (m + 1) = N + 1 + m + 1 by ring]
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (c * (N + 1))
  have h1 := hgrow m
  have h2 := hc (N + 1 + m)
  have h3 := hmono (hgrid 0 (N + 1) (by omega))
  push_cast at h2
  nlinarith

open OMA.S_arxiv_2010_03340 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340.main := by
  intro mean L η δ hL hη _ _ hmono ⟨c, hc0, hc⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set G := {n : ℕ | mean (timeGrid L η (n + 1)) - mean (timeGrid L η n) ≤ c + 1} with hG
  have hinf : G.Infinite := OMA.arxiv2010_03340_inf mean L η hL hmono c hc0 hc
  have hex : ∀ a : ℕ, ∃ b ∈ G, a < b := fun a => hinf.exists_gt a
  choose g hgG hgt using hex
  obtain ⟨k, hk0, hks⟩ : ∃ k : ℕ → ℕ, k 0 = g 0 ∧ ∀ j, k (j + 1) = g (k j + (j + 1) ^ 2) :=
    ⟨fun j => Nat.rec (motive := fun _ => ℕ) (g 0) (fun j kj => g (kj + (j + 1) ^ 2)) j,
      rfl, fun j => rfl⟩
  have hkG : ∀ j, k j ∈ G := by
    intro j
    cases j with
    | zero => rw [hk0]; exact hgG 0
    | succ j => rw [hks]; exact hgG _
  have hkmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hks]
    have := hgt (k j + (j + 1) ^ 2)
    omega
  have hksq : ∀ j, j ^ 2 ≤ k j := by
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [hks]
      have := hgt (k j + (j + 1) ^ 2)
      omega
  have hstep : ∀ n : ℕ, timeGrid L η n + 1 / (L : ℝ) = timeGrid L η (n + 1) := by
    intro n
    unfold timeGrid
    push_cast
    ring
  refine ⟨k, hkmono, ?_, c + 1, ?_⟩
  · have hempty : {a : ℝ | ∀ᶠ j in Filter.atTop, timeGrid L η (k j) / (j : ℝ) ≤ a} = ∅ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hev
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨j0, hj0⟩ := exists_nat_gt (a * L)
      set j := max (max N 1) j0 with hj
      have hjN : N ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
      have hj1 : 1 ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
      have hjj0 : j0 ≤ j := le_max_right _ _
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjgt : a * L < j := lt_of_lt_of_le hj0 (by exact_mod_cast hjj0)
      have hkj := (Nat.cast_le (α := ℝ)).mpr (hksq j)
      push_cast at hkj
      have h1 := hN j hjN
      rw [div_le_iff₀ hjr] at h1
      unfold timeGrid at h1
      have h2 : a * j < (j : ℝ) ^ 2 / L := by
        rw [lt_div_iff₀ hLr]
        nlinarith
      have h3 : (j : ℝ) ^ 2 / L ≤ (k j : ℝ) / L := div_le_div_of_nonneg_right hkj hLr.le
      linarith
    rw [Filter.limsup_eq, hempty, Real.sInf_empty]
    positivity
  · intro j
    simp only
    rw [hstep]
    refine ⟨?_, hkG j⟩
    have : timeGrid L η (k j) ≤ timeGrid L η (k j + 1) := by
      rw [← hstep]
      have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
      linarith
    linarith [hmono this]
