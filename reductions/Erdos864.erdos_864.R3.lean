-- The weighted-reflection and translated-Cauchy–Schwarz argument is adapted from open PR #189634,
-- itself based on reflection note 124656.
-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«864»
import Mathlib

/-!
# Reduction Erdos864.erdos_864.R3 of Erdős Problem 864

The target asks: if `A ⊆ {1,…,N}` has at most one sum `n = a + b` (`a ≤ b` in `A`) with more than
one representation, is `|A| ≤ (1+o(1)) (2/√3) √N`?

This reduction separates the reflected core from the rest.  Fix the exceptional sum `s`
(every collision of unordered pairs of `A` has sum `s`), and let
`P = {a ∈ A : s - a ∈ A}` be the reflected core, `p = |P|`, `k = |A|`.
`H2` is the SPARSE case `5p ≤ 2k` and it is PROVED here, by a weighted difference count: weight `7`
on `P`, `10` elsewhere.  For every `h > 0` at most two pairs `(x, x+h)` lie in `A²`; if two do,
the two cross sums `x + (y+h) = y + (x+h)` exhibit a collision with sum `x+y+h = s`, so all four
endpoints are in `P` and the total weight of the two pairs is `2·7·7 = 98 ≤ 100`.  A
Cauchy-Schwarz second moment over `t = 100k` translates then gives
`(10k - 3p)^2 ≤ 101 (N + 100k + 1)`, and `5p ≤ 2k` makes the left side `≥ (44k/5)^2`, whence
`3k^2 ≤ 4N` for `N` large.  `H1` is what remains: the DENSE core case `5p > 2k`.

H1 is strictly weaker than the target (it is the same conclusion on the subclass `5p > 2k`), and
H2 is a genuine whole case of the problem, proved in this file.
-/

namespace OMA.R_Erdos864_erdos_864_R3

open Filter

/-- **Exceptional sum.** If `A` has at most one repeated sum then some `s` absorbs every
collision of unordered pairs: two distinct pairs with equal sum always sum to `s`.
(The `∃s` form used by the merged reduction `R1`; here we use that it always exists, also for
Sidon `A`, where the condition is vacuous.) -/
lemma exceptional_sum (A : Finset ℕ) (hA : Erdos864.HasAtMostOneRepeatedSum A) :
    ∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s := by
  classical
  have key : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) →
      1 < (Erdos864.sumRepresentations A (a + b)).card := by
    intro a ha b hb c hc d hd hab hcd hs hne
    have h1 : (a, b) ∈ Erdos864.sumRepresentations A (a + b) := by
      simp [Erdos864.sumRepresentations, ha, hb, hab]
    have h2 : (c, d) ∈ Erdos864.sumRepresentations A (a + b) := by
      simp [Erdos864.sumRepresentations, hc, hd, hcd, hs]
    exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩
  by_cases hex : ∃ n, 1 < (Erdos864.sumRepresentations A n).card
  · obtain ⟨n, hn⟩ := hex
    exact ⟨n, fun a ha b hb c hc d hd hab hcd hs hne =>
      hA _ _ (key a ha b hb c hc d hd hab hcd hs hne) hn⟩
  · push_neg at hex
    exact ⟨0, fun a ha b hb c hc d hd hab hcd hs hne =>
      absurd (key a ha b hb c hc d hd hab hcd hs hne) (not_lt.mpr (hex _))⟩

end OMA.R_Erdos864_erdos_864_R3

namespace OMA.R_Erdos864_erdos_864_R3

open Filter

/-- Two pairs with the same `min` and the same `max` coincide up to swapping the entries. -/
private lemma pair_eq_or_swap_of_minmax_eq {i₁ i₂ j₁ j₂ : ℕ}
    (h1 : min i₁ i₂ = min j₁ j₂) (h2 : max i₁ i₂ = max j₁ j₂) :
    (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
  rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
  · simp only [min_eq_left hi, max_eq_right hi, min_eq_left hj, max_eq_right hj] at h1 h2
    exact Or.inl ⟨h1, h2⟩
  · simp only [min_eq_left hi, max_eq_right hi, min_eq_right hj, max_eq_left hj] at h1 h2
    exact Or.inr ⟨h1, h2⟩
  · simp only [min_eq_right hi, max_eq_left hi, min_eq_left hj, max_eq_right hj] at h1 h2
    exact Or.inr ⟨h2, h1⟩
  · simp only [min_eq_right hi, max_eq_left hi, min_eq_right hj, max_eq_left hj] at h1 h2
    exact Or.inl ⟨h2, h1⟩

private lemma mem_reflected {A : Finset ℕ} {s a : ℕ} :
    a ∈ A.filter (fun a => s - a ∈ A) ↔ a ∈ A ∧ s - a ∈ A := Finset.mem_filter

private lemma min_add_max_nat (u v : ℕ) : min u v + max u v = u + v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    omega

private lemma min_mem {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) : min u v ∈ A := by
  rcases min_cases u v with ⟨e, _⟩ | ⟨e, _⟩
  · rwa [e]
  · rwa [e]

private lemma max_mem {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) : max u v ∈ A := by
  rcases max_cases u v with ⟨e, _⟩ | ⟨e, _⟩
  · rwa [e]
  · rwa [e]

/-- Key computation: two distinct pairs at distance `h > 0` inside `A` force `s = x + y + h`. -/
private lemma pair_sum_eq (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) {x : ℕ} (hx : x ∈ A) (hxh : x + h ∈ A)
    {y : ℕ} (hy : y ∈ A) (hyh : y + h ∈ A) (hxy : x ≠ y) :
    s = x + y + h := by
  have hne : (min x (y + h), max x (y + h)) ≠ (min y (x + h), max y (x + h)) := by
    intro heq
    have h1 : min x (y + h) = min y (x + h) := congrArg Prod.fst heq
    have h2 : max x (y + h) = max y (x + h) := congrArg Prod.snd heq
    rcases pair_eq_or_swap_of_minmax_eq h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hxy e1
    · omega
  have hs := hcol (min x (y + h)) (min_mem hx hyh) (max x (y + h)) (max_mem hx hyh)
    (min y (x + h)) (min_mem hy hxh) (max y (x + h)) (max_mem hy hxh)
    min_le_max min_le_max
    (by rw [min_add_max_nat, min_add_max_nat]; omega) hne
  have hsum : min x (y + h) + max x (y + h) = x + (y + h) := min_add_max_nat _ _
  omega

/-- **Lemma 1.** Two distinct pairs at distance `h > 0` inside `A` put all four endpoints
into the reflected set `P`. -/
theorem two_pairs (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) (x : ℕ) (hx : x ∈ A) (hxh : x + h ∈ A)
    (y : ℕ) (hy : y ∈ A) (hyh : y + h ∈ A) (hxy : x ≠ y) :
    x ∈ A.filter (fun a => s - a ∈ A) ∧ x + h ∈ A.filter (fun a => s - a ∈ A) ∧ y ∈ A.filter (fun a => s - a ∈ A) ∧ y + h ∈ A.filter (fun a => s - a ∈ A) := by
  have hs : s = x + y + h := pair_sum_eq A s hcol h hh hx hxh hy hyh hxy
  have h1 : s - x = y + h := by omega
  have h2 : s - (x + h) = y := by omega
  have h3 : s - y = x + h := by omega
  have h4 : s - (y + h) = x := by omega
  exact ⟨mem_reflected.mpr ⟨hx, h1 ▸ hyh⟩, mem_reflected.mpr ⟨hxh, h2 ▸ hy⟩,
    mem_reflected.mpr ⟨hy, h3 ▸ hxh⟩, mem_reflected.mpr ⟨hyh, h4 ▸ hx⟩⟩

/-- **Lemma 2.** For `h > 0` at most two elements of `A` have `x + h ∈ A`. -/
theorem filter_card_le_two (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) :
    (A.filter (fun x => x + h ∈ A)).card ≤ 2 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hcon
  simp only [Finset.mem_filter] at hx hy hz
  have h1 : s = x + y + h := pair_sum_eq A s hcol h hh hx.1 hx.2 hy.1 hy.2 hxy
  have h2 : s = x + z + h := pair_sum_eq A s hcol h hh hx.1 hx.2 hz.1 hz.2 hxz
  have hyz' : y = z := by omega
  exact hyz hyz'

/-- **Lemma 3.** The weighted number of pairs at distance `h > 0` is at most `100`. -/
theorem weighted_bound (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) :
    ∑ x ∈ A.filter (fun x => x + h ∈ A), ((if x ∈ A.filter (fun a => s - a ∈ A) then 7 else 10) * (if x + h ∈ A.filter (fun a => s - a ∈ A) then 7 else 10)) ≤ 100 := by
  classical
  set F := A.filter (fun x => x + h ∈ A) with hF
  have hcard : F.card ≤ 2 := by rw [hF]; exact filter_card_le_two A s hcol h hh
  have hmem : ∀ z ∈ F, z ∈ A ∧ z + h ∈ A := by
    intro z hz
    rw [hF] at hz
    simpa using hz
  have hw10 : ∀ x, (if x ∈ A.filter (fun a => s - a ∈ A) then 7 else 10) ≤ 10 := by
    intro x
    split_ifs <;> omega
  have hw7 : ∀ x, x ∈ A.filter (fun a => s - a ∈ A) → (if x ∈ A.filter (fun a => s - a ∈ A) then 7 else 10) = 7 := by
    intro x hx
    simp only [if_pos hx]
  have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rw [h0]
    simp
  · obtain ⟨x, hFx⟩ := Finset.card_eq_one.mp h1
    rw [hFx, Finset.sum_singleton]
    calc (if x ∈ A.filter (fun a => s - a ∈ A) then 7 else 10) * (if x + h ∈ A.filter (fun a => s - a ∈ A) then 7 else 10) ≤ 10 * 10 := Nat.mul_le_mul (hw10 x) (hw10 (x + h))
      _ = 100 := by norm_num
  · obtain ⟨x, y, hxy, hFx⟩ := Finset.card_eq_two.mp h2
    rw [hFx] at hmem
    rw [hFx, Finset.sum_pair hxy]
    obtain ⟨hxA, hxhA⟩ := hmem x (by simp)
    obtain ⟨hyA, hyhA⟩ := hmem y (by simp)
    obtain ⟨hxP, hxhP, hyP, hyhP⟩ := two_pairs A s hcol h hh x hxA hxhA y hyA hyhA hxy
    rw [hw7 x hxP, hw7 (x + h) hxhP, hw7 y hyP, hw7 (y + h) hyhP]
    norm_num


/-- Reindex a window sum: if every point of `B` is above `t` and below `N+t`, then shifting the
window by `i < t` loses nothing. -/
private lemma window_sum (N t : ℕ) (B : Finset ℕ)
    (hB1 : ∀ b ∈ B, t + 1 ≤ b) (hB2 : ∀ b ∈ B, b ≤ N + t)
    (g : ℕ → ℝ) (hg : ∀ y, y ∉ B → g y = 0) :
    ∀ i : ℕ, i < t → ∑ x ∈ Finset.range (N + t + 1), g (x + i) = ∑ b ∈ B, g b := by
  intro i hi
  have h1 : ∑ x ∈ Finset.range (N + t + 1), g (x + i)
      = ∑ x ∈ (Finset.range (N + t + 1)).filter (fun x => x + i ∈ B), g (x + i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxb : x + i ∈ B
    · rw [if_pos hxb]
    · rw [if_neg hxb, hg (x + i) hxb]
  rw [h1]
  refine Finset.sum_bij (fun x _ => x + i) ?_ ?_ ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x1 hx1 x2 hx2 he
    omega
  · intro b hb
    refine ⟨b - i, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := hB1 b hb; have := hB2 b hb; omega
      · have hbi : (b - i) + i = b := by have := hB1 b hb; omega
        rw [hbi]
        exact hb
    · have := hB1 b hb; omega
  · intro x hx
    rfl

/-- Reindex a two-point window sum, `j > i`: the difference is `j - i`. -/
private lemma window_pair (N t : ℕ) (B : Finset ℕ)
    (hB1 : ∀ b ∈ B, t + 1 ≤ b) (hB2 : ∀ b ∈ B, b ≤ N + t)
    (V : ℕ → ℝ) (hVoff : ∀ y, y ∉ B → V y = 0)
    (i j : ℕ) (hi : i < t) (hij : i < j) :
    ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + j)
      = ∑ b ∈ B.filter (fun b => b + (j - i) ∈ B), V b * V (b + (j - i)) := by
  set d : ℕ := j - i with hd
  have hdpos : 0 < d := by omega
  have h1 : ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + j)
      = ∑ x ∈ (Finset.range (N + t + 1)).filter (fun x => x + i ∈ B), V (x + i) * V (x + j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxb : x + i ∈ B
    · rw [if_pos hxb]
    · rw [if_neg hxb, hVoff (x + i) hxb, zero_mul]
  rw [h1]
  have hbij : ∑ x ∈ (Finset.range (N + t + 1)).filter (fun x => x + i ∈ B),
        V (x + i) * V (x + j)
      = ∑ b ∈ B, V b * V (b + d) := by
    refine Finset.sum_bij (fun x _ => x + i) ?_ ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x1 hx1 x2 hx2 he
      omega
    · intro b hb
      refine ⟨b - i, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have := hB1 b hb; have := hB2 b hb; omega
        · have hbi : (b - i) + i = b := by have := hB1 b hb; omega
          rw [hbi]
          exact hb
      · have := hB1 b hb; omega
    · intro x hx
      have : x + j = (x + i) + d := by omega
      rw [this]
  rw [hbij]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hbd : b + d ∈ B
  · rw [if_pos hbd]
  · rw [if_neg hbd, hVoff (b + d) hbd, mul_zero]

/-- Reindex a two-point window sum, `i > j`: the difference is `i - j`. -/
private lemma window_pair' (N t : ℕ) (B : Finset ℕ)
    (hB1 : ∀ b ∈ B, t + 1 ≤ b) (hB2 : ∀ b ∈ B, b ≤ N + t)
    (V : ℕ → ℝ) (hVoff : ∀ y, y ∉ B → V y = 0)
    (i j : ℕ) (hj : j < t) (hij : j < i) :
    ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + j)
      = ∑ b ∈ B.filter (fun b => b + (i - j) ∈ B), V b * V (b + (i - j)) := by
  set d : ℕ := i - j with hd
  have hdpos : 0 < d := by omega
  have h1 : ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + j)
      = ∑ x ∈ (Finset.range (N + t + 1)).filter (fun x => x + j ∈ B), V (x + i) * V (x + j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxb : x + j ∈ B
    · rw [if_pos hxb]
    · rw [if_neg hxb, hVoff (x + j) hxb, mul_zero]
  rw [h1]
  have hbij : ∑ x ∈ (Finset.range (N + t + 1)).filter (fun x => x + j ∈ B),
        V (x + i) * V (x + j)
      = ∑ b ∈ B, V (b + d) * V b := by
    refine Finset.sum_bij (fun x _ => x + j) ?_ ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x1 hx1 x2 hx2 he
      omega
    · intro b hb
      refine ⟨b - j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have := hB1 b hb; have := hB2 b hb; omega
        · have hbj : (b - j) + j = b := by have := hB1 b hb; omega
          rw [hbj]
          exact hb
      · have := hB1 b hb; omega
    · intro x hx
      have : x + i = (x + j) + d := by omega
      rw [this]
  rw [hbij]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hbd : b + d ∈ B
  · rw [if_pos hbd]
    ring
  · rw [if_neg hbd, hVoff (b + d) hbd, zero_mul]

/-- **Translate second moment.** For nonnegative weights with every positive difference carrying
weight at most `100`, averaging over `t` translates and Cauchy-Schwarz gives the quoted bound. -/
lemma cs_bound (N t : ℕ) (ht : 1 ≤ t) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hS : ∀ h : ℕ, 0 < h → ∑ x ∈ A.filter (fun x => x + h ∈ A), w x * w (x + h) ≤ 100) :
    ((t : ℝ) * ∑ a ∈ A, w a) ^ 2 ≤
      ((N : ℝ) + (t : ℝ) + 1) * ((t : ℝ) * (∑ a ∈ A, (w a) ^ 2) + 100 * (t : ℝ) ^ 2) := by
  classical
  set B : Finset ℕ := A.image (fun a => a + t) with hBdef
  set V : ℕ → ℝ := fun y => if y ∈ B then w (y - t) else 0 with hVdef
  have hVval : ∀ y, V y = if y ∈ B then w (y - t) else 0 := by
    intro y
    rw [hVdef]
  have hB1 : ∀ b ∈ B, t + 1 ≤ b := by
    intro b hb
    rw [hBdef] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have := (Finset.mem_Icc.mp (hA ha)).1
    omega
  have hB2 : ∀ b ∈ B, b ≤ N + t := by
    intro b hb
    rw [hBdef] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have := (Finset.mem_Icc.mp (hA ha)).2
    omega
  have hV0 : ∀ y, 0 ≤ V y := by
    intro y
    rw [hVval y]
    split_ifs with h
    · exact hw _
    · norm_num
  have hVoff : ∀ y, y ∉ B → V y = 0 := by
    intro y hy
    rw [hVval y, if_neg hy]
  have hinj : Set.InjOn (fun a : ℕ => a + t) (A : Set ℕ) := by
    intro a ha c hc he
    simp only at he
    omega
  have hW1eq : ∑ b ∈ B, V b = ∑ a ∈ A, w a := by
    rw [hBdef, Finset.sum_image (s := A) (g := fun a => a + t) hinj]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hVval]
    rw [if_pos]
    · simp
    · exact Finset.mem_image_of_mem _ ha
  have hW2eq : ∑ b ∈ B, (V b) ^ 2 = ∑ a ∈ A, (w a) ^ 2 := by
    rw [hBdef, Finset.sum_image (s := A) (g := fun a => a + t) hinj]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hVval]
    rw [if_pos]
    · simp
    · exact Finset.mem_image_of_mem _ ha
  have hVS : ∀ h : ℕ, 0 < h → ∑ b ∈ B.filter (fun b => b + h ∈ B), V b * V (b + h) ≤ 100 := by
    intro h hh
    have key : ∑ b ∈ B.filter (fun b => b + h ∈ B), V b * V (b + h)
        = ∑ a ∈ A.filter (fun a => a + h ∈ A), w a * w (a + h) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [hBdef, Finset.sum_image (s := A) (g := fun a => a + t) hinj]
      apply Finset.sum_congr rfl
      intro a ha
      have hmem : a + t + h ∈ A.image (fun a => a + t) ↔ a + h ∈ A := by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a', ha', he⟩
          have h' : a' = a + h := by omega
          rw [h'] at ha'
          exact ha'
        · intro h'
          exact ⟨a + h, h', by omega⟩
      by_cases hc : a + h ∈ A
      · rw [if_pos (hmem.mpr hc), if_pos hc]
        rw [hVval, hVval]
        rw [if_pos (Finset.mem_image_of_mem _ ha), if_pos (hmem.mpr hc)]
        have e1 : (a + t) - t = a := by omega
        have e2 : (a + t + h) - t = a + h := by omega
        rw [e1, e2]
      · rw [if_neg (fun hh' => hc (hmem.mp hh')), if_neg hc]
    rw [key]
    exact hS h hh
  set n : ℕ → ℝ := fun x => ∑ i ∈ Finset.range t, V (x + i) with hndef
  have hnval : ∀ x, n x = ∑ i ∈ Finset.range t, V (x + i) := by
    intro x
    rw [hndef]
  have htotal : ∑ x ∈ Finset.range (N + t + 1), n x = (t : ℝ) * (∑ b ∈ B, V b) := by
    have hstep : ∀ i ∈ Finset.range t, ∑ x ∈ Finset.range (N + t + 1), V (x + i) = ∑ b ∈ B, V b :=
      fun i hi => window_sum N t B hB1 hB2 V hVoff i (Finset.mem_range.mp hi)
    calc ∑ x ∈ Finset.range (N + t + 1), n x
        = ∑ x ∈ Finset.range (N + t + 1), ∑ i ∈ Finset.range t, V (x + i) :=
          Finset.sum_congr rfl (fun x _ => hnval x)
      _ = ∑ i ∈ Finset.range t, ∑ x ∈ Finset.range (N + t + 1), V (x + i) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range t, ∑ b ∈ B, V b := Finset.sum_congr rfl hstep
      _ = (t : ℝ) * (∑ b ∈ B, V b) := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
  have hdiag : ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
        (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100)
      = (t : ℝ) * (∑ b ∈ B, (V b) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) * 100 := by
    have hinner : ∀ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
        (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100)
        = (∑ b ∈ B, (V b) ^ 2) + ((t : ℝ) - 1) * 100 := by
      intro i hi
      rw [← Finset.add_sum_erase (Finset.range t)
        (fun j => if i = j then (∑ b ∈ B, (V b) ^ 2) else 100) hi]
      have hii : (if i = i then (∑ b ∈ B, (V b) ^ 2) else 100) = (∑ b ∈ B, (V b) ^ 2) :=
        if_pos rfl
      rw [hii]
      have hrest : ∑ j ∈ (Finset.range t).erase i,
          (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100) = ((t : ℝ) - 1) * 100 := by
        have hconst : ∀ j ∈ (Finset.range t).erase i,
            (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100) = 100 := by
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          exact if_neg (fun h => hji h.symm)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hi]
        rw [Finset.card_range]
        simp only [nsmul_eq_mul]
        push_cast [Nat.cast_sub ht]
        ring
      rw [hrest]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range]
    rw [nsmul_eq_mul]
    ring
  have hsecond : ∑ x ∈ Finset.range (N + t + 1), (n x) ^ 2
      ≤ (t : ℝ) * (∑ b ∈ B, (V b) ^ 2) + 100 * (t : ℝ) ^ 2 := by
    have hexp : ∀ x, (n x) ^ 2 = ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
        V (x + i) * V (x + j) := by
      intro x
      rw [hnval x, sq, Finset.sum_mul_sum]
    have hper : ∀ i ∈ Finset.range t, ∀ j ∈ Finset.range t,
        ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + j)
          ≤ (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi hj
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have h := window_sum N t B hB1 hB2 (fun y => V y * V y)
          (fun y hy => by rw [hVoff y hy, mul_zero]) i hi
        have h' : ∑ x ∈ Finset.range (N + t + 1), V (x + i) * V (x + i)
            = ∑ b ∈ B, (V b) ^ 2 := by
          rw [h]
          simp only [sq]
        rw [h']
      · rw [if_neg hij]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [window_pair N t B hB1 hB2 V hVoff i j hi hlt]
          exact hVS (j - i) (by omega)
        · rw [window_pair' N t B hB1 hB2 V hVoff i j hj hgt]
          exact hVS (i - j) (by omega)
    calc ∑ x ∈ Finset.range (N + t + 1), (n x) ^ 2
        = ∑ x ∈ Finset.range (N + t + 1), ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
            V (x + i) * V (x + j) := Finset.sum_congr rfl (fun x _ => hexp x)
      _ = ∑ i ∈ Finset.range t, ∑ x ∈ Finset.range (N + t + 1), ∑ j ∈ Finset.range t,
            V (x + i) * V (x + j) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, ∑ x ∈ Finset.range (N + t + 1),
            V (x + i) * V (x + j) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
            (if i = j then (∑ b ∈ B, (V b) ^ 2) else 100) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          exact hper i hi j hj
      _ = (t : ℝ) * (∑ b ∈ B, (V b) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) * 100 := hdiag
      _ ≤ (t : ℝ) * (∑ b ∈ B, (V b) ^ 2) + 100 * (t : ℝ) ^ 2 := by
          have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + t + 1)) (f := n)
  rw [Finset.card_range] at hcs
  rw [htotal] at hcs
  rw [hW1eq] at hcs
  rw [hW2eq] at hsecond
  have hcast : (((N + t + 1 : ℕ)) : ℝ) = (N : ℝ) + (t : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hcs
  have hNnn : (0 : ℝ) ≤ (N : ℝ) + (t : ℝ) + 1 := by positivity
  nlinarith [hcs, hsecond]

end OMA.R_Erdos864_erdos_864_R3

namespace OMA.R_Erdos864_erdos_864_R3

open Filter

/-- Total weight of `A` when `7` is put on `P ⊆ A` and `10` elsewhere. -/
lemma weight_sum_one (A P : Finset ℕ) (hP : P ⊆ A) :
    ∑ a ∈ A, (if a ∈ P then (7 : ℝ) else 10) = 10 * (A.card : ℝ) - 3 * (P.card : ℝ) := by
  have hmem : A.filter (fun a => a ∈ P) = P := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩
  have hpt : ∀ a ∈ A, (if a ∈ P then (7 : ℝ) else 10)
      = 10 - 3 * (if a ∈ P then (1 : ℝ) else 0) := by
    intro a ha
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.sum_boole, hmem]
  simp
  ring

/-- Total squared weight of `A`, same weights. -/
lemma weight_sum_sq (A P : Finset ℕ) (hP : P ⊆ A) :
    ∑ a ∈ A, ((if a ∈ P then (7 : ℝ) else 10)) ^ 2
      = 100 * (A.card : ℝ) - 51 * (P.card : ℝ) := by
  have hmem : A.filter (fun a => a ∈ P) = P := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩
  have hpt : ∀ a ∈ A, ((if a ∈ P then (7 : ℝ) else 10)) ^ 2
      = 100 - 51 * (if a ∈ P then (1 : ℝ) else 0) := by
    intro a ha
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.sum_boole, hmem]
  simp
  ring

/-- **The sparse case `5p ≤ 2k` is proved.** -/
lemma sparse_core (m : ℕ) (hm : 1 ≤ m) :
    ∀ N : ℕ, 200000000 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → ∀ s : ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
      5 * (A.filter (fun a => s - a ∈ A)).card ≤ 2 * A.card →
      3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N := by
  intro N hN A hA s hcol hsp
  classical
  set P : Finset ℕ := A.filter (fun a => s - a ∈ A) with hPdef
  have hPsub : P ⊆ A := by
    intro x hx
    rw [hPdef] at hx
    exact (Finset.mem_filter.mp hx).1
  set k : ℕ := A.card with hkdef
  set p : ℕ := P.card with hpdef
  have hpk : p ≤ k := by
    rw [hpdef, hkdef]
    exact Finset.card_le_card hPsub
  have hsparse : 5 * (p : ℝ) ≤ 2 * (k : ℝ) := by
    rw [hpdef, hkdef] at hsp
    exact_mod_cast hsp
  by_cases hk0 : k = 0
  · -- empty set: the goal is in terms of k
    rw [hk0]
    simp
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := Nat.pos_of_ne_zero hk0
    exact_mod_cast this
  have hw0 : ∀ x, (0 : ℝ) ≤ (if x ∈ P then 7 else 10) := by
    intro x
    split_ifs <;> norm_num
  have hS : ∀ h : ℕ, 0 < h → ∑ x ∈ A.filter (fun x => x + h ∈ A),
      (if x ∈ P then (7 : ℝ) else 10) * (if x + h ∈ P then (7 : ℝ) else 10) ≤ 100 := by
    intro h hh
    have hnat := weighted_bound A s hcol h hh
    rw [← hPdef] at hnat
    exact_mod_cast hnat
  have hW1 : ∑ a ∈ A, (if a ∈ P then (7 : ℝ) else 10) = 10 * (k : ℝ) - 3 * (p : ℝ) :=
    weight_sum_one A P hPsub
  have hW2 : ∑ a ∈ A, ((if a ∈ P then (7 : ℝ) else 10)) ^ 2
      = 100 * (k : ℝ) - 51 * (p : ℝ) :=
    weight_sum_sq A P hPsub
  have hcs := cs_bound N (100 * k) (by omega) A hA
    (fun x => if x ∈ P then (7 : ℝ) else 10) hw0 hS
  have htcast : (((100 * k : ℕ)) : ℝ) = 100 * (k : ℝ) := by push_cast; ring
  rw [htcast] at hcs
  rw [hW1, hW2] at hcs
  -- reduce the Cauchy-Schwarz bound to (10k-3p)^2 <= 101 (N+100k+1)
  have h101 : ((10 : ℝ) * (k : ℝ) - 3 * (p : ℝ)) ^ 2
      ≤ 101 * ((N : ℝ) + 100 * (k : ℝ) + 1) := by
    have hk100 : (0 : ℝ) < 100 * (k : ℝ) := by positivity
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have hSnn : (0 : ℝ) ≤ (N : ℝ) + 100 * (k : ℝ) + 1 := by positivity
    -- hcs : ((100k) * W1)^2 <= (N + 100k + 1) * ((100k) * W2 + 100 * (100k)^2)
    have step1 : (100 * (k : ℝ)) * ((10 : ℝ) * (k : ℝ) - 3 * (p : ℝ)) ^ 2
        ≤ ((N : ℝ) + 100 * (k : ℝ) + 1) * (10100 * (k : ℝ)) := by
      have h1 : (100 * (k : ℝ)) * ((100 * (k : ℝ)) * ((10 : ℝ) * (k : ℝ) - 3 * (p : ℝ)) ^ 2)
          ≤ (100 * (k : ℝ)) * (((N : ℝ) + 100 * (k : ℝ) + 1) * (10100 * (k : ℝ))) := by
        nlinarith [hcs, hp0, hSnn]
      exact le_of_mul_le_mul_left h1 hk100
    have step2 : ((10 : ℝ) * (k : ℝ) - 3 * (p : ℝ)) ^ 2
        ≤ ((N : ℝ) + 100 * (k : ℝ) + 1) * (10100 * (k : ℝ)) / (100 * (k : ℝ)) := by
      rw [le_div_iff₀ hk100]
      linarith [step1]
    have hdiv : ((N : ℝ) + 100 * (k : ℝ) + 1) * (10100 * (k : ℝ)) / (100 * (k : ℝ))
        = 101 * ((N : ℝ) + 100 * (k : ℝ) + 1) := by
      field_simp
      ring
    rwa [hdiv] at step2
  -- the sparse hypothesis makes the left side large
  have hleft : ((44 / 5 : ℝ) * (k : ℝ)) ≤ 10 * (k : ℝ) - 3 * (p : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := le_of_lt hkpos
    nlinarith [hsparse]
  have hsq : (((44 / 5 : ℝ) * (k : ℝ)) ^ 2) ≤ ((10 : ℝ) * (k : ℝ) - 3 * (p : ℝ)) ^ 2 := by
    have h44 : (0 : ℝ) ≤ (44 / 5 : ℝ) * (k : ℝ) := by positivity
    nlinarith [hleft, h44]
  have hkey : ((44 / 5 : ℝ) * (k : ℝ)) ^ 2 ≤ 101 * ((N : ℝ) + 100 * (k : ℝ) + 1) :=
    le_trans hsq h101
  -- case analysis on the size of k
  have hNbig : (200000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  by_cases hk12 : 12000 ≤ k
  · have hk12R : (12000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
    have hratio : ((m : ℝ) ^ 2) / (((m : ℝ) + 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hNtarget : (3 / 4 : ℝ) * (k : ℝ) ^ 2 * (((m : ℝ) ^ 2) / (((m : ℝ) + 1) ^ 2))
        ≤ (N : ℝ) := by
      nlinarith [hkey, hk12R, hratio]
    have hgoal : (3 : ℝ) * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hNtarget (le_of_lt (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1) ^ 2))
      field_simp at this ⊢
      nlinarith [this]
    exact_mod_cast hgoal
  · push_neg at hk12
    have hk12R : (k : ℝ) < 12000 := by exact_mod_cast hk12
    have hgoal : (3 : ℝ) * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * (N : ℝ) := by
      have hmono : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [hmono, hk12R, hNbig]
    exact_mod_cast hgoal

/-- The DENSE reflected core case `5p > 2k`: strictly weaker than the target, still open. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∀ s : ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
      2 * A.card < 5 * (A.filter (fun a => s - a ∈ A)).card →
      3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N

/-- The SPARSE reflected core case `5p ≤ 2k`: proved in this file (`sparse_core`). -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∀ s : ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
      5 * (A.filter (fun a => s - a ∈ A)).card ≤ 2 * A.card →
      3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N

/-- `H2` holds, by `sparse_core`. -/
theorem H2_proved : H2 := by
  intro m hm
  exact ⟨200000000, fun N hN A hA s hcol hsp => sparse_core m hm N hN A hA s hcol hsp⟩

theorem main : H1 → H2 → type_of% @Erdos864.erdos_864 := by
  intro h1 _h2 ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨N1, hN1⟩ := h1 m hm1
  obtain ⟨N2, hN2⟩ := (H2_proved m hm1)
  rw [eventually_atTop]
  refine ⟨max N1 N2, fun N hN0 A hA hrep => ?_⟩
  obtain ⟨s, hs⟩ := exceptional_sum A hrep
  have hineq : 3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N := by
    by_cases hsp : 5 * (A.filter (fun a => s - a ∈ A)).card ≤ 2 * A.card
    · exact hN2 N (le_trans (le_max_right N1 N2) hN0) A hA s hs hsp
    · push_neg at hsp
      exact hN1 N (le_trans (le_max_left N1 N2) hN0) A hA s hs hsp
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hle : 1 / ε ≤ (m : ℝ) := by
      rw [hm]
      push_cast
      linarith
    rw [div_le_iff₀ hmpos]
    rw [div_le_iff₀ hε] at hle
    linarith
  have hr : (3 : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * (N : ℝ) := by
    exact_mod_cast hineq
  have hq : ((m : ℝ) + 1) ≤ (1 + ε) * (m : ℝ) := by
    have h1' : 1 ≤ ε * (m : ℝ) := by
      rw [div_le_iff₀ hmpos] at hinv
      linarith
    nlinarith
  have hq2 : ((m : ℝ) + 1) ^ 2 ≤ ((1 + ε) * (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq 2
  have hN0' : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hsq2 : (A.card : ℝ) ^ 2 * 3 ≤ 4 * (1 + ε) ^ 2 * (N : ℝ) := by
    have h1'' : (3 : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2
        ≤ 4 * ((1 + ε) * (m : ℝ)) ^ 2 * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hq2 hN0'
      nlinarith
    have hm2 : (0 : ℝ) < ((m : ℝ)) ^ 2 := by positivity
    have : ((m : ℝ)) ^ 2 * ((A.card : ℝ) ^ 2 * 3)
        ≤ ((m : ℝ)) ^ 2 * (4 * (1 + ε) ^ 2 * (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hm2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hN2' : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0'
  have hrhs : 0 ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hrhs
  rw [show ((1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)) ^ 2
      = 4 * (1 + ε) ^ 2 * (N : ℝ) / 3 by
        rw [mul_pow, mul_pow, div_pow, h3, hN2']
        ring]
  rw [le_div_iff₀ (by norm_num)]
  linarith

end OMA.R_Erdos864_erdos_864_R3
