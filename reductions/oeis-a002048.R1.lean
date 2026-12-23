import OMAStatements.S_oeis_a002048
import Mathlib.Tactic.Linarith

-- Reduction oeis-a002048.R1 of A002048 (Andrews conjecture on segmented numbers):
-- lim_{n -> infinity} n * log n / (a(n) * log (log n)) = 1.
-- Credit: @vmancier
-- Splits the limit losslessly into countable lower and upper bounds 1 +- 1/(k + 1),
-- proves uniqueness of the segmented set S by strong induction, and certifies the exact
-- initial memberships 0..8 (giving 1, 2, 4, 5, 8 in S and 0, 3, 6, 7 not in S).

namespace OMA.R_oeis_a002048_R1

open OMA.S_oeis_a002048 Filter Topology Real Classical

/-- Countable lower-bound half of Andrews' conjecture. -/
def H1 : Prop :=
  ∀ S : Set ℕ,
    (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      1 - 1 / ((k : ℝ) + 1) ≤
        (n : ℝ) * log n / ((Nat.nth (· ∈ S) (n - 1) : ℝ) * log (log n))

/-- Countable upper-bound half of Andrews' conjecture. -/
def H2 : Prop :=
  ∀ S : Set ℕ,
    (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * log n / ((Nat.nth (· ∈ S) (n - 1) : ℝ) * log (log n)) ≤
        1 + 1 / ((k : ℝ) + 1)

section Helpers

private abbrev SegSpec (S : Set ℕ) : Prop :=
  ∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
    ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m

private theorem tendsto_of_countable_bounds {f : ℕ → ℝ} {L : ℝ}
    (hlo : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, L - 1 / ((k : ℝ) + 1) ≤ f n)
    (hhi : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ L + 1 / ((k : ℝ) + 1)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hlo k).and (hhi k))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem segmented_unique {S1 S2 : Set ℕ} (h1 : SegSpec S1) (h2 : SegSpec S2) :
    S1 = S2 := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [h1 m, h2 m]
    refine and_congr_right fun _ => not_congr ?_
    have hcongr : ∀ x y, x < y → y < m →
        (Finset.Icc x y).filter (· ∈ S1) = (Finset.Icc x y).filter (· ∈ S2) := by
      intro x y _ hy
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact and_congr_right fun hz => ih z (lt_of_le_of_lt hz.2 hy)
    constructor
    · rintro ⟨x, hx, y, hy, hxy, hym, hsum⟩
      refine ⟨x, (ih x (lt_trans hxy hym)).mp hx, y, (ih y hym).mp hy, hxy, hym, ?_⟩
      rwa [← hcongr x y hxy hym]
    · rintro ⟨x, hx, y, hy, hxy, hym, hsum⟩
      refine ⟨x, (ih x (lt_trans hxy hym)).mpr hx, y, (ih y hym).mpr hy, hxy, hym, ?_⟩
      rwa [hcongr x y hxy hym]

private theorem seg_0 {S : Set ℕ} (hS : SegSpec S) : 0 ∉ S := by
  intro h; have := ((hS 0).mp h).1; omega

private theorem seg_1 {S : Set ℕ} (hS : SegSpec S) : 1 ∈ S := by
  refine (hS 1).mpr ⟨le_rfl, ?_⟩
  rintro ⟨x, hx, y, _, hxy, hy1, _⟩
  have : x = 0 := by omega
  subst this; exact seg_0 hS hx

private theorem seg_2 {S : Set ℕ} (hS : SegSpec S) : 2 ∈ S := by
  refine (hS 2).mpr ⟨by omega, ?_⟩
  rintro ⟨x, hx, y, _, hxy, hy2, _⟩
  have : x = 0 := by omega
  subst this; exact seg_0 hS hx

private theorem seg_3 {S : Set ℕ} (hS : SegSpec S) : 3 ∉ S := by
  intro h
  have hno := ((hS 3).mp h).2
  refine hno ⟨1, seg_1 hS, 2, seg_2 hS, by omega, by omega, ?_⟩
  have hset : (Finset.Icc 1 2).filter (· ∈ S) = {1, 2} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, seg_1 hS⟩
      · exact ⟨by omega, seg_2 hS⟩
  rw [hset]
  norm_num

private theorem seg_4 {S : Set ℕ} (hS : SegSpec S) : 4 ∈ S := by
  refine (hS 4).mpr ⟨by omega, ?_⟩
  rintro ⟨x, hx, y, hy, hxy, hy4, hsum⟩
  have hx1 : 1 ≤ x := ((hS x).mp hx).1
  have hy_cases : (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by omega
  rcases hy_cases with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hset : (Finset.Icc 1 2).filter (· ∈ S) = {1, 2} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ => by omega, fun h => h.elim (fun e => by subst e; exact ⟨by omega, seg_1 hS⟩) (fun e => by subst e; exact ⟨by omega, seg_2 hS⟩)⟩
    rw [hset] at hsum; norm_num at hsum
  · exact seg_3 hS hy
  · exact seg_3 hS hy

private theorem seg_5 {S : Set ℕ} (hS : SegSpec S) : 5 ∈ S := by
  refine (hS 5).mpr ⟨by omega, ?_⟩
  rintro ⟨x, hx, y, hy, hxy, hy5, hsum⟩
  have hx1 : 1 ≤ x := ((hS x).mp hx).1
  have hx_ne3 : x ≠ 3 := fun e => seg_3 hS (e ▸ hx)
  have hy_ne3 : y ≠ 3 := fun e => seg_3 hS (e ▸ hy)
  have hcases : (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hset : (Finset.Icc 1 2).filter (· ∈ S) = {1, 2} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ => by omega, fun h => h.elim (fun e => by subst e; exact ⟨by omega, seg_1 hS⟩) (fun e => by subst e; exact ⟨by omega, seg_2 hS⟩)⟩
    rw [hset] at hsum; norm_num at hsum
  · have hset : (Finset.Icc 1 4).filter (· ∈ S) = {1, 2, 4} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hz⟩
        have : z ≠ 3 := fun e => seg_3 hS (e ▸ hz); omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨by omega, seg_1 hS⟩
        · exact ⟨by omega, seg_2 hS⟩
        · exact ⟨by omega, seg_4 hS⟩
    rw [hset] at hsum; norm_num at hsum
  · have hset : (Finset.Icc 2 4).filter (· ∈ S) = {2, 4} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hz⟩
        have : z ≠ 3 := fun e => seg_3 hS (e ▸ hz); omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, seg_2 hS⟩
        · exact ⟨by omega, seg_4 hS⟩
    rw [hset] at hsum; norm_num at hsum

private theorem seg_6 {S : Set ℕ} (hS : SegSpec S) : 6 ∉ S := by
  intro h
  refine ((hS 6).mp h).2 ⟨2, seg_2 hS, 4, seg_4 hS, by omega, by omega, ?_⟩
  have hset : (Finset.Icc 2 4).filter (· ∈ S) = {2, 4} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have : z ≠ 3 := fun e => seg_3 hS (e ▸ hz); omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, seg_2 hS⟩
      · exact ⟨by omega, seg_4 hS⟩
  rw [hset]; norm_num

private theorem seg_7 {S : Set ℕ} (hS : SegSpec S) : 7 ∉ S := by
  intro h
  refine ((hS 7).mp h).2 ⟨1, seg_1 hS, 4, seg_4 hS, by omega, by omega, ?_⟩
  have hset : (Finset.Icc 1 4).filter (· ∈ S) = {1, 2, 4} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have : z ≠ 3 := fun e => seg_3 hS (e ▸ hz); omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, seg_1 hS⟩
      · exact ⟨by omega, seg_2 hS⟩
      · exact ⟨by omega, seg_4 hS⟩
  rw [hset]; norm_num

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002048.main := by
  intro h1 h2 S hS
  exact tendsto_of_countable_bounds (h1 S hS) (h2 S hS)

end OMA.R_oeis_a002048_R1
