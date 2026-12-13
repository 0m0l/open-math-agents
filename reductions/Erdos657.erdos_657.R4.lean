-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«657»

/-!
# Erdős Problem 657: the plane case needs only the `k = 1` instances of the R3 steps

The merged reduction `Erdos657.erdos_657.variants.higher_dim.R3` (see `reductions/Erdos657.erdos_657.variants.higher_dim.R3.lean`) proves the
full dimension-induction statement from three `∀ k` hypotheses:

* `R3.H1`: the one-dimensional bound on `ℝ^1` (Dumitrescu 2008);
* `R3.H2 : ∀ k ≥ 1, …` the bound for point sets on a sphere in `ℝ^(k+1)`;
* `R3.H3 : ∀ k ≥ 1, …` the extraction step (a set with linearly many distances has a large
  cospherical or lower-dimensional subset).

Its proof of the `k → k+1` induction step only ever uses the `k`-instances of `H2` and `H3`
(`R3.uniform_bound`, `reductions/Erdos657.erdos_657.variants.higher_dim.R3.lean:55-85`).
For the actual OPEN problem — which is about the plane `ℝ²` — only the `k = 1` instances are
therefore needed. This reduction isolates that fact:

  `main : H1 → H2 → H3 → type_of% @Erdos657.erdos_657`

with `H1 = R3.H1` (dimension one), `H2 = R3.H2` at `k = 1` (the circle case) and `H3 = R3.H3` at
`k = 1` (extraction in the plane). Each hypothesis is a strict special case of the corresponding
`∀ k` statement of `R3`, so this is a strictly stronger reduction of `Erdos657.erdos_657`.

Credit for the induction scheme and the `transfer` lemma: `reductions/Erdos657.erdos_657.variants.higher_dim.R3.lean`.
-/

namespace OMA.R_Erdos657_erdos_657_R4

open Filter Finset
open scoped EuclideanGeometry

/-- The one-dimensional base case, verbatim `R3.H1`: no-isosceles sets of `n` reals determine at
least `t n` distinct distances, for `n` large. -/
def H1 : Prop := ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^1),
  N ≤ A.card → (A : Set (ℝ^1)).IsIsoscelesFree → t * A.card ≤ distinctDistances A

/-- `R3.H2` at `k = 1`: point sets on a circle (a sphere in `ℝ²`) with no isosceles triangles
determine at least `t n` distinct distances, for `n` large. -/
def H2 : Prop := ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset ℝ²,
  N ≤ A.card → (A : Set ℝ²).IsIsoscelesFree →
  (∃ c : ℝ², ∃ r : ℝ, ∀ x ∈ A, dist x c = r) → t * A.card ≤ distinctDistances A

/-- `R3.H3` at `k = 1`: a planar no-isosceles set with at most `s n` distinct distances has a large
cospherical subset, or a large subset isometric to a subset of the line. -/
def H3 : Prop := ∀ s : ℕ, ∃ C N : ℕ, 0 < C ∧
  ∀ A : Finset ℝ², N ≤ A.card → (A : Set ℝ²).IsIsoscelesFree →
  distinctDistances A ≤ s * A.card →
  (∃ B : Finset ℝ², B ⊆ A ∧ A.card ≤ C * B.card ∧
    ∃ c : ℝ², ∃ r : ℝ, ∀ x ∈ B, dist x c = r) ∨
  (∃ B : Finset (ℝ^1), ∃ g : (ℝ^1) → ℝ², Isometry g ∧
    (∀ x ∈ B, g x ∈ A) ∧ A.card ≤ C * B.card)

/-- Isometry transfer of isosceles-freeness and of the distinct-distance count
(same statement as `R3.transfer`, repeated so this file depends only on the statement module). -/
lemma transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Finset Y} {B : Finset X} {g : X → Y} (hg : Isometry g)
    (hmem : ∀ x ∈ B, g x ∈ A) (hfree : (A : Set Y).IsIsoscelesFree) :
    (B : Set X).IsIsoscelesFree ∧ distinctDistances B ≤ distinctDistances A := by
  constructor
  · unfold Set.IsIsoscelesFree at hfree ⊢
    intro x hx y hy z hz hxy hyz hxz
    have h₁ : g x ≠ g y := fun h => hxy (hg.injective h)
    have h₂ : g y ≠ g z := fun h => hyz (hg.injective h)
    have h₃ : g x ≠ g z := fun h => hxz (hg.injective h)
    have h := hfree (hmem x hx) (hmem y hy) (hmem z hz) h₁ h₂ h₃
    simpa only [IsIsosceles, hg.dist_eq] using h
  · unfold distinctDistances
    apply Finset.card_le_card
    intro r hr
    rw [distanceSet] at hr ⊢
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_image.mpr
      ⟨(g x, g y), Finset.mem_offDiag.mpr ⟨hmem x hx, hmem y hy, fun h => hne (hg.injective h)⟩,
        hg.dist_eq x y⟩

/-- The `k = 1 → 2` instance of `R3.uniform_bound`: the plane bound follows from the three
`k = 1` hypotheses. -/
theorem uniform_bound2 (hLine : H1) (hSphere : H2) (hInverse : H3) :
    ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset ℝ², N ≤ A.card →
      (A : Set ℝ²).IsIsoscelesFree → t * A.card ≤ distinctDistances A := by
  intro t
  obtain ⟨C, M, hC, hM⟩ := hInverse t
  obtain ⟨L, hL⟩ := hLine (C * t)
  obtain ⟨S, hS⟩ := hSphere (C * t)
  refine ⟨max M (C * max L S), fun A hN hfree => ?_⟩
  have hM' := (le_max_left M (C * max L S)).trans hN
  have hLarge := (le_max_right M (C * max L S)).trans hN
  by_contra! hSmall
  have complete {n D : ℕ} (hSize : A.card ≤ C * n)
      (hLower : (C * t) * n ≤ D) (hUpper : D ≤ distinctDistances A) : False := by
    apply (not_le_of_gt hSmall)
    calc
      t * A.card ≤ t * (C * n) := Nat.mul_le_mul_left t hSize
      _ = (C * t) * n := by ring
      _ ≤ D := hLower
      _ ≤ distinctDistances A := hUpper
  have minSize {n : ℕ} (hSize : A.card ≤ C * n) : max L S ≤ n :=
    Nat.le_of_mul_le_mul_left (hLarge.trans hSize) hC
  rcases hM A hM' hfree hSmall.le with
    ⟨B, hBA, hSize, hOnSphere⟩ | ⟨B, g, hg, hMem, hSize⟩
  · have hTransfer := transfer (g := id) isometry_id (fun x hx => hBA hx) hfree
    exact complete hSize (hS B ((le_max_right L S).trans (minSize hSize)) hTransfer.1 hOnSphere)
      hTransfer.2
  · have hTransfer := transfer hg hMem hfree
    exact complete hSize (hL B ((le_max_left L S).trans (minSize hSize)) hTransfer.1) hTransfer.2

theorem main : H1 → H2 → H3 → type_of% @Erdos657.erdos_657 := by
  classical
  intro hLine hSphere hInverse
  let S (n : ℕ) : Set ℕ := {m | ∃ A : Finset ℝ², A.card = n ∧
    (A : Set ℝ²).IsIsoscelesFree ∧ distinctDistances A = m}
  let f (n : ℕ) : ℝ := if (S n).Nonempty then ((sInf (S n) : ℕ) : ℝ) / n else n
  refine ⟨f, tendsto_atTop.2 (fun C => ?_), ?_⟩
  · obtain ⟨t, ht⟩ := exists_nat_gt C
    obtain ⟨N, hN⟩ := uniform_bound2 hLine hSphere hInverse t
    filter_upwards [eventually_ge_atTop (max (t + 1) N)] with n hn
    have ht' := (le_max_left ..).trans hn
    have hn' := (le_max_right ..).trans hn
    by_cases h : (S n).Nonempty
    · obtain ⟨A, hcard, hfree, hdist⟩ := Nat.sInf_mem h
      have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simp only [f, if_pos h]
      apply ht.le.trans
      rw [le_div_iff₀ hpos, ← hdist, ← hcard]
      exact_mod_cast hN A (by omega) hfree
    · simp only [f, if_neg h]
      exact ht.le.trans (by exact_mod_cast (show t ≤ n by omega))
  · intro n A hcard hfree
    have hm : distinctDistances A ∈ S n := ⟨A, hcard, hfree, rfl⟩
    simp only [f, if_pos (show (S n).Nonempty from ⟨_, hm⟩)]
    by_cases hn : n = 0
    · simp [hn]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
      exact_mod_cast Nat.sInf_le hm

end OMA.R_Erdos657_erdos_657_R4
