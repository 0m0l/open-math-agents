import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1

/-!
# General-position anchor extraction from adaptive curve avoidance

We instantiate the adaptive curve-avoidance oracle with collinearity-avoiding
polynomials to replace the higher-order polynomial oracle by an explicit finite
set of non-trilinear anchors sharing a linear four-rich neighborhood in `W`:
1. `H1`: Any list of at most `m` planar points admits a nonzero bivariate polynomial
   of total degree at most `m ^ 2` vanishing on every line spanned by two distinct
   points in the list.
2. `H2`: Appending a nodup list `l` avoiding `q`, `r`, `s` where each newly selected
   point avoids all lines spanned by earlier points and `{q, r, s}` yields a
   non-trilinear anchor set `l.toFinset ∪ {q, r, s}` of cardinality `l.length + 3`.
3. `H3`: The narrowed open inverse problem carrying an explicit non-trilinear anchor
   set `U ⊆ S` of size `k + 3` and a common linear four-rich neighborhood `C ⊆ W`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Any list of at most `m` points in the plane admits a nonzero bivariate polynomial
of total degree at most `m * m` whose non-vanishing excludes collinearity with any
distinct pair from the list. -/
def H1 : Prop :=
  ∀ (m : ℕ) (pts : List ℝ²),
    pts.length ≤ m →
    ∃ B : MvPolynomial (Fin 2) ℝ, B ≠ 0 ∧ B.totalDegree ≤ m * m ∧
      ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → ∀ p : ℝ²,
        eval (fun i => p i) B ≠ 0 → ¬ Collinear ℝ ({a, b, p} : Set ℝ²)

/-- Sequential collinearity avoidance preserves non-trilinearity and adds `l.length`
distinct anchors to the base triangle `{q, r, s}`. -/
def H2 : Prop :=
  ∀ (q r s : ℝ²) (l : List ℝ²),
    ¬ Collinear ℝ ({q, r, s} : Set ℝ²) →
    l.Nodup →
    (∀ p ∈ l, p ≠ q ∧ p ≠ r ∧ p ≠ s) →
    (∀ u p v, l = u ++ p :: v →
      ∀ a ∈ v ++ [q, r, s], ∀ b ∈ v ++ [q, r, s], a ≠ b →
        ¬ Collinear ℝ ({a, b, p} : Set ℝ²)) →
    (l.toFinset ∪ ({q, r, s} : Finset ℝ²)).card = l.length + 3 ∧
    NonTrilinear ((l.toFinset ∪ ({q, r, s} : Finset ℝ²) : Finset ℝ²) : Set ℝ²)

/-- Narrowed inverse problem with an explicit non-trilinear anchor set `U ⊆ S` of size
`k + 3` and a common linear four-rich neighborhood `C ⊆ W`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ k d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      let rich := linesWithPointsFor 4 (S : Set ℝ²)
      let a : ℝ := η ^ 2 / 8
      ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q, r, s} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q] ∧
        line[ℝ, q, p] ∈ rich ∧ line[ℝ, r, p] ∈ rich ∧ line[ℝ, s, p] ∈ rich) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
      let P := fun x : ℝ² => W.image (fun p => line[ℝ, x, p])
      Disjoint (P q) (P r) → Disjoint (P r) (P s) → Disjoint (P s) (P q) →
      η * S.card ≤ (P q).card → η * S.card ≤ (P r).card → η * S.card ≤ (P s).card →
      3 * (P q).card ≤ S.card - 1 → 3 * (P r).card ≤ S.card - 1 → 3 * (P s).card ≤ S.card - 1 →
      W.card ≤ (P q).card * (P r).card → W.card ≤ (P r).card * (P s).card →
      W.card ≤ (P s).card * (P q).card → 2 * (P q).card < W.card →
      (∃ L ∈ P q, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
      ∀ A₀ : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A₀, q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ L ∈ rich) →
      (η * (S.card : ℝ) - 3) * W.card ≤ 4 * (A₀.card : ℝ) →
      ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
      ∀ U : Finset ℝ², U ⊆ S → U.card = k + 3 → NonTrilinear (U : Set ℝ²) →
      ∀ C : Finset ℝ², C ⊆ W → a ^ (k + 1) * S.card ≤ C.card →
      (∀ b ∈ C, ∀ x ∈ U, x ≠ b ∧ line[ℝ, x, b] ∈ rich) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1.H1 := by
  intro h1 h2 h3 η hη hηlt
  obtain ⟨k, d, c, hc, N, hH3⟩ := h3 η hη hηlt
  refine ⟨k, (k + 3) * (k + 3), d, c, hc, N, ?_⟩
  intro S W hS hWS hNC hW
  dsimp only
  intro q r s hq hr hs hncol hweb hstars
  intro hd1 hd2 hd3 hp1 hp2 hp3 hu1 hu2 hu3 he1 he2 he3 hheavy hray A₀ hA₀ hA₀c t ht hOracle
  have hlen : ∀ v : List ℝ², (v.take k ++ [q, r, s]).length ≤ k + 3 := by
    intro v
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  let B : List ℝ² → MvPolynomial (Fin 2) ℝ :=
    fun v => Classical.choose (h1 (k + 3) (v.take k ++ [q, r, s]) (hlen v))
  have hBspec : ∀ v : List ℝ²,
      B v ≠ 0 ∧ (B v).totalDegree ≤ (k + 3) * (k + 3) ∧
      ∀ x ∈ v.take k ++ [q, r, s], ∀ y ∈ v.take k ++ [q, r, s], x ≠ y → ∀ p : ℝ²,
        eval (fun i => p i) (B v) ≠ 0 → ¬ Collinear ℝ ({x, y, p} : Set ℝ²) :=
    fun v => Classical.choose_spec (h1 (k + 3) (v.take k ++ [q, r, s]) (hlen v))
  obtain ⟨l, hllen, hlnd, hlW, hlB, C, hCW, hCcard, hCrich⟩ :=
    hOracle B (fun v => ⟨(hBspec v).1, (hBspec v).2.1⟩)
  have hlneq : ∀ p ∈ l, p ≠ q ∧ p ≠ r ∧ p ≠ s := by
    intro p hp
    have hpW : p ∈ W := hlW p hp
    exact ⟨fun h => (hweb p hpW).1 (h ▸ left_mem_affineSpan_pair ℝ q r),
      fun h => (hweb p hpW).1 (h ▸ right_mem_affineSpan_pair ℝ q r),
      fun h => (hweb p hpW).2.1 (h ▸ right_mem_affineSpan_pair ℝ r s)⟩
  have hlavoid : ∀ u p v, l = u ++ p :: v →
      ∀ x ∈ v ++ [q, r, s], ∀ y ∈ v ++ [q, r, s], x ≠ y →
        ¬ Collinear ℝ ({x, y, p} : Set ℝ²) := by
    intro u p v heq x hx y hy hxy
    have hvlen : v.length ≤ k := by
      have hcl := congrArg List.length heq
      simp only [List.length_append, List.length_cons] at hcl
      omega
    have hvtake : v.take k = v := List.take_of_length_le hvlen
    rw [← hvtake] at hx hy
    exact (hBspec v).2.2 x hx y hy hxy p (hlB u p v heq)
  obtain ⟨hUcard, hUnt⟩ := h2 q r s l hncol hlnd hlneq hlavoid
  rw [hllen] at hUcard
  let U : Finset ℝ² := l.toFinset ∪ ({q, r, s} : Finset ℝ²)
  have hUS : U ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxl | hxqrs
    · exact hWS (hlW x (List.mem_toFinset.mp hxl))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxqrs
      rcases hxqrs with rfl | rfl | rfl <;> assumption
  have hCrichU : ∀ b ∈ C, ∀ x ∈ U, x ≠ b ∧ line[ℝ, x, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro b hb x hx
    rcases Finset.mem_union.mp hx with hxl | hxqrs
    · exact hCrich b hb x (List.mem_toFinset.mp hxl)
    · have hbW : b ∈ W := hCW hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxqrs
      rcases hxqrs with hxq | hxr | hxs
      · rw [hxq]
        exact ⟨fun h => (hweb b hbW).1 (by rw [← h]; exact left_mem_affineSpan_pair ℝ q r),
          (hweb b hbW).2.2.2.1⟩
      · rw [hxr]
        exact ⟨fun h => (hweb b hbW).1 (by rw [← h]; exact right_mem_affineSpan_pair ℝ q r),
          (hweb b hbW).2.2.2.2.1⟩
      · rw [hxs]
        exact ⟨fun h => (hweb b hbW).2.1 (by rw [← h]; exact right_mem_affineSpan_pair ℝ r s),
          (hweb b hbW).2.2.2.2.2⟩
  exact hH3 S W hS hWS hNC hW q r s hq hr hs hncol hweb hstars
    hd1 hd2 hd3 hp1 hp2 hp3 hu1 hu2 hu3 he1 he2 he3 hheavy hray A₀ hA₀ hA₀c t ht
    U hUS hUcard hUnt C hCW hCcard hCrichU

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1
