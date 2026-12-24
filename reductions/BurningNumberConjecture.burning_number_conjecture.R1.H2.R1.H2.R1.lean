import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1
import Mathlib

-- Reduction BurningNumberConjecture.burning_number_conjecture.R1.H2.R1.H2.R1 of step
-- BurningNumberConjecture.burning_number_conjecture.R1.H2.R1.H2

/-!
# Caterpillars burn in `⌈√n⌉` rounds

A *caterpillar* is a tree in which every vertex lies on, or is adjacent to, a single
path (the spine). Caterpillars satisfy the burning number conjecture: Hiller, Triesch and
Koster (2019), and independently Liu, Huang and Huang (2020).

We prove the result for any connected graph `G` that has a spine: an injective sequence
`s 0, …, s (m-1)` of consecutively adjacent vertices with every vertex within distance one
of it. If `G` has at most `r ^ 2` vertices, it burns in `r` rounds. Only upper bounds on
distances are used, so the graph does not need to be a tree.

The proof is by strong induction on `r`. It follows the three cases of Hiller–Triesch–Koster.
We keep the remaining vertices `R`, a spine `s` of length `m`, and an assignment `f` of each
vertex to a spine index. Initially, and after each step, the first spine vertex has no legs:
if it has one, that leg becomes the new start of the spine.
* If spine position `2r-2` has no legs, one ball of radius `r-1` centred at `s (r-1)` removes
  every vertex at positions `< 2r-1`. That is at least `2r-1` vertices, which leaves at most
  `(r-1) ^ 2`.
* If position `2r-2` has a leg and some position in `[1, 2r-3]` has a leg, the same ball
  removes positions `< 2r-2`, including a leg. Again at least `2r-1` vertices go.
* Otherwise, a ball of radius `r-1` centred at `s (3r-4)` and a ball of radius `r-2` centred
  at `s (r-2)` remove every vertex at positions `< 4r-5`. That is at least `4r-4` vertices,
  which leaves at most `(r-2) ^ 2`.

The remaining trees with no spine are split by whether they are lobsters, meaning every
vertex lies within distance two of a path.
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1

open SimpleGraph BurningNumberConjecture Finset

private theorem spine_le {V : Type} {G : SimpleGraph V} (hG : G.Connected) {s : ℕ → V} {m : ℕ}
    (hadj : ∀ j, j + 1 < m → G.Adj (s j) (s (j + 1))) :
    ∀ d i, i + d < m → G.dist (s i) (s (i + d)) ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 : G.dist (s (i + d)) (s (i + d + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.2 (hadj (i + d) (by omega))
    have h3 := hG.dist_triangle (u := s i) (v := s (i + d)) (w := s (i + d + 1))
    rw [show i + (d + 1) = i + d + 1 by omega]
    omega

private theorem spine_dist {V : Type} {G : SimpleGraph V} (hG : G.Connected) {s : ℕ → V}
    {m : ℕ} (hadj : ∀ j, j + 1 < m → G.Adj (s j) (s (j + 1))) (i j : ℕ) (hi : i < m)
    (hj : j < m) : G.dist (s i) (s j) ≤ (j - i) + (i - j) := by
  rcases le_total i j with h | h
  · have := spine_le hG hadj (j - i) i (by omega)
    rw [show i + (j - i) = j by omega] at this
    omega
  · have := spine_le hG hadj (i - j) j (by omega)
    rw [show j + (i - j) = i by omega, SimpleGraph.dist_comm] at this
    omega

private def Good {V : Type} (G : SimpleGraph V) (R : Finset V) (m : ℕ) (s : ℕ → V)
    (f : V → ℕ) : Prop :=
  (∀ j, j + 1 < m → G.Adj (s j) (s (j + 1))) ∧ (∀ j, j < m → s j ∈ R ∧ f (s j) = j) ∧
    ∀ v ∈ R, f v < m ∧ (v = s (f v) ∨ G.Adj (s (f v)) v)

private theorem vert_dist {V : Type} {G : SimpleGraph V} (hG : G.Connected) {R : Finset V}
    {m : ℕ} {s : ℕ → V} {f : V → ℕ} (hg : Good G R m s f) (c : ℕ) (hc : c < m) (v : V)
    (hv : v ∈ R) : (v = s (f v) → G.dist (s c) v ≤ (f v - c) + (c - f v)) ∧
      G.dist (s c) v ≤ (f v - c) + (c - f v) + 1 := by
  obtain ⟨hadj, -, hR⟩ := hg
  have hS := spine_dist hG hadj c (f v) hc (hR v hv).1
  refine ⟨fun h => by
    have e : G.dist (s c) v = G.dist (s c) (s (f v)) := by rw [← h]
    rw [e]; exact hS, ?_⟩
  rcases (hR v hv).2 with h | h
  · have e : G.dist (s c) v = G.dist (s c) (s (f v)) := by rw [← h]
    omega
  · have h2 : G.dist (s (f v)) v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
    have h3 := hG.dist_triangle (u := s c) (v := s (f v)) (w := v)
    omega

private theorem glue {V : Type} {G : SimpleGraph V} {r t r' : ℕ} (ht : t + r' = r)
    (R : Finset V) (P : V → Prop) (y : Fin t → V)
    (hy : ∀ v ∈ R, P v → ∃ i : Fin t, G.dist (y i) v + i < r)
    (x : Fin r' → V) (hx : ∀ v ∈ R, ¬ P v → ∃ i : Fin r', G.dist (x i) v + i < r') :
    ∃ z : Fin r → V, ∀ v ∈ R, ∃ i : Fin r, G.dist (z i) v + i < r := by
  classical
  refine ⟨fun i => if h : (i : ℕ) < t then y ⟨i, h⟩ else x ⟨i - t, by omega⟩, ?_⟩
  intro v hv
  by_cases hp : P v
  · obtain ⟨i, hi⟩ := hy v hv hp
    refine ⟨⟨i, by omega⟩, ?_⟩
    have h0 : (i : ℕ) < t := i.2
    simp only [h0, dif_pos, Fin.eta]
    exact hi
  · obtain ⟨i, hi⟩ := hx v hv hp
    refine ⟨⟨i + t, by omega⟩, ?_⟩
    have h0 : ¬ ((i : ℕ) + t < t) := by omega
    simp only [h0, dif_neg, not_false_eq_true, Nat.add_sub_cancel, Fin.eta]
    omega

private theorem tail {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (solve : ∀ (R : Finset V) (m : ℕ) (s : ℕ → V) (f : V → ℕ), Good G R m s f →
      (∀ v ∈ R, f v = 0 → v = s 0) → R.card ≤ r ^ 2 →
      ∃ x : Fin r → V, ∀ v ∈ R, ∃ i : Fin r, G.dist (x i) v + i < r)
    {R : Finset V} {m : ℕ} {s : ℕ → V} {f : V → ℕ} (hg : Good G R m s f) (p : ℕ)
    (hc : (R.filter (fun v => ¬ f v < p)).card ≤ r ^ 2) :
    ∃ x : Fin r → V, ∀ v ∈ R, ¬ f v < p → ∃ i : Fin r, G.dist (x i) v + i < r := by
  obtain ⟨hadj, hsp, hR⟩ := hg
  by_cases hleg : ∃ u ∈ R, f u = p ∧ u ≠ s p
  · obtain ⟨u, hu, hfu, hus⟩ := hleg
    have hpm : p < m := hfu ▸ (hR u hu).1
    have huadj : G.Adj (s p) u := by
      rcases (hR u hu).2 with h | h
      · rw [hfu] at h; exact absurd h hus
      · rw [hfu] at h; exact h
    have hg' : Good G (R.filter (fun v => ¬ f v < p)) (m - p + 1)
        (fun j => if j = 0 then u else s (p + j - 1))
        (fun v => if v = u then 0 else f v - p + 1) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases j with _ | j
        · simp only [if_pos rfl, show (0 + 1 = 0) = False by simp, if_false,
            show p + (0 + 1) - 1 = p by omega]
          exact huadj.symm
        · simp only [show (j + 1 = 0) = False by simp, show (j + 1 + 1 = 0) = False by simp,
            if_false, show p + (j + 1) - 1 = p + j by omega,
            show p + (j + 1 + 1) - 1 = p + j + 1 by omega]
          exact hadj (p + j) (by omega)
      · intro j hj
        rcases j with _ | j
        · simp only [↓reduceIte, Finset.mem_filter]
          exact ⟨⟨hu, by omega⟩, trivial⟩
        · have hj' : p + j < m := by omega
          have hne : s (p + j) ≠ u := by
            intro h
            have := (hsp (p + j) hj').2
            rw [h, hfu] at this
            have hj0 : j = 0 := by omega
            subst hj0
            exact hus (by rw [← h]; simp)
          simp only [show (j + 1 = 0) = False by simp, if_false,
            show p + (j + 1) - 1 = p + j by omega, Finset.mem_filter, hne, (hsp _ hj').2]
          exact ⟨⟨(hsp _ hj').1, by omega⟩, by omega⟩
      · intro v hv
        rw [Finset.mem_filter] at hv
        by_cases hvu : v = u
        · subst hvu; simp
        · have h1 := hR v hv.1
          simp only [hvu, if_false, show (f v - p + 1 = 0) = False by simp,
            show p + (f v - p + 1) - 1 = f v by omega]
          exact ⟨by omega, h1.2⟩
    have hh' : ∀ v ∈ R.filter (fun v => ¬ f v < p),
        (fun v => if v = u then 0 else f v - p + 1) v = 0 →
          v = (fun j => if j = 0 then u else s (p + j - 1)) 0 := by
      intro v _ hv
      by_cases hvu : v = u
      · simp [hvu]
      · simp [hvu] at hv
    obtain ⟨x, hx⟩ := solve _ _ _ _ hg' hh' hc
    exact ⟨x, fun v hv hvp => hx v (Finset.mem_filter.2 ⟨hv, hvp⟩)⟩
  · push_neg at hleg
    have hg' : Good G (R.filter (fun v => ¬ f v < p)) (m - p) (fun j => s (p + j))
        (fun v => f v - p) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        exact hadj (p + j) (by omega)
      · intro j hj
        simp only [Finset.mem_filter, (hsp (p + j) (by omega)).2]
        exact ⟨⟨(hsp (p + j) (by omega)).1, by omega⟩, by omega⟩
      · intro v hv
        rw [Finset.mem_filter] at hv
        have h1 := hR v hv.1
        simp only [show p + (f v - p) = f v by omega]
        exact ⟨by omega, h1.2⟩
    have hh' : ∀ v ∈ R.filter (fun v => ¬ f v < p), (fun v => f v - p) v = 0 →
        v = (fun j => s (p + j)) 0 := by
      intro v hv h0
      rw [Finset.mem_filter] at hv
      simp only [add_zero] at h0 ⊢
      exact hleg v hv.1 (by omega)
    obtain ⟨x, hx⟩ := solve _ _ _ _ hg' hh' hc
    exact ⟨x, fun v hv hvp => hx v (Finset.mem_filter.2 ⟨hv, hvp⟩)⟩

private theorem pre_card {V : Type} [DecidableEq V] {R : Finset V} {m : ℕ} {s : ℕ → V}
    {f : V → ℕ} (hsp : ∀ j, j < m → s j ∈ R ∧ f (s j) = j) {q p : ℕ} (hq : q ≤ m)
    (hqp : q ≤ p) (W : Finset V) (hW : W ⊆ R.filter (fun v => f v < p))
    (hWs : ∀ w ∈ W, w ≠ s (f w)) : q + W.card ≤ (R.filter (fun v => f v < p)).card := by
  have hinj : Set.InjOn s (Finset.range q) := by
    intro i hi j hj h
    have := (hsp i (by simp at hi; omega)).2
    have := (hsp j (by simp at hj; omega)).2
    rw [h] at *
    omega
  have hdis : Disjoint ((Finset.range q).image s) W := by
    rw [Finset.disjoint_left]
    intro a ha hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    have := (hsp j (by simp at hj; omega)).2
    exact hWs _ hw (by rw [this])
  have hsub : (Finset.range q).image s ∪ W ⊆ R.filter (fun v => f v < p) := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
      have h := hsp j (by simp at hj; omega)
      simp only [Finset.mem_filter, h.2]
      exact ⟨h.1, by simp at hj; omega⟩
    · exact hW ha
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj,
    Finset.card_range] at this
  exact this

private theorem split_card {V : Type} (R : Finset V) (f : V → ℕ) (p : ℕ) :
    (R.filter (fun v => f v < p)).card + (R.filter (fun v => ¬ f v < p)).card = R.card :=
  Finset.card_filter_add_card_filter_not _

private theorem tail_empty {V : Type} {R : Finset V} {m : ℕ} {f : V → ℕ}
    (hR : ∀ v ∈ R, f v < m) {p : ℕ} (hmp : m ≤ p) :
    (R.filter (fun v => ¬ f v < p)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv h
  exact h (by have := hR v hv; omega)

private theorem core {V : Type} [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) : ∀ (r : ℕ) (R : Finset V) (m : ℕ) (s : ℕ → V) (f : V → ℕ),
      Good G R m s f → (∀ v ∈ R, f v = 0 → v = s 0) → R.card ≤ r ^ 2 →
      ∃ x : Fin r → V, ∀ v ∈ R, ∃ i : Fin r, G.dist (x i) v + i < r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r IH =>
  intro R m s f hg hh hc
  have hsp := hg.2.1
  have hRm : ∀ v ∈ R, f v < m := fun v hv => (hg.2.2 v hv).1
  rcases r with _ | k
  · have hR0 : R = ∅ := Finset.card_eq_zero.1 (by simpa using hc)
    exact ⟨Fin.elim0, fun v hv => by simp [hR0] at hv⟩
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  -- a leg at position `0` is impossible
  have h0 : ∀ v ∈ R, v ≠ s (f v) → 1 ≤ f v := by
    intro v hv hvs
    by_contra h
    have hf : f v = 0 := by omega
    exact hvs (by rw [hf]; exact hh v hv hf)
  by_cases hA : ∀ v ∈ R, f v = 2 * k → v = s (2 * k)
  · -- Case A: one ball of radius `k` at `s (min k (m - 1))` clears positions `< 2k + 1`.
    have htc : (R.filter (fun v => ¬ f v < 2 * k + 1)).card ≤ k ^ 2 := by
      by_cases hm : m ≤ 2 * k + 1
      · rw [tail_empty hRm hm]; omega
      · have := pre_card hsp (q := 2 * k + 1) (p := 2 * k + 1) (by omega) le_rfl ∅
          (Finset.empty_subset _) (by simp)
        have := split_card R f (2 * k + 1)
        simp only [Finset.card_empty, add_zero] at *
        omega
    obtain ⟨x, hx⟩ := tail (IH k (by omega)) hg (2 * k + 1) htc
    refine glue (t := 1) (by omega) R (fun v => f v < 2 * k + 1) (fun _ => s (min k (m - 1)))
      ?_ x hx
    intro v hv hp
    refine ⟨0, ?_⟩
    have hm := hRm v hv
    have hd := vert_dist hG hg (min k (m - 1)) (by omega) v hv
    simp only [Fin.val_zero, add_zero]
    by_cases hvs : v = s (f v)
    · have := hd.1 hvs
      omega
    · have h1 := h0 v hv hvs
      have h2 : f v ≠ 2 * k := fun h => hvs (by rw [h]; exact hA v hv h)
      have := hd.2
      omega
  push_neg at hA
  obtain ⟨u, hu, hfu, hus⟩ := hA
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk : k = 0 := by omega
    subst hk
    exact hus (hh u hu (by simpa using hfu))
  have hum : 2 * k < m := hfu ▸ hRm u hu
  by_cases hB : ∃ w ∈ R, 1 ≤ f w ∧ f w ≤ 2 * k - 1 ∧ w ≠ s (f w)
  · -- Case B: one ball of radius `k` at `s k` clears positions `< 2k`, including a leg.
    obtain ⟨w, hw, hw1, hw2, hws⟩ := hB
    have htc : (R.filter (fun v => ¬ f v < 2 * k)).card ≤ k ^ 2 := by
      have := pre_card hsp (q := 2 * k) (p := 2 * k) (by omega) le_rfl {w}
        (by intro a ha; rw [Finset.mem_singleton] at ha; subst ha
            exact Finset.mem_filter.2 ⟨hw, by omega⟩)
        (by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hws)
      have := split_card R f (2 * k)
      simp only [Finset.card_singleton] at *
      omega
    obtain ⟨x, hx⟩ := tail (IH k (by omega)) hg (2 * k) htc
    refine glue (t := 1) (by omega) R (fun v => f v < 2 * k) (fun _ => s k) ?_ x hx
    intro v hv hp
    refine ⟨0, ?_⟩
    have hd := vert_dist hG hg k (by omega) v hv
    simp only [Fin.val_zero, add_zero]
    by_cases hvs : v = s (f v)
    · have := hd.1 hvs
      omega
    · have h1 := h0 v hv hvs
      have := hd.2
      omega
  · -- Case C: balls of radius `k` at `s (min (3k-1) (m-1))` and radius `k-1` at `s (k-1)`
    -- clear positions `< 4k-1`.
    push_neg at hB
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hsq' : (l + 1 + 1) ^ 2 = l ^ 2 + 4 * l + 4 := by ring
    have htc : (R.filter (fun v => ¬ f v < 4 * l + 3)).card ≤ l ^ 2 := by
      by_cases hm : m ≤ 4 * l + 3
      · rw [tail_empty hRm hm]; omega
      · have := pre_card hsp (q := 4 * l + 3) (p := 4 * l + 3) (by omega) le_rfl {u}
          (by intro a ha; rw [Finset.mem_singleton] at ha; subst ha
              exact Finset.mem_filter.2 ⟨hu, by omega⟩)
          (by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; rw [hfu]; exact hus)
        have := split_card R f (4 * l + 3)
        simp only [Finset.card_singleton] at *
        omega
    obtain ⟨x, hx⟩ := tail (IH l (by omega)) hg (4 * l + 3) htc
    refine glue (t := 2) (by omega) R (fun v => f v < 4 * l + 3)
      (fun i => if (i : ℕ) = 0 then s (min (3 * l + 2) (m - 1)) else s l) ?_ x hx
    intro v hv hp
    have hm := hRm v hv
    by_cases hvs : v = s (f v)
    · by_cases hlo : f v ≤ 2 * l
      · refine ⟨1, ?_⟩
        have hd := vert_dist hG hg l (by omega) v hv
        have := hd.1 hvs
        simp only [Fin.val_one, show ((1 : ℕ) = 0) = False by simp, if_false]
        omega
      · refine ⟨0, ?_⟩
        have hd := vert_dist hG hg (min (3 * l + 2) (m - 1)) (by omega) v hv
        have := hd.1 hvs
        simp only [Fin.val_zero, ↓reduceIte, add_zero]
        omega
    · refine ⟨0, ?_⟩
      have h1 := h0 v hv hvs
      have h2 : 2 * (l + 1) ≤ f v := by
        by_contra h
        exact hvs (hB v hv h1 (by omega))
      have hd := vert_dist hG hg (min (3 * l + 2) (m - 1)) (by omega) v hv
      have := hd.2
      simp only [Fin.val_zero, ↓reduceIte, add_zero]
      omega

/-- A connected graph on at most `r ^ 2` vertices with a dominating spine burns in `r`
rounds. -/
private theorem spine_burn {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {r m : ℕ} {s : ℕ → V} (hadj : ∀ j, j + 1 < m → G.Adj (s j) (s (j + 1)))
    (hinj : ∀ i j, i < m → j < m → s i = s j → i = j)
    (hcov : ∀ v, ∃ j, j < m ∧ (v = s j ∨ G.Adj (s j) v)) (hn : Fintype.card V ≤ r ^ 2) :
    burningNumber G ≤ r := by
  classical
  haveI := hG.nonempty
  let f : V → ℕ := fun v =>
    if h : ∃ j, j < m ∧ v = s j then h.choose else (hcov v).choose
  have hg : Good G Finset.univ m s f := by
    refine ⟨hadj, fun j hj => ⟨Finset.mem_univ _, ?_⟩, fun v _ => ?_⟩
    · have h : ∃ i, i < m ∧ s j = s i := ⟨j, hj, rfl⟩
      simp only [f, dif_pos h]
      exact (hinj _ _ hj h.choose_spec.1 h.choose_spec.2).symm
    · by_cases h : ∃ j, j < m ∧ v = s j
      · simp only [f, dif_pos h]
        exact ⟨h.choose_spec.1, Or.inl h.choose_spec.2⟩
      · simp only [f, dif_neg h]
        exact (hcov v).choose_spec
  obtain ⟨x, hx⟩ := tail (core hG r) hg 0
    (by simpa [Finset.filter_true_of_mem] using hn)
  refine Nat.sInf_le ⟨x, fun v => ?_⟩
  obtain ⟨i, hi⟩ := hx v (Finset.mem_univ v) (by omega)
  exact ⟨i, hG.preconnected _ _, hi⟩

/-- No spine: lobsters (every vertex within distance two of a path). -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ {v | k ≤ T.dist c v ∧ k ≤ T.dist d v + 1}.ncard) →
    2 * k < T.diam →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ (v = s j ∨ T.Adj (s j) v)) →
    (∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ T.dist (s j) v ≤ 2) →
    burningNumber T ≤ k

/-- No spine, and not a lobster. -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ {v | k ≤ T.dist c v ∧ k ≤ T.dist d v + 1}.ncard) →
    2 * k < T.diam →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ (v = s j ∨ T.Adj (s j) v)) →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ T.dist (s j) v ≤ 2) →
    burningNumber T ≤ k

theorem main : H1 → H2 →
    OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k V _ T hT hn hk hb hfar hd
  by_cases hcat : ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ (v = s j ∨ T.Adj (s j) v)
  · obtain ⟨m, s, hadj, hinj, hcov⟩ := hcat
    exact spine_burn hT.isConnected hadj hinj hcov hn.le
  · by_cases hlob : ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
        (∀ i j, i < m → j < m → s i = s j → i = j) ∧
        ∀ v, ∃ j, j < m ∧ T.dist (s j) v ≤ 2
    · exact h1 k V T hT hn hk hb hfar hd hcat hlob
    · exact h2 k V T hT hn hk hb hfar hd hcat hlob

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1
