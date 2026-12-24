import OMAReductions.R_mo_309734_R1_H2_R1
import Mathlib

/-!
Fat, locally finite triangulations of `ℝ^N` with a prescribed mesh.

A slowly varying minorant of `g` gives every point a level `J x` (`levels`), and hence a cell of the dyadic mesh
`2^(-J x)`. The cells of all points form a cell decomposition (`dyadic_cells`), and the finite sets of centres that lie
pairwise in each other's closed cells span the simplices of a triangulation (`cell_complex`): a convex combination of
such centres determines its weights, because a ray from the centre of a cell leaves the open cell once.

After scaling by the level of its largest cell a simplex has integer vertices with coordinates between `-2` and `2`, so
only finitely many shapes occur and they contain balls of a common radius (`common_radius`).
-/

-- Credit: @nlhoahiep

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry

theorem mem_hull_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Finset V) (x : V) :
    x ∈ convexHull ℝ (A : Set V) ↔ ∃ a : V → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v = 1 ∧
      ∑ v ∈ A, a v • v = x := by
  rw [Finset.mem_convexHull']

/-- A face whose interior point lies in another face is contained in it. -/
theorem face_subset_of_interior {V : Type*} [AddCommGroup V] [Module ℝ V] (L : SimplicialComplex ℝ V)
    {s s' : Finset V} (hs : s ∈ L.faces) (hs' : s' ∈ L.faces) {x : V}
    (h : ∃ a : V → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = x)
    (hx : x ∈ convexHull ℝ (s' : Set V)) : s ⊆ s' := by
  classical
  obtain ⟨a, ha0, ha1, hax⟩ := h
  have h1 := L.inter_subset_convexHull hs hs'
    ⟨(mem_hull_iff _ _).2 ⟨a, fun v hv => (ha0 v hv).le, ha1, hax⟩, hx⟩
  rw [← Finset.coe_inter] at h1
  obtain ⟨b, -, hb1, hbx⟩ := (mem_hull_iff _ _).1 h1
  have e1 : ∑ v ∈ s, (if v ∈ s' then b v else 0) = 1 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hb1]
  have e2 : ∑ v ∈ s, (if v ∈ s' then b v else 0) • v = x := by
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hbx]
  have h3 := affineIndependent_iff.1 (L.indep hs) Finset.univ
    (fun v => a v - if (v : V) ∈ s' then b v else 0)
    (by rw [Finset.sum_coe_sort s fun v => a v - if v ∈ s' then b v else 0,
          Finset.sum_sub_distrib, ha1, e1, sub_self])
    (by rw [Finset.sum_coe_sort s fun v => (a v - if v ∈ s' then b v else 0) • v]
        simp only [sub_smul]
        rw [Finset.sum_sub_distrib, hax, e2, sub_self])
  intro v hv
  by_contra hvs
  have h4 := h3 ⟨v, hv⟩ (Finset.mem_univ _)
  simp only [hvs, if_false, sub_zero] at h4
  exact (ha0 v hv).ne' h4

theorem int_cell {m l : ℤ} (h : |(m : ℝ) - l| < 1) : m = l := by
  have h1 : |m - l| < 1 := by exact_mod_cast h
  have h2 := Int.abs_lt_one_iff.1 h1
  omega

/-- Each real number lies in exactly one cell of the decomposition of `ℝ` into the even integers and the open intervals
of radius `1` around the odd integers. -/
theorem cell_exists (u : ℝ) : ∃ k : ℤ, |u - k| < 1 ∧ (Even k → u = k) := by
  by_cases h : ∃ m : ℤ, u = ((2 * m : ℤ) : ℝ)
  · obtain ⟨m, rfl⟩ := h
    exact ⟨2 * m, by simp, fun _ => rfl⟩
  · have h1 := Int.floor_le (u / 2)
    have h2 := Int.lt_floor_add_one (u / 2)
    have h3 : u ≠ 2 * (⌊u / 2⌋ : ℝ) := fun h' => h ⟨⌊u / 2⌋, by push_cast; exact h'⟩
    have h4 : 2 * (⌊u / 2⌋ : ℝ) < u := lt_of_le_of_ne (by linarith) h3.symm
    refine ⟨2 * ⌊u / 2⌋ + 1, ?_, fun he => ?_⟩
    · push_cast
      rw [abs_lt]
      constructor <;> linarith
    · rw [Int.even_iff] at he
      omega

theorem cell_unique {k l : ℤ} {u : ℝ} (hk : |u - k| < 1 ∧ (Even k → u = k))
    (hl : |u - l| < 1 ∧ (Even l → u = l)) : k = l := by
  by_cases h1 : Even k
  · rw [hk.2 h1] at hl
    exact int_cell hl.1
  by_cases h2 : Even l
  · rw [hl.2 h2] at hk
    exact (int_cell hk.1).symm
  have h3 : |(k : ℝ) - l| < 2 := by
    have := abs_sub_le (k : ℝ) u l
    rw [abs_sub_comm (k : ℝ) u] at this
    linarith [hk.1, hl.1]
  have h4 : |k - l| < 2 := by exact_mod_cast h3
  rw [abs_lt] at h4
  rw [Int.even_iff] at h1 h2
  omega

/-- A cell of the same or the next level with an odd label lies in the interior of an odd cell. -/
theorem cell_odd {f : ℝ} (hf : f = 1 ∨ f = 2) {k l : ℤ} {u : ℝ}
    (hl : |f * u - l| < 1 ∧ (Even l → f * u = l)) (hk : |u - k| ≤ 1 ∧ (Even k → u = k))
    (hlo : ¬ Even l) : ¬ Even k ∧ |u - k| < 1 := by
  have key : ∀ m : ℤ, Even m → u ≠ m := by
    rintro m hm rfl
    rcases hf with rfl | rfl
    · rw [one_mul] at hl
      exact hlo (int_cell hl.1 ▸ hm)
    · have h1 : |((2 * m : ℤ) : ℝ) - l| < 1 := by push_cast; exact hl.1
      exact hlo (int_cell h1 ▸ even_two_mul m)
  have hko : ¬ Even k := fun h => key k h (hk.2 h)
  refine ⟨hko, lt_of_le_of_ne hk.1 fun h => ?_⟩
  rw [Int.even_iff] at hko
  rcases (abs_eq zero_le_one).1 h with h1 | h1
  · exact key (k + 1) (Int.even_iff.2 (by omega)) (by push_cast; linarith)
  · exact key (k - 1) (Int.even_iff.2 (by omega)) (by push_cast; linarith)

/-- A closed cell of the same or the next level is contained in each closed cell that meets its interior. -/
theorem cell_refine {f : ℝ} (hf : f = 1 ∨ f = 2) {k l : ℤ} {u w : ℝ}
    (hl : |f * u - l| < 1 ∧ (Even l → f * u = l)) (hk : |u - k| ≤ 1 ∧ (Even k → u = k))
    (hw : |f * w - l| ≤ 1 ∧ (Even l → f * w = l)) : |w - k| ≤ 1 ∧ (Even k → w = k) := by
  by_cases hle : Even l
  · have h1 : f * w = f * u := (hw.2 hle).trans (hl.2 hle).symm
    have hf0 : f ≠ 0 := by rcases hf with rfl | rfl <;> norm_num
    rw [mul_left_cancel₀ hf0 h1]
    exact hk
  obtain ⟨hko, h1⟩ := cell_odd hf hl hk hle
  refine ⟨?_, fun h => absurd h hko⟩
  rw [Int.even_iff] at hle hko
  have h2 := abs_lt.1 hl.1
  have h3 := abs_lt.1 h1
  have h4 := abs_le.1 hw.1
  rw [abs_le]
  rcases hf with rfl | rfl
  · have h5 : (l : ℝ) < k + 2 := by linarith [h2.1, h3.2]
    have h6 : (k : ℝ) < l + 2 := by linarith [h2.2, h3.1]
    have h5' : l < k + 2 := by exact_mod_cast h5
    have h6' : k < l + 2 := by exact_mod_cast h6
    have h7 : l = k := by omega
    rw [h7] at h4
    constructor <;> linarith [h4.1, h4.2]
  · have h5 : (l : ℝ) < 2 * k + 3 := by linarith [h2.1, h3.2]
    have h6 : 2 * (k : ℝ) < l + 3 := by linarith [h2.2, h3.1]
    have h5' : l < 2 * k + 3 := by exact_mod_cast h5
    have h6' : 2 * k < l + 3 := by exact_mod_cast h6
    have h7 : (l : ℝ) ≤ 2 * k + 1 := by
      have : l ≤ 2 * k + 1 := by omega
      exact_mod_cast this
    have h8 : 2 * (k : ℝ) - 1 ≤ l := by
      have : 2 * k - 1 ≤ l := by omega
      exact_mod_cast this
    constructor <;> linarith [h4.1, h4.2]

/-- **Levels.** For a positive slowly varying function `φ` there is a level function `J` such that the dyadic mesh `2^(-J x)`
is comparable to `φ x`, the level is constant on each open cell, and it grows by at most one on the closed cell. -/
theorem levels {N : ℕ} (φ : (EuclideanSpace ℝ (Fin N)) → ℝ) (hφ : ∀ x, 0 < φ x) {c : ℝ} (hc : 2 ≤ c)
    (hlip : ∀ x y : (EuclideanSpace ℝ (Fin N)), ∀ M : ℝ, 0 ≤ M → (∀ a, |x a - y a| ≤ M) → φ x ≤ φ y + M) :
    ∃ J : (EuclideanSpace ℝ (Fin N)) → ℕ,
      (∀ (z y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ),
        (∀ a, |2 ^ (J z + 1) * z a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * z a = k a)) →
        (∀ a, |2 ^ (J z + 1) * y a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * y a = k a)) → J y = J z) ∧
      (∀ (z y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ),
        (∀ a, |2 ^ (J z + 1) * z a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * z a = k a)) →
        (∀ a, |2 ^ (J z + 1) * y a - k a| ≤ 1 ∧ (Even (k a) → 2 ^ (J z + 1) * y a = k a)) →
        J z ≤ J y ∧ J y ≤ J z + 1) ∧
      (∀ z, c / 2 ^ J z < φ z) ∧ ∀ z, J z = 0 ∨ φ z * 2 ^ J z ≤ 2 * (c + 1) := by
  classical
  obtain ⟨D, hD0, hDs⟩ : ∃ D : ℕ → (EuclideanSpace ℝ (Fin N)) → Prop, (∀ x, D 0 x) ∧ ∀ j x, D (j + 1) x ↔
      ∃ y : (EuclideanSpace ℝ (Fin N)), φ y ≤ c / 2 ^ j ∧ ∃ q : Fin N → ℤ, ∀ a, ¬ Even (q a) ∧
        |2 ^ (j + 1) * x a - q a| ≤ 1 ∧ |2 ^ (j + 1) * y a - q a| ≤ 1 :=
    ⟨fun j x => ∀ i, j = i + 1 → ∃ y : (EuclideanSpace ℝ (Fin N)), φ y ≤ c / 2 ^ i ∧ ∃ q : Fin N → ℤ, ∀ a, ¬ Even (q a) ∧
        |2 ^ (i + 1) * x a - q a| ≤ 1 ∧ |2 ^ (i + 1) * y a - q a| ≤ 1,
      fun x i h => absurd h (by omega), fun j x => ⟨fun h => h j rfl, fun h i hi => by
        obtain rfl : j = i := by omega
        exact h⟩⟩
  have hdiv : ∀ (j : ℕ) (a b : ℝ) (q : ℤ), |2 ^ (j + 1) * a - q| ≤ 1 → |2 ^ (j + 1) * b - q| ≤ 1 →
      |a - b| ≤ 1 / 2 ^ j := by
    intro j a b q ha hb
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have e1 : (2 : ℝ) ^ (j + 1) * a = 2 * (a * 2 ^ j) := by ring
    have e2 : (2 : ℝ) ^ (j + 1) * b = 2 * (b * 2 ^ j) := by ring
    rw [e1, abs_le] at ha
    rw [e2, abs_le] at hb
    rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul, abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hupper : ∀ j x, D (j + 1) x → φ x ≤ (c + 1) / 2 ^ j := by
    intro j x h
    obtain ⟨y, hy, q, hq⟩ := (hDs j x).1 h
    have h1 := hlip x y (1 / 2 ^ j) (by positivity) fun a => hdiv j _ _ _ (hq a).2.1 (hq a).2.2
    rw [add_div]
    linarith
  have hcube : ∀ u : ℝ, ∃ q : ℤ, ¬ Even q ∧ |u - q| ≤ 1 := fun u => by
    have h1 := Int.floor_le (u / 2)
    have h2 := Int.lt_floor_add_one (u / 2)
    refine ⟨2 * ⌊u / 2⌋ + 1, fun he => ?_, ?_⟩
    · rw [Int.even_iff] at he; omega
    · push_cast
      rw [abs_le]
      constructor <;> linarith
  have hin : ∀ j x, φ x ≤ c / 2 ^ j → D (j + 1) x := by
    intro j x h
    choose q hq using fun a => hcube (2 ^ (j + 1) * x a)
    exact (hDs j x).2 ⟨x, h, q, fun a => ⟨(hq a).1, (hq a).2, (hq a).2⟩⟩
  have hgrad : ∀ j (x z : (EuclideanSpace ℝ (Fin N))), D (j + 2) x → (∀ a, |z a - x a| ≤ 1 / 2 ^ (j + 1)) → D (j + 1) z := by
    intro j x z h hz
    obtain ⟨y, hy, q, hq⟩ := (hDs (j + 1) x).1 h
    have h1 := hlip x y (1 / 2 ^ (j + 1)) (by positivity) fun a => hdiv (j + 1) _ _ _ (hq a).2.1 (hq a).2.2
    have h2 := hlip z x (1 / 2 ^ (j + 1)) (by positivity) hz
    refine hin j z ?_
    have e1 : c / 2 ^ j = 2 * (c / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
    have e2 : 2 * (1 / 2 ^ (j + 1) : ℝ) ≤ c / 2 ^ (j + 1) := by
      rw [← mul_div_assoc, mul_one]
      gcongr
    linarith
  have hanti1 : ∀ j x, D (j + 1) x → D j x := by
    intro j x h
    cases j with
    | zero => exact hD0 x
    | succ j => exact hgrad j x x h fun a => by rw [sub_self, abs_zero]; positivity
  have hanti : ∀ (x : (EuclideanSpace ℝ (Fin N))) (i m : ℕ), D (i + m) x → D i x := by
    intro x i m
    induction m with
    | zero => exact fun h => h
    | succ m ih => exact fun h => ih (hanti1 _ x h)
  have hcl1 : ∀ j (x y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ), D (j + 1) x →
      (∀ a, |2 ^ (j + 1) * x a - k a| < 1 ∧ (Even (k a) → 2 ^ (j + 1) * x a = k a)) →
      (∀ a, |2 ^ (j + 1) * y a - k a| ≤ 1 ∧ (Even (k a) → 2 ^ (j + 1) * y a = k a)) → D (j + 1) y := by
    intro j x y k h hx hy
    obtain ⟨w, hw, q, hq⟩ := (hDs j x).1 h
    refine (hDs j y).2 ⟨w, hw, q, fun a => ⟨(hq a).1, ?_, (hq a).2.2⟩⟩
    exact (cell_refine (Or.inl rfl) (by rw [one_mul]; exact hx a)
      ⟨(hq a).2.1, fun h => absurd h (hq a).1⟩ (by rw [one_mul]; exact hy a)).1
  have hcl2 : ∀ j (x y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ), D j x →
      (∀ a, |2 ^ (j + 1) * x a - k a| < 1 ∧ (Even (k a) → 2 ^ (j + 1) * x a = k a)) →
      (∀ a, |2 ^ (j + 1) * y a - k a| ≤ 1 ∧ (Even (k a) → 2 ^ (j + 1) * y a = k a)) → D j y := by
    intro j x y k h hx hy
    cases j with
    | zero => exact hD0 y
    | succ j =>
      obtain ⟨w, hw, q, hq⟩ := (hDs j x).1 h
      refine (hDs j y).2 ⟨w, hw, q, fun a => ⟨(hq a).1, ?_, (hq a).2.2⟩⟩
      have e : ∀ t : ℝ, 2 * (2 ^ (j + 1) * t) = 2 ^ (j + 1 + 1) * t := fun t => by ring
      exact (cell_refine (Or.inr rfl) (by rw [e]; exact hx a)
        ⟨(hq a).2.1, fun h => absurd h (hq a).1⟩ (by rw [e]; exact hy a)).1
  have hJ : ∀ x, ∃ j, D j x ∧ ¬ D (j + 1) x := by
    intro x
    have hex : ∃ n, ¬ D (n + 1) x := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((c + 1) / φ x) one_lt_two
      refine ⟨n, fun h => ?_⟩
      have h1 := hupper n x h
      rw [div_lt_iff₀ (hφ x)] at hn
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact hD0 x
    · have h1 := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [not_not] at h1
      rw [← e]
      exact h1
  choose J hJ1 hJ2 using hJ
  have hle : ∀ x j, D j x → j ≤ J x := fun x j h => by
    by_contra! h1
    refine hJ2 x (hanti x (J x + 1) (j - (J x + 1)) ?_)
    rwa [Nat.add_sub_cancel' h1]
  have hge : ∀ x j, ¬ D (j + 1) x → J x ≤ j := fun x j h => by
    by_contra! h1
    refine h (hanti x (j + 1) (J x - (j + 1)) ?_)
    rw [Nat.add_sub_cancel' h1]
    exact hJ1 x
  refine ⟨J, fun z y k hz hy => ?_, fun z y k hz hy => ?_, fun z => ?_, fun z => ?_⟩
  · refine le_antisymm (hge y _ fun h => hJ2 z ?_) (hle y _ ?_)
    · exact hcl1 (J z) y z k h hy fun a => ⟨(hz a).1.le, (hz a).2⟩
    · exact hcl2 (J z) z y k (hJ1 z) hz fun a => ⟨(hy a).1.le, (hy a).2⟩
  · refine ⟨hle y _ (hcl2 (J z) z y k (hJ1 z) hz hy), hge y _ fun h => hJ2 z ?_⟩
    have hp : (0 : ℝ) < 2 ^ (J z + 1) := by positivity
    let w : (EuclideanSpace ℝ (Fin N)) := WithLp.toLp 2 fun a => (k a : ℝ) / 2 ^ (J z + 1)
    have hwa : ∀ a, w a = (k a : ℝ) / 2 ^ (J z + 1) := fun a => rfl
    have hwk : ∀ a, 2 ^ (J z + 1) * w a = k a := fun a => by rw [hwa, mul_div_cancel₀ _ hp.ne']
    have h1 : D (J z + 1) w := hgrad (J z) y w h fun a => by
      rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul, mul_comm (w a), hwk,
        mul_comm (y a), abs_sub_comm]
      exact (hy a).1
    exact hcl1 (J z) w z k h1 (fun a => by rw [hwk]; simp) fun a => ⟨(hz a).1.le, (hz a).2⟩
  · by_contra! h
    exact hJ2 z (hin _ z h)
  · rcases h : J z with _ | j
    · exact Or.inl rfl
    · right
      have h1 := hupper j z (h ▸ hJ1 z)
      rw [le_div_iff₀ (by positivity)] at h1
      rw [pow_succ]
      linarith

/-- **Cells.** The cells of a level function, described by their centres: `κ x` is the centre of the cell of `x`, `K c` is
the closed cell with centre `c`, and `d c` is its dimension. -/
theorem dyadic_cells {N : ℕ} (J : (EuclideanSpace ℝ (Fin N)) → ℕ)
    (hJ1 : ∀ (z y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ),
      (∀ a, |2 ^ (J z + 1) * z a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * z a = k a)) →
      (∀ a, |2 ^ (J z + 1) * y a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * y a = k a)) → J y = J z)
    (hJ2 : ∀ (z y : (EuclideanSpace ℝ (Fin N))) (k : Fin N → ℤ),
      (∀ a, |2 ^ (J z + 1) * z a - k a| < 1 ∧ (Even (k a) → 2 ^ (J z + 1) * z a = k a)) →
      (∀ a, |2 ^ (J z + 1) * y a - k a| ≤ 1 ∧ (Even (k a) → 2 ^ (J z + 1) * y a = k a)) →
      J z ≤ J y ∧ J y ≤ J z + 1) :
    ∃ (κ : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N))) (K : (EuclideanSpace ℝ (Fin N)) → Set (EuclideanSpace ℝ (Fin N))) (d : (EuclideanSpace ℝ (Fin N)) → ℕ),
      ((∀ x, κ (κ x) = κ x) ∧ (∀ x, x ∈ K (κ x)) ∧ (∀ c, Convex ℝ (K c)) ∧
      (∀ c y, κ c = c → y ∈ K c → K (κ y) ⊆ K c) ∧
      (∀ c y, ∀ l : ℝ, κ c = c → y ∈ K c → 0 < l → l ≤ 1 → κ (l • c + (1 - l) • y) = c) ∧
      (∀ c x, κ c = c → x ∈ K c → x ≠ c → ∃ y ∈ K c, κ y ≠ c ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
        x = l • c + (1 - l) • y) ∧
      ∀ c y, κ c = c → y ∈ K c → κ y ≠ c → d (κ y) < d c) ∧
      (∀ c y, κ c = c → y ∈ K c → J c ≤ J y ∧ J y ≤ J c + 1) ∧
      (∀ c y, κ c = c → y ∈ K c → ∀ a, |y a - c a| ≤ 1 / 2 ^ (J c + 1)) ∧
      ∀ c, κ c = c → ∀ a, ∃ m : ℤ, 2 ^ (J c + 1) * c a = m := by
  classical
  choose ρ hρ using cell_exists
  have huniq : ∀ {u : ℝ} {k : ℤ}, |u - k| < 1 ∧ (Even k → u = k) → ρ u = k := fun h =>
    cell_unique (hρ _) h
  have hp : ∀ j : ℕ, (0 : ℝ) < 2 ^ (j + 1) := fun j => by positivity
  let κ : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun z => WithLp.toLp 2 fun a => (ρ (2 ^ (J z + 1) * z a) : ℝ) / 2 ^ (J z + 1)
  let K : (EuclideanSpace ℝ (Fin N)) → Set (EuclideanSpace ℝ (Fin N)) := fun c => {y | ∀ a, |2 ^ (J c + 1) * y a - ρ (2 ^ (J c + 1) * c a)| ≤ 1 ∧
    (Even (ρ (2 ^ (J c + 1) * c a)) → 2 ^ (J c + 1) * y a = ρ (2 ^ (J c + 1) * c a))}
  let d : (EuclideanSpace ℝ (Fin N)) → ℕ := fun c => (Finset.univ.filter fun a => ¬ Even (ρ (2 ^ (J c + 1) * c a))).card
  have hκd : ∀ z a, κ z a = (ρ (2 ^ (J z + 1) * z a) : ℝ) / 2 ^ (J z + 1) := fun z a => rfl
  have hκa : ∀ z a, 2 ^ (J z + 1) * κ z a = ρ (2 ^ (J z + 1) * z a) := fun z a => by
    rw [hκd, mul_div_cancel₀ _ (hp _).ne']
  have hJκ : ∀ z, J (κ z) = J z := fun z =>
    hJ1 z (κ z) (fun a => ρ (2 ^ (J z + 1) * z a)) (fun a => hρ _) fun a => by rw [hκa]; simp
  have hρκ : ∀ z a, ρ (2 ^ (J (κ z) + 1) * κ z a) = ρ (2 ^ (J z + 1) * z a) := fun z a => by
    rw [hJκ, hκa]
    exact huniq (by simp)
  have hsame : ∀ z y : (EuclideanSpace ℝ (Fin N)), (∀ a, |2 ^ (J z + 1) * y a - ρ (2 ^ (J z + 1) * z a)| < 1 ∧
      (Even (ρ (2 ^ (J z + 1) * z a)) → 2 ^ (J z + 1) * y a = ρ (2 ^ (J z + 1) * z a))) → κ y = κ z := by
    intro z y h
    have h1 := hJ1 z y (fun a => ρ (2 ^ (J z + 1) * z a)) (fun a => hρ _) h
    ext a
    rw [hκd, hκd, h1, huniq (h a)]
  have hcen : ∀ c, κ c = c → ∀ a, 2 ^ (J c + 1) * c a = ρ (2 ^ (J c + 1) * c a) := fun c hc a => by
    have := hκa c a
    rwa [hc] at this
  have hlev : ∀ c y, κ c = c → y ∈ K c → J c ≤ J y ∧ J y ≤ J c + 1 := fun c y _ hy =>
    hJ2 c y (fun a => ρ (2 ^ (J c + 1) * c a)) (fun a => hρ _) hy
  have hstep : ∀ c y, κ c = c → y ∈ K c → ∃ f : ℝ, (f = 1 ∨ f = 2) ∧
      ∀ t : ℝ, 2 ^ (J y + 1) * t = f * (2 ^ (J c + 1) * t) := by
    intro c y hc hy
    obtain ⟨h1, h2⟩ := hlev c y hc hy
    rcases (by omega : J y = J c ∨ J y = J c + 1) with h | h
    · exact ⟨1, Or.inl rfl, fun t => by rw [h, one_mul]⟩
    · exact ⟨2, Or.inr rfl, fun t => by rw [h]; ring⟩
  refine ⟨κ, K, d, ⟨fun z => ?_, fun x a => ?_, fun c => ?_, fun c y hc hy w hw a => ?_,
    fun c y l hc hy hl hl1 => ?_, fun c x hc hx hxc => ?_, fun c y hc hy hne => ?_⟩, hlev,
    fun c y hc hy a => ?_, fun c hc a => ⟨_, hcen c hc a⟩⟩
  · ext a
    rw [hκd (κ z), hκd z, hρκ, hJκ]
  · rw [hρκ, hJκ]
    exact ⟨(hρ _).1.le, (hρ _).2⟩
  · intro y hy y' hy' s t hs ht hst a
    have e1 : (s • y + t • y') a = s * y a + t * y' a := rfl
    rw [e1]
    obtain ⟨h1, h2⟩ := hy a
    obtain ⟨h1', h2'⟩ := hy' a
    constructor
    · have e2 : 2 ^ (J c + 1) * (s * y a + t * y' a) - ρ (2 ^ (J c + 1) * c a) =
          s * (2 ^ (J c + 1) * y a - ρ (2 ^ (J c + 1) * c a)) +
            t * (2 ^ (J c + 1) * y' a - ρ (2 ^ (J c + 1) * c a)) := by
        linear_combination (ρ (2 ^ (J c + 1) * c a) : ℝ) * hst
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, ← hst]
      exact add_le_add (mul_le_of_le_one_right hs h1) (mul_le_of_le_one_right ht h1')
    · intro he
      linear_combination s * h2 he + t * h2' he + (ρ (2 ^ (J c + 1) * c a) : ℝ) * hst
  · obtain ⟨f, hf, hft⟩ := hstep c y hc hy
    have h1 := hw a
    rw [hρκ, hJκ, hft] at h1
    have h2 := hρ (2 ^ (J y + 1) * y a)
    rw [show ρ (2 ^ (J y + 1) * y a) = ρ (f * (2 ^ (J c + 1) * y a)) by rw [hft]] at h2
    rw [hft] at h1 h2
    exact cell_refine hf h2 (hy a) h1
  · rw [hsame c _ fun a => ?_, hc]
    have e1 : (l • c + (1 - l) • y) a = l * c a + (1 - l) * y a := rfl
    have e2 := hcen c hc a
    obtain ⟨h1, h2⟩ := hy a
    rw [e1]
    constructor
    · have e3 : 2 ^ (J c + 1) * (l * c a + (1 - l) * y a) - ρ (2 ^ (J c + 1) * c a) =
          (1 - l) * (2 ^ (J c + 1) * y a - ρ (2 ^ (J c + 1) * c a)) := by
        linear_combination l * e2
      rw [e3, abs_mul, abs_of_nonneg (by linarith)]
      have := mul_le_of_le_one_right (sub_nonneg.2 hl1) h1
      linarith
    · intro he
      linear_combination l * e2 + (1 - l) * h2 he
  · obtain ⟨b, hb⟩ : ∃ b, x b ≠ c b := by
      by_contra! h
      exact hxc (by ext a; exact h a)
    have : Nonempty (Fin N) := ⟨b⟩
    obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => |x a - c a|
    have hpos : 0 < |x a₀ - c a₀| := (abs_pos.2 (sub_ne_zero.2 hb)).trans_le (ha₀ b)
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (J c + 1) * |x a₀ - c a₀| := ⟨_, rfl⟩
    have hM0 : 0 < M := by rw [hM]; exact mul_pos (hp _) hpos
    have hdiff : ∀ a, 2 ^ (J c + 1) * x a - ρ (2 ^ (J c + 1) * c a) = 2 ^ (J c + 1) * (x a - c a) :=
      fun a => by rw [mul_sub, ← hcen c hc a]
    have habs : ∀ a, |2 ^ (J c + 1) * (x a - c a)| = 2 ^ (J c + 1) * |x a - c a| := fun a => by
      rw [abs_mul, abs_of_pos (hp _)]
    have hM1 : M ≤ 1 := by
      have := (hx a₀).1
      rw [hdiff, habs] at this
      rw [hM]; exact this
    have hya : ∀ a, 2 ^ (J c + 1) * (c + M⁻¹ • (x - c)) a - ρ (2 ^ (J c + 1) * c a) =
        M⁻¹ * (2 ^ (J c + 1) * (x a - c a)) := fun a => by
      have e1 : (c + M⁻¹ • (x - c)) a = c a + M⁻¹ * (x a - c a) := rfl
      rw [e1]
      linear_combination hcen c hc a
    refine ⟨c + M⁻¹ • (x - c), fun a => ⟨?_, fun he => ?_⟩, fun hy => ?_, 1 - M, by linarith,
      by linarith, ?_⟩
    · rw [hya, abs_mul, abs_of_pos (inv_pos.2 hM0), habs, inv_mul_le_iff₀ hM0, mul_one, hM]
      exact mul_le_mul_of_nonneg_left (ha₀ a) (hp _).le
    · have h1 := (hx a).2 he
      have h2 := hya a
      rw [← hdiff, h1, sub_self, mul_zero] at h2
      linarith
    · have h1 := hρκ (c + M⁻¹ • (x - c)) a₀
      have h2 := hJκ (c + M⁻¹ • (x - c))
      rw [hy] at h1 h2
      have h3 := (hρ (2 ^ (J (c + M⁻¹ • (x - c)) + 1) * (c + M⁻¹ • (x - c)) a₀)).1
      rw [← h1, ← h2, hya, abs_mul, abs_of_pos (inv_pos.2 hM0), habs, ← hM,
        inv_mul_cancel₀ hM0.ne'] at h3
      exact lt_irrefl _ h3
    · rw [sub_sub_cancel, smul_add, smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
      module
  · obtain ⟨f, hf, hft⟩ := hstep c y hc hy
    have h2 : ∀ a, |f * (2 ^ (J c + 1) * y a) - ρ (2 ^ (J y + 1) * y a)| < 1 ∧
        (Even (ρ (2 ^ (J y + 1) * y a)) → f * (2 ^ (J c + 1) * y a) = ρ (2 ^ (J y + 1) * y a)) := by
      intro a
      have := hρ (2 ^ (J y + 1) * y a)
      rw [← hft]; exact this
    show (Finset.univ.filter fun a => ¬ Even (ρ (2 ^ (J (κ y) + 1) * κ y a))).card <
      (Finset.univ.filter fun a => ¬ Even (ρ (2 ^ (J c + 1) * c a))).card
    simp only [hρκ]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun heq => hne ?_⟩)
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, (cell_odd hf (h2 a) (hy a) ha.2).1⟩
    · rw [hsame c y fun a => ?_, hc]
      by_cases he : Even (ρ (2 ^ (J c + 1) * c a))
      · have := (hy a).2 he
        rw [this]; simp
      · have h3 : a ∈ Finset.univ.filter fun a => ¬ Even (ρ (2 ^ (J c + 1) * c a)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
        rw [← heq] at h3
        exact ⟨(cell_odd hf (h2 a) (hy a) (Finset.mem_filter.1 h3).2).2, fun h => absurd h he⟩
  · have h1 := (hy a).1
    rw [← hcen c hc a, ← mul_sub, abs_mul, abs_of_pos (hp _)] at h1
    rw [le_div_iff₀ (hp _), mul_comm]
    exact h1

/-- Points whose convex combinations have unique weights are affinely independent. -/
theorem independent_of_unique {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (s : Finset V)
    (huniq : ∀ x y : V → ℝ, (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ y v) → (∀ v ∉ s, x v = 0) → (∀ v ∉ s, y v = 0) →
      ∑ v ∈ s, x v = 1 → ∑ v ∈ s, y v = 1 → ∑ v ∈ s, x v • v = ∑ v ∈ s, y v • v → ∀ v, x v = y v) :
    AffineIndependent ℝ ((↑) : s → V) := by
  have hsign : ∀ w : V → ℝ, (∀ v ∉ s, w v = 0) → ∑ v ∈ s, w v = 0 →
      ∑ v ∈ s, w v • v = 0 → ∀ v, w v = 0 := by
    intro w hw0 hw1 hw2 v
    have hpm : ∀ v, max (w v) 0 - max (-w v) 0 = w v := fun v => by
      rcases le_total (w v) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ v ∈ s, max (w v) 0 := ⟨_, rfl⟩
    have hT' : ∑ v ∈ s, max (-w v) 0 = T := by
      have h1 : ∑ v ∈ s, (max (w v) 0 - max (-w v) 0) = 0 :=
        (Finset.sum_congr rfl fun v _ => hpm v).trans hw1
      rw [Finset.sum_sub_distrib] at h1
      linarith
    have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun v _ => le_max_right _ _
    rcases hT0.eq_or_lt with h0 | hpos
    · by_cases hv : v ∈ s
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right (w v) 0).1
          (hT.symm.trans h0.symm) v hv
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right (-w v) 0).1
          (hT'.trans h0.symm) v hv
        rw [← hpm v, h1, h2, sub_zero]
      · exact hw0 v hv
    · have h1 := huniq (fun v => T⁻¹ * max (w v) 0) (fun v => T⁻¹ * max (-w v) 0)
        (fun v => mul_nonneg (inv_nonneg.2 hT0) (le_max_right _ _))
        (fun v => mul_nonneg (inv_nonneg.2 hT0) (le_max_right _ _))
        (fun v hv => by simp [hw0 v hv]) (fun v hv => by simp [hw0 v hv])
        (by rw [← Finset.mul_sum, ← hT, inv_mul_cancel₀ hpos.ne'])
        (by rw [← Finset.mul_sum, hT', inv_mul_cancel₀ hpos.ne'])
        (by
          simp only [mul_smul]
          rw [← Finset.smul_sum, ← Finset.smul_sum]
          congr 1
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hw2]
          exact Finset.sum_congr rfl fun v _ => by rw [← sub_smul, hpm]) v
      have h2 := mul_left_cancel₀ (inv_ne_zero hpos.ne') h1
      rw [← hpm v, h2, sub_self]
  rw [affineIndependent_iff]
  intro S w hw1 hw2 v hv
  let W : V → ℝ := fun v => if h : v ∈ s then (if (⟨v, h⟩ : s) ∈ S then w ⟨v, h⟩ else 0) else 0
  have hW : ∀ v : s, W v = if v ∈ S then w v else 0 := fun v => dif_pos v.2
  have h1 := hsign W (fun v hv => dif_neg hv)
    (by
      rw [← Finset.sum_coe_sort s W, ← hw1]
      simp only [hW]
      rw [Finset.sum_ite_mem, Finset.univ_inter])
    (by
      rw [← Finset.sum_coe_sort s fun v => W v • v, ← hw2]
      simp only [hW, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]) v
  rw [hW v, if_pos hv] at h1
  exact h1

/-- **The barycentric subdivision of a cell decomposition.** The finite sets of centres that lie pairwise in each other's
closed cells are the simplices of a triangulation. -/
theorem cell_complex {V : Type*} [AddCommGroup V] [Module ℝ V] (κ : V → V) (K : V → Set V) (d : V → ℕ)
    (hκ : ∀ x, κ (κ x) = κ x) (hK : ∀ x, x ∈ K (κ x)) (hconv : ∀ c, Convex ℝ (K c))
    (hsub : ∀ c y, κ c = c → y ∈ K c → K (κ y) ⊆ K c)
    (hcone : ∀ c y, ∀ l : ℝ, κ c = c → y ∈ K c → 0 < l → l ≤ 1 → κ (l • c + (1 - l) • y) = c)
    (hexit : ∀ c x, κ c = c → x ∈ K c → x ≠ c → ∃ y ∈ K c, κ y ≠ c ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      x = l • c + (1 - l) • y)
    (hd : ∀ c y, κ c = c → y ∈ K c → κ y ≠ c → d (κ y) < d c) :
    ∃ L : SimplicialComplex ℝ V, L.space = univ ∧ (∀ s, s ∈ L.faces ↔
      s.Nonempty ∧ (∀ v ∈ s, κ v = v) ∧ ∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u) ∧
      ∀ s ∈ L.faces, ∃ c ∈ s, ∀ v ∈ s, v ∈ K c := by
  classical
  have hself : ∀ c, κ c = c → c ∈ K c := fun c hc => by
    have := hK c
    rwa [hc] at this
  -- the largest cell of a simplex
  have htop : ∀ s : Finset V, s.Nonempty → (∀ v ∈ s, κ v = v) → (∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u) →
      ∃ c ∈ s, ∀ v ∈ s, v ∈ K c := by
    intro s hs h1 h2
    obtain ⟨c, hc, hmax⟩ := s.exists_max_image d hs
    refine ⟨c, hc, fun v hv => ?_⟩
    rcases h2 v hv c hc with h | h
    · exact h
    · by_cases hvc : κ c = v
      · rw [← hvc, h1 c hc]; exact hself c (h1 c hc)
      · have h3 := hd v c (h1 v hv) h hvc
        rw [h1 c hc] at h3
        exact absurd (hmax v hv) (not_le.2 h3)
  -- the first step of the peeling
  have hstep : ∀ s : Finset V, (∀ v ∈ s, κ v = v) → (∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u) →
      ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → ∑ v ∈ s, x v = 1 → ∃ c ∈ s, 0 < x c ∧ x c ≤ 1 ∧
        κ (∑ v ∈ s, x v • v) = c ∧ ∃ y ∈ K c, ∑ v ∈ s, x v • v = x c • c + (1 - x c) • y := by
    intro s h1 h2 x hx hx1
    have hne : (s.filter fun v => x v ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun v hv => not_not.1 (h hv)] at hx1
      exact zero_ne_one hx1
    obtain ⟨c, hc, hcmax⟩ := htop _ hne (fun v hv => h1 v (Finset.mem_filter.1 hv).1)
      (fun u hu v hv => h2 u (Finset.mem_filter.1 hu).1 v (Finset.mem_filter.1 hv).1)
    obtain ⟨hcs, hxc⟩ := Finset.mem_filter.1 hc
    have hpos : 0 < x c := lt_of_le_of_ne (hx c) hxc.symm
    have hle : x c ≤ 1 := hx1 ▸ Finset.single_le_sum (fun v _ => hx v) hcs
    have hrest : ∑ v ∈ s.erase c, x v = 1 - x c := by
      rw [← hx1, ← Finset.add_sum_erase s _ hcs]; ring
    have hsplit : ∑ v ∈ s, x v • v = x c • c + ∑ v ∈ s.erase c, x v • v :=
      (Finset.add_sum_erase s _ hcs).symm
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ K c, ∑ v ∈ s, x v • v = x c • c + (1 - x c) • y := by
      rcases hle.eq_or_lt with h | h
      · refine ⟨c, hself c (h1 c hcs), ?_⟩
        rw [h, sub_self] at hrest
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).1 hrest
        rw [hsplit, Finset.sum_eq_zero fun v hv => by rw [h3 v hv, zero_smul], h, sub_self, zero_smul]
      · have h3 : 0 < 1 - x c := by linarith
        have h4 : ∑ v ∈ s.erase c, x v • v =
            ∑ v ∈ (s.erase c).filter (fun v => x v ≠ 0), x v • v := by
          rw [Finset.sum_filter_of_ne]
          intro v _ hv h0
          exact hv (by rw [h0, zero_smul])
        have h5 : ∑ v ∈ (s.erase c).filter (fun v => x v ≠ 0), x v = 1 - x c := by
          rw [← hrest, Finset.sum_filter_ne_zero]
        refine ⟨∑ v ∈ (s.erase c).filter (fun v => x v ≠ 0), ((1 - x c)⁻¹ * x v) • v, ?_, ?_⟩
        · refine (hconv c).sum_mem (fun v _ => mul_nonneg (inv_nonneg.2 h3.le) (hx v)) ?_ fun v hv => ?_
          · rw [← Finset.mul_sum, h5, inv_mul_cancel₀ h3.ne']
          · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
            exact hcmax v (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hv1, hv2⟩)
        · simp only [mul_smul]
          rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ h3.ne', one_smul, hsplit, h4]
    exact ⟨c, hcs, hpos, hle, by rw [hxy]; exact hcone c y _ (h1 c hcs) hy hpos hle, y, hy, hxy⟩
  -- uniqueness of the weights
  have huniq : ∀ (n : ℕ) (s s' : Finset V), (∀ v ∈ s, κ v = v) → (∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u) →
      (∀ v ∈ s', κ v = v) → (∀ u ∈ s', ∀ v ∈ s', u ∈ K v ∨ v ∈ K u) →
      ∀ x x' : V → ℝ, (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ x' v) → (∀ v ∉ s, x v = 0) → (∀ v ∉ s', x' v = 0) →
      ∑ v ∈ s, x v = 1 → ∑ v ∈ s', x' v = 1 → ∑ v ∈ s, x v • v = ∑ v ∈ s', x' v • v →
      d (κ (∑ v ∈ s, x v • v)) < n → ∀ v, x v = x' v := by
    -- after removing the top vertex the point leaves the open cell
    have hres : ∀ s : Finset V, (∀ v ∈ s, κ v = v) → (∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u) →
        ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → ∑ v ∈ s, x v = 1 → ∀ c ∈ s, x c < 1 →
        ∀ y, ∑ v ∈ s, x v • v = x c • c + (1 - x c) • y →
        (∀ v, 0 ≤ (1 - x c)⁻¹ * (x v - if v = c then x c else 0)) ∧
        ∑ v ∈ s, (1 - x c)⁻¹ * (x v - if v = c then x c else 0) = 1 ∧
        ∑ v ∈ s, ((1 - x c)⁻¹ * (x v - if v = c then x c else 0)) • v = y ∧ κ y ≠ c := by
      intro s h1 h2 x hx hx1 c hc hlt y hy
      have h3 : 0 < 1 - x c := by linarith
      have a1 : ∀ v, 0 ≤ (1 - x c)⁻¹ * (x v - if v = c then x c else 0) := fun v => by
        refine mul_nonneg (inv_nonneg.2 h3.le) ?_
        by_cases hv : v = c
        · rw [if_pos hv, hv, sub_self]
        · rw [if_neg hv, sub_zero]; exact hx v
      have a2 : ∑ v ∈ s, (1 - x c)⁻¹ * (x v - if v = c then x c else 0) = 1 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx1, Finset.sum_ite_eq' s c, if_pos hc,
          inv_mul_cancel₀ h3.ne']
      have a3 : ∑ v ∈ s, ((1 - x c)⁻¹ * (x v - if v = c then x c else 0)) • v = y := by
        simp only [mul_smul, sub_smul, ite_smul, zero_smul]
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' s c, if_pos hc, hy,
          add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h3.ne', one_smul]
      refine ⟨a1, a2, a3, fun h => ?_⟩
      obtain ⟨c', -, b1, -, b2, -⟩ := hstep s h1 h2 _ a1 a2
      rw [a3, h] at b2
      rw [← b2, if_pos rfl, sub_self, mul_zero] at b1
      exact lt_irrefl _ b1
    -- the weight of the top vertex is determined
    have hlt : ∀ (c y y' : V) (l l' : ℝ), κ c = c → y' ∈ K c → κ y ≠ c → 0 ≤ l → l < l' → l' ≤ 1 →
        l • c + (1 - l) • y = l' • c + (1 - l') • y' → False := by
      intro c y y' l l' hc hy' hy hl hll hl' h
      have h3 : 0 < 1 - l := by linarith
      refine hy ?_
      have h4 : y = ((l' - l) / (1 - l)) • c + (1 - (l' - l) / (1 - l)) • y' := by
        have h5 : (1 - l) • y = (l' - l) • c + (1 - l') • y' := by
          have : (1 - l) • y = (l • c + (1 - l) • y) - l • c := by abel
          rw [this, h]; module
        have h6 : y = (1 - l)⁻¹ • ((1 - l) • y) := by
          rw [smul_smul, inv_mul_cancel₀ h3.ne', one_smul]
        rw [h6, h5, smul_add, smul_smul, smul_smul]
        congr 2
        · rw [div_eq_inv_mul]
        · field_simp; ring
      rw [h4]
      exact hcone c y' _ hc hy' (div_pos (by linarith) h3) (by rw [div_le_one h3]; linarith)
    have hone : ∀ (s : Finset V) (x : V → ℝ) (c : V), (∀ v, 0 ≤ x v) → (∀ v ∉ s, x v = 0) →
        ∑ v ∈ s, x v = 1 → c ∈ s → x c = 1 → ∀ v, v ≠ c → x v = 0 := by
      intro s x c hx h0 hs hc h1 v hv
      by_cases hvs : v ∈ s
      · have h2 : ∑ v ∈ s.erase c, x v = 0 := by
          have := Finset.add_sum_erase s x hc
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).1 h2 v (Finset.mem_erase.2 ⟨hv, hvs⟩)
      · exact h0 v hvs
    intro n
    induction n with
    | zero => exact fun s s' _ _ _ _ x x' _ _ _ _ _ _ _ hn => absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro s s' h1 h2 h1' h2' x x' hx hx' h0 h0' hs hs' h hn v
      obtain ⟨c, hc, p1, p2, p3, y, hy, hxy⟩ := hstep s h1 h2 x hx hs
      obtain ⟨c', hc', q1, q2, q3, y', hy', hxy'⟩ := hstep s' h1' h2' x' hx' hs'
      obtain rfl : c = c' := by rw [← p3, h, q3]
      have hcc := h1 c hc
      have e : x c = x' c := by
        rcases lt_trichotomy (x c) (x' c) with hl | he | hl
        · obtain ⟨-, -, -, hne⟩ := hres s h1 h2 x hx hs c hc (hl.trans_le q2) y hxy
          exact (hlt c y y' _ _ hcc hy' hne p1.le hl q2 (hxy.symm.trans (h.trans hxy'))).elim
        · exact he
        · obtain ⟨-, -, -, hne⟩ := hres s' h1' h2' x' hx' hs' c hc' (hl.trans_le p2) y' hxy'
          exact (hlt c y' y _ _ hcc hy hne q1.le hl p2 (hxy'.symm.trans (h.symm.trans hxy))).elim
      rcases p2.eq_or_lt with h3 | h3
      · by_cases hv : v = c
        · rw [hv, e]
        · rw [hone s x c hx h0 hs hc h3 v hv, hone s' x' c hx' h0' hs' hc' (e ▸ h3) v hv]
      · obtain ⟨a1, a2, a3, a4⟩ := hres s h1 h2 x hx hs c hc h3 y hxy
        obtain ⟨b1, b2, b3, b4⟩ := hres s' h1' h2' x' hx' hs' c hc' (e ▸ h3) y' hxy'
        have h4 : 0 < 1 - x c := by linarith
        have hyy : y = y' := by
          have h5 := hxy.symm.trans (h.trans hxy')
          rw [← e] at h5
          have h6 := add_left_cancel h5
          rw [← one_smul ℝ y, ← one_smul ℝ y', ← inv_mul_cancel₀ h4.ne', mul_smul, mul_smul, h6]
        have h7 := ih s s' h1 h2 h1' h2' _ _ a1 b1
          (fun v hv => by
            rw [h0 v hv, if_neg fun h => hv (by rw [h]; exact hc), sub_zero, mul_zero])
          (fun v hv => by
            rw [h0' v hv, if_neg fun h => hv (by rw [h]; exact hc'), sub_zero, mul_zero])
          a2 b2 (by rw [a3, b3, hyy]) (by
            rw [a3]
            have := hd c y hcc hy a4
            rw [p3] at hn
            omega) v
        rw [← e] at h7
        have h8 := mul_left_cancel₀ (inv_ne_zero h4.ne') h7
        exact sub_left_inj.1 h8
  -- truncated weights
  have htr : ∀ s : Finset V, ∀ x ∈ convexHull ℝ (s : Set V), ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧
      (∀ v ∉ s, a v = 0) ∧ ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = x := by
    intro s x hx
    obtain ⟨a, h1, h2, h3⟩ := (mem_hull_iff _ _).1 hx
    refine ⟨fun v => if v ∈ s then a v else 0, fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩
    · by_cases hv : v ∈ s
      · simp only [hv, if_true]; exact h1 v hv
      · simp only [hv, if_false]; exact le_rfl
    · rw [← h2]; exact Finset.sum_congr rfl fun v hv => if_pos hv
    · rw [← h3]; exact Finset.sum_congr rfl fun v hv => congrArg (· • v) (if_pos hv)
  let L : SimplicialComplex ℝ V :=
    { faces := {s | s.Nonempty ∧ (∀ v ∈ s, κ v = v) ∧ ∀ u ∈ s, ∀ v ∈ s, u ∈ K v ∨ v ∈ K u}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht htne =>
        ⟨htne, fun v hv => hs.2.1 v (ht hv), fun u hu v hv => hs.2.2 u (ht hu) v (ht hv)⟩⟩
      indep := fun {s} hs => independent_of_unique s fun x y hx hy h0 h0' h1 h1' h =>
        huniq _ s s hs.2.1 hs.2.2 hs.2.1 hs.2.2 x y hx hy h0 h0' h1 h1' h (Nat.lt_succ_self _)
      inter_subset_convexHull := by
        rintro s t hs ht x ⟨hx, hx'⟩
        obtain ⟨a, a1, a2, a3, a4⟩ := htr s x hx
        obtain ⟨b, b1, b2, b3, b4⟩ := htr t x hx'
        have h := huniq _ s t hs.2.1 hs.2.2 ht.2.1 ht.2.2 a b a1 b1 a2 b2 a3 b3 (a4.trans b4.symm)
          (Nat.lt_succ_self _)
        have h0 : ∀ v ∈ s, v ∉ s ∩ t → a v = 0 := fun v hv hvt => by
          rw [h v]
          exact b2 v fun h => hvt (Finset.mem_inter.2 ⟨hv, h⟩)
        rw [← Finset.coe_inter]
        refine (mem_hull_iff _ _).2 ⟨a, fun v _ => a1 v, ?_, ?_⟩
        · rw [Finset.sum_subset Finset.inter_subset_left h0, a3]
        · rw [Finset.sum_subset Finset.inter_subset_left fun v hv hvt => by rw [h0 v hv hvt, zero_smul], a4] }
  refine ⟨L, eq_univ_of_forall fun x => ?_, fun s => Iff.rfl, fun s hs => htop s hs.1 hs.2.1 hs.2.2⟩
  -- every point is reached from the centre of its cell
  have hcov : ∀ (n : ℕ) (x : V), d (κ x) < n → ∃ s ∈ L.faces, x ∈ convexHull ℝ (s : Set V) ∧
      ∀ v ∈ s, v ∈ K (κ x) := by
    intro n
    induction n with
    | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hn
      have hsing : ({κ x} : Finset V) ∈ L.faces := by
        refine ⟨Finset.singleton_nonempty _, fun v hv => ?_, fun u hu v hv => ?_⟩
        · rw [Finset.mem_singleton.1 hv]; exact hκ x
        · rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hu]
          exact Or.inl (hself _ (hκ x))
      by_cases hx : x = κ x
      · refine ⟨{κ x}, hsing, ?_, fun v hv => ?_⟩
        · rw [Finset.coe_singleton, convexHull_singleton]; exact hx
        · rw [Finset.mem_singleton.1 hv]; exact hself _ (hκ x)
      · obtain ⟨y, hy, hyx, l, hl0, hl1, hxy⟩ := hexit (κ x) x (hκ x) (hK x) hx
        obtain ⟨s, hs, hys, hsK⟩ := ih y (by
          have := hd (κ x) y (hκ x) hy hyx
          omega)
        have hsK' : ∀ v ∈ s, v ∈ K (κ x) := fun v hv => hsub _ y (hκ x) hy (hsK v hv)
        refine ⟨insert (κ x) s, ⟨Finset.insert_nonempty _ _, fun v hv => ?_, fun u hu v hv => ?_⟩, ?_,
          fun v hv => ?_⟩
        · rcases Finset.mem_insert.1 hv with rfl | hv
          · exact hκ x
          · exact hs.2.1 v hv
        · rcases Finset.mem_insert.1 hu with rfl | hu
          · rcases Finset.mem_insert.1 hv with rfl | hv
            · exact Or.inl (hself _ (hκ x))
            · exact Or.inr (hsK' v hv)
          · rcases Finset.mem_insert.1 hv with rfl | hv
            · exact Or.inl (hsK' u hu)
            · exact hs.2.2 u hu v hv
        · have h1 : κ x ∈ convexHull ℝ ((insert (κ x) s : Finset V) : Set V) :=
            subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
          have h2 := convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert (κ x) s)) hys
          have h3 := (convex_convexHull ℝ _) h1 h2 hl0 (sub_nonneg.2 hl1) (by ring)
          rwa [← hxy] at h3
        · rcases Finset.mem_insert.1 hv with rfl | hv
          · exact hself _ (hκ x)
          · exact hsK' v hv
  obtain ⟨s, hs, hx, -⟩ := hcov _ x (Nat.lt_succ_self _)
  exact SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩

theorem dist_le_of_coords {N : ℕ} (x y : (EuclideanSpace ℝ (Fin N))) {M : ℝ} (hM : 0 ≤ M) (h : ∀ a, |x a - y a| ≤ M) :
    dist x y ≤ N * M := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∑ a, dist (x a) (y a) ^ 2 ≤ ∑ _a : Fin N, M ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2
  refine h1.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
  gcongr

theorem coord_le_dist {N : ℕ} (x y : (EuclideanSpace ℝ (Fin N))) (a : Fin N) : |x a - y a| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) a

/-- A positive minorant with a small Lipschitz constant in the maximum norm. -/
theorem slow_function {N : ℕ} (g : (EuclideanSpace ℝ (Fin N)) → ℝ) (hg : Continuous g) (hpos : ∀ x, 0 < g x) :
    ∃ φ : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ x, 0 < φ x) ∧ (∀ x, φ x ≤ g x) ∧
      ∀ x y : (EuclideanSpace ℝ (Fin N)), ∀ M : ℝ, 0 ≤ M → (∀ a, |x a - y a| ≤ M) → φ x ≤ φ y + M := by
  have hbdd : ∀ x, BddBelow (range fun y => g y + dist x y) := fun x =>
    ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg (hpos y).le dist_nonneg⟩
  obtain ⟨k, hk⟩ : ∃ k : (EuclideanSpace ℝ (Fin N)) → ℝ, ∀ x, k x = ⨅ y, (g y + dist x y) := ⟨_, fun _ => rfl⟩
  have hkg : ∀ x, k x ≤ g x := fun x => by
    have := ciInf_le (hbdd x) x
    rw [hk]
    simpa using this
  have hkl : ∀ x y, k x ≤ k y + dist x y := by
    intro x y
    rw [← sub_le_iff_le_add, hk y]
    refine le_ciInf fun z => ?_
    have h1 := ciInf_le (hbdd x) z
    rw [← hk] at h1
    have h2 := dist_triangle x y z
    have h3 : k x ≤ g z + dist x z := h1
    linarith
  have hk0 : ∀ x, 0 < k x := by
    intro x
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hg.continuousAt.eventually (lt_mem_nhds (half_lt_self (hpos x))))
    refine (lt_min (half_pos (hpos x)) hε).trans_le ?_
    rw [hk]
    refine le_ciInf fun y => ?_
    rcases lt_or_ge (dist y x) ε with h1 | h1
    · have := h h1
      exact (min_le_left _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · rw [dist_comm] at h1
      exact (min_le_right _ _).trans (by linarith [hpos y])
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨fun x => k x / (N + 1), fun x => div_pos (hk0 x) hN, fun x => ?_, fun x y M hM h => ?_⟩
  · refine (div_le_self (hk0 x).le ?_).trans (hkg x)
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have h1 := (hkl x y).trans (add_le_add le_rfl (dist_le_of_coords x y hM h))
    show k x / (N + 1) ≤ k y / (N + 1) + M
    rw [div_add' _ _ _ hN.ne']
    gcongr
    linarith

/-- Boxes contain finitely many lattice points. -/
theorem lattice_finite {N : ℕ} (n : ℕ) (x : (EuclideanSpace ℝ (Fin N))) (R : ℝ) :
    {v : (EuclideanSpace ℝ (Fin N)) | ∀ a, (∃ m : ℤ, 2 ^ n * v a = m) ∧ |v a - x a| ≤ R}.Finite := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (Set.pi univ fun a : Fin N =>
      Set.Icc ⌊2 ^ n * (x a - R)⌋ ⌈2 ^ n * (x a + R)⌉).Finite :=
    Set.Finite.pi fun a => Set.finite_Icc _ _
  refine (h1.image fun m : Fin N → ℤ => (WithLp.toLp 2 fun a => (m a : ℝ) / 2 ^ n : (EuclideanSpace ℝ (Fin N)))).subset ?_
  intro v hv
  choose m hm using fun a => (hv a).1
  refine ⟨m, fun a _ => ?_, ?_⟩
  · have h2 := abs_le.1 (hv a).2
    constructor
    · have h3 : (⌊2 ^ n * (x a - R)⌋ : ℝ) ≤ m a := by
        refine (Int.floor_le _).trans ?_
        rw [← hm a]
        gcongr
        linarith
      exact_mod_cast h3
    · have h3 : (m a : ℝ) ≤ ⌈2 ^ n * (x a + R)⌉ := by
        refine le_trans ?_ (Int.le_ceil _)
        rw [← hm a]
        gcongr
        linarith
      exact Int.cast_le.1 h3
  · ext a
    show (m a : ℝ) / 2 ^ n = v a
    rw [← hm a, mul_div_cancel_left₀ _ hp.ne']

/-- A locally finite triangulation of `ℝ^N` is pure. -/
theorem pure_of_cover {N : ℕ} (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hsp : L.space = univ)
    (hlf : ∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) :
    ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1 := by
  classical
  intro s hs
  have hcard : ∀ t ∈ L.faces, t.card ≤ N + 1 := fun t ht => by
    have := (L.indep ht).card_le_finrank_succ
    rw [Fintype.card_coe] at this
    refine this.trans ?_
    have h1 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → (EuclideanSpace ℝ (Fin N)))))
    rw [finrank_euclideanSpace_fin] at h1
    omega
  -- a maximal simplex over `s`
  obtain ⟨t, ⟨ht, hst⟩, hmax⟩ : ∃ t, (t ∈ L.faces ∧ s ⊆ t) ∧ ∀ u, u ∈ L.faces ∧ s ⊆ u → u.card ≤ t.card := by
    have hex : ∃ n, ∃ t, (t ∈ L.faces ∧ s ⊆ t) ∧ N + 1 - t.card = n := ⟨_, s, ⟨hs, Subset.rfl⟩, rfl⟩
    obtain ⟨t, ht, htn⟩ := Nat.find_spec hex
    refine ⟨t, ht, fun u hu => ?_⟩
    have h1 := Nat.find_min' hex ⟨u, hu, rfl⟩
    have h2 := hcard u hu.1
    have h3 := hcard t ht.1
    omega
  refine ⟨t, ht, hst, ?_⟩
  -- near an interior point there are no other simplices
  have h0 : (0 : ℝ) < t.card := Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty_of_mem_faces ht))
  obtain ⟨x, hx⟩ : ∃ x, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ t, 0 < a v) ∧ ∑ v ∈ t, a v = 1 ∧ ∑ v ∈ t, a v • v = x :=
    ⟨_, fun _ => (t.card : ℝ)⁻¹, fun _ _ => by positivity,
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne'], rfl⟩
  obtain ⟨O, hO, hfin⟩ := hlf x
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u ∈ {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty},
      x ∉ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))) → y ∉ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [Set.Finite.eventually_all hfin]
    intro u _
    by_cases hxu : x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N)))
    · exact Filter.Eventually.of_forall fun y h => absurd hxu h
    · filter_upwards [(u.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.isOpen_compl.mem_nhds hxu]
        with y hy _ using hy
  have h2 : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ∈ 𝓝 x := by
    filter_upwards [h1, hO] with y hy hyO
    obtain ⟨u, hu, hyu⟩ := SimplicialComplex.mem_space_iff.1 (hsp ▸ mem_univ y : y ∈ L.space)
    have h3 : x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))) := by
      by_contra h
      exact hy u ⟨hu, y, hyu, hyO⟩ h hyu
    have h4 := face_subset_of_interior L ht hu hx h3
    rwa [Finset.eq_of_subset_of_card_le h4 (hmax u ⟨hu, hst.trans h4⟩)]
  have h5 : affineSpan ℝ (t : Set (EuclideanSpace ℝ (Fin N))) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.1 ⟨x, mem_interior_iff_mem_nhds.2 h2⟩
  have h6 := (L.indep ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact h5)
  rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at h6

/-- The simplices with vertices in a finite lattice box contain balls of a common radius. -/
theorem common_radius (N : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ s : Finset (EuclideanSpace ℝ (Fin N)),
    AffineIndependent ℝ ((↑) : s → (EuclideanSpace ℝ (Fin N))) → s.card = N + 1 →
    (∀ v ∈ s, ∀ a, (∃ m : ℤ, v a = m) ∧ |v a| ≤ 2) →
    ∃ z, closedBall z r ⊆ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  have h1 : ∀ s : Finset (EuclideanSpace ℝ (Fin N)), ∃ r : ℝ, 0 < r ∧ (AffineIndependent ℝ ((↑) : s → (EuclideanSpace ℝ (Fin N))) → s.card = N + 1 →
      ∃ z, closedBall z r ⊆ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro s
    by_cases h : AffineIndependent ℝ ((↑) : s → (EuclideanSpace ℝ (Fin N))) ∧ s.card = N + 1
    · have h2 := h.1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [h.2])
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h2
      obtain ⟨z, hz⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 h2
      obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
      exact ⟨r, hr, fun _ _ => ⟨z, hb⟩⟩
    · exact ⟨1, one_pos, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose r hr hball using h1
  have hT := lattice_finite 0 (0 : (EuclideanSpace ℝ (Fin N))) 2
  obtain ⟨s₀, -, hmin⟩ := hT.toFinset.powerset.exists_min_image r ⟨∅, Finset.empty_mem_powerset _⟩
  refine ⟨r s₀, hr s₀, fun s hs hsc hsT => ?_⟩
  obtain ⟨z, hz⟩ := hball s hs hsc
  refine ⟨z, (closedBall_subset_closedBall (hmin s (Finset.mem_powerset.2 fun v hv => ?_))).trans hz⟩
  rw [Set.Finite.mem_toFinset]
  intro a
  obtain ⟨⟨m, hm⟩, h2⟩ := hsT v hv a
  exact ⟨⟨m, by rw [pow_zero, one_mul]; exact hm⟩, by simpa using h2⟩

/-- **Fat triangulations of Euclidean space** with a prescribed mesh. -/
theorem fat_triangulation (N : ℕ) : ∃ θ : ℝ, 0 < θ ∧ ∀ g : (EuclideanSpace ℝ (Fin N)) → ℝ, Continuous g → (∀ x, 0 < g x) →
    ∃ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      L.space = univ ∧
      (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) ∧
      (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
      (∀ t ∈ L.faces, t.card = N + 1 →
        ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
        θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ t, diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g x) := by
  classical
  obtain ⟨r, hr, hball⟩ := common_radius N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨θ, hθ, hθr, hθ8⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * N ≤ r / 4 ∧ θ * N ≤ 1 / 8 := by
    refine ⟨min (r / 4) (1 / 8) / (N + 1), by positivity, ?_, ?_⟩
    all_goals
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    · exact mul_le_mul (min_le_left _ _) (by linarith) hN (by positivity)
    · exact mul_le_mul (min_le_right _ _) (by linarith) hN (by positivity)
  refine ⟨θ, hθ, fun g hg hpos => ?_⟩
  obtain ⟨φ, hφ, hφg, hlip⟩ := slow_function g hg hpos
  obtain ⟨C, hC, hC2⟩ : ∃ C : ℝ, C = 2 * N + 2 ∧ 2 ≤ C := ⟨_, rfl, by linarith⟩
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := levels φ hφ hC2 hlip
  obtain ⟨κ, K, d, ⟨k1, k2, k3, k4, k5, k6, k7⟩, hlev, hnear, hint⟩ := dyadic_cells J hJ1 hJ2
  obtain ⟨L, hsp, hfaces, htop⟩ := cell_complex κ K d k1 k2 k3 k4 k5 k6 k7
  have hp : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  have hfix : ∀ t ∈ L.faces, ∀ v ∈ t, κ v = v := fun t ht => ((hfaces t).1 ht).2.1
  -- the vertices are lattice points of the level of the top cell
  have hlat : ∀ (v : (EuclideanSpace ℝ (Fin N))) (n : ℕ), κ v = v → J v + 1 ≤ n → ∀ a, ∃ m : ℤ, 2 ^ n * v a = m := by
    intro v n hv hn a
    obtain ⟨m, hm⟩ := hint v hv a
    refine ⟨2 ^ (n - (J v + 1)) * m, ?_⟩
    push_cast
    rw [← hm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
  have hdiam : ∀ t ∈ L.faces, ∀ c ∈ t, (∀ v ∈ t, v ∈ K c) → diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ N * (1 / 2 ^ J c) := by
    intro t ht c hc hcK
    refine diam_le_of_forall_dist_le (mul_nonneg hN (by positivity)) fun u hu w hw => ?_
    refine dist_le_of_coords u w (by positivity) fun a => ?_
    have h1 := hnear c u (hfix t ht c hc) (hcK u hu) a
    have h2 := hnear c w (hfix t ht c hc) (hcK w hw) a
    have h3 := abs_sub_le (u a) (c a) (w a)
    rw [abs_sub_comm (c a)] at h3
    have h4 : (1 : ℝ) / 2 ^ J c = 1 / 2 ^ (J c + 1) + 1 / 2 ^ (J c + 1) := by
      rw [pow_succ]; field_simp; norm_num
    linarith
  have hhalf : ∀ i j : ℕ, i ≤ j + 1 → (1 : ℝ) / 2 ^ j ≤ 2 * (1 / 2 ^ i) := by
    intro i j h
    have h1 : (2 : ℝ) ^ i ≤ 2 ^ (j + 1) := pow_le_pow_right₀ one_le_two h
    rw [pow_succ] at h1
    rw [mul_one_div, div_le_div_iff₀ (hp j) (hp i)]
    linarith
  have hlf : ∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite := by
    intro x
    refine ⟨ball x (φ x / 2), ball_mem_nhds x (half_pos (hφ x)), ?_⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * (C + 1) / φ x) one_lt_two
    have hT := lattice_finite (n + 2) x (1 + φ x / 2)
    refine (hT.toFinset.powerset.finite_toSet).subset ?_
    rintro s ⟨hs, y, hys, hyx⟩
    obtain ⟨c, hc, hcK⟩ := htop s hs
    have hcc := hfix s hs c hc
    have hyK : y ∈ K c := convexHull_min (fun v hv => hcK v hv) (k3 c) hys
    have hyx' : dist y x < φ x / 2 := hyx
    have hJy : J y ≤ n := by
      rcases hJ4 y with h | h
      · omega
      · have h1 := hlip x y (φ x / 2) (half_pos (hφ x)).le fun a => by
          rw [abs_sub_comm]; exact (coord_le_dist y x a).trans hyx'.le
        rw [div_lt_iff₀ (hφ x)] at hn
        have h2 : φ x / 2 * 2 ^ J y ≤ φ y * 2 ^ J y :=
          mul_le_mul_of_nonneg_right (by linarith) (hp _).le
        have h3 : (2 : ℝ) ^ J y * φ x < 2 ^ n * φ x := by linarith
        exact ((pow_lt_pow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_right h3 (hφ x).le)).le
    have hJc := (hlev c y hcc hyK).1
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hv
    rw [Set.Finite.mem_toFinset]
    intro a
    have hJv := (hlev c v hcc (hcK v hv)).2
    refine ⟨hlat v (n + 2) (hfix s hs v hv) (by omega) a, ?_⟩
    have h1 := hnear c v hcc (hcK v hv) a
    have h2 := hnear c y hcc hyK a
    have h3 := (coord_le_dist y x a).trans hyx'.le
    have h4 : (1 : ℝ) / 2 ^ (J c + 1) ≤ 1 / 2 := by
      rw [pow_succ]
      refine one_div_le_one_div_of_le two_pos ?_
      linarith [one_le_pow₀ (n := J c) (one_le_two : (1 : ℝ) ≤ 2)]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨L, hsp, pure_of_cover L hsp hlf, hlf, fun t ht htc => ?_, ?_, ?_⟩
  · -- fatness
    obtain ⟨c, hc, hcK⟩ := htop t ht
    have hcc := hfix t ht c hc
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 ^ (J c + 2) := ⟨_, rfl⟩
    have hl0 : 0 < l := hl ▸ hp _
    let f : (EuclideanSpace ℝ (Fin N)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin N)) := l • (AffineMap.id ℝ (EuclideanSpace ℝ (Fin N)) - AffineMap.const ℝ (EuclideanSpace ℝ (Fin N)) c)
    have hf : ∀ v, f v = l • (v - c) := fun v => rfl
    have hfi : Injective f := fun u w h => by
      rw [hf, hf] at h
      exact sub_left_injective (smul_right_injective (EuclideanSpace ℝ (Fin N)) hl0.ne' h)
    have hind : AffineIndependent ℝ ((↑) : {x // x ∈ t.image f} → (EuclideanSpace ℝ (Fin N))) := by
      refine ((L.indep ht).map' f hfi).range.mono ?_
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      exact ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨z, hz⟩ := hball (t.image f) hind (by rw [Finset.card_image_of_injective _ hfi, htc]) (by
      intro u hu a
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      have e : (f v) a = l * v a - l * c a := by
        rw [← mul_sub]; rfl
      constructor
      · obtain ⟨m, hm⟩ := hlat v (J c + 2) (hfix t ht v hv)
          (by have := (hlev c v hcc (hcK v hv)).2; omega) a
        obtain ⟨m', hm'⟩ := hlat c (J c + 2) hcc (by omega) a
        exact ⟨m - m', by rw [e, hl, hm, hm']; push_cast; rfl⟩
      · have h1 := hnear c v hcc (hcK v hv) a
        rw [le_div_iff₀ (hp _)] at h1
        rw [e, ← mul_sub, abs_mul, abs_of_pos hl0, hl, pow_succ]
        linarith)
    refine ⟨c + l⁻¹ • z, fun y hy => ?_⟩
    have h1 : θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ r / l := by
      refine (mul_le_mul_of_nonneg_left (hdiam t ht c hc hcK) hθ.le).trans ?_
      have h2 : r / l = r / 4 * (1 / 2 ^ J c) := by rw [hl, pow_add]; field_simp; norm_num
      rw [h2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hθr (by positivity)
    have h3 : f y ∈ closedBall z r := by
      have h4 : f y - z = l • (y - (c + l⁻¹ • z)) := by
        rw [hf, smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
        abel
      rw [mem_closedBall, dist_eq_norm, h4, norm_smul, Real.norm_eq_abs, abs_of_pos hl0,
        ← dist_eq_norm, mul_comm, ← le_div_iff₀ hl0]
      exact (mem_closedBall.1 hy).trans h1
    have h5 := hz h3
    rw [Finset.coe_image, ← AffineMap.image_convexHull] at h5
    obtain ⟨y', hy', he⟩ := h5
    rwa [← hfi he]
  · -- neighbouring simplices have comparable size
    rintro t ht t' ht' htc htc' ⟨v, hv, hv'⟩
    rcases Nat.eq_zero_or_pos N with h0 | hN0
    · obtain ⟨c, hc, hcK⟩ := htop t ht
      have h1 := hdiam t ht c hc hcK
      rw [show (N : ℝ) = 0 from Nat.cast_eq_zero.2 h0, zero_mul] at h1
      have h2 : diam (t : Set (EuclideanSpace ℝ (Fin N))) = 0 := le_antisymm h1 diam_nonneg
      rw [h2, mul_zero]
      exact diam_nonneg
    obtain ⟨c, hc, hcK⟩ := htop t ht
    obtain ⟨c', hc', hcK'⟩ := htop t' ht'
    have hcc' := hfix t' ht' c' hc'
    have j1 := (hlev c v (hfix t ht c hc) (hcK v hv)).2
    have j2 := (hlev c' v hcc' (hcK' v hv')).1
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 (by omega : 1 < t'.card)
    obtain ⟨a, ha⟩ : ∃ a, u a ≠ w a := by
      by_contra! h
      exact huw (by ext a; exact h a)
    have hb : ∀ p ∈ t', J p + 1 ≤ J c' + 2 := fun p hp' => by
      have := (hlev c' p hcc' (hcK' p hp')).2
      omega
    obtain ⟨m, hm⟩ := hlat u (J c' + 2) (hfix t' ht' u hu) (hb u hu) a
    obtain ⟨m', hm'⟩ := hlat w (J c' + 2) (hfix t' ht' w hw) (hb w hw) a
    have hmm : m ≠ m' := fun h => ha (mul_left_cancel₀ (hp (J c' + 2)).ne' (by rw [hm, hm', h]))
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
      have : 1 ≤ |m - m'| := Int.one_le_abs (sub_ne_zero.2 hmm)
      exact_mod_cast this
    rw [← hm, ← hm', ← mul_sub, abs_mul, abs_of_pos (hp _)] at h1
    have h2 : |u a - w a| ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N))) := (coord_le_dist u w a).trans
      (dist_le_diam_of_mem t'.finite_toSet.isBounded hu hw)
    have h3 : 1 / 4 * (1 / 2 ^ J c') ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N))) := by
      refine le_trans ?_ h2
      have e : (1 : ℝ) / 4 * (1 / 2 ^ J c') = 1 / 2 ^ (J c' + 2) := by
        rw [pow_add]; field_simp; norm_num
      rw [e, div_le_iff₀ (hp _), mul_comm]
      exact h1
    have h4 := hhalf (J v) (J c) j1
    have h5 : (1 : ℝ) / 2 ^ J v ≤ 1 / 2 ^ J c' :=
      one_div_le_one_div_of_le (hp _) (pow_le_pow_right₀ one_le_two j2)
    have h6 : θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ 1 / 8 * (1 / 2 ^ J c) := by
      refine (mul_le_mul_of_nonneg_left (hdiam t ht c hc hcK) hθ.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hθ8 (by positivity)
    linarith
  · -- the mesh
    intro t ht _ x hx
    obtain ⟨c, hc, hcK⟩ := htop t ht
    have j1 := (hlev c x (hfix t ht c hc) (hcK x hx)).2
    have h1 := mul_le_mul_of_nonneg_left (hhalf (J x) (J c) j1) hN
    have h2 := hJ3 x
    have h3 : (N : ℝ) * (2 * (1 / 2 ^ J x)) ≤ C / 2 ^ J x := by
      rw [← mul_assoc, mul_one_div]
      gcongr
      linarith
    linarith [hdiam t ht c hc hcK, hφg x]

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1.H1 := fat_triangulation
