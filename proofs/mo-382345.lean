import OMAStatements.S_mo_382345
import Mathlib

/-!
# Two convex polygons tiling the plane, each used infinitely often: the number of sides is unbounded

Source: https://mathoverflow.net/questions/382345

This file disproves `OMA.S_mo_382345.main`: for every `m ≥ 1` there are a convex polygon `P` with
`4 m` sides and a triangle `Q` that tile the plane with infinitely many copies of each.

## The construction

Choose `τ` with `π / (m + 1) < τ < π / m` and `cos τ` rational, and put `x = π - m τ > 0`,
`y = (m + 1) τ - π > 0`, so that `x + y = τ`. Let `0 = θ 0 < θ 1 < ⋯ < θ (2 m + 1) = π` be the
directions whose consecutive differences are `x, y, x, y, …, x`; thus `θ (2 i) = i τ` and
`θ (2 i + 1) = π - (m - i) τ`.

* Chain. Put `q 0 = q 1` and `q (j + 1) = q j + (sin (θ j) / sin (θ (j + 1) - θ j)) e (θ (j + 1))`,
  where `e t = (cos t, sin t)`. The point `q (j + 1) + (1, 0)` lies on the line `ℓ j` through
  `q (j - 1)` and `q j`, which has direction `θ j`.
* Triangles. `T j` has the vertices `q (j - 1)`, `q j + (1, 0)`, `q (j + 1) + (1, 0)`
  (`1 ≤ j ≤ 2 m`). Its angles are `x`, `y`, `π - τ`, so all `T j` are similar. The size of `T j`
  is proportional to `sin (θ j)`, which is `sin (a τ)` for some `1 ≤ a ≤ m`, and
  `sin (a τ) / sin τ` is rational because `cos τ` is. Hence there is one triangle `Q` such that
  every `T j` is an integer enlargement of `Q`, and so is tiled by copies of `Q`.
* Strip. The translates `T j + (k, 0)`, `k ∈ ℤ`, tile a horizontal strip: a point belongs to
  `T j + (k, 0)`, where `k` is the largest of the numbers of the slabs between translates of the
  lines `ℓ 1, …, ℓ (2 m)` that contain the point, and `j` is the first index with this value.
  Two of these triangles are always separated by a translate of one of the lines.
* The polygon. The translates with `k ≥ 0` fill the part of the strip to the right of the convex
  chain `q 1, …, q (2 m)`. Their mirror images fill the part to the left of the mirrored chain.
  What remains is the convex polygon `P` with the `4 m` vertices `(± X j, Y j)`, where
  `q j = (X j, Y j)`.
* Plane. Stack the strips vertically. Every strip contains one copy of `P` and infinitely many
  copies of `Q`.

## Context

The argument is self-contained. It agrees with the partial results on this problem: the reduction
by @damred and its corner census by @chenyangsu show that, once `P` has many sides, a disk of
radius `R` meets only `O(R + 1)` copies of `P`; here the number of copies grows exactly linearly.
The corner credits in the notes by @jdnsjxhbsjdhj rule out periodic examples; here the tiling has
one direction of periods only. The problem was formalized by @deepqntm.
-/

namespace OMAmo382345

/-! ### Rigid motions, separation by lines, triangles -/

section

open Set

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The point with coordinates `(a, b)`. -/
abbrev pt (a b : ℝ) : E := !₂[a, b]

lemma ext2 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma dist_sq2 (p q : E) : dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Rigid motions given by an orthonormal frame. -/
lemma exists_frame (a b c s c' s' : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) (h2 : c' ^ 2 + s' ^ 2 = 1)
    (h3 : c * c' + s * s' = 0) :
    ∃ f : E ≃ᵢ E, ∀ p, f p = pt (a + p 0 * c + p 1 * c') (b + p 0 * s + p 1 * s') := by
  have hd : (c * s' - s * c') ^ 2 = 1 := by
    linear_combination (c' ^ 2 + s' ^ 2) * h1 + h2 - (c * c' + s * s') * h3
  have hc' : c' = -s * (c * s' - s * c') := by linear_combination (-c') * h1 + c * h3
  have hs' : s' = c * (c * s' - s * c') := by linear_combination (-s') * h1 + s * h3
  have k1 : c ^ 2 + c' ^ 2 = 1 := by
    have : c' ^ 2 = s ^ 2 * (c * s' - s * c') ^ 2 := by
      calc c' ^ 2 = (-s * (c * s' - s * c')) ^ 2 := by rw [← hc']
        _ = _ := by ring
    rw [this, hd]; linarith
  have k2 : s ^ 2 + s' ^ 2 = 1 := by
    have : s' ^ 2 = c ^ 2 * (c * s' - s * c') ^ 2 := by
      calc s' ^ 2 = (c * (c * s' - s * c')) ^ 2 := by rw [← hs']
        _ = _ := by ring
    rw [this, hd]; linarith
  have k3 : c * s + c' * s' = 0 := by
    have : c' * s' = -(s * c) * (c * s' - s * c') ^ 2 := by
      calc c' * s' = (-s * (c * s' - s * c')) * (c * (c * s' - s * c')) := by rw [← hc', ← hs']
        _ = _ := by ring
    rw [this, hd]; ring
  refine ⟨IsometryEquiv.mk'
    (fun p : E => pt (a + p 0 * c + p 1 * c') (b + p 0 * s + p 1 * s'))
    (fun p : E => pt ((p 0 - a) * c + (p 1 - b) * s) ((p 0 - a) * c' + (p 1 - b) * s'))
    ?_ ?_, fun p => rfl⟩
  · intro p
    apply ext2
    · change a + ((p 0 - a) * c + (p 1 - b) * s) * c + ((p 0 - a) * c' + (p 1 - b) * s') * c' = p 0
      linear_combination (p 0 - a) * k1 + (p 1 - b) * k3
    · change b + ((p 0 - a) * c + (p 1 - b) * s) * s + ((p 0 - a) * c' + (p 1 - b) * s') * s' = p 1
      linear_combination (p 0 - a) * k3 + (p 1 - b) * k2
  · refine Isometry.of_dist_eq fun p q => ?_
    rw [dist_sq2, dist_sq2]
    change √((a + p 0 * c + p 1 * c' - (a + q 0 * c + q 1 * c')) ^ 2 +
      (b + p 0 * s + p 1 * s' - (b + q 0 * s + q 1 * s')) ^ 2) = _
    congr 1
    linear_combination (p 0 - q 0) ^ 2 * h1 + 2 * (p 0 - q 0) * (p 1 - q 1) * h3
      + (p 1 - q 1) ^ 2 * h2

/-- Sets on two sides of a level line have disjoint interiors. -/
lemma sep {S T : Set E} (f : E → ℝ) (w : E) (c : ℝ) (hf : ∀ p (ε : ℝ), f (p + ε • w) = f p + ε)
    (hS : ∀ p ∈ S, f p ≤ c) (hT : ∀ p ∈ T, c ≤ f p) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro p hpS hpT
  have hcont : Continuous fun ε : ℝ => p + ε • w := by fun_prop
  have hnhds : (fun ε : ℝ => p + ε • w) ⁻¹' interior S ∈ nhds (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using isOpen_interior.mem_nhds hpS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : p + (δ / 2) • w ∈ interior S := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h1 := hS _ (interior_subset hmem)
  have h2 := hT _ (interior_subset hpT)
  rw [hf] at h1
  linarith

/-- The triangle with vertices `A`, `A + U`, `A + V`. -/
def tri (A U V : E) : Set E :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p = A + s • U + t • V}

lemma tri_eq_hull (A U V : E) : tri A U V = convexHull ℝ {A, A + U, A + V} := by
  apply Subset.antisymm
  · rintro p ⟨s, t, hs, ht, hst, rfl⟩
    have hA : A ∈ convexHull ℝ ({A, A + U, A + V} : Set E) := subset_convexHull ℝ _ (by simp)
    have hU : A + U ∈ convexHull ℝ ({A, A + U, A + V} : Set E) := subset_convexHull ℝ _ (by simp)
    have hV : A + V ∈ convexHull ℝ ({A, A + U, A + V} : Set E) := subset_convexHull ℝ _ (by simp)
    have hc := convex_convexHull ℝ ({A, A + U, A + V} : Set E)
    have := hc.sum_mem (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![A, A + U, A + V])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring)
      (by intro i _; fin_cases i <;> simp [hA, hU, hV])
    convert this using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  · apply convexHull_min
    · rintro p (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp⟩
    · rintro p ⟨s, t, hs, ht, hst, rfl⟩ q ⟨s', t', hs', ht', hst', rfl⟩ a b ha hb hab
      refine ⟨a * s + b * s', a * t + b * t', by positivity, by positivity, by nlinarith, ?_⟩
      have : a = 1 - b := by linarith
      subst this
      module

lemma tri_flip (A U V : E) : tri A U V = tri (A + U) (-U) (V - U) := by
  rw [tri_eq_hull, tri_eq_hull]
  congr 1
  have h1 : A + U + -U = A := by abel
  have h2 : A + U + (V - U) = A + V := by abel
  rw [h1, h2]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

end

/-! ### Tilings by copies and enlarged triangles -/

section

open Set

/-- `S` is the union of a countable family of copies of `Q` with pairwise disjoint interiors. -/
def Til (Q S : Set E) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (T : ι → Set E), (∀ i, ∃ f : E ≃ᵢ E, f '' Q = T i) ∧
    (⋃ i, T i) = S ∧ Pairwise fun i j => Disjoint (interior (T i)) (interior (T j))

lemma Til.image {Q S : Set E} (h : Til Q S) (g : E ≃ᵢ E) : Til Q (g '' S) := by
  obtain ⟨ι, hι, T, hT, hS, hd⟩ := h
  refine ⟨ι, hι, fun i => g '' T i, fun i => ?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨f, hf⟩ := hT i
    refine ⟨f.trans g, ?_⟩
    change _ = g '' T i
    rw [← hf, ← image_comp]; rfl
  · rw [← hS, image_iUnion]
  · have h1 := g.toHomeomorph.image_interior (T i)
    have h2 := g.toHomeomorph.image_interior (T j)
    simp only [IsometryEquiv.coe_toHomeomorph] at h1 h2
    change Disjoint (interior (g '' T i)) (interior (g '' T j))
    rw [← h1, ← h2]
    exact (disjoint_image_iff g.injective).mpr (hd hij)

/-- A triangle spanned by two vectors with prescribed inner products is a copy of the
standard triangle. -/
lemma copy_tri {c g h : ℝ} (hc : 0 < c) (hh : 0 < h) {u v : E} (A : E)
    (huu : u 0 ^ 2 + u 1 ^ 2 = c ^ 2) (huv : u 0 * v 0 + u 1 * v 1 = c * g)
    (hvv : v 0 ^ 2 + v 1 ^ 2 = g ^ 2 + h ^ 2) :
    ∃ f : E ≃ᵢ E, f '' tri 0 (pt c 0) (pt g h) = tri A u v := by
  have hc' := hc.ne'
  have hh' := hh.ne'
  obtain ⟨f, hf⟩ := exists_frame (A 0) (A 1) (u 0 / c) (u 1 / c)
    ((v 0 - g / c * u 0) / h) ((v 1 - g / c * u 1) / h)
    (by field_simp; linarith)
    (by
      field_simp
      linear_combination c ^ 2 * hvv - 2 * c * g * huv + g ^ 2 * huu)
    (by
      field_simp
      linear_combination c * huv - g * huu)
  have key : ∀ s t : ℝ, f ((0 : E) + s • pt c 0 + t • pt g h) = A + s • u + t • v := by
    intro s t
    rw [hf]
    apply ext2
    · simp [pt]; field_simp; ring
    · simp [pt]; field_simp; ring
  refine ⟨f, ?_⟩
  ext p
  constructor
  · rintro ⟨q, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, hst, key s t⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, key s t⟩

/-- Affine coordinates with respect to two independent vectors. -/
lemma exists_coords (A u v : E) (hd : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ∃ s t : E → ℝ, (∀ α β : ℝ, s (A + α • u + β • v) = α) ∧
      (∀ α β : ℝ, t (A + α • u + β • v) = β) ∧
      (∀ p, p = A + s p • u + t p • v) := by
  refine ⟨fun p => ((p 0 - A 0) * v 1 - (p 1 - A 1) * v 0) / (u 0 * v 1 - u 1 * v 0),
    fun p => (u 0 * (p 1 - A 1) - u 1 * (p 0 - A 0)) / (u 0 * v 1 - u 1 * v 0), ?_, ?_, ?_⟩
  · intro α β
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff hd]; ring
  · intro α β
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff hd]; ring
  · intro p
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_assoc, ← add_div, ← sub_eq_iff_eq_add',
        eq_div_iff hd]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_assoc, ← add_div, ← sub_eq_iff_eq_add',
        eq_div_iff hd]
      ring

/-- An `N`-fold enlargement of a triangle is tiled by `N ^ 2` copies of it. -/
lemma til_tri {c g h : ℝ} (hc : 0 < c) (hh : 0 < h) {u v : E} (A : E)
    (huu : u 0 ^ 2 + u 1 ^ 2 = c ^ 2) (huv : u 0 * v 0 + u 1 * v 1 = c * g)
    (hvv : v 0 ^ 2 + v 1 ^ 2 = g ^ 2 + h ^ 2) (N : ℕ) (hN : 0 < N) :
    Til (tri 0 (pt c 0) (pt g h)) (tri A ((N : ℝ) • u) ((N : ℝ) • v)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h0
    have h1 : (u 0 * v 1 - u 1 * v 0) ^ 2 = c ^ 2 * h ^ 2 := by
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * huu + c ^ 2 * hvv
        - (u 0 * v 0 + u 1 * v 1 + c * g) * huv
    rw [h0] at h1
    have : 0 < c ^ 2 * h ^ 2 := by positivity
    nlinarith
  obtain ⟨s, t, hs, ht, hst⟩ := exists_coords A u v hd
  have hsu : ∀ p (ε : ℝ), s (p + ε • u) = s p + ε := by
    intro p ε
    have : p + ε • u = A + (s p + ε) • u + t p • v := by
      conv_lhs => rw [hst p]
      module
    rw [this, hs]
  have htv : ∀ p (ε : ℝ), t (p + ε • v) = t p + ε := by
    intro p ε
    have : p + ε • v = A + s p • u + (t p + ε) • v := by
      conv_lhs => rw [hst p]
      module
    rw [this, ht]
  have htu : ∀ p (ε : ℝ), t (p + ε • u) = t p := by
    intro p ε
    have : p + ε • u = A + (s p + ε) • u + t p • v := by
      conv_lhs => rw [hst p]
      module
    rw [this, ht]
  -- the small triangles
  let F : ℕ × ℕ → Bool → Set E := fun x b => cond b
    (tri (A + ((x.1 : ℝ) + 1) • u + ((x.2 : ℝ) + 1) • v) (-u) (-v))
    (tri (A + (x.1 : ℝ) • u + (x.2 : ℝ) • v) u v)
  have hF0 : ∀ x p, p ∈ F x false → (x.1 : ℝ) ≤ s p ∧ (x.2 : ℝ) ≤ t p ∧
      s p + t p ≤ x.1 + x.2 + 1 := by
    rintro x p ⟨a, b, ha, hb, hab, rfl⟩
    have : A + (x.1 : ℝ) • u + (x.2 : ℝ) • v + a • u + b • v
        = A + ((x.1 : ℝ) + a) • u + ((x.2 : ℝ) + b) • v := by module
    rw [this, hs, ht]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hF1 : ∀ x p, p ∈ F x true → s p ≤ x.1 + 1 ∧ t p ≤ x.2 + 1 ∧
      (x.1 : ℝ) + x.2 + 1 ≤ s p + t p := by
    rintro x p ⟨a, b, ha, hb, hab, rfl⟩
    have : A + ((x.1 : ℝ) + 1) • u + ((x.2 : ℝ) + 1) • v + a • (-u) + b • (-v)
        = A + ((x.1 : ℝ) + 1 - a) • u + ((x.2 : ℝ) + 1 - b) • v := by module
    rw [this, hs, ht]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hFs : ∀ x b p, p ∈ F x b → (x.1 : ℝ) ≤ s p ∧ s p ≤ x.1 + 1 ∧ (x.2 : ℝ) ≤ t p ∧
      t p ≤ x.2 + 1 := by
    intro x b p hp
    cases b
    · obtain ⟨h1, h2, h3⟩ := hF0 x p hp
      exact ⟨h1, by linarith, h2, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := hF1 x p hp
      exact ⟨by linarith, h1, by linarith, h2⟩
  let I := {y : (ℕ × ℕ) × Bool // y.1.1 + y.1.2 + (cond y.2 2 1) ≤ N}
  refine ⟨I, inferInstance, fun y => F y.1.1 y.1.2, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, b⟩, hx⟩
    cases b
    · exact copy_tri hc hh _ huu huv hvv
    · refine copy_tri hc hh _ ?_ ?_ ?_
      · simpa using huu
      · simpa using huv
      · simpa using hvv
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨⟨x, b⟩, hx⟩, hp⟩
      have hs' : 0 ≤ s p := le_trans (by positivity) (hFs x b p hp).1
      have ht' : 0 ≤ t p := le_trans (by positivity) (hFs x b p hp).2.2.1
      have hsum : s p + t p ≤ N := by
        cases b
        · have h1 := (hF0 x p hp).2.2
          have h2 : ((x.1 + x.2 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hx
          push_cast at h2; linarith
        · have h1 := (hF1 x p hp).1
          have h1' := (hF1 x p hp).2.1
          have h2 : ((x.1 + x.2 + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hx
          push_cast at h2; linarith
      refine ⟨s p / N, t p / N, by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, div_le_one hN']; exact hsum
      · conv_lhs => rw [hst p]
        rw [smul_smul, smul_smul, div_mul_cancel₀ _ hN'.ne', div_mul_cancel₀ _ hN'.ne']
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      set S : ℝ := a * N with hS
      set T : ℝ := b * N with hT
      have hS0 : 0 ≤ S := by positivity
      have hT0 : 0 ≤ T := by positivity
      have hST : S + T ≤ N := by rw [hS, hT]; nlinarith
      have hpe : A + a • (N : ℝ) • u + b • (N : ℝ) • v = A + S • u + T • v := by
        rw [smul_smul, smul_smul]
      rw [hpe]
      -- integer parts, rounded down strictly unless zero
      have hround : ∀ r : ℝ, 0 ≤ r → ∃ i : ℕ, (i : ℝ) ≤ r ∧ r ≤ i + 1 ∧ (r = 0 → i = 0) ∧
          (0 < r → (i : ℝ) < r) := by
        intro r hr
        rcases hr.eq_or_lt with h0 | h0
        · exact ⟨0, by simp [← h0], by simp [← h0], fun _ => rfl, fun h => absurd h0 h.ne⟩
        · refine ⟨⌈r⌉₊ - 1, ?_, ?_, fun h => absurd h h0.ne', fun _ => ?_⟩
          · have h1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_ceil_iff.mpr h0
            have h2 := Nat.ceil_lt_add_one hr
            push_cast [Nat.cast_sub h1]; linarith
          · have h1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_ceil_iff.mpr h0
            have h2 := Nat.le_ceil r
            push_cast [Nat.cast_sub h1]; linarith
          · have h1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_ceil_iff.mpr h0
            have h2 := Nat.ceil_lt_add_one hr
            push_cast [Nat.cast_sub h1]; linarith
      obtain ⟨i, hi1, hi2, hi3, hi4⟩ := hround S hS0
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hround T hT0
      have hij : i + j + 1 ≤ N := by
        by_cases hz : S = 0 ∧ T = 0
        · rw [hi3 hz.1, hj3 hz.2]; omega
        · have : (i : ℝ) + j < N := by
            rcases hS0.eq_or_lt with h0 | h0
            · have hT1 : 0 < T := lt_of_le_of_ne hT0 (fun h => hz ⟨h0.symm, h.symm⟩)
              have := hj4 hT1; linarith
            · have := hi4 h0; linarith
          have : i + j < N := by exact_mod_cast this
          omega
      by_cases hc1 : S + T ≤ i + j + 1
      · refine ⟨⟨⟨(i, j), false⟩, by simpa using hij⟩, S - i, T - j, by linarith, by linarith,
          by linarith, ?_⟩
        simp only
        module
      · push Not at hc1
        have hij2 : i + j + 2 ≤ N := by
          have : (i : ℝ) + j + 1 < N := by linarith
          have : i + j + 1 < N := by exact_mod_cast this
          omega
        refine ⟨⟨⟨(i, j), true⟩, by simpa using hij2⟩, i + 1 - S, j + 1 - T, by linarith,
          by linarith, by linarith, ?_⟩
        simp only
        module
  · rintro ⟨⟨x, b⟩, hx⟩ ⟨⟨x', b'⟩, hx'⟩ hne
    change Disjoint (interior (F x b)) (interior (F x' b'))
    rcases lt_trichotomy x.1 x'.1 with h1 | h1 | h1
    · have h1' : (x.1 : ℝ) + 1 ≤ x'.1 := by exact_mod_cast h1
      exact sep s u _ hsu (fun p hp => (hFs x b p hp).2.1)
        (fun p hp => h1'.trans (hFs x' b' p hp).1)
    · rcases lt_trichotomy x.2 x'.2 with h2 | h2 | h2
      · have h2' : (x.2 : ℝ) + 1 ≤ x'.2 := by exact_mod_cast h2
        exact sep t v _ htv (fun p hp => (hFs x b p hp).2.2.2)
          (fun p hp => h2'.trans (hFs x' b' p hp).2.2.1)
      · have hxx : x = x' := Prod.ext h1 h2
        subst hxx
        have hbb : b ≠ b' := fun h => hne (by subst h; rfl)
        have hstu : ∀ p (ε : ℝ), (fun p => s p + t p) (p + ε • u)
            = (fun p => s p + t p) p + ε := by
          intro p ε; simp only [hsu, htu]; ring
        cases b <;> cases b'
        · exact absurd rfl hbb
        · exact sep (fun p => s p + t p) u _ hstu (fun p hp => (hF0 x p hp).2.2)
            (fun p hp => (hF1 x p hp).2.2)
        · exact (sep (fun p => s p + t p) u _ hstu (fun p hp => (hF0 x p hp).2.2)
            (fun p hp => (hF1 x p hp).2.2)).symm
        · exact absurd rfl hbb
      · have h2' : (x'.2 : ℝ) + 1 ≤ x.2 := by exact_mod_cast h2
        exact (sep t v _ htv (fun p hp => (hFs x' b' p hp).2.2.2)
          (fun p hp => h2'.trans (hFs x b p hp).2.2.1)).symm
    · have h1' : (x'.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast h1
      exact (sep s u _ hsu (fun p hp => (hFs x' b' p hp).2.1)
        (fun p hp => h1'.trans (hFs x b p hp).1)).symm

end

/-! ### The chain and the triangles of the strip -/

section

open Set

/-- Directions `0 = θ 0 < θ 1 < ⋯ < θ (J + 1) = π`. -/
structure Fan (θ : ℕ → ℝ) (J : ℕ) : Prop where
  two : 2 ≤ J
  zero : θ 0 = 0
  top : θ (J + 1) = Real.pi
  lt : ∀ i ≤ J, θ i < θ (i + 1)

variable {θ : ℕ → ℝ} {J : ℕ}

lemma Fan.le (F : Fan θ J) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J + 1) : θ i ≤ θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (F.lt n (by omega)).le

lemma Fan.lt' (F : Fan θ J) {i j : ℕ} (hij : i < j) (hj : j ≤ J + 1) : θ i < θ j :=
  (F.lt i (by omega)).trans_le (F.le hij hj)

lemma Fan.nonneg (F : Fan θ J) {j : ℕ} (hj : j ≤ J + 1) : 0 ≤ θ j := by
  have := F.le (Nat.zero_le j) hj; rwa [F.zero] at this

lemma Fan.le_pi (F : Fan θ J) {j : ℕ} (hj : j ≤ J + 1) : θ j ≤ Real.pi := by
  have := F.le hj le_rfl; rwa [F.top] at this

lemma Fan.sin_nonneg (F : Fan θ J) {j : ℕ} (hj : j ≤ J + 1) : 0 ≤ Real.sin (θ j) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (F.nonneg hj) (F.le_pi hj)

lemma Fan.sin_pos (F : Fan θ J) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ J) : 0 < Real.sin (θ j) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := F.lt' (i := 0) (j := j) (by omega) (by omega); rwa [F.zero] at this
  · have := F.lt' (i := j) (j := J + 1) (by omega) le_rfl; rwa [F.top] at this

lemma Fan.sub_nonneg (F : Fan θ J) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J + 1) :
    0 ≤ Real.sin (θ j - θ i) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · linarith [F.le hij hj]
  · linarith [F.nonneg (j := i) (by omega), F.le_pi hj]

lemma Fan.sub_pos (F : Fan θ J) {i j : ℕ} (hij : i < j) (hj : j ≤ J + 1) (hne : j ≤ i + J) :
    0 < Real.sin (θ j - θ i) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [F.lt' hij hj]
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      have := F.lt' (i := j) (j := J + 1) (by omega) le_rfl
      rw [F.top] at this; rw [F.zero]; linarith
    · have := F.lt' (i := 0) (j := i) h (by omega)
      rw [F.zero] at this
      linarith [F.le_pi hj]

/-- The abscissas of the chain. -/
noncomputable def qx (θ : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | j + 1 => qx θ x₀ j + Real.sin (θ j) / Real.sin (θ (j + 1) - θ j) * Real.cos (θ (j + 1))

/-- The ordinates of the chain. -/
noncomputable def qy (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => qy θ j + Real.sin (θ j) / Real.sin (θ (j + 1) - θ j) * Real.sin (θ (j + 1))

lemma qx_succ (θ : ℕ → ℝ) (x₀ : ℝ) (j : ℕ) : qx θ x₀ (j + 1) =
    qx θ x₀ j + Real.sin (θ j) / Real.sin (θ (j + 1) - θ j) * Real.cos (θ (j + 1)) := rfl

lemma qy_succ (θ : ℕ → ℝ) (j : ℕ) : qy θ (j + 1) =
    qy θ j + Real.sin (θ j) / Real.sin (θ (j + 1) - θ j) * Real.sin (θ (j + 1)) := rfl

/-- Signed distance to the `j`-th line of the fan. -/
noncomputable def Mf (θ : ℕ → ℝ) (x₀ : ℝ) (j : ℕ) (p : E) : ℝ :=
  Real.cos (θ j) * (p 1 - qy θ j) - Real.sin (θ j) * (p 0 - qx θ x₀ j)

/-- Value of the `j`-th signed distance at the `i`-th vertex. -/
noncomputable def mf (θ : ℕ → ℝ) (x₀ : ℝ) (j i : ℕ) : ℝ :=
  Real.cos (θ j) * (qy θ i - qy θ j) - Real.sin (θ j) * (qx θ x₀ i - qx θ x₀ j)

variable {x₀ : ℝ}

lemma mf_self (j : ℕ) : mf θ x₀ j j = 0 := by simp [mf]

lemma mf_step (j i : ℕ) : mf θ x₀ j (i + 1) = mf θ x₀ j i +
    Real.sin (θ i) / Real.sin (θ (i + 1) - θ i) * Real.sin (θ (i + 1) - θ j) := by
  rw [mf, mf, qx_succ, qy_succ, Real.sin_sub (θ (i + 1)) (θ j)]
  ring

lemma Fan.step_nonneg (F : Fan θ J) {i : ℕ} (hi : i ≤ J) :
    0 ≤ Real.sin (θ i) / Real.sin (θ (i + 1) - θ i) :=
  div_nonneg (F.sin_nonneg (by omega)) (F.sub_nonneg (by omega) (by omega))

lemma Fan.mf_prev (_F : Fan θ J) (j : ℕ) : mf θ x₀ (j + 1) j = 0 := by
  have h := mf_step (θ := θ) (x₀ := x₀) (j + 1) j
  rw [mf_self, sub_self, Real.sin_zero, mul_zero, add_zero] at h
  exact h.symm

lemma Fan.mf_mono_right (F : Fan θ J) {j a b : ℕ} (hja : j ≤ a + 1) (hab : a ≤ b)
    (hb : b ≤ J + 1) : mf θ x₀ j a ≤ mf θ x₀ j b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine (ih (by omega)).trans ?_
    rw [mf_step]
    have := mul_nonneg (F.step_nonneg (i := n) (by omega))
      (F.sub_nonneg (i := j) (j := n + 1) (by omega) hb)
    linarith

lemma Fan.mf_nonneg (F : Fan θ J) {j i : ℕ} (hj : j ≤ J + 1) (hi : i ≤ J + 1) :
    0 ≤ mf θ x₀ j i := by
  rcases le_total j i with h | h
  · have := F.mf_mono_right (x₀ := x₀) (j := j) (by omega) h hi
    rwa [mf_self] at this
  · induction h using Nat.decreasingInduction with
    | self => rw [mf_self]
    | of_succ n hn ih =>
      have h1 := ih (by omega)
      rw [mf_step] at h1
      have h2 : Real.sin (θ (n + 1) - θ j) ≤ 0 := by
        rw [← neg_sub, Real.sin_neg]
        linarith [F.sub_nonneg (i := n + 1) (j := j) hn hj]
      have h3 := mul_nonpos_of_nonneg_of_nonpos (F.step_nonneg (i := n) (by omega)) h2
      linarith

lemma Fan.mf_next (F : Fan θ J) {j : ℕ} (hj : j ≤ J) :
    mf θ x₀ j (j + 1) = Real.sin (θ j) := by
  rw [mf_step, mf_self, zero_add]
  exact div_mul_cancel₀ _ (F.sub_pos (by omega) (by omega) (by have := F.two; omega)).ne'

lemma Fan.mf_far (F : Fan θ J) {j i : ℕ} (hji : j + 1 ≤ i) (hi : i ≤ J + 1) :
    Real.sin (θ j) ≤ mf θ x₀ j i := by
  rw [← F.mf_next (x₀ := x₀) (j := j) (by omega)]
  exact F.mf_mono_right (by omega) hji hi

/-- The `i`-th triangle of the strip, moved by `k` to the right. -/
noncomputable def TT (θ : ℕ → ℝ) (x₀ : ℝ) (i : ℕ) (k : ℝ) : Set E :=
  tri (pt (qx θ x₀ i + k) (qy θ i))
    (pt (qx θ x₀ (i + 2) + 1 - qx θ x₀ i) (qy θ (i + 2) - qy θ i))
    (pt (qx θ x₀ (i + 1) + 1 - qx θ x₀ i) (qy θ (i + 1) - qy θ i))

lemma Mf_comb (i j : ℕ) (k s t : ℝ) :
    Mf θ x₀ j (pt (qx θ x₀ i + k) (qy θ i)
      + s • pt (qx θ x₀ (i + 2) + 1 - qx θ x₀ i) (qy θ (i + 2) - qy θ i)
      + t • pt (qx θ x₀ (i + 1) + 1 - qx θ x₀ i) (qy θ (i + 1) - qy θ i))
    = (1 - s - t) * mf θ x₀ j i + s * (mf θ x₀ j (i + 2) - Real.sin (θ j))
      + t * (mf θ x₀ j (i + 1) - Real.sin (θ j)) - k * Real.sin (θ j) := by
  simp only [Mf, mf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- A triangle lies to the right of its own line. -/
lemma Fan.TT_le (F : Fan θ J) {i : ℕ} (hi : i < J) {k : ℝ} {p : E} (hp : p ∈ TT θ x₀ i k) :
    Mf θ x₀ (i + 1) p ≤ -k * Real.sin (θ (i + 1)) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  rw [Mf_comb, F.mf_prev, F.mf_next (by omega), mf_self]
  nlinarith [mul_nonneg ht (F.sin_nonneg (j := i + 1) (by omega))]

/-- Lower bound for all lines. -/
lemma Fan.TT_ge (F : Fan θ J) {i j : ℕ} (hi : i < J) (hj : j ≤ J + 1) {k : ℝ} {p : E}
    (hp : p ∈ TT θ x₀ i k) : -(k + 1) * Real.sin (θ j) ≤ Mf θ x₀ j p := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  rw [Mf_comb]
  have h0 := F.sin_nonneg hj
  have h1 := mul_nonneg (by linarith : 0 ≤ 1 - s - t)
    (F.mf_nonneg (x₀ := x₀) hj (i := i) (by omega))
  have h2 := mul_nonneg hs (F.mf_nonneg (x₀ := x₀) hj (i := i + 2) (by omega))
  have h3 := mul_nonneg ht (F.mf_nonneg (x₀ := x₀) hj (i := i + 1) (by omega))
  have h4 := mul_nonneg (by linarith : 0 ≤ 1 - s - t) h0
  nlinarith

/-- Better lower bound for the lines of earlier triangles. -/
lemma Fan.TT_ge' (F : Fan θ J) {i j : ℕ} (hi : i < J) (hj : j ≤ i) {k : ℝ} {p : E}
    (hp : p ∈ TT θ x₀ i k) : -k * Real.sin (θ j) ≤ Mf θ x₀ j p := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  rw [Mf_comb]
  have h1 := mul_nonneg (by linarith : 0 ≤ 1 - s - t)
    (F.mf_nonneg (x₀ := x₀) (j := j) (by omega) (i := i) (by omega))
  have h2 := mul_nonneg hs
    (_root_.sub_nonneg.mpr (F.mf_far (x₀ := x₀) (j := j) (i := i + 2) (by omega) (by omega)))
  have h3 := mul_nonneg ht
    (_root_.sub_nonneg.mpr (F.mf_far (x₀ := x₀) (j := j) (i := i + 1) (by omega) (by omega)))
  linarith

lemma Mf_shift (j : ℕ) (p : E) (ε : ℝ) :
    Mf θ x₀ j (p + ε • pt (-Real.sin (θ j)) (Real.cos (θ j))) = Mf θ x₀ j p + ε := by
  simp only [Mf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination ε * Real.sin_sq_add_cos_sq (θ j)

/-- Different triangles of the strip do not overlap. -/
lemma Fan.TT_disjoint (F : Fan θ J) {i i' : ℕ} (hi : i < J) (hi' : i' < J) {k k' : ℤ}
    (hne : (i, k) ≠ (i', k')) :
    Disjoint (interior (TT θ x₀ i k)) (interior (TT θ x₀ i' k')) := by
  have key : ∀ {i i' : ℕ} {k k' : ℤ}, i < J → i' < J → i < i' →
      Disjoint (interior (TT θ x₀ i k)) (interior (TT θ x₀ i' k')) := by
    intro i i' k k' hi hi' hii
    rcases le_or_gt k' k with hk | hk
    · have hk' : (k' : ℝ) ≤ k := by exact_mod_cast hk
      refine sep (Mf θ x₀ (i + 1)) _ (-(k : ℝ) * Real.sin (θ (i + 1))) (Mf_shift (i + 1))
        (fun p hp => F.TT_le hi hp) (fun p hp => ?_)
      have h1 := F.TT_ge' (x₀ := x₀) (j := i + 1) hi' (by omega) hp
      have h2 := F.sin_nonneg (j := i + 1) (by omega)
      nlinarith
    · have hk' : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
      refine (sep (Mf θ x₀ (i' + 1)) _ (-(k' : ℝ) * Real.sin (θ (i' + 1))) (Mf_shift (i' + 1))
        (fun p hp => F.TT_le hi' hp) (fun p hp => ?_)).symm
      have h1 := F.TT_ge (x₀ := x₀) (j := i' + 1) hi (by omega) hp
      have h2 := F.sin_nonneg (j := i' + 1) (by omega)
      nlinarith
  have key2 : ∀ {i : ℕ} {k k' : ℤ}, i < J → k < k' →
      Disjoint (interior (TT θ x₀ i k)) (interior (TT θ x₀ i k')) := by
    intro i k k' hi hk
    have hk' : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
    refine (sep (Mf θ x₀ (i + 1)) _ (-(k' : ℝ) * Real.sin (θ (i + 1))) (Mf_shift (i + 1))
      (fun p hp => F.TT_le hi hp) (fun p hp => ?_)).symm
    have h1 := F.TT_ge (x₀ := x₀) (j := i + 1) hi (by omega) hp
    have h2 := F.sin_nonneg (j := i + 1) (by omega)
    nlinarith
  rcases lt_trichotomy i i' with h | h | h
  · exact key hi hi' h
  · subst h
    rcases lt_trichotomy k k' with h' | h' | h'
    · exact key2 hi h'
    · exact absurd (by rw [h']) hne
    · exact (key2 hi h').symm
  · exact (key hi' hi h).symm

end

/-! ### Reduction of the statement and assembly of pieces -/

section

open Set OMA.S_mo_382345

/-- What has to be constructed: for every `m ≥ 1` a convex `4 m`-gon and a triangle. -/
def Construction : Prop := ∀ m : ℕ, 1 ≤ m → ∃ P Q : Set E,
  IsConvexPolygon (4 * m) P ∧ IsConvexPolygon 3 Q ∧ TilesInfinitelyOften P Q

theorem disproof_of (H : Construction) : ¬ (type_of% @OMA.S_mo_382345.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨P, Q, hP, hQ, hT⟩ := H (N + 1) (by omega)
  have := hN _ _ P Q hP hQ hT
  omega

/-- Assembly: countably many pieces, each tiled by copies of `Q`, and infinitely many copies
of `P`, all with pairwise disjoint interiors and covering the plane. -/
theorem assemble {P Q : Set E} {κ ι : Type} [Countable κ] [Infinite κ] [Countable ι] [Infinite ι]
    (A : κ → Set E) (S : ι → Set E) (hA : ∀ k, ∃ f : E ≃ᵢ E, f '' P = A k)
    (hS : ∀ i, Til Q (S i)) (hne : ∀ i, (S i).Nonempty)
    (hcov : ∀ p, (∃ k, p ∈ A k) ∨ ∃ i, p ∈ S i)
    (hAA : ∀ k k', k ≠ k' → Disjoint (interior (A k)) (interior (A k')))
    (hAS : ∀ k i, Disjoint (interior (A k)) (interior (S i)))
    (hSS : ∀ i i', i ≠ i' → Disjoint (interior (S i)) (interior (S i'))) :
    TilesInfinitelyOften P Q := by
  choose fA hfA using hA
  choose τ hτ T hT hU hd using hS
  choose fT hfT using hT
  have hsub : ∀ i t, T i t ⊆ S i := fun i t => by rw [← hU i]; exact subset_iUnion (T i) t
  have hτne : ∀ i, Nonempty (τ i) := fun i => by
    obtain ⟨p, hp⟩ := hne i
    rw [← hU i, mem_iUnion] at hp
    exact ⟨hp.choose⟩
  let X := κ ⊕ (Σ i, τ i)
  have hX : Countable X := inferInstance
  have hXi : Infinite X := inferInstance
  obtain ⟨e⟩ : Nonempty (ℕ ≃ X) := nonempty_equiv_of_countable
  let lab : X → Bool := fun x => x.isLeft
  let mv : X → (E ≃ᵢ E) := fun x => Sum.elim fA (fun y => fT y.1 y.2) x
  let tile : X → Set E := fun x => Sum.elim A (fun y => T y.1 y.2) x
  have htile : ∀ x, mv x '' cond (lab x) P Q = tile x := by
    rintro (k | ⟨i, t⟩)
    · exact hfA k
    · exact hfT i t
  have hdis : ∀ x y, x ≠ y → Disjoint (interior (tile x)) (interior (tile y)) := by
    rintro (k | ⟨i, t⟩) (k' | ⟨i', t'⟩) hxy
    · exact hAA k k' (fun h => hxy (by rw [h]))
    · exact (hAS k i').mono_right (interior_mono (hsub i' t'))
    · exact ((hAS k' i).mono_right (interior_mono (hsub i t))).symm
    · by_cases hi : i = i'
      · subst hi
        exact hd i (fun h => hxy (congrArg (fun z => (Sum.inr ⟨i, z⟩ : X)) h))
      · exact (hSS i i' hi).mono (interior_mono (hsub i t)) (interior_mono (hsub i' t'))
  refine ⟨fun n => lab (e n), fun n => mv (e n), ?_, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro p
    rw [mem_iUnion]
    rcases hcov p with ⟨k, hk⟩ | ⟨i, hi⟩
    · exact ⟨e.symm (Sum.inl k), by rw [htile, e.apply_symm_apply]; exact hk⟩
    · rw [← hU i, mem_iUnion] at hi
      obtain ⟨t, ht⟩ := hi
      exact ⟨e.symm (Sum.inr ⟨i, t⟩), by rw [htile, e.apply_symm_apply]; exact ht⟩
  · intro i j hij
    rw [htile, htile]
    exact hdis _ _ (fun h => hij (e.injective h))
  · refine infinite_of_injective_forall_mem (f := fun k : κ => e.symm (Sum.inl k)) ?_ ?_
    · intro k k' h; exact Sum.inl_injective (e.symm.injective h)
    · intro k; simp [lab]
  · refine infinite_of_injective_forall_mem
      (f := fun i : ι => e.symm (Sum.inr ⟨i, (hτne i).some⟩)) ?_ ?_
    · intro i i' h
      have := Sum.inr_injective (e.symm.injective h)
      exact congrArg Sigma.fst this
    · intro i; simp [lab]

end

/-! ### Covering the strip -/

section

open Set

variable {θ : ℕ → ℝ} {J : ℕ} {x₀ : ℝ}

lemma Fan.apex_pos (F : Fan θ J) {i : ℕ} (hi : i < J) :
    0 < mf θ x₀ (i + 2) i + Real.sin (θ (i + 2)) := by
  have h1 := F.mf_nonneg (x₀ := x₀) (j := i + 2) (i := i) (by omega) (by omega)
  have h2 := F.sin_nonneg (j := i + 2) (by omega)
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have := F.sin_pos (j := 0 + 2) (by omega) (by have := F.two; omega)
    linarith
  · have h3 := mf_step (θ := θ) (x₀ := x₀) (i + 2) i
    rw [show i + 2 = (i + 1) + 1 from rfl, F.mf_prev] at h3
    have h4 : Real.sin (θ (i + 1) - θ (i + 1 + 1)) < 0 := by
      rw [← neg_sub, Real.sin_neg]
      linarith [F.sub_pos (i := i + 1) (j := i + 1 + 1) (by omega) (by omega)
        (by have := F.two; omega)]
    have h5 : 0 < Real.sin (θ i) / Real.sin (θ (i + 1) - θ i) :=
      div_pos (F.sin_pos h (by omega))
        (F.sub_pos (by omega) (by omega) (by have := F.two; omega))
    have h6 := mul_neg_of_pos_of_neg h5 h4
    change 0 < mf θ x₀ (i + 1 + 1) i + _
    linarith

/-- The side vector from the lower vertex to the apex. -/
lemma Fan.side_V (F : Fan θ J) {i : ℕ} (hi : i < J) :
    qx θ x₀ (i + 1) + 1 - qx θ x₀ i = Real.sin (θ (i + 1)) * Real.cos (θ i) /
        Real.sin (θ (i + 1) - θ i) ∧
    qy θ (i + 1) - qy θ i = Real.sin (θ (i + 1)) * Real.sin (θ i) /
        Real.sin (θ (i + 1) - θ i) := by
  have hJ := F.two
  have hw : 0 < Real.sin (θ (i + 1) - θ i) := F.sub_pos (by omega) (by omega) (by omega)
  rw [qx_succ, qy_succ]
  constructor
  · rw [eq_div_iff hw.ne']
    field_simp
    rw [Real.sin_sub]; ring
  · ring

/-- The long side vector. -/
lemma Fan.side_U (F : Fan θ J) {i : ℕ} (hi : i < J) :
    qx θ x₀ (i + 2) + 1 - qx θ x₀ i = Real.sin (θ (i + 1)) *
        Real.sin (θ (i + 2) - θ i) * Real.cos (θ (i + 1)) /
        (Real.sin (θ (i + 1) - θ i) * Real.sin (θ (i + 2) - θ (i + 1))) ∧
    qy θ (i + 2) - qy θ i = Real.sin (θ (i + 1)) *
        Real.sin (θ (i + 2) - θ i) * Real.sin (θ (i + 1)) /
        (Real.sin (θ (i + 1) - θ i) * Real.sin (θ (i + 2) - θ (i + 1))) := by
  have hJ := F.two
  have hw : 0 < Real.sin (θ (i + 1) - θ i) := F.sub_pos (by omega) (by omega) (by omega)
  have hw' : 0 < Real.sin (θ (i + 2) - θ (i + 1)) := F.sub_pos (by omega) (by omega) (by omega)
  obtain ⟨hV0, hV1⟩ := F.side_V (x₀ := x₀) hi
  have hx2 : qx θ x₀ (i + 2) = qx θ x₀ (i + 1) +
    Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.cos (θ (i + 2)) :=
    qx_succ _ _ _
  have hy2 : qy θ (i + 2) = qy θ (i + 1) +
    Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.sin (θ (i + 2)) :=
    qy_succ _ _
  constructor
  · have : qx θ x₀ (i + 2) + 1 - qx θ x₀ i = (qx θ x₀ (i + 1) + 1 - qx θ x₀ i) +
        Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.cos (θ (i + 2)) := by
      rw [hx2]; ring
    rw [this, hV0]
    field_simp
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  · have : qy θ (i + 2) - qy θ i = (qy θ (i + 1) - qy θ i) +
        Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.sin (θ (i + 2)) := by
      rw [hy2]; ring
    rw [this, hV1]
    field_simp
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

/-- Half-plane description of the triangles of the strip. -/
lemma Fan.mem_TT (F : Fan θ J) {i : ℕ} (hi : i < J) {k : ℝ} {p : E}
    (h1 : Mf θ x₀ (i + 1) p ≤ -k * Real.sin (θ (i + 1)))
    (h0 : -k * Real.sin (θ i) ≤ Mf θ x₀ i p)
    (h2 : -(k + 1) * Real.sin (θ (i + 2)) ≤ Mf θ x₀ (i + 2) p) : p ∈ TT θ x₀ i k := by
  have hJ := F.two
  have hS : 0 < Real.sin (θ (i + 1)) := F.sin_pos (by omega) (by omega)
  have hw : 0 < Real.sin (θ (i + 1) - θ i) := F.sub_pos (by omega) (by omega) (by omega)
  have hw' : 0 < Real.sin (θ (i + 2) - θ (i + 1)) := F.sub_pos (by omega) (by omega) (by omega)
  have hW : 0 < Real.sin (θ (i + 2) - θ i) := F.sub_pos (by omega) (by omega) (by omega)
  have hx1 : qx θ x₀ (i + 1) = qx θ x₀ i +
    Real.sin (θ i) / Real.sin (θ (i + 1) - θ i) * Real.cos (θ (i + 1)) := qx_succ _ _ _
  have hy1 : qy θ (i + 1) = qy θ i +
    Real.sin (θ i) / Real.sin (θ (i + 1) - θ i) * Real.sin (θ (i + 1)) := qy_succ _ _
  have hapex := F.apex_pos (x₀ := x₀) hi
  -- the two coordinates
  obtain ⟨t, ht⟩ : ∃ t, t = -(Mf θ x₀ (i + 1) p + k * Real.sin (θ (i + 1))) /
    Real.sin (θ (i + 1)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (Mf θ x₀ i p + k * Real.sin (θ i)) *
    Real.sin (θ (i + 2) - θ (i + 1)) / (Real.sin (θ (i + 1)) * Real.sin (θ (i + 2) - θ i)) :=
    ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg _ hS.le; linarith
  have hs0 : 0 ≤ s := by
    rw [hs]; apply div_nonneg _ (by positivity)
    exact mul_nonneg (by linarith) hw'.le
  have hp : p = pt (qx θ x₀ i + k) (qy θ i)
      + s • pt (qx θ x₀ (i + 2) + 1 - qx θ x₀ i) (qy θ (i + 2) - qy θ i)
      + t • pt (qx θ x₀ (i + 1) + 1 - qx θ x₀ i) (qy θ (i + 1) - qy θ i) := by
    obtain ⟨hV0, hV1⟩ := F.side_V (x₀ := x₀) hi
    obtain ⟨hU0, hU1⟩ := F.side_U (x₀ := x₀) hi
    have hM0 : Mf θ x₀ i p + k * Real.sin (θ i) =
        Real.cos (θ i) * (p 1 - qy θ i) - Real.sin (θ i) * (p 0 - qx θ x₀ i - k) := by
      rw [Mf]; ring
    have hM1 : Mf θ x₀ (i + 1) p + k * Real.sin (θ (i + 1)) =
        Real.cos (θ (i + 1)) * (p 1 - qy θ i)
          - Real.sin (θ (i + 1)) * (p 0 - qx θ x₀ i - k) := by
      rw [Mf, hx1, hy1]; ring
    have hwe : Real.sin (θ (i + 1) - θ i) = Real.sin (θ (i + 1)) * Real.cos (θ i)
        - Real.cos (θ (i + 1)) * Real.sin (θ i) := Real.sin_sub _ _
    apply ext2
    · change p 0 = qx θ x₀ i + k + s * (qx θ x₀ (i + 2) + 1 - qx θ x₀ i)
        + t * (qx θ x₀ (i + 1) + 1 - qx θ x₀ i)
      rw [hU0, hV0, hs, ht, hM0, hM1]
      field_simp
      rw [hwe]; ring
    · change p 1 = qy θ i + s * (qy θ (i + 2) - qy θ i) + t * (qy θ (i + 1) - qy θ i)
      rw [hU1, hV1, hs, ht, hM0, hM1]
      field_simp
      rw [hwe]; ring
  refine ⟨s, t, hs0, ht0, ?_, hp⟩
  have h3 : Mf θ x₀ (i + 2) p = (1 - s - t) * mf θ x₀ (i + 2) i
      + s * (mf θ x₀ (i + 2) (i + 2) - Real.sin (θ (i + 2)))
      + t * (mf θ x₀ (i + 2) (i + 1) - Real.sin (θ (i + 2))) - k * Real.sin (θ (i + 2)) := by
    conv_lhs => rw [hp]
    exact Mf_comb i (i + 2) k s t
  rw [mf_self, show mf θ x₀ (i + 2) (i + 1) = 0 from F.mf_prev (i + 1)] at h3
  have h4 : 0 ≤ (1 - s - t) * (mf θ x₀ (i + 2) i + Real.sin (θ (i + 2))) := by
    nlinarith
  have h5 := nonneg_of_mul_nonneg_left h4 hapex
  linarith

/-- Every point of the horizontal strip lies in a translated triangle; the translation number
is the largest slab number of the point. -/
lemma Fan.cover (F : Fan θ J) {p : E} (h0 : 0 ≤ p 1) (hH : p 1 ≤ qy θ (J + 1)) :
    ∃ i < J, ∃ K : ℤ, p ∈ TT θ x₀ i K ∧
      ∀ j, 1 ≤ j → j ≤ J → -((K : ℝ) + 1) * Real.sin (θ j) < Mf θ x₀ j p := by
  classical
  have hJ := F.two
  let κ : ℕ → ℤ := fun i => ⌊-Mf θ x₀ (i + 1) p / Real.sin (θ (i + 1))⌋
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range J) κ
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hex : ∃ i, i < J ∧ κ i = κ i₀ := ⟨i₀, Finset.mem_range.mp hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, (i < J ∧ κ i = κ i₀) ∧ ∀ i' < i, ¬ (i' < J ∧ κ i' = κ i₀) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i' h => Nat.find_min hex h⟩
  have hup : ∀ j < J, -((κ i₀ : ℝ) + 1) * Real.sin (θ (j + 1)) < Mf θ x₀ (j + 1) p := by
    intro j hj
    have hS : 0 < Real.sin (θ (j + 1)) := F.sin_pos (by omega) (by omega)
    have h1 : -Mf θ x₀ (j + 1) p / Real.sin (θ (j + 1)) < κ j + 1 := Int.lt_floor_add_one _
    have h2 : (κ j : ℝ) ≤ κ i₀ := by exact_mod_cast hmax j (Finset.mem_range.mpr hj)
    rw [div_lt_iff₀ hS] at h1
    nlinarith
  refine ⟨i, hi.1, κ i₀, F.mem_TT hi.1 ?_ ?_ ?_, ?_⟩
  · have hS : 0 < Real.sin (θ (i + 1)) := F.sin_pos (by omega) (by omega)
    have h1 : (κ i : ℝ) ≤ -Mf θ x₀ (i + 1) p / Real.sin (θ (i + 1)) := Int.floor_le _
    rw [hi.2, le_div_iff₀ hS] at h1
    linarith
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [Mf, F.zero, Real.sin_zero, Real.cos_zero]
      change -(κ i₀ : ℝ) * 0 ≤ 1 * (p 1 - 0) - 0 * _
      linarith
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      have hS : 0 < Real.sin (θ (n + 1)) := F.sin_pos (by omega) (by omega)
      have h1 : κ n < κ i₀ := lt_of_le_of_ne (hmax n (Finset.mem_range.mpr (by omega)))
        (fun h => hmin n (by omega) ⟨by omega, h⟩)
      have h1' : (κ n : ℝ) + 1 ≤ κ i₀ := by exact_mod_cast h1
      have h2 : -Mf θ x₀ (n + 1) p / Real.sin (θ (n + 1)) < κ n + 1 := Int.lt_floor_add_one _
      rw [div_lt_iff₀ hS] at h2
      nlinarith
  · by_cases h : i + 2 ≤ J
    · exact (hup (i + 1) (by omega)).le
    · have : i + 2 = J + 1 := by omega
      rw [this, Mf, F.top, Real.sin_pi, Real.cos_pi]
      linarith
  · intro j hj1 hj2
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact hup n (by omega)

end

/-! ### The large polygon -/

section

open Set OMA.S_mo_382345

/-- A finite point set in which every point is cut off from the others by an affine function
spans a convex polygon with that number of sides. -/
lemma poly_of_exposed {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n) (h3 : 3 ≤ n)
    (v : ι → E) (G : ι → E → ℝ)
    (haff : ∀ i p q (a b : ℝ), a + b = 1 → G i (a • p + b • q) = a * G i p + b * G i q)
    (h0 : ∀ i, G i (v i) = 0) (hpos : ∀ i j, j ≠ i → 0 < G i (v j)) :
    IsConvexPolygon n (convexHull ℝ (range v)) := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨h3, fun a => v (e a), ?_, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    have h1 := hpos (e a) (e b) (fun h => hne (e.injective h).symm)
    have h2 : v (e a) = v (e b) := hab
    rw [← h2, h0] at h1
    exact lt_irrefl _ h1
  · intro a ha
    have hconv : Convex ℝ {p | 0 < G (e a) p} := by
      intro p hp q hq s t hs ht hst
      have hp' : 0 < G (e a) p := hp
      have hq' : 0 < G (e a) q := hq
      change 0 < G (e a) (s • p + t • q)
      rw [haff _ _ _ _ _ hst]
      rcases hs.eq_or_lt with h | h
      · have : t = 1 := by linarith
        subst this; rw [← h]; linarith
      · have h1 := mul_pos h hp'
        have h2 := mul_nonneg ht hq'.le
        linarith
    have hsub : (fun a => v (e a)) '' {j | j ≠ a} ⊆ {p | 0 < G (e a) p} := by
      rintro _ ⟨b, hb, rfl⟩
      exact hpos (e a) (e b) (fun h => hb (e.injective h))
    have h1 : 0 < G (e a) (v (e a)) := convexHull_min hsub hconv ha
    rw [h0] at h1
    exact lt_irrefl _ h1
  · congr 1
    exact (e.surjective.range_comp v).symm

/-- Reflection in the vertical axis. -/
def rfx (p : E) : E := pt (-p 0) (p 1)

lemma rfx_zero (p : E) : rfx p 0 = -p 0 := rfl
lemma rfx_one (p : E) : rfx p 1 = p 1 := rfl
lemma rfx_rfx (p : E) : rfx (rfx p) = p := by
  apply ext2
  · change - -p 0 = p 0; ring
  · rfl

lemma rfx_comb (p q : E) (a b : ℝ) : rfx (a • p + b • q) = a • rfx p + b • rfx q := by
  apply ext2
  · change -(a * p 0 + b * q 0) = a * (-p 0) + b * (-q 0); ring
  · rfl

variable {θ : ℕ → ℝ} {J : ℕ} {x₀ : ℝ}

lemma Mf_aff (j : ℕ) (p q : E) (a b : ℝ) (hab : a + b = 1) :
    Mf θ x₀ j (a • p + b • q) = a * Mf θ x₀ j p + b * Mf θ x₀ j q := by
  obtain rfl : a = 1 - b := by linarith
  simp only [Mf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The vertices of the large polygon: the chain and its mirror image. -/
noncomputable def vert (θ : ℕ → ℝ) (x₀ : ℝ) (J : ℕ) (x : Fin J × Bool) : E :=
  pt (cond x.2 (qx θ x₀ (x.1 + 1)) (-qx θ x₀ (x.1 + 1))) (qy θ (x.1 + 1))

/-- The large polygon. -/
noncomputable def PP (θ : ℕ → ℝ) (x₀ : ℝ) (J : ℕ) : Set E := convexHull ℝ (range (vert θ x₀ J))

lemma rfx_vert (i : Fin J) (b : Bool) : rfx (vert θ x₀ J (i, b)) = vert θ x₀ J (i, !b) := by
  cases b
  · apply ext2
    · change - -qx θ x₀ (i + 1) = qx θ x₀ (i + 1); ring
    · rfl
  · rfl

lemma Mf_vert_true (j : ℕ) (i : Fin J) : Mf θ x₀ j (vert θ x₀ J (i, true)) = mf θ x₀ j (i + 1) :=
  rfl

lemma Mf_vert_false (j : ℕ) (i : Fin J) : Mf θ x₀ j (vert θ x₀ J (i, false)) =
    mf θ x₀ j (i + 1) + 2 * qx θ x₀ (i + 1) * Real.sin (θ j) := by
  change Real.cos (θ j) * (qy θ (i + 1) - qy θ j)
    - Real.sin (θ j) * (-qx θ x₀ (i + 1) - qx θ x₀ j) = _
  rw [mf]; ring

lemma Fan.mf_pos_left (F : Fan θ J) {a j : ℕ} (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hj : j ≤ J + 1) :
    0 < mf θ x₀ j a := by
  have h1 := F.mf_nonneg (x₀ := x₀) (j := j) (i := a + 1) hj (by omega)
  rw [mf_step] at h1
  have h2 : 0 < Real.sin (θ a) / Real.sin (θ (a + 1) - θ a) :=
    div_pos (F.sin_pos ha (by omega)) (F.sub_pos (by omega) (by omega) (by have := F.two; omega))
  have h3 : Real.sin (θ (a + 1) - θ j) < 0 := by
    rw [← neg_sub, Real.sin_neg]
    linarith [F.sub_pos (i := a + 1) (j := j) (by omega) hj (by omega)]
  have h4 := mul_neg_of_pos_of_neg h2 h3
  linarith

/-- The large polygon is a convex polygon with `2 J` sides. -/
lemma Fan.PP_poly (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) :
    IsConvexPolygon (2 * J) (PP θ x₀ J) := by
  have hJ := F.two
  -- values of the cutting functions
  have hval : ∀ (i l : Fin J) (b : Bool), (l, b) ≠ (i, true) →
      0 < Mf θ x₀ (i + 1) (vert θ x₀ J (l, b)) + Mf θ x₀ (i + 2) (vert θ x₀ J (l, b)) := by
    intro i l b hne
    have hi := i.isLt
    have hl := l.isLt
    have hS1 : 0 < Real.sin (θ (i + 1)) := F.sin_pos (by omega) (by omega)
    have hS2 : 0 ≤ Real.sin (θ (i + 2)) := F.sin_nonneg (by omega)
    have hn1 := F.mf_nonneg (x₀ := x₀) (j := i + 1) (i := l + 1) (by omega) (by omega)
    have hn2 := F.mf_nonneg (x₀ := x₀) (j := i + 2) (i := l + 1) (by omega) (by omega)
    cases b
    · rw [Mf_vert_false, Mf_vert_false]
      have h1 : 0 < qx θ x₀ (l + 1) := hx _ (by omega)
      have h2 := mul_pos h1 hS1
      have h3 := mul_nonneg h1.le hS2
      linarith
    · rw [Mf_vert_true, Mf_vert_true]
      have hli : (l : ℕ) ≠ i := fun h => hne (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hli with h | h
      · have := F.mf_pos_left (x₀ := x₀) (a := l + 1) (j := i + 2) (by omega) (by omega) (by omega)
        linarith
      · have := F.mf_far (x₀ := x₀) (j := i + 1) (i := l + 1) (by omega) (by omega)
        linarith
  refine poly_of_exposed (ι := Fin J × Bool) (by simp [mul_comm]) (by omega) (vert θ x₀ J)
    (fun x p => Mf θ x₀ (x.1 + 1) (cond x.2 p (rfx p)) + Mf θ x₀ (x.1 + 2) (cond x.2 p (rfx p)))
    ?_ ?_ ?_
  · rintro ⟨i, b⟩ p q s t hst
    cases b
    · simp only [cond_false]
      rw [rfx_comb, Mf_aff _ _ _ _ _ hst, Mf_aff _ _ _ _ _ hst]; ring
    · simp only [cond_true]
      rw [Mf_aff _ _ _ _ _ hst, Mf_aff _ _ _ _ _ hst]; ring
  · rintro ⟨i, b⟩
    have h : Mf θ x₀ (i + 1) (vert θ x₀ J (i, true)) + Mf θ x₀ (i + 2) (vert θ x₀ J (i, true))
        = 0 := by
      rw [Mf_vert_true, Mf_vert_true, mf_self,
        show mf θ x₀ (i + 2) (i + 1) = 0 from F.mf_prev (i + 1), add_zero]
    cases b
    · simp only [cond_false]
      rw [rfx_vert]; exact h
    · exact h
  · rintro ⟨i, b⟩ ⟨l, b'⟩ hne
    cases b
    · simp only [cond_false]
      rw [rfx_vert]
      refine hval i l (!b') (fun h => hne ?_)
      cases b' <;> simp_all
    · exact hval i l b' hne

/-- All points of the large polygon lie on the inner side of all lines and mirrored lines. -/
lemma Fan.PP_sub (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {p : E}
    (hp : p ∈ PP θ x₀ J) {j : ℕ} (hj : j ≤ J + 1) :
    0 ≤ Mf θ x₀ j p ∧ 0 ≤ Mf θ x₀ j (rfx p) := by
  have hconv : Convex ℝ {p | 0 ≤ Mf θ x₀ j p ∧ 0 ≤ Mf θ x₀ j (rfx p)} := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ s t hs ht hst
    constructor
    · rw [Mf_aff _ _ _ _ _ hst]; positivity
    · rw [rfx_comb, Mf_aff _ _ _ _ _ hst]; positivity
  refine convexHull_min ?_ hconv hp
  have hS := F.sin_nonneg hj
  have h1 : ∀ (l : Fin J) (b : Bool), 0 ≤ Mf θ x₀ j (vert θ x₀ J (l, b)) := by
    intro l b
    have hl := l.isLt
    have hn := F.mf_nonneg (x₀ := x₀) (j := j) (i := l + 1) hj (by omega)
    cases b
    · rw [Mf_vert_false]
      have := hx (l + 1) (by omega)
      positivity
    · rw [Mf_vert_true]; exact hn
  rintro _ ⟨⟨l, b⟩, rfl⟩
  refine ⟨h1 l b, ?_⟩
  rw [rfx_vert]; exact h1 l _

lemma exists_step (f : ℕ → ℝ) (y : ℝ) (a b : ℕ) (hab : a < b) (ha : f a ≤ y) (hb : y ≤ f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ y ∧ y ≤ f (i + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, ha, hb⟩
  | succ n hn ih =>
    rcases le_total y (f n) with h | h
    · obtain ⟨i, h1, h2, h3⟩ := ih h
      exact ⟨i, h1, by omega, h3⟩
    · exact ⟨n, by omega, by omega, h, hb⟩

lemma Fan.qy_one (F : Fan θ J) : qy θ 1 = 0 := by
  change (0 : ℝ) + Real.sin (θ 0) / _ * _ = 0
  rw [F.zero, Real.sin_zero]; simp

lemma Fan.qy_top (F : Fan θ J) : qy θ (J + 1) = qy θ J := by
  rw [qy_succ, F.top, Real.sin_pi]; simp

/-- Conversely the inequalities describe the large polygon. -/
lemma Fan.PP_mem (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {p : E}
    (h0 : 0 ≤ p 1) (hH : p 1 ≤ qy θ (J + 1))
    (hp : ∀ j, 1 ≤ j → j ≤ J → 0 ≤ Mf θ x₀ j p ∧ 0 ≤ Mf θ x₀ j (rfx p)) : p ∈ PP θ x₀ J := by
  have hJ := F.two
  obtain ⟨a, ha1, ha2, hy1, hy2⟩ := exists_step (qy θ) (p 1) 1 J (by omega)
    (by rw [F.qy_one]; exact h0) (by rw [← F.qy_top]; exact hH)
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hS1 : 0 < Real.sin (θ (n + 1)) := F.sin_pos (by omega) (by omega)
  have hS2 : 0 < Real.sin (θ (n + 1 + 1)) := F.sin_pos (by omega) (by omega)
  have hw : 0 < Real.sin (θ (n + 1 + 1) - θ (n + 1)) := F.sub_pos (by omega) (by omega) (by omega)
  have hd : 0 < qy θ (n + 1 + 1) - qy θ (n + 1) := by
    rw [qy_succ θ (n + 1)]
    have : 0 < Real.sin (θ (n + 1)) / Real.sin (θ (n + 1 + 1) - θ (n + 1)) *
      Real.sin (θ (n + 1 + 1)) := by positivity
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (p 1 - qy θ (n + 1)) / (qy θ (n + 1 + 1) - qy θ (n + 1)) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith
  have hly : p 1 = (1 - l) * qy θ (n + 1) + l * qy θ (n + 1 + 1) := by
    rw [hl]; field_simp; ring
  let r : ℝ := (1 - l) * qx θ x₀ (n + 1) + l * qx θ x₀ (n + 1 + 1)
  have hr : r = (1 - l) * qx θ x₀ (n + 1) + l * qx θ x₀ (n + 1 + 1) := rfl
  have hx1 := hx (n + 1) (by omega)
  have hx2 := hx (n + 1 + 1) (by omega)
  have hr0 : 0 < r := by
    rw [hr]
    rcases hl0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have h1 := mul_pos h hx2
      have h2 := mul_nonneg (by linarith : 0 ≤ 1 - l) hx1.le
      linarith
  -- the boundary point at the height of `p`
  have hprev : mf θ x₀ (n + 1 + 1) (n + 1) = 0 := F.mf_prev (n + 1)
  have hle : ∀ q : E, q 1 = p 1 → 0 ≤ Mf θ x₀ (n + 1 + 1) q → q 0 ≤ r := by
    intro q hq h
    have h1 : Mf θ x₀ (n + 1 + 1) q = Real.sin (θ (n + 1 + 1)) * (r - q 0) := by
      rw [mf] at hprev
      rw [Mf, hq, hly, hr]
      linear_combination (1 - l) * hprev
    rw [h1] at h
    have := nonneg_of_mul_nonneg_right h hS2
    linarith
  have hp0 : p 0 ≤ r := hle p rfl (hp _ (by omega) (by omega)).1
  have hp0' : -p 0 ≤ r := hle (rfx p) rfl (hp _ (by omega) (by omega)).2
  have hc : Convex ℝ (PP θ x₀ J) := convex_convexHull ℝ _
  have hv : ∀ x, vert θ x₀ J x ∈ PP θ x₀ J := fun x => subset_convexHull ℝ _ (mem_range_self x)
  have hR : pt r (p 1) ∈ PP θ x₀ J := by
    have := hc (hv (⟨n, by omega⟩, true)) (hv (⟨n + 1, by omega⟩, true))
      (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    convert this using 1
    apply ext2
    · rfl
    · exact hly
  have hL : pt (-r) (p 1) ∈ PP θ x₀ J := by
    have := hc (hv (⟨n, by omega⟩, false)) (hv (⟨n + 1, by omega⟩, false))
      (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    convert this using 1
    apply ext2
    · change -r = (1 - l) * (-qx θ x₀ (n + 1)) + l * (-qx θ x₀ (n + 1 + 1))
      rw [hr]; ring
    · exact hly
  have := hc hR hL (a := (p 0 + r) / (2 * r)) (b := (r - p 0) / (2 * r))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    (by field_simp; ring)
  convert this using 1
  apply ext2
  · change p 0 = (p 0 + r) / (2 * r) * r + (r - p 0) / (2 * r) * (-r)
    field_simp; ring
  · change p 1 = (p 0 + r) / (2 * r) * p 1 + (r - p 0) / (2 * r) * p 1
    field_simp; ring

end

/-! ### The small triangle -/

section

open Set OMA.S_mo_382345

/-- Data for the construction: a fan whose steps alternate between the angles `x` and `y`,
and whose sines are integer multiples of a common number `δ`. -/
structure Data (θ : ℕ → ℝ) (J : ℕ) (x y δ : ℝ) (N : ℕ → ℕ) : Prop where
  fan : Fan θ J
  x_pos : 0 < x
  y_pos : 0 < y
  xy_lt : x + y < Real.pi
  δ_pos : 0 < δ
  even : ∀ i, Even i → θ (i + 1) - θ i = x
  odd : ∀ i, ¬ Even i → θ (i + 1) - θ i = y
  N_pos : ∀ i < J, 0 < N i
  sin_eq : ∀ i < J, Real.sin (θ (i + 1)) = N i * δ

/-- The small triangle: angles `x` and `y` at its long side, height `δ`. -/
noncomputable def QQ (x y δ : ℝ) : Set E :=
  tri 0 (pt (δ * Real.sin (x + y) / (Real.sin x * Real.sin y)) 0)
    (pt (δ * Real.cos x / Real.sin x) δ)

variable {θ : ℕ → ℝ} {J : ℕ} {x₀ x y δ : ℝ} {N : ℕ → ℕ}

lemma Data.sinx (D : Data θ J x y δ N) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi D.x_pos (by linarith [D.xy_lt, D.y_pos])

lemma Data.siny (D : Data θ J x y δ N) : 0 < Real.sin y :=
  Real.sin_pos_of_pos_of_lt_pi D.y_pos (by linarith [D.xy_lt, D.x_pos])

lemma Data.sinxy (D : Data θ J x y δ N) : 0 < Real.sin (x + y) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [D.x_pos, D.y_pos]) D.xy_lt

lemma Data.base_pos (D : Data θ J x y δ N) :
    0 < δ * Real.sin (x + y) / (Real.sin x * Real.sin y) := by
  have h1 := D.sinx; have h2 := D.siny; have h3 := D.sinxy; have h4 := D.δ_pos
  positivity

/-- `til_tri` with explicit coordinates. -/
lemma til_tri_pt {c g h : ℝ} (hc : 0 < c) (hh : 0 < h) (u0 u1 v0 v1 : ℝ) (A : E)
    (huu : u0 ^ 2 + u1 ^ 2 = c ^ 2) (huv : u0 * v0 + u1 * v1 = c * g)
    (hvv : v0 ^ 2 + v1 ^ 2 = g ^ 2 + h ^ 2) (N : ℕ) (hN : 0 < N) :
    Til (tri 0 (pt c 0) (pt g h)) (tri A ((N : ℝ) • pt u0 u1) ((N : ℝ) • pt v0 v1)) :=
  til_tri hc hh A huu huv hvv N hN

/-- Every triangle of the strip is tiled by copies of the small triangle. -/
lemma Data.til_TT (D : Data θ J x y δ N) {i : ℕ} (hi : i < J) (k : ℝ) :
    Til (QQ x y δ) (TT θ x₀ i k) := by
  have hsx := D.sinx
  have hsy := D.siny
  have hc := D.base_pos
  have hδ := D.δ_pos
  obtain ⟨hU0, hU1⟩ := D.fan.side_U (x₀ := x₀) hi
  obtain ⟨hV0, hV1⟩ := D.fan.side_V (x₀ := x₀) hi
  have hS := D.sin_eq i hi
  have hcs1 := Real.sin_sq_add_cos_sq (θ (i + 1))
  have hcsx := Real.sin_sq_add_cos_sq x
  by_cases he : Even i
  · have h1 := D.even i he
    have h2 : θ (i + 2) - θ (i + 1) = y := D.odd (i + 1) (by
      intro h; rw [Nat.even_add_one] at h; exact h he)
    have h3 : θ (i + 2) - θ i = x + y := by linarith
    have hcs0 := Real.sin_sq_add_cos_sq (θ i)
    have hcosx : Real.cos x = Real.cos (θ (i + 1)) * Real.cos (θ i)
        + Real.sin (θ (i + 1)) * Real.sin (θ i) := by rw [← h1, Real.cos_sub]
    have key := til_tri_pt (c := δ * Real.sin (x + y) / (Real.sin x * Real.sin y))
      (g := δ * Real.cos x / Real.sin x) (h := δ) hc hδ
      (δ * Real.sin (x + y) / (Real.sin x * Real.sin y) * Real.cos (θ (i + 1)))
      (δ * Real.sin (x + y) / (Real.sin x * Real.sin y) * Real.sin (θ (i + 1)))
      (δ / Real.sin x * Real.cos (θ i)) (δ / Real.sin x * Real.sin (θ i))
      (pt (qx θ x₀ i + k) (qy θ i))
      (by linear_combination
            (δ * Real.sin (x + y) / (Real.sin x * Real.sin y)) ^ 2 * hcs1)
      (by rw [hcosx]; ring)
      (by field_simp
          linear_combination hcs0 - hcsx)
      (N i) (D.N_pos i hi)
    rw [QQ, TT]
    convert key using 2
    · apply ext2
      · change qx θ x₀ (i + 2) + 1 - qx θ x₀ i = (N i : ℝ) * (_ * Real.cos (θ (i + 1)))
        rw [hU0, h1, h2, h3, hS]; ring
      · change qy θ (i + 2) - qy θ i = (N i : ℝ) * (_ * Real.sin (θ (i + 1)))
        rw [hU1, h1, h2, h3]
        rw [show Real.sin (θ (i + 1)) * Real.sin (x + y) * Real.sin (θ (i + 1)) =
          (N i * δ) * Real.sin (x + y) * Real.sin (θ (i + 1)) by rw [← hS]]
        ring
    · apply ext2
      · change qx θ x₀ (i + 1) + 1 - qx θ x₀ i = (N i : ℝ) * (_ * Real.cos (θ i))
        rw [hV0, h1, hS]; ring
      · change qy θ (i + 1) - qy θ i = (N i : ℝ) * (_ * Real.sin (θ i))
        rw [hV1, h1, hS]; ring
  · have h1 := D.odd i he
    have h2 : θ (i + 2) - θ (i + 1) = x := D.even (i + 1) (by
      rw [Nat.even_add_one]; exact he)
    have h3 : θ (i + 2) - θ i = x + y := by linarith
    have hcs2 := Real.sin_sq_add_cos_sq (θ (i + 2))
    have hcosx : Real.cos x = Real.cos (θ (i + 2)) * Real.cos (θ (i + 1))
        + Real.sin (θ (i + 2)) * Real.sin (θ (i + 1)) := by rw [← h2, Real.cos_sub]
    -- the vector from the far vertex to the apex
    have hx2 : qx θ x₀ (i + 2) = qx θ x₀ (i + 1) +
      Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.cos (θ (i + 2)) :=
      qx_succ _ _ _
    have hy2 : qy θ (i + 2) = qy θ (i + 1) +
      Real.sin (θ (i + 1)) / Real.sin (θ (i + 2) - θ (i + 1)) * Real.sin (θ (i + 2)) :=
      qy_succ _ _
    have key := til_tri_pt (c := δ * Real.sin (x + y) / (Real.sin x * Real.sin y))
      (g := δ * Real.cos x / Real.sin x) (h := δ) hc hδ
      (-(δ * Real.sin (x + y) / (Real.sin x * Real.sin y) * Real.cos (θ (i + 1))))
      (-(δ * Real.sin (x + y) / (Real.sin x * Real.sin y) * Real.sin (θ (i + 1))))
      (-(δ / Real.sin x * Real.cos (θ (i + 2)))) (-(δ / Real.sin x * Real.sin (θ (i + 2))))
      (pt (qx θ x₀ i + k) (qy θ i)
        + pt (qx θ x₀ (i + 2) + 1 - qx θ x₀ i) (qy θ (i + 2) - qy θ i))
      (by linear_combination
            (δ * Real.sin (x + y) / (Real.sin x * Real.sin y)) ^ 2 * hcs1)
      (by rw [hcosx]; ring)
      (by field_simp
          linear_combination hcs2 - hcsx)
      (N i) (D.N_pos i hi)
    rw [TT, tri_flip, QQ]
    convert key using 2
    · apply ext2
      · change -(qx θ x₀ (i + 2) + 1 - qx θ x₀ i) = (N i : ℝ) * (-(_ * Real.cos (θ (i + 1))))
        rw [hU0, h1, h2, h3, hS]; ring
      · change -(qy θ (i + 2) - qy θ i) = (N i : ℝ) * (-(_ * Real.sin (θ (i + 1))))
        rw [hU1, h1, h2, h3]
        rw [show Real.sin (θ (i + 1)) * Real.sin (x + y) * Real.sin (θ (i + 1)) =
          (N i * δ) * Real.sin (x + y) * Real.sin (θ (i + 1)) by rw [← hS]]
        ring
    · apply ext2
      · change (qx θ x₀ (i + 1) + 1 - qx θ x₀ i) - (qx θ x₀ (i + 2) + 1 - qx θ x₀ i) =
          (N i : ℝ) * (-(δ / Real.sin x * Real.cos (θ (i + 2))))
        rw [hx2, h2, hS]; ring
      · change (qy θ (i + 1) - qy θ i) - (qy θ (i + 2) - qy θ i) =
          (N i : ℝ) * (-(δ / Real.sin x * Real.sin (θ (i + 2))))
        rw [hy2, h2, hS]; ring

/-- The small triangle is a convex polygon with three sides. -/
lemma Data.QQ_poly (D : Data θ J x y δ N) : IsConvexPolygon 3 (QQ x y δ) := by
  have hc := D.base_pos
  have hδ := D.δ_pos
  rw [QQ]
  set c := δ * Real.sin (x + y) / (Real.sin x * Real.sin y)
  set g := δ * Real.cos x / Real.sin x
  have hrange : tri 0 (pt c 0) (pt g δ) = convexHull ℝ (range ![(0 : E), pt c 0, pt g δ]) := by
    rw [tri_eq_hull, zero_add, zero_add]
    congr 1
    ext p
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, eq_comm]
  rw [hrange]
  -- barycentric coordinates
  let t : E → ℝ := fun p => p 1 / δ
  let s : E → ℝ := fun p => (p 0 - g * (p 1 / δ)) / c
  have ht : ∀ (p q : E) (a b : ℝ), t (a • p + b • q) = a * t p + b * t q := by
    intro p q a b
    change (a * p 1 + b * q 1) / δ = a * (p 1 / δ) + b * (q 1 / δ); ring
  have hs : ∀ (p q : E) (a b : ℝ), s (a • p + b • q) = a * s p + b * s q := by
    intro p q a b
    change (a * p 0 + b * q 0 - g * ((a * p 1 + b * q 1) / δ)) / c =
      a * ((p 0 - g * (p 1 / δ)) / c) + b * ((q 0 - g * (q 1 / δ)) / c)
    ring
  have t0 : t 0 = 0 := by change (0 : ℝ) / δ = 0; simp
  have t1 : t (pt c 0) = 0 := by change (0 : ℝ) / δ = 0; simp
  have t2 : t (pt g δ) = 1 := div_self hδ.ne'
  have s0 : s 0 = 0 := by change ((0 : ℝ) - g * (0 / δ)) / c = 0; simp
  have s1 : s (pt c 0) = 1 := by
    change (c - g * (0 / δ)) / c = 1
    rw [zero_div, mul_zero, sub_zero]; exact div_self hc.ne'
  have s2 : s (pt g δ) = 0 := by
    change (g - g * (δ / δ)) / c = 0
    rw [div_self hδ.ne']; simp
  refine poly_of_exposed (ι := Fin 3) (by simp) le_rfl _
    ![fun p => s p + t p, fun p => 1 - s p, fun p => 1 - t p] ?_ ?_ ?_
  · intro i p q a b hab
    fin_cases i
    · change s (a • p + b • q) + t (a • p + b • q) = a * (s p + t p) + b * (s q + t q)
      rw [hs, ht]; ring
    · change 1 - s (a • p + b • q) = a * (1 - s p) + b * (1 - s q)
      rw [hs]; linear_combination -hab
    · change 1 - t (a • p + b • q) = a * (1 - t p) + b * (1 - t q)
      rw [ht]; linear_combination -hab
  · intro i
    fin_cases i
    · change s 0 + t 0 = 0; rw [s0, t0]; ring
    · change 1 - s (pt c 0) = 0; rw [s1]; ring
    · change 1 - t (pt g δ) = 0; rw [t2]; ring
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 0 < s (pt c 0) + t (pt c 0); rw [s1, t1]; norm_num
    · change 0 < s (pt g δ) + t (pt g δ); rw [s2, t2]; norm_num
    · change 0 < 1 - s 0; rw [s0]; norm_num
    · exact absurd rfl hij
    · change 0 < 1 - s (pt g δ); rw [s2]; norm_num
    · change 0 < 1 - t 0; rw [t0]; norm_num
    · change 0 < 1 - t (pt c 0); rw [t1]; norm_num
    · exact absurd rfl hij

end

/-! ### The angles -/

section

open Set

/-- If `cos τ` is rational then `sin (a τ)` is a rational multiple of `sin τ`. -/
lemma sin_nat_mul_rat {τ : ℝ} {r : ℚ} (h : Real.cos τ = r) (a : ℕ) :
    ∃ ρ σ : ℚ, Real.sin (a * τ) = ρ * Real.sin τ ∧ Real.cos (a * τ) = σ := by
  induction a with
  | zero => exact ⟨0, 1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ρ, σ, h1, h2⟩ := ih
    have hs : Real.sin τ ^ 2 = 1 - (r : ℝ) ^ 2 := by
      rw [← h]; linarith [Real.sin_sq_add_cos_sq τ]
    refine ⟨ρ * r + σ, σ * r - ρ * (1 - r ^ 2), ?_, ?_⟩
    · push_cast
      rw [add_mul, one_mul, Real.sin_add, h1, h2, h]; ring
    · push_cast
      rw [add_mul, one_mul, Real.cos_add, h1, h2, h, ← hs]; ring

/-- Common denominators. -/
lemma common_den (ρ : ℕ → ℚ) (n : ℕ) (hρ : ∀ i < n, 0 < ρ i) :
    ∃ (d : ℕ) (N : ℕ → ℕ), 0 < d ∧ ∀ i < n, 0 < N i ∧ (ρ i : ℝ) * d = N i := by
  induction n with
  | zero => exact ⟨1, fun _ => 1, by norm_num, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨d, N, hd, hN⟩ := ih (fun i hi => hρ i (by omega))
    have hq := hρ n (by omega)
    have hnum : 0 < (ρ n).num := Rat.num_pos.mpr hq
    have hden : 0 < (ρ n).den := (ρ n).den_pos
    refine ⟨d * (ρ n).den,
      fun i => if i < n then N i * (ρ n).den else (ρ n).num.toNat * d, by positivity, ?_⟩
    intro i hi
    by_cases h : i < n
    · obtain ⟨h1, h2⟩ := hN i h
      simp only [h, if_true]
      refine ⟨by positivity, ?_⟩
      push_cast
      rw [← mul_assoc, h2]
    · have hin : i = n := by omega
      subst hin
      simp only [lt_irrefl, if_false]
      have hnat : 0 < (ρ i).num.toNat := by omega
      refine ⟨by positivity, ?_⟩
      have h3 : ((ρ i).num.toNat : ℝ) = (ρ i).num := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      have h4 : (ρ i : ℝ) * (ρ i).den = (ρ i).num := by
        exact_mod_cast Rat.mul_den_eq_num (ρ i)
      push_cast
      rw [h3, ← h4]; ring

/-- The alternating directions. -/
noncomputable def th (τ x : ℝ) (i : ℕ) : ℝ := (i / 2 : ℕ) * τ + if Even i then 0 else x

lemma th_even (τ x : ℝ) (a : ℕ) : th τ x (2 * a) = a * τ := by
  rw [th, if_pos (even_two_mul a), Nat.mul_div_cancel_left a (by norm_num), add_zero]

lemma th_odd (τ x : ℝ) (a : ℕ) : th τ x (2 * a + 1) = a * τ + x := by
  have h : ¬ Even (2 * a + 1) := by
    rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul a)
  rw [th, if_neg h, show (2 * a + 1) / 2 = a by omega]

/-- For every `m ≥ 1` there are suitable angles with `2 m` lines. -/
theorem exists_data (m : ℕ) (hm : 1 ≤ m) :
    ∃ (θ : ℕ → ℝ) (x y δ : ℝ) (N : ℕ → ℕ), Data θ (2 * m) x y δ N := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hlt : Real.pi / (m + 1) < Real.pi / m :=
    div_lt_div_of_pos_left hpi hm0 (by linarith)
  have hle : Real.pi / m ≤ Real.pi := div_le_self hpi.le hm1
  have hpos : 0 < Real.pi / (m + 1) := by positivity
  have hcos : Real.cos (Real.pi / m) < Real.cos (Real.pi / (m + 1)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le hle hlt
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hcos
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.arccos r := ⟨_, rfl⟩
  have hr3 : (-1 : ℝ) ≤ r := (Real.neg_one_le_cos _).trans hr1.le
  have hr4 : (r : ℝ) ≤ 1 := hr2.le.trans (Real.cos_le_one _)
  have hcosτ : Real.cos τ = r := by rw [hτ]; exact Real.cos_arccos hr3 hr4
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.arccos_nonneg _
  have hτπ : τ ≤ Real.pi := by rw [hτ]; exact Real.arccos_le_pi _
  have hτ1 : Real.pi / (m + 1) < τ := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi hτ0 (by linarith) (not_lt.mp h)
    rw [hcosτ] at this; linarith
  have hτ2 : τ < Real.pi / m := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hτπ (not_lt.mp h)
    rw [hcosτ] at this; linarith
  have hx : 0 < Real.pi - m * τ := by
    rw [lt_div_iff₀ hm0] at hτ2; linarith
  have hy : 0 < (m + 1) * τ - Real.pi := by
    rw [div_lt_iff₀ (by linarith)] at hτ1; linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.pi - m * τ := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y, y = (m + 1) * τ - Real.pi := ⟨_, rfl⟩
  rw [← hxdef] at hx
  rw [← hydef] at hy
  have hxy : x + y = τ := by rw [hxdef, hydef]; ring
  have hτpos : 0 < τ := hpos.trans hτ1
  have hτlt : τ < Real.pi := hτ2.trans_le hle
  have hsτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτpos hτlt
  have hE : ∀ i, Even i → th τ x (i + 1) - th τ x i = x := by
    rintro i ⟨a, rfl⟩
    rw [← two_mul, th_odd, th_even]; ring
  have hO : ∀ i, ¬ Even i → th τ x (i + 1) - th τ x i = y := by
    intro i hi
    obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hi
    rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, th_even, th_odd]
    push_cast; linarith
  have hF : Fan (th τ x) (2 * m) := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have := th_even τ x 0
      simpa using this
    · rw [th_odd, hxdef]; ring
    · intro i _
      by_cases h : Even i
      · linarith [hE i h]
      · linarith [hO i h]
  -- the sines are rational multiples of `sin τ`
  have hrat : ∀ i, ∃ ρ : ℚ, i < 2 * m → Real.sin (th τ x (i + 1)) = ρ * Real.sin τ := by
    intro i
    by_cases h : Even i
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨ρ, -, h1, -⟩ := sin_nat_mul_rat hcosτ (m - a)
      refine ⟨ρ, fun hi => ?_⟩
      have ha : a ≤ m := by omega
      rw [← h1, ← two_mul, th_odd, hxdef, Nat.cast_sub ha,
        show (a : ℝ) * τ + (Real.pi - m * τ) = Real.pi - ((m : ℝ) - a) * τ by ring,
        Real.sin_pi_sub]
    · obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp h
      obtain ⟨ρ, -, h1, -⟩ := sin_nat_mul_rat hcosτ (a + 1)
      refine ⟨ρ, fun _ => ?_⟩
      rw [← h1, show 2 * a + 1 + 1 = 2 * (a + 1) by ring, th_even]
  choose ρ hρ using hrat
  have hρpos : ∀ i < 2 * m, 0 < ρ i := by
    intro i hi
    have h1 : 0 < Real.sin (th τ x (i + 1)) := hF.sin_pos (by omega) (by omega)
    rw [hρ i hi] at h1
    have h2 : (0 : ℝ) < ρ i := pos_of_mul_pos_left h1 hsτ.le
    exact_mod_cast h2
  obtain ⟨d, N, hd, hN⟩ := common_den ρ (2 * m) hρpos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨th τ x, x, y, Real.sin τ / d, N, hF, hx, hy, by rw [hxy]; exact hτlt,
    by positivity, hE, hO, fun i hi => (hN i hi).1, fun i hi => ?_⟩
  rw [hρ i hi, ← (hN i hi).2]
  field_simp

end

/-! ### The tiling of the plane -/

section

open Set OMA.S_mo_382345

lemma disj_image {S T : Set E} (g : E ≃ᵢ E) (h : Disjoint (interior S) (interior T)) :
    Disjoint (interior (g '' S)) (interior (g '' T)) := by
  have h1 := g.toHomeomorph.image_interior S
  have h2 := g.toHomeomorph.image_interior T
  simp only [IsometryEquiv.coe_toHomeomorph] at h1 h2
  rw [← h1, ← h2]
  exact (disjoint_image_iff g.injective).mpr h

variable {θ : ℕ → ℝ} {J : ℕ} {x₀ : ℝ}

lemma qx_shift (θ : ℕ → ℝ) (x₀ : ℝ) (i : ℕ) : qx θ x₀ i = x₀ + qx θ 0 i := by
  induction i with
  | zero => change x₀ = x₀ + 0; ring
  | succ n ih => rw [qx_succ, qx_succ, ih]; ring

/-- The chain can be placed in the right half-plane. -/
lemma exists_x₀ (θ : ℕ → ℝ) (J : ℕ) : ∃ x₀ : ℝ, ∀ i ≤ J + 1, 0 < qx θ x₀ i := by
  refine ⟨1 + ∑ i ∈ Finset.range (J + 2), |qx θ 0 i|, fun i hi => ?_⟩
  rw [qx_shift]
  have h1 : |qx θ 0 i| ≤ ∑ i ∈ Finset.range (J + 2), |qx θ 0 i| :=
    Finset.single_le_sum (f := fun i => |qx θ 0 i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  linarith [neg_abs_le (qx θ 0 i)]

lemma Mf_zero (F : Fan θ J) (p : E) : Mf θ x₀ 0 p = p 1 := by
  rw [Mf, F.zero, Real.sin_zero, Real.cos_zero]
  change 1 * (p 1 - 0) - 0 * _ = p 1
  ring

lemma Mf_top (F : Fan θ J) (p : E) : Mf θ x₀ (J + 1) p = qy θ (J + 1) - p 1 := by
  rw [Mf, F.top, Real.sin_pi, Real.cos_pi]; ring

lemma Fan.height_pos (F : Fan θ J) : 0 < qy θ (J + 1) := by
  have hJ := F.two
  have h1 : 0 < mf θ 0 0 2 := by
    rw [mf_step]
    have h2 := F.mf_nonneg (x₀ := 0) (j := 0) (i := 1) (by omega) (by omega)
    have h3 : 0 < Real.sin (θ 1) / Real.sin (θ (1 + 1) - θ 1) :=
      div_pos (F.sin_pos (by omega) (by omega)) (F.sub_pos (by omega) (by omega) (by omega))
    have h4 : 0 < Real.sin (θ (1 + 1) - θ 0) := F.sub_pos (by omega) (by omega) (by omega)
    have := mul_pos h3 h4
    linarith
  have h2 := F.mf_mono_right (x₀ := 0) (j := 0) (a := 2) (b := J + 1) (by omega) (by omega) le_rfl
  have h3 : mf θ 0 0 (J + 1) = qy θ (J + 1) := by
    rw [mf, F.zero, Real.sin_zero, Real.cos_zero]
    change 1 * (qy θ (J + 1) - 0) - 0 * _ = _
    ring
  rw [h3] at h2
  linarith

lemma Fan.TT_height (F : Fan θ J) {i : ℕ} (hi : i < J) {k : ℝ} {p : E}
    (hp : p ∈ TT θ x₀ i k) : 0 ≤ p 1 ∧ p 1 ≤ qy θ (J + 1) := by
  have h1 := F.TT_ge (j := 0) hi (by omega) hp
  have h2 := F.TT_ge (j := J + 1) hi le_rfl hp
  rw [Mf_zero F, F.zero, Real.sin_zero] at h1
  rw [Mf_top F, F.top, Real.sin_pi] at h2
  constructor <;> linarith

lemma Fan.TT_right (_F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {i : ℕ} (hi : i < J) {k : ℕ}
    {p : E} (hp : p ∈ TT θ x₀ i k) : 0 ≤ p 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  change 0 ≤ qx θ x₀ i + k + s * (qx θ x₀ (i + 2) + 1 - qx θ x₀ i)
    + t * (qx θ x₀ (i + 1) + 1 - qx θ x₀ i)
  have h0 := mul_nonneg (by linarith : 0 ≤ 1 - s - t) (hx i (by omega)).le
  have h1 := mul_nonneg ht (hx (i + 1) (by omega)).le
  have h2 := mul_nonneg hs (hx (i + 2) (by omega)).le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma Fan.PP_height (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {p : E}
    (hp : p ∈ PP θ x₀ J) : 0 ≤ p 1 ∧ p 1 ≤ qy θ (J + 1) := by
  have h1 := (F.PP_sub hx hp (j := 0) (by omega)).1
  have h2 := (F.PP_sub hx hp (j := J + 1) le_rfl).1
  rw [Mf_zero F] at h1
  rw [Mf_top F] at h2
  exact ⟨h1, by linarith⟩

lemma Fan.rfx_PP (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {p : E}
    (hp : p ∈ PP θ x₀ J) : rfx p ∈ PP θ x₀ J := by
  obtain ⟨h1, h2⟩ := F.PP_height hx hp
  refine F.PP_mem hx h1 h2 (fun j _ hj2 => ?_)
  obtain ⟨h3, h4⟩ := F.PP_sub hx hp (j := j) (by omega)
  exact ⟨h4, by rw [rfx_rfx]; exact h3⟩

/-- The strip is the union of the large polygon, the triangles on its right and the mirror
images of these triangles. -/
lemma Fan.strip_cover (F : Fan θ J) (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) {p : E}
    (h0 : 0 ≤ p 1) (hH : p 1 ≤ qy θ (J + 1)) :
    p ∈ PP θ x₀ J ∨ (∃ i < J, ∃ k : ℕ, p ∈ TT θ x₀ i k) ∨
      ∃ i < J, ∃ k : ℕ, rfx p ∈ TT θ x₀ i k := by
  obtain ⟨i, hi, K, hK, hb⟩ := F.cover (x₀ := x₀) h0 hH
  obtain ⟨i', hi', K', hK', hb'⟩ := F.cover (x₀ := x₀) (p := rfx p) h0 hH
  have hcast : ∀ K : ℤ, 0 ≤ K → ((K.toNat : ℕ) : ℝ) = K := by
    intro K h; exact_mod_cast Int.toNat_of_nonneg h
  by_cases h : 0 ≤ K
  · exact Or.inr (Or.inl ⟨i, hi, K.toNat, by rw [hcast K h]; exact hK⟩)
  by_cases h' : 0 ≤ K'
  · exact Or.inr (Or.inr ⟨i', hi', K'.toNat, by rw [hcast K' h']; exact hK'⟩)
  refine Or.inl (F.PP_mem hx h0 hH (fun j hj1 hj2 => ?_))
  have hS := F.sin_nonneg (j := j) (by omega)
  have hneg : ∀ K : ℤ, ¬ 0 ≤ K → 0 ≤ -((K : ℝ) + 1) * Real.sin (θ j) := by
    intro K h
    have h1 : (K : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : K + 1 ≤ 0)
    exact mul_nonneg (by linarith) hS
  exact ⟨(hneg K h).trans (hb j hj1 hj2).le, (hneg K' h').trans (hb' j hj1 hj2).le⟩

/-- The motions placing the pieces: `z` is the number of the strip, `b` tells whether the piece
is reflected. -/
lemma exists_motions (H : ℝ) : ∃ G : ℤ → Bool → (E ≃ᵢ E), ∀ z b p,
    G z b p = pt (cond b (p 0) (-p 0)) (p 1 + z * H) := by
  have h : ∀ (z : ℤ) (b : Bool), ∃ g : E ≃ᵢ E, ∀ p,
      g p = pt (cond b (p 0) (-p 0)) (p 1 + z * H) := by
    intro z b
    obtain ⟨g, hg⟩ := exists_frame 0 (z * H) (cond b 1 (-1)) 0 0 1 (by cases b <;> norm_num)
      (by norm_num) (by ring)
    refine ⟨g, fun p => ?_⟩
    rw [hg]
    apply ext2
    · change 0 + p 0 * (cond b 1 (-1)) + p 1 * 0 = cond b (p 0) (-p 0)
      cases b
      · change 0 + p 0 * (-1) + p 1 * 0 = -p 0; ring
      · change 0 + p 0 * 1 + p 1 * 0 = p 0; ring
    · change z * H + p 0 * 0 + p 1 * 1 = p 1 + z * H; ring
  choose G hG using h
  exact ⟨G, hG⟩

/-- For a fan with common sines the large polygon and the small triangle tile the plane,
each used infinitely often. -/
theorem Data.tiles {x y δ : ℝ} {N : ℕ → ℕ} (D : Data θ J x y δ N)
    (hx : ∀ i ≤ J + 1, 0 < qx θ x₀ i) : TilesInfinitelyOften (PP θ x₀ J) (QQ x y δ) := by
  have F := D.fan
  have hJ := F.two
  obtain ⟨H, hHdef⟩ : ∃ H, H = qy θ (J + 1) := ⟨_, rfl⟩
  have hH : 0 < H := by rw [hHdef]; exact F.height_pos
  obtain ⟨G, hG⟩ := exists_motions H
  have hG1 : ∀ z b p, (G z b p) 1 = p 1 + z * H := fun z b p => by rw [hG]; rfl
  have hGt : ∀ z p, (G z true p) 0 = p 0 := fun z p => by rw [hG]; rfl
  have hGf : ∀ z p, (G z false p) 0 = -p 0 := fun z p => by rw [hG]; rfl
  -- both reflected and unreflected motions give the same copy of the symmetric polygon
  have hsym : ∀ z b, G z b '' PP θ x₀ J = G z true '' PP θ x₀ J := by
    intro z b
    cases b
    · apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨rfx p, F.rfx_PP hx hp, ?_⟩
        rw [hG, hG]; rfl
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨rfx p, F.rfx_PP hx hp, ?_⟩
        rw [hG, hG]
        apply ext2
        · change - -p 0 = p 0; ring
        · rfl
    · rfl
  -- pieces in different strips
  have hstrip : ∀ (z z' : ℤ) (b b' : Bool) (X Y : Set E), z ≠ z' →
      (∀ p ∈ X, 0 ≤ p 1 ∧ p 1 ≤ H) → (∀ p ∈ Y, 0 ≤ p 1 ∧ p 1 ≤ H) →
      Disjoint (interior (G z b '' X)) (interior (G z' b' '' Y)) := by
    have key : ∀ (z z' : ℤ) (b b' : Bool) (X Y : Set E), z < z' →
        (∀ p ∈ X, 0 ≤ p 1 ∧ p 1 ≤ H) → (∀ p ∈ Y, 0 ≤ p 1 ∧ p 1 ≤ H) →
        Disjoint (interior (G z b '' X)) (interior (G z' b' '' Y)) := by
      intro z z' b b' X Y hz hX hY
      have hz' : (z : ℝ) + 1 ≤ z' := by exact_mod_cast hz
      refine sep (fun p => p 1) (pt 0 1) ((z + 1) * H) (fun p ε => ?_) ?_ ?_
      · change p 1 + ε * 1 = p 1 + ε; ring
      · rintro _ ⟨p, hp, rfl⟩
        change (G z b p) 1 ≤ _
        rw [hG1]; linarith [(hX p hp).2]
      · rintro _ ⟨p, hp, rfl⟩
        change _ ≤ (G z' b' p) 1
        rw [hG1]
        have := mul_le_mul_of_nonneg_right hz' hH.le
        linarith [(hY p hp).1]
    intro z z' b b' X Y hz hX hY
    rcases lt_or_gt_of_ne hz with h | h
    · exact key z z' b b' X Y h hX hY
    · exact (key z' z b' b Y X h hY hX).symm
  have hPPh : ∀ p ∈ PP θ x₀ J, 0 ≤ p 1 ∧ p 1 ≤ H := fun p hp => by
    rw [hHdef]; exact F.PP_height hx hp
  have hTTh : ∀ (i : Fin J) (k : ℕ), ∀ p ∈ TT θ x₀ i k, 0 ≤ p 1 ∧ p 1 ≤ H := fun i k p hp => by
    rw [hHdef]; exact F.TT_height i.isLt hp
  have hinfF : Nonempty (Fin J) := ⟨⟨0, by omega⟩⟩
  refine assemble (κ := ℤ) (ι := ℤ × Bool × Fin J × ℕ) (fun z => G z true '' PP θ x₀ J)
    (fun w => G w.1 w.2.1 '' TT θ x₀ w.2.2.1 w.2.2.2) (fun z => ⟨G z true, rfl⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, b, i, k⟩
    exact (D.til_TT i.isLt _).image _
  · rintro ⟨z, b, i, k⟩
    refine Set.Nonempty.image _ ⟨_, 0, 0, le_rfl, le_rfl, by norm_num, rfl⟩
  · -- covering
    intro p
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊p 1 / H⌋ := ⟨_, rfl⟩
    have h1 : (z : ℝ) * H ≤ p 1 := by
      have : (z : ℝ) ≤ p 1 / H := by rw [hz]; exact Int.floor_le _
      rwa [le_div_iff₀ hH] at this
    have h2 : p 1 < (z + 1) * H := by
      have : p 1 / H < z + 1 := by rw [hz]; exact Int.lt_floor_add_one _
      rwa [div_lt_iff₀ hH] at this
    let p' : E := pt (p 0) (p 1 - z * H)
    have hp1 : G z true p' = p := by
      rw [hG]
      apply ext2
      · rfl
      · change p 1 - z * H + z * H = p 1; ring
    have hp2 : G z false (rfx p') = p := by
      rw [hG]
      apply ext2
      · change - -p 0 = p 0; ring
      · change p 1 - z * H + z * H = p 1; ring
    have h3 : 0 ≤ p' 1 := by change 0 ≤ p 1 - z * H; linarith
    have h4 : p' 1 ≤ qy θ (J + 1) := by
      rw [← hHdef]; change p 1 - z * H ≤ H; linarith
    rcases F.strip_cover hx h3 h4 with h | ⟨i, hi, k, h⟩ | ⟨i, hi, k, h⟩
    · exact Or.inl ⟨z, p', h, hp1⟩
    · exact Or.inr ⟨⟨z, true, ⟨i, hi⟩, k⟩, p', h, hp1⟩
    · exact Or.inr ⟨⟨z, false, ⟨i, hi⟩, k⟩, rfx p', h, hp2⟩
  · intro z z' hz
    exact hstrip z z' true true _ _ hz hPPh hPPh
  · rintro z ⟨z', b, i, k⟩
    by_cases hz : z = z'
    · subst hz
      change Disjoint (interior (G z true '' PP θ x₀ J)) (interior (G z b '' TT θ x₀ i k))
      rw [← hsym z b]
      apply disj_image
      refine (sep (Mf θ x₀ (i + 1)) _ 0 (Mf_shift (i + 1)) (fun p hp => ?_) (fun p hp => ?_)).symm
      · have h1 := F.TT_le i.isLt hp
        have h2 := F.sin_nonneg (j := (i : ℕ) + 1) (by have := i.isLt; omega)
        have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have := mul_nonneg h3 h2
        linarith
      · exact (F.PP_sub hx hp (j := (i : ℕ) + 1) (by have := i.isLt; omega)).1
    · exact hstrip z z' true b _ _ hz hPPh (hTTh i k)
  · rintro ⟨z, b, i, k⟩ ⟨z', b', i', k'⟩ hne
    change Disjoint (interior (G z b '' TT θ x₀ i k)) (interior (G z' b' '' TT θ x₀ i' k'))
    by_cases hz : z = z'
    · subst hz
      -- pieces on different sides of the axis
      have hside : ∀ (i i' : Fin J) (k k' : ℕ), Disjoint
          (interior (G z false '' TT θ x₀ i k)) (interior (G z true '' TT θ x₀ i' k')) := by
        intro i i' k k'
        refine sep (fun p => p 0) (pt 1 0) 0 (fun p ε => ?_) ?_ ?_
        · change p 0 + ε * 1 = p 0 + ε; ring
        · rintro _ ⟨p, hp, rfl⟩
          change (G z false p) 0 ≤ 0
          rw [hGf]; linarith [F.TT_right hx i.isLt hp]
        · rintro _ ⟨p, hp, rfl⟩
          change 0 ≤ (G z true p) 0
          rw [hGt]; exact F.TT_right hx i'.isLt hp
      have hsame : ∀ b : Bool, ((i, k) ≠ (i', k')) → Disjoint
          (interior (G z b '' TT θ x₀ i k)) (interior (G z b '' TT θ x₀ i' k')) := by
        intro b h
        apply disj_image
        have := F.TT_disjoint (x₀ := x₀) (k := (k : ℤ)) (k' := (k' : ℤ)) i.isLt i'.isLt
          (fun h' => h (by
            rw [Prod.mk.injEq] at h' ⊢
            exact ⟨Fin.ext h'.1, by exact_mod_cast h'.2⟩))
        simpa using this
      cases b <;> cases b'
      · exact hsame false (fun h => hne (by rw [Prod.mk.injEq] at h; rw [h.1, h.2]))
      · exact hside i i' k k'
      · exact (hside i' i k' k).symm
      · exact hsame true (fun h => hne (by rw [Prod.mk.injEq] at h; rw [h.1, h.2]))
    · exact hstrip z z' b b' _ _ hz (hTTh i k) (hTTh i' k')

/-- The construction: for every `m ≥ 1` a convex `4 m`-gon and a triangle that tile the plane
with infinitely many copies of each. -/
theorem construction : Construction := by
  intro m hm
  obtain ⟨θ, x, y, δ, N, D⟩ := exists_data m hm
  obtain ⟨x₀, hx⟩ := exists_x₀ θ (2 * m)
  refine ⟨PP θ x₀ (2 * m), QQ x y δ, ?_, D.QQ_poly, D.tiles hx⟩
  have := D.fan.PP_poly hx
  rwa [show 2 * (2 * m) = 4 * m by ring] at this

end

end OMAmo382345

/-- There is no bound on the number of sides: for every `N` a convex polygon with more than `N`
sides and a triangle tile the plane, with infinitely many copies of each. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382345.main) :=
  OMAmo382345.disproof_of OMAmo382345.construction
