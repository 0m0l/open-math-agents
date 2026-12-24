import OMAStatements.S_mo_392596

-- Problem: Cutting convex polygons into triangles of same diameter
-- Upstream: formal-conjectures statements/mo-392596.lean:0 (declaration OMA.S_mo_392596.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO392596Proof

open Set
open OMA.S_mo_392596

/-- Signed twice-area determinant of three points in `Plane`. -/
def det2 (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma range_fin3 (v : Fin 3 → Plane) :
    Set.range v = {v 0, v 1, v 2} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma triangle_eq (a b c : Plane) :
    triangle ![a, b, c] = convexHull ℝ ({a, b, c} : Set Plane) := by
  rw [triangle, range_fin3]
  rfl

lemma diam_triangle (a b c : Plane) :
    Metric.diam (triangle ![a, b, c]) = max (dist a b) (max (dist a c) (dist b c)) := by
  rw [triangle_eq, convexHull_diam, Metric.diam_triple, max_assoc]

lemma max_mul_of_nonneg {x y r : ℝ} (hr : 0 ≤ r) :
    max (x * r) (y * r) = max x y * r := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hr)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hr)]

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma affineIndependent_fin3_iff (v : Fin 3 → Plane) :
    AffineIndependent ℝ v ↔ det2 (v 0) (v 1) (v 2) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  let u : Plane := v 1 - v 0
  let w : Plane := v 2 - v 0
  have hd : det2 (v 0) (v 1) (v 2) = u 0 * w 1 - u 1 * w 0 := rfl
  rw [hd]
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  constructor
  · intro hli hdet
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hu0 : u 0 ≠ 0
    · specialize hli (fun i => if i.1 = 1 then -w 0 else u 0)
      have hsum : (∑ i : {x : Fin 3 // x ≠ 0},
          (if i.1 = 1 then -w 0 else u 0) • (v i.1 -ᵥ v 0)) = 0 := by
        rw [huniv, Finset.sum_pair (by decide)]
        apply plane_ext <;>
        · change (-w 0) * u _ + u 0 * w _ = 0
          nlinarith
      have h2 := hli hsum ⟨2, by decide⟩
      norm_num at h2
      exact hu0 h2
    · have hu0' : u 0 = 0 := not_ne_iff.mp hu0
      by_cases hu1 : u 1 ≠ 0
      · specialize hli (fun i => if i.1 = 1 then -w 1 else u 1)
        have hsum : (∑ i : {x : Fin 3 // x ≠ 0},
            (if i.1 = 1 then -w 1 else u 1) • (v i.1 -ᵥ v 0)) = 0 := by
          rw [huniv, Finset.sum_pair (by decide)]
          apply plane_ext <;>
          · change (-w 1) * u _ + u 1 * w _ = 0
            nlinarith
        have h2 := hli hsum ⟨2, by decide⟩
        norm_num at h2
        exact hu1 h2
      · have hu1' : u 1 = 0 := not_ne_iff.mp hu1
        specialize hli (fun i => if i.1 = 1 then (1 : ℝ) else 0)
        have hsum : (∑ i : {x : Fin 3 // x ≠ 0},
            (if i.1 = 1 then (1 : ℝ) else 0) • (v i.1 -ᵥ v 0)) = 0 := by
          rw [huniv, Finset.sum_pair (by decide)]
          apply plane_ext
          · change (1 : ℝ) * u 0 + 0 * w 0 = 0; linarith
          · change (1 : ℝ) * u 1 + 0 * w 1 = 0; linarith
        have h1 := hli hsum ⟨1, by decide⟩
        norm_num at h1
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hg0 : g ⟨1, by decide⟩ * u 0 + g ⟨2, by decide⟩ * w 0 = 0 :=
      congr_arg (fun x : Plane => x 0) hg
    have hg1 : g ⟨1, by decide⟩ * u 1 + g ⟨2, by decide⟩ * w 1 = 0 :=
      congr_arg (fun x : Plane => x 1) hg
    have hmul1 : g ⟨1, by decide⟩ * (u 0 * w 1 - u 1 * w 0) = 0 := by
      calc g ⟨1, by decide⟩ * (u 0 * w 1 - u 1 * w 0)
          = (g ⟨1, by decide⟩ * u 0 + g ⟨2, by decide⟩ * w 0) * w 1 -
              (g ⟨1, by decide⟩ * u 1 + g ⟨2, by decide⟩ * w 1) * w 0 := by ring
        _ = 0 := by rw [hg0, hg1]; ring
    have hmul2 : g ⟨2, by decide⟩ * (u 0 * w 1 - u 1 * w 0) = 0 := by
      calc g ⟨2, by decide⟩ * (u 0 * w 1 - u 1 * w 0)
          = u 0 * (g ⟨1, by decide⟩ * u 1 + g ⟨2, by decide⟩ * w 1) -
              u 1 * (g ⟨1, by decide⟩ * u 0 + g ⟨2, by decide⟩ * w 0) := by ring
        _ = 0 := by rw [hg0, hg1]; ring
    rcases i with ⟨i, hi⟩
    fin_cases i
    · contradiction
    · exact (mul_eq_zero.mp hmul1).resolve_right hdet
    · exact (mul_eq_zero.mp hmul2).resolve_right hdet

/-- Separating linear functional (`L x ≤ c` vs `c ≤ L x`) forces disjoint open interiors of convex hulls. -/
lemma disjoint_interior_convexHull_of_linear_sep
    (L : Plane →ₗ[ℝ] ℝ) (c : ℝ) {A B : Set Plane}
    (hL : ∃ v : Plane, 0 < L v)
    (hA : ∀ a ∈ A, L a ≤ c) (hB : ∀ b ∈ B, c ≤ L b) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  have hA' : convexHull ℝ A ⊆ {x : Plane | L x ≤ c} :=
    convexHull_min hA ((convex_Iic c).linear_preimage L)
  have hB' : convexHull ℝ B ⊆ {x : Plane | c ≤ L x} :=
    convexHull_min hB ((convex_Ici c).linear_preimage L)
  rw [Set.disjoint_left]
  intro x hxA hxB
  rcases hL with ⟨v, hv⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxA hxB
  rcases hxA with ⟨r₁, hr₁, hball₁⟩
  rcases hxB with ⟨r₂, hr₂, hball₂⟩
  let t : ℝ := min r₁ r₂ / (2 * (‖v‖ + 1))
  have ht_pos : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
  have hnorm_lt : ‖t • v‖ < min r₁ r₂ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    calc t * ‖v‖ = min r₁ r₂ * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
      _ < min r₁ r₂ * 1 := by
        apply mul_lt_mul_of_pos_left _ (lt_min hr₁ hr₂)
        rw [div_lt_one (by positivity)]
        exact h1
      _ = min r₁ r₂ := mul_one _
  have hmem₁ : x + t • v ∈ convexHull ℝ A := by
    apply hball₁
    rw [Metric.mem_ball, dist_self_add_left]
    exact lt_of_lt_of_le hnorm_lt (min_le_left _ _)
  have hmem₂ : x - t • v ∈ convexHull ℝ B := by
    apply hball₂
    rw [Metric.mem_ball, sub_eq_add_neg, dist_self_add_left, norm_neg]
    exact lt_of_lt_of_le hnorm_lt (min_le_right _ _)
  have hle₁ : L (x + t • v) ≤ c := hA' hmem₁
  have hle₂ : c ≤ L (x - t • v) := hB' hmem₂
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hle₁ hle₂
  nlinarith

/-- A finite dissection of `S` into nondegenerate triangles satisfying `P`. -/
structure Dissection (S : Set Plane) (P : (Fin 3 → Plane) → Prop) where
  count : ℕ
  pos : 0 < count
  vertices : Fin count → Fin 3 → Plane
  indep : ∀ i, AffineIndependent ℝ (vertices i)
  prop : ∀ i, P (vertices i)
  cover : (⋃ i, triangle (vertices i)) = S
  disjoint : Pairwise (fun i j => Disjoint (interior (triangle (vertices i)))
    (interior (triangle (vertices j))))

/-- Any finite nonempty index type with valid triangles gives a `Dissection`. -/
noncomputable def Dissection.ofFintype {ι : Type} [Fintype ι] [Nonempty ι]
    {S : Set Plane} {P : (Fin 3 → Plane) → Prop}
    (V : ι → Fin 3 → Plane)
    (hindep : ∀ i, AffineIndependent ℝ (V i))
    (hprop : ∀ i, P (V i))
    (hcover : (⋃ i, triangle (V i)) = S)
    (hdisj : Pairwise (fun i j => Disjoint (interior (triangle (V i)))
      (interior (triangle (V j))))) : Dissection S P := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine
    { count := Fintype.card ι
      pos := Fintype.card_pos
      vertices := fun k => V (e.symm k)
      indep := fun k => hindep (e.symm k)
      prop := fun k => hprop (e.symm k)
      cover := ?_
      disjoint := ?_ }
  · rw [← hcover]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨e.symm k, hk⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩
  · intro j k hjk
    exact hdisj (e.symm.injective.ne hjk)

/-- Monotonicity of the property in a `Dissection`. -/
def Dissection.mono {S : Set Plane} {P Q : (Fin 3 → Plane) → Prop}
    (D : Dissection S P) (hPQ : ∀ v, AffineIndependent ℝ v → P v → Q v) :
    Dissection S Q where
  count := D.count
  pos := D.pos
  vertices := D.vertices
  indep := D.indep
  prop := fun i => hPQ _ (D.indep i) (D.prop i)
  cover := D.cover
  disjoint := D.disjoint

/-- Refining each triangle of a `Dissection` into a sub-`Dissection` yields a combined `Dissection`. -/
noncomputable def Dissection.bind {S : Set Plane} {P Q : (Fin 3 → Plane) → Prop}
    (D : Dissection S P)
    (E : ∀ i : Fin D.count, Dissection (triangle (D.vertices i)) Q) :
    Dissection S Q := by
  classical
  haveI : Nonempty (Σ i : Fin D.count, Fin (E i).count) :=
    ⟨⟨⟨0, D.pos⟩, ⟨0, (E ⟨0, D.pos⟩).pos⟩⟩⟩
  refine Dissection.ofFintype (ι := Σ i : Fin D.count, Fin (E i).count)
    (fun p => (E p.1).vertices p.2)
    (fun p => (E p.1).indep p.2)
    (fun p => (E p.1).prop p.2)
    ?_ ?_
  · rw [Set.iUnion_sigma]
    simp_rw [fun i => (E i).cover]
    exact D.cover
  · intro p q hpq
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨i, j₁⟩
      rcases q with ⟨i₂, j₂⟩
      dsimp at h1
      subst h1
      have hj : j₁ ≠ j₂ := fun h => hpq (congrArg (Sigma.mk i) h)
      exact (E i).disjoint hj
    · have hsub_p : triangle ((E p.1).vertices p.2) ⊆ triangle (D.vertices p.1) :=
        (Set.subset_iUnion (fun k => triangle ((E p.1).vertices k)) p.2).trans (E p.1).cover.subset
      have hsub_q : triangle ((E q.1).vertices q.2) ⊆ triangle (D.vertices q.1) :=
        (Set.subset_iUnion (fun k => triangle ((E q.1).vertices k)) q.2).trans (E q.1).cover.subset
      exact (D.disjoint h1).mono (interior_mono hsub_p) (interior_mono hsub_q)

/-- Linear projection `x ↦ α * x 0 + β * x 1`. -/
def linForm (α β : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun x := α * x 0 + β * x 1
  map_add' x y := by dsimp; ring
  map_smul' r x := by dsimp; ring

@[simp] lemma linForm_apply (α β : ℝ) (x : Plane) :
    linForm α β x = α * x 0 + β * x 1 := rfl

/-- Nonnegative convex combination of 3 points lies in `triangle ![a, b, c]`. -/
lemma mem_triangle_of_bary {a b c : Plane} {w₀ w₁ w₂ : ℝ}
    (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • a + w₁ • b + w₂ • c ∈ triangle ![a, b, c] := by
  have hconv : Convex ℝ (triangle ![a, b, c]) := convex_convexHull ℝ _
  have ha : a ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨0, rfl⟩
  have hb : b ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨1, rfl⟩
  have hc : c ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨2, rfl⟩
  by_cases h12 : w₁ + w₂ = 0
  · have hw1 : w₁ = 0 := by linarith
    have hw2 : w₂ = 0 := by linarith
    have hw0 : w₀ = 1 := by linarith
    simpa [hw0, hw1, hw2] using ha
  · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    have hq : (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c ∈ triangle ![a, b, c] :=
      hconv hb hc (div_nonneg h1 h12_pos.le) (div_nonneg h2 h12_pos.le)
        (by rw [← add_div, div_self h12_pos.ne'])
    have hp : w₀ • a + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c) ∈
        triangle ![a, b, c] :=
      hconv ha hq h0 h12_pos.le (by linarith)
    have hEq : w₀ • a + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c) =
        w₀ • a + w₁ • b + w₂ • c := by
      apply plane_ext <;>
      · dsimp
        field_simp [h12_pos.ne']
        ring
    rwa [← hEq]

/-- Exact barycentric membership characterization for a nondegenerate triangle. -/
lemma mem_triangle_iff_bary {a b c x : Plane} (hdet : det2 a b c ≠ 0) :
    x ∈ triangle ![a, b, c] ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
        x = a + s • (b - a) + t • (c - a) := by
  constructor
  · intro hx
    let s : ℝ := det2 a x c / det2 a b c
    let t : ℝ := det2 a b x / det2 a b c
    have hx_eq : x = a + s • (b - a) + t • (c - a) := by
      apply plane_ext
      · change x 0 = a 0 + (det2 a x c / det2 a b c) * (b 0 - a 0) +
            (det2 a b x / det2 a b c) * (c 0 - a 0)
        field_simp [hdet]
        dsimp [det2]; ring
      · change x 1 = a 1 + (det2 a x c / det2 a b c) * (b 1 - a 1) +
            (det2 a b x / det2 a b c) * (c 1 - a 1)
        field_simp [hdet]
        dsimp [det2]; ring
    let L₁ : Plane →ₗ[ℝ] ℝ :=
      linForm ((c 1 - a 1) / det2 a b c) (-(c 0 - a 0) / det2 a b c)
    let L₂ : Plane →ₗ[ℝ] ℝ :=
      linForm (-(b 1 - a 1) / det2 a b c) ((b 0 - a 0) / det2 a b c)
    have hL₁ : ∀ y : Plane, L₁ y - L₁ a = det2 a y c / det2 a b c := by
      intro y; dsimp [L₁, det2]; ring
    have hL₂ : ∀ y : Plane, L₂ y - L₂ a = det2 a b y / det2 a b c := by
      intro y; dsimp [L₂, det2]; ring
    have hs_mem : triangle ![a, b, c] ⊆ {y : Plane | L₁ a ≤ L₁ y} := by
      rw [triangle_eq]
      apply convexHull_min _ ((convex_Ici (L₁ a)).linear_preimage L₁)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change L₁ a ≤ L₁ y
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have : L₁ b - L₁ a = 1 := by rw [hL₁, div_self hdet]
        linarith
      · rw [hy]; have : L₁ c - L₁ a = 0 := by rw [hL₁]; dsimp [det2]; ring
        linarith
    have ht_mem : triangle ![a, b, c] ⊆ {y : Plane | L₂ a ≤ L₂ y} := by
      rw [triangle_eq]
      apply convexHull_min _ ((convex_Ici (L₂ a)).linear_preimage L₂)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change L₂ a ≤ L₂ y
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have : L₂ b - L₂ a = 0 := by rw [hL₂]; dsimp [det2]; ring
        linarith
      · rw [hy]; have : L₂ c - L₂ a = 1 := by rw [hL₂, div_self hdet]
        linarith
    have hst_mem : triangle ![a, b, c] ⊆ {y : Plane | (L₁ + L₂) y ≤ L₁ a + L₂ a + 1} := by
      rw [triangle_eq]
      apply convexHull_min _ ((convex_Iic (L₁ a + L₂ a + 1)).linear_preimage (L₁ + L₂))
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change L₁ y + L₂ y ≤ L₁ a + L₂ a + 1
      rcases hy with hy | hy | hy <;> rw [hy]
      · linarith
      · have h1 : L₁ b - L₁ a = 1 := by rw [hL₁, div_self hdet]
        have h2 : L₂ b - L₂ a = 0 := by rw [hL₂]; dsimp [det2]; ring
        linarith
      · have h1 : L₁ c - L₁ a = 0 := by rw [hL₁]; dsimp [det2]; ring
        have h2 : L₂ c - L₂ a = 1 := by rw [hL₂, div_self hdet]
        linarith
    have hs0 : 0 ≤ s := by
      have hle : L₁ a ≤ L₁ x := hs_mem hx
      have h := hL₁ x; dsimp [s]; linarith
    have ht0 : 0 ≤ t := by
      have hle : L₂ a ≤ L₂ x := ht_mem hx
      have h := hL₂ x; dsimp [t]; linarith
    have hst1 : s + t ≤ 1 := by
      have hle : L₁ x + L₂ x ≤ L₁ a + L₂ a + 1 := hst_mem hx
      have h1 := hL₁ x; have h2 := hL₂ x
      dsimp [s, t]; linarith
    exact ⟨s, t, hs0, ht0, hst1, hx_eq⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have hEq : a + s • (b - a) + t • (c - a) = (1 - s - t) • a + s • b + t • c := by
      apply plane_ext <;> · dsimp; ring
    rw [hEq]
    exact mem_triangle_of_bary (by linarith) hs ht (by ring)

/-- Splitting side `bc` of a nondegenerate triangle `abc` at `(1 - t) • b + t • c` for `0 < t < 1`
gives a 2-triangle dissection into `![a, b, q]` and `![a, q, c]`. -/
lemma split_side {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : Plane := (1 - t) • b + t • c
    AffineIndependent ℝ ![a, b, q] ∧
    AffineIndependent ℝ ![a, q, c] ∧
    triangle ![a, b, q] ∪ triangle ![a, q, c] = triangle ![a, b, c] ∧
    Disjoint (interior (triangle ![a, b, q])) (interior (triangle ![a, q, c])) := by
  intro q
  have hdet : det2 a b c ≠ 0 := (affineIndependent_fin3_iff ![a, b, c]).mp hind
  have hdet1 : det2 a b q = t * det2 a b c := by
    dsimp [q, det2]; ring
  have hdet2 : det2 a q c = (1 - t) * det2 a b c := by
    dsimp [q, det2]; ring
  have hind1 : AffineIndependent ℝ ![a, b, q] := by
    rw [affineIndependent_fin3_iff]
    dsimp
    rw [hdet1]
    exact mul_ne_zero ht0.ne' hdet
  have hind2 : AffineIndependent ℝ ![a, q, c] := by
    rw [affineIndependent_fin3_iff]
    dsimp
    rw [hdet2]
    exact mul_ne_zero (sub_ne_zero.mpr ht1.ne') hdet
  have ha_mem : a ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨0, rfl⟩
  have hb_mem : b ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨1, rfl⟩
  have hc_mem : c ∈ triangle ![a, b, c] := subset_convexHull ℝ _ ⟨2, rfl⟩
  have hq_mem : q ∈ triangle ![a, b, c] := by
    have := mem_triangle_of_bary (a := a) (b := b) (c := c)
      (w₀ := 0) (w₁ := 1 - t) (w₂ := t) (by norm_num) (by linarith) ht0.le (by ring)
    simpa [q] using this
  refine ⟨hind1, hind2, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · apply Set.union_subset
      · rw [triangle_eq]
        apply convexHull_min _ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact ha_mem
        · exact hb_mem
        · exact hq_mem
      · rw [triangle_eq]
        apply convexHull_min _ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact ha_mem
        · exact hq_mem
        · exact hc_mem
    · intro x hx
      rcases (mem_triangle_iff_bary hdet).mp hx with ⟨u, v, hu, hv, huv, rfl⟩
      by_cases hline : v ≤ t * (u + v)
      · left
        have hw₂ : 0 ≤ v / t := div_nonneg hv ht0.le
        have hw₁ : 0 ≤ u + v - v / t := by
          rw [sub_nonneg, div_le_iff₀ ht0]
          linarith
        have hw₀ : 0 ≤ 1 - u - v := by linarith
        have hEq : a + u • (b - a) + v • (c - a) =
            (1 - u - v) • a + (u + v - v / t) • b + (v / t) • q := by
          apply plane_ext <;>
          · dsimp [q]
            field_simp [ht0.ne']
            ring
        rw [hEq]
        exact mem_triangle_of_bary hw₀ hw₁ hw₂ (by ring)
      · right
        have hline' : t * (u + v) < v := not_le.mp hline
        have h1t : 0 < 1 - t := by linarith
        have hw₁ : 0 ≤ u / (1 - t) := div_nonneg hu h1t.le
        have hw₂ : 0 ≤ u + v - u / (1 - t) := by
          rw [sub_nonneg, div_le_iff₀ h1t]
          nlinarith
        have hw₀ : 0 ≤ 1 - u - v := by linarith
        have hEq : a + u • (b - a) + v • (c - a) =
            (1 - u - v) • a + (u / (1 - t)) • q + (u + v - u / (1 - t)) • c := by
          apply plane_ext <;>
          · dsimp [q]
            field_simp [h1t.ne']
            ring
        rw [hEq]
        exact mem_triangle_of_bary hw₀ hw₁ hw₂ (by ring)
  · rw [triangle_eq, triangle_eq]
    let α : ℝ := -(det2 a b c) * (q 1 - a 1)
    let β : ℝ := (det2 a b c) * (q 0 - a 0)
    let L : Plane →ₗ[ℝ] ℝ := linForm α β
    have hL_diff : ∀ y : Plane, L y - L a = det2 a b c * det2 a q y := by
      intro y; dsimp [L, α, β, det2]; ring
    have hqb : det2 a q b = -det2 a b q := by dsimp [det2]; ring
    have hqq : det2 a q q = 0 := by dsimp [det2]; ring
    have hL_pos : ∃ v : Plane, 0 < L v := by
      refine ⟨c - b, ?_⟩
      have hcb : L c - L b = (det2 a b c) ^ 2 := by
        have hc := hL_diff c
        have hb := hL_diff b
        rw [hqb, hdet1] at hb
        rw [hdet2] at hc
        nlinarith
      rw [map_sub, hcb]
      exact sq_pos_of_ne_zero hdet
    refine disjoint_interior_convexHull_of_linear_sep L (L a) hL_pos ?_ ?_
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have hb := hL_diff b
        rw [hqb, hdet1] at hb
        nlinarith [sq_nonneg (det2 a b c)]
      · rw [hy]; have hq := hL_diff q
        rw [hqq, mul_zero] at hq
        linarith
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have hq := hL_diff q
        rw [hqq, mul_zero] at hq
        linarith
      · rw [hy]; have hc := hL_diff c
        rw [hdet2] at hc
        nlinarith [sq_nonneg (det2 a b c)]

abbrev UpIdx (N : ℕ) := {p : Fin N × Fin N // p.1.1 + p.2.1 < N}
abbrev DnIdx (N : ℕ) := {p : Fin N × Fin N // p.1.1 + p.2.1 + 1 < N}
abbrev GridIdx (N : ℕ) := UpIdx N ⊕ DnIdx N

noncomputable def gridPt (a b c : Plane) (N i j : ℕ) : Plane :=
  a + ((i : ℝ) / (N : ℝ)) • (b - a) + ((j : ℝ) / (N : ℝ)) • (c - a)

noncomputable def gridTri (a b c : Plane) (N : ℕ) : GridIdx N → Fin 3 → Plane
  | Sum.inl ⟨(i, j), _⟩ =>
      ![gridPt a b c N i.1 j.1, gridPt a b c N (i.1 + 1) j.1, gridPt a b c N i.1 (j.1 + 1)]
  | Sum.inr ⟨(i, j), _⟩ =>
      ![gridPt a b c N (i.1 + 1) (j.1 + 1), gridPt a b c N i.1 (j.1 + 1), gridPt a b c N (i.1 + 1) j.1]

def gridCellI {N : ℕ} : GridIdx N → ℕ
  | Sum.inl ⟨(i, _), _⟩ => i.1
  | Sum.inr ⟨(i, _), _⟩ => i.1

def gridCellJ {N : ℕ} : GridIdx N → ℕ
  | Sum.inl ⟨(_, j), _⟩ => j.1
  | Sum.inr ⟨(_, j), _⟩ => j.1

/-- Homothetic `N × N` grid subdivision of any nondegenerate triangle `v` into `N^2`
nondegenerate triangles of diameter `Metric.diam (triangle v) / N`. -/
noncomputable def grid_subdivide (v : Fin 3 → Plane) (hind : AffineIndependent ℝ v)
    (N : ℕ) (hN : 0 < N) :
    Dissection (triangle v) (fun w => Metric.diam (triangle w) = Metric.diam (triangle v) / (N : ℝ)) := by
  let a := v 0
  let b := v 1
  let c := v 2
  have hv_eq : v = ![a, b, c] := by
    ext k; fin_cases k <;> rfl
  rw [hv_eq] at hind ⊢
  have hdet : det2 a b c ≠ 0 := (affineIndependent_fin3_iff ![a, b, c]).mp hind
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNR_ne : (N : ℝ) ≠ 0 := hNR.ne'
  haveI : Nonempty (GridIdx N) :=
    ⟨Sum.inl ⟨(⟨0, hN⟩, ⟨0, hN⟩), by dsimp; omega⟩⟩
  let B₁ : Plane →ₗ[ℝ] ℝ :=
    linForm ((N : ℝ) * (c 1 - a 1) / det2 a b c) (-(N : ℝ) * (c 0 - a 0) / det2 a b c)
  let B₂ : Plane →ₗ[ℝ] ℝ :=
    linForm (-(N : ℝ) * (b 1 - a 1) / det2 a b c) ((N : ℝ) * (b 0 - a 0) / det2 a b c)
  have hB₁_pt : ∀ i j : ℕ, B₁ (gridPt a b c N i j) = B₁ a + (i : ℝ) := by
    intro i j
    have hdiff : B₁ (gridPt a b c N i j) - B₁ a = (i : ℝ) := by
      dsimp [B₁, gridPt]
      field_simp [hdet, hNR_ne]
      dsimp [det2]; ring
    linarith
  have hB₂_pt : ∀ i j : ℕ, B₂ (gridPt a b c N i j) = B₂ a + (j : ℝ) := by
    intro i j
    have hdiff : B₂ (gridPt a b c N i j) - B₂ a = (j : ℝ) := by
      dsimp [B₂, gridPt]
      field_simp [hdet, hNR_ne]
      dsimp [det2]; ring
    linarith
  have hb_grid : gridPt a b c N N 0 = b := by
    apply plane_ext <;> · dsimp [gridPt]; field_simp [hNR_ne]; ring
  have hc_grid : gridPt a b c N 0 N = c := by
    apply plane_ext <;> · dsimp [gridPt]; field_simp [hNR_ne]; ring
  have hB₁_pos : ∃ w : Plane, 0 < B₁ w := by
    refine ⟨b - a, ?_⟩
    have := hB₁_pt N 0
    rw [hb_grid] at this
    rw [map_sub]; linarith
  have hB₂_pos : ∃ w : Plane, 0 < B₂ w := by
    refine ⟨c - a, ?_⟩
    have := hB₂_pt 0 N
    rw [hc_grid] at this
    rw [map_sub]; linarith
  have hB₁₂_pos : ∃ w : Plane, 0 < (B₁ + B₂) w := by
    refine ⟨b - a, ?_⟩
    have hb1 : B₁ (b - a) = (N : ℝ) := by
      have := hB₁_pt N 0; rw [hb_grid] at this; rw [map_sub]; linarith
    have hb2 : B₂ (b - a) = 0 := by
      have := hB₂_pt N 0; rw [hb_grid] at this; rw [map_sub]; simp at this; linarith
    change 0 < B₁ (b - a) + B₂ (b - a)
    linarith
  refine Dissection.ofFintype (gridTri a b c N) ?_ ?_ ?_ ?_
  · intro idx
    rw [affineIndependent_fin3_iff]
    rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
    · dsimp [gridTri]
      have hd : det2 (gridPt a b c N i.1 j.1) (gridPt a b c N (i.1 + 1) j.1)
          (gridPt a b c N i.1 (j.1 + 1)) = det2 a b c / (N : ℝ) ^ 2 := by
        dsimp [det2, gridPt]
        push_cast; field_simp [hNR_ne]; ring
      rw [hd]
      exact div_ne_zero hdet (pow_ne_zero 2 hNR_ne)
    · dsimp [gridTri]
      have hd : det2 (gridPt a b c N (i.1 + 1) (j.1 + 1)) (gridPt a b c N i.1 (j.1 + 1))
          (gridPt a b c N (i.1 + 1) j.1) = det2 a b c / (N : ℝ) ^ 2 := by
        dsimp [det2, gridPt]
        push_cast; field_simp [hNR_ne]; ring
      rw [hd]
      exact div_ne_zero hdet (pow_ne_zero 2 hNR_ne)
  · intro idx
    have hmax_div : max (dist a b / (N : ℝ)) (max (dist a c / (N : ℝ)) (dist b c / (N : ℝ))) =
        max (dist a b) (max (dist a c) (dist b c)) / (N : ℝ) := by
      have hinv : 0 ≤ ((N : ℝ))⁻¹ := inv_nonneg.mpr hNR.le
      simp only [div_eq_mul_inv]
      rw [max_mul_of_nonneg hinv, max_mul_of_nonneg hinv]
    rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
    · dsimp [gridTri]
      rw [diam_triangle, diam_triangle, ← hmax_div]
      have hd1 : dist (gridPt a b c N i.1 j.1) (gridPt a b c N (i.1 + 1) j.1) = dist a b / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N i.1 j.1 - gridPt a b c N (i.1 + 1) j.1 =
            (-(1 / (N : ℝ))) • (b - a) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        ring
      have hd2 : dist (gridPt a b c N i.1 j.1) (gridPt a b c N i.1 (j.1 + 1)) = dist a c / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N i.1 j.1 - gridPt a b c N i.1 (j.1 + 1) =
            (-(1 / (N : ℝ))) • (c - a) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        ring
      have hd3 : dist (gridPt a b c N (i.1 + 1) j.1) (gridPt a b c N i.1 (j.1 + 1)) = dist b c / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N (i.1 + 1) j.1 - gridPt a b c N i.1 (j.1 + 1) =
            (1 / (N : ℝ)) • (b - c) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      rw [hd1, hd2, hd3]
    · dsimp [gridTri]
      rw [diam_triangle, diam_triangle, ← hmax_div]
      have hd1 : dist (gridPt a b c N (i.1 + 1) (j.1 + 1)) (gridPt a b c N i.1 (j.1 + 1)) = dist a b / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N (i.1 + 1) (j.1 + 1) - gridPt a b c N i.1 (j.1 + 1) =
            (1 / (N : ℝ)) • (b - a) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        ring
      have hd2 : dist (gridPt a b c N (i.1 + 1) (j.1 + 1)) (gridPt a b c N (i.1 + 1) j.1) = dist a c / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N (i.1 + 1) (j.1 + 1) - gridPt a b c N (i.1 + 1) j.1 =
            (1 / (N : ℝ)) • (c - a) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        ring
      have hd3 : dist (gridPt a b c N i.1 (j.1 + 1)) (gridPt a b c N (i.1 + 1) j.1) = dist b c / (N : ℝ) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : gridPt a b c N i.1 (j.1 + 1) - gridPt a b c N (i.1 + 1) j.1 =
            (-(1 / (N : ℝ))) • (b - c) := by
          apply plane_ext <;> · dsimp [gridPt]; push_cast; field_simp [hNR_ne]; ring
        rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        ring
      rw [hd1, hd2, hd3]
  · apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro idx
      have hpt_mem : ∀ i j : ℕ, i + j ≤ N → gridPt a b c N i j ∈ triangle ![a, b, c] := by
        intro i j hij
        rw [mem_triangle_iff_bary hdet]
        refine ⟨(i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ), by positivity, by positivity, ?_, rfl⟩
        rw [← add_div, div_le_one hNR]
        exact_mod_cast hij
      rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
      · dsimp only at hij
        dsimp [gridTri]; rw [triangle_eq]
        apply convexHull_min _ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact hpt_mem i.1 j.1 (by omega)
        · exact hpt_mem (i.1 + 1) j.1 (by omega)
        · exact hpt_mem i.1 (j.1 + 1) (by omega)
      · dsimp only at hij
        dsimp [gridTri]; rw [triangle_eq]
        apply convexHull_min _ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact hpt_mem (i.1 + 1) (j.1 + 1) (by omega)
        · exact hpt_mem i.1 (j.1 + 1) (by omega)
        · exact hpt_mem (i.1 + 1) j.1 (by omega)
    · intro x hx
      rcases (mem_triangle_iff_bary hdet).mp hx with ⟨s, t, hs, ht, hst, rfl⟩
      let u : ℝ := (N : ℝ) * s
      let w : ℝ := (N : ℝ) * t
      have hu : 0 ≤ u := mul_nonneg hNR.le hs
      have hw : 0 ≤ w := mul_nonneg hNR.le ht
      have huw : u + w ≤ (N : ℝ) := by dsimp [u, w]; nlinarith
      have hs_eq : s = u / (N : ℝ) := by dsimp [u]; field_simp [hNR_ne]
      have ht_eq : t = w / (N : ℝ) := by dsimp [w]; field_simp [hNR_ne]
      rw [Set.mem_iUnion]
      by_cases huN : u = (N : ℝ)
      · have hw0 : w = 0 := by linarith
        refine ⟨Sum.inl ⟨(⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨0, hN⟩), by dsimp; omega⟩, ?_⟩
        dsimp [gridTri]
        have hEq : a + s • (b - a) + t • (c - a) =
            (0 : ℝ) • gridPt a b c N (N - 1) 0 + (1 : ℝ) • gridPt a b c N (N - 1 + 1) 0 +
              (0 : ℝ) • gridPt a b c N (N - 1) 1 := by
          have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
          rw [hN1, hs_eq, ht_eq, huN, hw0]
          apply plane_ext <;> · dsimp [gridPt]; field_simp [hNR_ne]; ring
        rw [hEq]
        exact mem_triangle_of_bary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases hwN : w = (N : ℝ)
        · have hu0 : u = 0 := by linarith
          refine ⟨Sum.inl ⟨(⟨0, hN⟩, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩), by dsimp; omega⟩, ?_⟩
          dsimp [gridTri]
          have hEq : a + s • (b - a) + t • (c - a) =
              (0 : ℝ) • gridPt a b c N 0 (N - 1) + (0 : ℝ) • gridPt a b c N 1 (N - 1) +
                (1 : ℝ) • gridPt a b c N 0 (N - 1 + 1) := by
            have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
            rw [hN1, hs_eq, ht_eq, hu0, hwN]
            apply plane_ext <;> · dsimp [gridPt]; field_simp [hNR_ne]; ring
          rw [hEq]
          exact mem_triangle_of_bary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have hu_lt : u < (N : ℝ) := lt_of_le_of_ne (by linarith) huN
          have hw_lt : w < (N : ℝ) := lt_of_le_of_ne (by linarith) hwN
          let i : ℕ := ⌊u⌋₊
          let j : ℕ := ⌊w⌋₊
          have hiN : i < N := (Nat.floor_lt hu).mpr hu_lt
          have hjN : j < N := (Nat.floor_lt hw).mpr hw_lt
          have hi_le : (i : ℝ) ≤ u := Nat.floor_le hu
          have hj_le : (j : ℝ) ≤ w := Nat.floor_le hw
          have hi_lt : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
          have hj_lt : w < (j : ℝ) + 1 := Nat.lt_floor_add_one w
          have hij_le : i + j ≤ N := by
            have : ((i + j : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
            exact_mod_cast this
          by_cases hijN : i + j = N
          · have hu_eq : u = (i : ℝ) := by
              have : (i : ℝ) + (j : ℝ) = (N : ℝ) := by exact_mod_cast hijN
              linarith
            have hw_eq : w = (j : ℝ) := by
              have : (i : ℝ) + (j : ℝ) = (N : ℝ) := by exact_mod_cast hijN
              linarith
            have hi1 : 1 ≤ i := by omega
            have hj1 : 1 ≤ j := by omega
            refine ⟨Sum.inr ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩), by dsimp; omega⟩, ?_⟩
            dsimp [gridTri]
            have hEq : a + s • (b - a) + t • (c - a) =
                (1 : ℝ) • gridPt a b c N (i - 1 + 1) (j - 1 + 1) +
                  (0 : ℝ) • gridPt a b c N (i - 1) (j - 1 + 1) +
                  (0 : ℝ) • gridPt a b c N (i - 1 + 1) (j - 1) := by
              rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1, hs_eq, ht_eq, hu_eq, hw_eq]
              apply plane_ext <;> · dsimp [gridPt]; field_simp [hNR_ne]; ring
            rw [hEq]
            exact mem_triangle_of_bary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have hij_lt : i + j < N := lt_of_le_of_ne hij_le hijN
            let α : ℝ := u - (i : ℝ)
            let β : ℝ := w - (j : ℝ)
            by_cases hαβ : α + β ≤ 1
            · refine ⟨Sum.inl ⟨(⟨i, hiN⟩, ⟨j, hjN⟩), by dsimp; exact hij_lt⟩, ?_⟩
              dsimp [gridTri]
              have hEq : a + s • (b - a) + t • (c - a) =
                  (1 - α - β) • gridPt a b c N i j +
                    α • gridPt a b c N (i + 1) j +
                    β • gridPt a b c N i (j + 1) := by
                rw [hs_eq, ht_eq]
                apply plane_ext <;> · dsimp [gridPt, α, β]; push_cast; field_simp [hNR_ne]; ring
              rw [hEq]
              exact mem_triangle_of_bary (by linarith) (by dsimp [α]; linarith)
                (by dsimp [β]; linarith) (by ring)
            · have hαβ' : 1 < α + β := not_le.mp hαβ
              have hij1_lt : i + j + 1 < N := by
                have : ((i + j + 1 : ℕ) : ℝ) < (N : ℝ) := by
                  push_cast; dsimp [α, β] at hαβ'; linarith
                exact_mod_cast this
              refine ⟨Sum.inr ⟨(⟨i, hiN⟩, ⟨j, hjN⟩), by dsimp; exact hij1_lt⟩, ?_⟩
              dsimp [gridTri]
              have hEq : a + s • (b - a) + t • (c - a) =
                  (α + β - 1) • gridPt a b c N (i + 1) (j + 1) +
                    (1 - α) • gridPt a b c N i (j + 1) +
                    (1 - β) • gridPt a b c N (i + 1) j := by
                rw [hs_eq, ht_eq]
                apply plane_ext <;> · dsimp [gridPt, α, β]; push_cast; field_simp [hNR_ne]; ring
              rw [hEq]
              exact mem_triangle_of_bary (by linarith) (by dsimp [α]; linarith)
                (by dsimp [β]; linarith) (by ring)
  · intro idx₁ idx₂ hne
    have hI_bounds : ∀ idx : GridIdx N, ∀ y ∈ Set.range (gridTri a b c N idx),
        B₁ a + (gridCellI idx : ℝ) ≤ B₁ y ∧ B₁ y ≤ B₁ a + (gridCellI idx : ℝ) + 1 := by
      intro idx y hy
      rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ <;>
      · rw [range_fin3] at hy
        dsimp [gridTri, gridCellI] at hy ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy | hy | hy <;>
        · rw [hy, hB₁_pt]; push_cast; constructor <;> linarith
    have hJ_bounds : ∀ idx : GridIdx N, ∀ y ∈ Set.range (gridTri a b c N idx),
        B₂ a + (gridCellJ idx : ℝ) ≤ B₂ y ∧ B₂ y ≤ B₂ a + (gridCellJ idx : ℝ) + 1 := by
      intro idx y hy
      rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ <;>
      · rw [range_fin3] at hy
        dsimp [gridTri, gridCellJ] at hy ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy | hy | hy <;>
        · rw [hy, hB₂_pt]; push_cast; constructor <;> linarith
    by_cases hI : gridCellI idx₁ ≠ gridCellI idx₂
    · rcases lt_or_gt_of_ne hI with hlt | hgt
      · have hle : (gridCellI idx₁ : ℝ) + 1 ≤ (gridCellI idx₂ : ℝ) := by exact_mod_cast hlt
        exact disjoint_interior_convexHull_of_linear_sep B₁ (B₁ a + (gridCellI idx₂ : ℝ)) hB₁_pos
          (fun y hy => by linarith [(hI_bounds idx₁ y hy).2])
          (fun y hy => (hI_bounds idx₂ y hy).1)
      · have hle : (gridCellI idx₂ : ℝ) + 1 ≤ (gridCellI idx₁ : ℝ) := by exact_mod_cast hgt
        exact (disjoint_interior_convexHull_of_linear_sep B₁ (B₁ a + (gridCellI idx₁ : ℝ)) hB₁_pos
          (fun y hy => by linarith [(hI_bounds idx₂ y hy).2])
          (fun y hy => (hI_bounds idx₁ y hy).1)).symm
    · have hI' : gridCellI idx₁ = gridCellI idx₂ := not_ne_iff.mp hI
      by_cases hJ : gridCellJ idx₁ ≠ gridCellJ idx₂
      · rcases lt_or_gt_of_ne hJ with hlt | hgt
        · have hle : (gridCellJ idx₁ : ℝ) + 1 ≤ (gridCellJ idx₂ : ℝ) := by exact_mod_cast hlt
          exact disjoint_interior_convexHull_of_linear_sep B₂ (B₂ a + (gridCellJ idx₂ : ℝ)) hB₂_pos
            (fun y hy => by linarith [(hJ_bounds idx₁ y hy).2])
            (fun y hy => (hJ_bounds idx₂ y hy).1)
        · have hle : (gridCellJ idx₂ : ℝ) + 1 ≤ (gridCellJ idx₁ : ℝ) := by exact_mod_cast hgt
          exact (disjoint_interior_convexHull_of_linear_sep B₂ (B₂ a + (gridCellJ idx₁ : ℝ)) hB₂_pos
            (fun y hy => by linarith [(hJ_bounds idx₂ y hy).2])
            (fun y hy => (hJ_bounds idx₁ y hy).1)).symm
      · have hJ' : gridCellJ idx₁ = gridCellJ idx₂ := not_ne_iff.mp hJ
        rcases idx₁ with ⟨⟨i₁, j₁⟩, hij₁⟩ | ⟨⟨i₁, j₁⟩, hij₁⟩ <;>
        rcases idx₂ with ⟨⟨i₂, j₂⟩, hij₂⟩ | ⟨⟨i₂, j₂⟩, hij₂⟩
        · dsimp [gridCellI, gridCellJ] at hI' hJ'
          exact False.elim (hne (congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext hI') (Fin.ext hJ')))))
        · dsimp [gridCellI, gridCellJ] at hI' hJ'
          refine disjoint_interior_convexHull_of_linear_sep (B₁ + B₂)
            (B₁ a + B₂ a + (i₁.1 : ℝ) + (j₁.1 : ℝ) + 1) hB₁₂_pos ?_ ?_
          · intro y hy
            rw [range_fin3] at hy; dsimp [gridTri] at hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            change B₁ y + B₂ y ≤ _
            rcases hy with hy | hy | hy <;>
            · rw [hy, hB₁_pt, hB₂_pt]; push_cast; linarith
          · intro y hy
            rw [range_fin3] at hy; dsimp [gridTri] at hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            change _ ≤ B₁ y + B₂ y
            have hiR : (i₂.1 : ℝ) = (i₁.1 : ℝ) := by exact_mod_cast hI'.symm
            have hjR : (j₂.1 : ℝ) = (j₁.1 : ℝ) := by exact_mod_cast hJ'.symm
            rcases hy with hy | hy | hy <;>
            · rw [hy, hB₁_pt, hB₂_pt]; push_cast; linarith
        · dsimp [gridCellI, gridCellJ] at hI' hJ'
          refine (disjoint_interior_convexHull_of_linear_sep (B₁ + B₂)
            (B₁ a + B₂ a + (i₁.1 : ℝ) + (j₁.1 : ℝ) + 1) hB₁₂_pos ?_ ?_).symm
          · intro y hy
            rw [range_fin3] at hy; dsimp [gridTri] at hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            change B₁ y + B₂ y ≤ _
            have hiR : (i₂.1 : ℝ) = (i₁.1 : ℝ) := by exact_mod_cast hI'.symm
            have hjR : (j₂.1 : ℝ) = (j₁.1 : ℝ) := by exact_mod_cast hJ'.symm
            rcases hy with hy | hy | hy <;>
            · rw [hy, hB₁_pt, hB₂_pt]; push_cast; linarith
          · intro y hy
            rw [range_fin3] at hy; dsimp [gridTri] at hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            change _ ≤ B₁ y + B₂ y
            rcases hy with hy | hy | hy <;>
            · rw [hy, hB₁_pt, hB₂_pt]; push_cast; linarith
        · dsimp [gridCellI, gridCellJ] at hI' hJ'
          exact False.elim (hne (congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext hI') (Fin.ext hJ')))))

def dot2 (u w : Plane) : ℝ :=
  u 0 * w 0 + u 1 * w 1

def normSq2 (u : Plane) : ℝ :=
  dot2 u u

lemma normSq2_pos_of_ne {a b : Plane} (hab : a ≠ b) : 0 < normSq2 (a - b) := by
  dsimp [normSq2, dot2]
  by_contra hle
  have h0 : a 0 - b 0 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
  have h1 : a 1 - b 1 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
  apply hab
  ext i; fin_cases i <;> [exact sub_eq_zero.mp h0; exact sub_eq_zero.mp h1]

lemma dist_sq_plane (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma eq_of_sq_eq_of_nonneg {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  nlinarith

lemma le_of_sq_le_of_nonneg {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  simpa only [sq] using mul_self_le_mul_self hx h

lemma sq_lt_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x ^ 2 < y ^ 2 := by
  simpa only [sq] using mul_self_lt_mul_self hx h

def Dissection.congrSet {S S' : Set Plane} {P : (Fin 3 → Plane) → Prop}
    (D : Dissection S P) (h : S = S') : Dissection S' P where
  count := D.count
  pos := D.pos
  vertices := D.vertices
  indep := D.indep
  prop := D.prop
  cover := D.cover.trans h
  disjoint := D.disjoint

noncomputable def Dissection.ofOne {v : Fin 3 → Plane} {P : (Fin 3 → Plane) → Prop}
    (hind : AffineIndependent ℝ v) (hP : P v) : Dissection (triangle v) P :=
  Dissection.ofFintype (ι := Fin 1) (fun _ => v) (fun _ => hind) (fun _ => hP)
    (by ext x; simp) (fun i j hij => False.elim (hij (Subsingleton.elim i j)))

noncomputable def Dissection.ofTwo {S : Set Plane} {v₁ v₂ : Fin 3 → Plane}
    {P : (Fin 3 → Plane) → Prop}
    (h1 : AffineIndependent ℝ v₁) (h2 : AffineIndependent ℝ v₂)
    (hP1 : P v₁) (hP2 : P v₂)
    (hcov : triangle v₁ ∪ triangle v₂ = S)
    (hdisj : Disjoint (interior (triangle v₁)) (interior (triangle v₂))) :
    Dissection S P := by
  refine Dissection.ofFintype (ι := Fin 2) ![v₁, v₂] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · rw [← hcov]; ext x; simp [Fin.exists_fin_two]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hdisj
    · exact hdisj.symm
    · contradiction

lemma Dissection.bind_nonempty {S : Set Plane} {P Q : (Fin 3 → Plane) → Prop}
    (hD : Nonempty (Dissection S P))
    (hE : ∀ v, AffineIndependent ℝ v → P v → Nonempty (Dissection (triangle v) Q)) :
    Nonempty (Dissection S Q) := by
  rcases hD with ⟨D⟩
  exact ⟨D.bind (fun i => (hE (D.vertices i) (D.indep i) (D.prop i)).some)⟩

lemma det2_nonneg_of_hull {corners : Finset Plane} {p q : Plane}
    (hsupp : ∀ r ∈ corners, 0 ≤ det2 p q r) :
    ∀ x ∈ convexHull ℝ (corners : Set Plane), 0 ≤ det2 p q x := by
  let L : Plane →ₗ[ℝ] ℝ := linForm (-(q 1 - p 1)) (q 0 - p 0)
  have hL : ∀ y : Plane, L y - L p = det2 p q y := by intro y; dsimp [L, det2]; ring
  have hsub : convexHull ℝ (corners : Set Plane) ⊆ {y : Plane | L p ≤ L y} := by
    apply convexHull_min _ ((convex_Ici (L p)).linear_preimage L)
    intro r hr
    change L p ≤ L r
    have := hsupp r hr
    linarith [hL r]
  intro x hx
  have hle : L p ≤ L x := hsub hx
  linarith [hL x]

lemma det2_pos_of_interior {corners : Finset Plane} {p q o : Plane}
    (hpq : p ≠ q) (hsupp : ∀ r ∈ corners, 0 ≤ det2 p q r)
    (ho : o ∈ interior (convexHull ℝ (corners : Set Plane))) :
    0 < det2 p q o := by
  have hall := det2_nonneg_of_hull hsupp
  let v : Plane := !₂[-(q 1 - p 1), q 0 - p 0]
  have hv_pos : 0 < normSq2 (q - p) := normSq2_pos_of_ne hpq.symm
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
  rcases ho with ⟨r₀, hr₀, hball⟩
  let t : ℝ := r₀ / (2 * (‖v‖ + 1))
  have ht_pos : 0 < t := div_pos hr₀ (by positivity)
  have hmem : o - t • v ∈ convexHull ℝ (corners : Set Plane) := by
    apply hball
    rw [Metric.mem_ball, sub_eq_add_neg, dist_self_add_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have h1 : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    calc t * ‖v‖ = r₀ * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
      _ < r₀ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr h1) hr₀
      _ = r₀ := mul_one _
  have hge : 0 ≤ det2 p q (o - t • v) := hall _ hmem
  have hcalc : det2 p q (o - t • v) = det2 p q o - t * normSq2 (q - p) := by
    dsimp [det2, normSq2, dot2, v]; ring
  rw [hcalc] at hge
  nlinarith

lemma exists_corners_both_sides {corners : Finset Plane} {o x : Plane}
    (ho : o ∈ interior (convexHull ℝ (corners : Set Plane))) (hxo : x ≠ o) :
    (∃ q ∈ corners, 0 < det2 o x q) ∧ (∃ p ∈ corners, det2 o x p < 0) := by
  constructor
  · by_contra hno
    have hno' : ∀ q ∈ corners, det2 o x q ≤ 0 := fun q hq => not_lt.mp fun h => hno ⟨q, hq, h⟩
    have hsupp : ∀ r ∈ corners, 0 ≤ det2 x o r := by
      intro r hr
      have := hno' r hr
      have hskew : det2 x o r = -det2 o x r := by dsimp [det2]; ring
      linarith
    have hpos := det2_pos_of_interior hxo hsupp ho
    have hzero : det2 x o o = 0 := by dsimp [det2]; ring
    linarith
  · by_contra hno
    have hno' : ∀ p ∈ corners, 0 ≤ det2 o x p := fun p hp => not_lt.mp fun h => hno ⟨p, hp, h⟩
    have hpos := det2_pos_of_interior hxo.symm hno' ho
    have hzero : det2 o x o = 0 := by dsimp [det2]; ring
    linarith

def IsSuppEdge (corners : Finset Plane) (p q : Plane) : Prop :=
  p ∈ corners ∧ q ∈ corners ∧ p ≠ q ∧ ∀ r ∈ corners, 0 ≤ det2 p q r

def IsElemEdge (corners : Finset Plane) (p q : Plane) : Prop :=
  IsSuppEdge corners p q ∧
    ∀ r ∈ corners, det2 p q r = 0 →
      dot2 (r - p) (q - p) ≤ 0 ∨ normSq2 (q - p) ≤ dot2 (r - p) (q - p)

open Classical in
noncomputable def elemEdges (corners : Finset Plane) : Finset (Plane × Plane) :=
  (corners ×ˢ corners).filter (fun e => IsElemEdge corners e.1 e.2)

lemma eq_line_param_of_det2_eq_zero {p q r : Plane} (hpq : p ≠ q) (hdet : det2 p q r = 0) :
    r = p + (dot2 (r - p) (q - p) / normSq2 (q - p)) • (q - p) := by
  have hns : normSq2 (q - p) ≠ 0 := (normSq2_pos_of_ne hpq.symm).ne'
  apply plane_ext
  · change r 0 = p 0 + (dot2 (r - p) (q - p) / normSq2 (q - p)) * (q 0 - p 0)
    field_simp [hns]
    have hid : r 0 * normSq2 (q - p) -
        (p 0 * normSq2 (q - p) + dot2 (r - p) (q - p) * (q 0 - p 0)) =
        -(q 1 - p 1) * det2 p q r := by
      dsimp [normSq2, dot2, det2]; ring
    linarith [show -(q 1 - p 1) * det2 p q r = 0 by rw [hdet, mul_zero]]
  · change r 1 = p 1 + (dot2 (r - p) (q - p) / normSq2 (q - p)) * (q 1 - p 1)
    field_simp [hns]
    have hid : r 1 * normSq2 (q - p) -
        (p 1 * normSq2 (q - p) + dot2 (r - p) (q - p) * (q 1 - p 1)) =
        (q 0 - p 0) * det2 p q r := by
      dsimp [normSq2, dot2, det2]; ring
    linarith [show (q 0 - p 0) * det2 p q r = 0 by rw [hdet, mul_zero]]

lemma supp_triangle_subset_elemEdges {corners : Finset Plane} {o : Plane}
    (ho : o ∈ interior (convexHull ℝ (corners : Set Plane))) :
    ∀ n : ℕ, ∀ p q : Plane, IsSuppEdge corners p q →
      (by classical exact (corners.filter (fun r => det2 p q r = 0 ∧
          0 ≤ dot2 (r - p) (q - p) ∧ dot2 (r - p) (q - p) ≤ normSq2 (q - p))).card) ≤ n →
      triangle ![o, p, q] ⊆ ⋃ e ∈ elemEdges corners, triangle ![o, e.1, e.2] := by
  classical
  intro n
  induction n with
  | zero =>
    intro p q hsupp hcard
    have hp_in : p ∈ corners.filter (fun r => det2 p q r = 0 ∧
        0 ≤ dot2 (r - p) (q - p) ∧ dot2 (r - p) (q - p) ≤ normSq2 (q - p)) := by
      rw [Finset.mem_filter]
      refine ⟨hsupp.1, by dsimp [det2]; ring, by dsimp [dot2]; norm_num, ?_⟩
      dsimp [dot2]; linarith [normSq2_pos_of_ne hsupp.2.2.1.symm]
    have : 0 < (corners.filter _).card := Finset.card_pos.mpr ⟨p, hp_in⟩
    omega
  | succ n ih =>
    intro p q hsupp hcard
    by_cases helem : IsElemEdge corners p q
    · intro x hx
      rw [Set.mem_iUnion₂]
      refine ⟨(p, q), ?_, hx⟩
      rw [elemEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hsupp.1, hsupp.2.1⟩, helem⟩
    · unfold IsElemEdge at helem
      have hex : ∃ m ∈ corners, det2 p q m = 0 ∧
          0 < dot2 (m - p) (q - p) ∧ dot2 (m - p) (q - p) < normSq2 (q - p) := by
        by_contra hno
        apply helem
        refine ⟨hsupp, ?_⟩
        intro r hr hdet0
        by_contra hmid
        have h1 : 0 < dot2 (r - p) (q - p) := not_le.mp fun h => hmid (Or.inl h)
        have h2 : dot2 (r - p) (q - p) < normSq2 (q - p) := not_le.mp fun h => hmid (Or.inr h)
        exact hno ⟨r, hr, hdet0, h1, h2⟩
      rcases hex with ⟨m, hm_in, hdet_m, hdot_pos, hdot_lt⟩
      have hns_pos : 0 < normSq2 (q - p) := normSq2_pos_of_ne hsupp.2.2.1.symm
      let t : ℝ := dot2 (m - p) (q - p) / normSq2 (q - p)
      have ht0 : 0 < t := div_pos hdot_pos hns_pos
      have ht1 : t < 1 := (div_lt_one hns_pos).mpr hdot_lt
      have h1t : 0 < 1 - t := by linarith
      have hm_eq : m = (1 - t) • p + t • q := by
        have h1 := eq_line_param_of_det2_eq_zero hsupp.2.2.1 hdet_m
        rw [h1]; apply plane_ext <;> · dsimp [t]; ring
      have hpm_ne : p ≠ m := by
        intro hEq; rw [← hEq] at hdot_pos; dsimp [dot2] at hdot_pos; linarith
      have hmq_ne : m ≠ q := by
        intro hEq; rw [hEq] at hdot_lt; dsimp [normSq2] at hdot_lt; linarith
      have hsupp1 : IsSuppEdge corners p m := by
        refine ⟨hsupp.1, hm_in, hpm_ne, ?_⟩
        intro r hr
        have : det2 p m r = t * det2 p q r := by rw [hm_eq]; dsimp [det2]; ring
        rw [this]; exact mul_nonneg ht0.le (hsupp.2.2.2 r hr)
      have hsupp2 : IsSuppEdge corners m q := by
        refine ⟨hm_in, hsupp.2.1, hmq_ne, ?_⟩
        intro r hr
        have : det2 m q r = (1 - t) * det2 p q r := by rw [hm_eq]; dsimp [det2]; ring
        rw [this]; exact mul_nonneg h1t.le (hsupp.2.2.2 r hr)
      let S_pq := corners.filter (fun r => det2 p q r = 0 ∧
        0 ≤ dot2 (r - p) (q - p) ∧ dot2 (r - p) (q - p) ≤ normSq2 (q - p))
      change S_pq.card ≤ n + 1 at hcard
      let S_pm := corners.filter (fun r => det2 p m r = 0 ∧
        0 ≤ dot2 (r - p) (m - p) ∧ dot2 (r - p) (m - p) ≤ normSq2 (m - p))
      let S_mq := corners.filter (fun r => det2 m q r = 0 ∧
        0 ≤ dot2 (r - m) (q - m) ∧ dot2 (r - m) (q - m) ≤ normSq2 (q - m))
      have hcard1 : S_pm.card ≤ n := by
        have hss : S_pm ⊂ S_pq := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨q, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨hsupp.2.1, by dsimp [det2]; ring, hns_pos.le, le_rfl⟩
            · intro hq_in
              rcases (Finset.mem_filter.mp hq_in).2.2 with ⟨_, hle_qm⟩
              rw [hm_eq] at hle_qm
              have h1 : normSq2 ((1 - t) • p + t • q - p) = t ^ 2 * normSq2 (q - p) := by
                dsimp [normSq2, dot2]; ring
              have h2 : dot2 (q - p) ((1 - t) • p + t • q - p) = t * normSq2 (q - p) := by
                dsimp [normSq2, dot2]; ring
              rw [h1, h2] at hle_qm
              have hpos3 : 0 < t * (1 - t) * normSq2 (q - p) :=
                mul_pos (mul_pos ht0 h1t) hns_pos
              linarith [show t * normSq2 (q - p) - t ^ 2 * normSq2 (q - p) =
                t * (1 - t) * normSq2 (q - p) by ring]
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            rcases hr with ⟨hr_c, hdet_r, h0_r, h1_r⟩
            have hdet_pq : det2 p q r = 0 := by
              have : det2 p m r = t * det2 p q r := by rw [hm_eq]; dsimp [det2]; ring
              rw [this] at hdet_r
              exact (mul_eq_zero.mp hdet_r).resolve_left ht0.ne'
            have hdot_pm : dot2 (r - p) (m - p) = t * dot2 (r - p) (q - p) := by
              rw [hm_eq]; dsimp [dot2]; ring
            have hns_pm : normSq2 (m - p) = t * (t * normSq2 (q - p)) := by
              rw [hm_eq]; dsimp [normSq2, dot2]; ring
            rw [hdot_pm] at h0_r h1_r
            rw [hns_pm] at h1_r
            have hle1 : dot2 (r - p) (q - p) ≤ t * normSq2 (q - p) :=
              le_of_mul_le_mul_left h1_r ht0
            refine ⟨hr_c, hdet_pq, nonneg_of_mul_nonneg_right h0_r ht0, ?_⟩
            nlinarith [mul_le_mul_of_nonneg_right ht1.le hns_pos.le]
        have hlt := Finset.card_lt_card hss
        omega
      have hcard2 : S_mq.card ≤ n := by
        have hss : S_mq ⊂ S_pq := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨p, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨hsupp.1, by dsimp [det2]; ring, by dsimp [dot2]; norm_num,
                by dsimp [dot2]; linarith⟩
            · intro hp_in
              rcases (Finset.mem_filter.mp hp_in).2.2 with ⟨hge_pm, _⟩
              rw [hm_eq] at hge_pm
              have h2 : dot2 (p - ((1 - t) • p + t • q)) (q - ((1 - t) • p + t • q)) =
                  -(t * (1 - t) * normSq2 (q - p)) := by
                dsimp [normSq2, dot2]; ring
              rw [h2] at hge_pm
              have hpos3 : 0 < t * (1 - t) * normSq2 (q - p) :=
                mul_pos (mul_pos ht0 h1t) hns_pos
              linarith
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            rcases hr with ⟨hr_c, hdet_r, h0_r, h1_r⟩
            have hdet_pq : det2 p q r = 0 := by
              have : det2 m q r = (1 - t) * det2 p q r := by rw [hm_eq]; dsimp [det2]; ring
              rw [this] at hdet_r
              exact (mul_eq_zero.mp hdet_r).resolve_left h1t.ne'
            have hdot_mq : dot2 (r - m) (q - m) =
                (1 - t) * (dot2 (r - p) (q - p) - t * normSq2 (q - p)) := by
              rw [hm_eq]; dsimp [normSq2, dot2]; ring
            have hns_mq : normSq2 (q - m) = (1 - t) * ((1 - t) * normSq2 (q - p)) := by
              rw [hm_eq]; dsimp [normSq2, dot2]; ring
            rw [hdot_mq] at h0_r h1_r
            rw [hns_mq] at h1_r
            have hge_t : 0 ≤ dot2 (r - p) (q - p) - t * normSq2 (q - p) :=
              nonneg_of_mul_nonneg_right h0_r h1t
            have hle_t : dot2 (r - p) (q - p) - t * normSq2 (q - p) ≤
                (1 - t) * normSq2 (q - p) :=
              le_of_mul_le_mul_left h1_r h1t
            refine ⟨hr_c, hdet_pq, by nlinarith, by linarith⟩
        have hlt := Finset.card_lt_card hss
        omega
      have hdet_opq : det2 o p q ≠ 0 := by
        have hpos := det2_pos_of_interior hsupp.2.2.1 hsupp.2.2.2 ho
        have : det2 o p q = det2 p q o := by dsimp [det2]; ring
        linarith
      intro x hx
      rcases (mem_triangle_iff_bary hdet_opq).mp hx with ⟨u, v, hu, hv, huv, rfl⟩
      by_cases hline : v ≤ t * (u + v)
      · apply ih p m hsupp1 hcard1
        have hw₂ : 0 ≤ v / t := div_nonneg hv ht0.le
        have hw₁ : 0 ≤ u + v - v / t := by rw [sub_nonneg, div_le_iff₀ ht0]; linarith
        have hw₀ : 0 ≤ 1 - u - v := by linarith
        have hEq : o + u • (p - o) + v • (q - o) =
            (1 - u - v) • o + (u + v - v / t) • p + (v / t) • m := by
          rw [hm_eq]; apply plane_ext <;> · dsimp; field_simp [ht0.ne']; ring
        rw [hEq]
        exact mem_triangle_of_bary hw₀ hw₁ hw₂ (by ring)
      · apply ih m q hsupp2 hcard2
        have hline' : t * (u + v) < v := not_le.mp hline
        have hw₁ : 0 ≤ u / (1 - t) := div_nonneg hu h1t.le
        have hw₂ : 0 ≤ u + v - u / (1 - t) := by rw [sub_nonneg, div_le_iff₀ h1t]; nlinarith
        have hw₀ : 0 ≤ 1 - u - v := by linarith
        have hEq : o + u • (p - o) + v • (q - o) =
            (1 - u - v) • o + (u / (1 - t)) • m + (u + v - u / (1 - t)) • q := by
          rw [hm_eq]; apply plane_ext <;> · dsimp; field_simp [h1t.ne']; ring
        rw [hEq]
        exact mem_triangle_of_bary hw₀ hw₁ hw₂ (by ring)

lemma exists_suppEdge_containing {corners : Finset Plane} {o x : Plane}
    (ho : o ∈ interior (convexHull ℝ (corners : Set Plane)))
    (hx : x ∈ convexHull ℝ (corners : Set Plane)) (hxo : x ≠ o) :
    ∃ p q : Plane, IsSuppEdge corners p q ∧ x ∈ triangle ![o, p, q] := by
  classical
  let v : Plane := x - o
  have hv_pos : 0 < normSq2 v := normSq2_pos_of_ne hxo
  let X : Plane → ℝ := fun w => dot2 (w - o) v
  let Y : Plane → ℝ := fun w => det2 o x w
  have hortho : ∀ p q : Plane, normSq2 v * det2 o p q = X p * Y q - Y p * X q := by
    intro p q; dsimp [X, Y, v, normSq2, dot2, det2]; ring
  have hortho3 : ∀ p q r : Plane,
      normSq2 v * det2 p q r =
        (X q - X p) * (Y r - Y p) - (Y q - Y p) * (X r - X p) := by
    intro p q r; dsimp [X, Y, v, normSq2, dot2, det2]; ring
  let Cross : Finset (Plane × Plane) :=
    (corners ×ˢ corners).filter (fun e => Y e.1 ≤ 0 ∧ 0 < Y e.2 ∧ 0 < X e.1 * Y e.2 - Y e.1 * X e.2)
  have hCross_ne : Cross.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rcases exists_corners_both_sides ho hxo with ⟨⟨q₀, hq₀_in, hYq₀⟩, _⟩
    let PosY : Finset Plane := corners.filter (fun q => 0 < Y q)
    have hPosY_ne : PosY.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_in, hYq₀⟩⟩
    obtain ⟨q₁, hq₁_mem, hq₁_max⟩ := PosY.exists_max_image (fun q => X q / Y q) hPosY_ne
    have hq₁_in : q₁ ∈ corners := (Finset.mem_filter.mp hq₁_mem).1
    have hYq₁ : 0 < Y q₁ := (Finset.mem_filter.mp hq₁_mem).2
    let lam : ℝ := X q₁ / Y q₁
    have hnot_cross : ∀ p ∈ corners, ∀ q ∈ corners,
        Y p ≤ 0 → 0 < Y q → X p * Y q - Y p * X q ≤ 0 := by
      intro p hp q hq hYp hYq
      by_contra hgt
      have hgt' : 0 < X p * Y q - Y p * X q := not_le.mp hgt
      have hmem : (p, q) ∈ Cross :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hYp, hYq, hgt'⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    let L : Plane →ₗ[ℝ] ℝ :=
      linForm (v 0 + lam * v 1) (v 1 - lam * v 0)
    have hL : ∀ w : Plane, L w - L o = X w - lam * Y w := by
      intro w; dsimp [L, X, Y, v, dot2, det2]; ring
    have hcorners_le : ∀ r ∈ (corners : Set Plane), L r ≤ L o := by
      intro r hr
      suffices h : X r - lam * Y r ≤ 0 by linarith [hL r]
      by_cases hYr_pos : 0 < Y r
      · have hle := hq₁_max r (Finset.mem_filter.mpr ⟨hr, hYr_pos⟩)
        change X r / Y r ≤ lam at hle
        have := (div_le_iff₀ hYr_pos).mp hle
        linarith
      · have hYr_le : Y r ≤ 0 := not_lt.mp hYr_pos
        have hcross := hnot_cross r hr q₁ hq₁_in hYr_le hYq₁
        have hlam : lam * Y q₁ = X q₁ := div_mul_cancel₀ (X q₁) hYq₁.ne'
        have hmul : (X r - lam * Y r) * Y q₁ ≤ 0 := by
          calc (X r - lam * Y r) * Y q₁ = X r * Y q₁ - Y r * (lam * Y q₁) := by ring
            _ = X r * Y q₁ - Y r * X q₁ := by rw [hlam]
            _ ≤ 0 := hcross
        exact nonpos_of_mul_nonpos_left hmul hYq₁
    have hP_le : convexHull ℝ (corners : Set Plane) ⊆ {w : Plane | L w ≤ L o} :=
      convexHull_min hcorners_le ((convex_Iic (L o)).linear_preimage L)
    have hx_le : L x ≤ L o := hP_le hx
    have hXx : X x = normSq2 v := by dsimp [X, v, normSq2]
    have hYx : Y x = 0 := by dsimp [Y, det2]; ring
    have := hL x
    rw [hXx, hYx] at this
    linarith
  let Sfn : Plane × Plane → ℝ := fun e => (X e.1 * Y e.2 - Y e.1 * X e.2) / (Y e.2 - Y e.1)
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := Cross.exists_max_image Sfn hCross_ne
  let Sstar : ℝ := Sfn e₀
  have he₀_f := Finset.mem_filter.mp he₀_mem
  have hSstar_pos : 0 < Sstar := by
    dsimp [Sstar, Sfn]
    exact div_pos he₀_f.2.2.2 (by linarith [he₀_f.2.1, he₀_f.2.2.1])
  let TopCross : Finset (Plane × Plane) := Cross.filter (fun e => Sfn e = Sstar)
  have hTop_ne : TopCross.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀_mem, rfl⟩⟩
  obtain ⟨e₁, he₁_top, he₁_slope⟩ :=
    TopCross.exists_max_image (fun e => (X e.2 - Sstar) / Y e.2) hTop_ne
  let p := e₁.1
  let q := e₁.2
  have he₁_cross : (p, q) ∈ Cross := (Finset.mem_filter.mp he₁_top).1
  have hS_pq : Sfn (p, q) = Sstar := (Finset.mem_filter.mp he₁_top).2
  rcases Finset.mem_filter.mp he₁_cross with ⟨hpq_prod, hYp, hYq, hXY_pos⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hp_in, hq_in⟩
  have hpq_ne : p ≠ q := by
    intro hEq; rw [hEq] at hYp; linarith
  have hYdiff_pos : 0 < Y q - Y p := by linarith
  have hS_rel : Sstar * (Y q - Y p) = X p * Y q - Y p * X q := by
    rw [← hS_pq]; dsimp [Sfn]; exact div_mul_cancel₀ _ hYdiff_pos.ne'
  have hYp_rel : Y q * (X p - Sstar) = Y p * (X q - Sstar) := by linarith
  have hsupp : IsSuppEdge corners p q := by
    refine ⟨hp_in, hq_in, hpq_ne, ?_⟩
    intro r hr
    have hkey_id : (Y q - Y p) * ((X q - Sstar) * Y r - Y q * (X r - Sstar)) =
        Y q * (normSq2 v * det2 p q r) := by
      rw [hortho3]
      calc (Y q - Y p) * ((X q - Sstar) * Y r - Y q * (X r - Sstar))
          = ((X q - X p) * Y q + (X p * Y q - Y p * X q - Sstar * (Y q - Y p))) * Y r -
              Y q * ((Y q - Y p) * (X r - X p) + (X p * Y q - Y p * X q - Sstar * (Y q - Y p))) -
              Y q * (X q - X p) * Y p := by ring
        _ = ((X q - X p) * Y q + 0) * Y r - Y q * ((Y q - Y p) * (X r - X p) + 0) -
              Y q * (X q - X p) * Y p := by rw [hS_rel]; ring
        _ = Y q * ((X q - X p) * (Y r - Y p) - (Y q - Y p) * (X r - X p)) := by ring
    suffices hge : 0 ≤ (X q - Sstar) * Y r - Y q * (X r - Sstar) by
      have hmul : 0 ≤ Y q * (normSq2 v * det2 p q r) := by
        rw [← hkey_id]; exact mul_nonneg hYdiff_pos.le hge
      have hmul2 : 0 ≤ normSq2 v * det2 p q r := nonneg_of_mul_nonneg_right hmul hYq
      exact nonneg_of_mul_nonneg_right hmul2 hv_pos
    by_contra hneg
    have hneg' : (X q - Sstar) * Y r - Y q * (X r - Sstar) < 0 := not_le.mp hneg
    by_cases hYr0 : Y r = 0
    · rw [hYr0] at hneg'
      have hXr_gt : Sstar < X r := by nlinarith
      have hXr_pos : 0 < X r := lt_trans hSstar_pos hXr_gt
      have hmem_rq : (r, q) ∈ Cross := by
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hr, hq_in⟩, by linarith, hYq, ?_⟩
        rw [hYr0]; nlinarith
      have hS_rq : Sfn (r, q) = X r := by
        dsimp [Sfn]; rw [hYr0]; simp [mul_div_cancel_right₀ _ hYq.ne']
      have hle := he₀_max (r, q) hmem_rq
      change Sfn (r, q) ≤ Sstar at hle
      linarith
    · rcases lt_or_gt_of_ne hYr0 with hYr_lt | hYr_gt
      · have hdiff_rq : 0 < Y q - Y r := by linarith
        have hnum_gt : Sstar * (Y q - Y r) < X r * Y q - Y r * X q := by linarith
        have hXY_rq_pos : 0 < X r * Y q - Y r * X q :=
          lt_trans (mul_pos hSstar_pos hdiff_rq) hnum_gt
        have hmem_rq : (r, q) ∈ Cross := by
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hr, hq_in⟩, hYr_lt.le, hYq, hXY_rq_pos⟩
        have hS_gt : Sstar < Sfn (r, q) := by
          dsimp [Sfn]; exact (lt_div_iff₀ hdiff_rq).mpr hnum_gt
        have hle := he₀_max (r, q) hmem_rq
        change Sfn (r, q) ≤ Sstar at hle
        linarith
      · have hdiff_pr : 0 < Y r - Y p := by linarith
        have hprod_id : Y q * ((X p * Y r - Y p * X r) - Sstar * (Y r - Y p)) =
            Y p * ((X q - Sstar) * Y r - Y q * (X r - Sstar)) := by
          calc Y q * ((X p * Y r - Y p * X r) - Sstar * (Y r - Y p))
              = (Y q * (X p - Sstar)) * Y r - Y q * Y p * (X r - Sstar) := by ring
            _ = (Y p * (X q - Sstar)) * Y r - Y q * Y p * (X r - Sstar) := by rw [hYp_rel]
            _ = Y p * ((X q - Sstar) * Y r - Y q * (X r - Sstar)) := by ring
        by_cases hYp0 : Y p = 0
        · have hXp_eq : X p = Sstar := by
            rw [hYp0, zero_mul] at hYp_rel
            have h0 := (mul_eq_zero.mp hYp_rel).resolve_left hYq.ne'
            linarith
          have hmem_pr : (p, r) ∈ Cross := by
            rw [Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨hp_in, hr⟩, hYp, hYr_gt, ?_⟩
            rw [hYp0, hXp_eq]; nlinarith
          have hS_pr : Sfn (p, r) = Sstar := by
            dsimp [Sfn]; rw [hYp0, hXp_eq]; simp [mul_div_cancel_right₀ _ hYr_gt.ne']
          have htop_pr : (p, r) ∈ TopCross :=
            Finset.mem_filter.mpr ⟨hmem_pr, hS_pr⟩
          have hslope_le := he₁_slope (p, r) htop_pr
          change (X r - Sstar) / Y r ≤ (X q - Sstar) / Y q at hslope_le
          have hslope_lt : (X q - Sstar) / Y q < (X r - Sstar) / Y r := by
            rw [div_lt_div_iff₀ hYq hYr_gt]; linarith
          linarith
        · have hYp_lt : Y p < 0 := lt_of_le_of_ne hYp hYp0
          have hrhs_pos : 0 < Y p * ((X q - Sstar) * Y r - Y q * (X r - Sstar)) :=
            mul_pos_of_neg_of_neg hYp_lt hneg'
          rw [← hprod_id] at hrhs_pos
          have hnum_pos : 0 < (X p * Y r - Y p * X r) - Sstar * (Y r - Y p) :=
            pos_of_mul_pos_right hrhs_pos hYq.le
          have hXY_pr_pos : 0 < X p * Y r - Y p * X r := by
            nlinarith [mul_pos hSstar_pos hdiff_pr]
          have hmem_pr : (p, r) ∈ Cross := by
            rw [Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hp_in, hr⟩, hYp, hYr_gt, hXY_pr_pos⟩
          have hS_gt : Sstar < Sfn (p, r) := by
            dsimp [Sfn]; rw [lt_div_iff₀ hdiff_pr]; linarith
          have hle := he₀_max (p, r) hmem_pr
          change Sfn (p, r) ≤ Sstar at hle
          linarith
  refine ⟨p, q, hsupp, ?_⟩
  have hdet_opq_pos : 0 < det2 o p q := by
    have := hortho p q; nlinarith
  have hdet_pqx : 0 ≤ det2 p q x := det2_nonneg_of_hull hsupp.2.2.2 x hx
  have hdet_opx : 0 ≤ det2 o p x := by
    have : det2 o p x = -Y p := by dsimp [Y, det2]; ring
    linarith
  have hdet_oxq : 0 ≤ det2 o x q := hYq.le
  have h4pt : det2 p q x + det2 o x q + det2 o p x = det2 o p q := by
    dsimp [det2]; ring
  let Δ : ℝ := det2 o p q
  have hΔ_ne : Δ ≠ 0 := hdet_opq_pos.ne'
  have hx_comb : x = (det2 p q x / Δ) • o + (det2 o x q / Δ) • p + (det2 o p x / Δ) • q := by
    apply plane_ext <;>
    · change x _ = (det2 p q x / Δ) * o _ + (det2 o x q / Δ) * p _ + (det2 o p x / Δ) * q _
      field_simp [hΔ_ne]; dsimp [Δ, det2]; ring
  rw [hx_comb]
  exact mem_triangle_of_bary (div_nonneg hdet_pqx hdet_opq_pos.le)
    (div_nonneg hdet_oxq hdet_opq_pos.le) (div_nonneg hdet_opx hdet_opq_pos.le)
    (by rw [← add_div, ← add_div, h4pt, div_self hΔ_ne])

/-- Pure real-algebra lemma used in `elemEdges_disjoint` (isolated on 4 scalars). -/
lemma collinear_of_alpha_beta {αp βp αq βq : ℝ}
    (hup_ge : 0 ≤ 1 - αp - βp) (huq_ge : 0 ≤ 1 - αq - βq)
    (hgo : 0 < αp * βq - βp * αq)
    (hgp1 : 0 ≤ αp * βq - βp * αq - βq + βp)
    (hgq1 : 0 ≤ αp * βq - βp * αq + αq - αp)
    (hα : 0 < αp ∨ 0 < αq) (hβ : 0 < βp ∨ 0 < βq)
    (hno_back : ¬ (αp ≤ 0 ∧ 0 ≤ βp)) :
    1 - αp - βp = 0 ∧ 1 - αq - βq = 0 := by
  have hfact1 : αp * βq - βp * αq - βq + βp =
      βp * (1 - αq - βq) - (1 - αp - βp) * βq := by ring
  have hfact2 : αp * βq - βp * αq + αq - αp =
      (1 - αq - βq) * (-αp) + αq * (1 - αp - βp) := by ring
  by_cases hαp : 0 < αp
  · by_cases hβp : 0 < βp
    · have hid : (1 - αp - βp) * (αp * βq - βp * αq) +
          αp * (αp * βq - βp * αq - βq + βp) +
          βp * (αp * βq - βp * αq + αq - αp) = 0 := by ring
      have h1 : (1 - αp - βp) * (αp * βq - βp * αq) = 0 := by
        nlinarith [mul_nonneg hup_ge hgo.le, mul_nonneg hαp.le hgp1, mul_nonneg hβp.le hgq1]
      have h2 : αp * (αp * βq - βp * αq - βq + βp) = 0 := by
        nlinarith [mul_nonneg hup_ge hgo.le, mul_nonneg hαp.le hgp1, mul_nonneg hβp.le hgq1]
      have hup0 : 1 - αp - βp = 0 := (mul_eq_zero.mp h1).resolve_right hgo.ne'
      have hgp0 : αp * βq - βp * αq - βq + βp = 0 := (mul_eq_zero.mp h2).resolve_left hαp.ne'
      rw [hfact1, hup0, zero_mul, sub_zero] at hgp0
      exact ⟨hup0, (mul_eq_zero.mp hgp0).resolve_left hβp.ne'⟩
    · have hβp_le : βp ≤ 0 := not_lt.mp hβp
      have hβq : 0 < βq := hβ.resolve_left hβp
      by_cases hαq : 0 < αq
      · have hid : (1 - αq - βq) * (αp * βq - βp * αq) +
            αq * (αp * βq - βp * αq - βq + βp) +
            βq * (αp * βq - βp * αq + αq - αp) = 0 := by ring
        have h1 : (1 - αq - βq) * (αp * βq - βp * αq) = 0 := by
          nlinarith [mul_nonneg huq_ge hgo.le, mul_nonneg hαq.le hgp1, mul_nonneg hβq.le hgq1]
        have h2 : αq * (αp * βq - βp * αq - βq + βp) = 0 := by
          nlinarith [mul_nonneg huq_ge hgo.le, mul_nonneg hαq.le hgp1, mul_nonneg hβq.le hgq1]
        have huq0 : 1 - αq - βq = 0 := (mul_eq_zero.mp h1).resolve_right hgo.ne'
        have hgp0 : αp * βq - βp * αq - βq + βp = 0 := (mul_eq_zero.mp h2).resolve_left hαq.ne'
        rw [hfact1, huq0, mul_zero, zero_sub, neg_eq_zero] at hgp0
        exact ⟨(mul_eq_zero.mp hgp0).resolve_right hβq.ne', huq0⟩
      · have hαq_le : αq ≤ 0 := not_lt.mp hαq
        have hup0 : 1 - αp - βp = 0 := by
          have : (1 - αp - βp) * βq = 0 := by
            nlinarith [hfact1, mul_nonpos_of_nonpos_of_nonneg hβp_le huq_ge,
              mul_nonneg hup_ge hβq.le]
          exact (mul_eq_zero.mp this).resolve_right hβq.ne'
        have huq0 : 1 - αq - βq = 0 := by
          have : (1 - αq - βq) * αp = 0 := by
            nlinarith [hfact2, mul_nonpos_of_nonpos_of_nonneg hαq_le hup_ge,
              mul_nonneg huq_ge hαp.le]
          exact (mul_eq_zero.mp this).resolve_right hαp.ne'
        exact ⟨hup0, huq0⟩
  · have hαp_le : αp ≤ 0 := not_lt.mp hαp
    have hαq : 0 < αq := hα.resolve_left hαp
    have hβp_lt : βp < 0 := by
      by_contra hge; exact hno_back ⟨hαp_le, not_lt.mp hge⟩
    have hβq : 0 < βq := hβ.resolve_left (not_lt.mpr hβp_lt.le)
    have hid : (1 - αq - βq) * (αp * βq - βp * αq) +
        αq * (αp * βq - βp * αq - βq + βp) +
        βq * (αp * βq - βp * αq + αq - αp) = 0 := by ring
    have h1 : (1 - αq - βq) * (αp * βq - βp * αq) = 0 := by
      nlinarith [mul_nonneg huq_ge hgo.le, mul_nonneg hαq.le hgp1, mul_nonneg hβq.le hgq1]
    have h2 : αq * (αp * βq - βp * αq - βq + βp) = 0 := by
      nlinarith [mul_nonneg huq_ge hgo.le, mul_nonneg hαq.le hgp1, mul_nonneg hβq.le hgq1]
    have huq0 : 1 - αq - βq = 0 := (mul_eq_zero.mp h1).resolve_right hgo.ne'
    have hgp0 : αp * βq - βp * αq - βq + βp = 0 := (mul_eq_zero.mp h2).resolve_left hαq.ne'
    rw [hfact1, huq0, mul_zero, zero_sub, neg_eq_zero] at hgp0
    exact ⟨(mul_eq_zero.mp hgp0).resolve_right hβq.ne', huq0⟩

lemma elemEdges_disjoint {corners : Finset Plane} {o : Plane}
    (ho : o ∈ interior (convexHull ℝ (corners : Set Plane)))
    {e₁ e₂ : Plane × Plane}
    (he₁ : IsElemEdge corners e₁.1 e₁.2) (he₂ : IsElemEdge corners e₂.1 e₂.2)
    (hne : e₁ ≠ e₂) :
    Disjoint (interior (triangle ![o, e₁.1, e₁.2]))
      (interior (triangle ![o, e₂.1, e₂.2])) := by
  rcases e₁ with ⟨p₁, q₁⟩
  rcases e₂ with ⟨p₂, q₂⟩
  dsimp at he₁ he₂
  have hΔ₁ : 0 < det2 o p₁ q₁ := by
    have := det2_pos_of_interior he₁.1.2.2.1 he₁.1.2.2.2 ho
    have hskew : det2 o p₁ q₁ = det2 p₁ q₁ o := by dsimp [det2]; ring
    linarith
  have hΔ₂ : 0 < det2 o p₂ q₂ := by
    have := det2_pos_of_interior he₂.1.2.2.1 he₂.1.2.2.2 ho
    have hskew : det2 o p₂ q₂ = det2 p₂ q₂ o := by dsimp [det2]; ring
    linarith
  let Lq₁ : Plane →ₗ[ℝ] ℝ := linForm (-(q₁ 1 - o 1)) (q₁ 0 - o 0)
  have hLq₁ : ∀ y : Plane, Lq₁ y - Lq₁ o = det2 o q₁ y := by
    intro y; dsimp [Lq₁, det2]; ring
  have hLq₁_pos : ∃ v : Plane, 0 < Lq₁ v := by
    refine ⟨o - p₁, ?_⟩
    have hp := hLq₁ p₁
    have hskew : det2 o q₁ p₁ = -det2 o p₁ q₁ := by dsimp [det2]; ring
    rw [map_sub]; linarith
  let Lp₁ : Plane →ₗ[ℝ] ℝ := linForm (-(p₁ 1 - o 1)) (p₁ 0 - o 0)
  have hLp₁ : ∀ y : Plane, Lp₁ y - Lp₁ o = det2 o p₁ y := by
    intro y; dsimp [Lp₁, det2]; ring
  have hLp₁_pos : ∃ v : Plane, 0 < Lp₁ v := by
    refine ⟨q₁ - o, ?_⟩
    have hq := hLp₁ q₁
    rw [map_sub]; linarith
  let Lp₂ : Plane →ₗ[ℝ] ℝ := linForm (-(p₂ 1 - o 1)) (p₂ 0 - o 0)
  have hLp₂ : ∀ y : Plane, Lp₂ y - Lp₂ o = det2 o p₂ y := by
    intro y; dsimp [Lp₂, det2]; ring
  have hLp₂_pos : ∃ v : Plane, 0 < Lp₂ v := by
    refine ⟨q₂ - o, ?_⟩
    have hq := hLp₂ q₂
    rw [map_sub]; linarith
  have hsep_q₁ : 0 ≤ det2 o q₁ p₂ ∧ 0 ≤ det2 o q₁ q₂ →
      Disjoint (interior (triangle ![o, p₁, q₁])) (interior (triangle ![o, p₂, q₂])) := by
    rintro ⟨hp₂_ge, hq₂_ge⟩
    rw [triangle_eq, triangle_eq]
    refine disjoint_interior_convexHull_of_linear_sep Lq₁ (Lq₁ o) hLq₁_pos ?_ ?_
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have := hLq₁ p₁
        have hskew : det2 o q₁ p₁ = -det2 o p₁ q₁ := by dsimp [det2]; ring
        linarith
      · rw [hy]; have := hLq₁ q₁
        have hzero : det2 o q₁ q₁ = 0 := by dsimp [det2]; ring
        linarith
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; linarith [hLq₁ p₂]
      · rw [hy]; linarith [hLq₁ q₂]
  have hsep_p₁ : det2 o p₁ p₂ ≤ 0 ∧ det2 o p₁ q₂ ≤ 0 →
      Disjoint (interior (triangle ![o, p₁, q₁])) (interior (triangle ![o, p₂, q₂])) := by
    rintro ⟨hp₂_le, hq₂_le⟩
    rw [triangle_eq, triangle_eq]
    refine (disjoint_interior_convexHull_of_linear_sep Lp₁ (Lp₁ o) hLp₁_pos ?_ ?_).symm
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; linarith [hLp₁ p₂]
      · rw [hy]; linarith [hLp₁ q₂]
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have := hLp₁ p₁
        have hzero : det2 o p₁ p₁ = 0 := by dsimp [det2]; ring
        linarith
      · rw [hy]; linarith [hLp₁ q₁]
  have hsep_p₂ : 0 ≤ det2 o q₁ p₂ ∧ 0 ≤ det2 o p₁ p₂ →
      Disjoint (interior (triangle ![o, p₁, q₁])) (interior (triangle ![o, p₂, q₂])) := by
    rintro ⟨hq₁p₂, hp₁p₂⟩
    rw [triangle_eq, triangle_eq]
    refine disjoint_interior_convexHull_of_linear_sep Lp₂ (Lp₂ o) hLp₂_pos ?_ ?_
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have := hLp₂ p₁
        have hskew : det2 o p₂ p₁ = -det2 o p₁ p₂ := by dsimp [det2]; ring
        linarith
      · rw [hy]; have := hLp₂ q₁
        have hskew : det2 o p₂ q₁ = -det2 o q₁ p₂ := by dsimp [det2]; ring
        linarith
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
      · rw [hy]; have := hLp₂ p₂
        have hzero : det2 o p₂ p₂ = 0 := by dsimp [det2]; ring
        linarith
      · rw [hy]; linarith [hLp₂ q₂]
  by_cases h1 : 0 ≤ det2 o q₁ p₂ ∧ 0 ≤ det2 o q₁ q₂
  · exact hsep_q₁ h1
  · by_cases h2 : det2 o p₁ p₂ ≤ 0 ∧ det2 o p₁ q₂ ≤ 0
    · exact hsep_p₁ h2
    · by_cases h3 : 0 ≤ det2 o q₁ p₂ ∧ 0 ≤ det2 o p₁ p₂
      · exact hsep_p₂ h3
      · exfalso
        let Δ₁ : ℝ := det2 o p₁ q₁
        have hΔ₁_ne : Δ₁ ≠ 0 := hΔ₁.ne'
        let αp : ℝ := -det2 o q₁ p₂ / Δ₁
        let βp : ℝ := det2 o p₁ p₂ / Δ₁
        let αq : ℝ := -det2 o q₁ q₂ / Δ₁
        let βq : ℝ := det2 o p₁ q₂ / Δ₁
        have hu_p : 1 - αp - βp = det2 p₁ q₁ p₂ / Δ₁ := by
          dsimp [αp, βp]; field_simp [hΔ₁_ne]; dsimp [Δ₁, det2]; ring
        have hu_q : 1 - αq - βq = det2 p₁ q₁ q₂ / Δ₁ := by
          dsimp [αq, βq]; field_simp [hΔ₁_ne]; dsimp [Δ₁, det2]; ring
        have hu_p_ge : 0 ≤ 1 - αp - βp := by
          rw [hu_p]; exact div_nonneg (he₁.1.2.2.2 p₂ he₂.1.1) hΔ₁.le
        have hu_q_ge : 0 ≤ 1 - αq - βq := by
          rw [hu_q]; exact div_nonneg (he₁.1.2.2.2 q₂ he₂.1.2.1) hΔ₁.le
        have hg_o : det2 p₂ q₂ o / Δ₁ = αp * βq - βp * αq := by
          dsimp [αp, βp, αq, βq]; field_simp [hΔ₁_ne]; dsimp [Δ₁, det2]; ring
        have hg_o_pos : 0 < αp * βq - βp * αq := by
          rw [← hg_o]
          have hskew : det2 p₂ q₂ o = det2 o p₂ q₂ := by dsimp [det2]; ring
          rw [hskew]; exact div_pos hΔ₂ hΔ₁
        have hg_p₁ : det2 p₂ q₂ p₁ / Δ₁ = αp * βq - βp * αq - βq + βp := by
          dsimp [αp, βp, αq, βq]; field_simp [hΔ₁_ne]; dsimp [Δ₁, det2]; ring
        have hg_q₁ : det2 p₂ q₂ q₁ / Δ₁ = αp * βq - βp * αq + αq - αp := by
          dsimp [αp, βp, αq, βq]; field_simp [hΔ₁_ne]; dsimp [Δ₁, det2]; ring
        have hg_p₁_ge : 0 ≤ αp * βq - βp * αq - βq + βp := by
          rw [← hg_p₁]; exact div_nonneg (he₂.1.2.2.2 p₁ he₁.1.1) hΔ₁.le
        have hg_q₁_ge : 0 ≤ αp * βq - βp * αq + αq - αp := by
          rw [← hg_q₁]; exact div_nonneg (he₂.1.2.2.2 q₁ he₁.1.2.1) hΔ₁.le
        have hα_pos : 0 < αp ∨ 0 < αq := by
          by_contra hno
          have hno1 : αp ≤ 0 := not_lt.mp fun h => hno (Or.inl h)
          have hno2 : αq ≤ 0 := not_lt.mp fun h => hno (Or.inr h)
          apply h1
          have h1' : -det2 o q₁ p₂ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hno1 hΔ₁.le
            dsimp [αp] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          have h2' : -det2 o q₁ q₂ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hno2 hΔ₁.le
            dsimp [αq] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          exact ⟨by linarith, by linarith⟩
        have hβ_pos : 0 < βp ∨ 0 < βq := by
          by_contra hno
          have hno1 : βp ≤ 0 := not_lt.mp fun h => hno (Or.inl h)
          have hno2 : βq ≤ 0 := not_lt.mp fun h => hno (Or.inr h)
          apply h2
          have h1' : det2 o p₁ p₂ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hno1 hΔ₁.le
            dsimp [βp] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          have h2' : det2 o p₁ q₂ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hno2 hΔ₁.le
            dsimp [βq] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          exact ⟨h1', h2'⟩
        have hno_back : ¬ (αp ≤ 0 ∧ 0 ≤ βp) := by
          rintro ⟨hα_le, hβ_ge⟩
          apply h3
          have h1' : -det2 o q₁ p₂ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hα_le hΔ₁.le
            dsimp [αp] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          have h2' : 0 ≤ det2 o p₁ p₂ := by
            have := mul_nonneg hβ_ge hΔ₁.le
            dsimp [βp] at this; rwa [div_mul_cancel₀ _ hΔ₁_ne] at this
          exact ⟨by linarith, h2'⟩
        have hup0_hq0 := collinear_of_alpha_beta hu_p_ge hu_q_ge hg_o_pos
          hg_p₁_ge hg_q₁_ge hα_pos hβ_pos hno_back
        rcases hup0_hq0 with ⟨hup0, huq0⟩
        rw [hu_p] at hup0
        rw [hu_q] at huq0
        have hcollin : det2 p₁ q₁ p₂ = 0 ∧ det2 p₁ q₁ q₂ = 0 :=
          ⟨(div_eq_zero_iff.mp hup0).resolve_right hΔ₁_ne,
           (div_eq_zero_iff.mp huq0).resolve_right hΔ₁_ne⟩
        have hns₁ : 0 < normSq2 (q₁ - p₁) := normSq2_pos_of_ne he₁.1.2.2.1.symm
        let τp : ℝ := dot2 (p₂ - p₁) (q₁ - p₁) / normSq2 (q₁ - p₁)
        let τq : ℝ := dot2 (q₂ - p₁) (q₁ - p₁) / normSq2 (q₁ - p₁)
        have hp₂_eq : p₂ = p₁ + τp • (q₁ - p₁) :=
          eq_line_param_of_det2_eq_zero he₁.1.2.2.1 hcollin.1
        have hq₂_eq : q₂ = p₁ + τq • (q₁ - p₁) :=
          eq_line_param_of_det2_eq_zero he₁.1.2.2.1 hcollin.2
        have hτ_lt : τp < τq := by
          have hdet_rel : det2 o p₂ q₂ = (τq - τp) * det2 o p₁ q₁ := by
            rw [hp₂_eq, hq₂_eq]; dsimp [det2]; ring
          have : 0 < (τq - τp) * det2 o p₁ q₁ := by linarith
          have := pos_of_mul_pos_left this hΔ₁.le
          linarith
        have hτp_out : τp ≤ 0 ∨ 1 ≤ τp := by
          rcases he₁.2 p₂ he₂.1.1 hcollin.1 with hle | hge
          · left; exact div_nonpos_of_nonpos_of_nonneg hle hns₁.le
          · right; exact (one_le_div hns₁).mpr hge
        have hτq_out : τq ≤ 0 ∨ 1 ≤ τq := by
          rcases he₁.2 q₂ he₂.1.2.1 hcollin.2 with hle | hge
          · left; exact div_nonpos_of_nonpos_of_nonneg hle hns₁.le
          · right; exact (one_le_div hns₁).mpr hge
        have hdet_oq₁ : ∀ τ : ℝ, det2 o q₁ (p₁ + τ • (q₁ - p₁)) = (τ - 1) * det2 o p₁ q₁ := by
          intro τ; dsimp [det2]; ring
        have hdet_op₁ : ∀ τ : ℝ, det2 o p₁ (p₁ + τ • (q₁ - p₁)) = τ * det2 o p₁ q₁ := by
          intro τ; dsimp [det2]; ring
        rcases hτp_out with hτp_le | hτp_ge
        · rcases hτq_out with hτq_le | hτq_ge
          · apply h2
            rw [hp₂_eq, hq₂_eq, hdet_op₁, hdet_op₁]
            exact ⟨mul_nonpos_of_nonpos_of_nonneg hτp_le hΔ₁.le,
              mul_nonpos_of_nonpos_of_nonneg hτq_le hΔ₁.le⟩
          · by_cases hboth : τp = 0 ∧ τq = 1
            · apply hne
              have hp_eq : p₁ = p₂ := by rw [hp₂_eq, hboth.1]; simp
              have hq_eq : q₁ = q₂ := by
                rw [hq₂_eq, hboth.2]; apply plane_ext <;> · dsimp; ring
              exact Prod.ext hp_eq hq_eq
            · have hns₂_eq : normSq2 (q₂ - p₂) = (τq - τp) * ((τq - τp) * normSq2 (q₁ - p₁)) := by
                rw [hp₂_eq, hq₂_eq]; dsimp [normSq2, dot2]; ring
              by_cases hτp0 : τp = 0
              · have hτq_gt1 : 1 < τq := lt_of_le_of_ne hτq_ge (fun h => hboth ⟨hτp0, h.symm⟩)
                have hdet_q₁ : det2 p₂ q₂ q₁ = 0 := by
                  rw [hp₂_eq, hq₂_eq]; dsimp [det2]; ring
                have hdot_q₁ : dot2 (q₁ - p₂) (q₂ - p₂) =
                    (1 - τp) * ((τq - τp) * normSq2 (q₁ - p₁)) := by
                  rw [hp₂_eq, hq₂_eq]; dsimp [normSq2, dot2]; ring
                rcases he₂.2 q₁ he₁.1.2.1 hdet_q₁ with hle | hge
                · rw [hdot_q₁, hτp0] at hle
                  have : 0 < (1 - 0) * ((τq - 0) * normSq2 (q₁ - p₁)) :=
                    mul_pos (by norm_num) (mul_pos (by linarith) hns₁)
                  linarith
                · rw [hdot_q₁, hns₂_eq, hτp0] at hge
                  have hpos_rhs : 0 < (τq - 0) * normSq2 (q₁ - p₁) :=
                    mul_pos (by linarith) hns₁
                  have := le_of_mul_le_mul_right hge hpos_rhs
                  linarith
              · have hτp_lt0 : τp < 0 := lt_of_le_of_ne hτp_le hτp0
                have hdet_p₁ : det2 p₂ q₂ p₁ = 0 := by
                  rw [hp₂_eq, hq₂_eq]; dsimp [det2]; ring
                have hdot_p₁ : dot2 (p₁ - p₂) (q₂ - p₂) =
                    (-τp) * ((τq - τp) * normSq2 (q₁ - p₁)) := by
                  rw [hp₂_eq, hq₂_eq]; dsimp [normSq2, dot2]; ring
                have hpos_rhs : 0 < (τq - τp) * normSq2 (q₁ - p₁) :=
                  mul_pos (by linarith) hns₁
                rcases he₂.2 p₁ he₁.1.1 hdet_p₁ with hle | hge
                · rw [hdot_p₁] at hle
                  have : 0 < (-τp) * ((τq - τp) * normSq2 (q₁ - p₁)) :=
                    mul_pos (by linarith) hpos_rhs
                  linarith
                · rw [hdot_p₁, hns₂_eq] at hge
                  have := le_of_mul_le_mul_right hge hpos_rhs
                  linarith
        · have hτq_ge : 1 ≤ τq := by linarith
          apply h1
          rw [hp₂_eq, hq₂_eq, hdet_oq₁, hdet_oq₁]
          exact ⟨mul_nonneg (by linarith) hΔ₁.le, mul_nonneg (by linarith) hΔ₁.le⟩

/-- Any convex hull of finitely many points in `Plane` with nonempty interior admits a
finite dissection into nondegenerate triangles with pairwise disjoint open interiors. -/
noncomputable def triangulate_polygon (corners : Finset Plane)
    (hint : (interior (convexHull ℝ (corners : Set Plane))).Nonempty) :
    Dissection (convexHull ℝ (corners : Set Plane)) (fun _ => True) := by
  classical
  let o : Plane := hint.choose
  have ho : o ∈ interior (convexHull ℝ (corners : Set Plane)) := hint.choose_spec
  have helem_nonempty : (elemEdges corners).Nonempty := by
    have hex_x : ∃ x ∈ convexHull ℝ (corners : Set Plane), x ≠ o := by
      have ho' := ho
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho'
      rcases ho' with ⟨r₀, hr₀, hball⟩
      let δ : ℝ := r₀ / 2
      let x : Plane := o + !₂[δ, 0]
      refine ⟨x, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, dist_self_add_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have : Real.sqrt (δ ^ 2 + 0 ^ 2) = δ := by
          rw [zero_pow (by decide), add_zero, Real.sqrt_sq hδ.le]
        rw [this]; dsimp [δ]; linarith
      · intro hEq
        have := congr_arg (fun w : Plane => w 0) hEq
        change o 0 + δ = o 0 at this
        dsimp [δ] at this; linarith
    rcases hex_x with ⟨x₀, hx₀_in, hx₀_ne⟩
    rcases exists_suppEdge_containing ho hx₀_in hx₀_ne with ⟨p₀, q₀, hsupp₀, hx₀_tri⟩
    have hsub₀ := supp_triangle_subset_elemEdges ho corners.card p₀ q₀ hsupp₀
      (Finset.card_filter_le _ _) hx₀_tri
    rw [Set.mem_iUnion₂] at hsub₀
    rcases hsub₀ with ⟨e, he, _⟩
    exact ⟨e, he⟩
  haveI : Nonempty {e : Plane × Plane // e ∈ elemEdges corners} :=
    ⟨⟨helem_nonempty.choose, helem_nonempty.choose_spec⟩⟩
  refine Dissection.ofFintype
    (ι := {e : Plane × Plane // e ∈ elemEdges corners})
    (fun e => ![o, e.1.1, e.1.2])
    ?_ (fun _ => trivial) ?_ ?_
  · intro e
    have he : IsElemEdge corners e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
    rw [affineIndependent_fin3_iff]
    dsimp
    have hpos := det2_pos_of_interior he.1.2.2.1 he.1.2.2.2 ho
    have hskew : det2 o e.1.1 e.1.2 = det2 e.1.1 e.1.2 o := by dsimp [det2]; ring
    linarith
  · apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro e
      have he : IsElemEdge corners e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
      rw [triangle_eq]
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]; exact interior_subset ho
      · rw [hy]; exact subset_convexHull ℝ _ he.1.1
      · rw [hy]; exact subset_convexHull ℝ _ he.1.2.1
    · intro x hx
      by_cases hxo : x = o
      · subst hxo
        let e₀ : {e : Plane × Plane // e ∈ elemEdges corners} :=
          ⟨helem_nonempty.choose, helem_nonempty.choose_spec⟩
        rw [Set.mem_iUnion]
        exact ⟨e₀, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      · rcases exists_suppEdge_containing ho hx hxo with ⟨p, q, hsupp, hx_tri⟩
        have hsub := supp_triangle_subset_elemEdges ho corners.card p q hsupp
          (Finset.card_filter_le _ _) hx_tri
        rw [Set.mem_iUnion₂] at hsub
        rcases hsub with ⟨e, he, hxe⟩
        rw [Set.mem_iUnion]
        exact ⟨⟨e, he⟩, hxe⟩
  · intro e₁ e₂ hne
    have he₁ : IsElemEdge corners e₁.1.1 e₁.1.2 := (Finset.mem_filter.mp e₁.2).2
    have he₂ : IsElemEdge corners e₂.1.1 e₂.1.2 := (Finset.mem_filter.mp e₂.2).2
    exact elemEdges_disjoint ho he₁ he₂ (Subtype.coe_ne_coe.mpr hne)

/-- Reordering the 3 vertices of any nondegenerate triangle so `dist a c ≤ dist b c ≤ dist a b`. -/
lemma order_triangle_sides (v : Fin 3 → Plane) (hind : AffineIndependent ℝ v) :
    ∃ a b c : Plane,
      triangle v = triangle ![a, b, c] ∧
      AffineIndependent ℝ ![a, b, c] ∧
      dist a c ≤ dist b c ∧ dist b c ≤ dist a b := by
  let x := v 0
  let y := v 1
  let z := v 2
  have hv_eq : triangle v = triangle ![x, y, z] := by
    rw [triangle, range_fin3, triangle_eq]
  have hdet : det2 x y z ≠ 0 := (affineIndependent_fin3_iff v).mp hind
  have hperm : ∀ a b c : Plane, ({a, b, c} : Set Plane) = {x, y, z} →
      (det2 a b c = det2 x y z ∨ det2 a b c = -det2 x y z) →
      triangle v = triangle ![a, b, c] ∧ AffineIndependent ℝ ![a, b, c] := by
    intro a b c hset hsign
    refine ⟨by rw [hv_eq, triangle_eq, triangle_eq, hset], ?_⟩
    rw [affineIndependent_fin3_iff]; dsimp
    rcases hsign with h | h <;> rw [h]
    · exact hdet
    · exact neg_ne_zero.mpr hdet
  rcases le_total (dist x y) (dist x z) with h1 | h1 <;>
  rcases le_total (dist x z) (dist y z) with h2 | h2 <;>
  rcases le_total (dist x y) (dist y z) with h3 | h3
  · exact ⟨y, z, x, (hperm y z x (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).1,
      (hperm y z x (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h1, by simpa [dist_comm] using h2⟩
  · exact ⟨y, z, x, (hperm y z x (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).1,
      (hperm y z x (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h1, by simpa [dist_comm] using h2⟩
  · exact ⟨x, z, y, (hperm x z y (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).1,
      (hperm x z y (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h3, by simpa [dist_comm] using h2⟩
  · exact ⟨z, x, y, (hperm z x y (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).1,
      (hperm z x y (by ext w; simp; tauto)
      (Or.inl (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h3, by simpa [dist_comm] using h1⟩
  · exact ⟨z, y, x, (hperm z y x (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).1,
      (hperm z y x (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h1, by simpa [dist_comm] using h3⟩
  · exact ⟨x, y, z, (hperm x y z rfl (Or.inl rfl)).1,
      (hperm x y z rfl (Or.inl rfl)).2,
      h2, by simpa [dist_comm] using h3⟩
  · exact ⟨y, x, z, (hperm y x z (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).1,
      (hperm y x z (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h2, by simpa [dist_comm] using h1⟩
  · exact ⟨y, x, z, (hperm y x z (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).1,
      (hperm y x z (by ext w; simp; tauto)
      (Or.inr (by dsimp [det2]; ring))).2,
      by simpa [dist_comm] using h2, by simpa [dist_comm] using h1⟩

def NonEquilateral (v : Fin 3 → Plane) : Prop :=
  ∃ a b c : Plane,
    triangle v = triangle ![a, b, c] ∧
    AffineIndependent ℝ ![a, b, c] ∧
    dist a c ≤ dist b c ∧ dist b c ≤ dist a b ∧ dist a c < dist a b

/-- Every nondegenerate triangle can be dissected into 1 or 2 nondegenerate `NonEquilateral` triangles. -/
lemma dissect_to_non_equilateral (v : Fin 3 → Plane) (hind : AffineIndependent ℝ v) :
    Nonempty (Dissection (triangle v) NonEquilateral) := by
  rcases order_triangle_sides v hind with ⟨a, b, c, htri, hind_abc, h1, h2⟩
  by_cases hlt : dist a c < dist a b
  · exact ⟨Dissection.ofOne hind ⟨a, b, c, htri, hind_abc, h1, h2, hlt⟩⟩
  · have hEq_ac : dist a c = dist a b := le_antisymm (h1.trans h2) (not_lt.mp hlt)
    have hEq_bc : dist b c = dist a b := le_antisymm h2 (hEq_ac ▸ h1)
    let D : ℝ := dist a b
    have hD_pos : 0 < D := by
      rw [dist_pos]; intro hab
      have hdet := (affineIndependent_fin3_iff ![a, b, c]).mp hind_abc
      apply hdet; rw [hab]; dsimp [det2]; ring
    have hsplit := split_side hind_abc (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    let m : Plane := (1 - (1 / 2 : ℝ)) • b + (1 / 2 : ℝ) • c
    rcases hsplit with ⟨hind1, hind2, hcov, hdisj⟩
    change AffineIndependent ℝ ![a, b, m] at hind1
    change AffineIndependent ℝ ![a, m, c] at hind2
    change triangle ![a, b, m] ∪ triangle ![a, m, c] = triangle ![a, b, c] at hcov
    change Disjoint (interior (triangle ![a, b, m])) (interior (triangle ![a, m, c])) at hdisj
    have hbm : dist b m = D / 2 := by
      have hsub : b - m = (1 / 2 : ℝ) • (b - c) := by
        apply plane_ext <;> · dsimp [m]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, hEq_bc]
      ring
    have hcm : dist c m = D / 2 := by
      have hsub : c - m = (1 / 2 : ℝ) • (c - b) := by
        apply plane_ext <;> · dsimp [m]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
        dist_comm c b, hEq_bc]
      ring
    have ham_le : dist a m ≤ D := by
      have hsub : a - m = (1 / 2 : ℝ) • (a - b) + (1 / 2 : ℝ) • (a - c) := by
        apply plane_ext <;> · dsimp [m]; ring
      rw [dist_eq_norm, hsub]
      calc ‖(1 / 2 : ℝ) • (a - b) + (1 / 2 : ℝ) • (a - c)‖
          ≤ ‖(1 / 2 : ℝ) • (a - b)‖ + ‖(1 / 2 : ℝ) • (a - c)‖ := norm_add_le _ _
        _ = (1 / 2) * dist a b + (1 / 2) * dist a c := by
          simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm]
        _ = D := by rw [hEq_ac]; change (1 / 2) * D + (1 / 2) * D = D; ring
    have ham_ge : D / 2 ≤ dist a m := by
      have htr := dist_triangle a m b
      rw [dist_comm m b, hbm] at htr
      change D ≤ dist a m + D / 2 at htr
      linarith
    have hNE1 : NonEquilateral ![a, b, m] := by
      refine ⟨b, a, m, ?_, ?_, ?_, ?_, ?_⟩
      · rw [triangle_eq, triangle_eq]; congr 1; ext w; simp; tauto
      · rw [affineIndependent_fin3_iff] at hind1 ⊢
        dsimp at hind1 ⊢
        have : det2 b a m = -det2 a b m := by dsimp [det2]; ring
        rw [this]; exact neg_ne_zero.mpr hind1
      · linarith
      · rw [dist_comm b a]; exact ham_le
      · rw [dist_comm b a, hbm]; change D / 2 < D; linarith
    have hNE2 : NonEquilateral ![a, m, c] := by
      refine ⟨c, a, m, ?_, ?_, ?_, ?_, ?_⟩
      · rw [triangle_eq, triangle_eq]; congr 1; ext w; simp; tauto
      · rw [affineIndependent_fin3_iff] at hind2 ⊢
        dsimp at hind2 ⊢
        have : det2 c a m = det2 a m c := by dsimp [det2]; ring
        rw [this]; exact hind2
      · linarith
      · rw [dist_comm c a]; change dist a m ≤ dist a c; rw [hEq_ac]; exact ham_le
      · rw [dist_comm c a, hcm]; change D / 2 < dist a c; rw [hEq_ac]; change D / 2 < D; linarith
    exact ⟨(Dissection.ofTwo hind1 hind2 hNE1 hNE2 hcov hdisj).congrSet htri.symm⟩

/-- Every `NonEquilateral` triangle realizes a nondegenerate open interval `(cT, D)` of common diameters. -/
lemma tune_non_equilateral (v : Fin 3 → Plane) (hNE : NonEquilateral v) :
    ∃ cT D : ℝ, 0 < cT ∧ cT < D ∧
      ∀ d : ℝ, cT < d → d < D →
        Nonempty (Dissection (triangle v) (fun w => Metric.diam (triangle w) = d)) := by
  rcases hNE with ⟨a, b, c, htri, hind, hLb_La, hLa_D, hLb_lt_D⟩
  let D : ℝ := dist a b
  let La : ℝ := dist b c
  let Lb : ℝ := dist a c
  have hdet : det2 a b c ≠ 0 := (affineIndependent_fin3_iff ![a, b, c]).mp hind
  have hLb_pos : 0 < Lb := by
    rw [dist_pos]; intro hac; apply hdet; rw [hac]; dsimp [det2]; ring
  have hLa_pos : 0 < La := lt_of_lt_of_le hLb_pos hLb_La
  have hD_pos : 0 < D := lt_trans hLb_pos hLb_lt_D
  let u : Plane := a - b
  let w : Plane := c - b
  let γ : ℝ := dot2 u w
  have hcos : 2 * γ = D ^ 2 + La ^ 2 - Lb ^ 2 := by
    dsimp [γ, u, w, D, La, Lb, dot2]
    rw [dist_sq_plane, dist_sq_plane, dist_sq_plane]; ring
  have hγ_lower : D ^ 2 ≤ 2 * γ := by
    have : Lb ^ 2 ≤ La ^ 2 := by nlinarith
    linarith
  have hlagrange : D ^ 2 * La ^ 2 - γ ^ 2 = (det2 a b c) ^ 2 := by
    dsimp [γ, u, w, D, La, dot2, det2]
    rw [dist_sq_plane, dist_sq_plane]; ring
  have hγ_upper : γ < D ^ 2 := by
    have hdet_sq : 0 < (det2 a b c) ^ 2 := sq_pos_of_ne_zero hdet
    have hLa_sq : La ^ 2 ≤ D ^ 2 := by nlinarith
    have hγ_sq : γ ^ 2 < (D ^ 2) ^ 2 := by
      calc γ ^ 2 < D ^ 2 * La ^ 2 := by linarith
        _ ≤ D ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hLa_sq (sq_nonneg D)
        _ = (D ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg D]
  let m₁ : ℝ := if La < D then La else Lb
  have hm₁_lt : m₁ < D := by
    dsimp [m₁]; split_ifs with h
    · exact h
    · exact hLb_lt_D
  let cT : ℝ := max m₁ (9 / 10 * D)
  refine ⟨cT, D, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  · exact max_lt hm₁_lt (by linarith)
  · intro d hcT_lt hd_lt
    have hm₁_lt_d : m₁ < d := lt_of_le_of_lt (le_max_left _ _) hcT_lt
    have h910_lt_d : 9 / 10 * D < d := lt_of_le_of_lt (le_max_right _ _) hcT_lt
    have hd_pos : 0 < d := by linarith
    have hLb_le_d : Lb ≤ d := by
      dsimp [m₁] at hm₁_lt_d
      split_ifs at hm₁_lt_d with h
      · linarith
      · linarith
    let f : ℝ → ℝ := fun s => D ^ 2 - 2 * γ * s + La ^ 2 * s ^ 2
    have hLa_sq : La ^ 2 ≤ D ^ 2 := sq_le_sq_of_nonneg hLa_pos.le hLa_D
    have hf_dist : ∀ s : ℝ, dist a ((1 - s) • b + s • c) ^ 2 = f s := by
      intro s
      rw [dist_sq_plane]
      dsimp [f, D, La, γ, u, w, dot2]
      rw [dist_sq_plane, dist_sq_plane]
      dsimp; ring
    have hf0 : f 0 = D ^ 2 := by dsimp [f]; ring
    have hf_half : f (1 / 2) ≤ 3 / 4 * D ^ 2 := by
      dsimp [f]; linarith
    have hd_sq_gt : f (1 / 2) < d ^ 2 := by
      have h1 : 3 / 4 * D ^ 2 < (9 / 10 * D) ^ 2 := by
        have : 0 < D ^ 2 := sq_pos_of_pos hD_pos
        linarith [show (9 / 10 * D) ^ 2 = 81 / 100 * D ^ 2 by ring]
      have h2 : (9 / 10 * D) ^ 2 < d ^ 2 :=
        sq_lt_sq_of_nonneg (by positivity : 0 ≤ 9 / 10 * D) h910_lt_d
      linarith
    have hd_sq_lt : d ^ 2 < f 0 := by
      rw [hf0]; exact sq_lt_sq_of_nonneg hd_pos.le hd_lt
    have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
      apply Continuous.continuousOn; dsimp [f]; continuity
    have hmem_Icc : d ^ 2 ∈ Set.Icc (f (1 / 2)) (f 0) := ⟨hd_sq_gt.le, hd_sq_lt.le⟩
    rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hf_cont hmem_Icc with
      ⟨s, ⟨hs0_le, hs_half⟩, hfs⟩
    have hs_pos : 0 < s := by
      refine lt_of_le_of_ne hs0_le ?_
      intro hEq; rw [← hEq] at hfs; linarith
    have hs_lt1 : s < 1 := by linarith
    let Q : Plane := (1 - s) • b + s • c
    let r : ℝ := d / D
    have hr0 : 0 < r := div_pos hd_pos hD_pos
    have hr1 : r < 1 := (div_lt_one hD_pos).mpr hd_lt
    let P : Plane := (1 - r) • b + r • a
    rcases split_side hind hs_pos hs_lt1 with ⟨hind_abQ, hind_aQc, hcov1, hdisj1⟩
    change AffineIndependent ℝ ![a, b, Q] at hind_abQ
    change AffineIndependent ℝ ![a, Q, c] at hind_aQc
    change triangle ![a, b, Q] ∪ triangle ![a, Q, c] = triangle ![a, b, c] at hcov1
    change Disjoint (interior (triangle ![a, b, Q])) (interior (triangle ![a, Q, c])) at hdisj1
    have htri_Qba : triangle ![Q, b, a] = triangle ![a, b, Q] := by
      rw [triangle_eq, triangle_eq]; congr 1; ext z; simp; tauto
    have hind_Qba : AffineIndependent ℝ ![Q, b, a] := by
      rw [affineIndependent_fin3_iff] at hind_abQ ⊢
      dsimp at hind_abQ ⊢
      have : det2 Q b a = -det2 a b Q := by dsimp [det2]; ring
      rw [this]; exact neg_ne_zero.mpr hind_abQ
    rcases split_side hind_Qba hr0 hr1 with ⟨hind_QbP, hind_QPa, hcov2, hdisj2⟩
    change AffineIndependent ℝ ![Q, b, P] at hind_QbP
    change AffineIndependent ℝ ![Q, P, a] at hind_QPa
    change triangle ![Q, b, P] ∪ triangle ![Q, P, a] = triangle ![Q, b, a] at hcov2
    change Disjoint (interior (triangle ![Q, b, P])) (interior (triangle ![Q, P, a])) at hdisj2
    have hdist_aQ : dist a Q = d := by
      apply eq_of_sq_eq_of_nonneg dist_nonneg hd_pos.le
      rw [hf_dist s, hfs]
    have hdist_bP : dist b P = d := by
      apply eq_of_sq_eq_of_nonneg dist_nonneg hd_pos.le
      have : dist b P ^ 2 = r ^ 2 * D ^ 2 := by
        rw [dist_sq_plane]; dsimp [P, D]; rw [dist_sq_plane]; dsimp; ring
      rw [this]; dsimp [r]; field_simp [hD_pos.ne']
    have hdist_aP : dist a P ≤ d := by
      apply le_of_sq_le_of_nonneg dist_nonneg hd_pos.le
      have : dist a P ^ 2 = (1 - r) ^ 2 * D ^ 2 := by
        rw [dist_sq_plane]; dsimp [P, D]; rw [dist_sq_plane]; dsimp; ring
      rw [this]
      have h1r : (1 - r) * D = D - d := by
        dsimp [r]; field_simp [hD_pos.ne']
      have hEq : (1 - r) ^ 2 * D ^ 2 = (D - d) ^ 2 := by
        calc (1 - r) ^ 2 * D ^ 2 = ((1 - r) * D) ^ 2 := by ring
          _ = (D - d) ^ 2 := by rw [h1r]
      rw [hEq]
      have hDd_le : D - d ≤ d := by linarith
      have hDd_ge : 0 ≤ D - d := by linarith
      exact sq_le_sq_of_nonneg hDd_ge hDd_le
    have hdist_bQ : dist b Q ≤ d := by
      apply le_of_sq_le_of_nonneg dist_nonneg hd_pos.le
      have : dist b Q ^ 2 = s ^ 2 * La ^ 2 := by
        rw [dist_sq_plane]; dsimp [Q, La]; rw [dist_sq_plane]; dsimp; ring
      rw [this]
      have hs_sq : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq_of_nonneg hs0_le hs_half
      have h1 : s ^ 2 * La ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * D ^ 2 :=
        mul_le_mul hs_sq hLa_sq (sq_nonneg La) (by norm_num)
      have h2 : (1 / 2 * D) ^ 2 ≤ d ^ 2 :=
        sq_le_sq_of_nonneg (by positivity : 0 ≤ 1 / 2 * D) (by linarith)
      linarith [show (1 / 2 : ℝ) ^ 2 * D ^ 2 = (1 / 2 * D) ^ 2 by ring]
    have hdist_PQ : dist P Q ≤ d := by
      apply le_of_sq_le_of_nonneg dist_nonneg hd_pos.le
      have hPQ_sq : dist P Q ^ 2 = r ^ 2 * D ^ 2 - 2 * r * s * γ + s ^ 2 * La ^ 2 := by
        rw [dist_sq_plane]; dsimp [P, Q, D, La, γ, u, w, dot2]
        rw [dist_sq_plane, dist_sq_plane]; dsimp; ring
      have hrD : r ^ 2 * D ^ 2 = d ^ 2 := by
        dsimp [r]; field_simp [hD_pos.ne']
      rw [hPQ_sq, hrD]
      have hr_ge : 9 / 10 ≤ r := by
        dsimp [r]; rw [le_div_iff₀ hD_pos]; linarith
      have hγ_nonneg : 0 ≤ γ := by linarith [sq_nonneg D]
      have hLa_le_2γ : La ^ 2 ≤ 2 * γ := by linarith
      have hsub_le : s * La ^ 2 ≤ 2 * r * γ := by
        calc s * La ^ 2 ≤ (1 / 2) * (2 * γ) :=
            mul_le_mul hs_half hLa_le_2γ (sq_nonneg La) (by norm_num)
          _ = 1 * γ := by ring
          _ ≤ (2 * r) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ_nonneg
          _ = 2 * r * γ := by ring
      have hmul_s : s * (s * La ^ 2) ≤ s * (2 * r * γ) :=
        mul_le_mul_of_nonneg_left hsub_le hs_pos.le
      linarith [show s * (s * La ^ 2) = s ^ 2 * La ^ 2 by ring,
        show s * (2 * r * γ) = 2 * r * s * γ by ring]
    have hdist_Qc : dist Q c ≤ d := by
      apply le_of_sq_le_of_nonneg dist_nonneg hd_pos.le
      have hQc_sq : dist Q c ^ 2 = (1 - s) ^ 2 * La ^ 2 := by
        rw [dist_sq_plane]; dsimp [Q, La]; rw [dist_sq_plane]; dsimp; ring
      rw [hQc_sq]
      by_cases hLa_lt : La < D
      · have hLa_lt_d : La < d := by
          dsimp [m₁] at hm₁_lt_d; rw [if_pos hLa_lt] at hm₁_lt_d; exact hm₁_lt_d
        have h1s : (1 - s) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          sq_le_sq_of_nonneg (by linarith : 0 ≤ 1 - s) (by linarith)
        have h1 : (1 - s) ^ 2 * La ^ 2 ≤ (1 : ℝ) ^ 2 * La ^ 2 :=
          mul_le_mul_of_nonneg_right h1s (sq_nonneg La)
        have h2 : La ^ 2 ≤ d ^ 2 := sq_le_sq_of_nonneg hLa_pos.le hLa_lt_d.le
        linarith
      · have hLa_eq : La = D := le_antisymm hLa_D (not_lt.mp hLa_lt)
        rw [hLa_eq, ← hfs]
        dsimp [f]; rw [hLa_eq]
        have hpos_diff : 0 < 2 * s * (D ^ 2 - γ) :=
          mul_pos (by linarith) (by linarith)
        linarith [show (D ^ 2 - 2 * γ * s + D ^ 2 * s ^ 2) - (1 - s) ^ 2 * D ^ 2 =
          2 * s * (D ^ 2 - γ) by ring]
    have hdiam_QbP : Metric.diam (triangle ![Q, b, P]) = d := by
      rw [diam_triangle, dist_comm Q b, dist_comm Q P, hdist_bP,
        max_eq_right hdist_PQ, max_eq_right hdist_bQ]
    have hdiam_QPa : Metric.diam (triangle ![Q, P, a]) = d := by
      rw [diam_triangle, dist_comm Q P, dist_comm Q a, dist_comm P a, hdist_aQ,
        max_eq_left hdist_aP, max_eq_right hdist_PQ]
    have hdiam_aQc : Metric.diam (triangle ![a, Q, c]) = d := by
      rw [diam_triangle, hdist_aQ, max_eq_left (max_le hLb_le_d hdist_Qc)]
    -- Assemble the 3-piece dissection via Dissection.bind of 2-piece + (2-piece / 1-piece)
    let D_outer : Dissection (triangle v) (fun u => u = ![a, b, Q] ∨ u = ![a, Q, c]) :=
      (Dissection.ofTwo hind_abQ hind_aQc (Or.inl rfl) (Or.inr rfl) hcov1 hdisj1).congrSet htri.symm
    refine Dissection.bind_nonempty ⟨D_outer⟩ ?_
    intro w hw hchoice
    rcases hchoice with rfl | rfl
    · exact ⟨(Dissection.ofTwo hind_QbP hind_QPa hdiam_QbP hdiam_QPa hcov2 hdisj2).congrSet htri_Qba⟩
    · exact ⟨Dissection.ofOne hind_aQc hdiam_aQc⟩

lemma small_diam_non_equilateral (v : Fin 3 → Plane) (hNE : NonEquilateral v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ d : ℝ, 0 < d → d < δ →
        Nonempty (Dissection (triangle v) (fun w => Metric.diam (triangle w) = d)) := by
  rcases tune_non_equilateral v hNE with ⟨cT, D, hcT_pos, hcT_lt_D, htune⟩
  refine ⟨(D - cT) / 2, by linarith, ?_⟩
  intro d hd_pos hd_lt
  let N : ℕ := ⌊cT / d⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hc_div_nonneg : 0 ≤ cT / d := div_nonneg hcT_pos.le hd_pos.le
  have hNd_gt : cT < (N : ℝ) * d := by
    have h1 : cT / d < (N : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one (cT / d)
    exact (div_lt_iff₀ hd_pos).mp h1
  have hNd_lt : (N : ℝ) * d < D := by
    have h1 : ((⌊cT / d⌋₊ : ℝ)) ≤ cT / d := Nat.floor_le hc_div_nonneg
    have h2 : ((⌊cT / d⌋₊ : ℝ)) * d ≤ cT := (le_div_iff₀ hd_pos).mp h1
    have h3 : (N : ℝ) * d = ((⌊cT / d⌋₊ : ℝ)) * d + d := by
      dsimp [N]; push_cast; ring
    linarith
  refine Dissection.bind_nonempty (htune ((N : ℝ) * d) hNd_gt hNd_lt) ?_
  intro u hu hdiam_u
  refine ⟨(grid_subdivide u hu N hN_pos).mono ?_⟩
  intro w _ hdiam_w
  rw [hdiam_w, hdiam_u, mul_div_cancel_left₀ d hNR_pos.ne']

end MO392596Proof

open MO392596Proof in
theorem OMA.solution : type_of% @OMA.S_mo_392596.main := by
  classical
  intro corners hint
  have hD0 : Nonempty (Dissection (convexHull ℝ (corners : Set OMA.S_mo_392596.Plane)) (fun _ => True)) :=
    ⟨triangulate_polygon corners hint⟩
  have hD1 : Nonempty (Dissection (convexHull ℝ (corners : Set OMA.S_mo_392596.Plane)) NonEquilateral) :=
    Dissection.bind_nonempty hD0 (fun v hv _ => dissect_to_non_equilateral v hv)
  rcases hD1 with ⟨D1⟩
  have hex_δ : ∀ i : Fin D1.count, ∃ δ : ℝ, 0 < δ ∧
      ∀ d : ℝ, 0 < d → d < δ →
        Nonempty (Dissection (OMA.S_mo_392596.triangle (D1.vertices i))
          (fun w => Metric.diam (OMA.S_mo_392596.triangle w) = d)) :=
    fun i => small_diam_non_equilateral (D1.vertices i) (D1.prop i)
  choose δ hδ_pos hδ_dissect using hex_δ
  have huniv_ne : (Finset.univ : Finset (Fin D1.count)).Nonempty :=
    ⟨⟨0, D1.pos⟩, Finset.mem_univ _⟩
  let Sδ : Finset ℝ := Finset.univ.image δ
  have hSδ_ne : Sδ.Nonempty := huniv_ne.image δ
  let δ_min : ℝ := Sδ.min' hSδ_ne
  have hδ_min_pos : 0 < δ_min := by
    rcases Finset.mem_image.mp (Finset.min'_mem Sδ hSδ_ne) with ⟨i, _, hi_eq⟩
    dsimp only [δ_min]
    rw [← hi_eq]
    exact hδ_pos i
  let diameter : ℝ := δ_min / 2
  have hdiam_pos : 0 < diameter := half_pos hδ_min_pos
  have hD_final : ∀ i : Fin D1.count,
      Nonempty (Dissection (OMA.S_mo_392596.triangle (D1.vertices i))
        (fun w => Metric.diam (OMA.S_mo_392596.triangle w) = diameter)) := by
    intro i
    have hle : δ_min ≤ δ i :=
      Finset.min'_le Sδ (δ i) (Finset.mem_image_of_mem δ (Finset.mem_univ i))
    exact hδ_dissect i diameter hdiam_pos (by dsimp [diameter]; linarith)
  let Dfinal := D1.bind (fun i => (hD_final i).some)
  exact ⟨Dfinal.count, Dfinal.vertices, diameter, Dfinal.pos, hdiam_pos,
    fun i => ⟨Dfinal.indep i, Dfinal.prop i⟩, Dfinal.cover, Dfinal.disjoint⟩
