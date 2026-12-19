import OMAStatements.S_mo_158500

namespace OMA.S_mo_158500

abbrev Vertex := Fin 8
abbrev IVec := Fin 3 → ℤ
abbrev Triangle := Vertex × Vertex × Vertex

def solid : Vertex → IVec :=
  ![![20856960, -3604663, 0], ![20856960, -4738121, 0],
    ![-20856960, 3604663, 0], ![-20856960, 4738121, 0],
    ![16440192, 14062409, 35334144], ![16324320, 13392439, 36261120],
    ![-16440192, -14062409, 35334144], ![-16324320, -13392439, 36261120]]

def paperOne : Vertex → IVec :=
  ![![20856960, -3604663, 0], ![20856960, -4738121, 0],
    ![7156800, 50062519, 109601280], ![7156800, 51195977, 109601280],
    ![16440192, 14062409, 35334144], ![16324320, 13392439, 36261120],
    ![11573568, 32395447, 74267136], ![11689440, 33065417, 73340160]]

def paperTwo : Vertex → IVec :=
  ![![20856960, -3604663, 0], ![20856960, -4738121, 0],
    ![-20856960, 3604663, 0], ![-20856960, 4738121, 0],
    ![20856960, 36146249, 0], ![20856960, -45531881, 0],
    ![-20856960, -36146249, 0], ![-20856960, 45531881, 0]]

def firstTriangles : Finset Triangle :=
  {(0, 1, 5), (0, 5, 4), (4, 5, 7), (5, 6, 7), (2, 3, 7), (2, 7, 6)}

def secondTriangles : Finset Triangle :=
  {(0, 1, 2), (0, 2, 3), (1, 2, 6), (1, 5, 6), (0, 3, 4), (3, 4, 7)}

def seam : Fin 8 → Vertex := ![0, 4, 7, 3, 2, 6, 5, 1]

def squaredDist (u v : IVec) : ℤ :=
  (u 0 - v 0)^2 + (u 1 - v 1)^2 + (u 2 - v 2)^2

def cross (u v : IVec) : IVec :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dot (u v : IVec) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def signed (s : Vertex → IVec) (a b c d : Vertex) : ℤ :=
  dot (cross (s b - s a) (s c - s a)) (s d - s a)

def zeroMask (s : Vertex → IVec) (a b c : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun d => signed s a b c d = 0)

def facetMasks : Finset (Finset Vertex) :=
  {{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 6, 7},
   {0, 3, 4}, {3, 4, 7}, {1, 2, 6}, {1, 5, 6}, {4, 5, 7}, {5, 6, 7}}

def orderedTriples : List Triangle := do
  let a ← List.finRange 8
  let b ← List.finRange 8
  let c ← List.finRange 8
  if a < b ∧ b < c then [(a, b, c)] else []

def supportingPlanes : Finset (Finset Vertex) :=
  ((orderedTriples.filter (fun (a,b,c) =>
    !((List.finRange 8).all fun d => signed solid a b c d == 0) &&
    (((List.finRange 8).all fun d => decide (signed solid a b c d ≤ 0)) ||
      ((List.finRange 8).all fun d => decide (0 ≤ signed solid a b c d))))).map
      (fun (a,b,c) => zeroMask solid a b c)).toFinset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem supportingPlanes_eq : supportingPlanes = facetMasks := by decide

theorem masks_card : facetMasks.card = 9 := by decide

def sameSides (paper : Vertex → IVec) (τ : Triangle) : Prop :=
  let (a,b,c) := τ
  squaredDist (paper a) (paper b) = squaredDist (solid a) (solid b) ∧
  squaredDist (paper b) (paper c) = squaredDist (solid b) (solid c) ∧
  squaredDist (paper c) (paper a) = squaredDist (solid c) (solid a)

instance (paper : Vertex → IVec) (τ : Triangle) : Decidable (sameSides paper τ) := by
  unfold sameSides
  split; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem matchingHinges :
    (∀ τ ∈ firstTriangles, sameSides paperOne τ) ∧
    (∀ τ ∈ secondTriangles, sameSides paperTwo τ) := by decide

set_option maxRecDepth 12000 in
theorem matchingSeam :
    ∀ j : Fin 8,
      squaredDist (paperOne (seam j)) (paperOne (seam (j + 1))) =
        squaredDist (paperTwo (seam j)) (paperTwo (seam (j + 1))) := by decide


abbrev RVec := Fin 3 → ℝ
abbrev EVec := EuclideanSpace ℝ (Fin 3)

def realVec (p : IVec) : RVec := fun i => p i

def rsqDist (p q : RVec) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2

theorem rsqDist_realVec (p q : IVec) :
    rsqDist (realVec p) (realVec q) = (squaredDist p q : ℝ) := by
  simp [rsqDist, realVec, squaredDist]

/-- The canonical affine map of a triangle in two independent barycentric parameters. -/
def bary (p q r : RVec) (s t : ℝ) : RVec :=
  p + s • (q - p) + t • (r - p)

lemma bary_sq (p q r : RVec) (s t v w : ℝ) :
    rsqDist (bary p q r s t) (bary p q r v w) =
      (s - v)^2 * rsqDist p q + (t - w)^2 * rsqDist p r +
      (s - v) * (t - w) * (rsqDist p q + rsqDist p r - rsqDist q r) := by
  simp [rsqDist, bary, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma euclidean_sq (x y : RVec) :
    dist (WithLp.toLp 2 x : EVec) (WithLp.toLp 2 y) ^ 2 = rsqDist x y := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, rsqDist, Real.dist_eq, sq_abs, add_assoc]

theorem simplex_isometry {paper : Vertex → IVec} {i j k : Vertex}
    (h : sameSides paper (i, j, k)) (s t v w : ℝ) :
    dist (WithLp.toLp 2 (bary (realVec (paper i)) (realVec (paper j)) (realVec (paper k)) s t) : EVec)
      (WithLp.toLp 2 (bary (realVec (paper i)) (realVec (paper j)) (realVec (paper k)) v w)) =
    dist (WithLp.toLp 2 (bary (realVec (solid i)) (realVec (solid j)) (realVec (solid k)) s t))
      (WithLp.toLp 2 (bary (realVec (solid i)) (realVec (solid j)) (realVec (solid k)) v w)) := by
  have hs : rsqDist (realVec (paper i)) (realVec (paper j)) =
      rsqDist (realVec (solid i)) (realVec (solid j)) := by
    rw [rsqDist_realVec, rsqDist_realVec]
    exact_mod_cast h.1
  have ht : rsqDist (realVec (paper j)) (realVec (paper k)) =
      rsqDist (realVec (solid j)) (realVec (solid k)) := by
    rw [rsqDist_realVec, rsqDist_realVec]
    exact_mod_cast h.2.1
  have hu : rsqDist (realVec (paper i)) (realVec (paper k)) =
      rsqDist (realVec (solid i)) (realVec (solid k)) := by
    have hz (p q : IVec) : squaredDist p q = squaredDist q p := by unfold squaredDist; ring
    rw [rsqDist_realVec, rsqDist_realVec, hz (paper i), hz (solid i)]
    exact_mod_cast h.2.2
  have hsq :
      dist (WithLp.toLp 2 (bary (realVec (paper i)) (realVec (paper j)) (realVec (paper k)) s t) : EVec)
        (WithLp.toLp 2 (bary (realVec (paper i)) (realVec (paper j)) (realVec (paper k)) v w)) ^ 2 =
      dist (WithLp.toLp 2 (bary (realVec (solid i)) (realVec (solid j)) (realVec (solid k)) s t))
        (WithLp.toLp 2 (bary (realVec (solid i)) (realVec (solid j)) (realVec (solid k)) v w)) ^ 2 := by
    rw [euclidean_sq, euclidean_sq, bary_sq, bary_sq, hs, ht, hu]
  nlinarith [dist_nonneg (x := (WithLp.toLp 2 (bary (realVec (paper i)) (realVec (paper j))
    (realVec (paper k)) s t) : EVec)) (y := WithLp.toLp 2 (bary (realVec (paper i))
    (realVec (paper j)) (realVec (paper k)) v w)),
    dist_nonneg (x := (WithLp.toLp 2 (bary (realVec (solid i)) (realVec (solid j))
    (realVec (solid k)) s t) : EVec)) (y := WithLp.toLp 2 (bary (realVec (solid i))
    (realVec (solid j)) (realVec (solid k)) v w))]

end OMA.S_mo_158500


namespace OMA.S_mo_158500.Strip

/-- Height on a segment joining the two parallel vertical lines x = 0 and x = 1. -/
def interpolate (a b x : ℝ) : ℝ := (1 - x) * a + x * b

/-- A closed strip between two interpolation graphs. The pairs represent their endpoint heights. -/
def cell (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    interpolate a.1 a.2 p.1 ≤ p.2 ∧ p.2 ≤ interpolate b.1 b.2 p.1}

/-- The edge between the two coordinate lines at the given heights. -/
def edge (a : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = interpolate a.1 a.2 p.1}

lemma interpolate_mono {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    interpolate a.1 a.2 x ≤ interpolate b.1 b.2 x := by
  unfold interpolate
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left h₁ hx.1)

lemma interpolate_strict {a b : ℝ × ℝ} (h₀ : a.1 < b.1) (h₁ : a.2 < b.2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    interpolate a.1 a.2 x < interpolate b.1 b.2 x := by
  unfold interpolate
  by_cases h : x = 0
  · simpa [h] using h₀
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr hx.2))
      (mul_lt_mul_of_pos_left h₁ (lt_of_le_of_ne hx.1 (Ne.symm h)))

lemma mem_edge_iff_point {a p : ℝ × ℝ} :
    p ∈ edge a ↔ ∃ x ∈ Set.Icc (0 : ℝ) 1, p = (x, interpolate a.1 a.2 x) := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, Prod.ext rfl hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩

lemma cell_union_three {a b c d : ℝ × ℝ}
    (hab₀ : a.1 ≤ b.1) (hab₁ : a.2 ≤ b.2)
    (hbc₀ : b.1 ≤ c.1) (hbc₁ : b.2 ≤ c.2)
    (hcd₀ : c.1 ≤ d.1) (hcd₁ : c.2 ≤ d.2) :
    (cell a b ∪ cell b c) ∪ cell c d = cell a d := by
  ext p
  simp only [Set.mem_union, cell, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨hx, ha, hb⟩ | ⟨hx, hb, hc⟩) | ⟨hx, hc, hd⟩)
    · exact ⟨hx, ha,
        hb.trans ((interpolate_mono hbc₀ hbc₁ hx).trans (interpolate_mono hcd₀ hcd₁ hx))⟩
    · exact ⟨hx, (interpolate_mono hab₀ hab₁ hx).trans hb,
        hc.trans (interpolate_mono hcd₀ hcd₁ hx)⟩
    · exact ⟨hx,
        ((interpolate_mono hab₀ hab₁ hx).trans (interpolate_mono hbc₀ hbc₁ hx)).trans hc, hd⟩
  · rintro ⟨hx, ha, hd⟩
    by_cases hb : p.2 ≤ interpolate b.1 b.2 p.1
    · exact Or.inl (Or.inl ⟨hx, ha, hb⟩)
    · by_cases hc : p.2 ≤ interpolate c.1 c.2 p.1
      · exact Or.inl (Or.inr ⟨hx, le_of_lt (lt_of_not_ge hb), hc⟩)
      · exact Or.inr ⟨hx, le_of_lt (lt_of_not_ge hc), hd⟩

lemma cell_inter_adjacent {a b c : ℝ × ℝ}
    (hab₀ : a.1 ≤ b.1) (hab₁ : a.2 ≤ b.2)
    (hbc₀ : b.1 ≤ c.1) (hbc₁ : b.2 ≤ c.2) :
    cell a b ∩ cell b c = edge b := by
  ext p
  simp only [Set.mem_inter_iff, cell, edge, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, _, hb⟩, ⟨_, hb', _⟩⟩
    exact ⟨hx, le_antisymm hb hb'⟩
  · rintro ⟨hx, hb⟩
    rw [hb]
    exact ⟨⟨hx, interpolate_mono hab₀ hab₁ hx, le_rfl⟩,
      ⟨hx, le_rfl, interpolate_mono hbc₀ hbc₁ hx⟩⟩

lemma cell_inter_separated {a b c d : ℝ × ℝ}
    (h₀ : b.1 < c.1) (h₁ : b.2 < c.2) :
    cell a b ∩ cell c d = ∅ := by
  ext p
  constructor
  · rintro ⟨⟨hx, _, h_b⟩, ⟨_, h_c, _⟩⟩
    exact (not_lt_of_ge (h_c.trans h_b)) (interpolate_strict h₀ h₁ hx)
  · intro h
    exact h.elim

/-- Between two parallel linear graphs of constant vertical distance, the strip has
an explicit parallelogram parameterization by the unit square. -/
lemma cell_eq_parametrization {a b : ℝ × ℝ} {w : ℝ} (hw : 0 < w)
    (h₀ : b.1 = a.1 + w) (h₁ : b.2 = a.2 + w) :
    cell a b =
      (fun p : ℝ × ℝ => (p.1, interpolate a.1 a.2 p.1 + w * p.2)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have h (x : ℝ) : interpolate b.1 b.2 x = interpolate a.1 a.2 x + w := by
    rw [h₀, h₁]
    unfold interpolate
    ring
  ext p
  constructor
  · rintro ⟨hx, hlow, hhigh⟩
    rw [h p.1] at hhigh
    have hy₀ : 0 ≤ (p.2 - interpolate a.1 a.2 p.1) / w :=
      div_nonneg (sub_nonneg.mpr hlow) hw.le
    have hy₁ : (p.2 - interpolate a.1 a.2 p.1) / w ≤ 1 :=
      (div_le_iff₀ hw).mpr (by linarith)
    refine ⟨(p.1, (p.2 - interpolate a.1 a.2 p.1) / w), ⟨hx, hy₀, hy₁⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change interpolate a.1 a.2 p.1 + w * ((p.2 - interpolate a.1 a.2 p.1) / w) = p.2
      field_simp [ne_of_gt hw] <;> ring
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change x ∈ Set.Icc (0 : ℝ) 1 ∧ interpolate a.1 a.2 x ≤
      interpolate a.1 a.2 x + w * y ∧
      interpolate a.1 a.2 x + w * y ≤ interpolate b.1 b.2 x
    rw [h x]
    exact ⟨hx, le_add_of_nonneg_right (mul_nonneg hw.le hy.1),
      add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hy.2 hw.le) _⟩

/-- Affine images of the three cells cover the affine image of the large strip. -/
lemma image_cell_union_three {V : Type*} (f : ℝ × ℝ → V)
    {a b c d : ℝ × ℝ} (hab₀ : a.1 ≤ b.1) (hab₁ : a.2 ≤ b.2)
    (hbc₀ : b.1 ≤ c.1) (hbc₁ : b.2 ≤ c.2)
    (hcd₀ : c.1 ≤ d.1) (hcd₁ : c.2 ≤ d.2) :
    (f '' cell a b ∪ f '' cell b c) ∪ f '' cell c d = f '' cell a d := by
  rw [← Set.image_union, ← Set.image_union,
    cell_union_three hab₀ hab₁ hbc₀ hbc₁ hcd₀ hcd₁]

/-- Any injective affine chart preserves the assertion that two cells meet in their edge. -/
lemma image_cell_inter_adjacent {V : Type*} {f : ℝ × ℝ → V} (hf : Function.Injective f)
    {a b c : ℝ × ℝ} (hab₀ : a.1 ≤ b.1) (hab₁ : a.2 ≤ b.2)
    (hbc₀ : b.1 ≤ c.1) (hbc₁ : b.2 ≤ c.2) :
    (f '' cell a b) ∩ (f '' cell b c) = f '' edge b := by
  rw [← cell_inter_adjacent hab₀ hab₁ hbc₀ hbc₁]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', h⟩⟩
    have he : x' = x := hf h
    exact ⟨x, ⟨hx, he ▸ hx'⟩, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨⟨x, h.1, rfl⟩, ⟨x, h.2, rfl⟩⟩

end OMA.S_mo_158500.Strip


namespace OMA.S_mo_158500

def nonfaces : Fin 9 → Finset Vertex :=
  ![{0, 6}, {0, 7}, {1, 7}, {2, 4}, {2, 5}, {3, 5}, {4, 6}, {1, 3, 4}, {1, 3, 6}]

def weightNumerator : Fin 9 → Vertex → ℤ :=
  ![![36448238552, 54773361387, 723679596, 723679596, 1069450960, 723679596, 90076207293, 723679596],
    ![3854754776, 6010963667, 80408844, 80408844, 461384080, 80408844, 9935926165, 80408844],
    ![2152152350460, 424666881612667, 53471881260, 53471881260, 53471881260, 14284857961548, 434765523114125, 53471881260],
    ![704554018, 306033660, 306033660, 38385521943, 18140384075, 19890022284, 306033660, 306033660],
    ![6897426464, 3123080532, 3123080532, 376287204365, 381123150335, 3123080532, 22708512900, 3123080532],
    ![28525635845, 13951465920, 13951465920, 111334238127414, 113417137406125, 13951465920, 13951465920, 3745110600216],
    ![1494, 665, 1494, 665, 665, 82296, 665, 82296],
    ![59337289184, 20497758372, 918100980, 75984257349, 75542142055, 918100980, 918100980, 918100980],
    ![20497758372, 56404599957, 78916946576, 918100980, 918100980, 918100980, 75542142055, 918100980]]

def weightDenominator : Fin 9 → ℤ :=
  ![185261976576, 20584664064, 876083302563840, 78344616960, 799508616192, 228580817633280, 170240, 235033850880, 235033850880]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem positive_weight_identity : ∀ b : Fin 9,
    (∀ i, 0 < weightNumerator b i) ∧
    (∑ i, weightNumerator b i) = weightDenominator b ∧
    ∀ j : Fin 3,
      weightDenominator b * (∑ i ∈ nonfaces b, solid i j) =
        (nonfaces b).card * (∑ i, weightNumerator b i * solid i j) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem subset_facet_of_avoids_nonfaces :
    ∀ T : Finset Vertex, (∀ b : Fin 9, ¬ nonfaces b ⊆ T) →
      ∃ M ∈ facetMasks, T ⊆ M := by decide

def rdotLin (n : RVec) : RVec →ₗ[ℝ] ℝ where
  toFun x := n 0 * x 0 + n 1 * x 1 + n 2 * x 2
  map_add' v w := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma constant_on_solid_normal (n : RVec) (c : ℝ)
    (h : ∀ i, rdotLin n (realVec (solid i)) = c) : n = 0 := by
  have h0 : n 0 * 20856960 - n 1 * 3604663 = c := by
    simpa [rdotLin, solid, realVec, sub_eq_add_neg] using h 0
  have h1 : n 0 * 20856960 - n 1 * 4738121 = c := by
    simpa [rdotLin, solid, realVec, sub_eq_add_neg] using h 1
  have h2 : -(n 0 * 20856960) + n 1 * 3604663 = c := by
    simpa [rdotLin, solid, realVec] using h 2
  have h4 : n 0 * 16440192 + n 1 * 14062409 + n 2 * 35334144 = c := by
    have hx : solid 4 0 = 16440192 := rfl
    have hy : solid 4 1 = 14062409 := rfl
    have hz : solid 4 2 = 35334144 := rfl
    simpa only [rdotLin, LinearMap.coe_mk, AddHom.coe_mk, realVec, hx, hy, hz,
      Int.cast_ofNat] using h 4
  have hn0 : n 0 = 0 := by linarith only [h0, h1, h2]
  have hn1 : n 1 = 0 := by linarith only [h0, h1]
  have hn2 : n 2 = 0 := by linarith only [h0, h4, hn0, hn1]
  funext j
  fin_cases j
  · exact hn0
  · exact hn1
  · exact hn2

theorem nonfaces_not_in_support (n : RVec) (hn : n ≠ 0) (c : ℝ)
    (ha : ∀ i, rdotLin n (realVec (solid i)) ≤ c) (b : Fin 9)
    (hb : ∀ i ∈ nonfaces b, rdotLin n (realVec (solid i)) = c) : False := by
  have h := positive_weight_identity b
  let w : Vertex → ℝ := fun i => weightNumerator b i
  let d : ℝ := weightDenominator b
  let k : ℝ := (nonfaces b).card
  have hs : (∑ i, w i) = d := by
    dsimp only [w, d]
    exact_mod_cast h.2.1
  have vecEq : d • (∑ i ∈ nonfaces b, realVec (solid i)) =
      k • (∑ i, w i • realVec (solid i)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, realVec, w, d, k]
    exact_mod_cast h.2.2 j
  have heval := congrArg (rdotLin n) vecEq
  simp only [map_smul, map_sum, smul_eq_mul] at heval
  have hsumB : (∑ i ∈ nonfaces b, rdotLin n (realVec (solid i))) = k * c := by
    rw [Finset.sum_congr rfl (fun i hi => hb i hi)]
    simp [k, nsmul_eq_mul]
  have hc : k ≠ 0 := by
    have hpos : ∀ b : Fin 9, 0 < (nonfaces b).card := by decide
    dsimp only [k]
    exact_mod_cast (hpos b).ne'
  rw [hsumB] at heval
  have hh : k * (d * c - ∑ i, w i * rdotLin n (realVec (solid i))) = 0 := by
    linear_combination heval
  have hzero : (∑ i, w i * (c - rdotLin n (realVec (solid i)))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    exact (mul_eq_zero.mp hh).resolve_left hc
  have hpos (i : Vertex) : 0 < w i := by
    dsimp only [w]
    exact_mod_cast h.1 i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hpos i).le (sub_nonneg.mpr (ha i)))).mp hzero
  apply hn
  refine constant_on_solid_normal n c fun i => ?_
  have hi := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left (hpos i).ne'
  linarith

theorem support_subset_facet (n : RVec) (hn : n ≠ 0) (c : ℝ)
    (ha : ∀ i, rdotLin n (realVec (solid i)) ≤ c) :
    ∃ M ∈ facetMasks, ∀ i, rdotLin n (realVec (solid i)) = c → i ∈ M := by
  classical
  let T := (Finset.univ : Finset Vertex).filter
    (fun i => rdotLin n (realVec (solid i)) = c)
  have ht (b : Fin 9) : ¬ nonfaces b ⊆ T := by
    intro hb
    exact nonfaces_not_in_support n hn c ha b
      (fun i hi => (Finset.mem_filter.mp (hb hi)).2)
  obtain ⟨M, hm, hsub⟩ := subset_facet_of_avoids_nonfaces T ht
  exact ⟨M, hm, fun i hi => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

end OMA.S_mo_158500


open scoped BigOperators

namespace OMA.S_mo_158500.HullBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite convex hull meets a supporting hyperplane in the convex hull
of precisely those vertices on the hyperplane. -/
theorem convexHull_inter_support (s : Finset E) (L : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ v ∈ s, L v ≤ c) :
    convexHull ℝ (↑s : Set E) ∩ {x | L x = c} =
      convexHull ℝ ((↑s : Set E) ∩ {x | L x = c}) := by
  classical
  let t := s.filter (fun v => L v = c)
  have hsets : (↑t : Set E) = (↑s : Set E) ∩ {x | L x = c} := by
    ext x
    simp [t]
  have hts : t ⊆ s := Finset.filter_subset _ _
  rw [← hsets]
  ext x
  constructor
  · rintro ⟨hx, hxeq⟩
    change L x = c at hxeq
    obtain ⟨w, hw₀, hw₁, hwvec⟩ := Finset.mem_convexHull'.mp hx
    have hwval : ∑ v ∈ s, w v * L v = L x := by
      rw [← hwvec]
      simp [map_sum, smul_eq_mul]
    have hdeficit : ∑ v ∈ s, w v * (c - L v) = 0 := by
      rw [show (∑ v ∈ s, w v * (c - L v)) =
        (∑ v ∈ s, w v) * c - ∑ v ∈ s, w v * L v by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]]
      rw [hw₁, one_mul, hwval, hxeq, sub_self]
    have hnonneg (v : E) (hv : v ∈ s) : 0 ≤ w v * (c - L v) :=
      mul_nonneg (hw₀ v hv) (sub_nonneg.mpr (hle v hv))
    have hz (v : E) (hv : v ∈ s) (hvt : v ∉ t) : w v = 0 := by
      have hneq : L v ≠ c := fun he => hvt (Finset.mem_filter.mpr ⟨hv, he⟩)
      have hvle : w v * (c - L v) ≤ ∑ u ∈ s, w u * (c - L u) :=
        Finset.single_le_sum hnonneg hv
      rw [hdeficit] at hvle
      exact (mul_eq_zero.mp (le_antisymm hvle (hnonneg v hv))).resolve_right
        (sub_ne_zero.mpr hneq.symm)
    refine Finset.mem_convexHull'.mpr ⟨w, fun v hv => hw₀ v (hts hv), ?_, ?_⟩
    · calc
        ∑ v ∈ t, w v = ∑ v ∈ s, w v := Finset.sum_subset hts hz
        _ = 1 := hw₁
    · calc
        ∑ v ∈ t, w v • v = ∑ v ∈ s, w v • v := by
          apply Finset.sum_subset hts
          intro v hv hvt
          rw [hz v hv hvt, zero_smul]
        _ = x := hwvec
  · intro hx
    have hxbig : x ∈ convexHull ℝ (↑s : Set E) :=
      convexHull_mono (show (↑t : Set E) ⊆ (↑s : Set E) from hts) hx
    refine ⟨hxbig, ?_⟩
    change L x = c
    obtain ⟨w, _, hw₁, hwvec⟩ := Finset.mem_convexHull'.mp hx
    calc
      L x = ∑ v ∈ t, w v * L v := by
        rw [← hwvec]
        simp [map_sum, smul_eq_mul]
      _ = ∑ v ∈ t, w v * c := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [(Finset.mem_filter.mp hv).2]
      _ = c := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- Two supporting faces of the same finite convex hull meet in the hull
of their common vertices. -/
theorem convexHull_support_inter_support (s : Finset E)
    (L M : E →ₗ[ℝ] ℝ) (c d : ℝ)
    (hL : ∀ v ∈ s, L v ≤ c) (hM : ∀ v ∈ s, M v ≤ d) :
    convexHull ℝ ((↑s : Set E) ∩ {x | L x = c}) ∩
      convexHull ℝ ((↑s : Set E) ∩ {x | M x = d}) =
      convexHull ℝ ((↑s : Set E) ∩ ({x | L x = c} ∩ {x | M x = d})) := by
  classical
  let t := s.filter (fun v => L v = c)
  have ht : (↑t : Set E) = (↑s : Set E) ∩ {x | L x = c} := by
    ext x
    simp [t]
  have hMt (v : E) (hv : v ∈ t) : M v ≤ d := hM v (Finset.mem_filter.mp hv).1
  rw [← convexHull_inter_support s L c hL, ← convexHull_inter_support s M d hM]
  calc
    (convexHull ℝ (↑s : Set E) ∩ {x | L x = c}) ∩
        (convexHull ℝ (↑s : Set E) ∩ {x | M x = d}) =
      (convexHull ℝ (↑s : Set E) ∩ {x | L x = c}) ∩ {x | M x = d} := by
        ext x
        constructor
        · rintro ⟨hx, _, hm⟩
          exact ⟨hx, hm⟩
        · rintro ⟨hx, hm⟩
          exact ⟨hx, hx.1, hm⟩
    _ = convexHull ℝ (↑t : Set E) ∩ {x | M x = d} := by
      rw [convexHull_inter_support s L c hL, ht]
    _ = convexHull ℝ ((↑s : Set E) ∩ ({x | L x = c} ∩ {x | M x = d})) := by
      rw [convexHull_inter_support t M d hMt, ht, Set.inter_assoc]


/-- Indexed version: the vertices need not be distinct. -/
theorem convexHull_range_inter_support {ι : Type*} [Fintype ι] (vertices : ι → E)
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ i, L (vertices i) ≤ c) :
    convexHull ℝ (Set.range vertices) ∩ {x | L x = c} =
      convexHull ℝ (vertices '' {i | L (vertices i) = c}) := by
  classical
  let s := Finset.univ.image vertices
  have hs : (↑s : Set E) = Set.range vertices := by
    ext x
    simp [s]
  have hL : ∀ p ∈ s, L p ≤ c := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := (Finset.mem_image.mp hp : ∃ i ∈ Finset.univ, vertices i = p)
    exact hle i
  have hr : ((Set.range vertices) ∩ {x | L x = c}) =
      vertices '' {i | L (vertices i) = c} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  simpa only [hs, hr] using convexHull_inter_support s L c hL

end OMA.S_mo_158500.HullBridge


namespace OMA.S_mo_158500

def foldedVertex (i : Vertex) : RVec := realVec (solid i)

def solidHull : Set RVec := convexHull ℝ (Set.range foldedVertex)

def facetAt : Fin 9 → Finset Vertex :=
  ![{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 6, 7}, {0, 3, 4}, {3, 4, 7}, {1, 2, 6}, {1, 5, 6}, {4, 5, 7}, {5, 6, 7}]

def normalAt : Fin 9 → IVec :=
  ![![0, 0, -1],
    ![8, 0, 1],
    ![-8, 0, 1],
    ![8, 40, -19],
    ![-440, 536, 323],
    ![-8, -40, -19],
    ![440, -536, 323],
    ![-107139512, 130594560, 80994511],
    ![107139512, -130594560, 80994511]]

def offsetAt : Fin 9 → ℤ :=
  ![0, 166855680, 166855680, 22669160, 11716695256, 22669160, 11716695256, 2936951682712320, 2936951682712320]

theorem facetAt_range : (Finset.univ.image facetAt) = facetMasks := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem normal_certificate : ∀ f : Fin 9, normalAt f ≠ 0 ∧
    ∀ i : Vertex, dot (normalAt f) (solid i) ≤ offsetAt f ∧
      (dot (normalAt f) (solid i) = offsetAt f ↔ i ∈ facetAt f) := by decide

theorem rdot_cast (a b : IVec) : rdotLin (realVec a) (realVec b) = (dot a b : ℝ) := by
  change (a 0 : ℝ) * (b 0 : ℝ) + (a 1 : ℝ) * (b 1 : ℝ) + (a 2 : ℝ) * (b 2 : ℝ) =
    (dot a b : ℝ)
  simp [dot]

def facetRegion (f : Fin 9) : Set RVec :=
  convexHull ℝ (foldedVertex '' (facetAt f : Set Vertex))

theorem facetRegion_eq (f : Fin 9) :
    facetRegion f = solidHull ∩
      {x | rdotLin (realVec (normalAt f)) x = (offsetAt f : ℝ)} := by
  have hb (i : Vertex) : rdotLin (realVec (normalAt f)) (foldedVertex i) ≤
      (offsetAt f : ℝ) := by
    rw [foldedVertex, rdot_cast]
    exact_mod_cast (normal_certificate f).2 i |>.1
  rw [facetRegion, solidHull,
    HullBridge.convexHull_range_inter_support _ _ _ hb]
  congr 2
  ext i
  change i ∈ facetAt f ↔ rdotLin (realVec (normalAt f)) (foldedVertex i) = (offsetAt f : ℝ)
  rw [foldedVertex, rdot_cast]
  exact ((normal_certificate f).2 i |>.2).symm.trans Int.cast_inj.symm

theorem linear_functional_coordinates (f : RVec →ₗ[ℝ] ℝ) :
    ∃ n : RVec, f = rdotLin n := by
  let b := Pi.basisFun ℝ (Fin 3)
  let n : RVec := fun i => f (b i)
  refine ⟨n, ?_⟩
  refine DFunLike.ext _ _ fun x => ?_
  have hh : (∑ i, x i • b i) = x := by
    simpa [b] using b.sum_repr x
  calc
    f x = f (∑ i, x i • b i) := congrArg f hh.symm
    _ = rdotLin n x := by
      change f (∑ i, x i • b i) = n 0 * x 0 + n 1 * x 1 + n 2 * x 2
      simp [map_sum, Fin.sum_univ_succ, smul_eq_mul, mul_comm, add_assoc, n]

theorem solid_interior_nonempty : (interior solidHull).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  let S := affineSpan ℝ (Set.range foldedVertex)
  have hv (i : Vertex) : foldedVertex i ∈ S := subset_affineSpan ℝ _ ⟨i, rfl⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨foldedVertex 0, hv 0⟩).mp
  apply top_le_iff.mp
  intro x _
  let u := foldedVertex 2 - foldedVertex 0
  let v := foldedVertex 1 - foldedVertex 0
  let w := foldedVertex 4 - foldedVertex 0
  have hu : u ∈ S.direction := AffineSubspace.vsub_mem_direction (hv 2) (hv 0)
  have hv' : v ∈ S.direction := AffineSubspace.vsub_mem_direction (hv 1) (hv 0)
  have hw : w ∈ S.direction := AffineSubspace.vsub_mem_direction (hv 4) (hv 0)
  let s₂ := x 2 / 35334144
  let s₀ := (x 0 + 4416768 * s₂) / (-41713920)
  let s₁ := (x 1 - 7209326 * s₀ - 17667072 * s₂) / (-1133458)
  have hexp : x = s₀ • u + s₁ • v + s₂ • w := by
    funext i
    fin_cases i
    · change x 0 = s₀ * u 0 + s₁ * v 0 + s₂ * w 0
      have hu₀ : u 0 = -41713920 := by
        change (solid 2 0 : ℝ) - (solid 0 0 : ℝ) = -41713920
        rw [show solid 2 0 = (-20856960) from rfl, show solid 0 0 = 20856960 from rfl]
        norm_num
      have hv₀ : v 0 = 0 := by
        change (solid 1 0 : ℝ) - (solid 0 0 : ℝ) = 0
        rw [show solid 1 0 = 20856960 from rfl, show solid 0 0 = 20856960 from rfl]
        norm_num
      have hw₀ : w 0 = -4416768 := by
        change (solid 4 0 : ℝ) - (solid 0 0 : ℝ) = -4416768
        rw [show solid 4 0 = 16440192 from rfl, show solid 0 0 = 20856960 from rfl]
        norm_num
      rw [hu₀, hv₀, hw₀]
      dsimp only [s₀]
      ring
    · change x 1 = s₀ * u 1 + s₁ * v 1 + s₂ * w 1
      have hu₁ : u 1 = 7209326 := by
        change (solid 2 1 : ℝ) - (solid 0 1 : ℝ) = 7209326
        rw [show solid 2 1 = 3604663 from rfl, show solid 0 1 = (-3604663) from rfl]
        norm_num
      have hv₁ : v 1 = -1133458 := by
        change (solid 1 1 : ℝ) - (solid 0 1 : ℝ) = -1133458
        rw [show solid 1 1 = (-4738121) from rfl, show solid 0 1 = (-3604663) from rfl]
        norm_num
      have hw₁ : w 1 = 17667072 := by
        change (solid 4 1 : ℝ) - (solid 0 1 : ℝ) = 17667072
        rw [show solid 4 1 = 14062409 from rfl, show solid 0 1 = (-3604663) from rfl]
        norm_num
      rw [hu₁, hv₁, hw₁]
      dsimp only [s₁]
      ring
    · change x 2 = s₀ * u 2 + s₁ * v 2 + s₂ * w 2
      have hu₂ : u 2 = 0 := by
        change (solid 2 2 : ℝ) - (solid 0 2 : ℝ) = 0
        rw [show solid 2 2 = 0 from rfl, show solid 0 2 = 0 from rfl]
        norm_num
      have hv₂ : v 2 = 0 := by
        change (solid 1 2 : ℝ) - (solid 0 2 : ℝ) = 0
        rw [show solid 1 2 = 0 from rfl, show solid 0 2 = 0 from rfl]
        norm_num
      have hw₂ : w 2 = 35334144 := by
        change (solid 4 2 : ℝ) - (solid 0 2 : ℝ) = 35334144
        rw [show solid 4 2 = 35334144 from rfl, show solid 0 2 = 0 from rfl]
        norm_num
      rw [hu₂, hv₂, hw₂]
      dsimp only [s₂]
      ring
  rw [hexp]
  exact S.direction.add_mem (S.direction.add_mem (S.direction.smul_mem s₀ hu)
    (S.direction.smul_mem s₁ hv')) (S.direction.smul_mem s₂ hw)

theorem frontier_subset_facets : frontier solidHull ⊆ ⋃ f, facetRegion f := by
  have closed : IsClosed solidHull := (Set.finite_range foldedVertex).isClosed_convexHull ℝ
  intro x hx
  change x ∈ closure solidHull ∧ x ∉ interior solidHull at hx
  have hx₁ : x ∈ solidHull := by simpa [closed.closure_eq] using hx.1
  obtain ⟨L, hL, hh⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (Set.range foldedVertex)) hx.2 solid_interior_nonempty
  obtain ⟨n, hn⟩ := linear_functional_coordinates L.toLinearMap
  have hn₀ : n ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro y
    calc
      L y = rdotLin n y := DFunLike.congr_fun hn y
      _ = 0 := by simp [hz, rdotLin]
  have hle (i : Vertex) : rdotLin n (foldedVertex i) ≤ rdotLin n x := by
    rw [← hn]
    exact hh _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨M, hM, hsub⟩ := support_subset_facet n hn₀ (rdotLin n x) hle
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (facetAt_range.symm ▸ hM :
    M ∈ (Finset.univ : Finset (Fin 9)).image facetAt)
  apply Set.mem_iUnion.mpr
  refine ⟨f, convexHull_mono (Set.image_mono (fun i hi => hsub i hi)) ?_⟩
  change x ∈ convexHull ℝ (foldedVertex '' {i | rdotLin n (foldedVertex i) = rdotLin n x})
  rw [← HullBridge.convexHull_range_inter_support _ _ _ hle]
  exact ⟨hx₁, rfl⟩


theorem facet_subset_frontier (f : Fin 9) : facetRegion f ⊆ frontier solidHull := by
  let n := realVec (normalAt f)
  let c : ℝ := offsetAt f
  let L := (rdotLin n).toContinuousLinearMap
  have hn₀ : n ≠ 0 := by
    intro h
    apply (normal_certificate f).1
    funext i
    have hi := congrFun h i
    change (normalAt f i : ℝ) = 0 at hi
    exact_mod_cast hi
  have hnval : L n ≠ 0 := by
    intro hz
    change n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 0 at hz
    have h (j : Fin 3) : n j * n j = 0 := by
      have h0 := mul_self_nonneg (n 0)
      have h1 := mul_self_nonneg (n 1)
      have h2 := mul_self_nonneg (n 2)
      fin_cases j
      · change n 0 * n 0 = 0
        linarith only [h0, h1, h2, hz]
      · change n 1 * n 1 = 0
        linarith only [h0, h1, h2, hz]
      · change n 2 * n 2 = 0
        linarith only [h0, h1, h2, hz]
    exact hn₀ (funext fun j => (mul_eq_zero.mp (h j)).elim id id)
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨(y / L n) • n, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnval]
  have hle (i : Vertex) : L (foldedVertex i) ≤ c := by
    change rdotLin n (foldedVertex i) ≤ (offsetAt f : ℝ)
    rw [foldedVertex, rdot_cast]
    exact_mod_cast (normal_certificate f).2 i |>.1
  have hk : solidHull ⊆ {x | L x ≤ c} := convexHull_min
    (by rintro _ ⟨i, rfl⟩; exact hle i)
    (convex_halfSpace_le L.toLinearMap.isLinear c)
  intro x hx
  rw [facetRegion_eq] at hx
  change x ∈ closure solidHull ∧ x ∉ interior solidHull
  refine ⟨subset_closure hx.1, ?_⟩
  intro hi
  have himage : L '' interior solidHull ⊆ Set.Iic c := by
    rintro _ ⟨y, hy, rfl⟩
    exact hk (interior_subset hy)
  have hh : c ∈ interior (Set.Iic c) := interior_maximal himage
    (L.isOpenMap hsurj _ isOpen_interior) ⟨x, hi, hx.2⟩
  rw [interior_Iic] at hh
  exact (lt_irrefl c) hh

theorem frontier_eq_facets : frontier solidHull = ⋃ f, facetRegion f :=
  frontier_subset_facets.antisymm (Set.iUnion_subset facet_subset_frontier)

end OMA.S_mo_158500


namespace OMA.S_mo_158500.Strip

private lemma interpolate_mix (a b x y s t : ℝ) (hst : s + t = 1) :
    interpolate a b (s * x + t * y) =
      s * interpolate a b x + t * interpolate a b y := by
  rw [show t = 1 - s by linarith]
  unfold interpolate
  ring

lemma convex_cell (a b : ℝ × ℝ) : Convex ℝ (cell a b) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨⟨hp₀, hp₁⟩, hpl, hpu⟩ := hp
  obtain ⟨⟨hq₀, hq₁⟩, hql, hqu⟩ := hq
  change (0 ≤ s * p.1 + t * q.1 ∧ s * p.1 + t * q.1 ≤ 1) ∧
    interpolate a.1 a.2 (s * p.1 + t * q.1) ≤ s * p.2 + t * q.2 ∧
    s * p.2 + t * q.2 ≤ interpolate b.1 b.2 (s * p.1 + t * q.1)
  rw [interpolate_mix _ _ _ _ _ _ hst, interpolate_mix _ _ _ _ _ _ hst]
  refine ⟨⟨add_nonneg (mul_nonneg hs hp₀) (mul_nonneg ht hq₀), ?_⟩, ?_, ?_⟩
  · calc
      s * p.1 + t * q.1 ≤ s * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ hs) (mul_le_mul_of_nonneg_left hq₁ ht)
      _ = 1 := by simpa only [mul_one] using hst
  · exact add_le_add (mul_le_mul_of_nonneg_left hpl hs) (mul_le_mul_of_nonneg_left hql ht)
  · exact add_le_add (mul_le_mul_of_nonneg_left hpu hs) (mul_le_mul_of_nonneg_left hqu ht)

private lemma interpolate_point_eq_combo (a b x : ℝ) :
    (1 - x) • ((0 : ℝ), a) + x • ((1 : ℝ), b) = (x, interpolate a b x) := by
  apply Prod.ext
  · change (1 - x) * 0 + x * 1 = x
    ring
  · rfl

private lemma convex_mem_interpolate {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {a b x : ℝ} (ha : (0, a) ∈ S) (hb : (1, b) ∈ S)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (x, interpolate a b x) ∈ S := by
  rw [← interpolate_point_eq_combo]
  exact hS ha hb (sub_nonneg.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)

/-- The edge in strip coordinates is the usual closed segment. -/
theorem edge_eq_segment (a : ℝ × ℝ) :
    edge a = segment ℝ (0, a.1) (1, a.2) := by
  rw [segment_eq_image]
  ext p
  rw [mem_edge_iff_point]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, interpolate_point_eq_combo a.1 a.2 x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, interpolate_point_eq_combo a.1 a.2 x⟩

private lemma convex_mem_vertical {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {x lo hi y : ℝ} (hl : (x, lo) ∈ S) (hu : (x, hi) ∈ S)
    (hlo : lo ≤ y) (hhi : y ≤ hi) : (x, y) ∈ S := by
  by_cases he : lo = hi
  · have hy : y = lo := by linarith
    simpa only [hy] using hl
  · have hwidth : 0 < hi - lo := by
      have hle : lo ≤ hi := hlo.trans hhi
      exact sub_pos.mpr (lt_of_le_of_ne hle he)
    let u := (y - lo) / (hi - lo)
    have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo) hwidth.le
    have hu₁ : u ≤ 1 := (div_le_iff₀ hwidth).mpr (by linarith)
    have hprod : u * (hi - lo) = y - lo := by
      dsimp [u]
      field_simp [ne_of_gt hwidth] <;> ring
    have h := hS hl hu (sub_nonneg.mpr hu₁) hu₀ (by ring : (1 - u) + u = 1)
    have hcomb : (1 - u) • (x, lo) + u • (x, hi) = (x, y) := by
      apply Prod.ext
      · change (1 - u) * x + u * x = x
        ring
      · change (1 - u) * lo + u * hi = y
        calc
          (1 - u) * lo + u * hi = lo + u * (hi - lo) := by ring
          _ = y := by rw [hprod]; ring
    exact hcomb ▸ h

/-- A strip cut by two parallel coordinate lines is the hull of its four endpoints.
Repeated endpoints are allowed. -/
theorem cell_eq_convexHull {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    cell a b =
      convexHull ℝ ({(0, a.1), (0, b.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(0, a.1), (0, b.1), (1, a.2), (1, b.2)}
  change cell a b = convexHull ℝ V
  have hv₀ : (0, a.1) ∈ V := by simp [V]
  have hv₁ : (0, b.1) ∈ V := by simp [V]
  have hv₂ : (1, a.2) ∈ V := by simp [V]
  have hv₃ : (1, b.2) ∈ V := by simp [V]
  apply le_antisymm
  · rintro ⟨x, y⟩ ⟨hx, hy₀, hy₁⟩
    have hc := convex_convexHull ℝ V
    have hsub := subset_convexHull ℝ V
    exact convex_mem_vertical hc
      (convex_mem_interpolate hc (hsub hv₀) (hsub hv₂) hx)
      (convex_mem_interpolate hc (hsub hv₁) (hsub hv₃) hx) hy₀ hy₁
  · apply convexHull_min _ (convex_cell a b)
    intro p hp
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals norm_num [cell, interpolate, Set.mem_Icc, h₀, h₁]

private lemma cell_below_diagonal {a b : ℝ × ℝ} (h₁ : a.2 ≤ b.2) :
    cell a (a.1, b.2) =
      convexHull ℝ ({(0, a.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) := by
  rw [cell_eq_convexHull (a := a) (b := (a.1, b.2)) le_rfl h₁]
  apply congrArg (fun V : Set (ℝ × ℝ) => convexHull ℝ V)
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma cell_above_diagonal {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) :
    cell (a.1, b.2) b =
      convexHull ℝ ({(0, a.1), (0, b.1), (1, b.2)} : Set (ℝ × ℝ)) := by
  rw [cell_eq_convexHull (a := (a.1, b.2)) (b := b) h₀ le_rfl]
  apply congrArg (fun V : Set (ℝ × ℝ) => convexHull ℝ V)
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The two closed triangles obtained by cutting a strip along the lower-left to
upper-right diagonal. -/
theorem cell_diagonal_union {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    convexHull ℝ ({(0, a.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(0, a.1), (0, b.1), (1, b.2)} : Set (ℝ × ℝ)) = cell a b := by
  rw [← cell_below_diagonal (a := a) (b := b) h₁,
    ← cell_above_diagonal (a := a) (b := b) h₀]
  let d := (a.1, b.2)
  ext p
  constructor
  · rintro (⟨hx, hl, hu⟩ | ⟨hx, hl, hu⟩)
    · exact ⟨hx, hl, hu.trans (interpolate_mono (a := d) (b := b) h₀ le_rfl hx)⟩
    · exact ⟨hx, (interpolate_mono (a := a) (b := d) le_rfl h₁ hx).trans hl, hu⟩
  · rintro ⟨hx, hl, hu⟩
    rcases le_total p.2 (interpolate d.1 d.2 p.1) with h | h
    · exact Or.inl ⟨hx, hl, h⟩
    · exact Or.inr ⟨hx, h, hu⟩

/-- The triangles meet precisely on their diagonal edge. -/
theorem cell_diagonal_inter {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    convexHull ℝ ({(0, a.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({(0, a.1), (0, b.1), (1, b.2)} : Set (ℝ × ℝ)) = edge (a.1, b.2) := by
  rw [← cell_below_diagonal (a := a) (b := b) h₁,
    ← cell_above_diagonal (a := a) (b := b) h₀]
  exact cell_inter_adjacent (a := a) (b := (a.1, b.2)) (c := b) le_rfl h₁ h₀ le_rfl

/-- The intersection described using the standard Mathlib segment. -/
theorem cell_diagonal_inter_segment {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    convexHull ℝ ({(0, a.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({(0, a.1), (0, b.1), (1, b.2)} : Set (ℝ × ℝ)) =
      segment ℝ (0, a.1) (1, b.2) := by
  rw [cell_diagonal_inter h₀ h₁, edge_eq_segment]


theorem cell_other_diagonal_union {a b : ℝ × ℝ} (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    convexHull ℝ ({(0, a.1), (1, a.2), (0, b.1)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(0, b.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) = cell a b := by
  let d := (b.1, a.2)
  have hlo : cell a d =
      convexHull ℝ ({(0, a.1), (1, a.2), (0, b.1)} : Set (ℝ × ℝ)) := by
    rw [cell_eq_convexHull (a := a) (b := d) h₀ le_rfl]
    congr 1
    ext p
    simp only [d, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hhi : cell d b =
      convexHull ℝ ({(0, b.1), (1, a.2), (1, b.2)} : Set (ℝ × ℝ)) := by
    rw [cell_eq_convexHull (a := d) (b := b) le_rfl h₁]
    congr 1
    ext p
    simp only [d, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hlo, ← hhi]
  ext p
  constructor
  · rintro (⟨hx, hl, hu⟩ | ⟨hx, hl, hu⟩)
    · exact ⟨hx, hl, hu.trans (interpolate_mono (a := d) (b := b) le_rfl h₁ hx)⟩
    · exact ⟨hx, (interpolate_mono (a := a) (b := d) h₀ le_rfl hx).trans hl, hu⟩
  · rintro ⟨hx, hl, hu⟩
    rcases le_total p.2 (interpolate d.1 d.2 p.1) with h | h
    · exact Or.inl ⟨hx, hl, h⟩
    · exact Or.inr ⟨hx, h, hu⟩

end OMA.S_mo_158500.Strip


namespace OMA.S_mo_158500

abbrev PaperCoord := ℝ × ℝ

def chart (o u v : RVec) : PaperCoord →ᵃ[ℝ] RVec :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v).toAffineMap +
    AffineMap.const ℝ PaperCoord o

lemma chart_eval (o u v : RVec) (p : PaperCoord) (j : Fin 3) :
    chart o u v p j = p.1 * u j + p.2 * v j + o j := rfl

def fromParameters (o u v : IVec) (p : ℤ × ℤ) : IVec :=
  p.1 • u + p.2 • v + o

def coordReal (p : ℤ × ℤ) : PaperCoord := (p.1, p.2)

lemma chart_cast (o u v : IVec) (p : ℤ × ℤ) :
    chart (realVec o) (realVec u) (realVec v) (coordReal p) = realVec (fromParameters o u v p) := by
  funext j
  change (p.1 : ℝ) * u j + (p.2 : ℝ) * v j + o j =
    (fromParameters o u v p j : ℝ)
  simp [fromParameters, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]

def base₁ : IVec := ![20856960, -3604663, 0]
def shift₁ : IVec := ![0, -1133458, 0]
def height₁ : IVec := ![-1, 4, 8]

def base₂ : IVec := ![20856960, 0, 0]
def shift₂ : IVec := ![-41713920, 0, 0]
def height₂ : IVec := ![0, 1, 0]

def chartOne := chart (realVec base₁) (realVec shift₁) (realVec height₁)
def chartTwo := chart (realVec base₂) (realVec shift₂) (realVec height₂)

def paramsOne : Vertex → ℤ × ℤ :=
  ![(0, 0), (1, 0), (1, 13700160), (0, 13700160), (0, 4416768),
    (1, 4532640), (1, 9283392), (0, 9167520)]

def paramsTwo : Vertex → ℤ × ℤ :=
  ![(0, -3604663), (0, -4738121), (1, 3604663), (1, 4738121),
    (0, 36146249), (0, -45531881), (1, -36146249), (1, 45531881)]

set_option maxRecDepth 12000 in
theorem chart_parameters_int :
    (∀ (i : Vertex) (j : Fin 3), fromParameters base₁ shift₁ height₁ (paramsOne i) j = paperOne i j) ∧
    (∀ (i : Vertex) (j : Fin 3), fromParameters base₂ shift₂ height₂ (paramsTwo i) j = paperTwo i j) := by
  decide

theorem chart_parameters :
    (∀ i, chartOne (coordReal (paramsOne i)) = realVec (paperOne i)) ∧
    (∀ i, chartTwo (coordReal (paramsTwo i)) = realVec (paperTwo i)) := by
  constructor
  · intro i
    rw [chartOne, chart_cast]
    exact congrArg realVec (funext (chart_parameters_int.1 i))
  · intro i
    rw [chartTwo, chart_cast]
    exact congrArg realVec (funext (chart_parameters_int.2 i))

lemma chartOne_injective : Function.Injective chartOne := by
  intro p q h
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp only [chartOne, chart_eval, realVec] at h₁ h₂
  rw [show shift₁ 1 = -1133458 from rfl, show height₁ 1 = 4 from rfl,
    show base₁ 1 = -3604663 from rfl] at h₁
  rw [show shift₁ 2 = 0 from rfl, show height₁ 2 = 8 from rfl,
    show base₁ 2 = 0 from rfl] at h₂
  norm_num at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

lemma chartTwo_injective : Function.Injective chartTwo := by
  intro p q h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [chartTwo, chart_eval, realVec] at h₀ h₁
  rw [show shift₂ 0 = -41713920 from rfl, show height₂ 0 = 0 from rfl,
    show base₂ 0 = 20856960 from rfl] at h₀
  rw [show shift₂ 1 = 0 from rfl, show height₂ 1 = 1 from rfl,
    show base₂ 1 = 0 from rfl] at h₁
  norm_num at h₀ h₁
  exact Prod.ext (by linarith) (by linarith)

def sheetOne : Set RVec := chartOne '' Strip.cell (0, 0) (13700160, 13700160)

def sheetTwo : Set RVec := chartTwo '' Strip.cell (-45531881, -36146249) (36146249, 45531881)

theorem sheetOne_convex : Convex ℝ sheetOne :=
  (Strip.convex_cell _ _).affine_image chartOne

theorem sheetTwo_convex : Convex ℝ sheetTwo :=
  (Strip.convex_cell _ _).affine_image chartTwo

theorem sheetOne_square_image :
    sheetOne = chartOne '' ((fun p : PaperCoord => (p.1, 13700160 * p.2)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  unfold sheetOne
  rw [Strip.cell_eq_parametrization (w := 13700160) (by norm_num) (by norm_num) (by norm_num)]
  simp [Strip.interpolate]

theorem sheetTwo_square_image :
    sheetTwo = chartTwo '' ((fun p : PaperCoord =>
      (p.1, Strip.interpolate (-45531881) (-36146249) p.1 + 81678130 * p.2)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  unfold sheetTwo
  rw [Strip.cell_eq_parametrization (w := 81678130) (by norm_num) (by norm_num) (by norm_num)]

theorem sheetOne_three_cells :
    (chartOne '' Strip.cell (0, 0) (4416768, 4532640) ∪
      chartOne '' Strip.cell (4416768, 4532640) (9167520, 9283392)) ∪
      chartOne '' Strip.cell (9167520, 9283392) (13700160, 13700160) = sheetOne :=
  Strip.image_cell_union_three chartOne (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem sheetTwo_three_cells :
    (chartTwo '' Strip.cell (-45531881, -36146249) (-4738121, 3604663) ∪
      chartTwo '' Strip.cell (-4738121, 3604663) (-3604663, 4738121)) ∪
      chartTwo '' Strip.cell (-3604663, 4738121) (36146249, 45531881) = sheetTwo :=
  Strip.image_cell_union_three chartTwo (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def triangleVertices : Triangle → Finset Vertex
  | (a,b,c) => {a,b,c}

def firstAtlas : Fin 6 → Triangle :=
  ![(0, 1, 5), (0, 5, 4), (4, 5, 7), (5, 6, 7), (2, 3, 7), (2, 7, 6)]

def firstSeparators : Fin 6 → Fin 6 → IVec × ℤ :=
  ![![(0, 0), (![0, 18130560, -8498551], -65354558801280), (![0, 9297024, -4081783], -23500196375424), (![0, 0, 1], 36261120), (![0, 18130560, -8498551], -44572561032960), (![0, 18130560, -8498551], -54585003080448)],
    ![(0, 0), (0, 0), (![0, 27264, 19705], 1079656826496), (![0, -531648, 299161], 3727849510848), (![0, 27264, 19705], 1713160104192), (![0, 27264, 19705], 1713160104192)],
    ![(0, 0), (0, 0), (0, 0), (![0, -1090560, 578617], 6376042195200), (![0, -408960, 771209], 43038158517120), (![0, -531648, 299161], 4361352788544)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (![0, 9297024, -4081783], 8051357113728), (![0, 27264, 19705], 2346663381888)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![0, -18130560, 8498551], 23790563264640)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]

def secondAtlas : Fin 6 → Triangle :=
  ![(0, 1, 2), (0, 2, 3), (1, 2, 6), (1, 5, 6), (0, 3, 4), (3, 4, 7)]

def secondSeparators : Fin 6 → Fin 6 → IVec × ℤ :=
  ![![(0, 0), (![212039, 1226880, 0], 0), (![-1, -5, 0], 2833645), (![-212039, -1226880, 0], 1390616951040), (![91483, 490752, 0], 139061695104), (![212039, 1226880, 0], 695308475520)],
    ![(0, 0), (0, 0), (![-91483, -490752, 0], 139061695104), (![-212039, -1226880, 0], 695308475520), (![1, 5, 0], 2833645), (![212039, 1226880, 0], 1390616951040)],
    ![(0, 0), (0, 0), (0, 0), (![64, -85, 0], 1737585725), (![1, 5, 0], 0), (![1, 5, 0], 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (![-64, 85, 0], -1689413760), (![-64, 85, 0], 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![-64, 85, 0], 1737585725)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]

def solidAtlas : Fin 12 → Triangle :=
  ![(0, 1, 5), (0, 5, 4), (4, 5, 7), (5, 6, 7), (2, 3, 7), (2, 7, 6), (0, 1, 2), (0, 2, 3), (1, 2, 6), (1, 5, 6), (0, 3, 4), (3, 4, 7)]

def solidSeparators : Fin 12 → Fin 12 → IVec × ℤ :=
  ![![(0, 0), (![0, 18130560, -8498551], -65354558801280), (![-7600707032, 8906548992, -4860436493], -181040830665798912), (![-2728, 0, 2071], 30564034560), (![-8, 0, -1], -36261120), (![-8, 0, -1], -36261120), (![-1064, 0, -1357], -22191805440), (![714808, 4907520, -2364409], -2781233902080), (![-296550632, -1305400320, 574826843], 0), (![103431608, -131521536, 78689719], 2780433862465536), (![8349342, 44747040, -20621441], 12843892672800), (![-74185698616, 86845382400, -49981271617], -1812376887856631040)],
    ![(0, 0), (0, 0), (![-55991704, 26118912, 11878427], -133505490876672), (![10260568, -13059456, 7812299], 275881539075456), (![-8, 0, -1], -36261120), (![-8, 0, -1], -36261120), (![-1813056, -9065280, 3739279], -5137557069120), (![-84228, -68160, -59791], -1511046196800), (![-3626112, -18130560, 8045287], 0), (![488389278, -607373760, 355242829], 12719909679148800), (![1696312, 9815040, -4695481], 0), (![-77123621752, 86845382400, -50348512009], -1825693435779790080)],
    ![(0, 0), (0, 0), (0, 0), (![13392439, -16324320, 0], 0), (![37415576, -47166720, -29412703], -1045643968185600), (![101779752, -129667584, -80994511], -2861871714883584), (![107139512, -130594560, -80994511], -2821152788674560), (![107139512, -130594560, -80994511], -2895164513068800), (![107139512, -130594560, -80994511], -2861871714883584), (![25136792, -30208512, -6230347], -220143978067968), (![-67605032072, 82405167360, -52367844599], -1802997502330755840), (![-69975645896, 85241713920, 51328631233], 1861944038459500800)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (![-7600707032, 8906548992, 4860436493], 181040830665798912), (![-55991704, 26118912, -11878427], 133505490876672), (![-107139512, 130594560, -80994511], -2895164513068800), (![-107139512, 130594560, -80994511], -2821152788674560), (![67605032072, -82405167360, -52367844599], -1802997502330755840), (![69975645896, -85241713920, 51328631233], 1861944038459500800), (![-107139512, 130594560, -80994511], -2861871714883584), (![-25136792, 30208512, -6230347], -220143978067968)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![0, -18130560, -8498551], -65354558801280), (![-714808, -4907520, -2364409], -2781233902080), (![1064, 0, -1357], -22191805440), (![-8349342, -44747040, -20621441], 12843892672800), (![74185698616, -86845382400, -49981271617], -1812376887856631040), (![296550632, 1305400320, 574826843], 0), (![-103431608, 131521536, 78689719], 2780433862465536)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![84228, 68160, -59791], -1511046196800), (![1813056, 9065280, 3739279], -5137557069120), (![-1696312, -9815040, -4695481], 0), (![77123621752, -86845382400, -50348512009], -1825693435779790080), (![3626112, 18130560, 8045287], 0), (![-488389278, 607373760, 355242829], 12719909679148800)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![212039, 1226880, 0], 0), (![-17667072, -88335360, -39125651], 50062210237440), (![-225609496, -1305400320, 665303461], 1479616435906560), (![1646694, 8833536, -4069249], 2503110511872), (![1696312, 9815040, 4695481], 5562467804160)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![-1646694, -8833536, -4069249], 2503110511872), (![-1696312, -9815040, 4695481], 5562467804160), (![17667072, 88335360, -39125651], 50062210237440), (![225609496, 1305400320, 665303461], 1479616435906560)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![380728, 84200, 424099], 7541878878680), (![8, 40, 19], 0), (![8, 40, 19], 0)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![-440, 536, -323], -11412928512), (![-440, 536, -323], -11712341760)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (![-380728, -84200, 424099], 7541878878680)],
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]

def separatorsCorrect {n : ℕ} (p : Vertex → IVec) (atlas : Fin n → Triangle)
    (table : Fin n → Fin n → IVec × ℤ) : Prop :=
  ∀ i j : Fin n, i < j → ∀ k : Vertex,
    let (v, d) := table i j
    let left := triangleVertices (atlas i)
    let right := triangleVertices (atlas j)
    (k ∈ left → (dot v (p k) ≤ d ∧ (dot v (p k) = d ↔ k ∈ right))) ∧
    (k ∈ right → d ≤ dot v (p k))

instance {n : ℕ} (p : Vertex → IVec) (atlas : Fin n → Triangle)
    (table : Fin n → Fin n → IVec × ℤ) : Decidable (separatorsCorrect p atlas table) := by
  unfold separatorsCorrect
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem separators_checked :
    separatorsCorrect paperOne firstAtlas firstSeparators ∧
    separatorsCorrect paperTwo secondAtlas secondSeparators ∧
    separatorsCorrect solid solidAtlas solidSeparators := by decide

def patchHull (p : Vertex → IVec) (A : Finset Vertex) : Set RVec :=
  convexHull ℝ ((realVec ∘ p) '' (A : Set Vertex))

theorem patchHull_inter_of_support (p : Vertex → IVec) (A B : Finset Vertex)
    (L : RVec →ₗ[ℝ] ℝ) (c : ℝ)
    (ha : ∀ k ∈ A, L (realVec (p k)) ≤ c ∧ (L (realVec (p k)) = c ↔ k ∈ B))
    (hb : ∀ k ∈ B, c ≤ L (realVec (p k))) :
    patchHull p A ∩ patchHull p B = patchHull p (A ∩ B) := by
  classical
  let Q : Vertex → RVec := realVec ∘ p
  let s := A.image Q
  have hs : (s : Set RVec) = Q '' (A : Set Vertex) := by ext x; simp [s]
  have hsle : ∀ x ∈ s, L x ≤ c := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact (ha k hk).1
  have hB : patchHull p B ⊆ {x | c ≤ L x} :=
    convexHull_min (by rintro _ ⟨k, hk, rfl⟩; exact hb k hk)
      (convex_halfSpace_ge L.isLinear c)
  have hA : patchHull p A ⊆ {x | L x ≤ c} :=
    convexHull_min (by rintro _ ⟨k, hk, rfl⟩; exact (ha k hk).1)
      (convex_halfSpace_le L.isLinear c)
  have hc : Q '' (↑(A ∩ B) : Set Vertex) = (s : Set RVec) ∩ {x | L x = c} := by
    rw [hs]
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hka, hkb⟩ := Finset.mem_inter.mp hk
      exact ⟨⟨k, hka, rfl⟩, (ha k hka).2.mpr hkb⟩
    · rintro ⟨⟨k, hk, rfl⟩, hkeq⟩
      exact ⟨k, Finset.mem_inter.mpr ⟨hk, (ha k hk).2.mp hkeq⟩, rfl⟩
  apply le_antisymm
  · rintro x ⟨hax, hbx⟩
    change x ∈ convexHull ℝ (Q '' (↑(A ∩ B) : Set Vertex))
    rw [hc, ← HullBridge.convexHull_inter_support s L c hsle, hs]
    exact ⟨hax, le_antisymm (hA hax) (hB hbx)⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono (fun k hk => (Finset.mem_inter.mp hk).1)) hx,
      convexHull_mono (Set.image_mono (fun k hk => (Finset.mem_inter.mp hk).2)) hx⟩

theorem atlas_patch_intersection {n : ℕ} (p : Vertex → IVec) (atlas : Fin n → Triangle)
    (table : Fin n → Fin n → IVec × ℤ) (h : separatorsCorrect p atlas table)
    (i j : Fin n) :
    patchHull p (triangleVertices (atlas i)) ∩ patchHull p (triangleVertices (atlas j)) =
      patchHull p (triangleVertices (atlas i) ∩ triangleVertices (atlas j)) := by
  wlog hij : i ≤ j generalizing i j with H
  · rw [Set.inter_comm, Finset.inter_comm]
    exact H j i (le_of_not_ge hij)
  obtain hin | rfl := hij.lt_or_eq
  · let v := (table i j).1
    let d := (table i j).2
    apply patchHull_inter_of_support _ _ _ (rdotLin (realVec v)) (d : ℝ)
    · intro k hk
      obtain ⟨hle, heq⟩ := (h i j hin k).1 hk
      rw [rdot_cast]
      exact ⟨by exact_mod_cast hle, by exact_mod_cast heq⟩
    · intro k hk
      have hle := (h i j hin k).2 hk
      rw [rdot_cast]
      exact_mod_cast hle
  · rw [Set.inter_self, Finset.inter_self]

end OMA.S_mo_158500


namespace OMA.S_mo_158500.Pasting

open Set

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous on a finite union of closed subsets if continuous on each subset. -/
theorem continuousOn_iUnion_of_closed [Finite ι] (S : ι → Set X) (f : X → Y)
    (hclosed : ∀ i, IsClosed (S i)) (hcont : ∀ i, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i, S i) := by
  apply continuousOn_iff_isClosed.mpr
  intro T hT
  let V := ⋃ i, S i ∩ f ⁻¹' T
  have hV : IsClosed V :=
    isClosed_iUnion_of_finite (fun i => (hcont i).preimage_isClosed_of_isClosed (hclosed i) hT)
  have heq : f ⁻¹' T ∩ (⋃ i, S i) = V := by
    ext x
    constructor
    · rintro ⟨hxT, hxS⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxS
      exact mem_iUnion.mpr ⟨i, hi, hxT⟩
    · intro hx
      obtain ⟨i, hi, hxT⟩ := mem_iUnion.mp hx
      exact ⟨hxT, mem_iUnion.mpr ⟨i, hi⟩⟩
  have hsub : V ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact ⟨V, hV, heq.trans (inter_eq_left.mpr hsub).symm⟩

/-- Paste finitely many continuous local functions on closed subsets.
The value outside the union is supplied explicitly. -/
theorem exists_closed_paste [Finite ι] (S : ι → Set X) (g : ι → X → Y) (outside : Y)
    (hclosed : ∀ i, IsClosed (S i)) (hcont : ∀ i, ContinuousOn (g i) (S i))
    (hagree : ∀ i j, EqOn (g i) (g j) (S i ∩ S j)) :
    ∃ f : X → Y, (∀ i, EqOn f (g i) (S i)) ∧ ContinuousOn f (⋃ i, S i) := by
  classical
  let f (x : X) : Y := if h : ∃ i, x ∈ S i then g (Classical.choose h) x else outside
  have hf (i : ι) : EqOn f (g i) (S i) := by
    intro x hx
    have h : ∃ i, x ∈ S i := ⟨i, hx⟩
    dsimp only [f]
    rw [dif_pos h]
    exact hagree _ _ ⟨Classical.choose_spec h, hx⟩
  refine ⟨f, hf, continuousOn_iUnion_of_closed S f hclosed ?_⟩
  intro i
  exact (hcont i).congr (hf i)

/-- A continuous surjection from a compact space to a Hausdorff space
identifies its quotient by equal fibers with the target. -/
theorem exists_fiber_quotient_homeomorph [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hfs : Function.Surjective f) :
    ∃ e : Quotient (Setoid.ker f) ≃ₜ Y,
      ∀ x : X, e (Quotient.mk (Setoid.ker f) x) = f x := by
  classical
  let g : Quotient (Setoid.ker f) → Y :=
    Quotient.lift f (fun _ _ h => h)
  have hg : Continuous g := hf.quotient_lift (s := Setoid.ker f) (fun _ _ h => h)
  have hinj : Function.Injective g := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y hxy
    exact Quotient.sound hxy
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hfs y
    exact ⟨Quotient.mk (Setoid.ker f) x, rfl⟩
  let equiv := Equiv.ofBijective g ⟨hinj, hsurj⟩
  have hEquiv : Continuous equiv := hg
  exact ⟨hEquiv.homeoOfEquivCompactToT2, fun _ => rfl⟩

end OMA.S_mo_158500.Pasting


namespace OMA.S_mo_158500

abbrev Axes := Fin 3 × Fin 3

def determinantAt (a b c : RVec) (k : Axes) : ℝ :=
  (b k.1 - a k.1) * (c k.2 - a k.2) - (b k.2 - a k.2) * (c k.1 - a k.1)

def determinantInt (a b c : IVec) (k : Axes) : ℤ :=
  (b k.1 - a k.1) * (c k.2 - a k.2) - (b k.2 - a k.2) * (c k.1 - a k.1)

lemma determinant_cast (a b c : IVec) (k : Axes) :
    determinantAt (realVec a) (realVec b) (realVec c) k = (determinantInt a b c k : ℝ) := by
  simp [determinantAt, realVec, determinantInt]

def atlasAxes (p : Vertex → IVec) : Triangle → Axes
  | (a,b,c) =>
    if determinantInt (p a) (p b) (p c) (0,1) ≠ 0 then (0,1)
    else if determinantInt (p a) (p b) (p c) (0,2) ≠ 0 then (0,2) else (1,2)

def chosenDeterminant (p : Vertex → IVec) : Triangle → ℤ
  | (a,b,c) => determinantInt (p a) (p b) (p c) (atlasAxes p (a,b,c))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem atlas_regular :
    (∀ i, chosenDeterminant paperOne (firstAtlas i) ≠ 0) ∧
    (∀ i, chosenDeterminant paperTwo (secondAtlas i) ≠ 0) ∧
    (∀ i, chosenDeterminant solid (solidAtlas i) ≠ 0) := by decide

noncomputable def coordinateLinear (a b c : RVec) (k : Axes) : RVec →ₗ[ℝ] PaperCoord where
  toFun x :=
    ((x k.1 * (c k.2 - a k.2) - x k.2 * (c k.1 - a k.1)) / determinantAt a b c k,
      ((b k.1 - a k.1) * x k.2 - (b k.2 - a k.2) * x k.1) / determinantAt a b c k)
  map_add' x y := by
    apply Prod.ext <;> dsimp
    all_goals simp only [Pi.add_apply, div_eq_mul_inv]; ring
  map_smul' t x := by
    apply Prod.ext <;> dsimp
    all_goals simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

noncomputable def triangleCoords (a b c : RVec) (k : Axes) : RVec →ᵃ[ℝ] PaperCoord :=
  (coordinateLinear a b c k).toAffineMap +
    AffineMap.const ℝ RVec (-(coordinateLinear a b c k a))

lemma triangleCoords_apply (a b c : RVec) (k : Axes) (x : RVec) :
    triangleCoords a b c k x = coordinateLinear a b c k (x - a) := by
  change coordinateLinear a b c k x + -(coordinateLinear a b c k a) = _
  rw [map_sub, sub_eq_add_neg]

lemma triangleCoords_bary (a b c : RVec) (k : Axes)
    (h : determinantAt a b c k ≠ 0) (s t : ℝ) :
    triangleCoords a b c k (bary a b c s t) = (s,t) := by
  rw [triangleCoords_apply]
  apply Prod.ext
  · change ((bary a b c s t k.1 - a k.1) * (c k.2 - a k.2) -
      (bary a b c s t k.2 - a k.2) * (c k.1 - a k.1)) / determinantAt a b c k = s
    apply (div_eq_iff h).mpr
    simp only [bary, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, determinantAt]
    ring
  · change ((b k.1 - a k.1) * (bary a b c s t k.2 - a k.2) -
      (b k.2 - a k.2) * (bary a b c s t k.1 - a k.1)) / determinantAt a b c k = t
    apply (div_eq_iff h).mpr
    simp only [bary, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, determinantAt]
    ring

noncomputable def mapPatch (p q : Vertex → IVec) : Triangle → RVec →ᵃ[ℝ] RVec
  | (a,b,c) =>
    let x := realVec (q a)
    (chart x (realVec (q b) - x) (realVec (q c) - x)).comp
      (triangleCoords (realVec (p a)) (realVec (p b)) (realVec (p c)) (atlasAxes p (a,b,c)))

lemma mapPatch_bary (p q : Vertex → IVec) (a b c : Vertex)
    (h : chosenDeterminant p (a,b,c) ≠ 0) (s t : ℝ) :
    mapPatch p q (a,b,c) (bary (realVec (p a)) (realVec (p b)) (realVec (p c)) s t) =
      bary (realVec (q a)) (realVec (q b)) (realVec (q c)) s t := by
  have hh : determinantAt (realVec (p a)) (realVec (p b)) (realVec (p c))
      (atlasAxes p (a,b,c)) ≠ 0 := by
    rw [determinant_cast]
    exact_mod_cast h
  simp only [mapPatch, AffineMap.comp_apply, triangleCoords_bary _ _ _ _ hh]
  funext j
  simp [chart_eval, bary, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bary_zero_zero (a b c : RVec) : bary a b c 0 0 = a := by simp [bary]
lemma bary_one_zero (a b c : RVec) : bary a b c 1 0 = b := by simp [bary, add_comm]
lemma bary_zero_one (a b c : RVec) : bary a b c 0 1 = c := by simp [bary, add_comm]

lemma mapPatch_vertex (p q : Vertex → IVec) (τ : Triangle)
    (h : chosenDeterminant p τ ≠ 0) (i : Vertex) (hi : i ∈ triangleVertices τ) :
    mapPatch p q τ (realVec (p i)) = realVec (q i) := by
  obtain ⟨a,b,c⟩ := τ
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hi | hi | hi
  · subst i
    simpa only [bary_zero_zero] using mapPatch_bary p q a b c h 0 0
  · subst i
    simpa only [bary_one_zero] using mapPatch_bary p q a b c h 1 0
  · subst i
    simpa only [bary_zero_one] using mapPatch_bary p q a b c h 0 1

lemma patch_eqOn_of_vertices (p : Vertex → IVec) (A : Finset Vertex)
    (f g : RVec →ᵃ[ℝ] RVec) (h : ∀ k ∈ A, f (realVec (p k)) = g (realVec (p k))) :
    Set.EqOn f g (patchHull p A) := by
  have hf : Set.EqOn f g ((realVec ∘ p) '' (A : Set Vertex)) := by
    rintro _ ⟨k,hk,rfl⟩
    exact h k hk
  intro x hx
  exact AffineMap.eqOn_affineSpan hf (convexHull_subset_affineSpan _ hx)

lemma mapPatch_image (p q : Vertex → IVec) (τ : Triangle)
    (h : chosenDeterminant p τ ≠ 0) :
    mapPatch p q τ '' patchHull p (triangleVertices τ) = patchHull q (triangleVertices τ) := by
  rw [patchHull, AffineMap.image_convexHull, patchHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨k,hk,rfl⟩, rfl⟩
    exact ⟨k,hk,mapPatch_vertex p q τ h k hk |>.symm⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_, ⟨k,hk,rfl⟩, mapPatch_vertex p q τ h k hk⟩

lemma mapPatch_inverse (p q : Vertex → IVec) (τ : Triangle)
    (hp : chosenDeterminant p τ ≠ 0) (hq : chosenDeterminant q τ ≠ 0) :
    Set.EqOn ((mapPatch q p τ).comp (mapPatch p q τ)) (AffineMap.id ℝ RVec)
      (patchHull p (triangleVertices τ)) := by
  apply patch_eqOn_of_vertices
  intro k hk
  rw [AffineMap.comp_apply, mapPatch_vertex p q τ hp k hk, mapPatch_vertex q p τ hq k hk]
  rfl

theorem atlas_pieces_compatible {n : ℕ} (p q : Vertex → IVec) (atlas : Fin n → Triangle)
    (table : Fin n → Fin n → IVec × ℤ) (hseparate : separatorsCorrect p atlas table)
    (hregular : ∀ i, chosenDeterminant p (atlas i) ≠ 0) (i j : Fin n) :
    Set.EqOn (mapPatch p q (atlas i)) (mapPatch p q (atlas j))
      (patchHull p (triangleVertices (atlas i)) ∩ patchHull p (triangleVertices (atlas j))) := by
  rw [atlas_patch_intersection p atlas table hseparate]
  apply patch_eqOn_of_vertices
  intro k hk
  obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hk
  rw [mapPatch_vertex p q _ (hregular i) k hi, mapPatch_vertex p q _ (hregular j) k hj]

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def geometricTriangle {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c : V) : Set V := convexHull ℝ ({a,b,c} : Set V)

lemma chart_image_triangle (f : PaperCoord →ᵃ[ℝ] RVec) (a b c : PaperCoord) :
    f '' geometricTriangle a b c = geometricTriangle (f a) (f b) (f c) := by
  rw [geometricTriangle, geometricTriangle, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]

lemma patch_vertices (p : Vertex → IVec) (a b c : Vertex) :
    patchHull p (triangleVertices (a,b,c)) =
      geometricTriangle (realVec (p a)) (realVec (p b)) (realVec (p c)) := by
  unfold geometricTriangle patchHull triangleVertices
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, by simp, rfl⟩
    · exact ⟨b, by simp, rfl⟩
    · exact ⟨c, by simp, rfl⟩


theorem first_atlas_covers : (⋃ i, patchHull paperOne (triangleVertices (firstAtlas i))) = sheetOne := by
  have hA : chartOne (0, 0) = realVec (paperOne 0) := by
    have h := chart_parameters.1 0
    rw [show paramsOne 0 = (0, 0) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hB : chartOne (1, 0) = realVec (paperOne 1) := by
    have h := chart_parameters.1 1
    rw [show paramsOne 1 = (1, 0) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hC : chartOne (1, 13700160) = realVec (paperOne 2) := by
    have h := chart_parameters.1 2
    rw [show paramsOne 2 = (1, 13700160) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hD : chartOne (0, 13700160) = realVec (paperOne 3) := by
    have h := chart_parameters.1 3
    rw [show paramsOne 3 = (0, 13700160) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hE : chartOne (0, 4416768) = realVec (paperOne 4) := by
    have h := chart_parameters.1 4
    rw [show paramsOne 4 = (0, 4416768) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hF : chartOne (1, 4532640) = realVec (paperOne 5) := by
    have h := chart_parameters.1 5
    rw [show paramsOne 5 = (1, 4532640) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hG : chartOne (1, 9283392) = realVec (paperOne 6) := by
    have h := chart_parameters.1 6
    rw [show paramsOne 6 = (1, 9283392) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hH : chartOne (0, 9167520) = realVec (paperOne 7) := by
    have h := chart_parameters.1 7
    rw [show paramsOne 7 = (0, 9167520) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have ht0 : geometricTriangle (realVec (paperOne 0)) (realVec (paperOne 1)) (realVec (paperOne 5)) = patchHull paperOne (triangleVertices (firstAtlas 0)) := by
    rw [show firstAtlas 0 = (0, 1, 5) from rfl, patch_vertices]
  have ht1 : geometricTriangle (realVec (paperOne 0)) (realVec (paperOne 4)) (realVec (paperOne 5)) = patchHull paperOne (triangleVertices (firstAtlas 1)) := by
    rw [show firstAtlas 1 = (0, 5, 4) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hc0 : patchHull paperOne (triangleVertices (firstAtlas 0)) ∪
      patchHull paperOne (triangleVertices (firstAtlas 1)) =
        chartOne '' Strip.cell (0, 0) (4416768, 4532640) := by
    have h := congrArg (fun s : Set PaperCoord => chartOne '' s)
      (Strip.cell_diagonal_union (a := (0, 0)) (b := (4416768, 4532640)) (by norm_num) (by norm_num))
    change chartOne '' (geometricTriangle (0, 0) (1, 0) (1, 4532640) ∪
      geometricTriangle (0, 0) (0, 4416768) (1, 4532640)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hA, hB, hE, hF, ht0, ht1] at h
    exact h
  have ht2 : geometricTriangle (realVec (paperOne 4)) (realVec (paperOne 5)) (realVec (paperOne 7)) = patchHull paperOne (triangleVertices (firstAtlas 2)) := by
    rw [show firstAtlas 2 = (4, 5, 7) from rfl, patch_vertices]
  have ht3 : geometricTriangle (realVec (paperOne 7)) (realVec (paperOne 5)) (realVec (paperOne 6)) = patchHull paperOne (triangleVertices (firstAtlas 3)) := by
    rw [show firstAtlas 3 = (5, 6, 7) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hc1 : patchHull paperOne (triangleVertices (firstAtlas 2)) ∪
      patchHull paperOne (triangleVertices (firstAtlas 3)) =
        chartOne '' Strip.cell (4416768, 4532640) (9167520, 9283392) := by
    have h := congrArg (fun s : Set PaperCoord => chartOne '' s)
      (Strip.cell_other_diagonal_union (a := (4416768, 4532640)) (b := (9167520, 9283392)) (by norm_num) (by norm_num))
    change chartOne '' (geometricTriangle (0, 4416768) (1, 4532640) (0, 9167520) ∪
      geometricTriangle (0, 9167520) (1, 4532640) (1, 9283392)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hE, hF, hG, hH, ht2, ht3] at h
    exact h
  have ht5 : geometricTriangle (realVec (paperOne 7)) (realVec (paperOne 6)) (realVec (paperOne 2)) = patchHull paperOne (triangleVertices (firstAtlas 5)) := by
    rw [show firstAtlas 5 = (2, 7, 6) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have ht4 : geometricTriangle (realVec (paperOne 7)) (realVec (paperOne 3)) (realVec (paperOne 2)) = patchHull paperOne (triangleVertices (firstAtlas 4)) := by
    rw [show firstAtlas 4 = (2, 3, 7) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hc2 : patchHull paperOne (triangleVertices (firstAtlas 5)) ∪
      patchHull paperOne (triangleVertices (firstAtlas 4)) =
        chartOne '' Strip.cell (9167520, 9283392) (13700160, 13700160) := by
    have h := congrArg (fun s : Set PaperCoord => chartOne '' s)
      (Strip.cell_diagonal_union (a := (9167520, 9283392)) (b := (13700160, 13700160)) (by norm_num) (by norm_num))
    change chartOne '' (geometricTriangle (0, 9167520) (1, 9283392) (1, 13700160) ∪
      geometricTriangle (0, 9167520) (0, 13700160) (1, 13700160)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hC, hD, hG, hH, ht5, ht4] at h
    exact h
  ext x
  rw [← sheetOne_three_cells, ← hc0, ← hc1, ← hc2]
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr (Or.inl hi))
    · exact Or.inl (Or.inr (Or.inr hi))
    · exact Or.inr (Or.inr hi)
    · exact Or.inr (Or.inl hi)
  · rintro (((h0 | h1) | (h2 | h3)) | (h4 | h5))
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨5, h4⟩
    · exact ⟨4, h5⟩

theorem second_atlas_covers : (⋃ i, patchHull paperTwo (triangleVertices (secondAtlas i))) = sheetTwo := by
  have hA : chartTwo (0, -3604663) = realVec (paperTwo 0) := by
    have h := chart_parameters.2 0
    rw [show paramsTwo 0 = (0, -3604663) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hB : chartTwo (0, -4738121) = realVec (paperTwo 1) := by
    have h := chart_parameters.2 1
    rw [show paramsTwo 1 = (0, -4738121) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hC : chartTwo (1, 3604663) = realVec (paperTwo 2) := by
    have h := chart_parameters.2 2
    rw [show paramsTwo 2 = (1, 3604663) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hD : chartTwo (1, 4738121) = realVec (paperTwo 3) := by
    have h := chart_parameters.2 3
    rw [show paramsTwo 3 = (1, 4738121) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hE : chartTwo (0, 36146249) = realVec (paperTwo 4) := by
    have h := chart_parameters.2 4
    rw [show paramsTwo 4 = (0, 36146249) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hF : chartTwo (0, -45531881) = realVec (paperTwo 5) := by
    have h := chart_parameters.2 5
    rw [show paramsTwo 5 = (0, -45531881) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hG : chartTwo (1, -36146249) = realVec (paperTwo 6) := by
    have h := chart_parameters.2 6
    rw [show paramsTwo 6 = (1, -36146249) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have hH : chartTwo (1, 45531881) = realVec (paperTwo 7) := by
    have h := chart_parameters.2 7
    rw [show paramsTwo 7 = (1, 45531881) from rfl] at h
    norm_num [coordReal] at h
    exact h
  have ht3 : geometricTriangle (realVec (paperTwo 5)) (realVec (paperTwo 6)) (realVec (paperTwo 1)) = patchHull paperTwo (triangleVertices (secondAtlas 3)) := by
    rw [show secondAtlas 3 = (1, 5, 6) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have ht2 : geometricTriangle (realVec (paperTwo 1)) (realVec (paperTwo 6)) (realVec (paperTwo 2)) = patchHull paperTwo (triangleVertices (secondAtlas 2)) := by
    rw [show secondAtlas 2 = (1, 2, 6) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hc0 : patchHull paperTwo (triangleVertices (secondAtlas 3)) ∪
      patchHull paperTwo (triangleVertices (secondAtlas 2)) =
        chartTwo '' Strip.cell (-45531881, -36146249) (-4738121, 3604663) := by
    have h := congrArg (fun s : Set PaperCoord => chartTwo '' s)
      (Strip.cell_other_diagonal_union (a := (-45531881, -36146249)) (b := (-4738121, 3604663)) (by norm_num) (by norm_num))
    change chartTwo '' (geometricTriangle (0, -45531881) (1, -36146249) (0, -4738121) ∪
      geometricTriangle (0, -4738121) (1, -36146249) (1, 3604663)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hB, hC, hF, hG, ht3, ht2] at h
    exact h
  have ht0 : geometricTriangle (realVec (paperTwo 1)) (realVec (paperTwo 2)) (realVec (paperTwo 0)) = patchHull paperTwo (triangleVertices (secondAtlas 0)) := by
    rw [show secondAtlas 0 = (0, 1, 2) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have ht1 : geometricTriangle (realVec (paperTwo 0)) (realVec (paperTwo 2)) (realVec (paperTwo 3)) = patchHull paperTwo (triangleVertices (secondAtlas 1)) := by
    rw [show secondAtlas 1 = (0, 2, 3) from rfl, patch_vertices]
  have hc1 : patchHull paperTwo (triangleVertices (secondAtlas 0)) ∪
      patchHull paperTwo (triangleVertices (secondAtlas 1)) =
        chartTwo '' Strip.cell (-4738121, 3604663) (-3604663, 4738121) := by
    have h := congrArg (fun s : Set PaperCoord => chartTwo '' s)
      (Strip.cell_other_diagonal_union (a := (-4738121, 3604663)) (b := (-3604663, 4738121)) (by norm_num) (by norm_num))
    change chartTwo '' (geometricTriangle (0, -4738121) (1, 3604663) (0, -3604663) ∪
      geometricTriangle (0, -3604663) (1, 3604663) (1, 4738121)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hA, hB, hC, hD, ht0, ht1] at h
    exact h
  have ht4 : geometricTriangle (realVec (paperTwo 0)) (realVec (paperTwo 3)) (realVec (paperTwo 4)) = patchHull paperTwo (triangleVertices (secondAtlas 4)) := by
    rw [show secondAtlas 4 = (0, 3, 4) from rfl, patch_vertices]
  have ht5 : geometricTriangle (realVec (paperTwo 4)) (realVec (paperTwo 3)) (realVec (paperTwo 7)) = patchHull paperTwo (triangleVertices (secondAtlas 5)) := by
    rw [show secondAtlas 5 = (3, 4, 7) from rfl, patch_vertices]
    unfold geometricTriangle
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hc2 : patchHull paperTwo (triangleVertices (secondAtlas 4)) ∪
      patchHull paperTwo (triangleVertices (secondAtlas 5)) =
        chartTwo '' Strip.cell (-3604663, 4738121) (36146249, 45531881) := by
    have h := congrArg (fun s : Set PaperCoord => chartTwo '' s)
      (Strip.cell_other_diagonal_union (a := (-3604663, 4738121)) (b := (36146249, 45531881)) (by norm_num) (by norm_num))
    change chartTwo '' (geometricTriangle (0, -3604663) (1, 4738121) (0, 36146249) ∪
      geometricTriangle (0, 36146249) (1, 4738121) (1, 45531881)) = _ at h
    rw [Set.image_union, chart_image_triangle, chart_image_triangle, hA, hD, hE, hH, ht4, ht5] at h
    exact h
  ext x
  rw [← sheetTwo_three_cells, ← hc0, ← hc1, ← hc2]
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inr (Or.inl hi))
    · exact Or.inl (Or.inr (Or.inr hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (((h0 | h1) | (h2 | h3)) | (h4 | h5))
    · exact ⟨3, h0⟩
    · exact ⟨2, h1⟩
    · exact ⟨0, h2⟩
    · exact ⟨1, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩

end OMA.S_mo_158500


namespace OMA.S_mo_158500

private def solidPatch (i : Fin 12) : Set RVec :=
  patchHull solid (triangleVertices (solidAtlas i))

private def geometricQuadrilateral {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c d : V) : Set V := convexHull ℝ ({a, b, c, d} : Set V)

private lemma chart_image_quad (f : PaperCoord →ᵃ[ℝ] RVec) (a b c d : PaperCoord) :
    f '' geometricQuadrilateral a b c d = geometricQuadrilateral (f a) (f b) (f c) (f d) := by
  rw [geometricQuadrilateral, geometricQuadrilateral, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma chart_quad_diagonal (f : PaperCoord →ᵃ[ℝ] RVec) (a b : PaperCoord)
    (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    geometricQuadrilateral (f (0, a.1)) (f (0, b.1)) (f (1, a.2)) (f (1, b.2)) =
      geometricTriangle (f (0, a.1)) (f (1, a.2)) (f (1, b.2)) ∪
        geometricTriangle (f (0, a.1)) (f (0, b.1)) (f (1, b.2)) := by
  have h := congrArg (fun s : Set PaperCoord => f '' s)
    ((Strip.cell_eq_convexHull (a := a) (b := b) h₀ h₁).symm.trans
      (Strip.cell_diagonal_union (a := a) (b := b) h₀ h₁).symm)
  change f '' geometricQuadrilateral (0, a.1) (0, b.1) (1, a.2) (1, b.2) =
    f '' (geometricTriangle (0, a.1) (1, a.2) (1, b.2) ∪
      geometricTriangle (0, a.1) (0, b.1) (1, b.2)) at h
  rwa [chart_image_quad, Set.image_union, chart_image_triangle, chart_image_triangle] at h

private lemma chart_quad_other_diagonal (f : PaperCoord →ᵃ[ℝ] RVec) (a b : PaperCoord)
    (h₀ : a.1 ≤ b.1) (h₁ : a.2 ≤ b.2) :
    geometricQuadrilateral (f (0, a.1)) (f (0, b.1)) (f (1, a.2)) (f (1, b.2)) =
      geometricTriangle (f (0, a.1)) (f (1, a.2)) (f (0, b.1)) ∪
        geometricTriangle (f (0, b.1)) (f (1, a.2)) (f (1, b.2)) := by
  have h := congrArg (fun s : Set PaperCoord => f '' s)
    ((Strip.cell_eq_convexHull (a := a) (b := b) h₀ h₁).symm.trans
      (Strip.cell_other_diagonal_union (a := a) (b := b) h₀ h₁).symm)
  change f '' geometricQuadrilateral (0, a.1) (0, b.1) (1, a.2) (1, b.2) =
    f '' (geometricTriangle (0, a.1) (1, a.2) (0, b.1) ∪
      geometricTriangle (0, b.1) (1, a.2) (1, b.2)) at h
  rwa [chart_image_quad, Set.image_union, chart_image_triangle, chart_image_triangle] at h

private lemma facet_quad_as (i : Fin 9) (a b c d : Vertex)
    (h : facetAt i = {a, b, c, d}) :
    facetRegion i =
      geometricQuadrilateral (foldedVertex a) (foldedVertex b) (foldedVertex c) (foldedVertex d) := by
  simp only [facetRegion, h, geometricQuadrilateral, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton]

private lemma patch_triangle_as (i : Fin 12) (a b c : Vertex)
    (h : triangleVertices (solidAtlas i) = triangleVertices (a, b, c)) :
    solidPatch i =
      geometricTriangle (foldedVertex a) (foldedVertex b) (foldedVertex c) := by
  simpa only [solidPatch, h, foldedVertex] using patch_vertices solid a b c

private lemma chart_solid_cast (o u v : IVec) (p : ℤ × ℤ) (i : Vertex)
    (h : ∀ j : Fin 3, fromParameters o u v p j = solid i j) :
    chart (realVec o) (realVec u) (realVec v) (coordReal p) = foldedVertex i := by
  rw [chart_cast, foldedVertex, funext h]

/-- The bottom face splits along its actual atlas diagonal AC. -/
private theorem solid_facet_abcd :
    facetRegion 0 = solidPatch 6 ∪ solidPatch 7 := by
  have hA : chartTwo (0, -3604663) = foldedVertex 0 := by
    have h := chart_solid_cast base₂ shift₂ height₂ (0, -3604663) 0 (by decide)
    simpa [chartTwo, coordReal] using h
  have hB : chartTwo (0, -4738121) = foldedVertex 1 := by
    have h := chart_solid_cast base₂ shift₂ height₂ (0, -4738121) 1 (by decide)
    simpa [chartTwo, coordReal] using h
  have hC : chartTwo (1, 3604663) = foldedVertex 2 := by
    have h := chart_solid_cast base₂ shift₂ height₂ (1, 3604663) 2 (by decide)
    simpa [chartTwo, coordReal] using h
  have hD : chartTwo (1, 4738121) = foldedVertex 3 := by
    have h := chart_solid_cast base₂ shift₂ height₂ (1, 4738121) 3 (by decide)
    simpa [chartTwo, coordReal] using h
  have h := chart_quad_other_diagonal chartTwo (-4738121, 3604663) (-3604663, 4738121)
    (by norm_num) (by norm_num)
  dsimp only at h
  rw [hA, hB, hC, hD] at h
  rw [facet_quad_as 0 1 0 2 3 (by decide),
    patch_triangle_as 6 1 2 0 (by decide), patch_triangle_as 7 0 2 3 (by decide)]
  exact h

/-- One side quadrilateral, cut along its actual atlas diagonal AF. -/
private theorem solid_facet_abef :
    facetRegion 1 = solidPatch 0 ∪ solidPatch 1 := by
  have hA : chartOne (0, 0) = foldedVertex 0 := by
    have h := chart_solid_cast base₁ shift₁ height₁ (0, 0) 0 (by decide)
    simpa [chartOne, coordReal] using h
  have hB : chartOne (1, 0) = foldedVertex 1 := by
    have h := chart_solid_cast base₁ shift₁ height₁ (1, 0) 1 (by decide)
    simpa [chartOne, coordReal] using h
  have hE : chartOne (0, 4416768) = foldedVertex 4 := by
    have h := chart_solid_cast base₁ shift₁ height₁ (0, 4416768) 4 (by decide)
    simpa [chartOne, coordReal] using h
  have hF : chartOne (1, 4532640) = foldedVertex 5 := by
    have h := chart_solid_cast base₁ shift₁ height₁ (1, 4532640) 5 (by decide)
    simpa [chartOne, coordReal] using h
  have h := chart_quad_diagonal chartOne (0, 0) (4416768, 4532640) (by norm_num) (by norm_num)
  dsimp only at h
  rw [hA, hB, hE, hF] at h
  rw [facet_quad_as 1 0 4 1 5 (by decide),
    patch_triangle_as 0 0 1 5 (by decide), patch_triangle_as 1 0 4 5 (by decide)]
  exact h

/-- Half-turn around the vertical coordinate axis, on the integral chart data. -/
private def halfTurnInt (p : IVec) : IVec := fun j => if j = 2 then p j else -p j

private def chartTurned :=
  chart (realVec (halfTurnInt base₁)) (realVec (halfTurnInt shift₁)) (realVec (halfTurnInt height₁))

private lemma chart_turn_cast (p : ℤ × ℤ) (i : Vertex)
    (h : ∀ j : Fin 3, fromParameters (halfTurnInt base₁) (halfTurnInt shift₁)
      (halfTurnInt height₁) p j = solid i j) :
    chartTurned (coordReal p) = foldedVertex i :=
  chart_solid_cast _ _ _ p i h

/-- The opposite side quadrilateral is covered by the half-turned pair, with diagonal CH. -/
private theorem solid_facet_cdgh :
    facetRegion 2 = solidPatch 4 ∪ solidPatch 5 := by
  have hC : chartTurned (0, 0) = foldedVertex 2 := by
    simpa [coordReal] using chart_turn_cast (0, 0) 2 (by decide)
  have hD : chartTurned (1, 0) = foldedVertex 3 := by
    simpa [coordReal] using chart_turn_cast (1, 0) 3 (by decide)
  have hG : chartTurned (0, 4416768) = foldedVertex 6 := by
    simpa [coordReal] using chart_turn_cast (0, 4416768) 6 (by decide)
  have hH : chartTurned (1, 4532640) = foldedVertex 7 := by
    simpa [coordReal] using chart_turn_cast (1, 4532640) 7 (by decide)
  have h := chart_quad_diagonal chartTurned (0, 0) (4416768, 4532640) (by norm_num) (by norm_num)
  dsimp only at h
  rw [hC, hD, hG, hH] at h
  rw [facet_quad_as 2 2 6 3 7 (by decide),
    patch_triangle_as 4 2 3 7 (by decide), patch_triangle_as 5 2 6 7 (by decide)]
  exact h

private def solidPatchFacet : Fin 12 → Fin 9 := ![1, 1, 7, 8, 2, 2, 0, 0, 5, 6, 3, 4]

private lemma solid_patch_le_facet (i : Fin 12) : solidPatch i ⊆ facetRegion (solidPatchFacet i) := by
  have h : ∀ i : Fin 12, triangleVertices (solidAtlas i) ⊆ facetAt (solidPatchFacet i) := by decide
  apply convexHull_mono
  apply Set.image_mono
  exact fun _ hx => h i hx

private lemma facet_triangle_as (f : Fin 9) (i : Fin 12)
    (h : facetAt f = triangleVertices (solidAtlas i)) :
    facetRegion f = solidPatch i := by
  unfold facetRegion solidPatch patchHull
  rw [h] <;> rfl

/-- The twelve atlas triangles cover the entire boundary of the folded solid. -/
theorem frontier_eq_solid_atlas :
    frontier solidHull = ⋃ i, patchHull solid (triangleVertices (solidAtlas i)) := by
  rw [frontier_eq_facets]
  change (⋃ f, facetRegion f) = ⋃ i, solidPatch i
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hx
    fin_cases f
    · change x ∈ facetRegion 0 at hf
      rw [solid_facet_abcd] at hf
      exact hf.elim (fun h => Set.mem_iUnion.mpr ⟨6, h⟩) (fun h => Set.mem_iUnion.mpr ⟨7, h⟩)
    · change x ∈ facetRegion 1 at hf
      rw [solid_facet_abef] at hf
      exact hf.elim (fun h => Set.mem_iUnion.mpr ⟨0, h⟩) (fun h => Set.mem_iUnion.mpr ⟨1, h⟩)
    · change x ∈ facetRegion 2 at hf
      rw [solid_facet_cdgh] at hf
      exact hf.elim (fun h => Set.mem_iUnion.mpr ⟨4, h⟩) (fun h => Set.mem_iUnion.mpr ⟨5, h⟩)
    · change x ∈ facetRegion 3 at hf
      rw [facet_triangle_as 3 10 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨10, hf⟩
    · change x ∈ facetRegion 4 at hf
      rw [facet_triangle_as 4 11 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨11, hf⟩
    · change x ∈ facetRegion 5 at hf
      rw [facet_triangle_as 5 8 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨8, hf⟩
    · change x ∈ facetRegion 6 at hf
      rw [facet_triangle_as 6 9 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨9, hf⟩
    · change x ∈ facetRegion 7 at hf
      rw [facet_triangle_as 7 2 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨2, hf⟩
    · change x ∈ facetRegion 8 at hf
      rw [facet_triangle_as 8 3 (by decide)] at hf
      exact Set.mem_iUnion.mpr ⟨3, hf⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨solidPatchFacet i, solid_patch_le_facet i hi⟩

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def atlasRegion {n : ℕ} (p : Vertex → IVec) (T : Fin n → Triangle) : Set RVec :=
  ⋃ i, patchHull p (triangleVertices (T i))

theorem patches_closed (p : Vertex → IVec) (A : Finset Vertex) :
    IsClosed (patchHull p A) :=
  ((A.finite_toSet.image (realVec ∘ p))).isClosed_convexHull ℝ

theorem assemble_atlas {n : ℕ} (p q : Vertex → IVec) (T : Fin n → Triangle)
    (pTable qTable : Fin n → Fin n → IVec × ℤ)
    (hpSep : separatorsCorrect p T pTable) (hqSep : separatorsCorrect q T qTable)
    (hpReg : ∀ i, chosenDeterminant p (T i) ≠ 0) (hqReg : ∀ i, chosenDeterminant q (T i) ≠ 0) :
    ∃ f g : RVec → RVec,
      (∀ i, Set.EqOn f (mapPatch p q (T i)) (patchHull p (triangleVertices (T i)))) ∧
      (∀ i, Set.EqOn g (mapPatch q p (T i)) (patchHull q (triangleVertices (T i)))) ∧
      ContinuousOn f (atlasRegion p T) ∧ ContinuousOn g (atlasRegion q T) ∧
      Set.MapsTo f (atlasRegion p T) (atlasRegion q T) ∧
      Set.MapsTo g (atlasRegion q T) (atlasRegion p T) ∧
      Set.LeftInvOn g f (atlasRegion p T) ∧ Set.LeftInvOn f g (atlasRegion q T) := by
  have make (a b : Vertex → IVec) (table : Fin n → Fin n → IVec × ℤ)
      (hsep : separatorsCorrect a T table) (hreg : ∀ i, chosenDeterminant a (T i) ≠ 0) :
      ∃ F : RVec → RVec,
        (∀ i, Set.EqOn F (mapPatch a b (T i)) (patchHull a (triangleVertices (T i)))) ∧
        ContinuousOn F (atlasRegion a T) := by
    exact Pasting.exists_closed_paste (fun i => patchHull a (triangleVertices (T i)))
      (fun i => mapPatch a b (T i)) 0 (fun i => patches_closed _ _)
      (fun i => (mapPatch a b (T i)).continuous_of_finiteDimensional.continuousOn)
      (atlas_pieces_compatible a b T table hsep hreg)
  obtain ⟨f, hf, hfcont⟩ := make p q pTable hpSep hpReg
  obtain ⟨g, hg, hgcont⟩ := make q p qTable hqSep hqReg
  have landing (a b : Vertex → IVec) (R : RVec → RVec)
      (hr : ∀ i, chosenDeterminant a (T i) ≠ 0)
      (hR : ∀ i, Set.EqOn R (mapPatch a b (T i)) (patchHull a (triangleVertices (T i)))) (i : Fin n) :
      Set.MapsTo R (patchHull a (triangleVertices (T i))) (patchHull b (triangleVertices (T i))) := by
    intro x hx
    rw [hR i hx]
    have himage := Set.mem_image_of_mem (mapPatch a b (T i)) hx
    rwa [mapPatch_image a b _ (hr i)] at himage
  have maps (a b : Vertex → IVec) (R : RVec → RVec)
      (hR : ∀ i, Set.MapsTo R (patchHull a (triangleVertices (T i)))
        (patchHull b (triangleVertices (T i)))) : Set.MapsTo R (atlasRegion a T) (atlasRegion b T) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hR i hi⟩
  have inv (a b : Vertex → IVec) (F G : RVec → RVec)
      (ha : ∀ i, chosenDeterminant a (T i) ≠ 0) (hb : ∀ i, chosenDeterminant b (T i) ≠ 0)
      (hF : ∀ i, Set.EqOn F (mapPatch a b (T i)) (patchHull a (triangleVertices (T i))))
      (hG : ∀ i, Set.EqOn G (mapPatch b a (T i)) (patchHull b (triangleVertices (T i)))) :
      Set.LeftInvOn G F (atlasRegion a T) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    change G (F x) = x
    rw [hG i (landing a b F ha hF i hi), hF i hi]
    exact mapPatch_inverse a b _ (ha i) (hb i) hi
  exact ⟨f, g, hf, hg, hfcont, hgcont, maps p q f (landing p q f hpReg hf),
    maps q p g (landing q p g hqReg hg), inv p q f g hpReg hqReg hf hg, inv q p g f hqReg hpReg hg hf⟩

lemma represented_by_bary (p : Vertex → IVec) (a b c : Vertex)
    (h : chosenDeterminant p (a,b,c) ≠ 0) {x : RVec}
    (hx : x ∈ patchHull p (triangleVertices (a,b,c))) :
    ∃ s t : ℝ, x = bary (realVec (p a)) (realVec (p b)) (realVec (p c)) s t := by
  have hid : Set.EqOn (mapPatch p p (a,b,c)) (AffineMap.id ℝ RVec)
      (patchHull p (triangleVertices (a,b,c))) := by
    apply patch_eqOn_of_vertices
    intro i hi
    exact mapPatch_vertex p p _ h i hi
  let coeff := triangleCoords (realVec (p a)) (realVec (p b)) (realVec (p c))
    (atlasAxes p (a,b,c)) x
  refine ⟨coeff.1, coeff.2, ?_⟩
  have he : mapPatch p p (a,b,c) x = x := hid hx
  -- Use the unmodified point in the affine coefficient map.
  have he' : mapPatch p p (a,b,c) x =
      bary (realVec (p a)) (realVec (p b)) (realVec (p c)) coeff.1 coeff.2 := by
    funext j
    simp only [mapPatch, AffineMap.comp_apply, coeff, chart_eval, bary, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact he.symm.trans he'

theorem fold_patch_dist (p : Vertex → IVec) (a b c : Vertex)
    (hdet : chosenDeterminant p (a,b,c) ≠ 0) (hs : sameSides p (a,b,c)) {x y : RVec}
    (hx : x ∈ patchHull p (triangleVertices (a,b,c)))
    (hy : y ∈ patchHull p (triangleVertices (a,b,c))) :
    dist (WithLp.toLp 2 (mapPatch p solid (a,b,c) x) : EVec)
      (WithLp.toLp 2 (mapPatch p solid (a,b,c) y)) =
    dist (WithLp.toLp 2 x : EVec) (WithLp.toLp 2 y) := by
  obtain ⟨s,t,rfl⟩ := represented_by_bary p a b c hdet hx
  obtain ⟨v,w,rfl⟩ := represented_by_bary p a b c hdet hy
  rw [mapPatch_bary p solid _ _ _ hdet, mapPatch_bary p solid _ _ _ hdet]
  exact (simplex_isometry hs s t v w).symm

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def seamVertexPair (e : Fin 8) : Finset Vertex := {seam e, seam (e + 1)}

private def firstInSolid (i : Fin 6) : Fin 12 :=
  ⟨i.val, by have := i.isLt; omega⟩

private def secondInSolid (i : Fin 6) : Fin 12 :=
  ⟨i.val + 6, by have := i.isLt; omega⟩

private theorem solid_first_atlas : ∀ i : Fin 6, solidAtlas (firstInSolid i) = firstAtlas i := by
  decide

private theorem solid_second_atlas : ∀ i : Fin 6, solidAtlas (secondInSolid i) = secondAtlas i := by
  decide

private lemma seam_patch_mono {p : Vertex → IVec} {A B : Finset Vertex} (h : A ⊆ B) :
    patchHull p A ⊆ patchHull p B := by
  unfold patchHull
  apply convexHull_mono
  apply Set.image_mono
  exact fun _ hx => h hx

/-- The geometric intersection of two triangles from the different folded patches. -/
theorem cross_atlas_patch_intersection (i j : Fin 6) :
    patchHull solid (triangleVertices (firstAtlas i)) ∩
        patchHull solid (triangleVertices (secondAtlas j)) =
      patchHull solid (triangleVertices (firstAtlas i) ∩ triangleVertices (secondAtlas j)) := by
  simpa only [solid_first_atlas, solid_second_atlas] using
    atlas_patch_intersection solid solidAtlas solidSeparators separators_checked.2.2
      (firstInSolid i) (secondInSolid j)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem common_vertices_on_seam : ∀ i j : Fin 6, ∃ e : Fin 8,
    triangleVertices (firstAtlas i) ∩ triangleVertices (secondAtlas j) ⊆ seamVertexPair e := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem seam_vertices_on_common_patches : ∀ e : Fin 8, ∃ i j : Fin 6,
    seamVertexPair e ⊆ triangleVertices (firstAtlas i) ∩ triangleVertices (secondAtlas j) := by
  decide

/-- The two folded sheets meet exactly in their eight prescribed seam edges. -/
theorem atlasRegion_inter_eq_seam :
    atlasRegion solid firstAtlas ∩ atlasRegion solid secondAtlas =
      ⋃ e : Fin 8, patchHull solid {seam e, seam (e + 1)} := by
  change (⋃ i, patchHull solid (triangleVertices (firstAtlas i))) ∩
      (⋃ j, patchHull solid (triangleVertices (secondAtlas j))) =
    ⋃ e, patchHull solid (seamVertexPair e)
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    have h : x ∈ patchHull solid
        (triangleVertices (firstAtlas i) ∩ triangleVertices (secondAtlas j)) := by
      rw [← cross_atlas_patch_intersection i j]
      exact ⟨hi, hj⟩
    obtain ⟨e, he⟩ := common_vertices_on_seam i j
    exact Set.mem_iUnion.mpr ⟨e, seam_patch_mono he h⟩
  · intro hx
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, j, hij⟩ := seam_vertices_on_common_patches e
    have h := seam_patch_mono (p := solid) hij he
    rw [← cross_atlas_patch_intersection i j] at h
    exact ⟨Set.mem_iUnion.mpr ⟨i, h.1⟩, Set.mem_iUnion.mpr ⟨j, h.2⟩⟩

lemma patchHull_pair_eq_segment (p : Vertex → IVec) (a b : Vertex) :
    patchHull p {a, b} = segment ℝ (realVec (p a)) (realVec (p b)) := by
  unfold patchHull
  rw [← convexHull_pair (𝕜 := ℝ)]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨a, by simp, rfl⟩
    · exact ⟨b, by simp, rfl⟩

theorem atlasRegion_inter_eq_seam_segments :
    atlasRegion solid firstAtlas ∩ atlasRegion solid secondAtlas =
      ⋃ e : Fin 8, segment ℝ (foldedVertex (seam e)) (foldedVertex (seam (e + 1))) := by
  rw [atlasRegion_inter_eq_seam]
  simp only [patchHull_pair_eq_segment, foldedVertex]

end OMA.S_mo_158500


namespace OMA.S_mo_158500

lemma restrict_atlas_certificates {n m : ℕ} (S : Fin m → Triangle) (T : Fin n → Triangle)
    (e : Fin n → Fin m) (he : StrictMono e) (hT : ∀ i, S (e i) = T i)
    (p : Vertex → IVec) (table : Fin m → Fin m → IVec × ℤ)
    (hsep : separatorsCorrect p S table) (hreg : ∀ i, chosenDeterminant p (S i) ≠ 0) :
    separatorsCorrect p T (fun i j => table (e i) (e j)) ∧
      ∀ i, chosenDeterminant p (T i) ≠ 0 := by
  refine ⟨?_, fun i => hT i ▸ hreg (e i)⟩
  intro i j hij k
  have h := hsep (e i) (e j) (he hij) k
  simpa only [hT] using h

lemma atlas_union_solid :
    atlasRegion solid firstAtlas ∪ atlasRegion solid secondAtlas = frontier solidHull := by
  rw [frontier_eq_solid_atlas]
  ext x
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨firstInSolid i, solid_first_atlas i ▸ hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨secondInSolid i, solid_second_atlas i ▸ hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    by_cases h : i.val < 6
    · let j : Fin 6 := ⟨i.val, h⟩
      have hj : firstInSolid j = i := Fin.ext rfl
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, by rwa [← solid_first_atlas j, hj]⟩)
    · let j : Fin 6 := ⟨i.val - 6, by have := i.isLt; omega⟩
      have hj : secondInSolid j = i := Fin.ext (by
        change i.val - 6 + 6 = i.val
        omega)
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, by rwa [← solid_second_atlas j, hj]⟩)

structure GeometricFold (paper : Vertex → IVec) (T : Fin 6 → Triangle)
    (sheet : Set RVec) (f : RVec → RVec) : Prop where
  continuous_on_sheet : ContinuousOn f sheet
  injective_on_sheet : Set.InjOn f sheet
  image_eq : f '' sheet = atlasRegion solid T
  agreement : ∀ i, Set.EqOn f (mapPatch paper solid (T i))
    (patchHull paper (triangleVertices (T i)))
  preserves_patch_distances : ∀ i x y,
    x ∈ patchHull paper (triangleVertices (T i)) →
    y ∈ patchHull paper (triangleVertices (T i)) →
    dist (WithLp.toLp 2 (f x) : EVec) (WithLp.toLp 2 (f y)) =
      dist (WithLp.toLp 2 x : EVec) (WithLp.toLp 2 y)

set_option maxHeartbeats 650000 in
lemma existence_of_geometric_fold (p : Vertex → IVec) (T : Fin 6 → Triangle)
    (sheet : Set RVec) (hcover : atlasRegion p T = sheet)
    (pTable sTable : Fin 6 → Fin 6 → IVec × ℤ)
    (hpsep : separatorsCorrect p T pTable) (hssep : separatorsCorrect solid T sTable)
    (hpreg : ∀ i, chosenDeterminant p (T i) ≠ 0)
    (hsreg : ∀ i, chosenDeterminant solid (T i) ≠ 0)
    (hmetric : ∀ i, sameSides p (T i)) :
    ∃ f, GeometricFold p T sheet f := by
  obtain ⟨f,g,hf,hg,hfc,hgc,hfmap,hgmap,hL,hR⟩ :=
    assemble_atlas p solid T pTable sTable hpsep hssep hpreg hsreg
  refine ⟨f, ?_⟩
  rw [← hcover]
  refine ⟨hfc, hL.injOn, ?_, hf, ?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hfmap hy
    · intro hx
      exact ⟨g x, hgmap hx, hR hx⟩
  · intro i x y hx hy
    rw [hf i hx, hf i hy]
    have hr := hpreg i
    have hm := hmetric i
    cases hτ : T i with
    | mk a rest =>
      obtain ⟨b,c⟩ := rest
      exact fold_patch_dist p a b c (hτ ▸ hr) (hτ ▸ hm) (hτ ▸ hx) (hτ ▸ hy)

theorem sheets_fold : ∃ f g : RVec → RVec,
    GeometricFold paperOne firstAtlas sheetOne f ∧ GeometricFold paperTwo secondAtlas sheetTwo g := by
  have hmono₁ : StrictMono firstInSolid := fun _ _ h => h
  have hmono₂ : StrictMono secondInSolid := by
    intro i j h
    change i.val + 6 < j.val + 6
    exact Nat.add_lt_add_right h 6
  obtain ⟨hsep₁,hreg₁⟩ := restrict_atlas_certificates solidAtlas firstAtlas firstInSolid hmono₁
    solid_first_atlas solid solidSeparators separators_checked.2.2 atlas_regular.2.2
  obtain ⟨hsep₂,hreg₂⟩ := restrict_atlas_certificates solidAtlas secondAtlas secondInSolid hmono₂
    solid_second_atlas solid solidSeparators separators_checked.2.2 atlas_regular.2.2
  have hmetric₁ : ∀ i, sameSides paperOne (firstAtlas i) := by decide
  have hmetric₂ : ∀ i, sameSides paperTwo (secondAtlas i) := by decide
  obtain ⟨f,hf⟩ := existence_of_geometric_fold _ _ _ first_atlas_covers _ _
    separators_checked.1 hsep₁ atlas_regular.1 hreg₁ hmetric₁
  obtain ⟨g,hg⟩ := existence_of_geometric_fold _ _ _ second_atlas_covers _ _
    separators_checked.2.1 hsep₂ atlas_regular.2.1 hreg₂ hmetric₂
  exact ⟨f, g, hf, hg⟩

theorem fold_agrees_on_segment (p : Vertex → IVec) (T : Fin 6 → Triangle)
    (s : Set RVec) (f : RVec → RVec) (h : GeometricFold p T s f)
    (hpreg : ∀ i, chosenDeterminant p (T i) ≠ 0)
    (hcover : atlasRegion p T = s) (i : Fin 6) (a b : Vertex)
    (ha : a ∈ triangleVertices (T i)) (hb : b ∈ triangleVertices (T i))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let x := AffineMap.lineMap (realVec (p a)) (realVec (p b)) t
    x ∈ s ∧ f x = AffineMap.lineMap (foldedVertex a) (foldedVertex b) t := by
  intro x
  have hx : x ∈ patchHull p (triangleVertices (T i)) := by
    have hab : ({a,b} : Finset Vertex) ⊆ triangleVertices (T i) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ha
      · exact hb
    apply seam_patch_mono hab
    rw [patchHull_pair_eq_segment]
    exact lineMap_mem_segment ℝ _ _ ht
  refine ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i,hx⟩, ?_⟩
  rw [h.agreement i hx]
  change mapPatch p solid (T i) (AffineMap.lineMap _ _ t) = _
  rw [AffineMap.apply_lineMap,
    mapPatch_vertex p solid _ (hpreg i) a ha, mapPatch_vertex p solid _ (hpreg i) b hb]
  rfl

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def seamPoint (p : Vertex → IVec) (e : Fin 8) (t : ℝ) : RVec :=
  AffineMap.lineMap (realVec (p (seam e))) (realVec (p (seam (e+1)))) t

lemma fold_pair_seam (f g : RVec → RVec)
    (hf : GeometricFold paperOne firstAtlas sheetOne f)
    (hg : GeometricFold paperTwo secondAtlas sheetTwo g)
    (e : Fin 8) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    seamPoint paperOne e t ∈ sheetOne ∧ seamPoint paperTwo e t ∈ sheetTwo ∧
      f (seamPoint paperOne e t) = seamPoint solid e t ∧
      g (seamPoint paperTwo e t) = seamPoint solid e t := by
  obtain ⟨i,j,h⟩ := seam_vertices_on_common_patches e
  have ha := Finset.mem_inter.mp (h (by simp [seamVertexPair] : seam e ∈ seamVertexPair e))
  have hb := Finset.mem_inter.mp (h (by simp [seamVertexPair] : seam (e+1) ∈ seamVertexPair e))
  have h₁ := fold_agrees_on_segment _ _ _ _ hf atlas_regular.1 first_atlas_covers i
      (seam e) (seam (e+1)) ha.1 hb.1 t ht
  have h₂ := fold_agrees_on_segment _ _ _ _ hg atlas_regular.2.1 second_atlas_covers j
      (seam e) (seam (e+1)) ha.2 hb.2 t ht
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

theorem cross_fiber_eq_seam (f g : RVec → RVec)
    (hf : GeometricFold paperOne firstAtlas sheetOne f)
    (hg : GeometricFold paperTwo secondAtlas sheetTwo g)
    {x y : RVec} (hx : x ∈ sheetOne) (hy : y ∈ sheetTwo) :
    f x = g y ↔ ∃ e : Fin 8, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x = seamPoint paperOne e t ∧ y = seamPoint paperTwo e t := by
  constructor
  · intro he
    have h₁ : f x ∈ atlasRegion solid firstAtlas := hf.image_eq ▸ ⟨x,hx,rfl⟩
    have h₂ : g y ∈ atlasRegion solid secondAtlas := hg.image_eq ▸ ⟨y,hy,rfl⟩
    have hh : f x ∈ atlasRegion solid firstAtlas ∩ atlasRegion solid secondAtlas :=
      ⟨h₁, he ▸ h₂⟩
    rw [atlasRegion_inter_eq_seam_segments] at hh
    obtain ⟨e, hs⟩ := Set.mem_iUnion.mp hh
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, hft⟩ := hs
    have h := fold_pair_seam f g hf hg e t ht
    refine ⟨e,t,ht, hf.injective_on_sheet hx h.1 ?_, hg.injective_on_sheet hy h.2.1 ?_⟩
    · exact hft.symm.trans h.2.2.1.symm
    · exact he.symm.trans (hft.symm.trans h.2.2.2.symm)
  · rintro ⟨e,t,ht,rfl,rfl⟩
    have h := fold_pair_seam f g hf hg e t ht
    exact h.2.2.1.trans h.2.2.2.symm

lemma compact_atlas {n : ℕ} (p : Vertex → IVec) (T : Fin n → Triangle) :
    IsCompact (atlasRegion p T) := by
  apply isCompact_iUnion
  intro i
  exact ((triangleVertices (T i)).finite_toSet.image (realVec ∘ p)).isCompact_convexHull ℝ

/-- The map on the disjoint union has exactly the prescribed seam fibers. Its
topological quotient is the actual frontier of the convex hull. -/
theorem glued_sheets_homeomorphism (f g : RVec → RVec)
    (hf : GeometricFold paperOne firstAtlas sheetOne f)
    (hg : GeometricFold paperTwo secondAtlas sheetTwo g) :
    ∃ F : (sheetOne ⊕ sheetTwo) → frontier solidHull,
      (∀ x : sheetOne, (F (.inl x)).val = f x.val) ∧
      (∀ y : sheetTwo, (F (.inr y)).val = g y.val) ∧
      ∃ H : Quotient (Setoid.ker F) ≃ₜ frontier solidHull,
        ∀ z, H (Quotient.mk (Setoid.ker F) z) = F z := by
  have hfT (x : sheetOne) : f x.val ∈ frontier solidHull := by
    rw [← atlas_union_solid]
    exact Or.inl (hf.image_eq ▸ ⟨x.val,x.property,rfl⟩)
  have hgT (y : sheetTwo) : g y.val ∈ frontier solidHull := by
    rw [← atlas_union_solid]
    exact Or.inr (hg.image_eq ▸ ⟨y.val,y.property,rfl⟩)
  let F₁ : sheetOne → frontier solidHull := fun x => ⟨f x.val,hfT x⟩
  let F₂ : sheetTwo → frontier solidHull := fun y => ⟨g y.val,hgT y⟩
  let F : (sheetOne ⊕ sheetTwo) → frontier solidHull := Sum.elim F₁ F₂
  have hc₁ : Continuous F₁ :=
    (continuousOn_iff_continuous_domRestrict.mp hf.continuous_on_sheet).subtype_mk _
  have hc₂ : Continuous F₂ :=
    (continuousOn_iff_continuous_domRestrict.mp hg.continuous_on_sheet).subtype_mk _
  have hc : Continuous F := continuous_sumElim.mpr ⟨hc₁,hc₂⟩
  have hs : Function.Surjective F := by
    rintro ⟨z,hz⟩
    rw [← atlas_union_solid, ← hf.image_eq, ← hg.image_eq] at hz
    rcases hz with ⟨x,hx,he⟩ | ⟨y,hy,he⟩
    · exact ⟨.inl ⟨x,hx⟩,Subtype.ext he⟩
    · exact ⟨.inr ⟨y,hy⟩,Subtype.ext he⟩
  letI : CompactSpace sheetOne := isCompact_iff_compactSpace.mp
    (first_atlas_covers ▸ compact_atlas paperOne firstAtlas)
  letI : CompactSpace sheetTwo := isCompact_iff_compactSpace.mp
    (second_atlas_covers ▸ compact_atlas paperTwo secondAtlas)
  exact ⟨F, fun _ => rfl, fun _ => rfl, Pasting.exists_fiber_quotient_homeomorph F hc hs⟩

end OMA.S_mo_158500


namespace OMA.S_mo_158500

theorem foldedVertex_mem_facetRegion (f : Fin 9) (i : Vertex) :
    foldedVertex i ∈ facetRegion f ↔ i ∈ facetAt f := by
  rw [facetRegion_eq]
  have hi : foldedVertex i ∈ solidHull :=
    subset_convexHull ℝ _ ⟨i, rfl⟩
  change (foldedVertex i ∈ solidHull ∧
    rdotLin (realVec (normalAt f)) (realVec (solid i)) = (offsetAt f : ℝ)) ↔ _
  rw [rdot_cast, Int.cast_inj]
  exact ⟨fun h => ((normal_certificate f).2 i).2.mp h.2,
    fun h => ⟨hi, ((normal_certificate f).2 i).2.mpr h⟩⟩

theorem facetRegion_injective : Function.Injective facetRegion := by
  have hh : ∀ f g : Fin 9, facetAt f = facetAt g → f = g := by decide
  intro f g h
  apply hh f g
  ext i
  rw [← foldedVertex_mem_facetRegion f i, ← foldedVertex_mem_facetRegion g i, h]

private theorem facet_support_le (f : Fin 9) (x : RVec) (hx : x ∈ solidHull) :
    rdotLin (realVec (normalAt f)) x ≤ (offsetAt f : ℝ) := by
  let L := rdotLin (realVec (normalAt f))
  have h : Set.range foldedVertex ⊆ L ⁻¹' Set.Iic (offsetAt f : ℝ) := by
    rintro _ ⟨i, rfl⟩
    change rdotLin (realVec (normalAt f)) (realVec (solid i)) ≤ (offsetAt f : ℝ)
    rw [rdot_cast]
    exact_mod_cast ((normal_certificate f).2 i).1
  exact convexHull_min h (convex_halfSpace_le L.isLinear _) hx

theorem facetRegion_isExposed (f : Fin 9) : IsExposed ℝ solidHull (facetRegion f) := by
  intro hne
  obtain ⟨a, ha⟩ := hne
  rw [facetRegion_eq] at ha
  let L := (rdotLin (realVec (normalAt f))).toContinuousLinearMap
  refine ⟨L, ?_⟩
  rw [facetRegion_eq]
  ext x
  change (x ∈ solidHull ∧ L x = (offsetAt f : ℝ)) ↔
    (x ∈ solidHull ∧ ∀ y ∈ solidHull, L y ≤ L x)
  have haEq : L a = (offsetAt f : ℝ) := ha.2
  constructor
  · intro hx
    refine ⟨hx.1, fun y hy => ?_⟩
    rw [hx.2]
    exact facet_support_le f y hy
  · intro hx
    refine ⟨hx.1, le_antisymm (facet_support_le f x hx.1) ?_⟩
    rw [← haEq]
    exact hx.2 a ha.1

theorem facetRegion_ssubset_hull (f : Fin 9) : facetRegion f ⊂ solidHull := by
  have cert : ∀ f : Fin 9, ∃ i : Vertex, i ∉ facetAt f := by decide
  obtain ⟨i, hi⟩ := cert f
  refine Set.ssubset_iff_exists.mpr ⟨?_, foldedVertex i, ?_, ?_⟩
  · intro x hx
    rw [facetRegion_eq] at hx
    exact hx.1
  · exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · exact fun hx => hi ((foldedVertex_mem_facetRegion f i).mp hx)

theorem proper_exposed_subset_facet {F : Set RVec}
    (he : IsExposed ℝ solidHull F) (hproper : F ⊂ solidHull) :
    ∃ f, F ⊆ facetRegion f := by
  by_cases hne : F.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨L, hF⟩ := he ⟨a, ha⟩
    have ha' := hF ▸ ha
    change a ∈ solidHull ∧ ∀ y ∈ solidHull, L y ≤ L a at ha'
    have hE : F = solidHull ∩ {x | L x = L a} := by
      rw [hF]
      ext x
      change (x ∈ solidHull ∧ ∀ y ∈ solidHull, L y ≤ L x) ↔
        (x ∈ solidHull ∧ L x = L a)
      constructor
      · intro h
        exact ⟨h.1, le_antisymm (ha'.2 x h.1) (h.2 a ha'.1)⟩
      · intro h
        refine ⟨h.1, fun y hy => ?_⟩
        rw [h.2]
        exact ha'.2 y hy
    obtain ⟨n, hn⟩ := linear_functional_coordinates L.toLinearMap
    have heval (x : RVec) : L x = rdotLin n x := DFunLike.congr_fun hn x
    have hn0 : n ≠ 0 := by
      intro hz
      apply hproper.2
      intro x hx
      rw [hE]
      exact ⟨hx, by simp [heval, hz, rdotLin]⟩
    have hle (i : Vertex) : rdotLin n (foldedVertex i) ≤ rdotLin n a := by
      simpa only [heval] using ha'.2 (foldedVertex i)
        (subset_convexHull ℝ _ ⟨i, rfl⟩)
    obtain ⟨M, hM, hsub⟩ := support_subset_facet n hn0 (rdotLin n a) hle
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (facetAt_range.symm ▸ hM :
      M ∈ (Finset.univ : Finset (Fin 9)).image facetAt)
    refine ⟨f, ?_⟩
    have hT : F = convexHull ℝ (foldedVertex ''
        {i | rdotLin n (foldedVertex i) = rdotLin n a}) := by
      rw [← HullBridge.convexHull_range_inter_support _ _ _ hle]
      simp only [hE, heval, solidHull]
    rw [hT]
    exact convexHull_mono (Set.image_mono (fun i hi => hsub i hi))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0, Set.empty_subset _⟩

theorem facetRegion_inclusion {f g : Fin 9} (h : facetRegion f ⊆ facetRegion g) : f = g := by
  have hc : ∀ f g : Fin 9, (∀ i : Vertex, i ∈ facetAt f → i ∈ facetAt g) → f = g := by
    decide
  exact hc f g (fun i hi => (foldedVertex_mem_facetRegion g i).mp
    (h ((foldedVertex_mem_facetRegion f i).mpr hi)))

theorem isSolidFacet_iff (F : Set RVec) : IsSolidFacet solidHull F ↔ ∃ f, facetRegion f = F := by
  constructor
  · rintro ⟨he, hp, hm⟩
    obtain ⟨f, hsub⟩ := proper_exposed_subset_facet he hp
    exact ⟨f, hm _ (facetRegion_isExposed f) (facetRegion_ssubset_hull f) hsub⟩
  · rintro ⟨f, rfl⟩
    refine ⟨facetRegion_isExposed f, facetRegion_ssubset_hull f, ?_⟩
    intro G he hp hsub
    obtain ⟨g, hcover⟩ := proper_exposed_subset_facet he hp
    have hfg := facetRegion_inclusion (hsub.trans hcover)
    exact Set.Subset.antisymm (hfg.symm ▸ hcover) hsub

theorem solidFacet_ncard : {F : Set RVec | IsSolidFacet solidHull F}.ncard = 9 := by
  have h : {F : Set RVec | IsSolidFacet solidHull F} = Set.range facetRegion := by
    ext F
    exact isSolidFacet_iff F
  rw [h, Set.ncard_range_of_injective facetRegion_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def paperEdge (p : Vertex → IVec) (i j : Vertex) : Set RVec :=
  segment ℝ (realVec (p i)) (realVec (p j))

private lemma paperEdge_symm (p : Vertex → IVec) (i j : Vertex) :
    paperEdge p i j = paperEdge p j i := segment_symm ..

private lemma interval_join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.Icc a b ∪ Set.Icc b c = Set.Icc a c := by
  ext x
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, hc⟩)
    · exact ⟨ha, hb.trans hbc⟩
    · exact ⟨hab.trans hb, hc⟩
  · rintro ⟨ha, hc⟩
    rcases le_total x b with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨h, hc⟩

private lemma vertical_join (x : ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    segment ℝ (x, a) (x, b) ∪ segment ℝ (x, b) (x, c) = segment ℝ (x, a) (x, c) := by
  have h := congrArg (fun s : Set ℝ => (fun y => (x, y)) '' s) (interval_join hab hbc)
  rw [Set.image_union, ← segment_eq_Icc hab, ← segment_eq_Icc hbc,
    ← segment_eq_Icc (hab.trans hbc)] at h
  simpa only [Prod.image_mk_segment_right] using h

private lemma chart_vertical_chain (p : Vertex → IVec) (params : Vertex → ℤ × ℤ)
    (chart : PaperCoord →ᵃ[ℝ] RVec)
    (hchart : ∀ i, chart (coordReal (params i)) = realVec (p i))
    (i j k l : Vertex) (x a b c d : ℤ)
    (hi : params i = (x, a)) (hj : params j = (x, b))
    (hk : params k = (x, c)) (hl : params l = (x, d))
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (paperEdge p i j ∪ paperEdge p j k) ∪ paperEdge p k l = paperEdge p i l := by
  have hi' : chart ((x : ℝ), (a : ℝ)) = realVec (p i) := by
    simpa only [hi, coordReal] using hchart i
  have hj' : chart ((x : ℝ), (b : ℝ)) = realVec (p j) := by
    simpa only [hj, coordReal] using hchart j
  have hk' : chart ((x : ℝ), (c : ℝ)) = realVec (p k) := by
    simpa only [hk, coordReal] using hchart k
  have hl' : chart ((x : ℝ), (d : ℝ)) = realVec (p l) := by
    simpa only [hl, coordReal] using hchart l
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hbc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
  have hcd' : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcd
  have hcat :
      (segment ℝ ((x : ℝ), (a : ℝ)) ((x : ℝ), (b : ℝ)) ∪
        segment ℝ ((x : ℝ), (b : ℝ)) ((x : ℝ), (c : ℝ))) ∪
        segment ℝ ((x : ℝ), (c : ℝ)) ((x : ℝ), (d : ℝ)) =
        segment ℝ ((x : ℝ), (a : ℝ)) ((x : ℝ), (d : ℝ)) := by
    rw [vertical_join _ hab' hbc', vertical_join _ (hab'.trans hbc') hcd']
  simpa only [Set.image_union, image_segment, hi', hj', hk', hl', paperEdge] using
    congrArg (fun s : Set PaperCoord => chart '' s) hcat

private lemma seam_edges_explicit (p : Vertex → IVec) :
    (⋃ e : Fin 8, paperEdge p (seam e) (seam (e + 1))) =
      paperEdge p 0 4 ∪ paperEdge p 4 7 ∪ paperEdge p 7 3 ∪ paperEdge p 3 2 ∪
      paperEdge p 2 6 ∪ paperEdge p 6 5 ∪ paperEdge p 5 1 ∪ paperEdge p 1 0 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  change
    (x ∈ paperEdge p 0 4 ∨ x ∈ paperEdge p 4 7 ∨ x ∈ paperEdge p 7 3 ∨
      x ∈ paperEdge p 3 2 ∨ x ∈ paperEdge p 2 6 ∨ x ∈ paperEdge p 6 5 ∨
      x ∈ paperEdge p 5 1 ∨ x ∈ paperEdge p 1 0) ↔ _
  tauto

/-- On the first paper the eight labeled seam edges cover the perimeter ADCB. -/
theorem paperOne_seam_eq_outer_edges :
    (⋃ e : Fin 8, paperEdge paperOne (seam e) (seam (e + 1))) =
      paperEdge paperOne 0 3 ∪ paperEdge paperOne 3 2 ∪
      paperEdge paperOne 2 1 ∪ paperEdge paperOne 1 0 := by
  have hl := chart_vertical_chain paperOne paramsOne chartOne chart_parameters.1
    0 4 7 3 0 0 4416768 9167520 13700160 rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)
  have hr := chart_vertical_chain paperOne paramsOne chartOne chart_parameters.1
    1 5 6 2 1 0 4532640 9283392 13700160 rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)
  rw [seam_edges_explicit, paperEdge_symm paperOne 2 6, paperEdge_symm paperOne 6 5,
    paperEdge_symm paperOne 5 1, paperEdge_symm paperOne 2 1, ← hl, ← hr]
  ext x
  simp only [Set.mem_union]
  tauto

/-- On the second paper the eight labeled seam edges cover the perimeter FEHG. -/
theorem paperTwo_seam_eq_outer_edges :
    (⋃ e : Fin 8, paperEdge paperTwo (seam e) (seam (e + 1))) =
      paperEdge paperTwo 5 4 ∪ paperEdge paperTwo 4 7 ∪
      paperEdge paperTwo 7 6 ∪ paperEdge paperTwo 6 5 := by
  have hl := chart_vertical_chain paperTwo paramsTwo chartTwo chart_parameters.2
    5 1 0 4 0 (-45531881) (-4738121) (-3604663) 36146249 rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)
  have hr := chart_vertical_chain paperTwo paramsTwo chartTwo chart_parameters.2
    6 2 3 7 1 (-36146249) 3604663 4738121 45531881 rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)
  rw [seam_edges_explicit, paperEdge_symm paperTwo 7 3, paperEdge_symm paperTwo 3 2,
    paperEdge_symm paperTwo 2 6, paperEdge_symm paperTwo 7 6, ← hl, ← hr]
  ext x
  simp only [Set.mem_union]
  tauto

end OMA.S_mo_158500


namespace OMA.S_mo_158500

def toStrip (lo hi width : ℝ) : PaperCoord →ᵃ[ℝ] PaperCoord :=
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  (x.prod ((hi-lo) • x + width • y)).toAffineMap +
    AffineMap.const ℝ PaperCoord (0,lo)

lemma toStrip_apply (lo hi width : ℝ) (p : PaperCoord) :
    toStrip lo hi width p = (p.1, Strip.interpolate lo hi p.1 + width * p.2) := by
  apply Prod.ext
  · change p.1 + 0 = p.1
    simp
  · change ((hi-lo) * p.1 + width * p.2) + lo = _
    unfold Strip.interpolate
    ring

lemma toStrip_injective (lo hi width : ℝ) (h : width ≠ 0) :
    Function.Injective (toStrip lo hi width) := by
  intro x y he
  rw [toStrip_apply, toStrip_apply] at he
  have hx := congrArg (fun z : PaperCoord => z.1) he
  change x.1 = y.1 at hx
  have hy := congrArg (fun z : PaperCoord => z.2) he
  dsimp only at hy
  rw [hx] at hy
  exact Prod.ext hx (mul_left_cancel₀ h (add_left_cancel hy))

def cornersOne : Fin 4 → RVec :=
  ![realVec (paperOne 0), realVec (paperOne 3), realVec (paperOne 2), realVec (paperOne 1)]
def cornersTwo : Fin 4 → RVec :=
  ![realVec (paperTwo 5), realVec (paperTwo 4), realVec (paperTwo 7), realVec (paperTwo 6)]

private lemma chart_vertex_of_params (p : Vertex → IVec) (params : Vertex → ℤ × ℤ)
    (A : PaperCoord →ᵃ[ℝ] RVec) (h : ∀ i, A (coordReal (params i)) = realVec (p i))
    (i : Vertex) (v : ℤ × ℤ) (hv : params i = v) :
    A (coordReal v) = realVec (p i) := hv ▸ h i

theorem sheetOne_is_parallelogram : IsPaperParallelogram sheetOne cornersOne := by
  refine ⟨chartOne.comp (toStrip 0 0 13700160),
    chartOne_injective.comp (toStrip_injective _ _ _ (by norm_num)), ?_, ?_⟩
  · have he : (fun p : PaperCoord => (p.1, 13700160 * p.2)) =
        (toStrip 0 0 13700160 : PaperCoord → PaperCoord) := by
      funext p
      rw [toStrip_apply]
      simp [Strip.interpolate]
    change sheetOne = (chartOne ∘ toStrip 0 0 13700160) '' square
    simpa only [Set.image_image, he, square, Function.comp_def] using sheetOne_square_image
  · funext i
    fin_cases i
    · change realVec (paperOne 0) = chartOne (toStrip 0 0 13700160 (0,0))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.1 0 (0,0) rfl
    · change realVec (paperOne 3) = chartOne (toStrip 0 0 13700160 (0,1))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.1 3 (0,13700160) rfl
    · change realVec (paperOne 2) = chartOne (toStrip 0 0 13700160 (1,1))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.1 2 (1,13700160) rfl
    · change realVec (paperOne 1) = chartOne (toStrip 0 0 13700160 (1,0))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.1 1 (1,0) rfl

theorem sheetTwo_is_parallelogram : IsPaperParallelogram sheetTwo cornersTwo := by
  refine ⟨chartTwo.comp (toStrip (-45531881) (-36146249) 81678130),
    chartTwo_injective.comp (toStrip_injective _ _ _ (by norm_num)), ?_, ?_⟩
  · have he : (fun p : PaperCoord =>
        (p.1, Strip.interpolate (-45531881) (-36146249) p.1 + 81678130 * p.2)) =
        (toStrip (-45531881) (-36146249) 81678130 : PaperCoord → PaperCoord) := by
      funext p
      rw [toStrip_apply]
    change sheetTwo = (chartTwo ∘ toStrip (-45531881) (-36146249) 81678130) '' square
    simpa only [Set.image_image, he, square, Function.comp_def] using sheetTwo_square_image
  · funext i
    fin_cases i
    · change realVec (paperTwo 5) = chartTwo (toStrip (-45531881) (-36146249) 81678130 (0,0))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.2 5 (0,-45531881) rfl
    · change realVec (paperTwo 4) = chartTwo (toStrip (-45531881) (-36146249) 81678130 (0,1))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.2 4 (0,36146249) rfl
    · change realVec (paperTwo 7) = chartTwo (toStrip (-45531881) (-36146249) 81678130 (1,1))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.2 7 (1,45531881) rfl
    · change realVec (paperTwo 6) = chartTwo (toStrip (-45531881) (-36146249) 81678130 (1,0))
      rw [toStrip_apply]
      norm_num [Strip.interpolate]
      symm
      simpa [coordReal] using chart_vertex_of_params _ _ _ chart_parameters.2 6 (1,-36146249) rfl

lemma polygonEdges_four (a b c d : Point) :
    polygonEdges ![a,b,c,d] = segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d ∪ segment ℝ d a := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro (((h | h) | h) | h)
    · exact Set.mem_iUnion.mpr ⟨0,h⟩
    · exact Set.mem_iUnion.mpr ⟨1,h⟩
    · exact Set.mem_iUnion.mpr ⟨2,h⟩
    · exact Set.mem_iUnion.mpr ⟨3,h⟩

def sheetSeam (p : Vertex → IVec) (e : Fin 8) : Point := realVec (p (seam e))

lemma boundaries_one : seamEdges (sheetSeam paperOne) = polygonEdges cornersOne := by
  unfold cornersOne
  rw [polygonEdges_four]
  exact paperOne_seam_eq_outer_edges

lemma boundaries_two : seamEdges (sheetSeam paperTwo) = polygonEdges cornersTwo := by
  unfold cornersTwo
  rw [polygonEdges_four]
  exact paperTwo_seam_eq_outer_edges

lemma segment_dist_matches (e : Fin 8) :
    paperDistance (sheetSeam paperOne e) (sheetSeam paperOne (e+1)) =
      paperDistance (sheetSeam paperTwo e) (sheetSeam paperTwo (e+1)) := by
  let a := paperDistance (sheetSeam paperOne e) (sheetSeam paperOne (e+1))
  let b := paperDistance (sheetSeam paperTwo e) (sheetSeam paperTwo (e+1))
  change a = b
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hsq : a^2 = b^2 := by
    dsimp only [a,b,paperDistance,sheetSeam]
    rw [euclidean_sq, euclidean_sq, rsqDist_realVec, rsqDist_realVec]
    exact_mod_cast matchingSeam e
  nlinarith

lemma rigidity_witness (p : Vertex → IVec) (T : Fin 6 → Triangle) (S : Set Point)
    (hS : atlasRegion p T = S) (f : Point → Point) (hf : GeometricFold p T S f) :
    IsPiecewiseRigid S f := by
  let vertices (i : Fin 6) : Point × Point × Point :=
    let (a,b,c) := T i
    (realVec (p a), realVec (p b), realVec (p c))
  have hU (i : Fin 6) : TriangleRegion (vertices i).1 (vertices i).2.1 (vertices i).2.2 =
      patchHull p (triangleVertices (T i)) := by
    cases h : T i with
    | mk a prod =>
      obtain ⟨b,c⟩ := prod
      have hh := (patch_vertices p a b c).symm
      simpa [vertices, h, TriangleRegion, geometricTriangle] using hh
  refine ⟨6, vertices, ?_, ?_⟩
  · simp only [hU]
    exact hS.symm
  · intro i
    simp only [hU]
    exact ⟨mapPatch p solid (T i), hf.agreement i, fun x hx y hy => hf.preserves_patch_distances i x y hx hy⟩

theorem has_gluing : Gluing solidHull sheetOne sheetTwo
    (sheetSeam paperOne) (sheetSeam paperTwo) := by
  obtain ⟨f,g,hf,hg⟩ := sheets_fold
  refine ⟨⟨f,g,hf.continuous_on_sheet,hg.continuous_on_sheet,
    hf.injective_on_sheet,hg.injective_on_sheet,
    rigidity_witness _ _ _ first_atlas_covers _ hf,
    rigidity_witness _ _ _ second_atlas_covers _ hg,
    ?_, glued_sheets_homeomorphism f g hf hg⟩⟩
  intro x hx y hy
  exact cross_fiber_eq_seam f g hf hg hx hy

noncomputable def hullVertices : Finset Point := Finset.univ.image foldedVertex

lemma hull_eq_finite : convexHull ℝ (hullVertices : Set Point) = solidHull := by
  rw [solidHull]
  congr 1
  ext x
  simp [hullVertices]

end OMA.S_mo_158500

open OMA.S_mo_158500

theorem OMA.solution : type_of% @OMA.S_mo_158500.main := by
  refine ⟨hullVertices, sheetOne, sheetTwo, cornersOne, cornersTwo,
    sheetSeam paperOne, sheetSeam paperTwo, ?_⟩
  dsimp only
  rw [hull_eq_finite]
  exact ⟨solid_interior_nonempty, solidFacet_ncard, sheetOne_is_parallelogram,
    sheetTwo_is_parallelogram, boundaries_one, boundaries_two, segment_dist_matches, has_gluing⟩
