import OMAStatements.S_topp_1_steiner_triangulation_attainment

open OMA.S_topp_1_steiner_triangulation_attainment

namespace OMA.Aux

variable {W : Finset Plane} {𝒯 : Finset (Finset Plane)}

/-- the point at parameter `r` of a segment -/
lemma combo_mem {U : Set Plane} {a b : Plane} (ha : a ∈ convexHull ℝ U) (hb : b ∈ convexHull ℝ U)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (1 - r) • a + r • b ∈ convexHull ℝ U :=
  (convex_convexHull ℝ U) ha hb (by linarith) h0 (by ring)

lemma sub_of_pt {S U : Finset Plane} (hS : AffineIndependent ℝ ((↑) : S → Plane))
    (hU : U ⊆ S) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) (hp : (1 - r) • a + r • b ∈ convexHull ℝ (U : Set Plane)) : a ∈ U ∧ b ∈ U := by
  classical
  have hsub : ({a, b} : Finset Plane) ⊆ S := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have key := hS.convexHull_inter hsub hU
  have hp2 : (1 - r) • a + r • b ∈ convexHull ℝ ((({a, b} : Finset Plane) : Set Plane) ∩ (U : Set Plane)) := by
    rw [key]
    refine ⟨combo_mem (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h0.le h1.le, hp⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor
  · by_contra hna
    have : (((({a, b} : Finset Plane) : Set Plane) ∩ (U : Set Plane))) ⊆ {b} := by
      rintro z ⟨hz, hzU⟩
      simp at hz
      rcases hz with rfl | rfl
      · exact absurd hzU hna
      · rfl
    have h3 := convexHull_mono (𝕜 := ℝ) this hp2
    rw [convexHull_singleton] at h3
    have h4 : (1 - r) • (b - a) = 0 := by
      have h3' : (1 - r) • a + r • b = b := h3
      calc (1 - r) • (b - a) = b - ((1 - r) • a + r • b) := by module
        _ = 0 := by rw [h3']; simp
    rcases smul_eq_zero.mp h4 with h | h
    · linarith
    · exact hba h
  · by_contra hna
    have : (((({a, b} : Finset Plane) : Set Plane) ∩ (U : Set Plane))) ⊆ {a} := by
      rintro z ⟨hz, hzU⟩
      simp at hz
      rcases hz with rfl | rfl
      · rfl
      · exact absurd hzU hna
    have h3 := convexHull_mono (𝕜 := ℝ) this hp2
    rw [convexHull_singleton] at h3
    have h4 : r • (b - a) = 0 := by
      have h3' : (1 - r) • a + r • b = a := h3
      calc r • (b - a) = ((1 - r) • a + r • b) - a := by module
        _ = 0 := by rw [h3']; simp
    rcases smul_eq_zero.mp h4 with h | h
    · linarith
    · exact hba h

lemma edge_sub (h : IsTriangulation W 𝒯) {S T : Finset Plane} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (hp : (1 - r) • a + r • b ∈ convexHull ℝ (T : Set Plane)) : a ∈ T ∧ b ∈ T := by
  classical
  have h2 : (1 - r) • a + r • b ∈ convexHull ℝ (S : Set Plane) :=
    combo_mem (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) h0.le h1.le
  have h3 : (1 - r) • a + r • b ∈ convexHull ℝ ((S ∩ T : Finset Plane) : Set Plane) := by
    rw [Finset.coe_inter, ← h.face_to_face S hS T hT]; exact ⟨h2, hp⟩
  have := sub_of_pt (h.nondegenerate S hS) Finset.inter_subset_left ha hb hab h0 h1 h3
  exact ⟨(Finset.mem_inter.mp this.1).2, (Finset.mem_inter.mp this.2).2⟩

lemma vertex_mem (h : IsTriangulation W 𝒯) {z : Plane} (hz : z ∈ W) {T : Finset Plane}
    (hT : T ∈ 𝒯) (hp : z ∈ convexHull ℝ (T : Set Plane)) : z ∈ T := by
  classical
  obtain ⟨S, hS, hzS⟩ := (h.vertices z).mp hz
  have h3 : z ∈ convexHull ℝ ((S ∩ T : Finset Plane) : Set Plane) := by
    rw [Finset.coe_inter, ← h.face_to_face S hS T hT]; exact ⟨subset_convexHull ℝ _ hzS, hp⟩
  have key := (h.nondegenerate S hS).convexHull_inter (t₁ := {z}) (t₂ := S ∩ T)
    (by simpa using hzS) Finset.inter_subset_left
  have h4 : z ∈ convexHull ℝ ((({z} : Finset Plane) : Set Plane) ∩ ((S ∩ T : Finset Plane) : Set Plane)) := by
    rw [key]; exact ⟨subset_convexHull ℝ _ (by simp), h3⟩
  obtain ⟨y, hy1, hy2⟩ := convexHull_nonempty_iff.mp ⟨z, h4⟩
  have : y = z := by simpa using hy1
  subst this
  exact (Finset.mem_inter.mp (Finset.mem_coe.mp hy2)).2

/-- oriented edge of the triangulation, left to right, on the line `Y = s X + k` -/
structure Ed (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ) (a b : Plane) (s k : ℝ) : Prop where
  ex : ∃ T ∈ 𝒯, a ∈ T ∧ b ∈ T
  lt : X a < X b
  ha : Y a = s * X a + k
  hb : Y b = s * X b + k

lemma line_ex {X Y : Plane →ₗ[ℝ] ℝ} {a b : Plane} (h : X a < X b) :
    ∃ s k, Y a = s * X a + k ∧ Y b = s * X b + k := by
  have h' : X b - X a ≠ 0 := by linarith
  refine ⟨(Y b - Y a) / (X b - X a), Y a - (Y b - Y a) / (X b - X a) * X a, by ring, ?_⟩
  field_simp
  ring

/-- parameter of the point over `t` -/
lemma param {X Y : Plane →ₗ[ℝ] ℝ} {a b : Plane} {s k t : ℝ} (h : X a < X b)
    (ha : Y a = s * X a + k) (hb : Y b = s * X b + k) :
    X ((1 - (t - X a) / (X b - X a)) • a + ((t - X a) / (X b - X a)) • b) = t ∧
    Y ((1 - (t - X a) / (X b - X a)) • a + ((t - X a) / (X b - X a)) • b) = s * t + k := by
  have h' : X b - X a ≠ 0 := by linarith
  constructor
  · simp only [map_add, map_smul, smul_eq_mul]; field_simp; ring
  · simp only [map_add, map_smul, smul_eq_mul, ha, hb]; field_simp; ring

lemma param_pos {xa xb t : ℝ} (h1 : xa < t) (h2 : t < xb) :
    0 < (t - xa) / (xb - xa) ∧ (t - xa) / (xb - xa) < 1 :=
  ⟨div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩

lemma param_nn {xa xb t : ℝ} (h : xa < xb) (h1 : xa ≤ t) (h2 : t ≤ xb) :
    0 ≤ (t - xa) / (xb - xa) ∧ (t - xa) / (xb - xa) ≤ 1 :=
  ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩

/-- a vertical segment between two points of a convex hull -/
lemma between_mem {X Y : Plane →ₗ[ℝ] ℝ} (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z')
    {U : Set Plane} {p q z : Plane} (hp : p ∈ convexHull ℝ U) (hq : q ∈ convexHull ℝ U)
    (h1 : X p = X z) (h2 : X q = X z) (h3 : Y p ≤ Y z) (h4 : Y z ≤ Y q) : z ∈ convexHull ℝ U := by
  rcases eq_or_lt_of_le (h3.trans h4) with h | h
  · have : p = z := inj _ _ h1 (by linarith)
    exact this ▸ hp
  · have h' : Y q - Y p ≠ 0 := by linarith
    have := param_nn h h3 h4
    have e : (1 - (Y z - Y p) / (Y q - Y p)) • p + ((Y z - Y p) / (Y q - Y p)) • q = z := by
      apply inj
      · simp only [map_add, map_smul, smul_eq_mul, h1, h2]; ring
      · simp only [map_add, map_smul, smul_eq_mul]; field_simp; ring
    rw [← e]; exact combo_mem hp hq this.1 this.2

/-- A vertex between two edges of a triangle is a vertex of the triangle. -/
lemma btw (h : IsTriangulation W 𝒯) {X Y : Plane →ₗ[ℝ] ℝ}
    (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z')
    {T : Finset Plane} (hT : T ∈ 𝒯) {a b a' b' z : Plane} {s k s' k' : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (ha' : a' ∈ T) (hb' : b' ∈ T) (hz : z ∈ W)
    (hab : X a < X b) (hab' : X a' < X b')
    (e1 : Y a = s * X a + k) (e2 : Y b = s * X b + k)
    (e1' : Y a' = s' * X a' + k') (e2' : Y b' = s' * X b' + k')
    (h1 : X a ≤ X z) (h2 : X z ≤ X b) (h1' : X a' ≤ X z) (h2' : X z ≤ X b')
    (g1 : s * X z + k ≤ Y z) (g2 : Y z ≤ s' * X z + k') : z ∈ T := by
  apply vertex_mem h hz hT
  have p := param (t := X z) hab e1 e2
  have p' := param (t := X z) hab' e1' e2'
  have n := param_nn hab h1 h2
  have n' := param_nn hab' h1' h2'
  refine between_mem inj (combo_mem (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) n.1 n.2)
    (combo_mem (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb') n'.1 n'.2) p.1 p'.1 ?_ ?_
  · rw [p.2]; exact g1
  · rw [p'.2]; exact g2

lemma col_core {X Y : Plane →ₗ[ℝ] ℝ} {a b c m : Plane} {u v w : ℝ} (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hs : u + v + w = 1) (hm : u • a + v • b + w • c = m)
    {s k s' k' : ℝ} (e1 : Y a = s * X a + k) (e2 : Y b = s * X b + k)
    (e1' : Y a = s' * X a + k') (e2' : Y c = s' * X c + k')
    (h : (X a < X m ∧ X m < X b ∧ X m < X c) ∨ (X m < X a ∧ X b < X m ∧ X c < X m)) :
    (s * X m + k ≤ Y m ∧ Y m ≤ s' * X m + k') ∨ (s' * X m + k' ≤ Y m ∧ Y m ≤ s * X m + k) := by
  have hX : X m = u * X a + v * X b + w * X c := by
    rw [← hm]; simp
  have hY : Y m = u * Y a + v * Y b + w * Y c := by
    rw [← hm]; simp
  have hu' : u = 1 - v - w := by linarith
  have hk : k = Y a - s * X a := by linarith
  have hk' : k' = Y a - s' * X a := by linarith
  have i1 : (Y m - (s * X m + k)) = w * (X c - X a) * (s' - s) := by
    rw [hY, e2, e2', hX, hu', hk, hk']; ring
  have i2 : (Y m - (s' * X m + k')) = v * (X b - X a) * (s - s') := by
    rw [hY, e2, e2', hX, hu', hk, hk']; ring
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases le_total s s' with hh | hh
  · left
    have := mul_nonneg (mul_nonneg hw (by linarith : 0 ≤ X c - X a)) (by linarith : 0 ≤ s' - s)
    have := mul_nonneg (mul_nonneg hv (by linarith : 0 ≤ X b - X a)) (by linarith : 0 ≤ s' - s)
    constructor <;> linarith
  · right
    have := mul_nonneg (mul_nonneg hw (by linarith : 0 ≤ X c - X a)) (by linarith : 0 ≤ s - s')
    have := mul_nonneg (mul_nonneg hv (by linarith : 0 ≤ X b - X a)) (by linarith : 0 ≤ s - s')
    constructor <;> linarith
  · right
    have := mul_nonneg (mul_nonneg hw (by linarith : 0 ≤ X a - X c)) (by linarith : 0 ≤ s' - s)
    have := mul_nonneg (mul_nonneg hv (by linarith : 0 ≤ X a - X b)) (by linarith : 0 ≤ s' - s)
    constructor <;> linarith
  · left
    have := mul_nonneg (mul_nonneg hw (by linarith : 0 ≤ X a - X c)) (by linarith : 0 ≤ s - s')
    have := mul_nonneg (mul_nonneg hv (by linarith : 0 ≤ X a - X b)) (by linarith : 0 ≤ s - s')
    constructor <;> linarith

/-- the apex version of the column lemma -/
lemma col_apex {T : Finset Plane} (hT : T ∈ 𝒯) {X Y : Plane →ₗ[ℝ] ℝ} {m a b c : Plane}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hbc : b ≠ c) {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (hm : u • a + v • b + w • c = m)
    (h : (X a < X m ∧ X m < X b ∧ X m < X c) ∨ (X m < X a ∧ X b < X m ∧ X c < X m)) :
    ∃ a b a' b' s k s' k', a ∈ T ∧ b ∈ T ∧ a' ∈ T ∧ b' ∈ T ∧ Ed 𝒯 X Y a b s k ∧ Ed 𝒯 X Y a' b' s' k' ∧
      X a < X m ∧ X m < X b ∧ X a' < X m ∧ X m < X b' ∧ (a ≠ a' ∨ b ≠ b') ∧
      s * X m + k ≤ Y m ∧ Y m ≤ s' * X m + k' := by
  rcases h with h | h
  · obtain ⟨s, k, e1, e2⟩ := line_ex (X := X) (Y := Y) (h.1.trans h.2.1)
    obtain ⟨s', k', e1', e2'⟩ := line_ex (X := X) (Y := Y) (h.1.trans h.2.2)
    have E1 : Ed 𝒯 X Y a b s k := ⟨⟨T, hT, ha, hb⟩, h.1.trans h.2.1, e1, e2⟩
    have E2 : Ed 𝒯 X Y a c s' k' := ⟨⟨T, hT, ha, hc⟩, h.1.trans h.2.2, e1', e2'⟩
    rcases col_core hv hw hs hm e1 e2 e1' e2' (Or.inl h) with g | g
    · exact ⟨a, b, a, c, s, k, s', k', ha, hb, ha, hc, E1, E2, h.1, h.2.1, h.1, h.2.2, Or.inr hbc, g⟩
    · exact ⟨a, c, a, b, s', k', s, k, ha, hc, ha, hb, E2, E1, h.1, h.2.2, h.1, h.2.1, Or.inr hbc.symm, g⟩
  · obtain ⟨s, k, e2, e1⟩ := line_ex (X := X) (Y := Y) (h.2.1.trans h.1)
    obtain ⟨s', k', e2', e1'⟩ := line_ex (X := X) (Y := Y) (h.2.2.trans h.1)
    have E1 : Ed 𝒯 X Y b a s k := ⟨⟨T, hT, hb, ha⟩, h.2.1.trans h.1, e2, e1⟩
    have E2 : Ed 𝒯 X Y c a s' k' := ⟨⟨T, hT, hc, ha⟩, h.2.2.trans h.1, e2', e1'⟩
    rcases col_core hv hw hs hm e1 e2 e1' e2' (Or.inr h) with g | g
    · exact ⟨b, a, c, a, s, k, s', k', hb, ha, hc, ha, E1, E2, h.2.1, h.1, h.2.2, h.1, Or.inl hbc, g⟩
    · exact ⟨c, a, b, a, s', k', s, k, hc, ha, hb, ha, E2, E1, h.2.2, h.1, h.2.1, h.1, Or.inl hbc.symm, g⟩

/-- column lemma for a triangle -/
lemma col {T : Finset Plane} (hT : T ∈ 𝒯) (hc : T.card = 3) {X Y : Plane →ₗ[ℝ] ℝ} {m : Plane}
    (hm : m ∈ convexHull ℝ (T : Set Plane)) (hg : ∀ a ∈ T, X a ≠ X m) :
    ∃ a b a' b' s k s' k', a ∈ T ∧ b ∈ T ∧ a' ∈ T ∧ b' ∈ T ∧ Ed 𝒯 X Y a b s k ∧ Ed 𝒯 X Y a' b' s' k' ∧
      X a < X m ∧ X m < X b ∧ X a' < X m ∧ X m < X b' ∧ (a ≠ a' ∨ b ≠ b') ∧
      s * X m + k ≤ Y m ∧ Y m ≤ s' * X m + k' := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hTe⟩ := Finset.card_eq_three.mp hc
  have ha : a ∈ T := by rw [hTe]; simp
  have hb : b ∈ T := by rw [hTe]; simp
  have hc : c ∈ T := by rw [hTe]; simp
  obtain ⟨f, hf0, hf1, hfm⟩ := Finset.mem_convexHull'.mp hm
  have fa := hf0 a ha
  have fb := hf0 b hb
  have fc := hf0 c hc
  rw [hTe, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hf1 hfm
  have hX : X m = f a * X a + f b * X b + f c * X c := by rw [← hfm]; simp; ring
  have ga := hg a ha
  have gb := hg b hb
  have gc := hg c hc
  have A1 := col_apex (Y := Y) (X := X) (m := m) hT ha hb hc hbc fb fc (by linarith : f a + f b + f c = 1)
    (by rw [← hfm]; module)
  have A2 := col_apex (Y := Y) (X := X) (m := m) hT hb ha hc hac fa fc (by linarith : f b + f a + f c = 1)
    (by rw [← hfm]; module)
  have A3 := col_apex (Y := Y) (X := X) (m := m) hT hc ha hb hab fa fb (by linarith : f c + f a + f b = 1)
    (by rw [← hfm]; module)
  have q : f a * (X m - X a) + f b * (X m - X b) + f c * (X m - X c) = 0 := by
    have : f a * (X m - X a) + f b * (X m - X b) + f c * (X m - X c) = (f a + (f b + f c)) * X m - (f a * X a + f b * X b + f c * X c) := by ring
    rw [this, hf1, ← hX]; ring
  have fin : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 < x ∧ 0 < y ∧ 0 < z →
      f a * x + f b * y + f c * z = 0 → False := by
    rintro x y z - - - ⟨hx, hy, hz⟩ h
    have q1 := mul_nonneg fa hx.le
    have q2 := mul_nonneg fb hy.le
    have q3 := mul_nonneg fc hz.le
    have z1 : f a = 0 := by
      rcases mul_eq_zero.mp (by linarith : f a * x = 0) with h | h <;> linarith
    have z2 : f b = 0 := by
      rcases mul_eq_zero.mp (by linarith : f b * y = 0) with h | h <;> linarith
    have z3 : f c = 0 := by
      rcases mul_eq_zero.mp (by linarith : f c * z = 0) with h | h <;> linarith
    linarith
  rcases lt_or_gt_of_ne ga with ha | ha <;> rcases lt_or_gt_of_ne gb with hb | hb <;>
    rcases lt_or_gt_of_ne gc with hc' | hc'
  · exact (fin (X m - X a) (X m - X b) (X m - X c) (by linarith) (by linarith) (by linarith)
      ⟨by linarith, by linarith, by linarith⟩ q).elim
  · exact A3 (Or.inr ⟨hc', ha, hb⟩)
  · exact A2 (Or.inr ⟨hb, ha, hc'⟩)
  · exact A1 (Or.inl ⟨ha, hb, hc'⟩)
  · exact A1 (Or.inr ⟨ha, hb, hc'⟩)
  · exact A2 (Or.inl ⟨hb, ha, hc'⟩)
  · exact A3 (Or.inl ⟨hc', ha, hb⟩)
  · exact (fin (X a - X m) (X b - X m) (X c - X m) (by linarith) (by linarith) (by linarith)
      ⟨by linarith, by linarith, by linarith⟩ (by linarith)).elim

/-- the point with given coordinates -/
noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

lemma pt_ext {z z' : Plane} (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) : z = z' := by
  ext i; fin_cases i
  · exact h0
  · exact h1

noncomputable def pL : Plane := pt 0 0
noncomputable def pV : Plane := pt (9/10) 0
noncomputable def pC : Plane := pt 1 10000
noncomputable def pD : Plane := pt 1 (-10000)

/-- edge crossing the column `t` -/
structure Cr (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ) (t : ℝ) (a b : Plane) (s k : ℝ) : Prop
    extends Ed 𝒯 X Y a b s k where
  l : X a < t
  r : t < X b

section frame
variable {X Y : Plane →ₗ[ℝ] ℝ} {t : ℝ}

lemma Ed.memW (h : IsTriangulation W 𝒯) {a b : Plane} {s k : ℝ} (e : Ed 𝒯 X Y a b s k) :
    a ∈ W ∧ b ∈ W := by
  obtain ⟨T, hT, ha, hb⟩ := e.ex
  exact ⟨(h.vertices a).mpr ⟨T, hT, ha⟩, (h.vertices b).mpr ⟨T, hT, hb⟩⟩

lemma Ed.ne {a b : Plane} {s k : ℝ} (e : Ed 𝒯 X Y a b s k) : a ≠ b := by
  rintro rfl; exact lt_irrefl _ e.lt

/-- the crossing point -/
lemma Cr.pt {a b : Plane} {s k : ℝ} (e : Cr 𝒯 X Y t a b s k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ X ((1 - r) • a + r • b) = t ∧ Y ((1 - r) • a + r • b) = s * t + k := by
  have p := param (t := t) e.lt e.ha e.hb
  have q := param_pos e.l e.r
  exact ⟨_, q.1, q.2, p.1, p.2⟩

lemma ht_inj (h : IsTriangulation W 𝒯)
    (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z')
    {a b a' b' : Plane} {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (hh : s * t + k = s' * t + k') : a = a' ∧ b = b' := by
  classical
  obtain ⟨T, hT, ha, hb⟩ := e.ex
  obtain ⟨S, hS, ha', hb'⟩ := e'.ex
  obtain ⟨r, r0, r1, x1, y1⟩ := e.pt
  obtain ⟨r', r0', r1', x1', y1'⟩ := e'.pt
  have hp : (1 - r) • a + r • b = (1 - r') • a' + r' • b' := inj _ _ (by rw [x1, x1']) (by rw [y1, y1', hh])
  have h1 : (1 - r) • a + r • b ∈ convexHull ℝ ((({a', b'} : Finset Plane)) : Set Plane) := by
    rw [hp]; exact combo_mem (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) r0'.le r1'.le
  have hsub : (({a', b'} : Finset Plane)) ⊆ S := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have h2 := edge_sub h hT hS ha hb e.ne r0 r1 (convexHull_mono (by exact_mod_cast hsub) h1)
  have h3 := sub_of_pt (h.nondegenerate S hS) hsub h2.1 h2.2 e.ne r0 r1 h1
  have l1 := e.l; have l2 := e.r; have l3 := e'.l; have l4 := e'.r
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  constructor
  · rcases h3.1 with h | h
    · exact h
    · rw [h] at l1; linarith
  · rcases h3.2 with h | h
    · rw [h] at l2; linarith
    · exact h

lemma cover (h : IsTriangulation W 𝒯) {m : Plane} (hm : m ∈ convexHull ℝ (W : Set Plane)) :
    ∃ T ∈ 𝒯, m ∈ convexHull ℝ (T : Set Plane) := by
  rw [← h.covers] at hm; simpa using hm

lemma conv_T_W (h : IsTriangulation W 𝒯) {T : Finset Plane} (hT : T ∈ 𝒯) :
    convexHull ℝ (T : Set Plane) ⊆ convexHull ℝ (W : Set Plane) := by
  apply convexHull_mono
  intro z hz; exact (h.vertices z).mpr ⟨T, hT, hz⟩

lemma consec (h : IsTriangulation W 𝒯)
    (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z') (gen : ∀ w ∈ W, X w ≠ t)
    {a b a' b' : Plane} {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (hh : s' * t + k' < s * t + k)
    (hn : ∀ a₁ b₁ s₁ k₁, Cr 𝒯 X Y t a₁ b₁ s₁ k₁ → s₁ * t + k₁ < s * t + k → s₁ * t + k₁ ≤ s' * t + k') :
    ∃ T ∈ 𝒯, a ∈ T ∧ b ∈ T ∧ a' ∈ T ∧ b' ∈ T := by
  obtain ⟨T, hT, ha, hb⟩ := e.ex
  obtain ⟨S, hS, ha', hb'⟩ := e'.ex
  obtain ⟨r, r0, r1, x1, y1⟩ := e.pt
  obtain ⟨r', r0', r1', x1', y1'⟩ := e'.pt
  set p := (1 - r) • a + r • b with hp
  set p' := (1 - r') • a' + r' • b' with hp'
  have m1 : p ∈ convexHull ℝ (W : Set Plane) := conv_T_W h hT
    (combo_mem (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) r0.le r1.le)
  have m2 : p' ∈ convexHull ℝ (W : Set Plane) := conv_T_W h hS
    (combo_mem (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb') r0'.le r1'.le)
  have m3 := combo_mem m1 m2 (r := 1/2) (by norm_num) (by norm_num)
  set m := (1 - (1/2:ℝ)) • p + (1/2:ℝ) • p' with hm
  have xm : X m = t := by rw [hm]; simp only [map_add, map_smul, smul_eq_mul, x1, x1']; ring
  have ym : Y m = ((s * t + k) + (s' * t + k')) / 2 := by
    rw [hm]; simp only [map_add, map_smul, smul_eq_mul, y1, y1']; ring
  obtain ⟨U, hU, mU⟩ := cover h m3
  obtain ⟨c, d, c', d', σ, κ, σ', κ', hc, hd, hc', hd', E1, E2, i1, i2, i3, i4, -, i5, i6⟩ :=
    col (Y := Y) hU (h.card_eq_three U hU) mU
      (fun w hw => by rw [xm]; exact gen w ((h.vertices w).mpr ⟨U, hU, hw⟩))
  rw [xm] at i1 i2 i3 i4 i5 i6
  have C1 : Cr 𝒯 X Y t c d σ κ := ⟨E1, i1, i2⟩
  have C2 : Cr 𝒯 X Y t c' d' σ' κ' := ⟨E2, i3, i4⟩
  have j1 : σ * t + κ ≤ s' * t + k' := hn _ _ _ _ C1 (by linarith)
  have j2 : s * t + k ≤ σ' * t + κ' := by
    by_contra hcon
    have := hn _ _ _ _ C2 (by linarith)
    linarith
  obtain ⟨ρ, ρ0, ρ1, u1, v1⟩ := C1.pt
  obtain ⟨ρ', ρ0', ρ1', u1', v1'⟩ := C2.pt
  have n1 := combo_mem (subset_convexHull ℝ (U : Set Plane) hc) (subset_convexHull ℝ _ hd) ρ0.le ρ1.le
  have n2 := combo_mem (subset_convexHull ℝ (U : Set Plane) hc') (subset_convexHull ℝ _ hd') ρ0'.le ρ1'.le
  have q1 : p ∈ convexHull ℝ (U : Set Plane) := between_mem inj n1 n2 (by rw [u1, x1]) (by rw [u1', x1])
    (by rw [v1, y1]; linarith) (by rw [v1', y1]; linarith)
  have q2 : p' ∈ convexHull ℝ (U : Set Plane) := between_mem inj n1 n2 (by rw [u1, x1']) (by rw [u1', x1'])
    (by rw [v1, y1']; linarith) (by rw [v1', y1']; linarith)
  have w1 := edge_sub h hT hU ha hb e.ne r0 r1 q1
  have w2 := edge_sub h hS hU ha' hb' e'.ne r0' r1' q2
  exact ⟨U, hU, w1.1, w1.2, w2.1, w2.2⟩

/-- the next lower crossing edge -/
lemma next_down (h : IsTriangulation W 𝒯)
    (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z') (gen : ∀ w ∈ W, X w ≠ t)
    {a b a' b' : Plane} {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (hh : s' * t + k' < s * t + k) :
    ∃ a₁ b₁ s₁ k₁, Cr 𝒯 X Y t a₁ b₁ s₁ k₁ ∧ s₁ * t + k₁ < s * t + k ∧ s' * t + k' ≤ s₁ * t + k₁ ∧
      ∃ T ∈ 𝒯, a ∈ T ∧ b ∈ T ∧ a₁ ∈ T ∧ b₁ ∈ T := by
  classical
  let H : Plane × Plane → ℝ := fun p => Y p.1 + (Y p.2 - Y p.1) / (X p.2 - X p.1) * (t - X p.1)
  have Hh : ∀ a b s k, Cr 𝒯 X Y t a b s k → H (a, b) = s * t + k := by
    intro a b s k c
    have := c.lt
    have h' : X b - X a ≠ 0 := by linarith
    simp only [H, c.ha, c.hb]; field_simp; ring
  let F := (W ×ˢ W).filter (fun p => ∃ s₁ k₁, Cr 𝒯 X Y t p.1 p.2 s₁ k₁ ∧ s₁ * t + k₁ < s * t + k)
  have memF : ∀ a₁ b₁ s₁ k₁, Cr 𝒯 X Y t a₁ b₁ s₁ k₁ → s₁ * t + k₁ < s * t + k → (a₁, b₁) ∈ F := by
    intro a₁ b₁ s₁ k₁ c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (c.toEd.memW h), s₁, k₁, c, hc⟩
  obtain ⟨⟨a₁, b₁⟩, hF, hmax⟩ := Finset.exists_max_image F H ⟨_, memF _ _ _ _ e' hh⟩
  obtain ⟨-, s₁, k₁, c, hc⟩ := Finset.mem_filter.mp hF
  have hmax' : ∀ a₂ b₂ s₂ k₂, Cr 𝒯 X Y t a₂ b₂ s₂ k₂ → s₂ * t + k₂ < s * t + k → s₂ * t + k₂ ≤ s₁ * t + k₁ := by
    intro a₂ b₂ s₂ k₂ c₂ hc₂
    have := hmax _ (memF _ _ _ _ c₂ hc₂)
    rwa [Hh _ _ _ _ c₂, Hh _ _ _ _ c] at this
  exact ⟨a₁, b₁, s₁, k₁, c, hc, hmax' _ _ _ _ e' hh, consec h inj gen e c hc hmax'⟩

/-- the highest crossing edge dominates the whole vertex set -/
lemma top_edge (h : IsTriangulation W 𝒯) (gen : ∀ w ∈ W, X w ≠ t) {P Q : Plane} (hP : P ∈ W) (hQ : Q ∈ W)
    (h1 : X P < t) (h2 : t < X Q) :
    ∃ a b s k, Cr 𝒯 X Y t a b s k ∧ (∀ w ∈ W, Y w ≤ s * X w + k) ∧
      (∀ a' b' s' k', Cr 𝒯 X Y t a' b' s' k' → s' * t + k' ≤ s * t + k) := by
  classical
  let H : Plane × Plane → ℝ := fun p => Y p.1 + (Y p.2 - Y p.1) / (X p.2 - X p.1) * (t - X p.1)
  have Hh : ∀ a b s k, Cr 𝒯 X Y t a b s k → H (a, b) = s * t + k := by
    intro a b s k c
    have := c.lt
    have h' : X b - X a ≠ 0 := by linarith
    simp only [H, c.ha, c.hb]; field_simp; ring
  let F := (W ×ˢ W).filter (fun p => ∃ s₁ k₁, Cr 𝒯 X Y t p.1 p.2 s₁ k₁)
  have memF : ∀ a₁ b₁ s₁ k₁, Cr 𝒯 X Y t a₁ b₁ s₁ k₁ → (a₁, b₁) ∈ F := by
    intro a₁ b₁ s₁ k₁ c
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (c.toEd.memW h), s₁, k₁, c⟩
  -- every hull point of the column lies below some crossing edge
  have dom : ∀ m ∈ convexHull ℝ (W : Set Plane), X m = t →
      ∃ a b s k, Cr 𝒯 X Y t a b s k ∧ Y m ≤ s * t + k := by
    intro m hm xm
    obtain ⟨U, hU, mU⟩ := cover h hm
    obtain ⟨c, d, c', d', σ, κ, σ', κ', hc, hd, hc', hd', E1, E2, i1, i2, i3, i4, -, i5, i6⟩ :=
      col (Y := Y) hU (h.card_eq_three U hU) mU
        (fun w hw => by rw [xm]; exact gen w ((h.vertices w).mpr ⟨U, hU, hw⟩))
    rw [xm] at i3 i4 i6
    exact ⟨c', d', σ', κ', ⟨E2, i3, i4⟩, i6⟩
  have pq := param_pos h1 h2
  obtain ⟨s0, k0, z1, z2⟩ := line_ex (X := X) (Y := Y) (h1.trans h2)
  have pr := param (t := t) (h1.trans h2) z1 z2
  obtain ⟨a', b', s', k', c', -⟩ := dom _ (combo_mem (subset_convexHull ℝ (W : Set Plane) hP)
    (subset_convexHull ℝ _ hQ) pq.1.le pq.2.le) pr.1
  obtain ⟨⟨a, b⟩, hF, hmax⟩ := Finset.exists_max_image F H ⟨_, memF _ _ _ _ c'⟩
  obtain ⟨-, s, k, c⟩ := Finset.mem_filter.mp hF
  have hmax' : ∀ a₂ b₂ s₂ k₂, Cr 𝒯 X Y t a₂ b₂ s₂ k₂ → s₂ * t + k₂ ≤ s * t + k := by
    intro a₂ b₂ s₂ k₂ c₂
    have := hmax _ (memF _ _ _ _ c₂)
    rwa [Hh _ _ _ _ c₂, Hh _ _ _ _ c] at this
  refine ⟨a, b, s, k, c, ?_, hmax'⟩
  have hab := c.toEd.memW h
  intro w hw
  have c1 := c.l; have c2 := c.r
  simp only at c1 c2
  rcases lt_or_gt_of_ne (gen w hw) with hlt | hgt
  · obtain ⟨σ, κ, y1, y2⟩ := line_ex (X := X) (Y := Y) (hlt.trans c2)
    have pr := param (t := t) (hlt.trans c2) y1 y2
    have pq := param_pos hlt c2
    obtain ⟨a₂, b₂, s₂, k₂, c₂, g⟩ := dom _ (combo_mem (subset_convexHull ℝ (W : Set Plane) hw)
      (subset_convexHull ℝ _ hab.2) pq.1.le pq.2.le) pr.1
    rw [pr.2] at g
    have g2 := g.trans (hmax' _ _ _ _ c₂)
    have := c.hb
    simp only at this
    have hs : s ≤ σ := by
      by_contra hcon
      linarith [mul_pos (sub_pos.mpr (not_le.mp hcon)) (sub_pos.mpr c2)]
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr (hlt.trans c2)).le]
  · obtain ⟨σ, κ, y1, y2⟩ := line_ex (X := X) (Y := Y) (c1.trans hgt)
    have pr := param (t := t) (c1.trans hgt) y1 y2
    have pq := param_pos c1 hgt
    obtain ⟨a₂, b₂, s₂, k₂, c₂, g⟩ := dom _ (combo_mem (subset_convexHull ℝ (W : Set Plane) hab.1)
      (subset_convexHull ℝ _ hw) pq.1.le pq.2.le) pr.1
    rw [pr.2] at g
    have g2 := g.trans (hmax' _ _ _ _ c₂)
    have := c.ha
    simp only at this
    have hs : σ ≤ s := by
      by_contra hcon
      linarith [mul_pos (sub_pos.mpr (not_le.mp hcon)) (sub_pos.mpr c1)]
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr (c1.trans hgt)).le]

/-- switching the sign of the vertical coordinate -/
lemma Cr.neg {a b : Plane} {s k : ℝ} (c : Cr 𝒯 X Y t a b s k) : Cr 𝒯 X (-Y) t a b (-s) (-k) where
  ex := c.ex
  lt := c.lt
  ha := by have := c.ha; simp only [LinearMap.neg_apply]; linarith
  hb := by have := c.hb; simp only [LinearMap.neg_apply]; linarith
  l := c.l
  r := c.r

lemma bot_edge (h : IsTriangulation W 𝒯) (gen : ∀ w ∈ W, X w ≠ t) {P Q : Plane} (hP : P ∈ W) (hQ : Q ∈ W)
    (h1 : X P < t) (h2 : t < X Q) :
    ∃ a b s k, Cr 𝒯 X Y t a b s k ∧ (∀ w ∈ W, s * X w + k ≤ Y w) ∧
      (∀ a' b' s' k', Cr 𝒯 X Y t a' b' s' k' → s * t + k ≤ s' * t + k') := by
  obtain ⟨a, b, s, k, c, h3, h4⟩ := top_edge (Y := -Y) h gen hP hQ h1 h2
  refine ⟨a, b, -s, -k, by simpa using c.neg, ?_, ?_⟩
  · intro w hw; have := h3 w hw; simp only [LinearMap.neg_apply] at this; linarith
  · intro a' b' s' k' c'; have := h4 _ _ _ _ c'.neg; linarith

end frame

/-- a segment on the boundary of the hull -/
def Sup (W e : Finset Plane) : Prop :=
  ∃ φ : Plane →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∃ c, (∀ a ∈ e, φ a = c) ∧ ∀ w ∈ W, φ w ≤ c

/-- `e` has points strictly on both sides of the column `t` -/
def crs (X : Plane →ₗ[ℝ] ℝ) (t : ℝ) (e : Finset Plane) : Prop :=
  ∃ a ∈ e, ∃ b ∈ e, X a < t ∧ t < X b

section measure
open MeasureTheory Set

lemma crs_iff {X : Plane →ₗ[ℝ] ℝ} {e : Finset Plane} {p q : Plane} (he : ∀ z, z ∈ e ↔ z = p ∨ z = q) (t : ℝ) :
    crs X t e ↔ t ∈ Ioo (min (X p) (X q)) (max (X p) (X q)) := by
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    rw [he] at ha hb
    constructor
    · rcases ha with rfl | rfl
      · exact (min_le_left _ _).trans_lt h1
      · exact (min_le_right _ _).trans_lt h1
    · rcases hb with rfl | rfl
      · exact h2.trans_le (le_max_left _ _)
      · exact h2.trans_le (le_max_right _ _)
  · rintro ⟨h1, h2⟩
    have m1 := (he p).mpr (Or.inl rfl)
    have m2 := (he q).mpr (Or.inr rfl)
    rcases le_total (X p) (X q) with h | h
    · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
      exact ⟨p, m1, q, m2, h1, h2⟩
    · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
      exact ⟨q, m2, p, m1, h1, h2⟩

open Classical in
lemma count_one (E : Finset (Finset Plane)) (p q : Finset Plane → Plane)
    (hE : ∀ e ∈ E, ∀ z, z ∈ e ↔ z = p e ∨ z = q e) (X : Plane →ₗ[ℝ] ℝ) (F : Finset ℝ)
    {α β : ℝ} (hab : α ≤ β) (n : ℕ)
    (h : ∀ t ∈ Ioo α β, t ∉ F → n ≤ (E.filter (crs X t)).card) :
    (n : ℝ) * (β - α) ≤ ∑ e ∈ E, volume.real (Ioo (min (X (p e)) (X (q e))) (max (X (p e)) (X (q e))) ∩ Ioo α β) := by
  let A : Finset Plane → Set ℝ := fun e => Ioo (min (X (p e)) (X (q e))) (max (X (p e)) (X (q e)))
  have hA : ∀ e, MeasurableSet (A e) := fun e => measurableSet_Ioo
  have int1 : ∀ e, Integrable ((A e).indicator (fun _ => (1:ℝ))) (volume.restrict (Ioo α β)) := by
    intro e
    exact (integrable_const (1:ℝ)).indicator (hA e)
  have e1 : ∫ t in Ioo α β, (∑ e ∈ E, (A e).indicator (fun _ => (1:ℝ)) t) =
      ∑ e ∈ E, volume.real (A e ∩ Ioo α β) := by
    rw [integral_finsetSum _ (fun e _ => int1 e)]
    apply Finset.sum_congr rfl
    intro e _
    rw [integral_indicator (hA e)]
    simp [Measure.real, Measure.restrict_apply, hA e]
  have e2 : ∫ t in Ioo α β, (n:ℝ) = n * (β - α) := by
    simp [Real.volume_real_Ioo_of_le hab, mul_comm]
  change _ ≤ ∑ e ∈ E, volume.real (A e ∩ Ioo α β)
  rw [← e1, ← e2]
  apply integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun e _ => int1 e))
  have hF : ∀ᵐ t ∂(volume.restrict (Ioo α β)), t ∉ (F : Set ℝ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (F.finite_toSet.measure_zero _))
  filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht hI
  have := h t hI (by simpa using ht)
  calc (n:ℝ) ≤ ((E.filter (crs X t)).card : ℝ) := by exact_mod_cast this
    _ = ∑ e ∈ E, (if crs X t e then (1:ℝ) else 0) := by simp
    _ = ∑ e ∈ E, (A e).indicator (fun _ => (1:ℝ)) t := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [indicator, crs_iff (hE e he) t, A]

lemma count_two (E : Finset (Finset Plane)) (p q : Finset Plane → Plane)
    (hE : ∀ e ∈ E, ∀ z, z ∈ e ↔ z = p e ∨ z = q e) (X : Plane →ₗ[ℝ] ℝ) (F : Finset ℝ)
    {α β γ : ℝ} (hab : α ≤ β) (hbc : β ≤ γ) (n m : ℕ)
    (h1 : ∀ t ∈ Ioo α β, t ∉ F → ∃ G ⊆ E, n ≤ G.card ∧ ∀ e ∈ G, crs X t e)
    (h2 : ∀ t ∈ Ioo β γ, t ∉ F → ∃ G ⊆ E, m ≤ G.card ∧ ∀ e ∈ G, crs X t e) :
    (n : ℝ) * (β - α) + m * (γ - β) ≤ ∑ e ∈ E, |X (p e) - X (q e)| := by
  classical
  have c1 := count_one E p q hE X F hab n (fun t ht hF => by
    obtain ⟨G, g1, g2, g3⟩ := h1 t ht hF
    exact g2.trans (Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨g1 he, g3 e he⟩)))
  have c2 := count_one E p q hE X F hbc m (fun t ht hF => by
    obtain ⟨G, g1, g2, g3⟩ := h2 t ht hF
    exact g2.trans (Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨g1 he, g3 e he⟩)))
  refine (add_le_add c1 c2).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  set A := Ioo (min (X (p e)) (X (q e))) (max (X (p e)) (X (q e)))
  have hv : volume.real A = |X (p e) - X (q e)| := by
    rw [Real.volume_real_Ioo_of_le min_le_max, max_sub_min_eq_abs']
  have fin : volume A ≠ ⊤ := by simp [A]
  rw [← hv, ← measureReal_union ?_ (measurableSet_Ioo.inter measurableSet_Ioo)
    (measure_ne_top_of_subset inter_subset_left fin) (measure_ne_top_of_subset inter_subset_left fin)]
  · exact measureReal_mono (union_subset inter_subset_left inter_subset_left) fin
  · rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    exact lt_asymm h1.2 h2.1

/-- coordinates -/
def co (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun z := z i
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- rotated coordinate -/
noncomputable def rot (θ : ℝ) : Plane →ₗ[ℝ] ℝ := Real.cos θ • co 0 + Real.sin θ • co 1

lemma rot_apply (θ : ℝ) (z : Plane) : rot θ z = Real.cos θ * z 0 + Real.sin θ * z 1 := by
  rfl

lemma dist_sq (a b : Plane) : dist a b = √((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, sq_abs]

lemma int_rot (a b : Plane) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), |rot θ a - rot θ b| = (∫ θ in (0:ℝ)..(2 * Real.pi), |Real.cos θ|) * dist a b := by
  set z : ℂ := ⟨a 0 - b 0, a 1 - b 1⟩ with hz
  have hn : ‖z‖ = dist a b := by
    rw [dist_sq, Complex.norm_eq_sqrt_sq_add_sq]
  have h1 : ∀ θ, |rot θ a - rot θ b| = dist a b * |Real.cos (θ - z.arg)| := by
    intro θ
    have hr : ‖z‖ * Real.cos z.arg = a 0 - b 0 := Complex.norm_mul_cos_arg z
    have hi : ‖z‖ * Real.sin z.arg = a 1 - b 1 := Complex.norm_mul_sin_arg z
    have : rot θ a - rot θ b = ‖z‖ * Real.cos (θ - z.arg) := by
      rw [rot_apply, rot_apply, Real.cos_sub]; linear_combination -Real.cos θ * hr - Real.sin θ * hi
    rw [this, abs_mul, abs_of_nonneg (norm_nonneg z), hn]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, mul_comm]
  congr 1
  have per : Function.Periodic (fun x => |Real.cos x|) (2 * Real.pi) := by
    intro x; simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|)]
  have := per.intervalIntegral_add_eq (0 - z.arg) 0
  rw [zero_add] at this
  rw [← this]; congr 1; ring

lemma K_pos : 0 < ∫ θ in (0:ℝ)..(2 * Real.pi), |Real.cos θ| := by
  apply intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun _ _ => abs_nonneg _)
  exact ⟨0, ⟨le_refl _, by positivity⟩, by simp⟩

lemma perim_le (E : Finset (Finset Plane)) (p q : Finset Plane → Plane) (l c d : Plane)
    (h : ∀ θ, |rot θ l - rot θ c| + |rot θ c - rot θ d| + |rot θ l - rot θ d| ≤
      ∑ e ∈ E, |rot θ (p e) - rot θ (q e)|) :
    dist l c + dist c d + dist l d ≤ ∑ e ∈ E, dist (p e) (q e) := by
  have cont : ∀ a b : Plane, Continuous (fun θ => |rot θ a - rot θ b|) := by
    intro a b; simp only [rot_apply]; fun_prop
  have ii : ∀ a b : Plane, IntervalIntegrable (fun θ => |rot θ a - rot θ b|) volume 0 (2 * Real.pi) :=
    fun a b => (cont a b).intervalIntegrable _ _
  have c2 : Continuous (fun θ => |rot θ l - rot θ c| + |rot θ c - rot θ d|) := (cont l c).add (cont c d)
  have c3 : Continuous (fun θ => |rot θ l - rot θ c| + |rot θ c - rot θ d| + |rot θ l - rot θ d|) :=
    c2.add (cont l d)
  have m := intervalIntegral.integral_mono (μ := volume) (a := 0) (b := 2 * Real.pi) (by positivity)
    (c3.intervalIntegrable _ _)
    ((continuous_finsetSum E (fun e _ => cont (p e) (q e))).intervalIntegrable _ _) h
  rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) (ii l d),
    intervalIntegral.integral_add (ii l c) (ii c d),
    intervalIntegral.integral_finsetSum (fun e _ => ii (p e) (q e))] at m
  simp only [int_rot] at m
  rw [← Finset.mul_sum, ← mul_add, ← mul_add] at m
  exact le_of_mul_le_mul_left m K_pos

end measure

/-- the standing situation: a triangulation whose inner edges are short -/
structure Ctx (W : Finset Plane) (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ)
    (l v c d : Plane) : Prop where
  tri : IsTriangulation W 𝒯
  inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z'
  basis : ∀ φ : Plane →ₗ[ℝ] ℝ, ∃ α β : ℝ, ∀ z, φ z = α * X z + β * Y z
  lW : l ∈ W
  vW : v ∈ W
  cW : c ∈ W
  dW : d ∈ W
  lx : X l = 0
  ly : Y l = 0
  vx : X v = 9/10
  vy : Y v = 0
  cx : X c = 1
  cy : Y c = 10000
  dx : X d = 1
  dy : Y d = -10000
  up : ∀ w ∈ W, Y w ≤ 10002
  lo : ∀ w ∈ W, -10002 ≤ Y w
  short : ∀ T ∈ 𝒯, ∀ a ∈ T, ∀ b ∈ T, (∀ e : Finset Plane, (∀ z, z ∈ e ↔ z = a ∨ z = b) → ¬ Sup W e) →
    a ≠ b → |X a - X b| ≤ 32/10 ∧ |Y a - Y b| ≤ 32/10

/-- supporting pair -/
def SupP (W : Finset Plane) (a b : Plane) : Prop :=
  ∃ φ : Plane →ₗ[ℝ] ℝ, φ ≠ 0 ∧ φ a = φ b ∧ ∀ w ∈ W, φ w ≤ φ a

lemma supP_of {W e : Finset Plane} {a b : Plane} (he : ∀ z, z ∈ e ↔ z = a ∨ z = b) (h : Sup W e) :
    SupP W a b := by
  obtain ⟨φ, h0, c, h1, h2⟩ := h
  have ha := h1 a ((he a).mpr (Or.inl rfl))
  have hb := h1 b ((he b).mpr (Or.inr rfl))
  exact ⟨φ, h0, by rw [ha, hb], by rw [ha]; exact h2⟩

section struct
variable {X Y : Plane →ₗ[ℝ] ℝ} {l v c d : Plane} {t : ℝ}

lemma Ctx.neg (C : Ctx W 𝒯 X Y l v c d) : Ctx W 𝒯 X (-Y) l v d c where
  tri := C.tri
  inj := fun z z' h1 h2 => C.inj z z' h1 (by simpa using h2)
  basis := fun φ => by
    obtain ⟨α, β, h⟩ := C.basis φ
    exact ⟨α, -β, fun z => by rw [h]; simp⟩
  lW := C.lW
  vW := C.vW
  cW := C.dW
  dW := C.cW
  lx := C.lx
  ly := by simp [C.ly]
  vx := C.vx
  vy := by simp [C.vy]
  cx := C.dx
  cy := by simp [C.dy]
  dx := C.cx
  dy := by simp [C.cy]
  up := fun w hw => by have := C.lo w hw; simp only [LinearMap.neg_apply]; linarith
  lo := fun w hw => by have := C.up w hw; simp only [LinearMap.neg_apply]; linarith
  short := fun T hT a ha b hb h hab => by
    have := C.short T hT a ha b hb h hab
    refine ⟨this.1, ?_⟩
    simp only [LinearMap.neg_apply]
    rw [show -Y a - -Y b = -(Y a - Y b) by ring, abs_neg]; exact this.2

lemma Ctx.short' (C : Ctx W 𝒯 X Y l v c d) {T : Finset Plane} (hT : T ∈ 𝒯) {a b : Plane} (ha : a ∈ T)
    (hb : b ∈ T) (h : ¬ SupP W a b) (hab : a ≠ b) : |X a - X b| ≤ 32/10 ∧ |Y a - Y b| ≤ 32/10 :=
  C.short T hT a ha b hb (fun _ he hs => h (supP_of he hs)) hab

lemma sup_line (C : Ctx W 𝒯 X Y l v c d) {a b : Plane} {s k : ℝ} (h : SupP W a b) (hx : X a ≠ X b)
    (ha : Y a = s * X a + k) (hb : Y b = s * X b + k) :
    (∀ w ∈ W, Y w ≤ s * X w + k) ∨ (∀ w ∈ W, s * X w + k ≤ Y w) := by
  obtain ⟨φ, h0, h1, h2⟩ := h
  obtain ⟨α, β, hφ⟩ := C.basis φ
  rw [hφ, hφ, ha, hb] at h1
  have h3 : (X a - X b) * (α + β * s) = 0 := by linear_combination h1
  have h4 : α = -(β * s) := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (by linarith) hx
    · linarith
  have h5 : ∀ w ∈ W, β * (Y w - (s * X w + k)) ≤ 0 := by
    intro w hw
    have := h2 w hw
    rw [hφ, hφ, ha, h4] at this
    linarith
  rcases lt_trichotomy β 0 with hb | hb | hb
  · right; intro w hw
    by_contra hc
    have := mul_pos_of_neg_of_neg hb (by linarith : Y w - (s * X w + k) < 0)
    linarith [h5 w hw]
  · exfalso; apply h0; ext z
    · have := hφ z; simp [this, h4, hb]
  · left; intro w hw
    by_contra hc
    have := mul_pos hb (by linarith : 0 < Y w - (s * X w + k))
    linarith [h5 w hw]

lemma sup_vert (C : Ctx W 𝒯 X Y l v c d) {a b : Plane} (h : SupP W a b) (hx : X a = X b)
    (hy : Y a ≠ Y b) : (∀ w ∈ W, X w ≤ X a) ∨ (∀ w ∈ W, X a ≤ X w) := by
  obtain ⟨φ, h0, h1, h2⟩ := h
  obtain ⟨α, β, hφ⟩ := C.basis φ
  rw [hφ, hφ, hx] at h1
  have hb : β = 0 := by
    have : β * (Y a - Y b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linarith) hy
  have h5 : ∀ w ∈ W, α * (X w - X a) ≤ 0 := by
    intro w hw
    have := h2 w hw
    rw [hφ, hφ, hb] at this
    linarith
  rcases lt_trichotomy α 0 with ha | ha | ha
  · right; intro w hw
    by_contra hc
    have := mul_pos_of_neg_of_neg ha (by linarith : X w - X a < 0)
    linarith [h5 w hw]
  · exfalso; apply h0; ext z
    · have := hφ z; simp [this, ha, hb]
  · left; intro w hw
    by_contra hc
    have := mul_pos ha (by linarith : 0 < X w - X a)
    linarith [h5 w hw]

/-- a line weakly above both ends is above the crossing point -/
lemma Cr.le_of {a b : Plane} {s k σ κ : ℝ} (e : Cr 𝒯 X Y t a b s k) (h1 : Y a ≤ σ * X a + κ)
    (h2 : Y b ≤ σ * X b + κ) : s * t + k ≤ σ * t + κ := by
  have := e.ha; have := e.hb; have := e.l; have := e.r
  rcases le_total s σ with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr e.l).le]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr e.r).le]

lemma Cr.ge_of {a b : Plane} {s k σ κ : ℝ} (e : Cr 𝒯 X Y t a b s k) (h1 : σ * X a + κ ≤ Y a)
    (h2 : σ * X b + κ ≤ Y b) : σ * t + κ ≤ s * t + k := by
  have := e.neg.le_of (σ := -σ) (κ := -κ) (by simp only [LinearMap.neg_apply]; linarith)
    (by simp only [LinearMap.neg_apply]; linarith)
  linarith

/-- an edge with crossing edges strictly above and below is not supporting -/
lemma nsup (C : Ctx W 𝒯 X Y l v c d) {a b a₁ b₁ a₂ b₂ : Plane} {s k s₁ k₁ s₂ k₂ : ℝ}
    (e : Cr 𝒯 X Y t a b s k) (e₁ : Cr 𝒯 X Y t a₁ b₁ s₁ k₁) (e₂ : Cr 𝒯 X Y t a₂ b₂ s₂ k₂)
    (h1 : s * t + k < s₁ * t + k₁) (h2 : s₂ * t + k₂ < s * t + k) : ¬ SupP W a b := by
  intro h
  have m1 := e₁.toEd.memW C.tri
  have m2 := e₂.toEd.memW C.tri
  rcases sup_line C h e.lt.ne e.ha e.hb with g | g
  · linarith [e₁.le_of (g _ m1.1) (g _ m1.2)]
  · linarith [e₂.ge_of (g _ m2.1) (g _ m2.2)]

lemma share {T : Finset Plane} (hc : T.card = 3) {a b a' b' : Plane} (ha : a ∈ T) (hb : b ∈ T)
    (ha' : a' ∈ T) (hb' : b' ∈ T) (h1 : X a < t) (h2 : t < X b) (h1' : X a' < t) (h2' : t < X b') :
    a = a' ∨ b = b' := by
  classical
  by_contra hcon
  push Not at hcon
  have n1 : a ≠ b := by rintro rfl; linarith
  have n2 : a ≠ b' := by rintro rfl; linarith
  have n3 : b ≠ a' := by rintro rfl; linarith
  have n4 : a' ≠ b' := by rintro rfl; linarith
  have hs : ({a, b, a', b'} : Finset Plane) ⊆ T := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [n1, n2, hcon.1]),
    Finset.card_insert_of_notMem (by simp [n3, hcon.2]), Finset.card_pair n4] at this
  omega

lemma elems {T : Finset Plane} (hc : T.card = 3) {a b a' b' : Plane} (ha : a ∈ T) (hb : b ∈ T)
    (ha' : a' ∈ T) (hb' : b' ∈ T) (h1 : X a < t) (h2 : t < X b) (h1' : X a' < t) (h2' : t < X b')
    (hne : a ≠ a' ∨ b ≠ b') {z : Plane} (hz : z ∈ T) : z = a ∨ z = b ∨ z = a' ∨ z = b' := by
  classical
  by_contra hcon
  push Not at hcon
  have n1 : a ≠ b := by rintro rfl; linarith
  have n2 : a ≠ b' := by rintro rfl; linarith
  have n3 : b ≠ a' := by rintro rfl; linarith
  rcases hne with hne | hne
  · have hs : ({z, a, b, a'} : Finset Plane) ⊆ T := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2.1, hcon.2.2.1]),
      Finset.card_insert_of_notMem (by simp [n1, hne]), Finset.card_pair n3] at this
    omega
  · have hs : ({z, a, b, b'} : Finset Plane) ⊆ T := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2.1, hcon.2.2.2]),
      Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_pair hne] at this
    omega

lemma ne_of_ht {a b a' b' : Plane} {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (h : s' * t + k' < s * t + k) : a ≠ a' ∨ b ≠ b' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨rfl, rfl⟩ := hcon
  have := e.le_of (σ := s') (κ := k') e'.ha.le e'.hb.le
  linarith

/-- no vertex lies strictly inside the columns and between two edges of one triangle -/
lemma btwF (C : Ctx W 𝒯 X Y l v c d) {T : Finset Plane} (hT : T ∈ 𝒯) {a b a' b' z : Plane}
    {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (hne : a ≠ a' ∨ b ≠ b') (hz : z ∈ W)
    (ha : a ∈ T) (hb : b ∈ T) (ha' : a' ∈ T) (hb' : b' ∈ T)
    (h1 : X a < X z) (h2 : X z < X b) (h1' : X a' < X z) (h2' : X z < X b')
    (g1 : s * X z + k ≤ Y z) (g2 : Y z ≤ s' * X z + k') : False := by
  have := btw C.tri C.inj hT ha hb ha' hb' hz e.lt e'.lt e.ha e.hb e'.ha e'.hb h1.le h2.le h1'.le h2'.le g1 g2
  rcases elems (C.tri.card_eq_three T hT) ha hb ha' hb' e.l e.r e'.l e'.r hne this with rfl | rfl | rfl | rfl <;>
    linarith

lemma right_high {s k t xa ya xq yq : ℝ} (h0 : 0 ≤ k) (h1 : 10000 ≤ s + k) (ha : ya = s * xa + k)
    (hq : yq = s * xq + k) (hya : ya ≤ 10002) (ht : 1/100 < t) (ht' : t < 8/10) (hxa : xa < t)
    (hxq : t < xq) (hxq' : xq ≤ t + 32/10) : 100 ≤ yq := by
  rcases le_total xq 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) h0, mul_nonneg (by linarith : 0 ≤ xq) (sub_nonneg.mpr h1)]
  · by_contra hc
    push Not at hc
    have hs : s < -3300 := by
      by_contra hs
      push Not at hs
      nlinarith [mul_nonneg (by linarith : 0 ≤ s + 3300) (sub_nonneg.mpr h)]
    nlinarith [mul_pos (by linarith : 0 < -3300 - s) (by linarith : 0 < 8/10 - xa)]

/-- the four relevant edges of a column: top, its successor, the predecessor of the bottom, bottom -/
structure Four (W : Finset Plane) (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ) (t : ℝ)
    (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Plane) (s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃ : ℝ) : Prop where
  e0 : Cr 𝒯 X Y t a₀ b₀ s₀ k₀
  e1 : Cr 𝒯 X Y t a₁ b₁ s₁ k₁
  e2 : Cr 𝒯 X Y t a₂ b₂ s₂ k₂
  e3 : Cr 𝒯 X Y t a₃ b₃ s₃ k₃
  top : ∀ w ∈ W, Y w ≤ s₀ * X w + k₀
  bot : ∀ w ∈ W, s₃ * X w + k₃ ≤ Y w
  h1 : s₁ * t + k₁ < s₀ * t + k₀
  h2 : s₃ * t + k₃ < s₂ * t + k₂
  n1 : ¬ SupP W a₁ b₁
  n2 : ¬ SupP W a₂ b₂
  T0 : ∃ T ∈ 𝒯, a₀ ∈ T ∧ b₀ ∈ T ∧ a₁ ∈ T ∧ b₁ ∈ T
  T2 : ∃ T ∈ 𝒯, a₂ ∈ T ∧ b₂ ∈ T ∧ a₃ ∈ T ∧ b₃ ∈ T
  w1 : |Y a₁ - Y a₂| ≤ 10
  w2 : |Y a₁ - Y b₂| ≤ 10
  w3 : |Y b₁ - Y a₂| ≤ 10
  w4 : |Y b₁ - Y b₂| ≤ 10

variable {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Plane} {s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃ : ℝ}

lemma Four.neg (F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃) :
    Four W 𝒯 X (-Y) t a₃ b₃ a₂ b₂ a₁ b₁ a₀ b₀ (-s₃) (-k₃) (-s₂) (-k₂) (-s₁) (-k₁) (-s₀) (-k₀) where
  e0 := F.e3.neg
  e1 := F.e2.neg
  e2 := F.e1.neg
  e3 := F.e0.neg
  top := fun w hw => by have := F.bot w hw; simp only [LinearMap.neg_apply]; linarith
  bot := fun w hw => by have := F.top w hw; simp only [LinearMap.neg_apply]; linarith
  h1 := by have := F.h2; linarith
  h2 := by have := F.h1; linarith
  n1 := F.n2
  n2 := F.n1
  T0 := by obtain ⟨T, h, h1, h2, h3, h4⟩ := F.T2; exact ⟨T, h, h3, h4, h1, h2⟩
  T2 := by obtain ⟨T, h, h1, h2, h3, h4⟩ := F.T0; exact ⟨T, h, h3, h4, h1, h2⟩
  w1 := by have := F.w1; simp only [LinearMap.neg_apply]; rwa [show -Y a₂ - -Y a₁ = Y a₁ - Y a₂ by ring]
  w2 := by have := F.w3; simp only [LinearMap.neg_apply]; rwa [show -Y a₂ - -Y b₁ = Y b₁ - Y a₂ by ring]
  w3 := by have := F.w2; simp only [LinearMap.neg_apply]; rwa [show -Y b₂ - -Y a₁ = Y a₁ - Y b₂ by ring]
  w4 := by have := F.w4; simp only [LinearMap.neg_apply]; rwa [show -Y b₂ - -Y b₁ = Y b₁ - Y b₂ by ring]

lemma km_pos {xa xb s k : ℝ} (ha : xa < 0) (hb : 0 < xb) (h1 : 0 < s * xa + k) (h2 : 0 < s * xb + k) :
    0 < k := by
  rcases le_total s 0 with h | h
  · linarith [mul_nonneg (neg_nonneg.mpr h) hb.le]
  · linarith [mul_nonneg h (neg_pos.mpr ha).le]

lemma Four.notRight (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10)
    (F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃) : a₀ = a₁ := by
  obtain ⟨T, hT, p1, p2, p3, p4⟩ := F.T0
  obtain ⟨S, hS, q1, q2, q3, q4⟩ := F.T2
  rcases share (C.tri.card_eq_three T hT) p1 p2 p3 p4 F.e0.l F.e0.r F.e1.l F.e1.r with h | h
  · exact h
  exfalso
  have t1 := F.top l C.lW
  have t2 := F.top c C.cW
  have u1 := F.bot l C.lW
  have u2 := F.bot d C.dW
  rw [C.lx, C.ly] at t1 u1
  rw [C.cx, C.cy] at t2
  rw [C.dx, C.dy] at u2
  have s1 := abs_le.mp (C.short' hT p3 p4 F.n1 F.e1.ne).1
  have s2 := abs_le.mp (C.short' hS q1 q2 F.n2 F.e2.ne).1
  have r1 : 100 ≤ Y b₁ := right_high (by linarith) (by linarith) F.e0.ha (h ▸ F.e0.hb)
    (C.up _ (F.e0.toEd.memW C.tri).1) ht ht' F.e0.l F.e1.r (by linarith [F.e1.l])
  have w3 := abs_le.mp F.w3
  have w4 := abs_le.mp F.w4
  rcases share (C.tri.card_eq_three S hS) q1 q2 q3 q4 F.e2.l F.e2.r F.e3.l F.e3.r with g | g
  · -- the bottom edge starts at the left end of `e2`
    have hY : Y a₂ = s₃ * X a₂ + k₃ := g ▸ F.e3.ha
    have hx : X a₂ < 0 := by
      by_contra hx
      push Not at hx
      have := F.e2.l
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ -10000 - (s₃ + k₃)), mul_nonneg (by linarith : 0 ≤ 1 - X a₂) (by linarith : 0 ≤ -k₃)]
    have hk : 0 < k₂ := km_pos (xa := X a₂) (xb := X b₂) (s := s₂) hx (by linarith [F.e2.r])
      (by rw [← F.e2.ha]; linarith) (by rw [← F.e2.hb]; linarith)
    exact btwF C hS F.e3 F.e2 (ne_of_ht F.e2 F.e3 F.h2 |>.imp Ne.symm Ne.symm) C.lW q3 q4 q1 q2
      (by rw [C.lx, ← g]; exact hx) (by rw [C.lx]; linarith [F.e3.r]) (by rw [C.lx]; exact hx)
      (by rw [C.lx]; linarith [F.e2.r]) (by rw [C.lx, C.ly]; linarith) (by rw [C.lx, C.ly]; linarith)
  · have r2 : 100 ≤ -Y b₂ := right_high (s := -s₃) (k := -k₃) (xa := X a₃) (ya := -Y a₃) (xq := X b₂) (by linarith) (by linarith)
      (by rw [F.e3.ha]; ring) (by rw [g, F.e3.hb]; ring)
      (by linarith [C.lo _ (F.e3.toEd.memW C.tri).1]) ht ht' F.e3.l F.e2.r (by linarith [F.e2.l])
    linarith

/-- the inner cluster reaches down to height `≤ 0` -/
lemma Four.low (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10)
    (F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃) :
    Y a₁ ≤ 10 ∧ Y b₁ ≤ 10 := by
  have g : a₃ = a₂ := F.neg.notRight C.neg ht ht'
  obtain ⟨S, hS, q1, q2, q3, q4⟩ := F.T2
  have u1 := F.bot l C.lW
  have u2 := F.bot d C.dW
  rw [C.lx, C.ly] at u1
  rw [C.dx, C.dy] at u2
  have w1 := abs_le.mp F.w1
  have w2 := abs_le.mp F.w2
  have w3 := abs_le.mp F.w3
  have w4 := abs_le.mp F.w4
  by_contra hcon
  have h1 : 0 < Y a₂ := by
    by_contra h; apply hcon; constructor <;> linarith
  have h2 : 0 < Y b₂ := by
    by_contra h; apply hcon; constructor <;> linarith
  have hY : Y a₂ = s₃ * X a₂ + k₃ := g ▸ F.e3.ha
  have hx : X a₂ < 0 := by
    by_contra hx
    push Not at hx
    have := F.e2.l
    nlinarith [mul_nonneg hx (by linarith : 0 ≤ -10000 - (s₃ + k₃)), mul_nonneg (by linarith : 0 ≤ 1 - X a₂) (by linarith : 0 ≤ -k₃)]
  have hk : 0 < k₂ := km_pos (xa := X a₂) (xb := X b₂) (s := s₂) hx (by linarith [F.e2.r])
    (by rw [← F.e2.ha]; linarith) (by rw [← F.e2.hb]; linarith)
  exact btwF C hS F.e3 F.e2 (ne_of_ht F.e2 F.e3 F.h2 |>.imp Ne.symm Ne.symm) C.lW q3 q4 q1 q2
    (by rw [C.lx, g]; exact hx) (by rw [C.lx]; linarith [F.e3.r]) (by rw [C.lx]; exact hx)
    (by rw [C.lx]; linarith [F.e2.r]) (by rw [C.lx, C.ly]; linarith) (by rw [C.lx, C.ly]; linarith)

lemma top_high {s k t xq yq xb yb : ℝ} (h0 : 0 ≤ k) (h1 : 10000 ≤ s + k) (hq : yq = s * xq + k)
    (hb : yb = s * xb + k) (hyq : yq ≤ 20) (ht : 1/100 < t) (ht' : t < 8/10) (hxq : xq < t)
    (hxb : t < xb) : 100 ≤ yb := by
  rcases le_total xb 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) h0, mul_nonneg (by linarith : 0 ≤ xb) (sub_nonneg.mpr h1)]
  · have hs : 0 ≤ s := by
      by_contra hs
      push Not at hs
      nlinarith [mul_pos (neg_pos.mpr hs) (by linarith : 0 < 1 - xq)]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]

/-- main structural conclusion at the top -/
lemma Four.struct (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10)
    (F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ s₀ k₀ s₁ k₁ s₂ k₂ s₃ k₃) :
    a₀ = a₁ ∧ 1 ≤ X b₁ ∧ 0 < s₁ * (9/10) + k₁ := by
  have g : a₀ = a₁ := F.notRight C ht ht'
  have lw := F.low C ht ht'
  have up := F.neg.low C.neg ht ht'
  simp only [LinearMap.neg_apply] at up
  obtain ⟨T, hT, p1, p2, p3, p4⟩ := F.T0
  have t1 := F.top l C.lW
  have t2 := F.top c C.cW
  have t3 := F.top v C.vW
  rw [C.lx, C.ly] at t1
  rw [C.cx, C.cy] at t2
  rw [C.vx, C.vy] at t3
  have w1 := abs_le.mp F.w1
  have w3 := abs_le.mp F.w3
  have hq : Y a₁ = s₀ * X a₁ + k₀ := g ▸ F.e0.ha
  have hb0 : 100 ≤ Y b₀ := top_high (by linarith) (by linarith) hq F.e0.hb (by linarith) ht ht' F.e1.l F.e0.r
  have hbb : b₀ ≠ b₁ := by rintro h; rw [h] at hb0; linarith
  have hsup : SupP W b₀ b₁ := by
    by_contra h
    have := abs_le.mp (C.short' hT p2 p4 h hbb).2
    linarith
  have hx1 : 1 ≤ X b₁ := by
    by_contra hx
    push Not at hx
    have ea := F.e1.l; have eb := F.e1.r; have e0 := F.e0.r
    rcases lt_trichotomy (X b₀) (X b₁) with hlt | heq | hgt
    · obtain ⟨S, K, y1, y2⟩ := line_ex (X := X) (Y := Y) hlt
      have hS : S < 0 := by
        by_contra hS
        push Not at hS
        linarith [mul_nonneg hS (sub_pos.mpr hlt).le]
      rcases sup_line C hsup hlt.ne y1 y2 with h | h
      · have := h c C.cW
        rw [C.cx, C.cy] at this
        linarith [mul_pos (neg_pos.mpr hS) (sub_pos.mpr hx)]
      · have := h _ (F.e1.toEd.memW C.tri).1
        linarith [mul_pos (neg_pos.mpr hS) (by linarith : 0 < X b₀ - X a₁)]
    · rcases sup_vert C hsup heq (by linarith) with h | h
      · have := h c C.cW; rw [C.cx] at this; linarith
      · have := h _ (F.e1.toEd.memW C.tri).1; linarith
    · obtain ⟨S, K, y2, y1⟩ := line_ex (X := X) (Y := Y) hgt
      have hS : 0 < S := by
        by_contra hS
        push Not at hS
        linarith [mul_nonneg (neg_nonneg.mpr hS) (sub_pos.mpr hgt).le]
      rcases sup_line C hsup hgt.ne' y1 y2 with h | h
      · have h1 := h _ (F.e1.toEd.memW C.tri).1
        have h2 := F.top _ (F.e1.toEd.memW C.tri).2
        have h3 := F.e0.hb
        -- both lines pass through `b₀`
        have h4 : S ≤ s₀ := by
          by_contra hc
          push Not at hc
          linarith [mul_pos (sub_pos.mpr hc) (by linarith : 0 < X b₀ - X a₁)]
        have h5 : s₀ ≤ S := by
          by_contra hc
          push Not at hc
          linarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hgt)]
        have h6 : S = s₀ := le_antisymm h4 h5
        rw [h6] at y1 y2
        have := F.e1.ge_of hq.ge (by linarith : s₀ * X b₁ + k₀ ≤ Y b₁)
        linarith [F.h1]
      · have := h d C.dW
        rw [C.dx, C.dy] at this
        linarith [mul_pos hS (sub_pos.mpr hx)]
  refine ⟨g, hx1, ?_⟩
  by_contra hcon
  push Not at hcon
  have ea := F.e1.l
  have hv : v ∈ T := by
    rcases le_total (9/10) (X b₀) with h | h
    · exact btw C.tri C.inj hT p3 p4 p1 p2 C.vW F.e1.lt F.e0.lt F.e1.ha F.e1.hb F.e0.ha F.e0.hb
        (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx, g]; linarith) (by rw [C.vx]; exact h)
        (by rw [C.vx, C.vy]; exact hcon) (by rw [C.vx, C.vy]; exact t3)
    · have hlt : X b₀ < X b₁ := by linarith
      obtain ⟨S, K, y1, y2⟩ := line_ex (X := X) (Y := Y) hlt
      rcases sup_line C hsup hlt.ne y1 y2 with h' | h'
      · have := h' v C.vW
        exact btw C.tri C.inj hT p3 p4 p2 p4 C.vW F.e1.lt hlt F.e1.ha F.e1.hb y1 y2
          (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; linarith)
          (by rw [C.vx, C.vy]; exact hcon) this
      · exfalso
        have := h' d C.dW
        rw [C.dx, C.dy] at this
        rcases le_total 0 S with hS | hS
        · linarith [mul_nonneg hS (by linarith : 0 ≤ 1 - X b₀)]
        · linarith [mul_nonneg (neg_nonneg.mpr hS) (by linarith : 0 ≤ X b₁ - 1)]
  have vx := C.vx; have vy := C.vy
  rcases elems (C.tri.card_eq_three T hT) p1 p2 p3 p4 F.e0.l F.e0.r F.e1.l F.e1.r
    (ne_of_ht F.e0 F.e1 F.h1) hv with rfl | rfl | rfl | rfl
  · linarith [F.e0.l]
  · linarith
  · linarith
  · linarith

end struct

lemma win2 {a b a' b' : ℝ} (h1 : -(32/10) ≤ a - b ∧ a - b ≤ 32/10) (h2 : -(32/10) ≤ a' - b' ∧ a' - b' ≤ 32/10)
    (h : a = a' ∨ b = b') : |a - a'| ≤ 64/10 ∧ |a - b'| ≤ 64/10 ∧ |b - a'| ≤ 64/10 ∧ |b - b'| ≤ 64/10 := by
  obtain ⟨p1, p2⟩ := h1
  obtain ⟨p3, p4⟩ := h2
  simp only [abs_le]
  rcases h with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma win3 {a b a' b' a'' b'' : ℝ} (h1 : -(32/10) ≤ a - b ∧ a - b ≤ 32/10) (h2 : -(32/10) ≤ a' - b' ∧ a' - b' ≤ 32/10)
    (h3 : -(32/10) ≤ a'' - b'' ∧ a'' - b'' ≤ 32/10) (h : a = a' ∨ b = b') (h' : a' = a'' ∨ b' = b'') :
    |a - a''| ≤ 10 ∧ |a - b''| ≤ 10 ∧ |b - a''| ≤ 10 ∧ |b - b''| ≤ 10 := by
  obtain ⟨p1, p2⟩ := h1
  obtain ⟨p3, p4⟩ := h2
  obtain ⟨p5, p6⟩ := h3
  simp only [abs_le]
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

section chain
variable {X Y : Plane →ₗ[ℝ] ℝ} {l v c d : Plane} {t : ℝ}

/-- a top and a bottom edge never lie in one triangle -/
lemma kappa_zero_aux (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10)
    {q b₀ b₃ : Plane} {s₀ k₀ s₃ k₃ : ℝ} {T : Finset Plane} (hT : T ∈ 𝒯)
    (e0 : Cr 𝒯 X Y t q b₀ s₀ k₀) (e3 : Cr 𝒯 X Y t q b₃ s₃ k₃)
    (top : ∀ w ∈ W, Y w ≤ s₀ * X w + k₀) (bot : ∀ w ∈ W, s₃ * X w + k₃ ≤ Y w)
    (hh : s₃ * t + k₃ < s₀ * t + k₀)
    (p1 : q ∈ T) (p2 : b₀ ∈ T) (p3 : b₃ ∈ T) (hY : |Y q| ≤ 20) (hx : X b₀ ≤ X b₃) : False := by
  have t1 := top l C.lW
  have t2 := top c C.cW
  have t3 := top v C.vW
  have u1 := bot l C.lW
  have u2 := bot d C.dW
  have u3 := bot v C.vW
  rw [C.lx, C.ly] at t1 u1
  rw [C.cx, C.cy] at t2
  rw [C.dx, C.dy] at u2
  rw [C.vx, C.vy] at t3 u3
  have hY' := abs_le.mp hY
  have h0 : 100 ≤ Y b₀ := top_high (by linarith) (by linarith) e0.ha e0.hb (by linarith) ht ht' e0.l e0.r
  have h3 : 100 ≤ -Y b₃ := top_high (s := -s₃) (k := -k₃) (xq := X q) (yq := -Y q) (xb := X b₃)
    (by linarith) (by linarith) (by rw [e3.ha]; ring) (by rw [e3.hb]; ring) (by linarith) ht ht' e3.l e3.r
  have hne : b₀ ≠ b₃ := by rintro h; rw [h] at h0; linarith
  have ea := e0.l
  have hv : v ∈ T := by
    rcases le_total (9/10) (X b₀) with h | h
    · exact btw C.tri C.inj hT p1 p3 p1 p2 C.vW e3.lt e0.lt e3.ha e3.hb e0.ha e0.hb
        (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; exact h)
        (by rw [C.vx, C.vy]; exact u3) (by rw [C.vx, C.vy]; exact t3)
    · have hsup : SupP W b₀ b₃ := by
        by_contra h
        have := abs_le.mp (C.short' hT p2 p3 h hne).2
        linarith
      have qW := (e0.toEd.memW C.tri).1
      rcases eq_or_lt_of_le hx with heq | hlt
      · exfalso
        rcases sup_vert C hsup heq (by linarith) with h | h
        · have := h c C.cW; rw [C.cx] at this; linarith
        · have := h _ qW; linarith [e0.r]
      · obtain ⟨S, K, y1, y2⟩ := line_ex (X := X) (Y := Y) hlt
        have hS : S < 0 := by
          by_contra hS
          push Not at hS
          linarith [mul_nonneg hS (sub_pos.mpr hlt).le]
        rcases sup_line C hsup hlt.ne y1 y2 with h' | h'
        · have h1 := h' c C.cW
          rw [C.cx, C.cy] at h1
          have h2 := h' v C.vW
          have hx1 : 1 ≤ X b₃ := by
            by_contra hx
            push Not at hx
            linarith [mul_pos (neg_pos.mpr hS) (sub_pos.mpr hx)]
          exact btw C.tri C.inj hT p1 p3 p2 p3 C.vW e3.lt hlt e3.ha e3.hb y1 y2
            (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; linarith) (by rw [C.vx]; linarith)
            (by rw [C.vx, C.vy]; exact u3) h2
        · exfalso
          have := h' _ qW
          linarith [mul_pos (neg_pos.mpr hS) (by linarith [e0.r] : 0 < X b₀ - X q)]
  have vx := C.vx; have vy := C.vy
  rcases elems (C.tri.card_eq_three T hT) p1 p2 p1 p3 e0.l e0.r e3.l e3.r
    (ne_of_ht e0 e3 hh) hv with rfl | rfl | rfl | rfl <;> linarith

lemma kappa_zero (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10)
    {a₀ b₀ a₃ b₃ : Plane} {s₀ k₀ s₃ k₃ : ℝ} {T : Finset Plane} (hT : T ∈ 𝒯)
    (e0 : Cr 𝒯 X Y t a₀ b₀ s₀ k₀) (e3 : Cr 𝒯 X Y t a₃ b₃ s₃ k₃)
    (top : ∀ w ∈ W, Y w ≤ s₀ * X w + k₀) (bot : ∀ w ∈ W, s₃ * X w + k₃ ≤ Y w)
    (hh : s₃ * t + k₃ < s₀ * t + k₀)
    (p1 : a₀ ∈ T) (p2 : b₀ ∈ T) (p3 : a₃ ∈ T) (p4 : b₃ ∈ T) : False := by
  have t1 := top l C.lW
  have t2 := top c C.cW
  have u1 := bot l C.lW
  have u2 := bot d C.dW
  rw [C.lx, C.ly] at t1 u1
  rw [C.cx, C.cy] at t2
  rw [C.dx, C.dy] at u2
  have hne := ne_of_ht e0 e3 hh
  rcases share (C.tri.card_eq_three T hT) p1 p2 p3 p4 e0.l e0.r e3.l e3.r with h | h
  · subst h
    have a1 := e0.ha
    have a2 := e3.ha
    have hx : 0 ≤ X a₀ := by
      by_contra hx
      push Not at hx
      exact btwF C hT e3 e0 (hne.imp Ne.symm Ne.symm) C.lW p3 p4 p1 p2 (by rw [C.lx]; exact hx)
        (by rw [C.lx]; linarith [e3.r]) (by rw [C.lx]; exact hx) (by rw [C.lx]; linarith [e0.r])
        (by rw [C.lx, C.ly]; linarith) (by rw [C.lx, C.ly]; linarith)
    have hx1 : X a₀ < 1 := by linarith [e0.l]
    have y1 : 0 ≤ Y a₀ := by
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ s₀ + k₀), mul_nonneg (sub_pos.mpr hx1).le (by linarith : 0 ≤ k₀)]
    have y2 : Y a₀ ≤ 0 := by
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ -(s₃ + k₃)), mul_nonneg (sub_pos.mpr hx1).le (by linarith : 0 ≤ -k₃)]
    have y3 : Y a₀ = 0 := le_antisymm y2 y1
    rcases le_total (X b₀) (X b₃) with hb | hb
    · exact kappa_zero_aux C ht ht' hT e0 e3 top bot hh p1 p2 p4 (by rw [y3]; norm_num) hb
    · exact kappa_zero_aux C.neg ht ht' hT e3.neg e0.neg
        (fun w hw => by have := bot w hw; simp only [LinearMap.neg_apply]; linarith)
        (fun w hw => by have := top w hw; simp only [LinearMap.neg_apply]; linarith)
        (by linarith) p1 p4 p2 (by simp [y3]) hb
  · subst h
    have a1 := e0.hb
    have a2 := e3.hb
    have := e0.r
    rcases lt_or_ge 1 (X b₀) with hx | hx
    · exact btwF C hT e3 e0 (hne.imp Ne.symm Ne.symm) C.cW p3 p4 p1 p2 (by rw [C.cx]; linarith [e3.l])
        (by rw [C.cx]; exact hx) (by rw [C.cx]; linarith [e0.l]) (by rw [C.cx]; exact hx)
        (by rw [C.cx, C.cy]; linarith) (by rw [C.cx, C.cy]; linarith)
    · have hp : 0 < X b₀ := by linarith
      nlinarith [mul_pos hp (by linarith : 0 < s₀ + k₀), mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ k₀),
        mul_pos hp (by linarith : 0 < -(s₃ + k₃)), mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ -k₃)]

/-- the tight configuration -/
def Tight (W : Finset Plane) (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ) (l : Plane) : Prop :=
  ∃ z₁ z₃ s₁ s₃, Ed 𝒯 X Y l z₁ s₁ 0 ∧ Ed 𝒯 X Y l z₃ s₃ 0 ∧ ¬ SupP W l z₁ ∧ ¬ SupP W l z₃ ∧
    1 ≤ X z₁ ∧ 1 ≤ X z₃ ∧ 0 < s₁ ∧ s₃ < 0

/-- four inner edges crossing the column -/
def Four' (W : Finset Plane) (𝒯 : Finset (Finset Plane)) (X Y : Plane →ₗ[ℝ] ℝ) (t : ℝ) : Prop :=
  ∃ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ s₁ k₁ s₂ k₂ s₃ k₃ s₄ k₄,
    Cr 𝒯 X Y t a₁ b₁ s₁ k₁ ∧ Cr 𝒯 X Y t a₂ b₂ s₂ k₂ ∧ Cr 𝒯 X Y t a₃ b₃ s₃ k₃ ∧ Cr 𝒯 X Y t a₄ b₄ s₄ k₄ ∧
    ¬ SupP W a₁ b₁ ∧ ¬ SupP W a₂ b₂ ∧ ¬ SupP W a₃ b₃ ∧ ¬ SupP W a₄ b₄ ∧
    s₂ * t + k₂ < s₁ * t + k₁ ∧ s₃ * t + k₃ < s₂ * t + k₂ ∧ s₄ * t + k₄ < s₃ * t + k₃

lemma column (C : Ctx W 𝒯 X Y l v c d) (ht : 1/100 < t) (ht' : t < 8/10) (gen : ∀ w ∈ W, X w ≠ t) :
    Tight W 𝒯 X Y l ∨ Four' W 𝒯 X Y t := by
  have hl : X l < t := by rw [C.lx]; linarith
  have hc : t < X c := by rw [C.cx]; linarith
  obtain ⟨a₀, b₀, s₀, k₀, e0, top, -⟩ := top_edge (Y := Y) C.tri gen C.lW C.cW hl hc
  obtain ⟨a₅, b₅, s₅, k₅, e5, bot, -⟩ := bot_edge (Y := Y) C.tri gen C.lW C.cW hl hc
  have t1 := top l C.lW
  have t2 := top c C.cW
  have u1 := bot l C.lW
  have u2 := bot d C.dW
  rw [C.lx, C.ly] at t1 u1
  rw [C.cx, C.cy] at t2
  rw [C.dx, C.dy] at u2
  have hh : s₅ * t + k₅ < s₀ * t + k₀ := by
    nlinarith [mul_pos (by linarith : 0 < t) (by linarith : 0 < s₀ + k₀ - (s₅ + k₅)),
      mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ k₀ - k₅)]
  obtain ⟨a₁, b₁, s₁, k₁, e1, i1, j1, T0, hT0, m1, m2, m3, m4⟩ := next_down C.tri C.inj gen e0 e5 hh
  rcases eq_or_lt_of_le j1 with j1 | j1
  · obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e5 e1 j1
    exact (kappa_zero C ht ht' hT0 e0 e5 top bot hh m1 m2 m3 m4).elim
  have n1 := nsup C e1 e0 e5 i1 j1
  have S1 := abs_le.mp (C.short' hT0 m3 m4 n1 e1.ne).2
  obtain ⟨a₂, b₂, s₂, k₂, e2, i2, j2, T1, hT1, m1', m2', m3', m4'⟩ := next_down C.tri C.inj gen e1 e5 j1
  rcases eq_or_lt_of_le j2 with j2 | j2
  · obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e5 e2 j2
    have F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₁ b₁ a₅ b₅ s₀ k₀ s₁ k₁ s₁ k₁ s₅ k₅ :=
      ⟨e0, e1, e1, e5, top, bot, i1, j1, n1, n1, ⟨T0, hT0, m1, m2, m3, m4⟩, ⟨T1, hT1, m1', m2', m3', m4'⟩,
        by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
    have r1 := (F.struct C ht ht').2.2
    have r2 := (F.neg.struct C.neg ht ht').2.2
    linarith
  have n2 := nsup C e2 e0 e5 (by linarith) j2
  have S2 := abs_le.mp (C.short' hT1 m3' m4' n2 e2.ne).2
  have sh1 := share (C.tri.card_eq_three T1 hT1) m1' m2' m3' m4' e1.l e1.r e2.l e2.r
  have ne12 := ne_of_ht e1 e2 i2
  obtain ⟨a₃, b₃, s₃, k₃, e3, i3, j3, T2, hT2, o1, o2, o3, o4⟩ := next_down C.tri C.inj gen e2 e5 j2
  have vx := C.vx
  have vy := C.vy
  rcases eq_or_lt_of_le j3 with j3 | j3
  · obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e5 e3 j3
    have w := win2 S1 S2 (sh1.imp (congrArg Y) (congrArg Y))
    have F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₂ b₂ a₅ b₅ s₀ k₀ s₁ k₁ s₂ k₂ s₅ k₅ :=
      ⟨e0, e1, e2, e5, top, bot, i1, j2, n1, n2, ⟨T0, hT0, m1, m2, m3, m4⟩, ⟨T2, hT2, o1, o2, o3, o4⟩,
        w.1.trans (by norm_num), w.2.1.trans (by norm_num), w.2.2.1.trans (by norm_num),
        w.2.2.2.trans (by norm_num)⟩
    have r1 := F.struct C ht ht'
    have r2 := F.neg.struct C.neg ht ht'
    exact (btwF C hT1 e2 e1 (ne12.imp Ne.symm Ne.symm) C.vW m3' m4' m1' m2' (by rw [vx]; linarith [e2.l])
      (by rw [vx]; linarith [r2.2.1]) (by rw [vx]; linarith [e1.l]) (by rw [vx]; linarith [r1.2.1])
      (by rw [vx, vy]; linarith [r2.2.2]) (by rw [vx, vy]; linarith [r1.2.2])).elim
  have n3 := nsup C e3 e0 e5 (by linarith) j3
  have S3 := abs_le.mp (C.short' hT2 o3 o4 n3 e3.ne).2
  have sh2 := share (C.tri.card_eq_three T2 hT2) o1 o2 o3 o4 e2.l e2.r e3.l e3.r
  have ne23 := ne_of_ht e2 e3 i3
  obtain ⟨a₄, b₄, s₄, k₄, e4, i4, j4, T3, hT3, q1, q2, q3, q4⟩ := next_down C.tri C.inj gen e3 e5 j3
  rcases eq_or_lt_of_le j4 with j4 | j4
  · left
    obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e5 e4 j4
    have w := win3 S1 S2 S3 (sh1.imp (congrArg Y) (congrArg Y)) (sh2.imp (congrArg Y) (congrArg Y))
    have F : Four W 𝒯 X Y t a₀ b₀ a₁ b₁ a₃ b₃ a₅ b₅ s₀ k₀ s₁ k₁ s₃ k₃ s₅ k₅ :=
      ⟨e0, e1, e3, e5, top, bot, i1, j3, n1, n3, ⟨T0, hT0, m1, m2, m3, m4⟩, ⟨T3, hT3, q1, q2, q3, q4⟩,
        w.1, w.2.1, w.2.2.1, w.2.2.2⟩
    have r1 := F.struct C ht ht'
    have r2 := F.neg.struct C.neg ht ht'
    obtain ⟨g0, x1, y1⟩ := r1
    obtain ⟨g5, x3, y3⟩ := r2
    have hb2 : X b₂ ≤ 9/10 := by
      by_contra hcon
      push Not at hcon
      rcases le_total (s₂ * (9/10) + k₂) 0 with h | h
      · exact btwF C hT1 e2 e1 (ne12.imp Ne.symm Ne.symm) C.vW m3' m4' m1' m2' (by rw [vx]; linarith [e2.l])
          (by rw [vx]; linarith) (by rw [vx]; linarith [e1.l]) (by rw [vx]; linarith)
          (by rw [vx, vy]; linarith) (by rw [vx, vy]; linarith)
      · exact btwF C hT2 e3 e2 (ne23.imp Ne.symm Ne.symm) C.vW o3 o4 o1 o2 (by rw [vx]; linarith [e3.l])
          (by rw [vx]; linarith) (by rw [vx]; linarith [e2.l]) (by rw [vx]; linarith)
          (by rw [vx, vy]; linarith) (by rw [vx, vy]; linarith)
    have g12 : a₁ = a₂ := by
      rcases sh1 with h | h
      · exact h
      · rw [h] at x1; linarith
    have g23 : a₂ = a₃ := by
      rcases sh2 with h | h
      · exact h
      · rw [← h] at x3; linarith
    subst g0; subst g12; subst g23; subst g5
    have E0 := e0.ha; have E1 := e1.ha; have E3 := e3.ha; have E5 := e5.ha
    have lx := C.lx; have ly := C.ly
    have hx : 0 ≤ X a₅ := by
      by_contra hx
      push Not at hx
      have B0 := e0.r; have B1 := e1.r; have B2 := e2.r; have B3 := e3.r; have B5 := e5.r
      rcases le_total k₁ 0 with h1 | h1
      · exact btwF C hT0 e1 e0 (ne_of_ht e0 e1 i1 |>.imp Ne.symm Ne.symm) C.lW m3 m4 m1 m2
          (by rw [lx]; exact hx) (by rw [lx]; linarith) (by rw [lx]; exact hx) (by rw [lx]; linarith)
          (by rw [lx, ly]; linarith) (by rw [lx, ly]; linarith)
      rcases le_total 0 k₃ with h3 | h3
      · exact btwF C hT3 e5 e3 (ne_of_ht e3 e5 j3 |>.imp Ne.symm Ne.symm) C.lW q3 q4 q1 q2
          (by rw [lx]; exact hx) (by rw [lx]; linarith) (by rw [lx]; exact hx) (by rw [lx]; linarith)
          (by rw [lx, ly]; linarith) (by rw [lx, ly]; linarith)
      rcases le_total k₂ 0 with h2 | h2
      · exact btwF C hT1 e2 e1 (ne12.imp Ne.symm Ne.symm) C.lW m3' m4' m1' m2'
          (by rw [lx]; exact hx) (by rw [lx]; linarith) (by rw [lx]; exact hx) (by rw [lx]; linarith)
          (by rw [lx, ly]; linarith) (by rw [lx, ly]; linarith)
      · exact btwF C hT2 e3 e2 (ne23.imp Ne.symm Ne.symm) C.lW o3 o4 o1 o2
          (by rw [lx]; exact hx) (by rw [lx]; linarith) (by rw [lx]; exact hx) (by rw [lx]; linarith)
          (by rw [lx, ly]; linarith) (by rw [lx, ly]; linarith)
    -- slopes at the common left end are ordered as the heights over `t`
    have hql := e0.l
    have slope : ∀ s k s' k' : ℝ, Y a₅ = s * X a₅ + k → Y a₅ = s' * X a₅ + k' → s' * t + k' < s * t + k →
        s' < s := by
      intro s k s' k' h1 h2 h3
      by_contra hc
      push Not at hc
      linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_pos.mpr hql).le]
    have σ01 := slope _ _ _ _ E0 E1 i1
    have σ13 := slope _ _ _ _ E1 E3 (by linarith)
    have σ35 := slope _ _ _ _ E3 E5 j3
    have hzero : X a₅ = 0 := by
      by_contra hne
      have hpos : 0 < X a₅ := lt_of_le_of_ne hx (Ne.symm hne)
      have a1 := mul_pos (sub_pos.mpr σ01) hpos
      have a2 := mul_pos (sub_pos.mpr σ13) hpos
      have a3 := mul_pos (sub_pos.mpr σ35) hpos
      linarith
    rw [hzero] at E0 E1 E3 E5
    have hY : Y a₅ = 0 := by linarith
    have hq : a₅ = l := C.inj _ _ (by rw [hzero, lx]) (by rw [hY, ly])
    have hk1 : k₁ = 0 := by linarith
    have hk3 : k₃ = 0 := by linarith
    subst hq; subst hk1; subst hk3
    exact ⟨b₁, b₃, s₁, s₃, e1.toEd, e3.toEd, n1, n3, x1, x3, by linarith, by linarith⟩
  · right
    have n4 := nsup C e4 e0 e5 (by linarith) j4
    exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, s₁, k₁, s₂, k₂, s₃, k₃, s₄, k₄, e1, e2, e3, e4, n1, n2, n3, n4,
      i2, i3, i4⟩

/-- in the tight case there is one more inner edge over every column, and two beyond `v` -/
lemma tight_more (C : Ctx W 𝒯 X Y l v c d) (ht : 0 < t) (ht' : t < 1) (gen : ∀ w ∈ W, X w ≠ t)
    {z₁ z₃ : Plane} {s₁ s₃ : ℝ} (E1 : Ed 𝒯 X Y l z₁ s₁ 0) (E3 : Ed 𝒯 X Y l z₃ s₃ 0)
    (x1 : 1 ≤ X z₁) (x3 : 1 ≤ X z₃) (h1 : 0 < s₁) (h3 : s₃ < 0) :
    ∃ a b s k, Cr 𝒯 X Y t a b s k ∧ ¬ SupP W a b ∧ s * t + k < s₁ * t + 0 ∧ s₃ * t + 0 < s * t + k ∧
      (9/10 < t → ∃ a' b' s' k', Cr 𝒯 X Y t a' b' s' k' ∧ ¬ SupP W a' b' ∧ s' * t + k' < s * t + k ∧
        s₃ * t + 0 < s' * t + k') := by
  have e1 : Cr 𝒯 X Y t l z₁ s₁ 0 := ⟨E1, by rw [C.lx]; exact ht, by linarith⟩
  have e3 : Cr 𝒯 X Y t l z₃ s₃ 0 := ⟨E3, by rw [C.lx]; exact ht, by linarith⟩
  have hh : s₃ * t + 0 < s₁ * t + 0 := by nlinarith
  have vx := C.vx; have vy := C.vy; have lx := C.lx
  obtain ⟨a, b, s, k, e, i, j, T, hT, m1, m2, m3, m4⟩ := next_down C.tri C.inj gen e1 e3 hh
  rcases eq_or_lt_of_le j with j | j
  · obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e3 e j
    exact (btwF C hT e3 e1 (ne_of_ht e1 e3 hh |>.imp Ne.symm Ne.symm) C.vW m3 m4 m1 m2
      (by rw [vx, lx]; norm_num) (by rw [vx]; linarith) (by rw [vx, lx]; norm_num) (by rw [vx]; linarith)
      (by rw [vx, vy]; linarith) (by rw [vx, vy]; linarith)).elim
  refine ⟨a, b, s, k, e, nsup C e e1 e3 i j, i, j, fun h9 => ?_⟩
  obtain ⟨a', b', s', k', e', i', j', T', hT', o1, o2, o3, o4⟩ := next_down C.tri C.inj gen e e3 j
  rcases eq_or_lt_of_le j' with j' | j'
  · exfalso
    obtain ⟨rfl, rfl⟩ := ht_inj C.tri C.inj e3 e' j'
    have er := e.r
    have hal : a = l → False := by
      rintro rfl
      rcases le_total (s * (9/10) + k) 0 with h | h
      · exact btwF C hT e e1 (ne_of_ht e1 e i |>.imp Ne.symm Ne.symm) C.vW m3 m4 m1 m2
          (by rw [vx, lx]; norm_num) (by rw [vx]; linarith) (by rw [vx, lx]; norm_num) (by rw [vx]; linarith)
          (by rw [vx, vy]; linarith) (by rw [vx, vy]; linarith)
      · exact btwF C hT' e3 e (ne_of_ht e e3 j |>.imp Ne.symm Ne.symm) C.vW o3 o4 o1 o2
          (by rw [vx, lx]; norm_num) (by rw [vx]; linarith) (by rw [vx, lx]; norm_num) (by rw [vx]; linarith)
          (by rw [vx, vy]; linarith) (by rw [vx, vy]; linarith)
    rcases share (C.tri.card_eq_three T hT) m1 m2 m3 m4 e1.l e1.r e.l e.r with h | h
    · exact hal h.symm
    rcases share (C.tri.card_eq_three T' hT') o1 o2 o3 o4 e.l e.r e3.l e3.r with h' | h'
    · exact hal h'
    have f1 := E1.hb
    have f3 := E3.hb
    rw [h, h'] at f1
    nlinarith [mul_pos h1 (by linarith : 0 < X z₃), mul_pos (neg_pos.mpr h3) (by linarith : 0 < X z₃)]
  · exact ⟨a', b', s', k', e', nsup C e' e1 e3 (by linarith) j', i', j'⟩

end chain

section support
variable {X Y : Plane →ₗ[ℝ] ℝ} {t : ℝ}

lemma edge_mem {a b : Plane} {s k : ℝ} (e : Ed 𝒯 X Y a b s k) :
    ∃ g ∈ edges 𝒯, ∀ z, z ∈ g ↔ z = a ∨ z = b := by
  classical
  obtain ⟨T, hT, ha, hb⟩ := e.ex
  refine ⟨{a, b}, ?_, by simp⟩
  unfold edges
  refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair e.ne⟩⟩
  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma crs_of {a b : Plane} {s k : ℝ} (e : Cr 𝒯 X Y t a b s k) {g : Finset Plane}
    (hg : ∀ z, z ∈ g ↔ z = a ∨ z = b) : crs X t g :=
  ⟨a, (hg a).mpr (Or.inl rfl), b, (hg b).mpr (Or.inr rfl), e.l, e.r⟩

/-- edges of different heights are different sets -/
lemma set_ne {a b a' b' : Plane} {s k s' k' : ℝ} (e : Cr 𝒯 X Y t a b s k) (e' : Cr 𝒯 X Y t a' b' s' k')
    (h : s' * t + k' < s * t + k) {g g' : Finset Plane}
    (hg : ∀ z, z ∈ g ↔ z = a ∨ z = b) (hg' : ∀ z, z ∈ g' ↔ z = a' ∨ z = b') : g ≠ g' := by
  rintro rfl
  have l1 := e.l; have l2 := e.r; have l3 := e'.l; have l4 := e'.r
  have h1 : a = a' := by
    rcases (hg' a).mp ((hg a).mpr (Or.inl rfl)) with h | h
    · exact h
    · rw [h] at l1; linarith
  have h2 : b = b' := by
    rcases (hg' b).mp ((hg b).mpr (Or.inr rfl)) with h | h
    · rw [h] at l2; linarith
    · exact h
  subst h1; subst h2
  have i1 := e.ha; have i2 := e.hb; have i3 := e'.ha; have i4 := e'.hb
  rcases le_total s s' with hs | hs
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr l1).le]
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr l2).le]

/-- two supporting edges over every column of the hull -/
lemma two_sup (h : IsTriangulation W 𝒯) (inj : ∀ z z' : Plane, X z = X z' → Y z = Y z' → z = z')
    (hd : ∃ d, X d = 0 ∧ Y d = 1) (gen : ∀ w ∈ W, X w ≠ t) {P Q : Plane} (hP : P ∈ W) (hQ : Q ∈ W)
    (h1 : X P < t) (h2 : t < X Q) :
    ∃ g₁ ∈ edges 𝒯, ∃ g₂ ∈ edges 𝒯, g₁ ≠ g₂ ∧ Sup W g₁ ∧ Sup W g₂ ∧ crs X t g₁ ∧ crs X t g₂ := by
  obtain ⟨a, b, s, k, e, top, htop⟩ := top_edge (Y := Y) h gen hP hQ h1 h2
  obtain ⟨a', b', s', k', e', bot, hbot⟩ := bot_edge (Y := Y) h gen hP hQ h1 h2
  obtain ⟨d, d1, d2⟩ := hd
  have hlt : s' * t + k' < s * t + k := by
    by_contra hcon
    push Not at hcon
    -- a triangle over the column has two distinct crossing edges
    obtain ⟨T, hT, ha, hb⟩ := e.ex
    obtain ⟨r, r0, r1, x1, y1⟩ := e.pt
    have mT := combo_mem (subset_convexHull ℝ (T : Set Plane) ha) (subset_convexHull ℝ _ hb) r0.le r1.le
    obtain ⟨p, q, p', q', σ, κ, σ', κ', -, -, -, -, E1, E2, i1, i2, i3, i4, hne, -, -⟩ :=
      col (Y := Y) hT (h.card_eq_three T hT) mT
        (fun w hw => by rw [x1]; exact gen w ((h.vertices w).mpr ⟨T, hT, hw⟩))
    rw [x1] at i1 i2 i3 i4
    have C1 : Cr 𝒯 X Y t p q σ κ := ⟨E1, i1, i2⟩
    have C2 : Cr 𝒯 X Y t p' q' σ' κ' := ⟨E2, i3, i4⟩
    have := ht_inj h inj C1 C2 (by linarith [htop _ _ _ _ C1, htop _ _ _ _ C2, hbot _ _ _ _ C1, hbot _ _ _ _ C2])
    rcases hne with hne | hne
    · exact hne this.1
    · exact hne this.2
  obtain ⟨g, hg, gz⟩ := edge_mem e.toEd
  obtain ⟨g', hg', gz'⟩ := edge_mem e'.toEd
  refine ⟨g, hg, g', hg', set_ne e e' hlt gz gz', ?_, ?_, crs_of e gz, crs_of e' gz'⟩
  · refine ⟨Y - s • X, ?_, k, ?_, ?_⟩
    · intro h0
      have := congrArg (fun φ : Plane →ₗ[ℝ] ℝ => φ d) h0
      simp [d1, d2] at this
    · intro z hz
      have i1 := e.ha; have i2 := e.hb
      rcases (gz z).mp hz with rfl | rfl <;> simp <;> linarith
    · intro w hw; have := top w hw; simp; linarith
  · refine ⟨s' • X - Y, ?_, -k', ?_, ?_⟩
    · intro h0
      have := congrArg (fun φ : Plane →ₗ[ℝ] ℝ => φ d) h0
      simp [d1, d2] at this
    · intro z hz
      have i1 := e'.ha; have i2 := e'.hb
      rcases (gz' z).mp hz with rfl | rfl <;> simp <;> linarith
    · intro w hw; have := bot w hw; simp; linarith

end support

open Classical in
/-- boundary edges -/
noncomputable def bd (W : Finset Plane) (𝒯 : Finset (Finset Plane)) := (edges 𝒯).filter (Sup W)
open Classical in
/-- inner edges -/
noncomputable def inn (W : Finset Plane) (𝒯 : Finset (Finset Plane)) := (edges 𝒯).filter (fun e => ¬ Sup W e)

lemma edge_pair {e : Finset Plane} (he : e ∈ edges 𝒯) : ∃ a b, a ≠ b ∧ ∀ z, z ∈ e ↔ z = a ∨ z = b := by
  classical
  unfold edges at he
  obtain ⟨T, -, h⟩ := Finset.mem_biUnion.mp he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h).2
  exact ⟨a, b, hab, by simp⟩

lemma ends_ex (𝒯 : Finset (Finset Plane)) : ∃ p q : Finset Plane → Plane, ∀ e ∈ edges 𝒯,
    p e ≠ q e ∧ ∀ z, z ∈ e ↔ z = p e ∨ z = q e := by
  have : ∀ e : Finset Plane, ∃ a b : Plane, e ∈ edges 𝒯 → a ≠ b ∧ ∀ z, z ∈ e ↔ z = a ∨ z = b := by
    intro e
    by_cases h : e ∈ edges 𝒯
    · obtain ⟨a, b, h'⟩ := edge_pair h; exact ⟨a, b, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose p q h using this
  exact ⟨p, q, h⟩

lemma weight_eq {p q : Finset Plane → Plane} (h : ∀ e ∈ edges 𝒯, p e ≠ q e ∧ ∀ z, z ∈ e ↔ z = p e ∨ z = q e) :
    weight 𝒯 = ∑ e ∈ bd W 𝒯, dist (p e) (q e) + ∑ e ∈ inn W 𝒯, dist (p e) (q e) := by
  classical
  unfold weight bd inn
  rw [Finset.sum_filter_add_sum_filter_not]
  apply Finset.sum_congr rfl
  intro e he
  have : (e : Set Plane) = {p e, q e} := by ext z; simpa using (h e he).2 z
  rw [this, Metric.diam_pair]

lemma rot_inj (θ : ℝ) (z z' : Plane) (h1 : rot θ z = rot θ z')
    (h2 : rot (θ + Real.pi / 2) z = rot (θ + Real.pi / 2) z') : z = z' := by
  simp only [rot_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1 h2
  have h := Real.sin_sq_add_cos_sq θ
  ext i; fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination Real.cos θ * h1 - Real.sin θ * h2 - (z 0 - z' 0) * h
  · simp only [Fin.mk_one]
    linear_combination Real.sin θ * h1 + Real.cos θ * h2 - (z 1 - z' 1) * h

lemma width_le (h : IsTriangulation W 𝒯) {p q : Finset Plane → Plane}
    (hpq : ∀ e ∈ edges 𝒯, p e ≠ q e ∧ ∀ z, z ∈ e ↔ z = p e ∨ z = q e) (θ : ℝ) {P Q : Plane}
    (hP : P ∈ W) (hQ : Q ∈ W) :
    2 * |rot θ P - rot θ Q| ≤ ∑ e ∈ bd W 𝒯, |rot θ (p e) - rot θ (q e)| := by
  classical
  wlog hle : rot θ P ≤ rot θ Q generalizing P Q
  · rw [abs_sub_comm]; exact this hQ hP (le_of_not_ge hle)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have key := count_two (bd W 𝒯) p q (fun e he => (hpq e (Finset.mem_filter.mp he).1).2) (rot θ)
    (W.image (rot θ)) hle le_rfl 2 0 ?_ (fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _))
  · simpa using key
  intro t ht hF
  have gen : ∀ w ∈ W, rot θ w ≠ t := fun w hw hwt => hF (Finset.mem_image.mpr ⟨w, hw, hwt⟩)
  have hd : ∃ d, rot θ d = 0 ∧ rot (θ + Real.pi / 2) d = 1 := by
    refine ⟨!₂[-Real.sin θ, Real.cos θ], ?_, ?_⟩
    · rw [rot_apply]; simp; ring
    · rw [rot_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; simp
      linear_combination Real.sin_sq_add_cos_sq θ
  obtain ⟨g₁, h1, g₂, h2, hne, s1, s2, c1, c2⟩ := two_sup h (rot_inj θ) hd gen hP hQ ht.1 ht.2
  refine ⟨{g₁, g₂}, ?_, (Finset.card_pair hne).ge, ?_⟩
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h1, s1⟩
    · exact Finset.mem_filter.mpr ⟨h2, s2⟩
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- the boundary is at least as long as the perimeter of any inscribed triangle -/
lemma bd_ge (h : IsTriangulation W 𝒯) {p q : Finset Plane → Plane}
    (hpq : ∀ e ∈ edges 𝒯, p e ≠ q e ∧ ∀ z, z ∈ e ↔ z = p e ∨ z = q e) {l c d : Plane}
    (hl : l ∈ W) (hc : c ∈ W) (hd : d ∈ W) :
    dist l c + dist c d + dist l d ≤ ∑ e ∈ bd W 𝒯, dist (p e) (q e) := by
  apply perim_le
  intro θ
  have h1 := width_le h hpq θ hl hc
  have h2 := width_le h hpq θ hc hd
  have h3 := width_le h hpq θ hl hd
  rcases abs_cases (rot θ l - rot θ c) with ⟨a, -⟩ | ⟨a, -⟩ <;>
  rcases abs_cases (rot θ c - rot θ d) with ⟨b, -⟩ | ⟨b, -⟩ <;>
  rcases abs_cases (rot θ l - rot θ d) with ⟨e, -⟩ | ⟨e, -⟩ <;>
  rw [a] at h1 ⊢ <;> rw [b] at h2 ⊢ <;> rw [e] at h3 ⊢ <;> linarith

lemma rot_le (θ : ℝ) (a b : Plane) : |rot θ a - rot θ b| ≤ dist a b := by
  rw [dist_sq]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, rot_apply, rot_apply]
  have h := Real.sin_sq_add_cos_sq θ
  have : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 -
      (Real.cos θ * a 0 + Real.sin θ * a 1 - (Real.cos θ * b 0 + Real.sin θ * b 1)) ^ 2 =
      (Real.sin θ * (a 0 - b 0) - Real.cos θ * (a 1 - b 1)) ^ 2 := by
    linear_combination (-(a 0 - b 0) ^ 2 - (a 1 - b 1) ^ 2) * h
  linarith [sq_nonneg (Real.sin θ * (a 0 - b 0) - Real.cos θ * (a 1 - b 1))]

lemma rot_zero (z : Plane) : rot 0 z = z 0 := by simp [rot_apply]
lemma rot_half (z : Plane) : rot (Real.pi / 2) z = z 1 := by simp [rot_apply]
lemma co_apply (i : Fin 2) (z : Plane) : co i z = z i := rfl

lemma co_basis (φ : Plane →ₗ[ℝ] ℝ) : ∃ α β : ℝ, ∀ z, φ z = α * co 0 z + β * co 1 z := by
  refine ⟨φ (pt 1 0), φ (pt 0 1), fun z => ?_⟩
  have : z = z 0 • pt 1 0 + z 1 • pt 0 1 := by apply pt_ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, co_apply, co_apply, smul_eq_mul, smul_eq_mul]; ring

lemma dist_side (x y : ℝ) (h : (x - 0) ^ 2 + (y - 0) ^ 2 ≤ (100001/10) ^ 2) : dist pL (pt x y) ≤ 100001/10 := by
  rw [dist_sq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  simp only [pL, pt_zero, pt_one]
  linarith

/-- every Steiner triangulation is strictly heavier than the limit value -/
lemma lower (h : IsTriangulation W 𝒯) (hl : pL ∈ W) (hv : pV ∈ W) (hc : pC ∈ W) (hd : pD ∈ W) :
    dist pL pC + dist pC pD + dist pL pD + 31/10 < weight 𝒯 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p, q, hpq⟩ := ends_ex 𝒯
  rw [weight_eq (W := W) hpq] at hcon
  have hB := bd_ge h hpq hl hc hd
  have hI : ∑ e ∈ inn W 𝒯, dist (p e) (q e) ≤ 31/10 := by linarith
  have inE : ∀ e ∈ inn W 𝒯, e ∈ edges 𝒯 := fun e he => (Finset.mem_filter.mp he).1
  have pairD : ∀ e ∈ edges 𝒯, ∀ a b, (∀ z, z ∈ e ↔ z = a ∨ z = b) → a ≠ b → dist (p e) (q e) = dist a b := by
    intro e he a b hz hab
    obtain ⟨n, m⟩ := hpq e he
    have h1 := (hz (p e)).mp ((m _).mpr (Or.inl rfl))
    have h2 := (hz (q e)).mp ((m _).mpr (Or.inr rfl))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) n
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
    · exact absurd (h1.trans h2.symm) n
  have r0 : ∀ a b : Plane, |a 0 - b 0| ≤ dist a b := fun a b => by
    have := rot_le 0 a b; rwa [rot_zero, rot_zero] at this
  have r1 : ∀ a b : Plane, |a 1 - b 1| ≤ dist a b := fun a b => by
    have := rot_le (Real.pi / 2) a b; rwa [rot_half, rot_half] at this
  have q1 : dist pL pC ≤ 100001/10 := dist_side _ _ (by norm_num)
  have q2 : dist pL pD ≤ 100001/10 := dist_side _ _ (by norm_num)
  have q3 : dist pC pD ≤ 20000 := by
    rw [dist_sq]; apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    simp only [pC, pD, pt_zero, pt_one]; norm_num
  have hBu : ∑ e ∈ bd W 𝒯, dist (p e) (q e) ≤ 400034/10 - 1/10 := by
    have : 0 ≤ ∑ e ∈ inn W 𝒯, dist (p e) (q e) := Finset.sum_nonneg (fun _ _ => dist_nonneg)
    linarith
  have ext : ∀ a ∈ W, ∀ b ∈ W, 2 * |a 1 - b 1| ≤ 400033/10 := by
    intro a ha b hb
    have h1 := width_le h hpq (Real.pi / 2) ha hb
    rw [rot_half, rot_half] at h1
    have h2 : ∑ e ∈ bd W 𝒯, |rot (Real.pi / 2) (p e) - rot (Real.pi / 2) (q e)| ≤ ∑ e ∈ bd W 𝒯, dist (p e) (q e) :=
      Finset.sum_le_sum (fun e _ => rot_le _ _ _)
    linarith
  have C : Ctx W 𝒯 (co 0) (co 1) pL pV pC pD := by
    refine ⟨h, fun z z' h1 h2 => pt_ext h1 h2, co_basis, hl, hv, hc, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [co_apply, pL]
    · simp [co_apply, pL]
    · simp [co_apply, pV]
    · simp [co_apply, pV]
    · simp [co_apply, pC]
    · simp [co_apply, pC]
    · simp [co_apply, pD]
    · simp [co_apply, pD]
    · intro w hw
      have := (abs_le.mp (by linarith [ext w hw pD hd] : |w 1 - pD 1| ≤ 400033/20)).2
      rw [co_apply]
      simp only [pD, pt_one] at this
      linarith
    · intro w hw
      have := (abs_le.mp (by linarith [ext w hw pC hc] : |w 1 - pC 1| ≤ 400033/20)).1
      rw [co_apply]
      simp only [pC, pt_one] at this
      linarith
    · intro T hT a ha b hb hs hab
      have hz : ∀ z, z ∈ ({a, b} : Finset Plane) ↔ z = a ∨ z = b := by intro z; simp
      have he : ({a, b} : Finset Plane) ∈ edges 𝒯 := by
        unfold edges
        refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩⟩
        intro z hz'; rcases (hz z).mp hz' with rfl | rfl <;> assumption
      have hi : ({a, b} : Finset Plane) ∈ inn W 𝒯 := Finset.mem_filter.mpr ⟨he, hs _ hz⟩
      have h1 := Finset.single_le_sum (f := fun e => dist (p e) (q e)) (fun e _ => dist_nonneg) hi
      rw [pairD _ he a b hz hab] at h1
      rw [co_apply, co_apply, co_apply, co_apply]
      exact ⟨by linarith [r0 a b], by linarith [r1 a b]⟩
  -- inner edges as members of `inn`
  have mk : ∀ {t : ℝ} {a b : Plane} {s k : ℝ}, Ed 𝒯 (co 0) (co 1) a b s k → ¬ SupP W a b →
      ∃ g ∈ inn W 𝒯, ∀ z, z ∈ g ↔ z = a ∨ z = b := by
    intro t a b s k e hs
    obtain ⟨g, hg, gz⟩ := edge_mem e
    exact ⟨g, Finset.mem_filter.mpr ⟨hg, fun h' => hs (supP_of gz h')⟩, gz⟩
  let F : Finset ℝ := insert (9/10) (W.image (co 0))
  have gen : ∀ t, t ∉ F → (∀ w ∈ W, co 0 w ≠ t) := by
    intro t ht w hw hwt
    exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hw, hwt⟩))
  by_cases tight : Tight W 𝒯 (co 0) (co 1) pL
  · obtain ⟨z₁, z₃, s₁, s₃, E1, E3, n1, n3, x1, x3, σ1, σ3⟩ := tight
    obtain ⟨g₁, i1, gz1⟩ := mk (t := 0) E1 n1
    obtain ⟨g₃, i3, gz3⟩ := mk (t := 0) E3 n3
    have lx := C.lx
    have mkC : ∀ {t : ℝ}, 0 < t → t < 1 → Cr 𝒯 (co 0) (co 1) t pL z₁ s₁ 0 ∧ Cr 𝒯 (co 0) (co 1) t pL z₃ s₃ 0 :=
      fun h0 h1 => ⟨⟨E1, by rw [lx]; exact h0, by linarith⟩, ⟨E3, by rw [lx]; exact h0, by linarith⟩⟩
    have g13 : g₁ ≠ g₃ := by
      have := mkC (t := 1/2) (by norm_num) (by norm_num)
      exact set_ne this.1 this.2 (by linarith) gz1 gz3
    let R := ((inn W 𝒯).erase g₁).erase g₃
    have hR : R ⊆ inn W 𝒯 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have rest := count_two R p q (fun e he => (hpq e (inE e (hR he))).2) (co 0) F
      (α := 0) (β := 9/10) (γ := 1) (by norm_num) (by norm_num) 1 2
      (by
        intro t ht hF
        have ht1 : t < 1 := by linarith [ht.2]
        obtain ⟨a, b, s, k, e, ns, u1, u2, -⟩ := tight_more C ht.1 ht1 (gen t hF) E1 E3 x1 x3 σ1 σ3
        obtain ⟨g, hg, gz⟩ := mk (t := 0) e.toEd ns
        have c := mkC ht.1 ht1
        refine ⟨{g}, ?_, by simp, ?_⟩
        · intro z hz; rw [Finset.mem_singleton] at hz; subst hz
          exact Finset.mem_erase.mpr ⟨set_ne e c.2 u2 gz gz3, Finset.mem_erase.mpr
            ⟨(set_ne c.1 e u1 gz1 gz).symm, hg⟩⟩
        · intro z hz; rw [Finset.mem_singleton] at hz; subst hz
          exact crs_of e gz)
      (by
        intro t ht hF
        have ht0 : 0 < t := by linarith [ht.1]
        obtain ⟨a, b, s, k, e, ns, u1, u2, more⟩ := tight_more C ht0 ht.2 (gen t hF) E1 E3 x1 x3 σ1 σ3
        obtain ⟨a', b', s', k', e', ns', u1', u2'⟩ := more ht.1
        obtain ⟨g, hg, gz⟩ := mk (t := 0) e.toEd ns
        obtain ⟨g', hg', gz'⟩ := mk (t := 0) e'.toEd ns'
        have c := mkC ht0 ht.2
        refine ⟨{g, g'}, ?_, (Finset.card_pair (set_ne e e' u1' gz gz')).ge, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨set_ne e c.2 u2 gz gz3, Finset.mem_erase.mpr
              ⟨(set_ne c.1 e u1 gz1 gz).symm, hg⟩⟩
          · exact Finset.mem_erase.mpr ⟨set_ne e' c.2 u2' gz' gz3, Finset.mem_erase.mpr
              ⟨(set_ne c.1 e' (by linarith) gz1 gz').symm, hg'⟩⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact crs_of e gz
          · exact crs_of e' gz')
    have rest2 : ∑ e ∈ R, |co 0 (p e) - co 0 (q e)| ≤ ∑ e ∈ R, dist (p e) (q e) :=
      Finset.sum_le_sum (fun e _ => r0 _ _)
    have s1 := Finset.add_sum_erase (inn W 𝒯) (fun e => dist (p e) (q e)) i1
    have s2 := Finset.add_sum_erase ((inn W 𝒯).erase g₁) (fun e => dist (p e) (q e))
      (Finset.mem_erase.mpr ⟨g13.symm, i3⟩)
    rw [pairD g₁ (inE _ i1) _ _ gz1 E1.ne] at s1
    rw [pairD g₃ (inE _ i3) _ _ gz3 E3.ne] at s2
    have d3 : 1 ≤ dist pL z₃ := by
      have h1 := (abs_le.mp (r0 pL z₃)).1
      rw [co_apply] at x3 lx
      linarith
    have d1 : 1 < dist pL z₁ := by
      rw [dist_sq]
      apply Real.lt_sqrt_of_sq_lt
      have hy := E1.hb
      rw [co_apply] at x1 lx
      rw [co_apply, co_apply] at hy
      have ly := C.ly
      rw [co_apply] at ly
      have hpos : 0 < z₁ 1 := by rw [hy]; have := mul_pos σ1 (by linarith : 0 < z₁ 0); linarith
      rw [lx, ly]
      nlinarith [mul_pos hpos hpos]
    have : (∑ e ∈ R, dist (p e) (q e)) = ∑ e ∈ ((inn W 𝒯).erase g₁).erase g₃, dist (p e) (q e) := rfl
    norm_num at rest
    linarith
  · have cnt := count_two (inn W 𝒯) p q (fun e he => (hpq e (inE e he)).2) (co 0) F
      (α := 1/100) (β := 8/10) (γ := 8/10) (by norm_num) le_rfl 4 0
      (by
        intro t ht hF
        rcases column C ht.1 ht.2 (gen t hF) with h' | h'
        · exact absurd h' tight
        obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, s₁, k₁, s₂, k₂, s₃, k₃, s₄, k₄, e1, e2, e3, e4, n1, n2, n3, n4,
          u1, u2, u3⟩ := h'
        obtain ⟨g₁, h1, gz1⟩ := mk (t := 0) e1.toEd n1
        obtain ⟨g₂, h2, gz2⟩ := mk (t := 0) e2.toEd n2
        obtain ⟨g₃, h3, gz3⟩ := mk (t := 0) e3.toEd n3
        obtain ⟨g₄, h4, gz4⟩ := mk (t := 0) e4.toEd n4
        have n12 := set_ne e1 e2 u1 gz1 gz2
        have n13 := set_ne e1 e3 (by linarith) gz1 gz3
        have n14 := set_ne e1 e4 (by linarith) gz1 gz4
        have n23 := set_ne e2 e3 u2 gz2 gz3
        have n24 := set_ne e2 e4 (by linarith) gz2 gz4
        have n34 := set_ne e3 e4 u3 gz3 gz4
        refine ⟨{g₁, g₂, g₃, g₄}, ?_, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
            Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34]
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact crs_of e1 gz1
          · exact crs_of e2 gz2
          · exact crs_of e3 gz3
          · exact crs_of e4 gz4)
      (fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _))
    have cnt2 : ∑ e ∈ inn W 𝒯, |co 0 (p e) - co 0 (q e)| ≤ ∑ e ∈ inn W 𝒯, dist (p e) (q e) :=
      Finset.sum_le_sum (fun e _ => r0 _ _)
    norm_num at cnt
    linarith

section family

lemma dist_le_abs (a b : Plane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Real.dist_eq]
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

lemma not_col {a b c : Plane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) : ¬ Collinear ℝ {a, b, c} := by
  intro hc
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).mp hc
  obtain ⟨r, hr⟩ := hu b (by simp)
  obtain ⟨s, hs⟩ := hu c (by simp)
  apply h
  rw [hr, hs]
  simp
  ring

lemma aff_ind {a b c : Plane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ∀ T : Finset Plane, (∀ z, z ∈ T ↔ z = a ∨ z = b ∨ z = c) → AffineIndependent ℝ ((↑) : T → Plane) := by
  intro T hT
  have h1 : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr (not_col h)
  have h2 := h1.range
  have h3 : Set.range ![a, b, c] = (T : Set Plane) := by
    ext z
    simp only [Set.mem_range, Finset.mem_coe, hT, Fin.exists_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    simp [eq_comm]
  rw [h3] at h2
  exact h2

lemma half_conv {T : Finset Plane} {α β γ : ℝ} (h : ∀ a ∈ T, α * a 0 + β * a 1 + γ ≤ 0) {z : Plane}
    (hz : z ∈ convexHull ℝ (T : Set Plane)) : α * z 0 + β * z 1 + γ ≤ 0 := by
  obtain ⟨f, f0, f1, fz⟩ := Finset.mem_convexHull'.mp hz
  have z0 : z 0 = ∑ a ∈ T, f a * a 0 := by rw [← fz]; simp
  have z1 : z 1 = ∑ a ∈ T, f a * a 1 := by rw [← fz]; simp
  have e : α * z 0 + β * z 1 + γ = ∑ a ∈ T, f a * (α * a 0 + β * a 1 + γ) := by
    rw [z0, z1]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, f1, Finset.mul_sum]
    rw [one_mul]
    congr 2 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e]
  apply Finset.sum_nonpos
  intro a ha
  linarith [mul_nonneg (f0 a ha) (neg_nonneg.mpr (h a ha))]

/-- separation by a line that only contains common vertices -/
lemma sep {T T' : Finset Plane} (α β γ : ℝ) (h1 : ∀ a ∈ T, 0 ≤ α * a 0 + β * a 1 + γ)
    (h2 : ∀ a ∈ T', α * a 0 + β * a 1 + γ ≤ 0) (h3 : ∀ a ∈ T, α * a 0 + β * a 1 + γ = 0 → a ∈ T') :
    convexHull ℝ (T : Set Plane) ∩ convexHull ℝ (T' : Set Plane)
      = convexHull ℝ ((T : Set Plane) ∩ (T' : Set Plane)) := by
  classical
  apply Set.Subset.antisymm
  · rintro z ⟨hz, hz'⟩
    have hle : α * z 0 + β * z 1 + γ ≤ 0 := half_conv h2 hz'
    obtain ⟨f, f0, f1, fz⟩ := Finset.mem_convexHull'.mp hz
    have e : α * z 0 + β * z 1 + γ = ∑ a ∈ T, f a * (α * a 0 + β * a 1 + γ) := by
      have z0 : z 0 = ∑ a ∈ T, f a * a 0 := by rw [← fz]; simp
      have z1 : z 1 = ∑ a ∈ T, f a * a 1 := by rw [← fz]; simp
      rw [z0, z1]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, f1, Finset.mul_sum]
      rw [one_mul]
      congr 2 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
    have nn : ∀ a ∈ T, 0 ≤ f a * (α * a 0 + β * a 1 + γ) := fun a ha => mul_nonneg (f0 a ha) (h1 a ha)
    have zero : ∀ a ∈ T, f a * (α * a 0 + β * a 1 + γ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg nn).mp (le_antisymm (e ▸ hle) (Finset.sum_nonneg nn))
    have s1 : ∑ a ∈ T.filter (fun a => f a ≠ 0), f a = 1 := by
      rw [Finset.sum_filter_ne_zero, f1]
    have s2 : ∑ a ∈ T.filter (fun a => f a ≠ 0), f a • a = z := by
      rw [← fz]; apply Finset.sum_filter_of_ne
      intro a _ h h'; exact h (by rw [h', zero_smul])
    rw [← s2]
    apply (convex_convexHull ℝ _).sum_mem (fun a ha => f0 a (Finset.mem_filter.mp ha).1) s1
    intro a ha
    obtain ⟨ha, hf⟩ := Finset.mem_filter.mp ha
    exact subset_convexHull ℝ _ ⟨ha, h3 a ha ((mul_eq_zero.mp (zero a ha)).resolve_left hf)⟩
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right)

lemma tri_mem {T : Finset Plane} {a b c z : Plane} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (h0 : u * a 0 + v * b 0 + w * c 0 = z 0) (h1 : u * a 1 + v * b 1 + w * c 1 = z 1) :
    z ∈ convexHull ℝ (T : Set Plane) := by
  have : z = u • a + v • b + w • c := by
    apply pt_ext <;> simp <;> linarith
  rw [this]
  exact (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (w := ![u, v, w]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
    (by intro i _; fin_cases i
        · exact subset_convexHull ℝ _ ha
        · exact subset_convexHull ℝ _ hb
        · exact subset_convexHull ℝ _ hc) |> (by simpa [Fin.sum_univ_three] using ·)

variable (τ : ℝ)

open Classical in
noncomputable def tA : Finset Plane := {pC, pL, pt 1 τ}
open Classical in
noncomputable def tB : Finset Plane := {pD, pL, pt 1 (-τ)}
open Classical in
noncomputable def tC : Finset Plane := {pL, pt 1 τ, pV}
open Classical in
noncomputable def tD : Finset Plane := {pL, pt 1 (-τ), pV}
open Classical in
noncomputable def tE : Finset Plane := {pV, pt 1 τ, pt 1 (-τ)}
open Classical in
noncomputable def fam : Finset (Finset Plane) := {tA τ, tB τ, tC τ, tD τ, tE τ}
open Classical in
noncomputable def famW : Finset Plane := {pL, pV, pC, pD, pt 1 τ, pt 1 (-τ)}
open Classical in
noncomputable def V0 : Finset Plane := {pL, pV, pC, pD}

lemma card3 {a b c : Plane} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {T : Finset Plane}
    (hT : ∀ z, z ∈ T ↔ z = a ∨ z = b ∨ z = c) : T.card = 3 := by
  classical
  exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, by ext z; simp [hT]⟩

lemma ne0 {a b : Plane} (h : a 0 ≠ b 0) : a ≠ b := by rintro rfl; exact h rfl
lemma ne1 {a b : Plane} (h : a 1 ≠ b 1) : a ≠ b := by rintro rfl; exact h rfl

variable {τ}

lemma fam_tri (h0 : 0 < τ) (h1 : τ < 1) : IsTriangulation (famW τ) (fam τ) := by
  classical
  have mA : ∀ z, z ∈ tA τ ↔ z = pC ∨ z = pL ∨ z = pt 1 τ := by intro z; simp [tA]
  have mB : ∀ z, z ∈ tB τ ↔ z = pD ∨ z = pL ∨ z = pt 1 (-τ) := by intro z; simp [tB]
  have mC : ∀ z, z ∈ tC τ ↔ z = pL ∨ z = pt 1 τ ∨ z = pV := by intro z; simp [tC]
  have mD : ∀ z, z ∈ tD τ ↔ z = pL ∨ z = pt 1 (-τ) ∨ z = pV := by intro z; simp [tD]
  have mE : ∀ z, z ∈ tE τ ↔ z = pV ∨ z = pt 1 τ ∨ z = pt 1 (-τ) := by intro z; simp [tE]
  have mF : ∀ T, T ∈ fam τ ↔ T = tA τ ∨ T = tB τ ∨ T = tC τ ∨ T = tD τ ∨ T = tE τ := by
    intro T; simp [fam]
  have mW : ∀ z, z ∈ famW τ ↔ z = pL ∨ z = pV ∨ z = pC ∨ z = pD ∨ z = pt 1 τ ∨ z = pt 1 (-τ) := by
    intro z; simp [famW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rcases (mF T).mp hT with rfl | rfl | rfl | rfl | rfl
    · exact card3 (ne0 (by simp [pC, pL])) (ne1 (by simp [pC]; linarith)) (ne0 (by simp [pL])) mA
    · exact card3 (ne0 (by simp [pD, pL])) (ne1 (by simp [pD]; linarith)) (ne0 (by simp [pL])) mB
    · exact card3 (ne0 (by simp [pL])) (ne0 (by simp [pL, pV]; norm_num)) (ne0 (by simp [pV]; norm_num)) mC
    · exact card3 (ne0 (by simp [pL])) (ne0 (by simp [pL, pV]; norm_num)) (ne0 (by simp [pV]; norm_num)) mD
    · exact card3 (ne0 (by simp [pV]; norm_num)) (ne0 (by simp [pV]; norm_num)) (ne1 (by simp; linarith)) mE
  · intro T hT
    rcases (mF T).mp hT with rfl | rfl | rfl | rfl | rfl
    · exact aff_ind (by simp [pC, pL]; intro h; linarith) _ mA
    · exact aff_ind (by simp [pD, pL]; intro h; linarith) _ mB
    · exact aff_ind (by simp [pV, pL]; intro h; linarith) _ mC
    · exact aff_ind (by simp [pV, pL]; intro h; linarith) _ mD
    · exact aff_ind (by simp [pV]; intro h; linarith) _ mE
  · have AB := sep (T := tA τ) (T' := tB τ) 0 1 0
      (by intro a ha; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC, pL] <;> linarith)
      (by intro a ha; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD, pL] <;> linarith)
      (by intro a ha h; rw [mB]; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC] at h ⊢ <;> linarith)
    have AC := sep (T := tA τ) (T' := tC τ) (-τ) 1 0
      (by intro a ha; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC, pL] <;> linarith)
      (by intro a ha; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha h; rw [mC]; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC] at h ⊢ <;> linarith)
    have AD := sep (T := tA τ) (T' := tD τ) 0 1 0
      (by intro a ha; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC, pL] <;> linarith)
      (by intro a ha; rcases (mD a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha h; rw [mD]; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC] at h ⊢ <;> linarith)
    have EA := sep (T := tE τ) (T' := tA τ) τ (-1) 0
      (by intro a ha; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] <;> linarith)
      (by intro a ha; rcases (mA a).mp ha with rfl | rfl | rfl <;> simp [pC, pL] <;> linarith)
      (by intro a ha h; rw [mA]; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] at h ⊢ <;> linarith)
    have BC := sep (T := tB τ) (T' := tC τ) 0 (-1) 0
      (by intro a ha; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD, pL] <;> linarith)
      (by intro a ha; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha h; rw [mC]; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD] at h ⊢ <;> linarith)
    have BD := sep (T := tB τ) (T' := tD τ) (-τ) (-1) 0
      (by intro a ha; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD, pL] <;> linarith)
      (by intro a ha; rcases (mD a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha h; rw [mD]; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD] at h ⊢ <;> linarith)
    have EB := sep (T := tE τ) (T' := tB τ) τ 1 0
      (by intro a ha; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] <;> linarith)
      (by intro a ha; rcases (mB a).mp ha with rfl | rfl | rfl <;> simp [pD, pL] <;> linarith)
      (by intro a ha h; rw [mB]; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] at h ⊢ <;> linarith)
    have CD := sep (T := tC τ) (T' := tD τ) 0 1 0
      (by intro a ha; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha; rcases (mD a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha h; rw [mD]; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp at h ⊢ <;> linarith)
    have CE := sep (T := tC τ) (T' := tE τ) (-(10 * τ)) 1 (9 * τ)
      (by intro a ha; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] <;> linarith)
      (by intro a ha h; rw [mE]; rcases (mC a).mp ha with rfl | rfl | rfl <;> simp [pL] at h ⊢ <;> linarith)
    have DE := sep (T := tD τ) (T' := tE τ) (-(10 * τ)) (-1) (9 * τ)
      (by intro a ha; rcases (mD a).mp ha with rfl | rfl | rfl <;> simp [pV, pL] <;> linarith)
      (by intro a ha; rcases (mE a).mp ha with rfl | rfl | rfl <;> simp [pV] <;> linarith)
      (by intro a ha h; rw [mE]; rcases (mD a).mp ha with rfl | rfl | rfl <;> simp [pL] at h ⊢ <;> linarith)
    have sw : ∀ {S T : Finset Plane}, convexHull ℝ (S : Set Plane) ∩ convexHull ℝ (T : Set Plane)
        = convexHull ℝ ((S : Set Plane) ∩ (T : Set Plane)) →
        convexHull ℝ (T : Set Plane) ∩ convexHull ℝ (S : Set Plane)
        = convexHull ℝ ((T : Set Plane) ∩ (S : Set Plane)) := by
      intro S T h; rw [Set.inter_comm, h, Set.inter_comm]
    intro T hT T' hT'
    rcases (mF T).mp hT with rfl | rfl | rfl | rfl | rfl <;>
    rcases (mF T').mp hT' with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact AB
    · exact AC
    · exact AD
    · exact sw EA
    · exact sw AB
    · simp
    · exact BC
    · exact BD
    · exact sw EB
    · exact sw AC
    · exact sw BC
    · simp
    · exact CD
    · exact CE
    · exact sw AD
    · exact sw BD
    · exact sw CD
    · simp
    · exact DE
    · exact EA
    · exact EB
    · exact sw CE
    · exact sw DE
    · simp
  · apply Set.Subset.antisymm
    · intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨T, hT, hz⟩ := hz
      refine convexHull_mono ?_ hz
      intro w hw
      rw [Finset.mem_coe] at hw ⊢
      rw [mW]
      rcases (mF T).mp hT with rfl | rfl | rfl | rfl | rfl
      · rcases (mA w).mp hw with h | h | h <;> simp [h]
      · rcases (mB w).mp hw with h | h | h <;> simp [h]
      · rcases (mC w).mp hw with h | h | h <;> simp [h]
      · rcases (mD w).mp hw with h | h | h <;> simp [h]
      · rcases (mE w).mp hw with h | h | h <;> simp [h]
    · intro z hz
      have half : ∀ α β γ : ℝ, (∀ w ∈ famW τ, α * w 0 + β * w 1 + γ ≤ 0) → α * z 0 + β * z 1 + γ ≤ 0 :=
        fun α β γ h => half_conv h hz
      have i1 := half 1 0 (-1) (by
        intro w hw; rcases (mW w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pL, pV, pC, pD] <;> norm_num)
      have i2 := half (-10000) 1 0 (by
        intro w hw; rcases (mW w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pL, pV, pC, pD] <;> linarith)
      have i3 := half (-10000) (-1) 0 (by
        intro w hw; rcases (mW w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pL, pV, pC, pD] <;> linarith)
      set x := z 0 with hx
      set y := z 1 with hy
      have hτ : τ ≠ 0 := h0.ne'
      have hx0 : 0 ≤ x := by linarith
      simp only [Set.mem_iUnion]
      rcases le_total (τ * x) y with c1 | c1
      · have hd : 0 < 10000 - τ := by linarith
        have hg : 0 ≤ (y - τ * x) / (10000 - τ) := div_nonneg (by linarith) hd.le
        have hm : (y - τ * x) / (10000 - τ) * (10000 - τ) = y - τ * x := div_mul_cancel₀ _ hd.ne'
        refine ⟨tA τ, (mF _).mpr (by simp), tri_mem (a := pC) (b := pL) (c := pt 1 τ) (by rw [mA]; simp) (by rw [mA]; simp) (by rw [mA]; simp)
          (u := (y - τ * x) / (10000 - τ)) (v := 1 - x) (w := x - (y - τ * x) / (10000 - τ))
          hg (by linarith) ?_ (by ring) ?_ ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hd]; linarith
        · simp [pC, pL, ← hx]
        · simp [pC, pL]; linarith
      rcases le_total y (-(τ * x)) with c2 | c2
      · have hd : 0 < 10000 - τ := by linarith
        have hg : 0 ≤ (-y - τ * x) / (10000 - τ) := div_nonneg (by linarith) hd.le
        have hm : (-y - τ * x) / (10000 - τ) * (10000 - τ) = -y - τ * x := div_mul_cancel₀ _ hd.ne'
        refine ⟨tB τ, (mF _).mpr (by simp), tri_mem (a := pD) (b := pL) (c := pt 1 (-τ)) (by rw [mB]; simp) (by rw [mB]; simp) (by rw [mB]; simp)
          (u := (-y - τ * x) / (10000 - τ)) (v := 1 - x) (w := x - (-y - τ * x) / (10000 - τ))
          hg (by linarith) ?_ (by ring) ?_ ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hd]; linarith
        · simp [pD, pL, ← hx]
        · simp [pD, pL]; linarith
      -- `r = y / τ`
      obtain ⟨r, hr⟩ : ∃ r, r = y / τ := ⟨_, rfl⟩
      have hry : r * τ = y := by rw [hr]; exact div_mul_cancel₀ _ hτ
      have r1 : r ≤ x := by rw [hr, div_le_iff₀ h0]; linarith
      have r2 : -x ≤ r := by rw [hr, le_div_iff₀ h0]; linarith
      rcases le_total (10 * x - 9) |r| with c3 | c3
      · rcases le_total 0 r with c4 | c4
        · rw [abs_of_nonneg c4] at c3
          refine ⟨tC τ, (mF _).mpr (by simp), tri_mem (a := pL) (b := pt 1 τ) (c := pV) (by rw [mC]; simp) (by rw [mC]; simp) (by rw [mC]; simp)
            (u := 1 - r - (x - r) * (10/9)) (v := r) (w := (x - r) * (10/9))
            (by linarith) c4 (by linarith) (by ring) ?_ ?_⟩
          · simp [pL, pV]; linarith
          · simp [pL, pV]; linarith
        · rw [abs_of_nonpos c4] at c3
          refine ⟨tD τ, (mF _).mpr (by simp), tri_mem (a := pL) (b := pt 1 (-τ)) (c := pV) (by rw [mD]; simp) (by rw [mD]; simp) (by rw [mD]; simp)
            (u := 1 + r - (x + r) * (10/9)) (v := -r) (w := (x + r) * (10/9))
            (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_⟩
          · simp [pL, pV]; linarith
          · simp [pL, pV]; linarith
      · obtain ⟨c5, c6⟩ := abs_le.mp c3
        refine ⟨tE τ, (mF _).mpr (by simp), tri_mem (a := pV) (b := pt 1 τ) (c := pt 1 (-τ)) (by rw [mE]; simp) (by rw [mE]; simp) (by rw [mE]; simp)
            (u := 10 * (1 - x)) (v := (10 * x - 9 + r) / 2) (w := (10 * x - 9 - r) / 2)
            (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_⟩
        · simp [pV]; linarith
        · simp [pV]; linarith
  · intro w
    rw [mW]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact ⟨tA τ, (mF _).mpr (by simp), (mA w).mpr (by simp [h])⟩
      · exact ⟨tC τ, (mF _).mpr (by simp), (mC w).mpr (by simp [h])⟩
      · exact ⟨tA τ, (mF _).mpr (by simp), (mA w).mpr (by simp [h])⟩
      · exact ⟨tB τ, (mF _).mpr (by simp), (mB w).mpr (by simp [h])⟩
      · exact ⟨tA τ, (mF _).mpr (by simp), (mA w).mpr (by simp [h])⟩
      · exact ⟨tB τ, (mF _).mpr (by simp), (mB w).mpr (by simp [h])⟩
    · rintro ⟨T, hT, hw⟩
      rcases (mF T).mp hT with rfl | rfl | rfl | rfl | rfl
      · rcases (mA w).mp hw with h | h | h <;> simp [h]
      · rcases (mB w).mp hw with h | h | h <;> simp [h]
      · rcases (mC w).mp hw with h | h | h <;> simp [h]
      · rcases (mD w).mp hw with h | h | h <;> simp [h]
      · rcases (mE w).mp hw with h | h | h <;> simp [h]

lemma ins_le {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (a : ι) (s : Finset ι) :
    ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith [hf a]
  · rw [Finset.sum_insert h]

open Classical in
lemma pairs_sub (a b c : Plane) : ({a, b, c} : Finset Plane).powersetCard 2 ⊆ {{a, b}, {a, c}, {b, c}} := by
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
  have hx := h1 (Finset.mem_insert_self x {y})
  have hy := h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | simp
    | simp [Finset.pair_comm]

lemma mem_pairs {a b c : Plane} {T e : Finset Plane} (hT : ∀ z, z ∈ T ↔ z = a ∨ z = b ∨ z = c)
    (P : Finset Plane → Prop) (h1 : ∀ e : Finset Plane, (∀ z, z ∈ e ↔ z = a ∨ z = b) → P e)
    (h2 : ∀ e : Finset Plane, (∀ z, z ∈ e ↔ z = a ∨ z = c) → P e)
    (h3 : ∀ e : Finset Plane, (∀ z, z ∈ e ↔ z = b ∨ z = c) → P e)
    (he : e ∈ T.powersetCard 2) : P e := by
  classical
  have : T = {a, b, c} := by ext z; simp [hT]
  subst this
  have h := pairs_sub _ _ _ he
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact h1 _ (by simp)
  · exact h2 _ (by simp)
  · exact h3 _ (by simp)

/-- sum over the edges, bounded by a sum over a list of pairs containing all of them -/
lemma edges_list (S : Finset (Finset Plane)) (L : List (Plane × Plane))
    (h : ∀ e ∈ S, ∃ x ∈ L, ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2) :
    ∑ e ∈ S, Metric.diam (e : Set Plane) ≤ (L.map (fun x => dist x.1 x.2)).sum := by
  classical
  induction L generalizing S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun e he => by
      obtain ⟨x, hx, -⟩ := h e he; simp at hx)
    simp [this]
  | cons x L ih =>
    have hd : Metric.diam ((({x.1, x.2} : Finset Plane)) : Set Plane) = dist x.1 x.2 := by
      rw [Finset.coe_pair, Metric.diam_pair]
    have h1 := ih (S.erase {x.1, x.2}) (by
      intro e he
      obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
      obtain ⟨y, hy, hz⟩ := h e he
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd (by ext z; simp [hz]) hne
      · exact ⟨y, hy, hz⟩)
    have h2 := ins_le (fun e : Finset Plane => Metric.diam (e : Set Plane)) (fun _ => Metric.diam_nonneg)
      {x.1, x.2} (S.erase {x.1, x.2})
    have h3 : ∑ e ∈ S, Metric.diam (e : Set Plane) ≤
        ∑ e ∈ insert {x.1, x.2} (S.erase {x.1, x.2}), Metric.diam (e : Set Plane) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        by_cases hh : e = {x.1, x.2}
        · rw [hh]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hh, he⟩)
      · intro _ _ _; exact Metric.diam_nonneg
    simp only [List.map_cons, List.sum_cons]
    rw [hd] at h2
    linarith

lemma edges_bound (l v c d y y' : Plane) (𝒮 : Finset (Finset Plane))
    (hS : ∀ T ∈ 𝒮, (∀ z, z ∈ T ↔ z = c ∨ z = l ∨ z = y) ∨ (∀ z, z ∈ T ↔ z = d ∨ z = l ∨ z = y') ∨
      (∀ z, z ∈ T ↔ z = l ∨ z = y ∨ z = v) ∨ (∀ z, z ∈ T ↔ z = l ∨ z = y' ∨ z = v) ∨
      (∀ z, z ∈ T ↔ z = v ∨ z = y ∨ z = y')) :
    weight 𝒮 ≤
      dist c l + (dist c y + (dist l y + (dist d l + (dist d y' + (dist l y' + (dist l v + (dist y v +
      (dist y' v + dist y y')))))))) := by
  classical
  have key := edges_list (edges 𝒮) [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')]
    (by
      intro e he
      unfold edges at he
      obtain ⟨T, hT, he⟩ := Finset.mem_biUnion.mp he
      rcases hS T hT with h | h | h | h | h
      · exact mem_pairs h (fun e => ∃ x ∈ [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')], ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2)
          (fun e h => ⟨(c, l), by simp, h⟩) (fun e h => ⟨(c, y), by simp, h⟩)
          (fun e h => ⟨(l, y), by simp, h⟩) he
      · exact mem_pairs h (fun e => ∃ x ∈ [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')], ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2)
          (fun e h => ⟨(d, l), by simp, h⟩) (fun e h => ⟨(d, y'), by simp, h⟩)
          (fun e h => ⟨(l, y'), by simp, h⟩) he
      · exact mem_pairs h (fun e => ∃ x ∈ [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')], ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2)
          (fun e h => ⟨(l, y), by simp, h⟩) (fun e h => ⟨(l, v), by simp, h⟩)
          (fun e h => ⟨(y, v), by simp, h⟩) he
      · exact mem_pairs h (fun e => ∃ x ∈ [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')], ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2)
          (fun e h => ⟨(l, y'), by simp, h⟩) (fun e h => ⟨(l, v), by simp, h⟩)
          (fun e h => ⟨(y', v), by simp, h⟩) he
      · exact mem_pairs h (fun e => ∃ x ∈ [(c, l), (c, y), (l, y), (d, l), (d, y'), (l, y'), (l, v), (y, v), (y', v), (y, y')], ∀ z, z ∈ e ↔ z = x.1 ∨ z = x.2)
          (fun e h => ⟨(y, v), by simp, fun z => (h z).trans or_comm⟩)
          (fun e h => ⟨(y', v), by simp, fun z => (h z).trans or_comm⟩)
          (fun e h => ⟨(y, y'), by simp, h⟩) he)
  simpa [weight] using key

lemma fam_weight (h0 : 0 < τ) (h1 : τ < 1) :
    weight (fam τ) ≤ dist pL pC + dist pC pD + dist pL pD + 31/10 + 4 * τ := by
  classical
  have total := edges_bound pL pV pC pD (pt 1 τ) (pt 1 (-τ)) (fam τ) (by
    intro T hT
    simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · left; intro z; simp [tA]
    · right; left; intro z; simp [tB]
    · right; right; left; intro z; simp [tC]
    · right; right; right; left; intro z; simp [tD]
    · right; right; right; right; intro z; simp [tE])
  have cd : 20000 ≤ dist pC pD := by
    rw [EuclideanSpace.dist_eq]
    apply Real.le_sqrt_of_sq_le
    simp [Real.dist_eq, pC, pD, sq_abs]; norm_num
  have d1 := dist_le_abs pC (pt 1 τ)
  have d2 := dist_le_abs pL (pt 1 τ)
  have d3 := dist_le_abs pD (pt 1 (-τ))
  have d4 := dist_le_abs pL (pt 1 (-τ))
  have d5 := dist_le_abs pL pV
  have d6 := dist_le_abs (pt 1 τ) pV
  have d7 := dist_le_abs (pt 1 (-τ)) pV
  have d8 := dist_le_abs (pt 1 τ) (pt 1 (-τ))
  simp only [pC, pD, pL, pV, pt_zero, pt_one] at d1 d2 d3 d4 d5 d6 d7 d8
  rw [show |(1:ℝ) - 1| = 0 by norm_num, abs_of_pos (by linarith : (0:ℝ) < 10000 - τ)] at d1
  rw [show |(0:ℝ) - 1| = 1 by norm_num, abs_of_neg (by linarith : (0:ℝ) - τ < 0)] at d2
  rw [show |(1:ℝ) - 1| = 0 by norm_num, abs_of_neg (by linarith : (-10000:ℝ) - -τ < 0)] at d3
  rw [show |(0:ℝ) - 1| = 1 by norm_num, abs_of_pos (by linarith : (0:ℝ) < 0 - -τ)] at d4
  rw [show |(0:ℝ) - 9/10| = 9/10 by norm_num [abs_of_neg], show |(0:ℝ) - 0| = 0 by norm_num] at d5
  rw [show |(1:ℝ) - 9/10| = 1/10 by norm_num [abs_of_pos], abs_of_pos (by linarith : (0:ℝ) < τ - 0)] at d6
  rw [show |(1:ℝ) - 9/10| = 1/10 by norm_num [abs_of_pos], abs_of_neg (by linarith : -τ - 0 < (0:ℝ))] at d7
  rw [show |(1:ℝ) - 1| = 0 by norm_num, abs_of_pos (by linarith : (0:ℝ) < τ - -τ)] at d8
  rw [dist_comm pC pL, dist_comm pD pL] at total
  simp only [← show pC = pt 1 10000 from rfl, ← show pD = pt 1 (-10000) from rfl, ← show pL = pt 0 0 from rfl,
    ← show pV = pt (9/10) 0 from rfl] at d1 d2 d3 d4 d5 d6 d7 d8
  linarith

lemma V0_gen : ∀ a ∈ V0, ∀ b ∈ V0, ∀ c ∈ V0, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c} := by
  classical
  have m : ∀ z, z ∈ V0 ↔ z = pL ∨ z = pV ∨ z = pC ∨ z = pD := by intro z; simp [V0]
  intro a ha b hb c hc hab hac hbc
  rw [m] at ha hb hc
  apply not_col
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | (rcases hc with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (simp only [pL, pV, pC, pD, pt_zero, pt_one]; norm_num))

lemma V0_card : 3 ≤ V0.card := by
  classical
  have : V0.card = 4 := by
    unfold V0
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact ne1 (by simp [pC, pD]; norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne1 (by simp [pV, pC]), ne1 (by simp [pV, pD])⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne0 (by simp [pL, pV]; norm_num), ne0 (by simp [pL, pC]), ne0 (by simp [pL, pD])⟩
  omega

end family

end OMA.Aux

open OMA.Aux in
/-- The infimum is not attained for the four points `(0,0), (9/10,0), (1,10000), (1,-10000)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_topp_1_steiner_triangulation_attainment.main) := by
  classical
  intro H
  obtain ⟨W, hW, 𝒯, hT, hglb⟩ := H V0 V0_card V0_gen
  have m : ∀ z, z ∈ V0 ↔ z = pL ∨ z = pV ∨ z = pC ∨ z = pD := by intro z; simp [V0]
  have low := lower hT (hW ((m _).mpr (by simp))) (hW ((m _).mpr (by simp))) (hW ((m _).mpr (by simp)))
    (hW ((m _).mpr (by simp)))
  have up : ∀ τ : ℝ, 0 < τ → τ < 1 →
      weight 𝒯 ≤ dist pL pC + dist pC pD + dist pL pD + 31/10 + 4 * τ := by
    intro τ h0 h1
    refine (hglb.1 ⟨famW τ, ?_, fam τ, fam_tri h0 h1, rfl⟩).trans (fam_weight h0 h1)
    intro z hz
    rcases (m z).mp hz with h | h | h | h <;> simp [famW, h]
  set δ := weight 𝒯 - (dist pL pC + dist pC pD + dist pL pD + 31/10) with hδ
  have hpos : 0 < δ := by linarith
  have := up (min (1/2) (δ / 8)) (by positivity) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  linarith [min_le_right (1/2) (δ / 8)]
