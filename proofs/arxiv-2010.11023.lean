import OMAStatements.S_arxiv_2010_11023

-- Problem: On the robustness of the metric dimension of grid graphs to adding a single edge
-- Upstream: formal-conjectures statements/arxiv-2010.11023.lean:0 (declaration OMA.S_arxiv_2010_11023.main)
-- Credit: @mattk7
-- Full proof of Conjecture 1 of Mashkaria, Odor, and Thiran (arXiv:2010.11023)


-- === Defs.lean ===

namespace GridMD

open OMA.S_arxiv_2010_11023
open scoped Classical

/-- Construct a vertex from natural coordinates with bounds proofs. -/
def mkV {m n : ℕ} (x y : ℕ) (hx : x < n) (hy : y < m) : Vertex m n :=
  (⟨x, hx⟩, ⟨y, hy⟩)

/-- Top-left corner (0, 0). -/
def cornerP {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : Vertex m n :=
  mkV 0 0 (by omega) (by omega)

/-- Top-right corner (n - 1, 0). -/
def cornerQ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : Vertex m n :=
  mkV (n - 1) 0 (by omega) (by omega)

/-- Bottom-right corner (n - 1, m - 1). -/
def cornerR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : Vertex m n :=
  mkV (n - 1) (m - 1) (by omega) (by omega)

/-- Bottom-left corner (0, m - 1). -/
def cornerS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : Vertex m n :=
  mkV 0 (m - 1) (by omega) (by omega)

lemma cornerP_ne_Q {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerP hm hn ≠ cornerQ hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.1.val) h; simp [cornerP, cornerQ, mkV] at this; omega

lemma cornerP_ne_R {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerP hm hn ≠ cornerR hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.1.val) h; simp [cornerP, cornerR, mkV] at this; omega

lemma cornerP_ne_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerP hm hn ≠ cornerS hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.2.val) h; simp [cornerP, cornerS, mkV] at this; omega

lemma cornerQ_ne_R {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerQ hm hn ≠ cornerR hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.2.val) h; simp [cornerQ, cornerR, mkV] at this; omega

lemma cornerQ_ne_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerQ hm hn ≠ cornerS hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.1.val) h; simp [cornerQ, cornerS, mkV] at this; omega

lemma cornerR_ne_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : cornerR hm hn ≠ cornerS hm hn := by
  intro h; have := congrArg (fun v : Vertex m n => v.1.val) h; simp [cornerR, cornerS, mkV] at this; omega

lemma isCorner_cornerP {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsCorner (cornerP hm hn) := by
  exact ⟨Or.inl rfl, Or.inl rfl⟩

lemma isCorner_cornerQ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsCorner (cornerQ hm hn) := by
  refine ⟨Or.inr ?_, Or.inl rfl⟩
  simp only [cornerQ, mkV]; omega

lemma isCorner_cornerR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsCorner (cornerR hm hn) := by
  refine ⟨Or.inr ?_, Or.inr ?_⟩ <;> (simp only [cornerR, mkV]; omega)

lemma isCorner_cornerS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsCorner (cornerS hm hn) := by
  refine ⟨Or.inl rfl, Or.inr ?_⟩
  simp only [cornerS, mkV]; omega

lemma isCorner_iff_mem_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Vertex m n) :
    IsCorner v ↔ v = cornerP hm hn ∨ v = cornerQ hm hn ∨ v = cornerR hm hn ∨ v = cornerS hm hn := by
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with hx0 | hxn <;> rcases hy with hy0 | hym
    · left; ext <;> simp [cornerP, mkV, hx0, hy0]
    · right; right; right; ext <;> simp [cornerS, mkV, hx0]; omega
    · right; left; ext <;> simp [cornerQ, mkV, hy0]; omega
    · right; right; left; ext <;> simp [cornerR, mkV] <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact isCorner_cornerP hm hn
    · exact isCorner_cornerQ hm hn
    · exact isCorner_cornerR hm hn
    · exact isCorner_cornerS hm hn

/-! ### Basic distance properties (omega-friendly via Nat.dist expansion) -/

lemma natDist_eq (a b : ℕ) : Nat.dist a b = (a - b) + (b - a) := rfl

lemma natDist_eq_abs (a b : ℕ) : (Nat.dist a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  rw [natDist_eq]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

lemma gridDistance_eq {m n : ℕ} (u v : Vertex m n) :
    gridDistance u v =
      (u.1.val - v.1.val) + (v.1.val - u.1.val) +
      ((u.2.val - v.2.val) + (v.2.val - u.2.val)) := rfl

lemma gridDistance_comm {m n : ℕ} (u v : Vertex m n) : gridDistance u v = gridDistance v u := by
  simp only [gridDistance_eq]; omega

lemma gridDistance_self {m n : ℕ} (u : Vertex m n) : gridDistance u u = 0 := by
  simp only [gridDistance_eq]; omega

lemma gridDistance_eq_zero {m n : ℕ} (u v : Vertex m n) : gridDistance u v = 0 ↔ u = v := by
  constructor
  · intro h
    simp only [gridDistance_eq] at h
    ext <;> omega
  · rintro rfl; exact gridDistance_self u

lemma gridDistance_triangle {m n : ℕ} (u v w : Vertex m n) :
    gridDistance u w ≤ gridDistance u v + gridDistance v w := by
  simp only [gridDistance_eq]; omega

lemma augmentedDistance_le_gridDistance {m n : ℕ} (e f u v : Vertex m n) :
    augmentedDistance e f u v ≤ gridDistance u v :=
  min_le_left _ _

lemma augmentedDistance_comm {m n : ℕ} (e f u v : Vertex m n) :
    augmentedDistance e f u v = augmentedDistance e f v u := by
  simp only [augmentedDistance, gridDistance_comm u v, gridDistance_comm u e,
    gridDistance_comm f v, gridDistance_comm u f, gridDistance_comm e v]
  omega

lemma augmentedDistance_swap_ef {m n : ℕ} (e f u v : Vertex m n) :
    augmentedDistance e f u v = augmentedDistance f e u v := by
  simp only [augmentedDistance]
  omega

lemma augmentedDistance_self {m n : ℕ} (e f u : Vertex m n) :
    augmentedDistance e f u u = 0 := by
  have h := augmentedDistance_le_gridDistance e f u u
  rw [gridDistance_self] at h
  omega

lemma augmentedDistance_eq_zero {m n : ℕ} (e f u v : Vertex m n) :
    augmentedDistance e f u v = 0 ↔ u = v := by
  constructor
  · intro h
    simp only [augmentedDistance] at h
    have hg : gridDistance u v = 0 := by omega
    exact (gridDistance_eq_zero u v).mp hg
  · rintro rfl; exact augmentedDistance_self e f u

/-! ### Special regions, normal region, and gain -/

def InR {m n : ℕ} (e f w u : Vertex m n) : Prop :=
  augmentedDistance e f u w < gridDistance u w

def RE {m n : ℕ} (e f u : Vertex m n) : Prop :=
  gridDistance u f + 1 < gridDistance u e

def RF {m n : ℕ} (e f u : Vertex m n) : Prop :=
  gridDistance u e + 1 < gridDistance u f

def IsNormal {m n : ℕ} (e f u : Vertex m n) : Prop :=
  ¬ RE e f u ∧ ¬ RF e f u

def Gain {m n : ℕ} (e f u w : Vertex m n) : ℕ :=
  gridDistance u w - augmentedDistance e f u w

lemma not_inR_iff {m n : ℕ} (e f w u : Vertex m n) :
    ¬ InR e f w u ↔ augmentedDistance e f u w = gridDistance u w := by
  have h := augmentedDistance_le_gridDistance e f u w
  simp only [InR]; omega

lemma inR_iff_gain_pos {m n : ℕ} (e f w u : Vertex m n) :
    InR e f w u ↔ 0 < Gain e f u w := by
  have h := augmentedDistance_le_gridDistance e f u w
  simp only [InR, Gain]; omega

lemma aug_add_gain {m n : ℕ} (e f u w : Vertex m n) :
    augmentedDistance e f u w + Gain e f u w = gridDistance u w := by
  have h := augmentedDistance_le_gridDistance e f u w
  simp only [Gain]; omega

lemma inR_symm {m n : ℕ} (e f w u : Vertex m n) :
    InR e f w u ↔ InR e f u w := by
  simp only [InR, augmentedDistance_comm, gridDistance_comm]

/-! ### Shared algebraic core S1 - S10 -/

lemma S1_shortcut_ef {m n : ℕ} {e f u w : Vertex m n}
    (h : gridDistance u e + 1 + gridDistance f w < gridDistance u w) :
    RF e f u ∧ RE e f w := by
  have t1 := gridDistance_triangle u f w
  have t2 := gridDistance_triangle u e w
  have c1 := gridDistance_comm f w
  have c2 := gridDistance_comm e w
  simp only [RF, RE]; omega

lemma S2_shortcut_fe {m n : ℕ} {e f u w : Vertex m n}
    (h : gridDistance u f + 1 + gridDistance e w < gridDistance u w) :
    RE e f u ∧ RF e f w := by
  have t1 := gridDistance_triangle u e w
  have t2 := gridDistance_triangle u f w
  have c1 := gridDistance_comm e w
  have c2 := gridDistance_comm f w
  simp only [RE, RF]; omega

lemma S3_normal_dist {m n : ℕ} {e f w : Vertex m n}
    (hw : IsNormal e f w) (u : Vertex m n) :
    augmentedDistance e f u w = gridDistance u w := by
  rw [← not_inR_iff]
  intro hin
  simp only [InR, augmentedDistance] at hin
  have hlt : gridDistance u e + 1 + gridDistance f w < gridDistance u w ∨
      gridDistance u f + 1 + gridDistance e w < gridDistance u w := by omega
  rcases hlt with h1 | h2
  · exact hw.1 (S1_shortcut_ef h1).2
  · exact hw.2 (S2_shortcut_fe h2).2

lemma S4_inR_not_RE {m n : ℕ} {e f w u : Vertex m n}
    (hw : ¬ RE e f w) (hu : InR e f w u) :
    RE e f u ∧
    augmentedDistance e f u w = gridDistance u f + 1 + gridDistance e w ∧
    Gain e f u w + gridDistance w e + 1 ≤ gridDistance w f := by
  have hlt1 : ¬ (gridDistance u e + 1 + gridDistance f w < gridDistance u w) :=
    fun h => hw (S1_shortcut_ef h).2
  have hu' : augmentedDistance e f u w < gridDistance u w := hu
  simp only [augmentedDistance] at hu' ⊢
  have hlt2 : gridDistance u f + 1 + gridDistance e w < gridDistance u w := by omega
  have hre : RE e f u := (S2_shortcut_fe hlt2).1
  have heq : min (gridDistance u w) (min (gridDistance u e + 1 + gridDistance f w)
      (gridDistance u f + 1 + gridDistance e w)) = gridDistance u f + 1 + gridDistance e w := by
    omega
  have t := gridDistance_triangle u f w
  have cf := gridDistance_comm f w
  have ce := gridDistance_comm e w
  refine ⟨hre, heq, ?_⟩
  simp only [Gain, augmentedDistance]
  omega

lemma S4_inR_not_RF {m n : ℕ} {e f w u : Vertex m n}
    (hw : ¬ RF e f w) (hu : InR e f w u) :
    RF e f u ∧
    augmentedDistance e f u w = gridDistance u e + 1 + gridDistance f w ∧
    Gain e f u w + gridDistance w f + 1 ≤ gridDistance w e := by
  have hlt2 : ¬ (gridDistance u f + 1 + gridDistance e w < gridDistance u w) :=
    fun h => hw (S2_shortcut_fe h).2
  have hu' : augmentedDistance e f u w < gridDistance u w := hu
  simp only [augmentedDistance] at hu' ⊢
  have hlt1 : gridDistance u e + 1 + gridDistance f w < gridDistance u w := by omega
  have hrf : RF e f u := (S1_shortcut_ef hlt1).1
  have heq : min (gridDistance u w) (min (gridDistance u e + 1 + gridDistance f w)
      (gridDistance u f + 1 + gridDistance e w)) = gridDistance u e + 1 + gridDistance f w := by
    omega
  have t := gridDistance_triangle u e w
  have cf := gridDistance_comm f w
  have ce := gridDistance_comm e w
  refine ⟨hrf, heq, ?_⟩
  simp only [Gain, augmentedDistance]
  omega

lemma S5_disjoint_inR {m n : ℕ} {e f w1 w2 u : Vertex m n}
    (hw1 : ¬ RE e f w1) (hw2 : ¬ RF e f w2) :
    ¬ (InR e f w1 u ∧ InR e f w2 u) := by
  rintro ⟨h1, h2⟩
  have hre : RE e f u := (S4_inR_not_RE hw1 h1).1
  have hrf : RF e f u := (S4_inR_not_RF hw2 h2).1
  simp only [RE, RF] at hre hrf
  omega

lemma S6_gain_le {m n : ℕ} {e f u w : Vertex m n}
    (hef : 1 ≤ gridDistance e f) :
    Gain e f u w + 1 ≤ gridDistance e f := by
  have t1 := gridDistance_triangle u e w
  have t2 := gridDistance_triangle e f w
  have t3 := gridDistance_triangle u f w
  have t4 := gridDistance_triangle f e w
  have c := gridDistance_comm e f
  simp only [Gain, augmentedDistance]
  omega

lemma gridDistance_parity {m n : ℕ} (u v : Vertex m n) :
    ((gridDistance u v : ℤ) -
      ((u.1.val : ℤ) + (u.2.val : ℤ) - (v.1.val : ℤ) - (v.2.val : ℤ))) % 2 = 0 := by
  simp only [gridDistance_eq]; omega

lemma S7_gain_parity {m n : ℕ} {e f u w : Vertex m n}
    (hu : InR e f w u) :
    ((Gain e f u w : ℤ) - ((gridDistance e f : ℤ) - 1)) % 2 = 0 := by
  have hu' : augmentedDistance e f u w < gridDistance u w := hu
  have hle := augmentedDistance_le_gridDistance e f u w
  have hcase : augmentedDistance e f u w = gridDistance u e + 1 + gridDistance f w ∨
      augmentedDistance e f u w = gridDistance u f + 1 + gridDistance e w := by
    simp only [augmentedDistance] at hu' ⊢; omega
  have hg : (Gain e f u w : ℤ) = (gridDistance u w : ℤ) - (augmentedDistance e f u w : ℤ) := by
    simp only [Gain]; omega
  have p1 := gridDistance_parity u w
  have p2 := gridDistance_parity u e
  have p3 := gridDistance_parity f w
  have p4 := gridDistance_parity u f
  have p5 := gridDistance_parity e w
  have p6 := gridDistance_parity e f
  rcases hcase with haug | haug <;> omega

lemma S8_cross_region {m n : ℕ} {e f w1 w2 u v : Vertex m n}
    (hw1 : ¬ RE e f w1) (hw2 : ¬ RF e f w2)
    (hu : InR e f w1 u) (hv : InR e f w2 v)
    (h1 : augmentedDistance e f u w1 = augmentedDistance e f v w1)
    (h2 : augmentedDistance e f u w2 = augmentedDistance e f v w2) :
    False := by
  have ⟨_, hau1, _⟩ := S4_inR_not_RE hw1 hu
  have ⟨_, hav2, _⟩ := S4_inR_not_RF hw2 hv
  have hu2 : ¬ InR e f w2 u := fun h => S5_disjoint_inR hw1 hw2 ⟨hu, h⟩
  have hv1 : ¬ InR e f w1 v := fun h => S5_disjoint_inR hw1 hw2 ⟨h, hv⟩
  rw [not_inR_iff] at hu2 hv1
  have t1 := gridDistance_triangle v e w1
  have t2 := gridDistance_triangle u f w2
  omega

lemma S9_no_adj_RE_RF {m n : ℕ} {e f u v : Vertex m n}
    (hu : RE e f u) (hv : RF e f v) :
    2 ≤ gridDistance u v := by
  have t1 := gridDistance_triangle u v e
  have t2 := gridDistance_triangle v u f
  have c := gridDistance_comm u v
  simp only [RE, RF] at hu hv
  omega

lemma S10_PQ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u v : Vertex m n}
    (hP : gridDistance u (cornerP hm hn) = gridDistance v (cornerP hm hn))
    (hQ : gridDistance u (cornerQ hm hn) = gridDistance v (cornerQ hm hn)) :
    u = v := by
  simp only [gridDistance_eq, cornerP, cornerQ, mkV] at hP hQ
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  ext <;> omega

lemma S10_QR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u v : Vertex m n}
    (hQ : gridDistance u (cornerQ hm hn) = gridDistance v (cornerQ hm hn))
    (hR : gridDistance u (cornerR hm hn) = gridDistance v (cornerR hm hn)) :
    u = v := by
  simp only [gridDistance_eq, cornerQ, cornerR, mkV] at hQ hR
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  ext <;> omega

lemma S10_RS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u v : Vertex m n}
    (hR : gridDistance u (cornerR hm hn) = gridDistance v (cornerR hm hn))
    (hS : gridDistance u (cornerS hm hn) = gridDistance v (cornerS hm hn)) :
    u = v := by
  simp only [gridDistance_eq, cornerR, cornerS, mkV] at hR hS
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  ext <;> omega

lemma S10_PS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u v : Vertex m n}
    (hP : gridDistance u (cornerP hm hn) = gridDistance v (cornerP hm hn))
    (hS : gridDistance u (cornerS hm hn) = gridDistance v (cornerS hm hn)) :
    u = v := by
  simp only [gridDistance_eq, cornerP, cornerS, mkV] at hP hS
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  ext <;> omega

/-! ### Canonical forms Stage1 and Stage2, and S11 corner regions -/

def Stage1 {m n : ℕ} (e f : Vertex m n) : Prop :=
  e.2.val ≤ f.2.val ∧ f.1.val ≤ e.1.val ∧
  e.1.val - f.1.val ≤ f.2.val - e.2.val ∧ 2 ≤ gridDistance e f

def Stage2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (e f : Vertex m n) : Prop :=
  Stage1 e f ∧ e = cornerQ hm hn

lemma xGap_stage1 {m n : ℕ} {e f : Vertex m n} (h : Stage1 e f) :
    xGap e f = e.1.val - f.1.val := by
  simp only [xGap, natDist_eq]; rcases h with ⟨_, hfx, _, _⟩; omega

lemma yGap_stage1 {m n : ℕ} {e f : Vertex m n} (h : Stage1 e f) :
    yGap e f = f.2.val - e.2.val := by
  simp only [yGap, natDist_eq]; rcases h with ⟨hey, _, _, _⟩; omega

lemma gridDistance_ef_stage1 {m n : ℕ} {e f : Vertex m n} (h : Stage1 e f) :
    gridDistance e f = (e.1.val - f.1.val) + (f.2.val - e.2.val) := by
  rw [gridDistance, xGap_stage1 h, yGap_stage1 h]

lemma y_lt_y_stage1 {m n : ℕ} {e f : Vertex m n} (h : Stage1 e f) :
    e.2.val < f.2.val := by
  have hd := gridDistance_ef_stage1 h
  rcases h with ⟨h1, h2, h3, h4⟩; omega

lemma stage2_isCorner_f_iff {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n} {e f : Vertex m n}
    (h2 : Stage2 hm hn e f) :
    IsCorner f ↔ f = cornerS hm hn ∨ f = cornerR hm hn := by
  have hylt := y_lt_y_stage1 h2.1
  have heq := h2.2
  subst heq
  simp only [cornerQ, mkV] at hylt
  constructor
  · intro hcf
    rcases hcf with ⟨hx, hy⟩
    have hyf : f.2.val = m - 1 := by omega
    rcases hx with hx0 | hxn
    · left; ext <;> simp [cornerS, mkV, hx0, hyf]
    · right; ext <;> simp [cornerR, mkV, hyf]; omega
  · rintro (rfl | rfl)
    · exact isCorner_cornerS hm hn
    · exact isCorner_cornerR hm hn

lemma S11_not_RE_P {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : ¬ RE e f (cornerP hm hn) := by
  simp only [RE, gridDistance_eq, cornerP, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_normal_P {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) (hg : (f.2.val - e.2.val) - (e.1.val - f.1.val) ≤ 1) :
    IsNormal e f (cornerP hm hn) := by
  simp only [IsNormal, RE, RF, gridDistance_eq, cornerP, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_RF_Q {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : RF e f (cornerQ hm hn) := by
  have hd := gridDistance_ef_stage1 h
  have he1 := e.1.isLt; have hf1 := f.1.isLt
  simp only [RF, gridDistance_eq, cornerQ, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_not_RE_Q {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : ¬ RE e f (cornerQ hm hn) := by
  have hq := S11_RF_Q hm hn h; simp only [RE, RF] at hq ⊢; omega

lemma S11_not_RF_R {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : ¬ RF e f (cornerR hm hn) := by
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  simp only [RF, gridDistance_eq, cornerR, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_normal_R {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) (hg : (f.2.val - e.2.val) - (e.1.val - f.1.val) ≤ 1) :
    IsNormal e f (cornerR hm hn) := by
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  simp only [IsNormal, RE, RF, gridDistance_eq, cornerR, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_RE_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : RE e f (cornerS hm hn) := by
  have hd := gridDistance_ef_stage1 h
  have he2 := e.2.isLt; have hf2 := f.2.isLt
  simp only [RE, gridDistance_eq, cornerS, mkV]
  rcases h with ⟨_, _, _, _⟩; omega

lemma S11_not_RF_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h : Stage1 e f) : ¬ RF e f (cornerS hm hn) := by
  have hs := S11_RE_S hm hn h; simp only [RE, RF] at hs ⊢; omega

/-! ### Grid symmetries and Stage 1 / Stage 2 reduction -/

def flipX {m n : ℕ} : Vertex m n ≃ Vertex m n where
  toFun v := (⟨n - 1 - v.1.val, by omega⟩, v.2)
  invFun v := (⟨n - 1 - v.1.val, by omega⟩, v.2)
  left_inv v := by ext <;> simp; have := v.1.isLt; omega
  right_inv v := by ext <;> simp; have := v.1.isLt; omega

def flipY {m n : ℕ} : Vertex m n ≃ Vertex m n where
  toFun v := (v.1, ⟨m - 1 - v.2.val, by omega⟩)
  invFun v := (v.1, ⟨m - 1 - v.2.val, by omega⟩)
  left_inv v := by ext <;> simp; have := v.2.isLt; omega
  right_inv v := by ext <;> simp; have := v.2.isLt; omega

def transpose {m n : ℕ} : Vertex m n ≃ Vertex n m where
  toFun v := (v.2, v.1)
  invFun v := (v.2, v.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma xGap_flipX {m n : ℕ} (u v : Vertex m n) : xGap (flipX u) (flipX v) = xGap u v := by
  simp only [xGap, natDist_eq, flipX, Equiv.coe_fn_mk]
  have hu := u.1.isLt; have hv := v.1.isLt; omega

lemma yGap_flipX {m n : ℕ} (u v : Vertex m n) : yGap (flipX u) (flipX v) = yGap u v := rfl

lemma gridDistance_flipX {m n : ℕ} (u v : Vertex m n) :
    gridDistance (flipX u) (flipX v) = gridDistance u v := by
  rw [gridDistance, gridDistance, xGap_flipX, yGap_flipX]

lemma isCorner_flipX {m n : ℕ} (v : Vertex m n) : IsCorner (flipX v) ↔ IsCorner v := by
  unfold OMA.S_arxiv_2010_11023.IsCorner
  simp only [flipX, Equiv.coe_fn_mk]
  have hv := v.1.isLt; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma xGap_flipY {m n : ℕ} (u v : Vertex m n) : xGap (flipY u) (flipY v) = xGap u v := rfl

lemma yGap_flipY {m n : ℕ} (u v : Vertex m n) : yGap (flipY u) (flipY v) = yGap u v := by
  simp only [yGap, natDist_eq, flipY, Equiv.coe_fn_mk]
  have hu := u.2.isLt; have hv := v.2.isLt; omega

lemma gridDistance_flipY {m n : ℕ} (u v : Vertex m n) :
    gridDistance (flipY u) (flipY v) = gridDistance u v := by
  rw [gridDistance, gridDistance, xGap_flipY, yGap_flipY]

lemma isCorner_flipY {m n : ℕ} (v : Vertex m n) : IsCorner (flipY v) ↔ IsCorner v := by
  unfold OMA.S_arxiv_2010_11023.IsCorner
  simp only [flipY, Equiv.coe_fn_mk]
  have hv := v.2.isLt; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma xGap_transpose {m n : ℕ} (u v : Vertex m n) :
    xGap (transpose u) (transpose v) = yGap u v := rfl

lemma yGap_transpose {m n : ℕ} (u v : Vertex m n) :
    yGap (transpose u) (transpose v) = xGap u v := rfl

lemma gridDistance_transpose {m n : ℕ} (u v : Vertex m n) :
    gridDistance (transpose u) (transpose v) = gridDistance u v := by
  simp only [gridDistance, xGap_transpose, yGap_transpose]; omega

lemma isCorner_transpose {m n : ℕ} (v : Vertex m n) :
    IsCorner (transpose v) ↔ IsCorner v := by
  unfold OMA.S_arxiv_2010_11023.IsCorner
  simp only [transpose, Equiv.coe_fn_mk]; tauto

lemma predictedDimension_swap_ef {m n : ℕ} (e f : Vertex m n) :
    predictedDimension f e = predictedDimension e f := by
  have hx : xGap f e = xGap e f := by simp only [xGap, natDist_eq]; omega
  have hy : yGap f e = yGap e f := by simp only [yGap, natDist_eq]; omega
  simp only [predictedDimension, hx, hy]
  by_cases hce : IsCorner e <;> by_cases hcf : IsCorner f <;> simp [hce, hcf]

lemma predictedDimension_flipX {m n : ℕ} (e f : Vertex m n) :
    predictedDimension (flipX e) (flipX f) = predictedDimension e f := by
  simp only [predictedDimension, xGap_flipX, yGap_flipX, isCorner_flipX]

lemma predictedDimension_flipY {m n : ℕ} (e f : Vertex m n) :
    predictedDimension (flipY e) (flipY f) = predictedDimension e f := by
  simp only [predictedDimension, xGap_flipY, yGap_flipY, isCorner_flipY]

lemma predictedDimension_transpose {m n : ℕ} (e f : Vertex m n) :
    predictedDimension (transpose e) (transpose f) = predictedDimension e f := by
  simp only [predictedDimension, xGap_transpose, yGap_transpose, isCorner_transpose]
  have hadd : ((yGap e f : ℤ) + (xGap e f : ℤ) - 1) = ((xGap e f : ℤ) + (yGap e f : ℤ) - 1) := by omega
  have habs : |(xGap e f : ℤ) - (yGap e f : ℤ)| = |(yGap e f : ℤ) - (xGap e f : ℤ)| :=
    abs_sub_comm _ _
  have hmin : min (yGap e f : ℤ) (xGap e f : ℤ) = min (xGap e f : ℤ) (yGap e f : ℤ) := min_comm _ _
  simp only [hadd, habs, hmin]

lemma resolves_swap_ef {m n : ℕ} (e f : Vertex m n) (S : Finset (Vertex m n)) :
    Resolves f e S ↔ Resolves e f S := by
  simp only [Resolves, augmentedDistance_swap_ef f e]

/-- Any bijection preserving gridDistance preserves Resolves via Finset.map. -/
lemma resolves_equiv {m1 n1 m2 n2 : ℕ} (φ : Vertex m1 n1 ≃ Vertex m2 n2)
    (hdist : ∀ u v, gridDistance (φ u) (φ v) = gridDistance u v)
    (e f : Vertex m1 n1) (S : Finset (Vertex m2 n2)) :
    Resolves (φ e) (φ f) S ↔ Resolves e f (S.map φ.symm.toEmbedding) := by
  have haug : ∀ u v, augmentedDistance (φ e) (φ f) (φ u) (φ v) = augmentedDistance e f u v := by
    intro u v; simp only [augmentedDistance, hdist]
  constructor
  · intro hS u v huv
    obtain ⟨w, hwS, hne⟩ := hS (φ u) (φ v) (fun h => huv (φ.injective h))
    refine ⟨φ.symm w, Finset.mem_map.mpr ⟨w, hwS, rfl⟩, ?_⟩
    intro heq
    apply hne
    have h1 := haug u (φ.symm w)
    have h2 := haug v (φ.symm w)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, heq]
  · intro hS u v huv
    obtain ⟨w, hwS, hne⟩ := hS (φ.symm u) (φ.symm v) (fun h => huv (φ.symm.injective h))
    obtain ⟨w', hw'S, rfl⟩ := Finset.mem_map.mp hwS
    refine ⟨w', hw'S, ?_⟩
    intro heq
    apply hne
    have h1 := haug (φ.symm u) (φ.symm w')
    have h2 := haug (φ.symm v) (φ.symm w')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
    simp only [Equiv.coe_toEmbedding]
    rw [← h1, ← h2, heq]

/-- Stage 1 symmetry reduction: returns a distance-preserving equivalence to canonical orientation. -/
lemma exists_stage1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (hef : 2 ≤ gridDistance e f) :
    ∃ (m' n' : ℕ) (_ : 2 ≤ m') (_ : 2 ≤ n')
      (φ : Vertex m n ≃ Vertex m' n') (e' f' : Vertex m' n'),
      Stage1 e' f' ∧
      predictedDimension e' f' = predictedDimension e f ∧
      (∀ S : Finset (Vertex m' n'), Resolves e' f' S ↔ Resolves e f (S.map φ.symm.toEmbedding)) := by
  have step2 : ∀ {m1 n1 : ℕ} (_ : 2 ≤ m1) (_ : 2 ≤ n1)
      (a b : Vertex m1 n1), xGap a b ≤ yGap a b → 2 ≤ gridDistance a b →
      ∃ (ψ : Vertex m1 n1 ≃ Vertex m1 n1) (a' b' : Vertex m1 n1),
        Stage1 a' b' ∧
        predictedDimension a' b' = predictedDimension a b ∧
        (∀ S : Finset (Vertex m1 n1), Resolves a' b' S ↔ Resolves a b (S.map ψ.symm.toEmbedding)) := by
    intro m1 n1 _ _ a b hxy hab
    have step3 : ∀ (u v : Vertex m1 n1),
        u.2.val ≤ v.2.val → xGap u v ≤ yGap u v → 2 ≤ gridDistance u v →
        ∃ (ψ : Vertex m1 n1 ≃ Vertex m1 n1) (u' v' : Vertex m1 n1),
          Stage1 u' v' ∧
          predictedDimension u' v' = predictedDimension u v ∧
          (∀ S : Finset (Vertex m1 n1), Resolves u' v' S ↔ Resolves u v (S.map ψ.symm.toEmbedding)) := by
      intro u v huy hxy' huv
      by_cases hux : v.1.val ≤ u.1.val
      · refine ⟨Equiv.refl _, u, v, ?_, rfl, ?_⟩
        · refine ⟨huy, hux, ?_, huv⟩
          simp only [xGap, yGap, natDist_eq] at hxy'; omega
        · intro S; simp
      · refine ⟨flipX, flipX u, flipX v, ?_, predictedDimension_flipX u v, ?_⟩
        · refine ⟨huy, ?_, ?_, ?_⟩
          · simp only [flipX, Equiv.coe_fn_mk]; have := u.1.isLt; have := v.1.isLt; omega
          · simp only [xGap, yGap, natDist_eq] at hxy'
            simp only [flipX, Equiv.coe_fn_mk]
            have := u.1.isLt; have := v.1.isLt; omega
          · rw [gridDistance_flipX]; exact huv
        · exact resolves_equiv flipX gridDistance_flipX u v
    by_cases hay : a.2.val ≤ b.2.val
    · exact step3 a b hay hxy hab
    · have hby : b.2.val ≤ a.2.val := by omega
      have hxy' : xGap b a ≤ yGap b a := by
        simp only [xGap, yGap, natDist_eq] at hxy ⊢; omega
      have hba : 2 ≤ gridDistance b a := by rw [gridDistance_comm]; exact hab
      obtain ⟨ψ, u', v', hst, hpred, hres⟩ := step3 b a hby hxy' hba
      refine ⟨ψ, u', v', hst, ?_, ?_⟩
      · rw [hpred, predictedDimension_swap_ef]
      · intro S; rw [hres S, resolves_swap_ef]
  by_cases hxy : xGap e f ≤ yGap e f
  · obtain ⟨ψ, e', f', hst, hpred, hres⟩ := step2 hm hn e f hxy hef
    exact ⟨m, n, hm, hn, ψ, e', f', hst, hpred, hres⟩
  · have hxy' : xGap (transpose e) (transpose f) ≤ yGap (transpose e) (transpose f) := by
      simp only [xGap_transpose, yGap_transpose]; omega
    have hef' : 2 ≤ gridDistance (transpose e) (transpose f) := by
      rw [gridDistance_transpose]; exact hef
    obtain ⟨ψ, e', f', hst, hpred, hres⟩ := step2 hn hm (transpose e) (transpose f) hxy' hef'
    refine ⟨n, m, hn, hm, transpose.trans ψ, e', f', hst, ?_, ?_⟩
    · rw [hpred, predictedDimension_transpose]
    · intro S
      rw [hres S, resolves_equiv transpose gridDistance_transpose e f (S.map ψ.symm.toEmbedding)]
      simp only [Finset.map_map]
      rfl

/-- Stage 2 corner reduction: given Stage1 and at least one corner endpoint, map e to cornerQ. -/
lemma exists_stage2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f : Vertex m n} (h1 : Stage1 e f) (hc : IsCorner e ∨ IsCorner f) :
    ∃ (φ : Vertex m n ≃ Vertex m n) (e' f' : Vertex m n),
      Stage2 hm hn e' f' ∧
      xGap e' f' = xGap e f ∧
      yGap e' f' = yGap e f ∧
      (IsCorner f' ↔ IsCorner e ∧ IsCorner f) ∧
      predictedDimension e' f' = predictedDimension e f ∧
      (∀ S : Finset (Vertex m n), Resolves e' f' S ↔ Resolves e f (S.map φ.symm.toEmbedding)) := by
  have stepA : ∃ (ψ : Vertex m n ≃ Vertex m n) (a b : Vertex m n),
      Stage1 a b ∧ IsCorner a ∧
      xGap a b = xGap e f ∧ yGap a b = yGap e f ∧
      (IsCorner b ↔ IsCorner e ∧ IsCorner f) ∧
      predictedDimension a b = predictedDimension e f ∧
      (∀ S : Finset (Vertex m n), Resolves a b S ↔ Resolves e f (S.map ψ.symm.toEmbedding)) := by
    by_cases hce : IsCorner e
    · refine ⟨Equiv.refl _, e, f, h1, hce, rfl, rfl, ?_, rfl, ?_⟩
      · simp [hce]
      · intro S; simp
    · have hcf : IsCorner f := hc.resolve_left hce
      let rot : Vertex m n ≃ Vertex m n := flipX.trans flipY
      have hrot_dist : ∀ u v, gridDistance (rot u) (rot v) = gridDistance u v := by
        intro u v; simp only [rot, Equiv.trans_apply, gridDistance_flipY, gridDistance_flipX]
      have hrot_x : ∀ u v, xGap (rot u) (rot v) = xGap u v := by
        intro u v; simp only [rot, Equiv.trans_apply, xGap_flipY, xGap_flipX]
      have hrot_y : ∀ u v, yGap (rot u) (rot v) = yGap u v := by
        intro u v; simp only [rot, Equiv.trans_apply, yGap_flipY, yGap_flipX]
      have hrot_c : ∀ u, IsCorner (rot u) ↔ IsCorner u := by
        intro u; simp only [rot, Equiv.trans_apply, isCorner_flipY, isCorner_flipX]
      have hrot_pred : predictedDimension (rot f) (rot e) = predictedDimension e f := by
        simp only [rot, Equiv.trans_apply, predictedDimension_flipY, predictedDimension_flipX,
          predictedDimension_swap_ef]
      have hst : Stage1 (rot f) (rot e) := by
        rcases h1 with ⟨hy, hx, hxy, hd⟩
        have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [rot, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
        · simp only [rot, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
        · simp only [rot, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
        · rw [hrot_dist, gridDistance_comm]; exact hd
      refine ⟨rot, rot f, rot e, hst, (hrot_c f).mpr hcf, ?_, ?_, ?_, hrot_pred, ?_⟩
      · rw [hrot_x]; simp only [xGap, natDist_eq]; omega
      · rw [hrot_y]; simp only [yGap, natDist_eq]; omega
      · rw [hrot_c e]; simp [hce]
      · intro S; rw [resolves_swap_ef, resolves_equiv rot hrot_dist e f S]
  obtain ⟨ψ, a, b, hst, hca, hxg, hyg, hcb, hpred, hres⟩ := stepA
  have hylt := y_lt_y_stage1 hst
  have hb2 := b.2.isLt
  have ha2 : a.2.val = 0 := by
    rcases hca with ⟨_, h0 | hm1⟩
    · exact h0
    · omega
  rcases hca.1 with ha0 | han1
  · have hb0 : b.1.val = 0 := by rcases hst with ⟨_, hbx, _, _⟩; omega
    have hst' : Stage1 (flipX a) (flipX b) := by
      rcases hst with ⟨hy, _, hxy, hd⟩
      refine ⟨hy, ?_, ?_, ?_⟩
      · simp only [flipX, Equiv.coe_fn_mk, ha0, hb0]; omega
      · simp only [flipX, Equiv.coe_fn_mk, ha0, hb0]; omega
      · rw [gridDistance_flipX]; exact hd
    have haQ : flipX a = cornerQ hm hn := by
      ext <;> simp [flipX, cornerQ, mkV, ha0, ha2]
    refine ⟨ψ.trans flipX, flipX a, flipX b, ⟨hst', haQ⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [xGap_flipX, hxg]
    · rw [yGap_flipX, hyg]
    · rw [isCorner_flipX, hcb]
    · rw [predictedDimension_flipX, hpred]
    · intro S
      rw [resolves_equiv flipX gridDistance_flipX a b S, hres (S.map flipX.symm.toEmbedding)]
      simp only [Finset.map_map]; rfl
  · have haQ : a = cornerQ hm hn := by
      ext <;> simp [cornerQ, mkV, ha2]; omega
    exact ⟨ψ, a, b, ⟨hst, haQ⟩, hxg, hyg, hcb, hpred, hres⟩

/-- Reduce upper-bound existence to Stage1. -/
lemma reduce_stage1_exists
    (H : ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → ∀ (e f : Vertex m n),
      Stage1 e f → ∃ S : Finset (Vertex m n), S.card = predictedDimension e f ∧ Resolves e f S)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (e f : Vertex m n) (hef : 2 ≤ gridDistance e f) :
    ∃ S : Finset (Vertex m n), S.card = predictedDimension e f ∧ Resolves e f S := by
  obtain ⟨m', n', hm', hn', φ, e', f', hst, hpred, hres⟩ := exists_stage1 hm hn e f hef
  obtain ⟨S', hcard, hS'⟩ := H hm' hn' e' f' hst
  refine ⟨S'.map φ.symm.toEmbedding, ?_, (hres S').mp hS'⟩
  rw [Finset.card_map, hcard, hpred]

/-- Reduce lower bound for predictedDimension to Stage1. -/
lemma reduce_stage1_lower
    (H : ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → ∀ (e f : Vertex m n),
      Stage1 e f → ∀ S : Finset (Vertex m n), Resolves e f S → predictedDimension e f ≤ S.card)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (e f : Vertex m n) (hef : 2 ≤ gridDistance e f)
    (S : Finset (Vertex m n)) (hS : Resolves e f S) :
    predictedDimension e f ≤ S.card := by
  obtain ⟨m', n', hm', hn', φ, e', f', hst, hpred, hres⟩ := exists_stage1 hm hn e f hef
  let S' := S.map φ.toEmbedding
  have hmap : S'.map φ.symm.toEmbedding = S := by
    ext v; simp [S']
  have hS' : Resolves e' f' S' := (hres S').mpr (by rw [hmap]; exact hS)
  have hle := H hm' hn' e' f' hst S' hS'
  rw [Finset.card_map] at hle
  omega

/-- Reduce full IsLeast goal to Stage1. -/
lemma reduce_stage1_isLeast
    (H : ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → ∀ (e f : Vertex m n),
      Stage1 e f →
      IsLeast {k : ℕ | ∃ S : Finset (Vertex m n), S.card = k ∧ Resolves e f S}
        (predictedDimension e f))
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (e f : Vertex m n) (hef : 2 ≤ gridDistance e f) :
    IsLeast {k : ℕ | ∃ S : Finset (Vertex m n), S.card = k ∧ Resolves e f S}
      (predictedDimension e f) := by
  refine ⟨?_, ?_⟩
  · exact reduce_stage1_exists (fun hm' hn' e' f' hst => (H hm' hn' e' f' hst).1) hm hn e f hef
  · rintro k ⟨S, rfl, hS⟩
    exact reduce_stage1_lower (fun hm' hn' e' f' hst S' hS' =>
      (H hm' hn' e' f' hst).2 ⟨S', rfl, hS'⟩) hm hn e f hef S hS

/-! ### Universal lower bound: metric dimension is at least 2 -/

theorem dim_ge_two (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (S : Finset (Vertex m n)) (hS : Resolves e f S) :
    2 ≤ S.card := by
  by_contra hlt
  have hle : S.card = 0 ∨ S.card = 1 := by omega
  rcases hle with h0 | h1
  · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨w, hw, _⟩ := hS (cornerP hm hn) (cornerQ hm hn) (cornerP_ne_Q hm hn)
    rw [hemp] at hw; exact Finset.notMem_empty w hw
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    let ux : ℕ := if w.1.val = 0 then 1 else w.1.val - 1
    let vy : ℕ := if w.2.val = 0 then 1 else w.2.val - 1
    have hux : ux < n := by have := w.1.isLt; simp only [ux]; split_ifs <;> omega
    have hvy : vy < m := by have := w.2.isLt; simp only [vy]; split_ifs <;> omega
    let u : Vertex m n := mkV ux w.2.val hux w.2.isLt
    let v : Vertex m n := mkV w.1.val vy w.1.isLt hvy
    have huv : u ≠ v := by
      intro h
      have h1' := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u, v, mkV, ux] at h1'; split_ifs at h1' <;> omega
    have huw : u ≠ w := by
      intro h
      have h1' := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u, mkV, ux] at h1'; split_ifs at h1' <;> omega
    have hvw : v ≠ w := by
      intro h
      have h2' := congrArg (fun p : Vertex m n => p.2.val) h
      simp only [v, mkV, vy] at h2'; split_ifs at h2' <;> omega
    have hdu : gridDistance u w = 1 := by
      simp only [gridDistance_eq, u, mkV, ux]; split_ifs <;> omega
    have hdv : gridDistance v w = 1 := by
      simp only [gridDistance_eq, v, mkV, vy]; split_ifs <;> omega
    have hau : augmentedDistance e f u w = 1 := by
      have hle' := augmentedDistance_le_gridDistance e f u w
      have hne0 : augmentedDistance e f u w ≠ 0 :=
        fun h => huw ((augmentedDistance_eq_zero e f u w).mp h)
      omega
    have hav : augmentedDistance e f v w = 1 := by
      have hle' := augmentedDistance_le_gridDistance e f v w
      have hne0 : augmentedDistance e f v w ≠ 0 :=
        fun h => hvw ((augmentedDistance_eq_zero e f v w).mp h)
      omega
    obtain ⟨z, hz, hne⟩ := hS u v huv
    rw [Finset.mem_singleton] at hz
    subst hz
    exact hne (by rw [hau, hav])

end GridMD


-- === UpperBounds.lean ===

namespace GridMD

open OMA.S_arxiv_2010_11023
open scoped Classical

/-! ### Finset cardinality, coordinate distance formulas, and Resolves helpers -/

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
  simp [hab, hac]

private lemma card_quad {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, card_triple hbc hbd hcd]
  simp [hab, hac, had]

private lemma resolves_pair {m n : ℕ} {e f w1 w2 : Vertex m n}
    (H : ∀ u v : Vertex m n,
      augmentedDistance e f u w1 = augmentedDistance e f v w1 →
      augmentedDistance e f u w2 = augmentedDistance e f v w2 → u = v) :
    Resolves e f {w1, w2} := by
  intro u v huv
  by_contra h
  push Not at h
  exact huv (H u v (h w1 (by simp)) (h w2 (by simp)))

private lemma resolves_triple {m n : ℕ} {e f w1 w2 w3 : Vertex m n}
    (H : ∀ u v : Vertex m n,
      augmentedDistance e f u w1 = augmentedDistance e f v w1 →
      augmentedDistance e f u w2 = augmentedDistance e f v w2 →
      augmentedDistance e f u w3 = augmentedDistance e f v w3 → u = v) :
    Resolves e f {w1, w2, w3} := by
  intro u v huv
  by_contra h
  push Not at h
  exact huv (H u v (h w1 (by simp)) (h w2 (by simp)) (h w3 (by simp)))

private lemma resolves_quad {m n : ℕ} {e f w1 w2 w3 w4 : Vertex m n}
    (H : ∀ u v : Vertex m n,
      augmentedDistance e f u w1 = augmentedDistance e f v w1 →
      augmentedDistance e f u w2 = augmentedDistance e f v w2 →
      augmentedDistance e f u w3 = augmentedDistance e f v w3 →
      augmentedDistance e f u w4 = augmentedDistance e f v w4 → u = v) :
    Resolves e f {w1, w2, w3, w4} := by
  intro u v huv
  by_contra h
  push Not at h
  exact huv (H u v (h w1 (by simp)) (h w2 (by simp)) (h w3 (by simp)) (h w4 (by simp)))

private lemma gridDistance_P {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Vertex m n) :
    gridDistance u (cornerP hm hn) = u.1.val + u.2.val := by
  simp only [gridDistance_eq, cornerP, mkV]; omega

private lemma gridDistance_Q {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Vertex m n) :
    gridDistance u (cornerQ hm hn) = (n - 1 - u.1.val) + u.2.val := by
  have hu1 := u.1.isLt; simp only [gridDistance_eq, cornerQ, mkV]; omega

private lemma gridDistance_R {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Vertex m n) :
    gridDistance u (cornerR hm hn) = (n - 1 - u.1.val) + (m - 1 - u.2.val) := by
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; simp only [gridDistance_eq, cornerR, mkV]; omega

private lemma gridDistance_S {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Vertex m n) :
    gridDistance u (cornerS hm hn) = u.1.val + (m - 1 - u.2.val) := by
  have hu2 := u.2.isLt; simp only [gridDistance_eq, cornerS, mkV]; omega

private lemma gridDistance_left {m n : ℕ} (hn : 2 ≤ n) (y : ℕ) (hy : y < m) (u : Vertex m n) :
    gridDistance u (mkV 0 y (by omega) hy) = u.1.val + ((u.2.val - y) + (y - u.2.val)) := by
  simp only [gridDistance_eq, mkV]; omega

private lemma gridDistance_right {m n : ℕ} (hn : 2 ≤ n) (y : ℕ) (hy : y < m) (u : Vertex m n) :
    gridDistance u (mkV (n - 1) y (by omega) hy) =
      (n - 1 - u.1.val) + ((u.2.val - y) + (y - u.2.val)) := by
  have hu1 := u.1.isLt; simp only [gridDistance_eq, mkV]; omega

private lemma odd_gain_not_twice {m n : ℕ} {e f u w : Vertex m n}
    (hef : 2 ≤ gridDistance e f) (hodd : (gridDistance e f - 1) % 2 = 1)
    (hu : InR e f w u) (k : ℤ) (hge : (Gain e f u w : ℤ) = 2 * k) : False := by
  have hpar := S7_gain_parity hu
  omega

/-! ### Lemma U4: Universal Size-4 Upper Bound ({P, Q, R, S}) -/

lemma U4 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n} (h1 : Stage1 e f) :
    ∃ S : Finset (Vertex m n), S.card = 4 ∧ Resolves e f S := by
  set P := cornerP hm hn
  set Q := cornerQ hm hn
  set R := cornerR hm hn
  set S := cornerS hm hn
  refine ⟨{P, Q, R, S}, card_quad (cornerP_ne_Q hm hn) (cornerP_ne_R hm hn) (cornerP_ne_S hm hn)
    (cornerQ_ne_R hm hn) (cornerQ_ne_S hm hn) (cornerR_ne_S hm hn), resolves_quad ?_⟩
  have hPnRE : ¬ RE e f P := S11_not_RE_P hm hn h1
  have hQnRE : ¬ RE e f Q := S11_not_RE_Q hm hn h1
  have hRnRF : ¬ RF e f R := S11_not_RF_R hm hn h1
  have hSnRF : ¬ RF e f S := S11_not_RF_S hm hn h1
  have cross_aux : ∀ a b : Vertex m n,
      (InR e f P a ∨ InR e f Q a) → (InR e f R b ∨ InR e f S b) →
      augmentedDistance e f a P = augmentedDistance e f b P →
      augmentedDistance e f a Q = augmentedDistance e f b Q →
      augmentedDistance e f a R = augmentedDistance e f b R →
      augmentedDistance e f a S = augmentedDistance e f b S → False := by
    intro a b ha hb hP hQ hR hS
    by_cases haQ : InR e f Q a
    · by_cases hbS : InR e f S b
      · exact S8_cross_region hQnRE hSnRF haQ hbS hQ hS
      · have hbR : InR e f R b := hb.resolve_right hbS
        by_cases haP : InR e f P a
        · exact S8_cross_region hPnRE hRnRF haP hbR hP hR
        · have haS : ¬ InR e f S a := fun h => S5_disjoint_inR hQnRE hSnRF ⟨haQ, h⟩
          have hbP : ¬ InR e f P b := fun h => S5_disjoint_inR hPnRE hRnRF ⟨h, hbR⟩
          rw [not_inR_iff] at haP haS hbP hbS
          have hab : a = b := S10_PS hm hn (haP.symm.trans (hP.trans hbP))
            (haS.symm.trans (hS.trans hbS))
          subst hab
          exact S5_disjoint_inR hQnRE hRnRF ⟨haQ, hbR⟩
    · have haP : InR e f P a := ha.resolve_right haQ
      by_cases hbR : InR e f R b
      · exact S8_cross_region hPnRE hRnRF haP hbR hP hR
      · have hbS : InR e f S b := hb.resolve_left hbR
        have haR : ¬ InR e f R a := fun h => S5_disjoint_inR hPnRE hRnRF ⟨haP, h⟩
        have hbQ : ¬ InR e f Q b := fun h => S5_disjoint_inR hQnRE hSnRF ⟨h, hbS⟩
        rw [not_inR_iff] at haQ haR hbQ hbR
        have hab : a = b := S10_QR hm hn (haQ.symm.trans (hQ.trans hbQ))
          (haR.symm.trans (hR.trans hbR))
        subst hab
        exact S5_disjoint_inR hPnRE hSnRF ⟨haP, hbS⟩
  intro u v hP hQ hR hS
  by_cases hPQ : ¬ InR e f P u ∧ ¬ InR e f Q u ∧ ¬ InR e f P v ∧ ¬ InR e f Q v
  · rcases hPQ with ⟨h1', h2', h3', h4'⟩
    rw [not_inR_iff] at h1' h2' h3' h4'
    exact S10_PQ hm hn (h1'.symm.trans (hP.trans h3')) (h2'.symm.trans (hQ.trans h4'))
  · by_cases hRS : ¬ InR e f R u ∧ ¬ InR e f S u ∧ ¬ InR e f R v ∧ ¬ InR e f S v
    · rcases hRS with ⟨h1', h2', h3', h4'⟩
      rw [not_inR_iff] at h1' h2' h3' h4'
      exact S10_RS hm hn (h1'.symm.trans (hR.trans h3')) (h2'.symm.trans (hS.trans h4'))
    · exfalso
      have hPQ' : (InR e f P u ∨ InR e f Q u) ∨ (InR e f P v ∨ InR e f Q v) := by
        by_contra h; push Not at h; exact hPQ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
      have hRS' : (InR e f R u ∨ InR e f S u) ∨ (InR e f R v ∨ InR e f S v) := by
        by_contra h; push Not at h; exact hRS ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
      rcases hPQ' with huPQ | hvPQ <;> rcases hRS' with huRS | hvRS
      · rcases huPQ with h | h <;> rcases huRS with h' | h'
        · exact S5_disjoint_inR hPnRE hRnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hPnRE hSnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hQnRE hRnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hQnRE hSnRF ⟨h, h'⟩
      · exact cross_aux u v huPQ hvRS hP hQ hR hS
      · exact cross_aux v u hvPQ huRS hP.symm hQ.symm hR.symm hS.symm
      · rcases hvPQ with h | h <;> rcases hvRS with h' | h'
        · exact S5_disjoint_inR hPnRE hRnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hPnRE hSnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hQnRE hRnRF ⟨h, h'⟩
        · exact S5_disjoint_inR hQnRE hSnRF ⟨h, h'⟩

/-! ### Lemma U2_PS: Size-2 via {P, S} (gain = 1, or Odd gain ∧ gain' ≤ 1 ∧ e = Q) -/

lemma U2_PS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h1 : Stage1 e f) (hodd : (gridDistance e f - 1) % 2 = 1)
    (hgp : (f.2.val - e.2.val) - (e.1.val - f.1.val) ≤ 2)
    (hcase : gridDistance e f = 2 ∨ e = cornerQ hm hn) :
    ∃ S : Finset (Vertex m n), S.card = 2 ∧ Resolves e f S := by
  set P := cornerP hm hn
  set S := cornerS hm hn
  refine ⟨{P, S}, Finset.card_pair (cornerP_ne_S hm hn), resolves_pair ?_⟩
  have hPnRE : ¬ RE e f P := S11_not_RE_P hm hn h1
  have hSnRF : ¬ RF e f S := S11_not_RF_S hm hn h1
  have hdPe : gridDistance P e = e.1.val + e.2.val := by rw [gridDistance_comm, gridDistance_P]
  have hdPf : gridDistance P f = f.1.val + f.2.val := by rw [gridDistance_comm, gridDistance_P]
  have hGainP : ∀ w : Vertex m n, InR e f P w → Gain e f w P = 1 := by
    intro w hw
    have hpos := (inR_iff_gain_pos e f P w).mp hw
    have hle := (S4_inR_not_RE hPnRE hw).2.2
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hsumPS : ∀ w : Vertex m n, gridDistance w P + gridDistance w S = 2 * w.1.val + (m - 1) := by
    intro w; rw [gridDistance_P, gridDistance_S]; have := w.2.isLt; omega
  intro u v hP hS
  have hpar : (Gain e f u P : ℤ) + (Gain e f u S : ℤ) -
      ((Gain e f v P : ℤ) + (Gain e f v S : ℤ)) = 2 * ((u.1.val : ℤ) - (v.1.val : ℤ)) := by
    have hu1 := aug_add_gain e f u P; have hu2 := aug_add_gain e f u S
    have hv1 := aug_add_gain e f v P; have hv2 := aug_add_gain e f v S
    have hs1 := hsumPS u; have hs2 := hsumPS v
    omega
  by_cases huP : InR e f P u <;> by_cases huS : InR e f S u <;>
    by_cases hvP : InR e f P v <;> by_cases hvS : InR e f S v
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨huP, huS⟩).elim
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨huP, huS⟩).elim
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨huP, huS⟩).elim
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨huP, huS⟩).elim
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨hvP, hvS⟩).elim
  · have hg1 := hGainP u huP; have hg2 := hGainP v hvP
    have ha1 := aug_add_gain e f u P; have ha2 := aug_add_gain e f v P
    rw [not_inR_iff] at huS hvS
    have hdP : gridDistance u P = gridDistance v P := by omega
    have hdS : gridDistance u S = gridDistance v S := huS.symm.trans (hS.trans hvS)
    exact S10_PS hm hn hdP hdS
  · exact (S8_cross_region hPnRE hSnRF huP hvS hP hS).elim
  · have hgu := S7_gain_parity huP
    rw [not_inR_iff] at huS hvP hvS
    have h01 : Gain e f u S = 0 := by have := aug_add_gain e f u S; omega
    have h02 : Gain e f v P = 0 := by have := aug_add_gain e f v P; omega
    have h03 : Gain e f v S = 0 := by have := aug_add_gain e f v S; omega
    have hef := h1.2.2.2; omega
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨hvP, hvS⟩).elim
  · exact (S8_cross_region hPnRE hSnRF hvP huS hP.symm hS.symm).elim
  · rw [not_inR_iff] at huP hvP
    have hdP : gridDistance u P = gridDistance v P := huP.symm.trans (hP.trans hvP)
    rcases hcase with hd2 | heQ
    · have hgu1 := (inR_iff_gain_pos e f S u).mp huS
      have hgv1 := (inR_iff_gain_pos e f S v).mp hvS
      have hgu2 := S6_gain_le (e := e) (f := f) (u := u) (w := S) (by omega)
      have hgv2 := S6_gain_le (e := e) (f := f) (u := v) (w := S) (by omega)
      have ha1 := aug_add_gain e f u S; have ha2 := aug_add_gain e f v S
      have hdS : gridDistance u S = gridDistance v S := by omega
      exact S10_PS hm hn hdP hdS
    · have ha1 := (S4_inR_not_RF hSnRF huS).2.1
      have ha2 := (S4_inR_not_RF hSnRF hvS).2.1
      have hde : gridDistance u (cornerQ hm hn) = gridDistance v (cornerQ hm hn) := by
        rw [← heQ]; omega
      exact S10_PQ hm hn hdP hde
  · have hgu := S7_gain_parity huS
    rw [not_inR_iff] at huP hvP hvS
    have h01 : Gain e f u P = 0 := by have := aug_add_gain e f u P; omega
    have h02 : Gain e f v P = 0 := by have := aug_add_gain e f v P; omega
    have h03 : Gain e f v S = 0 := by have := aug_add_gain e f v S; omega
    have hef := h1.2.2.2; omega
  · exact (S5_disjoint_inR hPnRE hSnRF ⟨hvP, hvS⟩).elim
  · have hgv := S7_gain_parity hvP
    rw [not_inR_iff] at huP huS hvS
    have h01 : Gain e f u P = 0 := by have := aug_add_gain e f u P; omega
    have h02 : Gain e f u S = 0 := by have := aug_add_gain e f u S; omega
    have h03 : Gain e f v S = 0 := by have := aug_add_gain e f v S; omega
    have hef := h1.2.2.2; omega
  · have hgv := S7_gain_parity hvS
    rw [not_inR_iff] at huP huS hvP
    have h01 : Gain e f u P = 0 := by have := aug_add_gain e f u P; omega
    have h02 : Gain e f u S = 0 := by have := aug_add_gain e f u S; omega
    have h03 : Gain e f v P = 0 := by have := aug_add_gain e f v P; omega
    have hef := h1.2.2.2; omega
  · rw [not_inR_iff] at huP huS hvP hvS
    exact S10_PS hm hn (huP.symm.trans (hP.trans hvP)) (huS.symm.trans (hS.trans hvS))

/-! ### Lemma U2_WR: Size-2 via {(n - 1, (dy - dx)/2), R} (Odd gain ∧ gain' ≥ 3 ∧ e = Q) -/

lemma U2_WR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h2 : Stage2 hm hn e f) (hodd : (gridDistance e f - 1) % 2 = 1)
    (hgp : 4 ≤ (f.2.val - e.2.val) - (e.1.val - f.1.val))
    (hcase : e.1.val - f.1.val ≤ 1 ∨ f = cornerS hm hn) :
    ∃ S : Finset (Vertex m n), S.card = 2 ∧ Resolves e f S := by
  have heQ : e = cornerQ hm hn := h2.2
  have h1 : Stage1 e f := h2.1
  have hgd := gridDistance_ef_stage1 h1
  have he1v : e.1.val = n - 1 := by rw [heQ]; rfl
  have he2v : e.2.val = 0 := by rw [heQ]; rfl
  have hf1lt := f.1.isLt; have hf2lt := f.2.isLt
  set dx : ℕ := e.1.val - f.1.val
  set dy : ℕ := f.2.val - e.2.val
  have hdx_eq : dx = n - 1 - f.1.val := by simp only [dx, he1v]
  have hdy_eq : dy = f.2.val := by simp only [dy, he2v]; omega
  have heven_diff : (dy - dx) % 2 = 0 := by
    have : dx + dy = gridDistance e f := hgd.symm
    have : dx ≤ dy := h1.2.2.1; omega
  set k : ℕ := (dy - dx) / 2
  have hk2 : 2 ≤ k := by simp only [k]; omega
  have h2k : 2 * k = dy - dx := by simp only [k]; omega
  have hklt : k < m - 1 := by omega
  set W : Vertex m n := mkV (n - 1) k (by omega) (by omega)
  set R : Vertex m n := cornerR hm hn
  have hWR : W ≠ R := by
    intro h; have := congrArg (fun p : Vertex m n => p.2.val) h
    simp only [W, R, cornerR, mkV] at this; omega
  refine ⟨{W, R}, Finset.card_pair hWR, resolves_pair ?_⟩
  have hdW : ∀ u : Vertex m n,
      gridDistance u W = (n - 1 - u.1.val) + ((u.2.val - k) + (k - u.2.val)) :=
    gridDistance_right hn k (by omega)
  have hdR : ∀ u : Vertex m n,
      gridDistance u R = (n - 1 - u.1.val) + (m - 1 - u.2.val) :=
    gridDistance_R hm hn
  have hde : ∀ u : Vertex m n, gridDistance u e = (n - 1 - u.1.val) + u.2.val := by
    intro u; rw [heQ, gridDistance_Q]
  have hdWe : gridDistance W e = k := by rw [hde W]; simp only [W, mkV]; omega
  have hdWf : gridDistance W f = dx + (dy - k) := by
    rw [gridDistance_comm, hdW f]; omega
  have hdRe : gridDistance R e = m - 1 := by rw [hde R]; simp only [R, cornerR, mkV]; omega
  have hdRf : gridDistance R f = dx + (m - 1 - dy) := by
    rw [gridDistance_comm, hdR f]; omega
  have hWnRE : ¬ RE e f W := by simp only [RE]; omega
  have hRRE : RE e f R := by simp only [RE]; omega
  have hRnRF : ¬ RF e f R := by simp only [RE, RF] at hRRE ⊢; omega
  have hR_inR : ∀ u : Vertex m n, InR e f R u ↔ u.2.val < k := by
    intro u
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    have hfR : gridDistance f R = dx + (m - 1 - dy) := by rw [gridDistance_comm, hdRf]
    constructor
    · intro hin
      have ha := (S4_inR_not_RF hRnRF hin).2.1
      have hlt : augmentedDistance e f u R < gridDistance u R := hin
      rw [ha, hde u, hdR u, hfR] at hlt; omega
    · intro hlt
      simp only [InR, augmentedDistance]
      have hsc : gridDistance u e + 1 + gridDistance f R < gridDistance u R := by
        rw [hde u, hdR u, hfR]; omega
      omega
  have hR_lt : ∀ u : Vertex m n, u.2.val < k →
      augmentedDistance e f u R = (n - 1 - u.1.val) + (m - 2 * k + u.2.val) := by
    intro u hu
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    have hfR : gridDistance f R = dx + (m - 1 - dy) := by rw [gridDistance_comm, hdRf]
    have ha := (S4_inR_not_RF hRnRF ((hR_inR u).mpr hu)).2.1
    rw [ha, hde u, hfR]; omega
  have hR_ge : ∀ u : Vertex m n, k ≤ u.2.val →
      augmentedDistance e f u R = (n - 1 - u.1.val) + (m - 1 - u.2.val) := by
    intro u hu
    have hnot : ¬ InR e f R u := by rw [hR_inR]; omega
    rw [not_inR_iff] at hnot
    rw [hnot, hdR u]
  have hsub : ∀ u v : Vertex m n,
      augmentedDistance e f u R = augmentedDistance e f v R →
      gridDistance u W = gridDistance v W → u = v := by
    intro u v hR' hW'
    have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
    rw [hdW u, hdW v] at hW'
    by_cases hu : u.2.val < k <;> by_cases hv : v.2.val < k
    · have ha1 := hR_lt u hu; have ha2 := hR_lt v hv; ext <;> omega
    · have ha1 := hR_lt u hu; have ha2 := hR_ge v (by omega); omega
    · have ha1 := hR_ge u (by omega); have ha2 := hR_lt v hv; omega
    · have ha1 := hR_ge u (by omega); have ha2 := hR_ge v (by omega); ext <;> omega
  intro u v hW hR
  by_cases huW : InR e f W u <;> by_cases hvW : InR e f W v
  · rcases hcase with hdx1 | hfS
    · have hle1 := (S4_inR_not_RE hWnRE huW).2.2
      have hle2 := (S4_inR_not_RE hWnRE hvW).2.2
      have hpos1 := (inR_iff_gain_pos e f W u).mp huW
      have hpos2 := (inR_iff_gain_pos e f W v).mp hvW
      have ha1 := aug_add_gain e f u W; have ha2 := aug_add_gain e f v W
      exact hsub u v hR (by omega)
    · have ha1 := (S4_inR_not_RE hWnRE huW).2.1
      have ha2 := (S4_inR_not_RE hWnRE hvW).2.1
      have huR : ¬ InR e f R u := fun h => S5_disjoint_inR hWnRE hRnRF ⟨huW, h⟩
      have hvR : ¬ InR e f R v := fun h => S5_disjoint_inR hWnRE hRnRF ⟨hvW, h⟩
      rw [not_inR_iff] at huR hvR
      have hdR' : gridDistance u R = gridDistance v R := huR.symm.trans (hR.trans hvR)
      have hdS : gridDistance u (cornerS hm hn) = gridDistance v (cornerS hm hn) := by
        rw [← hfS]; omega
      exact S10_RS hm hn hdR' hdS
  · by_cases hvR : InR e f R v
    · exact (S8_cross_region hWnRE hRnRF huW hvR hW hR).elim
    · have huR : ¬ InR e f R u := fun h => S5_disjoint_inR hWnRE hRnRF ⟨huW, h⟩
      have huy : k ≤ u.2.val := by have := (hR_inR u).not.mp huR; omega
      have hvy : k ≤ v.2.val := by have := (hR_inR v).not.mp hvR; omega
      rw [not_inR_iff] at hvW
      have ha1 := aug_add_gain e f u W
      have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
      have hdR1 := hR_ge u huy; have hdR2 := hR_ge v hvy
      have hdW1 := hdW u; have hdW2 := hdW v
      have hge : (Gain e f u W : ℤ) = 2 * ((v.1.val : ℤ) - (u.1.val : ℤ)) := by omega
      exact (odd_gain_not_twice h1.2.2.2 hodd huW _ hge).elim
  · by_cases huR : InR e f R u
    · exact (S8_cross_region hWnRE hRnRF hvW huR hW.symm hR.symm).elim
    · have hvR : ¬ InR e f R v := fun h => S5_disjoint_inR hWnRE hRnRF ⟨hvW, h⟩
      have huy : k ≤ u.2.val := by have := (hR_inR u).not.mp huR; omega
      have hvy : k ≤ v.2.val := by have := (hR_inR v).not.mp hvR; omega
      rw [not_inR_iff] at huW
      have ha2 := aug_add_gain e f v W
      have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
      have hdR1 := hR_ge u huy; have hdR2 := hR_ge v hvy
      have hdW1 := hdW u; have hdW2 := hdW v
      have hge : (Gain e f v W : ℤ) = 2 * ((u.1.val : ℤ) - (v.1.val : ℤ)) := by omega
      exact (odd_gain_not_twice h1.2.2.2 hodd hvW _ hge).elim
  · rw [not_inR_iff] at huW hvW
    exact hsub u v hR (by omega)

/-! ### Lemma U3_PQS: Size-3 via {P, Q, S} (gain' ≤ 0, i.e., dy - dx ≤ 1) -/

lemma U3_PQS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h1 : Stage1 e f) (hgp : (f.2.val - e.2.val) - (e.1.val - f.1.val) ≤ 1) :
    ∃ S : Finset (Vertex m n), S.card = 3 ∧ Resolves e f S := by
  set P := cornerP hm hn
  set Q := cornerQ hm hn
  set S := cornerS hm hn
  refine ⟨{P, Q, S}, card_triple (cornerP_ne_Q hm hn) (cornerP_ne_S hm hn) (cornerQ_ne_S hm hn),
    resolves_triple ?_⟩
  have hPN : IsNormal e f P := S11_normal_P hm hn h1 hgp
  have hQnRE : ¬ RE e f Q := S11_not_RE_Q hm hn h1
  have hSnRF : ¬ RF e f S := S11_not_RF_S hm hn h1
  intro u v hP hQ hS
  rw [S3_normal_dist hPN u, S3_normal_dist hPN v] at hP
  by_cases hQ' : ¬ InR e f Q u ∧ ¬ InR e f Q v
  · rcases hQ' with ⟨h1', h2'⟩; rw [not_inR_iff] at h1' h2'
    exact S10_PQ hm hn hP (h1'.symm.trans (hQ.trans h2'))
  · by_cases hS' : ¬ InR e f S u ∧ ¬ InR e f S v
    · rcases hS' with ⟨h1', h2'⟩; rw [not_inR_iff] at h1' h2'
      exact S10_PS hm hn hP (h1'.symm.trans (hS.trans h2'))
    · exfalso
      have hQ'' : InR e f Q u ∨ InR e f Q v := by
        by_contra h; push Not at h; exact hQ' h
      have hS'' : InR e f S u ∨ InR e f S v := by
        by_contra h; push Not at h; exact hS' h
      rcases hQ'' with huQ | hvQ <;> rcases hS'' with huS | hvS
      · exact S5_disjoint_inR hQnRE hSnRF ⟨huQ, huS⟩
      · exact S8_cross_region hQnRE hSnRF huQ hvS hQ hS
      · exact S8_cross_region hQnRE hSnRF hvQ huS hQ.symm hS.symm
      · exact S5_disjoint_inR hQnRE hSnRF ⟨hvQ, hvS⟩

/-! ### Lemma U3_odd: Size-3 via {(0, b), (n - 1, b), Q} (Odd gain', gain' ≥ 1) -/

lemma U3_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h1 : Stage1 e f) (hodd : (gridDistance e f - 1) % 2 = 1)
    (hgp : 2 ≤ (f.2.val - e.2.val) - (e.1.val - f.1.val)) :
    ∃ S : Finset (Vertex m n), S.card = 3 ∧ Resolves e f S := by
  have hgd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  set dx := e.1.val - f.1.val
  set dy := f.2.val - e.2.val
  have heven_diff : (dy - dx) % 2 = 0 := by
    have : dx + dy = gridDistance e f := hgd.symm
    have : dx ≤ dy := h1.2.2.1; omega
  set s := (dy - dx) / 2
  have hs1 : 1 ≤ s := by simp only [s]; omega
  have h2s : 2 * s = dy - dx := by simp only [s]; omega
  set b := e.2.val + dx + s
  have hb_pos : 1 ≤ b := by simp only [b]; omega
  have hb_lt_yf : b < f.2.val := by simp only [b, dx, dy] at *; rcases h1 with ⟨_, _, _, _⟩; omega
  have hb_lt_m : b < m := by omega
  set X : Vertex m n := mkV 0 b (by omega) hb_lt_m
  set Y : Vertex m n := mkV (n - 1) b (by omega) hb_lt_m
  set Q : Vertex m n := cornerQ hm hn
  have hXY : X ≠ Y := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [X, Y, mkV] at this; omega
  have hXQ : X ≠ Q := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [X, Q, cornerQ, mkV] at this; omega
  have hYQ : Y ≠ Q := by
    intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp [Y, Q, cornerQ, mkV] at this; omega
  refine ⟨{X, Y, Q}, card_triple hXY hXQ hYQ, resolves_triple ?_⟩
  have hdX : ∀ w : Vertex m n, gridDistance w X = w.1.val + ((w.2.val - b) + (b - w.2.val)) :=
    gridDistance_left hn b hb_lt_m
  have hdY : ∀ w : Vertex m n,
      gridDistance w Y = (n - 1 - w.1.val) + ((w.2.val - b) + (b - w.2.val)) :=
    gridDistance_right hn b hb_lt_m
  have hdQ : ∀ w : Vertex m n, gridDistance w Q = (n - 1 - w.1.val) + w.2.val :=
    gridDistance_Q hm hn
  have hYN : IsNormal e f Y := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm Y e, hdY e, gridDistance_comm Y f, hdY f]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hXnRF : ¬ RF e f X := by
    simp only [RF]
    rw [gridDistance_comm X e, hdX e, gridDistance_comm X f, hdX f]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hQnRE : ¬ RE e f Q := S11_not_RE_Q hm hn h1
  have hRF_lt_b : ∀ w : Vertex m n, RF e f w → w.2.val < b := by
    intro w hrf
    simp only [RF, gridDistance_eq] at hrf
    rcases h1 with ⟨_, _, _, _⟩; omega
  intro u v hX hY hQ
  rw [S3_normal_dist hYN u, S3_normal_dist hYN v] at hY
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  have hY' := hY
  rw [hdY u, hdY v] at hY'
  by_cases huX : InR e f X u <;> by_cases hvX : InR e f X v
  · have huy : u.2.val < b := hRF_lt_b u (S4_inR_not_RF hXnRF huX).1
    have hvy : v.2.val < b := hRF_lt_b v (S4_inR_not_RF hXnRF hvX).1
    have huQ : ¬ InR e f Q u := fun h => S5_disjoint_inR hQnRE hXnRF ⟨h, huX⟩
    have hvQ : ¬ InR e f Q v := fun h => S5_disjoint_inR hQnRE hXnRF ⟨h, hvX⟩
    rw [not_inR_iff] at huQ hvQ
    have hQ' : gridDistance u Q = gridDistance v Q := by omega
    rw [hdQ u, hdQ v] at hQ'
    ext <;> omega
  · exfalso
    rw [not_inR_iff] at hvX
    have ha := aug_add_gain e f u X
    have hdX1 := hdX u; have hdX2 := hdX v
    have hge : (Gain e f u X : ℤ) = 2 * ((u.1.val : ℤ) - (v.1.val : ℤ)) := by omega
    exact odd_gain_not_twice h1.2.2.2 hodd huX _ hge
  · exfalso
    rw [not_inR_iff] at huX
    have ha := aug_add_gain e f v X
    have hdX1 := hdX u; have hdX2 := hdX v
    have hge : (Gain e f v X : ℤ) = 2 * ((v.1.val : ℤ) - (u.1.val : ℤ)) := by omega
    exact odd_gain_not_twice h1.2.2.2 hodd hvX _ hge
  · rw [not_inR_iff] at huX hvX
    have hX' : gridDistance u X = gridDistance v X := by omega
    rw [hdX u, hdX v] at hX'
    have hxeq : u.1.val = v.1.val := by omega
    by_cases hyeq : u.2.val = v.2.val
    · ext <;> assumption
    · exfalso
      have hysum : u.2.val + v.2.val = 2 * b := by omega
      by_cases huQ : InR e f Q u <;> by_cases hvQ : InR e f Q v
      · have ha1 := (S4_inR_not_RE hQnRE huQ).2.1
        have ha2 := (S4_inR_not_RE hQnRE hvQ).2.1
        have hdf : gridDistance u f = gridDistance v f := by omega
        simp only [gridDistance_eq] at hdf
        omega
      · rw [not_inR_iff] at hvQ
        have ha := aug_add_gain e f u Q
        have hdQ1 := hdQ u; have hdQ2 := hdQ v
        have hge : (Gain e f u Q : ℤ) = 2 * ((u.2.val : ℤ) - (b : ℤ)) := by omega
        exact odd_gain_not_twice h1.2.2.2 hodd huQ _ hge
      · rw [not_inR_iff] at huQ
        have ha := aug_add_gain e f v Q
        have hdQ1 := hdQ u; have hdQ2 := hdQ v
        have hge : (Gain e f v Q : ℤ) = 2 * ((v.2.val : ℤ) - (b : ℤ)) := by omega
        exact odd_gain_not_twice h1.2.2.2 hodd hvQ _ hge
      · rw [not_inR_iff] at huQ hvQ
        have hQ' : gridDistance u Q = gridDistance v Q := by omega
        rw [hdQ u, hdQ v] at hQ'
        omega

/-! ### Lemma U3_dx0: Size-3 via 3 normal vertices (Even gain' ≥ 2, dx = 0) -/

lemma U3_dx0 {m n : ℕ} (_hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h1 : Stage1 e f) (hdx0 : e.1.val = f.1.val)
    (heven : (gridDistance e f - 1) % 2 = 0) (hdy : 3 ≤ f.2.val - e.2.val) :
    ∃ S : Finset (Vertex m n), S.card = 3 ∧ Resolves e f S := by
  have hgd := gridDistance_ef_stage1 h1
  have hf2 := f.2.isLt
  set t := (f.2.val - e.2.val - 1) / 2
  have ht1 : 1 ≤ t := by simp only [t]; omega
  have h2t : 2 * t + 1 = f.2.val - e.2.val := by simp only [t]; omega
  have hyt1 : e.2.val + t < m := by omega
  have hyt2 : e.2.val + t + 1 < m := by omega
  set W1 : Vertex m n := mkV 0 (e.2.val + t) (by omega) hyt1
  set W2 : Vertex m n := mkV (n - 1) (e.2.val + t) (by omega) hyt1
  set W3 : Vertex m n := mkV 0 (e.2.val + t + 1) (by omega) hyt2
  have h12 : W1 ≠ W2 := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [W1, W2, mkV] at this; omega
  have h13 : W1 ≠ W3 := by
    intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp [W1, W3, mkV] at this
  have h23 : W2 ≠ W3 := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [W2, W3, mkV] at this; omega
  refine ⟨{W1, W2, W3}, card_triple h12 h13 h23, resolves_triple ?_⟩
  have hd1 := gridDistance_left hn (e.2.val + t) hyt1
  have hd2 := gridDistance_right hn (e.2.val + t) hyt1
  have hd3 := gridDistance_left hn (e.2.val + t + 1) hyt2
  have hN1 : IsNormal e f W1 := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm W1 e, hd1 e, gridDistance_comm W1 f, hd1 f, hdx0]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hN2 : IsNormal e f W2 := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm W2 e, hd2 e, gridDistance_comm W2 f, hd2 f, hdx0]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hN3 : IsNormal e f W3 := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm W3 e, hd3 e, gridDistance_comm W3 f, hd3 f, hdx0]
    rcases h1 with ⟨_, _, _, _⟩; omega
  intro u v hW1 hW2 hW3
  rw [S3_normal_dist hN1 u, S3_normal_dist hN1 v, hd1 u, hd1 v] at hW1
  rw [S3_normal_dist hN2 u, S3_normal_dist hN2 v, hd2 u, hd2 v] at hW2
  rw [S3_normal_dist hN3 u, S3_normal_dist hN3 v, hd3 u, hd3 v] at hW3
  have hu1 := u.1.isLt; have hv1 := v.1.isLt
  ext <;> omega

/-! ### Lemma U3_even: Size-3 via {(0, b1), (n - 1, b1), (0, a1)} (Even gain' ≥ 2, 1 ≤ dx ≤ t + 1) -/

lemma U3_even {m n : ℕ} (_hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h1 : Stage1 e f) (heven : (gridDistance e f - 1) % 2 = 0)
    (hgp : 3 ≤ (f.2.val - e.2.val) - (e.1.val - f.1.val))
    (hdx1 : 1 ≤ e.1.val - f.1.val)
    (hdx2 : e.1.val - f.1.val ≤ ((f.2.val - e.2.val) - (e.1.val - f.1.val) - 1) / 2 + 1) :
    ∃ S : Finset (Vertex m n), S.card = 3 ∧ Resolves e f S := by
  have hgd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  set dx := e.1.val - f.1.val
  set dy := f.2.val - e.2.val
  have hodd_diff : (dy - dx) % 2 = 1 := by
    have : dx + dy = gridDistance e f := hgd.symm
    have : dx ≤ dy := h1.2.2.1; omega
  set t := (dy - dx - 1) / 2
  have ht1 : 1 ≤ t := by simp only [t]; omega
  have h2t : 2 * t + 1 = dy - dx := by simp only [t]; omega
  set a1 := e.2.val + t
  set b1 := e.2.val + t + dx
  have ha1_lt_b1 : a1 < b1 := by simp only [a1, b1, dx]; omega
  have hb1_lt_yf : b1 < f.2.val := by simp only [b1, dx, dy] at *; rcases h1 with ⟨_, _, _, _⟩; omega
  have ha1_lt_m : a1 < m := by omega
  have hb1_lt_m : b1 < m := by omega
  set X : Vertex m n := mkV 0 b1 (by omega) hb1_lt_m
  set Y : Vertex m n := mkV (n - 1) b1 (by omega) hb1_lt_m
  set Z : Vertex m n := mkV 0 a1 (by omega) ha1_lt_m
  have hXY : X ≠ Y := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [X, Y, mkV] at this; omega
  have hXZ : X ≠ Z := by
    intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp [X, Z, mkV] at this; omega
  have hYZ : Y ≠ Z := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [Y, Z, mkV] at this; omega
  refine ⟨{X, Y, Z}, card_triple hXY hXZ hYZ, resolves_triple ?_⟩
  have hdX := gridDistance_left hn b1 hb1_lt_m
  have hdY := gridDistance_right hn b1 hb1_lt_m
  have hdZ := gridDistance_left hn a1 ha1_lt_m
  have hdXe : gridDistance X e = e.1.val + (t + dx) := by
    rw [gridDistance_comm, hdX e]; omega
  have hdXf : gridDistance X f = f.1.val + (t + 1) := by
    rw [gridDistance_comm, hdX f]; rcases h1 with ⟨_, _, _, _⟩; omega
  have hYN : IsNormal e f Y := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm Y e, hdY e, gridDistance_comm Y f, hdY f]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hZN : IsNormal e f Z := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm Z e, hdZ e, gridDistance_comm Z f, hdZ f]
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hXnRF : ¬ RF e f X := by
    simp only [RF]; omega
  have hGainX : ∀ w : Vertex m n, InR e f X w → Gain e f w X ≤ 2 * dx - 2 := by
    intro w hw
    have hle := (S4_inR_not_RF hXnRF hw).2.2
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hX_lt_a1 : ∀ w : Vertex m n, InR e f X w → w.2.val < a1 := by
    intro w hw
    have ha := (S4_inR_not_RF hXnRF hw).2.1
    have hlt : augmentedDistance e f w X < gridDistance w X := hw
    rw [ha, gridDistance_comm f X, hdXf, hdX w, gridDistance_eq w e] at hlt
    rcases h1 with ⟨_, _, _, _⟩; omega
  have hcross : ∀ a b : Vertex m n, InR e f X a → ¬ InR e f X b →
      augmentedDistance e f a X = augmentedDistance e f b X →
      gridDistance a Y = gridDistance b Y →
      gridDistance a Z = gridDistance b Z → False := by
    intro a b ha hb hX' hY' hZ'
    have hay : a.2.val < a1 := hX_lt_a1 a ha
    have hga := hGainX a ha
    have haug := aug_add_gain e f a X
    rw [not_inR_iff] at hb
    have ha1' := a.1.isLt; have hb1' := b.1.isLt
    rw [hdX a] at haug
    rw [hdX b] at hb
    rw [hdY a, hdY b] at hY'
    rw [hdZ a, hdZ b] at hZ'
    by_cases hby1 : b.2.val < a1
    · have hab : a = b := by ext <;> omega
      subst hab; exact (not_inR_iff e f X a).mpr (by rw [hdX a]; exact hb) ha
    · by_cases hby2 : b.2.val < b1
      · omega
      · omega
  intro u v hX hY hZ
  rw [S3_normal_dist hYN u, S3_normal_dist hYN v] at hY
  rw [S3_normal_dist hZN u, S3_normal_dist hZN v] at hZ
  have hu1 := u.1.isLt; have hv1 := v.1.isLt
  by_cases huX : InR e f X u <;> by_cases hvX : InR e f X v
  · have huy := hX_lt_a1 u huX; have hvy := hX_lt_a1 v hvX
    rw [hdY u, hdY v] at hY; rw [hdZ u, hdZ v] at hZ
    ext <;> omega
  · exact (hcross u v huX hvX hX hY hZ).elim
  · exact (hcross v u hvX huX hX.symm hY.symm hZ.symm).elim
  · rw [not_inR_iff] at huX hvX
    have hX' : gridDistance u X = gridDistance v X := by omega
    rw [hdX u, hdX v] at hX'; rw [hdY u, hdY v] at hY; rw [hdZ u, hdZ v] at hZ
    ext <;> omega

/-! ### Lemma U3_corn: Size-3 via {(0, dy - t), (n - 1, dy - t), S} (Even gain' ≥ 2, e = Q) -/

lemma U3_corn {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n}
    (h2 : Stage2 hm hn e f) (heven : (gridDistance e f - 1) % 2 = 0)
    (hgp : 3 ≤ (f.2.val - e.2.val) - (e.1.val - f.1.val)) :
    ∃ S : Finset (Vertex m n), S.card = 3 ∧ Resolves e f S := by
  have heQ : e = cornerQ hm hn := h2.2
  have h1 : Stage1 e f := h2.1
  have hgd := gridDistance_ef_stage1 h1
  have he1v : e.1.val = n - 1 := by rw [heQ]; rfl
  have he2v : e.2.val = 0 := by rw [heQ]; rfl
  have hf1lt := f.1.isLt; have hf2lt := f.2.isLt
  set dx := e.1.val - f.1.val
  set dy := f.2.val - e.2.val
  have hodd_diff : (dy - dx) % 2 = 1 := by
    have : dx + dy = gridDistance e f := hgd.symm
    have : dx ≤ dy := h1.2.2.1; omega
  set t := (dy - dx - 1) / 2
  have ht1 : 1 ≤ t := by simp only [t]; omega
  have h2t : 2 * t + 1 = dy - dx := by simp only [t]; omega
  set b0 := dy - t
  have hb0_eq : b0 = dx + t + 1 := by simp only [b0]; omega
  have hb0_lt_dy : b0 < f.2.val := by simp only [b0, dy, he2v]; omega
  have hb0_lt_m1 : b0 < m - 1 := by omega
  have hb0_lt_m : b0 < m := by omega
  set X' : Vertex m n := mkV 0 b0 (by omega) hb0_lt_m
  set Y' : Vertex m n := mkV (n - 1) b0 (by omega) hb0_lt_m
  set S : Vertex m n := cornerS hm hn
  have hXY : X' ≠ Y' := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [X', Y', mkV] at this; omega
  have hXS : X' ≠ S := by
    intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp [X', S, cornerS, mkV] at this; omega
  have hYS : Y' ≠ S := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [Y', S, cornerS, mkV] at this; omega
  refine ⟨{X', Y', S}, card_triple hXY hXS hYS, resolves_triple ?_⟩
  have hdX' := gridDistance_left hn b0 hb0_lt_m
  have hdY' := gridDistance_right hn b0 hb0_lt_m
  have hdS := gridDistance_S hm hn
  have hde : ∀ u : Vertex m n, gridDistance u e = (n - 1 - u.1.val) + u.2.val := by
    intro u; rw [heQ, gridDistance_Q]
  have hdfX' : gridDistance f X' = f.1.val + t := by
    rw [hdX' f]; simp only [b0, dy, he2v]; omega
  have hdfS : gridDistance f S = f.1.val + (m - 1 - f.2.val) := hdS f
  have hYN : IsNormal e f Y' := by
    simp only [IsNormal, RE, RF]
    rw [gridDistance_comm Y' e, hdY' e, gridDistance_comm Y' f, hdY' f, he1v, he2v]
    omega
  have hXnRF : ¬ RF e f X' := by
    simp only [RF]
    rw [gridDistance_comm X' e, hdX' e, gridDistance_comm X' f, hdfX', he1v, he2v]
    omega
  have hSnRF : ¬ RF e f S := S11_not_RF_S hm hn h1
  have hRF_lt_b0 : ∀ w : Vertex m n, RF e f w → w.2.val < b0 := by
    intro w hrf
    have hw1 := w.1.isLt
    simp only [RF] at hrf
    rw [hde w, gridDistance_eq w f] at hrf
    omega
  have hX_sub_S : ∀ w : Vertex m n, InR e f X' w → InR e f S w := by
    intro w hw
    have hwy : w.2.val < b0 := hRF_lt_b0 w (S4_inR_not_RF hXnRF hw).1
    have ha := (S4_inR_not_RF hXnRF hw).2.1
    have hlt : augmentedDistance e f w X' < gridDistance w X' := hw
    rw [ha, hde w, hdfX', hdX' w] at hlt
    have hw2 := w.2.isLt
    simp only [InR, augmentedDistance]
    have hsc : gridDistance w e + 1 + gridDistance f S < gridDistance w S := by
      rw [hde w, hdfS, hdS w]; omega
    omega
  have hYe_res : ∀ a b : Vertex m n, a.2.val < b0 → b.2.val < b0 →
      gridDistance a Y' = gridDistance b Y' →
      gridDistance a e = gridDistance b e → a = b := by
    intro a b ha hb hY' he'
    have ha1 := a.1.isLt; have hb1 := b.1.isLt
    rw [hdY' a, hdY' b] at hY'; rw [hde a, hde b] at he'
    ext <;> omega
  have hcross : ∀ a b : Vertex m n, InR e f X' a → ¬ InR e f X' b →
      augmentedDistance e f a X' = augmentedDistance e f b X' →
      gridDistance a Y' = gridDistance b Y' →
      augmentedDistance e f a S = augmentedDistance e f b S → False := by
    intro a b ha hb hX' hY' hS'
    have hay : a.2.val < b0 := hRF_lt_b0 a (S4_inR_not_RF hXnRF ha).1
    have haS : InR e f S a := hX_sub_S a ha
    have haX_eq := (S4_inR_not_RF hXnRF ha).2.1
    have haS_eq := (S4_inR_not_RF hSnRF haS).2.1
    have hb_eq : augmentedDistance e f b X' = gridDistance b X' := (not_inR_iff e f X' b).mp hb
    have ha1 := a.1.isLt; have ha2 := a.2.isLt; have hb1 := b.1.isLt; have hb2 := b.2.isLt
    by_cases hby : b.2.val < b0
    · by_cases hbS : InR e f S b
      · have hbS_eq := (S4_inR_not_RF hSnRF hbS).2.1
        have hab : a = b := hYe_res a b hay hby hY' (by omega)
        subst hab; exact hb ha
      · have hbS_eq : augmentedDistance e f b S = gridDistance b S := (not_inR_iff e f S b).mp hbS
        rw [hde a, hdfX'] at haX_eq
        rw [hde a, hdfS] at haS_eq
        rw [hdX' b] at hb_eq
        rw [hdS b] at hbS_eq
        omega
    · have hbS : ¬ InR e f S b := fun h => hby (hRF_lt_b0 b (S4_inR_not_RF hSnRF h).1)
      have hbS_eq : augmentedDistance e f b S = gridDistance b S := (not_inR_iff e f S b).mp hbS
      rw [hde a, hdfX'] at haX_eq
      rw [hde a, hdfS] at haS_eq
      rw [hdX' b] at hb_eq
      rw [hdS b] at hbS_eq
      rw [hdY' a, hdY' b] at hY'
      omega
  intro u v hX hY hS
  rw [S3_normal_dist hYN u, S3_normal_dist hYN v] at hY
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  by_cases huX : InR e f X' u <;> by_cases hvX : InR e f X' v
  · have huy := hRF_lt_b0 u (S4_inR_not_RF hXnRF huX).1
    have hvy := hRF_lt_b0 v (S4_inR_not_RF hXnRF hvX).1
    have ha1 := (S4_inR_not_RF hXnRF huX).2.1
    have ha2 := (S4_inR_not_RF hXnRF hvX).2.1
    exact hYe_res u v huy hvy hY (by omega)
  · exact (hcross u v huX hvX hX hY hS).elim
  · exact (hcross v u hvX huX hX.symm hY.symm hS.symm).elim
  · rw [not_inR_iff] at huX hvX
    have hX' : gridDistance u X' = gridDistance v X' := by omega
    rw [hdX' u, hdX' v] at hX'; rw [hdY' u, hdY' v] at hY
    have hxeq : u.1.val = v.1.val := by omega
    by_cases hyeq : u.2.val = v.2.val
    · ext <;> assumption
    · exfalso
      have hysum : u.2.val + v.2.val = 2 * b0 := by omega
      have hnot_both : ∀ a b : Vertex m n, a.1.val = b.1.val → a.2.val < b0 → b0 < b.2.val →
          a.2.val + b.2.val = 2 * b0 →
          augmentedDistance e f a S = augmentedDistance e f b S → False := by
        intro a b habx hay hby haby habS
        have hbS : ¬ InR e f S b := fun h => by
          have := hRF_lt_b0 b (S4_inR_not_RF hSnRF h).1; omega
        have hbS_eq : augmentedDistance e f b S = gridDistance b S := (not_inR_iff e f S b).mp hbS
        have ha1 := a.1.isLt; have ha2 := a.2.isLt; have hb2 := b.2.isLt
        by_cases haS : InR e f S a
        · have haS_eq := (S4_inR_not_RF hSnRF haS).2.1
          rw [hde a, hdfS] at haS_eq
          rw [hdS b] at hbS_eq
          omega
        · have haS_eq : augmentedDistance e f a S = gridDistance a S := (not_inR_iff e f S a).mp haS
          rw [hdS a] at haS_eq; rw [hdS b] at hbS_eq
          omega
      rcases lt_or_gt_of_ne hyeq with hlt | hgt
      · exact hnot_both u v hxeq (by omega) (by omega) hysum hS
      · exact hnot_both v u hxeq.symm (by omega) (by omega) (by omega) hS.symm

/-! ### Master Upper-Bound Theorem -/

/-- Under Stage1, evaluate the branches of predictedDimension and dispatch to the 8 lemmas. -/
private lemma upper_bound_stage1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (h1 : Stage1 e f) :
    ∃ S : Finset (Vertex m n), S.card = predictedDimension e f ∧ Resolves e f S := by
  have hx := xGap_stage1 h1
  have hy := yGap_stage1 h1
  have hgd := gridDistance_ef_stage1 h1
  have hle : e.1.val - f.1.val ≤ f.2.val - e.2.val := h1.2.2.1
  have hd2 : 2 ≤ gridDistance e f := h1.2.2.2
  set dx : ℕ := e.1.val - f.1.val
  set dy : ℕ := f.2.val - e.2.val
  have hdx_le_dy : dx ≤ dy := hle
  have hpred_eq : predictedDimension e f =
      if ¬ IsCorner e ∧ ¬ IsCorner f ∧ 0 < ((dy : ℤ) - (dx : ℤ) - 1) ∧
          Even ((dy : ℤ) - (dx : ℤ) - 1) ∧
          ((dy : ℤ) - (dx : ℤ) - 1) / 2 + 2 ≤ (dx : ℤ) then 4
      else if ((dx : ℤ) + (dy : ℤ) - 1) = 1 ∨
          (Odd ((dx : ℤ) + (dy : ℤ) - 1) ∧
            (((((dy : ℤ) - (dx : ℤ) - 1) ≤ 1 ∨
              (3 ≤ ((dy : ℤ) - (dx : ℤ) - 1) ∧
                ((dx : ℤ) + (dy : ℤ) - 1) - ((dy : ℤ) - (dx : ℤ) - 1) ≤ 2)) ∧
              (IsCorner e ∨ IsCorner f)) ∨
              (IsCorner e ∧ IsCorner f))) then 2
      else 3 := by
    simp only [predictedDimension, hx, hy]
    have habs : |((dy : ℤ) - (dx : ℤ))| = (dy : ℤ) - (dx : ℤ) := abs_of_nonneg (by omega)
    have hmin : min (dx : ℤ) (dy : ℤ) = (dx : ℤ) := min_eq_left (by omega)
    simp only [dx, dy, habs, hmin]
  rw [hpred_eq]
  split_ifs with h4 h2
  · exact U4 hm hn h1
  · rcases h2 with hgain1 | ⟨hoddZ, hcond⟩
    · have hd2' : gridDistance e f = 2 := by omega
      exact U2_PS hm hn h1 (by omega) (by omega) (Or.inl hd2')
    · have hoddN : (gridDistance e f - 1) % 2 = 1 := by
        rcases hoddZ with ⟨r, hr⟩; omega
      have hcor : IsCorner e ∨ IsCorner f := by tauto
      obtain ⟨φ, e', f', hst2, hxg', hyg', hcf', _, hres'⟩ := exists_stage2 hm hn h1 hcor
      have hx' := xGap_stage1 hst2.1
      have hy' := yGap_stage1 hst2.1
      have hgd' := gridDistance_ef_stage1 hst2.1
      have hdx' : e'.1.val - f'.1.val = dx := by omega
      have hdy' : f'.2.val - e'.2.val = dy := by omega
      have hodd' : (gridDistance e' f' - 1) % 2 = 1 := by omega
      by_cases hgp1 : dy - dx ≤ 2
      · obtain ⟨S', hcard', hS'⟩ := U2_PS hm hn hst2.1 hodd' (by omega) (Or.inr hst2.2)
        exact ⟨S'.map φ.symm.toEmbedding, by rw [Finset.card_map, hcard'], (hres' S').mp hS'⟩
      · have hgp4 : 4 ≤ (f'.2.val - e'.2.val) - (e'.1.val - f'.1.val) := by omega
        have hcase' : e'.1.val - f'.1.val ≤ 1 ∨ f' = cornerS hm hn := by
          rcases hcond with ⟨hle1 | ⟨_, h2dx⟩, _⟩ | hboth
          · omega
          · left; omega
          · have hcf2 : IsCorner f' := hcf'.mpr hboth
            rcases (stage2_isCorner_f_iff hst2).mp hcf2 with hS | hR
            · exact Or.inr hS
            · left
              have hfeq := hst2.2
              rw [hR, hfeq]; simp [cornerQ, cornerR, mkV]
        obtain ⟨S', hcard', hS'⟩ := U2_WR hm hn hst2 hodd' hgp4 hcase'
        exact ⟨S'.map φ.symm.toEmbedding, by rw [Finset.card_map, hcard'], (hres' S').mp hS'⟩
  · by_cases hgp0 : dy - dx ≤ 1
    · exact U3_PQS hm hn h1 hgp0
    · by_cases hpar : (gridDistance e f - 1) % 2 = 1
      · exact U3_odd hm hn h1 hpar (by omega)
      · have hevenN : (gridDistance e f - 1) % 2 = 0 := by omega
        have hodd_diff : (dy - dx) % 2 = 1 := by omega
        have hgp3 : 3 ≤ dy - dx := by omega
        by_cases hdx0 : dx = 0
        · exact U3_dx0 hm hn h1 (by rcases h1 with ⟨_, _, _, _⟩; omega) hevenN (by omega)
        · by_cases hdx_sm : dx ≤ (dy - dx - 1) / 2 + 1
          · exact U3_even hm hn h1 hevenN hgp3 (by omega) hdx_sm
          · have hcor : IsCorner e ∨ IsCorner f := by
              by_contra hnc
              push Not at hnc
              apply h4
              refine ⟨hnc.1, hnc.2, by omega, ?_, by omega⟩
              refine ⟨((dy - dx - 1) / 2 : ℕ), by omega⟩
            obtain ⟨φ, e', f', hst2, hxg', hyg', _, _, hres'⟩ := exists_stage2 hm hn h1 hcor
            have hx' := xGap_stage1 hst2.1
            have hy' := yGap_stage1 hst2.1
            have hgd' := gridDistance_ef_stage1 hst2.1
            obtain ⟨S', hcard', hS'⟩ := U3_corn hm hn hst2 (by omega) (by omega)
            exact ⟨S'.map φ.symm.toEmbedding, by rw [Finset.card_map, hcard'], (hres' S').mp hS'⟩

theorem upper_bound_main (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (hef : 2 ≤ gridDistance e f) :
    ∃ S : Finset (Vertex m n), S.card = predictedDimension e f ∧ Resolves e f S :=
  reduce_stage1_exists (fun hm' hn' e' f' hst => upper_bound_stage1 hm' hn' e' f' hst) hm hn e f hef

end GridMD


-- === LowerBound3.lean ===

namespace GridMD.LB3

open OMA.S_arxiv_2010_11023 GridMD
open scoped Classical

/-! ### Section 1: Basic pair-resolution, neighbor, parity, and pigeonhole lemmas -/

def delta {m n : ℕ} (e f w : Vertex m n) : ℤ :=
  (gridDistance w f : ℤ) - (gridDistance w e : ℤ)

lemma resolves_pair_symm {m n : ℕ} {e f X Y : Vertex m n}
    (hR : Resolves e f {X, Y}) : Resolves e f {Y, X} := by
  rwa [Finset.pair_comm]

lemma not_resolves_of_pair {m n : ℕ} {e f X Y u v : Vertex m n}
    (hR : Resolves e f {X, Y}) (huv : u ≠ v)
    (hX : augmentedDistance e f u X = augmentedDistance e f v X)
    (hY : augmentedDistance e f u Y = augmentedDistance e f v Y) : False := by
  obtain ⟨w, hw, hne⟩ := hR u v huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact hne hX
  · exact hne hY

lemma aug_eq_one_of_grid_eq_one {m n : ℕ} {e f u v : Vertex m n}
    (h : gridDistance u v = 1) : augmentedDistance e f u v = 1 := by
  have hle := augmentedDistance_le_gridDistance e f u v
  have hne : u ≠ v := by
    intro heq; subst heq; rw [gridDistance_self] at h; omega
  have hne0 : augmentedDistance e f u v ≠ 0 :=
    fun h0 => hne ((augmentedDistance_eq_zero e f u v).mp h0)
  omega

lemma aug_ef_eq_one {m n : ℕ} {e f : Vertex m n}
    (hef : 1 ≤ gridDistance e f) : augmentedDistance e f e f = 1 := by
  have hne : e ≠ f := by
    intro heq; subst heq; rw [gridDistance_self] at hef; omega
  have hne0 : augmentedDistance e f e f ≠ 0 :=
    fun h0 => hne ((augmentedDistance_eq_zero e f e f).mp h0)
  have hle : augmentedDistance e f e f ≤ 1 := by
    simp only [augmentedDistance, gridDistance_self]
    omega
  omega

lemma aug_dist_diff_le_one {m n : ℕ} {e f u v w : Vertex m n}
    (h : augmentedDistance e f u v = 1) :
    augmentedDistance e f w u ≤ augmentedDistance e f w v + 1 ∧
    augmentedDistance e f w v ≤ augmentedDistance e f w u + 1 := by
  have hcase : gridDistance u v = 1 ∨
      (u = e ∧ v = f) ∨ (u = f ∧ v = e) := by
    have h' : min (gridDistance u v)
        (min (gridDistance u e + 1 + gridDistance f v)
          (gridDistance u f + 1 + gridDistance e v)) = 1 := h
    by_cases h1 : gridDistance u v = 1
    · exact Or.inl h1
    · by_cases h2 : gridDistance u e + 1 + gridDistance f v = 1
      · right; left
        have hze : gridDistance u e = 0 := by omega
        have hzf : gridDistance f v = 0 := by omega
        exact ⟨(gridDistance_eq_zero u e).mp hze, ((gridDistance_eq_zero f v).mp hzf).symm⟩
      · right; right
        have h3 : gridDistance u f + 1 + gridDistance e v = 1 := by omega
        have hzf : gridDistance u f = 0 := by omega
        have hze : gridDistance e v = 0 := by omega
        exact ⟨(gridDistance_eq_zero u f).mp hzf, ((gridDistance_eq_zero e v).mp hze).symm⟩
  rcases hcase with hgd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have t1 := gridDistance_triangle w u v
    have t2 := gridDistance_triangle w v u
    have t3 := gridDistance_triangle f u v
    have t4 := gridDistance_triangle f v u
    have t5 := gridDistance_triangle e u v
    have t6 := gridDistance_triangle e v u
    have c1 := gridDistance_comm u v
    simp only [augmentedDistance]
    omega
  · have t1 := gridDistance_triangle w u v
    have t2 := gridDistance_triangle w v u
    have c1 := gridDistance_comm u v
    simp only [augmentedDistance, gridDistance_self]
    omega
  · have t1 := gridDistance_triangle w v u
    have t2 := gridDistance_triangle w u v
    have c1 := gridDistance_comm v u
    simp only [augmentedDistance, gridDistance_self]
    omega

lemma grid_nbr_dist_cases {m n : ℕ} {u v w : Vertex m n}
    (h : gridDistance u v = 1) :
    gridDistance w v + 1 = gridDistance w u ∨
    gridDistance w v = gridDistance w u + 1 := by
  simp only [gridDistance_eq] at h ⊢
  omega

lemma aug_bipartite_parity {m n : ℕ} {e f u v : Vertex m n}
    (hodd : (gridDistance e f : ℤ) % 2 = 1) :
    ((augmentedDistance e f u v : ℤ) -
      ((u.1.val : ℤ) + (u.2.val : ℤ) - (v.1.val : ℤ) - (v.2.val : ℤ))) % 2 = 0 := by
  have puv := gridDistance_parity u v
  have pue := gridDistance_parity u e
  have pfv := gridDistance_parity f v
  have puf := gridDistance_parity u f
  have pev := gridDistance_parity e v
  have pef := gridDistance_parity e f
  have hcase : augmentedDistance e f u v = gridDistance u v ∨
      augmentedDistance e f u v = gridDistance u e + 1 + gridDistance f v ∨
      augmentedDistance e f u v = gridDistance u f + 1 + gridDistance e v := by
    simp only [augmentedDistance]; omega
  rcases hcase with h | h | h <;> (rw [h]; push_cast; omega)

lemma aug_bipartite_nbr_cases {m n : ℕ} {e f u v w : Vertex m n}
    (hodd : (gridDistance e f : ℤ) % 2 = 1)
    (h1 : augmentedDistance e f u v = 1) :
    augmentedDistance e f w v + 1 = augmentedDistance e f w u ∨
    augmentedDistance e f w v = augmentedDistance e f w u + 1 := by
  have ⟨hd1, hd2⟩ := aug_dist_diff_le_one (w := w) h1
  have p1 := aug_bipartite_parity (u := u) (v := v) hodd
  have p2 := aug_bipartite_parity (u := w) (v := u) hodd
  have p3 := aug_bipartite_parity (u := w) (v := v) hodd
  rw [h1] at p1
  omega

lemma pigeon3_kill {m n : ℕ} {e f X Y v1 v2 v3 : Vertex m n} {a b : ℕ}
    (hR : Resolves e f {X, Y})
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hx12 : augmentedDistance e f v1 X = augmentedDistance e f v2 X)
    (hx13 : augmentedDistance e f v1 X = augmentedDistance e f v3 X)
    (hy1 : augmentedDistance e f v1 Y = a ∨ augmentedDistance e f v1 Y = b)
    (hy2 : augmentedDistance e f v2 Y = a ∨ augmentedDistance e f v2 Y = b)
    (hy3 : augmentedDistance e f v3 Y = a ∨ augmentedDistance e f v3 Y = b) : False := by
  have hx23 : augmentedDistance e f v2 X = augmentedDistance e f v3 X := hx12.symm.trans hx13
  rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> rcases hy3 with h3 | h3
  · exact not_resolves_of_pair hR h12 hx12 (h1.trans h2.symm)
  · exact not_resolves_of_pair hR h12 hx12 (h1.trans h2.symm)
  · exact not_resolves_of_pair hR h13 hx13 (h1.trans h3.symm)
  · exact not_resolves_of_pair hR h23 hx23 (h2.trans h3.symm)
  · exact not_resolves_of_pair hR h23 hx23 (h2.trans h3.symm)
  · exact not_resolves_of_pair hR h13 hx13 (h1.trans h3.symm)
  · exact not_resolves_of_pair hR h12 hx12 (h1.trans h2.symm)
  · exact not_resolves_of_pair hR h12 hx12 (h1.trans h2.symm)

lemma pigeon4_kill {m n : ℕ} {e f X Y v1 v2 v3 v4 : Vertex m n} {a b c : ℕ}
    (hR : Resolves e f {X, Y})
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hx12 : augmentedDistance e f v1 X = augmentedDistance e f v2 X)
    (hx13 : augmentedDistance e f v1 X = augmentedDistance e f v3 X)
    (hx14 : augmentedDistance e f v1 X = augmentedDistance e f v4 X)
    (hy1 : augmentedDistance e f v1 Y = a ∨ augmentedDistance e f v1 Y = b ∨ augmentedDistance e f v1 Y = c)
    (hy2 : augmentedDistance e f v2 Y = a ∨ augmentedDistance e f v2 Y = b ∨ augmentedDistance e f v2 Y = c)
    (hy3 : augmentedDistance e f v3 Y = a ∨ augmentedDistance e f v3 Y = b ∨ augmentedDistance e f v3 Y = c)
    (hy4 : augmentedDistance e f v4 Y = a ∨ augmentedDistance e f v4 Y = b ∨ augmentedDistance e f v4 Y = c) :
    False := by
  have hx23 : augmentedDistance e f v2 X = augmentedDistance e f v3 X := hx12.symm.trans hx13
  have hx24 : augmentedDistance e f v2 X = augmentedDistance e f v4 X := hx12.symm.trans hx14
  have hx34 : augmentedDistance e f v3 X = augmentedDistance e f v4 X := hx13.symm.trans hx14
  by_cases d12 : augmentedDistance e f v1 Y = augmentedDistance e f v2 Y
  · exact not_resolves_of_pair hR h12 hx12 d12
  by_cases d13 : augmentedDistance e f v1 Y = augmentedDistance e f v3 Y
  · exact not_resolves_of_pair hR h13 hx13 d13
  by_cases d14 : augmentedDistance e f v1 Y = augmentedDistance e f v4 Y
  · exact not_resolves_of_pair hR h14 hx14 d14
  by_cases d23 : augmentedDistance e f v2 Y = augmentedDistance e f v3 Y
  · exact not_resolves_of_pair hR h23 hx23 d23
  by_cases d24 : augmentedDistance e f v2 Y = augmentedDistance e f v4 Y
  · exact not_resolves_of_pair hR h24 hx24 d24
  by_cases d34 : augmentedDistance e f v3 Y = augmentedDistance e f v4 Y
  · exact not_resolves_of_pair hR h34 hx34 d34
  omega

lemma exists_three_grid_nbrs {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Vertex m n) (hnc : ¬ IsCorner v) :
    ∃ v1 v2 v3 : Vertex m n,
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      gridDistance v v1 = 1 ∧ gridDistance v v2 = 1 ∧ gridDistance v v3 = 1 := by
  have hxlt := v.1.isLt
  have hylt := v.2.isLt
  by_cases hx : 0 < v.1.val ∧ v.1.val + 1 < n
  · let v1 : Vertex m n := mkV (v.1.val - 1) v.2.val (by omega) hylt
    let v2 : Vertex m n := mkV (v.1.val + 1) v.2.val (by omega) hylt
    by_cases hy0 : v.2.val = 0
    · let v3 : Vertex m n := mkV v.1.val (v.2.val + 1) hxlt (by omega)
      refine ⟨v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v2, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v3, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v3, mkV] at this; omega
      · simp only [gridDistance_eq, v1, mkV]; omega
      · simp only [gridDistance_eq, v2, mkV]; omega
      · simp only [gridDistance_eq, v3, mkV]; omega
    · let v3 : Vertex m n := mkV v.1.val (v.2.val - 1) hxlt (by omega)
      refine ⟨v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v2, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v3, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v3, mkV] at this; omega
      · simp only [gridDistance_eq, v1, mkV]; omega
      · simp only [gridDistance_eq, v2, mkV]; omega
      · simp only [gridDistance_eq, v3, mkV]; omega
  · have hxb : v.1.val = 0 ∨ v.1.val + 1 = n := by omega
    have hy : 0 < v.2.val ∧ v.2.val + 1 < m := by
      by_contra hny
      have hyb : v.2.val = 0 ∨ v.2.val + 1 = m := by omega
      exact hnc ⟨hxb, hyb⟩
    let v1 : Vertex m n := mkV v.1.val (v.2.val - 1) hxlt (by omega)
    let v2 : Vertex m n := mkV v.1.val (v.2.val + 1) hxlt (by omega)
    rcases hxb with hx0 | hxn
    · let v3 : Vertex m n := mkV 1 v.2.val (by omega) hylt
      refine ⟨v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [v1, v2, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v3, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v3, mkV] at this; omega
      · simp only [gridDistance_eq, v1, mkV]; omega
      · simp only [gridDistance_eq, v2, mkV]; omega
      · simp only [gridDistance_eq, v3, mkV, hx0]; omega
    · let v3 : Vertex m n := mkV (n - 2) v.2.val (by omega) hylt
      refine ⟨v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [v1, v2, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v3, mkV] at this; omega
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v3, mkV] at this; omega
      · simp only [gridDistance_eq, v1, mkV]; omega
      · simp only [gridDistance_eq, v2, mkV]; omega
      · simp only [gridDistance_eq, v3, mkV]; omega

lemma exists_two_grid_nbrs {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Vertex m n) :
    ∃ v1 v2 : Vertex m n, v1 ≠ v2 ∧ gridDistance v v1 = 1 ∧ gridDistance v v2 = 1 := by
  have hxlt := v.1.isLt
  have hylt := v.2.isLt
  let ux : ℕ := if v.1.val = 0 then 1 else v.1.val - 1
  let vy : ℕ := if v.2.val = 0 then 1 else v.2.val - 1
  have hux : ux < n := by simp only [ux]; split_ifs <;> omega
  have hvy : vy < m := by simp only [vy]; split_ifs <;> omega
  refine ⟨mkV ux v.2.val hux hylt, mkV v.1.val vy hxlt hvy, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
    simp only [mkV, ux] at this; split_ifs at this <;> omega
  · simp only [gridDistance_eq, mkV, ux]; split_ifs <;> omega
  · simp only [gridDistance_eq, mkV, vy]; split_ifs <;> omega

/-- Universal 3-neighbor killer lemma: works for BOTH even and odd gain, interior or boundary non-corner! -/
lemma three_grid_nbrs_killer_f {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (hef : 3 ≤ gridDistance e f)
    (hnc : ¬ IsCorner f) (hd : 3 ≤ delta e f X) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  obtain ⟨v1, v2, v3, h12, h13, h23, hv1, hv2, hv3⟩ := exists_three_grid_nbrs hm hn f hnc
  have hvalX : ∀ v : Vertex m n, gridDistance f v = 1 →
      augmentedDistance e f v X = gridDistance X e + 2 := by
    intro v hv
    rw [augmentedDistance_comm]
    have t1 := gridDistance_triangle X v f
    have c1 := gridDistance_comm v f
    have c2 := gridDistance_comm f v
    simp only [delta] at hd
    simp only [augmentedDistance]
    omega
  have hvalY : ∀ v : Vertex m n, gridDistance f v = 1 →
      augmentedDistance e f v Y = min (gridDistance Y f - 1) (gridDistance Y e + 2) ∨
      augmentedDistance e f v Y = min (gridDistance Y f + 1) (gridDistance Y e + 2) := by
    intro v hv
    rw [augmentedDistance_comm]
    have t1 := gridDistance_triangle e v f
    have t2 := gridDistance_triangle Y f v
    have c1 := gridDistance_comm v f
    have c2 := gridDistance_comm v e
    have hcases := grid_nbr_dist_cases (w := Y) hv
    have haug : augmentedDistance e f Y v = min (gridDistance Y v) (gridDistance Y e + 2) := by
      simp only [augmentedDistance]; omega
    rw [haug]
    rcases hcases with hlt | hgt
    · left; congr 1; omega
    · right; congr 1
  exact pigeon3_kill hR h12 h13 h23
    ((hvalX v1 hv1).trans (hvalX v2 hv2).symm)
    ((hvalX v1 hv1).trans (hvalX v3 hv3).symm)
    (hvalY v1 hv1) (hvalY v2 hv2) (hvalY v3 hv3)

lemma three_grid_nbrs_killer_e {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (hef : 3 ≤ gridDistance e f)
    (hnc : ¬ IsCorner e) (hd : delta e f X ≤ -3) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hR' : Resolves f e {X, Y} := (resolves_swap_ef e f _).mpr hR
  have hef' : 3 ≤ gridDistance f e := by rw [gridDistance_comm]; exact hef
  have hd' : 3 ≤ delta f e X := by simp only [delta] at hd ⊢; omega
  exact three_grid_nbrs_killer_f hm hn hef' hnc hd' hR'

/-- Universal Degree-4 Killer: no interior vertex can belong to a size-2 resolving set. -/
lemma interior_kill {m n : ℕ} {e f X Y : Vertex m n}
    (hx0 : 0 < X.1.val) (hxn : X.1.val + 1 < n)
    (hy0 : 0 < X.2.val) (hym : X.2.val + 1 < m) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  let v1 : Vertex m n := mkV (X.1.val - 1) X.2.val (by omega) X.2.isLt
  let v2 : Vertex m n := mkV (X.1.val + 1) X.2.val (by omega) X.2.isLt
  let v3 : Vertex m n := mkV X.1.val (X.2.val - 1) X.1.isLt (by omega)
  let v4 : Vertex m n := mkV X.1.val (X.2.val + 1) X.1.isLt (by omega)
  have hg1 : gridDistance X v1 = 1 := by simp only [gridDistance_eq, v1, mkV]; omega
  have hg2 : gridDistance X v2 = 1 := by simp only [gridDistance_eq, v2, mkV]; omega
  have hg3 : gridDistance X v3 = 1 := by simp only [gridDistance_eq, v3, mkV]; omega
  have hg4 : gridDistance X v4 = 1 := by simp only [gridDistance_eq, v4, mkV]; omega
  have ha1 : augmentedDistance e f v1 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg1
  have ha2 : augmentedDistance e f v2 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg2
  have ha3 : augmentedDistance e f v3 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg3
  have ha4 : augmentedDistance e f v4 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg4
  have hY3 : ∀ v : Vertex m n, augmentedDistance e f v X = 1 →
      augmentedDistance e f v Y = augmentedDistance e f Y X - 1 ∨
      augmentedDistance e f v Y = augmentedDistance e f Y X ∨
      augmentedDistance e f v Y = augmentedDistance e f Y X + 1 := by
    intro v hv
    rw [augmentedDistance_comm] at hv ⊢
    have ⟨h1, h2⟩ := aug_dist_diff_le_one (w := Y) hv
    omega
  refine pigeon4_kill hR ?_ ?_ ?_ ?_ ?_ ?_
    (ha1.trans ha2.symm) (ha1.trans ha3.symm) (ha1.trans ha4.symm)
    (hY3 v1 ha1) (hY3 v2 ha2) (hY3 v3 ha3) (hY3 v4 ha4)
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v2, mkV] at this; omega
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v3, mkV] at this; omega
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v1, v4, mkV] at this; omega
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v3, mkV] at this; omega
  · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [v2, v4, mkV] at this; omega
  · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [v3, v4, mkV] at this; omega

/-- Bipartite degree-3 killer: when gridDistance e f is odd, no non-corner vertex belongs to {X, Y}. -/
lemma bip_noncorner_kill {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (hodd : (gridDistance e f : ℤ) % 2 = 1)
    (hnc : ¬ IsCorner X) : ¬ Resolves e f {X, Y} := by
  intro hR
  obtain ⟨v1, v2, v3, h12, h13, h23, hg1, hg2, hg3⟩ := exists_three_grid_nbrs hm hn X hnc
  have ha1 : augmentedDistance e f v1 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg1
  have ha2 : augmentedDistance e f v2 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg2
  have ha3 : augmentedDistance e f v3 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg3
  have hY2 : ∀ v : Vertex m n, augmentedDistance e f v X = 1 →
      augmentedDistance e f v Y = augmentedDistance e f Y X - 1 ∨
      augmentedDistance e f v Y = augmentedDistance e f Y X + 1 := by
    intro v hv
    rw [augmentedDistance_comm] at hv ⊢
    rcases aug_bipartite_nbr_cases (w := Y) hodd hv with h1 | h2
    · left; omega
    · right; exact h2
  exact pigeon3_kill hR h12 h13 h23
    (ha1.trans ha2.symm) (ha1.trans ha3.symm)
    (hY2 v1 ha1) (hY2 v2 ha2) (hY2 v3 ha3)

/-- Bipartite endpoint killer: when gridDistance e f >= 3 is odd, neither e nor f belongs to {X, Y}. -/
lemma bip_endpoint_kill {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f Y : Vertex m n} (hef : 3 ≤ gridDistance e f)
    (hodd : (gridDistance e f : ℤ) % 2 = 1) : ¬ Resolves e f {e, Y} := by
  intro hR
  obtain ⟨v1, v2, h12, hg1, hg2⟩ := exists_two_grid_nbrs hm hn e
  have h1f : v1 ≠ f := by intro h; subst h; omega
  have h2f : v2 ≠ f := by intro h; subst h; omega
  have ha1 : augmentedDistance e f v1 e = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg1
  have ha2 : augmentedDistance e f v2 e = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg2
  have haf : augmentedDistance e f f e = 1 := by rw [augmentedDistance_comm]; exact aug_ef_eq_one (by omega)
  have hY2 : ∀ v : Vertex m n, augmentedDistance e f v e = 1 →
      augmentedDistance e f v Y = augmentedDistance e f Y e - 1 ∨
      augmentedDistance e f v Y = augmentedDistance e f Y e + 1 := by
    intro v hv
    rw [augmentedDistance_comm] at hv ⊢
    rcases aug_bipartite_nbr_cases (w := Y) hodd hv with h1 | h2
    · left; omega
    · right; exact h2
  exact pigeon3_kill hR h12 h1f h2f
    (ha1.trans ha2.symm) (ha1.trans haf.symm)
    (hY2 v1 ha1) (hY2 v2 ha2) (hY2 f haf)

/-- Pure-grid 3-neighbor killer: if X is non-corner and all grid neighbors of X have pure grid distance to Y. -/
lemma pure_grid_3nbrs_kill {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (hnc : ¬ IsCorner X)
    (hgrid : ∀ v : Vertex m n, gridDistance X v = 1 → augmentedDistance e f v Y = gridDistance v Y) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  obtain ⟨v1, v2, v3, h12, h13, h23, hg1, hg2, hg3⟩ := exists_three_grid_nbrs hm hn X hnc
  have ha1 : augmentedDistance e f v1 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg1
  have ha2 : augmentedDistance e f v2 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg2
  have ha3 : augmentedDistance e f v3 X = 1 := by rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one hg3
  have hY2 : ∀ v : Vertex m n, gridDistance X v = 1 →
      augmentedDistance e f v Y = gridDistance Y X - 1 ∨
      augmentedDistance e f v Y = gridDistance Y X + 1 := by
    intro v hv
    rw [hgrid v hv, gridDistance_comm]
    rcases grid_nbr_dist_cases (w := Y) hv with h1 | h2
    · left; omega
    · right; exact h2
  exact pigeon3_kill hR h12 h13 h23
    (ha1.trans ha2.symm) (ha1.trans ha3.symm)
    (hY2 v1 hg1) (hY2 v2 hg2) (hY2 v3 hg3)

/-! ### Section 2: Exact delta characterizations, pure-grid strip, and 180-deg rotation -/

lemma delta_parity {m n : ℕ} (e f w : Vertex m n) :
    (delta e f w - (gridDistance e f : ℤ)) % 2 = 0 := by
  have p1 := gridDistance_parity w f
  have p2 := gridDistance_parity w e
  have p3 := gridDistance_parity e f
  simp only [delta]
  omega

lemma same_side_ge {m n : ℕ} {e f w v : Vertex m n}
    (hw : -1 ≤ delta e f w) (hv : -1 ≤ delta e f v) :
    augmentedDistance e f v w = gridDistance v w := by
  have t1 := gridDistance_triangle v e w
  have c1 := gridDistance_comm v e
  have c2 := gridDistance_comm w e
  have c3 := gridDistance_comm w f
  have c4 := gridDistance_comm v f
  simp only [delta] at hw hv
  simp only [augmentedDistance]
  omega

lemma same_side_le {m n : ℕ} {e f w v : Vertex m n}
    (hw : delta e f w ≤ 1) (hv : delta e f v ≤ 1) :
    augmentedDistance e f v w = gridDistance v w := by
  have t1 := gridDistance_triangle v f w
  have c1 := gridDistance_comm v f
  have c2 := gridDistance_comm w f
  have c3 := gridDistance_comm w e
  have c4 := gridDistance_comm v e
  simp only [delta] at hw hv
  simp only [augmentedDistance]
  omega

lemma normal_aug_eq {m n : ℕ} {e f w : Vertex m n}
    (hw1 : -1 ≤ delta e f w) (hw2 : delta e f w ≤ 1) (v : Vertex m n) :
    augmentedDistance e f v w = gridDistance v w := by
  by_cases hv : -1 ≤ delta e f v
  · exact same_side_ge hw1 hv
  · exact same_side_le hw2 (by omega)

lemma delta_pos_lt_fy {m n : ℕ} {e f w : Vertex m n}
    (h1 : Stage1 e f) (hd : 0 < delta e f w) : w.2.val < f.2.val := by
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq] at hd
  omega

lemma delta_neg_gt_ey {m n : ℕ} {e f w : Vertex m n}
    (h1 : Stage1 e f) (hd : delta e f w < 0) : e.2.val < w.2.val := by
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq] at hd
  omega

lemma aug_of_delta_two {m n : ℕ} {e f w v : Vertex m n}
    (h1 : Stage1 e f) (hd : delta e f w = 2) :
    augmentedDistance e f v w =
      if f.2.val ≤ v.2.val ∧
        ((w.1.val ≤ f.1.val ∧ f.1.val ≤ v.1.val) ∨ (v.1.val ≤ f.1.val ∧ f.1.val ≤ w.1.val))
      then gridDistance v w - 1
      else gridDistance v w := by
  have hwy : w.2.val < f.2.val := delta_pos_lt_fy h1 (by omega)
  have t1 := gridDistance_triangle v e w
  have c1 := gridDistance_comm w e
  have c2 := gridDistance_comm w f
  have c3 := gridDistance_comm v e
  have c4 := gridDistance_comm v f
  have hterm2 : gridDistance v w ≤ gridDistance v e + 1 + gridDistance f w := by
    simp only [delta] at hd; omega
  have hterm3 : gridDistance v f + 1 + gridDistance e w = gridDistance v f + gridDistance w f - 1 := by
    simp only [delta] at hd; omega
  have haug : augmentedDistance e f v w = min (gridDistance v w) (gridDistance v f + gridDistance w f - 1) := by
    simp only [augmentedDistance]; omega
  rw [haug]
  simp only [gridDistance_eq]
  split_ifs <;> omega

lemma aug_of_delta_neg_two {m n : ℕ} {e f w v : Vertex m n}
    (h1 : Stage1 e f) (hd : delta e f w = -2) :
    augmentedDistance e f v w =
      if v.2.val ≤ e.2.val ∧
        ((w.1.val ≤ e.1.val ∧ e.1.val ≤ v.1.val) ∨ (v.1.val ≤ e.1.val ∧ e.1.val ≤ w.1.val))
      then gridDistance v w - 1
      else gridDistance v w := by
  have hwy : e.2.val < w.2.val := delta_neg_gt_ey h1 (by omega)
  have t1 := gridDistance_triangle v f w
  have c1 := gridDistance_comm w e
  have c2 := gridDistance_comm w f
  have c3 := gridDistance_comm v e
  have c4 := gridDistance_comm v f
  have hterm3 : gridDistance v w ≤ gridDistance v f + 1 + gridDistance e w := by
    simp only [delta] at hd; omega
  have hterm2 : gridDistance v e + 1 + gridDistance f w = gridDistance v e + gridDistance w e - 1 := by
    simp only [delta] at hd; omega
  have haug : augmentedDistance e f v w = min (gridDistance v w) (gridDistance v e + gridDistance w e - 1) := by
    simp only [augmentedDistance]; omega
  rw [haug]
  simp only [gridDistance_eq]
  split_ifs <;> omega

lemma aug_eq_grid_of_delta_two_lt {m n : ℕ} {e f w v : Vertex m n}
    (h1 : Stage1 e f) (hd : delta e f w = 2) (hv : v.2.val < f.2.val) :
    augmentedDistance e f v w = gridDistance v w := by
  rw [aug_of_delta_two h1 hd]
  split_ifs with h
  · omega
  · rfl

lemma aug_eq_grid_of_delta_neg_two_gt {m n : ℕ} {e f w v : Vertex m n}
    (h1 : Stage1 e f) (hd : delta e f w = -2) (hv : e.2.val < v.2.val) :
    augmentedDistance e f v w = gridDistance v w := by
  rw [aug_of_delta_neg_two h1 hd]
  split_ifs with h
  · omega
  · rfl

lemma aug_eq_grid_of_strip {m n : ℕ} {e f w v : Vertex m n}
    (h1 : Stage1 e f) (hd1 : -2 ≤ delta e f w) (hd2 : delta e f w ≤ 2)
    (hv1 : e.2.val < v.2.val) (hv2 : v.2.val < f.2.val) :
    augmentedDistance e f v w = gridDistance v w := by
  by_cases h2 : delta e f w = 2
  · exact aug_eq_grid_of_delta_two_lt h1 h2 hv2
  · by_cases hm2 : delta e f w = -2
    · exact aug_eq_grid_of_delta_neg_two_gt h1 hm2 hv1
    · exact normal_aug_eq (by omega) (by omega) v

lemma delta_left {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hx : w.1.val = 0) :
    delta e f w = (((w.2.val - f.2.val) + (f.2.val - w.2.val) : ℕ) : ℤ) -
                  (((w.2.val - e.2.val) + (e.2.val - w.2.val) : ℕ) : ℤ) -
                  ((e.1.val - f.1.val : ℕ) : ℤ) := by
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, hx]; omega

lemma delta_right {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hx : w.1.val + 1 = n) :
    delta e f w = (((w.2.val - f.2.val) + (f.2.val - w.2.val) : ℕ) : ℤ) -
                  (((w.2.val - e.2.val) + (e.2.val - w.2.val) : ℕ) : ℤ) +
                  ((e.1.val - f.1.val : ℕ) : ℤ) := by
  have he1 := e.1.isLt; have hf1 := f.1.isLt
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq]; omega

lemma delta_top {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hy : w.2.val = 0) :
    delta e f w = (((w.1.val - f.1.val) + (f.1.val - w.1.val) : ℕ) : ℤ) -
                  (((w.1.val - e.1.val) + (e.1.val - w.1.val) : ℕ) : ℤ) +
                  ((f.2.val - e.2.val : ℕ) : ℤ) := by
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, hy]; omega

lemma delta_bot {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hy : w.2.val + 1 = m) :
    delta e f w = (((w.1.val - f.1.val) + (f.1.val - w.1.val) : ℕ) : ℤ) -
                  (((w.1.val - e.1.val) + (e.1.val - w.1.val) : ℕ) : ℤ) -
                  ((f.2.val - e.2.val : ℕ) : ℤ) := by
  have he2 := e.2.isLt; have hf2 := f.2.isLt
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq]; omega

lemma delta_top_ge {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hy : w.2.val = 0) :
    ((f.2.val - e.2.val : ℕ) : ℤ) - ((e.1.val - f.1.val : ℕ) : ℤ) ≤ delta e f w := by
  have hdt := delta_top h1 hy
  rcases h1 with ⟨_, _, _, _⟩; omega

lemma delta_bot_le {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hy : w.2.val + 1 = m) :
    delta e f w ≤ ((e.1.val - f.1.val : ℕ) : ℤ) - ((f.2.val - e.2.val : ℕ) : ℤ) := by
  have hdb := delta_bot h1 hy
  rcases h1 with ⟨_, _, _, _⟩; omega

lemma delta_left_le {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hx : w.1.val = 0) :
    delta e f w ≤ ((f.2.val - e.2.val : ℕ) : ℤ) - ((e.1.val - f.1.val : ℕ) : ℤ) := by
  have hdl := delta_left h1 hx
  rcases h1 with ⟨_, _, _, _⟩; omega

lemma delta_right_ge {m n : ℕ} {e f w : Vertex m n} (h1 : Stage1 e f) (hx : w.1.val + 1 = n) :
    ((e.1.val - f.1.val : ℕ) : ℤ) - ((f.2.val - e.2.val : ℕ) : ℤ) ≤ delta e f w := by
  have hdr := delta_right h1 hx
  rcases h1 with ⟨_, _, _, _⟩; omega

/-- 180-degree rotation symmetry preserving Stage1 (with e and f swapped) and negating delta. -/
def rot180 {m n : ℕ} : Vertex m n ≃ Vertex m n := flipX.trans flipY

lemma rot180_dist {m n : ℕ} (u v : Vertex m n) :
    gridDistance (rot180 u) (rot180 v) = gridDistance u v := by
  simp only [rot180, Equiv.trans_apply, gridDistance_flipY, gridDistance_flipX]

lemma rot180_isCorner {m n : ℕ} (v : Vertex m n) :
    IsCorner (rot180 v) ↔ IsCorner v := by
  simp only [rot180, Equiv.trans_apply, isCorner_flipY, isCorner_flipX]

lemma rot180_stage1 {m n : ℕ} {e f : Vertex m n} (h1 : Stage1 e f) :
    Stage1 (rot180 f) (rot180 e) := by
  rcases h1 with ⟨hy, hx, hxy, hd⟩
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rot180, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
  · simp only [rot180, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
  · simp only [rot180, Equiv.trans_apply, flipX, flipY, Equiv.coe_fn_mk]; omega
  · rw [rot180_dist, gridDistance_comm]; exact hd

lemma rot180_delta {m n : ℕ} (e f w : Vertex m n) :
    delta (rot180 f) (rot180 e) (rot180 w) = - delta e f w := by
  simp only [delta, rot180_dist]; omega

lemma rot180_resolves_pair {m n : ℕ} {e f X Y : Vertex m n}
    (hR : Resolves e f {X, Y}) : Resolves (rot180 f) (rot180 e) {rot180 X, rot180 Y} := by
  rw [resolves_swap_ef, resolves_equiv rot180 rot180_dist e f]
  have hmap : ({rot180 X, rot180 Y} : Finset (Vertex m n)).map rot180.symm.toEmbedding = {X, Y} := by
    ext v; simp
  rwa [hmap]

/-! ### Section 3: Unmodified Grid Lemma (for two normal vertices) -/

lemma grid_normal_not_resolves {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n}
    (hX : ∀ v, augmentedDistance e f v X = gridDistance v X)
    (hY : ∀ v, augmentedDistance e f v Y = gridDistance v Y)
    (hnoQ : X ≠ cornerQ hm hn ∧ Y ≠ cornerQ hm hn)
    (hnoS : X ≠ cornerS hm hn ∧ Y ≠ cornerS hm hn) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have killG : ∀ (u v : Vertex m n), u ≠ v →
      gridDistance u X = gridDistance v X →
      gridDistance u Y = gridDistance v Y → False := by
    intro u v huv hx hy
    exact not_resolves_of_pair hR huv (by rw [hX, hX, hx]) (by rw [hY, hY, hy])
  have hx1 := X.1.isLt; have hy1 := X.2.isLt
  have hx2 := Y.1.isLt; have hy2 := Y.2.isLt
  -- Corner pair C_P = ((1, 0), (0, 1))
  have hCP : (X.1.val = 0 ∨ X.2.val = 0) ∧ ¬ (X.1.val = 0 ∧ X.2.val = 0) ∨
      (Y.1.val = 0 ∨ Y.2.val = 0) ∧ ¬ (Y.1.val = 0 ∧ Y.2.val = 0) := by
    by_contra h
    apply killG (mkV 1 0 (by omega) (by omega)) (mkV 0 1 (by omega) (by omega))
    · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp [mkV] at this
    · simp only [gridDistance_eq, mkV]; omega
    · simp only [gridDistance_eq, mkV]; omega
  -- Corner pair C_Q = ((n-2, 0), (n-1, 1))
  have hCQ : (X.1.val + 1 = n ∨ X.2.val = 0) ∧ ¬ (X.1.val + 1 = n ∧ X.2.val = 0) ∨
      (Y.1.val + 1 = n ∨ Y.2.val = 0) ∧ ¬ (Y.1.val + 1 = n ∧ Y.2.val = 0) := by
    by_contra h
    apply killG (mkV (n - 2) 0 (by omega) (by omega)) (mkV (n - 1) 1 (by omega) (by omega))
    · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp [mkV] at this; omega
    · simp only [gridDistance_eq, mkV]; omega
    · simp only [gridDistance_eq, mkV]; omega
  -- Corner pair C_S = ((0, m-2), (1, m-1))
  have hCS : (X.1.val = 0 ∨ X.2.val + 1 = m) ∧ ¬ (X.1.val = 0 ∧ X.2.val + 1 = m) ∨
      (Y.1.val = 0 ∨ Y.2.val + 1 = m) ∧ ¬ (Y.1.val = 0 ∧ Y.2.val + 1 = m) := by
    by_contra h
    apply killG (mkV 0 (m - 2) (by omega) (by omega)) (mkV 1 (m - 1) (by omega) (by omega))
    · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp [mkV] at this
    · simp only [gridDistance_eq, mkV]; omega
    · simp only [gridDistance_eq, mkV]; omega
  -- Corner pair C_R = ((n-2, m-1), (n-1, m-2))
  have hCR : (X.1.val + 1 = n ∨ X.2.val + 1 = m) ∧ ¬ (X.1.val + 1 = n ∧ X.2.val + 1 = m) ∨
      (Y.1.val + 1 = n ∨ Y.2.val + 1 = m) ∧ ¬ (Y.1.val + 1 = n ∧ Y.2.val + 1 = m) := by
    by_contra h
    apply killG (mkV (n - 2) (m - 1) (by omega) (by omega)) (mkV (n - 1) (m - 2) (by omega) (by omega))
    · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp [mkV] at this; omega
    · simp only [gridDistance_eq, mkV]; omega
    · simp only [gridDistance_eq, mkV]; omega
  -- Neither X nor Y is Q or S:
  have hXQ : ¬ (X.1.val + 1 = n ∧ X.2.val = 0) := by
    rintro ⟨h1, h2⟩; apply hnoQ.1; ext <;> simp [cornerQ, mkV, h2]; omega
  have hYQ : ¬ (Y.1.val + 1 = n ∧ Y.2.val = 0) := by
    rintro ⟨h1, h2⟩; apply hnoQ.2; ext <;> simp [cornerQ, mkV, h2]; omega
  have hXS : ¬ (X.1.val = 0 ∧ X.2.val + 1 = m) := by
    rintro ⟨h1, h2⟩; apply hnoS.1; ext <;> simp [cornerS, mkV, h1]; omega
  have hYS : ¬ (Y.1.val = 0 ∧ Y.2.val + 1 = m) := by
    rintro ⟨h1, h2⟩; apply hnoS.2; ext <;> simp [cornerS, mkV, h1]; omega
  have hcases : (X.1.val = 0 ∧ Y.1.val + 1 = n) ∨ (Y.1.val = 0 ∧ X.1.val + 1 = n) ∨
      (X.2.val = 0 ∧ Y.2.val + 1 = m) ∨ (Y.2.val = 0 ∧ X.2.val + 1 = m) := by
    clear killG hR hX hY hnoQ hnoS
    rcases hCP with ⟨h1 | h1, h1'⟩ | ⟨h1 | h1, h1'⟩ <;>
    rcases hCQ with ⟨h2 | h2, h2'⟩ | ⟨h2 | h2, h2'⟩ <;>
    rcases hCS with ⟨h3 | h3, h3'⟩ | ⟨h3 | h3, h3'⟩ <;>
    rcases hCR with ⟨h4 | h4, h4'⟩ | ⟨h4 | h4, h4'⟩ <;>
    omega
  -- Therefore X and Y lie on opposite boundaries!
  have hLR : ∀ (A B : Vertex m n), A.1.val = 0 → B.1.val + 1 = n →
      ¬ (A.2.val = 0 ∧ B.2.val = 0) → ¬ (A.2.val + 1 = m ∧ B.2.val + 1 = m) →
      (∀ v, augmentedDistance e f v A = gridDistance v A) →
      (∀ v, augmentedDistance e f v B = gridDistance v B) →
      Resolves e f {A, B} → False := by
    intro A B hAx hBx hnt hnb hAg hBg hRAB
    have hAy := A.2.isLt; have hBy := B.2.isLt
    by_cases hlt : A.2.val < B.2.val
    · refine not_resolves_of_pair hRAB (u := mkV 0 (A.2.val + 1) (by omega) (by omega))
        (v := mkV 1 A.2.val (by omega) hAy) ?_ ?_ ?_
      · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp only [mkV] at this; omega
      · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
      · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
    · by_cases hgt : B.2.val < A.2.val
      · refine not_resolves_of_pair hRAB (u := mkV 0 (A.2.val - 1) (by omega) (by omega))
          (v := mkV 1 A.2.val (by omega) hAy) ?_ ?_ ?_
        · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp only [mkV] at this; omega
        · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
        · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
      · refine not_resolves_of_pair hRAB (u := mkV 0 (A.2.val - 1) (by omega) (by omega))
          (v := mkV 0 (A.2.val + 1) (by omega) (by omega)) ?_ ?_ ?_
        · intro heq; have := congrArg (fun p : Vertex m n => p.2.val) heq; simp only [mkV] at this; omega
        · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
        · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
  have hTB : ∀ (A B : Vertex m n), A.2.val = 0 → B.2.val + 1 = m →
      ¬ (A.1.val = 0 ∧ B.1.val = 0) → ¬ (A.1.val + 1 = n ∧ B.1.val + 1 = n) →
      (∀ v, augmentedDistance e f v A = gridDistance v A) →
      (∀ v, augmentedDistance e f v B = gridDistance v B) →
      Resolves e f {A, B} → False := by
    intro A B hAy hBy hnl hnr hAg hBg hRAB
    have hAx := A.1.isLt; have hBx := B.1.isLt
    by_cases hlt : A.1.val < B.1.val
    · refine not_resolves_of_pair hRAB (u := mkV (A.1.val + 1) 0 (by omega) (by omega))
        (v := mkV A.1.val 1 hAx (by omega)) ?_ ?_ ?_
      · intro heq; have := congrArg (fun p : Vertex m n => p.2.val) heq; simp only [mkV] at this; omega
      · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
      · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
    · by_cases hgt : B.1.val < A.1.val
      · refine not_resolves_of_pair hRAB (u := mkV (A.1.val - 1) 0 (by omega) (by omega))
          (v := mkV A.1.val 1 hAx (by omega)) ?_ ?_ ?_
        · intro heq; have := congrArg (fun p : Vertex m n => p.2.val) heq; simp only [mkV] at this; omega
        · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
        · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
      · refine not_resolves_of_pair hRAB (u := mkV (A.1.val - 1) 0 (by omega) (by omega))
          (v := mkV (A.1.val + 1) 0 (by omega) (by omega)) ?_ ?_ ?_
        · intro heq; have := congrArg (fun p : Vertex m n => p.1.val) heq; simp only [mkV] at this; omega
        · rw [hAg, hAg]; simp only [gridDistance_eq, mkV]; omega
        · rw [hBg, hBg]; simp only [gridDistance_eq, mkV]; omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hLR X Y h1 h2 (by omega) (by omega) hX hY hR
  · exact hLR Y X h1 h2 (by omega) (by omega) hY hX (resolves_pair_symm hR)
  · exact hTB X Y h1 h2 (by omega) (by omega) hX hY hR
  · exact hTB Y X h1 h2 (by omega) (by omega) hY hX (resolves_pair_symm hR)

/-! ### Section 4: Branch E (Even gain, i.e., Odd (gridDistance e f), 3 <= gridDistance e f) -/

lemma delta_cornerP {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n} (h1 : Stage1 e f) :
    delta e f (cornerP hm hn) = ((f.2.val - e.2.val : ℕ) : ℤ) - ((e.1.val - f.1.val : ℕ) : ℤ) := by
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, cornerP, mkV]; omega

lemma delta_cornerQ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n} (h1 : Stage1 e f) :
    delta e f (cornerQ hm hn) = (gridDistance e f : ℤ) := by
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, cornerQ, mkV] at hd ⊢; omega

lemma delta_cornerS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n} (h1 : Stage1 e f) :
    delta e f (cornerS hm hn) = -(gridDistance e f : ℤ) := by
  have hd := gridDistance_ef_stage1 h1
  have he2 := e.2.isLt; have hf2 := f.2.isLt
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, cornerS, mkV] at hd ⊢; omega

lemma delta_cornerR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {e f : Vertex m n} (h1 : Stage1 e f) :
    delta e f (cornerR hm hn) = ((e.1.val - f.1.val : ℕ) : ℤ) - ((f.2.val - e.2.val : ℕ) : ℤ) := by
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  rcases h1 with ⟨_, _, _, _⟩
  simp only [delta, gridDistance_eq, cornerR, mkV]; omega

/-- Helper for Branch E: kills {P, Q} and {Q, R} under Stage1 with Odd (gridDistance e f) >= 3. -/
lemma branch_even_Q_partner {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f Y : Vertex m n} (h1 : Stage1 e f) (hef : 3 ≤ gridDistance e f)
    (hodd : (gridDistance e f : ℤ) % 2 = 1)
    (hY : Y = cornerP hm hn ∨ Y = cornerR hm hn)
    (heQ : e ≠ cornerQ hm hn) (hfQ : f ≠ cornerQ hm hn)
    (heY : e ≠ Y) (hfY : f ≠ Y) :
    ¬ Resolves e f {cornerQ hm hn, Y} := by
  intro hR
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hylt := y_lt_y_stage1 h1
  have hdy2 : 2 ≤ f.2.val - e.2.val := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hm3 : 3 ≤ m := by omega
  have hdQ : 3 ≤ delta e f (cornerQ hm hn) := by rw [delta_cornerQ hm hn h1]; omega
  -- By universal 3-neighbor killer on f, f must be a corner (S or R).
  have hcf : IsCorner f := by
    by_contra hnc; exact three_grid_nbrs_killer_f hm hn hef hnc hdQ hR
  have hfSR : f = cornerS hm hn ∨ f = cornerR hm hn := by
    have hfy : f.2.val = m - 1 := by rcases hcf.2 with h0 | h1'; omega; omega
    rcases hcf.1 with hx0 | hxn
    · left; ext <;> simp [cornerS, mkV, hx0, hfy]
    · right; ext <;> simp [cornerR, mkV, hfy]; omega
  rcases hfSR with rfl | rfl
  · -- f = S = (0, m-1)
    have hgdS : gridDistance e (cornerS hm hn) = e.1.val + (m - 1 - e.2.val) := by
      rw [hd]; simp only [cornerS, mkV]; omega
    have hgap_odd : (((m - 1 - e.2.val : ℕ) : ℤ) - ((e.1.val : ℕ) : ℤ)) % 2 = 1 := by
      rw [hgdS] at hodd; omega
    have hgap_le : e.1.val ≤ m - 1 - e.2.val := by
      rcases h1 with ⟨_, _, hxy, _⟩; simp only [cornerS, mkV] at hxy; omega
    have hsum3 : 3 ≤ e.1.val + (m - 1 - e.2.val) := by omega
    by_cases hgap1 : m - 1 - e.2.val - e.1.val = 1
    · -- dy - dx = 1: witness (S, (e.x, e.y + 1)) kills both {Q, P} and {Q, R}!
      let u : Vertex m n := cornerS hm hn
      let v : Vertex m n := mkV e.1.val (e.2.val + 1) he1 (by omega)
      have huv : u ≠ v := by
        intro h; have := congrArg (fun p : Vertex m n => p.2.val) h
        simp only [u, v, cornerS, mkV] at this; omega
      have hQ : augmentedDistance e (cornerS hm hn) u (cornerQ hm hn) =
          augmentedDistance e (cornerS hm hn) v (cornerQ hm hn) := by
        have d1 : gridDistance u (cornerQ hm hn) = n - 1 + (m - 1) := by
          simp only [gridDistance_eq, u, cornerS, cornerQ, mkV]; omega
        have d2 : gridDistance u e = e.1.val + (m - 1 - e.2.val) := by
          simp only [gridDistance_eq, u, cornerS, mkV]; omega
        have d3 : gridDistance (cornerS hm hn) (cornerQ hm hn) = n - 1 + (m - 1) := d1
        have d4 : gridDistance u (cornerS hm hn) = 0 := gridDistance_self _
        have d5 : gridDistance e (cornerQ hm hn) = n - 1 - e.1.val + e.2.val := by
          simp only [gridDistance_eq, cornerQ, mkV]; omega
        have d6 : gridDistance v (cornerQ hm hn) = n - 1 - e.1.val + (e.2.val + 1) := by
          simp only [gridDistance_eq, v, cornerQ, mkV]; omega
        have d7 : gridDistance v e = 1 := by simp only [gridDistance_eq, v, mkV]; omega
        have d8 : gridDistance v (cornerS hm hn) = e.1.val + (m - 1 - (e.2.val + 1)) := by
          simp only [gridDistance_eq, v, cornerS, mkV]; omega
        simp only [augmentedDistance, d1, d2, d4, d5, d6, d7, d8]; omega
      have hYv : augmentedDistance e (cornerS hm hn) u Y =
          augmentedDistance e (cornerS hm hn) v Y := by
        rcases hY with rfl | rfl
        · have hPn : ∀ w, augmentedDistance e (cornerS hm hn) w (cornerP hm hn) =
              gridDistance w (cornerP hm hn) :=
            normal_aug_eq (by rw [delta_cornerP hm hn h1]; simp only [cornerS, mkV]; omega)
              (by rw [delta_cornerP hm hn h1]; simp only [cornerS, mkV]; omega)
          rw [hPn u, hPn v]; simp only [gridDistance_eq, u, v, cornerS, cornerP, mkV]; omega
        · have hRn : ∀ w, augmentedDistance e (cornerS hm hn) w (cornerR hm hn) =
              gridDistance w (cornerR hm hn) :=
            normal_aug_eq (by rw [delta_cornerR hm hn h1]; simp only [cornerS, mkV]; omega)
              (by rw [delta_cornerR hm hn h1]; simp only [cornerS, mkV]; omega)
          rw [hRn u, hRn v]; simp only [gridDistance_eq, u, v, cornerS, cornerR, mkV]; omega
      exact not_resolves_of_pair hR huv hQ hYv
    · -- dy - dx >= 3
      have hgap3 : 3 ≤ m - 1 - e.2.val - e.1.val := by omega
      rcases hY with rfl | rfl
      · -- {Q, P}: both delta >= 3, so 2 grid neighbors of S collide!
        let u : Vertex m n := mkV 0 (m - 2) (by omega) (by omega)
        let v : Vertex m n := mkV 1 (m - 1) (by omega) (by omega)
        have hval : ∀ w : Vertex m n, 3 ≤ delta e (cornerS hm hn) w →
            augmentedDistance e (cornerS hm hn) u w = gridDistance w e + 2 ∧
            augmentedDistance e (cornerS hm hn) v w = gridDistance w e + 2 := by
          intro w hdw
          have hgu : gridDistance (cornerS hm hn) u = 1 := by simp only [gridDistance_eq, cornerS, u, mkV]; omega
          have hgv : gridDistance (cornerS hm hn) v = 1 := by simp only [gridDistance_eq, cornerS, v, mkV]; omega
          have tu := gridDistance_triangle w u (cornerS hm hn)
          have tv := gridDistance_triangle w v (cornerS hm hn)
          have c1 := gridDistance_comm u (cornerS hm hn); have c2 := gridDistance_comm v (cornerS hm hn)
          have c3 := gridDistance_comm w u; have c4 := gridDistance_comm w v
          have c5 := gridDistance_comm w e; have c6 := gridDistance_comm w (cornerS hm hn)
          simp only [delta] at hdw; simp only [augmentedDistance]; exact ⟨by omega, by omega⟩
        have hdP : 3 ≤ delta e (cornerS hm hn) (cornerP hm hn) := by
          rw [delta_cornerP hm hn h1]; simp only [cornerS, mkV]; omega
        exact not_resolves_of_pair hR (u := u) (v := v)
          (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega)
          ((hval _ hdQ).1.trans (hval _ hdQ).2.symm)
          ((hval _ hdP).1.trans (hval _ hdP).2.symm)
      · -- {Q, R}: delta R <= -3 forces IsCorner e, hence e = P (dx = 0, m even >= 4)!
        have hdR : delta e (cornerS hm hn) (cornerR hm hn) ≤ -3 := by
          rw [delta_cornerR hm hn h1]; simp only [cornerS, mkV]; omega
        have hce : IsCorner e := by
          by_contra hnc
          exact three_grid_nbrs_killer_e hm hn hef hnc hdR (resolves_pair_symm hR)
        have heP : e = cornerP hm hn := by
          rcases (isCorner_iff_mem_corners hm hn e).mp hce with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl heQ
          · exact absurd rfl heY
          · simp only [cornerS, mkV] at hylt; omega
        subst heP
        have hm_even : m % 2 = 0 := by
          simp only [gridDistance_eq, cornerP, cornerS, mkV] at hodd; omega
        have hm4 : 4 ≤ m := by
          simp only [gridDistance_eq, cornerP, cornerS, mkV] at hef; omega
        let u : Vertex m n := mkV 0 (m / 2 - 2) (by omega) (by omega)
        let v : Vertex m n := mkV 1 (m / 2 - 1) (by omega) (by omega)
        refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
        · simp only [augmentedDistance, gridDistance_eq, u, v, cornerP, cornerS, cornerQ, mkV]; omega
        · simp only [augmentedDistance, gridDistance_eq, u, v, cornerP, cornerS, cornerR, mkV]; omega
  · -- f = R = (n-1, m-1): forces Y = P (since f != Y), dx = 0, dy >= 3, so both Q and P have delta >= 3!
    have hYP : Y = cornerP hm hn := hY.resolve_right (fun h => hfY h.symm)
    subst hYP
    let u : Vertex m n := mkV (n - 2) (m - 1) (by omega) (by omega)
    let v : Vertex m n := mkV (n - 1) (m - 2) (by omega) (by omega)
    have hval : ∀ w : Vertex m n, 3 ≤ delta e (cornerR hm hn) w →
        augmentedDistance e (cornerR hm hn) u w = gridDistance w e + 2 ∧
        augmentedDistance e (cornerR hm hn) v w = gridDistance w e + 2 := by
      intro w hdw
      have hgu : gridDistance (cornerR hm hn) u = 1 := by simp only [gridDistance_eq, cornerR, u, mkV]; omega
      have hgv : gridDistance (cornerR hm hn) v = 1 := by simp only [gridDistance_eq, cornerR, v, mkV]; omega
      have tu := gridDistance_triangle w u (cornerR hm hn)
      have tv := gridDistance_triangle w v (cornerR hm hn)
      have c1 := gridDistance_comm u (cornerR hm hn); have c2 := gridDistance_comm v (cornerR hm hn)
      have c3 := gridDistance_comm w u; have c4 := gridDistance_comm w v
      have c5 := gridDistance_comm w e; have c6 := gridDistance_comm w (cornerR hm hn)
      simp only [delta] at hdw; simp only [augmentedDistance]; exact ⟨by omega, by omega⟩
    have hdP : 3 ≤ delta e (cornerR hm hn) (cornerP hm hn) := by
      rw [delta_cornerP hm hn h1]
      have hgdR : gridDistance e (cornerR hm hn) = m - 1 - e.2.val := by
        rw [hd]
        rcases h1 with ⟨_, hfx, _, _⟩
        simp only [cornerR, mkV] at hfx ⊢; omega
      rcases h1 with ⟨_, hfx, _, _⟩
      simp only [cornerR, mkV] at hfx ⊢; omega
    exact not_resolves_of_pair hR (u := u) (v := v)
      (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega)
      ((hval _ hdQ).1.trans (hval _ hdQ).2.symm)
      ((hval _ hdP).1.trans (hval _ hdP).2.symm)

lemma branch_even_QS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f : Vertex m n} (h1 : Stage1 e f) (hef : 3 ≤ gridDistance e f)
    (heQ : e ≠ cornerQ hm hn) (hfQ : f ≠ cornerQ hm hn)
    (heS : e ≠ cornerS hm hn) (hfS : f ≠ cornerS hm hn) :
    ¬ Resolves e f {cornerQ hm hn, cornerS hm hn} := by
  intro hRQS
  have hdQ : 3 ≤ delta e f (cornerQ hm hn) := by rw [delta_cornerQ hm hn h1]; omega
  have hdS : delta e f (cornerS hm hn) ≤ -3 := by rw [delta_cornerS hm hn h1]; omega
  have hcf : IsCorner f := by
    by_contra hnc; exact three_grid_nbrs_killer_f hm hn hef hnc hdQ hRQS
  have hce : IsCorner e := by
    by_contra hnc; exact three_grid_nbrs_killer_e hm hn hef hnc hdS (resolves_pair_symm hRQS)
  have hylt := y_lt_y_stage1 h1
  rcases (isCorner_iff_mem_corners hm hn e).mp hce with rfl | rfl | rfl | rfl
  · rcases (isCorner_iff_mem_corners hm hn f).mp hcf with rfl | rfl | rfl | rfl
    · simp only [cornerP, mkV] at hylt; omega
    · simp only [cornerP, cornerQ, mkV] at hylt; omega
    · rcases h1 with ⟨_, hfx, _, _⟩; simp only [cornerP, cornerR, mkV] at hfx; omega
    · exact hfS rfl
  · exact heQ rfl
  · have hf2 := f.2.isLt; simp only [cornerR, mkV] at hylt; omega
  · exact heS rfl

lemma branch_even_PR_QS {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn3 : n + 3 ≤ m) (hmn_odd : (m - n) % 2 = 1) :
    ¬ Resolves (cornerQ hm hn) (cornerS hm hn) {cornerP hm hn, cornerR hm hn} := by
  intro hRPR
  let r : ℕ := (m - n - 1) / 2
  have hr : 2 * r + 1 = m - n := by omega
  let u : Vertex m n := mkV 1 r (by omega) (by omega)
  let v : Vertex m n := mkV 0 (r + 1) (by omega) (by omega)
  have duP : gridDistance u (cornerP hm hn) = r + 1 := by simp only [gridDistance_eq, u, cornerP, mkV]; omega
  have dvP : gridDistance v (cornerP hm hn) = r + 1 := by simp only [gridDistance_eq, v, cornerP, mkV]; omega
  have duR : gridDistance u (cornerR hm hn) = 2 * n + r - 2 := by simp only [gridDistance_eq, u, cornerR, mkV]; omega
  have dvR : gridDistance v (cornerR hm hn) = 2 * n + r - 2 := by simp only [gridDistance_eq, v, cornerR, mkV]; omega
  have duQ : gridDistance u (cornerQ hm hn) = n - 2 + r := by simp only [gridDistance_eq, u, cornerQ, mkV]; omega
  have dvQ : gridDistance v (cornerQ hm hn) = n - 1 + (r + 1) := by simp only [gridDistance_eq, v, cornerQ, mkV]; omega
  have duS : gridDistance u (cornerS hm hn) = 1 + (m - 1 - r) := by simp only [gridDistance_eq, u, cornerS, mkV]; omega
  have dvS : gridDistance v (cornerS hm hn) = m - 1 - (r + 1) := by simp only [gridDistance_eq, v, cornerS, mkV]; omega
  have dQP : gridDistance (cornerQ hm hn) (cornerP hm hn) = n - 1 := by simp only [gridDistance_eq, cornerQ, cornerP, mkV]; omega
  have dSP : gridDistance (cornerS hm hn) (cornerP hm hn) = m - 1 := by simp only [gridDistance_eq, cornerS, cornerP, mkV]; omega
  have dQR : gridDistance (cornerQ hm hn) (cornerR hm hn) = m - 1 := by simp only [gridDistance_eq, cornerQ, cornerR, mkV]; omega
  have dSR : gridDistance (cornerS hm hn) (cornerR hm hn) = n - 1 := by simp only [gridDistance_eq, cornerS, cornerR, mkV]; omega
  have hPu : augmentedDistance (cornerQ hm hn) (cornerS hm hn) u (cornerP hm hn) = r + 1 := by
    simp only [augmentedDistance, duP, duQ, dSP, duS, dQP]; omega
  have hPv : augmentedDistance (cornerQ hm hn) (cornerS hm hn) v (cornerP hm hn) = r + 1 := by
    simp only [augmentedDistance, dvP, dvQ, dSP, dvS, dQP]; omega
  have hRu : augmentedDistance (cornerQ hm hn) (cornerS hm hn) u (cornerR hm hn) = 2 * n + r - 2 := by
    simp only [augmentedDistance, duR, duQ, dSR, duS, dQR]; omega
  have hRv : augmentedDistance (cornerQ hm hn) (cornerS hm hn) v (cornerR hm hn) = 2 * n + r - 2 := by
    simp only [augmentedDistance, dvR, dvQ, dSR, dvS, dQR]; omega
  exact not_resolves_of_pair hRPR (u := u) (v := v)
    (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [u, v, mkV] at this)
    (hPu.trans hPv.symm) (hRu.trans hRv.symm)

lemma branch_even_PR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f : Vertex m n} (h1 : Stage1 e f) (hef : 3 ≤ gridDistance e f)
    (hodd : (gridDistance e f : ℤ) % 2 = 1)
    (heP : e ≠ cornerP hm hn) (hfP : f ≠ cornerP hm hn)
    (heR : e ≠ cornerR hm hn) (hfR : f ≠ cornerR hm hn) :
    ¬ Resolves e f {cornerP hm hn, cornerR hm hn} := by
  intro hRPR
  have hgap_odd : (((f.2.val - e.2.val : ℕ) : ℤ) - ((e.1.val - f.1.val : ℕ) : ℤ)) % 2 = 1 := by
    have hd := gridDistance_ef_stage1 h1
    rcases h1 with ⟨_, _, _, _⟩; omega
  by_cases hgap1 : (f.2.val - e.2.val) - (e.1.val - f.1.val) = 1
  · have hP : ∀ v, augmentedDistance e f v (cornerP hm hn) = gridDistance v (cornerP hm hn) :=
      normal_aug_eq (by rw [delta_cornerP hm hn h1]; omega) (by rw [delta_cornerP hm hn h1]; omega)
    have hR' : ∀ v, augmentedDistance e f v (cornerR hm hn) = gridDistance v (cornerR hm hn) :=
      normal_aug_eq (by rw [delta_cornerR hm hn h1]; omega) (by rw [delta_cornerR hm hn h1]; omega)
    refine not_resolves_of_pair hRPR
      (u := mkV 1 0 (by omega) (by omega)) (v := mkV 0 1 (by omega) (by omega)) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [mkV] at this
    · rw [hP, hP]; simp only [gridDistance_eq, cornerP, mkV]
    · rw [hR', hR']; simp only [gridDistance_eq, cornerR, mkV]; omega
  · have hdP : 3 ≤ delta e f (cornerP hm hn) := by
      rw [delta_cornerP hm hn h1]; rcases h1 with ⟨_, _, _, _⟩; omega
    have hdR : delta e f (cornerR hm hn) ≤ -3 := by
      rw [delta_cornerR hm hn h1]; rcases h1 with ⟨_, _, _, _⟩; omega
    have hcf : IsCorner f := by
      by_contra hnc; exact three_grid_nbrs_killer_f hm hn hef hnc hdP hRPR
    have hce : IsCorner e := by
      by_contra hnc; exact three_grid_nbrs_killer_e hm hn hef hnc hdR (resolves_pair_symm hRPR)
    have hylt := y_lt_y_stage1 h1
    have heQ : e = cornerQ hm hn := by
      rcases (isCorner_iff_mem_corners hm hn e).mp hce with rfl | rfl | rfl | rfl
      · exact absurd rfl heP
      · rfl
      · exact absurd rfl heR
      · have hf2 := f.2.isLt; simp only [cornerS, mkV] at hylt; omega
    have hfS : f = cornerS hm hn := by
      rcases (isCorner_iff_mem_corners hm hn f).mp hcf with rfl | rfl | rfl | rfl
      · exact absurd rfl hfP
      · simp only [cornerQ, mkV] at hylt; omega
      · exact absurd rfl hfR
      · rfl
    subst heQ; subst hfS
    have hmn3 : n + 3 ≤ m := by
      rcases h1 with ⟨_, _, hxy, _⟩
      simp only [cornerQ, cornerS, mkV] at hgap1 hgap_odd hxy; omega
    have hmn_odd : (m - n) % 2 = 1 := by
      simp only [gridDistance_eq, cornerQ, cornerS, mkV] at hodd; omega
    exact branch_even_PR_QS hm hn hmn3 hmn_odd hRPR

lemma branch_even_gain {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 3 ≤ gridDistance e f)
    (hodd : (gridDistance e f : ℤ) % 2 = 1) (hXY : X ≠ Y) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hcX : IsCorner X := by
    by_contra hnc; exact bip_noncorner_kill hm hn hodd hnc hR
  have hcY : IsCorner Y := by
    by_contra hnc; exact bip_noncorner_kill hm hn hodd hnc (resolves_pair_symm hR)
  have hXe : X ≠ e := by
    intro h; rw [h] at hR; exact bip_endpoint_kill hm hn hef hodd hR
  have hYe : Y ≠ e := by
    intro h; rw [h] at hR; exact bip_endpoint_kill hm hn hef hodd (resolves_pair_symm hR)
  have hXf : X ≠ f := by
    intro h; rw [h] at hR
    have hef' : 3 ≤ gridDistance f e := by rw [gridDistance_comm]; exact hef
    have hodd' : (gridDistance f e : ℤ) % 2 = 1 := by rw [gridDistance_comm]; exact hodd
    exact bip_endpoint_kill hm hn hef' hodd' ((resolves_swap_ef e f _).mpr hR)
  have hYf : Y ≠ f := by
    intro h; rw [h] at hR
    have hef' : 3 ≤ gridDistance f e := by rw [gridDistance_comm]; exact hef
    have hodd' : (gridDistance f e : ℤ) % 2 = 1 := by rw [gridDistance_comm]; exact hodd
    exact bip_endpoint_kill hm hn hef' hodd' ((resolves_swap_ef e f _).mpr (resolves_pair_symm hR))
  have killS : ∀ (Z : Vertex m n), Z = cornerP hm hn ∨ Z = cornerR hm hn →
      e ≠ cornerS hm hn → f ≠ cornerS hm hn → e ≠ Z → f ≠ Z →
      Resolves e f {cornerS hm hn, Z} → False := by
    intro Z hZ heS hfS heZ hfZ hRSZ
    have hrotR := rot180_resolves_pair hRSZ
    have hrotS : rot180 (cornerS hm hn) = cornerQ hm hn := by
      ext <;> simp [rot180, flipX, flipY, cornerS, cornerQ, mkV]
    have hrotZ : rot180 Z = cornerP hm hn ∨ rot180 Z = cornerR hm hn := by
      rcases hZ with rfl | rfl
      · right; ext <;> simp [rot180, flipX, flipY, cornerP, cornerR, mkV]
      · left; ext <;> simp [rot180, flipX, flipY, cornerP, cornerR, mkV]
    rw [hrotS] at hrotR
    have hef' : 3 ≤ gridDistance (rot180 f) (rot180 e) := by
      rw [rot180_dist, gridDistance_comm]; exact hef
    have hodd' : (gridDistance (rot180 f) (rot180 e) : ℤ) % 2 = 1 := by
      rw [rot180_dist, gridDistance_comm]; exact hodd
    exact branch_even_Q_partner hm hn (rot180_stage1 h1) hef' hodd' hrotZ
      (fun h => hfS (rot180.injective (h.trans hrotS.symm)))
      (fun h => heS (rot180.injective (h.trans hrotS.symm)))
      (fun h => hfZ (rot180.injective h))
      (fun h => heZ (rot180.injective h))
      hrotR
  rcases (isCorner_iff_mem_corners hm hn X).mp hcX with rfl | rfl | rfl | rfl <;>
  rcases (isCorner_iff_mem_corners hm hn Y).mp hcY with rfl | rfl | rfl | rfl
  · exact hXY rfl
  · exact branch_even_Q_partner hm hn h1 hef hodd (Or.inl rfl) hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact branch_even_PR hm hn h1 hef hodd hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact killS (cornerP hm hn) (Or.inl rfl) hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact branch_even_Q_partner hm hn h1 hef hodd (Or.inl rfl) hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact hXY rfl
  · exact branch_even_Q_partner hm hn h1 hef hodd (Or.inr rfl) hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact branch_even_QS hm hn h1 hef hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact branch_even_PR hm hn h1 hef hodd hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact branch_even_Q_partner hm hn h1 hef hodd (Or.inr rfl) hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact hXY rfl
  · exact killS (cornerR hm hn) (Or.inr rfl) hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact killS (cornerP hm hn) (Or.inl rfl) hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact branch_even_QS hm hn h1 hef hYe.symm hYf.symm hXe.symm hXf.symm (resolves_pair_symm hR)
  · exact killS (cornerR hm hn) (Or.inr rfl) hXe.symm hXf.symm hYe.symm hYf.symm hR
  · exact hXY rfl

/-! ### Section 5: Branch O1 (Odd gain, neither endpoint is a corner) -/

/-- Helper: boundary membership from interior_kill. -/
lemma on_boundary_of_resolves_pair {m n : ℕ} {e f X Y : Vertex m n}
    (hR : Resolves e f {X, Y}) :
    X.1.val = 0 ∨ X.1.val + 1 = n ∨ X.2.val = 0 ∨ X.2.val + 1 = m := by
  by_contra h
  have hx := X.1.isLt; have hy := X.2.isLt
  exact interior_kill (by omega) (by omega) (by omega) (by omega) hR

/-- Helper for O1-b: delta X = 0 and delta Y = 2 under Stage1 with Even (gridDistance e f) >= 4. -/
lemma o1b_zero_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (heven : (gridDistance e f : ℤ) % 2 = 0)
    (hdX : delta e f X = 0) (hdY : delta e f Y = 2) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  -- If Y is non-corner, X is normal so all grid neighbors of Y have pure grid distance to X!
  by_cases hcY : IsCorner Y
  · -- Y is a corner with delta Y = 2 => Y = P and dy - dx = 2!
    have hd := gridDistance_ef_stage1 h1
    have hYP : Y = cornerP hm hn := by
      rcases (isCorner_iff_mem_corners hm hn Y).mp hcY with rfl | rfl | rfl | rfl
      · rfl
      · rw [delta_cornerQ hm hn h1] at hdY; omega
      · rw [delta_cornerR hm hn h1] at hdY; rcases h1 with ⟨_, _, _, _⟩; omega
      · rw [delta_cornerS hm hn h1] at hdY; omega
    subst hYP
    have hgap2 : (f.2.val - e.2.val) - (e.1.val - f.1.val) = 2 := by
      rw [delta_cornerP hm hn h1] at hdY; rcases h1 with ⟨_, _, _, _⟩; omega
    -- No corner has delta = 0 when dy - dx = 2, so X is non-corner!
    have hncX : ¬ IsCorner X := by
      intro hcX
      rcases (isCorner_iff_mem_corners hm hn X).mp hcX with rfl | rfl | rfl | rfl
      · rw [delta_cornerP hm hn h1] at hdX; omega
      · rw [delta_cornerQ hm hn h1] at hdX; omega
      · rw [delta_cornerR hm hn h1] at hdX; omega
      · rw [delta_cornerS hm hn h1] at hdX; omega
    have hX1 := X.1.isLt; have hX2 := X.2.isLt
    have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
    have hdy3 : 3 ≤ f.2.val - e.2.val := by rcases h1 with ⟨_, _, _, _⟩; omega
    -- X cannot lie on bottom edge (y = m - 1 gives delta <= -2 < 0)
    have hXnotBot : X.2.val + 1 ≠ m := by
      intro hbot
      simp only [delta, gridDistance_eq] at hdX
      rcases h1 with ⟨_, _, _, _⟩; omega
    by_cases hXR : X.1.val + 1 = n
    · -- X is on right edge: delta X = 0 forces X.y = f.y - 1!
      have hXy : X.2.val + 1 = f.2.val := by
        simp only [delta, gridDistance_eq] at hdX
        rcases h1 with ⟨_, _, _, _⟩; omega
      -- Witness ((n-1, f.y - 2), (n-2, f.y - 1)): both have y < f.y, pure grid dist to P!
      let u : Vertex m n := mkV (n - 1) (f.2.val - 2) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 2) (f.2.val - 1) (by omega) (by omega)
      have huv : u ≠ v := by
        intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp [u, v, mkV] at this; omega
      have hXuv : augmentedDistance e f u X = augmentedDistance e f v X := by
        rw [normal_aug_eq (by omega) (by omega), normal_aug_eq (by omega) (by omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      have hPuv : augmentedDistance e f u (cornerP hm hn) = augmentedDistance e f v (cornerP hm hn) := by
        rw [aug_eq_grid_of_delta_two_lt h1 hdY (by simp [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdY (by simp [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, cornerP, mkV]; omega
      exact not_resolves_of_pair hR huv hXuv hPuv
    · -- X is on top (y = 0) or left (x = 0): in both cases X.y + 2 <= f.y!
      have hXyle : X.2.val + 2 ≤ f.2.val := by
        have hTL : X.1.val = 0 ∨ X.2.val = 0 := by omega
        simp only [delta, gridDistance_eq] at hdX
        rcases h1 with ⟨_, _, _, _⟩
        rcases hTL with hx0 | hy0 <;> omega
      exact pure_grid_3nbrs_kill hm hn hncX (fun v hv => by
        have hvy : v.2.val < f.2.val := by simp only [gridDistance_eq] at hv; omega
        exact aug_eq_grid_of_delta_two_lt h1 hdY hvy) hR
  · exact pure_grid_3nbrs_kill hm hn hcY
      (fun v _ => normal_aug_eq (by omega) (by omega) v) (resolves_pair_symm hR)

/-- Helper for O1-c: delta X = 2 and delta Y = 2 under Stage1 with Even (gridDistance e f) >= 4. -/
lemma o1c_both_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (heven : (gridDistance e f : ℤ) % 2 = 0)
    (hXY : X ≠ Y) (hdX : delta e f X = 2) (hdY : delta e f Y = 2) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  have hd := gridDistance_ef_stage1 h1
  -- Show at least one of X, Y is non-corner with y + 2 <= f.y
  have hkill_if : ∀ (A B : Vertex m n), delta e f A = 2 → delta e f B = 2 →
      ¬ IsCorner A → A.2.val + 2 ≤ f.2.val → Resolves e f {A, B} → False := by
    intro A B _ hdB hncA hAy hRAB
    exact pure_grid_3nbrs_kill hm hn hncA (fun v hv => by
      have hvy : v.2.val < f.2.val := by simp only [gridDistance_eq] at hv; omega
      exact aug_eq_grid_of_delta_two_lt h1 hdB hvy) hRAB
  by_cases hXgood : ¬ IsCorner X ∧ X.2.val + 2 ≤ f.2.val
  · exact hkill_if X Y hdX hdY hXgood.1 hXgood.2 hR
  by_cases hYgood : ¬ IsCorner Y ∧ Y.2.val + 2 ≤ f.2.val
  · exact hkill_if Y X hdY hdX hYgood.1 hYgood.2 (resolves_pair_symm hR)
  -- Otherwise BOTH X and Y fail (¬IsCorner ∧ y + 2 <= f.y); we show at most ONE boundary vertex with delta = 2 can!
  have hunique : ∀ (w : Vertex m n), delta e f w = 2 →
      (w.1.val = 0 ∨ w.1.val + 1 = n ∨ w.2.val = 0 ∨ w.2.val + 1 = m) →
      ¬ (¬ IsCorner w ∧ w.2.val + 2 ≤ f.2.val) →
      ((f.2.val - e.2.val = e.1.val - f.1.val + 2 ∧ w = cornerP hm hn) ∨
       (f.2.val - e.2.val = e.1.val - f.1.val ∧ w.1.val + 1 = n ∧ w.2.val + 1 = f.2.val)) := by
    intro w hdw hwb hbad
    have hw1 := w.1.isLt; have hw2 := w.2.isLt
    have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
    have hwy : w.2.val < f.2.val := delta_pos_lt_fy h1 (by omega)
    by_cases hcw : IsCorner w
    · left
      have hwP : w = cornerP hm hn := by
        rcases (isCorner_iff_mem_corners hm hn w).mp hcw with rfl | rfl | rfl | rfl
        · rfl
        · rw [delta_cornerQ hm hn h1] at hdw; omega
        · rw [delta_cornerR hm hn h1] at hdw; rcases h1 with ⟨_, _, _, _⟩; omega
        · rw [delta_cornerS hm hn h1] at hdw; omega
      subst hwP
      rw [delta_cornerP hm hn h1] at hdw
      rcases h1 with ⟨_, _, _, _⟩
      exact ⟨by omega, rfl⟩
    · right
      have hnotle : ¬ w.2.val + 2 ≤ f.2.val := fun h => hbad ⟨hcw, h⟩
      have hwy1 : w.2.val + 1 = f.2.val := by omega
      rcases h1 with ⟨_, _, _, _⟩
      have hfy2 : 2 ≤ f.2.val := by omega
      have hnotBot : w.2.val + 1 ≠ m := by omega
      have hnotTop : w.2.val ≠ 0 := by omega
      have hnotLeft : w.1.val ≠ 0 := by
        intro hx0
        have hdl := delta_left (w := w) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption) hx0
        omega
      have hright : w.1.val + 1 = n := by omega
      have hdr := delta_right (w := w) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption) hright
      exact ⟨by omega, hright, hwy1⟩
  have hXu := hunique X hdX hXb hXgood
  have hYu := hunique Y hdY hYb hYgood
  apply hXY
  rcases hXu with ⟨h1', rfl⟩ | ⟨h1', hX1, hX2⟩ <;> rcases hYu with ⟨h2', rfl⟩ | ⟨h2', hY1, hY2⟩
  · rfl
  · omega
  · omega
  · ext <;> omega

lemma o1d_gap0_classX {m n : ℕ} {e f X : Vertex m n} (h1 : Stage1 e f)
    (hef : 4 ≤ gridDistance e f) (hdX : delta e f X = 2)
    (hgap0 : f.2.val - e.2.val = e.1.val - f.1.val)
    (hXb : X.1.val = 0 ∨ X.1.val + 1 = n ∨ X.2.val = 0 ∨ X.2.val + 1 = m) :
    (X.1.val = f.1.val + 1 ∧ X.2.val = 0) ∨
    (X.1.val + 1 = n ∧ X.2.val + 1 = f.2.val) := by
  have hd := gridDistance_ef_stage1 h1
  rcases hXb with h | h | h | h
  · have := delta_left_le h1 h; omega
  · have hdr := delta_right h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have hdt := delta_top h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have := delta_bot_le h1 h; omega

lemma o1d_gap0_classY {m n : ℕ} {e f Y : Vertex m n} (h1 : Stage1 e f)
    (hef : 4 ≤ gridDistance e f) (hdY : delta e f Y = -2)
    (hgap0 : f.2.val - e.2.val = e.1.val - f.1.val)
    (hYb : Y.1.val = 0 ∨ Y.1.val + 1 = n ∨ Y.2.val = 0 ∨ Y.2.val + 1 = m) :
    (Y.1.val + 1 = e.1.val ∧ Y.2.val + 1 = m) ∨
    (Y.1.val = 0 ∧ Y.2.val = e.2.val + 1) := by
  have hd := gridDistance_ef_stage1 h1
  rcases hYb with h | h | h | h
  · have hdl := delta_left h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have := delta_right_ge h1 h; omega
  · have := delta_top_ge h1 h; omega
  · have hdb := delta_bot h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega

lemma o1d_gap0 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (hdX : delta e f X = 2) (hdY : delta e f Y = -2)
    (hgap0 : f.2.val - e.2.val = e.1.val - f.1.val) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hdx2 : 2 ≤ e.1.val - f.1.val := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hdy2 : 2 ≤ f.2.val - e.2.val := by omega
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  have hXclass := o1d_gap0_classX h1 hef hdX hgap0 hXb
  have hYclass := o1d_gap0_classY h1 hef hdY hgap0 hYb
  rcases hXclass with ⟨hXx, hXy⟩ | ⟨hXx, hXy⟩ <;> rcases hYclass with ⟨hYx, hYy⟩ | ⟨hYx, hYy⟩
  · by_cases hdx_eq2 : e.1.val - f.1.val = 2
    · let u : Vertex m n := mkV f.1.val (e.2.val + 1) hf1 (by omega)
      let v : Vertex m n := mkV e.1.val (e.2.val + 1) he1 (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · let u : Vertex m n := mkV (f.1.val + 2) (e.2.val + 1) (by omega) (by omega)
      let v : Vertex m n := mkV (f.1.val + 1) (e.2.val + 2) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
  · let u : Vertex m n := mkV (n - 2) (m - 1) (by omega) (by omega)
    let v : Vertex m n := mkV (n - 1) (m - 2) (by omega) (by omega)
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_of_delta_two h1 hdX, if_neg (by simp only [u, mkV]; omega),
          aug_of_delta_two h1 hdX, if_neg (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · let u : Vertex m n := mkV 1 0 (by omega) (by omega)
    let v : Vertex m n := mkV 0 1 (by omega) (by omega)
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_of_delta_neg_two h1 hdY, if_neg (by simp only [u, mkV]; omega),
          aug_of_delta_neg_two h1 hdY, if_neg (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · by_cases hdx_eq2 : e.1.val - f.1.val = 2
    · let u : Vertex m n := mkV (f.1.val + 1) e.2.val (by omega) he2
      let v : Vertex m n := mkV (f.1.val + 1) f.2.val (by omega) hf2
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_of_delta_two h1 hdX, if_neg (by simp only [u, mkV]; omega),
            aug_of_delta_two h1 hdX, if_neg (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_of_delta_neg_two h1 hdY, if_neg (by simp only [u, mkV]; omega),
            aug_of_delta_neg_two h1 hdY, if_neg (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · let u : Vertex m n := mkV (f.1.val + 1) (e.2.val + 2) (by omega) (by omega)
      let v : Vertex m n := mkV (f.1.val + 2) (e.2.val + 1) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega

lemma o1d_gap2_classX {m n : ℕ} {e f X : Vertex m n} (h1 : Stage1 e f)
    (hef : 4 ≤ gridDistance e f) (hdX : delta e f X = 2)
    (hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2)
    (hXb : X.1.val = 0 ∨ X.1.val + 1 = n ∨ X.2.val = 0 ∨ X.2.val + 1 = m) :
    (X.1.val ≤ f.1.val ∧ X.2.val ≤ e.2.val) ∨
    (X.1.val + 1 = n ∧ X.2.val + 2 = f.2.val) := by
  have hd := gridDistance_ef_stage1 h1
  rcases hXb with h | h | h | h
  · have hdl := delta_left h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have hdr := delta_right h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have hdt := delta_top h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have := delta_bot_le h1 h; omega

lemma o1d_gap2_classY {m n : ℕ} {e f Y : Vertex m n} (h1 : Stage1 e f)
    (hef : 4 ≤ gridDistance e f) (hdY : delta e f Y = -2)
    (hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2)
    (hYb : Y.1.val = 0 ∨ Y.1.val + 1 = n ∨ Y.2.val = 0 ∨ Y.2.val + 1 = m) :
    (e.1.val ≤ Y.1.val ∧ f.2.val ≤ Y.2.val) ∨
    (Y.1.val = 0 ∧ Y.2.val = e.2.val + 2) := by
  have hd := gridDistance_ef_stage1 h1
  rcases hYb with h | h | h | h
  · have hdl := delta_left h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have hdr := delta_right h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have := delta_top_ge h1 h; omega
  · have hdb := delta_bot h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega

lemma o1d_gap2_TL_YL {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (hncf : ¬ IsCorner f) (hdX : delta e f X = 2) (hdY : delta e f Y = -2)
    (hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2)
    (hXx : X.1.val ≤ f.1.val) (hXy : X.2.val ≤ e.2.val)
    (hYx : Y.1.val = 0) (hYy : Y.2.val = e.2.val + 2) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hdx1 : 1 ≤ e.1.val - f.1.val := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hdy3 : 3 ≤ f.2.val - e.2.val := by omega
  have hm4 : 4 ≤ m := by omega
  by_cases hXx1 : 1 ≤ X.1.val
  · let u : Vertex m n := mkV 0 (e.2.val + 1) (by omega) (by omega)
    let v : Vertex m n := mkV 1 (e.2.val + 2) (by omega) (by omega)
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · by_cases hspec : f.2.val - e.2.val = 3 ∧ f.1.val = 0
    · have hfym : f.2.val + 1 < m := by
        by_contra h; exact hncf ⟨Or.inl hspec.2, Or.inr (by omega)⟩
      let u : Vertex m n := mkV (n - 2) (m - 1) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 1) (m - 2) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_of_delta_two h1 hdX, if_pos (by simp only [u, mkV]; omega),
            aug_of_delta_two h1 hdX, if_pos (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · let u : Vertex m n := mkV 0 (e.2.val + 3) (by omega) (by omega)
      let v : Vertex m n := mkV 1 (e.2.val + 2) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_of_delta_two h1 hdX, if_neg (by simp only [u, mkV]; omega),
            aug_of_delta_two h1 hdX, if_neg (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega

lemma o1d_gap2_XR_BR {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (hnce : ¬ IsCorner e) (hdX : delta e f X = 2) (hdY : delta e f Y = -2)
    (hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2)
    (hXx : X.1.val + 1 = n) (hXy : X.2.val + 2 = f.2.val)
    (_hYx : e.1.val ≤ Y.1.val) (hYy : f.2.val ≤ Y.2.val) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hY1 := Y.1.isLt; have hY2 := Y.2.isLt
  have hdx1 : 1 ≤ e.1.val - f.1.val := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hdy3 : 3 ≤ f.2.val - e.2.val := by omega
  have hm4 : 4 ≤ m := by omega
  by_cases hYx2 : Y.1.val + 2 ≤ n
  · let u : Vertex m n := mkV (n - 1) (f.2.val - 1) (by omega) (by omega)
    let v : Vertex m n := mkV (n - 2) (f.2.val - 2) (by omega) (by omega)
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · by_cases hspec : f.2.val - e.2.val = 3 ∧ e.1.val + 1 = n
    · have hey1 : 1 ≤ e.2.val := by
        by_contra h; exact hnce ⟨Or.inr hspec.2, Or.inl (by omega)⟩
      let u : Vertex m n := mkV 1 0 (by omega) (by omega)
      let v : Vertex m n := mkV 0 1 (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_of_delta_neg_two h1 hdY, if_pos (by simp only [u, mkV]; omega),
            aug_of_delta_neg_two h1 hdY, if_pos (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · let u : Vertex m n := mkV (n - 1) (f.2.val - 3) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 2) (f.2.val - 2) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_of_delta_neg_two h1 hdY, if_neg (by simp only [u, mkV]; omega),
            aug_of_delta_neg_two h1 hdY, if_neg (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega

lemma o1d_gap2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (hnce : ¬ IsCorner e) (hncf : ¬ IsCorner f)
    (hdX : delta e f X = 2) (hdY : delta e f Y = -2)
    (hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hdx1 : 1 ≤ e.1.val - f.1.val := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hdy3 : 3 ≤ f.2.val - e.2.val := by omega
  have hm4 : 4 ≤ m := by omega
  have hXclass := o1d_gap2_classX h1 hef hdX hgap2 hXb
  have hYclass := o1d_gap2_classY h1 hef hdY hgap2 hYb
  rcases hXclass with ⟨hXx, hXy⟩ | ⟨hXx, hXy⟩ <;> rcases hYclass with ⟨hYx, hYy⟩ | ⟨hYx, hYy⟩
  · let u : Vertex m n := mkV (f.1.val + 1) (e.2.val + 1) (by omega) (by omega)
    let v : Vertex m n := mkV f.1.val (e.2.val + 2) hf1 (by omega)
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · exact o1d_gap2_TL_YL hm hn h1 hef hncf hdX hdY hgap2 hXx hXy hYx hYy hR
  · exact o1d_gap2_XR_BR hm hn h1 hef hnce hdX hdY hgap2 hXx hXy hYx hYy hR
  · by_cases hdy3' : f.2.val - e.2.val = 3
    · let u : Vertex m n := mkV (n - 1) (e.2.val + 2) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 2) (e.2.val + 1) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · by_cases hdy4 : f.2.val - e.2.val = 4
      · let u : Vertex m n := mkV (n - 1) (e.2.val + 1) (by omega) (by omega)
        let v : Vertex m n := mkV (n - 1) (e.2.val + 3) (by omega) (by omega)
        refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [u, v, mkV] at this; omega
        · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
        · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
      · let u : Vertex m n := mkV 0 (e.2.val + 3) (by omega) (by omega)
        let v : Vertex m n := mkV 1 (e.2.val + 2) (by omega) (by omega)
        refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
        · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
        · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega

lemma o1d_gap4_classX {m n : ℕ} {e f X : Vertex m n} (h1 : Stage1 e f)
    (hdX : delta e f X = 2)
    (hgap4 : e.1.val - f.1.val + 4 ≤ f.2.val - e.2.val)
    (hXb : X.1.val = 0 ∨ X.1.val + 1 = n ∨ X.2.val = 0 ∨ X.2.val + 1 = m) :
    (X.1.val = 0 ∧ 2 * X.2.val + 2 + (e.1.val - f.1.val) = e.2.val + f.2.val) ∨
    (X.1.val + 1 = n ∧ 2 * X.2.val + 2 = e.2.val + f.2.val + (e.1.val - f.1.val)) := by
  rcases hXb with h | h | h | h
  · have hdl := delta_left h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have hdr := delta_right h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have := delta_top_ge h1 h; omega
  · have := delta_bot_le h1 h; omega

lemma o1d_gap4_classY {m n : ℕ} {e f Y : Vertex m n} (h1 : Stage1 e f)
    (hdY : delta e f Y = -2)
    (hgap4 : e.1.val - f.1.val + 4 ≤ f.2.val - e.2.val)
    (hYb : Y.1.val = 0 ∨ Y.1.val + 1 = n ∨ Y.2.val = 0 ∨ Y.2.val + 1 = m) :
    (Y.1.val = 0 ∧ 2 * Y.2.val + (e.1.val - f.1.val) = e.2.val + f.2.val + 2) ∨
    (Y.1.val + 1 = n ∧ 2 * Y.2.val = e.2.val + f.2.val + (e.1.val - f.1.val) + 2) := by
  rcases hYb with h | h | h | h
  · have hdl := delta_left h1 h; rcases h1 with ⟨_, _, _, _⟩; left; omega
  · have hdr := delta_right h1 h; rcases h1 with ⟨_, _, _, _⟩; right; omega
  · have := delta_top_ge h1 h; omega
  · have := delta_bot_le h1 h; omega

lemma o1d_gap4 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (hnce : ¬ IsCorner e) (hncf : ¬ IsCorner f)
    (hdX : delta e f X = 2) (hdY : delta e f Y = -2)
    (hgap4 : e.1.val - f.1.val + 4 ≤ f.2.val - e.2.val) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  have hd := gridDistance_ef_stage1 h1
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hX1 := X.1.isLt; have hX2 := X.2.isLt; have hY1 := Y.1.isLt; have hY2 := Y.2.isLt
  have hm5 : 5 ≤ m := by omega
  have hXclass := o1d_gap4_classX h1 hdX hgap4 hXb
  have hYclass := o1d_gap4_classY h1 hdY hgap4 hYb
  rcases hXclass with ⟨hXx, hXy⟩ | ⟨hXx, hXy⟩ <;> rcases hYclass with ⟨hYx, hYy⟩ | ⟨hYx, hYy⟩
  · have hncY : ¬ IsCorner Y := by intro hc; rcases hc.2 with h0 | hm1 <;> omega
    by_cases hspec : gridDistance e f = 4 ∧ f.1.val = 0
    · have hfym : f.2.val + 1 < m := by
        by_contra h; exact hncf ⟨Or.inl hspec.2, Or.inr (by omega)⟩
      let u : Vertex m n := mkV (n - 2) (m - 1) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 1) (m - 2) (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_of_delta_two h1 hdX, if_pos (by simp only [u, mkV]; omega),
            aug_of_delta_two h1 hdX, if_pos (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · exact pure_grid_3nbrs_kill hm hn hncY (fun v hv => by
        rw [aug_of_delta_two h1 hdX, if_neg]
        simp only [gridDistance_eq] at hv
        rcases h1 with ⟨_, _, _, _⟩; omega) (resolves_pair_symm hR)
  · let u : Vertex m n := mkV 0 (X.2.val + 1) (by omega) (by omega)
    let v : Vertex m n := mkV 1 X.2.val (by omega) hX2
    refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
    · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
    · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
          aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
  · by_cases hlt : X.2.val < Y.2.val
    · let u : Vertex m n := mkV (n - 1) (X.2.val + 1) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 2) X.2.val (by omega) hX2
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · by_cases heq : X.2.val = Y.2.val
      · let u : Vertex m n := mkV 0 (Y.2.val - 1) (by omega) (by omega)
        let v : Vertex m n := mkV 0 (Y.2.val + 1) (by omega) (by omega)
        refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [u, v, mkV] at this; omega
        · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
        · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
      · let u : Vertex m n := mkV 0 (Y.2.val + 1) (by omega) (by omega)
        let v : Vertex m n := mkV 1 Y.2.val (by omega) hY2
        refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
        · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
        · rw [aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [u, mkV]; omega),
              aug_eq_grid_of_delta_neg_two_gt h1 hdY (by simp only [v, mkV]; omega)]
          simp only [gridDistance_eq, u, v, mkV]; omega
  · have hncX : ¬ IsCorner X := by intro hc; rcases hc.2 with h0 | hm1 <;> omega
    by_cases hspec : gridDistance e f = 4 ∧ e.1.val + 1 = n
    · have hey1 : 1 ≤ e.2.val := by
        by_contra h; exact hnce ⟨Or.inr hspec.2, Or.inl (by omega)⟩
      let u : Vertex m n := mkV 1 0 (by omega) (by omega)
      let v : Vertex m n := mkV 0 1 (by omega) (by omega)
      refine not_resolves_of_pair hR (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [u, mkV]; omega),
            aug_eq_grid_of_delta_two_lt h1 hdX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_of_delta_neg_two h1 hdY, if_pos (by simp only [u, mkV]; omega),
            aug_of_delta_neg_two h1 hdY, if_pos (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · exact pure_grid_3nbrs_kill hm hn hncX (fun v hv => by
        rw [aug_of_delta_neg_two h1 hdY, if_neg]
        simp only [gridDistance_eq] at hv
        rcases h1 with ⟨_, _, _, _⟩; omega) hR

/-- Helper for O1-d: delta X = 2 and delta Y = -2 under Stage1 with Even (gridDistance e f) >= 4, ¬IsCorner e ∧ ¬IsCorner f. -/
lemma o1d_two_neg_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (heven : (gridDistance e f : ℤ) % 2 = 0)
    (hnce : ¬ IsCorner e) (hncf : ¬ IsCorner f)
    (hdX : delta e f X = 2) (hdY : delta e f Y = -2) :
    ¬ Resolves e f {X, Y} := by
  have hd := gridDistance_ef_stage1 h1
  have hgap_even : (((f.2.val - e.2.val : ℕ) : ℤ) - ((e.1.val - f.1.val : ℕ) : ℤ)) % 2 = 0 := by
    rcases h1 with ⟨_, _, _, _⟩; omega
  by_cases hgap0 : f.2.val - e.2.val = e.1.val - f.1.val
  · exact o1d_gap0 hm hn h1 hef hdX hdY hgap0
  · by_cases hgap2 : f.2.val - e.2.val = e.1.val - f.1.val + 2
    · exact o1d_gap2 hm hn h1 hef hnce hncf hdX hdY hgap2
    · have hgap4 : e.1.val - f.1.val + 4 ≤ f.2.val - e.2.val := by
        rcases h1 with ⟨_, _, _, _⟩; omega
      exact o1d_gap4 hm hn h1 hef hnce hncf hdX hdY hgap4

lemma branch_odd_no_corner {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f) (hef : 4 ≤ gridDistance e f)
    (heven : (gridDistance e f : ℤ) % 2 = 0)
    (hnce : ¬ IsCorner e) (hncf : ¬ IsCorner f) (hXY : X ≠ Y) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  -- By Universal 3-Neighbor Killer on both e and f, |delta X| <= 2 and |delta Y| <= 2.
  have hdX_hi : delta e f X ≤ 2 := by
    by_contra h; exact three_grid_nbrs_killer_f hm hn (by omega) hncf (by omega) hR
  have hdY_hi : delta e f Y ≤ 2 := by
    by_contra h; exact three_grid_nbrs_killer_f hm hn (by omega) hncf (by omega) (resolves_pair_symm hR)
  have hdX_lo : -2 ≤ delta e f X := by
    by_contra h; exact three_grid_nbrs_killer_e hm hn (by omega) hnce (by omega) hR
  have hdY_lo : -2 ≤ delta e f Y := by
    by_contra h; exact three_grid_nbrs_killer_e hm hn (by omega) hnce (by omega) (resolves_pair_symm hR)
  have hpX := delta_parity e f X
  have hpY := delta_parity e f Y
  have hXval : delta e f X = -2 ∨ delta e f X = 0 ∨ delta e f X = 2 := by omega
  have hYval : delta e f Y = -2 ∨ delta e f Y = 0 ∨ delta e f Y = 2 := by omega
  have hef' : 4 ≤ gridDistance (rot180 f) (rot180 e) := by
    rw [rot180_dist, gridDistance_comm]; exact hef
  have heven' : (gridDistance (rot180 f) (rot180 e) : ℤ) % 2 = 0 := by
    rw [rot180_dist, gridDistance_comm]; exact heven
  rcases hXval with hX | hX | hX <;> rcases hYval with hY | hY | hY
  · -- (-2, -2): rotate 180 deg to (2, 2)!
    exact o1c_both_two hm hn (rot180_stage1 h1) hef' heven'
      (fun h => hXY (rot180.injective h))
      (by rw [rot180_delta, hX]; norm_num) (by rw [rot180_delta, hY]; norm_num)
      (rot180_resolves_pair hR)
  · -- (-2, 0): rotate 180 deg to (0, 2)!
    exact o1b_zero_two hm hn (rot180_stage1 h1) hef' heven'
      (by rw [rot180_delta, hY]; norm_num) (by rw [rot180_delta, hX]; norm_num)
      (resolves_pair_symm (rot180_resolves_pair hR))
  · -- (-2, 2): swap X, Y!
    exact o1d_two_neg_two hm hn h1 hef heven hnce hncf hY hX (resolves_pair_symm hR)
  · -- (0, -2): rotate 180 deg to (0, 2)!
    exact o1b_zero_two hm hn (rot180_stage1 h1) hef' heven'
      (by rw [rot180_delta, hX]; norm_num) (by rw [rot180_delta, hY]; norm_num)
      (rot180_resolves_pair hR)
  · -- (0, 0): both normal! Neither is Q or S since |delta| >= 4.
    have hXQ : X ≠ cornerQ hm hn := by intro h; subst h; rw [delta_cornerQ hm hn h1] at hX; omega
    have hYQ : Y ≠ cornerQ hm hn := by intro h; subst h; rw [delta_cornerQ hm hn h1] at hY; omega
    have hXS : X ≠ cornerS hm hn := by intro h; subst h; rw [delta_cornerS hm hn h1] at hX; omega
    have hYS : Y ≠ cornerS hm hn := by intro h; subst h; rw [delta_cornerS hm hn h1] at hY; omega
    exact grid_normal_not_resolves hm hn
      (normal_aug_eq (by omega) (by omega))
      (normal_aug_eq (by omega) (by omega))
      ⟨hXQ, hYQ⟩ ⟨hXS, hYS⟩ hR
  · -- (0, 2): direct!
    exact o1b_zero_two hm hn h1 hef heven hX hY hR
  · -- (2, -2): direct!
    exact o1d_two_neg_two hm hn h1 hef heven hnce hncf hX hY hR
  · -- (2, 0): swap X, Y!
    exact o1b_zero_two hm hn h1 hef heven hY hX (resolves_pair_symm hR)
  · -- (2, 2): direct!
    exact o1c_both_two hm hn h1 hef heven hXY hX hY hR

/-! ### Section 6: Branch O2 (Odd gain, Stage2: e = Q, ¬IsCorner f, dx >= 2, dy - dx >= 4) -/

lemma o2_class_mid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f w : Vertex m n}
    (hfx_le : f.1.val + 2 < n) (hgap4 : (n - 1 - f.1.val) + 4 ≤ f.2.val)
    (hwb : w.1.val = 0 ∨ w.1.val + 1 = n ∨ w.2.val = 0 ∨ w.2.val + 1 = m)
    (hd1 : -2 ≤ delta (cornerQ hm hn) f w) (hd2 : delta (cornerQ hm hn) f w ≤ 2) :
    (w.1.val = 0 ∧ 1 ≤ w.2.val ∧ 2 * w.2.val + (n - 1 - f.1.val) ≤ f.2.val + 2 ∧
      f.2.val ≤ 2 * w.2.val + (n - 1 - f.1.val) + 2 ∧ w.2.val + 3 ≤ f.2.val) ∨
    (w.1.val + 1 = n ∧ 3 ≤ w.2.val ∧ 2 * w.2.val ≤ f.2.val + (n - 1 - f.1.val) + 2 ∧
      f.2.val + (n - 1 - f.1.val) ≤ 2 * w.2.val + 2 ∧ w.2.val + 1 ≤ f.2.val) := by
  have hw1 := w.1.isLt; have hw2 := w.2.isLt; have hf1 := f.1.isLt; have hf2 := f.2.isLt
  simp only [delta, gridDistance_eq, cornerQ, mkV] at hd1 hd2
  rcases hwb with h | h | h | h
  · left; omega
  · right; omega
  · omega
  · omega

lemma o2_mid_neg4 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f A B : Vertex m n} (h1 : Stage1 (cornerQ hm hn) f)
    (heven : (gridDistance (cornerQ hm hn) f : ℤ) % 2 = 0)
    (hfx_le : f.1.val + 2 < n) (hgap4 : (n - 1 - f.1.val) + 4 ≤ f.2.val)
    (hdA1 : -2 ≤ delta (cornerQ hm hn) f A) (hdA2 : delta (cornerQ hm hn) f A ≤ 2)
    (hdB : delta (cornerQ hm hn) f B ≤ -4) :
    ¬ Resolves (cornerQ hm hn) f {A, B} := by
  intro hRAB
  have hAb := on_boundary_of_resolves_pair hRAB
  have hBb := on_boundary_of_resolves_pair (resolves_pair_symm hRAB)
  have hf1 := f.1.isLt; have hf2 := f.2.isLt
  have hA1 := A.1.isLt; have hA2 := A.2.isLt; have hB1 := B.1.isLt; have hB2 := B.2.isLt
  have hn3 : 3 ≤ n := by omega
  have hm7 : 7 ≤ m := by omega
  rcases o2_class_mid hm hn hfx_le hgap4 hAb hdA1 hdA2 with
      ⟨hAx, hAy1, _, _, hAyf⟩ | ⟨hAx, hAy3, _, _, hAyf⟩
  · -- A on LEFT: C_Q = ((n-2, 0), (n-1, 1)) kills {A, B}!
    let u : Vertex m n := mkV (n - 2) 0 (by omega) (by omega)
    let v : Vertex m n := mkV (n - 1) 1 (by omega) (by omega)
    have hAuv : augmentedDistance (cornerQ hm hn) f u A = augmentedDistance (cornerQ hm hn) f v A := by
      have hAu : augmentedDistance (cornerQ hm hn) f u A = gridDistance u A := by
        by_cases h2' : delta (cornerQ hm hn) f A = 2
        · exact aug_eq_grid_of_delta_two_lt h1 h2' (by simp only [u, mkV]; omega)
        · by_cases hm2' : delta (cornerQ hm hn) f A = -2
          · rw [aug_of_delta_neg_two h1 hm2']
            simp only [u, cornerQ, mkV]; split_ifs <;> omega
          · exact normal_aug_eq (by omega) (by omega) u
      have hAv : augmentedDistance (cornerQ hm hn) f v A = gridDistance v A :=
        aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)
      rw [hAu, hAv]; simp only [gridDistance_eq, u, v, mkV]; omega
    have hBuv : augmentedDistance (cornerQ hm hn) f u B = augmentedDistance (cornerQ hm hn) f v B := by
      have hgu : gridDistance (cornerQ hm hn) u = 1 := by simp only [gridDistance_eq, cornerQ, u, mkV]; omega
      have hgv : gridDistance (cornerQ hm hn) v = 1 := by simp only [gridDistance_eq, cornerQ, v, mkV]; omega
      have tu := gridDistance_triangle B u (cornerQ hm hn)
      have tv := gridDistance_triangle B v (cornerQ hm hn)
      have c1 := gridDistance_comm u (cornerQ hm hn); have c2 := gridDistance_comm v (cornerQ hm hn)
      have c3 := gridDistance_comm B u; have c4 := gridDistance_comm B v
      have c5 := gridDistance_comm B f; have c6 := gridDistance_comm B (cornerQ hm hn)
      simp only [delta] at hdB
      simp only [augmentedDistance]; omega
    exact not_resolves_of_pair hRAB (u := u) (v := v)
      (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega)
      hAuv hBuv
  · -- A on RIGHT: A = (n-1, y1), 3 <= y1 <= f.y - 1!
    have hncA : ¬ IsCorner A := by intro hc; rcases hc.2 with h0 | hm1 <;> omega
    by_cases hdm2 : delta (cornerQ hm hn) f A = -2
    · exact pure_grid_3nbrs_kill hm hn hncA (fun v hv => by
        apply same_side_le (by omega)
        simp only [delta, gridDistance_eq, cornerQ, mkV] at hdm2 ⊢
        simp only [gridDistance_eq] at hv
        omega) hRAB
    · have hpA := delta_parity (cornerQ hm hn) f A
      have hA02 : delta (cornerQ hm hn) f A = 0 ∨ delta (cornerQ hm hn) f A = 2 := by omega
      have hAy_hi2 : 2 * A.2.val ≤ f.2.val + (n - 1 - f.1.val) := by
        simp only [delta, gridDistance_eq, cornerQ, mkV] at hA02; omega
      have hAy_lo2 : f.2.val + (n - 1 - f.1.val) ≤ 2 * A.2.val + 2 := by
        simp only [delta, gridDistance_eq, cornerQ, mkV] at hA02; omega
      have hAyf2 : A.2.val + 2 ≤ f.2.val := by omega
      let xD : Vertex m n := mkV (n - 1) (A.2.val + 1) (by omega) (by omega)
      let xL : Vertex m n := mkV (n - 2) A.2.val (by omega) hA2
      let xU : Vertex m n := mkV (n - 1) (A.2.val - 1) (by omega) (by omega)
      have hAD : augmentedDistance (cornerQ hm hn) f xD A = 1 := by
        rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one (by simp only [gridDistance_eq, xD, mkV]; omega)
      have hAL : augmentedDistance (cornerQ hm hn) f xL A = 1 := by
        rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one (by simp only [gridDistance_eq, xL, mkV]; omega)
      have hAU : augmentedDistance (cornerQ hm hn) f xU A = 1 := by
        rw [augmentedDistance_comm]; exact aug_eq_one_of_grid_eq_one (by simp only [gridDistance_eq, xU, mkV]; omega)
      have hBD : augmentedDistance (cornerQ hm hn) f xD B = gridDistance xD B := by
        apply same_side_le (by omega)
        simp only [delta, gridDistance_eq, cornerQ, xD, mkV]; omega
      have hBL : augmentedDistance (cornerQ hm hn) f xL B = gridDistance xL B := by
        apply same_side_le (by omega)
        simp only [delta, gridDistance_eq, cornerQ, xL, mkV]; omega
      by_cases hcase1 : B.1.val + 2 ≤ n ∧ A.2.val + 1 ≤ B.2.val
      · refine not_resolves_of_pair hRAB (u := xD) (v := xL) ?_ (hAD.trans hAL.symm) ?_
        · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [xD, xL, mkV] at this; omega
        · rw [hBD, hBL]; simp only [gridDistance_eq, xD, xL, mkV]; omega
      · have hBnotTop : B.2.val ≠ 0 := by
          intro h0; simp only [delta, gridDistance_eq, cornerQ, mkV] at hdB; omega
        have hBside : B.1.val + 1 = n ∨ (B.1.val = 0 ∧ B.2.val ≤ A.2.val) := by
          rcases hBb with h | h | h | h <;> omega
        have hBU : augmentedDistance (cornerQ hm hn) f xU B = gridDistance xU B := by
          have dUQ : gridDistance xU (cornerQ hm hn) = A.2.val - 1 := by
            simp only [gridDistance_eq, cornerQ, xU, mkV]; omega
          have dUf : gridDistance xU f = (n - 1 - f.1.val) + (f.2.val - (A.2.val - 1)) := by
            simp only [gridDistance_eq, xU, mkV]; omega
          rcases hBside with hBR | ⟨hBL', hByle⟩
          · have hBygt : A.2.val < B.2.val := by
              rw [delta_right h1 hBR] at hdB
              simp only [cornerQ, mkV] at hdB; omega
            have dUB : gridDistance xU B = B.2.val - (A.2.val - 1) := by
              simp only [gridDistance_eq, xU, mkV]; omega
            have dfB : gridDistance f B = (n - 1 - f.1.val) + ((f.2.val - B.2.val) + (B.2.val - f.2.val)) := by
              simp only [gridDistance_eq]; omega
            have dQB : gridDistance (cornerQ hm hn) B = B.2.val := by
              simp only [gridDistance_eq, cornerQ, mkV]; omega
            simp only [augmentedDistance, dUB, dUQ, dfB, dUf, dQB]; omega
          · have dUB : gridDistance xU B = (n - 1) + (A.2.val - 1 - B.2.val) ∨
                gridDistance xU B = (n - 1) + (B.2.val - (A.2.val - 1)) := by
              simp only [gridDistance_eq, xU, mkV]; omega
            have dfB : gridDistance f B = f.1.val + (f.2.val - B.2.val) := by
              simp only [gridDistance_eq]; omega
            have dQB : gridDistance (cornerQ hm hn) B = (n - 1) + B.2.val := by
              simp only [gridDistance_eq, cornerQ, mkV]; omega
            simp only [augmentedDistance, dUQ, dfB, dUf, dQB]
            rcases dUB with h | h <;> (rw [h]; omega)
        rcases hBside with hBR | ⟨hBLx, hByle⟩
        · have hBygt : A.2.val < B.2.val := by
            simp only [delta, gridDistance_eq, cornerQ, mkV] at hdB; omega
          refine not_resolves_of_pair hRAB (u := xU) (v := xL) ?_ (hAU.trans hAL.symm) ?_
          · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [xU, xL, mkV] at this; omega
          · rw [hBU, hBL]; simp only [gridDistance_eq, xU, xL, mkV]; omega
        · by_cases hBlt : B.2.val < A.2.val
          · refine not_resolves_of_pair hRAB (u := xU) (v := xL) ?_ (hAU.trans hAL.symm) ?_
            · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [xU, xL, mkV] at this; omega
            · rw [hBU, hBL]; simp only [gridDistance_eq, xU, xL, mkV]; omega
          · refine not_resolves_of_pair hRAB (u := xU) (v := xD) ?_ (hAU.trans hAD.symm) ?_
            · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [xU, xD, mkV] at this; omega
            · rw [hBU, hBD]; simp only [gridDistance_eq, xU, xD, mkV]; omega

lemma o2_both_mid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f X Y : Vertex m n} (h1 : Stage1 (cornerQ hm hn) f)
    (hfx_le : f.1.val + 2 < n) (hgap4 : (n - 1 - f.1.val) + 4 ≤ f.2.val)
    (hXY : X ≠ Y)
    (hdX1 : -2 ≤ delta (cornerQ hm hn) f X) (hdX2 : delta (cornerQ hm hn) f X ≤ 2)
    (hdY1 : -2 ≤ delta (cornerQ hm hn) f Y) (hdY2 : delta (cornerQ hm hn) f Y ≤ 2) :
    ¬ Resolves (cornerQ hm hn) f {X, Y} := by
  intro hR
  have hXb := on_boundary_of_resolves_pair hR
  have hYb := on_boundary_of_resolves_pair (resolves_pair_symm hR)
  have hf1 := f.1.isLt; have hf2 := f.2.isLt
  have hX1 := X.1.isLt; have hX2 := X.2.isLt; have hY1 := Y.1.isLt; have hY2 := Y.2.isLt
  have hn3 : 3 ≤ n := by omega
  have hm7 : 7 ≤ m := by omega
  have hXc := o2_class_mid hm hn hfx_le hgap4 hXb hdX1 hdX2
  have hYc := o2_class_mid hm hn hfx_le hgap4 hYb hdY1 hdY2
  have kill_LR : ∀ (A B : Vertex m n),
      -2 ≤ delta (cornerQ hm hn) f A → delta (cornerQ hm hn) f A ≤ 2 →
      -2 ≤ delta (cornerQ hm hn) f B → delta (cornerQ hm hn) f B ≤ 2 →
      A.1.val = 0 → 1 ≤ A.2.val → A.2.val + 3 ≤ f.2.val →
      B.1.val + 1 = n → 3 ≤ B.2.val → B.2.val + 1 ≤ f.2.val →
      A.2.val ≤ B.2.val → Resolves (cornerQ hm hn) f {A, B} → False := by
    intro A B hdA1 hdA2 hdB1 hdB2 hAx hAy1 hAyf hBx hBy3 hByf hABy hRAB
    have hA2 := A.2.isLt
    by_cases hlt : A.2.val < B.2.val
    · let u : Vertex m n := mkV 0 (A.2.val + 1) (by omega) (by omega)
      let v : Vertex m n := mkV 1 A.2.val (by omega) hA2
      refine not_resolves_of_pair hRAB (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · let u : Vertex m n := mkV 0 (A.2.val - 1) (by omega) (by omega)
      let v : Vertex m n := mkV 0 (A.2.val + 1) (by omega) (by omega)
      refine not_resolves_of_pair hRAB (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.2.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
  rcases hXc with ⟨hXx, hXy1, hXyhi, _, hXyf⟩ | ⟨hXx, hXy3, _, hXylo, hXyf⟩ <;>
  rcases hYc with ⟨hYx, hYy1, hYyhi, _, hYyf⟩ | ⟨hYx, hYy3, _, hYylo, hYyf⟩
  · let u : Vertex m n := mkV (n - 2) 0 (by omega) (by omega)
    let v : Vertex m n := mkV (n - 1) 1 (by omega) (by omega)
    have hL : ∀ w : Vertex m n, -2 ≤ delta (cornerQ hm hn) f w → delta (cornerQ hm hn) f w ≤ 2 →
        w.1.val = 0 → 1 ≤ w.2.val →
        augmentedDistance (cornerQ hm hn) f u w = augmentedDistance (cornerQ hm hn) f v w := by
      intro w hdw1 hdw2 hwx hwy
      have hu : augmentedDistance (cornerQ hm hn) f u w = gridDistance u w := by
        by_cases h2' : delta (cornerQ hm hn) f w = 2
        · exact aug_eq_grid_of_delta_two_lt h1 h2' (by simp only [u, mkV]; omega)
        · by_cases hm2' : delta (cornerQ hm hn) f w = -2
          · rw [aug_of_delta_neg_two h1 hm2']
            simp only [u, cornerQ, mkV]; split_ifs <;> omega
          · exact normal_aug_eq (by omega) (by omega) u
      have hv : augmentedDistance (cornerQ hm hn) f v w = gridDistance v w :=
        aug_eq_grid_of_strip h1 hdw1 hdw2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)
      rw [hu, hv]; simp only [gridDistance_eq, u, v, mkV]; omega
    exact not_resolves_of_pair hR (u := u) (v := v)
      (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega)
      (hL X hdX1 hdX2 hXx hXy1) (hL Y hdY1 hdY2 hYx hYy1)
  · exact kill_LR X Y hdX1 hdX2 hdY1 hdY2 hXx hXy1 hXyf hYx hYy3 hYyf (by omega) hR
  · exact kill_LR Y X hdY1 hdY2 hdX1 hdX2 hYx hYy1 hYyf hXx hXy3 hXyf (by omega) (resolves_pair_symm hR)
  · have kill_RR : ∀ (A B : Vertex m n),
        -2 ≤ delta (cornerQ hm hn) f A → delta (cornerQ hm hn) f A ≤ 2 →
        -2 ≤ delta (cornerQ hm hn) f B → delta (cornerQ hm hn) f B ≤ 2 →
        A.1.val + 1 = n → B.1.val + 1 = n → 3 ≤ A.2.val → A.2.val < B.2.val → B.2.val + 1 ≤ f.2.val →
        Resolves (cornerQ hm hn) f {A, B} → False := by
      intro A B hdA1 hdA2 hdB1 hdB2 hAx hBx hAy3 hABy hByf hRAB
      have hA2 := A.2.isLt
      let u : Vertex m n := mkV (n - 1) (A.2.val - 1) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 2) A.2.val (by omega) hA2
      refine not_resolves_of_pair hRAB (u := u) (v := v) ?_ ?_ ?_
      · intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega
      · rw [aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdA1 hdA2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [u, cornerQ, mkV]; omega) (by simp only [u, mkV]; omega),
            aug_eq_grid_of_strip h1 hdB1 hdB2 (by simp only [v, cornerQ, mkV]; omega) (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
    by_cases hlt : X.2.val < Y.2.val
    · exact kill_RR X Y hdX1 hdX2 hdY1 hdY2 hXx hYx hXy3 hlt hYyf hR
    · have hgt : Y.2.val < X.2.val := by
        by_contra h; apply hXY; ext <;> omega
      exact kill_RR Y X hdY1 hdY2 hdX1 hdX2 hYx hXx hYy3 hgt hXyf (resolves_pair_symm hR)

lemma branch_odd_one_corner {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h2 : Stage2 hm hn e f) (hncf : ¬ IsCorner f)
    (heven : (gridDistance e f : ℤ) % 2 = 0)
    (hdx2 : 2 ≤ xGap e f) (hgap4 : xGap e f + 4 ≤ yGap e f) (hXY : X ≠ Y) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have h1 := h2.1
  have heQ := h2.2
  subst heQ
  have hxg := xGap_stage1 h1
  have hyg := yGap_stage1 h1
  have hd := gridDistance_ef_stage1 h1
  rw [hxg] at hdx2 hgap4
  rw [hyg] at hgap4
  have hgd : gridDistance (cornerQ hm hn) f = (n - 1 - f.1.val) + f.2.val := by
    rw [hd]; simp only [cornerQ, mkV]; omega
  simp only [cornerQ, mkV] at hdx2 hgap4
  have hf1 := f.1.isLt; have hf2 := f.2.isLt
  have hfx_le : f.1.val + 2 < n := by omega
  have hgap4' : (n - 1 - f.1.val) + 4 ≤ f.2.val := by omega
  have hef : 8 ≤ gridDistance (cornerQ hm hn) f := by omega
  have hdX_hi : delta (cornerQ hm hn) f X ≤ 2 := by
    by_contra h; exact three_grid_nbrs_killer_f hm hn (by omega) hncf (by omega) hR
  have hdY_hi : delta (cornerQ hm hn) f Y ≤ 2 := by
    by_contra h; exact three_grid_nbrs_killer_f hm hn (by omega) hncf (by omega) (resolves_pair_symm hR)
  have hpX := delta_parity (cornerQ hm hn) f X
  have hpY := delta_parity (cornerQ hm hn) f Y
  by_cases hboth : delta (cornerQ hm hn) f X ≤ -4 ∧ delta (cornerQ hm hn) f Y ≤ -4
  · let u : Vertex m n := mkV (n - 2) 0 (by omega) (by omega)
    let v : Vertex m n := mkV (n - 1) 1 (by omega) (by omega)
    have hval : ∀ w : Vertex m n, delta (cornerQ hm hn) f w ≤ -4 →
        augmentedDistance (cornerQ hm hn) f u w = gridDistance w f + 2 ∧
        augmentedDistance (cornerQ hm hn) f v w = gridDistance w f + 2 := by
      intro w hdw
      have hgu : gridDistance (cornerQ hm hn) u = 1 := by simp only [gridDistance_eq, cornerQ, u, mkV]; omega
      have hgv : gridDistance (cornerQ hm hn) v = 1 := by simp only [gridDistance_eq, cornerQ, v, mkV]; omega
      have tu := gridDistance_triangle w u (cornerQ hm hn)
      have tv := gridDistance_triangle w v (cornerQ hm hn)
      have c1 := gridDistance_comm u (cornerQ hm hn); have c2 := gridDistance_comm v (cornerQ hm hn)
      have c3 := gridDistance_comm w u; have c4 := gridDistance_comm w v
      have c5 := gridDistance_comm w f; have c6 := gridDistance_comm w (cornerQ hm hn)
      simp only [delta] at hdw; simp only [augmentedDistance]; exact ⟨by omega, by omega⟩
    exact not_resolves_of_pair hR (u := u) (v := v)
      (by intro h; have := congrArg (fun p : Vertex m n => p.1.val) h; simp only [u, v, mkV] at this; omega)
      ((hval X hboth.1).1.trans (hval X hboth.1).2.symm)
      ((hval Y hboth.2).1.trans (hval Y hboth.2).2.symm)
  by_cases hdX_lo : delta (cornerQ hm hn) f X ≤ -4
  · exact o2_mid_neg4 hm hn h1 heven hfx_le hgap4' (by omega) hdY_hi hdX_lo (resolves_pair_symm hR)
  by_cases hdY_lo : delta (cornerQ hm hn) f Y ≤ -4
  · exact o2_mid_neg4 hm hn h1 heven hfx_le hgap4' (by omega) hdX_hi hdY_lo hR
  exact o2_both_mid hm hn h1 hfx_le hgap4' hXY (by omega) hdX_hi (by omega) hdY_hi hR

/-! ### Section 7: Stage 1 glue and top-level theorem lower_bound_three -/

lemma not_resolves_pair_stage1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f X Y : Vertex m n} (h1 : Stage1 e f)
    (hpred : 3 ≤ predictedDimension e f) (hXY : X ≠ Y) :
    ¬ Resolves e f {X, Y} := by
  intro hR
  have hxg := xGap_stage1 h1
  have hyg := yGap_stage1 h1
  have hgd := gridDistance_ef_stage1 h1
  have hxy : xGap e f ≤ yGap e f := by rcases h1 with ⟨_, _, _, _⟩; omega
  have hgd2 : 2 ≤ gridDistance e f := h1.2.2.2
  -- Show 3 <= gridDistance e f (if gridDistance = 2 then gain = 1 so predictedDimension = 2)
  have hef3 : 3 ≤ gridDistance e f := by
    by_contra hlt
    have hgd_eq2 : gridDistance e f = 2 := by omega
    have hpred2 : predictedDimension e f = 2 := by
      simp only [predictedDimension]
      have hdxdy : (xGap e f : ℤ) + (yGap e f : ℤ) - 1 = 1 := by omega
      have h4 : ¬ (¬ IsCorner e ∧ ¬ IsCorner f ∧ 0 < |(yGap e f : ℤ) - (xGap e f : ℤ)| - 1 ∧
          Even (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) ∧
          (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) / 2 + 2 ≤ min (xGap e f : ℤ) (yGap e f : ℤ)) := by
        intro ⟨_, _, hpos, _, hle⟩
        rw [abs_of_nonneg (by omega)] at hpos hle
        rw [min_eq_left (by omega)] at hle
        omega
      rw [if_neg h4, if_pos (Or.inl hdxdy)]
    omega
  by_cases hodd : (gridDistance e f : ℤ) % 2 = 1
  · exact branch_even_gain hm hn h1 hef3 hodd hXY hR
  · have heven : (gridDistance e f : ℤ) % 2 = 0 := by omega
    have hef4 : 4 ≤ gridDistance e f := by omega
    by_cases hc : IsCorner e ∨ IsCorner f
    · -- Since gain is odd and at least one endpoint is a corner, 3 <= predictedDimension forces:
      -- ¬(IsCorner e ∧ IsCorner f), 2 <= xGap e f, and xGap e f + 4 <= yGap e f!
      have hnotboth : ¬ (IsCorner e ∧ IsCorner f) := by
        intro hboth
        have hpred2 : predictedDimension e f = 2 := by
          simp only [predictedDimension]
          have h4 : ¬ (¬ IsCorner e ∧ ¬ IsCorner f ∧ 0 < |(yGap e f : ℤ) - (xGap e f : ℤ)| - 1 ∧
              Even (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) ∧
              (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) / 2 + 2 ≤ min (xGap e f : ℤ) (yGap e f : ℤ)) := by
            intro h; exact h.1 hboth.1
          have hodd_g : Odd ((xGap e f : ℤ) + (yGap e f : ℤ) - 1) := by
            refine ⟨(gridDistance e f : ℤ) / 2 - 1, ?_⟩; omega
          rw [if_neg h4, if_pos (Or.inr ⟨hodd_g, Or.inr hboth⟩)]
        omega
      have hdx2_and_gap4 : 2 ≤ xGap e f ∧ xGap e f + 4 ≤ yGap e f := by
        by_contra hbad
        have hpred2 : predictedDimension e f = 2 := by
          simp only [predictedDimension]
          have h4 : ¬ (¬ IsCorner e ∧ ¬ IsCorner f ∧ 0 < |(yGap e f : ℤ) - (xGap e f : ℤ)| - 1 ∧
              Even (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) ∧
              (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) / 2 + 2 ≤ min (xGap e f : ℤ) (yGap e f : ℤ)) := by
            intro h; rcases hc with hce | hcf; exact h.1 hce; exact h.2.1 hcf
          have hodd_g : Odd ((xGap e f : ℤ) + (yGap e f : ℤ) - 1) := by
            refine ⟨(gridDistance e f : ℤ) / 2 - 1, ?_⟩; omega
          have habs : |(yGap e f : ℤ) - (xGap e f : ℤ)| = (yGap e f : ℤ) - (xGap e f : ℤ) :=
            abs_of_nonneg (by omega)
          have hcond : |(yGap e f : ℤ) - (xGap e f : ℤ)| - 1 ≤ 1 ∨
              (3 ≤ |(yGap e f : ℤ) - (xGap e f : ℤ)| - 1 ∧
               ((xGap e f : ℤ) + (yGap e f : ℤ) - 1) - (|(yGap e f : ℤ) - (xGap e f : ℤ)| - 1) ≤ 2) := by
            rw [habs]; omega
          rw [if_neg h4, if_pos (Or.inr ⟨hodd_g, Or.inl ⟨hcond, hc⟩⟩)]
        omega
      -- Use exists_stage2 to reduce to e' = cornerQ hm hn and ¬IsCorner f'!
      obtain ⟨φ, e', f', hst2, hxg', hyg', hcf', _, hres⟩ := exists_stage2 hm hn h1 hc
      have hncf' : ¬ IsCorner f' := by rw [hcf']; exact hnotboth
      have heven' : (gridDistance e' f' : ℤ) % 2 = 0 := by
        rw [gridDistance, hxg', hyg']; omega
      have hR' : Resolves e' f' {φ X, φ Y} := by
        rw [hres]
        have hmap : ({φ X, φ Y} : Finset (Vertex m n)).map φ.symm.toEmbedding = {X, Y} := by
          ext v; simp
        rwa [hmap]
      exact branch_odd_one_corner hm hn hst2 hncf' heven'
        (by omega) (by omega) (fun h => hXY (φ.injective h)) hR'
    · have hnce : ¬ IsCorner e := fun h => hc (Or.inl h)
      have hncf : ¬ IsCorner f := fun h => hc (Or.inr h)
      exact branch_odd_no_corner hm hn h1 hef4 heven hnce hncf hXY hR

/-- Main exported lower bound: whenever predictedDimension e f >= 3, every resolving set has card >= 3. -/
theorem lower_bound_three (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (hef : 2 ≤ gridDistance e f)
    (hpred : 3 ≤ predictedDimension e f)
    (S : Finset (Vertex m n)) (hR : Resolves e f S) :
    3 ≤ S.card := by
  have hge2 := dim_ge_two m n hm hn e f S hR
  by_contra hlt
  have hcard2 : S.card = 2 := by omega
  obtain ⟨m', n', hm', hn', φ, e', f', hst, hpred', hres⟩ := exists_stage1 hm hn e f hef
  let S' := S.map φ.toEmbedding
  have hmap : S'.map φ.symm.toEmbedding = S := by ext v; simp [S']
  have hR' : Resolves e' f' S' := (hres S').mpr (by rw [hmap]; exact hR)
  have hcard2' : S'.card = 2 := by rw [Finset.card_map]; exact hcard2
  obtain ⟨X, Y, hXY, hS'eq⟩ := Finset.card_eq_two.mp hcard2'
  rw [hS'eq] at hR'
  exact not_resolves_pair_stage1 hm' hn' hst (by omega) hXY hR'

end GridMD.LB3


-- === LowerBound4Core.lean ===

namespace GridMD.LB4

open OMA.S_arxiv_2010_11023 GridMD
open scoped Classical

/-! ### Core definitions for LowerBound4 -/

def dxVal {m n : ℕ} (e f : Vertex m n) : ℕ := e.1.val - f.1.val

def dyVal {m n : ℕ} (e f : Vertex m n) : ℕ := f.2.val - e.2.val

def tVal {m n : ℕ} (e f : Vertex m n) : ℕ := (dyVal e f - dxVal e f - 1) / 2

def a1Val {m n : ℕ} (e f : Vertex m n) : ℕ := e.2.val + tVal e f

def b1Val {m n : ℕ} (e f : Vertex m n) : ℕ := a1Val e f + dxVal e f

def hXVal {m n : ℕ} (e f X : Vertex m n) : ℕ :=
  (gridDistance e X - gridDistance f X - 1) / 2

def hYVal {m n : ℕ} (e f Y : Vertex m n) : ℕ :=
  (gridDistance f Y - gridDistance e Y - 1) / 2

def yHx {m n : ℕ} (e f X : Vertex m n) : ℕ := e.2.val + hXVal e f X - 1

def yLy {m n : ℕ} (e f Y : Vertex m n) : ℕ := f.2.val - hYVal e f Y + 1

/-- Canonical Stage-1 hypotheses when predictedDimension e f = 4. -/
structure LB4Hyp {m n : ℕ} (e f : Vertex m n) : Prop where
  hm : 2 ≤ m
  hn : 2 ≤ n
  hstage : Stage1 e f
  hne : ¬ OMA.S_arxiv_2010_11023.IsCorner e
  hnf : ¬ OMA.S_arxiv_2010_11023.IsCorner f
  ht : 1 ≤ tVal e f
  hdy : dyVal e f = dxVal e f + 2 * tVal e f + 1
  hdx : tVal e f + 2 ≤ dxVal e f

/-- Extract LB4Hyp from Stage1 and predictedDimension e f = 4. -/
lemma LB4Hyp.of_predictedDimension {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e f : Vertex m n} (hst : Stage1 e f) (h4 : predictedDimension e f = 4) :
    LB4Hyp e f := by
  have hx : xGap e f = dxVal e f := xGap_stage1 hst
  have hy : yGap e f = dyVal e f := yGap_stage1 hst
  have hcond : ¬ OMA.S_arxiv_2010_11023.IsCorner e ∧
      ¬ OMA.S_arxiv_2010_11023.IsCorner f ∧
      0 < |(dyVal e f : ℤ) - (dxVal e f : ℤ)| - 1 ∧
      Even (|(dyVal e f : ℤ) - (dxVal e f : ℤ)| - 1) ∧
      (|(dyVal e f : ℤ) - (dxVal e f : ℤ)| - 1) / 2 + 2 ≤
        min (dxVal e f : ℤ) (dyVal e f : ℤ) := by
    by_contra hnot
    simp only [predictedDimension, hx, hy] at h4
    rw [if_neg hnot] at h4
    split_ifs at h4 <;> omega
  rcases hcond with ⟨hne, hnf, hpos, heven, hmin⟩
  have hle : dxVal e f ≤ dyVal e f := hst.2.2.1
  have habs : |(dyVal e f : ℤ) - (dxVal e f : ℤ)| = (dyVal e f : ℤ) - (dxVal e f : ℤ) :=
    abs_of_nonneg (by omega)
  rw [habs] at hpos heven hmin
  rcases heven with ⟨k, hk⟩
  have htv : tVal e f = k.toNat := by
    simp only [tVal]; omega
  refine ⟨hm, hn, hst, hne, hnf, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hmin' : ((dyVal e f : ℤ) - (dxVal e f : ℤ) - 1) / 2 + 2 ≤ (dxVal e f : ℤ) :=
      le_trans hmin (min_le_left _ _)
    omega

/-! ### Immediate coordinate consequences of LB4Hyp -/

lemma LB4Hyp.fx_le_ex {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    f.1.val ≤ e.1.val := H.hstage.2.1

lemma LB4Hyp.ey_le_fy {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    e.2.val ≤ f.2.val := H.hstage.1

lemma LB4Hyp.dx_ge_three {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    3 ≤ dxVal e f := by
  have := H.ht; have := H.hdx; omega

lemma LB4Hyp.dy_ge_six {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    6 ≤ dyVal e f := by
  have := H.ht; have := H.hdx; have := H.hdy; omega

lemma LB4Hyp.fx_add_dx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    f.1.val + dxVal e f = e.1.val := by
  have := H.fx_le_ex; simp only [dxVal]; omega

lemma LB4Hyp.ey_add_dy {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    e.2.val + dyVal e f = f.2.val := by
  have := H.ey_le_fy; simp only [dyVal]; omega

lemma LB4Hyp.n_ge_four {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) : 4 ≤ n := by
  have := H.dx_ge_three; have := H.fx_add_dx; have := e.1.isLt; omega

lemma LB4Hyp.m_ge_seven {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) : 7 ≤ m := by
  have := H.dy_ge_six; have := H.ey_add_dy; have := f.2.isLt; omega

lemma LB4Hyp.b1_eq {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    b1Val e f + tVal e f + 1 = f.2.val := by
  have := H.ey_add_dy; have := H.hdy; simp only [b1Val, a1Val]; omega

lemma LB4Hyp.band_bounds {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    e.2.val + 1 ≤ a1Val e f ∧
    a1Val e f + tVal e f + 2 ≤ b1Val e f ∧
    a1Val e f + 3 ≤ b1Val e f ∧
    b1Val e f + 2 ≤ f.2.val := by
  have h1 := H.ht; have h2 := H.hdx; have h3 := H.b1_eq
  simp only [a1Val, b1Val] at h3 ⊢; omega

lemma LB4Hyp.gridDistance_ef {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    gridDistance e f = 2 * dxVal e f + 2 * tVal e f + 1 := by
  have h1 := gridDistance_ef_stage1 H.hstage
  have h2 := H.hdy
  simp only [dxVal, dyVal] at h2 ⊢
  omega

lemma LB4Hyp.e_not_corner_coords {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    e.1.val + 1 < n ∨ 0 < e.2.val := by
  have hne := H.hne
  unfold OMA.S_arxiv_2010_11023.IsCorner at hne
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six; have hey := H.ey_add_dy
  by_contra h
  apply hne
  exact ⟨Or.inr (by omega), Or.inl (by omega)⟩

lemma LB4Hyp.f_not_corner_coords {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    0 < f.1.val ∨ f.2.val + 1 < m := by
  have hnf := H.hnf
  unfold OMA.S_arxiv_2010_11023.IsCorner at hnf
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six; have hey := H.ey_add_dy
  by_contra h
  apply hnf
  exact ⟨Or.inl (by omega), Or.inr (by omega)⟩

/-! ### Target predicate NotResolved3 and unit-square witness builders -/

def NotResolved3 {m n : ℕ} (e f A B C : Vertex m n) : Prop :=
  ∃ u v : Vertex m n, u ≠ v ∧
    augmentedDistance e f u A = augmentedDistance e f v A ∧
    augmentedDistance e f u B = augmentedDistance e f v B ∧
    augmentedDistance e f u C = augmentedDistance e f v C

lemma NotResolved3.symm12 {m n : ℕ} {e f A B C : Vertex m n}
    (h : NotResolved3 e f A B C) : NotResolved3 e f B A C := by
  rcases h with ⟨u, v, huv, hA, hB, hC⟩
  exact ⟨u, v, huv, hB, hA, hC⟩

lemma NotResolved3.symm23 {m n : ℕ} {e f A B C : Vertex m n}
    (h : NotResolved3 e f A B C) : NotResolved3 e f A C B := by
  rcases h with ⟨u, v, huv, hA, hB, hC⟩
  exact ⟨u, v, huv, hA, hC, hB⟩

lemma NotResolved3.symm13 {m n : ℕ} {e f A B C : Vertex m n}
    (h : NotResolved3 e f A B C) : NotResolved3 e f C B A := by
  rcases h with ⟨u, v, huv, hA, hB, hC⟩
  exact ⟨u, v, huv, hC, hB, hA⟩

lemma not_resolves_of_notResolved3 {m n : ℕ} {e f A B C : Vertex m n}
    (h : NotResolved3 e f A B C) {S : Finset (Vertex m n)}
    (hS : ∀ w ∈ S, w = A ∨ w = B ∨ w = C) : ¬ Resolves e f S := by
  intro hres
  rcases h with ⟨u, v, huv, hA, hB, hC⟩
  obtain ⟨w, hwS, hne⟩ := hres u v huv
  rcases hS w hwS with rfl | rfl | rfl
  · exact hne hA
  · exact hne hB
  · exact hne hC

lemma four_le_card_of_all_notResolved3 {m n : ℕ} {e f : Vertex m n}
    (hall : ∀ A B C : Vertex m n, NotResolved3 e f A B C)
    (S : Finset (Vertex m n)) (hS : Resolves e f S) : 4 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 3 := by omega
  have hex : ∃ A B C : Vertex m n, ∀ w ∈ S, w = A ∨ w = B ∨ w = C := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · refine ⟨e, e, e, ?_⟩
      intro w hw
      have hemp : S = ∅ := Finset.card_eq_zero.mp h0
      rw [hemp] at hw; exact False.elim (Finset.notMem_empty w hw)
    · obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
      let S1 := S.erase A
      have hc1 : S1.card ≤ 2 := by
        have := Finset.card_erase_of_mem hA; simp only [S1]; omega
      rcases Nat.eq_zero_or_pos S1.card with h1 | hpos1
      · refine ⟨A, A, A, ?_⟩
        intro w hw
        by_cases hwA : w = A
        · exact Or.inl hwA
        · have hw1 : w ∈ S1 := Finset.mem_erase.mpr ⟨hwA, hw⟩
          rw [Finset.card_eq_zero.mp h1] at hw1
          exact False.elim (Finset.notMem_empty w hw1)
      · obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos1
        let S2 := S1.erase B
        have hc2 : S2.card ≤ 1 := by
          have := Finset.card_erase_of_mem hB; simp only [S2]; omega
        rcases Nat.eq_zero_or_pos S2.card with h2 | hpos2
        · refine ⟨A, B, B, ?_⟩
          intro w hw
          by_cases hwA : w = A
          · exact Or.inl hwA
          · by_cases hwB : w = B
            · exact Or.inr (Or.inl hwB)
            · have hw2 : w ∈ S2 := Finset.mem_erase.mpr ⟨hwB, Finset.mem_erase.mpr ⟨hwA, hw⟩⟩
              rw [Finset.card_eq_zero.mp h2] at hw2
              exact False.elim (Finset.notMem_empty w hw2)
        · obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos2
          have hS2 : S2 = {C} := by
            have hc2eq : S2.card = 1 := by omega
            obtain ⟨C', hC'⟩ := Finset.card_eq_one.mp hc2eq
            rw [hC'] at hC
            have : C = C' := Finset.mem_singleton.mp hC
            subst this; exact hC'
          refine ⟨A, B, C, ?_⟩
          intro w hw
          by_cases hwA : w = A
          · exact Or.inl hwA
          · by_cases hwB : w = B
            · exact Or.inr (Or.inl hwB)
            · have hw2 : w ∈ S2 := Finset.mem_erase.mpr ⟨hwB, Finset.mem_erase.mpr ⟨hwA, hw⟩⟩
              rw [hS2, Finset.mem_singleton] at hw2
              exact Or.inr (Or.inr hw2)
  obtain ⟨A, B, C, hcov⟩ := hex
  exact not_resolves_of_notResolved3 (hall A B C) hcov hS

def Dp {m n : ℕ} (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m) : Vertex m n × Vertex m n :=
  (mkV (x + 1) y hx (by omega), mkV x (y + 1) (by omega) hy)

def Dm {m n : ℕ} (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m) : Vertex m n × Vertex m n :=
  (mkV x y (by omega) (by omega), mkV (x + 1) (y + 1) hx hy)

lemma Dp_ne {m n : ℕ} (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m) :
    (Dp x y hx hy).1 ≠ (Dp x y hx hy).2 := by
  intro h
  have h1 := congrArg (fun p : Vertex m n => p.1.val) h
  simp only [Dp, mkV] at h1; omega

lemma Dm_ne {m n : ℕ} (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m) :
    (Dm x y hx hy).1 ≠ (Dm x y hx hy).2 := by
  intro h
  have h1 := congrArg (fun p : Vertex m n => p.1.val) h
  simp only [Dm, mkV] at h1; omega

lemma notResolved3_of_Dp {m n : ℕ} {e f A B C : Vertex m n}
    (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m)
    (hA : augmentedDistance e f (Dp x y hx hy).1 A = augmentedDistance e f (Dp x y hx hy).2 A)
    (hB : augmentedDistance e f (Dp x y hx hy).1 B = augmentedDistance e f (Dp x y hx hy).2 B)
    (hC : augmentedDistance e f (Dp x y hx hy).1 C = augmentedDistance e f (Dp x y hx hy).2 C) :
    NotResolved3 e f A B C :=
  ⟨(Dp x y hx hy).1, (Dp x y hx hy).2, Dp_ne x y hx hy, hA, hB, hC⟩

lemma notResolved3_of_Dm {m n : ℕ} {e f A B C : Vertex m n}
    (x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < m)
    (hA : augmentedDistance e f (Dm x y hx hy).1 A = augmentedDistance e f (Dm x y hx hy).2 A)
    (hB : augmentedDistance e f (Dm x y hx hy).1 B = augmentedDistance e f (Dm x y hx hy).2 B)
    (hC : augmentedDistance e f (Dm x y hx hy).1 C = augmentedDistance e f (Dm x y hx hy).2 C) :
    NotResolved3 e f A B C :=
  ⟨(Dm x y hx hy).1, (Dm x y hx hy).2, Dm_ne x y hx hy, hA, hB, hC⟩

/-! ### 180-degree rotational symmetry rotV -/

def rotV {m n : ℕ} : Vertex m n ≃ Vertex m n := flipX.trans flipY

lemma rotV_x {m n : ℕ} (v : Vertex m n) : (rotV v).1.val = n - 1 - v.1.val := rfl

lemma rotV_y {m n : ℕ} (v : Vertex m n) : (rotV v).2.val = m - 1 - v.2.val := rfl

lemma gridDistance_rotV {m n : ℕ} (u v : Vertex m n) :
    gridDistance (rotV u) (rotV v) = gridDistance u v := by
  simp only [rotV, Equiv.trans_apply, gridDistance_flipY, gridDistance_flipX]

lemma augmentedDistance_rotV {m n : ℕ} (e f u v : Vertex m n) :
    augmentedDistance (rotV f) (rotV e) (rotV u) (rotV v) = augmentedDistance e f u v := by
  simp only [augmentedDistance, gridDistance_rotV]
  omega

lemma isCorner_rotV {m n : ℕ} (v : Vertex m n) :
    OMA.S_arxiv_2010_11023.IsCorner (rotV v) ↔ OMA.S_arxiv_2010_11023.IsCorner v := by
  simp only [rotV, Equiv.trans_apply, isCorner_flipY, isCorner_flipX]

lemma RE_rotV_iff {m n : ℕ} (e f u : Vertex m n) :
    RE (rotV f) (rotV e) (rotV u) ↔ RF e f u := by
  simp only [RE, RF, gridDistance_rotV]

lemma RF_rotV_iff {m n : ℕ} (e f u : Vertex m n) :
    RF (rotV f) (rotV e) (rotV u) ↔ RE e f u := by
  simp only [RE, RF, gridDistance_rotV]

lemma isNormal_rotV_iff {m n : ℕ} (e f u : Vertex m n) :
    IsNormal (rotV f) (rotV e) (rotV u) ↔ IsNormal e f u := by
  simp only [IsNormal, RE_rotV_iff, RF_rotV_iff]; tauto

lemma LB4Hyp.rot180 {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) :
    LB4Hyp (rotV f) (rotV e) := by
  have he1 := e.1.isLt; have hf1 := f.1.isLt; have he2 := e.2.isLt; have hf2 := f.2.isLt
  have hfx := H.fx_le_ex; have hey := H.ey_le_fy
  have hdx' : dxVal (rotV f) (rotV e) = dxVal e f := by
    simp only [dxVal, rotV_x]; omega
  have hdy' : dyVal (rotV f) (rotV e) = dyVal e f := by
    simp only [dyVal, rotV_y]; omega
  have ht' : tVal (rotV f) (rotV e) = tVal e f := by
    simp only [tVal, hdx', hdy']
  refine ⟨H.hm, H.hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [rotV_y]; omega
    · simp only [rotV_x]; omega
    · simp only [rotV_x, rotV_y]; have := H.hstage.2.2.1; omega
    · rw [gridDistance_rotV, gridDistance_comm]; exact H.hstage.2.2.2
  · rw [isCorner_rotV]; exact H.hnf
  · rw [isCorner_rotV]; exact H.hne
  · rw [ht']; exact H.ht
  · rw [hdy', hdx', ht']; exact H.hdy
  · rw [ht', hdx']; exact H.hdx

lemma notResolved3_of_rot180 {m n : ℕ} {e f A B C : Vertex m n}
    (h : NotResolved3 (rotV f) (rotV e) (rotV A) (rotV B) (rotV C)) :
    NotResolved3 e f A B C := by
  rcases h with ⟨u', v', huv', hA, hB, hC⟩
  let u := rotV.symm u'
  let v := rotV.symm v'
  have hu : rotV u = u' := Equiv.apply_symm_apply rotV u'
  have hv : rotV v = v' := Equiv.apply_symm_apply rotV v'
  refine ⟨u, v, fun heq => huv' (by rw [← hu, ← hv, heq]), ?_, ?_, ?_⟩
  · rw [← augmentedDistance_rotV e f u A, ← augmentedDistance_rotV e f v A, hu, hv]; exact hA
  · rw [← augmentedDistance_rotV e f u B, ← augmentedDistance_rotV e f v B, hu, hv]; exact hB
  · rw [← augmentedDistance_rotV e f u C, ← augmentedDistance_rotV e f v C, hu, hv]; exact hC

/-! ### Lemma H1: Bipartite parity and 3-neighbor pigeonhole -/

lemma adist_parity {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) (u v : Vertex m n) :
    ((augmentedDistance e f u v : ℤ) - (gridDistance u v : ℤ)) % 2 = 0 := by
  have hef := H.gridDistance_ef
  have p1 := gridDistance_parity u v
  have p2 := gridDistance_parity u e
  have p3 := gridDistance_parity f v
  have p4 := gridDistance_parity u f
  have p5 := gridDistance_parity e v
  have p6 := gridDistance_parity e f
  have hcase : augmentedDistance e f u v = gridDistance u v ∨
      augmentedDistance e f u v = gridDistance u e + 1 + gridDistance f v ∨
      augmentedDistance e f u v = gridDistance u f + 1 + gridDistance e v := by
    simp only [augmentedDistance]; omega
  rcases hcase with h | h | h <;> omega

lemma adist_triangle_one {m n : ℕ} (e f : Vertex m n) {u v : Vertex m n}
    (huv : gridDistance u v = 1) (W : Vertex m n) :
    augmentedDistance e f u W ≤ augmentedDistance e f v W + 1 := by
  have t1 := gridDistance_triangle u v W
  have t2 := gridDistance_triangle u v e
  have t3 := gridDistance_triangle u v f
  simp only [augmentedDistance]
  omega

lemma adist_adj_two_vals {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u v : Vertex m n} (huv : gridDistance u v = 1) (W : Vertex m n) :
    augmentedDistance e f u W = augmentedDistance e f v W + 1 ∨
    augmentedDistance e f v W = augmentedDistance e f u W + 1 := by
  have h1 := adist_triangle_one e f huv W
  have h2 := adist_triangle_one e f (by rw [gridDistance_comm]; exact huv) W
  have p1 := adist_parity H u W
  have p2 := adist_parity H v W
  have pg1 := gridDistance_parity u W
  have pg2 := gridDistance_parity v W
  have pg3 := gridDistance_parity u v
  omega

lemma pigeonhole_three_nbrs {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {v u1 u2 u3 : Vertex m n}
    (h1 : gridDistance u1 v = 1) (h2 : gridDistance u2 v = 1) (h3 : gridDistance u3 v = 1)
    (W : Vertex m n) :
    augmentedDistance e f u1 W = augmentedDistance e f u2 W ∨
    augmentedDistance e f u1 W = augmentedDistance e f u3 W ∨
    augmentedDistance e f u2 W = augmentedDistance e f u3 W := by
  have c1 := adist_adj_two_vals H h1 W
  have c2 := adist_adj_two_vals H h2 W
  have c3 := adist_adj_two_vals H h3 W
  omega

/-! ### Lemma H2: Exact coordinate characterization of N, RE, RF -/

lemma gridDistance_diff_odd {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f) (u : Vertex m n) :
    ((gridDistance u e : ℤ) - (gridDistance u f : ℤ)) % 2 = 1 ∨
    ((gridDistance u e : ℤ) - (gridDistance u f : ℤ)) % 2 = -1 := by
  have hef := H.gridDistance_ef
  have p1 := gridDistance_parity u e
  have p2 := gridDistance_parity u f
  have p3 := gridDistance_parity e f
  omega

lemma normal_coords {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u : Vertex m n} (hu : IsNormal e f u) :
    a1Val e f ≤ u.2.val ∧
    u.2.val ≤ b1Val e f + 1 ∧
    (u.1.val ≤ f.1.val → u.2.val ≤ a1Val e f + 1) ∧
    (f.1.val ≤ u.1.val → u.1.val ≤ e.1.val →
      u.2.val = a1Val e f + (u.1.val - f.1.val) ∨
      u.2.val = a1Val e f + (u.1.val - f.1.val) + 1) ∧
    (e.1.val ≤ u.1.val → b1Val e f ≤ u.2.val) := by
  have h1 : gridDistance u e ≤ gridDistance u f + 1 := by
    have := hu.1; simp only [RE] at this; omega
  have h2 : gridDistance u f ≤ gridDistance u e + 1 := by
    have := hu.2; simp only [RF] at this; omega
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have ht := H.ht
  have hdx := H.hdx
  simp only [gridDistance_eq] at h1 h2
  simp only [a1Val, b1Val, dxVal, dyVal] at hfx hdy hey hb1 hdx ⊢
  omega

lemma normal_lt_ex {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u : Vertex m n} (hu : IsNormal e f u) (hx : u.1.val < e.1.val) :
    u.2.val ≤ b1Val e f := by
  have hc := normal_coords H hu
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  by_cases hxf : u.1.val ≤ f.1.val
  · have := hc.2.2.1 hxf; omega
  · have := hc.2.2.2.1 (by omega) (by omega)
    simp only [b1Val, dxVal] at hfx ⊢; omega

lemma normal_gt_fx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u : Vertex m n} (hu : IsNormal e f u) (hx : f.1.val < u.1.val) :
    a1Val e f + 1 ≤ u.2.val := by
  have hc := normal_coords H hu
  have hbb := H.band_bounds
  by_cases hxe : e.1.val ≤ u.1.val
  · have := hc.2.2.2.2 hxe; omega
  · have := hc.2.2.2.1 (by omega) (by omega); omega

/-! #### Named RE lemmas -/

lemma RE_gridDistance_eq {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) :
    gridDistance e X = gridDistance f X + 2 * hXVal e f X + 1 := by
  have hre : gridDistance X f + 1 < gridDistance X e := hX
  have hodd := gridDistance_diff_odd H X
  have hc1 := gridDistance_comm e X
  have hc2 := gridDistance_comm f X
  simp only [hXVal]; omega

lemma RE_hX_pos {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) : 1 ≤ hXVal e f X := by
  have hre : gridDistance X f + 1 < gridDistance X e := hX
  have heq := RE_gridDistance_eq H hX
  have hc1 := gridDistance_comm e X
  have hc2 := gridDistance_comm f X
  omega

lemma RE_hX_le_max {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) : hXVal e f X ≤ dxVal e f + tVal e f := by
  have heq := RE_gridDistance_eq H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hdx_b : (xGap e X : ℤ) - (xGap f X : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hdy_b : (yGap e X : ℤ) - (yGap f X : ℤ) ≤ (dyVal e f : ℤ) := by
    simp only [yGap, natDist_eq, dyVal] at hey ⊢; omega
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  omega

lemma RE_y_ge {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) : a1Val e f + 2 ≤ X.2.val := by
  have heq := RE_gridDistance_eq H hX
  have h1 := RE_hX_pos H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hdx_b : (xGap e X : ℤ) - (xGap f X : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hgy1 : yGap e X = (e.2.val - X.2.val) + (X.2.val - e.2.val) := rfl
  have hgy2 : yGap f X = (f.2.val - X.2.val) + (X.2.val - f.2.val) := rfl
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  simp only [a1Val, dxVal, dyVal] at hfx hdy hey hdx_b ⊢
  omega

lemma not_RE_of_y_le {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u : Vertex m n} (hy : u.2.val ≤ a1Val e f + 1) : ¬ RE e f u := by
  intro h; have := RE_y_ge H h; omega

lemma RE_yHx_le_fy {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hfy : X.2.val ≤ f.2.val) :
    yHx e f X + tVal e f + 2 ≤ X.2.val := by
  have heq := RE_gridDistance_eq H hX
  have h1 := RE_hX_pos H hX
  have hXy := RE_y_ge H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hdx_b : (xGap e X : ℤ) - (xGap f X : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = 2 * (X.2.val : ℤ) - (e.2.val : ℤ) - (f.2.val : ℤ) := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  simp only [yHx, dxVal, dyVal] at hfx hdy hey hdx_b ⊢
  omega

lemma RE_yHx_bounds {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) :
    e.2.val ≤ yHx e f X ∧ yHx e f X + 1 ≤ b1Val e f ∧ yHx e f X < X.2.val := by
  have h1 := RE_hX_pos H hX
  have hle := RE_hX_le_max H hX
  have hbb := H.band_bounds
  have hge : e.2.val ≤ yHx e f X := by simp only [yHx]; omega
  have hle' : yHx e f X + 1 ≤ b1Val e f := by simp only [yHx, b1Val, a1Val]; omega
  have hlt : yHx e f X < X.2.val := by
    by_cases hfy : X.2.val ≤ f.2.val
    · have := RE_yHx_le_fy H hX hfy; omega
    · omega
  exact ⟨hge, hle', hlt⟩

lemma RE_hX_le_fx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hxf : X.1.val ≤ f.1.val) :
    hXVal e f X = min f.2.val X.2.val - a1Val e f - 1 := by
  have heq := RE_gridDistance_eq H hX
  have hXy := RE_y_ge H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hxg : xGap e X = xGap f X + dxVal e f := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  by_cases hfy : X.2.val ≤ f.2.val
  · rw [min_eq_right hfy]
    have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = 2 * (X.2.val : ℤ) - (e.2.val : ℤ) - (f.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega
  · rw [min_eq_left (by omega)]
    have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega

lemma RE_mid {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (h1' : f.1.val ≤ X.1.val) (h2' : X.1.val ≤ e.1.val) :
    a1Val e f + (X.1.val - f.1.val) + 2 ≤ X.2.val ∧
    hXVal e f X = min f.2.val X.2.val - a1Val e f - 1 - (X.1.val - f.1.val) := by
  have heq := RE_gridDistance_eq H hX
  have h1 := RE_hX_pos H hX
  have hXy := RE_y_ge H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hxg : (xGap e X : ℤ) - (xGap f X : ℤ) = (e.1.val : ℤ) + (f.1.val : ℤ) - 2 * (X.1.val : ℤ) := by
    simp only [xGap, natDist_eq]; omega
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  by_cases hfy : X.2.val ≤ f.2.val
  · rw [min_eq_right hfy]
    have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = 2 * (X.2.val : ℤ) - (e.2.val : ℤ) - (f.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega
  · rw [min_eq_left (by omega)]
    have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega

lemma RE_ge_ex {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hxe : e.1.val ≤ X.1.val) :
    b1Val e f + 2 ≤ X.2.val ∧ hXVal e f X ≤ tVal e f ∧ yHx e f X + 1 ≤ a1Val e f := by
  have heq := RE_gridDistance_eq H hX
  have h1 := RE_hX_pos H hX
  have hXy := RE_y_ge H hX
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hxg : xGap f X = xGap e X + dxVal e f := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have d1 : gridDistance e X = xGap e X + yGap e X := rfl
  have d2 : gridDistance f X = xGap f X + yGap f X := rfl
  by_cases hfy : X.2.val ≤ f.2.val
  · have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = 2 * (X.2.val : ℤ) - (e.2.val : ℤ) - (f.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, yHx, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega
  · have hgy : (yGap e X : ℤ) - (yGap f X : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, yHx, dxVal, dyVal] at hfx hdy hey hxg ⊢; omega

lemma RE_hX_lt_ex {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hlt : X.1.val < e.1.val) :
    hXVal e f X ≤ (e.1.val - X.1.val) + tVal e f := by
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  by_cases hxf : X.1.val ≤ f.1.val
  · have := RE_hX_le_max H hX
    simp only [dxVal] at hfx this ⊢; omega
  · have := (RE_mid H hX (by omega) (by omega)).2
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey this ⊢; omega

/-! #### Named RF lemmas -/

lemma RF_gridDistance_eq {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) :
    gridDistance f Y = gridDistance e Y + 2 * hYVal e f Y + 1 := by
  have hrf : gridDistance Y e + 1 < gridDistance Y f := hY
  have hodd := gridDistance_diff_odd H Y
  have hc1 := gridDistance_comm e Y
  have hc2 := gridDistance_comm f Y
  simp only [hYVal]; omega

lemma RF_hY_pos {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) : 1 ≤ hYVal e f Y := by
  have hrf : gridDistance Y e + 1 < gridDistance Y f := hY
  have heq := RF_gridDistance_eq H hY
  have hc1 := gridDistance_comm e Y
  have hc2 := gridDistance_comm f Y
  omega

lemma RF_hY_le_max {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) : hYVal e f Y ≤ dxVal e f + tVal e f := by
  have heq := RF_gridDistance_eq H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hdx_b : (xGap f Y : ℤ) - (xGap e Y : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hdy_b : (yGap f Y : ℤ) - (yGap e Y : ℤ) ≤ (dyVal e f : ℤ) := by
    simp only [yGap, natDist_eq, dyVal] at hey ⊢; omega
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  omega

lemma RF_y_lt {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) : Y.2.val + 1 ≤ b1Val e f := by
  have heq := RF_gridDistance_eq H hY
  have h1 := RF_hY_pos H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have hdx_b : (xGap f Y : ℤ) - (xGap e Y : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hgy1 : yGap e Y = (e.2.val - Y.2.val) + (Y.2.val - e.2.val) := rfl
  have hgy2 : yGap f Y = (f.2.val - Y.2.val) + (Y.2.val - f.2.val) := rfl
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  simp only [a1Val, b1Val, dxVal, dyVal] at hfx hdy hey hb1 hdx_b ⊢
  omega

lemma not_RF_of_y_ge {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {u : Vertex m n} (hy : b1Val e f ≤ u.2.val) : ¬ RF e f u := by
  intro h; have := RF_y_lt H h; omega

lemma RF_yLy_ge_ey {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hey' : e.2.val ≤ Y.2.val) :
    Y.2.val + tVal e f + 2 ≤ yLy e f Y := by
  have heq := RF_gridDistance_eq H hY
  have hYy := RF_y_lt H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hdx_b : (xGap f Y : ℤ) - (xGap e Y : ℤ) ≤ (dxVal e f : ℤ) := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) + (e.2.val : ℤ) - 2 * (Y.2.val : ℤ) := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  simp only [yLy, dxVal, dyVal] at hfx hdy hey hdx_b ⊢
  omega

lemma RF_yLy_bounds {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) :
    a1Val e f + 2 ≤ yLy e f Y ∧ yLy e f Y ≤ f.2.val ∧ Y.2.val < yLy e f Y := by
  have h1 := RF_hY_pos H hY
  have hle := RF_hY_le_max H hY
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hge : a1Val e f + 2 ≤ yLy e f Y := by
    simp only [yLy, b1Val, a1Val] at hb1 ⊢; omega
  have hle' : yLy e f Y ≤ f.2.val := by simp only [yLy]; omega
  have hlt : Y.2.val < yLy e f Y := by
    by_cases hey' : e.2.val ≤ Y.2.val
    · have := RF_yLy_ge_ey H hY hey'; omega
    · omega
  exact ⟨hge, hle', hlt⟩

lemma RF_le_fx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hxf : Y.1.val ≤ f.1.val) :
    Y.2.val + 1 ≤ a1Val e f ∧
    hYVal e f Y = a1Val e f - max e.2.val Y.2.val ∧
    hYVal e f Y ≤ tVal e f ∧
    b1Val e f + 2 ≤ yLy e f Y := by
  have heq := RF_gridDistance_eq H hY
  have h1 := RF_hY_pos H hY
  have hYy := RF_y_lt H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hxg : xGap e Y = xGap f Y + dxVal e f := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  by_cases hey' : e.2.val ≤ Y.2.val
  · rw [max_eq_right hey']
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) + (e.2.val : ℤ) - 2 * (Y.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, yLy, dxVal, dyVal] at hfx hdy hey hb1 hxg ⊢; omega
  · rw [max_eq_left (by omega)]
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, yLy, dxVal, dyVal] at hfx hdy hey hb1 hxg ⊢; omega

lemma RF_mid {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (h1' : f.1.val ≤ Y.1.val) (h2' : Y.1.val ≤ e.1.val) :
    Y.2.val + 1 ≤ a1Val e f + (Y.1.val - f.1.val) ∧
    hYVal e f Y = a1Val e f + (Y.1.val - f.1.val) - max e.2.val Y.2.val := by
  have heq := RF_gridDistance_eq H hY
  have h1 := RF_hY_pos H hY
  have hYy := RF_y_lt H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hxg : (xGap f Y : ℤ) - (xGap e Y : ℤ) = 2 * (Y.1.val : ℤ) - (e.1.val : ℤ) - (f.1.val : ℤ) := by
    simp only [xGap, natDist_eq]; omega
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  by_cases hey' : e.2.val ≤ Y.2.val
  · rw [max_eq_right hey']
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) + (e.2.val : ℤ) - 2 * (Y.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey ⊢; omega
  · rw [max_eq_left (by omega)]
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, dxVal, dyVal] at hfx hdy hey ⊢; omega

lemma RF_hY_ge_ex {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hxe : e.1.val ≤ Y.1.val) :
    hYVal e f Y = b1Val e f - max e.2.val Y.2.val := by
  have heq := RF_gridDistance_eq H hY
  have hYy := RF_y_lt H hY
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hxg : xGap f Y = xGap e Y + dxVal e f := by
    simp only [xGap, natDist_eq, dxVal] at hfx ⊢; omega
  have d1 : gridDistance e Y = xGap e Y + yGap e Y := rfl
  have d2 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  by_cases hey' : e.2.val ≤ Y.2.val
  · rw [max_eq_right hey']
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) + (e.2.val : ℤ) - 2 * (Y.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, dxVal, dyVal] at hfx hdy hey hb1 hxg ⊢; omega
  · rw [max_eq_left (by omega)]
    have hgy : (yGap f Y : ℤ) - (yGap e Y : ℤ) = (f.2.val : ℤ) - (e.2.val : ℤ) := by
      simp only [yGap, natDist_eq]; omega
    simp only [a1Val, b1Val, dxVal, dyVal] at hfx hdy hey hb1 hxg ⊢; omega

lemma RF_hY_gt_fx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hgt : f.1.val < Y.1.val) :
    hYVal e f Y ≤ (Y.1.val - f.1.val) + tVal e f := by
  have hfx := H.fx_add_dx
  by_cases hxe : e.1.val ≤ Y.1.val
  · have := RF_hY_le_max H hY
    simp only [dxVal] at hfx this ⊢; omega
  · have := (RF_mid H hY (by omega) (by omega)).2
    simp only [a1Val] at this; omega

/-! ### Lemma H3: Exact shortcut formula and universal safe zones for RE / RF -/

lemma adist_RE_eq {m n : ℕ} {e f : Vertex m n} {X : Vertex m n} (hX : RE e f X)
    (u : Vertex m n) :
    augmentedDistance e f u X = min (gridDistance u X) (gridDistance u e + 1 + gridDistance f X) := by
  have t := gridDistance_triangle u f X
  have hc1 := gridDistance_comm X f
  have hc2 := gridDistance_comm X e
  have hre : gridDistance X f + 1 < gridDistance X e := hX
  simp only [augmentedDistance]
  omega

lemma adist_RF_eq {m n : ℕ} {e f : Vertex m n} {Y : Vertex m n} (hY : RF e f Y)
    (u : Vertex m n) :
    augmentedDistance e f u Y = min (gridDistance u Y) (gridDistance u f + 1 + gridDistance e Y) := by
  have t := gridDistance_triangle u e Y
  have hc1 := gridDistance_comm Y f
  have hc2 := gridDistance_comm Y e
  have hrf : gridDistance Y e + 1 < gridDistance Y f := hY
  simp only [augmentedDistance]
  omega

lemma adist_RE_of_ge_yHx {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) {u : Vertex m n} (hy : yHx e f X + 1 ≤ u.2.val) :
    augmentedDistance e f u X = gridDistance u X := by
  rw [adist_RE_eq hX u]
  have heq := RE_gridDistance_eq H hX
  have h1 := RE_hX_pos H hX
  have hlt := (RE_yHx_bounds H hX).2.2
  simp only [yHx] at hy hlt
  have hgx : xGap u X ≤ xGap u e + xGap e X := by simp only [xGap, natDist_eq]; omega
  have hgy : yGap u X + 2 * hXVal e f X ≤ yGap u e + yGap e X := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance u X = xGap u X + yGap u X := rfl
  have d2 : gridDistance u e = xGap u e + yGap u e := rfl
  have d3 : gridDistance e X = xGap e X + yGap e X := rfl
  omega

lemma adist_RE_of_le_x_ge_a1 {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hXx : X.1.val < e.1.val)
    {u : Vertex m n} (hx : u.1.val ≤ X.1.val) (hy : a1Val e f ≤ u.2.val) :
    augmentedDistance e f u X = gridDistance u X := by
  rw [adist_RE_eq hX u]
  have heq := RE_gridDistance_eq H hX
  have hXy := RE_y_ge H hX
  have hhx := RE_hX_lt_ex H hX hXx
  simp only [a1Val] at hy hXy
  have hgx : xGap u X + 2 * (e.1.val - X.1.val) ≤ xGap u e + xGap e X := by
    simp only [xGap, natDist_eq]; omega
  have hgy : yGap u X + 2 * tVal e f ≤ yGap u e + yGap e X := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance u X = xGap u X + yGap u X := rfl
  have d2 : gridDistance u e = xGap u e + yGap u e := rfl
  have d3 : gridDistance e X = xGap e X + yGap e X := rfl
  omega

lemma adist_RE_of_not_RF {m n : ℕ} {e f : Vertex m n}
    {X : Vertex m n} (hX : RE e f X) {u : Vertex m n} (hu : ¬ RF e f u) :
    augmentedDistance e f u X = gridDistance u X := by
  rw [← not_inR_iff]
  intro hin
  have hnot : ¬ RF e f X := by
    simp only [RE, RF] at hX ⊢; omega
  exact hu (S4_inR_not_RF hnot hin).1

lemma adist_RF_of_le_yLy {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) {u : Vertex m n} (hy : u.2.val + 1 ≤ yLy e f Y) :
    augmentedDistance e f u Y = gridDistance u Y := by
  rw [adist_RF_eq hY u]
  have heq := RF_gridDistance_eq H hY
  have h1 := RF_hY_pos H hY
  have hhle := RF_hY_le_max H hY
  have hlt := (RF_yLy_bounds H hY).2.2
  have hdy := H.hdy
  have hey := H.ey_add_dy
  simp only [yLy, dyVal] at hy hlt hdy hey
  have hgx : xGap u Y ≤ xGap u f + xGap f Y := by simp only [xGap, natDist_eq]; omega
  have hgy : yGap u Y + 2 * hYVal e f Y ≤ yGap u f + yGap f Y := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance u Y = xGap u Y + yGap u Y := rfl
  have d2 : gridDistance u f = xGap u f + yGap u f := rfl
  have d3 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  omega

lemma adist_RF_of_ge_x_le_b1 {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hYx : f.1.val < Y.1.val)
    {u : Vertex m n} (hx : Y.1.val ≤ u.1.val) (hy : u.2.val ≤ b1Val e f + 1) :
    augmentedDistance e f u Y = gridDistance u Y := by
  rw [adist_RF_eq hY u]
  have heq := RF_gridDistance_eq H hY
  have hYy := RF_y_lt H hY
  have hhy := RF_hY_gt_fx H hY hYx
  have hb1 := H.b1_eq
  have hgx : xGap u Y + 2 * (Y.1.val - f.1.val) ≤ xGap u f + xGap f Y := by
    simp only [xGap, natDist_eq]; omega
  have hgy : yGap u Y + 2 * tVal e f ≤ yGap u f + yGap f Y := by
    simp only [yGap, natDist_eq]; omega
  have d1 : gridDistance u Y = xGap u Y + yGap u Y := rfl
  have d2 : gridDistance u f = xGap u f + yGap u f := rfl
  have d3 : gridDistance f Y = xGap f Y + yGap f Y := rfl
  omega

lemma adist_RF_of_not_RE {m n : ℕ} {e f : Vertex m n}
    {Y : Vertex m n} (hY : RF e f Y) {u : Vertex m n} (hu : ¬ RE e f u) :
    augmentedDistance e f u Y = gridDistance u Y := by
  rw [← not_inR_iff]
  intro hin
  have hnot : ¬ RE e f Y := by
    simp only [RE, RF] at hY ⊢; omega
  exact hu (S4_inR_not_RE hnot hin).1

/-! ### Lemma H4: Dp / Dm quadrant laws and Dm_same_ef -/

lemma gridDistance_Dp_eq {m n : ℕ} {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    {W : Vertex m n}
    (hW : (W.1.val ≤ x ∧ W.2.val ≤ y) ∨ (x + 1 ≤ W.1.val ∧ y + 1 ≤ W.2.val)) :
    gridDistance (Dp x y hx hy).1 W = gridDistance (Dp x y hx hy).2 W := by
  simp only [gridDistance_eq, Dp, mkV]
  omega

lemma gridDistance_Dm_eq {m n : ℕ} {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    {W : Vertex m n}
    (hW : (x + 1 ≤ W.1.val ∧ W.2.val ≤ y) ∨ (W.1.val ≤ x ∧ y + 1 ≤ W.2.val)) :
    gridDistance (Dm x y hx hy).1 W = gridDistance (Dm x y hx hy).2 W := by
  simp only [gridDistance_eq, Dm, mkV]
  omega

lemma adist_Dm_same_ef {m n : ℕ} {e f : Vertex m n}
    {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    (hfx : f.1.val ≤ x) (hex : x + 1 ≤ e.1.val)
    (hey : e.2.val ≤ y) (hfy : y + 1 ≤ f.2.val)
    {W : Vertex m n}
    (hW : (x + 1 ≤ W.1.val ∧ W.2.val ≤ y) ∨ (W.1.val ≤ x ∧ y + 1 ≤ W.2.val)) :
    augmentedDistance e f (Dm x y hx hy).1 W = augmentedDistance e f (Dm x y hx hy).2 W := by
  have he : gridDistance (Dm x y hx hy).1 e = gridDistance (Dm x y hx hy).2 e :=
    gridDistance_Dm_eq hx hy (Or.inl ⟨hex, hey⟩)
  have hf : gridDistance (Dm x y hx hy).1 f = gridDistance (Dm x y hx hy).2 f :=
    gridDistance_Dm_eq hx hy (Or.inr ⟨hfx, hfy⟩)
  have hWg : gridDistance (Dm x y hx hy).1 W = gridDistance (Dm x y hx hy).2 W :=
    gridDistance_Dm_eq hx hy hW
  simp only [augmentedDistance, he, hf, hWg]

/-! ### Lemma H5: Universal boundary blindness and cross-safety for ∂R_X and ∂R_Y -/

lemma boundary_RX_diag {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hXx : X.1.val < e.1.val)
    {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    (h1 : X.1.val ≤ x) (h2 : x + 1 ≤ e.1.val)
    (h3 : e.2.val ≤ y) (h4 : y ≤ yHx e f X)
    (hdiag : x + e.2.val + hXVal e f X = y + e.1.val) :
    augmentedDistance e f (Dp x y hx hy).1 X = augmentedDistance e f (Dp x y hx hy).2 X ∧
    ¬ RE e f (Dp x y hx hy).1 ∧ ¬ RE e f (Dp x y hx hy).2 := by
  have heq := RE_gridDistance_eq H hX
  have hh1 := RE_hX_pos H hX
  have hhle := RE_hX_le_max H hX
  have hlt := (RE_yHx_bounds H hX).2.2
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  simp only [yHx] at h4 hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [adist_RE_eq hX, adist_RE_eq hX]
    have d1 : gridDistance (Dp x y hx hy).1 X = (x + 1 - X.1.val) + (X.2.val - y) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d2 : gridDistance (Dp x y hx hy).2 X = (x - X.1.val) + (X.2.val - (y + 1)) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d3 : gridDistance (Dp x y hx hy).1 e = (e.1.val - (x + 1)) + (y - e.2.val) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d4 : gridDistance (Dp x y hx hy).2 e = (e.1.val - x) + (y + 1 - e.2.val) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d5 : gridDistance e X = (e.1.val - X.1.val) + (X.2.val - e.2.val) := by
      simp only [gridDistance_eq]; omega
    omega
  · intro hre
    by_cases hxf : x + 1 ≤ f.1.val
    · have := RE_y_ge H hre
      simp only [Dp, mkV, a1Val, dxVal] at this hhle hfx; omega
    · have := (RE_mid H hre (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)).1
      simp only [Dp, mkV, a1Val, dxVal] at this hhle hfx; omega
  · intro hre
    by_cases hxf : x ≤ f.1.val
    · have := RE_y_ge H hre
      simp only [Dp, mkV, a1Val, dxVal] at this hhle hfx; omega
    · have := (RE_mid H hre (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)).1
      simp only [Dp, mkV, a1Val, dxVal] at this hhle hfx; omega

lemma boundary_RX_corner {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hXx : X.1.val < e.1.val)
    (hx : (e.1.val - 1) + 1 < n) (hy : yHx e f X + 1 < m) :
    augmentedDistance e f (Dp (e.1.val - 1) (yHx e f X) hx hy).1 X =
      augmentedDistance e f (Dp (e.1.val - 1) (yHx e f X) hx hy).2 X ∧
    ¬ RE e f (Dp (e.1.val - 1) (yHx e f X) hx hy).1 ∧
    ¬ RE e f (Dp (e.1.val - 1) (yHx e f X) hx hy).2 := by
  have hh1 := RE_hX_pos H hX
  have hey := (RE_yHx_bounds H hX).1
  apply boundary_RX_diag H hX hXx hx hy (by omega) (by omega) hey (le_refl _)
  simp only [yHx]; omega

lemma boundary_RX_top {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) (hXx : X.1.val < e.1.val)
    {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    (h1 : X.1.val ≤ x) (h2 : x + hXVal e f X = e.1.val) (h3 : y ≤ e.2.val) :
    augmentedDistance e f (Dp x y hx hy).1 X = augmentedDistance e f (Dp x y hx hy).2 X ∧
    ¬ RE e f (Dp x y hx hy).1 ∧ ¬ RE e f (Dp x y hx hy).2 := by
  have heq := RE_gridDistance_eq H hX
  have hh1 := RE_hX_pos H hX
  have hXy := RE_y_ge H hX
  have hbb := H.band_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [adist_RE_eq hX, adist_RE_eq hX]
    have d1 : gridDistance (Dp x y hx hy).1 X = (x + 1 - X.1.val) + (X.2.val - y) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d2 : gridDistance (Dp x y hx hy).2 X = (x - X.1.val) + (X.2.val - (y + 1)) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d3 : gridDistance (Dp x y hx hy).1 e = (e.1.val - (x + 1)) + (e.2.val - y) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d4 : gridDistance (Dp x y hx hy).2 e = (e.1.val - x) + ((e.2.val - (y + 1)) + (y + 1 - e.2.val)) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d5 : gridDistance e X = (e.1.val - X.1.val) + (X.2.val - e.2.val) := by
      simp only [gridDistance_eq]; omega
    omega
  · exact not_RE_of_y_le H (by simp only [Dp, mkV]; omega)
  · exact not_RE_of_y_le H (by simp only [Dp, mkV]; omega)

lemma boundary_RY_diag {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hYx : f.1.val < Y.1.val)
    {x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < m)
    (h1 : f.1.val ≤ x) (h2 : x + 1 ≤ Y.1.val)
    (h3 : yLy e f Y ≤ y + 1) (h4 : y + 1 ≤ f.2.val)
    (hdiag : x + f.2.val = y + f.1.val + hYVal e f Y) :
    augmentedDistance e f (Dp x y hx hy).1 Y = augmentedDistance e f (Dp x y hx hy).2 Y ∧
    ¬ RF e f (Dp x y hx hy).1 ∧ ¬ RF e f (Dp x y hx hy).2 := by
  have heq := RF_gridDistance_eq H hY
  have hh1 := RF_hY_pos H hY
  have hhle := RF_hY_le_max H hY
  have hlt := (RF_yLy_bounds H hY).2.2
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  simp only [yLy] at h3 hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [adist_RF_eq hY, adist_RF_eq hY]
    have d1 : gridDistance (Dp x y hx hy).1 Y = (Y.1.val - (x + 1)) + (y - Y.2.val) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d2 : gridDistance (Dp x y hx hy).2 Y = (Y.1.val - x) + (y + 1 - Y.2.val) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d3 : gridDistance (Dp x y hx hy).1 f = (x + 1 - f.1.val) + (f.2.val - y) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d4 : gridDistance (Dp x y hx hy).2 f = (x - f.1.val) + (f.2.val - (y + 1)) := by
      simp only [gridDistance_eq, Dp, mkV]; omega
    have d5 : gridDistance f Y = (Y.1.val - f.1.val) + (f.2.val - Y.2.val) := by
      simp only [gridDistance_eq]; omega
    omega
  · intro hrf
    by_cases hxe : e.1.val ≤ x + 1
    · have := RF_y_lt H hrf
      simp only [Dp, mkV, b1Val, a1Val, dxVal] at this hhle hfx hb1; omega
    · have := (RF_mid H hrf (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)).1
      simp only [Dp, mkV, b1Val, a1Val, dxVal] at this hhle hfx hb1; omega
  · intro hrf
    by_cases hxe : e.1.val ≤ x
    · have := RF_y_lt H hrf
      simp only [Dp, mkV, b1Val, a1Val, dxVal] at this hhle hfx hb1; omega
    · have := (RF_mid H hrf (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)).1
      simp only [Dp, mkV, b1Val, a1Val, dxVal] at this hhle hfx hb1; omega

lemma boundary_RY_corner {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hYx : f.1.val < Y.1.val)
    (hx : f.1.val + 1 < n) (hy : (yLy e f Y - 1) + 1 < m) :
    augmentedDistance e f (Dp f.1.val (yLy e f Y - 1) hx hy).1 Y =
      augmentedDistance e f (Dp f.1.val (yLy e f Y - 1) hx hy).2 Y ∧
    ¬ RF e f (Dp f.1.val (yLy e f Y - 1) hx hy).1 ∧
    ¬ RF e f (Dp f.1.val (yLy e f Y - 1) hx hy).2 := by
  have hh1 := RF_hY_pos H hY
  have hbd := RF_yLy_bounds H hY
  apply boundary_RY_diag H hY hYx hx hy (le_refl _) (by omega) (by omega) (by omega)
  simp only [yLy] at hbd ⊢; omega

lemma boundary_RY_horiz {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) (hYx : Y.1.val ≤ f.1.val)
    {x : ℕ} (hx : x + 1 < n) (h1 : f.1.val ≤ x) (hy : (yLy e f Y - 1) + 1 < m) :
    augmentedDistance e f (Dm x (yLy e f Y - 1) hx hy).1 Y =
      augmentedDistance e f (Dm x (yLy e f Y - 1) hx hy).2 Y ∧
    ¬ RF e f (Dm x (yLy e f Y - 1) hx hy).1 ∧
    ¬ RF e f (Dm x (yLy e f Y - 1) hx hy).2 := by
  have heq := RF_gridDistance_eq H hY
  have hh1 := RF_hY_pos H hY
  have hYc := RF_le_fx H hY hYx
  have hYy : Y.2.val + 1 ≤ a1Val e f := hYc.1
  have hyge : b1Val e f + 2 ≤ yLy e f Y := hYc.2.2.2
  have hyle : yLy e f Y ≤ f.2.val := (RF_yLy_bounds H hY).2.1
  have hbb := H.band_bounds
  have hy0 : yLy e f Y - 1 = f.2.val - hYVal e f Y := by simp only [yLy]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [adist_RF_eq hY, adist_RF_eq hY]
    have d1 : gridDistance (Dm x (yLy e f Y - 1) hx hy).1 Y = (x - Y.1.val) + (yLy e f Y - 1 - Y.2.val) := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    have d2 : gridDistance (Dm x (yLy e f Y - 1) hx hy).2 Y = (x + 1 - Y.1.val) + (yLy e f Y - Y.2.val) := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    have d3 : gridDistance (Dm x (yLy e f Y - 1) hx hy).1 f = (x - f.1.val) + (f.2.val - (yLy e f Y - 1)) := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    have d4 : gridDistance (Dm x (yLy e f Y - 1) hx hy).2 f = (x + 1 - f.1.val) + (f.2.val - yLy e f Y) := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    have d5 : gridDistance f Y = (f.1.val - Y.1.val) + (f.2.val - Y.2.val) := by
      simp only [gridDistance_eq]; omega
    omega
  · exact not_RF_of_y_ge H (by simp only [Dm, mkV]; omega)
  · exact not_RF_of_y_ge H (by simp only [Dm, mkV]; omega)

/-! ### Lemma H6: Grid neighbors of e and f -/

lemma adist_nbr_e_RE {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {X : Vertex m n} (hX : RE e f X) {u : Vertex m n} (hu : gridDistance u e = 1) :
    augmentedDistance e f u X = gridDistance f X + 2 ∧ ¬ RE e f u := by
  have heq := RE_gridDistance_eq H hX
  have hh1 := RE_hX_pos H hX
  have t1 := gridDistance_triangle u e X
  have t2 := gridDistance_triangle e u X
  have t3 := gridDistance_triangle u e f
  have t4 := gridDistance_triangle e u f
  have hcomm := gridDistance_comm u e
  have hef := H.gridDistance_ef
  have hdx := H.dx_ge_three
  have ht := H.ht
  refine ⟨?_, ?_⟩
  · rw [adist_RE_eq hX u]; omega
  · simp only [RE]; omega

lemma adist_nbr_f_RF {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    {Y : Vertex m n} (hY : RF e f Y) {u : Vertex m n} (hu : gridDistance u f = 1) :
    augmentedDistance e f u Y = gridDistance e Y + 2 ∧ ¬ RF e f u := by
  have heq := RF_gridDistance_eq H hY
  have hh1 := RF_hY_pos H hY
  have t1 := gridDistance_triangle u f Y
  have t2 := gridDistance_triangle f u Y
  have t3 := gridDistance_triangle u f e
  have t4 := gridDistance_triangle f u e
  have hcomm := gridDistance_comm u f
  have hcomm_ef := gridDistance_comm f e
  have hef := H.gridDistance_ef
  have hdx := H.dx_ge_three
  have ht := H.ht
  refine ⟨?_, ?_⟩
  · rw [adist_RF_eq hY u]; omega
  · simp only [RF]; omega

/-! ### Step 0: At most one landmark in RE, at most one in RF -/

theorem case_two_RE {m n : ℕ} {e f A B C : Vertex m n} (H : LB4Hyp e f)
    (hA : RE e f A) (hB : RE e f B) : NotResolved3 e f A B C := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six; have hey := H.ey_add_dy
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  let u1 : Vertex m n := mkV (e.1.val - 1) e.2.val (by omega) e.2.isLt
  let u2 : Vertex m n := mkV e.1.val (e.2.val + 1) e.1.isLt (by omega)
  have hu1 : gridDistance u1 e = 1 := by simp only [gridDistance_eq, u1, mkV]; omega
  have hu2 : gridDistance u2 e = 1 := by simp only [gridDistance_eq, u2, mkV]; omega
  have h12 : u1 ≠ u2 := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
    simp only [u1, u2, mkV] at this; omega
  rcases H.e_not_corner_coords with her | heu
  · let u3 : Vertex m n := mkV (e.1.val + 1) e.2.val her e.2.isLt
    have hu3 : gridDistance u3 e = 1 := by simp only [gridDistance_eq, u3, mkV]; omega
    have h13 : u1 ≠ u3 := by
      intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u1, u3, mkV] at this; omega
    have h23 : u2 ≠ u3 := by
      intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u2, u3, mkV] at this; omega
    have hA1 := (adist_nbr_e_RE H hA hu1).1
    have hA2 := (adist_nbr_e_RE H hA hu2).1
    have hA3 := (adist_nbr_e_RE H hA hu3).1
    have hB1 := (adist_nbr_e_RE H hB hu1).1
    have hB2 := (adist_nbr_e_RE H hB hu2).1
    have hB3 := (adist_nbr_e_RE H hB hu3).1
    rcases pigeonhole_three_nbrs H hu1 hu2 hu3 C with hC | hC | hC
    · exact ⟨u1, u2, h12, by rw [hA1, hA2], by rw [hB1, hB2], hC⟩
    · exact ⟨u1, u3, h13, by rw [hA1, hA3], by rw [hB1, hB3], hC⟩
    · exact ⟨u2, u3, h23, by rw [hA2, hA3], by rw [hB2, hB3], hC⟩
  · let u3 : Vertex m n := mkV e.1.val (e.2.val - 1) e.1.isLt (by omega)
    have hu3 : gridDistance u3 e = 1 := by simp only [gridDistance_eq, u3, mkV]; omega
    have h13 : u1 ≠ u3 := by
      intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u1, u3, mkV] at this; omega
    have h23 : u2 ≠ u3 := by
      intro h; have := congrArg (fun p : Vertex m n => p.2.val) h
      simp only [u2, u3, mkV] at this; omega
    have hA1 := (adist_nbr_e_RE H hA hu1).1
    have hA2 := (adist_nbr_e_RE H hA hu2).1
    have hA3 := (adist_nbr_e_RE H hA hu3).1
    have hB1 := (adist_nbr_e_RE H hB hu1).1
    have hB2 := (adist_nbr_e_RE H hB hu2).1
    have hB3 := (adist_nbr_e_RE H hB hu3).1
    rcases pigeonhole_three_nbrs H hu1 hu2 hu3 C with hC | hC | hC
    · exact ⟨u1, u2, h12, by rw [hA1, hA2], by rw [hB1, hB2], hC⟩
    · exact ⟨u1, u3, h13, by rw [hA1, hA3], by rw [hB1, hB3], hC⟩
    · exact ⟨u2, u3, h23, by rw [hA2, hA3], by rw [hB2, hB3], hC⟩

theorem case_two_RF {m n : ℕ} {e f A B C : Vertex m n} (H : LB4Hyp e f)
    (hA : RF e f A) (hB : RF e f B) : NotResolved3 e f A B C :=
  notResolved3_of_rot180
    (case_two_RE H.rot180 ((RE_rotV_iff e f A).mpr hA) ((RE_rotV_iff e f B).mpr hB))

/-! ### Case LB4-1: (N, N, N) — 4 leaves -/

lemma case_NNN_sorted {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : IsNormal e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hXY : X.1.val ≤ Y.1.val) (hYZ : Y.1.val ≤ Z.1.val) :
    NotResolved3 e f X Y Z := by
  have hXc := normal_coords H hX
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hbb := H.band_bounds
  have hn4 := H.n_ge_four
  have hm7 := H.m_ge_seven
  have hf2 := f.2.isLt
  have he1 := e.1.isLt
  by_cases hx1 : 1 ≤ X.1.val
  · refine notResolved3_of_Dp 0 0 (by omega) (by omega) ?_ ?_ ?_
    · rw [S3_normal_dist hX, S3_normal_dist hX]
      exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)
  · by_cases hz2 : Z.1.val ≤ n - 2
    · refine notResolved3_of_Dp (n - 2) (m - 2) (by omega) (by omega) ?_ ?_ ?_
      · rw [S3_normal_dist hX, S3_normal_dist hX]
        exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hY, S3_normal_dist hY]
        exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
    · have hX0 : X.1.val = 0 := by omega
      have hZn : Z.1.val = n - 1 := by have := Z.1.isLt; omega
      have hXy : X.2.val ≤ a1Val e f + 1 := hXc.2.2.1 (by omega)
      have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 (by omega)
      by_cases hYcase : Y.1.val = 0 ∨ a1Val e f + 2 ≤ Y.2.val
      · refine notResolved3_of_Dp 0 (a1Val e f + 1) (by omega) (by omega) ?_ ?_ ?_
        · rw [S3_normal_dist hX, S3_normal_dist hX]
          exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
        · rw [S3_normal_dist hY, S3_normal_dist hY]
          rcases hYcase with hY0 | hYy
          · have hYy' : Y.2.val ≤ a1Val e f + 1 := hYc.2.2.1 (by omega)
            exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
          · by_cases hY0 : Y.1.val = 0
            · have hYy' : Y.2.val ≤ a1Val e f + 1 := hYc.2.2.1 (by omega)
              omega
            · exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)
        · rw [S3_normal_dist hZ, S3_normal_dist hZ]
          exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)
      · have hY1 : 1 ≤ Y.1.val := by omega
        have hYy : Y.2.val ≤ a1Val e f + 1 := by omega
        have hYx_le : Y.1.val ≤ n - 2 := by
          by_contra hbig
          have hge : e.1.val ≤ Y.1.val := by omega
          have := hYc.2.2.2.2 hge
          omega
        refine notResolved3_of_Dp (n - 2) (b1Val e f - 1) (by omega) (by omega) ?_ ?_ ?_
        · rw [S3_normal_dist hX, S3_normal_dist hX]
          exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
        · rw [S3_normal_dist hY, S3_normal_dist hY]
          exact gridDistance_Dp_eq _ _ (Or.inl ⟨by omega, by omega⟩)
        · rw [S3_normal_dist hZ, S3_normal_dist hZ]
          exact gridDistance_Dp_eq _ _ (Or.inr ⟨by omega, by omega⟩)

theorem case_NNN {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : IsNormal e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z) :
    NotResolved3 e f X Y Z := by
  by_cases h1 : X.1.val ≤ Y.1.val
  · by_cases h2 : Y.1.val ≤ Z.1.val
    · exact case_NNN_sorted H hX hY hZ h1 h2
    · by_cases h3 : X.1.val ≤ Z.1.val
      · exact (case_NNN_sorted H hX hZ hY h3 (by omega)).symm23
      · exact ((case_NNN_sorted H hZ hX hY (by omega) h1).symm12).symm23
  · by_cases h2 : X.1.val ≤ Z.1.val
    · exact (case_NNN_sorted H hY hX hZ (by omega) h2).symm12
    · by_cases h3 : Y.1.val ≤ Z.1.val
      · exact ((case_NNN_sorted H hY hZ hX h3 (by omega)).symm23).symm12
      · exact (case_NNN_sorted H hZ hY hX (by omega) (by omega)).symm13

/-! ### Case LB4-3A: (RE, RF, N) with e.x <= X.x and Y.x <= f.x — 2 leaves -/

theorem case_3A {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : e.1.val ≤ X.1.val) (hYx : Y.1.val ≤ f.1.val) :
    NotResolved3 e f X Y Z := by
  have hXe := RE_ge_ex H hX hXx
  have hYf := RF_le_fx H hY hYx
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hZx : Z.1.val < e.1.val
  · let x0 := max f.1.val Z.1.val
    have hZy : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZx
    have hx0 : x0 + 1 < n := by simp only [x0]; omega
    have hy0 : b1Val e f + 1 < m := by omega
    refine notResolved3_of_Dp x0 (b1Val e f) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by simp only [x0]; omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by simp only [x0]; omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by simp only [x0]; omega, hZy⟩)
  · have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 (by omega)
    have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : a1Val e f + 1 < m := by omega
    refine notResolved3_of_Dp (e.1.val - 1) (a1Val e f) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)

end GridMD.LB4


-- === LB4_2_3B.lean ===

namespace GridMD.LB4.P1

open OMA.S_arxiv_2010_11023 GridMD GridMD.LB4
open scoped Classical

/-! === Case LB4-2: (RE, N, N) — 14 leaves === -/

private lemma case_RENN_ge_ex {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hYle : Y.1.val ≤ e.1.val) (hZge : e.1.val ≤ Z.1.val)
    (hXge : e.1.val ≤ X.1.val) :
    NotResolved3 e f X Y Z := by
  have hXe := RE_ge_ex H hX hXge
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have hn4 := H.n_ge_four
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
  by_cases hYse : 1 ≤ Y.1.val ∧ a1Val e f + 1 ≤ Y.2.val
  · have hx0 : 0 + 1 < n := by omega
    have hy0 : a1Val e f + 1 < m := by omega
    refine notResolved3_of_Dp 0 (a1Val e f) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨hYse.1, hYse.2⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  · have hYnw : Y.1.val ≤ e.1.val - 1 ∧ Y.2.val ≤ b1Val e f - 1 := by
      by_cases hY0 : Y.1.val = 0
      · have := hYc.2.2.1 (by omega)
        omega
      · have hYya : Y.2.val ≤ a1Val e f := by omega
        have hYxf : Y.1.val ≤ f.1.val := by
          by_contra hgt
          have := normal_gt_fx H hY (by omega)
          omega
        omega
    have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : (b1Val e f - 1) + 1 < m := by omega
    refine notResolved3_of_Dp (e.1.val - 1) (b1Val e f - 1) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl hYnw)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)

private lemma case_RENN_lt_ex_XltZ {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val < e.1.val) (hZge : e.1.val ≤ Z.1.val)
    (hYygt : yHx e f X + 1 ≤ Y.2.val) (hXZ : X.2.val < Z.2.val) :
    NotResolved3 e f X Y Z := by
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hYyle : Y.2.val ≤ b1Val e f := normal_lt_ex H hY hYx
  have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have ht := H.ht
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hYZy : Y.2.val < Z.2.val
  · let ym := max X.2.val Y.2.val
    have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : ym + 1 < m := by simp only [ym]; omega
    refine notResolved3_of_Dp (e.1.val - 1) ym hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, ym]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, ym]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [ym]; omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [ym]; omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by simp only [ym]; omega⟩)
  · have hYb1 : Y.2.val = b1Val e f := by omega
    have hZb1 : Z.2.val = b1Val e f := by omega
    have hXle : X.2.val ≤ b1Val e f - 1 := by omega
    have hYxe : Y.1.val = e.1.val - 1 := by
      by_cases hYxf : Y.1.val ≤ f.1.val
      · have := hYc.2.2.1 hYxf; omega
      · have := hYc.2.2.2.1 (by omega) (by omega)
        simp only [b1Val, dxVal] at hfx hYb1 ⊢; omega
    have hXle2 : X.1.val ≤ e.1.val - 2 := by
      by_contra hbig
      have hXeq : X.1.val = e.1.val - 1 := by omega
      have hmid := (RE_mid H hX (by omega) (by omega)).1
      simp only [b1Val, dxVal] at hfx hXle hmid; omega
    have hyHx_le : yHx e f X + 1 ≤ b1Val e f - 1 := by
      have := RE_yHx_le_fy H hX (by omega); omega
    have hx0 : (e.1.val - 2) + 1 < n := by omega
    have hy0 : (b1Val e f - 1) + 1 < m := by omega
    refine notResolved3_of_Dp (e.1.val - 2) (b1Val e f - 1) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)

private lemma case_RENN_a1_lt_Yy {m n : ℕ} {e f X Y : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y)
    (hXYx : X.1.val ≤ Y.1.val) (hYygt : yHx e f X + 1 ≤ Y.2.val)
    (hXb1 : b1Val e f ≤ X.2.val) :
    a1Val e f + 1 ≤ Y.2.val := by
  by_contra hle
  have hYya : Y.2.val ≤ a1Val e f := by omega
  have hYxf : Y.1.val ≤ f.1.val := by
    by_contra hgt
    have := normal_gt_fx H hY (by omega)
    omega
  have hhX := RE_hX_le_fx H hX (by omega)
  have hbb := H.band_bounds
  have hdx := H.hdx
  simp only [yHx, a1Val, b1Val] at hYygt hYya hhX hXb1 hbb ⊢
  omega

private lemma case_RENN_X0_high {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hX0 : X.1.val = 0) (hXb1 : b1Val e f + 1 ≤ X.2.val)
    (hYx : Y.1.val < e.1.val) (hZge : e.1.val ≤ Z.1.val)
    (hYygt : yHx e f X + 1 ≤ Y.2.val) :
    NotResolved3 e f X Y Z := by
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx3 := H.dx_ge_three
  have hdx := H.hdx
  have hn4 := H.n_ge_four
  have hm7 := H.m_ge_seven
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hXx : X.1.val < e.1.val := by omega
  have hhX_pos := RE_hX_pos H hX
  have hyHx_bd := RE_yHx_bounds H hX
  have hhX_eq := RE_hX_le_fx H hX (by omega)
  have hhX_ge : dxVal e f ≤ hXVal e f X := by
    simp only [b1Val, a1Val] at hXb1 hbb hhX_eq ⊢; omega
  have hYy_ge : e.2.val + hXVal e f X ≤ Y.2.val := by
    simp only [yHx] at hYygt; omega
  have hYgtf : f.1.val < Y.1.val := by
    by_contra hle
    have := hYc.2.2.1 (by omega)
    simp only [a1Val] at this; omega
  have hYmid : Y.2.val ≤ a1Val e f + (Y.1.val - f.1.val) + 1 := by
    have := hYc.2.2.2.1 (by omega) (by omega); omega
  have hYhX : e.1.val + 1 ≤ Y.1.val + hXVal e f X := by
    simp only [a1Val, dxVal] at hfx hYmid hdx hhX_ge ⊢; omega
  by_cases h10 : hXVal e f X ≤ e.1.val
  · have hx0 : (e.1.val - hXVal e f X) + 1 < n := by omega
    have hy0 : 0 + 1 < m := by omega
    have hb := boundary_RX_top H hX hXx hx0 hy0 (by omega) (by omega) (by omega)
    refine notResolved3_of_Dp (e.1.val - hXVal e f X) 0 hx0 hy0 hb.1 ?_ ?_
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  · let y0 := e.2.val + hXVal e f X - e.1.val
    have hx0 : 0 + 1 < n := by omega
    have hy0 : y0 + 1 < m := by simp only [y0, yHx] at hyHx_bd ⊢; omega
    have hb := boundary_RX_diag H hX hXx hx0 hy0 (by omega) (by omega)
      (by simp only [y0]; omega) (by simp only [y0, yHx]; omega) (by simp only [y0]; omega)
    refine notResolved3_of_Dp 0 y0 hx0 hy0 hb.1 ?_ ?_
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by simp only [y0]; omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by simp only [y0, yHx] at hyHx_bd ⊢; omega⟩)

private lemma case_RENN_macroTW {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hX0 : X.1.val = 0) (hXb1 : X.2.val = b1Val e f)
    (hZn : Z.1.val = n - 1) (hZb1 : Z.2.val = b1Val e f)
    (hYx : Y.1.val < e.1.val) (hYge : a1Val e f + 1 ≤ Y.2.val) (hYlt : Y.2.val < b1Val e f) :
    NotResolved3 e f X Y Z := by
  have hYc := normal_coords H hY
  have hbb := H.band_bounds
  have hb1 := H.b1_eq
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have ht := H.ht
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hyHx_bd := RE_yHx_bounds H hX
  have hYge' : e.2.val + tVal e f + 1 ≤ Y.2.val := by
    simp only [a1Val] at hYge; omega
  have hT2_ge : e.2.val ≤ Y.2.val - tVal e f - 1 := by omega
  have hW1_ge : b1Val e f ≤ e.1.val + Y.2.val := by
    simp only [b1Val, a1Val, dxVal] at hfx hYge ⊢; omega
  have hW1_gt : f.1.val < e.1.val + Y.2.val - b1Val e f := by
    simp only [b1Val, a1Val, dxVal] at hfx hYge ⊢; omega
  have hW1_lt : e.1.val + Y.2.val - b1Val e f < e.1.val := by omega
  have hYleW : Y.1.val ≤ e.1.val + Y.2.val - b1Val e f := by
    by_cases hYxf : Y.1.val ≤ f.1.val
    · omega
    · have := hYc.2.2.2.1 (by omega) (by omega)
      simp only [b1Val, a1Val, dxVal] at hfx hYge this ⊢; omega
  let T : Vertex m n := mkV e.1.val (Y.2.val - tVal e f - 1) e.1.isLt (by omega)
  let W : Vertex m n := mkV (e.1.val + Y.2.val - b1Val e f) f.2.val (by omega) f.2.isLt
  have hTW : T ≠ W := by
    intro h
    have := congrArg (fun p : Vertex m n => p.1.val) h
    simp only [T, W, mkV] at this; omega
  refine ⟨T, W, hTW, ?_, ?_, ?_⟩
  · rw [adist_RE_eq hX T, adist_RE_of_ge_yHx H hX (by simp only [W, mkV]; omega)]
    have dWX : gridDistance W X = (e.1.val + Y.2.val - b1Val e f) + (f.2.val - b1Val e f) := by
      simp only [gridDistance_eq, W, mkV]; omega
    have dTX : gridDistance T X = e.1.val + (b1Val e f - (Y.2.val - tVal e f - 1)) := by
      simp only [gridDistance_eq, T, mkV]; omega
    have dTe : gridDistance T e = (Y.2.val - tVal e f - 1) - e.2.val := by
      simp only [gridDistance_eq, T, mkV]; omega
    have dfX : gridDistance f X = f.1.val + (f.2.val - b1Val e f) := by
      simp only [gridDistance_eq]; omega
    simp only [dWX, dTX, dTe, dfX]
    simp only [b1Val, a1Val, dxVal] at hfx hb1 hT2_ge hYge hYlt ⊢
    omega
  · rw [S3_normal_dist hY T, S3_normal_dist hY W]
    have dTY : gridDistance T Y = (e.1.val - Y.1.val) + (tVal e f + 1) := by
      simp only [gridDistance_eq, T, mkV]; omega
    have dWY : gridDistance W Y = (e.1.val + Y.2.val - b1Val e f - Y.1.val) + (f.2.val - Y.2.val) := by
      simp only [gridDistance_eq, W, mkV]; omega
    rw [dTY, dWY]
    omega
  · rw [S3_normal_dist hZ T, S3_normal_dist hZ W]
    have dTZ : gridDistance T Z = (n - 1 - e.1.val) + (b1Val e f - Y.2.val + tVal e f + 1) := by
      simp only [gridDistance_eq, T, mkV]; omega
    have dWZ : gridDistance W Z = (n - 1 - (e.1.val + Y.2.val - b1Val e f)) + (f.2.val - b1Val e f) := by
      simp only [gridDistance_eq, W, mkV]; omega
    rw [dTZ, dWZ]
    omega

private lemma case_RENN_X0_b1 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hX0 : X.1.val = 0) (hXb1 : X.2.val = b1Val e f) (hZb1 : Z.2.val = b1Val e f)
    (hYx : Y.1.val < e.1.val) (hZge : e.1.val ≤ Z.1.val)
    (hYge : a1Val e f + 1 ≤ Y.2.val) :
    NotResolved3 e f X Y Z := by
  have hYyle : Y.2.val ≤ b1Val e f := normal_lt_ex H hY hYx
  have hbb := H.band_bounds
  have ht := H.ht
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hZ1 := Z.1.isLt
  have hyHx_le : yHx e f X + 1 ≤ b1Val e f - 1 := by
    have := RE_yHx_le_fy H hX (by omega); omega
  by_cases hZn : Z.1.val < n - 1
  · have hx0 : Z.1.val + 1 < n := by omega
    have hy0 : b1Val e f + 1 < m := by omega
    refine notResolved3_of_Dp Z.1.val (b1Val e f) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hYyle⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
  · have hZeq : Z.1.val = n - 1 := by omega
    by_cases hYb1 : Y.2.val = b1Val e f
    · let u : Vertex m n := mkV (n - 1) (b1Val e f - 1) (by omega) (by omega)
      let v : Vertex m n := mkV (n - 1) (b1Val e f + 1) (by omega) (by omega)
      have huv : u ≠ v := by
        intro h
        have := congrArg (fun p : Vertex m n => p.2.val) h
        simp only [u, v, mkV] at this; omega
      refine ⟨u, v, huv, ?_, ?_, ?_⟩
      · rw [adist_RE_of_ge_yHx H hX (by simp only [u, mkV]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [S3_normal_dist hY u, S3_normal_dist hY v]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [S3_normal_dist hZ u, S3_normal_dist hZ v]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · exact case_RENN_macroTW H hX hY hZ hX0 hXb1 hZeq hZb1 hYx hYge (by omega)

private lemma case_RENN_lt_ex_XgeZ {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val < e.1.val) (hZge : e.1.val ≤ Z.1.val)
    (hYygt : yHx e f X + 1 ≤ Y.2.val) (hZX : Z.2.val ≤ X.2.val) :
    NotResolved3 e f X Y Z := by
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hYyle : Y.2.val ≤ b1Val e f := normal_lt_ex H hY hYx
  have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hYXx : Y.1.val < X.1.val
  · have hYylt : Y.2.val < b1Val e f := by
      by_cases hYxf : Y.1.val ≤ f.1.val
      · have := hYc.2.2.1 hYxf; omega
      · have := hYc.2.2.2.1 (by omega) (by omega)
        simp only [b1Val, dxVal] at hfx ⊢; omega
    have hx0 : (X.1.val - 1) + 1 < n := by omega
    have hy0 : Y.2.val + 1 < m := by omega
    refine notResolved3_of_Dp (X.1.val - 1) Y.2.val hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  · have hYge : a1Val e f + 1 ≤ Y.2.val :=
      case_RENN_a1_lt_Yy H hX hY (by omega) hYygt (by omega)
    by_cases hX1 : 1 ≤ X.1.val
    · have hx0 : (X.1.val - 1) + 1 < n := by omega
      have hy0 : (Y.2.val - 1) + 1 < m := by omega
      refine notResolved3_of_Dp (X.1.val - 1) (Y.2.val - 1) hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
            adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hY, S3_normal_dist hY]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · have hX0 : X.1.val = 0 := by omega
      by_cases hXhi : b1Val e f + 1 ≤ X.2.val
      · exact case_RENN_X0_high H hX hY hZ hX0 hXhi hYx hZge hYygt
      · exact case_RENN_X0_b1 H hX hY hZ hX0 (by omega) (by omega) hYx hZge hYge

private lemma case_RENN_sorted {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z)
    (hYZ : Y.1.val ≤ Z.1.val) :
    NotResolved3 e f X Y Z := by
  have hYc := normal_coords H hY
  have hZc := normal_coords H hZ
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx := H.dx_ge_three
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hZlt : Z.1.val < e.1.val
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : e.2.val + 1 < m := by omega
    have hu : gridDistance (Dm (e.1.val - 1) e.2.val hx0 hy0).1 e = 1 := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    have hv : gridDistance (Dm (e.1.val - 1) e.2.val hx0 hy0).2 e = 1 := by
      simp only [gridDistance_eq, Dm, mkV]; omega
    refine notResolved3_of_Dm (e.1.val - 1) e.2.val hx0 hy0 ?_ ?_ ?_
    · rw [(adist_nbr_e_RE H hX hu).1, (adist_nbr_e_RE H hX hv).1]
    · rw [S3_normal_dist hY, S3_normal_dist hY]
      exact gridDistance_Dm_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dm_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  · by_cases hYgt : e.1.val < Y.1.val
    · have hY1 := Y.1.isLt
      have hx0 : e.1.val + 1 < n := by omega
      have hy0 : e.2.val + 1 < m := by omega
      have hu : gridDistance (Dp e.1.val e.2.val hx0 hy0).1 e = 1 := by
        simp only [gridDistance_eq, Dp, mkV]; omega
      have hv : gridDistance (Dp e.1.val e.2.val hx0 hy0).2 e = 1 := by
        simp only [gridDistance_eq, Dp, mkV]; omega
      refine notResolved3_of_Dp e.1.val e.2.val hx0 hy0 ?_ ?_ ?_
      · rw [(adist_nbr_e_RE H hX hu).1, (adist_nbr_e_RE H hX hv).1]
      · rw [S3_normal_dist hY, S3_normal_dist hY]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · have hYle : Y.1.val ≤ e.1.val := by omega
      have hZge : e.1.val ≤ Z.1.val := by omega
      by_cases hXge : e.1.val ≤ X.1.val
      · exact case_RENN_ge_ex H hX hY hZ hYle hZge hXge
      · have hXx : X.1.val < e.1.val := by omega
        have hyHx_bd := RE_yHx_bounds H hX
        by_cases hY5 : Y.1.val = e.1.val ∨ Y.2.val ≤ yHx e f X
        · have hx0 : (e.1.val - 1) + 1 < n := by omega
          have hy0 : yHx e f X + 1 < m := by omega
          have hb := boundary_RX_corner H hX hXx hx0 hy0
          have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
          refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx0 hy0 hb.1 ?_ ?_
          · rw [S3_normal_dist hY, S3_normal_dist hY]
            rcases hY5 with hYe | hYle_hx
            · have hYy : b1Val e f ≤ Y.2.val := hYc.2.2.2.2 (by omega)
              exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
            · have hYlt : Y.1.val ≤ e.1.val - 1 := by
                by_contra hbig
                have := hYc.2.2.2.2 (by omega)
                omega
              exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨hYlt, hYle_hx⟩)
          · rw [S3_normal_dist hZ, S3_normal_dist hZ]
            exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
        · have hYx : Y.1.val < e.1.val := by omega
          have hYygt : yHx e f X + 1 ≤ Y.2.val := by omega
          by_cases hXZ : X.2.val < Z.2.val
          · exact case_RENN_lt_ex_XltZ H hX hY hZ hXx hYx hZge hYygt hXZ
          · exact case_RENN_lt_ex_XgeZ H hX hY hZ hXx hYx hZge hYygt (by omega)

theorem case_RENN {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z) :
    NotResolved3 e f X Y Z := by
  by_cases hYZ : Y.1.val ≤ Z.1.val
  · exact case_RENN_sorted H hX hY hZ hYZ
  · exact (case_RENN_sorted H hX hZ hY (by omega)).symm23

/-! === Case LB4-3B: (RE, RF, N) with X.x < e.x and Y.x <= f.x — 9 leaves === -/

private lemma case_3B_Zge {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val ≤ f.1.val)
    (hZge : e.1.val ≤ Z.1.val) :
    NotResolved3 e f X Y Z := by
  have hYf := RF_le_fx H hY hYx
  have hyHx_bd := RE_yHx_bounds H hX
  have hXy := RE_y_ge H hX
  have hZc := normal_coords H hZ
  have hZy : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZge
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx3 := H.dx_ge_three
  have hdx := H.hdx
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hYle : Y.2.val ≤ yHx e f X
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : yHx e f X + 1 < m := by omega
    have hb := boundary_RX_corner H hX hXx hx0 hy0
    refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx0 hy0 hb.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hb.2.1, adist_RF_of_not_RE hY hb.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hYle⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  · by_cases hXZ : X.2.val < Z.2.val
    · have hx0 : (e.1.val - 1) + 1 < n := by omega
      have hy0 : X.2.val + 1 < m := by omega
      refine notResolved3_of_Dp (e.1.val - 1) X.2.val hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
      · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
            adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · have hXgtf : f.1.val < X.1.val := by
        by_contra hle
        have hhX := RE_hX_le_fx H hX (by omega)
        simp only [yHx, a1Val, b1Val] at hYle hYf hhX hZy hbb ⊢
        omega
      have hx0 : (X.1.val - 1) + 1 < n := by omega
      have hy0 : (a1Val e f - 1) + 1 < m := by omega
      refine notResolved3_of_Dp (X.1.val - 1) (a1Val e f - 1) hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
      · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
            adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)

private lemma case_3B_Zmid_Xle {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val ≤ f.1.val)
    (hZgtf : f.1.val < Z.1.val) (hZlt : Z.1.val < e.1.val)
    (hXlef : X.1.val ≤ f.1.val) (hXhi : yLy e f Y - 1 ≤ X.2.val) :
    NotResolved3 e f X Y Z := by
  have hYf := RF_le_fx H hY hYx
  have hyLy_bd := RF_yLy_bounds H hY
  have hhY_pos := RF_hY_pos H hY
  have hZyle : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZlt
  have hZyge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZgtf
  have hbb := H.band_bounds
  have hb1 := H.b1_eq
  have hfx := H.fx_add_dx
  have hdx3 := H.dx_ge_three
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hXgeY : yLy e f Y ≤ X.2.val
  · have hx0 : (Z.1.val - 1) + 1 < n := by omega
    have hy0 : (yLy e f Y - 1) + 1 < m := by omega
    have hb := boundary_RY_horiz H hY hYx hx0 (by omega) hy0
    refine notResolved3_of_Dm (Z.1.val - 1) (yLy e f Y - 1) hx0 hy0 ?_ hb.1 ?_
    · rw [adist_RE_of_not_RF hX hb.2.1, adist_RE_of_not_RF hX hb.2.2]
      exact gridDistance_Dm_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dm_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
  · have hXeq : X.2.val = yLy e f Y - 1 := by omega
    have hx0 : f.1.val + 1 < n := by omega
    have hy0 : Y.2.val + 1 < m := by omega
    have hhX_eq := RE_hX_le_fx H hX hXlef
    have hhX_val : hXVal e f X + hYVal e f Y = dxVal e f + tVal e f := by
      simp only [yLy, b1Val, a1Val] at hXeq hyLy_bd hb1 hhX_eq hYf ⊢
      omega
    have hb : augmentedDistance e f (Dp f.1.val Y.2.val hx0 hy0).1 X =
        augmentedDistance e f (Dp f.1.val Y.2.val hx0 hy0).2 X ∧
        ¬ RE e f (Dp f.1.val Y.2.val hx0 hy0).1 ∧
        ¬ RE e f (Dp f.1.val Y.2.val hx0 hy0).2 := by
      by_cases hYtop : Y.2.val ≤ e.2.val
      · have hhY_t : hYVal e f Y = tVal e f := by
          have := hYf.2.1
          rw [max_eq_left hYtop] at this
          simp only [a1Val] at this; omega
        exact boundary_RX_top H hX hXx hx0 hy0 hXlef (by omega) hYtop
      · have hhY_y : hYVal e f Y = a1Val e f - Y.2.val := by
          have := hYf.2.1
          rw [max_eq_right (by omega)] at this
          exact this
        apply boundary_RX_diag H hX hXx hx0 hy0 hXlef (by omega) (by omega)
        · simp only [yHx, a1Val] at hhY_y ⊢; omega
        · simp only [a1Val] at hhY_y; omega
    refine notResolved3_of_Dp f.1.val Y.2.val hx0 hy0 hb.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hb.2.1, adist_RF_of_not_RE hY hb.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨hYx, le_refl _⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)

private lemma case_3B_Zle {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val ≤ f.1.val)
    (hZlef : Z.1.val ≤ f.1.val) (hXhi : yLy e f Y - 1 ≤ X.2.val) :
    NotResolved3 e f X Y Z := by
  have hYf := RF_le_fx H hY hYx
  have hyHx_bd := RE_yHx_bounds H hX
  have hZc := normal_coords H hZ
  have hZyle : Z.2.val ≤ a1Val e f + 1 := hZc.2.2.1 hZlef
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx3 := H.dx_ge_three
  have hdx := H.hdx
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hZle : Z.2.val ≤ yHx e f X
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : yHx e f X + 1 < m := by omega
    have hb := boundary_RX_corner H hX hXx hx0 hy0
    refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx0 hy0 hb.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hb.2.1, adist_RF_of_not_RE hY hb.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hZle⟩)
  · have hXgtf : f.1.val < X.1.val := by
      by_contra hle
      have hhX := RE_hX_le_fx H hX (by omega)
      simp only [yHx, a1Val, b1Val] at hZle hZyle hhX hXhi hYf hbb ⊢
      omega
    have hx0 : (X.1.val - 1) + 1 < n := by omega
    have hy0 : Z.2.val + 1 < m := by omega
    refine notResolved3_of_Dp (X.1.val - 1) Z.2.val hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, le_refl _⟩)

theorem case_3B {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : Y.1.val ≤ f.1.val) :
    NotResolved3 e f X Y Z := by
  have hYf := RF_le_fx H hY hYx
  have hyLy_bd := RF_yLy_bounds H hY
  have hyHx_bd := RE_yHx_bounds H hX
  have hZc := normal_coords H hZ
  have hbb := H.band_bounds
  have hfx := H.fx_add_dx
  have hdx3 := H.dx_ge_three
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  by_cases hZge : e.1.val ≤ Z.1.val
  · exact case_3B_Zge H hX hY hZ hXx hYx hZge
  · have hZlt : Z.1.val < e.1.val := by omega
    have hZyle : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZlt
    by_cases hXlow : X.2.val + 2 ≤ yLy e f Y
    · let ym := max X.2.val Z.2.val
      have hx0 : (e.1.val - 1) + 1 < n := by omega
      have hy0 : ym + 1 < m := by simp only [ym]; omega
      refine notResolved3_of_Dp (e.1.val - 1) ym hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, ym]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, ym]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [ym]; omega⟩)
      · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV, ym]; omega),
            adist_RF_of_le_yLy H hY (by simp only [Dp, mkV, ym]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [ym]; omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [ym]; omega⟩)
    · have hXhi : yLy e f Y - 1 ≤ X.2.val := by omega
      by_cases hZgtf : f.1.val < Z.1.val
      · by_cases hXlef : X.1.val ≤ f.1.val
        · exact case_3B_Zmid_Xle H hX hY hZ hXx hYx hZgtf hZlt hXlef hXhi
        · have hZyge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZgtf
          let xm := min X.1.val Z.1.val
          have hx0 : (xm - 1) + 1 < n := by simp only [xm]; omega
          have hy0 : (Z.2.val - 1) + 1 < m := by omega
          refine notResolved3_of_Dp (xm - 1) (Z.2.val - 1) hx0 hy0 ?_ ?_ ?_
          · rw [adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV, xm]; omega) (by simp only [Dp, mkV]; omega),
                adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV, xm]; omega) (by simp only [Dp, mkV]; omega)]
            exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by simp only [xm]; omega, by omega⟩)
          · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
                adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
            exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by simp only [xm]; omega, by omega⟩)
          · rw [S3_normal_dist hZ, S3_normal_dist hZ]
            exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by simp only [xm]; omega, by omega⟩)
      · exact case_3B_Zle H hX hY hZ hXx hYx (by omega) hXhi

end GridMD.LB4.P1


-- === LB4_3CI.lean ===

namespace GridMD.LB4.P2

open OMA.S_arxiv_2010_11023 GridMD GridMD.LB4
open scoped Classical

/-! Module 2: Case LB4-3C-I (X in RE with X.x < e.x, Y in RF with f.x < Y.x, Z in N with e.x <= Z.x) -/

private lemma leaf1 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hZx : e.1.val ≤ Z.1.val)
    (hguard : (f.1.val < X.1.val ∧ X.2.val < f.2.val) ∨
              (X.1.val ≤ f.1.val ∧ f.2.val ≤ X.2.val)) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six
  have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hZc := normal_coords H hZ
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : f.1.val + 1 < n := by omega
  have hy : (f.2.val - 1) + 1 < m := by omega
  have hu : gridDistance (Dm f.1.val (f.2.val - 1) hx hy).1 f = 1 := by
    simp only [gridDistance_eq, Dm, mkV]; omega
  have hv : gridDistance (Dm f.1.val (f.2.val - 1) hx hy).2 f = 1 := by
    simp only [gridDistance_eq, Dm, mkV]; omega
  have hYu := adist_nbr_f_RF H hY hu
  have hYv := adist_nbr_f_RF H hY hv
  refine notResolved3_of_Dm f.1.val (f.2.val - 1) hx hy ?_ ?_ ?_
  · rw [adist_RE_of_not_RF hX hYu.2, adist_RE_of_not_RF hX hYv.2]
    rcases hguard with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gridDistance_Dm_eq hx hy (Or.inl ⟨by omega, by omega⟩)
    · exact gridDistance_Dm_eq hx hy (Or.inr ⟨by omega, by omega⟩)
  · rw [hYu.1, hYv.1]
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dm_eq hx hy (Or.inl ⟨by omega, by omega⟩)

private lemma leaf2 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hguard : (Y.1.val ≤ e.1.val - 1 ∧ Y.2.val ≤ yHx e f X) ∨
              (e.1.val ≤ Y.1.val ∧ yHx e f X + 1 ≤ Y.2.val)) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hbb := H.band_bounds
  have hXb := RE_yHx_bounds H hX
  have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 hZx
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : (e.1.val - 1) + 1 < n := by omega
  have hy : yHx e f X + 1 < m := by omega
  have hbc := boundary_RX_corner H hX hXx hx hy
  refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx hy hbc.1 ?_ ?_
  · rw [adist_RF_of_not_RE hY hbc.2.1, adist_RF_of_not_RE hY hbc.2.2]
    rcases hguard with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gridDistance_Dp_eq hx hy (Or.inl ⟨h1, h2⟩)
    · exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, h2⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)

private lemma leaf3 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYxe : Y.1.val ≤ e.1.val - 1) (hYge : yHx e f X + 1 ≤ Y.2.val)
    (hXyZ : X.2.val < Z.2.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hbb := H.band_bounds
  have hYy := RF_y_lt H hY
  have hZc := normal_coords H hZ
  have hZy_lo : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZx
  have hZy_hi : Z.2.val ≤ b1Val e f + 1 := hZc.2.1
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  let y0 := max X.2.val Y.2.val
  have hy0_lo : yHx e f X + 1 ≤ y0 := by simp only [y0]; omega
  have hy0_hi : y0 + 1 ≤ Z.2.val := by simp only [y0]; omega
  have hx : (e.1.val - 1) + 1 < n := by omega
  have hy : y0 + 1 < m := by omega
  refine notResolved3_of_Dp (e.1.val - 1) y0 hx hy ?_ ?_ ?_
  · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
        adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inl ⟨by omega, by simp only [y0]; omega⟩)
  · rw [adist_RF_of_ge_x_le_b1 H hY hYx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
        adist_RF_of_ge_x_le_b1 H hY hYx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inl ⟨hYxe, by simp only [y0]; omega⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, hy0_hi⟩)

private lemma leaf4 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYge : yHx e f X + 1 ≤ Y.2.val)
    (hZXy : Z.2.val ≤ X.2.val) (hYXx : Y.1.val < X.1.val) :
    NotResolved3 e f X Y Z := by
  have hbb := H.band_bounds
  have hYy := RF_y_lt H hY
  have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 hZx
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : (X.1.val - 1) + 1 < n := by omega
  have hy : Y.2.val + 1 < m := by omega
  refine notResolved3_of_Dp (X.1.val - 1) Y.2.val hx hy ?_ ?_ ?_
  · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
        adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)
  · rw [adist_RF_of_ge_x_le_b1 H hY hYx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
        adist_RF_of_ge_x_le_b1 H hY hYx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inl ⟨by omega, le_refl _⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)

private lemma yHx_ge_a1_of_leaf5 {m n : ℕ} {e f X : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hXx : X.1.val < e.1.val)
    (hF1 : (X.1.val ≤ f.1.val ∧ X.2.val < f.2.val) ∨ (f.1.val < X.1.val ∧ f.2.val ≤ X.2.val))
    (hXb : b1Val e f ≤ X.2.val) :
    a1Val e f ≤ yHx e f X := by
  have hdx := H.hdx
  have hfx := H.fx_add_dx
  have hdy := H.hdy
  have hey := H.ey_add_dy
  have hb1 := H.b1_eq
  rcases hF1 with ⟨hxf, hfy⟩ | ⟨hxf, hfy⟩
  · have hh := RE_hX_le_fx H hX hxf
    rw [min_eq_right (by omega)] at hh
    simp only [yHx, a1Val, b1Val, dxVal] at hh hXb hdx ⊢; omega
  · have hh := (RE_mid H hX (by omega) (by omega)).2
    rw [min_eq_left hfy] at hh
    simp only [yHx, a1Val, dxVal, dyVal] at hh hfx hdy hey ⊢; omega

private lemma leaf5 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hF1 : (X.1.val ≤ f.1.val ∧ X.2.val < f.2.val) ∨ (f.1.val < X.1.val ∧ f.2.val ≤ X.2.val))
    (hYge : yHx e f X + 1 ≤ Y.2.val)
    (hZXy : Z.2.val ≤ X.2.val) (hXYx : X.1.val ≤ Y.1.val) (hXpos : 1 ≤ X.1.val) :
    NotResolved3 e f X Y Z := by
  have hbb := H.band_bounds
  have hYy := RF_y_lt H hY
  have hYly := (RF_yLy_bounds H hY).2.2
  have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 hZx
  have hyhx : a1Val e f ≤ yHx e f X := yHx_ge_a1_of_leaf5 H hX hXx hF1 (by omega)
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : (X.1.val - 1) + 1 < n := by omega
  have hy : (Y.2.val - 1) + 1 < m := by omega
  refine notResolved3_of_Dp (X.1.val - 1) (Y.2.val - 1) hx hy ?_ ?_ ?_
  · rw [adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
        adist_RE_of_le_x_ge_a1 H hX hXx (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)
  · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
        adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)

private lemma leaf6 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hF1 : (X.1.val ≤ f.1.val ∧ X.2.val < f.2.val) ∨ (f.1.val < X.1.val ∧ f.2.val ≤ X.2.val))
    (hYxe : Y.1.val ≤ e.1.val - 1) (hYge : yHx e f X + 1 ≤ Y.2.val)
    (hZXy : Z.2.val ≤ X.2.val) (hX0 : X.1.val = 0) (hhXle : hXVal e f X ≤ e.1.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.hdx
  have hfx := H.fx_add_dx
  have hbb := H.band_bounds
  have hm7 := H.m_ge_seven
  have hh1 := RE_hX_pos H hX
  have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 hZx
  have hXfy : X.2.val < f.2.val := by rcases hF1 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hhX_eq : hXVal e f X = X.2.val - a1Val e f - 1 := by
    have h := RE_hX_le_fx H hX (by omega)
    rw [min_eq_right (by omega)] at h
    exact h
  have hhX_ge : dxVal e f - 1 ≤ hXVal e f X := by
    simp only [b1Val] at hZy; omega
  have hYmid : Y.2.val + 1 ≤ a1Val e f + (Y.1.val - f.1.val) :=
    (RF_mid H hY (by omega) (by omega)).1
  have hYx_ge : (e.1.val - hXVal e f X) + 1 ≤ Y.1.val := by
    simp only [yHx, a1Val, dxVal] at hYge hYmid hhX_ge hfx hdx; omega
  have hYy_ge : 1 ≤ Y.2.val := by
    have hyhx := yHx_ge_a1_of_leaf5 H hX hXx hF1 (by omega)
    omega
  have he1 := e.1.isLt
  have hx : (e.1.val - hXVal e f X) + 1 < n := by omega
  have hy : 0 + 1 < m := by omega
  have hbt := boundary_RX_top H hX hXx hx hy (by omega) (by omega) (Nat.zero_le _)
  refine notResolved3_of_Dp (e.1.val - hXVal e f X) 0 hx hy hbt.1 ?_ ?_
  · rw [adist_RF_of_not_RE hY hbt.2.1, adist_RF_of_not_RE hY hbt.2.2]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨hYx_ge, hYy_ge⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)

private lemma leaf7 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYge : yHx e f X + 1 ≤ Y.2.val)
    (hX0 : X.1.val = 0) (hhXgt : e.1.val < hXVal e f X) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hn4 := H.n_ge_four
  have hbb := H.band_bounds
  have hXb := RE_yHx_bounds H hX
  have hZy : b1Val e f ≤ Z.2.val := (normal_coords H hZ).2.2.2.2 hZx
  have hf2 := f.2.isLt
  let y0 := e.2.val + hXVal e f X - e.1.val
  have hx : 0 + 1 < n := by omega
  have hy : y0 + 1 < m := by simp only [y0, yHx] at hXb ⊢; omega
  have hbd := boundary_RX_diag H hX hXx hx hy (by omega) (by omega)
    (by simp only [y0]; omega) (by simp only [y0, yHx]; omega) (by simp only [y0]; omega)
  refine notResolved3_of_Dp 0 y0 hx hy hbd.1 ?_ ?_
  · rw [adist_RF_of_not_RE hY hbd.2.1, adist_RF_of_not_RE hY hbd.2.2]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by simp only [y0, yHx] at hYge ⊢; omega⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by simp only [y0, yHx] at hXb ⊢; omega⟩)

private lemma yLy_le_Xy_of_3CIb {m n : ℕ} {e f X Y : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y)
    (hYe : e.1.val ≤ Y.1.val) (hYle : Y.2.val ≤ yHx e f X) :
    yLy e f Y ≤ X.2.val := by
  have hhY := RF_hY_ge_ex H hY hYe
  have hYy := RF_y_lt H hY
  have hXy := RE_y_ge H hX
  have hYbd := RF_yLy_bounds H hY
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hyLy_eq : yLy e f Y = max e.2.val Y.2.val + tVal e f + 2 := by
    simp only [yLy, hhY]; omega
  by_cases hey : Y.2.val ≤ e.2.val
  · rw [max_eq_left hey] at hyLy_eq
    simp only [a1Val] at hXy; omega
  · rw [max_eq_right (by omega)] at hyLy_eq
    by_cases hfy : X.2.val ≤ f.2.val
    · have := RE_yHx_le_fy H hX hfy; omega
    · omega

private lemma leaf8 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYle : yLy e f Y ≤ X.2.val) (hXxf : f.1.val < X.1.val) (hZge : yLy e f Y ≤ Z.2.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hYbd := RF_yLy_bounds H hY
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : f.1.val + 1 < n := by omega
  have hy : (yLy e f Y - 1) + 1 < m := by omega
  have hbc := boundary_RY_corner H hY hYx hx hy
  refine notResolved3_of_Dp f.1.val (yLy e f Y - 1) hx hy ?_ hbc.1 ?_
  · rw [adist_RE_of_not_RF hX hbc.2.1, adist_RE_of_not_RF hX hbc.2.2]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨hXxf, by omega⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, by omega⟩)

private lemma leaf9 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYe : e.1.val ≤ Y.1.val) (hXxf : f.1.val < X.1.val) (hXfy : f.2.val ≤ X.2.val) :
    NotResolved3 e f X Y Z := by
  have hbb := H.band_bounds
  have hYy := RF_y_lt H hY
  have hZc := normal_coords H hZ
  have hZy_lo : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZx
  have hZy_hi : Z.2.val ≤ b1Val e f + 1 := hZc.2.1
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : X.1.val + 1 < n := by omega
  have hy : Z.2.val + 1 < m := by omega
  refine notResolved3_of_Dm X.1.val Z.2.val hx hy ?_ ?_ ?_
  · exact adist_Dm_same_ef hx hy (by omega) hXx (by omega) (by omega) (Or.inr ⟨le_refl _, by omega⟩)
  · exact adist_Dm_same_ef hx hy (by omega) hXx (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  · exact adist_Dm_same_ef hx hy (by omega) hXx (by omega) (by omega) (Or.inl ⟨by omega, le_refl _⟩)

private lemma leaf10 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val)
    (hYe : e.1.val ≤ Y.1.val) (hYle : yLy e f Y ≤ X.2.val)
    (hXxf : X.1.val ≤ f.1.val) (hXyZ : X.2.val < Z.2.val) :
    NotResolved3 e f X Y Z := by
  have hfx := H.fx_add_dx
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have hhYle := RF_hY_le_max H hY
  have hYbd := RF_yLy_bounds H hY
  have hZy_hi : Z.2.val ≤ b1Val e f + 1 := (normal_coords H hZ).2.1
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  let x0 := f.1.val + 1 + (X.2.val - yLy e f Y)
  have hx0_eq : x0 + f.2.val = X.2.val + f.1.val + hYVal e f Y := by
    simp only [x0, yLy] at hYle hYbd ⊢; omega
  have hx0_hi : x0 + 1 ≤ e.1.val := by
    simp only [dxVal] at hfx hhYle; omega
  have hx : x0 + 1 < n := by omega
  have hy : X.2.val + 1 < m := by omega
  have hbd := boundary_RY_diag H hY hYx hx hy
    (by simp only [x0]; omega) (by omega) (by omega) (by omega) hx0_eq
  refine notResolved3_of_Dp x0 X.2.val hx hy ?_ hbd.1 ?_
  · rw [adist_RE_of_not_RF hX hbd.2.1, adist_RE_of_not_RF hX hbd.2.2]
    exact gridDistance_Dp_eq hx hy (Or.inl ⟨by simp only [x0]; omega, le_refl _⟩)
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    exact gridDistance_Dp_eq hx hy (Or.inr ⟨by omega, hXyZ⟩)

private lemma leaf11 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hZx : e.1.val ≤ Z.1.val) (hYe : e.1.val ≤ Y.1.val)
    (hXxf : X.1.val ≤ f.1.val) (hZXy : Z.2.val < X.2.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three
  have hfx := H.fx_add_dx
  have hbb := H.band_bounds
  have hYy := RF_y_lt H hY
  have hZc := normal_coords H hZ
  have hZy_lo : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZx
  have hZy_hi : Z.2.val ≤ b1Val e f + 1 := hZc.2.1
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  have hx : (e.1.val - 1) + 1 < n := by omega
  have hy : Z.2.val + 1 < m := by omega
  refine notResolved3_of_Dm (e.1.val - 1) Z.2.val hx hy ?_ ?_ ?_
  · exact adist_Dm_same_ef hx hy (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, hZXy⟩)
  · exact adist_Dm_same_ef hx hy (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  · exact adist_Dm_same_ef hx hy (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, le_refl _⟩)

private lemma leaf12 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hZx : e.1.val ≤ Z.1.val) (hYe : e.1.val ≤ Y.1.val)
    (hYle : Y.2.val ≤ yHx e f X) (hYlyX : yLy e f Y ≤ X.2.val)
    (hXfy : X.2.val < f.2.val) (hXyZ : X.2.val = Z.2.val) :
    NotResolved3 e f X Y Z := by
  have hfx := H.fx_add_dx
  have hb1 := H.b1_eq
  have hbb := H.band_bounds
  have ht := H.ht
  have hhYle := RF_hY_le_max H hY
  have hYbd := RF_yLy_bounds H hY
  have hYeq := RF_gridDistance_eq H hY
  have hXle := RE_yHx_le_fy H hX (by omega)
  have hZc := normal_coords H hZ
  have hZy_lo : b1Val e f ≤ Z.2.val := hZc.2.2.2.2 hZx
  have hZy_hi : Z.2.val ≤ b1Val e f + 1 := hZc.2.1
  have he1 := e.1.isLt
  have hf2 := f.2.isLt
  let k := Z.2.val
  let x0 := f.1.val + 1 + (k - yLy e f Y)
  have hx0_eq : x0 + f.2.val = f.1.val + k + hYVal e f Y := by
    simp only [x0, k, yLy] at hYlyX hYbd ⊢; omega
  have hx0_le : x0 ≤ e.1.val := by
    simp only [dxVal] at hfx hhYle ⊢; omega
  have hx0_lt : x0 < n := by omega
  let u : Vertex m n := mkV x0 (k - 1) hx0_lt (by simp only [k]; omega)
  let v : Vertex m n := mkV x0 (k + 1) hx0_lt (by simp only [k]; omega)
  have huv : u ≠ v := by
    intro h
    have h2 := congrArg (fun p : Vertex m n => p.2.val) h
    simp only [u, v, mkV, k] at h2; omega
  refine ⟨u, v, huv, ?_, ?_, ?_⟩
  · rw [adist_RE_of_ge_yHx H hX (by simp only [u, mkV, k]; omega),
        adist_RE_of_ge_yHx H hX (by simp only [v, mkV, k]; omega)]
    simp only [gridDistance_eq, u, v, mkV, k]; omega
  · rw [adist_RF_eq hY u, adist_RF_eq hY v]
    have d1 : gridDistance u Y = (Y.1.val - x0) + (k - 1 - Y.2.val) := by
      simp only [gridDistance_eq, u, mkV, k]; omega
    have d2 : gridDistance v Y = (Y.1.val - x0) + (k + 1 - Y.2.val) := by
      simp only [gridDistance_eq, v, mkV, k]; omega
    have d3 : gridDistance u f = (x0 - f.1.val) + (f.2.val - (k - 1)) := by
      simp only [gridDistance_eq, u, mkV, x0, k]; omega
    have d4 : gridDistance v f = (x0 - f.1.val) + (f.2.val - (k + 1)) := by
      simp only [gridDistance_eq, v, mkV, x0, k]; omega
    have d5 : gridDistance f Y = (Y.1.val - f.1.val) + (f.2.val - Y.2.val) := by
      simp only [gridDistance_eq]; omega
    omega
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    simp only [gridDistance_eq, u, v, mkV, k]; omega

theorem case_3CI {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val) (hZx : e.1.val ≤ Z.1.val) :
    NotResolved3 e f X Y Z := by
  by_cases h1 : (f.1.val < X.1.val ∧ X.2.val < f.2.val) ∨
                (X.1.val ≤ f.1.val ∧ f.2.val ≤ X.2.val)
  · exact leaf1 H hX hY hZ hZx h1
  · have hF1 : (X.1.val ≤ f.1.val ∧ X.2.val < f.2.val) ∨
               (f.1.val < X.1.val ∧ f.2.val ≤ X.2.val) := by omega
    by_cases h2 : (Y.1.val ≤ e.1.val - 1 ∧ Y.2.val ≤ yHx e f X) ∨
                  (e.1.val ≤ Y.1.val ∧ yHx e f X + 1 ≤ Y.2.val)
    · exact leaf2 H hX hY hZ hXx hZx h2
    · by_cases hYxe : Y.1.val ≤ e.1.val - 1
      · have hYge : yHx e f X + 1 ≤ Y.2.val := by omega
        by_cases h3 : X.2.val < Z.2.val
        · exact leaf3 H hX hY hZ hXx hYx hZx hYxe hYge h3
        · have hZXy : Z.2.val ≤ X.2.val := by omega
          by_cases h4 : Y.1.val < X.1.val
          · exact leaf4 H hX hY hZ hXx hYx hZx hYge hZXy h4
          · have hXYx : X.1.val ≤ Y.1.val := by omega
            by_cases h5 : 1 ≤ X.1.val
            · exact leaf5 H hX hY hZ hXx hZx hF1 hYge hZXy hXYx h5
            · have hX0 : X.1.val = 0 := by omega
              by_cases h6 : hXVal e f X ≤ e.1.val
              · exact leaf6 H hX hY hZ hXx hYx hZx hF1 hYxe hYge hZXy hX0 h6
              · exact leaf7 H hX hY hZ hXx hYx hZx hYge hX0 (by omega)
      · have hdx := H.dx_ge_three
        have hfx := H.fx_add_dx
        have hYe : e.1.val ≤ Y.1.val := by omega
        have hYle : Y.2.val ≤ yHx e f X := by omega
        have hYlyX : yLy e f Y ≤ X.2.val := yLy_le_Xy_of_3CIb H hX hY hYe hYle
        by_cases hXxf : f.1.val < X.1.val
        · by_cases h8 : yLy e f Y ≤ Z.2.val
          · exact leaf8 H hX hY hZ hYx hZx hYlyX hXxf h8
          · have hXfy : f.2.val ≤ X.2.val := by
              rcases hF1 with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> omega
            exact leaf9 H hY hZ hXx hZx hYe hXxf hXfy
        · have hXxf' : X.1.val ≤ f.1.val := by omega
          have hXfy : X.2.val < f.2.val := by
            rcases hF1 with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> omega
          by_cases h10 : X.2.val < Z.2.val
          · exact leaf10 H hX hY hZ hYx hZx hYe hYlyX hXxf' h10
          · by_cases h11 : Z.2.val < X.2.val
            · exact leaf11 H hY hZ hZx hYe hXxf' h11
            · exact leaf12 H hX hY hZ hZx hYe hYle hYlyX hXfy (by omega)

end GridMD.LB4.P2


-- === LB4_3CII.lean ===

namespace GridMD.LB4.P3

open OMA.S_arxiv_2010_11023 GridMD GridMD.LB4
open scoped Classical

/-! ### Module 3: Case LB4-3C-II (X in RE with X.x < e.x, Y in RF with f.x < Y.x, Z in N with f.x < Z.x < e.x) -/

/-! #### Filter lemmas using N_G(e) and N_G(f) -/

private lemma filter_e {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hZe : Z.1.val < e.1.val)
    (hYcond : (Y.1.val < e.1.val ∧ e.2.val < Y.2.val) ∨ (e.1.val ≤ Y.1.val ∧ Y.2.val ≤ e.2.val)) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six; have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hZc := normal_coords H hZ
  have hf2 := f.2.isLt
  let u : Vertex m n := mkV (e.1.val - 1) e.2.val (by omega) e.2.isLt
  let v : Vertex m n := mkV e.1.val (e.2.val + 1) e.1.isLt (by omega)
  have huv : u ≠ v := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
    simp only [u, v, mkV] at this; omega
  have hu : gridDistance u e = 1 := by simp only [gridDistance_eq, u, mkV]; omega
  have hv : gridDistance v e = 1 := by simp only [gridDistance_eq, v, mkV]; omega
  have hXu := adist_nbr_e_RE H hX hu
  have hXv := adist_nbr_e_RE H hX hv
  refine ⟨u, v, huv, by rw [hXu.1, hXv.1], ?_, ?_⟩
  · rw [adist_RF_of_not_RE hY hXu.2, adist_RF_of_not_RE hY hXv.2]
    simp only [gridDistance_eq, u, v, mkV]; omega
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    simp only [gridDistance_eq, u, v, mkV]; omega

private lemma filter_f {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hZf : f.1.val < Z.1.val)
    (hXcond : (f.1.val < X.1.val ∧ X.2.val < f.2.val) ∨ (X.1.val ≤ f.1.val ∧ f.2.val ≤ X.2.val)) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.dy_ge_six; have hey := H.ey_add_dy
  have hbb := H.band_bounds
  have hZc := normal_coords H hZ
  have he1 := e.1.isLt
  let u : Vertex m n := mkV (f.1.val + 1) f.2.val (by omega) f.2.isLt
  let v : Vertex m n := mkV f.1.val (f.2.val - 1) f.1.isLt (by omega)
  have huv : u ≠ v := by
    intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
    simp only [u, v, mkV] at this; omega
  have hu : gridDistance u f = 1 := by simp only [gridDistance_eq, u, mkV]; omega
  have hv : gridDistance v f = 1 := by simp only [gridDistance_eq, v, mkV]; omega
  have hYu := adist_nbr_f_RF H hY hu
  have hYv := adist_nbr_f_RF H hY hv
  refine ⟨u, v, huv, ?_, by rw [hYu.1, hYv.1], ?_⟩
  · rw [adist_RE_of_not_RF hX hYu.2, adist_RE_of_not_RF hX hYv.2]
    simp only [gridDistance_eq, u, v, mkV]; omega
  · rw [S3_normal_dist hZ, S3_normal_dist hZ]
    simp only [gridDistance_eq, u, v, mkV]; omega

/-! #### Subcase 3C-II.1: f.x < X.x < e.x, f.y <= X.y, f.x < Y.x < e.x, Y.y <= e.y (9 leaves) -/

private lemma case_3CII_1 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXf : f.1.val < X.1.val) (hXe : X.1.val < e.1.val) (hXy : f.2.val ≤ X.2.val)
    (hYf : f.1.val < Y.1.val) (hYe : Y.1.val < e.1.val) (hYy : Y.2.val ≤ e.2.val)
    (hZf : f.1.val < Z.1.val) (hZe : Z.1.val < e.1.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.hdy; have hey := H.ey_add_dy
  have hb1 := H.b1_eq; have hbb := H.band_bounds
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hZy_ge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZf
  have hZy_le : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZe
  have hZmid := (normal_coords H hZ).2.2.2.1 (by omega) (by omega)
  have hXbd := RE_yHx_bounds H hX
  have hYbd := RF_yLy_bounds H hY
  have hhX : hXVal e f X = (e.1.val - X.1.val) + tVal e f := by
    have hm := (RE_mid H hX (by omega) (by omega)).2
    rw [min_eq_left hXy] at hm
    simp only [a1Val, b1Val, dxVal, dyVal] at hm hfx hdy hey hb1 ⊢; omega
  have hhY : hYVal e f Y = (Y.1.val - f.1.val) + tVal e f := by
    have hm := (RF_mid H hY (by omega) (by omega)).2
    rw [max_eq_left hYy] at hm
    simp only [a1Val] at hm ⊢; omega
  -- Leaf 3: Z.y <= yHx
  by_cases hZ1 : Z.2.val ≤ yHx e f X
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : yHx e f X + 1 < m := by omega
    have hbd := boundary_RX_corner H hX hXe hx0 hy0
    refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx0 hy0 hbd.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hbd.2.1, adist_RF_of_not_RE hY hbd.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hZ1⟩)
  -- Leaf 4: yLy <= Z.y
  by_cases hZ2 : yLy e f Y ≤ Z.2.val
  · have hx0 : f.1.val + 1 < n := by omega
    have hy0 : (yLy e f Y - 1) + 1 < m := by omega
    have hbd := boundary_RY_corner H hY hYf hx0 hy0
    refine notResolved3_of_Dp f.1.val (yLy e f Y - 1) hx0 hy0 ?_ hbd.1 ?_
    · rw [adist_RE_of_not_RF hX hbd.2.1, adist_RE_of_not_RF hX hbd.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  -- Now yHx + 1 <= Z.y and Z.y + 1 <= yLy
  -- Leaf 5: X.x = Y.x = Z.x -> H(Z.x, Z.y)
  by_cases heq_xyz : X.1.val = Z.1.val ∧ Y.1.val = Z.1.val
  · let u : Vertex m n := mkV (Z.1.val - 1) Z.2.val (by omega) Z.2.isLt
    let v : Vertex m n := mkV (Z.1.val + 1) Z.2.val (by omega) Z.2.isLt
    have huv : u ≠ v := by
      intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [u, v, mkV] at this; omega
    refine ⟨u, v, huv, ?_, ?_, ?_⟩
    · rw [adist_RE_of_ge_yHx H hX (by simp only [u, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [adist_RF_of_le_yLy H hY (by simp only [u, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [v, mkV]; omega)]
      simp only [gridDistance_eq, u, v, mkV]; omega
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      simp only [gridDistance_eq, u, v, mkV]; omega
  -- Leaf 6: max(X.x, Y.x) < Z.x -> Dp(M, a1 + M - X.x) on ∂R_X
  by_cases hgt : max X.1.val Y.1.val < Z.1.val
  · let M := max X.1.val Y.1.val
    let y0 := a1Val e f + M - X.1.val
    have hMx : X.1.val ≤ M := le_max_left _ _
    have hMy : Y.1.val ≤ M := le_max_right _ _
    have hMz : M < Z.1.val := hgt
    have hx0 : M + 1 < n := by omega
    have hy0_le : y0 ≤ yHx e f X := by
      simp only [y0, yHx, a1Val, hhX]; omega
    have hy0 : y0 + 1 < m := by omega
    have hdiag : M + e.2.val + hXVal e f X = y0 + e.1.val := by
      simp only [y0, a1Val, hhX]; omega
    have hbd := boundary_RX_diag H hX hXe hx0 hy0 hMx (by omega)
      (by simp only [y0, a1Val]; omega) hy0_le hdiag
    refine notResolved3_of_Dp M y0 hx0 hy0 hbd.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hbd.2.1, adist_RF_of_not_RE hY hbd.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨hMy, by simp only [y0]; omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by simp only [y0]; omega⟩)
  -- Leaf 7: Z.x < min(X.x, Y.x) -> Dp(m0, b1 + 1 + m0 - Y.x) on ∂R_Y
  by_cases hlt : Z.1.val < min X.1.val Y.1.val
  · let m0 := min X.1.val Y.1.val - 1
    let y0 := b1Val e f + 1 + m0 - Y.1.val
    have hm0x : m0 + 1 ≤ X.1.val := by simp only [m0]; omega
    have hm0y : m0 + 1 ≤ Y.1.val := by simp only [m0]; omega
    have hzm0 : Z.1.val ≤ m0 := by simp only [m0]; omega
    have hx0 : m0 + 1 < n := by omega
    have hy0_ge : yLy e f Y ≤ y0 + 1 := by
      simp only [y0, yLy, hhY]; omega
    have hy0_le : y0 + 1 ≤ f.2.val := by
      simp only [y0]; omega
    have hy0 : y0 + 1 < m := by omega
    have hdiag : m0 + f.2.val = y0 + f.1.val + hYVal e f Y := by
      simp only [y0, hhY]; omega
    have hbd := boundary_RY_diag H hY hYf hx0 hy0 (by omega) hm0y hy0_ge hy0_le hdiag
    refine notResolved3_of_Dp m0 y0 hx0 hy0 ?_ hbd.1 ?_
    · rw [adist_RE_of_not_RF hX hbd.2.1, adist_RE_of_not_RF hX hbd.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨hm0x, by simp only [y0]; omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      have hZy0 : Z.2.val ≤ y0 := by
        simp only [y0, b1Val, dxVal] at hfx ⊢; omega
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨hzm0, hZy0⟩)
  -- Leaf 8: X.x < Z.x <= Y.x -> Dm(Z.x - 1, Z.y) via adist_Dm_same_ef
  by_cases h8 : X.1.val < Z.1.val ∧ Z.1.val ≤ Y.1.val
  · have hx0 : (Z.1.val - 1) + 1 < n := by omega
    have hy0 : Z.2.val + 1 < m := by omega
    refine notResolved3_of_Dm (Z.1.val - 1) Z.2.val hx0 hy0 ?_ ?_ ?_
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
  -- Leaf 9: X.x = Z.x < Y.x -> Dm(Z.x, Z.y - 1) via adist_Dm_same_ef
  by_cases h9 : X.1.val = Z.1.val ∧ Z.1.val < Y.1.val
  · have hx0 : Z.1.val + 1 < n := by omega
    have hy0 : (Z.2.val - 1) + 1 < m := by omega
    refine notResolved3_of_Dm Z.1.val (Z.2.val - 1) hx0 hy0 ?_ ?_ ?_
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)
  -- Leaf 10: Y.x < Z.x <= X.x -> Dp(Z.x - 1, Z.y - 1)
  by_cases h10 : Y.1.val < Z.1.val ∧ Z.1.val ≤ X.1.val
  · have hx0 : (Z.1.val - 1) + 1 < n := by omega
    have hy0 : (Z.2.val - 1) + 1 < m := by omega
    refine notResolved3_of_Dp (Z.1.val - 1) (Z.2.val - 1) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_le_x_ge_a1 H hX hXe (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  -- Leaf 11: Y.x = Z.x < X.x -> Dp(Z.x, Z.y)
  · have h11 : Y.1.val = Z.1.val ∧ Z.1.val < X.1.val := by omega
    have hx0 : Z.1.val + 1 < n := by omega
    have hy0 : Z.2.val + 1 < m := by omega
    refine notResolved3_of_Dp Z.1.val Z.2.val hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_ge_x_le_b1 H hY hYf (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨le_refl _, le_refl _⟩)

/-! #### Subcase 3C-II.2: X.x <= f.x, X.y < f.y, f.x < Y.x < e.x, Y.y <= e.y (3 leaves) -/

private lemma case_3CII_2 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXf : X.1.val ≤ f.1.val)
    (hYf : f.1.val < Y.1.val) (hYe : Y.1.val < e.1.val) (hYy : Y.2.val ≤ e.2.val)
    (hZf : f.1.val < Z.1.val) (hZe : Z.1.val < e.1.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hbb := H.band_bounds
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hZy_ge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZf
  have hZy_le : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZe
  have hXbd := RE_yHx_bounds H hX
  have hXe : X.1.val < e.1.val := by omega
  -- Leaf 12: Z.y <= yHx -> Dp(e.x - 1, yHx)
  by_cases hZ1 : Z.2.val ≤ yHx e f X
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : yHx e f X + 1 < m := by omega
    have hbd := boundary_RX_corner H hX hXe hx0 hy0
    refine notResolved3_of_Dp (e.1.val - 1) (yHx e f X) hx0 hy0 hbd.1 ?_ ?_
    · rw [adist_RF_of_not_RE hY hbd.2.1, adist_RF_of_not_RE hY hbd.2.2]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hZ1⟩)
  -- Leaf 13: Z.y > yHx and X.y <= Z.y -> Dp(e.x - 1, Z.y)
  by_cases hXZ : X.2.val ≤ Z.2.val
  · have hx0 : (e.1.val - 1) + 1 < n := by omega
    have hy0 : Z.2.val + 1 < m := by omega
    refine notResolved3_of_Dp (e.1.val - 1) Z.2.val hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, hXZ⟩)
    · rw [adist_RF_of_ge_x_le_b1 H hY hYf (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
          adist_RF_of_ge_x_le_b1 H hY hYf (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, le_refl _⟩)
  -- Leaf 14: Z.y > yHx and Z.y < X.y -> Dm(min(Y.x, Z.x) - 1, Z.y) via adist_Dm_same_ef
  · let x0 := min Y.1.val Z.1.val - 1
    have hx0 : x0 + 1 < n := by simp only [x0]; omega
    have hy0 : Z.2.val + 1 < m := by omega
    refine notResolved3_of_Dm x0 Z.2.val hx0 hy0 ?_ ?_ ?_
    · exact adist_Dm_same_ef hx0 hy0 (by simp only [x0]; omega) (by simp only [x0]; omega)
        (by omega) (by omega) (Or.inr ⟨by simp only [x0]; omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by simp only [x0]; omega) (by simp only [x0]; omega)
        (by omega) (by omega) (Or.inl ⟨by simp only [x0]; omega, by omega⟩)
    · exact adist_Dm_same_ef hx0 hy0 (by simp only [x0]; omega) (by simp only [x0]; omega)
        (by omega) (by omega) (Or.inl ⟨by simp only [x0]; omega, le_refl _⟩)

/-! #### Subcase 3C-II.3(c) with Z.y < X.y = Y.y (Leaves 21-23, including MacroTW) -/

private lemma case_3CII_3c_lt {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXf : X.1.val ≤ f.1.val) (hYe : e.1.val ≤ Y.1.val)
    (hZf : f.1.val < Z.1.val) (hZe : Z.1.val < e.1.val)
    (hXY : X.2.val = Y.2.val) (hZX : Z.2.val < X.2.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hdy := H.hdy; have hey := H.ey_add_dy
  have hb1 := H.b1_eq; have hbb := H.band_bounds
  have ht := H.ht
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hZy_ge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZf
  have hZy_le : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZe
  have hZmid := (normal_coords H hZ).2.2.2.1 (by omega) (by omega)
  have hXy_ge : a1Val e f + 2 ≤ X.2.val := RE_y_ge H hX
  have hYy_lt : Y.2.val + 1 ≤ b1Val e f := RF_y_lt H hY
  have hXbd := RE_yHx_bounds H hX
  have hYbd := RF_yLy_bounds H hY
  have hXe : X.1.val < e.1.val := by omega
  have hXy_fy : X.2.val ≤ f.2.val := by omega
  have hYy_ey : e.2.val ≤ Y.2.val := by omega
  have hXgap := RE_yHx_le_fy H hX hXy_fy
  have hYgap := RF_yLy_ge_ey H hY hYy_ey
  -- Leaf 21: 1 <= X.x -> Dp(X.x - 1, Z.y - 1)
  by_cases hX1 : 1 ≤ X.1.val
  · have hx0 : (X.1.val - 1) + 1 < n := by omega
    have hy0 : (Z.2.val - 1) + 1 < m := by omega
    refine notResolved3_of_Dp (X.1.val - 1) (Z.2.val - 1) hx0 hy0 ?_ ?_ ?_
    · rw [adist_RE_of_le_x_ge_a1 H hX hXe (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega),
          adist_RE_of_le_x_ge_a1 H hX hXe (by simp only [Dp, mkV]; omega) (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  -- Leaf 22: Y.x + 1 < n -> Dp(Y.x, X.y)
  by_cases hYn : Y.1.val + 1 < n
  · have hy0 : X.2.val + 1 < m := by omega
    refine notResolved3_of_Dp Y.1.val X.2.val hYn hy0 ?_ ?_ ?_
    · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
          adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hYn hy0 (Or.inl ⟨by omega, le_refl _⟩)
    · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
          adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
      exact gridDistance_Dp_eq hYn hy0 (Or.inl ⟨le_refl _, by omega⟩)
    · rw [S3_normal_dist hZ, S3_normal_dist hZ]
      exact gridDistance_Dp_eq hYn hy0 (Or.inl ⟨by omega, by omega⟩)
  -- Leaf 23: X = (0, k), Y = (n - 1, k) -> MacroTW
  · have hX0 : X.1.val = 0 := by omega
    have hYmax : Y.1.val = n - 1 := by have := Y.1.isLt; omega
    have hwx_gt_Z : Z.1.val < e.1.val + Z.2.val - X.2.val := by
      simp only [b1Val, dxVal] at hYy_lt hXY hfx ⊢; omega
    have hwx_lt_e : e.1.val + Z.2.val - X.2.val < e.1.val := by omega
    have hty_ge : e.2.val ≤ Z.2.val - tVal e f - 1 := by
      simp only [a1Val] at hZy_ge ⊢; omega
    have hty_lt_Z : Z.2.val - tVal e f - 1 < Z.2.val := by omega
    have hwy_lt_f : X.2.val + tVal e f + 1 < f.2.val := by omega
    let T : Vertex m n := mkV e.1.val (Z.2.val - tVal e f - 1) e.1.isLt (by omega)
    let W : Vertex m n := mkV (e.1.val + Z.2.val - X.2.val) (X.2.val + tVal e f + 1) (by omega) (by omega)
    have hTW : T ≠ W := by
      intro h; have := congrArg (fun p : Vertex m n => p.1.val) h
      simp only [T, W, mkV] at this; omega
    refine ⟨T, W, hTW, ?_, ?_, ?_⟩
    · -- X = (0, k)
      rw [adist_RE_eq hX T, adist_RE_of_ge_yHx H hX (by simp only [W, mkV]; omega)]
      have dTX : gridDistance T X = e.1.val + (X.2.val - (Z.2.val - tVal e f - 1)) := by
        simp only [gridDistance_eq, T, mkV, hX0]; omega
      have dTe : gridDistance T e = (Z.2.val - tVal e f - 1) - e.2.val := by
        simp only [gridDistance_eq, T, mkV]; omega
      have dfX : gridDistance f X = f.1.val + (f.2.val - X.2.val) := by
        simp only [gridDistance_eq, hX0]; omega
      have dWX : gridDistance W X = (e.1.val + Z.2.val - X.2.val) + (tVal e f + 1) := by
        simp only [gridDistance_eq, W, mkV, hX0]; omega
      simp only [dxVal, dyVal, a1Val, b1Val] at hfx hdy hey hb1 hZy_ge
      omega
    · -- Y = (n - 1, k)
      rw [adist_RF_of_le_yLy H hY (by simp only [T, mkV]; omega), adist_RF_eq hY W]
      have dTY : gridDistance T Y = (Y.1.val - e.1.val) + (X.2.val - (Z.2.val - tVal e f - 1)) := by
        simp only [gridDistance_eq, T, mkV]; omega
      have dWY : gridDistance W Y = (Y.1.val - (e.1.val + Z.2.val - X.2.val)) + (tVal e f + 1) := by
        simp only [gridDistance_eq, W, mkV]; omega
      have dWf : gridDistance W f = ((e.1.val + Z.2.val - X.2.val) - f.1.val) + (f.2.val - (X.2.val + tVal e f + 1)) := by
        simp only [gridDistance_eq, W, mkV]; omega
      have deY : gridDistance e Y = (Y.1.val - e.1.val) + (X.2.val - e.2.val) := by
        simp only [gridDistance_eq]; omega
      simp only [dxVal, dyVal, a1Val, b1Val] at hfx hdy hey hb1 hZy_ge
      omega
    · -- Z in N
      rw [S3_normal_dist hZ, S3_normal_dist hZ]
      have dTZ : gridDistance T Z = (e.1.val - Z.1.val) + (Z.2.val - (Z.2.val - tVal e f - 1)) := by
        simp only [gridDistance_eq, T, mkV]; omega
      have dWZ : gridDistance W Z = ((e.1.val + Z.2.val - X.2.val) - Z.1.val) + (X.2.val + tVal e f + 1 - Z.2.val) := by
        simp only [gridDistance_eq, W, mkV]; omega
      simp only [a1Val] at hZy_ge
      omega

/-! #### Subcase 3C-II.3: X.x <= f.x, X.y < f.y, e.x <= Y.x, e.y < Y.y (9 leaves + rot180) -/

private lemma case_3CII_3 {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXf : X.1.val ≤ f.1.val) (hXy_lt : X.2.val < f.2.val)
    (hYe : e.1.val ≤ Y.1.val) (hYy_gt : e.2.val < Y.2.val)
    (hZf : f.1.val < Z.1.val) (hZe : Z.1.val < e.1.val) :
    NotResolved3 e f X Y Z := by
  have hdx := H.dx_ge_three; have hfx := H.fx_add_dx
  have hbb := H.band_bounds; have ht := H.ht
  have he1 := e.1.isLt; have hf2 := f.2.isLt
  have hZy_ge : a1Val e f + 1 ≤ Z.2.val := normal_gt_fx H hZ hZf
  have hZy_le : Z.2.val ≤ b1Val e f := normal_lt_ex H hZ hZe
  have hXy_ge : a1Val e f + 2 ≤ X.2.val := RE_y_ge H hX
  have hYy_lt : Y.2.val + 1 ≤ b1Val e f := RF_y_lt H hY
  have hXgap := RE_yHx_le_fy H hX (by omega)
  have hYgap := RF_yLy_ge_ey H hY (by omega)
  -- Case 3C-II.3(a): Y.y < X.y -> 3 leaves via adist_Dm_same_ef
  by_cases hYX : Y.2.val < X.2.val
  · by_cases h15 : Z.2.val < X.2.val ∧ Y.2.val < Z.2.val
    · have hx0 : (Z.1.val - 1) + 1 < n := by omega
      have hy0 : Z.2.val + 1 < m := by omega
      refine notResolved3_of_Dm (Z.1.val - 1) Z.2.val hx0 hy0 ?_ ?_ ?_
      · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩)
      · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, by omega⟩)
      · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, le_refl _⟩)
    · by_cases h16 : X.2.val ≤ Z.2.val
      · have hx0 : Z.1.val + 1 < n := by omega
        have hy0 : (X.2.val - 1) + 1 < m := by omega
        refine notResolved3_of_Dm Z.1.val (X.2.val - 1) hx0 hy0 ?_ ?_ ?_
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨by omega, by omega⟩)
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, by omega⟩)
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨le_refl _, by omega⟩)
      · have h17 : Z.2.val ≤ Y.2.val := by omega
        have hx0 : (Z.1.val - 1) + 1 < n := by omega
        have hy0 : Y.2.val + 1 < m := by omega
        refine notResolved3_of_Dm (Z.1.val - 1) Y.2.val hx0 hy0 ?_ ?_ ?_
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨by omega, by omega⟩)
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, le_refl _⟩)
        · exact adist_Dm_same_ef hx0 hy0 (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, h17⟩)
  -- Case 3C-II.3(b): X.y < Y.y -> 2 leaves
  by_cases hXY : X.2.val < Y.2.val
  · by_cases h18 : Z.2.val < Y.2.val
    · let y0 := max X.2.val Z.2.val
      have hx0 : Z.1.val + 1 < n := by omega
      have hy0 : y0 + 1 < m := by simp only [y0]; omega
      refine notResolved3_of_Dp Z.1.val y0 hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, y0]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV, y0]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by simp only [y0]; omega⟩)
      · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV, y0]; omega),
            adist_RF_of_le_yLy H hY (by simp only [Dp, mkV, y0]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by simp only [y0]; omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨le_refl _, by simp only [y0]; omega⟩)
    · have hx0 : (Z.1.val - 1) + 1 < n := by omega
      have hy0 : (Y.2.val - 1) + 1 < m := by omega
      refine notResolved3_of_Dp (Z.1.val - 1) (Y.2.val - 1) hx0 hy0 ?_ ?_ ?_
      · rw [adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inl ⟨by omega, by omega⟩)
      · rw [adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega),
            adist_RF_of_le_yLy H hY (by simp only [Dp, mkV]; omega)]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        exact gridDistance_Dp_eq hx0 hy0 (Or.inr ⟨by omega, by omega⟩)
  -- Case 3C-II.3(c): X.y = Y.y = k
  · have hEq : X.2.val = Y.2.val := by omega
    by_cases hZeq : Z.2.val = X.2.val
    · -- Leaf 20: V(Z.x, k)
      let u : Vertex m n := mkV Z.1.val (X.2.val - 1) Z.1.isLt (by omega)
      let v : Vertex m n := mkV Z.1.val (X.2.val + 1) Z.1.isLt (by omega)
      have huv : u ≠ v := by
        intro h; have := congrArg (fun p : Vertex m n => p.2.val) h
        simp only [u, v, mkV] at this; omega
      refine ⟨u, v, huv, ?_, ?_, ?_⟩
      · rw [adist_RE_of_ge_yHx H hX (by simp only [u, mkV]; omega),
            adist_RE_of_ge_yHx H hX (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [adist_RF_of_le_yLy H hY (by simp only [u, mkV]; omega),
            adist_RF_of_le_yLy H hY (by simp only [v, mkV]; omega)]
        simp only [gridDistance_eq, u, v, mkV]; omega
      · rw [S3_normal_dist hZ, S3_normal_dist hZ]
        simp only [gridDistance_eq, u, v, mkV]; omega
    · by_cases hZlt : Z.2.val < X.2.val
      · exact case_3CII_3c_lt H hX hY hZ hXf hYe hZf hZe hEq hZlt
      · -- Z.y > X.y: rot180 of case_3CII_3c_lt!
        have h1 : (rotV Y).1.val ≤ (rotV e).1.val := by
          simp only [rotV_x]; have := Y.1.isLt; omega
        have h2 : (rotV f).1.val ≤ (rotV X).1.val := by
          simp only [rotV_x]; have := f.1.isLt; omega
        have h3 : (rotV e).1.val < (rotV Z).1.val := by
          simp only [rotV_x]; have := e.1.isLt; omega
        have h4 : (rotV Z).1.val < (rotV f).1.val := by
          simp only [rotV_x]; have := Z.1.isLt; omega
        have h5 : (rotV Y).2.val = (rotV X).2.val := by
          simp only [rotV_y]; omega
        have h6 : (rotV Z).2.val < (rotV Y).2.val := by
          simp only [rotV_y]; have := Z.2.isLt; have := Y.2.isLt; omega
        exact notResolved3_of_rot180
          (case_3CII_3c_lt H.rot180 ((RE_rotV_iff e f Y).mpr hY) ((RF_rotV_iff e f X).mpr hX)
            ((isNormal_rotV_iff e f Z).mpr hZ) h1 h2 h3 h4 h5 h6).symm12

/-! #### Main exported theorem for Module 3 -/

theorem case_3CII {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z)
    (hXx : X.1.val < e.1.val) (hYx : f.1.val < Y.1.val)
    (hZf : f.1.val < Z.1.val) (hZe : Z.1.val < e.1.val) :
    NotResolved3 e f X Y Z := by
  by_cases hYe_filt : (Y.1.val < e.1.val ∧ e.2.val < Y.2.val) ∨ (e.1.val ≤ Y.1.val ∧ Y.2.val ≤ e.2.val)
  · exact filter_e H hX hY hZ hZe hYe_filt
  by_cases hXf_filt : (f.1.val < X.1.val ∧ X.2.val < f.2.val) ∨ (X.1.val ≤ f.1.val ∧ f.2.val ≤ X.2.val)
  · exact filter_f H hX hY hZ hZf hXf_filt
  by_cases hXf : f.1.val < X.1.val
  · have hXy : f.2.val ≤ X.2.val := by omega
    by_cases hYe : Y.1.val < e.1.val
    · have hYy : Y.2.val ≤ e.2.val := by omega
      exact case_3CII_1 H hX hY hZ hXf hXx hXy hYx hYe hYy hZf hZe
    · -- rot180 twin of case_3CII_2
      have hYy : e.2.val < Y.2.val := by omega
      have h1 : (rotV Y).1.val ≤ (rotV e).1.val := by
        simp only [rotV_x]; have := Y.1.isLt; omega
      have h2 : (rotV e).1.val < (rotV X).1.val := by
        simp only [rotV_x]; have := e.1.isLt; omega
      have h3 : (rotV X).1.val < (rotV f).1.val := by
        simp only [rotV_x]; have := X.1.isLt; omega
      have h4 : (rotV X).2.val ≤ (rotV f).2.val := by
        simp only [rotV_y]; have := X.2.isLt; omega
      have h5 : (rotV e).1.val < (rotV Z).1.val := by
        simp only [rotV_x]; have := e.1.isLt; omega
      have h6 : (rotV Z).1.val < (rotV f).1.val := by
        simp only [rotV_x]; have := Z.1.isLt; omega
      exact notResolved3_of_rot180
        (case_3CII_2 H.rot180 ((RE_rotV_iff e f Y).mpr hY) ((RF_rotV_iff e f X).mpr hX)
          ((isNormal_rotV_iff e f Z).mpr hZ) h1 h2 h3 h4 h5 h6).symm12
  · have hXf' : X.1.val ≤ f.1.val := by omega
    have hXy : X.2.val < f.2.val := by omega
    by_cases hYe : Y.1.val < e.1.val
    · have hYy : Y.2.val ≤ e.2.val := by omega
      exact case_3CII_2 H hX hY hZ hXf' hYx hYe hYy hZf hZe
    · have hYe' : e.1.val ≤ Y.1.val := by omega
      have hYy : e.2.val < Y.2.val := by omega
      exact case_3CII_3 H hX hY hZ hXf' hXy hYe' hYy hZf hZe

end GridMD.LB4.P3


-- === FinalGlue.lean ===

namespace GridMD.LB4

open OMA.S_arxiv_2010_11023 GridMD
open scoped Classical

private lemma region_trichotomy {m n : ℕ} {e f : Vertex m n} (w : Vertex m n) :
    RE e f w ∨ RF e f w ∨ IsNormal e f w := by
  by_cases h1 : RE e f w
  · exact Or.inl h1
  · by_cases h2 : RF e f w
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

private lemma case_RFNN {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RF e f X) (hY : IsNormal e f Y) (hZ : IsNormal e f Z) :
    NotResolved3 e f X Y Z :=
  notResolved3_of_rot180
    (P1.case_RENN H.rot180
      ((RE_rotV_iff e f X).mpr hX)
      ((isNormal_rotV_iff e f Y).mpr hY)
      ((isNormal_rotV_iff e f Z).mpr hZ))

private lemma case_RERFN {m n : ℕ} {e f X Y Z : Vertex m n} (H : LB4Hyp e f)
    (hX : RE e f X) (hY : RF e f Y) (hZ : IsNormal e f Z) :
    NotResolved3 e f X Y Z := by
  have he1 := e.1.isLt
  have hf1 := f.1.isLt
  have hX1 := X.1.isLt
  have hY1 := Y.1.isLt
  have hZ1 := Z.1.isLt
  by_cases hXx : X.1.val < e.1.val
  · by_cases hYx : Y.1.val ≤ f.1.val
    · exact P1.case_3B H hX hY hZ hXx hYx
    · have hYx' : f.1.val < Y.1.val := by omega
      by_cases hZx : e.1.val ≤ Z.1.val
      · exact P2.case_3CI H hX hY hZ hXx hYx' hZx
      · by_cases hZf : Z.1.val ≤ f.1.val
        · have h1 : (rotV Y).1.val < (rotV f).1.val := by simp only [rotV_x]; omega
          have h2 : (rotV e).1.val < (rotV X).1.val := by simp only [rotV_x]; omega
          have h3 : (rotV f).1.val ≤ (rotV Z).1.val := by simp only [rotV_x]; omega
          exact notResolved3_of_rot180
            (P2.case_3CI H.rot180
              ((RE_rotV_iff e f Y).mpr hY)
              ((RF_rotV_iff e f X).mpr hX)
              ((isNormal_rotV_iff e f Z).mpr hZ) h1 h2 h3).symm12
        · exact P3.case_3CII H hX hY hZ hXx hYx' (by omega) (by omega)
  · have hXx' : e.1.val ≤ X.1.val := by omega
    by_cases hYx : Y.1.val ≤ f.1.val
    · exact case_3A H hX hY hZ hXx' hYx
    · have h1 : (rotV Y).1.val < (rotV f).1.val := by simp only [rotV_x]; omega
      have h2 : (rotV X).1.val ≤ (rotV e).1.val := by simp only [rotV_x]; omega
      exact notResolved3_of_rot180
        (P1.case_3B H.rot180
          ((RE_rotV_iff e f Y).mpr hY)
          ((RF_rotV_iff e f X).mpr hX)
          ((isNormal_rotV_iff e f Z).mpr hZ) h1 h2).symm12

theorem all_notResolved3 {m n : ℕ} {e f : Vertex m n} (H : LB4Hyp e f)
    (A B C : Vertex m n) : NotResolved3 e f A B C := by
  rcases region_trichotomy (e := e) (f := f) A with hAE | hAF | hAN <;>
  rcases region_trichotomy (e := e) (f := f) B with hBE | hBF | hBN <;>
  rcases region_trichotomy (e := e) (f := f) C with hCE | hCF | hCN
  · exact case_two_RE H hAE hBE
  · exact case_two_RE H hAE hBE
  · exact case_two_RE H hAE hBE
  · exact (case_two_RE H hAE hCE).symm23
  · exact (case_two_RF H hCF hBF).symm13
  · exact case_RERFN H hAE hBF hCN
  · exact (case_two_RE H hAE hCE).symm23
  · exact (case_RERFN H hAE hCF hBN).symm23
  · exact P1.case_RENN H hAE hBN hCN
  · exact (case_two_RE H hCE hBE).symm13
  · exact (case_two_RF H hAF hCF).symm23
  · exact (case_RERFN H hBE hAF hCN).symm12
  · exact case_two_RF H hAF hBF
  · exact case_two_RF H hAF hBF
  · exact case_two_RF H hAF hBF
  · exact (case_RERFN H hCE hAF hBN).symm12.symm23
  · exact (case_two_RF H hAF hCF).symm23
  · exact case_RFNN H hAF hBN hCN
  · exact (case_two_RE H hCE hBE).symm13
  · exact (case_RERFN H hBE hCF hAN).symm23.symm12
  · exact (P1.case_RENN H hBE hAN hCN).symm12
  · exact (case_RERFN H hCE hBF hAN).symm13
  · exact (case_two_RF H hCF hBF).symm13
  · exact (case_RFNN H hBF hAN hCN).symm12
  · exact (P1.case_RENN H hCE hBN hAN).symm13
  · exact (case_RFNN H hCF hBN hAN).symm13
  · exact case_NNN H hAN hBN hCN

theorem lower_bound_four (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e f : Vertex m n) (hef : 2 ≤ gridDistance e f)
    (h4 : predictedDimension e f = 4)
    (S : Finset (Vertex m n)) (hR : Resolves e f S) :
    4 ≤ S.card := by
  obtain ⟨m', n', hm', hn', φ, e', f', hst, hpred', hres⟩ := exists_stage1 hm hn e f hef
  let S' := S.map φ.toEmbedding
  have hmap : S'.map φ.symm.toEmbedding = S := by ext v; simp [S']
  have hR' : Resolves e' f' S' := (hres S').mpr (by rw [hmap]; exact hR)
  have hH : LB4Hyp e' f' := LB4Hyp.of_predictedDimension hm' hn' hst (by rw [hpred', h4])
  have hcard' : 4 ≤ S'.card := four_le_card_of_all_notResolved3 (all_notResolved3 hH) S' hR'
  simpa [S'] using hcard'

end GridMD.LB4

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_11023.main := by
  intro m n hm hn e f hef
  refine ⟨GridMD.upper_bound_main m n hm hn e f hef, ?_⟩
  intro k hk
  rcases hk with ⟨S, rfl, hR⟩
  by_cases h4 : OMA.S_arxiv_2010_11023.predictedDimension e f = 4
  · rw [h4]
    exact GridMD.LB4.lower_bound_four m n hm hn e f hef h4 S hR
  · by_cases h3 : 3 ≤ OMA.S_arxiv_2010_11023.predictedDimension e f
    · have h3' : OMA.S_arxiv_2010_11023.predictedDimension e f = 3 := by
        have hle4 : OMA.S_arxiv_2010_11023.predictedDimension e f ≤ 4 := by
          unfold OMA.S_arxiv_2010_11023.predictedDimension
          dsimp only
          split_ifs <;> omega
        omega
      rw [h3']
      exact GridMD.LB3.lower_bound_three m n hm hn e f hef h3 S hR
    · have h2 : OMA.S_arxiv_2010_11023.predictedDimension e f ≤ 2 := by omega
      exact le_trans h2 (GridMD.dim_ge_two m n hm hn e f S hR)
