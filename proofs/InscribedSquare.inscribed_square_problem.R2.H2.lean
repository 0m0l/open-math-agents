import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2
import Mathlib

/-!
Proof of R2.H2 (Smooth Interior Exhaustion):
Part 1: Pinch-free thickened finite grid polyomino, hole filling, and single simple boundary cycle
        via ZMod 2 vertical ray-crossing parity.
Part 2: Smooth corner profile `cornerF`, periodic C-infinity boundary parameterization, explicit
        Circle angle charts and global shear straightening charts -> `IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞`.
Part 3: Explicit unit-grid smooth domain `V₀` (open, bounded, connected, `frontier V₀ = range α₀`).
Part 4: Mesh selection, connectedness of `Uᶜ`, clopen hole-inclusion argument, affine rescaling,
        and `theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2.H2`.
-/

namespace R2H2

open Filter Manifold Metric Set Topology
open scoped ContDiff EuclideanGeometry

/- ### Part 1: Pinch-Free Grid Polyomino, Hole Filling, and Single Boundary Cycle -/

/-- 4-adjacency on the integer cell lattice `ℤ × ℤ`. -/
def adj4 (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 - q.2 = 1 ∨ q.2 - p.2 = 1)) ∨
  (p.2 = q.2 ∧ (p.1 - q.1 = 1 ∨ q.1 - p.1 = 1))

lemma adj4_symm {p q : ℤ × ℤ} (h : adj4 p q) : adj4 q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · left; exact ⟨h1.symm, Or.inr h2⟩
  · left; exact ⟨h1.symm, Or.inl h2⟩
  · right; exact ⟨h1.symm, Or.inr h2⟩
  · right; exact ⟨h1.symm, Or.inl h2⟩

/-- 4-connected reachability inside a subset `S ⊆ ℤ × ℤ`. -/
def Reach4 (S : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p ∈ S ∧ Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj4 a b) p q

lemma reach4_refl {S : Set (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ S) : Reach4 S p p :=
  ⟨hp, .refl⟩

lemma reach4_step {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S) (hq : q ∈ S) (h : adj4 p q) :
    Reach4 S p q :=
  ⟨hp, .single ⟨hp, hq, h⟩⟩

lemma reach4_trans {S : Set (ℤ × ℤ)} {p q r : ℤ × ℤ} (h1 : Reach4 S p q) (h2 : Reach4 S q r) :
    Reach4 S p r :=
  ⟨h1.1, h1.2.trans h2.2⟩

lemma reach4_mem_right {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Reach4 S p q) : q ∈ S := by
  rcases h with ⟨hp, hrt⟩
  induction hrt with
  | refl => exact hp
  | tail _ hstep _ => exact hstep.2.1

lemma reach4_symm {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Reach4 S p q) : Reach4 S q p := by
  refine ⟨reach4_mem_right h, ?_⟩
  rcases h with ⟨_, hrt⟩
  induction hrt with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact .head ⟨hstep.2.1, hstep.1, adj4_symm hstep.2.2⟩ ih

lemma reach4_mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {p q : ℤ × ℤ} (h : Reach4 S p q) :
    Reach4 T p q := by
  refine ⟨hST h.1, ?_⟩
  rcases h with ⟨_, hrt⟩
  induction hrt with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail ⟨hST hst.1, hST hst.2.1, hst.2.2⟩

/-- Horizontal 4-path along a constant row `y` inside `S`. -/
lemma reach4_horiz {S : Set (ℤ × ℤ)} {x1 x2 y : ℤ} (hle : x1 ≤ x2)
    (hmem : ∀ x : ℤ, x1 ≤ x → x ≤ x2 → (x, y) ∈ S) :
    Reach4 S (x1, y) (x2, y) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hx2 : x2 = x1 + k := by omega
  subst hx2
  clear hk hle
  induction k with
  | zero => simpa using reach4_refl (hmem x1 (le_refl _) (by omega))
  | succ k ih =>
    have hprev : Reach4 S (x1, y) (x1 + k, y) :=
      ih fun x h1 h2 => hmem x h1 (by omega)
    have hlast : Reach4 S (x1 + k, y) (x1 + (k + 1 : ℕ), y) :=
      reach4_step (hmem (x1 + k) (by omega) (by omega))
        (hmem (x1 + (k + 1 : ℕ)) (by omega) (by omega))
        (Or.inr ⟨rfl, Or.inr (by omega)⟩)
    exact reach4_trans hprev hlast

/-- Vertical 4-path along a constant column `x` inside `S`. -/
lemma reach4_vert {S : Set (ℤ × ℤ)} {x y1 y2 : ℤ} (hle : y1 ≤ y2)
    (hmem : ∀ y : ℤ, y1 ≤ y → y ≤ y2 → (x, y) ∈ S) :
    Reach4 S (x, y1) (x, y2) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hy2 : y2 = y1 + k := by omega
  subst hy2
  clear hk hle
  induction k with
  | zero => simpa using reach4_refl (hmem y1 (le_refl _) (by omega))
  | succ k ih =>
    have hprev : Reach4 S (x, y1) (x, y1 + k) :=
      ih fun y h1 h2 => hmem y h1 (by omega)
    have hlast : Reach4 S (x, y1 + k) (x, y1 + (k + 1 : ℕ)) :=
      reach4_step (hmem (y1 + k) (by omega) (by omega))
        (hmem (y1 + (k + 1 : ℕ)) (by omega) (by omega))
        (Or.inl ⟨rfl, Or.inr (by omega)⟩)
    exact reach4_trans hprev hlast

/-- A subset `S ⊆ ℤ × ℤ` is pinch-free if no vertex has a checkerboard 2×2 pattern. -/
def PinchFree (S : Set (ℤ × ℤ)) : Prop :=
  ∀ u v : ℤ,
    ¬ ((u - 1, v - 1) ∈ S ∧ (u, v) ∈ S ∧ (u, v - 1) ∉ S ∧ (u - 1, v) ∉ S) ∧
    ¬ ((u, v - 1) ∈ S ∧ (u - 1, v) ∈ S ∧ (u - 1, v - 1) ∉ S ∧ (u, v) ∉ S)

/-- 3x3 subdivision of a coarse cell set `W0 ⊆ ℤ × ℤ`. -/
def subdiv3 (W0 : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | (p.1 / 3, p.2 / 3) ∈ W0}

/-- 1-cell Chebyshev thickening of a cell set `F0 ⊆ ℤ × ℤ`. -/
def thicken1 (F0 : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | ∃ q ∈ F0, -1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 1 ∧ -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1}

lemma subset_thicken1 (F0 : Set (ℤ × ℤ)) : F0 ⊆ thicken1 F0 :=
  fun p hp => ⟨p, hp, by omega, by omega, by omega, by omega⟩

/-- The 1-cell Chebyshev thickening of any 3x3-subdivided set is automatically pinch-free. -/
theorem pinchFree_thicken1_subdiv3 (W0 : Set (ℤ × ℤ)) :
    PinchFree (thicken1 (subdiv3 W0)) := by
  intro u v
  constructor
  · rintro ⟨⟨⟨a1, b1⟩, h1, ha1l, ha1u, hb1l, hb1u⟩, ⟨⟨a2, b2⟩, h2, ha2l, ha2u, hb2l, hb2u⟩, h10, h01⟩
    have ha1_eq : a1 = u - 2 := by
      by_contra hne
      exact h10 ⟨(a1, b1), h1, by omega, by omega, hb1l, hb1u⟩
    have hb1_eq : b1 = v - 2 := by
      by_contra hne
      exact h01 ⟨(a1, b1), h1, ha1l, ha1u, by omega, by omega⟩
    have ha2_eq : a2 = u + 1 := by
      by_contra hne
      exact h01 ⟨(a2, b2), h2, by omega, by omega, hb2l, hb2u⟩
    have hb2_eq : b2 = v + 1 := by
      by_contra hne
      exact h10 ⟨(a2, b2), h2, ha2l, ha2u, by omega, by omega⟩
    subst ha1_eq hb1_eq ha2_eq hb2_eq
    have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hsame : (u - 1) / 3 = (u - 2) / 3 := by omega
      have hmem : (u - 1, v - 2) ∈ subdiv3 W0 := by
        show ((u - 1) / 3, (v - 2) / 3) ∈ W0
        rw [hsame]; exact h1
      exact h10 ⟨(u - 1, v - 2), hmem, by omega, by omega, by omega, by omega⟩
    · have hsame : u / 3 = (u + 1) / 3 := by omega
      have hmem : (u, v + 1) ∈ subdiv3 W0 := by
        show (u / 3, (v + 1) / 3) ∈ W0
        rw [hsame]; exact h2
      exact h01 ⟨(u, v + 1), hmem, by omega, by omega, by omega, by omega⟩
    · have hsame : (u - 1) / 3 = (u - 2) / 3 := by omega
      have hmem : (u - 1, v - 2) ∈ subdiv3 W0 := by
        show ((u - 1) / 3, (v - 2) / 3) ∈ W0
        rw [hsame]; exact h1
      exact h10 ⟨(u - 1, v - 2), hmem, by omega, by omega, by omega, by omega⟩
  · rintro ⟨⟨⟨a1, b1⟩, h1, ha1l, ha1u, hb1l, hb1u⟩, ⟨⟨a2, b2⟩, h2, ha2l, ha2u, hb2l, hb2u⟩, h00, h11⟩
    have ha1_eq : a1 = u + 1 := by
      by_contra hne
      exact h00 ⟨(a1, b1), h1, by omega, by omega, hb1l, hb1u⟩
    have hb1_eq : b1 = v - 2 := by
      by_contra hne
      exact h11 ⟨(a1, b1), h1, ha1l, ha1u, by omega, by omega⟩
    have ha2_eq : a2 = u - 2 := by
      by_contra hne
      exact h11 ⟨(a2, b2), h2, by omega, by omega, hb2l, hb2u⟩
    have hb2_eq : b2 = v + 1 := by
      by_contra hne
      exact h00 ⟨(a2, b2), h2, ha2l, ha2u, by omega, by omega⟩
    subst ha1_eq hb1_eq ha2_eq hb2_eq
    have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hsame : (u - 1) / 3 = (u - 2) / 3 := by omega
      have hmem : (u - 1, v + 1) ∈ subdiv3 W0 := by
        show ((u - 1) / 3, (v + 1) / 3) ∈ W0
        rw [hsame]; exact h2
      exact h11 ⟨(u - 1, v + 1), hmem, by omega, by omega, by omega, by omega⟩
    · have hsame : u / 3 = (u + 1) / 3 := by omega
      have hmem : (u, v - 2) ∈ subdiv3 W0 := by
        show (u / 3, (v - 2) / 3) ∈ W0
        rw [hsame]; exact h1
      exact h00 ⟨(u, v - 2), hmem, by omega, by omega, by omega, by omega⟩
    · have hsame : (u - 1) / 3 = (u - 2) / 3 := by omega
      have hmem : (u - 1, v + 1) ∈ subdiv3 W0 := by
        show ((u - 1) / 3, (v + 1) / 3) ∈ W0
        rw [hsame]; exact h2
      exact h11 ⟨(u - 1, v + 1), hmem, by omega, by omega, by omega, by omega⟩

/-- `subdiv3 W0` is 4-connected whenever `W0` is 4-connected. -/
lemma subdiv3_connected {W0 : Set (ℤ × ℤ)}
    (hconn : ∀ p ∈ W0, ∀ q ∈ W0, Reach4 W0 p q) :
    ∀ p ∈ subdiv3 W0, ∀ q ∈ subdiv3 W0, Reach4 (subdiv3 W0) p q := by
  have hcell : ∀ i j : ℤ, (i, j) ∈ W0 → ∀ a b : ℤ, a / 3 = i → b / 3 = j →
      Reach4 (subdiv3 W0) (3 * i, 3 * j) (a, b) := by
    intro i j hij a b ha hb
    have h1 : Reach4 (subdiv3 W0) (3 * i, 3 * j) (a, 3 * j) :=
      reach4_horiz (by omega) fun x hx1 hx2 => by
        show (x / 3, (3 * j) / 3) ∈ W0
        rw [show x / 3 = i by omega, show (3 * j) / 3 = j by omega]; exact hij
    have h2 : Reach4 (subdiv3 W0) (a, 3 * j) (a, b) :=
      reach4_vert (by omega) fun y hy1 hy2 => by
        show (a / 3, y / 3) ∈ W0
        rw [ha, show y / 3 = j by omega]; exact hij
    exact reach4_trans h1 h2
  have hstep : ∀ p q : ℤ × ℤ, p ∈ W0 → q ∈ W0 → adj4 p q →
      Reach4 (subdiv3 W0) (3 * p.1, 3 * p.2) (3 * q.1, 3 * q.2) := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h1 h2 hadj
    rcases hadj with ⟨rfl, hj | hj⟩ | ⟨rfl, hi | hi⟩
    · have hj1 : j1 = j2 + 1 := by omega
      subst hj1
      have hup : Reach4 (subdiv3 W0) (3 * i1, 3 * j2) (3 * i1, 3 * j2 + 2) :=
        hcell i1 j2 h2 (3 * i1) (3 * j2 + 2) (by omega) (by omega)
      have hbr : Reach4 (subdiv3 W0) (3 * i1, 3 * j2 + 2) (3 * i1, 3 * (j2 + 1)) :=
        reach4_step
          (by show ((3 * i1) / 3, (3 * j2 + 2) / 3) ∈ W0; rw [show (3 * i1) / 3 = i1 by omega, show (3 * j2 + 2) / 3 = j2 by omega]; exact h2)
          (by show ((3 * i1) / 3, (3 * (j2 + 1)) / 3) ∈ W0; rw [show (3 * i1) / 3 = i1 by omega, show (3 * (j2 + 1)) / 3 = j2 + 1 by omega]; exact h1)
          (Or.inl ⟨rfl, Or.inr (by omega)⟩)
      exact reach4_symm (reach4_trans hup hbr)
    · have hj2 : j2 = j1 + 1 := by omega
      subst hj2
      have hup : Reach4 (subdiv3 W0) (3 * i1, 3 * j1) (3 * i1, 3 * j1 + 2) :=
        hcell i1 j1 h1 (3 * i1) (3 * j1 + 2) (by omega) (by omega)
      have hbr : Reach4 (subdiv3 W0) (3 * i1, 3 * j1 + 2) (3 * i1, 3 * (j1 + 1)) :=
        reach4_step
          (by show ((3 * i1) / 3, (3 * j1 + 2) / 3) ∈ W0; rw [show (3 * i1) / 3 = i1 by omega, show (3 * j1 + 2) / 3 = j1 by omega]; exact h1)
          (by show ((3 * i1) / 3, (3 * (j1 + 1)) / 3) ∈ W0; rw [show (3 * i1) / 3 = i1 by omega, show (3 * (j1 + 1)) / 3 = j1 + 1 by omega]; exact h2)
          (Or.inl ⟨rfl, Or.inr (by omega)⟩)
      exact reach4_trans hup hbr
    · have hi1 : i1 = i2 + 1 := by omega
      subst hi1
      have hrt : Reach4 (subdiv3 W0) (3 * i2, 3 * j1) (3 * i2 + 2, 3 * j1) :=
        hcell i2 j1 h2 (3 * i2 + 2) (3 * j1) (by omega) (by omega)
      have hbr : Reach4 (subdiv3 W0) (3 * i2 + 2, 3 * j1) (3 * (i2 + 1), 3 * j1) :=
        reach4_step
          (by show ((3 * i2 + 2) / 3, (3 * j1) / 3) ∈ W0; rw [show (3 * i2 + 2) / 3 = i2 by omega, show (3 * j1) / 3 = j1 by omega]; exact h2)
          (by show ((3 * (i2 + 1)) / 3, (3 * j1) / 3) ∈ W0; rw [show (3 * (i2 + 1)) / 3 = i2 + 1 by omega, show (3 * j1) / 3 = j1 by omega]; exact h1)
          (Or.inr ⟨rfl, Or.inr (by omega)⟩)
      exact reach4_symm (reach4_trans hrt hbr)
    · have hi2 : i2 = i1 + 1 := by omega
      subst hi2
      have hrt : Reach4 (subdiv3 W0) (3 * i1, 3 * j1) (3 * i1 + 2, 3 * j1) :=
        hcell i1 j1 h1 (3 * i1 + 2) (3 * j1) (by omega) (by omega)
      have hbr : Reach4 (subdiv3 W0) (3 * i1 + 2, 3 * j1) (3 * (i1 + 1), 3 * j1) :=
        reach4_step
          (by show ((3 * i1 + 2) / 3, (3 * j1) / 3) ∈ W0; rw [show (3 * i1 + 2) / 3 = i1 by omega, show (3 * j1) / 3 = j1 by omega]; exact h1)
          (by show ((3 * (i1 + 1)) / 3, (3 * j1) / 3) ∈ W0; rw [show (3 * (i1 + 1)) / 3 = i1 + 1 by omega, show (3 * j1) / 3 = j1 by omega]; exact h2)
          (Or.inr ⟨rfl, Or.inr (by omega)⟩)
      exact reach4_trans hrt hbr
  have hlift : ∀ u v : ℤ × ℤ, Reach4 W0 u v →
      Reach4 (subdiv3 W0) (3 * u.1, 3 * u.2) (3 * v.1, 3 * v.2) := by
    intro u v ⟨hu0, hrt⟩
    induction hrt with
    | refl =>
      exact reach4_refl (by
        show ((3 * u.1) / 3, (3 * u.2) / 3) ∈ W0
        rw [show (3 * u.1) / 3 = u.1 by omega, show (3 * u.2) / 3 = u.2 by omega]
        exact hu0)
    | tail _ hst ih => exact reach4_trans ih (hstep _ _ hst.1 hst.2.1 hst.2.2)
  intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2
  exact reach4_trans
    (reach4_symm (hcell (a1 / 3) (b1 / 3) h1 a1 b1 rfl rfl))
    (reach4_trans (hlift _ _ (hconn _ h1 _ h2)) (hcell (a2 / 3) (b2 / 3) h2 a2 b2 rfl rfl))

/-- `thicken1 F0` is 4-connected whenever `F0` is 4-connected. -/
lemma thicken1_connected {F0 : Set (ℤ × ℤ)}
    (hconn : ∀ p ∈ F0, ∀ q ∈ F0, Reach4 F0 p q) :
    ∀ p ∈ thicken1 F0, ∀ q ∈ thicken1 F0, Reach4 (thicken1 F0) p q := by
  have hto : ∀ p q : ℤ × ℤ, q ∈ F0 →
      -1 ≤ p.1 - q.1 → p.1 - q.1 ≤ 1 → -1 ≤ p.2 - q.2 → p.2 - q.2 ≤ 1 →
      Reach4 (thicken1 F0) p q := by
    intro ⟨px, py⟩ ⟨qx, qy⟩ hq hxl hxu hyl hyu
    have hpx : (px, py) ∈ thicken1 F0 := ⟨(qx, qy), hq, hxl, hxu, hyl, hyu⟩
    have hmid : (qx, py) ∈ thicken1 F0 := ⟨(qx, qy), hq, by omega, by omega, hyl, hyu⟩
    have hq' : (qx, qy) ∈ thicken1 F0 := subset_thicken1 F0 hq
    have h1 : Reach4 (thicken1 F0) (px, py) (qx, py) := by
      by_cases heq : px = qx
      · subst heq; exact reach4_refl hpx
      · exact reach4_step hpx hmid (Or.inr ⟨rfl, by omega⟩)
    have h2 : Reach4 (thicken1 F0) (qx, py) (qx, qy) := by
      by_cases heq : py = qy
      · subst heq; exact reach4_refl hmid
      · exact reach4_step hmid hq' (Or.inl ⟨rfl, by omega⟩)
    exact reach4_trans h1 h2
  rintro p ⟨q1, hq1, hx1l, hx1u, hy1l, hy1u⟩ r ⟨q2, hq2, hx2l, hx2u, hy2l, hy2u⟩
  exact reach4_trans (hto p q1 hq1 hx1l hx1u hy1l hy1u)
    (reach4_trans (reach4_mono (subset_thicken1 F0) (hconn q1 hq1 q2 hq2))
      (reach4_symm (hto r q2 hq2 hx2l hx2u hy2l hy2u)))

/-- Hole-filling of a bounded pinch-free 4-connected cell set `P`. -/
def exteriorComp (P : Set (ℤ × ℤ)) (M : ℤ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | Reach4 Pᶜ (M, 0) p}

def fillHoles (P : Set (ℤ × ℤ)) (M : ℤ) : Set (ℤ × ℤ) :=
  (exteriorComp P M)ᶜ

lemma exteriorComp_subset_compl (P : Set (ℤ × ℤ)) (M : ℤ) : exteriorComp P M ⊆ Pᶜ :=
  fun _ hp => reach4_mem_right hp

lemma subset_fillHoles (P : Set (ℤ × ℤ)) (M : ℤ) : P ⊆ fillHoles P M :=
  fun _ hp h => exteriorComp_subset_compl P M h hp

lemma exteriorComp_connected (P : Set (ℤ × ℤ)) (M : ℤ) :
    ∀ p ∈ exteriorComp P M, ∀ q ∈ exteriorComp P M, Reach4 (exteriorComp P M) p q := by
  have hsub : ∀ p, Reach4 Pᶜ (M, 0) p → Reach4 (exteriorComp P M) (M, 0) p := by
    intro p ⟨hp0, hrt⟩
    induction hrt with
    | refl => exact reach4_refl ⟨hp0, .refl⟩
    | @tail b c hprev hstep ih =>
      have hc : c ∈ exteriorComp P M := ⟨hp0, hprev.tail hstep⟩
      exact reach4_trans ih (reach4_step (reach4_mem_right ih) hc hstep.2.2)
  intro p hp q hq
  exact reach4_trans (reach4_symm (hsub p hp)) (hsub q hq)

/-- Every cell on or outside the frame `|x| ≥ M ∨ |y| ≥ M` lies in `exteriorComp P M`. -/
lemma outer_mem_exteriorComp {P : Set (ℤ × ℤ)} {M : ℤ} (_hM : 0 < M)
    (hbdd : ∀ p ∈ P, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M)
    {p : ℤ × ℤ} (hout : M ≤ p.1 ∨ p.1 ≤ -M ∨ M ≤ p.2 ∨ p.2 ≤ -M) :
    p ∈ exteriorComp P M := by
  have hnotP : ∀ q : ℤ × ℤ, M ≤ q.1 ∨ q.1 ≤ -M ∨ M ≤ q.2 ∨ q.2 ≤ -M → q ∈ Pᶜ := by
    intro q hq hqP
    have hb := hbdd q hqP
    omega
  have hframe_right : ∀ y : ℤ, Reach4 Pᶜ (M, 0) (M, y) := by
    intro y
    by_cases hy : 0 ≤ y
    · exact reach4_vert hy fun t _ _ => hnotP (M, t) (Or.inl (le_refl _))
    · exact reach4_symm (reach4_vert (by omega) fun t _ _ => hnotP (M, t) (Or.inl (le_refl _)))
  have hframe_top : ∀ x : ℤ, Reach4 Pᶜ (M, 0) (x, M) := by
    intro x
    have h1 := hframe_right M
    by_cases hx : x ≤ M
    · exact reach4_trans h1 (reach4_symm (reach4_horiz hx fun t _ _ => hnotP (t, M) (Or.inr (Or.inr (Or.inl (le_refl _))))))
    · exact reach4_trans h1 (reach4_horiz (by omega) fun t _ _ => hnotP (t, M) (Or.inr (Or.inr (Or.inl (le_refl _)))))
  have hframe_bot : ∀ x : ℤ, Reach4 Pᶜ (M, 0) (x, -M) := by
    intro x
    have h1 := hframe_right (-M)
    by_cases hx : x ≤ M
    · exact reach4_trans h1 (reach4_symm (reach4_horiz hx fun t _ _ => hnotP (t, -M) (Or.inr (Or.inr (Or.inr (le_refl _))))))
    · exact reach4_trans h1 (reach4_horiz (by omega) fun t _ _ => hnotP (t, -M) (Or.inr (Or.inr (Or.inr (le_refl _)))))
  rcases p with ⟨x, y⟩
  rcases hout with hxpos | hxneg | hypos | hyneg
  · exact reach4_trans (hframe_right y) (reach4_horiz hxpos fun t ht _ => hnotP (t, y) (Or.inl ht))
  · have h1 := hframe_top x
    by_cases hyM : y ≤ M
    · exact reach4_trans h1 (reach4_symm (reach4_vert hyM fun t _ _ => hnotP (x, t) (Or.inr (Or.inl hxneg))))
    · exact reach4_trans h1 (reach4_vert (by omega) fun t _ _ => hnotP (x, t) (Or.inr (Or.inl hxneg)))
  · exact reach4_trans (hframe_top x) (reach4_vert hypos fun t ht _ => hnotP (x, t) (Or.inr (Or.inr (Or.inl ht))))
  · exact reach4_trans (hframe_bot x) (reach4_symm (reach4_vert hyneg fun t _ ht => hnotP (x, t) (Or.inr (Or.inr (Or.inr ht)))))

lemma fillHoles_bounded {P : Set (ℤ × ℤ)} {M : ℤ} (hM : 0 < M)
    (hbdd : ∀ p ∈ P, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M) :
    ∀ p ∈ fillHoles P M, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M := by
  intro p hp
  by_contra hnot
  have hout : M ≤ p.1 ∨ p.1 ≤ -M ∨ M ≤ p.2 ∨ p.2 ≤ -M := by omega
  exact hp (outer_mem_exteriorComp hM hbdd hout)

/-- Any cell in `fillHoles P M` 4-adjacent to `exteriorComp P M` must belong to `P`. -/
lemma mem_of_adj_exteriorComp {P : Set (ℤ × ℤ)} {M : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ fillHoles P M) (hq : q ∈ exteriorComp P M) (hadj : adj4 p q) : p ∈ P := by
  by_contra hpP
  exact hp (reach4_trans hq (reach4_step (reach4_mem_right hq) hpP (adj4_symm hadj)))

/-- Hole-filling preserves pinch-freeness! -/
theorem pinchFree_fillHoles {P : Set (ℤ × ℤ)} {M : ℤ} (hpf : PinchFree P) :
    PinchFree (fillHoles P M) := by
  intro u v
  constructor
  · rintro ⟨h00, h11, h10, h01⟩
    have h10E : (u, v - 1) ∈ exteriorComp P M := by simpa [fillHoles] using h10
    have h01E : (u - 1, v) ∈ exteriorComp P M := by simpa [fillHoles] using h01
    have h00P : (u - 1, v - 1) ∈ P :=
      mem_of_adj_exteriorComp h00 h10E (Or.inr ⟨rfl, Or.inr (by omega)⟩)
    have h11P : (u, v) ∈ P :=
      mem_of_adj_exteriorComp h11 h10E (Or.inl ⟨rfl, Or.inl (by omega)⟩)
    exact (hpf u v).1 ⟨h00P, h11P, exteriorComp_subset_compl P M h10E, exteriorComp_subset_compl P M h01E⟩
  · rintro ⟨h10, h01, h00, h11⟩
    have h00E : (u - 1, v - 1) ∈ exteriorComp P M := by simpa [fillHoles] using h00
    have h11E : (u, v) ∈ exteriorComp P M := by simpa [fillHoles] using h11
    have h10P : (u, v - 1) ∈ P :=
      mem_of_adj_exteriorComp h10 h00E (Or.inr ⟨rfl, Or.inl (by omega)⟩)
    have h01P : (u - 1, v) ∈ P :=
      mem_of_adj_exteriorComp h01 h00E (Or.inl ⟨rfl, Or.inl (by omega)⟩)
    exact (hpf u v).2 ⟨h10P, h01P, exteriorComp_subset_compl P M h00E, exteriorComp_subset_compl P M h11E⟩

/-- Hole-filling preserves 4-connectedness! -/
theorem fillHoles_connected {P : Set (ℤ × ℤ)} {M : ℤ} (hM : 0 < M)
    (hbdd : ∀ p ∈ P, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M)
    (hconn : ∀ p ∈ P, ∀ q ∈ P, Reach4 P p q) :
    ∀ p ∈ fillHoles P M, ∀ q ∈ fillHoles P M, Reach4 (fillHoles P M) p q := by
  have htoP : ∀ p ∈ fillHoles P M, ∃ q ∈ P, Reach4 (fillHoles P M) p q := by
    intro ⟨x, y⟩ hp
    have hxlt : x < M := (fillHoles_bounded hM hbdd (x, y) hp).2.1
    obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxlt.le)
    have hex : ∃ k : ℕ, (x + k, y) ∈ fillHoles P M ∧ (x + (k + 1 : ℕ), y) ∉ fillHoles P M ∧
        ∀ j : ℕ, j ≤ k → (x + j, y) ∈ fillHoles P M := by
      have hex_out : ∃ n : ℕ, (x + n, y) ∉ fillHoles P M :=
        ⟨K, fun h => by have := (fillHoles_bounded hM hbdd _ h).2.1; omega⟩
      classical
      let n0 := Nat.find hex_out
      have hn0_out : (x + n0, y) ∉ fillHoles P M := Nat.find_spec hex_out
      have hn0_pos : 0 < n0 := by
        by_contra h0
        have : n0 = 0 := by omega
        rw [this] at hn0_out; simp at hn0_out; exact hn0_out hp
      refine ⟨n0 - 1, ?_, ?_, ?_⟩
      · exact by_contra fun hnot => Nat.find_min hex_out (by omega : n0 - 1 < n0) hnot
      · have : n0 - 1 + 1 = n0 := by omega
        rw [this]; exact hn0_out
      · intro j hj
        exact by_contra fun hnot => Nat.find_min hex_out (by omega : j < n0) hnot
    obtain ⟨k, hk_in, hk_out, hseg⟩ := hex
    have hk_ext : (x + (k + 1 : ℕ), y) ∈ exteriorComp P M := by simpa [fillHoles] using hk_out
    have hk_P : (x + k, y) ∈ P :=
      mem_of_adj_exteriorComp hk_in hk_ext (Or.inr ⟨rfl, Or.inr (by omega)⟩)
    refine ⟨(x + k, y), hk_P, reach4_horiz (by omega) fun t ht1 ht2 => ?_⟩
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr ht1)
    have ht_eq : t = x + j := by omega
    rw [ht_eq]; exact hseg j (by omega)
  intro p hp q hq
  obtain ⟨p', hp'P, hp'⟩ := htoP p hp
  obtain ⟨q', hq'P, hq'⟩ := htoP q hq
  exact reach4_trans hp'
    (reach4_trans (reach4_mono (subset_fillHoles P M) (hconn p' hp'P q' hq'P))
      (reach4_symm hq'))

/- #### Directed Boundary Edges and Single Simple Cycle -/

/-- Four cardinal directions: 0 = East, 1 = North, 2 = West, 3 = South. -/
abbrev Dir := Fin 4

def dirVec : Dir → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- Cell immediately to the left of the directed unit edge `v → v + dirVec d`. -/
def leftCell (v : ℤ × ℤ) : Dir → ℤ × ℤ
  | 0 => (v.1, v.2)
  | 1 => (v.1 - 1, v.2)
  | 2 => (v.1 - 1, v.2 - 1)
  | 3 => (v.1, v.2 - 1)

/-- Cell immediately to the right of the directed unit edge `v → v + dirVec d`. -/
def rightCell (v : ℤ × ℤ) : Dir → ℤ × ℤ
  | 0 => (v.1, v.2 - 1)
  | 1 => (v.1, v.2)
  | 2 => (v.1 - 1, v.2)
  | 3 => (v.1 - 1, v.2 - 1)

def addPt (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
def subPt (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

/-- Directed CCW boundary edge of `S`: left cell in `S`, right cell outside `S`. -/
def isBdyEdge (S : Set (ℤ × ℤ)) (v : ℤ × ℤ) (d : Dir) : Prop :=
  leftCell v d ∈ S ∧ rightCell v d ∉ S

/-- Boolean truth-table helper for a vertex with 4 surrounding cells `(c00, c10, c01, c11)`. -/
def outEdgeBool (c00 c10 c01 c11 : Bool) : Dir → Bool
  | 0 => c11 && !c10
  | 1 => c01 && !c11
  | 2 => c00 && !c01
  | 3 => c10 && !c00

def inEdgeBool (c00 c10 c01 c11 : Bool) : Dir → Bool
  | 0 => c01 && !c00
  | 1 => c00 && !c10
  | 2 => c10 && !c11
  | 3 => c11 && !c01

def pinchBool (c00 c10 c01 c11 : Bool) : Bool :=
  (c00 && c11 && !c10 && !c01) || (c10 && c01 && !c00 && !c11)

lemma vertex_unique_out_bool :
    ∀ c00 c10 c01 c11 : Bool, pinchBool c00 c10 c01 c11 = false →
      ∀ d_in : Dir, inEdgeBool c00 c10 c01 c11 d_in = true →
        (∃ d_out : Dir, outEdgeBool c00 c10 c01 c11 d_out = true ∧
          d_out ≠ d_in + 2 ∧
          ∀ d' : Dir, outEdgeBool c00 c10 c01 c11 d' = true → d' = d_out) := by
  decide

lemma vertex_unique_in_bool :
    ∀ c00 c10 c01 c11 : Bool, pinchBool c00 c10 c01 c11 = false →
      ∀ d_out : Dir, outEdgeBool c00 c10 c01 c11 d_out = true →
        (∃ d_in : Dir, inEdgeBool c00 c10 c01 c11 d_in = true ∧
          ∀ d' : Dir, inEdgeBool c00 c10 c01 c11 d' = true → d' = d_in) := by
  decide

/-- At any vertex `v` of a pinch-free set `S`, `isBdyEdge S v d` matches `outEdgeBool`. -/
lemma isBdyEdge_iff_outEdgeBool [DecidablePred (· ∈ S)] (v : ℤ × ℤ) (d : Dir) :
    isBdyEdge S v d ↔
      outEdgeBool (decide ((v.1 - 1, v.2 - 1) ∈ S)) (decide ((v.1, v.2 - 1) ∈ S))
        (decide ((v.1 - 1, v.2) ∈ S)) (decide ((v.1, v.2) ∈ S)) d = true := by
  fin_cases d <;> simp [isBdyEdge, outEdgeBool, leftCell, rightCell]

/-- Incoming edge `isBdyEdge S (subPt v (dirVec d)) d` matches `inEdgeBool`. -/
lemma isBdyEdge_in_iff_inEdgeBool [DecidablePred (· ∈ S)] (v : ℤ × ℤ) (d : Dir) :
    isBdyEdge S (subPt v (dirVec d)) d ↔
      inEdgeBool (decide ((v.1 - 1, v.2 - 1) ∈ S)) (decide ((v.1, v.2 - 1) ∈ S))
        (decide ((v.1 - 1, v.2) ∈ S)) (decide ((v.1, v.2) ∈ S)) d = true := by
  fin_cases d <;> simp [isBdyEdge, inEdgeBool, leftCell, rightCell, subPt, dirVec]

lemma pinchBool_false_of_pinchFree [DecidablePred (· ∈ S)] (hpf : PinchFree S) (v : ℤ × ℤ) :
    pinchBool (decide ((v.1 - 1, v.2 - 1) ∈ S)) (decide ((v.1, v.2 - 1) ∈ S))
      (decide ((v.1 - 1, v.2) ∈ S)) (decide ((v.1, v.2) ∈ S)) = false := by
  have ⟨h1, h2⟩ := hpf v.1 v.2
  simp only [pinchBool, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, decide_eq_true_eq]
  tauto

/-- Unique successor and predecessor boundary edges at every vertex of a pinch-free set `S`. -/
lemma unique_out_bdyEdge {S : Set (ℤ × ℤ)} (hpf : PinchFree S) {v : ℤ × ℤ} {d_in : Dir}
    (hin : isBdyEdge S (subPt v (dirVec d_in)) d_in) :
    ∃ d_out : Dir, isBdyEdge S v d_out ∧ d_out ≠ d_in + 2 ∧
      ∀ d' : Dir, isBdyEdge S v d' → d' = d_out := by
  classical
  have hpb := pinchBool_false_of_pinchFree hpf v
  have hin' := (isBdyEdge_in_iff_inEdgeBool (S := S) v d_in).mp hin
  obtain ⟨d_out, hout, hne, huniq⟩ := vertex_unique_out_bool _ _ _ _ hpb d_in hin'
  exact ⟨d_out, (isBdyEdge_iff_outEdgeBool (S := S) v d_out).mpr hout, hne,
    fun d' hd' => huniq d' ((isBdyEdge_iff_outEdgeBool (S := S) v d').mp hd')⟩

lemma unique_in_bdyEdge {S : Set (ℤ × ℤ)} (hpf : PinchFree S) {v : ℤ × ℤ} {d_out : Dir}
    (hout : isBdyEdge S v d_out) :
    ∃ d_in : Dir, isBdyEdge S (subPt v (dirVec d_in)) d_in ∧
      ∀ d' : Dir, isBdyEdge S (subPt v (dirVec d')) d' → d' = d_in := by
  classical
  have hpb := pinchBool_false_of_pinchFree hpf v
  have hout' := (isBdyEdge_iff_outEdgeBool (S := S) v d_out).mp hout
  obtain ⟨d_in, hin, huniq⟩ := vertex_unique_in_bool _ _ _ _ hpb d_out hout'
  exact ⟨d_in, (isBdyEdge_in_iff_inEdgeBool (S := S) v d_in).mpr hin,
    fun d' hd' => huniq d' ((isBdyEdge_in_iff_inEdgeBool (S := S) v d').mp hd')⟩

lemma bdyEdge_unique_dir {S : Set (ℤ × ℤ)} (hpf : PinchFree S) {v : ℤ × ℤ} {d1 d2 : Dir}
    (h1 : isBdyEdge S v d1) (h2 : isBdyEdge S v d2) : d1 = d2 := by
  obtain ⟨d_in, hin, _⟩ := unique_in_bdyEdge hpf h1
  obtain ⟨d_out, _, _, huniq⟩ := unique_out_bdyEdge hpf hin
  exact (huniq d1 h1).trans (huniq d2 h2).symm

/-- Bijection `nextBdyEdge` on the set of directed boundary edges of a pinch-free set `S`. -/
noncomputable def nextBdyEdge {S : Set (ℤ × ℤ)} (hpf : PinchFree S) :
    {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} ≃ {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} := by
  have hnext : ∀ e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2},
      ∃ d_out : Dir, isBdyEdge S (addPt e.1.1 (dirVec e.1.2)) d_out ∧ d_out ≠ e.1.2 + 2 ∧
        ∀ d' : Dir, isBdyEdge S (addPt e.1.1 (dirVec e.1.2)) d' → d' = d_out := by
    intro ⟨⟨v, d⟩, hvd⟩
    refine unique_out_bdyEdge hpf ?_
    have hsub : subPt (addPt v (dirVec d)) (dirVec d) = v := by
      rcases v with ⟨x, y⟩; fin_cases d <;> simp [subPt, addPt, dirVec]
    rwa [hsub]
  have hprev : ∀ e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2},
      ∃ d_in : Dir, isBdyEdge S (subPt e.1.1 (dirVec d_in)) d_in ∧
        ∀ d' : Dir, isBdyEdge S (subPt e.1.1 (dirVec d')) d' → d' = d_in :=
    fun ⟨⟨v, d⟩, hvd⟩ => unique_in_bdyEdge hpf hvd
  refine
    { toFun := fun e => ⟨(addPt e.1.1 (dirVec e.1.2), (hnext e).choose), (hnext e).choose_spec.1⟩
      invFun := fun e => ⟨(subPt e.1.1 (dirVec (hprev e).choose), (hprev e).choose),
        (hprev e).choose_spec.1⟩
      left_inv := fun ⟨⟨v, d⟩, hvd⟩ => by
        apply Subtype.ext
        set e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} := ⟨(v, d), hvd⟩
        set e' : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} :=
          ⟨(addPt v (dirVec d), (hnext e).choose), (hnext e).choose_spec.1⟩
        have hsub : subPt (addPt v (dirVec d)) (dirVec d) = v := by
          rcases v with ⟨x, y⟩; fin_cases d <;> simp [subPt, addPt, dirVec]
        have hd_eq : (hprev e').choose = d :=
          ((hprev e').choose_spec.2 d (by rwa [hsub])).symm
        apply Prod.ext
        · dsimp [e']; rw [hd_eq, hsub]
        · dsimp [e']; exact hd_eq
      right_inv := fun ⟨⟨v, d⟩, hvd⟩ => by
        apply Subtype.ext
        set e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} := ⟨(v, d), hvd⟩
        set d_in := (hprev e).choose
        set e' : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2} :=
          ⟨(subPt v (dirVec d_in), d_in), (hprev e).choose_spec.1⟩
        have hadd_all : ∀ (u : ℤ × ℤ) (dir : Dir), addPt (subPt u (dirVec dir)) (dirVec dir) = u := by
          intro ⟨x, y⟩ dir; fin_cases dir <;> simp [subPt, addPt, dirVec]
        have hadd : addPt (subPt v (dirVec d_in)) (dirVec d_in) = v := hadd_all v d_in
        have hd_eq : (hnext e').choose = d :=
          ((hnext e').choose_spec.2.2 d (by rwa [hadd])).symm
        apply Prod.ext
        · dsimp [e']; rw [hadd]
        · dsimp [e']; exact hd_eq }

lemma nextBdyEdge_fst {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    (e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2}) :
    (nextBdyEdge hpf e).1.1 = addPt e.1.1 (dirVec e.1.2) := rfl

lemma nextBdyEdge_no_uturn {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    (e : {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2}) :
    (nextBdyEdge hpf e).1.2 ≠ e.1.2 + 2 := by
  rcases e with ⟨⟨⟨x, y⟩, d⟩, hvd⟩
  have h1 : isBdyEdge S (addPt (x, y) (dirVec d)) (nextBdyEdge hpf ⟨((x, y), d), hvd⟩).1.2 :=
    (nextBdyEdge hpf ⟨((x, y), d), hvd⟩).2
  have hsub : subPt (addPt (x, y) (dirVec d)) (dirVec d) = (x, y) := by
    fin_cases d <;> simp [subPt, addPt, dirVec]
  obtain ⟨d_out, _, hne, huniq⟩ := unique_out_bdyEdge hpf (by rwa [hsub] : isBdyEdge S _ d)
  rw [huniq _ h1]; exact hne

/-- ZMod 2 indicator of an undirected horizontal grid edge `(x, y) — (x+1, y)` lying in `C`. -/
noncomputable def horizMod2 (C : Set ((ℤ × ℤ) × Dir)) (x y : ℤ) : ZMod 2 :=
  by classical exact (if ((x, y), (0 : Dir)) ∈ C then 1 else 0) +
    (if ((x + 1, y), (2 : Dir)) ∈ C then 1 else 0)

/-- ZMod 2 indicator of an undirected vertical grid edge `(x, y) — (x, y+1)` lying in `C`. -/
noncomputable def vertMod2 (C : Set ((ℤ × ℤ) × Dir)) (x y : ℤ) : ZMod 2 :=
  by classical exact (if ((x, y), (1 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y + 1), (3 : Dir)) ∈ C then 1 else 0)

/-- ZMod 2 vertical ray-crossing parity strictly above cell `(x, y)` up to `B`. -/
noncomputable def rayParity (C : Set ((ℤ × ℤ) × Dir)) (B x y : ℤ) : ZMod 2 :=
  ∑ w ∈ Finset.Ioc y B, horizMod2 C x w

lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- If a directed edge set `C` is closed under `nextBdyEdge` and its inverse, every vertex has
even undirected degree in `C` (sum of the 4 incident undirected edges is 0 in `ZMod 2`). -/
lemma vertex_even_deg {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    (C : Set ((ℤ × ℤ) × Dir))
    (hC_sub : ∀ e ∈ C, isBdyEdge S e.1 e.2)
    (hC_next : ∀ e (he : isBdyEdge S e.1 e.2),
      e ∈ C ↔ (nextBdyEdge hpf ⟨e, he⟩).1 ∈ C)
    (x y : ℤ) :
    horizMod2 C (x - 1) y + horizMod2 C x y + vertMod2 C x (y - 1) + vertMod2 C x y = 0 := by
  classical
  -- Group into outgoing edges from (x, y) and incoming edges into (x, y)!
  let outSum : ZMod 2 :=
    (if ((x, y), (0 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y), (1 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y), (2 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y), (3 : Dir)) ∈ C then 1 else 0)
  let inSum : ZMod 2 :=
    (if ((x - 1, y), (0 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y - 1), (1 : Dir)) ∈ C then 1 else 0) +
    (if ((x + 1, y), (2 : Dir)) ∈ C then 1 else 0) +
    (if ((x, y + 1), (3 : Dir)) ∈ C then 1 else 0)
  have hrearr :
      horizMod2 C (x - 1) y + horizMod2 C x y + vertMod2 C x (y - 1) + vertMod2 C x y =
        outSum + inSum := by
    simp only [horizMod2, vertMod2, outSum, inSum]
    have hx : x - 1 + 1 = x := by omega
    have hy : y - 1 + 1 = y := by omega
    rw [hx, hy]
    ring
  rw [hrearr]
  -- Show outSum = inSum: either (x, y) has a unique (d_in, d_out) boundary pair, or none!
  by_cases hex : ∃ d : Dir, isBdyEdge S (x, y) d
  · obtain ⟨d_out, hd_out⟩ := hex
    obtain ⟨d_in, hd_in, huniq_in⟩ := unique_in_bdyEdge hpf hd_out
    have huniq_out : ∀ d', isBdyEdge S (x, y) d' → d' = d_out :=
      fun d' hd' => bdyEdge_unique_dir hpf hd' hd_out
    have hadd : addPt (subPt (x, y) (dirVec d_in)) (dirVec d_in) = (x, y) := by
      fin_cases d_in <;> simp [addPt, subPt, dirVec]
    have hnext_eq : (nextBdyEdge hpf ⟨(subPt (x, y) (dirVec d_in), d_in), hd_in⟩).1 =
        ((x, y), d_out) := by
      apply Prod.ext
      · exact hadd
      · have h2 : isBdyEdge S (addPt (subPt (x, y) (dirVec d_in)) (dirVec d_in))
            (nextBdyEdge hpf ⟨(subPt (x, y) (dirVec d_in), d_in), hd_in⟩).1.2 :=
          (nextBdyEdge hpf ⟨(subPt (x, y) (dirVec d_in), d_in), hd_in⟩).2
        rw [hadd] at h2
        exact huniq_out _ h2
    have hiff : (subPt (x, y) (dirVec d_in), d_in) ∈ C ↔ ((x, y), d_out) ∈ C := by
      rw [hC_next _ hd_in, hnext_eq]
    have hout_eq : outSum = if ((x, y), d_out) ∈ C then 1 else 0 := by
      have hother : ∀ d : Dir, d ≠ d_out → ((x, y), d) ∉ C :=
        fun d hne hC => hne (huniq_out d (hC_sub _ hC))
      fin_cases d_out <;> simp [outSum, hother]
    have hin_eq : inSum = if (subPt (x, y) (dirVec d_in), d_in) ∈ C then 1 else 0 := by
      have hother : ∀ d : Dir, d ≠ d_in → (subPt (x, y) (dirVec d), d) ∉ C :=
        fun d hne hC => hne (huniq_in d (hC_sub _ hC))
      have h0 : subPt (x, y) (dirVec 0) = (x - 1, y) := by simp [subPt, dirVec]
      have h1 : subPt (x, y) (dirVec 1) = (x, y - 1) := by simp [subPt, dirVec]
      have h2 : subPt (x, y) (dirVec 2) = (x + 1, y) := by simp [subPt, dirVec]
      have h3 : subPt (x, y) (dirVec 3) = (x, y + 1) := by simp [subPt, dirVec]
      fin_cases d_in
      · simp [inSum, subPt, dirVec,
          show ((x, y - 1), (1 : Dir)) ∉ C from h1 ▸ hother 1 (by decide),
          show ((x + 1, y), (2 : Dir)) ∉ C from h2 ▸ hother 2 (by decide),
          show ((x, y + 1), (3 : Dir)) ∉ C from h3 ▸ hother 3 (by decide)]
      · simp [inSum, subPt, dirVec,
          show ((x - 1, y), (0 : Dir)) ∉ C from h0 ▸ hother 0 (by decide),
          show ((x + 1, y), (2 : Dir)) ∉ C from h2 ▸ hother 2 (by decide),
          show ((x, y + 1), (3 : Dir)) ∉ C from h3 ▸ hother 3 (by decide)]
      · simp [inSum, subPt, dirVec,
          show ((x - 1, y), (0 : Dir)) ∉ C from h0 ▸ hother 0 (by decide),
          show ((x, y - 1), (1 : Dir)) ∉ C from h1 ▸ hother 1 (by decide),
          show ((x, y + 1), (3 : Dir)) ∉ C from h3 ▸ hother 3 (by decide)]
      · simp [inSum, subPt, dirVec,
          show ((x - 1, y), (0 : Dir)) ∉ C from h0 ▸ hother 0 (by decide),
          show ((x, y - 1), (1 : Dir)) ∉ C from h1 ▸ hother 1 (by decide),
          show ((x + 1, y), (2 : Dir)) ∉ C from h2 ▸ hother 2 (by decide)]
    rw [hout_eq, hin_eq, hiff]
    exact zmod2_add_self' _
  · push Not at hex
    have hno_out : ∀ d : Dir, ((x, y), d) ∉ C := fun d hC => hex d (hC_sub _ hC)
    have hno_in : ∀ d : Dir, (subPt (x, y) (dirVec d), d) ∉ C := by
      intro d hC
      obtain ⟨d_out, hd_out, _, _⟩ := unique_out_bdyEdge hpf (hC_sub _ hC)
      exact hex d_out hd_out
    have h0 : subPt (x, y) (dirVec 0) = (x - 1, y) := by simp [subPt, dirVec]
    have h1 : subPt (x, y) (dirVec 1) = (x, y - 1) := by simp [subPt, dirVec]
    have h2 : subPt (x, y) (dirVec 2) = (x + 1, y) := by simp [subPt, dirVec]
    have h3 : subPt (x, y) (dirVec 3) = (x, y + 1) := by simp [subPt, dirVec]
    simp [outSum, inSum, hno_out,
      show ((x - 1, y), (0 : Dir)) ∉ C from h0 ▸ hno_in 0,
      show ((x, y - 1), (1 : Dir)) ∉ C from h1 ▸ hno_in 1,
      show ((x + 1, y), (2 : Dir)) ∉ C from h2 ▸ hno_in 2,
      show ((x, y + 1), (3 : Dir)) ∉ C from h3 ▸ hno_in 3]

/-- Vertical adjacency identity for `rayParity` in `ZMod 2`. -/
lemma rayParity_vert_step (C : Set ((ℤ × ℤ) × Dir)) {B x y : ℤ} (hy : y < B) :
    rayParity C B x y + rayParity C B x (y + 1) = horizMod2 C x (y + 1) := by
  unfold rayParity
  have hsplit : Finset.Ioc y B = insert (y + 1) (Finset.Ioc (y + 1) B) := by
    ext w; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : y + 1 ∉ Finset.Ioc (y + 1) B := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_assoc, zmod2_add_self', add_zero]

/-- Horizontal adjacency identity for `rayParity` in `ZMod 2` via telescoping `vertex_even_deg`. -/
lemma rayParity_horiz_step {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    (C : Set ((ℤ × ℤ) × Dir))
    (hC_sub : ∀ e ∈ C, isBdyEdge S e.1 e.2)
    (hC_next : ∀ e (he : isBdyEdge S e.1 e.2), e ∈ C ↔ (nextBdyEdge hpf ⟨e, he⟩).1 ∈ C)
    {B x y : ℤ} (hy : y < B) (htop : vertMod2 C x B = 0) :
    rayParity C B (x - 1) y + rayParity C B x y = vertMod2 C x y := by
  unfold rayParity
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ w ∈ Finset.Ioc y B,
      horizMod2 C (x - 1) w + horizMod2 C x w = vertMod2 C x (w - 1) + vertMod2 C x w := by
    intro w _
    have hev := vertex_even_deg hpf C hC_sub hC_next x w
    have hadd := congrArg (· + (vertMod2 C x (w - 1) + vertMod2 C x w)) hev
    simp only [zero_add] at hadd
    calc horizMod2 C (x - 1) w + horizMod2 C x w
        = horizMod2 C (x - 1) w + horizMod2 C x w +
            ((vertMod2 C x (w - 1) + vertMod2 C x w) + (vertMod2 C x (w - 1) + vertMod2 C x w)) := by
          rw [zmod2_add_self', add_zero]
      _ = (horizMod2 C (x - 1) w + horizMod2 C x w + vertMod2 C x (w - 1) + vertMod2 C x w) +
            (vertMod2 C x (w - 1) + vertMod2 C x w) := by ring
      _ = vertMod2 C x (w - 1) + vertMod2 C x w := hadd
  rw [Finset.sum_congr rfl hterm]
  -- Telescope ∑_{w ∈ Ioc y B} (vertMod2 C x (w - 1) + vertMod2 C x w) = vertMod2 C x y + vertMod2 C x B!
  have htelesc : ∀ k : ℕ,
      (∑ w ∈ Finset.Ioc y (y + k), (vertMod2 C x (w - 1) + vertMod2 C x w)) =
        vertMod2 C x y + vertMod2 C x (y + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Ioc_eq_empty (lt_irrefl y), Finset.sum_empty]
      exact (zmod2_add_self' _).symm
    | succ k ih =>
      have hsplit : Finset.Ioc y (y + (k + 1 : ℕ)) =
          insert (y + (k + 1 : ℕ)) (Finset.Ioc y (y + k)) := by
        ext w; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : y + (k + 1 : ℕ) ∉ Finset.Ioc y (y + k) := by simp
      rw [hsplit, Finset.sum_insert hnm, ih]
      have hsub : y + (k + 1 : ℕ) - 1 = y + k := by omega
      rw [hsub]
      calc (vertMod2 C x (y + k) + vertMod2 C x (y + (k + 1 : ℕ))) +
            (vertMod2 C x y + vertMod2 C x (y + k))
          = vertMod2 C x y + vertMod2 C x (y + (k + 1 : ℕ)) +
              (vertMod2 C x (y + k) + vertMod2 C x (y + k)) := by ring
        _ = vertMod2 C x y + vertMod2 C x (y + (k + 1 : ℕ)) := by rw [zmod2_add_self', add_zero]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy.le)
  have hB : B = y + k := by omega
  rw [hB] at htop ⊢
  rw [htelesc k, htop, add_zero]

/-- **Single Simple Boundary Cycle Theorem**:
If `S ⊆ (-M, M)²` is nonempty, pinch-free, 4-connected, and `Sᶜ` is 4-connected, then ALL
directed boundary edges of `S` form a SINGLE simple cycle of length `L ≥ 4`! -/
theorem single_boundary_cycle {S : Set (ℤ × ℤ)} {M : ℤ} (_hM : 0 < M)
    (hne : S.Nonempty)
    (hbdd : ∀ p ∈ S, -M < p.1 ∧ p.1 < M ∧ -M < p.2 ∧ p.2 < M)
    (hpf : PinchFree S)
    (hS_conn : ∀ p ∈ S, ∀ q ∈ S, Reach4 S p q)
    (hSc_conn : ∀ p ∈ Sᶜ, ∀ q ∈ Sᶜ, Reach4 Sᶜ p q) :
    ∃ (L : ℕ) (v : ℤ → ℤ × ℤ) (d : ℤ → Dir),
      4 ≤ L ∧
      (∀ k, v (k + L) = v k) ∧
      (∀ k, d (k + L) = d k) ∧
      (∀ k, v (k + 1) = addPt (v k) (dirVec (d k))) ∧
      (∀ k, isBdyEdge S (v k) (d k)) ∧
      (∀ k, d (k + 1) ≠ d k + 2) ∧
      (∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) ∧
      (∀ w dir, isBdyEdge S w dir ↔ ∃ k : ℤ, 0 ≤ k ∧ k < L ∧ v k = w ∧ d k = dir) := by
  classical
  let EType := {e : (ℤ × ℤ) × Dir // isBdyEdge S e.1 e.2}
  have hbdy_bdd : ∀ e : EType, -M ≤ e.1.1.1 ∧ e.1.1.1 ≤ M ∧ -M ≤ e.1.1.2 ∧ e.1.1.2 ≤ M := by
    rintro ⟨⟨⟨x, y⟩, d⟩, hL, _⟩
    have hb := hbdd _ hL
    dsimp at hb ⊢
    fin_cases d <;> (dsimp [leftCell] at hb; omega)
  have hEType_fin : Finite EType := by
    let box : Finset ((ℤ × ℤ) × Dir) :=
      ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M) ×ˢ Finset.univ)
    have hmem_box : ∀ e : EType, e.1 ∈ box := fun e => by
      simp only [box, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hb := hbdy_bdd e
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
    exact Finite.of_injective (fun e : EType => (⟨e.1, hmem_box e⟩ : box))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hEType_ne : Nonempty EType := by
    obtain ⟨⟨x0, y0⟩, h0⟩ := hne
    have hex_out : ∃ n : ℕ, (x0 + n, y0) ∉ S :=
      ⟨(M - x0).toNat, fun h => by have := (hbdd _ h).2.1; omega⟩
    let n0 := Nat.find hex_out
    have hn0_out : (x0 + n0, y0) ∉ S := Nat.find_spec hex_out
    have hn0_pos : 0 < n0 := by
      by_contra h
      have : n0 = 0 := by omega
      rw [this] at hn0_out; simp at hn0_out; exact hn0_out h0
    have hprev_in : (x0 + (n0 - 1 : ℕ), y0) ∈ S :=
      by_contra fun hnot => Nat.find_min hex_out (by omega : n0 - 1 < n0) hnot
    refine ⟨⟨((x0 + n0, y0), (1 : Dir)), ?_, ?_⟩⟩
    · show (x0 + n0 - 1, y0) ∈ S
      have : x0 + (n0 : ℤ) - 1 = x0 + ((n0 - 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hprev_in
    · show (x0 + n0, y0) ∉ S
      exact hn0_out
  let f : EType ≃ EType := nextBdyEdge hpf
  obtain ⟨e0⟩ := hEType_ne
  let Cset : Set ((ℤ × ℤ) × Dir) := {e | ∃ k : ℕ, ((f^[k]) e0).1 = e}
  have hC_sub : ∀ e ∈ Cset, isBdyEdge S e.1 e.2 := by
    rintro _ ⟨k, rfl⟩; exact ((f^[k]) e0).2
  have hC_next : ∀ e (he : isBdyEdge S e.1 e.2), e ∈ Cset ↔ (f ⟨e, he⟩).1 ∈ Cset := by
    intro e he
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have heq : (f^[k]) e0 = ⟨e, he⟩ := Subtype.ext hk
      rw [Function.iterate_succ_apply', heq]
    · rintro ⟨k, hk⟩
      have hfin_per : ∃ m : ℕ, 0 < m ∧ (f^[m]) e0 = e0 := by
        have hnotinj : ¬ Function.Injective (fun n : ℕ => (f^[n]) e0) :=
          not_injective_infinite_finite _
        simp only [Function.Injective, not_forall] at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        wlog hlt : a < b generalizing a b
        · exact this b a hab.symm (Ne.symm hne) (by omega)
        refine ⟨b - a, by omega, ?_⟩
        have hcomp : (f^[a]) ((f^[b - a]) e0) = (f^[a]) e0 := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
        exact (f.injective.iterate a) hcomp
      obtain ⟨m, hm_pos, hm_eq⟩ := hfin_per
      cases k with
      | zero =>
        refine ⟨m - 1, ?_⟩
        have h1 : f ((f^[m - 1]) e0) = f ⟨e, he⟩ := by
          rw [← Function.iterate_succ_apply' f, show (m - 1).succ = m by omega, hm_eq]
          exact Subtype.ext hk
        exact congrArg Subtype.val (f.injective h1)
      | succ k =>
        refine ⟨k, ?_⟩
        rw [Function.iterate_succ_apply'] at hk
        exact congrArg Subtype.val (f.injective (Subtype.ext hk))
  let B : ℤ := M + 2
  have hB_top : ∀ x : ℤ, vertMod2 Cset x B = 0 := by
    intro x
    have h1 : ((x, B), (1 : Dir)) ∉ Cset := fun h => by
      have := (hbdy_bdd ⟨_, hC_sub _ h⟩).2.2.2; dsimp [B] at this; omega
    have h2 : ((x, B + 1), (3 : Dir)) ∉ Cset := fun h => by
      have := (hbdy_bdd ⟨_, hC_sub _ h⟩).2.2.2; dsimp [B] at this; omega
    simp [vertMod2, h1, h2]
  have hray_indep : ∀ (B1 B2 x y : ℤ), M + 1 ≤ B1 → B1 ≤ B2 →
      rayParity Cset B1 x y = rayParity Cset B2 x y := by
    intro B1 B2 x y hB1 hle
    unfold rayParity
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hle) fun w hw hnot => ?_
    simp only [Finset.mem_Ioc] at hw hnot
    have hwgt : B1 < w := by omega
    have h0 : ((x, w), (0 : Dir)) ∉ Cset := fun hC => by
      have := (hbdy_bdd ⟨_, hC_sub _ hC⟩).2.2.2; dsimp at this; omega
    have h2 : ((x + 1, w), (2 : Dir)) ∉ Cset := fun hC => by
      have := (hbdy_bdd ⟨_, hC_sub _ hC⟩).2.2.2; dsimp at this; omega
    simp [horizMod2, h0, h2]
  have hno_cross_any : ∀ p q : ℤ × ℤ, adj4 p q →
      ((p ∈ S ∧ q ∈ S) ∨ (p ∉ S ∧ q ∉ S)) →
      rayParity Cset B p.1 p.2 = rayParity Cset B q.1 q.2 := by
    intro p q hadj hsame
    let B' : ℤ := max B (max (p.2 + 2) (q.2 + 2))
    have hB' : B ≤ B' := le_max_left _ _
    have h1 := hray_indep B B' p.1 p.2 (by dsimp [B]; omega) hB'
    have h2 := hray_indep B B' q.1 q.2 (by dsimp [B]; omega) hB'
    rw [h1, h2]
    have hB'_top : ∀ x : ℤ, vertMod2 Cset x B' = 0 := by
      intro x
      have h1' : ((x, B'), (1 : Dir)) ∉ Cset := fun hC => by
        have := (hbdy_bdd ⟨_, hC_sub _ hC⟩).2.2.2; dsimp [B] at this hB'; omega
      have h2' : ((x, B' + 1), (3 : Dir)) ∉ Cset := fun hC => by
        have := (hbdy_bdd ⟨_, hC_sub _ hC⟩).2.2.2; dsimp [B] at this hB'; omega
      simp [vertMod2, h1', h2']
    rcases p with ⟨x1, y1⟩; rcases q with ⟨x2, y2⟩
    have hy1 : y1 < B' := by
      have : y1 + 2 ≤ B' := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hy2 : y2 < B' := by
      have : y2 + 2 ≤ B' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    rcases hadj with ⟨rfl, hy | hy⟩ | ⟨rfl, hx | hx⟩
    · have hy1_eq : y1 = y2 + 1 := by omega
      subst hy1_eq
      have hstep := rayParity_vert_step Cset (B := B') (x := x1) (y := y2) hy2
      have hhz : horizMod2 Cset x1 (y2 + 1) = 0 := by
        have h0 : ((x1, y2 + 1), (0 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        have h2' : ((x1 + 1, y2 + 1), (2 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        simp [horizMod2, h0, h2']
      rw [hhz] at hstep
      have := congrArg (· + rayParity Cset B' x1 (y2 + 1)) hstep
      simp only [add_assoc, zmod2_add_self', add_zero, zero_add] at this
      exact this.symm
    · have hy2_eq : y2 = y1 + 1 := by omega
      subst hy2_eq
      have hstep := rayParity_vert_step Cset (B := B') (x := x1) (y := y1) hy1
      have hhz : horizMod2 Cset x1 (y1 + 1) = 0 := by
        have h0 : ((x1, y1 + 1), (0 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        have h2' : ((x1 + 1, y1 + 1), (2 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        simp [horizMod2, h0, h2']
      rw [hhz] at hstep
      have := congrArg (· + rayParity Cset B' x1 (y1 + 1)) hstep
      simp only [add_assoc, zmod2_add_self', add_zero, zero_add] at this
      exact this
    · have hx1_eq : x1 = x2 + 1 := by omega
      subst hx1_eq
      have hstep := rayParity_horiz_step hpf Cset hC_sub hC_next (B := B') (x := x2 + 1)
        (y := y1) hy1 (hB'_top (x2 + 1))
      have hvz : vertMod2 Cset (x2 + 1) y1 = 0 := by
        have h1' : ((x2 + 1, y1), (1 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        have h3' : ((x2 + 1, y1 + 1), (3 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        simp [vertMod2, h1', h3']
      rw [hvz, show x2 + 1 - 1 = x2 by omega] at hstep
      have := congrArg (· + rayParity Cset B' (x2 + 1) y1) hstep
      simp only [add_assoc, zmod2_add_self', add_zero, zero_add] at this
      exact this.symm
    · have hx2_eq : x2 = x1 + 1 := by omega
      subst hx2_eq
      have hstep := rayParity_horiz_step hpf Cset hC_sub hC_next (B := B') (x := x1 + 1)
        (y := y1) hy1 (hB'_top (x1 + 1))
      have hvz : vertMod2 Cset (x1 + 1) y1 = 0 := by
        have h1' : ((x1 + 1, y1), (1 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        have h3' : ((x1 + 1, y1 + 1), (3 : Dir)) ∉ Cset := fun hC => by
          have ⟨hL, hR⟩ := hC_sub _ hC; simp [leftCell, rightCell] at hL hR
          rcases hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
        simp [vertMod2, h1', h3']
      rw [hvz, show x1 + 1 - 1 = x1 by omega] at hstep
      have := congrArg (· + rayParity Cset B' (x1 + 1) y1) hstep
      simp only [add_assoc, zmod2_add_self', add_zero, zero_add] at this
      exact this
  have hconst_S : ∀ p ∈ S, ∀ q ∈ S, rayParity Cset B p.1 p.2 = rayParity Cset B q.1 q.2 := by
    have haux : ∀ p q, Reach4 S p q → rayParity Cset B p.1 p.2 = rayParity Cset B q.1 q.2 := by
      intro p q ⟨_, hrt⟩
      induction hrt with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hno_cross_any _ _ hst.2.2 (Or.inl ⟨hst.1, hst.2.1⟩))
    exact fun p hp q hq => haux p q (hS_conn p hp q hq)
  have hconst_Sc : ∀ p ∈ Sᶜ, ∀ q ∈ Sᶜ, rayParity Cset B p.1 p.2 = rayParity Cset B q.1 q.2 := by
    have haux : ∀ p q, Reach4 Sᶜ p q → rayParity Cset B p.1 p.2 = rayParity Cset B q.1 q.2 := by
      intro p q ⟨_, hrt⟩
      induction hrt with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hno_cross_any _ _ hst.2.2 (Or.inr ⟨hst.1, hst.2.1⟩))
    exact fun p hp q hq => haux p q (hSc_conn p hp q hq)
  have hcross_bdy : ∀ e : EType,
      rayParity Cset B (leftCell e.1.1 e.1.2).1 (leftCell e.1.1 e.1.2).2 +
      rayParity Cset B (rightCell e.1.1 e.1.2).1 (rightCell e.1.1 e.1.2).2 =
      if e.1 ∈ Cset then 1 else 0 := by
    rintro ⟨⟨⟨x, y⟩, d⟩, hL, hR⟩
    have hbd := hbdy_bdd ⟨((x, y), d), hL, hR⟩
    dsimp at hbd
    have hyB : y < B := by dsimp [B]; omega
    have hymB : y - 1 < B := by dsimp [B]; omega
    fin_cases d
    · have hst := rayParity_vert_step Cset (B := B) (x := x) (y := y - 1) hymB
      rw [show y - 1 + 1 = y by omega] at hst
      have h2not : ((x + 1, y), (2 : Dir)) ∉ Cset := fun hC => by
        have ⟨hL', _⟩ := hC_sub _ hC; simp [leftCell] at hL'; exact hR hL'
      simp only [leftCell, rightCell, horizMod2, h2not, ↓reduceIte, add_zero] at hst ⊢
      rw [add_comm]; exact hst
    · have hst := rayParity_horiz_step hpf Cset hC_sub hC_next (B := B) (x := x) (y := y)
        hyB (hB_top x)
      have h3not : ((x, y + 1), (3 : Dir)) ∉ Cset := fun hC => by
        have ⟨hL', _⟩ := hC_sub _ hC; simp [leftCell] at hL'; exact hR hL'
      simp only [leftCell, rightCell, vertMod2, h3not, ↓reduceIte, add_zero] at hst ⊢
      exact hst
    · have hst := rayParity_vert_step Cset (B := B) (x := x - 1) (y := y - 1) hymB
      rw [show y - 1 + 1 = y by omega] at hst
      have h0not : ((x - 1, y), (0 : Dir)) ∉ Cset := fun hC => by
        have ⟨hL', _⟩ := hC_sub _ hC; simp [leftCell] at hL'; exact hR hL'
      simp only [leftCell, rightCell, horizMod2, h0not, ↓reduceIte, zero_add,
        show x - 1 + 1 = x by omega] at hst ⊢
      exact hst
    · have hst := rayParity_horiz_step hpf Cset hC_sub hC_next (B := B) (x := x) (y := y - 1)
        hymB (hB_top x)
      have h1not : ((x, y - 1), (1 : Dir)) ∉ Cset := fun hC => by
        have ⟨hL', _⟩ := hC_sub _ hC; simp [leftCell] at hL'; exact hR hL'
      simp only [leftCell, rightCell, vertMod2, h1not, ↓reduceIte, zero_add,
        show y - 1 + 1 = y by omega] at hst ⊢
      rw [add_comm]; exact hst
  have he0_in : e0.1 ∈ Cset := ⟨0, rfl⟩
  have hdiff0 : rayParity Cset B (leftCell e0.1.1 e0.1.2).1 (leftCell e0.1.1 e0.1.2).2 +
      rayParity Cset B (rightCell e0.1.1 e0.1.2).1 (rightCell e0.1.1 e0.1.2).2 = 1 := by
    have := hcross_bdy e0; simpa [he0_in] using this
  have hall_in_C : ∀ e : EType, e.1 ∈ Cset := by
    intro e
    have hL_eq := hconst_S _ e.2.1 _ e0.2.1
    have hR_eq := hconst_Sc _ e.2.2 _ e0.2.2
    have hsum : rayParity Cset B (leftCell e.1.1 e.1.2).1 (leftCell e.1.1 e.1.2).2 +
        rayParity Cset B (rightCell e.1.1 e.1.2).1 (rightCell e.1.1 e.1.2).2 = 1 := by
      rw [hL_eq, hR_eq]; exact hdiff0
    have hcr := hcross_bdy e
    rw [hsum] at hcr
    by_contra hnot
    simp [hnot] at hcr
  have hex_ret : ∃ n : ℕ, 0 < n ∧ (f^[n]) e0 = e0 := by
    have hnotinj : ¬ Function.Injective (fun n : ℕ => (f^[n]) e0) :=
      not_injective_infinite_finite _
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have hcomp : (f^[a]) ((f^[b - a]) e0) = (f^[a]) e0 := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
    exact (f.injective.iterate a) hcomp
  let L : ℕ := Nat.find hex_ret
  have hL_spec : 0 < L ∧ (f^[L]) e0 = e0 := Nat.find_spec hex_ret
  have hL_min : ∀ m : ℕ, 0 < m → m < L → (f^[m]) e0 ≠ e0 :=
    fun m hm hlt heq => Nat.find_min hex_ret hlt ⟨hm, heq⟩
  let edgeAt (k : ℤ) : EType := (f^[(k % (L : ℤ)).toNat]) e0
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_spec.1
  have hedge_per : ∀ k : ℤ, edgeAt (k + L) = edgeAt k := by
    intro k; dsimp [edgeAt]; rw [Int.add_emod_right]
  have hedge_succ : ∀ k : ℤ, edgeAt (k + 1) = f (edgeAt k) := by
    intro k
    dsimp [edgeAt]
    have hmod_ge : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hLpos.ne'
    have hmod_lt : k % (L : ℤ) < L := Int.emod_lt_of_pos k hLpos
    have hnat : ((k % (L : ℤ)).toNat : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg hmod_ge
    have hmod_step : (k + 1) % (L : ℤ) = (k % (L : ℤ) + 1) % (L : ℤ) := by
      rw [Int.emod_add_emod]
    by_cases hlast : k % (L : ℤ) + 1 = L
    · have h0 : (k + 1) % (L : ℤ) = 0 := by rw [hmod_step, hlast, Int.emod_self]
      rw [h0, Int.toNat_zero, Function.iterate_zero_apply, ← Function.iterate_succ_apply' f]
      have : (k % (L : ℤ)).toNat.succ = L := by omega
      rw [this, hL_spec.2]
    · have h1 : (k + 1) % (L : ℤ) = k % (L : ℤ) + 1 := by
        rw [hmod_step]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1, ← Function.iterate_succ_apply' f]
      have : (k % (L : ℤ) + 1).toNat = (k % (L : ℤ)).toNat.succ := by omega
      rw [this]
  have hedge_inj : ∀ k j : ℤ, edgeAt k = edgeAt j ↔ (L : ℤ) ∣ (k - j) := by
    intro k j
    constructor
    · intro heq
      dsimp [edgeAt] at heq
      set a := (k % (L : ℤ)).toNat
      set b := (j % (L : ℤ)).toNat
      have ha_eq : (a : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hLpos.ne')
      have hb_eq : (b : ℤ) = j % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hLpos.ne')
      have ha : a < L := by have := Int.emod_lt_of_pos k hLpos; omega
      have hb : b < L := by have := Int.emod_lt_of_pos j hLpos; omega
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq_ab | hgt
        · exfalso
          have hcomp : (f^[a]) ((f^[b - a]) e0) = (f^[a]) e0 := by
            rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact heq.symm
          exact hL_min (b - a) (by omega) (by omega) ((f.injective.iterate a) hcomp)
        · exact heq_ab
        · exfalso
          have hcomp : (f^[b]) ((f^[a - b]) e0) = (f^[b]) e0 := by
            rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact heq
          exact hL_min (a - b) (by omega) (by omega) ((f.injective.iterate b) hcomp)
      have hmod_eq : k % (L : ℤ) = j % (L : ℤ) := by omega
      exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
    · intro hdvd
      have hmod_eq : k % (L : ℤ) = j % (L : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
      dsimp [edgeAt]; rw [hmod_eq]
  let v (k : ℤ) : ℤ × ℤ := (edgeAt k).1.1
  let d (k : ℤ) : Dir := (edgeAt k).1.2
  have hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)) := fun k => by
    dsimp [v, d]; rw [hedge_succ]; rfl
  have hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j) := by
    intro k j
    constructor
    · intro hv
      have h2 : isBdyEdge S (v k) (d j) := by rw [hv]; exact (edgeAt j).2
      have hd : d k = d j := bdyEdge_unique_dir hpf (edgeAt k).2 h2
      exact (hedge_inj k j).mp (Subtype.ext (Prod.ext hv hd))
    · intro hdvd
      exact congrArg (fun e : EType => e.1.1) ((hedge_inj k j).mpr hdvd)
  have hL_ge4 : 4 ≤ L := by
    have hpar : ∀ k : ℤ, ((v (k + 1)).1 + (v (k + 1)).2) % 2 ≠ ((v k).1 + (v k).2) % 2 := by
      intro k
      rw [hv_succ k]
      generalize hdk : d k = dir
      fin_cases dir <;> (dsimp [addPt, dirVec]; omega)
    have hpar_nat : ∀ n : ℕ, ((v n).1 + (v n).2) % 2 =
        if n % 2 = 0 then ((v 0).1 + (v 0).2) % 2 else 1 - ((v 0).1 + (v 0).2) % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hpar n
        have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        rw [hcast]
        have hlt1 : ((v ((n : ℤ) + 1)).1 + (v ((n : ℤ) + 1)).2) % 2 = 0 ∨
            ((v ((n : ℤ) + 1)).1 + (v ((n : ℤ) + 1)).2) % 2 = 1 := by omega
        have hlt0 : ((v 0).1 + (v 0).2) % 2 = 0 ∨ ((v 0).1 + (v 0).2) % 2 = 1 := by omega
        split_ifs at ih ⊢ <;> omega
    have hL_even : L % 2 = 0 := by
      have hveq : v L = v 0 := by simpa [v] using congrArg (fun e : EType => e.1.1) (hedge_per 0)
      have h1 := hpar_nat L
      rw [hveq] at h1
      have hlt0 : ((v 0).1 + (v 0).2) % 2 = 0 ∨ ((v 0).1 + (v 0).2) % 2 = 1 := by omega
      by_contra hodd
      simp [hodd] at h1
      omega
    have hL_ne2 : L ≠ 2 := by
      intro hL2
      have hv2 : v 2 = v 0 := by
        have := hedge_per 0; rw [zero_add, hL2] at this
        exact congrArg (fun e : EType => e.1.1) this
      have h1 : v 1 = addPt (v 0) (dirVec (d 0)) := hv_succ 0
      have h2 : v 2 = addPt (v 1) (dirVec (d 1)) := hv_succ 1
      have hno := nextBdyEdge_no_uturn hpf (edgeAt 0)
      have hd1 : (nextBdyEdge hpf (edgeAt 0)).1.2 = d 1 := by
        dsimp [d]; rw [show (1 : ℤ) = 0 + 1 by norm_num, hedge_succ]
      rw [hd1] at hno
      rw [h1, hv2] at h2
      have h2x := congrArg Prod.fst h2
      have h2y := congrArg Prod.snd h2
      dsimp [addPt] at h2x h2y
      have hvec : dirVec (d 0) = (- (dirVec (d 1)).1, - (dirVec (d 1)).2) :=
        Prod.ext (by omega) (by omega)
      have hut : d 1 = d 0 + 2 := by
        generalize hd0_eq : d 0 = a0 at hvec ⊢
        generalize hd1_eq : d 1 = a1 at hvec ⊢
        fin_cases a0 <;> fin_cases a1 <;> simp [dirVec] at hvec ⊢
      exact hno hut
    omega
  refine ⟨L, v, d, hL_ge4, fun k => congrArg (fun e : EType => e.1.1) (hedge_per k),
    fun k => congrArg (fun e : EType => e.1.2) (hedge_per k), hv_succ,
    fun k => (edgeAt k).2, ?_, hv_inj, ?_⟩
  · intro k
    have hno := nextBdyEdge_no_uturn hpf (edgeAt k)
    have hd1 : (nextBdyEdge hpf (edgeAt k)).1.2 = d (k + 1) := by
      dsimp [d]; rw [hedge_succ]
    rwa [hd1] at hno
  · intro w dir
    constructor
    · intro hwd
      obtain ⟨k, hk⟩ := hall_in_C ⟨(w, dir), hwd⟩
      have hmod : (f^[k % L]) e0 = (f^[k]) e0 := by
        have hdiv : k = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
        have hmul : ∀ q : ℕ, (f^[L * q]) e0 = e0 := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hL_spec.2, ih]
        conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]
      have hlt_k : k % L < L := Nat.mod_lt k hL_spec.1
      have hm : (((k % L : ℕ) : ℤ) % (L : ℤ)).toNat = k % L := by
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt_k), Int.toNat_natCast]
      refine ⟨(k % L : ℕ), by omega, by exact_mod_cast hlt_k, ?_, ?_⟩
      · dsimp only [v, edgeAt]; rw [hm, hmod, hk]
      · dsimp only [d, edgeAt]; rw [hm, hmod, hk]
    · rintro ⟨k, _, _, rfl, rfl⟩
      exact (edgeAt k).2

/- ### Part 2: Smooth Corner Profile, Unit-Grid Curve, and `IsSmoothEmbedding` -/

/-- Canonical `C^∞` corner rounding profile `f(s) = sqrt(s² + smoothTransition(1 - 16 s²) / 64)`.
Matches `|s|` identically for `|s| ≥ 1/4`, satisfies `|s| ≤ f(s) < 3/8` for `|s| ≤ 1/4`. -/
noncomputable def cornerF (s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 + (1 / 64 : ℝ) * Real.smoothTransition (1 - 16 * s ^ 2))

lemma cornerF_arg_pos (s : ℝ) :
    0 < s ^ 2 + (1 / 64 : ℝ) * Real.smoothTransition (1 - 16 * s ^ 2) := by
  by_cases h : |s| < 1 / 8
  · have hsq : s ^ 2 < 1 / 64 := by
      have h1 := (abs_lt.mp h).1
      have h2 := (abs_lt.mp h).2
      nlinarith
    have htr : 0 < Real.smoothTransition (1 - 16 * s ^ 2) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    nlinarith [sq_nonneg s]
  · push Not at h
    have hsq : 1 / 64 ≤ s ^ 2 := by
      rw [le_abs] at h
      rcases h with h1 | h2 <;> nlinarith
    have htr : 0 ≤ Real.smoothTransition (1 - 16 * s ^ 2) := Real.smoothTransition.nonneg _
    linarith

lemma cornerF_contDiff : ContDiff ℝ ∞ cornerF := by
  unfold cornerF
  have hinner : ContDiff ℝ ∞ (fun s : ℝ =>
      s ^ 2 + (1 / 64 : ℝ) * Real.smoothTransition (1 - 16 * s ^ 2)) := by
    refine (contDiff_id.pow 2).add (contDiff_const.mul ?_)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  exact hinner.sqrt (fun s => (cornerF_arg_pos s).ne')

lemma cornerF_continuous : Continuous cornerF := cornerF_contDiff.continuous

lemma cornerF_eq_abs {s : ℝ} (h : 1 / 4 ≤ |s|) : cornerF s = |s| := by
  have hsq : 1 / 16 ≤ s ^ 2 := by
    rw [le_abs] at h
    rcases h with h1 | h2 <;> nlinarith
  have hzero : Real.smoothTransition (1 - 16 * s ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [cornerF, hzero, Real.sqrt_sq_eq_abs]

lemma abs_le_cornerF (s : ℝ) : |s| ≤ cornerF s := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have htr := Real.smoothTransition.nonneg (1 - 16 * s ^ 2)
  linarith

lemma cornerF_lt_three_eighths {s : ℝ} (h : |s| ≤ 1 / 4) : cornerF s < 3 / 8 := by
  have hsq : s ^ 2 ≤ 1 / 16 := by
    have h1 := (abs_le.mp h).1
    have h2 := (abs_le.mp h).2
    nlinarith
  have htr : Real.smoothTransition (1 - 16 * s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  have hlt : s ^ 2 + (1 / 64 : ℝ) * Real.smoothTransition (1 - 16 * s ^ 2) < (3 / 8 : ℝ) ^ 2 := by
    nlinarith
  have := Real.sqrt_lt_sqrt (cornerF_arg_pos s).le hlt
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 8)] at this

lemma cornerF_le_half {s : ℝ} (h : |s| ≤ 1 / 2) : cornerF s ≤ 1 / 2 := by
  by_cases hq : |s| ≤ 1 / 4
  · linarith [cornerF_lt_three_eighths hq]
  · push Not at hq
    rw [cornerF_eq_abs hq.le]
    exact h

/-- Real coordinates of an integer grid point `p : ℤ × ℤ` in `ℝ²`. -/
def ptR (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Unit cardinal vector in `ℝ²` corresponding to `dir : Dir`. -/
def dirVecR (dir : Dir) : ℝ² := !₂[((dirVec dir).1 : ℝ), ((dirVec dir).2 : ℝ)]

/-- 90-degree counterclockwise rotation on `ℝ²`. -/
def rotLeft (w : ℝ²) : ℝ² := !₂[-w 1, w 0]

lemma ptR_addPt (p q : ℤ × ℤ) : ptR (addPt p q) = ptR p + ptR q := by
  ext i; fin_cases i <;> simp [ptR, addPt]

lemma dirVecR_eq_ptR (dir : Dir) : dirVecR dir = ptR (dirVec dir) := rfl

lemma dirVecR_rotLeft (dir : Dir) : dirVecR (dir + 1) = rotLeft (dirVecR dir) := by
  fin_cases dir <;> (ext i; fin_cases i <;> simp [dirVecR, rotLeft, dirVec])

lemma dirVecR_rotRight (dir : Dir) : dirVecR (dir + 3) = -rotLeft (dirVecR dir) := by
  fin_cases dir <;> (ext i; fin_cases i <;> simp [dirVecR, rotLeft, dirVec])

lemma dirVecR_inner_self (dir : Dir) : @inner ℝ ℝ² _ (dirVecR dir) (dirVecR dir) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases dir <;> simp [dirVecR, dirVec, dotProduct, Fin.sum_univ_two]

lemma dirVecR_inner_rotLeft (dir : Dir) :
    @inner ℝ ℝ² _ (dirVecR dir) (rotLeft (dirVecR dir)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases dir <;> simp [dirVecR, rotLeft, dirVec, dotProduct, Fin.sum_univ_two]

lemma rotLeft_inner_self (dir : Dir) :
    @inner ℝ ℝ² _ (rotLeft (dirVecR dir)) (rotLeft (dirVecR dir)) = 1 := by
  rw [← dirVecR_rotLeft]; exact dirVecR_inner_self (dir + 1)

/-- Orthonormal basis decomposition of any `x : ℝ²` along `(dirVecR d, rotLeft (dirVecR d))`. -/
lemma eq_inner_dirVecR (dir : Dir) (x : ℝ²) :
    x = (@inner ℝ ℝ² _ x (dirVecR dir)) • dirVecR dir +
        (@inner ℝ ℝ² _ x (rotLeft (dirVecR dir))) • rotLeft (dirVecR dir) := by
  fin_cases dir <;>
    (ext i; fin_cases i <;>
      simp [dirVecR, rotLeft, dirVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])

/-- When `d_out ⊥ d_in` (`d_out = d_in + 1` or `d_in + 3`), `(u_out + u_in, u_out - u_in)`
forms an orthogonal basis of norm² = 2. -/
lemma turn_decomp {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) (x : ℝ²) :
    x = ((@inner ℝ ℝ² _ x (dirVecR d_out + dirVecR d_in)) / 2) • (dirVecR d_out + dirVecR d_in) +
        ((@inner ℝ ℝ² _ x (dirVecR d_out - dirVecR d_in)) / 2) • (dirVecR d_out - dirVecR d_in) := by
  rcases hturn with rfl | rfl <;> fin_cases d_in <;>
    (ext i; fin_cases i <;>
      simp [dirVecR, dirVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] <;> ring)

lemma turn_inner_sum_self {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) :
    @inner ℝ ℝ² _ (dirVecR d_out + dirVecR d_in) (dirVecR d_out + dirVecR d_in) = 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rcases hturn with rfl | rfl <;> fin_cases d_in <;>
    (simp [dirVecR, dirVec, dotProduct, Fin.sum_univ_two]; norm_num)

lemma turn_inner_sub_self {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) :
    @inner ℝ ℝ² _ (dirVecR d_out - dirVecR d_in) (dirVecR d_out - dirVecR d_in) = 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rcases hturn with rfl | rfl <;> fin_cases d_in <;>
    (simp [dirVecR, dirVec, dotProduct, Fin.sum_univ_two]; norm_num)

lemma turn_inner_sum_sub {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) :
    @inner ℝ ℝ² _ (dirVecR d_out + dirVecR d_in) (dirVecR d_out - dirVecR d_in) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rcases hturn with rfl | rfl <;> fin_cases d_in <;>
    simp [dirVecR, dirVec, dotProduct, Fin.sum_univ_two]

/-- Single-tile smooth curve around vertex `v k` for `t ∈ [k, k + 1]`. -/
noncomputable def tileCurve (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ) (t : ℝ) : ℝ² :=
  let s := t - (k : ℝ) - 1 / 2
  let u_in := dirVecR (d (k - 1))
  let u_out := dirVecR (d k)
  ptR (v k) + (s / 2) • (u_out + u_in) + (cornerF s / 2) • (u_out - u_in)

/-- Global periodic smoothed grid cycle parameterized by `t ∈ ℝ` (period `L`). -/
noncomputable def unitCurve (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (t : ℝ) : ℝ² :=
  tileCurve v d ⌊t⌋ t

lemma tileCurve_straight (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ) (t : ℝ)
    (hstr : d k = d (k - 1)) :
    tileCurve v d k t = ptR (v k) + (t - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) := by
  dsimp [tileCurve]
  rw [hstr, sub_self, smul_zero, add_zero]
  ext i; simp; ring

lemma tileCurve_first_quarter (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ) {t : ℝ}
    (ht : t ≤ (k : ℝ) + 1 / 4) :
    tileCurve v d k t = ptR (v k) + (t - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) := by
  have hs : t - (k : ℝ) - 1 / 2 ≤ -1 / 4 := by linarith
  have habs : 1 / 4 ≤ |t - (k : ℝ) - 1 / 2| := by rw [abs_of_nonpos (by linarith)]; linarith
  have hcf : cornerF (t - (k : ℝ) - 1 / 2) = -(t - (k : ℝ) - 1 / 2) := by
    rw [cornerF_eq_abs habs, abs_of_nonpos (by linarith)]
  dsimp [tileCurve]
  rw [hcf]
  ext i; simp; ring

lemma tileCurve_last_quarter (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ) {t : ℝ}
    (ht : (k : ℝ) + 3 / 4 ≤ t) :
    tileCurve v d k t = ptR (v k) + (t - (k : ℝ) - 1 / 2) • dirVecR (d k) := by
  have hs : 1 / 4 ≤ t - (k : ℝ) - 1 / 2 := by linarith
  have habs : 1 / 4 ≤ |t - (k : ℝ) - 1 / 2| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hcf : cornerF (t - (k : ℝ) - 1 / 2) = t - (k : ℝ) - 1 / 2 := by
    rw [cornerF_eq_abs habs, abs_of_nonneg (by linarith)]
  dsimp [tileCurve]
  rw [hcf]
  ext i; simp; ring

/-- Around any integer midpoint `k`, `unitCurve` is an exact straight line on `(k - 1/4, k + 1/4)`. -/
lemma unitCurve_near_int {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (k : ℤ) {t : ℝ} (hlo : (k : ℝ) - 1 / 4 ≤ t) (hhi : t ≤ (k : ℝ) + 1 / 4) :
    unitCurve v d t = ptR (v k) + (t - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) := by
  unfold unitCurve
  by_cases hlt : t < (k : ℝ)
  · have hfl : ⌊t⌋ = k - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl]
    rw [tileCurve_last_quarter v d (k - 1) (by push_cast; linarith)]
    have hvk : ptR (v k) = ptR (v (k - 1)) + dirVecR (d (k - 1)) := by
      have := hv_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at this
      rw [this, ptR_addPt, dirVecR_eq_ptR]
    rw [hvk]
    ext i; simp; ring
  · push Not at hlt
    have hfl : ⌊t⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hfl]
    exact tileCurve_first_quarter v d k hhi

/-- On the open tile interior `(k, k + 1)`, `unitCurve` agrees with `tileCurve v d k`. -/
lemma unitCurve_on_tile {v : ℤ → ℤ × ℤ} {d : ℤ → Dir} (k : ℤ) {t : ℝ}
    (hlo : (k : ℝ) ≤ t) (hhi : t < (k : ℝ) + 1) :
    unitCurve v d t = tileCurve v d k t := by
  unfold unitCurve
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  rw [hfl]

lemma unitCurve_periodic {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k) (t : ℝ) :
    unitCurve v d (t + (L : ℝ)) = unitCurve v d t := by
  unfold unitCurve tileCurve
  have hfl : ⌊t + (L : ℝ)⌋ = ⌊t⌋ + (L : ℤ) := by
    rw [show (L : ℝ) = ((L : ℤ) : ℝ) by norm_cast, Int.floor_add_intCast]
  rw [hfl, hv_per, hd_per]
  have hd_prev : d (⌊t⌋ + (L : ℤ) - 1) = d (⌊t⌋ - 1) := by
    rw [show ⌊t⌋ + (L : ℤ) - 1 = (⌊t⌋ - 1) + (L : ℤ) by omega, hd_per]
  rw [hd_prev]
  push_cast
  have hs : t + (L : ℝ) - ((⌊t⌋ : ℝ) + (L : ℝ)) - 1 / 2 = t - (⌊t⌋ : ℝ) - 1 / 2 := by ring
  rw [hs]

lemma unitCurve_periodic_int {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k) (t : ℝ) (m : ℤ) :
    unitCurve v d (t + (m : ℝ) * (L : ℝ)) = unitCurve v d t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (L : ℝ) = (t + ((n : ℤ) : ℝ) * (L : ℝ)) + (L : ℝ) := by
      push_cast; ring
    rw [h1, unitCurve_periodic hv_per hd_per, ih]
  | pred n ih =>
    have h1 : (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (L : ℝ)) + (L : ℝ) =
        t + ((-(n : ℤ) : ℤ) : ℝ) * (L : ℝ) := by push_cast; ring
    rw [← unitCurve_periodic hv_per hd_per, h1, ih]

lemma tileCurve_continuous (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ) :
    Continuous (tileCurve v d k) := by
  unfold tileCurve
  have hs : Continuous (fun t : ℝ => t - (k : ℝ) - 1 / 2) := by fun_prop
  exact (continuous_const.add ((hs.div_const 2).smul continuous_const)).add
    (((cornerF_continuous.comp hs).div_const 2).smul continuous_const)

lemma unitCurve_continuous {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k))) :
    Continuous (unitCurve v d) := by
  rw [continuous_iff_continuousAt]
  intro t
  let k : ℤ := ⌊t⌋
  have hlo : (k : ℝ) ≤ t := Int.floor_le t
  have hhi : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  by_cases h1 : t < (k : ℝ) + 1 / 4
  · refine (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ =>
      ptR (v k) + (s - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)))).congr ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 / 4 < t by linarith) h1] with s hs
    exact (unitCurve_near_int hv_succ k hs.1.le hs.2.le).symm
  · refine (tileCurve_continuous v d k).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) < t by linarith) hhi] with s hs
    exact (unitCurve_on_tile k hs.1.le hs.2).symm

/-- Interior tile points `t ∈ (k, k + 1)` lie strictly inside the open unit box `v k + (-1/2, 1/2)²`. -/
lemma tileCurve_in_open_box (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ)
    (hno_uturn : d k ≠ d (k - 1) + 2) {t : ℝ} (hlo : (k : ℝ) < t) (hhi : t < (k : ℝ) + 1) :
    |(tileCurve v d k t) 0 - ((v k).1 : ℝ)| < 1 / 2 ∧
    |(tileCurve v d k t) 1 - ((v k).2 : ℝ)| < 1 / 2 := by
  have hs_abs : |t - (k : ℝ) - 1 / 2| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
  have hcf_bounds : (cornerF (t - (k : ℝ) - 1 / 2) + (t - (k : ℝ) - 1 / 2)) / 2 < 1 / 2 ∧
      (cornerF (t - (k : ℝ) - 1 / 2) - (t - (k : ℝ) - 1 / 2)) / 2 < 1 / 2 ∧
      0 ≤ (cornerF (t - (k : ℝ) - 1 / 2) + (t - (k : ℝ) - 1 / 2)) / 2 ∧
      0 ≤ (cornerF (t - (k : ℝ) - 1 / 2) - (t - (k : ℝ) - 1 / 2)) / 2 := by
    set s := t - (k : ℝ) - 1 / 2
    have hge := abs_le_cornerF s
    have hge1 : 0 ≤ (cornerF s + s) / 2 := by linarith [(abs_le.mp hge).1]
    have hge2 : 0 ≤ (cornerF s - s) / 2 := by linarith [(abs_le.mp hge).2]
    by_cases hq : |s| ≤ 1 / 4
    · have hlt := cornerF_lt_three_eighths hq
      have hs1 := (abs_le.mp hq).1
      have hs2 := (abs_le.mp hq).2
      exact ⟨by linarith, by linarith, hge1, hge2⟩
    · push Not at hq
      have hcf_eq := cornerF_eq_abs hq.le
      have hs1 := (abs_lt.mp hs_abs).1
      have hs2 := (abs_lt.mp hs_abs).2
      rcases le_total 0 s with hsp | hsn
      · have : cornerF s = s := hcf_eq.trans (abs_of_nonneg hsp)
        exact ⟨by linarith, by linarith, hge1, hge2⟩
      · have : cornerF s = -s := hcf_eq.trans (abs_of_nonpos hsn)
        exact ⟨by linarith, by linarith, hge1, hge2⟩
  have hcases : d k = d (k - 1) ∨ d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := by
    generalize h1 : d (k - 1) = a at hno_uturn ⊢
    generalize h2 : d k = b at hno_uturn ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hcases with hstr | hl | hr
  · rw [tileCurve_straight v d k t hstr]
    generalize hd : d (k - 1) = dir
    fin_cases dir <;>
      (simp only [ptR, dirVecR, dirVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
        add_zero, sub_self, add_sub_cancel_left, abs_zero, abs_neg];
       constructor <;> first | exact hs_abs | norm_num)
  · dsimp only [tileCurve]
    rw [hl]
    generalize hd : d (k - 1) = dir
    fin_cases dir <;>
      (simp [ptR, dirVecR, dirVec]; constructor <;> rw [abs_lt] <;> constructor <;> linarith)
  · dsimp only [tileCurve]
    rw [hr]
    generalize hd : d (k - 1) = dir
    fin_cases dir <;>
      (simp [ptR, dirVecR, dirVec]; constructor <;> rw [abs_lt] <;> constructor <;> linarith)

/-- Global injectivity mod `L` of `unitCurve`. -/
lemma unitCurve_inj_mod {S : Set (ℤ × ℤ)} {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (_hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hno_uturn : ∀ k, d (k + 1) ≠ d k + 2)
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    {t1 t2 : ℝ} (heq : unitCurve v d t1 = unitCurve v d t2) :
    ∃ m : ℤ, t1 - t2 = (m : ℝ) * (L : ℝ) := by
  let k1 : ℤ := ⌊t1⌋
  let k2 : ℤ := ⌊t2⌋
  have h1lo : (k1 : ℝ) ≤ t1 := Int.floor_le t1
  have h1hi : t1 < (k1 : ℝ) + 1 := Int.lt_floor_add_one t1
  have h2lo : (k2 : ℝ) ≤ t2 := Int.floor_le t2
  have h2hi : t2 < (k2 : ℝ) + 1 := Int.lt_floor_add_one t2
  have hno : ∀ k, d k ≠ d (k - 1) + 2 := fun k => by
    have := hno_uturn (k - 1); rwa [show k - 1 + 1 = k by omega] at this
  -- Helper: a midpoint (t = k) has some coordinate at distance 1/2 from every integer.
  have hmid_not_box : ∀ (k k' : ℤ) (t' : ℝ), (k' : ℝ) < t' → t' < (k' : ℝ) + 1 →
      unitCurve v d (k : ℝ) ≠ unitCurve v d t' := by
    intro k k' t' hlo' hhi' hbad
    rw [unitCurve_near_int hv_succ k (by linarith) (by linarith),
        unitCurve_on_tile k' hlo'.le hhi'] at hbad
    have hbox := tileCurve_in_open_box v d k' (hno k') hlo' hhi'
    rw [← hbad] at hbox
    have hhalf : ∀ a b : ℤ, |(a : ℝ) - 1 / 2 - (b : ℝ)| ≥ 1 / 2 := by
      intro a b
      have hdiff : (a : ℝ) - (b : ℝ) = ((a - b : ℤ) : ℝ) := by push_cast; rfl
      rw [show (a : ℝ) - 1 / 2 - (b : ℝ) = ((a - b : ℤ) : ℝ) - 1 / 2 by linarith [hdiff]]
      by_cases hle : a - b ≤ 0
      · have hle' : ((a - b : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hge : (1 : ℤ) ≤ a - b := by omega
        have hge' : (1 : ℝ) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)]; linarith
    have hhalf' : ∀ a b : ℤ, |(a : ℝ) + 1 / 2 - (b : ℝ)| ≥ 1 / 2 := by
      intro a b
      have heq' : (a : ℝ) + 1 / 2 - (b : ℝ) = ((a + 1 : ℤ) : ℝ) - 1 / 2 - (b : ℝ) := by
        push_cast; ring
      rw [heq']; exact hhalf (a + 1) b
    generalize hdir : d (k - 1) = dir at hbox
    fin_cases dir
    · have h0 := hbox.1; simp [ptR, dirVecR, dirVec] at h0
      have : ((v k).1 : ℝ) + -(2⁻¹ : ℝ) - ((v k').1 : ℝ) = ((v k).1 : ℝ) - 1 / 2 - ((v k').1 : ℝ) := by ring
      rw [this] at h0; linarith [hhalf (v k).1 (v k').1]
    · have h1 := hbox.2; simp [ptR, dirVecR, dirVec] at h1
      have : ((v k).2 : ℝ) + -(2⁻¹ : ℝ) - ((v k').2 : ℝ) = ((v k).2 : ℝ) - 1 / 2 - ((v k').2 : ℝ) := by ring
      rw [this] at h1; linarith [hhalf (v k).2 (v k').2]
    · have h0 := hbox.1; simp [ptR, dirVecR, dirVec] at h0
      have : ((v k).1 : ℝ) + (2⁻¹ : ℝ) - ((v k').1 : ℝ) = ((v k).1 : ℝ) + 1 / 2 - ((v k').1 : ℝ) := by ring
      rw [this] at h0; linarith [hhalf' (v k).1 (v k').1]
    · have h1 := hbox.2; simp [ptR, dirVecR, dirVec] at h1
      have : ((v k).2 : ℝ) + (2⁻¹ : ℝ) - ((v k').2 : ℝ) = ((v k).2 : ℝ) + 1 / 2 - ((v k').2 : ℝ) := by ring
      rw [this] at h1; linarith [hhalf' (v k).2 (v k').2]
  by_cases ht1 : t1 = (k1 : ℝ)
  · by_cases ht2 : t2 = (k2 : ℝ)
    · rw [ht1, ht2] at heq
      rw [unitCurve_near_int hv_succ k1 (by linarith) (by linarith),
          unitCurve_near_int hv_succ k2 (by linarith) (by linarith)] at heq
      have hx := congrArg (fun p : ℝ² => p 0) heq
      have hy := congrArg (fun p : ℝ² => p 1) heq
      simp only [ptR, dirVecR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_sub] at hx hy
      have h2x : 2 * (v k1).1 - (dirVec (d (k1 - 1))).1 =
          2 * (v k2).1 - (dirVec (d (k2 - 1))).1 := by
        have : (2 * (v k1).1 - (dirVec (d (k1 - 1))).1 : ℝ) =
            (2 * (v k2).1 - (dirVec (d (k2 - 1))).1 : ℝ) := by linarith
        exact_mod_cast this
      have h2y : 2 * (v k1).2 - (dirVec (d (k1 - 1))).2 =
          2 * (v k2).2 - (dirVec (d (k2 - 1))).2 := by
        have : (2 * (v k1).2 - (dirVec (d (k1 - 1))).2 : ℝ) =
            (2 * (v k2).2 - (dirVec (d (k2 - 1))).2 : ℝ) := by linarith
        exact_mod_cast this
      have hvk_eq : v k1 = v k2 := by
        have h1b := hbdy (k1 - 1)
        have h2b := hbdy (k2 - 1)
        have h1s := hv_succ (k1 - 1); rw [show k1 - 1 + 1 = k1 by omega] at h1s
        have h2s := hv_succ (k2 - 1); rw [show k2 - 1 + 1 = k2 by omega] at h2s
        have h1p : v (k1 - 1) = subPt (v k1) (dirVec (d (k1 - 1))) := by
          have h1x := congrArg Prod.fst h1s; have h1y := congrArg Prod.snd h1s
          dsimp [addPt] at h1x h1y; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
        have h2p : v (k2 - 1) = subPt (v k2) (dirVec (d (k2 - 1))) := by
          have h2x' := congrArg Prod.fst h2s; have h2y' := congrArg Prod.snd h2s
          dsimp [addPt] at h2x' h2y'; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
        rw [h1p] at h1b; rw [h2p] at h2b
        generalize hd1 : d (k1 - 1) = a1 at h2x h2y h1b
        generalize hd2 : d (k2 - 1) = a2 at h2x h2y h2b
        fin_cases a1 <;> fin_cases a2 <;>
          simp only [dirVec, subPt, isBdyEdge, leftCell, rightCell, sub_zero, sub_neg_eq_add,
            add_sub_cancel_right] at h2x h2y h1b h2b
        -- 16 cases: 4 diagonal (equal), 8 orthogonal (parity), 4 opposite (cell contradiction)
        · exact Prod.ext (by omega) (by omega)
        · exfalso; omega
        · exfalso
          have hEq : ((v k1).1 - 1, (v k1).2) = ((v k2).1, (v k2).2) := Prod.ext (by omega) (by omega)
          exact h2b.2 (hEq ▸ h1b.1)
        · exfalso; omega
        · exfalso; omega
        · exact Prod.ext (by omega) (by omega)
        · exfalso; omega
        · exfalso
          have hEq : ((v k1).1 - 1, (v k1).2 - 1) = ((v k2).1 - 1, (v k2).2) := Prod.ext (by omega) (by omega)
          exact h2b.2 (hEq ▸ h1b.1)
        · exfalso
          have hEq : ((v k1).1, (v k1).2 - 1) = ((v k2).1 - 1, (v k2).2 - 1) := Prod.ext (by omega) (by omega)
          exact h2b.2 (hEq ▸ h1b.1)
        · exfalso; omega
        · exact Prod.ext (by omega) (by omega)
        · exfalso; omega
        · exfalso; omega
        · exfalso
          have hEq : ((v k1).1, (v k1).2) = ((v k2).1, (v k2).2 - 1) := Prod.ext (by omega) (by omega)
          exact h2b.2 (hEq ▸ h1b.1)
        · exfalso; omega
        · exact Prod.ext (by omega) (by omega)
      obtain ⟨m, hm⟩ := (hv_inj k1 k2).mp hvk_eq
      refine ⟨m, ?_⟩
      rw [ht1, ht2]
      have hm' : k1 - k2 = m * (L : ℤ) := by linarith
      exact_mod_cast hm'
    · exact absurd (ht1 ▸ heq) (hmid_not_box k1 k2 t2 (lt_of_le_of_ne h2lo (Ne.symm ht2)) h2hi)
  · by_cases ht2 : t2 = (k2 : ℝ)
    · exact absurd (ht2 ▸ heq.symm) (hmid_not_box k2 k1 t1 (lt_of_le_of_ne h1lo (Ne.symm ht1)) h1hi)
    · have h1lt : (k1 : ℝ) < t1 := lt_of_le_of_ne h1lo (Ne.symm ht1)
      have h2lt : (k2 : ℝ) < t2 := lt_of_le_of_ne h2lo (Ne.symm ht2)
      rw [unitCurve_on_tile k1 h1lo h1hi, unitCurve_on_tile k2 h2lo h2hi] at heq
      have hbox1 := tileCurve_in_open_box v d k1 (hno k1) h1lt h1hi
      have hbox2 := tileCurve_in_open_box v d k2 (hno k2) h2lt h2hi
      rw [heq] at hbox1
      have hvk_eq : v k1 = v k2 := by
        apply Prod.ext
        · have hx : |((v k1).1 : ℝ) - ((v k2).1 : ℝ)| < 1 := by
            have h1 := abs_sub_le ((v k1).1 : ℝ) ((tileCurve v d k2 t2) 0) ((v k2).1 : ℝ)
            have h2 : |((v k1).1 : ℝ) - (tileCurve v d k2 t2) 0| < 1 / 2 := by
              rw [abs_sub_comm]; exact hbox1.1
            linarith [hbox2.1]
          have : |((v k1).1 - (v k2).1 : ℤ)| < 1 := by exact_mod_cast hx
          have := abs_lt.mp this; omega
        · have hy : |((v k1).2 : ℝ) - ((v k2).2 : ℝ)| < 1 := by
            have h1 := abs_sub_le ((v k1).2 : ℝ) ((tileCurve v d k2 t2) 1) ((v k2).2 : ℝ)
            have h2 : |((v k1).2 : ℝ) - (tileCurve v d k2 t2) 1| < 1 / 2 := by
              rw [abs_sub_comm]; exact hbox1.2
            linarith [hbox2.2]
          have : |((v k1).2 - (v k2).2 : ℤ)| < 1 := by exact_mod_cast hy
          have := abs_lt.mp this; omega
      obtain ⟨m, hm⟩ := (hv_inj k1 k2).mp hvk_eq
      have hd_eq : d k1 = d k2 := by
        have hk1 : k1 = k2 + (L : ℤ) * m := by linarith
        rw [hk1]
        clear heq hbox1 hbox2 hvk_eq hm hk1
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => rw [show k2 + (L : ℤ) * ((n : ℤ) + 1) = (k2 + (L : ℤ) * n) + L by ring, hd_per, ih]
        | pred n ih =>
          rw [← hd_per (k2 + (L : ℤ) * (-(n : ℤ) - 1)),
              show k2 + (L : ℤ) * (-(n : ℤ) - 1) + (L : ℤ) = k2 + (L : ℤ) * (-(n : ℤ)) by ring, ih]
      have hd_prev_eq : d (k1 - 1) = d (k2 - 1) := by
        have hk1 : k1 - 1 = (k2 - 1) + (L : ℤ) * m := by linarith
        rw [hk1]
        clear heq hbox1 hbox2 hvk_eq hm hk1 hd_eq
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [show k2 - 1 + (L : ℤ) * ((n : ℤ) + 1) = (k2 - 1 + (L : ℤ) * n) + L by ring, hd_per, ih]
        | pred n ih =>
          rw [← hd_per (k2 - 1 + (L : ℤ) * (-(n : ℤ) - 1)),
              show k2 - 1 + (L : ℤ) * (-(n : ℤ) - 1) + (L : ℤ) = k2 - 1 + (L : ℤ) * (-(n : ℤ)) by ring, ih]
      have hs_eq : t1 - (k1 : ℝ) - 1 / 2 = t2 - (k2 : ℝ) - 1 / 2 := by
        dsimp only [tileCurve] at heq
        rw [hvk_eq, hd_eq, hd_prev_eq] at heq
        set u_in := dirVecR (d (k2 - 1))
        set u_out := dirVecR (d k2)
        have hsub : ((t1 - (k1 : ℝ) - 1 / 2) / 2) • (u_out + u_in) +
            (cornerF (t1 - (k1 : ℝ) - 1 / 2) / 2) • (u_out - u_in) =
            ((t2 - (k2 : ℝ) - 1 / 2) / 2) • (u_out + u_in) +
            (cornerF (t2 - (k2 : ℝ) - 1 / 2) / 2) • (u_out - u_in) := by
          have := congrArg (fun p => p - ptR (v k2)) heq
          simpa [add_assoc] using this
        have hcases : d k2 = d (k2 - 1) ∨ d k2 = d (k2 - 1) + 1 ∨ d k2 = d (k2 - 1) + 3 := by
          have hno2 := hno k2
          generalize ha : d (k2 - 1) = a at hno2 ⊢
          generalize hb : d k2 = b at hno2 ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        have hinn := congrArg (fun p => @inner ℝ ℝ² _ p (u_out + u_in)) hsub
        rcases hcases with hstr | hturn | hturn
        · have hu : u_out = u_in := congrArg dirVecR hstr
          rw [hu, sub_self, smul_zero, add_zero, smul_zero, add_zero] at hinn
          rw [inner_smul_left, inner_smul_left] at hinn
          have hpos : @inner ℝ ℝ² _ (u_in + u_in) (u_in + u_in) = 4 := by
            simp only [inner_add_left, inner_add_right, u_in, dirVecR_inner_self]; ring
          rw [hpos] at hinn
          simp only [RCLike.conj_to_real] at hinn
          linarith
        · have ht : d k2 = d (k2 - 1) + 1 ∨ d k2 = d (k2 - 1) + 3 := Or.inl hturn
          have hzero : @inner ℝ ℝ² _ (u_out - u_in) (u_out + u_in) = 0 := by
            rw [real_inner_comm]; exact turn_inner_sum_sub ht
          rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
              inner_smul_left, inner_smul_left, turn_inner_sum_self ht, hzero] at hinn
          simp only [RCLike.conj_to_real] at hinn
          linarith
        · have ht : d k2 = d (k2 - 1) + 1 ∨ d k2 = d (k2 - 1) + 3 := Or.inr hturn
          have hzero : @inner ℝ ℝ² _ (u_out - u_in) (u_out + u_in) = 0 := by
            rw [real_inner_comm]; exact turn_inner_sum_sub ht
          rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
              inner_smul_left, inner_smul_left, turn_inner_sum_self ht, hzero] at hinn
          simp only [RCLike.conj_to_real] at hinn
          linarith
      refine ⟨m, ?_⟩
      have hm' : k1 - k2 = m * (L : ℤ) := by linarith
      have hmR : (k1 : ℝ) - (k2 : ℝ) = (m : ℝ) * (L : ℝ) := by exact_mod_cast hm'
      linarith

/-- Circle parameterization induced by the `L`-periodic smooth curve `unitCurve v d`. -/
noncomputable def circleCurve (L : ℕ) (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (z : Circle) : ℝ² :=
  unitCurve v d ((L : ℝ) / (2 * Real.pi) * Complex.arg (z : ℂ))

lemma circleCurve_exp {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k) (θ : ℝ) :
    circleCurve L v d (Circle.exp θ) = unitCurve v d ((L : ℝ) / (2 * Real.pi) * θ) := by
  unfold circleCurve
  have hexp : Complex.exp ((Complex.arg ((Circle.exp θ : Circle) : ℂ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnorm : ‖((Circle.exp θ : Circle) : ℂ)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (Circle.exp θ).2
    have h := Complex.norm_mul_exp_arg_mul_I ((Circle.exp θ : Circle) : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul, Circle.coe_exp] at h
    exact h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : Complex.arg ((Circle.exp θ : Circle) : ℂ) = θ + (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg (fun z : ℂ => z.im) hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  rw [hreal]
  have harg : (L : ℝ) / (2 * Real.pi) * (θ + (m : ℝ) * (2 * Real.pi)) =
      (L : ℝ) / (2 * Real.pi) * θ + (m : ℝ) * (L : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]
  rw [harg, unitCurve_periodic_int hv_per hd_per]

/- #### Explicit `Circle` Angle Charts and Global Straightening Charts for `IsSmoothEmbedding` -/

/-- Explicit `C^∞` parameter chart on `Circle` around parameter `t₀` of radius `r < 1/2`
for period `L ≥ 4` (angle half-width `(2π/L)*r < π/4 < π/2`, so `arg = arctan (im/re)`!). -/
noncomputable def circleParamChart (L : ℕ) (hL : 4 ≤ L) (t₀ r : ℝ)
    (hr0 : 0 < r) (hr : r < 1 / 2) :
    OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) := by
  let scale : ℝ := 2 * Real.pi / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hscale_pos : 0 < scale := div_pos Real.two_pi_pos hLpos
  have hrad_lt : scale * r < Real.pi / 2 := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : scale ≤ Real.pi / 2 := by
      dsimp [scale]; rw [div_le_iff₀ hLpos]; nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  let z0 : Circle := Circle.exp (scale * t₀)
  let rot (z : Circle) : ℂ := (z : ℂ) * ((z0 : ℂ)⁻¹)
  have hrot_exp : ∀ t : ℝ, rot (Circle.exp (scale * t)) =
      Complex.exp (((scale * (t - t₀) : ℝ) : ℂ) * Complex.I) := by
    intro t
    dsimp [rot, z0]
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrot_norm : ∀ z : Circle, ‖rot z‖ = 1 := by
    intro z
    dsimp [rot]
    rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp z0.2]
    norm_num
  let src : Set Circle :=
    {z : Circle | 0 < (rot z).re ∧ |Real.arctan ((rot z).im / (rot z).re)| < scale * r}
  let tgt : Set (EuclideanSpace ℝ (Fin 1)) :=
    {u : EuclideanSpace ℝ (Fin 1) | |u 0 - t₀| < r}
  let toF (z : Circle) : EuclideanSpace ℝ (Fin 1) :=
    !₂[t₀ + Real.arctan ((rot z).im / (rot z).re) / scale]
  let invF (u : EuclideanSpace ℝ (Fin 1)) : Circle :=
    Circle.exp (scale * u 0)
  have hrot_re_pos_of_mem : ∀ u ∈ tgt, 0 < (rot (invF u)).re := by
    intro u hu
    dsimp [invF]
    rw [hrot_exp, Complex.exp_ofReal_mul_I_re]
    have hlt : |scale * (u 0 - t₀)| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hscale_pos]
      have : scale * |u 0 - t₀| < scale * r := mul_lt_mul_of_pos_left hu hscale_pos
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have harctan_of_exp : ∀ δ : ℝ, |δ| < Real.pi / 2 →
      Real.arctan ((Complex.exp ((δ : ℂ) * Complex.I)).im /
        (Complex.exp ((δ : ℂ) * Complex.I)).re) = δ := by
    intro δ hδ
    rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, ← Real.tan_eq_sin_div_cos]
    exact Real.arctan_tan (by linarith [(abs_lt.mp hδ).1]) (by linarith [(abs_lt.mp hδ).2])
  have hrot_cont : Continuous rot :=
    continuous_subtype_val.mul continuous_const
  refine
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun z hz => by
        show |toF z 0 - t₀| < r
        dsimp [toF]
        rw [add_sub_cancel_left, abs_div, abs_of_pos hscale_pos, div_lt_iff₀ hscale_pos]
        simpa [mul_comm] using hz.2
      map_target' := fun u hu => by
        have hlt : |scale * (u 0 - t₀)| < scale * r := by
          rw [abs_mul, abs_of_pos hscale_pos]; exact mul_lt_mul_of_pos_left hu hscale_pos
        refine ⟨hrot_re_pos_of_mem u hu, ?_⟩
        dsimp [invF]
        rw [hrot_exp, harctan_of_exp _ (lt_trans hlt hrad_lt)]
        exact hlt
      left_inv' := fun z hz => by
        -- Show invF (toF z) = z using cos/sin of arctan(im/re) and ‖rot z‖ = 1!
        set θ := Real.arctan ((rot z).im / (rot z).re)
        have hre_pos : 0 < (rot z).re := hz.1
        have hsq : (rot z).re ^ 2 + (rot z).im ^ 2 = 1 := by
          have := Complex.sq_norm (rot z)
          rw [hrot_norm z, one_pow, Complex.normSq_apply] at this
          nlinarith
        have hcos : Real.cos θ = (rot z).re := by
          rw [Real.cos_arctan]
          have h1 : 1 + ((rot z).im / (rot z).re) ^ 2 = (1 / (rot z).re) ^ 2 := by
            field_simp [hre_pos.ne']; linarith
          rw [h1, Real.sqrt_sq (by positivity), one_div_one_div]
        have hsin : Real.sin θ = (rot z).im := by
          rw [Real.sin_arctan]
          have h1 : 1 + ((rot z).im / (rot z).re) ^ 2 = (1 / (rot z).re) ^ 2 := by
            field_simp [hre_pos.ne']; linarith
          rw [h1, Real.sqrt_sq (by positivity)]
          field_simp [hre_pos.ne']
        have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = rot z := by
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re, hcos]
          · rw [Complex.exp_ofReal_mul_I_im, hsin]
        apply Subtype.ext
        change ((Circle.exp (scale * (t₀ + θ / scale)) : Circle) : ℂ) = (z : ℂ)
        have hmul : scale * (t₀ + θ / scale) = scale * t₀ + θ := by
          field_simp [hscale_pos.ne']
        rw [hmul, Circle.coe_exp]
        push_cast
        rw [add_mul, Complex.exp_add, hexp_eq]
        dsimp [rot, z0]
        rw [Complex.ofReal_mul, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
      right_inv' := fun u hu => by
        have hlt : |scale * (u 0 - t₀)| < scale * r := by
          rw [abs_mul, abs_of_pos hscale_pos]; exact mul_lt_mul_of_pos_left hu hscale_pos
        ext i; fin_cases i
        dsimp [toF, invF]
        rw [hrot_exp, harctan_of_exp _ (lt_trans hlt hrad_lt)]
        field_simp [hscale_pos.ne']
        ring
      open_source := by
        have hopen1 : IsOpen {z : Circle | 0 < (rot z).re} :=
          isOpen_lt continuous_const (Complex.continuous_re.comp hrot_cont)
        have hdiv_cont : ContinuousOn (fun z : Circle =>
            |Real.arctan ((rot z).im / (rot z).re)|) {z : Circle | 0 < (rot z).re} := by
          refine continuous_abs.comp_continuousOn (Real.continuous_arctan.comp_continuousOn ?_)
          exact (Complex.continuous_im.comp hrot_cont).continuousOn.div
            (Complex.continuous_re.comp hrot_cont).continuousOn (fun z hz => hz.ne')
        have hsrc_eq : src = {z : Circle | 0 < (rot z).re} ∩
            (fun z : Circle => |Real.arctan ((rot z).im / (rot z).re)|) ⁻¹' Iio (scale * r) := by
          ext z; simp [src]
        rw [hsrc_eq]
        exact hdiv_cont.isOpen_inter_preimage hopen1 isOpen_Iio
      open_target := by
        have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 1) => u 0) :=
          (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
        exact isOpen_lt (continuous_abs.comp (hcoord.sub continuous_const)) continuous_const
      continuousOn_toFun := by
        have hdiv : ContinuousOn (fun z : Circle =>
            t₀ + Real.arctan ((rot z).im / (rot z).re) / scale) src := by
          refine continuousOn_const.add ((Real.continuous_arctan.comp_continuousOn ?_).div_const _)
          exact (Complex.continuous_im.comp hrot_cont).continuousOn.div
            (Complex.continuous_re.comp hrot_cont).continuousOn (fun z hz => hz.1.ne')
        refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_continuousOn ?_
        rw [continuousOn_pi]
        intro i; fin_cases i
        simpa [toF] using hdiv
      continuousOn_invFun := by
        have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 1) => u 0) :=
          (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
        exact (Circle.exp.continuous.comp (continuous_const.mul hcoord)).continuousOn }

lemma circleParamChart_mem_maximalAtlas (L : ℕ) (hL : 4 ≤ L) (t₀ r : ℝ)
    (hr0 : 0 < r) (hr : r < 1 / 2) :
    circleParamChart L hL t₀ r hr0 hr ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  let φ := circleParamChart L hL t₀ r hr0 hr
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · let scale : ℝ := 2 * Real.pi / (L : ℝ)
    let z0 : Circle := Circle.exp (scale * t₀)
    let c : Circle → ℂ := (↑)
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      exact contMDiff_coe_sphere (E := ℂ) (n := 1)
    have hrot : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ) * ((z0 : ℂ)⁻¹)) :=
      (contDiff_id.mul contDiff_const).contMDiff.comp hcoe
    have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => ((z : ℂ) * ((z0 : ℂ)⁻¹)).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hrot
    have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => ((z : ℂ) * ((z0 : ℂ)⁻¹)).im) :=
      Complex.imCLM.contDiff.contMDiff.comp hrot
    have hdiv : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞
        (fun z : Circle => ((z : ℂ) * ((z0 : ℂ)⁻¹)).im /
          ((z : ℂ) * ((z0 : ℂ)⁻¹)).re) φ.source := by
      intro z hz
      have hpair : ContMDiffWithinAt (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun w : Circle => (((w : ℂ) * ((z0 : ℂ)⁻¹)).im,
            ((w : ℂ) * ((z0 : ℂ)⁻¹)).re)) φ.source z :=
        (him z).contMDiffWithinAt.prodMk_space (hre z).contMDiffWithinAt
      have hdiv_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 / p.2)
          (((z : ℂ) * ((z0 : ℂ)⁻¹)).im, ((z : ℂ) * ((z0 : ℂ)⁻¹)).re) :=
        contDiffAt_fst.div contDiffAt_snd hz.1.ne'
      exact hdiv_at.contMDiffAt.comp_contMDiffWithinAt z hpair
    have harctan : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞
        (fun z : Circle => t₀ + Real.arctan (((z : ℂ) * ((z0 : ℂ)⁻¹)).im /
          ((z : ℂ) * ((z0 : ℂ)⁻¹)).re) / scale) φ.source :=
      contMDiffOn_const.add ((Real.contDiff_arctan.contMDiff.comp_contMDiffOn hdiv).div_const _)
    let mk1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
    have hmk1_eq : ∀ s : ℝ, mk1 s = !₂[s] := fun s => by
      ext i; fin_cases i; simp [mk1]
    have hcomp : ContMDiffOn (𝓡 1) (𝓡 1) ∞
        (fun z : Circle => mk1 (t₀ + Real.arctan (((z : ℂ) * ((z0 : ℂ)⁻¹)).im /
          ((z : ℂ) * ((z0 : ℂ)⁻¹)).re) / scale)) φ.source :=
      mk1.contDiff.contMDiff.comp_contMDiffOn harctan
    refine hcomp.congr fun z _ => ?_
    exact (hmk1_eq _).symm
  · let scale : ℝ := 2 * Real.pi / (L : ℝ)
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hmul : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u : EuclideanSpace ℝ (Fin 1) => scale * proj0 u) :=
      (contDiff_const.mul proj0.contDiff).contMDiff
    exact (ContMDiff.comp contMDiff_circleExp hmul).contMDiffOn

lemma circleParamChart_mem_source (L : ℕ) (hL : 4 ≤ L) (t₀ r : ℝ)
    (hr0 : 0 < r) (hr : r < 1 / 2) {t : ℝ} (ht : |t - t₀| < r) :
    Circle.exp ((2 * Real.pi / (L : ℝ)) * t) ∈ (circleParamChart L hL t₀ r hr0 hr).source := by
  have hu : (!₂[t] : EuclideanSpace ℝ (Fin 1)) ∈ (circleParamChart L hL t₀ r hr0 hr).target := by
    show |(!₂[t] : EuclideanSpace ℝ (Fin 1)) 0 - t₀| < r
    simpa using ht
  exact (circleParamChart L hL t₀ r hr0 hr).map_target hu

/-- Global `C^∞` rigid-motion chart on `ℝ²` straightening `p₀ + (t - shift) • dirVecR dir` to `!₂[t, 0]`. -/
noncomputable def straightCodChart (p₀ : ℝ²) (dir : Dir) (shift : ℝ) :
    OpenPartialHomeomorph ℝ² ℝ² :=
  let u := dirVecR dir
  let v := rotLeft u
  { toFun := fun x => !₂[@inner ℝ ℝ² _ (x - p₀) u + shift, @inner ℝ ℝ² _ (x - p₀) v]
    invFun := fun y => p₀ + (y 0 - shift) • u + y 1 • v
    source := Set.univ
    target := Set.univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun x _ => by
      have h := eq_inner_dirVecR dir (x - p₀)
      dsimp [u, v]
      rw [add_sub_cancel_right]
      calc p₀ + (@inner ℝ ℝ² _ (x - p₀) (dirVecR dir)) • dirVecR dir +
            (@inner ℝ ℝ² _ (x - p₀) (rotLeft (dirVecR dir))) • rotLeft (dirVecR dir)
          = p₀ + ((@inner ℝ ℝ² _ (x - p₀) (dirVecR dir)) • dirVecR dir +
            (@inner ℝ ℝ² _ (x - p₀) (rotLeft (dirVecR dir))) • rotLeft (dirVecR dir)) := by
              rw [add_assoc]
        _ = p₀ + (x - p₀) := by rw [← h]
        _ = x := add_sub_cancel p₀ x
    right_inv' := fun y _ => by
      have hvu : @inner ℝ ℝ² _ v u = 0 := by rw [real_inner_comm]; exact dirVecR_inner_rotLeft dir
      ext i; fin_cases i
      · change @inner ℝ ℝ² _ (p₀ + (y 0 - shift) • u + y 1 • v - p₀) u + shift = y 0
        rw [add_assoc, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left,
            dirVecR_inner_self, hvu]
        simp
      · change @inner ℝ ℝ² _ (p₀ + (y 0 - shift) • u + y 1 • v - p₀) v = y 1
        rw [add_assoc, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left,
            dirVecR_inner_rotLeft, rotLeft_inner_self]
        simp
    open_source := isOpen_univ
    open_target := isOpen_univ
    continuousOn_toFun := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]
      intro i; fin_cases i
      · exact (((continuous_id.sub continuous_const).inner continuous_const).add continuous_const).continuousOn
      · exact ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
    continuousOn_invFun := by
      have h0 : Continuous (fun y : ℝ² => y 0) :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
      have h1 : Continuous (fun y : ℝ² => y 1) :=
        (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
      exact ((continuous_const.add ((h0.sub continuous_const).smul continuous_const)).add
        (h1.smul continuous_const)).continuousOn }

lemma straightCodChart_mem_maximalAtlas (p₀ : ℝ²) (dir : Dir) (shift : ℝ) :
    straightCodChart p₀ dir shift ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ² := by
  let u := dirVecR dir
  let v := rotLeft u
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have hmk : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) := by
      let mk2 : (ℝ × ℝ) →L[ℝ] ℝ² :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
      have heq : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) = mk2 := by
        ext p i; fin_cases i <;> simp [mk2]
      rw [heq]; exact mk2.contDiff
    have h1 : ContDiff ℝ ∞ (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) u + shift) :=
      ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).add contDiff_const
    have h2 : ContDiff ℝ ∞ (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) v) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    exact (hmk.comp (h1.prodMk h2)).contDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have h0 : ContDiff ℝ ∞ (fun y : ℝ² => y 0) :=
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
    have h1 : ContDiff ℝ ∞ (fun y : ℝ² => y 1) :=
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
    exact ((contDiff_const.add ((h0.sub contDiff_const).smul contDiff_const)).add
      (h1.smul contDiff_const)).contDiffOn

/-- Global `C^∞` shear chart on `ℝ²` straightening a 90-degree corner tile to `!₂[t, 0]`. -/
noncomputable def cornerCodChart (p₀ : ℝ²) {d_in d_out : Dir}
    (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) (shift : ℝ) :
    OpenPartialHomeomorph ℝ² ℝ² :=
  let u_sum := dirVecR d_out + dirVecR d_in
  let u_sub := dirVecR d_out - dirVecR d_in
  { toFun := fun x =>
      let s := @inner ℝ ℝ² _ (x - p₀) u_sum
      let r := @inner ℝ ℝ² _ (x - p₀) u_sub
      !₂[s + shift, r - cornerF s]
    invFun := fun y =>
      let s := y 0 - shift
      p₀ + (s / 2) • u_sum + ((y 1 + cornerF s) / 2) • u_sub
    source := Set.univ
    target := Set.univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun x _ => by
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_cancel_right, sub_add_cancel]
      have hd := turn_decomp hturn (x - p₀)
      dsimp [u_sum, u_sub]
      calc p₀ + (@inner ℝ ℝ² _ (x - p₀) (dirVecR d_out + dirVecR d_in) / 2) •
              (dirVecR d_out + dirVecR d_in) +
            (@inner ℝ ℝ² _ (x - p₀) (dirVecR d_out - dirVecR d_in) / 2) •
              (dirVecR d_out - dirVecR d_in)
          = p₀ + ((@inner ℝ ℝ² _ (x - p₀) (dirVecR d_out + dirVecR d_in) / 2) •
              (dirVecR d_out + dirVecR d_in) +
            (@inner ℝ ℝ² _ (x - p₀) (dirVecR d_out - dirVecR d_in) / 2) •
              (dirVecR d_out - dirVecR d_in)) := by rw [add_assoc]
        _ = p₀ + (x - p₀) := by rw [← hd]
        _ = x := add_sub_cancel p₀ x
    right_inv' := fun y _ => by
      have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by
        rw [real_inner_comm]; exact turn_inner_sum_sub hturn
      have hs : @inner ℝ ℝ² _ (p₀ + ((y 0 - shift) / 2) • u_sum +
          ((y 1 + cornerF (y 0 - shift)) / 2) • u_sub - p₀) u_sum = y 0 - shift := by
        rw [add_assoc, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_self hturn, hzero]
        simp only [RCLike.conj_to_real]; ring
      have hr : @inner ℝ ℝ² _ (p₀ + ((y 0 - shift) / 2) • u_sum +
          ((y 1 + cornerF (y 0 - shift)) / 2) • u_sub - p₀) u_sub =
          y 1 + cornerF (y 0 - shift) := by
        rw [add_assoc, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_sub hturn, turn_inner_sub_self hturn]
        simp only [RCLike.conj_to_real]; ring
      ext i; fin_cases i
      · change @inner ℝ ℝ² _ (p₀ + ((y 0 - shift) / 2) • u_sum +
          ((y 1 + cornerF (y 0 - shift)) / 2) • u_sub - p₀) u_sum + shift = y 0
        rw [hs]; ring
      · change @inner ℝ ℝ² _ (p₀ + ((y 0 - shift) / 2) • u_sum +
          ((y 1 + cornerF (y 0 - shift)) / 2) • u_sub - p₀) u_sub -
          cornerF (@inner ℝ ℝ² _ (p₀ + ((y 0 - shift) / 2) • u_sum +
          ((y 1 + cornerF (y 0 - shift)) / 2) • u_sub - p₀) u_sum) = y 1
        rw [hs, hr]; ring
    open_source := isOpen_univ
    open_target := isOpen_univ
    continuousOn_toFun := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]
      have hs : Continuous (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) u_sum) :=
        (continuous_id.sub continuous_const).inner continuous_const
      have hr : Continuous (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) u_sub) :=
        (continuous_id.sub continuous_const).inner continuous_const
      intro i; fin_cases i
      · exact (hs.add continuous_const).continuousOn
      · exact (hr.sub (cornerF_continuous.comp hs)).continuousOn
    continuousOn_invFun := by
      have h0 : Continuous (fun y : ℝ² => y 0) :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
      have h1 : Continuous (fun y : ℝ² => y 1) :=
        (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
      have hs : Continuous (fun y : ℝ² => y 0 - shift) := h0.sub continuous_const
      exact ((continuous_const.add ((hs.div_const 2).smul continuous_const)).add
        (((h1.add (cornerF_continuous.comp hs)).div_const 2).smul continuous_const)).continuousOn }

lemma cornerCodChart_mem_maximalAtlas (p₀ : ℝ²) {d_in d_out : Dir}
    (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3) (shift : ℝ) :
    cornerCodChart p₀ hturn shift ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ² := by
  let u_sum := dirVecR d_out + dirVecR d_in
  let u_sub := dirVecR d_out - dirVecR d_in
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have hmk : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) := by
      let mk2 : (ℝ × ℝ) →L[ℝ] ℝ² :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
      have heq : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) = mk2 := by
        ext p i; fin_cases i <;> simp [mk2]
      rw [heq]; exact mk2.contDiff
    have hs : ContDiff ℝ ∞ (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) u_sum) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    have hr : ContDiff ℝ ∞ (fun x : ℝ² => @inner ℝ ℝ² _ (x - p₀) u_sub) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    exact (hmk.comp ((hs.add contDiff_const).prodMk (hr.sub (cornerF_contDiff.comp hs)))).contDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have h0 : ContDiff ℝ ∞ (fun y : ℝ² => y 0) :=
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
    have h1 : ContDiff ℝ ∞ (fun y : ℝ² => y 1) :=
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
    have hs : ContDiff ℝ ∞ (fun y : ℝ² => y 0 - shift) := h0.sub contDiff_const
    exact ((contDiff_const.add ((hs.div_const 2).smul contDiff_const)).add
      (((h1.add (cornerF_contDiff.comp hs)).div_const 2).smul contDiff_const)).contDiffOn

/-- Continuous linear equivalence `(ℝ¹ × ℝ¹) ≃L[ℝ] ℝ²` used as the immersion complement isomorphism. -/
noncomputable def r1ProdR1EquivR2 :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.2 0]
      invFun := fun x => (!₂[x 0], !₂[x 1])
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> (ext i; fin_cases i; simp)
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The smoothed boundary curve `circleCurve L v d : Circle → ℝ²` is a `C^∞` smooth embedding! -/
theorem circleCurve_isSmoothEmbedding {S : Set (ℤ × ℤ)} {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hL : 4 ≤ L)
    (hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hno_uturn : ∀ k, d (k + 1) ≠ d k + 2)
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (circleCurve L v d) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hno : ∀ k, d k ≠ d (k - 1) + 2 := fun k => by
    have := hno_uturn (k - 1); rwa [show k - 1 + 1 = k by omega] at this
  -- 1. Prove IsImmersionOfComplement (ℝ¹) (𝓡 1) (𝓡 2) ∞ (circleCurve L v d) at every z : Circle!
  have himm_comp : IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 1) (𝓡 2) ∞
      (circleCurve L v d) := by
    intro z
    -- Express z = Circle.exp ((2π / L) * t) for some t : ℝ.
    let θ : ℝ := Complex.arg (z : ℂ)
    have hz_eq : z = Circle.exp θ := by
      apply Subtype.ext; rw [Circle.coe_exp]
      have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    let t : ℝ := (L : ℝ) / (2 * Real.pi) * θ
    have hθ_eq : (2 * Real.pi / (L : ℝ)) * t = θ := by
      dsimp [t]; field_simp [Real.two_pi_pos.ne', hLpos.ne']
    have hz_t : z = Circle.exp ((2 * Real.pi / (L : ℝ)) * t) := by rw [hθ_eq]; exact hz_eq
    let k : ℤ := ⌊t⌋
    have hlo : (k : ℝ) ≤ t := Int.floor_le t
    have hhi : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    -- Split into 3 overlapping open intervals covering [k, k+1): near k, near k+1, or interior!
    by_cases h1 : t < (k : ℝ) + 1 / 4
    · -- Near midpoint k: use circleParamChart centered at k with radius 1/4 + straightCodChart!
      let dom := circleParamChart L hL (k : ℝ) (1 / 4) (by norm_num) (by norm_num)
      let cod := straightCodChart (ptR (v k)) (d (k - 1)) ((k : ℝ) + 1 / 2)
      refine IsImmersionAtOfComplement.mk_of_charts r1ProdR1EquivR2 dom cod
        (hz_t ▸ circleParamChart_mem_source L hL (k : ℝ) (1 / 4) (by norm_num) (by norm_num)
          (by rw [abs_lt]; constructor <;> linarith))
        trivial
        (circleParamChart_mem_maximalAtlas L hL (k : ℝ) (1 / 4) (by norm_num) (by norm_num))
        (straightCodChart_mem_maximalAtlas (ptR (v k)) (d (k - 1)) ((k : ℝ) + 1 / 2))
        (fun _ _ => trivial) ?_
      intro u hu
      have hu_abs : |u 0 - (k : ℝ)| < 1 / 4 := by simpa [dom, circleParamChart] using hu
      have harg_eq : (L : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (L : ℝ)) * u 0) = u 0 := by
        field_simp [Real.two_pi_pos.ne', hLpos.ne']
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq]
      change cod (circleCurve L v d (Circle.exp ((2 * Real.pi / (L : ℝ)) * u 0))) =
        r1ProdR1EquivR2 (u, 0)
      rw [circleCurve_exp hv_per hd_per, harg_eq,
          unitCurve_near_int hv_succ k (by linarith [(abs_lt.mp hu_abs).1])
            (by linarith [(abs_lt.mp hu_abs).2])]
      ext i; fin_cases i
      · change @inner ℝ ℝ² _ (ptR (v k) + (u 0 - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) - ptR (v k))
            (dirVecR (d (k - 1))) + ((k : ℝ) + 1 / 2) = u 0
        rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_self]
        simp
      · change @inner ℝ ℝ² _ (ptR (v k) + (u 0 - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) - ptR (v k))
            (rotLeft (dirVecR (d (k - 1)))) = 0
        rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_rotLeft]
        simp
    · by_cases h2 : (k : ℝ) + 3 / 4 < t
      · -- Near midpoint k + 1: use circleParamChart centered at k + 1 with radius 1/4!
        let dom := circleParamChart L hL ((k + 1 : ℤ) : ℝ) (1 / 4) (by norm_num) (by norm_num)
        let cod := straightCodChart (ptR (v (k + 1))) (d k) (((k + 1 : ℤ) : ℝ) + 1 / 2)
        have hd_k : d ((k + 1) - 1) = d k := by rw [show k + 1 - 1 = k by omega]
        refine IsImmersionAtOfComplement.mk_of_charts r1ProdR1EquivR2 dom cod
          (hz_t ▸ circleParamChart_mem_source L hL ((k + 1 : ℤ) : ℝ) (1 / 4) (by norm_num) (by norm_num)
            (by push_cast; rw [abs_lt]; constructor <;> linarith))
          trivial
          (circleParamChart_mem_maximalAtlas L hL ((k + 1 : ℤ) : ℝ) (1 / 4) (by norm_num) (by norm_num))
          (straightCodChart_mem_maximalAtlas (ptR (v (k + 1))) (d k) (((k + 1 : ℤ) : ℝ) + 1 / 2))
          (fun _ _ => trivial) ?_
        intro u hu
        have hu_abs : |u 0 - ((k + 1 : ℤ) : ℝ)| < 1 / 4 := by simpa [dom, circleParamChart] using hu
        have harg_eq : (L : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (L : ℝ)) * u 0) = u 0 := by
          field_simp [Real.two_pi_pos.ne', hLpos.ne']
        simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, id_eq]
        change cod (circleCurve L v d (Circle.exp ((2 * Real.pi / (L : ℝ)) * u 0))) =
          r1ProdR1EquivR2 (u, 0)
        rw [circleCurve_exp hv_per hd_per, harg_eq,
            unitCurve_near_int hv_succ (k + 1) (by linarith [(abs_lt.mp hu_abs).1])
              (by linarith [(abs_lt.mp hu_abs).2]), hd_k]
        ext i; fin_cases i
        · change @inner ℝ ℝ² _ (ptR (v (k + 1)) + (u 0 - ((k + 1 : ℤ) : ℝ) - 1 / 2) • dirVecR (d k) -
              ptR (v (k + 1))) (dirVecR (d k)) + (((k + 1 : ℤ) : ℝ) + 1 / 2) = u 0
          rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_self]
          simp
        · change @inner ℝ ℝ² _ (ptR (v (k + 1)) + (u 0 - ((k + 1 : ℤ) : ℝ) - 1 / 2) • dirVecR (d k) -
              ptR (v (k + 1))) (rotLeft (dirVecR (d k))) = 0
          rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_rotLeft]
          simp
      · -- Tile interior: k + 1/4 ≤ t ≤ k + 3/4 -> radius 1/8 stays strictly inside (k, k + 1)!
        push Not at h1 h2
        let dom := circleParamChart L hL t (1 / 8) (by norm_num) (by norm_num)
        have hcases : d k = d (k - 1) ∨ d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := by
          have hnok := hno k
          generalize ha : d (k - 1) = a at hnok ⊢
          generalize hb : d k = b at hnok ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        rcases hcases with hstr | hturn | hturn
        · let cod := straightCodChart (ptR (v k)) (d (k - 1)) ((k : ℝ) + 1 / 2)
          refine IsImmersionAtOfComplement.mk_of_charts r1ProdR1EquivR2 dom cod
            (hz_t ▸ circleParamChart_mem_source L hL t (1 / 8) (by norm_num) (by norm_num)
              (by simp))
            trivial
            (circleParamChart_mem_maximalAtlas L hL t (1 / 8) (by norm_num) (by norm_num))
            (straightCodChart_mem_maximalAtlas (ptR (v k)) (d (k - 1)) ((k : ℝ) + 1 / 2))
            (fun _ _ => trivial) ?_
          intro u hu
          have hu_abs : |u 0 - t| < 1 / 8 := by simpa [dom, circleParamChart] using hu
          have harg_eq : (L : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (L : ℝ)) * u 0) = u 0 := by
            field_simp [Real.two_pi_pos.ne', hLpos.ne']
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, id_eq]
          change cod (circleCurve L v d (Circle.exp ((2 * Real.pi / (L : ℝ)) * u 0))) =
            r1ProdR1EquivR2 (u, 0)
          rw [circleCurve_exp hv_per hd_per, harg_eq,
              unitCurve_on_tile k (by linarith [(abs_lt.mp hu_abs).1])
                (by linarith [(abs_lt.mp hu_abs).2]),
              tileCurve_straight v d k (u 0) hstr]
          ext i; fin_cases i
          · change @inner ℝ ℝ² _ (ptR (v k) + (u 0 - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) -
                ptR (v k)) (dirVecR (d (k - 1))) + ((k : ℝ) + 1 / 2) = u 0
            rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_self]
            simp
          · change @inner ℝ ℝ² _ (ptR (v k) + (u 0 - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1)) -
                ptR (v k)) (rotLeft (dirVecR (d (k - 1)))) = 0
            rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_rotLeft]
            simp
        · have ht : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := Or.inl hturn
          let cod := cornerCodChart (ptR (v k)) ht ((k : ℝ) + 1 / 2)
          refine IsImmersionAtOfComplement.mk_of_charts r1ProdR1EquivR2 dom cod
            (hz_t ▸ circleParamChart_mem_source L hL t (1 / 8) (by norm_num) (by norm_num)
              (by simp))
            trivial
            (circleParamChart_mem_maximalAtlas L hL t (1 / 8) (by norm_num) (by norm_num))
            (cornerCodChart_mem_maximalAtlas (ptR (v k)) ht ((k : ℝ) + 1 / 2))
            (fun _ _ => trivial) ?_
          intro u hu
          have hu_abs : |u 0 - t| < 1 / 8 := by simpa [dom, circleParamChart] using hu
          have harg_eq : (L : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (L : ℝ)) * u 0) = u 0 := by
            field_simp [Real.two_pi_pos.ne', hLpos.ne']
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, id_eq]
          change cod (circleCurve L v d (Circle.exp ((2 * Real.pi / (L : ℝ)) * u 0))) =
            r1ProdR1EquivR2 (u, 0)
          rw [circleCurve_exp hv_per hd_per, harg_eq,
              unitCurve_on_tile k (by linarith [(abs_lt.mp hu_abs).1])
                (by linarith [(abs_lt.mp hu_abs).2])]
          set s := u 0 - (k : ℝ) - 1 / 2
          set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
          set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
          have hdiff : tileCurve v d k (u 0) - ptR (v k) =
              (s / 2) • u_sum + (cornerF s / 2) • u_sub := by
            dsimp [tileCurve, s, u_sum, u_sub]; rw [add_assoc, add_sub_cancel_left]
          have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by
            rw [real_inner_comm]; exact turn_inner_sum_sub ht
          have hs_in : @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum = s := by
            rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
                turn_inner_sum_self ht, hzero]
            simp only [RCLike.conj_to_real]; ring
          have hr_in : @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sub = cornerF s := by
            rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
                turn_inner_sum_sub ht, turn_inner_sub_self ht]
            simp only [RCLike.conj_to_real]; ring
          ext i; fin_cases i
          · dsimp [cod, cornerCodChart, r1ProdR1EquivR2]
            change @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum + ((k : ℝ) + 1 / 2) = u 0
            rw [hs_in]; dsimp [s]; ring
          · dsimp [cod, cornerCodChart, r1ProdR1EquivR2]
            change @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sub -
              cornerF (@inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum) = 0
            rw [hs_in, hr_in, sub_self]
        · have ht : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := Or.inr hturn
          let cod := cornerCodChart (ptR (v k)) ht ((k : ℝ) + 1 / 2)
          refine IsImmersionAtOfComplement.mk_of_charts r1ProdR1EquivR2 dom cod
            (hz_t ▸ circleParamChart_mem_source L hL t (1 / 8) (by norm_num) (by norm_num)
              (by simp))
            trivial
            (circleParamChart_mem_maximalAtlas L hL t (1 / 8) (by norm_num) (by norm_num))
            (cornerCodChart_mem_maximalAtlas (ptR (v k)) ht ((k : ℝ) + 1 / 2))
            (fun _ _ => trivial) ?_
          intro u hu
          have hu_abs : |u 0 - t| < 1 / 8 := by simpa [dom, circleParamChart] using hu
          have harg_eq : (L : ℝ) / (2 * Real.pi) * ((2 * Real.pi / (L : ℝ)) * u 0) = u 0 := by
            field_simp [Real.two_pi_pos.ne', hLpos.ne']
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, id_eq]
          change cod (circleCurve L v d (Circle.exp ((2 * Real.pi / (L : ℝ)) * u 0))) =
            r1ProdR1EquivR2 (u, 0)
          rw [circleCurve_exp hv_per hd_per, harg_eq,
              unitCurve_on_tile k (by linarith [(abs_lt.mp hu_abs).1])
                (by linarith [(abs_lt.mp hu_abs).2])]
          set s := u 0 - (k : ℝ) - 1 / 2
          set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
          set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
          have hdiff : tileCurve v d k (u 0) - ptR (v k) =
              (s / 2) • u_sum + (cornerF s / 2) • u_sub := by
            dsimp [tileCurve, s, u_sum, u_sub]; rw [add_assoc, add_sub_cancel_left]
          have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by
            rw [real_inner_comm]; exact turn_inner_sum_sub ht
          have hs_in : @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum = s := by
            rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
                turn_inner_sum_self ht, hzero]
            simp only [RCLike.conj_to_real]; ring
          have hr_in : @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sub = cornerF s := by
            rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
                turn_inner_sum_sub ht, turn_inner_sub_self ht]
            simp only [RCLike.conj_to_real]; ring
          ext i; fin_cases i
          · dsimp [cod, cornerCodChart, r1ProdR1EquivR2]
            change @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum + ((k : ℝ) + 1 / 2) = u 0
            rw [hs_in]; dsimp [s]; ring
          · dsimp [cod, cornerCodChart, r1ProdR1EquivR2]
            change @inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sub -
              cornerF (@inner ℝ ℝ² _ (tileCurve v d k (u 0) - ptR (v k)) u_sum) = 0
            rw [hs_in, hr_in, sub_self]
  have himm : IsImmersion (𝓡 1) (𝓡 2) ∞ (circleCurve L v d) :=
    ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, himm_comp⟩
  have hcont : Continuous (circleCurve L v d) :=
    continuous_iff_continuousAt.mpr fun z => (himm_comp z).continuousAt
  have hinj : Function.Injective (circleCurve L v d) := by
    intro z1 z2 heq
    have hz1 : z1 = Circle.exp (Complex.arg (z1 : ℂ)) := by
      apply Subtype.ext; rw [Circle.coe_exp]
      have hnorm : ‖(z1 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z1.2
      have h := Complex.norm_mul_exp_arg_mul_I (z1 : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at h; exact h.symm
    have hz2 : z2 = Circle.exp (Complex.arg (z2 : ℂ)) := by
      apply Subtype.ext; rw [Circle.coe_exp]
      have hnorm : ‖(z2 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z2.2
      have h := Complex.norm_mul_exp_arg_mul_I (z2 : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at h; exact h.symm
    obtain ⟨m, hm⟩ := unitCurve_inj_mod hv_per hd_per hv_succ hbdy hno_uturn hv_inj heq
    have hθ_diff : Complex.arg (z1 : ℂ) - Complex.arg (z2 : ℂ) = (m : ℝ) * (2 * Real.pi) := by
      have hmul : (L : ℝ) / (2 * Real.pi) * (Complex.arg (z1 : ℂ) - Complex.arg (z2 : ℂ)) =
          (m : ℝ) * (L : ℝ) := by linarith
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [h2pi, hLpos.ne'] at hmul ⊢
      linarith
    rw [hz1, hz2]
    have : Complex.arg (z1 : ℂ) = Complex.arg (z2 : ℂ) + (m : ℝ) * (2 * Real.pi) := by linarith
    rw [this]
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add]
    have h1 : Complex.exp ((m : ℂ) * (2 * Real.pi) * Complex.I) = 1 := by
      rw [show (m : ℂ) * (2 * Real.pi) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1, mul_one]
  refine ⟨himm, ⟨⟨?_⟩, hinj⟩⟩
  refine TopologicalSpace.ext_isClosed fun s => ?_
  rw [isClosed_induced_iff]
  exact ⟨fun hs => ⟨circleCurve L v d '' s, hcont.isClosedMap s hs, hinj.preimage_image s⟩,
    fun ⟨t, ht, hpre⟩ => hpre ▸ ht.preimage hcont⟩

/- ### Part 3: Explicit Unit-Grid Smooth Domain `V₀` and Local Geometry -/

/-- Fast explicit formula for `inner (x - !₂[a, b]) !₂[c, d]` without unfolding `x 0` / `x 1` to `vecHead`. -/
lemma inner_sub_vec2 (x : ℝ²) (a b c d : ℝ) :
    @inner ℝ ℝ² _ (x - !₂[a, b]) !₂[c, d] = (x 0 - a) * c + (x 1 - b) * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_trivial]
  ring

lemma inner_sub_ptR (x : ℝ²) (w : ℤ × ℤ) (c d : ℝ) :
    @inner ℝ ℝ² _ (x - ptR w) !₂[c, d] = (x 0 - (w.1 : ℝ)) * c + (x 1 - (w.2 : ℝ)) * d :=
  inner_sub_vec2 x (w.1 : ℝ) (w.2 : ℝ) c d

/-- Closed unit square `[a, a+1] × [b, b+1]` in `ℝ²`. -/
def closedCell (c : ℤ × ℤ) : Set ℝ² :=
  {x : ℝ² | (c.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (c.2 : ℝ) + 1}

/-- Center `(a + 1/2, b + 1/2)` of unit cell `(a, b)`. -/
noncomputable def cellCenter (c : ℤ × ℤ) : ℝ² := !₂[(c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2]

/-- Sharp interior of the union of closed cells in `S`: every closed cell containing `x` lies in `S`. -/
def inSharpInt (S : Set (ℤ × ℤ)) (x : ℝ²) : Prop :=
  ∀ c : ℤ × ℤ, x ∈ closedCell c → c ∈ S

/-- Open square box of half-width `ρ` centered at integer vertex `w`. -/
def inCornerBox (w : ℤ × ℤ) (ρ : ℝ) (x : ℝ²) : Prop :=
  |x 0 - (w.1 : ℝ)| < ρ ∧ |x 1 - (w.2 : ℝ)| < ρ

lemma inCornerBox_mono {w : ℤ × ℤ} {ρ1 ρ2 : ℝ} {x : ℝ²} (hle : ρ1 ≤ ρ2)
    (h : inCornerBox w ρ1 x) : inCornerBox w ρ2 x :=
  ⟨lt_of_lt_of_le h.1 hle, lt_of_lt_of_le h.2 hle⟩

lemma isOpen_inCornerBox (w : ℤ × ℤ) (ρ : ℝ) : IsOpen {x : ℝ² | inCornerBox w ρ x} := by
  have h0 : Continuous (fun x : ℝ² => x 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have h1 : Continuous (fun x : ℝ² => x 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact (isOpen_lt (continuous_abs.comp (h0.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (h1.sub continuous_const)) continuous_const)

/-- For any real `r`, points sufficiently close to `r` lie only in unit intervals `[a, a+1]` containing `r`. -/
lemma exists_eps_unit_interval (r : ℝ) :
    ∃ ε > 0, ∀ r' : ℝ, |r' - r| < ε → ∀ a : ℤ,
      (a : ℝ) ≤ r' → r' ≤ (a : ℝ) + 1 → (a : ℝ) ≤ r ∧ r ≤ (a : ℝ) + 1 := by
  let n : ℤ := ⌊r⌋
  have hlo : (n : ℝ) ≤ r := Int.floor_le r
  have hhi : r < (n : ℝ) + 1 := Int.lt_floor_add_one r
  by_cases heq : r = (n : ℝ)
  · refine ⟨1 / 2, by norm_num, fun r' hr' a h1 h2 => ?_⟩
    rw [heq] at hr' ⊢
    have hlo' : (n : ℝ) - 1 / 2 < r' := by linarith [(abs_lt.mp hr').1]
    have hhi' : r' < (n : ℝ) + 1 / 2 := by linarith [(abs_lt.mp hr').2]
    have ha_le : a ≤ n := by
      have : (a : ℝ) < (n : ℝ) + 1 := by linarith
      have : a < n + 1 := by exact_mod_cast this
      omega
    have ha_ge : n - 1 ≤ a := by
      have : ((n - 1 : ℤ) : ℝ) < (a : ℝ) + 1 := by push_cast; linarith
      have : n - 1 < a + 1 := by exact_mod_cast this
      omega
    have hna : (n : ℝ) ≤ (a : ℝ) + 1 := by
      have : n ≤ a + 1 := by omega
      exact_mod_cast this
    exact ⟨by exact_mod_cast ha_le, hna⟩
  · have hlt : (n : ℝ) < r := lt_of_le_of_ne hlo (Ne.symm heq)
    refine ⟨min (r - (n : ℝ)) ((n : ℝ) + 1 - r), lt_min (by linarith) (by linarith),
      fun r' hr' a h1 h2 => ?_⟩
    have hr'1 : (n : ℝ) < r' := by
      have := (abs_lt.mp hr').1
      have := min_le_left (r - (n : ℝ)) ((n : ℝ) + 1 - r)
      linarith
    have hr'2 : r' < (n : ℝ) + 1 := by
      have := (abs_lt.mp hr').2
      have := min_le_right (r - (n : ℝ)) ((n : ℝ) + 1 - r)
      linarith
    have han : a = n := by
      have hlt1 : a < n + 1 := by exact_mod_cast (show (a : ℝ) < (n : ℝ) + 1 by linarith)
      have hlt2 : n < a + 1 := by exact_mod_cast (show (n : ℝ) < (a : ℝ) + 1 by linarith)
      omega
    rw [han]
    exact ⟨hlo, hhi.le⟩

lemma isOpen_inSharpInt (S : Set (ℤ × ℤ)) : IsOpen {x : ℝ² | inSharpInt S x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨ε0, hε0, h0⟩ := exists_eps_unit_interval (x 0)
  obtain ⟨ε1, hε1, h1⟩ := exists_eps_unit_interval (x 1)
  refine ⟨min ε0 ε1, lt_min hε0 hε1, fun y hy c hc => ?_⟩
  have hdist0 : |y 0 - x 0| < ε0 := by
    have hle : |y 0 - x 0| ≤ dist y x := by
      have := PiLp.norm_apply_le (y - x) 0
      simpa [dist_eq_norm, Real.norm_eq_abs] using this
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
  have hdist1 : |y 1 - x 1| < ε1 := by
    have hle : |y 1 - x 1| ≤ dist y x := by
      have := PiLp.norm_apply_le (y - x) 1
      simpa [dist_eq_norm, Real.norm_eq_abs] using this
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
  have hx0 := h0 (y 0) hdist0 c.1 hc.1 hc.2.1
  have hx1 := h1 (y 1) hdist1 c.2 hc.2.2.1 hc.2.2.2
  exact hx c ⟨hx0.1, hx0.2, hx1.1, hx1.2⟩

/-- In the open box `inCornerBox w (1/2)` around vertex `w`, any closed cell containing `x`
must be one of the 4 cells around `w`, determined by the signs of `x - w`. -/
lemma closedCell_in_cornerBox {w c : ℤ × ℤ} {x : ℝ²}
    (hbox : inCornerBox w (1 / 2) x) (hc : x ∈ closedCell c) :
    (c.1 = w.1 - 1 ∧ x 0 ≤ (w.1 : ℝ) ∨ c.1 = w.1 ∧ (w.1 : ℝ) ≤ x 0) ∧
    (c.2 = w.2 - 1 ∧ x 1 ≤ (w.2 : ℝ) ∨ c.2 = w.2 ∧ (w.2 : ℝ) ≤ x 1) := by
  have h1d : ∀ (r : ℝ) (u a : ℤ), |r - (u : ℝ)| < 1 / 2 → (a : ℝ) ≤ r → r ≤ (a : ℝ) + 1 →
      (a = u - 1 ∧ r ≤ (u : ℝ)) ∨ (a = u ∧ (u : ℝ) ≤ r) := by
    intro r u a habs hlo hhi
    have hr1 : (u : ℝ) - 1 / 2 < r := by linarith [(abs_lt.mp habs).1]
    have hr2 : r < (u : ℝ) + 1 / 2 := by linarith [(abs_lt.mp habs).2]
    have ha_le : a ≤ u := by
      have : (a : ℝ) < (u : ℝ) + 1 := by linarith
      have : a < u + 1 := by exact_mod_cast this
      omega
    have ha_ge : u - 1 ≤ a := by
      have : ((u - 1 : ℤ) : ℝ) < (a : ℝ) + 1 := by push_cast; linarith
      have : u - 1 < a + 1 := by exact_mod_cast this
      omega
    have hcases : a = u - 1 ∨ a = u := by omega
    rcases hcases with rfl | rfl
    · left; refine ⟨rfl, ?_⟩; push_cast at hhi; linarith
    · right; exact ⟨rfl, hlo⟩
  exact ⟨h1d (x 0) w.1 c.1 hbox.1 hc.1 hc.2.1, h1d (x 1) w.2 c.2 hbox.2 hc.2.2.1 hc.2.2.2⟩

/-- Boolean characterization of the 4 cells around a vertex `(v k)` of a pinch-free boundary cycle. -/
lemma corner_cells_of_turn {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k)) (k : ℤ) :
    let w := v k
    let c00 := (w.1 - 1, w.2 - 1) ∈ S
    let c10 := (w.1, w.2 - 1) ∈ S
    let c01 := (w.1 - 1, w.2) ∈ S
    let c11 := (w.1, w.2) ∈ S
    (d k = d (k - 1) →
      (d (k - 1) = 0 → c01 ∧ c11 ∧ ¬ c00 ∧ ¬ c10) ∧
      (d (k - 1) = 1 → c00 ∧ c01 ∧ ¬ c10 ∧ ¬ c11) ∧
      (d (k - 1) = 2 → c00 ∧ c10 ∧ ¬ c01 ∧ ¬ c11) ∧
      (d (k - 1) = 3 → c10 ∧ c11 ∧ ¬ c00 ∧ ¬ c01)) ∧
    (d k = d (k - 1) + 1 →
      (d (k - 1) = 0 → c01 ∧ ¬ c00 ∧ ¬ c10 ∧ ¬ c11) ∧
      (d (k - 1) = 1 → c00 ∧ ¬ c10 ∧ ¬ c01 ∧ ¬ c11) ∧
      (d (k - 1) = 2 → c10 ∧ ¬ c00 ∧ ¬ c01 ∧ ¬ c11) ∧
      (d (k - 1) = 3 → c11 ∧ ¬ c00 ∧ ¬ c10 ∧ ¬ c01)) ∧
    (d k = d (k - 1) + 3 →
      (d (k - 1) = 0 → ¬ c00 ∧ c10 ∧ c01 ∧ c11) ∧
      (d (k - 1) = 1 → ¬ c10 ∧ c00 ∧ c01 ∧ c11) ∧
      (d (k - 1) = 2 → ¬ c11 ∧ c00 ∧ c10 ∧ c01) ∧
      (d (k - 1) = 3 → ¬ c01 ∧ c00 ∧ c10 ∧ c11)) := by
  have hout := hbdy k
  have hin := hbdy (k - 1)
  have hprev : v (k - 1) = subPt (v k) (dirVec (d (k - 1))) := by
    have hs := hv_succ (k - 1); rw [show k - 1 + 1 = k by omega] at hs
    have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
    dsimp [addPt] at hx hy; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
  rw [hprev] at hin
  have hpfw := hpf (v k).1 (v k).2
  refine ⟨fun hstr => ?_, fun hlt => ?_, fun hrt => ?_⟩
  · rw [hstr] at hout
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rw [h0] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h1] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h2] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h3] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
  · rw [hlt] at hout
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rw [h0] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h1] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h2] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h3] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
  · rw [hrt] at hout
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rw [h0] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h1] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h2] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto
    · rw [h3] at hin hout; simp [isBdyEdge, leftCell, rightCell, subPt, dirVec] at hin hout; tauto

/-- Local characterization of `inSharpInt S` inside `inCornerBox (v k) (1/2)` for all 3 turn types! -/
lemma inSharpInt_in_cornerBox {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k)) (k : ℤ) {x : ℝ²}
    (hbox : inCornerBox (v k) (1 / 2) x) :
    let u_in := dirVecR (d (k - 1))
    let u_out := dirVecR (d k)
    let s := @inner ℝ ℝ² _ (x - ptR (v k)) (u_out + u_in)
    let r := @inner ℝ ℝ² _ (x - ptR (v k)) (u_out - u_in)
    (d k = d (k - 1) → (inSharpInt S x ↔ 0 < @inner ℝ ℝ² _ (x - ptR (v k)) (rotLeft u_in))) ∧
    (d k = d (k - 1) + 1 → (inSharpInt S x ↔ |s| < r)) ∧
    (d k = d (k - 1) + 3 → (inSharpInt S x ↔ r < |s|)) := by
  have hcells := corner_cells_of_turn hpf hv_succ hbdy k
  have hmem_iff : ∀ (c00 c10 c01 c11 : Prop),
      (c00 ↔ ((v k).1 - 1, (v k).2 - 1) ∈ S) →
      (c10 ↔ ((v k).1, (v k).2 - 1) ∈ S) →
      (c01 ↔ ((v k).1 - 1, (v k).2) ∈ S) →
      (c11 ↔ ((v k).1, (v k).2) ∈ S) →
      (inSharpInt S x ↔
        (x 0 ≤ ((v k).1 : ℝ) → x 1 ≤ ((v k).2 : ℝ) → c00) ∧
        (((v k).1 : ℝ) ≤ x 0 → x 1 ≤ ((v k).2 : ℝ) → c10) ∧
        (x 0 ≤ ((v k).1 : ℝ) → ((v k).2 : ℝ) ≤ x 1 → c01) ∧
        (((v k).1 : ℝ) ≤ x 0 → ((v k).2 : ℝ) ≤ x 1 → c11)) := by
    intro c00 c10 c01 c11 h00 h10 h01 h11
    constructor
    · intro hsharp
      have hbd0 := abs_lt.mp hbox.1
      have hbd1 := abs_lt.mp hbox.2
      refine ⟨fun hx0 hx1 => h00.mpr (hsharp _ ⟨by push_cast; linarith, by push_cast; linarith,
          by push_cast; linarith, by push_cast; linarith⟩),
        fun hx0 hx1 => h10.mpr (hsharp _ ⟨by linarith, by linarith,
          by push_cast; linarith, by push_cast; linarith⟩),
        fun hx0 hx1 => h01.mpr (hsharp _ ⟨by push_cast; linarith, by push_cast; linarith,
          by linarith, by linarith⟩),
        fun hx0 hx1 => h11.mpr (hsharp _ ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
    · rintro ⟨f00, f10, f01, f11⟩ c hc
      obtain ⟨hx0 | hx0, hx1 | hx1⟩ := closedCell_in_cornerBox hbox hc
      · rw [show c = ((v k).1 - 1, (v k).2 - 1) from Prod.ext hx0.1 hx1.1]; exact h00.mp (f00 hx0.2 hx1.2)
      · rw [show c = ((v k).1 - 1, (v k).2) from Prod.ext hx0.1 hx1.1]; exact h01.mp (f01 hx0.2 hx1.2)
      · rw [show c = ((v k).1, (v k).2 - 1) from Prod.ext hx0.1 hx1.1]; exact h10.mp (f10 hx0.2 hx1.2)
      · rw [show c = ((v k).1, (v k).2) from Prod.ext hx0.1 hx1.1]; exact h11.mp (f11 hx0.2 hx1.2)
  have hsh := hmem_iff _ _ _ _ Iff.rfl Iff.rfl Iff.rfl Iff.rfl
  have hrot_eval : ∀ (w : ℤ × ℤ) (dir : Dir),
      @inner ℝ ℝ² _ (x - ptR w) (rotLeft (dirVecR dir)) =
        (x 0 - (w.1 : ℝ)) * (-((dirVec dir).2 : ℝ)) + (x 1 - (w.2 : ℝ)) * ((dirVec dir).1 : ℝ) := by
    intro w dir
    have hv : rotLeft (dirVecR dir) = !₂[-((dirVec dir).2 : ℝ), ((dirVec dir).1 : ℝ)] := by
      ext i; fin_cases i <;> simp [rotLeft, dirVecR]
    rw [hv, inner_sub_ptR]
  have hsum_eval : ∀ (w : ℤ × ℤ) (d1 d2 : Dir),
      @inner ℝ ℝ² _ (x - ptR w) (dirVecR d2 + dirVecR d1) =
        (x 0 - (w.1 : ℝ)) * (((dirVec d2).1 : ℝ) + ((dirVec d1).1 : ℝ)) +
        (x 1 - (w.2 : ℝ)) * (((dirVec d2).2 : ℝ) + ((dirVec d1).2 : ℝ)) := by
    intro w d1 d2
    have hv : dirVecR d2 + dirVecR d1 =
        !₂[((dirVec d2).1 : ℝ) + ((dirVec d1).1 : ℝ), ((dirVec d2).2 : ℝ) + ((dirVec d1).2 : ℝ)] := by
      ext i; fin_cases i <;> simp [dirVecR]
    rw [hv, inner_sub_ptR]
  have hsub_eval : ∀ (w : ℤ × ℤ) (d1 d2 : Dir),
      @inner ℝ ℝ² _ (x - ptR w) (dirVecR d2 - dirVecR d1) =
        (x 0 - (w.1 : ℝ)) * (((dirVec d2).1 : ℝ) - ((dirVec d1).1 : ℝ)) +
        (x 1 - (w.2 : ℝ)) * (((dirVec d2).2 : ℝ) - ((dirVec d1).2 : ℝ)) := by
    intro w d1 d2
    have hv : dirVecR d2 - dirVecR d1 =
        !₂[((dirVec d2).1 : ℝ) - ((dirVec d1).1 : ℝ), ((dirVec d2).2 : ℝ) - ((dirVec d1).2 : ℝ)] := by
      ext i; fin_cases i <;> simp [dirVecR]
    rw [hv, inner_sub_ptR]
  refine ⟨fun hstr => ?_, fun hlt => ?_, fun hrt => ?_⟩
  · have hcs := hcells.1 hstr
    rw [hsh, hrot_eval]
    generalize hd : d (k - 1) = dir at hcs ⊢
    fin_cases dir
    · obtain ⟨h01, h11, hn00, hn10⟩ := hcs.1 rfl
      simp only [dirVec, Int.cast_zero, Int.cast_one, neg_zero, mul_zero, mul_one, zero_add]
      constructor
      · intro h; by_contra hle; push Not at hle
        rcases le_total (x 0) ((v k).1 : ℝ) with hx | hx
        · exact hn00 (h.1 hx (by linarith))
        · exact hn10 (h.2.1 hx (by linarith))
      · intro hpos
        exact ⟨fun _ hle => by linarith, fun _ hle => by linarith, fun _ _ => h01, fun _ _ => h11⟩
    · obtain ⟨h00, h01, hn10, hn11⟩ := hcs.2.1 rfl
      simp only [dirVec, Int.cast_zero, Int.cast_one, mul_zero, mul_one, mul_neg, add_zero]
      constructor
      · intro h; by_contra hle; push Not at hle
        rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
        · exact hn10 (h.2.1 (by linarith) hy)
        · exact hn11 (h.2.2.2 (by linarith) hy)
      · intro hpos
        exact ⟨fun _ _ => h00, fun hle _ => by linarith, fun _ _ => h01, fun hle _ => by linarith⟩
    · obtain ⟨h00, h10, hn01, hn11⟩ := hcs.2.2.1 rfl
      simp only [dirVec, Int.cast_zero, Int.cast_one, Int.cast_neg, neg_zero, mul_zero, mul_one,
        mul_neg, zero_add]
      constructor
      · intro h; by_contra hle; push Not at hle
        rcases le_total (x 0) ((v k).1 : ℝ) with hx | hx
        · exact hn01 (h.2.2.1 hx (by linarith))
        · exact hn11 (h.2.2.2 hx (by linarith))
      · intro hpos
        exact ⟨fun _ _ => h00, fun _ _ => h10, fun _ hle => by linarith, fun _ hle => by linarith⟩
    · obtain ⟨h10, h11, hn00, hn01⟩ := hcs.2.2.2 rfl
      simp only [dirVec, Int.cast_zero, Int.cast_one, Int.cast_neg, neg_neg, mul_zero, mul_one,
        add_zero]
      constructor
      · intro h; by_contra hle; push Not at hle
        rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
        · exact hn00 (h.1 (by linarith) hy)
        · exact hn01 (h.2.2.1 (by linarith) hy)
      · intro hpos
        exact ⟨fun hle _ => by linarith, fun _ _ => h10, fun hle _ => by linarith, fun _ _ => h11⟩
  · have hcs := hcells.2.1 hlt
    rw [hsh, hlt, hsum_eval, hsub_eval]
    generalize hd : d (k - 1) = dir at hcs ⊢
    fin_cases dir
    · obtain ⟨h01, hn00, hn10, hn11⟩ := hcs.1 rfl
      simp [dirVec]
      rw [abs_lt]
      constructor
      · intro h
        have hx : x 0 < ((v k).1 : ℝ) := by
          by_contra hge; push Not at hge
          rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
          · exact hn10 (h.2.1 hge hy)
          · exact hn11 (h.2.2.2 hge hy)
        have hy : ((v k).2 : ℝ) < x 1 := by
          by_contra hle; push Not at hle
          exact hn00 (h.1 hx.le hle)
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨fun _ hy => by linarith, fun hx _ => by linarith, fun _ _ => h01, fun hx _ => by linarith⟩
    · obtain ⟨h00, hn10, hn01, hn11⟩ := hcs.2.1 rfl
      simp [dirVec]
      rw [abs_lt]
      constructor
      · intro h
        have hx : x 0 < ((v k).1 : ℝ) := by
          by_contra hge; push Not at hge
          rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
          · exact hn10 (h.2.1 hge hy)
          · exact hn11 (h.2.2.2 hge hy)
        have hy : x 1 < ((v k).2 : ℝ) := by
          by_contra hge; push Not at hge
          exact hn01 (h.2.2.1 hx.le hge)
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨fun _ _ => h00, fun hx _ => by linarith, fun _ hy => by linarith, fun hx _ => by linarith⟩
    · obtain ⟨h10, hn00, hn01, hn11⟩ := hcs.2.2.1 rfl
      simp [dirVec]
      rw [abs_lt]
      constructor
      · intro h
        have hx : ((v k).1 : ℝ) < x 0 := by
          by_contra hle; push Not at hle
          rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
          · exact hn00 (h.1 hle hy)
          · exact hn01 (h.2.2.1 hle hy)
        have hy : x 1 < ((v k).2 : ℝ) := by
          by_contra hge; push Not at hge
          exact hn11 (h.2.2.2 hx.le hge)
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨fun hx _ => by linarith, fun _ _ => h10, fun hx _ => by linarith, fun _ hy => by linarith⟩
    · obtain ⟨h11, hn00, hn10, hn01⟩ := hcs.2.2.2 rfl
      simp [dirVec]
      rw [abs_lt]
      constructor
      · intro h
        have hx : ((v k).1 : ℝ) < x 0 := by
          by_contra hle; push Not at hle
          rcases le_total (x 1) ((v k).2 : ℝ) with hy | hy
          · exact hn00 (h.1 hle hy)
          · exact hn01 (h.2.2.1 hle hy)
        have hy : ((v k).2 : ℝ) < x 1 := by
          by_contra hle; push Not at hle
          exact hn10 (h.2.1 hx.le hle)
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨fun hx _ => by linarith, fun _ hy => by linarith, fun hx _ => by linarith, fun _ _ => h11⟩
  · have hcs := hcells.2.2 hrt
    rw [hsh, hrt, hsum_eval, hsub_eval]
    generalize hd : d (k - 1) = dir at hcs ⊢
    fin_cases dir
    · obtain ⟨hn00, h10, h01, h11⟩ := hcs.1 rfl
      simp [dirVec]
      rw [lt_abs]
      constructor
      · intro h
        by_contra hnot; push Not at hnot
        exact hn00 (h.1 (by linarith) (by linarith))
      · intro hlt'
        refine ⟨fun hx hy => ?_, fun _ _ => h10, fun _ _ => h01, fun _ _ => h11⟩
        rcases hlt' with h1 | h2 <;> linarith
    · obtain ⟨hn10, h00, h01, h11⟩ := hcs.2.1 rfl
      simp [dirVec]
      rw [lt_abs]
      constructor
      · intro h
        by_contra hnot; push Not at hnot
        exact hn10 (h.2.1 (by linarith) (by linarith))
      · intro hlt'
        refine ⟨fun _ _ => h00, fun hx hy => ?_, fun _ _ => h01, fun _ _ => h11⟩
        rcases hlt' with h1 | h2 <;> linarith
    · obtain ⟨hn11, h00, h10, h01⟩ := hcs.2.2.1 rfl
      simp [dirVec]
      rw [lt_abs]
      constructor
      · intro h
        by_contra hnot; push Not at hnot
        exact hn11 (h.2.2.2 (by linarith) (by linarith))
      · intro hlt'
        refine ⟨fun _ _ => h00, fun _ _ => h10, fun _ _ => h01, fun hx hy => ?_⟩
        rcases hlt' with h1 | h2 <;> linarith
    · obtain ⟨hn01, h00, h10, h11⟩ := hcs.2.2.2 rfl
      simp [dirVec]
      rw [lt_abs]
      constructor
      · intro h
        by_contra hnot; push Not at hnot
        exact hn01 (h.2.2.1 (by linarith) (by linarith))
      · intro hlt'
        refine ⟨fun _ _ => h00, fun _ _ => h10, fun hx hy => ?_, fun _ _ => h11⟩
        rcases hlt' with h1 | h2 <;> linarith

/-- Helper: for any 90-degree turn, `(r - s)/2` and `(r + s)/2` equal `±(x 0 - w.1)` and `±(x 1 - w.2)`. -/
lemma turn_coords_abs_eq {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3)
    (w : ℤ × ℤ) (x : ℝ²) :
    let s := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out + dirVecR d_in)
    let r := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out - dirVecR d_in)
    (|(r - s) / 2| = |x 0 - (w.1 : ℝ)| ∧ |(r + s) / 2| = |x 1 - (w.2 : ℝ)|) ∨
    (|(r - s) / 2| = |x 1 - (w.2 : ℝ)| ∧ |(r + s) / 2| = |x 0 - (w.1 : ℝ)|) := by
  dsimp only
  have hsum_eval : @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out + dirVecR d_in) =
      (x 0 - (w.1 : ℝ)) * (((dirVec d_out).1 : ℝ) + ((dirVec d_in).1 : ℝ)) +
      (x 1 - (w.2 : ℝ)) * (((dirVec d_out).2 : ℝ) + ((dirVec d_in).2 : ℝ)) := by
    have hv : dirVecR d_out + dirVecR d_in =
        !₂[((dirVec d_out).1 : ℝ) + ((dirVec d_in).1 : ℝ),
           ((dirVec d_out).2 : ℝ) + ((dirVec d_in).2 : ℝ)] := by
      ext i; fin_cases i <;> simp [dirVecR]
    rw [hv, inner_sub_ptR]
  have hsub_eval : @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out - dirVecR d_in) =
      (x 0 - (w.1 : ℝ)) * (((dirVec d_out).1 : ℝ) - ((dirVec d_in).1 : ℝ)) +
      (x 1 - (w.2 : ℝ)) * (((dirVec d_out).2 : ℝ) - ((dirVec d_in).2 : ℝ)) := by
    have hv : dirVecR d_out - dirVecR d_in =
        !₂[((dirVec d_out).1 : ℝ) - ((dirVec d_in).1 : ℝ),
           ((dirVec d_out).2 : ℝ) - ((dirVec d_in).2 : ℝ)] := by
      ext i; fin_cases i <;> simp [dirVecR]
    rw [hv, inner_sub_ptR]
  rw [hsum_eval, hsub_eval]
  rcases hturn with rfl | rfl <;> fin_cases d_in
  · simp [dirVec]; left; exact ⟨by rw [← abs_neg]; congr 1; ring, by congr 1; ring⟩
  · simp [dirVec]; right; exact ⟨by rw [← abs_neg]; congr 1; ring, by rw [← abs_neg]; congr 1; ring⟩
  · simp [dirVec]; left; exact ⟨by congr 1; ring, by rw [← abs_neg]; congr 1; ring⟩
  · simp [dirVec]; right; exact ⟨by congr 1; ring, by congr 1; ring⟩
  · simp [dirVec]; left; exact ⟨by rw [← abs_neg]; congr 1; ring, by rw [← abs_neg]; congr 1; ring⟩
  · simp [dirVec]; right; exact ⟨by rw [← abs_neg]; congr 1; ring, by congr 1; ring⟩
  · simp [dirVec]; left; exact ⟨by congr 1; ring, by congr 1; ring⟩
  · simp [dirVec]; right; exact ⟨by congr 1; ring, by rw [← abs_neg]; congr 1; ring⟩

/-- Collar agreement: on `max(|x 0 - (v k).1|, |x 1 - (v k).2|) ≥ 3/8` inside `inCornerBox (v k) (1/2)`,
the smoothed inequality `cornerF s < r` (or `r < cornerF s`) agrees identically with `|s| < r` (or `r < |s|`)! -/
lemma cornerF_collar_equiv {d_in d_out : Dir} (hturn : d_out = d_in + 1 ∨ d_out = d_in + 3)
    (w : ℤ × ℤ) {x : ℝ²} (hge : 3 / 8 ≤ |x 0 - (w.1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - (w.2 : ℝ)|) :
    let s := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out + dirVecR d_in)
    let r := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out - dirVecR d_in)
    (cornerF s < r ↔ |s| < r) ∧ (r < cornerF s ↔ r < |s|) := by
  dsimp only
  set s := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out + dirVecR d_in)
  set r := @inner ℝ ℝ² _ (x - ptR w) (dirVecR d_out - dirVecR d_in)
  have hmax : 3 / 8 ≤ max (|(r - s) / 2|) (|(r + s) / 2|) := by
    rcases turn_coords_abs_eq hturn w x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact le_max_iff.mpr hge
    · rw [h1, h2]; exact le_max_iff.mpr hge.symm
  have hge_imp : |s| ≤ r → cornerF s < r ∨ cornerF s = |s| := by
    intro hle
    by_cases hq : 1 / 4 ≤ |s|
    · right; exact cornerF_eq_abs hq
    · push Not at hq
      left
      have hcf : cornerF s < 3 / 8 := cornerF_lt_three_eighths hq.le
      have h1 : 0 ≤ (r - s) / 2 := by linarith [(abs_le.mp hle).2]
      have h2 : 0 ≤ (r + s) / 2 := by linarith [(abs_le.mp hle).1]
      rw [abs_of_nonneg h1, abs_of_nonneg h2] at hmax
      have hs1 := (abs_lt.mp hq).1
      have hs2 := (abs_lt.mp hq).2
      rcases le_max_iff.mp hmax with ha | hb <;> linarith
  constructor
  · constructor
    · exact fun h => lt_of_le_of_lt (abs_le_cornerF s) h
    · intro h
      rcases hge_imp h.le with hlt | heq
      · exact hlt
      · rw [heq]; exact h
  · constructor
    · intro h
      by_contra hnot; push Not at hnot
      rcases hge_imp hnot with hlt | heq
      · linarith
      · rw [heq] at h; linarith
    · exact fun h => lt_of_lt_of_le h (abs_le_cornerF s)

/-- Explicit unit-grid smooth domain `V₀` whose frontier equals `Set.range (circleCurve L v d)`. -/
def smoothDomain (S : Set (ℤ × ℤ)) (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) : Set ℝ² :=
  {x : ℝ² |
    (∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k = d (k - 1) + 1 ∧
      cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) <
        @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1)))) ∨
    (∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k = d (k - 1) + 3 ∧
      @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) <
        cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))))) ∨
    ((∀ k : ℤ, inCornerBox (v k) (7 / 16) x → d k = d (k - 1)) ∧ inSharpInt S x)}

/-- Two integer vertices within `< 1/2` of the same point `x` must be equal! -/
lemma eq_of_inCornerBox_half {w1 w2 : ℤ × ℤ} {x : ℝ²}
    (h1 : inCornerBox w1 (1 / 2) x) (h2 : inCornerBox w2 (1 / 2) x) : w1 = w2 := by
  apply Prod.ext
  · have : |((w1.1 : ℝ) - (w2.1 : ℝ))| < 1 := by
      have ha := abs_sub_le (w1.1 : ℝ) (x 0) (w2.1 : ℝ)
      have hb : |(w1.1 : ℝ) - x 0| < 1 / 2 := by rw [abs_sub_comm]; exact h1.1
      linarith [h2.1]
    have : |w1.1 - w2.1| < 1 := by exact_mod_cast this
    have := abs_lt.mp this; omega
  · have : |((w1.2 : ℝ) - (w2.2 : ℝ))| < 1 := by
      have ha := abs_sub_le (w1.2 : ℝ) (x 1) (w2.2 : ℝ)
      have hb : |(w1.2 : ℝ) - x 1| < 1 / 2 := by rw [abs_sub_comm]; exact h1.2
      linarith [h2.2]
    have : |w1.2 - w2.2| < 1 := by exact_mod_cast this
    have := abs_lt.mp this; omega

/-- Helper: periodicity of `d` implies `v k1 = v k2 → d k1 = d k2 ∧ d (k1 - 1) = d (k2 - 1)`. -/
lemma dirs_eq_of_v_eq {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) {k1 k2 : ℤ} (hveq : v k1 = v k2) :
    d k1 = d k2 ∧ d (k1 - 1) = d (k2 - 1) := by
  obtain ⟨m, hm⟩ := (hv_inj k1 k2).mp hveq
  have hshift : ∀ a m : ℤ, d (a + (L : ℤ) * m) = d a := by
    intro a m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show a + (L : ℤ) * ((n : ℤ) + 1) = (a + (L : ℤ) * (n : ℤ)) + (L : ℤ) by ring, hd_per, ih]
    | pred n ih =>
      rw [← hd_per (a + (L : ℤ) * (-(n : ℤ) - 1)),
          show a + (L : ℤ) * (-(n : ℤ) - 1) + (L : ℤ) = a + (L : ℤ) * (-(n : ℤ)) by ring, ih]
  exact ⟨by rw [show k1 = k2 + (L : ℤ) * m by linarith]; exact hshift k2 m,
         by rw [show k1 - 1 = (k2 - 1) + (L : ℤ) * m by linarith]; exact hshift (k2 - 1) m⟩

/-- Local characterization of `smoothDomain`:
1. Inside `inCornerBox (v k) (7/16)` for a left turn `k`, `x ∈ V₀ ↔ cornerF s < r`.
2. Inside `inCornerBox (v k) (7/16)` for a right turn `k`, `x ∈ V₀ ↔ r < cornerF s`.
3. Outside all turn `3/8`-closed boxes, `x ∈ V₀ ↔ inSharpInt S x`. -/
lemma smoothDomain_local {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) :
    (∀ k x, inCornerBox (v k) (7 / 16) x → d k = d (k - 1) + 1 →
      (x ∈ smoothDomain S v d ↔
        cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) <
          @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))))) ∧
    (∀ k x, inCornerBox (v k) (7 / 16) x → d k = d (k - 1) + 3 →
      (x ∈ smoothDomain S v d ↔
        @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) <
          cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))))) ∧
    (∀ x, (∀ k : ℤ, d k ≠ d (k - 1) → 3 / 8 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - ((v k).2 : ℝ)|) →
      (x ∈ smoothDomain S v d ↔ inSharpInt S x)) := by
  have hlt_ne_str : ∀ a : Dir, a + 1 ≠ a := by decide
  have hrt_ne_str : ∀ a : Dir, a + 3 ≠ a := by decide
  have hlt_ne_rt : ∀ a : Dir, a + 1 ≠ a + 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro k x hbox hlt
    have hbox_half : inCornerBox (v k) (1 / 2) x := inCornerBox_mono (by norm_num) hbox
    constructor
    · rintro (⟨k', hbox', _, hcond⟩ | ⟨k', hbox', hrt', _⟩ | ⟨hall, _⟩)
      · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
        obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
        rwa [← hveq, ← hd1, ← hd2] at hcond
      · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
        obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
        rw [← hd1, ← hd2] at hrt'
        exact absurd (hlt.symm.trans hrt') (hlt_ne_rt _)
      · exact absurd (hall k hbox) (by rw [hlt]; exact hlt_ne_str _)
    · intro hcond
      exact Or.inl ⟨k, hbox, hlt, hcond⟩
  · intro k x hbox hrt
    have hbox_half : inCornerBox (v k) (1 / 2) x := inCornerBox_mono (by norm_num) hbox
    constructor
    · rintro (⟨k', hbox', hlt', _⟩ | ⟨k', hbox', _, hcond⟩ | ⟨hall, _⟩)
      · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
        obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
        rw [← hd1, ← hd2] at hlt'
        exact absurd (hlt'.symm.trans hrt) (hlt_ne_rt _)
      · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
        obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
        rwa [← hveq, ← hd1, ← hd2] at hcond
      · exact absurd (hall k hbox) (by rw [hrt]; exact hrt_ne_str _)
    · intro hcond
      exact Or.inr (Or.inl ⟨k, hbox, hrt, hcond⟩)
  · intro x hout
    by_cases hex : ∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k ≠ d (k - 1)
    · obtain ⟨k, hbox, hne⟩ := hex
      have hbox_half : inCornerBox (v k) (1 / 2) x := inCornerBox_mono (by norm_num) hbox
      have hge := hout k hne
      have hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := by
        have h1 := hbdy k; have h2 := hbdy (k - 1)
        have hprev : v (k - 1) = subPt (v k) (dirVec (d (k - 1))) := by
          have hs := hv_succ (k - 1); rw [show k - 1 + 1 = k by omega] at hs
          have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
          dsimp [addPt] at hx hy; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
        rw [hprev] at h2
        have ⟨_, _, hno, huniq⟩ := unique_out_bdyEdge hpf h2
        have hno' : d k ≠ d (k - 1) + 2 := by rw [huniq _ h1]; exact hno
        generalize ha : d (k - 1) = a at hne hno' ⊢
        generalize hb : d k = b at hne hno' ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      have hcol := cornerF_collar_equiv hturn (v k) hge
      have hsh := inSharpInt_in_cornerBox hpf hv_succ hbdy k hbox_half
      rcases hturn with hlt | hrt
      · have hloc : x ∈ smoothDomain S v d ↔
            cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) <
              @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) := by
          constructor
          · rintro (⟨k', hbox', _, hc⟩ | ⟨k', hbox', hrt', _⟩ | ⟨hall, _⟩)
            · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
              obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
              rwa [← hveq, ← hd1, ← hd2] at hc
            · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
              obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
              rw [← hd1, ← hd2] at hrt'
              exact absurd (hlt.symm.trans hrt') (hlt_ne_rt _)
            · exact absurd (hall k hbox) hne
          · exact fun hc => Or.inl ⟨k, hbox, hlt, hc⟩
        rw [hloc, hcol.1, hsh.2.1 hlt]
      · have hloc : x ∈ smoothDomain S v d ↔
            @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) <
              cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) := by
          constructor
          · rintro (⟨k', hbox', hlt', _⟩ | ⟨k', hbox', _, hc⟩ | ⟨hall, _⟩)
            · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
              obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
              rw [← hd1, ← hd2] at hlt'
              exact absurd (hlt'.symm.trans hrt) (hlt_ne_rt _)
            · have hveq := eq_of_inCornerBox_half hbox_half (inCornerBox_mono (by norm_num) hbox')
              obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
              rwa [← hveq, ← hd1, ← hd2] at hc
            · exact absurd (hall k hbox) hne
          · exact fun hc => Or.inr (Or.inl ⟨k, hbox, hrt, hc⟩)
        rw [hloc, hcol.2, hsh.2.2 hrt]
    · push Not at hex
      constructor
      · rintro (⟨k, hbox, hlt, _⟩ | ⟨k, hbox, hrt, _⟩ | ⟨_, hsh⟩)
        · exact absurd (hex k hbox) (by rw [hlt]; exact hlt_ne_str _)
        · exact absurd (hex k hbox) (by rw [hrt]; exact hrt_ne_str _)
        · exact hsh
      · exact fun hsh => Or.inr (Or.inr ⟨hex, hsh⟩)

/-- `smoothDomain S v d` is open! -/
theorem isOpen_smoothDomain {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) :
    IsOpen (smoothDomain S v d) := by
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hex : ∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k ≠ d (k - 1)
  · obtain ⟨k, hbox, hne⟩ := hex
    have h1 := hbdy k; have h2 := hbdy (k - 1)
    have hprev : v (k - 1) = subPt (v k) (dirVec (d (k - 1))) := by
      have hs := hv_succ (k - 1); rw [show k - 1 + 1 = k by omega] at hs
      have hx' := congrArg Prod.fst hs; have hy' := congrArg Prod.snd hs
      dsimp [addPt] at hx' hy'; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
    rw [hprev] at h2
    have ⟨_, _, hno, huniq⟩ := unique_out_bdyEdge hpf h2
    have hno' : d k ≠ d (k - 1) + 2 := by rw [huniq _ h1]; exact hno
    have hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := by
      generalize ha : d (k - 1) = a at hne hno' ⊢
      generalize hb : d k = b at hne hno' ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    have hs_cont : Continuous (fun y : ℝ² =>
        @inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hr_cont : Continuous (fun y : ℝ² =>
        @inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1)))) :=
      (continuous_id.sub continuous_const).inner continuous_const
    rcases hturn with hlt | hrt
    · let W : Set ℝ² := {y | inCornerBox (v k) (7 / 16) y} ∩
        {y | cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) <
          @inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1)))}
      have hW_open : IsOpen W := (isOpen_inCornerBox _ _).inter
        (isOpen_lt (cornerF_continuous.comp hs_cont) hr_cont)
      exact Filter.mem_of_superset (hW_open.mem_nhds ⟨hbox, (hloc.1 k x hbox hlt).mp hx⟩)
        (fun y ⟨hyb, hyc⟩ => (hloc.1 k y hyb hlt).mpr hyc)
    · let W : Set ℝ² := {y | inCornerBox (v k) (7 / 16) y} ∩
        {y | @inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) <
          cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))))}
      have hW_open : IsOpen W := (isOpen_inCornerBox _ _).inter
        (isOpen_lt hr_cont (cornerF_continuous.comp hs_cont))
      exact Filter.mem_of_superset (hW_open.mem_nhds ⟨hbox, (hloc.2.1 k x hbox hrt).mp hx⟩)
        (fun y ⟨hyb, hyc⟩ => (hloc.2.1 k y hyb hrt).mpr hyc)
  · push Not at hex
    -- x is outside ALL inCornerBox (v k) (7/16) for turn vertices k, so ball(x, 1/16) is outside all 3/8-boxes!
    have hx_sharp : inSharpInt S x := by
      have hout : ∀ k : ℤ, d k ≠ d (k - 1) →
          3 / 8 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - ((v k).2 : ℝ)| := by
        intro k hne
        by_contra hlt; push Not at hlt
        exact hne (hex k ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
      exact (hloc.2.2 x hout).mp hx
    let W : Set ℝ² := Metric.ball x (1 / 16) ∩ {y : ℝ² | inSharpInt S y}
    have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_inSharpInt S)
    refine Filter.mem_of_superset (hW_open.mem_nhds ⟨Metric.mem_ball_self (by norm_num), hx_sharp⟩)
      (fun y ⟨hyb, hysh⟩ => (hloc.2.2 y ?_).mpr hysh)
    intro k hne
    have hx_out : 7 / 16 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 7 / 16 ≤ |x 1 - ((v k).2 : ℝ)| := by
      by_contra hlt; push Not at hlt; exact hne (hex k ⟨hlt.1, hlt.2⟩)
    have hd0 : |y 0 - x 0| < 1 / 16 := lt_of_le_of_lt
      (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0)
      (Metric.mem_ball.mp hyb)
    have hd1 : |y 1 - x 1| < 1 / 16 := lt_of_le_of_lt
      (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1)
      (Metric.mem_ball.mp hyb)
    rcases hx_out with h0 | h1
    · left
      have := abs_sub_le (x 0) (y 0) ((v k).1 : ℝ)
      rw [abs_sub_comm (x 0) (y 0)] at this
      linarith
    · right
      have := abs_sub_le (x 1) (y 1) ((v k).2 : ℝ)
      rw [abs_sub_comm (x 1) (y 1)] at this
      linarith

/-- Helper: on `inCornerBox (v k) (7/16)` for a 90-degree turn `k`, `x ∈ frontier V₀ ↔ r = cornerF s`. -/
lemma frontier_smoothDomain_turn_iff {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (k : ℤ) {x : ℝ²} (hbox : inCornerBox (v k) (7 / 16) x)
    (hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3) :
    x ∈ frontier (smoothDomain S v d) ↔
      @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) =
        cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))) := by
  have hV_open : IsOpen (smoothDomain S v d) := isOpen_smoothDomain hpf hd_per hv_succ hbdy hv_inj
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
  set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
  have hs_cont : Continuous (fun y : ℝ² => @inner ℝ ℝ² _ (y - ptR (v k)) u_sum) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hr_cont : Continuous (fun y : ℝ² => @inner ℝ ℝ² _ (y - ptR (v k)) u_sub) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hpert : ∀ ε : ℝ,
      @inner ℝ ℝ² _ ((x + ε • u_sub) - ptR (v k)) u_sum =
        @inner ℝ ℝ² _ (x - ptR (v k)) u_sum ∧
      @inner ℝ ℝ² _ ((x + ε • u_sub) - ptR (v k)) u_sub =
        @inner ℝ ℝ² _ (x - ptR (v k)) u_sub + 2 * ε := by
    intro ε
    have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by
      rw [real_inner_comm]; exact turn_inner_sum_sub hturn
    rw [show x + ε • u_sub - ptR (v k) = (x - ptR (v k)) + ε • u_sub by abel]
    refine ⟨?_, ?_⟩
    · rw [inner_add_left, inner_smul_left, hzero]; simp
    · rw [inner_add_left, inner_smul_left, turn_inner_sub_self hturn]; simp; ring
  have hnorm_usub : ‖u_sub‖ ≤ 2 := by
    have hsq : ‖u_sub‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]; exact turn_inner_sub_self hturn
    nlinarith [norm_nonneg u_sub]
  constructor
  · intro hfr
    have hnot_in : x ∉ smoothDomain S v d := fun h => hfr.2 (hV_open.interior_eq.symm ▸ h)
    have hcl : x ∈ closure (smoothDomain S v d) := hfr.1
    rcases hturn with hlt | hrt
    · have hle : @inner ℝ ℝ² _ (x - ptR (v k)) u_sub ≤
          cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) u_sum) :=
        not_lt.mp (fun h => hnot_in ((hloc.1 k x hbox hlt).mpr h))
      refine le_antisymm hle ?_
      by_contra hlt_bad; push Not at hlt_bad
      let W : Set ℝ² := {y | inCornerBox (v k) (7 / 16) y} ∩
        {y | @inner ℝ ℝ² _ (y - ptR (v k)) u_sub <
          cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) u_sum)}
      have hW_open : IsOpen W := (isOpen_inCornerBox _ _).inter
        (isOpen_lt hr_cont (cornerF_continuous.comp hs_cont))
      obtain ⟨y, hyW, hyV⟩ := mem_closure_iff_nhds.mp hcl W (hW_open.mem_nhds ⟨hbox, hlt_bad⟩)
      have hyV' := (hloc.1 k y hyW.1 hlt).mp hyV
      have hyW' : @inner ℝ ℝ² _ (y - ptR (v k)) u_sub <
          cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) u_sum) := hyW.2
      dsimp [u_sum, u_sub] at hyW'
      linarith
    · have hge : cornerF (@inner ℝ ℝ² _ (x - ptR (v k)) u_sum) ≤
          @inner ℝ ℝ² _ (x - ptR (v k)) u_sub :=
        not_lt.mp (fun h => hnot_in ((hloc.2.1 k x hbox hrt).mpr h))
      refine le_antisymm ?_ hge
      by_contra hgt_bad; push Not at hgt_bad
      let W : Set ℝ² := {y | inCornerBox (v k) (7 / 16) y} ∩
        {y | cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) u_sum) <
          @inner ℝ ℝ² _ (y - ptR (v k)) u_sub}
      have hW_open : IsOpen W := (isOpen_inCornerBox _ _).inter
        (isOpen_lt (cornerF_continuous.comp hs_cont) hr_cont)
      obtain ⟨y, hyW, hyV⟩ := mem_closure_iff_nhds.mp hcl W (hW_open.mem_nhds ⟨hbox, hgt_bad⟩)
      have hyV' := (hloc.2.1 k y hyW.1 hrt).mp hyV
      have hyW' : cornerF (@inner ℝ ℝ² _ (y - ptR (v k)) u_sum) <
          @inner ℝ ℝ² _ (y - ptR (v k)) u_sub := hyW.2
      dsimp [u_sum, u_sub] at hyW'
      linarith
  · intro heq
    refine ⟨?_, fun hint => ?_⟩
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp (isOpen_inCornerBox (v k) (7 / 16)) x hbox
      let ε : ℝ := min (δ / 4) (δ1 / 4)
      have hε : 0 < ε := lt_min (by positivity) (by positivity)
      rcases hturn with hlt | hrt
      · refine ⟨x + ε • u_sub, ?_, ?_⟩
        · have hmemB : inCornerBox (v k) (7 / 16) (x + ε • u_sub) := by
            apply hball1
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hε.le]
            have : ε ≤ δ1 / 4 := min_le_right _ _
            nlinarith
          refine (hloc.1 k _ hmemB hlt).mpr ?_
          change cornerF (@inner ℝ ℝ² _ (x + ε • u_sub - ptR (v k)) u_sum) <
            @inner ℝ ℝ² _ (x + ε • u_sub - ptR (v k)) u_sub
          rw [(hpert ε).1, (hpert ε).2, heq]; linarith
        · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
          have : ε ≤ δ / 4 := min_le_left _ _
          nlinarith
      · refine ⟨x + (-ε) • u_sub, ?_, ?_⟩
        · have hmemB : inCornerBox (v k) (7 / 16) (x + (-ε) • u_sub) := by
            apply hball1
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_neg, abs_of_nonneg hε.le]
            have : ε ≤ δ1 / 4 := min_le_right _ _
            nlinarith
          refine (hloc.2.1 k _ hmemB hrt).mpr ?_
          change @inner ℝ ℝ² _ (x + (-ε) • u_sub - ptR (v k)) u_sub <
            cornerF (@inner ℝ ℝ² _ (x + (-ε) • u_sub - ptR (v k)) u_sum)
          rw [(hpert (-ε)).1, (hpert (-ε)).2, heq]; linarith
        · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_neg, abs_of_nonneg hε.le]
          have : ε ≤ δ / 4 := min_le_left _ _
          nlinarith
    · have hxV : x ∈ smoothDomain S v d := interior_subset hint
      rcases hturn with hlt | hrt
      · linarith [(hloc.1 k x hbox hlt).mp hxV]
      · linarith [(hloc.2.1 k x hbox hrt).mp hxV]

/-- Helper: every boundary vertex has turn type straight, left, or right. -/
lemma bdy_turn_cases {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k)) (k : ℤ) :
    d k = d (k - 1) ∨ d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := by
  have h1 := hbdy k; have h2 := hbdy (k - 1)
  have hprev : v (k - 1) = subPt (v k) (dirVec (d (k - 1))) := by
    have hs := hv_succ (k - 1); rw [show k - 1 + 1 = k by omega] at hs
    have hx' := congrArg Prod.fst hs; have hy' := congrArg Prod.snd hs
    dsimp [addPt] at hx' hy'; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
  rw [hprev] at h2
  have ⟨_, _, hno, huniq⟩ := unique_out_bdyEdge hpf h2
  have hno' : d k ≠ d (k - 1) + 2 := by rw [huniq _ h1]; exact hno
  generalize ha : d (k - 1) = a at hno' ⊢
  generalize hb : d k = b at hno' ⊢
  fin_cases a <;> fin_cases b <;> simp_all

/-- Inclusion 1: `frontier (smoothDomain S v d) ⊆ Set.range (unitCurve v d)`. -/
lemma frontier_smoothDomain_subset_range {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (hbdy_all : ∀ w dir, isBdyEdge S w dir ↔ ∃ k : ℤ, 0 ≤ k ∧ k < L ∧ v k = w ∧ d k = dir) :
    frontier (smoothDomain S v d) ⊆ Set.range (unitCurve v d) := by
  have hV_open : IsOpen (smoothDomain S v d) := isOpen_smoothDomain hpf hd_per hv_succ hbdy hv_inj
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  intro x hfr
  by_cases hex : ∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k ≠ d (k - 1)
  · obtain ⟨k, hbox, hne⟩ := hex
    have hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 :=
      (bdy_turn_cases hpf hv_succ hbdy k).resolve_left hne
    have heq := (frontier_smoothDomain_turn_iff hpf hd_per hv_succ hbdy hv_inj k hbox hturn).mp hfr
    set s := @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1)))
    set r := @inner ℝ ℝ² _ (x - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1)))
    have hs_lt : |s| < 1 / 2 := by
      have hge : |s| ≤ r := by rw [heq]; exact abs_le_cornerF s
      have h1 : 0 ≤ (r - s) / 2 := by linarith [(abs_le.mp hge).2]
      have h2 : 0 ≤ (r + s) / 2 := by linarith [(abs_le.mp hge).1]
      rcases turn_coords_abs_eq hturn (v k) x with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_nonneg h1] at ha; rw [abs_of_nonneg h2] at hb
        rw [abs_lt]; constructor <;> linarith [hbox.1, hbox.2]
      · rw [abs_of_nonneg h1] at ha; rw [abs_of_nonneg h2] at hb
        rw [abs_lt]; constructor <;> linarith [hbox.1, hbox.2]
    refine ⟨(k : ℝ) + 1 / 2 + s, ?_⟩
    rw [unitCurve_on_tile k (by linarith [(abs_lt.mp hs_lt).1]) (by linarith [(abs_lt.mp hs_lt).2])]
    dsimp only [tileCurve]
    have hsub_s : (k : ℝ) + 1 / 2 + s - (k : ℝ) - 1 / 2 = s := by ring
    rw [hsub_s, ← heq]
    have hd := turn_decomp hturn (x - ptR (v k))
    calc ptR (v k) + (s / 2) • (dirVecR (d k) + dirVecR (d (k - 1))) +
          (r / 2) • (dirVecR (d k) - dirVecR (d (k - 1)))
        = ptR (v k) + ((s / 2) • (dirVecR (d k) + dirVecR (d (k - 1))) +
          (r / 2) • (dirVecR (d k) - dirVecR (d (k - 1)))) := by rw [add_assoc]
      _ = ptR (v k) + (x - ptR (v k)) := by rw [← hd]
      _ = x := add_sub_cancel _ _
  · push Not at hex
    have hagree : ∀ y ∈ Metric.ball x (1 / 16), y ∈ smoothDomain S v d ↔ inSharpInt S y := by
      intro y hyb
      refine hloc.2.2 y fun k hne => ?_
      have hx_out : 7 / 16 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 7 / 16 ≤ |x 1 - ((v k).2 : ℝ)| := by
        by_contra hlt; push Not at hlt; exact hne (hex k ⟨hlt.1, hlt.2⟩)
      have hd0 : |y 0 - x 0| < 1 / 16 := lt_of_le_of_lt
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0)
        (Metric.mem_ball.mp hyb)
      have hd1 : |y 1 - x 1| < 1 / 16 := lt_of_le_of_lt
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1)
        (Metric.mem_ball.mp hyb)
      rcases hx_out with h0 | h1
      · left
        have := abs_sub_le (x 0) (y 0) ((v k).1 : ℝ); rw [abs_sub_comm (x 0) (y 0)] at this; linarith
      · right
        have := abs_sub_le (x 1) (y 1) ((v k).2 : ℝ); rw [abs_sub_comm (x 1) (y 1)] at this; linarith
    have hx_not_sh : ¬ inSharpInt S x := by
      intro hsh
      exact hfr.2 (hV_open.interior_eq.symm ▸ (hagree x (Metric.mem_ball_self (by norm_num))).mpr hsh)
    simp only [inSharpInt, not_forall] at hx_not_sh
    obtain ⟨c_out, hc_out_mem, hc_out_notS⟩ := hx_not_sh
    have hx_has_in : ∃ c_in : ℤ × ℤ, x ∈ closedCell c_in ∧ c_in ∈ S := by
      obtain ⟨ε0, hε0, h0⟩ := exists_eps_unit_interval (x 0)
      obtain ⟨ε1, hε1, h1⟩ := exists_eps_unit_interval (x 1)
      let ρ : ℝ := min (1 / 16) (min ε0 ε1)
      have hρ : 0 < ρ := lt_min (by norm_num) (lt_min hε0 hε1)
      obtain ⟨y, hyV, hyd⟩ := Metric.mem_closure_iff.mp hfr.1 ρ hρ
      have hy_ball : y ∈ Metric.ball x (1 / 16) := by
        rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hyd (min_le_left _ _)
      have hy_sh : inSharpInt S y := (hagree y hy_ball).mp hyV
      let c_in : ℤ × ℤ := (⌊y 0⌋, ⌊y 1⌋)
      have hy_c : y ∈ closedCell c_in :=
        ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      have hc_in_S : c_in ∈ S := hy_sh c_in hy_c
      have hd0 : |y 0 - x 0| < ε0 := lt_of_le_of_lt
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0)
        (by rw [dist_comm] at hyd; exact lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hd1 : |y 1 - x 1| < ε1 := lt_of_le_of_lt
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1)
        (by rw [dist_comm] at hyd; exact lt_of_lt_of_le hyd (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hx0 := h0 (y 0) hd0 c_in.1 hy_c.1 hy_c.2.1
      have hx1 := h1 (y 1) hd1 c_in.2 hy_c.2.2.1 hy_c.2.2.2
      exact ⟨c_in, ⟨hx0.1, hx0.2, hx1.1, hx1.2⟩, hc_in_S⟩
    obtain ⟨c_in, hc_in_mem, hc_in_S⟩ := hx_has_in
    have hdiff_le : -1 ≤ c_in.1 - c_out.1 ∧ c_in.1 - c_out.1 ≤ 1 ∧
        -1 ≤ c_in.2 - c_out.2 ∧ c_in.2 - c_out.2 ≤ 1 := by
      have h1 : (c_in.1 : ℝ) ≤ (c_out.1 : ℝ) + 1 := le_trans hc_in_mem.1 hc_out_mem.2.1
      have h2 : (c_out.1 : ℝ) ≤ (c_in.1 : ℝ) + 1 := le_trans hc_out_mem.1 hc_in_mem.2.1
      have h3 : (c_in.2 : ℝ) ≤ (c_out.2 : ℝ) + 1 := le_trans hc_in_mem.2.2.1 hc_out_mem.2.2.2
      have h4 : (c_out.2 : ℝ) ≤ (c_in.2 : ℝ) + 1 := le_trans hc_out_mem.2.2.1 hc_in_mem.2.2.2
      have : c_in.1 ≤ c_out.1 + 1 := by exact_mod_cast h1
      have : c_out.1 ≤ c_in.1 + 1 := by exact_mod_cast h2
      have : c_in.2 ≤ c_out.2 + 1 := by exact_mod_cast h3
      have : c_out.2 ≤ c_in.2 + 1 := by exact_mod_cast h4
      omega
    have hadj_pair : ∃ a b : ℤ × ℤ, a ∈ S ∧ b ∉ S ∧ adj4 a b ∧
        x ∈ closedCell a ∧ x ∈ closedCell b := by
      by_cases hsame1 : c_in.1 = c_out.1
      · have hne2 : c_in.2 ≠ c_out.2 := fun h => hc_out_notS (Prod.ext hsame1 h ▸ hc_in_S)
        exact ⟨c_in, c_out, hc_in_S, hc_out_notS, Or.inl ⟨hsame1, by omega⟩, hc_in_mem, hc_out_mem⟩
      · by_cases hsame2 : c_in.2 = c_out.2
        · exact ⟨c_in, c_out, hc_in_S, hc_out_notS, Or.inr ⟨hsame2, by omega⟩, hc_in_mem, hc_out_mem⟩
        · have hmid_mem : x ∈ closedCell (c_in.1, c_out.2) :=
            ⟨hc_in_mem.1, hc_in_mem.2.1, hc_out_mem.2.2.1, hc_out_mem.2.2.2⟩
          by_cases hmidS : (c_in.1, c_out.2) ∈ S
          · exact ⟨(c_in.1, c_out.2), c_out, hmidS, hc_out_notS,
              Or.inr ⟨rfl, by omega⟩, hmid_mem, hc_out_mem⟩
          · exact ⟨c_in, (c_in.1, c_out.2), hc_in_S, hmidS,
              Or.inl ⟨rfl, by omega⟩, hc_in_mem, hmid_mem⟩
    obtain ⟨a, b, haS, hbS, hadj, hxa, hxb⟩ := hadj_pair
    have hedge : ∃ (w : ℤ × ℤ) (dir : Dir) (lam : ℝ), isBdyEdge S w dir ∧
        0 ≤ lam ∧ lam ≤ 1 ∧ x = ptR w + lam • dirVecR dir := by
      rcases hadj with ⟨hab1, h2 | h2⟩ | ⟨hab2, h1 | h1⟩
      · have hxe : x 1 = (a.2 : ℝ) := by
          have : (b.2 : ℝ) + 1 = (a.2 : ℝ) := by exact_mod_cast (show b.2 + 1 = a.2 by omega)
          linarith [hxa.2.2.1, hxb.2.2.2]
        refine ⟨(a.1, a.2), 0, x 0 - (a.1 : ℝ), ?_, by linarith [hxa.1], by linarith [hxa.2.1], ?_⟩
        · show (a.1, a.2) ∈ S ∧ (a.1, a.2 - 1) ∉ S
          exact ⟨haS, by rw [show (a.1, a.2 - 1) = b from Prod.ext hab1 (by omega)]; exact hbS⟩
        · ext i; fin_cases i <;> simp [ptR, dirVecR, dirVec, hxe]
      · have hxe : x 1 = (a.2 : ℝ) + 1 := by
          have : (b.2 : ℝ) = (a.2 : ℝ) + 1 := by exact_mod_cast (show b.2 = a.2 + 1 by omega)
          linarith [hxa.2.2.2, hxb.2.2.1]
        refine ⟨(a.1 + 1, a.2 + 1), 2, (a.1 : ℝ) + 1 - x 0, ?_, by linarith [hxa.2.1], by linarith [hxa.1], ?_⟩
        · show (a.1 + 1 - 1, a.2 + 1 - 1) ∈ S ∧ (a.1 + 1 - 1, a.2 + 1) ∉ S
          exact ⟨by simpa using haS, by rw [show (a.1 + 1 - 1, a.2 + 1) = b from Prod.ext (by omega) (by omega)]; exact hbS⟩
        · ext i; fin_cases i <;> simp [ptR, dirVecR, dirVec, hxe]
      · have hxe : x 0 = (a.1 : ℝ) := by
          have : (b.1 : ℝ) + 1 = (a.1 : ℝ) := by exact_mod_cast (show b.1 + 1 = a.1 by omega)
          linarith [hxa.1, hxb.2.1]
        refine ⟨(a.1, a.2 + 1), 3, (a.2 : ℝ) + 1 - x 1, ?_, by linarith [hxa.2.2.2], by linarith [hxa.2.2.1], ?_⟩
        · show (a.1, a.2 + 1 - 1) ∈ S ∧ (a.1 - 1, a.2 + 1 - 1) ∉ S
          exact ⟨by simpa using haS, by rw [show (a.1 - 1, a.2 + 1 - 1) = b from Prod.ext (by omega) (by omega)]; exact hbS⟩
        · ext i; fin_cases i <;> simp [ptR, dirVecR, dirVec, hxe]
      · have hxe : x 0 = (a.1 : ℝ) + 1 := by
          have : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast (show b.1 = a.1 + 1 by omega)
          linarith [hxa.2.1, hxb.1]
        refine ⟨(a.1 + 1, a.2), 1, x 1 - (a.2 : ℝ), ?_, by linarith [hxa.2.2.1], by linarith [hxa.2.2.2], ?_⟩
        · show (a.1 + 1 - 1, a.2) ∈ S ∧ (a.1 + 1, a.2) ∉ S
          exact ⟨by simpa using haS, by rw [show (a.1 + 1, a.2) = b from Prod.ext (by omega) (by omega)]; exact hbS⟩
        · ext i; fin_cases i <;> simp [ptR, dirVecR, dirVec, hxe]
    obtain ⟨w, dir, lam, hbdy_w, hlam0, hlam1, hx_eq⟩ := hedge
    obtain ⟨k, _, _, hvk, hdk⟩ := (hbdy_all w dir).mp hbdy_w
    subst hvk; subst hdk
    by_cases hhalf : lam ≤ 1 / 2
    · refine ⟨(k : ℝ) + 1 / 2 + lam, ?_⟩
      by_cases hlam_ge : 1 / 4 ≤ lam
      · by_cases hlt1 : lam < 1 / 2
        · rw [unitCurve_on_tile k (by linarith) (by linarith),
              tileCurve_last_quarter v d k (by linarith)]
          rw [hx_eq]; congr 2; ring
        · have hlam_eq : lam = 1 / 2 := le_antisymm hhalf (not_lt.mp hlt1)
          rw [hlam_eq, show (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℤ) : ℝ) by push_cast; ring]
          rw [unitCurve_near_int hv_succ (k + 1) (by linarith) (by linarith)]
          rw [show k + 1 - 1 = k by omega, hv_succ k, ptR_addPt, ← dirVecR_eq_ptR, hx_eq, hlam_eq]
          ext i; simp; ring
      · have hlam_lt : lam < 1 / 4 := not_le.mp hlam_ge
        have hbox_k : inCornerBox (v k) (7 / 16) x := by
          rw [hx_eq]
          generalize hdir : d k = dir'
          fin_cases dir' <;>
            (simp [inCornerBox, ptR, dirVecR, dirVec];
             rw [abs_lt]; constructor <;> linarith)
        have hstr : d k = d (k - 1) := hex k hbox_k
        rw [unitCurve_on_tile k (by linarith) (by linarith),
            tileCurve_straight v d k _ hstr, ← hstr, hx_eq]
        congr 2; ring
    · push Not at hhalf
      have hvk1 : ptR (v (k + 1)) = ptR (v k) + dirVecR (d k) := by
        rw [hv_succ k, ptR_addPt, dirVecR_eq_ptR]
      have hx_k1 : x = ptR (v (k + 1)) + (lam - 1) • dirVecR (d k) := by
        rw [hx_eq, hvk1]; ext i; simp; ring
      have hdk1 : d ((k + 1) - 1) = d k := by rw [show k + 1 - 1 = k by omega]
      refine ⟨((k + 1 : ℤ) : ℝ) + (lam - 1 / 2), ?_⟩
      by_cases hlam_le : lam ≤ 3 / 4
      · rw [unitCurve_near_int hv_succ (k + 1) (by linarith) (by linarith), hdk1, hx_k1]
        congr 2; ring
      · have hlam_gt : 3 / 4 < lam := not_le.mp hlam_le
        have hbox_k1 : inCornerBox (v (k + 1)) (7 / 16) x := by
          rw [hx_k1]
          generalize hdir : d k = dir'
          fin_cases dir' <;>
            (simp [inCornerBox, ptR, dirVecR, dirVec];
             rw [abs_lt]; constructor <;> linarith)
        have hstr : d (k + 1) = d k := by simpa [hdk1] using hex (k + 1) hbox_k1
        rw [unitCurve_on_tile (k + 1) (by linarith) (by linarith),
            tileCurve_straight v d (k + 1) _ (by rwa [hdk1]), hdk1, hx_k1]
        congr 2; ring

/-- Helper: for `t ∈ [k + 1/8, k + 7/8]`, `tileCurve v d k t` lies inside `inCornerBox (v k) (7/16)`. -/
lemma tileCurve_in_box716 (v : ℤ → ℤ × ℤ) (d : ℤ → Dir) (k : ℤ)
    (hcases : d k = d (k - 1) ∨ d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3)
    {t : ℝ} (hlo : (k : ℝ) + 1 / 8 ≤ t) (hhi : t ≤ (k : ℝ) + 7 / 8) :
    inCornerBox (v k) (7 / 16) (tileCurve v d k t) := by
  have hs1 : -(3 / 8 : ℝ) ≤ t - (k : ℝ) - 1 / 2 := by linarith
  have hs2 : t - (k : ℝ) - 1 / 2 ≤ 3 / 8 := by linarith
  have hcf_bd : (cornerF (t - (k : ℝ) - 1 / 2) + (t - (k : ℝ) - 1 / 2)) / 2 < 7 / 16 ∧
      (cornerF (t - (k : ℝ) - 1 / 2) - (t - (k : ℝ) - 1 / 2)) / 2 < 7 / 16 ∧
      0 ≤ (cornerF (t - (k : ℝ) - 1 / 2) + (t - (k : ℝ) - 1 / 2)) / 2 ∧
      0 ≤ (cornerF (t - (k : ℝ) - 1 / 2) - (t - (k : ℝ) - 1 / 2)) / 2 := by
    set s := t - (k : ℝ) - 1 / 2
    have hge := abs_le_cornerF s
    have hge1 : 0 ≤ (cornerF s + s) / 2 := by linarith [(abs_le.mp hge).1]
    have hge2 : 0 ≤ (cornerF s - s) / 2 := by linarith [(abs_le.mp hge).2]
    by_cases hq : |s| ≤ 1 / 4
    · have := cornerF_lt_three_eighths hq
      exact ⟨by linarith [(abs_le.mp hq).2], by linarith [(abs_le.mp hq).1], hge1, hge2⟩
    · push Not at hq
      have heq := cornerF_eq_abs hq.le
      rcases le_total 0 s with hsp | hsn
      · have : cornerF s = s := heq.trans (abs_of_nonneg hsp)
        exact ⟨by linarith, by linarith, hge1, hge2⟩
      · have : cornerF s = -s := heq.trans (abs_of_nonpos hsn)
        exact ⟨by linarith, by linarith, hge1, hge2⟩
  rcases hcases with hstr | hlt | hrt
  · rw [tileCurve_straight v d k t hstr]
    generalize hdir : d (k - 1) = dir
    fin_cases dir <;>
      (simp [inCornerBox, ptR, dirVecR, dirVec]; rw [abs_lt]; constructor <;> linarith)
  · dsimp only [tileCurve]; rw [hlt]
    generalize hdir : d (k - 1) = dir
    fin_cases dir <;>
      (simp [inCornerBox, ptR, dirVecR, dirVec];
       constructor <;> rw [abs_lt] <;> constructor <;> linarith)
  · dsimp only [tileCurve]; rw [hrt]
    generalize hdir : d (k - 1) = dir
    fin_cases dir <;>
      (simp [inCornerBox, ptR, dirVecR, dirVec];
       constructor <;> rw [abs_lt] <;> constructor <;> linarith)

/-- Inclusion 2: `Set.range (unitCurve v d) ⊆ frontier (smoothDomain S v d)`. -/
lemma range_unitCurve_subset_frontier_smoothDomain {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) :
    Set.range (unitCurve v d) ⊆ frontier (smoothDomain S v d) := by
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  rintro _ ⟨t, rfl⟩
  let k : ℤ := ⌊t⌋
  have hlo : (k : ℝ) ≤ t := Int.floor_le t
  have hhi : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  -- Helper: any straight boundary point `p = ptR (v m) + s • dirVecR (d (m - 1))` with `-5/8 < s < -3/8`
  -- lies outside all 3/8-boxes and is in `frontier (smoothDomain S v d)`.
  have hmid_frontier : ∀ (m : ℤ) (s : ℝ), -5 / 8 < s → s < -3 / 8 →
      ptR (v m) + s • dirVecR (d (m - 1)) ∈ frontier (smoothDomain S v d) := by
    intro m s hs1 hs2
    set p := ptR (v m) + s • dirVecR (d (m - 1))
    have h1d_gap : ∀ (a b : ℤ) (u : ℝ), -5 / 8 < u → u < -3 / 8 → 3 / 8 < |(a : ℝ) + u - (b : ℝ)| := by
      intro a b u hu1 hu2
      have hdiff : (a : ℝ) + u - (b : ℝ) = ((a - b : ℤ) : ℝ) + u := by push_cast; ring
      rw [hdiff]
      by_cases hle : a - b ≤ 0
      · have hle' : ((a - b : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hge : (1 : ℤ) ≤ a - b := by omega
        have hge' : (1 : ℝ) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)]; linarith
    have h1d_gap' : ∀ (a b : ℤ) (u : ℝ), -5 / 8 < u → u < -3 / 8 → 3 / 8 < |(a : ℝ) - u - (b : ℝ)| := by
      intro a b u hu1 hu2
      have := h1d_gap (a + 1) b (-1 - u) (by linarith) (by linarith)
      have heq' : ((a + 1 : ℤ) : ℝ) + (-1 - u) - (b : ℝ) = (a : ℝ) - u - (b : ℝ) := by push_cast; ring
      rwa [heq'] at this
    have hp_out : ∀ (ε : ℝ) (j : ℤ),
        3 / 8 ≤ |(ptR (v m) + s • dirVecR (d (m - 1)) + ε • rotLeft (dirVecR (d (m - 1)))) 0 - ((v j).1 : ℝ)| ∨
        3 / 8 ≤ |(ptR (v m) + s • dirVecR (d (m - 1)) + ε • rotLeft (dirVecR (d (m - 1)))) 1 - ((v j).2 : ℝ)| := by
      intro ε j
      generalize hdir : d (m - 1) = dir
      fin_cases dir
      · left; simp [ptR, dirVecR, rotLeft, dirVec]
        exact (h1d_gap (v m).1 (v j).1 s hs1 hs2).le
      · right; simp [ptR, dirVecR, rotLeft, dirVec]
        exact (h1d_gap (v m).2 (v j).2 s hs1 hs2).le
      · left; simp [ptR, dirVecR, rotLeft, dirVec]
        have : ((v m).1 : ℝ) + -s - ((v j).1 : ℝ) = ((v m).1 : ℝ) - s - ((v j).1 : ℝ) := by ring
        rw [this]; exact (h1d_gap' (v m).1 (v j).1 s hs1 hs2).le
      · right; simp [ptR, dirVecR, rotLeft, dirVec]
        have : ((v m).2 : ℝ) + -s - ((v j).2 : ℝ) = ((v m).2 : ℝ) - s - ((v j).2 : ℝ) := by ring
        rw [this]; exact (h1d_gap' (v m).2 (v j).2 s hs1 hs2).le
    have hb := hbdy (m - 1)
    have hprev : v (m - 1) = subPt (v m) (dirVec (d (m - 1))) := by
      have hs := hv_succ (m - 1); rw [show m - 1 + 1 = m by omega] at hs
      have hx' := congrArg Prod.fst hs; have hy' := congrArg Prod.snd hs
      dsimp [addPt] at hx' hy'; exact Prod.ext (by dsimp [subPt]; omega) (by dsimp [subPt]; omega)
    rw [hprev] at hb
    have hnot_V : p ∉ smoothDomain S v d := by
      rw [hloc.2.2 p (fun j _ => by simpa [p] using hp_out 0 j)]
      intro hsh
      have hp_in_R : ptR (v m) + s • dirVecR (d (m - 1)) ∈
          closedCell (rightCell (subPt (v m) (dirVec (d (m - 1)))) (d (m - 1))) := by
        generalize hdir : d (m - 1) = dir
        fin_cases dir <;>
          (simp [closedCell, rightCell, subPt, dirVec, ptR, dirVecR];
           repeat' constructor <;> linarith)
      exact hb.2 (hsh _ hp_in_R)
    refine ⟨?_, fun hint => hnot_V (interior_subset hint)⟩
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let ε : ℝ := min (δ / 2) (1 / 8)
    have hε : 0 < ε := lt_min (by positivity) (by norm_num)
    let q : ℝ² := p + ε • rotLeft (dirVecR (d (m - 1)))
    have hnorm1 : ‖rotLeft (dirVecR (d (m - 1)))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, rotLeft_inner_self, Real.sqrt_one]
    have hdist_pq : dist p q < δ := by
      rw [dist_comm, dist_eq_norm, show q - p = ε • rotLeft (dirVecR (d (m - 1))) from add_sub_cancel_left p _,
        norm_smul, Real.norm_of_nonneg hε.le, hnorm1, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨q, ?_, hdist_pq⟩
    rw [hloc.2.2 q (fun j _ => hp_out ε j)]
    intro c hc
    have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hc_eq : c = leftCell (subPt (v m) (dirVec (d (m - 1)))) (d (m - 1)) := by
      dsimp only [q, p] at hc
      generalize hdir : d (m - 1) = dir at hc ⊢
      fin_cases dir <;>
        (simp [closedCell, leftCell, subPt, dirVec, ptR, dirVecR, rotLeft] at hc ⊢;
         rcases hc with ⟨hc1, hc2, hc3, hc4⟩;
         apply Prod.ext
         · have h1 : c.1 < (v m).1 + 1 := by exact_mod_cast (show (c.1 : ℝ) < ((v m).1 : ℝ) + 1 by linarith)
           have h2 : (v m).1 - 1 < c.1 + 1 := by exact_mod_cast (show ((v m).1 : ℝ) - 1 < (c.1 : ℝ) + 1 by linarith)
           try (have h3 : c.1 < (v m).1 := by exact_mod_cast (show (c.1 : ℝ) < ((v m).1 : ℝ) by linarith))
           try (have h4 : (v m).1 < c.1 + 1 := by exact_mod_cast (show ((v m).1 : ℝ) < (c.1 : ℝ) + 1 by linarith))
           omega
         · have h1 : c.2 < (v m).2 + 1 := by exact_mod_cast (show (c.2 : ℝ) < ((v m).2 : ℝ) + 1 by linarith)
           have h2 : (v m).2 - 1 < c.2 + 1 := by exact_mod_cast (show ((v m).2 : ℝ) - 1 < (c.2 : ℝ) + 1 by linarith)
           try (have h3 : c.2 < (v m).2 := by exact_mod_cast (show (c.2 : ℝ) < ((v m).2 : ℝ) by linarith))
           try (have h4 : (v m).2 < c.2 + 1 := by exact_mod_cast (show ((v m).2 : ℝ) < (c.2 : ℝ) + 1 by linarith))
           omega)
    rw [hc_eq]; exact hb.1
  by_cases hmid : t < (k : ℝ) + 1 / 8
  · rw [unitCurve_near_int hv_succ k (by linarith) (by linarith)]
    exact hmid_frontier k (t - (k : ℝ) - 1 / 2) (by linarith) (by linarith)
  · push Not at hmid
    by_cases hmid2 : (k : ℝ) + 7 / 8 < t
    · rw [unitCurve_near_int hv_succ (k + 1) (by push_cast; linarith) (by push_cast; linarith)]
      exact hmid_frontier (k + 1) (t - ((k + 1 : ℤ) : ℝ) - 1 / 2)
        (by push_cast; linarith) (by push_cast; linarith)
    · push Not at hmid2
      rw [unitCurve_on_tile k hlo hhi]
      have hbox716 : inCornerBox (v k) (7 / 16) (tileCurve v d k t) :=
        tileCurve_in_box716 v d k (bdy_turn_cases hpf hv_succ hbdy k) hmid hmid2
      rcases bdy_turn_cases hpf hv_succ hbdy k with hstr | hlt | hrt
      · have hagree_str : ∀ y, inCornerBox (v k) (7 / 16) y →
            (y ∈ smoothDomain S v d ↔ 0 < @inner ℝ ℝ² _ (y - ptR (v k)) (rotLeft (dirVecR (d (k - 1))))) := by
          intro y hyb
          have hy_half : inCornerBox (v k) (1 / 2) y := inCornerBox_mono (by norm_num) hyb
          have hout : ∀ j : ℤ, d j ≠ d (j - 1) →
              3 / 8 ≤ |y 0 - ((v j).1 : ℝ)| ∨ 3 / 8 ≤ |y 1 - ((v j).2 : ℝ)| := by
            intro j hne
            by_contra hlt_j; push Not at hlt_j
            have hveq := eq_of_inCornerBox_half hy_half (inCornerBox_mono (by norm_num) ⟨hlt_j.1, hlt_j.2⟩)
            obtain ⟨hd1, hd2⟩ := dirs_eq_of_v_eq hd_per hv_inj hveq
            exact hne (hd1.symm.trans (hstr.trans hd2))
          rw [hloc.2.2 y hout, (inSharpInt_in_cornerBox hpf hv_succ hbdy k hy_half).1 hstr]
        rw [tileCurve_straight v d k t hstr] at hbox716 ⊢
        set p := ptR (v k) + (t - (k : ℝ) - 1 / 2) • dirVecR (d (k - 1))
        have hbox_p : inCornerBox (v k) (7 / 16) p := hbox716
        have hp_inner0 : @inner ℝ ℝ² _ (p - ptR (v k)) (rotLeft (dirVecR (d (k - 1)))) = 0 := by
          dsimp [p]; rw [add_sub_cancel_left, inner_smul_left, dirVecR_inner_rotLeft]; simp
        have hnot_V : p ∉ smoothDomain S v d := by
          rw [hagree_str p hbox_p, hp_inner0]; norm_num
        refine ⟨?_, fun hint => hnot_V (interior_subset hint)⟩
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp (isOpen_inCornerBox (v k) (7 / 16)) p hbox_p
        let ε : ℝ := min (δ / 2) (δ1 / 2)
        have hε : 0 < ε := lt_min (by positivity) (by positivity)
        let q : ℝ² := p + ε • rotLeft (dirVecR (d (k - 1)))
        have hnorm1 : ‖rotLeft (dirVecR (d (k - 1)))‖ = 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, rotLeft_inner_self, Real.sqrt_one]
        have hdist_pq : dist p q = ε := by
          rw [dist_comm, dist_eq_norm, show q - p = ε • rotLeft (dirVecR (d (k - 1))) from add_sub_cancel_left p _,
            norm_smul, Real.norm_of_nonneg hε.le, hnorm1, mul_one]
        refine ⟨q, ?_, by rw [hdist_pq]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
        have hq_box : inCornerBox (v k) (7 / 16) q :=
          hball1 (by rw [Metric.mem_ball, dist_comm, hdist_pq]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
        rw [hagree_str q hq_box]
        rw [show q - ptR (v k) = (p - ptR (v k)) + ε • rotLeft (dirVecR (d (k - 1))) by dsimp [q]; abel,
          inner_add_left, hp_inner0, zero_add, inner_smul_left, rotLeft_inner_self]
        simpa using hε
      · have ht : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := Or.inl hlt
        rw [frontier_smoothDomain_turn_iff hpf hd_per hv_succ hbdy hv_inj k hbox716 ht]
        set s := t - (k : ℝ) - 1 / 2
        set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
        set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
        have hdiff : tileCurve v d k t - ptR (v k) = (s / 2) • u_sum + (cornerF s / 2) • u_sub := by
          dsimp [tileCurve, s, u_sum, u_sub]; rw [add_assoc, add_sub_cancel_left]
        have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by rw [real_inner_comm]; exact turn_inner_sum_sub ht
        have hs_in : @inner ℝ ℝ² _ (tileCurve v d k t - ptR (v k)) u_sum = s := by
          rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_self ht, hzero]; simp only [RCLike.conj_to_real]; ring
        have hr_in : @inner ℝ ℝ² _ (tileCurve v d k t - ptR (v k)) u_sub = cornerF s := by
          rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_sub ht, turn_inner_sub_self ht]; simp only [RCLike.conj_to_real]; ring
        rw [hs_in, hr_in]
      · have ht : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 := Or.inr hrt
        rw [frontier_smoothDomain_turn_iff hpf hd_per hv_succ hbdy hv_inj k hbox716 ht]
        set s := t - (k : ℝ) - 1 / 2
        set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
        set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
        have hdiff : tileCurve v d k t - ptR (v k) = (s / 2) • u_sum + (cornerF s / 2) • u_sub := by
          dsimp [tileCurve, s, u_sum, u_sub]; rw [add_assoc, add_sub_cancel_left]
        have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by rw [real_inner_comm]; exact turn_inner_sum_sub ht
        have hs_in : @inner ℝ ℝ² _ (tileCurve v d k t - ptR (v k)) u_sum = s := by
          rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_self ht, hzero]; simp only [RCLike.conj_to_real]; ring
        have hr_in : @inner ℝ ℝ² _ (tileCurve v d k t - ptR (v k)) u_sub = cornerF s := by
          rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
            turn_inner_sum_sub ht, turn_inner_sub_self ht]; simp only [RCLike.conj_to_real]; ring
        rw [hs_in, hr_in]

/-- Frontier of `smoothDomain S v d` equals `Set.range (circleCurve L v d)`! -/
theorem frontier_smoothDomain_eq {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir} (hL : 4 ≤ L)
    (hv_per : ∀ k, v (k + L) = v k) (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (hbdy_all : ∀ w dir, isBdyEdge S w dir ↔ ∃ k : ℤ, 0 ≤ k ∧ k < L ∧ v k = w ∧ d k = dir) :
    frontier (smoothDomain S v d) = Set.range (circleCurve L v d) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrange_eq : Set.range (circleCurve L v d) = Set.range (unitCurve v d) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp ((2 * Real.pi / (L : ℝ)) * t), ?_⟩
      rw [circleCurve_exp hv_per hd_per]
      congr 1; field_simp [Real.two_pi_pos.ne', hLpos.ne']
  rw [hrange_eq]
  exact Set.Subset.antisymm
    (frontier_smoothDomain_subset_range hpf hd_per hv_succ hbdy hv_inj hbdy_all)
    (range_unitCurve_subset_frontier_smoothDomain hpf hd_per hv_succ hbdy hv_inj)

/-- Helper: 1D convexity preserving distance `≥ 3/8` from any integer when moving from `r` to `⌊r⌋ + 1/2`. -/
lemma abs_sub_int_seg_ge {r : ℝ} {u : ℤ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hge : 3 / 8 ≤ |r - (u : ℝ)|) :
    3 / 8 ≤ |((1 - t) * r + t * ((⌊r⌋ : ℝ) + 1 / 2)) - (u : ℝ)| := by
  have hlo : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
  have hhi : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  by_cases hle : u ≤ ⌊r⌋
  · have hu : (u : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast hle
    have hr : 3 / 8 ≤ r - (u : ℝ) := by rwa [abs_of_nonneg (by linarith)] at hge
    have hc : 3 / 8 ≤ ((⌊r⌋ : ℝ) + 1 / 2) - (u : ℝ) := by linarith
    have hval : 3 / 8 ≤ ((1 - t) * r + t * ((⌊r⌋ : ℝ) + 1 / 2)) - (u : ℝ) := by nlinarith
    rw [abs_of_nonneg (by linarith)]; exact hval
  · have hge_u : ⌊r⌋ + 1 ≤ u := by omega
    have hu : (⌊r⌋ : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hge_u
    have hr : 3 / 8 ≤ (u : ℝ) - r := by
      have : r - (u : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos this] at hge; linarith
    have hc : 3 / 8 ≤ (u : ℝ) - ((⌊r⌋ : ℝ) + 1 / 2) := by linarith
    have hval : 3 / 8 ≤ (u : ℝ) - ((1 - t) * r + t * ((⌊r⌋ : ℝ) + 1 / 2)) := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Helper: straight segment path in `ℝ²` joining `a` to `b` inside `V`. -/
lemma joinedIn_of_seg {V : Set ℝ²} {a b : ℝ²}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ V) :
    JoinedIn V a b := by
  refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩,
    by simp, by simp⟩, fun t => hseg (t : ℝ) t.2⟩

/-- Helper: from any point in `smoothDomain S v d` inside a 90-degree turn box `inCornerBox (v k) (7/16)`,
a straight push along `±(u_out - u_in)` reaches a point `x1 ∈ smoothDomain S v d` outside ALL
turn `3/8`-boxes! -/
lemma smoothDomain_turn_push {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (k : ℤ) {x : ℝ²} (hxV : x ∈ smoothDomain S v d)
    (hbox : inCornerBox (v k) (7 / 16) x) (hne : d k ≠ d (k - 1)) :
    ∃ x1 : ℝ², JoinedIn (smoothDomain S v d) x x1 ∧ inSharpInt S x1 ∧
      (∀ j : ℤ, d j ≠ d (j - 1) →
        3 / 8 ≤ |x1 0 - ((v j).1 : ℝ)| ∨ 3 / 8 ≤ |x1 1 - ((v j).2 : ℝ)|) := by
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  have hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 :=
    (bdy_turn_cases hpf hv_succ hbdy k).resolve_left hne
  set u_sum := dirVecR (d k) + dirVecR (d (k - 1))
  set u_sub := dirVecR (d k) - dirVecR (d (k - 1))
  set s := @inner ℝ ℝ² _ (x - ptR (v k)) u_sum
  set r := @inner ℝ ℝ² _ (x - ptR (v k)) u_sub
  have hpert : ∀ μ : ℝ,
      @inner ℝ ℝ² _ ((x + μ • u_sub) - ptR (v k)) u_sum = s ∧
      @inner ℝ ℝ² _ ((x + μ • u_sub) - ptR (v k)) u_sub = r + 2 * μ := by
    intro μ
    have hzero : @inner ℝ ℝ² _ u_sub u_sum = 0 := by rw [real_inner_comm]; exact turn_inner_sum_sub hturn
    rw [show x + μ • u_sub - ptR (v k) = (x - ptR (v k)) + μ • u_sub by abel]
    exact ⟨by rw [inner_add_left, inner_smul_left, hzero]; simp [s],
           by rw [inner_add_left, inner_smul_left, turn_inner_sub_self hturn]; simp [r]; ring⟩
  have hout_all : ∀ y : ℝ², inCornerBox (v k) (7 / 16) y →
      (3 / 8 ≤ |y 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |y 1 - ((v k).2 : ℝ)|) →
      ∀ j : ℤ, d j ≠ d (j - 1) → 3 / 8 ≤ |y 0 - ((v j).1 : ℝ)| ∨ 3 / 8 ≤ |y 1 - ((v j).2 : ℝ)| := by
    intro y hyb hyge j _
    by_cases hveq : v j = v k
    · rwa [hveq]
    · by_contra hlt; push Not at hlt
      exact hveq (eq_of_inCornerBox_half (inCornerBox_mono (by norm_num) ⟨hlt.1, hlt.2⟩)
        (inCornerBox_mono (by norm_num) hyb))
  rcases hturn with hlt | hrt
  · have hcond : cornerF s < r := (hloc.1 k x hbox hlt).mp hxV
    have hr_gt_abs : |s| < r := lt_of_le_of_lt (abs_le_cornerF s) hcond
    have hXpos : 0 < (r - s) / 2 := by linarith [(abs_lt.mp hr_gt_abs).2]
    have hYpos : 0 < (r + s) / 2 := by linarith [(abs_lt.mp hr_gt_abs).1]
    have hXY_lt : (r - s) / 2 < 7 / 16 ∧ (r + s) / 2 < 7 / 16 := by
      rcases turn_coords_abs_eq (Or.inl hlt) (v k) x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change |(r - s) / 2| = |x 0 - ((v k).1 : ℝ)| at h1
        change |(r + s) / 2| = |x 1 - ((v k).2 : ℝ)| at h2
        rw [abs_of_pos hXpos] at h1; rw [abs_of_pos hYpos] at h2
        exact ⟨by linarith [hbox.1], by linarith [hbox.2]⟩
      · change |(r - s) / 2| = |x 1 - ((v k).2 : ℝ)| at h1
        change |(r + s) / 2| = |x 0 - ((v k).1 : ℝ)| at h2
        rw [abs_of_pos hXpos] at h1; rw [abs_of_pos hYpos] at h2
        exact ⟨by linarith [hbox.2], by linarith [hbox.1]⟩
    let μ : ℝ := max 0 (13 / 32 - max ((r - s) / 2) ((r + s) / 2))
    have hμ0 : 0 ≤ μ := le_max_left _ _
    let x1 : ℝ² := x + μ • u_sub
    have hbox_seg : ∀ t ∈ Icc (0 : ℝ) 1, inCornerBox (v k) (7 / 16) ((1 - t) • x + t • x1) := by
      intro t ht
      have heq : (1 - t) • x + t • x1 = x + (t * μ) • u_sub := by
        dsimp [x1]; rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; simp
      rw [heq]
      have h1 : (r + 2 * (t * μ) - s) / 2 = (r - s) / 2 + t * μ := by ring
      have h2 : (r + 2 * (t * μ) + s) / 2 = (r + s) / 2 + t * μ := by ring
      have hbd1 : 0 < (r - s) / 2 + t * μ ∧ (r - s) / 2 + t * μ < 7 / 16 := by
        refine ⟨by nlinarith [ht.1], ?_⟩
        by_cases hm : 13 / 32 ≤ max ((r - s) / 2) ((r + s) / 2)
        · have hμz : μ = 0 := max_eq_left (by linarith)
          rw [hμz]; linarith [hXY_lt.1]
        · have hμe : μ = 13 / 32 - max ((r - s) / 2) ((r + s) / 2) := max_eq_right (by linarith)
          have hle : (r - s) / 2 ≤ max ((r - s) / 2) ((r + s) / 2) := le_max_left _ _
          nlinarith [ht.2]
      have hbd2 : 0 < (r + s) / 2 + t * μ ∧ (r + s) / 2 + t * μ < 7 / 16 := by
        refine ⟨by nlinarith [ht.1], ?_⟩
        by_cases hm : 13 / 32 ≤ max ((r - s) / 2) ((r + s) / 2)
        · have hμz : μ = 0 := max_eq_left (by linarith)
          rw [hμz]; linarith [hXY_lt.2]
        · have hμe : μ = 13 / 32 - max ((r - s) / 2) ((r + s) / 2) := max_eq_right (by linarith)
          have hle : (r + s) / 2 ≤ max ((r - s) / 2) ((r + s) / 2) := le_max_right _ _
          nlinarith [ht.2]
      have htc := turn_coords_abs_eq (Or.inl hlt) (v k) (x + (t * μ) • u_sub)
      dsimp only at htc
      rw [show @inner ℝ ℝ² _ (x + (t * μ) • u_sub - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))) = s
            from (hpert (t * μ)).1,
          show @inner ℝ ℝ² _ (x + (t * μ) • u_sub - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) = r + 2 * (t * μ)
            from (hpert (t * μ)).2, h1, h2, abs_of_pos hbd1.1, abs_of_pos hbd2.1] at htc
      rcases htc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hseg_join : JoinedIn (smoothDomain S v d) x x1 := by
      refine joinedIn_of_seg fun t ht => ?_
      have hbt := hbox_seg t ht
      refine (hloc.1 k _ hbt hlt).mpr ?_
      have heq : (1 - t) • x + t • x1 = x + (t * μ) • u_sub := by
        dsimp [x1]; rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; simp
      rw [heq]
      change cornerF (@inner ℝ ℝ² _ (x + (t * μ) • u_sub - ptR (v k)) u_sum) <
        @inner ℝ ℝ² _ (x + (t * μ) • u_sub - ptR (v k)) u_sub
      rw [(hpert (t * μ)).1, (hpert (t * μ)).2]
      nlinarith [ht.1]
    have hx1_box : inCornerBox (v k) (7 / 16) x1 := by
      simpa using hbox_seg 1 ⟨zero_le_one, le_refl _⟩
    have hx1_ge : 3 / 8 ≤ |x1 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x1 1 - ((v k).2 : ℝ)| := by
      have htc := turn_coords_abs_eq (Or.inl hlt) (v k) x1
      dsimp only at htc
      rw [show @inner ℝ ℝ² _ (x1 - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))) = s from (hpert μ).1,
          show @inner ℝ ℝ² _ (x1 - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) = r + 2 * μ from (hpert μ).2] at htc
      have h1 : (r + 2 * μ - s) / 2 = (r - s) / 2 + μ := by ring
      have h2 : (r + 2 * μ + s) / 2 = (r + s) / 2 + μ := by ring
      have hp1 : 0 < (r - s) / 2 + μ := by linarith
      have hp2 : 0 < (r + s) / 2 + μ := by linarith
      rw [h1, h2, abs_of_pos hp1, abs_of_pos hp2] at htc
      have hmax_ge : 13 / 32 ≤ (r - s) / 2 + μ ∨ 13 / 32 ≤ (r + s) / 2 + μ := by
        have hle : 13 / 32 - max ((r - s) / 2) ((r + s) / 2) ≤ μ := le_max_right _ _
        rcases le_total ((r - s) / 2) ((r + s) / 2) with h | h
        · right; rw [max_eq_right h] at hle; linarith
        · left; rw [max_eq_left h] at hle; linarith
      rcases hmax_ge with ha | hb <;> rcases htc with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left; linarith
      · right; linarith
      · right; linarith
      · left; linarith
    have hx1_out := hout_all x1 hx1_box hx1_ge
    exact ⟨x1, hseg_join, (hloc.2.2 x1 hx1_out).mp hseg_join.target_mem, hx1_out⟩
  · have hcond : r < cornerF s := (hloc.2.1 k x hbox hrt).mp hxV
    have hXY_bd : -7 / 16 < (r - s) / 2 ∧ (r - s) / 2 < 7 / 16 ∧
        -7 / 16 < (r + s) / 2 ∧ (r + s) / 2 < 7 / 16 := by
      rcases turn_coords_abs_eq (Or.inr hrt) (v k) x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change |(r - s) / 2| = |x 0 - ((v k).1 : ℝ)| at h1
        change |(r + s) / 2| = |x 1 - ((v k).2 : ℝ)| at h2
        have b1 := abs_lt.mp (by rw [h1]; exact hbox.1)
        have b2 := abs_lt.mp (by rw [h2]; exact hbox.2)
        exact ⟨by linarith [b1.1], b1.2, by linarith [b2.1], b2.2⟩
      · change |(r - s) / 2| = |x 1 - ((v k).2 : ℝ)| at h1
        change |(r + s) / 2| = |x 0 - ((v k).1 : ℝ)| at h2
        have b1 := abs_lt.mp (by rw [h1]; exact hbox.2)
        have b2 := abs_lt.mp (by rw [h2]; exact hbox.1)
        exact ⟨by linarith [b1.1], b1.2, by linarith [b2.1], b2.2⟩
    let μ : ℝ := max 0 (min ((r - s) / 2) ((r + s) / 2) + 13 / 32)
    have hμ0 : 0 ≤ μ := le_max_left _ _
    let x1 : ℝ² := x + (-μ) • u_sub
    have hbox_seg : ∀ t ∈ Icc (0 : ℝ) 1, inCornerBox (v k) (7 / 16) ((1 - t) • x + t • x1) := by
      intro t ht
      have heq : (1 - t) • x + t • x1 = x + (-(t * μ)) • u_sub := by
        dsimp [x1]; rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; simp
      rw [heq]
      have h1 : (r + 2 * (-(t * μ)) - s) / 2 = (r - s) / 2 - t * μ := by ring
      have h2 : (r + 2 * (-(t * μ)) + s) / 2 = (r + s) / 2 - t * μ := by ring
      have hbd1 : |(r - s) / 2 - t * μ| < 7 / 16 := by
        rw [abs_lt]; refine ⟨?_, by nlinarith [ht.1, hXY_bd.2.1]⟩
        by_cases hm : min ((r - s) / 2) ((r + s) / 2) + 13 / 32 ≤ 0
        · have hμz : μ = 0 := max_eq_left hm
          rw [hμz]; linarith [hXY_bd.1]
        · have hμe : μ = min ((r - s) / 2) ((r + s) / 2) + 13 / 32 := max_eq_right (by linarith)
          have hle : min ((r - s) / 2) ((r + s) / 2) ≤ (r - s) / 2 := min_le_left _ _
          nlinarith [ht.2]
      have hbd2 : |(r + s) / 2 - t * μ| < 7 / 16 := by
        rw [abs_lt]; refine ⟨?_, by nlinarith [ht.1, hXY_bd.2.2.2]⟩
        by_cases hm : min ((r - s) / 2) ((r + s) / 2) + 13 / 32 ≤ 0
        · have hμz : μ = 0 := max_eq_left hm
          rw [hμz]; linarith [hXY_bd.2.2.1]
        · have hμe : μ = min ((r - s) / 2) ((r + s) / 2) + 13 / 32 := max_eq_right (by linarith)
          have hle : min ((r - s) / 2) ((r + s) / 2) ≤ (r + s) / 2 := min_le_right _ _
          nlinarith [ht.2]
      have htc := turn_coords_abs_eq (Or.inr hrt) (v k) (x + (-(t * μ)) • u_sub)
      dsimp only at htc
      rw [show @inner ℝ ℝ² _ (x + (-(t * μ)) • u_sub - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))) = s
            from (hpert (-(t * μ))).1,
          show @inner ℝ ℝ² _ (x + (-(t * μ)) • u_sub - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) = r + 2 * (-(t * μ))
            from (hpert (-(t * μ))).2, h1, h2] at htc
      rcases htc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by rw [← ha]; exact hbd1, by rw [← hb]; exact hbd2⟩
      · exact ⟨by rw [← hb]; exact hbd2, by rw [← ha]; exact hbd1⟩
    have hseg_join : JoinedIn (smoothDomain S v d) x x1 := by
      refine joinedIn_of_seg fun t ht => ?_
      have hbt := hbox_seg t ht
      refine (hloc.2.1 k _ hbt hrt).mpr ?_
      have heq : (1 - t) • x + t • x1 = x + (-(t * μ)) • u_sub := by
        dsimp [x1]; rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; simp
      rw [heq]
      change @inner ℝ ℝ² _ (x + (-(t * μ)) • u_sub - ptR (v k)) u_sub <
        cornerF (@inner ℝ ℝ² _ (x + (-(t * μ)) • u_sub - ptR (v k)) u_sum)
      rw [(hpert (-(t * μ))).1, (hpert (-(t * μ))).2]
      nlinarith [ht.1]
    have hx1_box : inCornerBox (v k) (7 / 16) x1 := by
      simpa using hbox_seg 1 ⟨zero_le_one, le_refl _⟩
    have hx1_ge : 3 / 8 ≤ |x1 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x1 1 - ((v k).2 : ℝ)| := by
      have htc := turn_coords_abs_eq (Or.inr hrt) (v k) x1
      dsimp only at htc
      rw [show @inner ℝ ℝ² _ (x1 - ptR (v k)) (dirVecR (d k) + dirVecR (d (k - 1))) = s from (hpert (-μ)).1,
          show @inner ℝ ℝ² _ (x1 - ptR (v k)) (dirVecR (d k) - dirVecR (d (k - 1))) = r + 2 * (-μ) from (hpert (-μ)).2] at htc
      have h1 : (r + 2 * (-μ) - s) / 2 = (r - s) / 2 - μ := by ring
      have h2 : (r + 2 * (-μ) + s) / 2 = (r + s) / 2 - μ := by ring
      rw [h1, h2] at htc
      have hmin_le : (r - s) / 2 - μ ≤ -13 / 32 ∨ (r + s) / 2 - μ ≤ -13 / 32 := by
        have hle : min ((r - s) / 2) ((r + s) / 2) + 13 / 32 ≤ μ := le_max_right _ _
        rcases le_total ((r - s) / 2) ((r + s) / 2) with h | h
        · left; rw [min_eq_left h] at hle; linarith
        · right; rw [min_eq_right h] at hle; linarith
      rcases hmin_le with ha | hb <;> rcases htc with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left; rw [← c1, abs_of_nonpos (by linarith)]; linarith
      · right; rw [← c1, abs_of_nonpos (by linarith)]; linarith
      · right; rw [← c2, abs_of_nonpos (by linarith)]; linarith
      · left; rw [← c2, abs_of_nonpos (by linarith)]; linarith
    have hx1_out := hout_all x1 hx1_box hx1_ge
    exact ⟨x1, hseg_join, (hloc.2.2 x1 hx1_out).mp hseg_join.target_mem, hx1_out⟩

/-- `smoothDomain S v d` is connected (in fact path-connected) whenever `S` is nonempty and 4-connected! -/
theorem isConnected_smoothDomain {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (hne : S.Nonempty)
    (hS_conn : ∀ p ∈ S, ∀ q ∈ S, Reach4 S p q) :
    IsConnected (smoothDomain S v d) := by
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  -- Helper: any integer-plus-half coordinate is ≥ 1/2 from every integer.
  have hhalf_ge : ∀ a u : ℤ, 3 / 8 ≤ |((a : ℝ) + 1 / 2) - (u : ℝ)| := by
    intro a u
    have hdiff : ((a : ℝ) + 1 / 2) - (u : ℝ) = ((a - u : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    rw [hdiff]
    by_cases hle : 0 ≤ a - u
    · have : (0 : ℝ) ≤ ((a - u : ℤ) : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : a - u ≤ -1 := by omega
      have : ((a - u : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  -- 1. Every cell center of S lies in V₀.
  have hcenter_mem : ∀ c ∈ S, cellCenter c ∈ smoothDomain S v d := by
    intro c hcS
    rw [hloc.2.2 (cellCenter c) (fun k _ => Or.inl (by simpa [cellCenter] using hhalf_ge c.1 (v k).1))]
    intro c' hc'
    simp only [closedCell, cellCenter, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc'
    have h1 : c'.1 = c.1 := by
      have ha : c'.1 < c.1 + 1 := by exact_mod_cast (show (c'.1 : ℝ) < (c.1 : ℝ) + 1 by linarith)
      have hb : c.1 < c'.1 + 1 := by exact_mod_cast (show (c.1 : ℝ) < (c'.1 : ℝ) + 1 by linarith)
      omega
    have h2 : c'.2 = c.2 := by
      have ha : c'.2 < c.2 + 1 := by exact_mod_cast (show (c'.2 : ℝ) < (c.2 : ℝ) + 1 by linarith)
      have hb : c.2 < c'.2 + 1 := by exact_mod_cast (show (c.2 : ℝ) < (c'.2 : ℝ) + 1 by linarith)
      omega
    rw [show c' = c from Prod.ext h1 h2]; exact hcS
  -- 2. Any two 4-adjacent cell centers in S are JoinedIn V₀ by a straight segment!
  have hadj_joined : ∀ c1 c2 : ℤ × ℤ, c1 ∈ S → c2 ∈ S → adj4 c1 c2 →
      JoinedIn (smoothDomain S v d) (cellCenter c1) (cellCenter c2) := by
    intro c1 c2 hc1 hc2 hadj
    refine joinedIn_of_seg fun t ht => ?_
    set y := (1 - t) • cellCenter c1 + t • cellCenter c2
    have hy0 : y 0 = (1 - t) * ((c1.1 : ℝ) + 1 / 2) + t * ((c2.1 : ℝ) + 1 / 2) := by
      simp [y, cellCenter]
    have hy1 : y 1 = (1 - t) * ((c1.2 : ℝ) + 1 / 2) + t * ((c2.2 : ℝ) + 1 / 2) := by
      simp [y, cellCenter]
    rcases hadj with ⟨hx_eq, hy_diff⟩ | ⟨hy_eq, hx_diff⟩
    · have hy0_const : y 0 = (c1.1 : ℝ) + 1 / 2 := by rw [hy0, hx_eq]; ring
      rw [hloc.2.2 y (fun k _ => Or.inl (by rw [hy0_const]; exact hhalf_ge c1.1 (v k).1))]
      intro c' hc'
      have hc'1 : c'.1 = c1.1 := by
        have ha : c'.1 < c1.1 + 1 := by exact_mod_cast (show (c'.1 : ℝ) < (c1.1 : ℝ) + 1 by linarith [hc'.1, hy0_const])
        have hb : c1.1 < c'.1 + 1 := by exact_mod_cast (show (c1.1 : ℝ) < (c'.1 : ℝ) + 1 by linarith [hc'.2.1, hy0_const])
        omega
      rcases hy_diff with h | h
      · have hmin : (c2.2 : ℝ) + 1 / 2 ≤ y 1 := by
          have : (c1.2 : ℝ) = (c2.2 : ℝ) + 1 := by exact_mod_cast (show c1.2 = c2.2 + 1 by omega)
          rw [hy1, this]; nlinarith [ht.1, ht.2]
        have hmax : y 1 ≤ (c2.2 : ℝ) + 3 / 2 := by
          have : (c1.2 : ℝ) = (c2.2 : ℝ) + 1 := by exact_mod_cast (show c1.2 = c2.2 + 1 by omega)
          rw [hy1, this]; nlinarith [ht.1, ht.2]
        have hge : c2.2 ≤ c'.2 := by
          have : c2.2 < c'.2 + 1 := by exact_mod_cast (show (c2.2 : ℝ) < (c'.2 : ℝ) + 1 by linarith [hc'.2.2.2])
          omega
        have hle : c'.2 ≤ c2.2 + 1 := by
          have : c'.2 < c2.2 + 2 := by exact_mod_cast (show (c'.2 : ℝ) < (c2.2 : ℝ) + 2 by linarith [hc'.2.2.1])
          omega
        have hcases : c'.2 = c2.2 ∨ c'.2 = c1.2 := by omega
        rcases hcases with h2 | h2
        · rw [show c' = c2 from Prod.ext (hc'1.trans hx_eq) h2]; exact hc2
        · rw [show c' = c1 from Prod.ext hc'1 h2]; exact hc1
      · have hmin : (c1.2 : ℝ) + 1 / 2 ≤ y 1 := by
          have : (c2.2 : ℝ) = (c1.2 : ℝ) + 1 := by exact_mod_cast (show c2.2 = c1.2 + 1 by omega)
          rw [hy1, this]; nlinarith [ht.1, ht.2]
        have hmax : y 1 ≤ (c1.2 : ℝ) + 3 / 2 := by
          have : (c2.2 : ℝ) = (c1.2 : ℝ) + 1 := by exact_mod_cast (show c2.2 = c1.2 + 1 by omega)
          rw [hy1, this]; nlinarith [ht.1, ht.2]
        have hge : c1.2 ≤ c'.2 := by
          have : c1.2 < c'.2 + 1 := by exact_mod_cast (show (c1.2 : ℝ) < (c'.2 : ℝ) + 1 by linarith [hc'.2.2.2])
          omega
        have hle : c'.2 ≤ c1.2 + 1 := by
          have : c'.2 < c1.2 + 2 := by exact_mod_cast (show (c'.2 : ℝ) < (c1.2 : ℝ) + 2 by linarith [hc'.2.2.1])
          omega
        have hcases : c'.2 = c1.2 ∨ c'.2 = c2.2 := by omega
        rcases hcases with h2 | h2
        · rw [show c' = c1 from Prod.ext hc'1 h2]; exact hc1
        · rw [show c' = c2 from Prod.ext (hc'1.trans hx_eq) h2]; exact hc2
    · have hy1_const : y 1 = (c1.2 : ℝ) + 1 / 2 := by rw [hy1, hy_eq]; ring
      rw [hloc.2.2 y (fun k _ => Or.inr (by rw [hy1_const]; exact hhalf_ge c1.2 (v k).2))]
      intro c' hc'
      have hc'2 : c'.2 = c1.2 := by
        have ha : c'.2 < c1.2 + 1 := by exact_mod_cast (show (c'.2 : ℝ) < (c1.2 : ℝ) + 1 by linarith [hc'.2.2.1, hy1_const])
        have hb : c1.2 < c'.2 + 1 := by exact_mod_cast (show (c1.2 : ℝ) < (c'.2 : ℝ) + 1 by linarith [hc'.2.2.2, hy1_const])
        omega
      rcases hx_diff with h | h
      · have hmin : (c2.1 : ℝ) + 1 / 2 ≤ y 0 := by
          have : (c1.1 : ℝ) = (c2.1 : ℝ) + 1 := by exact_mod_cast (show c1.1 = c2.1 + 1 by omega)
          rw [hy0, this]; nlinarith [ht.1, ht.2]
        have hmax : y 0 ≤ (c2.1 : ℝ) + 3 / 2 := by
          have : (c1.1 : ℝ) = (c2.1 : ℝ) + 1 := by exact_mod_cast (show c1.1 = c2.1 + 1 by omega)
          rw [hy0, this]; nlinarith [ht.1, ht.2]
        have hge : c2.1 ≤ c'.1 := by
          have : c2.1 < c'.1 + 1 := by exact_mod_cast (show (c2.1 : ℝ) < (c'.1 : ℝ) + 1 by linarith [hc'.2.1])
          omega
        have hle : c'.1 ≤ c2.1 + 1 := by
          have : c'.1 < c2.1 + 2 := by exact_mod_cast (show (c'.1 : ℝ) < (c2.1 : ℝ) + 2 by linarith [hc'.1])
          omega
        have hcases : c'.1 = c2.1 ∨ c'.1 = c1.1 := by omega
        rcases hcases with h1 | h1
        · rw [show c' = c2 from Prod.ext h1 (hc'2.trans hy_eq)]; exact hc2
        · rw [show c' = c1 from Prod.ext h1 hc'2]; exact hc1
      · have hmin : (c1.1 : ℝ) + 1 / 2 ≤ y 0 := by
          have : (c2.1 : ℝ) = (c1.1 : ℝ) + 1 := by exact_mod_cast (show c2.1 = c1.1 + 1 by omega)
          rw [hy0, this]; nlinarith [ht.1, ht.2]
        have hmax : y 0 ≤ (c1.1 : ℝ) + 3 / 2 := by
          have : (c2.1 : ℝ) = (c1.1 : ℝ) + 1 := by exact_mod_cast (show c2.1 = c1.1 + 1 by omega)
          rw [hy0, this]; nlinarith [ht.1, ht.2]
        have hge : c1.1 ≤ c'.1 := by
          have : c1.1 < c'.1 + 1 := by exact_mod_cast (show (c1.1 : ℝ) < (c'.1 : ℝ) + 1 by linarith [hc'.2.1])
          omega
        have hle : c'.1 ≤ c1.1 + 1 := by
          have : c'.1 < c1.1 + 2 := by exact_mod_cast (show (c'.1 : ℝ) < (c1.1 : ℝ) + 2 by linarith [hc'.1])
          omega
        have hcases : c'.1 = c1.1 ∨ c'.1 = c2.1 := by omega
        rcases hcases with h1 | h1
        · rw [show c' = c1 from Prod.ext h1 hc'2]; exact hc1
        · rw [show c' = c2 from Prod.ext h1 (hc'2.trans hy_eq)]; exact hc2
  -- 3. All cell centers of S are mutually JoinedIn V₀.
  have hcenters_joined : ∀ c1 ∈ S, ∀ c2 ∈ S,
      JoinedIn (smoothDomain S v d) (cellCenter c1) (cellCenter c2) := by
    have haux : ∀ p q, Reach4 S p q → JoinedIn (smoothDomain S v d) (cellCenter p) (cellCenter q) := by
      intro p q ⟨hp, hrt⟩
      induction hrt with
      | refl => exact JoinedIn.refl (hcenter_mem p hp)
      | tail _ hst ih => exact ih.trans (hadj_joined _ _ hst.1 hst.2.1 hst.2.2)
    exact fun c1 h1 c2 h2 => haux c1 c2 (hS_conn c1 h1 c2 h2)
  -- 4. Universal lemma: any x ∈ inSharpInt S outside all turn 3/8-boxes joins straight to cellCenter (⌊x 0⌋, ⌊x 1⌋)!
  have hjoin_out : ∀ x : ℝ², inSharpInt S x →
      (∀ k : ℤ, d k ≠ d (k - 1) → 3 / 8 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - ((v k).2 : ℝ)|) →
      ∃ c ∈ S, JoinedIn (smoothDomain S v d) x (cellCenter c) := by
    intro x hxsh hout
    let c : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)
    have hx_c : x ∈ closedCell c :=
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hcS : c ∈ S := hxsh c hx_c
    refine ⟨c, hcS, joinedIn_of_seg fun t ht => ?_⟩
    set y := (1 - t) • x + t • cellCenter c
    have hy0 : y 0 = (1 - t) * x 0 + t * ((⌊x 0⌋ : ℝ) + 1 / 2) := by simp [y, cellCenter, c]
    have hy1 : y 1 = (1 - t) * x 1 + t * ((⌊x 1⌋ : ℝ) + 1 / 2) := by simp [y, cellCenter, c]
    rw [hloc.2.2 y (fun k hne => by
      rcases hout k hne with h0 | h1
      · left; rw [hy0]; exact abs_sub_int_seg_ge ht.1 ht.2 h0
      · right; rw [hy1]; exact abs_sub_int_seg_ge ht.1 ht.2 h1)]
    by_cases ht0 : t = 0
    · have : y = x := by simp [y, ht0]
      rwa [this]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      intro c' hc'
      have hx0_lo : ((⌊x 0⌋ : ℤ) : ℝ) ≤ x 0 := Int.floor_le _
      have hx0_hi : x 0 ≤ ((⌊x 0⌋ : ℤ) : ℝ) + 1 := (Int.lt_floor_add_one _).le
      have hx1_lo : ((⌊x 1⌋ : ℤ) : ℝ) ≤ x 1 := Int.floor_le _
      have hx1_hi : x 1 ≤ ((⌊x 1⌋ : ℤ) : ℝ) + 1 := (Int.lt_floor_add_one _).le
      have hy0_gt : (c.1 : ℝ) < y 0 := by rw [hy0]; dsimp [c]; nlinarith [ht.2]
      have hy0_lt : y 0 < (c.1 : ℝ) + 1 := by rw [hy0]; dsimp [c]; nlinarith [ht.2]
      have hy1_gt : (c.2 : ℝ) < y 1 := by rw [hy1]; dsimp [c]; nlinarith [ht.2]
      have hy1_lt : y 1 < (c.2 : ℝ) + 1 := by rw [hy1]; dsimp [c]; nlinarith [ht.2]
      have hc'1 : c'.1 = c.1 := by
        have h1 : c'.1 < c.1 + 1 := by exact_mod_cast (show (c'.1 : ℝ) < (c.1 : ℝ) + 1 by linarith [hc'.1])
        have h2 : c.1 < c'.1 + 1 := by exact_mod_cast (show (c.1 : ℝ) < (c'.1 : ℝ) + 1 by linarith [hc'.2.1])
        omega
      have hc'2 : c'.2 = c.2 := by
        have h1 : c'.2 < c.2 + 1 := by exact_mod_cast (show (c'.2 : ℝ) < (c.2 : ℝ) + 1 by linarith [hc'.2.2.1])
        have h2 : c.2 < c'.2 + 1 := by exact_mod_cast (show (c.2 : ℝ) < (c'.2 : ℝ) + 1 by linarith [hc'.2.2.2])
        omega
      rw [show c' = c from Prod.ext hc'1 hc'2]; exact hcS
  -- 5. Every point x ∈ V₀ joins to some cellCenter c (c ∈ S)!
  have hjoin_any : ∀ x ∈ smoothDomain S v d, ∃ c ∈ S, JoinedIn (smoothDomain S v d) x (cellCenter c) := by
    intro x hxV
    by_cases hex : ∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k ≠ d (k - 1)
    · obtain ⟨k, hbox, hne⟩ := hex
      obtain ⟨x1, hseg_join, hx1_sh, hx1_out⟩ :=
        smoothDomain_turn_push hpf hd_per hv_succ hbdy hv_inj k hxV hbox hne
      obtain ⟨c, hcS, hc_join⟩ := hjoin_out x1 hx1_sh hx1_out
      exact ⟨c, hcS, hseg_join.trans hc_join⟩
    · push Not at hex
      have hout : ∀ k : ℤ, d k ≠ d (k - 1) →
          3 / 8 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - ((v k).2 : ℝ)| := by
        intro k hne
        by_contra hlt; push Not at hlt
        exact hne (hex k ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
      exact hjoin_out x ((hloc.2.2 x hout).mp hxV) hout
  obtain ⟨c0, hc0⟩ := hne
  have hpc : IsPathConnected (smoothDomain S v d) := by
    refine ⟨cellCenter c0, hcenter_mem c0 hc0, fun x hx => ?_⟩
    obtain ⟨c, hcS, hxc⟩ := hjoin_any x hx
    exact (hcenters_joined c0 hc0 c hcS).trans hxc.symm
  exact hpc.isConnected

/-- Inner inclusion: if `thicken1 F0 ⊆ S`, then every closed cell of `F0` lies inside `smoothDomain S v d`! -/
lemma core_subset_smoothDomain {F0 S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j))
    (hthick : thicken1 F0 ⊆ S) {c : ℤ × ℤ} (hc : c ∈ F0) {x : ℝ²} (hx : x ∈ closedCell c) :
    x ∈ smoothDomain S v d := by
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  have hxsh : inSharpInt S x := by
    intro c' hc'
    refine hthick ⟨c, hc, ?_, ?_, ?_, ?_⟩
    · have : c.1 ≤ c'.1 + 1 := by exact_mod_cast (le_trans hx.1 hc'.2.1)
      omega
    · have : c'.1 ≤ c.1 + 1 := by exact_mod_cast (le_trans hc'.1 hx.2.1)
      omega
    · have : c.2 ≤ c'.2 + 1 := by exact_mod_cast (le_trans hx.2.2.1 hc'.2.2.2)
      omega
    · have : c'.2 ≤ c.2 + 1 := by exact_mod_cast (le_trans hc'.2.2.1 hx.2.2.2)
      omega
  refine (hloc.2.2 x fun k _ => ?_).mpr hxsh
  by_contra hlt; push Not at hlt
  -- If |x - v k| < 3/8, then v k is a corner of closedCell c, so ALL 4 cells around v k lie in thicken1 F0 ⊆ S!
  have hvk1 : (v k).1 = c.1 ∨ (v k).1 = c.1 + 1 := by
    have ha : (c.1 : ℝ) - 1 < ((v k).1 : ℝ) := by linarith [hx.1, (abs_lt.mp hlt.1).2]
    have hb : ((v k).1 : ℝ) < (c.1 : ℝ) + 2 := by linarith [hx.2.1, (abs_lt.mp hlt.1).1]
    have : c.1 - 1 < (v k).1 := by exact_mod_cast ha
    have : (v k).1 < c.1 + 2 := by exact_mod_cast hb
    omega
  have hvk2 : (v k).2 = c.2 ∨ (v k).2 = c.2 + 1 := by
    have ha : (c.2 : ℝ) - 1 < ((v k).2 : ℝ) := by linarith [hx.2.2.1, (abs_lt.mp hlt.2).2]
    have hb : ((v k).2 : ℝ) < (c.2 : ℝ) + 2 := by linarith [hx.2.2.2, (abs_lt.mp hlt.2).1]
    have : c.2 - 1 < (v k).2 := by exact_mod_cast ha
    have : (v k).2 < c.2 + 2 := by exact_mod_cast hb
    omega
  have hR := (hbdy k).2
  apply hR
  refine hthick ⟨c, hc, ?_⟩
  generalize hdir : d k = dir
  fin_cases dir <;> (simp only [rightCell]; omega)

/-- Outer inclusion: every `x ∈ smoothDomain S v d` lies either in `closedCell c` (`c ∈ S`)
or in the single outer cell `c_out` of a right-turn boundary vertex (which is 4-adjacent to `S`)! -/
lemma smoothDomain_subset_cells {S : Set (ℤ × ℤ)} (hpf : PinchFree S)
    {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hd_per : ∀ k, d (k + L) = d k)
    (hv_succ : ∀ k, v (k + 1) = addPt (v k) (dirVec (d k)))
    (hbdy : ∀ k, isBdyEdge S (v k) (d k))
    (hv_inj : ∀ k j, v k = v j ↔ (L : ℤ) ∣ (k - j)) {x : ℝ²} (hx : x ∈ smoothDomain S v d) :
    ∃ c : ℤ × ℤ, x ∈ closedCell c ∧ (c ∈ S ∨ ∃ c' ∈ S, adj4 c c') := by
  let c : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)
  have hx_c : x ∈ closedCell c :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ⟨c, hx_c, ?_⟩
  have hloc := smoothDomain_local hpf hd_per hv_succ hbdy hv_inj
  by_cases hex : ∃ k : ℤ, inCornerBox (v k) (7 / 16) x ∧ d k ≠ d (k - 1)
  · obtain ⟨k, hbox, hne⟩ := hex
    have hbox_half : inCornerBox (v k) (1 / 2) x := inCornerBox_mono (by norm_num) hbox
    have hturn : d k = d (k - 1) + 1 ∨ d k = d (k - 1) + 3 :=
      (bdy_turn_cases hpf hv_succ hbdy k).resolve_left hne
    rcases hturn with hlt | hrt
    · left
      have hcond := (hloc.1 k x hbox hlt).mp hx
      have hsh := ((inSharpInt_in_cornerBox hpf hv_succ hbdy k hbox_half).2.1 hlt).mpr
        (lt_of_le_of_lt (abs_le_cornerF _) hcond)
      exact hsh c hx_c
    · have hcs := (corner_cells_of_turn hpf hv_succ hbdy k).2.2 hrt
      obtain ⟨hx0 | hx0, hx1 | hx1⟩ := closedCell_in_cornerBox hbox_half hx_c
      all_goals
        rcases c with ⟨c1, c2⟩
        dsimp at hx0 hx1
        rw [hx0.1, hx1.1]
        generalize hdir : d (k - 1) = dir at hcs
        fin_cases dir
        · obtain ⟨_, h10, h01, h11⟩ := hcs.1 rfl
          first | exact Or.inl h10 | exact Or.inl h01 | exact Or.inl h11
                | exact Or.inr ⟨((v k).1, (v k).2 - 1), h10, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩
        · obtain ⟨_, h00, h01, h11⟩ := hcs.2.1 rfl
          first | exact Or.inl h00 | exact Or.inl h01 | exact Or.inl h11
                | exact Or.inr ⟨((v k).1 - 1, (v k).2 - 1), h00, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩
        · obtain ⟨_, h00, h10, h01⟩ := hcs.2.2.1 rfl
          first | exact Or.inl h00 | exact Or.inl h10 | exact Or.inl h01
                | exact Or.inr ⟨((v k).1 - 1, (v k).2), h01, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩
        · obtain ⟨_, h00, h10, h11⟩ := hcs.2.2.2 rfl
          first | exact Or.inl h00 | exact Or.inl h10 | exact Or.inl h11
                | exact Or.inr ⟨((v k).1, (v k).2), h11, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩
  · push Not at hex
    left
    have hout : ∀ k : ℤ, d k ≠ d (k - 1) →
        3 / 8 ≤ |x 0 - ((v k).1 : ℝ)| ∨ 3 / 8 ≤ |x 1 - ((v k).2 : ℝ)| := by
      intro k hne; by_contra hlt; push Not at hlt
      exact hne (hex k ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
    exact (hloc.2.2 x hout).mp hx c hx_c

/- ### Part 4: Connectedness of `Uᶜ`, Clopen Hole Inclusion, Affine Rescaling, and `OMA.solution` -/

/-- If `U ⊆ ℝ²` is open, nonempty, and its frontier `frontier U` is connected and nonempty,
then `Uᶜ` is connected! (Pure point-set topology; no Jordan Curve Theorem needed.) -/
lemma compl_isConnected_of_connected_frontier {U : Set ℝ²} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (hfr_conn : IsConnected (frontier U)) :
    IsConnected Uᶜ := by
  have hfr_sub : frontier U ⊆ Uᶜ := fun x hx hU => hx.2 (hU_open.interior_eq.symm ▸ hU)
  refine ⟨hfr_conn.nonempty.mono hfr_sub, ?_⟩
  intro A B hA hB hsub hneA hneB
  -- Since Uᶜ is closed, work with closed sets A' = Uᶜ ∩ Aᶜ? No: isPreconnected_iff_subset_of_disjoint_closed!
  -- Actually IsPreconnected Uᶜ means: for open A, B covering Uᶜ with Uᶜ ∩ A, Uᶜ ∩ B nonempty, Uᶜ ∩ (A ∩ B) ≠ ∅.
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hAB_disj_fr : Disjoint (frontier U ∩ A) (frontier U ∩ B) := by
    rw [Set.disjoint_left]
    intro x ⟨hxfr, hxA⟩ ⟨_, hxB⟩
    have : x ∈ Uᶜ ∩ (A ∩ B) := ⟨hfr_sub hxfr, hxA, hxB⟩
    rw [hdisj] at this; exact this
  -- frontier U is connected and covered by open sets A, B; so frontier U ⊆ A or frontier U ⊆ B!
  have hfr_one : frontier U ⊆ A ∨ frontier U ⊆ B := by
    by_contra hboth
    push Not at hboth
    rw [Set.not_subset] at hboth
    obtain ⟨⟨xA, hxA_fr, hxA_notA⟩, hnotB⟩ := hboth
    obtain ⟨xB, hxB_fr, hxB_notB⟩ := Set.not_subset.mp hnotB
    have hxA_B : xA ∈ B := (hsub (hfr_sub hxA_fr)).resolve_left hxA_notA
    have hxB_A : xB ∈ A := (hsub (hfr_sub hxB_fr)).resolve_right hxB_notB
    obtain ⟨y, hyfr, hyA, hyB⟩ := hfr_conn.isPreconnected A B hA hB
      (hfr_sub.trans hsub) ⟨xB, hxB_fr, hxB_A⟩ ⟨xA, hxA_fr, hxA_B⟩
    have : y ∈ Uᶜ ∩ (A ∩ B) := ⟨hfr_sub hyfr, hyA, hyB⟩
    rw [hdisj] at this; exact this
  -- WLOG frontier U ⊆ A (if ⊆ B, swap A and B!). Then (U ∪ A) and (Uᶜ ∩ B) split ℝ² into 2 disjoint open sets!
  have hsplit : ∀ (O1 O2 : Set ℝ²), IsOpen O1 → IsOpen O2 → Uᶜ ⊆ O1 ∪ O2 →
      Uᶜ ∩ (O1 ∩ O2) = ∅ → (Uᶜ ∩ O2).Nonempty → frontier U ⊆ O1 → False := by
    intro O1 O2 hO1 hO2 hcov hdj hne2 hfr1
    let W1 : Set ℝ² := U ∪ O1
    let W2 : Set ℝ² := O2 \ closure U
    have hW1_open : IsOpen W1 := hU_open.union hO1
    have hW2_open : IsOpen W2 := hO2.sdiff isClosed_closure
    have hW2_eq : W2 = Uᶜ ∩ O2 := by
      ext x
      constructor
      · intro ⟨hx2, hxcl⟩; exact ⟨fun hxU => hxcl (subset_closure hxU), hx2⟩
      · intro ⟨hxUc, hx2⟩
        refine ⟨hx2, fun hxcl => ?_⟩
        have hxfr : x ∈ frontier U := ⟨hxcl, fun hint => hxUc (interior_subset hint)⟩
        have : x ∈ Uᶜ ∩ (O1 ∩ O2) := ⟨hxUc, hfr1 hxfr, hx2⟩
        rw [hdj] at this; exact this
    have hW1_ne : (Set.univ ∩ W1).Nonempty := by
      obtain ⟨u, hu⟩ := hU_ne; exact ⟨u, trivial, Or.inl hu⟩
    have hW2_ne : (Set.univ ∩ W2).Nonempty := by
      rw [hW2_eq]; simpa using hne2
    have hcov_univ : (Set.univ : Set ℝ²) ⊆ W1 ∪ W2 := by
      intro x _
      by_cases hxU : x ∈ U
      · exact Or.inl (Or.inl hxU)
      · rcases hcov hxU with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (hW2_eq.symm ▸ ⟨hxU, h2⟩)
    obtain ⟨y, _, hy1, hy2⟩ := isPreconnected_univ W1 W2 hW1_open hW2_open hcov_univ hW1_ne hW2_ne
    rw [hW2_eq] at hy2
    rcases hy1 with hyU | hyO1
    · exact hy2.1 hyU
    · have : y ∈ Uᶜ ∩ (O1 ∩ O2) := ⟨hy2.1, hyO1, hy2.2⟩
      rw [hdj] at this; exact this
  rcases hfr_one with hfrA | hfrB
  · exact hsplit A B hA hB hsub hdisj hneB hfrA
  · exact hsplit B A hB hA (by rwa [Set.union_comm]) (by rwa [Set.inter_comm B A]) hneA hfrB

/-- Locally finite union of closed unit cells `closedCell c` over ANY subset `T ⊆ ℤ × ℤ` is closed! -/
lemma isClosed_iUnion_closedCell (T : Set (ℤ × ℤ)) :
    IsClosed (⋃ c ∈ T, closedCell c) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨ε0, hε0, h0⟩ := exists_eps_unit_interval (x 0)
  obtain ⟨ε1, hε1, h1⟩ := exists_eps_unit_interval (x 1)
  refine ⟨min ε0 ε1, lt_min hε0 hε1, fun y hy hy_mem => ?_⟩
  simp only [Set.mem_iUnion, exists_prop] at hy_mem
  obtain ⟨c, hcT, hyc⟩ := hy_mem
  have hd0 : |y 0 - x 0| < ε0 := lt_of_le_of_lt
    (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0)
    (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
  have hd1 : |y 1 - x 1| < ε1 := lt_of_le_of_lt
    (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1)
    (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
  have hx0 := h0 (y 0) hd0 c.1 hyc.1 hyc.2.1
  have hx1 := h1 (y 1) hd1 c.2 hyc.2.2.1 hyc.2.2.2
  exact hx (Set.mem_biUnion hcT ⟨hx0.1, hx0.2, hx1.1, hx1.2⟩)

/-- Clopen hole-inclusion lemma (in unit-grid coordinates):
If `U'` is open, `U'ᶜ` is connected, `⋃ c ∈ P, closedCell c ⊆ U'`, and `cellCenter (M, 0) ∈ U'ᶜ`,
then EVERY cell `c ∈ fillHoles P M` satisfies `closedCell c ⊆ U'`! -/
lemma unit_hole_inclusion {U' : Set ℝ²} {P : Set (ℤ × ℤ)} {M : ℤ}
    (hUc_conn : IsConnected U'ᶜ)
    (hP_sub : ∀ c ∈ P, closedCell c ⊆ U')
    (hz_out : cellCenter (M, 0) ∈ U'ᶜ)
    (hM_notP : (M, 0) ∉ P) :
    ∀ c ∈ fillHoles P M, closedCell c ⊆ U' := by
  let KP : Set ℝ² := ⋃ c ∈ P, closedCell c
  let F_ext : Set ℝ² := ⋃ c ∈ exteriorComp P M, closedCell c
  let F_int : Set ℝ² := ⋃ c ∈ fillHoles P M \ P, closedCell c
  have hFext_closed : IsClosed F_ext := isClosed_iUnion_closedCell (exteriorComp P M)
  have hFint_closed : IsClosed F_int := isClosed_iUnion_closedCell (fillHoles P M \ P)
  have hKP_sub_U : KP ⊆ U' := by
    rintro x hx; simp only [KP, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨c, hcP, hxc⟩ := hx; exact hP_sub c hcP hxc
  have hUc_sub_KPc : U'ᶜ ⊆ KPᶜ := fun x hx hKP => hx (hKP_sub_U hKP)
  -- Show F_ext ∩ F_int ⊆ KP (no point outside KP can touch both exteriorComp and a filled hole!).
  have hdisj_compl : U'ᶜ ∩ (F_ext ∩ F_int) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxUc, hxext, hxint⟩
    have hxnotKP : x ∉ KP := hUc_sub_KPc hxUc
    simp only [F_ext, Set.mem_iUnion, exists_prop] at hxext
    simp only [F_int, Set.mem_iUnion, exists_prop] at hxint
    obtain ⟨c1, hc1E, hxc1⟩ := hxext
    obtain ⟨c2, ⟨hc2F, hc2notP⟩, hxc2⟩ := hxint
    have hdiff1 : -1 ≤ c1.1 - c2.1 ∧ c1.1 - c2.1 ≤ 1 := by
      have h1 : c1.1 ≤ c2.1 + 1 := by exact_mod_cast (le_trans hxc1.1 hxc2.2.1)
      have h2 : c2.1 ≤ c1.1 + 1 := by exact_mod_cast (le_trans hxc2.1 hxc1.2.1)
      omega
    have hdiff2 : -1 ≤ c1.2 - c2.2 ∧ c1.2 - c2.2 ≤ 1 := by
      have h1 : c1.2 ≤ c2.2 + 1 := by exact_mod_cast (le_trans hxc1.2.2.1 hxc2.2.2.2)
      have h2 : c2.2 ≤ c1.2 + 1 := by exact_mod_cast (le_trans hxc2.2.2.1 hxc1.2.2.2)
      omega
    have hc2E : c2 ∈ exteriorComp P M := by
      by_cases h1eq : c1.1 = c2.1
      · by_cases h2eq : c1.2 = c2.2
        · rwa [show c2 = c1 from Prod.ext h1eq.symm h2eq.symm]
        · exact reach4_trans hc1E (reach4_step (reach4_mem_right hc1E) hc2notP (Or.inl ⟨h1eq, by omega⟩))
      · by_cases h2eq : c1.2 = c2.2
        · exact reach4_trans hc1E (reach4_step (reach4_mem_right hc1E) hc2notP (Or.inr ⟨h2eq, by omega⟩))
        · -- Diagonal: (c1.1, c2.2) also contains x ∉ KP, so (c1.1, c2.2) ∉ P!
          have hxmid : x ∈ closedCell (c1.1, c2.2) :=
            ⟨hxc1.1, hxc1.2.1, hxc2.2.2.1, hxc2.2.2.2⟩
          have hmid_notP : (c1.1, c2.2) ∉ P := fun hP => hxnotKP (Set.mem_biUnion hP hxmid)
          have hstep1 : Reach4 Pᶜ c1 (c1.1, c2.2) :=
            reach4_step (reach4_mem_right hc1E) hmid_notP (Or.inl ⟨rfl, by omega⟩)
          have hstep2 : Reach4 Pᶜ (c1.1, c2.2) c2 :=
            reach4_step hmid_notP hc2notP (Or.inr ⟨rfl, by omega⟩)
          exact reach4_trans hc1E (reach4_trans hstep1 hstep2)
    exact hc2F hc2E
  -- Every point x ∈ U'ᶜ lies in F_ext ∪ F_int!
  have hcov : U'ᶜ ⊆ F_ext ∪ F_int := by
    intro x hxUc
    let c : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)
    have hxc : x ∈ closedCell c :=
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hcnotP : c ∉ P := fun hP => hxUc (hP_sub c hP hxc)
    by_cases hcE : c ∈ exteriorComp P M
    · exact Or.inl (Set.mem_biUnion hcE hxc)
    · exact Or.inr (Set.mem_biUnion ⟨hcE, hcnotP⟩ hxc)
  -- Since U'ᶜ is connected, covered by closed sets F_ext, F_int disjoint on U'ᶜ, and z_out ∈ U'ᶜ ∩ F_ext,
  -- we must have U'ᶜ ∩ F_int = ∅!
  have hUc_int_empty : U'ᶜ ∩ F_int = ∅ := by
    by_contra hne
    have hne' : (U'ᶜ ∩ F_int).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hz_Fext : cellCenter (M, 0) ∈ F_ext := by
      refine Set.mem_biUnion (reach4_refl hM_notP) ?_
      simp [closedCell, cellCenter]; norm_num
    have hcov_open : U'ᶜ ⊆ F_intᶜ ∪ F_extᶜ := by
      intro x hxUc
      by_contra hboth; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hboth
      have : x ∈ U'ᶜ ∩ (F_ext ∩ F_int) := ⟨hxUc, hboth.2, hboth.1⟩
      rw [hdisj_compl] at this; exact this
    have hz_not_Fint : cellCenter (M, 0) ∉ F_int := fun h => by
      have : cellCenter (M, 0) ∈ U'ᶜ ∩ (F_ext ∩ F_int) := ⟨hz_out, hz_Fext, h⟩
      rw [hdisj_compl] at this; exact this
    obtain ⟨w, hwUc, hwFint⟩ := hne'
    have hw_not_Fext : w ∉ F_ext := fun h => by
      have : w ∈ U'ᶜ ∩ (F_ext ∩ F_int) := ⟨hwUc, h, hwFint⟩
      rw [hdisj_compl] at this; exact this
    obtain ⟨y, hyUc, hy1, hy2⟩ := hUc_conn.isPreconnected F_intᶜ F_extᶜ
      hFint_closed.isOpen_compl hFext_closed.isOpen_compl hcov_open
      ⟨cellCenter (M, 0), hz_out, hz_not_Fint⟩ ⟨w, hwUc, hw_not_Fext⟩
    rcases hcov hyUc with hE | hI
    · exact hy2 hE
    · exact hy1 hI
  -- Now conclude ∀ c ∈ fillHoles P M, closedCell c ⊆ U'!
  intro c hcF x hxc
  by_cases hcP : c ∈ P
  · exact hP_sub c hcP hxc
  · by_contra hxnotU
    have : x ∈ U'ᶜ ∩ F_int := ⟨hxnotU, Set.mem_biUnion ⟨hcF, hcP⟩ hxc⟩
    rw [hUc_int_empty] at this; exact this

/-- Coarse 3x3 closed block `[(i - 1) h, (i + 2) h] × [(j - 1) h, (j + 2) h]` shifted by `p₀`. -/
def coarseBlock (p₀ : ℝ²) (h : ℝ) (c : ℤ × ℤ) : Set ℝ² :=
  {x : ℝ² |
    p₀ 0 + ((c.1 : ℝ) - 1) * h ≤ x 0 ∧ x 0 ≤ p₀ 0 + ((c.1 : ℝ) + 2) * h ∧
    p₀ 1 + ((c.2 : ℝ) - 1) * h ≤ x 1 ∧ x 1 ≤ p₀ 1 + ((c.2 : ℝ) + 2) * h}

/-- Segment exit-time lemma: if `a ∈ U` (open) and `b ∉ U`, then there exists `z ∈ frontier U`
with `dist a z ≤ dist a b`. -/
lemma exists_frontier_on_segment {U : Set ℝ²} (hU : IsOpen U) {a b : ℝ²} (ha : a ∈ U) (hb : b ∉ U) :
    ∃ z ∈ frontier U, dist a z ≤ dist a b := by
  let seg (t : ℝ) : ℝ² := (1 - t) • a + t • b
  have hseg_cont : Continuous seg := by fun_prop
  let S_out : Set ℝ := Icc 0 1 ∩ seg ⁻¹' Uᶜ
  have hS_closed : IsClosed S_out := isClosed_Icc.inter (hU.isClosed_compl.preimage hseg_cont)
  have hS_comp : IsCompact S_out := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_ne : S_out.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by
    show seg 1 ∉ U; simpa [seg] using hb⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_mem.1.1 fun h0 =>
    ht0_mem.2 (by show seg t0 ∈ U; rw [← h0]; simpa [seg] using ha)
  have hcl : seg t0 ∈ closure U := by
    have hlim : Tendsto (fun n : ℕ => seg (t0 * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (seg t0)) := by
      refine hseg_cont.continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact h.congr fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa using h1.const_mul t0
    refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => subset_closure ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith
    have harg_ge : 0 ≤ t0 * (1 - 1 / ((n : ℝ) + 2)) := mul_nonneg ht0_pos.le (by linarith)
    have harg_lt : t0 * (1 - 1 / ((n : ℝ) + 2)) < t0 := by
      have : 0 < t0 * (1 / ((n : ℝ) + 2)) := mul_pos ht0_pos (by positivity)
      linarith
    by_contra hnotU
    have hle : t0 ≤ t0 * (1 - 1 / ((n : ℝ) + 2)) :=
      ht0_min ⟨⟨harg_ge, harg_lt.le.trans ht0_mem.1.2⟩, hnotU⟩
    linarith
  refine ⟨seg t0, ⟨hcl, fun hint => ht0_mem.2 (interior_subset hint)⟩, ?_⟩
  have hsub : seg t0 - a = t0 • (b - a) := by
    dsimp [seg]; ext i; simp; ring
  rw [dist_comm a (seg t0), dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0_pos.le,
      dist_comm a b, dist_eq_norm]
  nlinarith [ht0_mem.1.2, norm_nonneg (b - a)]

/-- Coarse cells meeting `closedBall p₀ r` all lie in the 4-connected component of `(0, 0)`
inside `{c | coarseBlock p₀ h c ⊆ U}`, via a 2-segment axis-aligned L-path! -/
lemma ball_coarse_cells_reach4 {U : Set ℝ²} {p₀ : ℝ²} {r d₀ h : ℝ}
    (hr : 0 < r) (hh_pos : 0 < h) (hh_d0 : 10 * h ≤ d₀)
    (hthick_sub : Metric.thickening d₀ (Metric.closedBall p₀ r) ⊆ U) :
    let W_all : Set (ℤ × ℤ) := {c : ℤ × ℤ | coarseBlock p₀ h c ⊆ U}
    (0, 0) ∈ W_all ∧
    (∀ x ∈ Metric.closedBall p₀ r,
      Reach4 W_all (0, 0) (⌊(x 0 - p₀ 0) / h⌋, ⌊(x 1 - p₀ 1) / h⌋)) := by
  let W_all : Set (ℤ × ℤ) := {c : ℤ × ℤ | coarseBlock p₀ h c ⊆ U}
  have hball_cell_good : ∀ (c : ℤ × ℤ) (x : ℝ²), x ∈ Metric.closedBall p₀ r →
      p₀ 0 + (c.1 : ℝ) * h ≤ x 0 → x 0 ≤ p₀ 0 + ((c.1 : ℝ) + 1) * h →
      p₀ 1 + (c.2 : ℝ) * h ≤ x 1 → x 1 ≤ p₀ 1 + ((c.2 : ℝ) + 1) * h →
      c ∈ W_all := by
    intro c x hx hx0l hx0u hx1l hx1u y hy
    apply hthick_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨x, hx, ?_⟩
    have hd0 : |y 0 - x 0| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2.1]
    have hd1 : |y 1 - x 1| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith [hy.2.2.1, hy.2.2.2]
    have hsq : dist y x ^ 2 ≤ (3 * h) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 : (y 0 - x 0) ^ 2 ≤ (2 * h) ^ 2 := by nlinarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2]
      have h2 : (y 1 - x 1) ^ 2 ≤ (2 * h) ^ 2 := by nlinarith [(abs_le.mp hd1).1, (abs_le.mp hd1).2]
      nlinarith
    have hdist_le : dist y x ≤ 3 * h := by nlinarith [dist_nonneg (x := y) (y := x)]
    linarith
  have h00_good : (0, 0) ∈ W_all :=
    hball_cell_good (0, 0) p₀ (Metric.mem_closedBall_self hr.le)
      (by simp) (by simp; linarith) (by simp) (by simp; linarith)
  refine ⟨h00_good, fun x hx => ?_⟩
  let i : ℤ := ⌊(x 0 - p₀ 0) / h⌋
  let j : ℤ := ⌊(x 1 - p₀ 1) / h⌋
  have hx_dist : (x 0 - p₀ 0) ^ 2 + (x 1 - p₀ 1) ^ 2 ≤ r ^ 2 := by
    have hle : dist x p₀ ≤ r := Metric.mem_closedBall.mp hx
    have hsq : dist x p₀ ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := x) (y := p₀)]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at hsq
    simpa [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  have hlo_x : (i : ℝ) * h ≤ x 0 - p₀ 0 := (le_div_iff₀ hh_pos).mp (Int.floor_le _)
  have hhi_x : x 0 - p₀ 0 < ((i : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)
  have hlo_y : (j : ℝ) * h ≤ x 1 - p₀ 1 := (le_div_iff₀ hh_pos).mp (Int.floor_le _)
  have hhi_y : x 1 - p₀ 1 < ((j : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)
  have hseg_x : ∀ i' : ℤ, (0 ≤ i' ∧ i' ≤ i) ∨ (i ≤ i' ∧ i' ≤ 0) → (i', 0) ∈ W_all := by
    intro i' hi'
    by_cases hi'0 : i' = 0
    · rw [hi'0]; exact h00_good
    rcases hi' with ⟨h0le, hlei⟩ | ⟨hile, hle0⟩
    · let s : ℝ := min (x 0 - p₀ 0) (((i' : ℝ) + 1) * h)
      have hi'1 : (0 : ℝ) ≤ (i' : ℝ) := by exact_mod_cast h0le
      have hi'2 : (i' : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlei
      have hs_ge : (i' : ℝ) * h ≤ s := le_min (by nlinarith) (by nlinarith)
      have hs_le : s ≤ ((i' : ℝ) + 1) * h := min_le_right _ _
      have hs_b1 : 0 ≤ s := by nlinarith
      have hs_b2 : s ≤ x 0 - p₀ 0 := min_le_left _ _
      refine hball_cell_good (i', 0) (!₂[p₀ 0 + s, p₀ 1]) ?_
        (by simp; linarith) (by simp; linarith) (by simp) (by simp; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨hr.le, ?_⟩
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left, sub_self, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - p₀ 1)]
    · have hi_neg : i ≤ -1 := by omega
      have hi_le' : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast (show i + 1 ≤ 0 by omega)
      let s : ℝ := max (x 0 - p₀ 0) ((i' : ℝ) * h)
      have hi'1 : (i : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hile
      have hi'2 : (i' : ℝ) ≤ 0 := by exact_mod_cast hle0
      have hs_ge : (i' : ℝ) * h ≤ s := le_max_right _ _
      have hs_le : s ≤ ((i' : ℝ) + 1) * h := max_le (by nlinarith) (by nlinarith)
      have hs_b1 : x 0 - p₀ 0 ≤ s := le_max_left _ _
      have hs_b2 : s ≤ 0 := max_le (by nlinarith) (by nlinarith)
      refine hball_cell_good (i', 0) (!₂[p₀ 0 + s, p₀ 1]) ?_
        (by simp; linarith) (by simp; linarith) (by simp) (by simp; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨hr.le, ?_⟩
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left, sub_self, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - p₀ 1)]
  have hseg_y : ∀ j' : ℤ, (0 ≤ j' ∧ j' ≤ j) ∨ (j ≤ j' ∧ j' ≤ 0) → (i, j') ∈ W_all := by
    intro j' hj'
    by_cases hj'0 : j' = 0
    · rw [hj'0]
      exact hseg_x i (if h : 0 ≤ i then Or.inl ⟨h, le_refl _⟩ else Or.inr ⟨le_refl _, by omega⟩)
    rcases hj' with ⟨h0le, hlej⟩ | ⟨hjle, hle0⟩
    · let s : ℝ := min (x 1 - p₀ 1) (((j' : ℝ) + 1) * h)
      have hj'1 : (0 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast h0le
      have hj'2 : (j' : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlej
      have hs_ge : (j' : ℝ) * h ≤ s := le_min (by nlinarith) (by nlinarith)
      have hs_le : s ≤ ((j' : ℝ) + 1) * h := min_le_right _ _
      have hs_b1 : 0 ≤ s := by nlinarith
      have hs_b2 : s ≤ x 1 - p₀ 1 := min_le_left _ _
      refine hball_cell_good (i, j') (!₂[x 0, p₀ 1 + s]) ?_
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨hr.le, ?_⟩
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
      nlinarith
    · have hj_neg : j ≤ -1 := by omega
      have hj_le' : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast (show j + 1 ≤ 0 by omega)
      let s : ℝ := max (x 1 - p₀ 1) ((j' : ℝ) * h)
      have hj'1 : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hjle
      have hj'2 : (j' : ℝ) ≤ 0 := by exact_mod_cast hle0
      have hs_ge : (j' : ℝ) * h ≤ s := le_max_right _ _
      have hs_le : s ≤ ((j' : ℝ) + 1) * h := max_le (by nlinarith) (by nlinarith)
      have hs_b1 : x 1 - p₀ 1 ≤ s := le_max_left _ _
      have hs_b2 : s ≤ 0 := max_le (by nlinarith) (by nlinarith)
      refine hball_cell_good (i, j') (!₂[x 0, p₀ 1 + s]) ?_
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨hr.le, ?_⟩
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
      nlinarith
  have hpath1 : Reach4 W_all (0, 0) (i, 0) := by
    by_cases hi0 : 0 ≤ i
    · exact reach4_horiz hi0 fun x hx1 hx2 => hseg_x x (Or.inl ⟨hx1, hx2⟩)
    · exact reach4_symm (reach4_horiz (by omega) fun x hx1 hx2 => hseg_x x (Or.inr ⟨hx1, hx2⟩))
  have hpath2 : Reach4 W_all (i, 0) (i, j) := by
    by_cases hj0 : 0 ≤ j
    · exact reach4_vert hj0 fun y hy1 hy2 => hseg_y y (Or.inl ⟨hy1, hy2⟩)
    · exact reach4_symm (reach4_vert (by omega) fun y hy1 hy2 => hseg_y y (Or.inr ⟨hy1, hy2⟩))
  exact reach4_trans hpath1 hpath2

/-- Helper: boundary proximity `dist (p₀ + η • circleCurve L v d s) (γ t) ≤ δ` for every `s : Circle`. -/
lemma boundary_prox_of_cycle {γ : Circle → ℝ²} {U : Set ℝ²} (hU_open : IsOpen U)
    (hU_front : frontier U = Set.range γ) {p₀ : ℝ²} {h δ : ℝ}
    (hh_pos : 0 < h) (hh_δ : 10 * h ≤ δ)
    {W0 : Set (ℤ × ℤ)} {M : ℤ} {L : ℕ} {v : ℤ → ℤ × ℤ} {d : ℤ → Dir}
    (hW0_def : W0 = {c : ℤ × ℤ | Reach4 {c' | coarseBlock p₀ h c' ⊆ U} (0, 0) c})
    (hbdy : ∀ k, isBdyEdge (fillHoles (thicken1 (subdiv3 W0)) M) (v k) (d k))
    (hno_uturn : ∀ k, d (k + 1) ≠ d k + 2)
    (s : Circle) :
    ∃ t : Circle, dist (p₀ + (h / 3) • circleCurve L v d s) (γ t) ≤ δ := by
  let η : ℝ := h / 3
  have hη_pos : 0 < η := by positivity
  let W_all : Set (ℤ × ℤ) := {c' : ℤ × ℤ | coarseBlock p₀ h c' ⊆ U}
  let F0 : Set (ℤ × ℤ) := subdiv3 W0
  let P : Set (ℤ × ℤ) := thicken1 F0
  let S : Set (ℤ × ℤ) := fillHoles P M
  let t0 : ℝ := (L : ℝ) / (2 * Real.pi) * Complex.arg (s : ℂ)
  let k : ℤ := ⌊t0⌋
  have hα0_near_vk : |(circleCurve L v d s) 0 - ((v k).1 : ℝ)| ≤ 1 / 2 ∧
      |(circleCurve L v d s) 1 - ((v k).2 : ℝ)| ≤ 1 / 2 := by
    have hlo : (k : ℝ) ≤ t0 := Int.floor_le t0
    have hhi : t0 < (k : ℝ) + 1 := Int.lt_floor_add_one t0
    by_cases htk : t0 = (k : ℝ)
    · change |(tileCurve v d k t0) 0 - _| ≤ _ ∧ |(tileCurve v d k t0) 1 - _| ≤ _
      rw [htk, tileCurve_first_quarter v d k (by linarith)]
      generalize hdir : d (k - 1) = dir
      fin_cases dir <;> simp [ptR, dirVecR, dirVec]
    · have hno : d k ≠ d (k - 1) + 2 := by
        have := hno_uturn (k - 1); rwa [show k - 1 + 1 = k by omega] at this
      have hb := tileCurve_in_open_box v d k hno (lt_of_le_of_ne hlo (Ne.symm htk)) hhi
      exact ⟨hb.1.le, hb.2.le⟩
  let c_in : ℤ × ℤ := leftCell (v k) (d k)
  let c_out : ℤ × ℤ := rightCell (v k) (d k)
  have hc_in_S : c_in ∈ S := (hbdy k).1
  have hc_out_E : c_out ∈ exteriorComp P M := by simpa [S, fillHoles] using (hbdy k).2
  have hadj_io : adj4 c_in c_out := by
    dsimp [c_in, c_out]
    generalize hdir : d k = dir
    fin_cases dir <;> simp [leftCell, rightCell, adj4]
  have hc_in_P : c_in ∈ P := mem_of_adj_exteriorComp hc_in_S hc_out_E hadj_io
  obtain ⟨q, hqF0, hq1, hq2, hq3, hq4⟩ := hc_in_P
  let i : ℤ := q.1 / 3
  let j : ℤ := q.2 / 3
  have hij_W0 : (i, j) ∈ W0 := hqF0
  have hij_reach : Reach4 W_all (0, 0) (i, j) := by rwa [hW0_def] at hij_W0
  have hα_blk : p₀ + η • circleCurve L v d s ∈ coarseBlock p₀ h (i, j) := by
    have hvk_c' : 0 ≤ (v k).1 - c_in.1 ∧ (v k).1 - c_in.1 ≤ 1 ∧
        0 ≤ (v k).2 - c_in.2 ∧ (v k).2 - c_in.2 ≤ 1 := by
      dsimp [c_in]; generalize hdir : d k = dir
      fin_cases dir <;> (dsimp [leftCell]; omega)
    have hvk1l : (3 * (i : ℝ) - 1) ≤ ((v k).1 : ℝ) := by exact_mod_cast (show 3 * i - 1 ≤ (v k).1 by omega)
    have hvk1u : ((v k).1 : ℝ) ≤ (3 * (i : ℝ) + 4) := by exact_mod_cast (show (v k).1 ≤ 3 * i + 4 by omega)
    have hvk2l : (3 * (j : ℝ) - 1) ≤ ((v k).2 : ℝ) := by exact_mod_cast (show 3 * j - 1 ≤ (v k).2 by omega)
    have hvk2u : ((v k).2 : ℝ) ≤ (3 * (j : ℝ) + 4) := by exact_mod_cast (show (v k).2 ≤ 3 * j + 4 by omega)
    have h0 := abs_le.mp hα0_near_vk.1; have h1 := abs_le.mp hα0_near_vk.2
    have h3η : 3 * η = h := by dsimp [η]; ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [← h3η]; nlinarith)
  have hα_in_U : p₀ + η • circleCurve L v d s ∈ U := reach4_mem_right hij_reach hα_blk
  let i' : ℤ := c_out.1 / 3
  let j' : ℤ := c_out.2 / 3
  have hc_out_notP : c_out ∉ P := exteriorComp_subset_compl P M hc_out_E
  have hij'_notW0 : (i', j') ∉ W0 := fun h => hc_out_notP (subset_thicken1 F0 h)
  have hdiff_ij : -1 ≤ i' - i ∧ i' - i ≤ 1 ∧ -1 ≤ j' - j ∧ j' - j ≤ 1 := by
    have hadj_diff : -1 ≤ c_out.1 - c_in.1 ∧ c_out.1 - c_in.1 ≤ 1 ∧
        -1 ≤ c_out.2 - c_in.2 ∧ c_out.2 - c_in.2 ≤ 1 := by
      rcases hadj_io with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> omega
    omega
  have hex_bad : ∃ ist jst : ℤ, (ist, jst) ∉ W_all ∧
      -1 ≤ ist - i ∧ ist - i ≤ 1 ∧ -1 ≤ jst - j ∧ jst - j ≤ 1 := by
    by_cases hi_eq : i' = i
    · have hj_ne : j' ≠ j := fun h => hij'_notW0 (by rw [hi_eq, h]; exact hij_W0)
      have hnotW : (i', j') ∉ W_all := fun hW =>
        hij'_notW0 (hW0_def ▸ reach4_trans hij_reach (reach4_step (reach4_mem_right hij_reach) hW
          (Or.inl ⟨hi_eq.symm, by omega⟩)))
      exact ⟨i', j', hnotW, by omega, by omega, by omega, by omega⟩
    · by_cases hj_eq : j' = j
      · have hnotW : (i', j') ∉ W_all := fun hW =>
          hij'_notW0 (hW0_def ▸ reach4_trans hij_reach (reach4_step (reach4_mem_right hij_reach) hW
            (Or.inr ⟨hj_eq.symm, by omega⟩)))
        exact ⟨i', j', hnotW, by omega, by omega, by omega, by omega⟩
      · by_cases hmid : (i', j) ∈ W0
        · have hmid_r : Reach4 W_all (0, 0) (i', j) := by rwa [hW0_def] at hmid
          have hnotW : (i', j') ∉ W_all := fun hW =>
            hij'_notW0 (hW0_def ▸ reach4_trans hmid_r (reach4_step (reach4_mem_right hmid_r) hW
              (Or.inl ⟨rfl, by omega⟩)))
          exact ⟨i', j', hnotW, by omega, by omega, by omega, by omega⟩
        · have hnotW : (i', j) ∉ W_all := fun hW =>
            hmid (hW0_def ▸ reach4_trans hij_reach (reach4_step (reach4_mem_right hij_reach) hW
              (Or.inr ⟨rfl, by omega⟩)))
          exact ⟨i', j, hnotW, by omega, by omega, by omega, by omega⟩
  obtain ⟨ist, jst, hnotWall, hs1, hs2, hs3, hs4⟩ := hex_bad
  have hex_y : ∃ y ∈ coarseBlock p₀ h (ist, jst), y ∉ U := by
    by_contra hall; push Not at hall; exact hnotWall hall
  obtain ⟨y, hy_blk, hy_notU⟩ := hex_y
  have hdist_le : dist (p₀ + η • circleCurve L v d s) y ≤ δ := by
    have his : -(1 : ℝ) ≤ (ist : ℝ) - (i : ℝ) ∧ (ist : ℝ) - (i : ℝ) ≤ 1 :=
      ⟨by exact_mod_cast hs1, by exact_mod_cast hs2⟩
    have hjs : -(1 : ℝ) ≤ (jst : ℝ) - (j : ℝ) ∧ (jst : ℝ) - (j : ℝ) ≤ 1 :=
      ⟨by exact_mod_cast hs3, by exact_mod_cast hs4⟩
    have hd0 : |(p₀ + η • circleCurve L v d s) 0 - y 0| ≤ 4 * h := by
      rw [abs_le]; constructor <;> nlinarith [hα_blk.1, hα_blk.2.1, hy_blk.1, hy_blk.2.1]
    have hd1 : |(p₀ + η • circleCurve L v d s) 1 - y 1| ≤ 4 * h := by
      rw [abs_le]; constructor <;> nlinarith [hα_blk.2.2.1, hα_blk.2.2.2, hy_blk.2.2.1, hy_blk.2.2.2]
    have hsq : dist (p₀ + η • circleCurve L v d s) y ^ 2 ≤ (6 * h) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 : ((p₀ + η • circleCurve L v d s) 0 - y 0) ^ 2 ≤ (4 * h) ^ 2 := by
        nlinarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2]
      have h2 : ((p₀ + η • circleCurve L v d s) 1 - y 1) ^ 2 ≤ (4 * h) ^ 2 := by
        nlinarith [(abs_le.mp hd1).1, (abs_le.mp hd1).2]
      nlinarith
    have h6h : dist (p₀ + η • circleCurve L v d s) y ≤ 6 * h := by
      nlinarith [dist_nonneg (x := p₀ + η • circleCurve L v d s) (y := y)]
    linarith
  obtain ⟨z, hz_fr, hz_dist⟩ := exists_frontier_on_segment hU_open hα_in_U hy_notU
  rw [hU_front] at hz_fr
  obtain ⟨t, rfl⟩ := hz_fr
  exact ⟨t, hz_dist.trans hdist_le⟩

end R2H2

open Manifold in
open scoped ContDiff EuclideanGeometry in
theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2.H2 := by
  intro γ U hγ hU_open hU_bdd _hU_conn hU_front p₀ r hr hball_sub δ hδ
  classical
  have hcomp_ball : IsCompact (Metric.closedBall p₀ r) := isCompact_closedBall p₀ r
  obtain ⟨d₀, hd₀_pos, hthick_sub⟩ := hcomp_ball.exists_thickening_subset_open hU_open hball_sub
  let h : ℝ := min (d₀ / 10) (min (δ / 10) (r / 4))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh_d0 : 10 * h ≤ d₀ := by have := min_le_left (d₀ / 10) (min (δ / 10) (r / 4)); linarith
  have hh_δ : 10 * h ≤ δ := by
    have := le_trans (min_le_right (d₀ / 10) _) (min_le_left (δ / 10) (r / 4)); linarith
  let η : ℝ := h / 3
  have hη_pos : 0 < η := by positivity
  let W_all : Set (ℤ × ℤ) := {c : ℤ × ℤ | R2H2.coarseBlock p₀ h c ⊆ U}
  let W0 : Set (ℤ × ℤ) := {c : ℤ × ℤ | R2H2.Reach4 W_all (0, 0) c}
  have ⟨h00_good, hball_cell_W0⟩ := R2H2.ball_coarse_cells_reach4 hr hh_pos hh_d0 hthick_sub
  have h00_W0 : (0, 0) ∈ W0 := R2H2.reach4_refl h00_good
  have hW0_conn : ∀ p ∈ W0, ∀ q ∈ W0, R2H2.Reach4 W0 p q := by
    have hsub : ∀ p, R2H2.Reach4 W_all (0, 0) p → R2H2.Reach4 W0 (0, 0) p := by
      intro p ⟨hp0, hrt⟩
      induction hrt with
      | refl => exact R2H2.reach4_refl ⟨hp0, .refl⟩
      | @tail b c hprev hstep ih =>
        exact R2H2.reach4_trans ih (R2H2.reach4_step (R2H2.reach4_mem_right ih)
          ⟨hp0, hprev.tail hstep⟩ hstep.2.2)
    intro p hp q hq
    exact R2H2.reach4_trans (R2H2.reach4_symm (hsub p hp)) (hsub q hq)
  let F0 : Set (ℤ × ℤ) := R2H2.subdiv3 W0
  let P : Set (ℤ × ℤ) := R2H2.thicken1 F0
  have hP_pf : R2H2.PinchFree P := R2H2.pinchFree_thicken1_subdiv3 W0
  have hP_conn : ∀ p ∈ P, ∀ q ∈ P, R2H2.Reach4 P p q :=
    R2H2.thicken1_connected (R2H2.subdiv3_connected hW0_conn)
  have h00_F0 : (0, 0) ∈ F0 := by show ((0 : ℤ) / 3, (0 : ℤ) / 3) ∈ W0; simpa using h00_W0
  have h00_P : (0, 0) ∈ P := R2H2.subset_thicken1 F0 h00_F0
  let T : ℝ² ≃ₜ ℝ² :=
    { toFun := fun x => η⁻¹ • (x - p₀)
      invFun := fun y => p₀ + η • y
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hη_pos.ne', add_sub_cancel]
      right_inv := fun y => by simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hη_pos.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U' : Set ℝ² := T.symm ⁻¹' U
  have hfine_in_U' : ∀ (c q : ℤ × ℤ), q ∈ F0 →
      -2 ≤ c.1 - q.1 → c.1 - q.1 ≤ 2 → -2 ≤ c.2 - q.2 → c.2 - q.2 ≤ 2 →
      R2H2.closedCell c ⊆ U' := by
    intro c q hq hx1 hx2 hy1 hy2 y hy
    have hW_mem : (q.1 / 3, q.2 / 3) ∈ W_all := R2H2.reach4_mem_right hq
    apply hW_mem
    have hc1_lo' : (3 : ℝ) * (((q.1 / 3 : ℤ) : ℝ) - 1) ≤ (c.1 : ℝ) := by
      exact_mod_cast (show 3 * ((q.1 / 3) - 1) ≤ c.1 by omega)
    have hc1_hi' : (c.1 : ℝ) + 1 ≤ (3 : ℝ) * (((q.1 / 3 : ℤ) : ℝ) + 2) := by
      exact_mod_cast (show c.1 + 1 ≤ 3 * ((q.1 / 3) + 2) by omega)
    have hc2_lo' : (3 : ℝ) * (((q.2 / 3 : ℤ) : ℝ) - 1) ≤ (c.2 : ℝ) := by
      exact_mod_cast (show 3 * ((q.2 / 3) - 1) ≤ c.2 by omega)
    have hc2_hi' : (c.2 : ℝ) + 1 ≤ (3 : ℝ) * (((q.2 / 3 : ℤ) : ℝ) + 2) := by
      exact_mod_cast (show c.2 + 1 ≤ 3 * ((q.2 / 3) + 2) by omega)
    have h3η : 3 * η = h := by dsimp [η]; ring
    show p₀ + η • y ∈ R2H2.coarseBlock p₀ h (q.1 / 3, q.2 / 3)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [← h3η];
       nlinarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2])
  have hP_in_U' : ∀ c ∈ P, R2H2.closedCell c ⊆ U' := by
    rintro c ⟨q, hq, h1, h2, h3, h4⟩
    exact hfine_in_U' c q hq (by omega) (by omega) (by omega) (by omega)
  obtain ⟨R_U, hU_sub_ball⟩ := hU_bdd.subset_ball p₀
  let M : ℤ := max 4 (⌈max R_U 1 / η⌉ + 4)
  have hM_pos : 0 < M := by have : (4 : ℤ) ≤ M := le_max_left _ _; omega
  have hU'_bdd_M : ∀ y ∈ U', |y 0| < (M : ℝ) - 2 ∧ |y 1| < (M : ℝ) - 2 := by
    intro y hy
    have hdist : dist (p₀ + η • y) p₀ < R_U := Metric.mem_ball.mp (hU_sub_ball hy)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη_pos.le] at hdist
    have hynorm : ‖y‖ < max R_U 1 / η := by
      rw [lt_div_iff₀ hη_pos]; nlinarith [le_max_left R_U 1]
    have hM_ge : (⌈max R_U 1 / η⌉ : ℝ) + 4 ≤ (M : ℝ) := by
      have : ⌈max R_U 1 / η⌉ + 4 ≤ M := le_max_right _ _
      exact_mod_cast this
    have hceil := Int.le_ceil (max R_U 1 / η)
    have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    exact ⟨by linarith, by linarith⟩
  have hP_bdd : ∀ c ∈ P, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M := by
    intro c hcP
    have hmem : R2H2.cellCenter c ∈ U' := hP_in_U' c hcP (by simp [R2H2.closedCell, R2H2.cellCenter]; norm_num)
    have hb := hU'_bdd_M _ hmem
    simp only [R2H2.cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
    have h0 := abs_lt.mp hb.1; have h1 := abs_lt.mp hb.2
    exact ⟨by exact_mod_cast (show -(M : ℝ) < (c.1 : ℝ) by linarith),
      by exact_mod_cast (show (c.1 : ℝ) < (M : ℝ) by linarith),
      by exact_mod_cast (show -(M : ℝ) < (c.2 : ℝ) by linarith),
      by exact_mod_cast (show (c.2 : ℝ) < (M : ℝ) by linarith)⟩
  have hM_out_U' : R2H2.cellCenter (M, 0) ∈ U'ᶜ := by
    intro hmem
    have hb := (hU'_bdd_M _ hmem).1
    simp only [R2H2.cellCenter, Matrix.cons_val_zero] at hb
    have := (abs_lt.mp hb).2; linarith
  have hM_notP : (M, 0) ∉ P := fun h => by have := (hP_bdd _ h).2.1; omega
  let S : Set (ℤ × ℤ) := R2H2.fillHoles P M
  have hUc_conn : IsConnected Uᶜ := by
    have hfr_conn : IsConnected (frontier U) := by
      rw [hU_front, ← Set.image_univ]
      exact isConnected_univ.image γ hγ.continuous.continuousOn
    exact R2H2.compl_isConnected_of_connected_frontier hU_open ⟨p₀, hball_sub (Metric.mem_closedBall_self hr.le)⟩ hfr_conn
  have hU'c_conn : IsConnected U'ᶜ := by
    have heq : U'ᶜ = T '' Uᶜ := by
      ext y; constructor
      · intro hy; exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa [U'] using hx
    rw [heq]
    exact hUc_conn.image T T.continuous.continuousOn
  have hS_in_U' : ∀ c ∈ S, R2H2.closedCell c ⊆ U' :=
    R2H2.unit_hole_inclusion hU'c_conn hP_in_U' hM_out_U' hM_notP
  have hS_pf : R2H2.PinchFree S := R2H2.pinchFree_fillHoles hP_pf
  have hS_bdd : ∀ c ∈ S, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M := R2H2.fillHoles_bounded hM_pos hP_bdd
  have hS_conn : ∀ p ∈ S, ∀ q ∈ S, R2H2.Reach4 S p q := R2H2.fillHoles_connected hM_pos hP_bdd hP_conn
  have hSc_conn : ∀ p ∈ Sᶜ, ∀ q ∈ Sᶜ, R2H2.Reach4 Sᶜ p q := by
    have heq : Sᶜ = R2H2.exteriorComp P M := compl_compl _
    rw [heq]; exact R2H2.exteriorComp_connected P M
  have hS_ne : S.Nonempty := ⟨(0, 0), R2H2.subset_fillHoles P M h00_P⟩
  obtain ⟨L, v, d, hL, hv_per, hd_per, hv_succ, hbdy, hno_uturn, hv_inj, hbdy_all⟩ :=
    R2H2.single_boundary_cycle hM_pos hS_ne hS_bdd hS_pf hS_conn hSc_conn
  let α₀ : Circle → ℝ² := R2H2.circleCurve L v d
  let V₀ : Set ℝ² := R2H2.smoothDomain S v d
  have hα₀_sm : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α₀ :=
    R2H2.circleCurve_isSmoothEmbedding hL hv_per hd_per hv_succ hbdy hno_uturn hv_inj
  have hV₀_open : IsOpen V₀ := R2H2.isOpen_smoothDomain hS_pf hd_per hv_succ hbdy hv_inj
  have hV₀_conn : IsConnected V₀ := R2H2.isConnected_smoothDomain hS_pf hd_per hv_succ hbdy hv_inj hS_ne hS_conn
  have hV₀_front : frontier V₀ = Set.range α₀ :=
    R2H2.frontier_smoothDomain_eq hS_pf hL hv_per hd_per hv_succ hbdy hv_inj hbdy_all
  have hV₀_sub_U' : V₀ ⊆ U' := by
    intro y hyV
    obtain ⟨c, hyc, hcS | ⟨c', hc'S, hadj⟩⟩ :=
      R2H2.smoothDomain_subset_cells hS_pf hd_per hv_succ hbdy hv_inj hyV
    · exact hS_in_U' c hcS hyc
    · by_cases hc_in : c ∈ S
      · exact hS_in_U' c hc_in hyc
      · have hcE : c ∈ R2H2.exteriorComp P M := by simpa [S, R2H2.fillHoles] using hc_in
        have hc'P : c' ∈ P := R2H2.mem_of_adj_exteriorComp hc'S hcE (R2H2.adj4_symm hadj)
        obtain ⟨q, hqF0, hq1, hq2, hq3, hq4⟩ := hc'P
        have hdiff : -1 ≤ c.1 - c'.1 ∧ c.1 - c'.1 ≤ 1 ∧ -1 ≤ c.2 - c'.2 ∧ c.2 - c'.2 ≤ 1 := by
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> omega
        exact hfine_in_U' c q hqF0 (by omega) (by omega) (by omega) (by omega) hyc
  let α : Circle → ℝ² := fun s => T.symm (α₀ s)
  let V : Set ℝ² := T ⁻¹' V₀
  have hα_sm : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α := by
    have hη_inv : 0 < η⁻¹ := inv_pos.mpr hη_pos
    have hres := OMA.R_InscribedSquare_inscribed_square_problem_R2.smoothEmbedding_affine_rescale
      α₀ hα₀_sm (-(η⁻¹ • p₀)) hη_inv
    have heq : (fun s : Circle => (η⁻¹)⁻¹ • (α₀ s - (-(η⁻¹ • p₀)))) = α := by
      ext s i
      simp [α, T, smul_add, smul_smul, mul_inv_cancel₀ hη_pos.ne', add_comm]
    rwa [heq] at hres
  have hV_open : IsOpen V := hV₀_open.preimage T.continuous
  have hV_sub_U : V ⊆ U := fun x hx => by simpa [U'] using hV₀_sub_U' hx
  have hV_bdd : Bornology.IsBounded V := hU_bdd.subset hV_sub_U
  have hV_conn : IsConnected V := by
    have heq : V = T.symm '' V₀ := by
      ext x
      exact ⟨fun hx => ⟨T x, hx, T.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa [V] using hy⟩
    rw [heq]
    exact hV₀_conn.image T.symm T.symm.continuous.continuousOn
  have hV_front : frontier V = Set.range α := by
    rw [show frontier V = T ⁻¹' frontier V₀ from (T.preimage_frontier V₀).symm, hV₀_front]
    ext x
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, by dsimp [α]; rw [hs, T.symm_apply_apply]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s, by dsimp [α]; simp⟩
  have hball_sub_V : Metric.ball p₀ r ⊆ V := by
    intro x hx
    have hW_mem : (⌊(x 0 - p₀ 0) / h⌋, ⌊(x 1 - p₀ 1) / h⌋) ∈ W0 :=
      hball_cell_W0 x (Metric.ball_subset_closedBall hx)
    let c : ℤ × ℤ := (⌊(T x) 0⌋, ⌊(T x) 1⌋)
    have hTx_c : T x ∈ R2H2.closedCell c :=
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hc_F0 : c ∈ F0 := by
      show (⌊(T x) 0⌋ / 3, ⌊(T x) 1⌋ / 3) ∈ W0
      have hdiv3 : ∀ u : ℝ, ⌊u / η⌋ / 3 = ⌊u / h⌋ := by
        intro u
        have h1 : (⌊u / η⌋ : ℝ) ≤ u / η := Int.floor_le _
        have h2 : u / η < (⌊u / η⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h3 : u / h = (u / η) / 3 := by dsimp [η]; field_simp [hh_pos.ne']
        symm
        rw [h3, Int.floor_eq_iff]
        constructor
        · have : 3 * (⌊u / η⌋ / 3) ≤ ⌊u / η⌋ := by omega
          have : (3 : ℝ) * ((⌊u / η⌋ / 3 : ℤ) : ℝ) ≤ (⌊u / η⌋ : ℝ) := by exact_mod_cast this
          linarith
        · have : ⌊u / η⌋ + 1 ≤ 3 * (⌊u / η⌋ / 3 + 1) := by omega
          have : (⌊u / η⌋ : ℝ) + 1 ≤ (3 : ℝ) * (((⌊u / η⌋ / 3 : ℤ) : ℝ) + 1) := by exact_mod_cast this
          linarith
      have hT0 : (T x) 0 = (x 0 - p₀ 0) / η := by simp [T, div_eq_inv_mul]
      have hT1 : (T x) 1 = (x 1 - p₀ 1) / η := by simp [T, div_eq_inv_mul]
      rw [hT0, hT1, hdiv3, hdiv3]
      exact hW_mem
    exact R2H2.core_subset_smoothDomain hS_pf hd_per hv_succ hbdy hv_inj
      (R2H2.subset_fillHoles P M) hc_F0 hTx_c
  have hprox : ∀ s : Circle, ∃ t : Circle, dist (α s) (γ t) ≤ δ :=
    R2H2.boundary_prox_of_cycle hU_open hU_front hh_pos hh_δ rfl hbdy hno_uturn
  exact ⟨α, V, hα_sm, hV_open, hV_bdd, hV_conn, hV_front, hball_sub_V, hV_sub_U, hprox⟩
