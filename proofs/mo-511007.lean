import OMAStatements.S_mo_511007

namespace OMA.X_mo_511007

open Set

/-- An axis-parallel square specified by its lower corner and positive side length. -/
structure Square where
  left : ℝ
  bottom : ℝ
  side : ℝ
  positive : 0 < side

abbrev Square.right (Q : Square) : ℝ := Q.left + Q.side
abbrev Square.top (Q : Square) : ℝ := Q.bottom + Q.side

def Square.Has (Q : Square) (x y : ℝ) : Prop :=
  Q.left ≤ x ∧ x ≤ Q.right ∧ Q.bottom ≤ y ∧ y ≤ Q.top

def Square.Away (Q : Square) (x y : ℝ) : Prop :=
  x < Q.left ∨ Q.right < x ∨ y < Q.bottom ∨ Q.top < y

def Square.Apart (Q B : Square) : Prop :=
  Q.right ≤ B.left ∨ B.right ≤ Q.left ∨ Q.top ≤ B.bottom ∨ B.top ≤ Q.bottom

def Square.Touches (Q B : Square) : Prop :=
  Q.left ≤ B.right ∧ B.left ≤ Q.right ∧ Q.bottom ≤ B.top ∧ B.bottom ≤ Q.top

def Within (x y : ℝ) : Prop := -10000 < x ∧ x < 10000 ∧ -10000 < y ∧ y < 10000

def OpenPoint (holes : Set Square) (x y : ℝ) : Prop :=
  Within x y ∧ ∀ H ∈ holes, H.Away x y

def Outer (Q : Square) : Prop :=
  Q.left = -10000 ∨ Q.right = 10000 ∨ Q.bottom = -10000 ∨ Q.top = 10000

/-- The coordinate conditions inherited from a tiling of the punctured outer square. -/
structure Packing (holes : Set Square) where
  tiles : Set Square
  covers : ∀ x y, OpenPoint holes x y → ∃ Q ∈ tiles, Q.Has x y
  contact : ∀ Q ∈ tiles, Outer Q ∨ ∃ H ∈ holes, Q.Touches H
  avoid : ∀ Q ∈ tiles, ∀ H ∈ holes, Q.Apart H
  separate : ∀ Q ∈ tiles, ∀ B ∈ tiles, Q = B ∨ Q.Apart B

variable {holes : Set Square}

theorem Square.has_not_away {Q : Square} {x y : ℝ} (h : Q.Has x y) : ¬ Q.Away x y := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  rintro (h | h | h | h) <;> linarith

theorem Square.touch_point {Q B : Square} (h : Q.Touches B) :
    ∃ x y, Q.Has x y ∧ B.Has x y := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  have hQ := Q.positive
  have hB := B.positive
  refine ⟨max Q.left B.left, max Q.bottom B.bottom, ?_, ?_⟩
  · exact ⟨le_max_left .., max_le (by linarith) h₂, le_max_left .., max_le (by linarith) h₄⟩
  · exact ⟨le_max_right .., max_le h₁ (by linarith), le_max_right .., max_le h₃ (by linarith)⟩

theorem Packing.cannot_fit (P : Packing holes) {Q : Square} (hQ : Q ∈ P.tiles)
    (inside : ∀ x y, Q.Has x y → OpenPoint holes x y) : False := by
  rcases P.contact Q hQ with h | ⟨B,hB,ht⟩
  · have hs := Q.positive
    have h₁ := (inside Q.left Q.bottom ⟨le_rfl, by linarith, le_rfl, by linarith⟩).1
    have h₂ := (inside Q.right Q.top ⟨by linarith, le_rfl, by linarith, le_rfl⟩).1
    rcases h₁ with ⟨ha,_,hb,_⟩
    rcases h₂ with ⟨_,hc,_,hd⟩
    rcases h with h | h | h | h <;> linarith
  · obtain ⟨x,y,hx,hy⟩ := Square.touch_point ht
    exact Square.has_not_away hy ((inside x y hx).2 B hB)

abbrev SegmentInside (holes : Set Square) (a b c d : ℝ) : Prop :=
  ∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → OpenPoint holes x y

/-- The relative interior of a horizontal wall misses every tile interior. -/
def HWall (P : Packing holes) (a b y : ℝ) : Prop :=
  ∀ Q ∈ P.tiles, Q.bottom < y → y < Q.top → Q.right ≤ a ∨ b ≤ Q.left

/-- The relative interior of a vertical wall misses every tile interior. -/
def VWall (P : Packing holes) (a b x : ℝ) : Prop :=
  ∀ Q ∈ P.tiles, Q.left < x → x < Q.right → Q.top ≤ a ∨ b ≤ Q.bottom

theorem HWall.restrict {P : Packing holes} {a b y a' b' : ℝ}
    (h : HWall P a b y) (ha : a ≤ a') (hb : b' ≤ b) : HWall P a' b' y := by
  intro Q hQ h₁ h₂
  exact (h Q hQ h₁ h₂).imp (·.trans ha) (hb.trans ·)

theorem VWall.restrict {P : Packing holes} {a b x a' b' : ℝ}
    (h : VWall P a b x) (ha : a ≤ a') (hb : b' ≤ b) : VWall P a' b' x := by
  intro Q hQ h₁ h₂
  exact (h Q hQ h₁ h₂).imp (·.trans ha) (hb.trans ·)

theorem HWall.join {P : Packing holes} {a b c d y : ℝ}
    (h₁ : HWall P a b y) (h₂ : HWall P c d y) (h : c ≤ b) : HWall P a d y := by
  intro Q hQ h₃ h₄
  have hp := Q.positive
  rcases h₁ Q hQ h₃ h₄ with h₁ | h₁
  · exact Or.inl h₁
  rcases h₂ Q hQ h₃ h₄ with h₂ | h₂
  · exfalso
    linarith
  · exact Or.inr h₂

theorem Packing.hbottom (P : Packing holes) {A : Square} (hA : A ∈ P.tiles) :
    HWall P A.left A.right A.bottom := by
  intro B hB h₁ h₂
  rcases P.separate B hB A hA with he | hs
  · subst B
    exfalso
    linarith
  rcases hs with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    linarith
  · have hp := A.positive
    exfalso
    linarith

theorem Packing.htop (P : Packing holes) {A : Square} (hA : A ∈ P.tiles) :
    HWall P A.left A.right A.top := by
  intro B hB h₁ h₂
  rcases P.separate B hB A hA with he | hs
  · subst B
    exfalso
    linarith
  rcases hs with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hp := A.positive
    exfalso
    linarith
  · exfalso
    linarith

theorem Packing.vleft (P : Packing holes) {A : Square} (hA : A ∈ P.tiles) :
    VWall P A.bottom A.top A.left := by
  intro B hB h₁ h₂
  rcases P.separate B hB A hA with he | hs
  · subst B
    exfalso
    linarith
  rcases hs with h | h | h | h
  · exfalso
    linarith
  · have hp := A.positive
    exfalso
    linarith
  · exact Or.inl h
  · exact Or.inr h

theorem Packing.vright (P : Packing holes) {A : Square} (hA : A ∈ P.tiles) :
    VWall P A.bottom A.top A.right := by
  intro B hB h₁ h₂
  rcases P.separate B hB A hA with he | hs
  · subst B
    exfalso
    linarith
  rcases hs with h | h | h | h
  · have hp := A.positive
    exfalso
    linarith
  · exfalso
    linarith
  · exact Or.inl h
  · exact Or.inr h

theorem HWall.above {P : Packing holes} {a b c x y : ℝ} {Q : Square}
    (wall : HWall P a b c) (hQ : Q ∈ P.tiles) (hx : a < x ∧ x < b) (hy : c < y)
    (hxy : Q.Has x y) : c ≤ Q.bottom := by
  by_contra! h
  rcases hxy with ⟨h₁,h₂,h₃,h₄⟩
  have := wall Q hQ h (by linarith)
  rcases this with h' | h' <;> linarith [hx.1, hx.2]

theorem HWall.below {P : Packing holes} {a b c x y : ℝ} {Q : Square}
    (wall : HWall P a b c) (hQ : Q ∈ P.tiles) (hx : a < x ∧ x < b) (hy : y < c)
    (hxy : Q.Has x y) : Q.top ≤ c := by
  by_contra! h
  rcases hxy with ⟨h₁,h₂,h₃,h₄⟩
  have := wall Q hQ (by linarith) h
  rcases this with h' | h' <;> linarith [hx.1, hx.2]

theorem VWall.right_of {P : Packing holes} {a b c x y : ℝ} {Q : Square}
    (wall : VWall P a b c) (hQ : Q ∈ P.tiles) (hy : a < y ∧ y < b) (hx : c < x)
    (hxy : Q.Has x y) : c ≤ Q.left := by
  by_contra! h
  rcases hxy with ⟨h₁,h₂,h₃,h₄⟩
  have := wall Q hQ h (by linarith)
  rcases this with h' | h' <;> linarith [hy.1, hy.2]

theorem VWall.left_of {P : Packing holes} {a b c x y : ℝ} {Q : Square}
    (wall : VWall P a b c) (hQ : Q ∈ P.tiles) (hy : a < y ∧ y < b) (hx : x < c)
    (hxy : Q.Has x y) : Q.right ≤ c := by
  by_contra! h
  rcases hxy with ⟨h₁,h₂,h₃,h₄⟩
  have := wall Q hQ (by linarith) h
  rcases this with h' | h' <;> linarith [hy.1, hy.2]

/-- Trotter's tunnel argument. The midpoint tile would lie strictly away from the domain boundary. -/
theorem Packing.horizontal_gap (P : Packing holes) {a b c d : ℝ}
    (h₁ : HWall P a b c) (h₂ : HWall P a b d) (hle : c ≤ d)
    (hlong : 2 * (d - c) < b - a) (hclean : SegmentInside holes a b c d) : c = d := by
  by_contra h
  have hc : c < d := lt_of_le_of_ne hle h
  let x := (a + b) / 2
  let y := (c + d) / 2
  have hxab : a < x ∧ x < b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hycd : c < y ∧ y < d := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  obtain ⟨Q,hQ,hxy⟩ := P.covers x y (hclean _ _ hxab.1.le hxab.2.le hycd.1.le hycd.2.le)
  have hlo := h₁.above hQ hxab hycd.1 hxy
  have hhi := h₂.below hQ hxab hycd.2 hxy
  apply P.cannot_fit hQ
  intro u v huv
  dsimp [Square.Has, x, y] at hxy
  rcases hxy with ⟨hx₁,hx₂,_,_⟩
  rcases huv with ⟨hu₁,hu₂,hv₁,hv₂⟩
  exact hclean u v (by linarith) (by linarith) (hlo.trans hv₁) (hv₂.trans hhi)

theorem Packing.vertical_gap (P : Packing holes) {a b c d : ℝ}
    (h₁ : VWall P c d a) (h₂ : VWall P c d b) (hle : a ≤ b)
    (hlong : 2 * (b - a) < d - c) (hclean : SegmentInside holes a b c d) : a = b := by
  by_contra h
  have ha : a < b := lt_of_le_of_ne hle h
  let x := (a + b) / 2
  let y := (c + d) / 2
  have hxab : a < x ∧ x < b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hycd : c < y ∧ y < d := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  obtain ⟨Q,hQ,hxy⟩ := P.covers x y (hclean _ _ hxab.1.le hxab.2.le hycd.1.le hycd.2.le)
  have hlo := h₁.right_of hQ hycd hxab.1 hxy
  have hhi := h₂.left_of hQ hycd hxab.2 hxy
  apply P.cannot_fit hQ
  intro u v huv
  dsimp [Square.Has, x, y] at hxy
  rcases hxy with ⟨_,_,hy₁,hy₂⟩
  rcases huv with ⟨hu₁,hu₂,hv₁,hv₂⟩
  exact hclean u v (hlo.trans hu₁) (hu₂.trans hhi) (by linarith) (by linarith)

theorem Packing.flush_bottom (P : Packing holes) {Q : Square} (hQ : Q ∈ P.tiles)
    {x y b w : ℝ} (p : Q.Has x y) (_hw : 0 < w) (hs : 2 * w ≤ Q.side)
    (hy : b < y) (hg : 2 * (y - b) < w) (hwall : HWall P (x - w) (x + w) b)
    (hclear : SegmentInside holes (x - w) (x + w) b y) : Q.bottom = b := by
  have hb := hwall.above hQ ⟨by linarith, by linarith⟩ hy p
  obtain ⟨hx₁,hx₂,hy₁,_⟩ := p
  by_cases h : x + w ≤ Q.right
  · exact (P.horizontal_gap (hwall.restrict (by linarith) le_rfl)
      ((P.hbottom hQ).restrict hx₁ h) hb (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v (by linarith) hu₂ hv₁ (hv₂.trans hy₁))).symm
  · have hx : Q.left ≤ x - w := by linarith
    exact (P.horizontal_gap (hwall.restrict le_rfl (by linarith))
      ((P.hbottom hQ).restrict hx hx₂) hb (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v hu₁ (by linarith) hv₁ (hv₂.trans hy₁))).symm

theorem Packing.flush_top (P : Packing holes) {Q : Square} (hQ : Q ∈ P.tiles)
    {x y t w : ℝ} (p : Q.Has x y) (_hw : 0 < w) (hs : 2 * w ≤ Q.side)
    (hy : y < t) (hg : 2 * (t - y) < w) (hwall : HWall P (x - w) (x + w) t)
    (hclear : SegmentInside holes (x - w) (x + w) y t) : Q.top = t := by
  have ht := hwall.below hQ ⟨by linarith, by linarith⟩ hy p
  obtain ⟨hx₁,hx₂,_,hy₂⟩ := p
  by_cases h : x + w ≤ Q.right
  · exact P.horizontal_gap ((P.htop hQ).restrict hx₁ h)
      (hwall.restrict (by linarith) le_rfl) ht (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v (by linarith) hu₂ (hy₂.trans hv₁) hv₂)
  · have hx : Q.left ≤ x - w := by linarith
    exact P.horizontal_gap ((P.htop hQ).restrict hx hx₂)
      (hwall.restrict le_rfl (by linarith)) ht (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v hu₁ (by linarith) (hy₂.trans hv₁) hv₂)

theorem Packing.flush_left (P : Packing holes) {Q : Square} (hQ : Q ∈ P.tiles)
    {x y l w : ℝ} (p : Q.Has x y) (_hw : 0 < w) (hs : 2 * w ≤ Q.side)
    (hx : l < x) (hg : 2 * (x - l) < w) (hwall : VWall P (y - w) (y + w) l)
    (hclear : SegmentInside holes l x (y - w) (y + w)) : Q.left = l := by
  have hl := hwall.right_of hQ ⟨by linarith, by linarith⟩ hx p
  obtain ⟨hx₁,_,hy₁,hy₂⟩ := p
  by_cases h : y + w ≤ Q.top
  · exact (P.vertical_gap (hwall.restrict (by linarith) le_rfl)
      ((P.vleft hQ).restrict hy₁ h) hl (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v hu₁ (hu₂.trans hx₁) (by linarith) hv₂)).symm
  · have hy : Q.bottom ≤ y - w := by linarith
    exact (P.vertical_gap (hwall.restrict le_rfl (by linarith))
      ((P.vleft hQ).restrict hy hy₂) hl (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v hu₁ (hu₂.trans hx₁) hv₁ (by linarith))).symm

theorem Packing.flush_right (P : Packing holes) {Q : Square} (hQ : Q ∈ P.tiles)
    {x y r w : ℝ} (p : Q.Has x y) (_hw : 0 < w) (hs : 2 * w ≤ Q.side)
    (hx : x < r) (hg : 2 * (r - x) < w) (hwall : VWall P (y - w) (y + w) r)
    (hclear : SegmentInside holes x r (y - w) (y + w)) : Q.right = r := by
  have hr := hwall.left_of hQ ⟨by linarith, by linarith⟩ hx p
  obtain ⟨_,hx₂,hy₁,hy₂⟩ := p
  by_cases h : y + w ≤ Q.top
  · exact P.vertical_gap ((P.vright hQ).restrict hy₁ h)
      (hwall.restrict (by linarith) le_rfl) hr (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v (hx₂.trans hu₁) hu₂ (by linarith) hv₂)
  · have hy : Q.bottom ≤ y - w := by linarith
    exact P.vertical_gap ((P.vright hQ).restrict hy hy₂)
      (hwall.restrict le_rfl (by linarith)) hr (by linarith)
      (fun u v hu₁ hu₂ hv₁ hv₂ => hclear u v (hx₂.trans hu₁) hu₂ hv₁ (by linarith))

theorem Square.outer_dist {Q : Square} {x y m : ℝ} (hQ : Outer Q) (p : Q.Has x y)
    (hx₁ : -m ≤ x) (hx₂ : x ≤ m) (hy₁ : -m ≤ y) (hy₂ : y ≤ m) : 10000 - m ≤ Q.side := by
  rcases p with ⟨h₁,h₂,h₃,h₄⟩
  rcases hQ with h | h | h | h <;> linarith

def Square.swap (Q : Square) : Square := ⟨Q.bottom, Q.left, Q.side, Q.positive⟩

def Square.flip (Q : Square) : Square := ⟨-Q.right, Q.bottom, Q.side, Q.positive⟩

@[simp] theorem Square.swap_left (Q : Square) : Q.swap.left = Q.bottom := rfl
@[simp] theorem Square.swap_right (Q : Square) : Q.swap.right = Q.top := rfl
@[simp] theorem Square.swap_bottom (Q : Square) : Q.swap.bottom = Q.left := rfl
@[simp] theorem Square.swap_top (Q : Square) : Q.swap.top = Q.right := rfl
@[simp] theorem Square.swap_side (Q : Square) : Q.swap.side = Q.side := rfl
@[simp] theorem Square.flip_left (Q : Square) : Q.flip.left = -Q.right := rfl
@[simp] theorem Square.flip_right (Q : Square) : Q.flip.right = -Q.left := by
  change -(Q.left + Q.side) + Q.side = -Q.left
  ring
@[simp] theorem Square.flip_bottom (Q : Square) : Q.flip.bottom = Q.bottom := rfl
@[simp] theorem Square.flip_top (Q : Square) : Q.flip.top = Q.top := rfl
@[simp] theorem Square.flip_side (Q : Square) : Q.flip.side = Q.side := rfl

@[simp] theorem Square.swap_swap (Q : Square) : Q.swap.swap = Q := by cases Q; rfl

@[simp] theorem Square.flip_flip (Q : Square) : Q.flip.flip = Q := by
  cases Q with
  | mk x y s hs =>
    have : -(-(x + s) + s) = x := by ring
    unfold flip
    congr

@[simp] theorem Square.swap_has (Q : Square) (x y : ℝ) :
    Q.swap.Has y x ↔ Q.Has x y := by simp only [Has, swap_left, swap_right, swap_bottom, swap_top]; tauto

@[simp] theorem Square.flip_has (Q : Square) (x y : ℝ) :
    Q.flip.Has (-x) y ↔ Q.Has x y := by
  simp only [Has, flip_left, flip_right, flip_bottom, flip_top, neg_le_neg_iff]
  tauto

@[simp] theorem Square.swap_away (Q : Square) (x y : ℝ) :
    Q.swap.Away y x ↔ Q.Away x y := by simp only [Away, swap_left, swap_right, swap_bottom, swap_top]; tauto

@[simp] theorem Square.flip_away (Q : Square) (x y : ℝ) :
    Q.flip.Away (-x) y ↔ Q.Away x y := by
  simp only [Away, flip_left, flip_right, flip_bottom, flip_top, neg_lt_neg_iff]
  tauto

@[simp] theorem Square.swap_apart (Q B : Square) :
    Q.swap.Apart B.swap ↔ Q.Apart B := by simp only [Apart, swap_left, swap_right, swap_bottom, swap_top]; tauto

@[simp] theorem Square.flip_apart (Q B : Square) :
    Q.flip.Apart B.flip ↔ Q.Apart B := by
  simp only [Apart, flip_left, flip_right, flip_bottom, flip_top, neg_le_neg_iff]
  tauto

@[simp] theorem Square.swap_touches (Q B : Square) :
    Q.swap.Touches B.swap ↔ Q.Touches B := by
  simp only [Touches, swap_left, swap_right, swap_bottom, swap_top]
  tauto

@[simp] theorem Square.flip_touches (Q B : Square) :
    Q.flip.Touches B.flip ↔ Q.Touches B := by
  simp only [Touches, flip_left, flip_right, flip_bottom, flip_top, neg_le_neg_iff]
  tauto

@[simp] theorem Square.swap_outer (Q : Square) :
    Outer Q.swap ↔ Outer Q := by
  simp only [Outer, swap_left, swap_right, swap_bottom, swap_top]
  tauto

@[simp] theorem Square.flip_outer (Q : Square) :
    Outer Q.flip ↔ Outer Q := by
  simp only [Outer, flip_left, flip_right, flip_bottom, flip_top]
  have h₁ : -Q.right = (-10000 : ℝ) ↔ Q.right = 10000 := ⟨by intro h; linarith, by intro h; linarith⟩
  have h₂ : -Q.left = (10000 : ℝ) ↔ Q.left = -10000 := ⟨by intro h; linarith, by intro h; linarith⟩
  rw [h₁,h₂]
  tauto

@[simp] theorem open_swap (x y : ℝ) :
    OpenPoint (Square.swap '' holes) y x ↔ OpenPoint holes x y := by
  simp only [OpenPoint, Within, forall_mem_image, Square.swap_away]
  tauto

@[simp] theorem open_flip (x y : ℝ) :
    OpenPoint (Square.flip '' holes) (-x) y ↔ OpenPoint holes x y := by
  simp only [OpenPoint, Within, forall_mem_image, Square.flip_away]
  constructor <;> rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h⟩ <;> exact ⟨⟨by linarith, by linarith,h₃,h₄⟩,h⟩

def Packing.swap (P : Packing holes) : Packing (Square.swap '' holes) where
  tiles := Square.swap '' P.tiles
  covers y x h := by
    obtain ⟨Q,hQ,hxy⟩ := P.covers x y (open_swap x y |>.mp h)
    exact ⟨Q.swap, mem_image_of_mem _ hQ, (Q.swap_has x y).mpr hxy⟩
  contact := by
    rintro _ ⟨Q,hQ,rfl⟩
    rcases P.contact Q hQ with h | ⟨B,hB,h⟩
    · exact Or.inl ((Q.swap_outer).mpr h)
    · exact Or.inr ⟨B.swap, mem_image_of_mem _ hB, (Q.swap_touches B).mpr h⟩
  avoid := by
    rintro _ ⟨Q,hQ,rfl⟩ _ ⟨B,hB,rfl⟩
    exact (Q.swap_apart B).mpr (P.avoid Q hQ B hB)
  separate := by
    rintro _ ⟨Q,hQ,rfl⟩ _ ⟨B,hB,rfl⟩
    exact (P.separate Q hQ B hB).imp (congrArg Square.swap) (Q.swap_apart B).mpr

def Packing.flip (P : Packing holes) : Packing (Square.flip '' holes) where
  tiles := Square.flip '' P.tiles
  covers x y h := by
    have h' : OpenPoint (Square.flip '' holes) (-(-x)) y := by simpa using h
    obtain ⟨Q,hQ,hxy⟩ := P.covers (-x) y (open_flip (-x) y |>.mp h')
    exact ⟨Q.flip, mem_image_of_mem _ hQ, by simpa using (Q.flip_has (-x) y).mpr hxy⟩
  contact := by
    rintro _ ⟨Q,hQ,rfl⟩
    rcases P.contact Q hQ with h | ⟨B,hB,h⟩
    · exact Or.inl ((Q.flip_outer).mpr h)
    · exact Or.inr ⟨B.flip, mem_image_of_mem _ hB, (Q.flip_touches B).mpr h⟩
  avoid := by
    rintro _ ⟨Q,hQ,rfl⟩ _ ⟨B,hB,rfl⟩
    exact (Q.flip_apart B).mpr (P.avoid Q hQ B hB)
  separate := by
    rintro _ ⟨Q,hQ,rfl⟩ _ ⟨B,hB,rfl⟩
    exact (P.separate Q hQ B hB).imp (congrArg Square.flip) (Q.flip_apart B).mpr

theorem VWall.swap {P : Packing holes} {a b x : ℝ} (h : VWall P a b x) :
    HWall P.swap a b x := by
  rintro _ ⟨Q,hQ,rfl⟩
  simpa only [Square.swap_bottom, Square.swap_top, Square.swap_right, Square.swap_left] using h Q hQ

theorem HWall.swap {P : Packing holes} {a b y : ℝ} (h : HWall P a b y) :
    VWall P.swap a b y := by
  rintro _ ⟨Q,hQ,rfl⟩
  simpa only [Square.swap_left, Square.swap_right, Square.swap_top, Square.swap_bottom] using h Q hQ

theorem VWall.flip {P : Packing holes} {a b x : ℝ} (h : VWall P a b x) :
    VWall P.flip a b (-x) := by
  rintro _ ⟨Q,hQ,rfl⟩
  simp only [Square.flip_left, Square.flip_right, Square.flip_top, Square.flip_bottom, neg_lt_neg_iff]
  exact fun h₁ h₂ => h Q hQ h₂ h₁

theorem HWall.flip {P : Packing holes} {a b y : ℝ} (h : HWall P a b y) :
    HWall P.flip (-b) (-a) y := by
  rintro _ ⟨Q,hQ,rfl⟩
  simp only [Square.flip_left, Square.flip_right, Square.flip_top, Square.flip_bottom, neg_le_neg_iff]
  exact fun h₁ h₂ => (h Q hQ h₁ h₂).symm


def Local (holes : Set Square) (H : Square) : Prop :=
  SegmentInside (holes \ {H}) (H.left - 40) (H.right + 40) (H.bottom - 40) (H.top + 40)

theorem Local.openPoint {H : Square} (loc : Local holes H) {x y : ℝ}
    (hx₁ : H.left - 40 ≤ x) (hx₂ : x ≤ H.right + 40)
    (hy₁ : H.bottom - 40 ≤ y) (hy₂ : y ≤ H.top + 40)
    (ha : H.Away x y) : OpenPoint holes x y := by
  obtain ⟨hwin,haway⟩ := loc x y hx₁ hx₂ hy₁ hy₂
  refine ⟨hwin, ?_⟩
  intro B hB
  by_cases e : B = H
  · simpa only [e] using ha
  · exact haway B ⟨hB,e⟩

theorem Local.swap {H : Square} (loc : Local holes H) : Local (Square.swap '' holes) H.swap := by
  intro y x h₁ h₂ h₃ h₄
  obtain ⟨hw,ha⟩ := loc x y h₃ h₄ h₁ h₂
  refine ⟨⟨hw.2.2.1,hw.2.2.2,hw.1,hw.2.1⟩, ?_⟩
  rintro _ ⟨⟨B,hB,rfl⟩,hn⟩
  exact (B.swap_away x y).mpr (ha B ⟨hB, fun e => hn (congrArg Square.swap e)⟩)

theorem Local.flip {H : Square} (loc : Local holes H) : Local (Square.flip '' holes) H.flip := by
  intro x y h₁ h₂ h₃ h₄
  rw [Square.flip_left] at h₁
  rw [Square.flip_right] at h₂
  obtain ⟨hw,ha⟩ := loc (-x) y (by linarith) (by linarith) h₃ h₄
  refine ⟨⟨by linarith [hw.2.1],by linarith [hw.1],hw.2.2.1,hw.2.2.2⟩, ?_⟩
  rintro _ ⟨⟨B,hB,rfl⟩,hn⟩
  simpa using (B.flip_away (-x) y).mpr (ha B ⟨hB,fun e => hn (congrArg Square.flip e)⟩)

theorem Packing.local_contact (P : Packing holes) {H Q : Square}
    (loc : Local holes H) (hQ : Q ∈ P.tiles) {x y : ℝ} (p : Q.Has x y)
    (hx₁ : H.left - 8 ≤ x) (hx₂ : x ≤ H.right + 8)
    (hy₁ : H.bottom - 8 ≤ y) (hy₂ : y ≤ H.top + 8)
    (hs : Q.side < 30) : Q.Touches H := by
  by_contra ht
  apply P.cannot_fit hQ
  intro u v huv
  have h := H.positive
  rcases p with ⟨p₁,p₂,p₃,p₄⟩
  rcases huv with ⟨q₁,q₂,q₃,q₄⟩
  apply loc.openPoint <;> try linarith
  by_contra! hc
  apply ht
  simp only [Square.Away, not_or, not_lt] at hc
  exact ⟨q₁.trans hc.2.1, hc.1.trans q₂, q₃.trans hc.2.2.2, hc.2.2.1.trans q₄⟩

theorem Packing.tangent_mixed (P : Packing holes) {H L R : Square}
    (hH : H ∈ holes) (hside : H.side = 1) (loc : Local holes H)
    {a b : ℝ} (wall : HWall P a b H.bottom)
    (ha : a ≤ H.left - 7) (hb : H.right + 7 ≤ b)
    (hL : L ∈ P.tiles) (hR : R ∈ P.tiles)
    (hLb : L.bottom = H.bottom) (hRb : R.bottom = H.bottom)
    (hLr : L.right = H.left) (hRl : H.right ≤ R.left)
    (hRr : R.left ≤ H.right + 6) (hLs : 6 ≤ L.side) (hRs : 30 ≤ R.side) : False := by
  let x := R.left - (1 : ℝ)/100
  let y := H.bottom + 5
  have xnear : H.left < x ∧ x < R.left := by dsimp [x]; constructor <;> linarith
  obtain ⟨Q,hQ,hq⟩ := P.covers x y (by
    apply loc.openPoint <;> try (dsimp [x,y]; linarith)
    exact Or.inr (Or.inr (Or.inr (by dsimp [y]; linarith))))
  have ql := (P.vright hL).right_of hQ (x := x) (y := y)
    ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩ (by linarith [xnear.1]) hq
  have qr := (P.vleft hR).left_of hQ (x := x) (y := y)
    ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩ xnear.2 hq
  have qb := wall.above hQ (x := x) (y := y)
    ⟨by linarith [xnear.1], by linarith [xnear.2]⟩ (by dsimp [y]; linarith) hq
  have touch := P.local_contact loc hQ hq (by linarith [xnear.1]) (by linarith [xnear.2])
    (by dsimp [y]; linarith) (by dsimp [y]; linarith) (by linarith)
  rcases touch with ⟨ht₁,ht₂,ht₃,ht₄⟩
  have hqtop := hq.2.2.2
  change H.bottom + 5 ≤ Q.top at hqtop
  have eqL : L.right = Q.left := by
    refine P.vertical_gap ((P.vright hL).restrict (a' := H.bottom + 2) (b' := H.bottom + 5)
      (by linarith) (by linarith)) ((P.vleft hQ).restrict (by linarith) hqtop) ql
      (by linarith) ?_
    intro u v hu₁ hu₂ hv₁ hv₂
    apply loc.openPoint <;> try linarith
    exact Or.inr (Or.inr (Or.inr (by linarith)))
  have Xright : x ≤ Q.right := hq.2.1
  have eqB : Q.bottom = H.top := by
    rcases P.avoid Q hQ H hH with h | h | h | h <;> linarith [xnear.1]
  have eqForbidden : H.bottom = Q.bottom := by
    refine P.horizontal_gap
      (wall.restrict (a' := H.right + 1/4) (b' := H.right + 5/2) (by linarith) (by linarith))
      ((P.hbottom hQ).restrict (by linarith) (by linarith)) qb (by linarith) ?_
    intro u v hu₁ hu₂ hv₁ hv₂
    apply loc.openPoint <;> try linarith
    exact Or.inr (Or.inl (by linarith))
  linarith

/-- A wall along a hole cannot extend far beyond the hole on both sides. -/
theorem Packing.tangent_bottom (P : Packing holes) {H : Square}
    (hH : H ∈ holes) (hside : H.side = 1) (loc : Local holes H)
    {a b : ℝ} (wall : HWall P a b H.bottom)
    (ha : a ≤ H.left - 7) (hb : H.right + 7 ≤ b) : False := by
  let y := H.bottom + (1 : ℝ)/100
  let xL := H.left - 6
  let xR := H.right + 6
  obtain ⟨L,hL,hl⟩ := P.covers xL y (by
    apply loc.openPoint <;> try (dsimp [xL,y]; linarith)
    exact Or.inl (by dsimp [xL]; linarith))
  obtain ⟨R,hR,hr⟩ := P.covers xR y (by
    apply loc.openPoint <;> try (dsimp [xR,y]; linarith)
    exact Or.inr (Or.inl (by dsimp [xR]; linarith)))
  have hLs : 6 ≤ L.side := by
    by_contra! h
    obtain ⟨_,ht,_,_⟩ := P.local_contact loc hL hl
      (by dsimp [xL]; linarith) (by dsimp [xL]; linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) (by linarith)
    have := hl.1
    dsimp [xL] at this
    linarith
  have hRs : 6 ≤ R.side := by
    by_contra! h
    obtain ⟨ht,_,_,_⟩ := P.local_contact loc hR hr
      (by dsimp [xR]; linarith) (by dsimp [xR]; linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) (by linarith)
    have := hr.2.1
    dsimp [xR] at this
    linarith
  have hLb : L.bottom = H.bottom := by
    apply P.flush_bottom hL hl (w := 1) (by norm_num) (by linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; norm_num)
      (wall.restrict (by dsimp [xL]; linarith) (by dsimp [xL]; linarith))
    intro u v hu₁ hu₂ hv₁ hv₂
    dsimp [xL,y] at hu₁ hu₂ hv₂
    apply loc.openPoint <;> try linarith
    exact Or.inl (by linarith)
  have hRb : R.bottom = H.bottom := by
    apply P.flush_bottom hR hr (w := 1) (by norm_num) (by linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; norm_num)
      (wall.restrict (by dsimp [xR]; linarith) (by dsimp [xR]; linarith))
    intro u v hu₁ hu₂ hv₁ hv₂
    dsimp [xR,y] at hu₁ hu₂ hv₂
    apply loc.openPoint <;> try linarith
    exact Or.inr (Or.inl (by linarith))
  have hrL := hl.2.1
  have hlR := hr.1
  dsimp [xL] at hrL
  dsimp [xR] at hlR
  have lr : L.right ≤ H.left := by
    have hx := hl.1
    dsimp [xL] at hx
    rcases P.avoid L hL H hH with h | h | h | h <;> linarith
  have rl : H.right ≤ R.left := by
    have hx := hr.2.1
    dsimp [xR] at hx
    rcases P.avoid R hR H hH with h | h | h | h <;> linarith
  have largerL (h : ¬ L.Touches H) : 30 ≤ L.side := by
    by_contra! hn
    exact h (P.local_contact loc hL hl (by dsimp [xL]; linarith) (by dsimp [xL]; linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) hn)
  have largerR (h : ¬ R.Touches H) : 30 ≤ R.side := by
    by_contra! hn
    exact h (P.local_contact loc hR hr (by dsimp [xR]; linarith) (by dsimp [xR]; linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) hn)
  by_cases lt : L.Touches H <;> by_cases rt : R.Touches H
  · have leq : L.right = H.left := le_antisymm lr lt.2.1
    have req : R.left = H.right := le_antisymm rt.1 rl
    have he := P.vertical_gap
      ((P.vright hL).restrict (a' := H.bottom + 2) (b' := H.bottom + 5) (by linarith) (by linarith))
      ((P.vleft hR).restrict (by linarith) (by linarith)) (by linarith : L.right ≤ R.left)
      (by linarith) (by
        intro u v hu₁ hu₂ hv₁ hv₂
        apply loc.openPoint <;> try linarith
        exact Or.inr (Or.inr (Or.inr (by linarith))))
    linarith
  · exact P.tangent_mixed hH hside loc wall ha hb hL hR hLb hRb
      (le_antisymm lr lt.2.1) rl hlR hLs (largerR rt)
  · have enf : HWall P.flip (-b) (-a) H.flip.bottom := wall.flip
    exact P.flip.tangent_mixed (mem_image_of_mem _ hH) (by simpa) loc.flip enf
      (by simp only [Square.flip_left]; linarith) (by simp only [Square.flip_right]; linarith)
      (mem_image_of_mem _ hR) (mem_image_of_mem _ hL) hRb hLb
      (by simp only [Square.flip_left,Square.flip_right]; linarith [rt.1])
      (by simp only [Square.flip_left,Square.flip_right]; linarith)
      (by simp only [Square.flip_left,Square.flip_right]; linarith) hRs (largerL lt)
  · have largeL := largerL lt
    have largeR := largerR rt
    have he := P.vertical_gap
      ((P.vright hL).restrict (a' := H.bottom + 2) (b' := H.bottom + 29) (by linarith) (by linarith))
      ((P.vleft hR).restrict (by linarith) (by linarith)) (by linarith : L.right ≤ R.left)
      (by linarith) (by
        intro u v hu₁ hu₂ hv₁ hv₂
        apply loc.openPoint <;> try linarith
        exact Or.inr (Or.inr (Or.inr (by linarith))))
    linarith

theorem Packing.tangent_left (P : Packing holes) {H : Square}
    (hH : H ∈ holes) (hside : H.side = 1) (loc : Local holes H)
    {a b : ℝ} (wall : VWall P a b H.left)
    (ha : a ≤ H.bottom - 7) (hb : H.top + 7 ≤ b) : False :=
  P.swap.tangent_bottom (mem_image_of_mem _ hH) hside loc.swap wall.swap ha hb

theorem Packing.tangent_right (P : Packing holes) {H : Square}
    (hH : H ∈ holes) (hside : H.side = 1) (loc : Local holes H)
    {a b : ℝ} (wall : VWall P a b H.right)
    (ha : a ≤ H.bottom - 7) (hb : H.top + 7 ≤ b) : False := by
  have hw : VWall P.flip a b H.flip.left := wall.flip
  exact P.flip.tangent_left (mem_image_of_mem _ hH) hside loc.flip hw ha hb

theorem Packing.tangent_top (P : Packing holes) {H : Square}
    (hH : H ∈ holes) (hside : H.side = 1) (loc : Local holes H)
    {a b : ℝ} (wall : HWall P a b H.top)
    (ha : a ≤ H.left - 7) (hb : H.right + 7 ≤ b) : False :=
  P.swap.tangent_right (mem_image_of_mem _ hH) hside loc.swap wall.swap ha hb


noncomputable abbrev leftHole : Square := ⟨-51, -(1 : ℝ)/2, 1, by norm_num⟩
noncomputable abbrev rightHole : Square := ⟨50, -(1 : ℝ)/2, 1, by norm_num⟩
def twoHoles : Set Square := {leftHole, rightHole}

theorem left_in : leftHole ∈ twoHoles := by simp [twoHoles]
theorem right_in : rightHole ∈ twoHoles := by simp [twoHoles]

theorem open_two {x y : ℝ} (hw : Within x y) (hl : leftHole.Away x y)
    (hr : rightHole.Away x y) : OpenPoint twoHoles x y := by
  refine ⟨hw, ?_⟩
  simpa [twoHoles] using And.intro hl hr

theorem open_south (x y : ℝ) (hw : Within x y) (hy : y < -(1 : ℝ)/2) :
    OpenPoint twoHoles x y :=
  open_two hw (Or.inr (Or.inr (Or.inl hy))) (Or.inr (Or.inr (Or.inl hy)))

theorem open_north (x y : ℝ) (hw : Within x y) (hy : (1 : ℝ)/2 < y) :
    OpenPoint twoHoles x y := by
  have ht : -(1 : ℝ)/2 + 1 < y := by linarith
  exact open_two hw (Or.inr (Or.inr (Or.inr ht))) (Or.inr (Or.inr (Or.inr ht)))

theorem open_west (x y : ℝ) (hw : Within x y) (hx : x < -51) :
    OpenPoint twoHoles x y :=
  open_two hw (Or.inl hx) (Or.inl (by change x < (50 : ℝ); linarith))

theorem open_east (x y : ℝ) (hw : Within x y) (hx : 51 < x) :
    OpenPoint twoHoles x y := by
  exact open_two hw (Or.inr (Or.inl (by change (-51 : ℝ) + 1 < x; linarith)))
    (Or.inr (Or.inl (by change (50 : ℝ) + 1 < x; linarith)))

theorem open_between (x y : ℝ) (hw : Within x y) (hx₁ : -50 < x) (hx₂ : x < 50) :
    OpenPoint twoHoles x y :=
  open_two hw (Or.inr (Or.inl (by change (-51 : ℝ) + 1 < x; linarith))) (Or.inl hx₂)

theorem local_left : Local twoHoles leftHole := by
  intro x y hx₁ hx₂ hy₁ hy₂
  change (-51 : ℝ) - 40 ≤ x at hx₁
  change x ≤ (-51 : ℝ) + 1 + 40 at hx₂
  change (-(1 : ℝ)/2) - 40 ≤ y at hy₁
  change y ≤ (-(1 : ℝ)/2) + 1 + 40 at hy₂
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩, ?_⟩
  intro H hH
  have hh : H = leftHole ∨ H = rightHole := by simpa [twoHoles] using hH.1
  rcases hh with h | h
  · exact (hH.2 h).elim
  · subst H
    exact Or.inl (by change x < (50 : ℝ); linarith)

theorem local_right : Local twoHoles rightHole := by
  intro x y hx₁ hx₂ hy₁ hy₂
  change (50 : ℝ) - 40 ≤ x at hx₁
  change x ≤ (50 : ℝ) + 1 + 40 at hx₂
  change (-(1 : ℝ)/2) - 40 ≤ y at hy₁
  change y ≤ (-(1 : ℝ)/2) + 1 + 40 at hy₂
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩, ?_⟩
  intro H hH
  have hh : H = leftHole ∨ H = rightHole := by simpa [twoHoles] using hH.1
  rcases hh with h | h
  · subst H
    exact Or.inr (Or.inl (by change (-51 : ℝ) + 1 < x; linarith))
  · exact (hH.2 h).elim

abbrev TouchLeft (Q : Square) : Prop :=
  Q.left ≤ -50 ∧ -51 ≤ Q.right ∧ Q.bottom ≤ (1 : ℝ)/2 ∧ -(1 : ℝ)/2 ≤ Q.top

abbrev TouchRight (Q : Square) : Prop :=
  Q.left ≤ 51 ∧ 50 ≤ Q.right ∧ Q.bottom ≤ (1 : ℝ)/2 ∧ -(1 : ℝ)/2 ≤ Q.top

theorem Packing.two_contact (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles) :
    Outer Q ∨ TouchLeft Q ∨ TouchRight Q := by
  rcases P.contact Q hQ with h | ⟨H,hH,h⟩
  · exact Or.inl h
  · have hh : H = leftHole ∨ H = rightHole := by simpa [twoHoles] using hH
    rcases hh with hh | hh <;> subst H
    · exact Or.inr (Or.inl (by norm_num [Square.Touches, TouchLeft, leftHole, Square.right, Square.top] at h ⊢; exact h))
    · exact Or.inr (Or.inr (by norm_num [Square.Touches, TouchRight, rightHole, Square.right, Square.top] at h ⊢; exact h))

theorem Packing.avoid_left (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles) :
    Q.right ≤ -51 ∨ -50 ≤ Q.left ∨ Q.top ≤ -(1 : ℝ)/2 ∨ (1 : ℝ)/2 ≤ Q.bottom := by
  have h := P.avoid Q hQ leftHole left_in
  norm_num [Square.Apart, leftHole, Square.right, Square.top] at h ⊢
  exact h

theorem Packing.avoid_right (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles) :
    Q.right ≤ 50 ∨ 51 ≤ Q.left ∨ Q.top ≤ -(1 : ℝ)/2 ∨ (1 : ℝ)/2 ≤ Q.bottom := by
  have h := P.avoid Q hQ rightHole right_in
  norm_num [Square.Apart, rightHole, Square.right, Square.top] at h ⊢
  exact h

def Square.flipY (Q : Square) : Square := Q.swap.flip.swap

@[simp] theorem Square.flipY_left (Q : Square) : Q.flipY.left = Q.left := rfl
@[simp] theorem Square.flipY_right (Q : Square) : Q.flipY.right = Q.right := rfl
@[simp] theorem Square.flipY_bottom (Q : Square) : Q.flipY.bottom = -Q.top := rfl
@[simp] theorem Square.flipY_top (Q : Square) : Q.flipY.top = -Q.bottom := Square.flip_right Q.swap
@[simp] theorem Square.flipY_side (Q : Square) : Q.flipY.side = Q.side := rfl

@[simp] theorem Square.flipY_has (Q : Square) (x y : ℝ) :
    Q.flipY.Has x (-y) ↔ Q.Has x y := by
  simp only [Square.Has, flipY_left, flipY_right, flipY_bottom, flipY_top, neg_le_neg_iff]
  tauto

theorem flip_leftHole : leftHole.flip = rightHole := by
  unfold Square.flip
  congr 1
  norm_num

theorem flip_rightHole : rightHole.flip = leftHole := by
  unfold Square.flip
  congr 1
  norm_num

theorem flipY_leftHole : leftHole.flipY = leftHole := by
  unfold Square.flipY Square.swap Square.flip
  congr 1
  norm_num

theorem flipY_rightHole : rightHole.flipY = rightHole := by
  unfold Square.flipY Square.swap Square.flip
  congr 1
  norm_num

theorem flip_twoHoles : Square.flip '' twoHoles = twoHoles := by
  rw [twoHoles, Set.image_insert_eq, Set.image_singleton, flip_leftHole, flip_rightHole, pair_comm]

theorem flipY_twoHoles : Square.swap '' (Square.flip '' (Square.swap '' twoHoles)) = twoHoles := by
  rw [Set.image_image, Set.image_image]
  change Square.flipY '' twoHoles = twoHoles
  rw [twoHoles, Set.image_insert_eq, Set.image_singleton, flipY_leftHole, flipY_rightHole]

def Packing.relabel {h₁ h₂ : Set Square} (P : Packing h₁) (e : h₁ = h₂) : Packing h₂ :=
  e ▸ P

@[simp] theorem Packing.relabel_tiles {h₁ h₂ : Set Square} (P : Packing h₁) (e : h₁ = h₂) :
    (P.relabel e).tiles = P.tiles := by cases e; rfl

def Packing.mirror (P : Packing twoHoles) : Packing twoHoles := P.flip.relabel flip_twoHoles
def Packing.mirrorY (P : Packing twoHoles) : Packing twoHoles := P.swap.flip.swap.relabel flipY_twoHoles

theorem Packing.mirror_tile (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles) :
    Q.flip ∈ P.mirror.tiles := by
  rw [Packing.mirror, Packing.relabel_tiles]
  exact mem_image_of_mem Square.flip hQ

theorem Packing.mirrorY_tile (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles) :
    Q.flipY ∈ P.mirrorY.tiles := by
  rw [Packing.mirrorY, Packing.relabel_tiles]
  exact mem_image_of_mem Square.swap (mem_image_of_mem Square.flip (mem_image_of_mem Square.swap hQ))

theorem HWall.mirror {P : Packing twoHoles} {a b y : ℝ} (h : HWall P a b y) :
    HWall P.mirror (-b) (-a) y := by
  simpa only [HWall, Packing.mirror, Packing.relabel_tiles] using h.flip

theorem VWall.mirror {P : Packing twoHoles} {a b x : ℝ} (h : VWall P a b x) :
    VWall P.mirror a b (-x) := by
  simpa only [VWall, Packing.mirror, Packing.relabel_tiles] using h.flip

structure Central (P : Packing twoHoles) (Q : Square) : Prop where
  mem : Q ∈ P.tiles
  origin : Q.Has 0 0
  left_bound : -50 ≤ Q.left
  right_bound : Q.right ≤ 50
  small : Q.side ≤ 100
  large : 50 ≤ Q.side
  contact : Q.left = -50 ∨ Q.right = 50

theorem central_of_origin (P : Packing twoHoles) {Q : Square} (hQ : Q ∈ P.tiles)
    (h0 : Q.Has 0 0) : Central P Q := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := h0
  have hl : -50 ≤ Q.left := by
    rcases P.avoid_left hQ with h | h | h | h <;> linarith
  have hr : Q.right ≤ 50 := by
    rcases P.avoid_right hQ with h | h | h | h <;> linarith
  have hs : Q.side ≤ 100 := by linarith
  have hc : Q.left = -50 ∨ Q.right = 50 := by
    rcases P.two_contact hQ with h | h | h
    · rcases h with h | h | h | h <;> linarith
    · exact Or.inl (le_antisymm h.1 hl)
    · exact Or.inr (le_antisymm hr h.2.1)
  refine ⟨hQ,⟨hx₁,hx₂,hy₁,hy₂⟩,hl,hr,?_,?_,hc⟩
  · exact hs
  · rcases hc with h | h <;> linarith

theorem central_oriented (P : Packing twoHoles) :
    ∃ (F : Packing twoHoles) (Q : Square), Central F Q ∧ Q.bottom ≤ -42 := by
  obtain ⟨Q,hQ,h0⟩ := P.covers 0 0 (open_between 0 0 (by norm_num [Within]) (by norm_num) (by norm_num))
  have hC := central_of_origin P hQ h0
  by_cases hb : Q.bottom ≤ -42
  · exact ⟨P,Q,hC,hb⟩
  have ht : 42 ≤ Q.top := by
    by_contra! hn
    rcases hC.contact with h | h
    · have hw : VWall P Q.bottom Q.top leftHole.right := by
        have hh : Q.left = leftHole.right := by change Q.left = (-51 : ℝ) + 1; linarith
        rw [← hh]
        exact P.vleft hQ
      exact P.tangent_right left_in rfl local_left hw
        (by change Q.bottom ≤ -(1 : ℝ)/2 - 7; linarith [hC.large])
        (by change -(1 : ℝ)/2 + 1 + 7 ≤ Q.top; linarith [hC.large])
    · have hw : VWall P Q.bottom Q.top rightHole.left := by
        change VWall P Q.bottom Q.top (50 : ℝ)
        rw [← h]
        exact P.vright hQ
      exact P.tangent_left right_in rfl local_right hw
        (by change Q.bottom ≤ -(1 : ℝ)/2 - 7; linarith [hC.large])
        (by change -(1 : ℝ)/2 + 1 + 7 ≤ Q.top; linarith [hC.large])
  refine ⟨P.mirrorY,Q.flipY,central_of_origin _ (P.mirrorY_tile hQ) ?_,?_⟩
  · simpa only [neg_zero] using (Q.flipY_has 0 0).mpr h0
  · rw [Square.flipY_bottom]
    linarith

theorem two_clean_south {a b c d : ℝ}
    (ha : -10000 < a) (hb : b < 10000) (hc : -10000 < c) (hd : d < -(1 : ℝ)/2) :
    SegmentInside twoHoles a b c d := by
  intro x y hx₁ hx₂ hy₁ hy₂
  exact open_south _ _ ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith)

theorem two_clean_north {a b c d : ℝ}
    (ha : -10000 < a) (hb : b < 10000) (hc : (1 : ℝ)/2 < c) (hd : d < 10000) :
    SegmentInside twoHoles a b c d := by
  intro x y hx₁ hx₂ hy₁ hy₂
  exact open_north _ _ ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith)

theorem two_clean_east {a b c d : ℝ}
    (ha : 51 < a) (hb : b < 10000) (hc : -10000 < c) (hd : d < 10000) :
    SegmentInside twoHoles a b c d := by
  intro x y hx₁ hx₂ hy₁ hy₂
  exact open_east _ _ ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith)

theorem two_clean_west {a b c d : ℝ}
    (ha : -10000 < a) (hb : b < -51) (hc : -10000 < c) (hd : d < 10000) :
    SegmentInside twoHoles a b c d := by
  intro x y hx₁ hx₂ hy₁ hy₂
  exact open_west _ _ ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith)

theorem two_clean_between {a b c d : ℝ}
    (ha : -50 < a) (hb : b < 50) (hc : -10000 < c) (hd : d < 10000) :
    SegmentInside twoHoles a b c d := by
  intro x y hx₁ hx₂ hy₁ hy₂
  exact open_between _ _ ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith) (by linarith)


theorem bottom_tile (P : Packing twoHoles) :
    ∃ (F : Packing twoHoles) (Q A : Square), Central F Q ∧ A ∈ F.tiles ∧
      A.top = Q.bottom ∧ Q.bottom ≤ -42 ∧ A.left ≤ 50 ∧ 4000 ≤ A.right ∧ 9800 ≤ A.side := by
  obtain ⟨F,Q,hC,hb⟩ := central_oriented P
  let x := (Q.left + Q.right) / 2
  let y := Q.bottom - (1 : ℝ)/100
  have hbd : -100 ≤ Q.bottom := by linarith [hC.origin.2.2.2, hC.small]
  have hx₁ : -50 ≤ x := by dsimp [x]; linarith [hC.left_bound, hC.large]
  have hx₂ : x ≤ 50 := by dsimp [x]; linarith [hC.right_bound, hC.large]
  have hy₁ : -101 ≤ y := by dsimp [y]; linarith
  have hy₂ : y < Q.bottom := by dsimp [y]; linarith
  obtain ⟨A,hA,hp⟩ := F.covers x y
    (open_south x y ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith))
  have hw := (F.hbottom hC.mem).restrict (a' := x - 1) (b' := x + 1)
    (by dsimp [x]; linarith [hC.large]) (by dsimp [x]; linarith [hC.large])
  have hAt : A.top ≤ Q.bottom :=
    hw.below hA ⟨by linarith,by linarith⟩ hy₂ hp
  have out : Outer A := by
    rcases F.two_contact hA with h | h | h
    · exact h
    · linarith [h.2.2.2]
    · linarith [h.2.2.2]
  have hs : 9800 ≤ A.side := by
    have := Square.outer_dist out hp (m := 101)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have flush := F.flush_top hA hp (w := 1) (by norm_num) (by linarith) hy₂
    (by dsimp [y]; linarith) hw (two_clean_south (by linarith) (by linarith) (by linarith) (by linarith))
  by_cases hr : 4000 ≤ A.right
  · exact ⟨F,Q,A,hC,hA,flush,hb,by linarith [hp.1],hr,hs⟩
  refine ⟨F.mirror,Q.flip,A.flip,central_of_origin _ (F.mirror_tile hC.mem) ?_,
    F.mirror_tile hA,flush,hb,?_,?_,hs⟩
  · simpa only [neg_zero] using (Q.flip_has 0 0).mpr hC.origin
  · rw [Square.flip_left]
    linarith [hp.2.1]
  · rw [Square.flip_right]
    linarith

theorem right_tile (P : Packing twoHoles) {A : Square} (hA : A ∈ P.tiles)
    {b : ℝ} (hAt : A.top = b) (hbl : -100 ≤ b) (hbh : b ≤ -42)
    (hAl : A.left ≤ 50) (hAr : 4000 ≤ A.right) :
    ∃ B ∈ P.tiles, B.bottom = b ∧ 51 < B.left ∧ B.left ≤ 251 ∧ 9600 ≤ B.side := by
  let y := b + (1 : ℝ)/100
  have hy₁ : -101 ≤ y := by dsimp [y]; linarith
  have hy₂ : y < -41 := by dsimp [y]; linarith
  obtain ⟨B,hB,hp⟩ := P.covers 251 y
    (open_east 251 y ⟨by norm_num,by norm_num,by linarith,by linarith⟩ (by norm_num))
  have hs : 200 ≤ B.side := by
    rcases P.two_contact hB with h | h | h
    · have := Square.outer_dist h hp (m := 300)
        (by norm_num) (by norm_num) (by linarith) (by linarith)
      linarith
    · linarith [h.1,hp.2.1]
    · linarith [h.1,hp.2.1]
  have wall : HWall P 250 252 b := by
    rw [← hAt]
    exact (P.htop hA).restrict (by linarith) (by linarith)
  have hBb : B.bottom = b :=
    P.flush_bottom hB hp (w := 1) (by norm_num) (by linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) (by norm_num; exact wall)
      (two_clean_south (by norm_num) (by norm_num) (by linarith) (by linarith))
  have hBl : 51 ≤ B.left := by
    rcases P.avoid_right hB with h | h | h | h <;> linarith [hp.2.1]
  have out : Outer B := by
    rcases P.two_contact hB with h | h | h
    · exact h
    · linarith [h.1]
    · exfalso
      have eq : B.left = rightHole.right := by change B.left = (50 : ℝ)+1; linarith [h.1]
      have w : VWall P B.bottom B.top rightHole.right := eq ▸ P.vleft hB
      exact P.tangent_right right_in rfl local_right w
        (by change B.bottom ≤ -(1 : ℝ)/2 - 7; linarith)
        (by change -(1 : ℝ)/2 + 1 + 7 ≤ B.top; linarith)
  have hl : 51 < B.left := by
    have := Square.outer_dist out hp (m := 300)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    by_contra! le
    have eq : B.left = rightHole.right := by change B.left = (50 : ℝ)+1; linarith
    have w : VWall P B.bottom B.top rightHole.right := eq ▸ P.vleft hB
    exact P.tangent_right right_in rfl local_right w
      (by change B.bottom ≤ -(1 : ℝ)/2 - 7; linarith)
      (by change -(1 : ℝ)/2 + 1 + 7 ≤ B.top; linarith)
  refine ⟨B,hB,hBb,hl,hp.1,?_⟩
  have := Square.outer_dist out hp (m := 300)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  linarith

theorem top_tile (P : Packing twoHoles) {B : Square} (hB : B ∈ P.tiles)
    {b r : ℝ} (hBb : B.bottom = b) (hBl : B.left = r) (hsB : 9600 ≤ B.side)
    (hbl : -100 ≤ b) (hbh : b ≤ -42) (hrl : 51 < r) (hrh : r ≤ 251) :
    ∃ C ∈ P.tiles, C.right = r ∧ (1 : ℝ)/2 < C.bottom ∧ C.bottom ≤ b + 500 ∧ 9500 ≤ C.side := by
  let x := r - (1 : ℝ)/100
  let y := b + 500
  have hx₁ : 50 < x := by dsimp [x]; linarith
  have hx₂ : x ≤ 251 := by dsimp [x]; linarith
  have hy₁ : 400 ≤ y := by dsimp [y]; linarith
  have hy₂ : y ≤ 458 := by dsimp [y]; linarith
  obtain ⟨C,hC,hp⟩ := P.covers x y
    (open_north x y ⟨by linarith,by linarith,by linarith,by linarith⟩ (by linarith))
  have hs : 398 ≤ C.side := by
    rcases P.two_contact hC with h | h | h
    · have := Square.outer_dist h hp (m := 500)
        (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · linarith [h.2.2.1,hp.2.2.2]
    · linarith [h.2.2.1,hp.2.2.2]
  have wall : VWall P (y - 1) (y + 1) r := by
    rw [← hBl]
    exact (P.vleft hB).restrict (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  have hCr : C.right = r :=
    P.flush_right hC hp (w := 1) (by norm_num) (by linarith)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith) wall
      (two_clean_north (by linarith) (by linarith) (by linarith) (by linarith))
  have hCb : (1 : ℝ)/2 ≤ C.bottom := by
    rcases P.avoid_left hC with h | h | h | h <;> linarith [hp.2.2.2]
  have forbid (hv : C.bottom ≤ (1 : ℝ)/2) : False := by
    have eq : C.bottom = leftHole.top := by change C.bottom = -(1 : ℝ)/2 + 1; linarith
    have w : HWall P C.left C.right leftHole.top := eq ▸ P.hbottom hC
    exact P.tangent_top left_in rfl local_left w
      (by change C.left ≤ (-51 : ℝ) - 7; linarith)
      (by change (-51 : ℝ) + 1 + 7 ≤ C.right; linarith)
  have out : Outer C := by
    rcases P.two_contact hC with h | h | h
    · exact h
    · exact (forbid h.2.2.1).elim
    · exact (forbid h.2.2.1).elim
  refine ⟨C,hC,hCr,lt_of_not_ge forbid,hp.2.2.1,?_⟩
  have := Square.outer_dist out hp (m := 500) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem left_tile (P : Packing twoHoles) {C : Square} (hC : C ∈ P.tiles)
    {t r b : ℝ} (hCb : C.bottom = t) (hCr : C.right = r) (hsC : 9500 ≤ C.side)
    (htl : (1 : ℝ)/2 < t) (hth : t ≤ b + 500) (hbh : b ≤ -42)
    (hrl : 51 < r) (hrh : r ≤ 251) :
    ∃ D ∈ P.tiles, D.top = t ∧ -1000 ≤ D.right ∧ D.right ≤ -51 ∧
      949 ≤ D.side ∧ (9000 ≤ D.side ∨ D.right = -51) := by
  let y := t - (1 : ℝ)/100
  have hy₁ : 0 < y := by dsimp [y]; linarith
  have hy₂ : y < 500 := by dsimp [y]; linarith
  obtain ⟨D,hD,hp⟩ := P.covers (-1000) y
    (open_west _ _ ⟨by norm_num,by norm_num,by linarith,by linarith⟩ (by norm_num))
  have bigger (h : Outer D) : 9000 ≤ D.side := by
    have := Square.outer_dist h hp (m := 1000) (by norm_num) (by norm_num) (by linarith) (by linarith)
    linarith
  have hs : 949 ≤ D.side := by
    rcases P.two_contact hD with h | h | h
    · linarith [bigger h]
    · linarith [h.2.1,hp.1]
    · linarith [h.2.1,hp.1]
  have w : HWall P (-1000 - 1) (-1000 + 1) t := by
    rw [← hCb]
    exact (P.hbottom hC).restrict (by linarith) (by linarith)
  have dt : D.top = t :=
    P.flush_top hD hp (w := 1) (by norm_num) (by linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith) w
      (two_clean_west (by norm_num) (by norm_num) (by linarith) (by linarith))
  have dr : D.right ≤ -51 := by
    rcases P.avoid_left hD with h | h | h | h <;> linarith [hp.1]
  refine ⟨D,hD,dt,hp.2.1,dr,hs,?_⟩
  rcases P.two_contact hD with h | h | h
  · exact Or.inl (bigger h)
  · exact Or.inr (le_antisymm dr h.2.1)
  · linarith [h.2.1]

theorem no_corridor (P : Packing twoHoles) {A D : Square} (hA : A ∈ P.tiles) (hD : D ∈ P.tiles)
    {b k : ℝ} (blow : -100 ≤ b) (bhigh : b ≤ -42) (ka : A.bottom < b - k)
    (kd : D.bottom < b - k) (hAt : A.top = b) (hDt : b - k < D.top)
    (kl : 0 < k) (kh : k ≤ 2000) (hl : -1000 ≤ D.right) (hr : A.left ≤ 50)
    (hgap : A.left - D.right < k) : A.left ≤ D.right := by
  by_contra! h
  let x := (A.left + D.right) / 2
  let y := b - k
  have hx₁ : D.right < x := by dsimp [x]; linarith
  have hx₂ : x < A.left := by dsimp [x]; linarith
  obtain ⟨Q,hQ,hp⟩ := P.covers x y
    (open_south x y ⟨by linarith,by linarith,by dsimp [y]; linarith,by dsimp [y]; linarith⟩
      (by dsimp [y]; linarith))
  have hql := (P.vright hD).right_of hQ ⟨kd,hDt⟩ hx₁ hp
  have hqr := (P.vleft hA).left_of hQ ⟨ka,by linarith⟩ hx₂ hp
  have hss : Q.side < k := by linarith
  rcases P.two_contact hQ with h | h | h
  · have := Square.outer_dist h hp (m := 2200) (by linarith) (by linarith)
      (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    linarith
  · linarith [hp.2.2.1,h.2.2.2]
  · linarith [hp.2.2.1,h.2.2.2]

structure Enclosure (P : Packing twoHoles) where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  west : VWall P bottom top left
  east : VWall P bottom top right
  south : HWall P left right bottom
  north : HWall P left right top
  exterior_left : -1000 ≤ left
  interior_left : left ≤ -51
  exterior_right : right ≤ 1000
  interior_right : 51 ≤ right
  exterior_bottom : -100 ≤ bottom
  interior_bottom : bottom ≤ -42
  exterior_top : top ≤ 500
  interior_top : (1 : ℝ)/2 < top

/-- Four tile edges trap the two holes and the central tile in one rectangle. -/
theorem make_enclosure (P : Packing twoHoles) :
    ∃ (F : Packing twoHoles) (Q : Square) (E : Enclosure F), Central F Q ∧ Q.bottom = E.bottom := by
  obtain ⟨F,Q,A,hQ,hA,hAb,hqb,hAl,hAr,hsA⟩ := bottom_tile P
  let b := Q.bottom
  have hbl : -100 ≤ b := by dsimp [b]; linarith [hQ.origin.2.2.2,hQ.small]
  obtain ⟨B,hB,hBb,hBll,hBlh,hsB⟩ := right_tile F hA hAb hbl hqb hAl hAr
  obtain ⟨C,hC,hCr,hCbl,hCbh,hsC⟩ := top_tile F hB hBb rfl hsB hbl hqb hBll hBlh
  obtain ⟨D,hD,hDt,hDrl,hDrh,hsD,hDlarge⟩ :=
    left_tile F hC rfl hCr hsC hCbl hCbh hqb hBll hBlh
  have br : b < C.bottom := by linarith
  have aL : D.right ≤ A.left := by
    rcases F.separate A hA D hD with e | h | h | h | h
    · have := congrArg Square.right e
      linarith
    · linarith [D.positive]
    · exact h
    · change A.top = b at hAb
      linarith
    · linarith
  have aR : A.left ≤ D.right := by
    rcases hDlarge with hs | ht
    · exact no_corridor F hA hD (k := 2000) hbl hqb (by linarith) (by linarith)
        hAb (by linarith) (by norm_num) (by norm_num) hDrl hAl (by linarith)
    · exact no_corridor F hA hD (k := 200) hbl hqb (by linarith) (by linarith)
        hAb (by linarith) (by norm_num) (by norm_num) hDrl hAl (by linarith)
  let E : Enclosure F :=
    { left := D.right
      right := B.left
      bottom := b
      top := C.bottom
      west := by rw [← hDt]; exact (F.vright hD).restrict (by linarith) le_rfl
      east := (F.vleft hB).restrict (by linarith) (by linarith)
      south := by
        change HWall F D.right B.left Q.bottom
        rw [← hAb]
        exact (F.htop hA).restrict aR (by linarith)
      north := (F.hbottom hC).restrict (by linarith) (by linarith)
      exterior_left := hDrl
      interior_left := hDrh
      exterior_right := by linarith
      interior_right := hBll.le
      exterior_bottom := hbl
      interior_bottom := hqb
      exterior_top := by linarith
      interior_top := hCbl }
  exact ⟨F,Q,E,hQ,rfl⟩


variable {F : Packing twoHoles}

def Enclosure.mirror (E : Enclosure F) : Enclosure F.mirror where
  left := -E.right
  right := -E.left
  bottom := E.bottom
  top := E.top
  west := E.east.mirror
  east := E.west.mirror
  south := E.south.mirror
  north := E.north.mirror
  exterior_left := by linarith [E.exterior_right]
  interior_left := by linarith [E.interior_right]
  exterior_right := by linarith [E.exterior_left]
  interior_right := by linarith [E.interior_left]
  exterior_bottom := E.exterior_bottom
  interior_bottom := E.interior_bottom
  exterior_top := E.exterior_top
  interior_top := E.interior_top

abbrev Enclosure.Bounds (E : Enclosure F) (Q : Square) : Prop :=
  E.left ≤ Q.left ∧ Q.right ≤ E.right ∧ E.bottom ≤ Q.bottom ∧ Q.top ≤ E.top

theorem Enclosure.bounds_of_point (E : Enclosure F) {x y : ℝ} {Q : Square}
    (hQ : Q ∈ F.tiles) (hp : Q.Has x y) (hx : E.left < x ∧ x < E.right)
    (hy : E.bottom < y ∧ y < E.top) : E.Bounds Q :=
  ⟨E.west.right_of hQ hy hx.1 hp, E.east.left_of hQ hy hx.2 hp,
    E.south.above hQ hx hy.1 hp, E.north.below hQ hx hy.2 hp⟩

theorem Enclosure.tile (E : Enclosure F) {x y : ℝ} (hx : E.left < x ∧ x < E.right)
    (hy : E.bottom < y ∧ y < E.top) (openp : OpenPoint twoHoles x y) :
    ∃ Q ∈ F.tiles, Q.Has x y ∧ E.Bounds Q ∧ (TouchLeft Q ∨ TouchRight Q) := by
  obtain ⟨Q,hQ,hp⟩ := F.covers x y openp
  have hB := E.bounds_of_point hQ hp hx hy
  refine ⟨Q,hQ,hp,hB,?_⟩
  rcases F.two_contact hQ with h | h
  · rcases h with h | h | h | h <;> exfalso <;>
      linarith [E.exterior_left,E.exterior_right,E.exterior_bottom,E.exterior_top,
        hB.1,hB.2.1,hB.2.2.1,hB.2.2.2]
  · exact h

noncomputable abbrev offset : ℝ := (1 : ℝ)/100

noncomputable abbrev Enclosure.depth (E : Enclosure F) : ℝ := -(1 : ℝ)/2 - E.bottom

theorem Enclosure.depth_lower (E : Enclosure F) : (83 : ℝ)/2 ≤ E.depth := by
  change (83 : ℝ)/2 ≤ -(1 : ℝ)/2 - E.bottom
  linarith [E.interior_bottom]

theorem Enclosure.depth_upper (E : Enclosure F) : E.depth ≤ (199 : ℝ)/2 := by
  change -(1 : ℝ)/2 - E.bottom ≤ (199 : ℝ)/2
  linarith [E.exterior_bottom]

theorem Enclosure.lower_right (E : Enclosure F) {Q : Square} (hQ : Central F Q)
    (hqb : Q.bottom = E.bottom) (hqr : Q.right = 50) :
    ∃ A ∈ F.tiles, A.left = 50 ∧ A.right = E.right ∧ A.bottom = E.bottom ∧ A.top = -(1 : ℝ)/2 ∧
      E.right = 50 + E.depth := by
  let y := E.bottom + offset
  have ylow : E.bottom < y := by dsimp [y,offset]; linarith
  have yhigh : y < -(1 : ℝ)/2 := by dsimp [y,offset]; linarith [E.interior_bottom]
  obtain ⟨A,hA,hp,hB,hc⟩ := E.tile (x := 50 + offset) (y := y)
    ⟨by dsimp [offset]; linarith [E.interior_left], by dsimp [offset]; linarith [E.interior_right]⟩
    ⟨ylow, by linarith [E.interior_top]⟩
    (open_south _ _ ⟨by dsimp [offset]; norm_num,by dsimp [offset]; norm_num,
      by dsimp [y,offset]; linarith [E.exterior_bottom],by linarith⟩ yhigh)
  have lA : 50 ≤ A.left := by
    have h := (F.vright hQ.mem).right_of hA
      ⟨by linarith,by dsimp [y,offset]; linarith [hQ.large]⟩
      (by rw [hqr]; dsimp [offset]; linarith) hp
    linarith
  have touch : TouchRight A := by
    rcases hc with h | h
    · linarith [h.1]
    · exact h
  have hb := hB.2.2.1
  have hry := touch.2.2.2
  have hAy : A.bottom ≤ E.bottom + offset := hp.2.2.1
  have hAx : A.left ≤ 50 + offset := hp.1
  have sA : 40 < A.side := by
    change -(1 : ℝ)/2 ≤ A.bottom + A.side at hry
    dsimp [offset] at hAy
    linarith [E.interior_bottom]
  have lEq : A.left = 50 := by
    have w : VWall F (E.bottom + 1) (E.bottom + 2) 50 := by
      rw [← hqr]
      exact (F.vright hQ.mem).restrict (by linarith) (by linarith [hQ.large])
    exact (F.vertical_gap w
      ((F.vleft hA).restrict (by dsimp [offset] at hAy; linarith) (by linarith [E.interior_bottom]))
      lA (by dsimp [offset] at hAx; linarith)
      (two_clean_south (by norm_num) (by dsimp [offset] at hAx; linarith)
        (by linarith [E.exterior_bottom]) (by linarith [E.interior_bottom]))).symm
  have bEq : A.bottom = E.bottom := by
    refine (F.horizontal_gap (E.south.restrict (a' := 52) (b' := 53)
      (by linarith [E.interior_left]) (by linarith [hB.2.1]))
      ((F.hbottom hA).restrict (by linarith) (by linarith)) hb
      (by dsimp [offset] at hAy; linarith)
      (two_clean_south (by norm_num) (by norm_num) (by linarith [E.exterior_bottom])
        (by linarith))).symm
  have topEq : A.top = -(1 : ℝ)/2 := by
    rcases F.avoid_right hA with h | h | h | h <;> linarith [E.interior_bottom]
  have rA : 51 < A.right := by linarith
  have rEq : A.right = E.right := by
    by_contra hn
    have hlt := lt_of_le_of_ne hB.2.1 hn
    let x := (A.right + E.right) / 2
    have xa : A.right < x := by dsimp [x]; linarith
    have xr : x < E.right := by dsimp [x]; linarith
    obtain ⟨W,hW,hWp,_,hWc⟩ := E.tile (x := x) (y := y)
      ⟨by linarith [E.interior_left],xr⟩ ⟨ylow,by linarith [E.interior_top]⟩
      (open_south _ _ ⟨by linarith,by linarith [E.exterior_right],
        by dsimp [y,offset]; linarith [E.exterior_bottom],by linarith⟩ yhigh)
    have hWl := (F.vright hA).right_of hW ⟨by linarith,by linarith⟩ xa hWp
    rcases hWc with h | h <;> linarith [h.1]
  exact ⟨A,hA,lEq,rEq,bEq,topEq,by change E.right = 50 + (-(1 : ℝ)/2 - E.bottom); linarith⟩

theorem Enclosure.upper_right (E : Enclosure F) {A : Square} (hA : A ∈ F.tiles)
    (hAl : A.left = 50) (hAr : A.right = E.right) (hAt : A.top = -(1 : ℝ)/2)
    (hEr : E.right = 50 + E.depth) :
    ∃ B ∈ F.tiles, B.left = 51 ∧ B.right = E.right ∧ B.bottom = -(1 : ℝ)/2 ∧ B.top = E.top ∧
      E.top = E.depth - (3 : ℝ)/2 := by
  have hd := E.depth_lower
  let x := E.right - offset
  have xlow : 53 < x := by dsimp [x,offset]; linarith
  have xhigh : x < E.right := by dsimp [x,offset]; linarith
  have ylow : -(1 : ℝ)/2 < (-(49 : ℝ)/100) := by norm_num
  have yhigh : (-(49 : ℝ)/100) < (1 : ℝ)/2 := by norm_num
  obtain ⟨B,hB,hp,hBd,hc⟩ := E.tile (x := x) (y := -(49 : ℝ)/100) ⟨by linarith [E.interior_left],xhigh⟩
    ⟨by linarith [E.interior_bottom],by linarith [E.interior_top]⟩
    (open_east _ _ ⟨by linarith,by linarith [E.exterior_right],by linarith,by linarith⟩ (by linarith))
  have hBb : -(1 : ℝ)/2 ≤ B.bottom := by
    have h := (F.htop hA).above hB ⟨by linarith,by linarith⟩ (by linarith) hp
    linarith
  have hBy : B.bottom ≤ (-(49 : ℝ)/100) := hp.2.2.1
  have hBx : x ≤ B.right := hp.2.1
  have hBl : 51 ≤ B.left := by
    rcases F.avoid_right hB with h | h | h | h <;> linarith [hp.2.2.2]
  have lEq : B.left = 51 := by
    rcases hc with h | h <;> linarith [h.1]
  have sB : 39 < B.side := by dsimp [x,offset] at hBx; linarith
  have rEq : B.right = E.right := by
    refine F.vertical_gap
      ((F.vright hB).restrict (a' := 2) (b' := 3) (by linarith) (by linarith))
      (E.east.restrict (by linarith [E.interior_bottom]) (by linarith [hBd.2.2.2]))
      hBd.2.1 (by dsimp [x,offset] at hBx; linarith)
      (two_clean_east (by linarith) (by linarith [E.exterior_right]) (by norm_num) (by norm_num))
  have bEq : B.bottom = -(1 : ℝ)/2 := by
    have w : HWall F 52 53 (-(1 : ℝ)/2) := by
      rw [← hAt]
      exact (F.htop hA).restrict (by linarith) (by linarith)
    exact (F.horizontal_gap w ((F.hbottom hB).restrict (by linarith) (by linarith))
      hBb (by linarith)
      (two_clean_east (by norm_num) (by norm_num) (by norm_num) (by linarith))).symm
  have tEq : B.top = E.top := by
    by_contra hn
    have hlt := lt_of_le_of_ne hBd.2.2.2 hn
    let v := (B.top + E.top) / 2
    have hv₁ : B.top < v := by dsimp [v]; linarith
    have hv₂ : v < E.top := by dsimp [v]; linarith
    obtain ⟨W,hW,hwp,_,hwc⟩ := E.tile (x := 52) (y := v)
      ⟨by linarith [E.interior_left],by linarith⟩
      ⟨by linarith [E.interior_bottom],hv₂⟩
      (open_north _ _ ⟨by norm_num,by norm_num,by linarith,by linarith [E.exterior_top]⟩ (by linarith))
    have hw := (F.htop hB).above hW ⟨by linarith,by linarith⟩ hv₁ hwp
    rcases hwc with h | h <;> linarith [h.2.2.1]
  exact ⟨B,hB,lEq,rEq,bEq,tEq,by linarith⟩

theorem Enclosure.above_right_hole (E : Enclosure F) {B : Square} (hB : B ∈ F.tiles)
    (hBl : B.left = 51) (hBb : B.bottom = -(1 : ℝ)/2) (hBt : B.top = E.top)
    (hEt : E.top = E.depth - (3 : ℝ)/2) :
    ∃ A ∈ F.tiles, A.right = 51 ∧ A.bottom = (1 : ℝ)/2 ∧ A.top = E.top ∧ A.left = 53 - E.depth := by
  have hdl := E.depth_lower
  have hdh := E.depth_upper
  let x : ℝ := 51 - offset
  let y := E.top - offset
  have hxl : 50 < x := by dsimp [x,offset]; linarith
  have hxr : x < 51 := by dsimp [x,offset]; linarith
  have hyl : 3 < y := by dsimp [y,offset]; linarith
  have hyr : y < E.top := by dsimp [y,offset]; linarith
  obtain ⟨A,hA,hp,hBd,hc⟩ := E.tile (x := x) (y := y)
    ⟨by linarith [E.interior_left],by linarith [E.interior_right]⟩
    ⟨by linarith [E.interior_bottom],hyr⟩
    (open_north _ _ ⟨by linarith,by linarith,by linarith,by linarith [E.exterior_top]⟩ (by linarith))
  have ar : A.right ≤ 51 := by
    have h := (F.vleft hB).left_of hA ⟨by linarith,by linarith⟩ (by linarith) hp
    linarith
  have ab : (1 : ℝ)/2 ≤ A.bottom := by
    rcases F.avoid_right hA with h | h | h | h <;> linarith [hp.1,hp.2.1,hp.2.2.2]
  have abEq : A.bottom = (1 : ℝ)/2 := by
    rcases hc with h | h
    · linarith [h.1,hp.2.1,hBd.2.2.2]
    · exact le_antisymm h.2.2.1 ab
  have rightEq : A.right = 51 := by
    have hw : VWall F 2 3 51 := by
      rw [← hBl]
      exact (F.vleft hB).restrict (by linarith) (by linarith)
    have hx := hp.2.1
    dsimp [x,offset] at hx
    exact F.vertical_gap ((F.vright hA).restrict (by linarith) (by linarith [hp.2.2.2])) hw ar
      (by linarith) (two_clean_north (by linarith) (by norm_num) (by norm_num) (by norm_num))
  have topEq : A.top = E.top := by
    have hy := hp.2.2.2
    dsimp [y,offset] at hy
    exact F.horizontal_gap
      ((F.htop hA).restrict (a' := 49) (b' := 50) (by linarith) (by linarith))
      (E.north.restrict (by linarith [E.interior_left]) (by linarith [E.interior_right]))
      hBd.2.2.2 (by linarith)
      (two_clean_north (by norm_num) (by norm_num) (by linarith) (by linarith [E.exterior_top]))
  exact ⟨A,hA,rightEq,abEq,topEq,by linarith⟩


theorem Enclosure.upper_left (E : Enclosure F) {Q A : Square} (hQ : Central F Q)
    (hqb : Q.bottom = E.bottom) (hqr : Q.right = 50)
    (hA : A ∈ F.tiles) (hAr : A.right = 51) (hAb : A.bottom = (1 : ℝ)/2)
    (hAt : A.top = E.top) (hAl : A.left = 53 - E.depth)
    (_hEt : E.top = E.depth - (3 : ℝ)/2) :
    ∃ B ∈ F.tiles, B.right = A.left ∧ B.bottom = (1 : ℝ)/2 ∧ B.left ≤ -50 ∧
      Q.left = 49 - E.depth ∧ (105 : ℝ)/2 ≤ E.depth ∧ E.depth < (113 : ℝ)/2 := by
  have hdl := E.depth_lower
  have hdh := E.depth_upper
  have dep : E.depth = -(1 : ℝ)/2 - E.bottom := rfl
  have qt : Q.top ≤ (1 : ℝ)/2 := by
    rcases F.separate Q hQ.mem A hA with e | h | h | h | h
    · have := congrArg Square.bottom e
      linarith [E.interior_bottom]
    · linarith
    · linarith [hQ.origin.1]
    · linarith
    · linarith [E.interior_bottom]
  have eqQt : Q.top = (1 : ℝ)/2 := by
    have wA : HWall F 20 30 ((1 : ℝ)/2) := by
      rw [← hAb]
      exact (F.hbottom hA).restrict (by linarith) (by linarith)
    exact F.horizontal_gap ((F.htop hQ.mem).restrict (by linarith [hQ.origin.1]) (by linarith)) wA qt
      (by linarith [hQ.origin.2.2.2])
      (two_clean_between (by norm_num) (by norm_num) (by linarith [hQ.origin.2.2.2]) (by norm_num))
  have eqQl : Q.left = 49 - E.depth := by linarith
  have hdh' : E.depth ≤ 99 := by linarith [hQ.small]
  let x := A.left - offset
  let y := E.top - offset
  have hxQ : Q.left < x ∧ x < Q.right := by
    dsimp [x,offset]
    constructor <;> linarith
  have xless : x < A.left := by dsimp [x,offset]; linarith
  have yhigh : 3 < y := by dsimp [y,offset]; linarith
  have yless : y < E.top := by dsimp [y,offset]; linarith
  have xl : -51 < x := by dsimp [x,offset]; linarith
  obtain ⟨B,hB,hp,hBd,hc⟩ := E.tile (x := x) (y := y)
    ⟨by linarith [E.interior_left],by linarith [E.interior_right,hxQ.2]⟩
    ⟨by linarith [E.interior_bottom],yless⟩
    (open_north _ _ ⟨by linarith,by linarith [hxQ.2],by linarith,by linarith [E.exterior_top]⟩ (by linarith))
  have br := (F.vleft hA).left_of hB ⟨by linarith,by linarith⟩ xless hp
  have bb : (1 : ℝ)/2 ≤ B.bottom := by
    have h := (F.htop hQ.mem).above hB hxQ (by linarith) hp
    linarith
  have tc : TouchLeft B := by
    rcases hc with h | h
    · exact h
    · linarith [h.2.1]
  have bEq : B.bottom = (1 : ℝ)/2 := le_antisymm tc.2.2.1 bb
  have rEq : B.right = A.left := by
    have hx := hp.2.1
    dsimp [x,offset] at hx
    exact F.vertical_gap
      ((F.vright hB).restrict (a' := 2) (b' := 3) (by linarith) (by linarith [hp.2.2.2]))
      ((F.vleft hA).restrict (by linarith) (by linarith))
      br (by linarith) (two_clean_north (by linarith) (by linarith) (by norm_num) (by norm_num))
  have tEq : B.top = E.top := by
    have hy := hp.2.2.2
    dsimp [y,offset] at hy
    exact F.horizontal_gap
      ((F.htop hB).restrict (a' := A.left - 2) (b' := A.left - 1) (by linarith) (by linarith))
      (E.north.restrict (by linarith [E.interior_left]) (by linarith [E.interior_right]))
      hBd.2.2.2 (by linarith) (two_clean_north (by linarith) (by linarith)
        (by linarith) (by linarith [E.exterior_top]))
  have bl : B.left = 55 - 2 * E.depth := by linarith
  have hdL : (105 : ℝ)/2 ≤ E.depth := by linarith [tc.1]
  have hdH : E.depth < (113 : ℝ)/2 := by
    by_contra! hn
    have wl : HWall F B.left B.right leftHole.top := by
      have e : B.bottom = leftHole.top := by change B.bottom = -(1 : ℝ)/2 + 1; linarith
      exact e ▸ F.hbottom hB
    have wr : HWall F A.left A.right leftHole.top := by
      have e : A.bottom = leftHole.top := by change A.bottom = -(1 : ℝ)/2 + 1; linarith
      exact e ▸ F.hbottom hA
    exact F.tangent_top left_in rfl local_left (wl.join wr rEq.ge)
      (by change B.left ≤ (-51 : ℝ) - 7; linarith)
      (by change (-51 : ℝ) + 1 + 7 ≤ A.right; linarith)
  exact ⟨B,hB,rEq,bEq,tc.1,eqQl,hdL,hdH⟩

/-- The constrained tiles on the two sides of the left hole create the final tunnel. -/
theorem Enclosure.contradiction (E : Enclosure F) {Q : Square}
    (hQ : Central F Q) (hqb : Q.bottom = E.bottom) (hqr : Q.right = 50) : False := by
  obtain ⟨A,hA,hAl,hAr,_,hAt,hr⟩ := E.lower_right hQ hqb hqr
  obtain ⟨B,hB,hBl,_,hBb,hBt,ht⟩ := E.upper_right hA hAl hAr hAt hr
  obtain ⟨C,hC,hCr,hCb,hCt,hCl⟩ := E.above_right_hole hB hBl hBb hBt ht
  obtain ⟨D,hD,hDr,hDb,hDl,hQl,hdL,hdH⟩ := E.upper_left hQ hqb hqr hC hCr hCb hCt hCl ht
  let x := Q.left - offset
  let y := E.bottom + offset
  have xl : -8 < x := by dsimp [x, offset]; linarith
  have xr : x < Q.left := by dsimp [x, offset]; linarith
  have yl : E.bottom < y := by dsimp [y, offset]; linarith
  have yh : y < -(1 : ℝ)/2 := by dsimp [y, offset]; linarith [E.interior_bottom]
  obtain ⟨W,hW,hp,hBd,hc⟩ := E.tile (x := x) (y := y)
    ⟨by linarith [E.interior_left],by linarith [E.interior_right,hQ.origin.1]⟩
    ⟨yl,by linarith [E.interior_top]⟩
    (open_south _ _ ⟨by linarith,by linarith [hQ.origin.1],
      by dsimp [y,offset]; linarith [E.exterior_bottom],by linarith⟩ yh)
  have rW := (F.vleft hQ.mem).left_of hW
    ⟨by linarith,by dsimp [y,offset]; linarith [hQ.large]⟩ xr hp
  have tc : TouchLeft W := by
    rcases hc with h | h
    · exact h
    · linarith [h.2.1,hQ.origin.1]
  have hb := hp.2.2.1
  have hrp := hp.2.1
  have bEq : W.bottom = E.bottom :=
    (F.horizontal_gap
      (E.south.restrict (a' := -20) (b' := -10) (by linarith [E.interior_left]) (by linarith [E.interior_right]))
      ((F.hbottom hW).restrict (by linarith [tc.1]) (by linarith))
      hBd.2.2.1 (by dsimp [y,offset] at hb; linarith)
      (two_clean_south (by norm_num) (by norm_num) (by linarith [E.exterior_bottom]) (by linarith))).symm
  have topEq : W.top = -(1 : ℝ)/2 := by
    have dep : E.depth = -(1 : ℝ)/2 - E.bottom := rfl
    have hbW : W.bottom < -(1 : ℝ)/2 := by linarith [E.interior_bottom]
    rcases F.avoid_left hW with h | h | h | h <;> linarith [tc.1,tc.2.2.2]
  have gap : W.top = D.bottom :=
    F.horizontal_gap
      ((F.htop hW).restrict (a' := -40) (b' := -30) (by linarith [tc.1]) (by linarith))
      ((F.hbottom hD).restrict (by linarith) (by linarith))
      (by linarith) (by linarith)
      (two_clean_between (by norm_num) (by norm_num) (by linarith) (by linarith))
  linarith

theorem no_packing (P : Packing twoHoles) : False := by
  obtain ⟨F,Q,E,hQ,hb⟩ := make_enclosure P
  rcases hQ.contact with hl | hr
  · have hflip := central_of_origin F.mirror (F.mirror_tile hQ.mem)
      (by simpa only [neg_zero] using (Q.flip_has 0 0).mpr hQ.origin)
    exact E.mirror.contradiction hflip hb (by rw [Square.flip_right,hl]; norm_num)
  · exact E.contradiction hQ hb hr


abbrev Plane := Fin 2 → ℝ

def point (x y : ℝ) : Plane := ![x,y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

def Square.asSet (Q : Square) : Set Plane := {p | Q.Has (p 0) (p 1)}

theorem Square.asSet_pi (Q : Square) :
    Q.asSet = Set.pi Set.univ (fun i : Fin 2 => Icc (point Q.left Q.bottom i)
      (point Q.left Q.bottom i + Q.side)) := by
  ext p
  simp only [Square.asSet, Square.Has, mem_ofPred_eq, Set.mem_pi, mem_Icc, Set.mem_univ, true_implies]
  constructor
  · intro h i
    fin_cases i
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2⟩

theorem Square.asSet_inj : Function.Injective Square.asSet := by
  intro Q B h
  have hq := Q.positive
  have hb := B.positive
  have qlo : point Q.left Q.bottom ∈ Q.asSet := by
    change Q.Has Q.left Q.bottom
    exact ⟨le_rfl,by linarith,le_rfl,by linarith⟩
  have blo : point B.left B.bottom ∈ B.asSet := by
    change B.Has B.left B.bottom
    exact ⟨le_rfl,by linarith,le_rfl,by linarith⟩
  have qhi : point Q.right Q.top ∈ Q.asSet := by
    change Q.Has Q.right Q.top
    exact ⟨by linarith,le_rfl,by linarith,le_rfl⟩
  have bhi : point B.right B.top ∈ B.asSet := by
    change B.Has B.right B.top
    exact ⟨by linarith,le_rfl,by linarith,le_rfl⟩
  rw [h] at qlo qhi
  rw [← h] at blo bhi
  change B.Has Q.left Q.bottom at qlo
  change Q.Has B.left B.bottom at blo
  change B.Has Q.right Q.top at qhi
  change Q.Has B.right B.top at bhi
  have hl := le_antisymm blo.1 qlo.1
  have ht := le_antisymm blo.2.2.1 qlo.2.2.1
  have hr := le_antisymm qhi.2.1 bhi.2.1
  have hs : Q.side = B.side := by linarith
  cases Q
  cases B
  congr

theorem Square.mem_interior_asSet (Q : Square) (p : Plane) :
    p ∈ interior Q.asSet ↔ Q.left < p 0 ∧ p 0 < Q.right ∧ Q.bottom < p 1 ∧ p 1 < Q.top := by
  rw [Q.asSet_pi, interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo]
  constructor
  · intro h
    exact ⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2⟩
  · intro h i
    fin_cases i
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩

theorem Square.closure_interior (Q : Square) : closure (interior Q.asSet) = Q.asSet := by
  rw [Q.asSet_pi, interior_pi_set Set.finite_univ, closure_pi_set]
  congr 1
  funext i
  have h : point Q.left Q.bottom i ≠ point Q.left Q.bottom i + Q.side := by
    linarith [Q.positive]
  rw [interior_Icc, closure_Ioo h]

theorem Square.away_iff (Q : Square) (p : Plane) :
    Q.Away (p 0) (p 1) ↔ p ∉ Q.asSet := by
  simp only [Square.asSet, Square.Has, Square.Away, Set.mem_ofPred_eq, not_and_or, not_le]

theorem Square.shared_interior {Q B : Square} (h : ¬ Q.Apart B) :
    (interior Q.asSet ∩ interior B.asSet).Nonempty := by
  have hQ := Q.positive
  have hB := B.positive
  simp only [Square.Apart, not_or, not_le] at h
  let l := max Q.left B.left
  let b := max Q.bottom B.bottom
  let r := min Q.right B.right
  let t := min Q.top B.top
  have hlr : l < r := by
    apply lt_min
    · exact max_lt (by linarith) h.1
    · exact max_lt h.2.1 (by linarith)
  have hbt : b < t := by
    apply lt_min
    · exact max_lt (by linarith) h.2.2.1
    · exact max_lt h.2.2.2 (by linarith)
  let x := (l+r)/2
  let y := (b+t)/2
  have hz : l < x ∧ x < r ∧ b < y ∧ y < t := by
    dsimp [x,y]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨point x y, (Q.mem_interior_asSet _).mpr ?_, (B.mem_interior_asSet _).mpr ?_⟩
  · exact ⟨(le_max_left ..).trans_lt hz.1, hz.2.1.trans_le (min_le_left ..),
      (le_max_left ..).trans_lt hz.2.2.1, hz.2.2.2.trans_le (min_le_left ..)⟩
  · exact ⟨(le_max_right ..).trans_lt hz.1, hz.2.1.trans_le (min_le_right ..),
      (le_max_right ..).trans_lt hz.2.2.1, hz.2.2.2.trans_le (min_le_right ..)⟩

def outerOpen : Set Plane := Set.pi Set.univ (fun _ => Ioo (-10000) 10000)
def outerClosed : Set Plane := Set.pi Set.univ (fun _ => Icc (-10000) 10000)

theorem outer_open_mem (p : Plane) : p ∈ outerOpen ↔ Within (p 0) (p 1) := by
  simp only [outerOpen, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo, Within]
  constructor
  · intro h
    exact ⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2⟩
  · intro h i
    fin_cases i
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩

def region : Set Plane := outerOpen \ (leftHole.asSet ∪ rightHole.asSet)

theorem region_mem (p : Plane) : p ∈ region ↔ OpenPoint twoHoles (p 0) (p 1) := by
  simp only [region, OpenPoint, twoHoles, Set.mem_sdiff, outer_open_mem, Set.mem_union, not_or,
    Set.forall_mem_insert, ← Square.away_iff]
  simp

theorem region_open : IsOpen region := by
  apply IsOpen.sdiff (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
  rw [leftHole.asSet_pi, rightHole.asSet_pi]
  exact (isClosed_set_pi fun _ _ => isClosed_Icc).union (isClosed_set_pi fun _ _ => isClosed_Icc)

theorem region_nonempty : region.Nonempty :=
  ⟨0,(region_mem 0).mpr (open_between 0 0 (by norm_num [Within]) (by norm_num) (by norm_num))⟩

theorem region_bounded : Bornology.IsBounded region := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr
  refine ⟨10000,?_⟩
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  have h := ((region_mem p).mp hp).1
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · exact ⟨h.1.le,h.2.1.le⟩
  · exact ⟨h.2.2.1.le,h.2.2.2.le⟩

theorem region_closure_outer : closure region ⊆ outerClosed := by
  refine closure_minimal ?_ (isClosed_set_pi fun _ _ => isClosed_Icc)
  intro p hp i hi
  have h : p ∈ outerOpen := hp.1
  exact ⟨(h i hi).1.le,(h i hi).2.le⟩

theorem Square.touch_of_common {Q B : Square} {x y : ℝ} (hq : Q.Has x y) (hb : B.Has x y) :
    Q.Touches B :=
  ⟨hq.1.trans hb.2.1,hb.1.trans hq.2.1,hq.2.2.1.trans hb.2.2.2,hb.2.2.1.trans hq.2.2.2⟩

theorem Square.have_contact {Q : Square} (hQ : interior Q.asSet ⊆ region)
    (hf : (Q.asSet ∩ frontier region).Nonempty) : Outer Q ∨ ∃ H ∈ twoHoles, Q.Touches H := by
  obtain ⟨p,hp,hpf⟩ := hf
  have sub : Q.asSet ⊆ outerClosed := by
    rw [← Q.closure_interior]
    exact (closure_mono hQ).trans region_closure_outer
  have hq := Q.positive
  have pl : point Q.left Q.bottom ∈ outerClosed := sub
    (show Q.Has Q.left Q.bottom from ⟨le_rfl,by linarith,le_rfl,by linarith⟩)
  have ph : point Q.right Q.top ∈ outerClosed := sub
    (show Q.Has Q.right Q.top from ⟨by linarith,le_rfl,by linarith,le_rfl⟩)
  have h₁ : -10000 ≤ Q.left := (pl 0 trivial).1
  have h₂ : Q.right ≤ 10000 := (ph 0 trivial).2
  have h₃ : -10000 ≤ Q.bottom := (pl 1 trivial).1
  have h₄ : Q.top ≤ 10000 := (ph 1 trivial).2
  change Q.Has (p 0) (p 1) at hp
  by_cases hw : Within (p 0) (p 1)
  · have hn : p ∉ region := by
      simpa only [frontier, region_open.interior_eq, Set.mem_sdiff] using hpf.2
    have hh : p ∈ leftHole.asSet ∪ rightHole.asSet := by
      by_contra! hh
      exact hn ⟨(outer_open_mem p).mpr hw,hh⟩
    rcases hh with h | h
    · exact Or.inr ⟨leftHole,left_in,Square.touch_of_common hp h⟩
    · exact Or.inr ⟨rightHole,right_in,Square.touch_of_common hp h⟩
  · left
    simp only [Within, not_and_or, not_lt] at hw
    rcases hw with h | h | h | h
    · exact Or.inl (by linarith [hp.1])
    · exact Or.inr (Or.inl (by linarith [hp.2.1]))
    · exact Or.inr (Or.inr (Or.inl (by linarith [hp.2.2.1])))
    · exact Or.inr (Or.inr (Or.inr (by linarith [hp.2.2.2])))

theorem cube_asSet (a : Plane) (s : ℝ) (hs : 0 < s) :
    OMA.S_mo_511007.cube a s = (⟨a 0,a 1,s,hs⟩ : Square).asSet := by
  ext p
  simp only [OMA.S_mo_511007.cube, Square.asSet, Square.Has, Set.mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    exact ⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2⟩
  · intro h i
    fin_cases i
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩

theorem no_tiling
    (tiles : Set (Set Plane)) (hcov : region ⊆ ⋃₀ tiles)
    (hprops : ∀ T ∈ tiles, (∃ (a : Plane) (s : ℝ), 0 < s ∧ T = OMA.S_mo_511007.cube a s) ∧
      interior T ⊆ region ∧ (T ∩ frontier region).Nonempty)
    (hsep : tiles.Pairwise fun T U => Disjoint (interior T) (interior U)) : False := by
  apply no_packing
  refine { tiles := {Q | Q.asSet ∈ tiles}, covers := ?_, contact := ?_, avoid := ?_, separate := ?_ }
  · intro x y hp
    have hpt : point x y ∈ region := (region_mem _).mpr hp
    obtain ⟨T,hT,hpT⟩ := Set.mem_sUnion.mp (hcov hpt)
    obtain ⟨a,s,hs,rfl⟩ := (hprops T hT).1
    rw [cube_asSet a s hs] at hpT hT
    exact ⟨⟨a 0,a 1,s,hs⟩,hT,hpT⟩
  · intro Q hQ
    exact Square.have_contact (hprops _ hQ).2.1 (hprops _ hQ).2.2
  · intro Q hQ H hH
    by_contra! h
    obtain ⟨p,hpQ,hpH⟩ := Square.shared_interior h
    have hΩ := (hprops _ hQ).2.1 hpQ
    exact (Square.away_iff H p).mp (((region_mem p).mp hΩ).2 H hH) (interior_subset hpH)
  · intro Q hQ B hB
    by_cases he : Q = B
    · exact Or.inl he
    · refine Or.inr ?_
      by_contra! ha
      have disj := hsep hQ hB (fun h => he (Square.asSet_inj h))
      obtain ⟨p,hpQ,hpB⟩ := Square.shared_interior ha
      exact Set.disjoint_left.mp disj hpQ hpB

end OMA.X_mo_511007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511007.main) := by
  intro h
  obtain ⟨tiles,cover,props,disjoint⟩ := h 2 (by decide) OMA.X_mo_511007.region
    OMA.X_mo_511007.region_open OMA.X_mo_511007.region_nonempty OMA.X_mo_511007.region_bounded
  exact OMA.X_mo_511007.no_tiling tiles cover props disjoint
