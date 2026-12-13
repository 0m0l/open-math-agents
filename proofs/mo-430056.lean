import OMAStatements.S_mo_430056

open OMA.S_mo_430056

namespace OMA.P_mo_430056

open Set Metric Filter Topology

abbrev GridPt : Type := ℤ × ℤ

noncomputable def pt (v : GridPt) : ℂ := ⟨(v.1 : ℝ), (v.2 : ℝ)⟩

def brick (b : GridPt) : Set ℂ :=
  {z : ℂ | ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) ≤ z.re ∧
    z.re ≤ ((2 * b.1 + b.2 % 2 + 2 : ℤ) : ℝ) ∧
    (b.2 : ℝ) ≤ z.im ∧ z.im ≤ ((b.2 + 1 : ℤ) : ℝ)}

def brickAbove (v : GridPt) : GridPt := ((v.1 - v.2 % 2) / 2, v.2)
def brickBelow (v : GridPt) : GridPt := ((v.1 - (v.2 - 1) % 2) / 2, v.2 - 1)
def brickRight (v : GridPt) : GridPt := ((v.1 - v.2 % 2) / 2, v.2)
def brickLeft (v : GridPt) : GridPt := ((v.1 - v.2 % 2) / 2 - 1, v.2)

lemma brick_diam_le (b : GridPt) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ brick b) (h₂ : z₂ ∈ brick b) :
    ‖z₁ - z₂‖ ≤ 3 := by
  have hre : |z₁.re - z₂.re| ≤ 2 := by
    rw [abs_le]
    rcases h₁ with ⟨h1a, h1b, _, _⟩
    rcases h₂ with ⟨h2a, h2b, _, _⟩
    push_cast at h1a h1b h2a h2b
    constructor <;> linarith
  have him : |z₁.im - z₂.im| ≤ 1 := by
    rw [abs_le]
    rcases h₁ with ⟨_, _, h1c, h1d⟩
    rcases h₂ with ⟨_, _, h2c, h2d⟩
    push_cast at h1c h1d h2c h2d
    constructor <;> linarith
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (z₁.re - z₂.re) * (z₁.re - z₂.re) ≤ 4 := by
      nlinarith [abs_le.mp hre]
    have h2 : (z₁.im - z₂.im) * (z₁.im - z₂.im) ≤ 1 := by
      nlinarith [abs_le.mp him]
    linarith
  nlinarith [norm_nonneg (z₁ - z₂)]

lemma mem_brick_zero_zero : (⟨1, (1 : ℝ) / 2⟩ : ℂ) ∈ brick (0, 0) := by
  simp only [brick, mem_setOf_eq]
  norm_num

lemma horiz_seg_subset_brickAbove (v : GridPt) :
    segment ℝ (pt v) (pt (v.1 + 1, v.2)) ⊆ brick (brickAbove v) := by
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [brick, brickAbove, mem_setOf_eq, pt, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hlow : (2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 : ℤ) ≤ v.1 := by omega
  have hhigh : v.1 + 1 ≤ 2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 + 2 := by omega
  have hlowR : ((2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 : ℤ) : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hlow
  have hhighR : ((v.1 + 1 : ℤ) : ℝ) ≤ ((2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 + 2 : ℤ) : ℝ) := by
    exact_mod_cast hhigh
  push_cast at hlowR hhighR ⊢
  have hab1 : a * (v.1 : ℝ) + b * (v.1 : ℝ) = (v.1 : ℝ) := by rw [← add_mul, hab, one_mul]
  have hab2 : a * (v.2 : ℝ) + b * (v.2 : ℝ) = (v.2 : ℝ) := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma horiz_seg_subset_brickBelow (v : GridPt) :
    segment ℝ (pt v) (pt (v.1 + 1, v.2)) ⊆ brick (brickBelow v) := by
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [brick, brickBelow, mem_setOf_eq, pt, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hlow : (2 * ((v.1 - (v.2 - 1) % 2) / 2) + (v.2 - 1) % 2 : ℤ) ≤ v.1 := by omega
  have hhigh : v.1 + 1 ≤ 2 * ((v.1 - (v.2 - 1) % 2) / 2) + (v.2 - 1) % 2 + 2 := by omega
  have hlowR : ((2 * ((v.1 - (v.2 - 1) % 2) / 2) + (v.2 - 1) % 2 : ℤ) : ℝ) ≤ (v.1 : ℝ) := by
    exact_mod_cast hlow
  have hhighR : ((v.1 + 1 : ℤ) : ℝ) ≤
      ((2 * ((v.1 - (v.2 - 1) % 2) / 2) + (v.2 - 1) % 2 + 2 : ℤ) : ℝ) := by
    exact_mod_cast hhigh
  push_cast at hlowR hhighR ⊢
  have hab1 : a * (v.1 : ℝ) + b * (v.1 : ℝ) = (v.1 : ℝ) := by rw [← add_mul, hab, one_mul]
  have hab2 : a * (v.2 : ℝ) + b * (v.2 : ℝ) = (v.2 : ℝ) := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma vert_seg_subset_brickRight (v : GridPt) (hmod : v.1 % 2 = v.2 % 2) :
    segment ℝ (pt v) (pt (v.1, v.2 + 1)) ⊆ brick (brickRight v) := by
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [brick, brickRight, mem_setOf_eq, pt, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have heq : 2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 = v.1 := by omega
  have heqR : ((2 * ((v.1 - v.2 % 2) / 2) + v.2 % 2 : ℤ) : ℝ) = (v.1 : ℝ) := by exact_mod_cast heq
  push_cast at heqR ⊢
  have hab1 : a * (v.1 : ℝ) + b * (v.1 : ℝ) = (v.1 : ℝ) := by rw [← add_mul, hab, one_mul]
  have hab2 : a * (v.2 : ℝ) + b * (v.2 : ℝ) = (v.2 : ℝ) := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma vert_seg_subset_brickLeft (v : GridPt) (hmod : v.1 % 2 = v.2 % 2) :
    segment ℝ (pt v) (pt (v.1, v.2 + 1)) ⊆ brick (brickLeft v) := by
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [brick, brickLeft, mem_setOf_eq, pt, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have heq : 2 * ((v.1 - v.2 % 2) / 2 - 1) + v.2 % 2 + 2 = v.1 := by omega
  have heqR : ((2 * ((v.1 - v.2 % 2) / 2 - 1) + v.2 % 2 + 2 : ℤ) : ℝ) = (v.1 : ℝ) := by
    exact_mod_cast heq
  push_cast at heqR ⊢
  have hab1 : a * (v.1 : ℝ) + b * (v.1 : ℝ) = (v.1 : ℝ) := by rw [← add_mul, hab, one_mul]
  have hab2 : a * (v.2 : ℝ) + b * (v.2 : ℝ) = (v.2 : ℝ) := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def bdryEdge (F : Finset GridPt) (v w : GridPt) : Prop :=
  (w = (v.1 + 1, v.2) ∧ brickAbove v ∈ F ∧ brickBelow v ∉ F) ∨
  (w = (v.1 - 1, v.2) ∧ brickBelow (v.1 - 1, v.2) ∈ F ∧ brickAbove (v.1 - 1, v.2) ∉ F) ∨
  (w = (v.1, v.2 + 1) ∧ v.1 % 2 = v.2 % 2 ∧ brickLeft v ∈ F ∧ brickRight v ∉ F) ∨
  (w = (v.1, v.2 - 1) ∧ v.1 % 2 = (v.2 - 1) % 2 ∧
    brickRight (v.1, v.2 - 1) ∈ F ∧ brickLeft (v.1, v.2 - 1) ∉ F)

instance (F : Finset GridPt) (v w : GridPt) : Decidable (bdryEdge F v w) := by
  unfold bdryEdge; infer_instance

lemma brick_identities_even (u k : ℤ) (h : u % 2 = k % 2) :
    brickAbove (u - 1, k) = brickLeft (u, k) ∧
    brickAbove (u, k) = brickRight (u, k) ∧
    brickBelow (u - 1, k) = brickBelow (u, k) := by
  simp only [brickAbove, brickLeft, brickRight, brickBelow, Prod.mk.injEq, and_true, true_and]
  exact ⟨by omega, by omega⟩

lemma brick_identities_odd (u k : ℤ) (h : u % 2 ≠ k % 2) :
    brickAbove (u - 1, k) = brickAbove (u, k) ∧
    brickBelow (u - 1, k) = brickLeft (u, k - 1) ∧
    brickBelow (u, k) = brickRight (u, k - 1) ∧
    u % 2 = (k - 1) % 2 := by
  simp only [brickAbove, brickLeft, brickRight, brickBelow, Prod.mk.injEq, and_true, true_and]
  exact ⟨by omega, by omega, by omega⟩

lemma bdryEdge_no_reverse (F : Finset GridPt) {v w : GridPt}
    (h : bdryEdge F v w) : ¬ bdryEdge F w v := by
  rcases v with ⟨u, k⟩
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩
  · rintro (⟨h0, _⟩ | ⟨h0, h3, h4⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [add_sub_cancel_right] at h3 h4; exact h2 h3
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
  · rintro (⟨h0, h3, h4⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
    · exact h2 h3
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _, h3, h4⟩)
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [add_sub_cancel_right] at h3 h4; exact h2 h3
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _, h3, h4⟩ | ⟨h0, _⟩)
    · simp only [Prod.mk.injEq] at h0; omega
    · simp only [Prod.mk.injEq] at h0; omega
    · exact h2 h3
    · simp only [Prod.mk.injEq] at h0; omega

lemma bdryEdge_unique_out (F : Finset GridPt) {v w₁ w₂ : GridPt}
    (h₁ : bdryEdge F v w₁) (h₂ : bdryEdge F v w₂) : w₁ = w₂ := by
  rcases v with ⟨u, k⟩
  by_cases hm : u % 2 = k % 2
  · have ⟨he1, he2, he3⟩ := brick_identities_even u k hm
    have hm' : u % 2 ≠ (k - 1) % 2 := by omega
    rcases h₁ with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, _, a1, a2⟩ | ⟨_, hbad, _, _⟩
    · rcases h₂ with ⟨rfl, _, _⟩ | ⟨_, b1, b2⟩ | ⟨_, _, b1, b2⟩ | ⟨_, hbad, _, _⟩
      · rfl
      · rw [he3] at b1; exact absurd b1 a2
      · rw [← he2] at b2; exact absurd a1 b2
      · exact absurd hbad hm'
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨rfl, _, _⟩ | ⟨_, _, b1, b2⟩ | ⟨_, hbad, _, _⟩
      · rw [he3] at a1; exact absurd a1 b2
      · rfl
      · rw [← he1] at b1; exact absurd b1 a2
      · exact absurd hbad hm'
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨_, b1, b2⟩ | ⟨rfl, _, _, _⟩ | ⟨_, hbad, _, _⟩
      · rw [← he2] at a2; exact absurd b1 a2
      · rw [← he1] at a1; exact absurd a1 b2
      · rfl
      · exact absurd hbad hm'
    · exact absurd hbad hm'
  · have ⟨ho1, ho2, ho3, hm'⟩ := brick_identities_odd u k hm
    rcases h₁ with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨_, hbad, _, _⟩ | ⟨rfl, _, a1, a2⟩
    · rcases h₂ with ⟨rfl, _, _⟩ | ⟨_, b1, b2⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, b1, b2⟩
      · rfl
      · rw [ho1] at b2; exact absurd a1 b2
      · exact absurd hbad hm
      · rw [← ho3] at b1; exact absurd b1 a2
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨rfl, _, _⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, b1, b2⟩
      · rw [ho1] at a2; exact absurd b1 a2
      · rfl
      · exact absurd hbad hm
      · rw [← ho2] at b2; exact absurd a1 b2
    · exact absurd hbad hm
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨_, b1, b2⟩ | ⟨_, hbad, _, _⟩ | ⟨rfl, _, _, _⟩
      · rw [← ho3] at a1; exact absurd a1 b2
      · rw [← ho2] at a2; exact absurd b1 a2
      · exact absurd hbad hm
      · rfl

lemma bdryEdge_in_char (F : Finset GridPt) (v w : GridPt) :
    bdryEdge F v w ↔
    (v = (w.1 - 1, w.2) ∧ brickAbove (w.1 - 1, w.2) ∈ F ∧ brickBelow (w.1 - 1, w.2) ∉ F) ∨
    (v = (w.1 + 1, w.2) ∧ brickBelow w ∈ F ∧ brickAbove w ∉ F) ∨
    (v = (w.1, w.2 - 1) ∧ w.1 % 2 = (w.2 - 1) % 2 ∧
      brickLeft (w.1, w.2 - 1) ∈ F ∧ brickRight (w.1, w.2 - 1) ∉ F) ∨
    (v = (w.1, w.2 + 1) ∧ w.1 % 2 = w.2 % 2 ∧ brickRight w ∈ F ∧ brickLeft w ∉ F) := by
  rcases v with ⟨u, k⟩
  rcases w with ⟨u', k'⟩
  unfold bdryEdge
  constructor
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, hm, h1, h2⟩ | ⟨h, hm, h1, h2⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; simp [h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; left; simp [h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; right; left; simp [hm, h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; right; right; simp [hm, h1, h2]
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, hm, h1, h2⟩ | ⟨h, hm, h1, h2⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; simp [h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; left; simp [h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; right; left; simp [hm, h1, h2]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right; right; right; simp [hm, h1, h2]

lemma bdryEdge_unique_in (F : Finset GridPt) {v₁ v₂ w : GridPt}
    (h₁ : bdryEdge F v₁ w) (h₂ : bdryEdge F v₂ w) : v₁ = v₂ := by
  rw [bdryEdge_in_char] at h₁ h₂
  rcases w with ⟨u, k⟩
  by_cases hm : u % 2 = k % 2
  · have ⟨he1, he2, he3⟩ := brick_identities_even u k hm
    have hm' : u % 2 ≠ (k - 1) % 2 := by omega
    rcases h₁ with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨_, hbad, _, _⟩ | ⟨rfl, _, a1, a2⟩
    · rcases h₂ with ⟨rfl, _, _⟩ | ⟨_, b1, b2⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, b1, b2⟩
      · rfl
      · rw [he3] at a2; exact absurd b1 a2
      · exact absurd hbad hm'
      · rw [he1] at a1; exact absurd a1 b2
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨rfl, _, _⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, b1, b2⟩
      · rw [he3] at b2; exact absurd a1 b2
      · rfl
      · exact absurd hbad hm'
      · rw [he2] at a2; exact absurd b1 a2
    · exact absurd hbad hm'
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨_, b1, b2⟩ | ⟨_, hbad, _, _⟩ | ⟨rfl, _, _, _⟩
      · rw [he1] at b1; exact absurd b1 a2
      · rw [he2] at b2; exact absurd a1 b2
      · exact absurd hbad hm'
      · rfl
  · have ⟨ho1, ho2, ho3, hm'⟩ := brick_identities_odd u k hm
    rcases h₁ with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, _, a1, a2⟩ | ⟨_, hbad, _, _⟩
    · rcases h₂ with ⟨rfl, _, _⟩ | ⟨_, b1, b2⟩ | ⟨_, _, b1, b2⟩ | ⟨_, hbad, _, _⟩
      · rfl
      · rw [ho1] at a1; exact absurd a1 b2
      · rw [ho2] at a2; exact absurd b1 a2
      · exact absurd hbad hm
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨rfl, _, _⟩ | ⟨_, _, b1, b2⟩ | ⟨_, hbad, _, _⟩
      · rw [ho1] at b1; exact absurd b1 a2
      · rfl
      · rw [ho3] at a1; exact absurd a1 b2
      · exact absurd hbad hm
    · rcases h₂ with ⟨_, b1, b2⟩ | ⟨_, b1, b2⟩ | ⟨rfl, _, _, _⟩ | ⟨_, hbad, _, _⟩
      · rw [ho2] at b2; exact absurd a1 b2
      · rw [ho3] at b1; exact absurd b1 a2
      · rfl
      · exact absurd hbad hm
    · exact absurd hbad hm

lemma bdryEdge_out_iff_in (F : Finset GridPt) (v : GridPt) :
    (∃ w, bdryEdge F v w) ↔ (∃ u, bdryEdge F u v) := by
  rcases v with ⟨u, k⟩
  conv_rhs => simp only [bdryEdge_in_char]
  by_cases hm : u % 2 = k % 2
  · have ⟨he1, he2, he3⟩ := brick_identities_even u k hm
    have hm' : u % 2 ≠ (k - 1) % 2 := by omega
    constructor
    · rintro ⟨w, (⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, _, a1, a2⟩ | ⟨_, hbad, _, _⟩)⟩
      · by_cases htl : brickLeft (u, k) ∈ F
        · exact ⟨(u - 1, k), Or.inl ⟨rfl, by rw [he1]; exact htl, by rw [he3]; exact a2⟩⟩
        · exact ⟨(u, k + 1), Or.inr (Or.inr (Or.inr ⟨rfl, hm, by rw [← he2]; exact a1, htl⟩))⟩
      · by_cases htr : brickRight (u, k) ∈ F
        · exact ⟨(u, k + 1), Or.inr (Or.inr (Or.inr ⟨rfl, hm, htr, by rw [← he1]; exact a2⟩))⟩
        · exact ⟨(u + 1, k), Or.inr (Or.inl ⟨rfl, by rw [← he3]; exact a1, by rw [he2]; exact htr⟩)⟩
      · by_cases hb : brickBelow (u, k) ∈ F
        · exact ⟨(u + 1, k), Or.inr (Or.inl ⟨rfl, hb, by rw [he2]; exact a2⟩)⟩
        · exact ⟨(u - 1, k), Or.inl ⟨rfl, by rw [he1]; exact a1, by rw [he3]; exact hb⟩⟩
      · exact absurd hbad hm'
    · rintro ⟨w, (⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, a1, a2⟩)⟩
      · by_cases htr : brickRight (u, k) ∈ F
        · exact ⟨(u + 1, k), Or.inl ⟨rfl, by rw [he2]; exact htr, by rw [← he3]; exact a2⟩⟩
        · exact ⟨(u, k + 1), Or.inr (Or.inr (Or.inl ⟨rfl, hm, by rw [← he1]; exact a1, htr⟩))⟩
      · by_cases htl : brickLeft (u, k) ∈ F
        · exact ⟨(u, k + 1), Or.inr (Or.inr (Or.inl ⟨rfl, hm, htl, by rw [← he2]; exact a2⟩))⟩
        · exact ⟨(u - 1, k), Or.inr (Or.inl ⟨rfl, by rw [he3]; exact a1, by rw [he1]; exact htl⟩)⟩
      · exact absurd hbad hm'
      · by_cases hb : brickBelow (u, k) ∈ F
        · exact ⟨(u - 1, k), Or.inr (Or.inl ⟨rfl, by rw [he3]; exact hb, by rw [he1]; exact a2⟩)⟩
        · exact ⟨(u + 1, k), Or.inl ⟨rfl, by rw [he2]; exact a1, hb⟩⟩
  · have ⟨ho1, ho2, ho3, hm'⟩ := brick_identities_odd u k hm
    constructor
    · rintro ⟨w, (⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, hbad, _, _⟩ | ⟨_, _, a1, a2⟩)⟩
      · by_cases hbl : brickLeft (u, k - 1) ∈ F
        · exact ⟨(u, k - 1), Or.inr (Or.inr (Or.inl ⟨rfl, hm', hbl, by rw [← ho3]; exact a2⟩))⟩
        · exact ⟨(u - 1, k), Or.inl ⟨rfl, by rw [ho1]; exact a1, by rw [ho2]; exact hbl⟩⟩
      · by_cases hbr : brickRight (u, k - 1) ∈ F
        · exact ⟨(u + 1, k), Or.inr (Or.inl ⟨rfl, by rw [ho3]; exact hbr, by rw [← ho1]; exact a2⟩)⟩
        · exact ⟨(u, k - 1), Or.inr (Or.inr (Or.inl ⟨rfl, hm', by rw [← ho2]; exact a1, hbr⟩))⟩
      · exact absurd hbad hm
      · by_cases ht : brickAbove (u, k) ∈ F
        · exact ⟨(u - 1, k), Or.inl ⟨rfl, by rw [ho1]; exact ht, by rw [ho2]; exact a2⟩⟩
        · exact ⟨(u + 1, k), Or.inr (Or.inl ⟨rfl, by rw [ho3]; exact a1, ht⟩)⟩
    · rintro ⟨w, (⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, _, a1, a2⟩ | ⟨_, hbad, _, _⟩)⟩
      · by_cases hbr : brickRight (u, k - 1) ∈ F
        · exact ⟨(u, k - 1), Or.inr (Or.inr (Or.inr ⟨rfl, hm', hbr, by rw [← ho2]; exact a2⟩))⟩
        · exact ⟨(u + 1, k), Or.inl ⟨rfl, by rw [← ho1]; exact a1, by rw [ho3]; exact hbr⟩⟩
      · by_cases hbl : brickLeft (u, k - 1) ∈ F
        · exact ⟨(u - 1, k), Or.inr (Or.inl ⟨rfl, by rw [ho2]; exact hbl, by rw [ho1]; exact a2⟩)⟩
        · exact ⟨(u, k - 1), Or.inr (Or.inr (Or.inr ⟨rfl, hm', by rw [← ho3]; exact a1, hbl⟩))⟩
      · by_cases ht : brickAbove (u, k) ∈ F
        · exact ⟨(u + 1, k), Or.inl ⟨rfl, ht, by rw [ho3]; exact a2⟩⟩
        · exact ⟨(u - 1, k), Or.inr (Or.inl ⟨rfl, by rw [ho2]; exact a1, by rw [ho1]; exact ht⟩)⟩
      · exact absurd hbad hm

lemma bdryEdge_segment_bricks (F : Finset GridPt) {v w : GridPt} (h : bdryEdge F v w) :
    ∃ b₁ ∈ F, ∃ b₂ ∉ F, segment ℝ (pt v) (pt w) ⊆ brick b₁ ∩ brick b₂ := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩
  · exact ⟨brickAbove v, h1, brickBelow v, h2,
      subset_inter (horiz_seg_subset_brickAbove v) (horiz_seg_subset_brickBelow v)⟩
  · refine ⟨brickBelow (v.1 - 1, v.2), h1, brickAbove (v.1 - 1, v.2), h2, ?_⟩
    rw [segment_symm]
    have hA := horiz_seg_subset_brickBelow (v.1 - 1, v.2)
    have hB := horiz_seg_subset_brickAbove (v.1 - 1, v.2)
    simp only [sub_add_cancel] at hA hB
    exact subset_inter hA hB
  · exact ⟨brickLeft v, h1, brickRight v, h2,
      subset_inter (vert_seg_subset_brickLeft v hm) (vert_seg_subset_brickRight v hm)⟩
  · refine ⟨brickRight (v.1, v.2 - 1), h1, brickLeft (v.1, v.2 - 1), h2, ?_⟩
    rw [segment_symm]
    have hA := vert_seg_subset_brickRight (v.1, v.2 - 1) hm
    have hB := vert_seg_subset_brickLeft (v.1, v.2 - 1) hm
    simp only [sub_add_cancel] at hA hB
    exact subset_inter hA hB

def brickVerts (b : GridPt) : Finset GridPt :=
  {(2 * b.1 + b.2 % 2, b.2),
   (2 * b.1 + b.2 % 2 + 1, b.2),
   (2 * b.1 + b.2 % 2 + 2, b.2),
   (2 * b.1 + b.2 % 2, b.2 + 1),
   (2 * b.1 + b.2 % 2 + 1, b.2 + 1),
   (2 * b.1 + b.2 % 2 + 2, b.2 + 1)}

lemma bdryEdge_mem_brickVerts (F : Finset GridPt) {v w : GridPt} (h : bdryEdge F v w) :
    v ∈ F.biUnion brickVerts := by
  rcases v with ⟨u, k⟩
  rw [Finset.mem_biUnion]
  rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hm, h1, _⟩ | ⟨_, hm, h1, _⟩
  · refine ⟨brickAbove (u, k), h1, ?_⟩
    simp only [brickVerts, brickAbove, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hcases : u = 2 * ((u - k % 2) / 2) + k % 2 ∨ u = 2 * ((u - k % 2) / 2) + k % 2 + 1 := by
      omega
    rcases hcases with h | h
    · left; exact ⟨h, trivial⟩
    · right; left; exact ⟨h, trivial⟩
  · refine ⟨brickBelow (u - 1, k), h1, ?_⟩
    simp only [brickVerts, brickBelow, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hcases : u = 2 * ((u - 1 - (k - 1) % 2) / 2) + (k - 1) % 2 + 1 ∨
        u = 2 * ((u - 1 - (k - 1) % 2) / 2) + (k - 1) % 2 + 2 := by omega
    rcases hcases with h | h
    · right; right; right; right; left; exact ⟨h, by omega⟩
    · right; right; right; right; right; exact ⟨h, by omega⟩
  · refine ⟨brickLeft (u, k), h1, ?_⟩
    simp only [brickVerts, brickLeft, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    right; right; left; exact ⟨by omega, trivial⟩
  · refine ⟨brickRight (u, k - 1), h1, ?_⟩
    simp only [brickVerts, brickRight, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    right; right; right; left; exact ⟨by omega, by omega⟩

def bdryVerts (F : Finset GridPt) : Finset GridPt :=
  (F.biUnion brickVerts).filter fun v =>
    bdryEdge F v (v.1 + 1, v.2) ∨ bdryEdge F v (v.1 - 1, v.2) ∨
    bdryEdge F v (v.1, v.2 + 1) ∨ bdryEdge F v (v.1, v.2 - 1)

lemma mem_bdryVerts_iff (F : Finset GridPt) (v : GridPt) :
    v ∈ bdryVerts F ↔ ∃ w, bdryEdge F v w := by
  constructor
  · intro hv
    simp only [bdryVerts, Finset.mem_filter] at hv
    rcases hv.2 with h | h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  · rintro ⟨w, hw⟩
    simp only [bdryVerts, Finset.mem_filter]
    refine ⟨bdryEdge_mem_brickVerts F hw, ?_⟩
    rcases hw with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩ | ⟨rfl, hm, h1, h2⟩
    · left; exact Or.inl ⟨rfl, h1, h2⟩
    · right; left; exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
    · right; right; left; exact Or.inr (Or.inr (Or.inl ⟨rfl, hm, h1, h2⟩))
    · right; right; right; exact Or.inr (Or.inr (Or.inr ⟨rfl, hm, h1, h2⟩))

lemma bdryNext_hex (F : Finset GridPt) (v : {v : GridPt // v ∈ bdryVerts F}) :
    ∃ w : {v : GridPt // v ∈ bdryVerts F}, bdryEdge F v.1 w.1 := by
  obtain ⟨w, hw⟩ := (mem_bdryVerts_iff F v.1).mp v.2
  have hw_mem : w ∈ bdryVerts F :=
    (mem_bdryVerts_iff F w).mpr ((bdryEdge_out_iff_in F w).mpr ⟨v.1, hw⟩)
  exact ⟨⟨w, hw_mem⟩, hw⟩

lemma bdryNext_hpre (F : Finset GridPt) (w : {v : GridPt // v ∈ bdryVerts F}) :
    ∃ v : {v : GridPt // v ∈ bdryVerts F}, bdryEdge F v.1 w.1 := by
  obtain ⟨v, hv⟩ := (bdryEdge_out_iff_in F w.1).mp ((mem_bdryVerts_iff F w.1).mp w.2)
  have hv_mem : v ∈ bdryVerts F := (mem_bdryVerts_iff F v).mpr ⟨w.1, hv⟩
  exact ⟨⟨v, hv_mem⟩, hv⟩

noncomputable def bdryNext (F : Finset GridPt) :
    Equiv.Perm {v : GridPt // v ∈ bdryVerts F} where
  toFun v := Classical.choose (bdryNext_hex F v)
  invFun w := Classical.choose (bdryNext_hpre F w)
  left_inv v := Subtype.ext <|
    bdryEdge_unique_in F
      (Classical.choose_spec (bdryNext_hpre F (Classical.choose (bdryNext_hex F v))))
      (Classical.choose_spec (bdryNext_hex F v))
  right_inv w := Subtype.ext <|
    bdryEdge_unique_out F
      (Classical.choose_spec (bdryNext_hex F (Classical.choose (bdryNext_hpre F w))))
      (Classical.choose_spec (bdryNext_hpre F w))

lemma bdryEdge_bdryNext (F : Finset GridPt) (v : {v : GridPt // v ∈ bdryVerts F}) :
    bdryEdge F v.1 (bdryNext F v).1 :=
  Classical.choose_spec (bdryNext_hex F v)

lemma bdryNext_eq_of_bdryEdge (F : Finset GridPt) {v w : {v : GridPt // v ∈ bdryVerts F}}
    (h : bdryEdge F v.1 w.1) : bdryNext F v = w := by
  apply Subtype.ext
  exact bdryEdge_unique_out F (bdryEdge_bdryNext F v) h

lemma perm_exists_pos_pow_eq {α : Type*} [Fintype α] (f : Equiv.Perm α) (x : α) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  have hnot : ¬ Function.Injective (fun n : ℕ => f^[n] x) := by
    intro hinj
    exact absurd (Infinite.of_injective _ hinj) (not_infinite_iff_finite.mpr inferInstance)
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨a, b, hab, hne⟩ := hnot
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
  have hba : a + (b - a) = b := Nat.add_sub_cancel' (le_of_lt hlt)
  have h1 : f^[a] (f^[b - a] x) = f^[a] x := by
    rw [← Function.iterate_add_apply, hba, hab]
  exact f.injective.iterate a h1

def sameOrbit {α : Type*} (f : Equiv.Perm α) (x y : α) : Prop :=
  ∃ n : ℕ, f^[n] x = y

lemma sameOrbit_refl {α : Type*} (f : Equiv.Perm α) (x : α) : sameOrbit f x x :=
  ⟨0, rfl⟩

lemma sameOrbit_trans {α : Type*} (f : Equiv.Perm α) {x y z : α}
    (h1 : sameOrbit f x y) (h2 : sameOrbit f y z) : sameOrbit f x z := by
  rcases h1 with ⟨n, rfl⟩
  rcases h2 with ⟨m, rfl⟩
  exact ⟨m + n, Function.iterate_add_apply f m n x⟩

lemma sameOrbit_symm {α : Type*} [Fintype α] (f : Equiv.Perm α) {x y : α}
    (h : sameOrbit f x y) : sameOrbit f y x := by
  rcases h with ⟨n, rfl⟩
  obtain ⟨k, hk, hkx⟩ := perm_exists_pos_pow_eq f x
  have hmul : ∀ m : ℕ, f^[m * k] x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hkx, ih]
  have hle : n ≤ (n + 1) * k := by nlinarith
  refine ⟨(n + 1) * k - n, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul]

noncomputable def orbitFinset {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => @Decidable.decide (sameOrbit f x y) (Classical.dec _))

lemma mem_orbitFinset {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (x y : α) : y ∈ orbitFinset f x ↔ sameOrbit f x y := by
  simp [orbitFinset]

lemma orbitFinset_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) {x y : α} (h : y ∈ orbitFinset f x) :
    orbitFinset f y = orbitFinset f x := by
  ext z
  simp only [mem_orbitFinset] at h ⊢
  exact ⟨sameOrbit_trans f h, sameOrbit_trans f (sameOrbit_symm f h)⟩

lemma exists_orbit_sum_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (g : α → ℤ) (hsum : ∑ x : α, g x ≠ 0) :
    ∃ x : α, ∑ y ∈ orbitFinset f x, g y ≠ 0 := by
  classical
  let orbits : Finset (Finset α) := Finset.univ.image (orbitFinset f)
  have hdisj : Set.PairwiseDisjoint (orbits : Set (Finset α)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
    obtain ⟨x₁, _, rfl⟩ := hO₁
    obtain ⟨x₂, _, rfl⟩ := hO₂
    have h1 := orbitFinset_eq_of_mem f hz₁
    have h2 := orbitFinset_eq_of_mem f hz₂
    exact hne (h1.symm.trans h2)
  have hunion : orbits.biUnion id = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id]
    exact ⟨orbitFinset f z, Finset.mem_image_of_mem _ (Finset.mem_univ z),
      (mem_orbitFinset f z z).mpr (sameOrbit_refl f z)⟩
  have htot : ∑ O ∈ orbits, ∑ y ∈ O, g y = ∑ x : α, g x := by
    change ∑ O ∈ orbits, ∑ y ∈ id O, g y = ∑ x : α, g x
    rw [← Finset.sum_biUnion hdisj, hunion]
  by_contra hall
  push Not at hall
  have hzero : ∑ O ∈ orbits, ∑ y ∈ O, g y = 0 := by
    apply Finset.sum_eq_zero
    intro O hO
    rw [Finset.mem_image] at hO
    obtain ⟨x, _, rfl⟩ := hO
    exact hall x
  rw [htot] at hzero
  exact hsum hzero

lemma orbit_cycle_param {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (x : α) :
    ∃ L : ℕ, 0 < L ∧ f^[L] x = x ∧
      (∀ i j : Fin L, f^[i.1] x = f^[j.1] x → i = j) ∧
      orbitFinset f x = Finset.univ.image (fun i : Fin L => f^[i.1] x) := by
  classical
  have hex := perm_exists_pos_pow_eq f x
  let L := Nat.find hex
  have hL : 0 < L ∧ f^[L] x = x := Nat.find_spec hex
  have hmin : ∀ k < L, ¬ (0 < k ∧ f^[k] x = x) := fun k hk => Nat.find_min hex hk
  have hinj : ∀ i j : Fin L, f^[i.1] x = f^[j.1] x → i = j := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (by omega))
    have hdiff : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hlt
    have hltL : j.1 - i.1 < L := by omega
    have heq : f^[j.1 - i.1] x = x := by
      have h1 : f^[i.1] (f^[j.1 - i.1] x) = f^[i.1] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij]
      exact f.injective.iterate i.1 h1
    exact hmin (j.1 - i.1) hltL ⟨hdiff, heq⟩
  have hmod : ∀ n : ℕ, f^[n] x = f^[n % L] x := by
    intro n
    have hdiv : L * (n / L) + n % L = n := Nat.div_add_mod n L
    have hmul : ∀ m : ℕ, f^[L * m] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hL.2, ih]
    conv_lhs => rw [← hdiv]
    rw [add_comm, Function.iterate_add_apply, hmul]
  refine ⟨L, hL.1, hL.2, hinj, ?_⟩
  ext y
  rw [mem_orbitFinset, Finset.mem_image]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % L, Nat.mod_lt n hL.1⟩, Finset.mem_univ _, (hmod n).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.1, rfl⟩

/-! ### Crossing count for the boundary of F -/

noncomputable def crossVal (F : Finset GridPt) (v : {v : GridPt // v ∈ bdryVerts F}) : ℤ :=
  if v.1.2 = 0 ∧ (bdryNext F v).1 = (v.1.1, 1) ∧ 1 ≤ v.1.1 then 1
  else if v.1.2 = 1 ∧ (bdryNext F v).1 = (v.1.1, 0) ∧ 1 ≤ v.1.1 then -1
  else 0

lemma sum_crossVal_eq_one (F : Finset GridPt) (h00 : (0, 0) ∈ F) :
    ∑ v : {v : GridPt // v ∈ bdryVerts F}, crossVal F v = 1 := by
  classical
  let M : ℕ := (F.image (fun b => b.1.natAbs)).sup id + 2
  have hM_out : ∀ m : ℕ, M ≤ m → ((m : ℤ), (0 : ℤ)) ∉ F := by
    intro m hm hmem
    have hle : ((m : ℤ)).natAbs ≤ (F.image (fun b => b.1.natAbs)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hmem)
    simp only [Int.natAbs_natCast] at hle
    omega
  let χ : ℕ → ℤ := fun m => if ((m : ℤ), (0 : ℤ)) ∈ F then 1 else 0
  have htel : ∑ m ∈ Finset.Icc 1 M, (χ (m - 1) - χ m) = 1 := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (χ (m - 1) - χ m) = χ 0 - χ M := by
      clear h00 hM_out
      induction M with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hk : ∑ m ∈ Finset.Icc 1 (k' + 1), (χ (m - 1) - χ m) = χ 0 - χ (k' + 1) := ih
          rw [hk]
          have hsub : k' + 2 - 1 = k' + 1 := rfl
          rw [hsub]
          ring
    rw [h1]
    have hχ0 : χ 0 = 1 := by simp [χ, h00]
    have hχM : χ M = 0 := by simp [χ, hM_out M le_rfl]
    rw [hχ0, hχM]; ring
  rw [← htel]
  -- Partition the sum of crossVal by m = v.1.1 / 2
  let upSet := Finset.univ.filter (fun v : {v : GridPt // v ∈ bdryVerts F} =>
    v.1.2 = 0 ∧ (bdryNext F v).1 = (v.1.1, 1) ∧ 1 ≤ v.1.1)
  let dnSet := Finset.univ.filter (fun v : {v : GridPt // v ∈ bdryVerts F} =>
    v.1.2 = 1 ∧ (bdryNext F v).1 = (v.1.1, 0) ∧ 1 ≤ v.1.1)
  have hdisj : Disjoint upSet dnSet := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [upSet, dnSet, Finset.mem_filter] at hv1 hv2
    omega
  have hsum_split : ∑ v : {v : GridPt // v ∈ bdryVerts F}, crossVal F v =
      (upSet.card : ℤ) - (dnSet.card : ℤ) := by
    have h1 : ∀ v : {v : GridPt // v ∈ bdryVerts F},
        crossVal F v = (if v ∈ upSet then (1 : ℤ) else 0) - (if v ∈ dnSet then (1 : ℤ) else 0) := by
      intro v
      simp only [crossVal, upSet, dnSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : v.1.2 = 0 ∧ (bdryNext F v).1 = (v.1.1, 1) ∧ 1 ≤ v.1.1
      · have h2 : ¬ (v.1.2 = 1 ∧ (bdryNext F v).1 = (v.1.1, 0) ∧ 1 ≤ v.1.1) := by omega
        simp [h1, h2]
      · by_cases h2 : v.1.2 = 1 ∧ (bdryNext F v).1 = (v.1.1, 0) ∧ 1 ≤ v.1.1
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hsum_split]
  -- Now match upSet and dnSet with the corresponding subsets of Icc 1 M
  let upM' : Finset ℕ := (Finset.Icc 1 M).filter (fun m => (((m - 1 : ℕ) : ℤ), (0 : ℤ)) ∈ F ∧ ((m : ℤ), (0 : ℤ)) ∉ F)
  let dnM' : Finset ℕ := (Finset.Icc 1 M).filter (fun m => ((m : ℤ), (0 : ℤ)) ∈ F ∧ (((m - 1 : ℕ) : ℤ), (0 : ℤ)) ∉ F)
  have htel2 : ∑ m ∈ Finset.Icc 1 M, (χ (m - 1) - χ m) = (upM'.card : ℤ) - (dnM'.card : ℤ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        χ (m - 1) - χ m = (if m ∈ upM' then (1 : ℤ) else 0) - (if m ∈ dnM' then (1 : ℤ) else 0) := by
      intro m hm
      simp only [χ, upM', dnM', Finset.mem_filter, hm, true_and]
      by_cases ha : (((m - 1 : ℕ) : ℤ), (0 : ℤ)) ∈ F <;>
        by_cases hb : ((m : ℤ), (0 : ℤ)) ∈ F <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]
    have hsub1 : Finset.Icc 1 M ∩ upM' = upM' := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hsub2 : Finset.Icc 1 M ∩ dnM' = dnM' := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hsub1, hsub2]
  rw [htel2]
  have hup_card : upSet.card = upM'.card := by
    refine Finset.card_bij (fun v _ => (v.1.1 / 2).toNat) ?_ ?_ ?_
    · intro v hv
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hedge := bdryEdge_bdryNext F v
      rw [hv.2.1] at hedge
      rcases hedge with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hmod, hL, hR⟩ | ⟨h0, _⟩
      · simp only [Prod.mk.injEq] at h0; omega
      · simp only [Prod.mk.injEq] at h0; omega
      · simp only [hv.1, brickLeft, brickRight, Int.zero_emod, sub_zero] at hL hR hmod
        have hpos : 1 ≤ (v.1.1 / 2).toNat := by omega
        have hm1 : (((v.1.1 / 2).toNat - 1 : ℕ) : ℤ) = v.1.1 / 2 - 1 := by omega
        have hm0 : ((v.1.1 / 2).toNat : ℤ) = v.1.1 / 2 := by omega
        have hleM : (v.1.1 / 2).toNat ≤ M := by
          have hmem : (v.1.1 / 2 - 1, (0 : ℤ)) ∈ F := hL
          have hle : (v.1.1 / 2 - 1).natAbs ≤ (F.image (fun b => b.1.natAbs)).sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hmem)
          omega
        simp only [upM', Finset.mem_filter, Finset.mem_Icc, hm1, hm0]
        exact ⟨⟨hpos, hleM⟩, hL, hR⟩
      · simp only [Prod.mk.injEq] at h0; omega
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have he1 := bdryEdge_bdryNext F v₁
      have he2 := bdryEdge_bdryNext F v₂
      rw [hv₁.2.1] at he1
      rw [hv₂.2.1] at he2
      have hm1 : v₁.1.1 % 2 = 0 := by
        rcases he1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ | ⟨h0, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
      have hm2 : v₂.1.1 % 2 = 0 := by
        rcases he2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ | ⟨h0, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
      apply Subtype.ext
      apply Prod.ext
      · omega
      · omega
    · intro m hm
      simp only [upM', Finset.mem_filter, Finset.mem_Icc] at hm
      have hEdge : bdryEdge F (2 * (m : ℤ), 0) (2 * (m : ℤ), 1) := by
        right; right; left
        refine ⟨rfl, by omega, ?_, ?_⟩
        · simp only [brickLeft, Int.zero_emod, sub_zero]
          have h1 : 2 * (m : ℤ) / 2 - 1 = ((m - 1 : ℕ) : ℤ) := by omega
          rw [h1]; exact hm.2.1
        · simp only [brickRight, Int.zero_emod, sub_zero]
          have h1 : 2 * (m : ℤ) / 2 = (m : ℤ) := by omega
          rw [h1]; exact hm.2.2
      have hv_mem : (2 * (m : ℤ), (0 : ℤ)) ∈ bdryVerts F :=
        (mem_bdryVerts_iff F _).mpr ⟨_, hEdge⟩
      have hw_mem : (2 * (m : ℤ), (1 : ℤ)) ∈ bdryVerts F :=
        (mem_bdryVerts_iff F _).mpr ((bdryEdge_out_iff_in F _).mpr ⟨_, hEdge⟩)
      refine ⟨⟨(2 * (m : ℤ), 0), hv_mem⟩, ?_, by dsimp only; omega⟩
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnxt : (bdryNext F ⟨(2 * (m : ℤ), 0), hv_mem⟩).1 = (2 * (m : ℤ), 1) := by
        have := bdryNext_eq_of_bdryEdge F (v := ⟨_, hv_mem⟩) (w := ⟨_, hw_mem⟩) hEdge
        exact congrArg Subtype.val this
      exact ⟨hnxt, by omega⟩
  have hdn_card : dnSet.card = dnM'.card := by
    refine Finset.card_bij (fun v _ => (v.1.1 / 2).toNat) ?_ ?_ ?_
    · intro v hv
      simp only [dnSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hedge := bdryEdge_bdryNext F v
      rw [hv.2.1] at hedge
      rcases hedge with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hmod, hR, hL⟩
      · simp only [Prod.mk.injEq] at h0; omega
      · simp only [Prod.mk.injEq] at h0; omega
      · simp only [Prod.mk.injEq] at h0; omega
      · simp only [hv.1, sub_self, brickLeft, brickRight, Int.zero_emod, sub_zero] at hL hR hmod
        have hpos : 1 ≤ (v.1.1 / 2).toNat := by omega
        have hm1 : (((v.1.1 / 2).toNat - 1 : ℕ) : ℤ) = v.1.1 / 2 - 1 := by omega
        have hm0 : ((v.1.1 / 2).toNat : ℤ) = v.1.1 / 2 := by omega
        have hleM : (v.1.1 / 2).toNat ≤ M := by
          have hle : (v.1.1 / 2).natAbs ≤ (F.image (fun b => b.1.natAbs)).sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hR)
          omega
        simp only [dnM', Finset.mem_filter, Finset.mem_Icc, hm1, hm0]
        exact ⟨⟨hpos, hleM⟩, hR, hL⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [dnSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have he1 := bdryEdge_bdryNext F v₁
      have he2 := bdryEdge_bdryNext F v₂
      rw [hv₁.2.1] at he1
      rw [hv₂.2.1] at he2
      have hm1 : v₁.1.1 % 2 = 0 := by
        rcases he1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
      have hm2 : v₂.1.1 % 2 = 0 := by
        rcases he2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
      apply Subtype.ext
      apply Prod.ext
      · omega
      · omega
    · intro m hm
      simp only [dnM', Finset.mem_filter, Finset.mem_Icc] at hm
      have hEdge : bdryEdge F (2 * (m : ℤ), 1) (2 * (m : ℤ), 0) := by
        right; right; right
        refine ⟨rfl, by omega, ?_, ?_⟩
        · simp only [sub_self, brickRight, Int.zero_emod, sub_zero]
          have h1 : 2 * (m : ℤ) / 2 = (m : ℤ) := by omega
          rw [h1]; exact hm.2.1
        · simp only [sub_self, brickLeft, Int.zero_emod, sub_zero]
          have h1 : 2 * (m : ℤ) / 2 - 1 = ((m - 1 : ℕ) : ℤ) := by omega
          rw [h1]; exact hm.2.2
      have hv_mem : (2 * (m : ℤ), (1 : ℤ)) ∈ bdryVerts F :=
        (mem_bdryVerts_iff F _).mpr ⟨_, hEdge⟩
      have hw_mem : (2 * (m : ℤ), (0 : ℤ)) ∈ bdryVerts F :=
        (mem_bdryVerts_iff F _).mpr ((bdryEdge_out_iff_in F _).mpr ⟨_, hEdge⟩)
      refine ⟨⟨(2 * (m : ℤ), 1), hv_mem⟩, ?_, by dsimp only; omega⟩
      simp only [dnSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnxt : (bdryNext F ⟨(2 * (m : ℤ), 1), hv_mem⟩).1 = (2 * (m : ℤ), 0) := by
        have := bdryNext_eq_of_bdryEdge F (v := ⟨_, hv_mem⟩) (w := ⟨_, hw_mem⟩) hEdge
        exact congrArg Subtype.val this
      exact ⟨hnxt, by omega⟩
  rw [hup_card, hdn_card]

/-! ### Winding number for a polygonal cycle of grid points -/

section CycleWinding

variable (L : ℕ) (cyc : ℕ → GridPt)

def cycSet : Set ℂ :=
  ⋃ i : Fin L, segment ℝ (pt (cyc i.1)) (pt (cyc (i.1 + 1)))

noncomputable def windAngle (p : ℂ) : ℝ :=
  ∑ i : Fin L, Complex.arg ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p))

lemma ratio_mem_slitPlane_of_not_mem_segment {a b p : ℂ} (hp : p ∉ segment ℝ a b) :
    (b - p) / (a - p) ∈ Complex.slitPlane := by
  have ha : a - p ≠ 0 := by
    intro h0
    apply hp
    have : p = a := (sub_eq_zero.mp h0).symm
    rw [this]
    exact left_mem_segment ℝ a b
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  set z := (b - p) / (a - p)
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hr : 0 ≤ -z.re := by linarith
  have hden : 0 < 1 + (-z.re) := by linarith
  have hbp : b - p = (z.re : ℂ) * (a - p) := by
    rw [← hz_eq]
    exact (div_eq_iff ha).mp rfl
  have hp_eq : ((-z.re) / (1 + (-z.re))) • a + (1 / (1 + (-z.re))) • b = p := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_neg]
    have hdenC : (1 + -(z.re : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
    field_simp [hdenC]
    linear_combination hbp
  apply hp
  refine ⟨(-z.re) / (1 + (-z.re)), 1 / (1 + (-z.re)),
    div_nonneg hr hden.le, div_nonneg zero_le_one hden.le, ?_, hp_eq⟩
  field_simp [hden.ne']
  ring

lemma continuousAt_windAngle {p : ℂ} (hp : p ∉ cycSet L cyc) :
    ContinuousAt (windAngle L cyc) p := by
  unfold windAngle
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hpi : p ∉ segment ℝ (pt (cyc i.1)) (pt (cyc (i.1 + 1))) := by
    intro hmem
    exact hp (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  have ha : pt (cyc i.1) - p ≠ 0 := by
    intro h0
    exact hpi (by rw [(sub_eq_zero.mp h0).symm]; exact left_mem_segment ℝ _ _)
  have hslit := ratio_mem_slitPlane_of_not_mem_segment hpi
  have hrat : ContinuousAt (fun q : ℂ => (pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q)) p :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) ha
  exact (ContinuousAt.comp (g := Complex.arg)
    (f := fun q : ℂ => (pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q))
    (Complex.continuousAt_arg hslit) hrat).tendsto

lemma windAngle_eq_int_mul_two_pi (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n)
    {p : ℂ} (hp : p ∉ cycSet L cyc) :
    ∃ m : ℤ, windAngle L cyc p = (m : ℝ) * (2 * Real.pi) := by
  have hne : ∀ n : ℕ, pt (cyc n) - p ≠ 0 := by
    intro n h0
    have hmod : cyc n = cyc (n % L) := by
      have hdiv : n % L + L * (n / L) = n := by rw [add_comm]; exact Nat.div_add_mod n L
      have hmul : ∀ m : ℕ, cyc (n % L + L * m) = cyc (n % L) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
      conv_lhs => rw [← hdiv]
      rw [hmul]
    rw [hmod] at h0
    have hi : ⟨n % L, Nat.mod_lt n hL⟩ ∈ (Set.univ : Set (Fin L)) := trivial
    apply hp
    refine Set.mem_iUnion.mpr ⟨⟨n % L, Nat.mod_lt n hL⟩, ?_⟩
    rw [(sub_eq_zero.mp h0).symm]
    exact left_mem_segment ℝ _ _
  have hexp : Complex.exp ((windAngle L cyc p : ℂ) * Complex.I) = 1 := by
    simp only [windAngle, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hterm : ∀ i : Fin L,
        Complex.exp ((Complex.arg ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p)) : ℂ) * Complex.I) =
        ((pt (cyc (i.1 + 1)) - p) / (‖pt (cyc (i.1 + 1)) - p‖ : ℂ)) /
        ((pt (cyc i.1) - p) / (‖pt (cyc i.1) - p‖ : ℂ)) := by
      intro i
      set a := pt (cyc i.1) - p
      set b := pt (cyc (i.1 + 1)) - p
      have ha : a ≠ 0 := hne i.1
      have hb : b ≠ 0 := hne (i.1 + 1)
      have hba : b / a ≠ 0 := div_ne_zero hb ha
      have hnorm : (‖b / a‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hba
      have h1 := Complex.norm_mul_exp_arg_mul_I (b / a)
      have h2 : Complex.exp ((Complex.arg (b / a) : ℂ) * Complex.I) = (b / a) / (‖b / a‖ : ℂ) := by
        rw [eq_div_iff hnorm, mul_comm]
        exact h1
      rw [h2, norm_div, Complex.ofReal_div]
      have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
      have hnb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb
      field_simp [ha, hb, hna, hnb]
    simp_rw [hterm]
    let g : ℕ → ℂ := fun n => (pt (cyc n) - p) / (‖pt (cyc n) - p‖ : ℂ)
    have hg_ne : ∀ n, g n ≠ 0 := fun n =>
      div_ne_zero (hne n) (by exact_mod_cast norm_ne_zero_iff.mpr (hne n))
    have hprod : ∏ i : Fin L, g (i.1 + 1) / g i.1 = g L / g 0 := by
      rw [Fin.prod_univ_eq_prod_range (fun k => g (k + 1) / g k)]
      clear hper hne hL hp hterm
      induction L with
      | zero => rw [Finset.prod_range_zero, div_self (hg_ne 0)]
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        field_simp [hg_ne k]
    rw [hprod]
    have hL0 : g L = g 0 := by
      simp only [g]
      have : cyc L = cyc 0 := by simpa using hper 0
      rw [this]
    rw [hL0, div_self (hg_ne 0)]
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨m, hm⟩ := hexp
  refine ⟨m, ?_⟩
  have h1 : (windAngle L cyc p : ℂ) = ((m : ℝ) * (2 * Real.pi) : ℝ) := by
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_right_cancel₀ hi
    rw [hm]
    push_cast
    ring
  exact_mod_cast h1

lemma continuous_mk_half : Continuous (fun t : ℝ => (⟨t, (1 : ℝ) / 2⟩ : ℂ)) :=
  (Complex.continuous_ofReal.add (continuous_const (y := (⟨0, (1 : ℝ) / 2⟩ : ℂ)))).congr fun t => by
    apply Complex.ext <;> simp

lemma windAngle_eq_zero_of_large_norm (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n)
    (F : Finset GridPt) (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1))) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : ℂ, R < ‖p‖ → p ∉ cycSet L cyc ∧ windAngle L cyc p = 0 := by
  let M : ℝ := (Finset.univ.image (fun i : Fin L => ‖pt (cyc i.1)‖)).sup'
    (Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩) id + 2
  have hM_bound : ∀ i : Fin L, ‖pt (cyc i.1)‖ + 1 < M := by
    intro i
    have hle : ‖pt (cyc i.1)‖ ≤ (Finset.univ.image (fun i : Fin L => ‖pt (cyc i.1)‖)).sup'
        (Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩) id :=
      Finset.le_sup' (f := id)
        (Finset.mem_image_of_mem (fun i : Fin L => ‖pt (cyc i.1)‖) (Finset.mem_univ i))
    linarith
  have hM_bound_succ : ∀ i : Fin L, ‖pt (cyc (i.1 + 1))‖ + 1 < M := by
    intro i
    have hmod : cyc (i.1 + 1) = cyc ((i.1 + 1) % L) := by
      by_cases hlt : i.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.1 + 1 = L := by omega
        rw [heq, Nat.mod_self]
        simpa using hper 0
    rw [hmod]
    exact hM_bound ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩
  have hstep1 : ∀ i : Fin L, ‖pt (cyc (i.1 + 1)) - pt (cyc i.1)‖ = 1 := by
    intro i
    have he := hedge i.1
    rcases he with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩
    · have : pt (cyc (i.1 + 1)) - pt (cyc i.1) = 1 := by
        rw [h0]; apply Complex.ext <;> simp [pt]
      rw [this, norm_one]
    · have : pt (cyc (i.1 + 1)) - pt (cyc i.1) = -1 := by
        rw [h0]; apply Complex.ext <;> simp [pt]
      rw [this, norm_neg, norm_one]
    · have : pt (cyc (i.1 + 1)) - pt (cyc i.1) = Complex.I := by
        rw [h0]; apply Complex.ext <;> simp [pt]
      rw [this, Complex.norm_I]
    · have : pt (cyc (i.1 + 1)) - pt (cyc i.1) = -Complex.I := by
        rw [h0]; apply Complex.ext <;> simp [pt]
      rw [this, norm_neg, Complex.norm_I]
  -- Continuity of arg at 1
  have hcont1 : ContinuousAt Complex.arg 1 :=
    Complex.continuousAt_arg (by rw [Complex.mem_slitPlane_iff]; left; norm_num)
  have hpos_eps : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos (by exact_mod_cast hL)
  rw [Metric.continuousAt_iff] at hcont1
  obtain ⟨ε, hε_pos, hε⟩ := hcont1 (Real.pi / (L : ℝ)) hpos_eps
  have hM_pos : 0 < M := by
    have := hM_bound ⟨0, hL⟩
    linarith [norm_nonneg (pt (cyc 0))]
  refine ⟨M + 2 / ε, by positivity, fun p hp => ?_⟩
  have hp_not : p ∉ cycSet L cyc := by
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, a, b, ha, hb, hab, hcomb⟩
    have hnorm : ‖p‖ < M := by
      rw [← hcomb]
      calc ‖a • pt (cyc i.1) + b • pt (cyc (i.1 + 1))‖
          ≤ ‖a • pt (cyc i.1)‖ + ‖b • pt (cyc (i.1 + 1))‖ := norm_add_le _ _
        _ = a * ‖pt (cyc i.1)‖ + b * ‖pt (cyc (i.1 + 1))‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * M + b * M := by
            have h1 := hM_bound i
            have h2 := hM_bound_succ i
            nlinarith
        _ = M := by rw [← add_mul, hab, one_mul]
    have : 0 < 2 / ε := div_pos (by norm_num) hε_pos
    linarith
  refine ⟨hp_not, ?_⟩
  obtain ⟨m, hm⟩ := windAngle_eq_int_mul_two_pi L cyc hL hper hp_not
  have habs : |windAngle L cyc p| < 2 * Real.pi := by
    have h1 : |windAngle L cyc p| ≤
        ∑ i : Fin L, |Complex.arg ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ i : Fin L,
        |Complex.arg ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p))| < Real.pi / (L : ℝ) := by
      intro i
      have hden : 2 / ε < ‖pt (cyc i.1) - p‖ := by
        have htri : ‖p‖ - ‖pt (cyc i.1)‖ ≤ ‖pt (cyc i.1) - p‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le p (pt (cyc i.1))
        have h2 := hM_bound i
        linarith
      have hden_ne : pt (cyc i.1) - p ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hden
        have : 0 < 2 / ε := div_pos (by norm_num) hε_pos
        linarith
      have hdist : dist ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p)) 1 < ε := by
        rw [dist_eq_norm]
        have hsub : (pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p) - 1 =
            (pt (cyc (i.1 + 1)) - pt (cyc i.1)) / (pt (cyc i.1) - p) := by
          field_simp [hden_ne]; ring
        rw [hsub, norm_div, hstep1 i]
        have h2 : 1 / ‖pt (cyc i.1) - p‖ < ε / 2 := by
          rw [div_lt_iff₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε_pos])]
          have h3 : 2 < ε * ‖pt (cyc i.1) - p‖ := by
            rwa [div_lt_iff₀ hε_pos, mul_comm] at hden
          linarith
        linarith
      have hres := hε hdist
      rw [Complex.arg_one, Real.dist_eq, sub_zero] at hres
      exact hres
    have hsum_lt : ∑ i : Fin L, |Complex.arg ((pt (cyc (i.1 + 1)) - p) / (pt (cyc i.1) - p))| <
        ∑ _i : Fin L, (Real.pi / (L : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) (fun i _ => hterm i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [mul_div_cancel₀ _ hL_ne] at hsum_lt
    linarith [Real.pi_pos]
  rw [hm] at habs
  have hm0 : m = 0 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h2 : |m| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  rw [hm, hm0]; simp

lemma windAngle_const_on_connected (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n)
    {S : Set ℂ} (hS : IsConnected S) (hdisj : S ⊆ (cycSet L cyc)ᶜ)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : windAngle L cyc p = windAngle L cyc q := by
  by_contra hne
  have hcont : ContinuousOn (windAngle L cyc) S :=
    fun z hz => (continuousAt_windAngle L cyc (hdisj hz)).continuousWithinAt
  have himg : IsPreconnected (windAngle L cyc '' S) :=
    hS.isPreconnected.image _ hcont
  obtain ⟨mp, hmp⟩ := windAngle_eq_int_mul_two_pi L cyc hL hper (hdisj hp)
  obtain ⟨mq, hmq⟩ := windAngle_eq_int_mul_two_pi L cyc hL hper (hdisj hq)
  have hne_m : mp ≠ mq := by
    intro h; rw [h] at hmp; exact hne (hmp.trans hmq.symm)
  wlog hlt : mp < mq generalizing p q mp mq
  · exact this hq hp (Ne.symm hne) mq hmq mp hmp (Ne.symm hne_m)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_m))
  have hmid_mem : (mp : ℝ) * (2 * Real.pi) + Real.pi ∈
      Set.Icc (windAngle L cyc p) (windAngle L cyc q) := by
    rw [hmp, hmq]
    have hle : (mp : ℝ) + 1 ≤ (mq : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    constructor <;> nlinarith [Real.pi_pos]
  have hmem_img : (mp : ℝ) * (2 * Real.pi) + Real.pi ∈ windAngle L cyc '' S :=
    himg.Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hmid_mem
  obtain ⟨z, hz, hzw⟩ := hmem_img
  obtain ⟨mz, hmz⟩ := windAngle_eq_int_mul_two_pi L cyc hL hper (hdisj hz)
  rw [hmz] at hzw
  have h2m : (2 * mz : ℝ) = (2 * mp + 1 : ℝ) := by
    nlinarith [Real.pi_pos]
  have h2mZ : 2 * mz = 2 * mp + 1 := by exact_mod_cast h2m
  omega

lemma half_im_not_mem_seg_of_ne (F : Finset GridPt) {u : ℤ} {a b : GridPt} {t : ℝ}
    (hstep : bdryEdge F a b)
    (ht : ∀ (v : ℤ), t = (v : ℝ) → ¬ (a = (v, 0) ∧ b = (v, 1)) ∧ ¬ (a = (v, 1) ∧ b = (v, 0))) :
    (⟨t, (1 : ℝ) / 2⟩ : ℂ) ∉ segment ℝ (pt a) (pt b) := by
  rintro ⟨r, s, hr, hs, hrs, heq⟩
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  simp only [pt, Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at him hre
  rcases hstep with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  · have h1 : (a.2 : ℝ) = 1 / 2 := by nlinarith
    have h2 : (2 * a.2 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * a.2 : ℝ) = 1)
    omega
  · have h1 : (a.2 : ℝ) = 1 / 2 := by nlinarith
    have h2 : (2 * a.2 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * a.2 : ℝ) = 1)
    omega
  · dsimp only at him hre
    push_cast at him hre
    have hre' : (a.1 : ℝ) = t := by rw [← add_mul, hrs, one_mul] at hre; exact hre
    have ha2 : a.2 = 0 := by
      have hge : (a.2 : ℝ) ≤ 1 / 2 := by nlinarith
      have hle : 1 / 2 ≤ (a.2 : ℝ) + 1 := by nlinarith
      have hgeZ : a.2 ≤ 0 := by
        by_contra h; push Not at h
        have : (1 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast h
        linarith
      have hleZ : -1 < a.2 := by
        by_contra h; push Not at h
        have : (a.2 : ℝ) ≤ -1 := by exact_mod_cast h
        linarith
      omega
    exact (ht a.1 hre'.symm).1 ⟨Prod.ext rfl ha2, Prod.ext rfl (by omega)⟩
  · dsimp only at him hre
    push_cast at him hre
    have hre' : (a.1 : ℝ) = t := by rw [← add_mul, hrs, one_mul] at hre; exact hre
    have ha2 : a.2 = 1 := by
      have hge : (a.2 : ℝ) - 1 ≤ 1 / 2 := by nlinarith
      have hle : 1 / 2 ≤ (a.2 : ℝ) := by nlinarith
      have hgeZ : a.2 ≤ 1 := by
        by_contra h; push Not at h
        have : (2 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast h
        linarith
      have hleZ : 0 < a.2 := by
        by_contra h; push Not at h
        have : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      omega
    exact (ht a.1 hre'.symm).2 ⟨Prod.ext rfl ha2, Prod.ext rfl (by omega)⟩

lemma arg_jump_up (u : ℤ) :
    Tendsto (fun ε : ℝ =>
      Complex.arg ((pt (u, 1) - ⟨(u : ℝ) + ε, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) + ε, 1 / 2⟩)) -
      Complex.arg ((pt (u, 1) - ⟨(u : ℝ) - ε, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) - ε, 1 / 2⟩)))
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi))) := by
  let f : ℝ → ℂ := fun ε => (⟨-ε, 1 / 2⟩ : ℂ) / (⟨-ε, -(1 / 2)⟩ : ℂ)
  have hf_eq : ∀ ε : ℝ,
      (pt (u, 1) - ⟨(u : ℝ) + ε, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) + ε, 1 / 2⟩) = f ε := by
    intro ε; simp only [f, pt]; congr 1 <;> apply Complex.ext <;> simp <;> ring
  have hfm_eq : ∀ ε : ℝ,
      (pt (u, 1) - ⟨(u : ℝ) - ε, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) - ε, 1 / 2⟩) = f (-ε) := by
    intro ε; simp only [f, pt]; congr 1 <;> apply Complex.ext <;> simp <;> ring
  simp_rw [hf_eq, hfm_eq]
  have hf_neg_im : ∀ ε : ℝ, 0 < ε → (f ε).im < 0 := by
    intro ε hε
    simp only [f, Complex.div_im, Complex.normSq_apply]
    have hden : 0 < (-ε) * (-ε) + -(1 / 2) * -(1 / 2) := by nlinarith [mul_self_nonneg (-ε)]
    have hnum : 1 / 2 * -ε / (-ε * -ε + -(1 / 2) * -(1 / 2)) -
        -ε * -(1 / 2) / (-ε * -ε + -(1 / 2) * -(1 / 2)) =
        (-ε) / (-ε * -ε + -(1 / 2) * -(1 / 2)) := by ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hfm_pos_im : ∀ ε : ℝ, 0 < ε → 0 < (f (-ε)).im := by
    intro ε hε
    simp only [f, Complex.div_im, Complex.normSq_apply]
    have hden : 0 < - -ε * - -ε + -(1 / 2) * -(1 / 2) := by nlinarith [mul_self_nonneg (- -ε)]
    have hnum : 1 / 2 * - -ε / (- -ε * - -ε + -(1 / 2) * -(1 / 2)) -
        - -ε * -(1 / 2) / (- -ε * - -ε + -(1 / 2) * -(1 / 2)) =
        ε / (- -ε * - -ε + -(1 / 2) * -(1 / 2)) := by ring
    rw [hnum]
    exact div_pos hε hden
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Complex.arg (f ε) - Complex.arg (f (-ε)) =
      Complex.arg (-f ε) - Complex.arg (-f (-ε)) - 2 * Real.pi := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := Complex.arg_neg_eq_arg_add_pi_of_im_neg (hf_neg_im ε hε)
    have h2 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hfm_pos_im ε hε)
    linarith
  rw [tendsto_congr' hev]
  have hf_cont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => (⟨-ε, (1 : ℝ) / 2⟩ : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp continuous_neg).continuousAt.add
        (continuousAt_const (y := (⟨0, (1 : ℝ) / 2⟩ : ℂ))) |>.congr
        (Eventually.of_forall fun ε => by apply Complex.ext <;> simp)
    have h2 : ContinuousAt (fun ε : ℝ => (⟨-ε, -((1 : ℝ) / 2)⟩ : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp continuous_neg).continuousAt.add
        (continuousAt_const (y := (⟨0, -((1 : ℝ) / 2)⟩ : ℂ))) |>.congr
        (Eventually.of_forall fun ε => by apply Complex.ext <;> simp)
    have hne0 : (⟨-(0 : ℝ), -((1 : ℝ) / 2)⟩ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; norm_num at this
    exact h1.div h2 hne0
  have hf0 : -f 0 = 1 := by
    simp only [f]
    have hne0 : (⟨-(0 : ℝ), -((1 : ℝ) / 2)⟩ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; norm_num at this
    rw [← neg_div, div_eq_one_iff_eq hne0]
    apply Complex.ext <;> simp
  have harg1 : ContinuousAt Complex.arg 1 :=
    Complex.continuousAt_arg (by rw [Complex.mem_slitPlane_iff]; left; norm_num)
  have ht1 : Tendsto (fun ε : ℝ => Complex.arg (-f ε)) (𝓝[>] 0) (𝓝 0) := by
    have harg_f0 : ContinuousAt Complex.arg (-f 0) := by rw [hf0]; exact harg1
    have hcomp : ContinuousAt (fun ε : ℝ => Complex.arg (-f ε)) 0 :=
      ContinuousAt.comp (g := Complex.arg) (f := fun ε => -f ε) harg_f0 hf_cont.neg
    have hval : Complex.arg (-f 0) = 0 := by rw [hf0, Complex.arg_one]
    have h := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval] at h
  have ht2 : Tendsto (fun ε : ℝ => Complex.arg (-f (-ε))) (𝓝[>] 0) (𝓝 0) := by
    have hf_neg0 : ContinuousAt f (-0) := by simpa using hf_cont
    have hf_neg : ContinuousAt (fun ε : ℝ => -f (-ε)) 0 :=
      (ContinuousAt.comp (g := f) (f := fun ε : ℝ => -ε) hf_neg0 continuous_neg.continuousAt).neg
    have harg_fn0 : ContinuousAt Complex.arg (-f (-0)) := by simpa [hf0] using harg1
    have hcomp : ContinuousAt (fun ε : ℝ => Complex.arg (-f (-ε))) 0 :=
      ContinuousAt.comp (g := Complex.arg) (f := fun ε => -f (-ε)) harg_fn0 hf_neg
    have hval : Complex.arg (-f (-0)) = 0 := by simp [hf0, Complex.arg_one]
    have h := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval] at h
  have ht := (ht1.sub ht2).sub (tendsto_const_nhds (x := 2 * Real.pi))
  simpa using ht

lemma arg_jump_down (u : ℤ) :
    Tendsto (fun ε : ℝ =>
      Complex.arg ((pt (u, 0) - ⟨(u : ℝ) + ε, 1 / 2⟩) / (pt (u, 1) - ⟨(u : ℝ) + ε, 1 / 2⟩)) -
      Complex.arg ((pt (u, 0) - ⟨(u : ℝ) - ε, 1 / 2⟩) / (pt (u, 1) - ⟨(u : ℝ) - ε, 1 / 2⟩)))
      (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  have hup := (arg_jump_up u).neg
  rw [neg_neg] at hup
  refine hup.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hinv : ∀ δ : ℝ, δ ≠ 0 →
      Complex.arg ((pt (u, 0) - ⟨(u : ℝ) + δ, 1 / 2⟩) / (pt (u, 1) - ⟨(u : ℝ) + δ, 1 / 2⟩)) =
      -Complex.arg ((pt (u, 1) - ⟨(u : ℝ) + δ, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) + δ, 1 / 2⟩)) := by
    intro δ hδ
    set z := (pt (u, 1) - ⟨(u : ℝ) + δ, 1 / 2⟩) / (pt (u, 0) - ⟨(u : ℝ) + δ, 1 / 2⟩)
    have hz_eq : z = (⟨-δ, 1 / 2⟩ : ℂ) / (⟨-δ, -(1 / 2)⟩ : ℂ) := by
      simp only [z, pt]; congr 1 <;> apply Complex.ext <;> simp <;> ring
    have hEq : (pt (u, 0) - ⟨(u : ℝ) + δ, 1 / 2⟩) / (pt (u, 1) - ⟨(u : ℝ) + δ, 1 / 2⟩) = z⁻¹ := by
      simp [z]
    rw [hEq, Complex.arg_inv]
    have him : z.im ≠ 0 := by
      rw [hz_eq]
      simp only [Complex.div_im, Complex.normSq_apply]
      have hden : 0 < (-δ) * (-δ) + -(1 / 2) * -(1 / 2) := by nlinarith [mul_self_nonneg (-δ)]
      have hnum : (1 / 2) * (-δ) / ((-δ) * (-δ) + -(1 / 2) * -(1 / 2)) -
          (-δ) * -(1 / 2) / ((-δ) * (-δ) + -(1 / 2) * -(1 / 2)) =
          (-δ) / ((-δ) * (-δ) + -(1 / 2) * -(1 / 2)) := by ring
      rw [hnum]
      exact div_ne_zero (neg_ne_zero.mpr hδ) hden.ne'
    have hne_pi : z.arg ≠ Real.pi := fun h => him (Complex.arg_eq_pi_iff.mp h).2
    simp [hne_pi]
  have h1 := hinv ε hε.ne'
  have h2 := hinv (-ε) (neg_ne_zero.mpr hε.ne')
  have hsub : (u : ℝ) + -ε = (u : ℝ) - ε := by ring
  rw [hsub] at h2
  linarith

def cycJump (u : ℤ) : ℤ :=
  ∑ i : Fin L,
    if cyc i.1 = (u, 0) ∧ cyc (i.1 + 1) = (u, 1) then 1
    else if cyc i.1 = (u, 1) ∧ cyc (i.1 + 1) = (u, 0) then -1
    else 0

lemma windAngle_step_jump (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n)
    (F : Finset GridPt) (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1))) (u : ℤ) :
    windAngle L cyc ⟨(u : ℝ) - 1 / 2, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) + 1 / 2, 1 / 2⟩ =
    (cycJump L cyc u : ℝ) * (2 * Real.pi) := by
  have hleft : ∀ ε : ℝ, 0 < ε → ε < 1 →
      windAngle L cyc ⟨(u : ℝ) - ε, 1 / 2⟩ = windAngle L cyc ⟨(u : ℝ) - 1 / 2, 1 / 2⟩ := by
    intro ε hε0 hε1
    let S : Set ℂ := (fun t : ℝ => (⟨t, 1 / 2⟩ : ℂ)) '' Set.Ioo ((u : ℝ) - 1) (u : ℝ)
    have hS : IsConnected S :=
      (isConnected_Ioo (by linarith)).image _ continuous_mk_half.continuousOn
    have hdisj : S ⊆ (cycSet L cyc)ᶜ := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      refine half_im_not_mem_seg_of_ne F (hedge i.1) (u := u) (fun v hv => ?_) hi
      exfalso
      have hv1 : u - 1 < v := by
        exact_mod_cast (by push_cast; linarith : ((u - 1 : ℤ) : ℝ) < (v : ℝ))
      have hv2 : v < u := by exact_mod_cast (by linarith : (v : ℝ) < (u : ℝ))
      omega
    exact windAngle_const_on_connected L cyc hL hper hS hdisj
      ⟨(u : ℝ) - ε, ⟨by linarith, by linarith⟩, rfl⟩
      ⟨(u : ℝ) - 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hright : ∀ ε : ℝ, 0 < ε → ε < 1 →
      windAngle L cyc ⟨(u : ℝ) + ε, 1 / 2⟩ = windAngle L cyc ⟨(u : ℝ) + 1 / 2, 1 / 2⟩ := by
    intro ε hε0 hε1
    let S : Set ℂ := (fun t : ℝ => (⟨t, 1 / 2⟩ : ℂ)) '' Set.Ioo (u : ℝ) ((u : ℝ) + 1)
    have hS : IsConnected S :=
      (isConnected_Ioo (by linarith)).image _ continuous_mk_half.continuousOn
    have hdisj : S ⊆ (cycSet L cyc)ᶜ := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      refine half_im_not_mem_seg_of_ne F (hedge i.1) (u := u) (fun v hv => ?_) hi
      exfalso
      have hv1 : u < v := by exact_mod_cast (by linarith : (u : ℝ) < (v : ℝ))
      have hv2 : v < u + 1 := by
        exact_mod_cast (by push_cast; linarith : (v : ℝ) < ((u + 1 : ℤ) : ℝ))
      omega
    exact windAngle_const_on_connected L cyc hL hper hS hdisj
      ⟨(u : ℝ) + ε, ⟨by linarith, by linarith⟩, rfl⟩
      ⟨(u : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hlim_const : Tendsto (fun ε : ℝ =>
      windAngle L cyc ⟨(u : ℝ) + ε, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) - ε, 1 / 2⟩)
      (𝓝[>] 0) (𝓝 (windAngle L cyc ⟨(u : ℝ) + 1 / 2, 1 / 2⟩ -
        windAngle L cyc ⟨(u : ℝ) - 1 / 2, 1 / 2⟩)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    rw [hright ε hε.1 hε.2, hleft ε hε.1 hε.2]
  have hlim_sum : Tendsto (fun ε : ℝ =>
      windAngle L cyc ⟨(u : ℝ) + ε, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) - ε, 1 / 2⟩)
      (𝓝[>] 0) (𝓝 (-(cycJump L cyc u : ℝ) * (2 * Real.pi))) := by
    have hrew : ∀ ε : ℝ,
        windAngle L cyc ⟨(u : ℝ) + ε, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) - ε, 1 / 2⟩ =
        ∑ i : Fin L,
          (Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) + ε, 1 / 2⟩) /
            (pt (cyc i.1) - ⟨(u : ℝ) + ε, 1 / 2⟩)) -
           Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) - ε, 1 / 2⟩) /
            (pt (cyc i.1) - ⟨(u : ℝ) - ε, 1 / 2⟩))) := by
      intro ε; simp only [windAngle, Finset.sum_sub_distrib]
    simp_rw [hrew]
    have hsum_val : -(cycJump L cyc u : ℝ) * (2 * Real.pi) =
        ∑ i : Fin L,
          (if cyc i.1 = (u, 0) ∧ cyc (i.1 + 1) = (u, 1) then -(2 * Real.pi)
           else if cyc i.1 = (u, 1) ∧ cyc (i.1 + 1) = (u, 0) then 2 * Real.pi
           else 0) := by
      simp only [cycJump, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> push_cast <;> ring
    rw [hsum_val]
    apply tendsto_finset_sum
    intro i _
    by_cases hup : cyc i.1 = (u, 0) ∧ cyc (i.1 + 1) = (u, 1)
    · rw [if_pos hup, hup.1, hup.2]
      exact arg_jump_up u
    · by_cases hdn : cyc i.1 = (u, 1) ∧ cyc (i.1 + 1) = (u, 0)
      · rw [if_neg hup, if_pos hdn, hdn.1, hdn.2]
        exact arg_jump_down u
      · rw [if_neg hup, if_neg hdn]
        have hnot : (⟨(u : ℝ), 1 / 2⟩ : ℂ) ∉ segment ℝ (pt (cyc i.1)) (pt (cyc (i.1 + 1))) := by
          refine half_im_not_mem_seg_of_ne F (hedge i.1) (u := u) (fun v hv => ?_)
          have huv : v = u := by exact_mod_cast hv.symm
          rw [huv]
          exact ⟨hup, hdn⟩
        have ha : pt (cyc i.1) - ⟨(u : ℝ), 1 / 2⟩ ≠ 0 := by
          intro h0
          exact hnot (by rw [(sub_eq_zero.mp h0).symm]; exact left_mem_segment ℝ _ _)
        have hslit := ratio_mem_slitPlane_of_not_mem_segment hnot
        have hrat : ContinuousAt (fun q : ℂ => (pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q))
            ⟨(u : ℝ), 1 / 2⟩ :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) ha
        have hcont : ContinuousAt
            (fun q : ℂ => Complex.arg ((pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q)))
            ⟨(u : ℝ), 1 / 2⟩ :=
          ContinuousAt.comp (g := Complex.arg)
            (f := fun q : ℂ => (pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q))
            (Complex.continuousAt_arg hslit) hrat
        have hp_plus : ContinuousAt (fun ε : ℝ => (⟨(u : ℝ) + ε, 1 / 2⟩ : ℂ)) 0 :=
          (continuous_mk_half.comp (continuous_const.add continuous_id)).continuousAt
        have hp_minus : ContinuousAt (fun ε : ℝ => (⟨(u : ℝ) - ε, 1 / 2⟩ : ℂ)) 0 :=
          (continuous_mk_half.comp (continuous_const.sub continuous_id)).continuousAt
        have ht1 : Tendsto (fun ε : ℝ =>
            Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) + ε, 1 / 2⟩) /
              (pt (cyc i.1) - ⟨(u : ℝ) + ε, 1 / 2⟩)))
            (𝓝[>] 0) (𝓝 (Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ), 1 / 2⟩) /
              (pt (cyc i.1) - ⟨(u : ℝ), 1 / 2⟩)))) := by
          have hc1 : ContinuousAt (fun ε : ℝ =>
              Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) + ε, 1 / 2⟩) /
                (pt (cyc i.1) - ⟨(u : ℝ) + ε, 1 / 2⟩))) 0 :=
            ContinuousAt.comp
              (g := fun q : ℂ => Complex.arg ((pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q)))
              (f := fun ε : ℝ => (⟨(u : ℝ) + ε, 1 / 2⟩ : ℂ))
              (by simpa using hcont) hp_plus
          simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun ε : ℝ =>
            Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) - ε, 1 / 2⟩) /
              (pt (cyc i.1) - ⟨(u : ℝ) - ε, 1 / 2⟩)))
            (𝓝[>] 0) (𝓝 (Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ), 1 / 2⟩) /
              (pt (cyc i.1) - ⟨(u : ℝ), 1 / 2⟩)))) := by
          have hc2 : ContinuousAt (fun ε : ℝ =>
              Complex.arg ((pt (cyc (i.1 + 1)) - ⟨(u : ℝ) - ε, 1 / 2⟩) /
                (pt (cyc i.1) - ⟨(u : ℝ) - ε, 1 / 2⟩))) 0 :=
            ContinuousAt.comp
              (g := fun q : ℂ => Complex.arg ((pt (cyc (i.1 + 1)) - q) / (pt (cyc i.1) - q)))
              (f := fun ε : ℝ => (⟨(u : ℝ) - ε, 1 / 2⟩ : ℂ))
              (by simpa using hcont) hp_minus
          simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht1.sub ht2
  have heq := tendsto_nhds_unique hlim_const hlim_sum
  linarith

lemma windAngle_at_center_eq (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n)
    (F : Finset GridPt) (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1))) :
    windAngle L cyc ⟨1, 1 / 2⟩ =
    (∑ i : Fin L,
      if (cyc i.1).2 = 0 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 1) ∧ 1 ≤ (cyc i.1).1 then (1 : ℤ)
      else if (cyc i.1).2 = 1 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 0) ∧ 1 ≤ (cyc i.1).1 then -1
      else 0 : ℤ) * (2 * Real.pi) := by
  obtain ⟨R, hRpos, hR⟩ := windAngle_eq_zero_of_large_norm L cyc hL hper F hedge
  let N : ℕ := max (Nat.ceil R + 2)
    ((Finset.univ.image (fun i : Fin L => (cyc i.1).1.natAbs)).sup id + 2)
  have hN_large : R < ‖(⟨(N : ℝ) + 1 / 2, 1 / 2⟩ : ℂ)‖ := by
    have hre : (N : ℝ) + 1 / 2 ≤ ‖(⟨(N : ℝ) + 1 / 2, 1 / 2⟩ : ℂ)‖ := by
      have := Complex.re_le_norm (⟨(N : ℝ) + 1 / 2, 1 / 2⟩ : ℂ)
      simpa using this
    have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hN1 : (Nat.ceil R + 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hWN : windAngle L cyc ⟨(N : ℝ) + 1 / 2, 1 / 2⟩ = 0 := (hR _ hN_large).2
  have hW1 : windAngle L cyc ⟨1, 1 / 2⟩ = windAngle L cyc ⟨1 / 2, 1 / 2⟩ := by
    let S : Set ℂ := (fun t : ℝ => (⟨t, 1 / 2⟩ : ℂ)) '' Set.Ioo (0 : ℝ) 2
    have hS : IsConnected S :=
      (isConnected_Ioo (by norm_num)).image _ continuous_mk_half.continuousOn
    have hdisj : S ⊆ (cycSet L cyc)ᶜ := by
      rintro _ ⟨t, ⟨ht0, ht2⟩, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      refine half_im_not_mem_seg_of_ne F (hedge i.1) (u := 1) (fun v hv => ?_) hi
      have hv1 : v = 1 := by
        have h0 : 0 < v := by exact_mod_cast (by linarith : (0 : ℝ) < (v : ℝ))
        have h2 : v < 2 := by exact_mod_cast (by linarith : (v : ℝ) < (2 : ℝ))
        omega
      subst hv1
      have he := hedge i.1
      constructor
      · rintro ⟨ha, hb⟩
        rw [ha, hb] at he
        rcases he with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ | ⟨h0, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
      · rintro ⟨ha, hb⟩
        rw [ha, hb] at he
        rcases he with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hm, _, _⟩ <;>
          simp only [Prod.mk.injEq] at * <;> omega
    exact windAngle_const_on_connected L cyc hL hper hS hdisj
      ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [hW1]
  -- Telescope from u = 1 to N
  have htel : windAngle L cyc ⟨1 / 2, 1 / 2⟩ - windAngle L cyc ⟨(N : ℝ) + 1 / 2, 1 / 2⟩ =
      ∑ u ∈ Finset.Icc 1 N,
        (windAngle L cyc ⟨(u : ℝ) - 1 / 2, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) + 1 / 2, 1 / 2⟩) := by
    clear hWN hN_large
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      push_cast
      have h1 : (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 := by ring
      rw [h1]; ring
  rw [hWN, sub_zero] at htel
  rw [htel]
  have hstep : ∀ u ∈ Finset.Icc 1 N,
      windAngle L cyc ⟨(u : ℝ) - 1 / 2, 1 / 2⟩ - windAngle L cyc ⟨(u : ℝ) + 1 / 2, 1 / 2⟩ =
      (cycJump L cyc (u : ℤ) : ℝ) * (2 * Real.pi) := fun u _ =>
    windAngle_step_jump L cyc hL hper F hedge (u : ℤ)
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
  congr 1
  norm_cast
  simp only [cycJump]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hbound : (cyc i.1).1.natAbs < N := by
    have hle : (cyc i.1).1.natAbs ≤
        (Finset.univ.image (fun i : Fin L => (cyc i.1).1.natAbs)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hN2 : (Finset.univ.image (fun i : Fin L => (cyc i.1).1.natAbs)).sup id + 2 ≤ N :=
      le_max_right _ _
    omega
  by_cases hup : (cyc i.1).2 = 0 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 1) ∧ 1 ≤ (cyc i.1).1
  · rw [if_pos hup]
    have hmem : (cyc i.1).1.toNat ∈ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (cyc i.1).1.toNat]
    · have hu : (((cyc i.1).1.toNat : ℕ) : ℤ) = (cyc i.1).1 := by omega
      rw [hu]
      have h1 : cyc i.1 = ((cyc i.1).1, 0) := Prod.ext rfl hup.1
      rw [if_pos ⟨h1, hup.2.1⟩]
    · intro u _ hne
      have hneZ : (u : ℤ) ≠ (cyc i.1).1 := by omega
      split_ifs with ha hb
      · exact absurd (congrArg Prod.fst ha.1).symm hneZ
      · exact absurd (congrArg Prod.fst hb.1).symm hneZ
      · rfl
    · intro hbad; exact absurd hmem hbad
  · by_cases hdn : (cyc i.1).2 = 1 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 0) ∧ 1 ≤ (cyc i.1).1
    · rw [if_neg hup, if_pos hdn]
      have hmem : (cyc i.1).1.toNat ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (cyc i.1).1.toNat]
      · have hu : (((cyc i.1).1.toNat : ℕ) : ℤ) = (cyc i.1).1 := by omega
        rw [hu]
        have h1 : cyc i.1 = ((cyc i.1).1, 1) := Prod.ext rfl hdn.1
        have hno : ¬ (cyc i.1 = ((cyc i.1).1, 0) ∧ cyc (i.1 + 1) = ((cyc i.1).1, 1)) := by
          intro h; have := congrArg Prod.snd h.1; omega
        rw [if_neg hno, if_pos ⟨h1, hdn.2.1⟩]
        rfl
      · intro u _ hne
        have hneZ : (u : ℤ) ≠ (cyc i.1).1 := by omega
        split_ifs with ha hb
        · exact absurd (congrArg Prod.fst ha.1).symm hneZ
        · exact absurd (congrArg Prod.fst hb.1).symm hneZ
        · rfl
      · intro hbad; exact absurd hmem hbad
    · rw [if_neg hup, if_neg hdn]
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_Icc] at hu
      have h1 : ¬ (cyc i.1 = ((u : ℤ), 0) ∧ cyc (i.1 + 1) = ((u : ℤ), 1)) := by
        rintro ⟨ha, hb⟩
        exact hup ⟨congrArg Prod.snd ha, by rw [congrArg Prod.fst ha]; exact hb, by
          rw [congrArg Prod.fst ha]; omega⟩
      have h2 : ¬ (cyc i.1 = ((u : ℤ), 1) ∧ cyc (i.1 + 1) = ((u : ℤ), 0)) := by
        rintro ⟨ha, hb⟩
        exact hdn ⟨congrArg Prod.snd ha, by rw [congrArg Prod.fst ha]; exact hb, by
          rw [congrArg Prod.fst ha]; omega⟩
      simp [h1, h2]

/-! ### Parametrizing the cycle as a Jordan curve in ℂ -/

def cycZ (k : ℤ) : GridPt := cyc (k % (L : ℤ)).toNat

lemma cycZ_nat (hper : ∀ n, cyc (n + L) = cyc n) (n : ℕ) : cycZ L cyc (n : ℤ) = cyc n := by
  simp only [cycZ]
  have hmod : ((n : ℤ) % (L : ℤ)).toNat = n % L := by omega
  rw [hmod]
  have hdiv : n % L + L * (n / L) = n := by rw [add_comm]; exact Nat.div_add_mod n L
  have hmul : ∀ m : ℕ, cyc (n % L + L * m) = cyc (n % L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  conv_rhs => rw [← hdiv]
  rw [hmul]

lemma cycZ_add_L (k : ℤ) : cycZ L cyc (k + L) = cycZ L cyc k := by
  simp only [cycZ, Int.add_emod_right]

lemma cycZ_edge (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n) (F : Finset GridPt)
    (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1))) (k : ℤ) :
    bdryEdge F (cycZ L cyc k) (cycZ L cyc (k + 1)) := by
  simp only [cycZ]
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have h0 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hLpos.ne'
  have h1 : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hLpos
  have hmod_step : (k + 1) % (L : ℤ) = (k % (L : ℤ) + 1) % (L : ℤ) := by
    rw [Int.add_emod, Int.add_emod (k % (L : ℤ)) 1 (L : ℤ), Int.emod_emod]
  by_cases hlast : k % (L : ℤ) + 1 = (L : ℤ)
  · have hm1 : (k + 1) % (L : ℤ) = 0 := by rw [hmod_step, hlast, Int.emod_self]
    rw [hm1]
    have heq : (k % (L : ℤ)).toNat + 1 = L := by omega
    have h0' : cyc 0 = cyc ((k % (L : ℤ)).toNat + 1) := by
      rw [heq]; exact (show cyc L = cyc 0 by simpa using hper 0).symm
    rw [Int.toNat_zero, h0']
    exact hedge _
  · have hm1 : (k + 1) % (L : ℤ) = k % (L : ℤ) + 1 := by
      rw [hmod_step, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1]
    have heq : (k % (L : ℤ) + 1).toNat = (k % (L : ℤ)).toNat + 1 := by omega
    rw [heq]
    exact hedge _

noncomputable def polyPath (t : ℝ) : ℂ :=
  let k := ⌊t⌋
  let r := t - (k : ℝ)
  ((1 - r) : ℝ) • pt (cycZ L cyc k) + r • pt (cycZ L cyc (k + 1))

lemma polyPath_periodic : Function.Periodic (polyPath L cyc) (L : ℝ) := by
  intro t
  simp only [polyPath]
  have hfl : ⌊t + (L : ℝ)⌋ = ⌊t⌋ + (L : ℤ) := by
    simpa using Int.floor_add_intCast t (L : ℤ)
  rw [hfl]
  have hr : t + (L : ℝ) - ((⌊t⌋ + (L : ℤ) : ℤ) : ℝ) = t - (⌊t⌋ : ℝ) := by
    push_cast; ring
  rw [hr, cycZ_add_L, add_right_comm, cycZ_add_L]

lemma continuous_polyPath : Continuous (polyPath L cyc) := by
  rw [continuous_iff_continuousAt]
  intro t
  let k := ⌊t⌋
  have hfl_ge : (k : ℝ) ≤ t := Int.floor_le t
  have hfl_lt : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  by_cases ht_eq : t = (k : ℝ)
  · rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
    refine ContinuousWithinAt.union ?_ ?_
    · have hcontL : ContinuousWithinAt
          (fun s : ℝ => ((1 - (s - ((k - 1 : ℤ) : ℝ))) : ℝ) • pt (cycZ L cyc (k - 1)) +
            (s - ((k - 1 : ℤ) : ℝ)) • pt (cycZ L cyc k)) (Set.Iic t) t :=
        (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
          ((continuous_id.sub continuous_const).smul continuous_const)).continuousWithinAt
      refine hcontL.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE (by linarith : (k : ℝ) - 1 < t)] with s hs
        by_cases hst : s = t
        · rw [hst]
          dsimp only [polyPath]
          rw [show ⌊t⌋ = k from rfl, ht_eq]
          push_cast; simp
        · have hlt : s < (k : ℝ) := lt_of_le_of_ne (ht_eq ▸ hs.2) (by rwa [← ht_eq])
          have hfls : ⌊s⌋ = k - 1 := by
            rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hs.1], by linarith⟩
          simp only [polyPath, hfls, sub_add_cancel]
      · dsimp only [polyPath]
        rw [show ⌊t⌋ = k from rfl, ht_eq]
        push_cast; simp
    · have hcontR : ContinuousWithinAt
          (fun s : ℝ => ((1 - (s - (k : ℝ))) : ℝ) • pt (cycZ L cyc k) +
            (s - (k : ℝ)) • pt (cycZ L cyc (k + 1))) (Set.Ici t) t :=
        (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
          ((continuous_id.sub continuous_const).smul continuous_const)).continuousWithinAt
      refine hcontR.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (by linarith : t < (k : ℝ) + 1)] with s hs
        have hfls : ⌊s⌋ = k := by
          rw [Int.floor_eq_iff]; exact ⟨by linarith [hs.1, ht_eq], hs.2⟩
        simp only [polyPath, hfls]
      · rfl
  · -- Strictly inside (k, k + 1)
    have hgt : (k : ℝ) < t := lt_of_le_of_ne hfl_ge (Ne.symm ht_eq)
    have hcont : ContinuousAt
        (fun s : ℝ => ((1 - (s - (k : ℝ))) : ℝ) • pt (cycZ L cyc k) +
          (s - (k : ℝ)) • pt (cycZ L cyc (k + 1))) t :=
      (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
        ((continuous_id.sub continuous_const).smul continuous_const)).continuousAt
    refine hcont.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hfl_lt] with s hs
    have hfls : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    simp only [polyPath, hfls]

lemma polyPath_inj_Ico (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n) (F : Finset GridPt)
    (hinj : ∀ i j : Fin L, cyc i.1 = cyc j.1 → i = j)
    (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1)))
    {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (L : ℝ))
    (ht : t ∈ Set.Ico (0 : ℝ) (L : ℝ)) (heq : polyPath L cyc s = polyPath L cyc t) : s = t := by
  set ks := ⌊s⌋
  set kt := ⌊t⌋
  set rs := s - (ks : ℝ)
  set rt := t - (kt : ℝ)
  have hrs0 : 0 ≤ rs := sub_nonneg.mpr (Int.floor_le s)
  have hrs1 : rs < 1 := by linarith [Int.lt_floor_add_one s]
  have hrt0 : 0 ≤ rt := sub_nonneg.mpr (Int.floor_le t)
  have hrt1 : rt < 1 := by linarith [Int.lt_floor_add_one t]
  have hks0 : 0 ≤ ks := Int.floor_nonneg.mpr hs.1
  have hksL : ks < (L : ℤ) := Int.floor_lt.mpr hs.2
  have hkt0 : 0 ≤ kt := Int.floor_nonneg.mpr ht.1
  have hktL : kt < (L : ℤ) := Int.floor_lt.mpr ht.2
  have hcyc_eq : ∀ k₁ k₂ : ℤ, 0 ≤ k₁ → k₁ < L → 0 ≤ k₂ → k₂ < L →
      cycZ L cyc k₁ = cycZ L cyc k₂ → k₁ = k₂ := by
    intro k₁ k₂ h1a h1b h2a h2b h
    simp only [cycZ] at h
    have hm1 : (k₁ % (L : ℤ)).toNat = k₁.toNat := by
      rw [Int.emod_eq_of_lt h1a h1b]
    have hm2 : (k₂ % (L : ℤ)).toNat = k₂.toNat := by
      rw [Int.emod_eq_of_lt h2a h2b]
    rw [hm1, hm2] at h
    have hfin := hinj ⟨k₁.toNat, by omega⟩ ⟨k₂.toNat, by omega⟩ h
    have hnat : k₁.toNat = k₂.toNat := congrArg Fin.val hfin
    omega
  -- Helper: if polyPath s is an integer point, then rs = 0
  have hint_iff : ∀ (a b : GridPt) (r : ℝ), bdryEdge F a b → 0 ≤ r → r < 1 →
      (∃ m n : ℤ, ((1 - r) : ℝ) • pt a + r • pt b = pt (m, n)) → r = 0 := by
    intro a b r hab hr0 hr1 ⟨m, n, hmn⟩
    have hre := congrArg Complex.re hmn
    have him := congrArg Complex.im hmn
    simp only [pt, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    rcases hab with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
    · have : (a.1 : ℝ) + r = (m : ℝ) := by push_cast at hre; linarith
      have : r = ((m - a.1 : ℤ) : ℝ) := by push_cast; linarith
      have h0 : m - a.1 = 0 := by
        have h1 : (0 : ℝ) ≤ ((m - a.1 : ℤ) : ℝ) := by linarith
        have h2 : ((m - a.1 : ℤ) : ℝ) < 1 := by linarith
        have h1Z : 0 ≤ m - a.1 := by exact_mod_cast h1
        have h2Z : m - a.1 < 1 := by exact_mod_cast h2
        omega
      rw [this, h0]; simp
    · have : (a.1 : ℝ) - r = (m : ℝ) := by push_cast at hre; linarith
      have : r = ((a.1 - m : ℤ) : ℝ) := by push_cast; linarith
      have h0 : a.1 - m = 0 := by
        have h1 : (0 : ℝ) ≤ ((a.1 - m : ℤ) : ℝ) := by linarith
        have h2 : ((a.1 - m : ℤ) : ℝ) < 1 := by linarith
        have h1Z : 0 ≤ a.1 - m := by exact_mod_cast h1
        have h2Z : a.1 - m < 1 := by exact_mod_cast h2
        omega
      rw [this, h0]; simp
    · have : (a.2 : ℝ) + r = (n : ℝ) := by push_cast at him; linarith
      have : r = ((n - a.2 : ℤ) : ℝ) := by push_cast; linarith
      have h0 : n - a.2 = 0 := by
        have h1 : (0 : ℝ) ≤ ((n - a.2 : ℤ) : ℝ) := by linarith
        have h2 : ((n - a.2 : ℤ) : ℝ) < 1 := by linarith
        have h1Z : 0 ≤ n - a.2 := by exact_mod_cast h1
        have h2Z : n - a.2 < 1 := by exact_mod_cast h2
        omega
      rw [this, h0]; simp
    · have : (a.2 : ℝ) - r = (n : ℝ) := by push_cast at him; linarith
      have : r = ((a.2 - n : ℤ) : ℝ) := by push_cast; linarith
      have h0 : a.2 - n = 0 := by
        have h1 : (0 : ℝ) ≤ ((a.2 - n : ℤ) : ℝ) := by linarith
        have h2 : ((a.2 - n : ℤ) : ℝ) < 1 := by linarith
        have h1Z : 0 ≤ a.2 - n := by exact_mod_cast h1
        have h2Z : a.2 - n < 1 := by exact_mod_cast h2
        omega
      rw [this, h0]; simp
  by_cases hrs_zero : rs = 0
  · have hps : polyPath L cyc s = pt (cycZ L cyc ks) := by
      simp [polyPath, ks, rs, hrs_zero]
    have hrt_zero : rt = 0 :=
      hint_iff _ _ rt (cycZ_edge L cyc hL hper F hedge kt) hrt0 hrt1
        ⟨(cycZ L cyc ks).1, (cycZ L cyc ks).2, heq.symm.trans hps⟩
    have hpt : polyPath L cyc t = pt (cycZ L cyc kt) := by
      simp [polyPath, kt, rt, hrt_zero]
    have hpt_eq : pt (cycZ L cyc ks) = pt (cycZ L cyc kt) := hps.symm.trans (heq.trans hpt)
    have hgp_eq : cycZ L cyc ks = cycZ L cyc kt := by
      apply Prod.ext
      · have h1 := congrArg Complex.re hpt_eq
        simp only [pt] at h1
        exact_mod_cast h1
      · have h2 := congrArg Complex.im hpt_eq
        simp only [pt] at h2
        exact_mod_cast h2
    have hk_eq := hcyc_eq ks kt hks0 hksL hkt0 hktL hgp_eq
    have hk_eqR : (ks : ℝ) = (kt : ℝ) := by exact_mod_cast hk_eq
    linarith
  · have hrs_pos : 0 < rs := lt_of_le_of_ne hrs0 (Ne.symm hrs_zero)
    have hrt_pos : 0 < rt := by
      by_contra h
      have hrt0' : rt = 0 := le_antisymm (not_lt.mp h) hrt0
      have hpt : polyPath L cyc t = pt (cycZ L cyc kt) := by
        simp [polyPath, kt, rt, hrt0']
      have := hint_iff _ _ rs (cycZ_edge L cyc hL hper F hedge ks) hrs0 hrs1
        ⟨(cycZ L cyc kt).1, (cycZ L cyc kt).2, heq.trans hpt⟩
      exact hrs_zero this
    have hes := cycZ_edge L cyc hL hper F hedge ks
    have het := cycZ_edge L cyc hL hper F hedge kt
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [polyPath, pt, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    change (1 - rs) * ((cycZ L cyc ks).1 : ℝ) + rs * ((cycZ L cyc (ks + 1)).1 : ℝ) =
      (1 - rt) * ((cycZ L cyc kt).1 : ℝ) + rt * ((cycZ L cyc (kt + 1)).1 : ℝ) at hre
    change (1 - rs) * ((cycZ L cyc ks).2 : ℝ) + rs * ((cycZ L cyc (ks + 1)).2 : ℝ) =
      (1 - rt) * ((cycZ L cyc kt).2 : ℝ) + rt * ((cycZ L cyc (kt + 1)).2 : ℝ) at him
    have hno_int : ∀ (a b : ℤ) (r : ℝ), 0 < r → r < 1 → (a : ℝ) + r ≠ (b : ℝ) := by
      intro a b r hr0 hr1 h
      have h1 : a < b := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ))
      have h2 : b < a + 1 := by exact_mod_cast (by push_cast; linarith : (b : ℝ) < ((a + 1 : ℤ) : ℝ))
      omega
    have hno_int' : ∀ (a b : ℤ) (r : ℝ), 0 < r → r < 1 → (a : ℝ) - r ≠ (b : ℝ) := by
      intro a b r hr0 hr1 h
      have h1 : a - 1 < b := by exact_mod_cast (by push_cast; linarith : ((a - 1 : ℤ) : ℝ) < (b : ℝ))
      have h2 : b < a := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ))
      omega
    have heq_floor : ∀ (a b : ℤ) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 →
        (a : ℝ) + r₁ = (b : ℝ) + r₂ → a = b ∧ r₁ = r₂ := by
      intro a b r₁ r₂ h1a h1b h2a h2b h
      have h1 : a - 1 < b := by exact_mod_cast (by push_cast; linarith : ((a - 1 : ℤ) : ℝ) < (b : ℝ))
      have h2 : b < a + 1 := by exact_mod_cast (by push_cast; linarith : (b : ℝ) < ((a + 1 : ℤ) : ℝ))
      have hab : a = b := by omega
      exact ⟨hab, by subst hab; linarith⟩
    have hsame_edge : cycZ L cyc ks = cycZ L cyc kt ∧ rs = rt := by
      rcases hes with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hsm, hs2, hs3⟩ | ⟨hs1, hsm, hs2, hs3⟩
      · -- s is Right
        rw [hs1] at hre him
        push_cast at hre him
        rcases het with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩
        · rw [ht1] at hre him; push_cast at hre him
          have hy : (cycZ L cyc ks).2 = (cycZ L cyc kt).2 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).2 : ℝ) = ((cycZ L cyc kt).2 : ℝ))
          have ⟨hx, hr⟩ := heq_floor (cycZ L cyc ks).1 (cycZ L cyc kt).1 rs rt hrs_pos hrs1 hrt_pos hrt1 (by linarith)
          exact ⟨Prod.ext hx hy, hr⟩
        · rw [ht1] at hre him; push_cast at hre him
          exfalso
          have hy : (cycZ L cyc ks).2 = (cycZ L cyc kt).2 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).2 : ℝ) = ((cycZ L cyc kt).2 : ℝ))
          have ⟨hx, _⟩ := heq_floor (cycZ L cyc ks).1 ((cycZ L cyc kt).1 - 1) rs (1 - rt) hrs_pos hrs1 (by linarith) (by linarith) (by push_cast; linarith)
          have hrev : cycZ L cyc (kt + 1) = cycZ L cyc ks := by rw [ht1]; exact Prod.ext hx.symm hy.symm
          have hrev2 : cycZ L cyc (ks + 1) = cycZ L cyc kt := by rw [hs1]; exact Prod.ext (by omega) hy
          exact bdryEdge_no_reverse F (cycZ_edge L cyc hL hper F hedge ks) (by rw [hrev2, ← hrev]; exact cycZ_edge L cyc hL hper F hedge kt)
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int (cycZ L cyc ks).1 (cycZ L cyc kt).1 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int (cycZ L cyc ks).1 (cycZ L cyc kt).1 rs hrs_pos hrs1)
      · -- s is Left
        rw [hs1] at hre him; push_cast at hre him
        rcases het with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩
        · rw [ht1] at hre him; push_cast at hre him
          exfalso
          have hy : (cycZ L cyc ks).2 = (cycZ L cyc kt).2 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).2 : ℝ) = ((cycZ L cyc kt).2 : ℝ))
          have ⟨hx, _⟩ := heq_floor ((cycZ L cyc ks).1 - 1) (cycZ L cyc kt).1 (1 - rs) rt (by linarith) (by linarith) hrt_pos hrt1 (by push_cast; linarith)
          have hrev : cycZ L cyc (ks + 1) = cycZ L cyc kt := by rw [hs1]; exact Prod.ext hx hy
          have hrev2 : cycZ L cyc (kt + 1) = cycZ L cyc ks := by rw [ht1]; exact Prod.ext (by omega) hy.symm
          exact bdryEdge_no_reverse F (cycZ_edge L cyc hL hper F hedge ks) (by rw [hrev, ← hrev2]; exact cycZ_edge L cyc hL hper F hedge kt)
        · rw [ht1] at hre him; push_cast at hre him
          have hy : (cycZ L cyc ks).2 = (cycZ L cyc kt).2 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).2 : ℝ) = ((cycZ L cyc kt).2 : ℝ))
          have ⟨hx, hr⟩ := heq_floor ((cycZ L cyc ks).1 - 1) ((cycZ L cyc kt).1 - 1) (1 - rs) (1 - rt) (by linarith) (by linarith) (by linarith) (by linarith) (by push_cast; linarith)
          exact ⟨Prod.ext (by omega) hy, by linarith⟩
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int' (cycZ L cyc ks).1 (cycZ L cyc kt).1 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int' (cycZ L cyc ks).1 (cycZ L cyc kt).1 rs hrs_pos hrs1)
      · -- s is Up
        rw [hs1] at hre him; push_cast at hre him
        rcases het with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int (cycZ L cyc ks).2 (cycZ L cyc kt).2 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int (cycZ L cyc ks).2 (cycZ L cyc kt).2 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          have hx : (cycZ L cyc ks).1 = (cycZ L cyc kt).1 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).1 : ℝ) = ((cycZ L cyc kt).1 : ℝ))
          have ⟨hy, hr⟩ := heq_floor (cycZ L cyc ks).2 (cycZ L cyc kt).2 rs rt hrs_pos hrs1 hrt_pos hrt1 (by linarith)
          exact ⟨Prod.ext hx hy, hr⟩
        · rw [ht1] at hre him; push_cast at hre him
          exfalso
          have hx : (cycZ L cyc ks).1 = (cycZ L cyc kt).1 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).1 : ℝ) = ((cycZ L cyc kt).1 : ℝ))
          have ⟨hy, _⟩ := heq_floor (cycZ L cyc ks).2 ((cycZ L cyc kt).2 - 1) rs (1 - rt) hrs_pos hrs1 (by linarith) (by linarith) (by push_cast; linarith)
          have hrev : cycZ L cyc (kt + 1) = cycZ L cyc ks := by rw [ht1]; exact Prod.ext hx.symm hy.symm
          have hrev2 : cycZ L cyc (ks + 1) = cycZ L cyc kt := by rw [hs1]; exact Prod.ext hx (by omega)
          exact bdryEdge_no_reverse F (cycZ_edge L cyc hL hper F hedge ks) (by rw [hrev2, ← hrev]; exact cycZ_edge L cyc hL hper F hedge kt)
      · -- s is Down
        rw [hs1] at hre him; push_cast at hre him
        rcases het with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩ | ⟨ht1, htm, ht2, ht3⟩
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int' (cycZ L cyc ks).2 (cycZ L cyc kt).2 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          exact absurd (by linarith) (hno_int' (cycZ L cyc ks).2 (cycZ L cyc kt).2 rs hrs_pos hrs1)
        · rw [ht1] at hre him; push_cast at hre him
          exfalso
          have hx : (cycZ L cyc ks).1 = (cycZ L cyc kt).1 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).1 : ℝ) = ((cycZ L cyc kt).1 : ℝ))
          have ⟨hy, _⟩ := heq_floor ((cycZ L cyc ks).2 - 1) (cycZ L cyc kt).2 (1 - rs) rt (by linarith) (by linarith) hrt_pos hrt1 (by push_cast; linarith)
          have hrev : cycZ L cyc (ks + 1) = cycZ L cyc kt := by rw [hs1]; exact Prod.ext hx hy
          have hrev2 : cycZ L cyc (kt + 1) = cycZ L cyc ks := by rw [ht1]; exact Prod.ext hx.symm (by omega)
          exact bdryEdge_no_reverse F (cycZ_edge L cyc hL hper F hedge ks) (by rw [hrev, ← hrev2]; exact cycZ_edge L cyc hL hper F hedge kt)
        · rw [ht1] at hre him; push_cast at hre him
          have hx : (cycZ L cyc ks).1 = (cycZ L cyc kt).1 := by exact_mod_cast (by linarith : ((cycZ L cyc ks).1 : ℝ) = ((cycZ L cyc kt).1 : ℝ))
          have ⟨hy, hr⟩ := heq_floor ((cycZ L cyc ks).2 - 1) ((cycZ L cyc kt).2 - 1) (1 - rs) (1 - rt) (by linarith) (by linarith) (by linarith) (by linarith) (by push_cast; linarith)
          exact ⟨Prod.ext hx (by omega), by linarith⟩
    have hk_eq := hcyc_eq ks kt hks0 hksL hkt0 hktL hsame_edge.1
    have hk_eqR : (ks : ℝ) = (kt : ℝ) := by exact_mod_cast hk_eq
    linarith [hsame_edge.2]

lemma range_polyPath_eq_cycSet (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n) :
    Set.range (polyPath L cyc) = cycSet L cyc := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    simp only [cycSet, Set.mem_iUnion]
    set k := ⌊t⌋
    set r := t - (k : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le t)
    have hr1 : r ≤ 1 := by linarith [Int.lt_floor_add_one t]
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    let i : Fin L := ⟨(k % (L : ℤ)).toNat, by
      have h0 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hLpos.ne'
      have h1 : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hLpos
      omega⟩
    refine ⟨i, 1 - r, r, by linarith, hr0, by ring, ?_⟩
    simp only [polyPath, cycZ]
    congr 2
    have h0 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hLpos.ne'
    have h1 : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hLpos
    have hmod_step : (k + 1) % (L : ℤ) = (k % (L : ℤ) + 1) % (L : ℤ) := by
      rw [Int.add_emod, Int.add_emod (k % (L : ℤ)) 1 (L : ℤ), Int.emod_emod]
    by_cases hlast : k % (L : ℤ) + 1 = (L : ℤ)
    · have hm1 : (k + 1) % (L : ℤ) = 0 := by rw [hmod_step, hlast, Int.emod_self]
      have heq : (k % (L : ℤ)).toNat + 1 = L := by omega
      rw [hm1]; simp only [Int.toNat_zero, i, heq]
      exact congrArg pt (show cyc L = cyc 0 by simpa using hper 0)
    · have hm1 : (k + 1) % (L : ℤ) = k % (L : ℤ) + 1 := by
        rw [hmod_step, Int.emod_eq_of_lt (by omega) (by omega)]
      have heq : (k % (L : ℤ) + 1).toNat = (k % (L : ℤ)).toNat + 1 := by omega
      rw [hm1, heq]
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨i, a, b, ha, hb, hab, rfl⟩
    by_cases hb1 : b = 1
    · refine ⟨((i.1 + 1 : ℕ) : ℝ), ?_⟩
      have ha0 : a = 0 := by linarith
      simp only [polyPath, Int.floor_natCast, ha0, hb1, zero_smul, zero_add, one_smul]
      rw [cycZ_nat L cyc hper (i.1 + 1)]
      push_cast; simp
    · have hb_lt : b < 1 := lt_of_le_of_ne (by linarith) hb1
      refine ⟨(i.1 : ℝ) + b, ?_⟩
      have hfl : ⌊(i.1 : ℝ) + b⌋ = (i.1 : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      simp only [polyPath, hfl]
      have hsub : (i.1 : ℝ) + b - ((i.1 : ℤ) : ℝ) = b := by push_cast; ring
      have ha_eq : 1 - b = a := by linarith
      rw [hsub, ha_eq, cycZ_nat L cyc hper i.1]
      have hsucc : ((i.1 : ℤ) + 1) = ((i.1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsucc, cycZ_nat L cyc hper (i.1 + 1)]

lemma exists_circle_param (hL : 0 < L) (hper : ∀ n, cyc (n + L) = cyc n) (F : Finset GridPt)
    (hinj : ∀ i j : Fin L, cyc i.1 = cyc j.1 → i = j)
    (hedge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1))) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = cycSet L cyc := by
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let liftF : AddCircle (L : ℝ) → ℂ := (polyPath_periodic L cyc).lift
  have hcont_lift : Continuous liftF :=
    continuous_coinduced_dom.mpr (continuous_polyPath L cyc)
  have hinj_lift : Function.Injective liftF := by
    intro a b hab
    haveI : Fact ((0 : ℝ) < (L : ℝ)) := ⟨hLpos⟩
    let eqv := AddCircle.equivIco (L : ℝ) 0
    have ha := eqv.symm_apply_apply a
    have hb := eqv.symm_apply_apply b
    rw [← ha, ← hb] at hab ⊢
    set sa := (eqv a).1
    set sb := (eqv b).1
    have hsa : sa ∈ Set.Ico (0 : ℝ) (L : ℝ) := by simpa using (eqv a).2
    have hsb : sb ∈ Set.Ico (0 : ℝ) (L : ℝ) := by simpa using (eqv b).2
    have hval : polyPath L cyc sa = polyPath L cyc sb := hab
    have heq := polyPath_inj_Ico L cyc hL hper F hinj hedge hsa hsb hval
    have hsub : eqv a = eqv b := Subtype.ext heq
    rw [hsub]
  let hcirc := (AddCircle.homeomorphCircle hLne).symm
  refine ⟨liftF ∘ hcirc, hcont_lift.comp hcirc.continuous, hinj_lift.comp hcirc.injective, ?_⟩
  rw [Set.range_comp, hcirc.surjective.range_eq, Set.image_univ]
  ext z
  rw [← range_polyPath_eq_cycSet L cyc hL hper]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : AddCircle (L : ℝ)), rfl⟩

end CycleWinding

/-! ### Stereographic projection from S2 \ {y} to ℂ -/

noncomputable def euclid2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun := by
    have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
    exact (Complex.continuous_ofReal.comp h0 |>.add
      ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr fun p => by
      apply Complex.ext <;> simp
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im

lemma exists_clopen_sep {U : Set S2} (hU : IsOpen U) {x y : S2}
    (hx : x ∉ U) (hy : y ∉ U)
    (hne : connectedComponentIn Uᶜ x ≠ connectedComponentIn Uᶜ y) :
    ∃ A B : Set S2, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ A ∪ B = Uᶜ ∧ x ∈ A ∧ y ∈ B := by
  have hK_closed : IsClosed (Uᶜ : Set S2) := hU.isClosed_compl
  have hK_compact : IsCompact (Uᶜ : Set S2) := hK_closed.isCompact
  haveI : CompactSpace (Uᶜ : Set S2) := isCompact_iff_compactSpace.mp hK_compact
  let x' : (Uᶜ : Set S2) := ⟨x, hx⟩
  let y' : (Uᶜ : Set S2) := ⟨y, hy⟩
  have hne' : connectedComponent x' ≠ connectedComponent y' := by
    intro heq
    apply hne
    have h1 : connectedComponentIn Uᶜ x = Subtype.val '' connectedComponent x' :=
      connectedComponentIn_eq_image hx
    have h2 : connectedComponentIn Uᶜ y = Subtype.val '' connectedComponent y' :=
      connectedComponentIn_eq_image hy
    rw [h1, h2, heq]
  have hynot : y' ∉ connectedComponent x' := fun h =>
    hne' (connectedComponent_eq h)
  rw [connectedComponent_eq_iInter_isClopen x', Set.mem_iInter] at hynot
  push Not at hynot
  obtain ⟨⟨S, hS_clopen, hxS⟩, hyS⟩ := hynot
  refine ⟨Subtype.val '' S, Subtype.val '' Sᶜ,
    hK_closed.isClosedEmbedding_subtypeVal.isClosedMap S hS_clopen.isClosed,
    hK_closed.isClosedEmbedding_subtypeVal.isClosedMap Sᶜ hS_clopen.isOpen.isClosed_compl,
    ?_, ?_, ⟨x', hxS, rfl⟩, ⟨y', hyS, rfl⟩⟩
  · rw [Set.disjoint_iff]
    rintro p ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have : a = b := Subtype.ext hab.symm
    exact hb (this ▸ ha)
  · rw [← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]

lemma exists_pos_dist_of_compact_closed {A B : Set ℂ} (hA : IsCompact A) (hB : IsClosed B)
    (hdisj : Disjoint A B) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ < ‖a - b‖ := by
  classical
  have hcov : ∀ a ∈ A, ∃ r : ℝ, 0 < r ∧ Metric.ball a (2 * r) ⊆ Bᶜ := by
    intro a ha
    have haB : a ∈ Bᶜ := Set.disjoint_left.mp hdisj ha
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl a haB
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    have h2 : 2 * (ρ / 2) = ρ := by ring
    rw [h2]; exact hball
  choose r hr_pos hr_sub using hcov
  let r' : ℂ → ℝ := fun a => if h : a ∈ A then r a h else 1
  have hr'_pos : ∀ a ∈ A, 0 < r' a := fun a ha => by simp [r', ha, hr_pos a ha]
  obtain ⟨t_set, htA_set, ht_fin, htcov_set⟩ :=
    hA.elim_finite_subcover_image (c := fun a => Metric.ball a (r' a))
      (fun _ _ => Metric.isOpen_ball)
      (fun a ha => Set.mem_biUnion ha (Metric.mem_ball_self (hr'_pos a ha)))
  let t : Finset ℂ := ht_fin.toFinset
  have htA : ∀ a ∈ t, a ∈ A := fun a ha => htA_set (ht_fin.mem_toFinset.mp ha)
  have htcov : A ⊆ ⋃ a ∈ t, Metric.ball a (r' a) := fun x hx => by
    obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (htcov_set hx)
    exact Set.mem_iUnion₂.mpr ⟨a, ht_fin.mem_toFinset.mpr hat, hxa⟩
  by_cases ht_empty : t = ∅
  · refine ⟨1, zero_lt_one, fun a ha => ?_⟩
    have := htcov ha
    simp [ht_empty] at this
  · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht_empty
    let δ : ℝ := (t.image r').min' (Finset.image_nonempty.mpr hne) / 2
    have hδ_pos : 0 < δ := by
      apply half_pos
      rw [Finset.lt_min'_iff]
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, hat, rfl⟩ := hy
      exact hr'_pos a (htA a hat)
    refine ⟨δ, hδ_pos, fun a ha b hb => ?_⟩
    obtain ⟨c, hct, hac⟩ := Set.mem_iUnion₂.mp (htcov ha)
    have hcA : c ∈ A := htA c hct
    rw [Metric.mem_ball, dist_eq_norm] at hac
    have hrc : r' c = r c hcA := by simp [r', hcA]
    rw [hrc] at hac
    have hbc : 2 * r c hcA ≤ ‖b - c‖ := by
      by_contra hlt
      push Not at hlt
      have hmem : b ∈ Metric.ball c (2 * r c hcA) := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hlt
      exact hr_sub c hcA hmem hb
    have hδ_le : 2 * δ ≤ r c hcA := by
      have h1 : (t.image r').min' (Finset.image_nonempty.mpr hne) ≤ r' c :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hct)
      rw [hrc] at h1
      dsimp only [δ]
      linarith
    have htri : ‖b - c‖ ≤ ‖a - b‖ + ‖a - c‖ := by
      have : b - c = -(a - b) + (a - c) := by abel
      rw [this]
      calc ‖-(a - b) + (a - c)‖ ≤ ‖-(a - b)‖ + ‖a - c‖ := norm_add_le _ _
        _ = ‖a - b‖ + ‖a - c‖ := by rw [norm_neg]
    linarith

lemma main_open (U : Set S2) (hU : IsOpen U) (x y : S2) (hx : x ∉ U) (hy : y ∉ U)
    (hne : connectedComponentIn Uᶜ x ≠ connectedComponentIn Uᶜ y) :
    ∃ C : Set S2, IsJordanCurve C ∧ C ⊆ U ∧ Separates C x y := by
  classical
  obtain ⟨A, B, hA_cl, hB_cl, hAB_disj, hAB_union, hxA, hyB⟩ :=
    exists_clopen_sep hU hx hy hne
  have hxy : x ≠ y := fun h => Set.disjoint_left.mp hAB_disj hxA (h ▸ hyB)
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp [finrank_euclideanSpace_fin]⟩
  let e₀ : OpenPartialHomeomorph S2 ℂ :=
    (stereographic' 2 y).transHomeomorph euclid2ToComplex
  have he₀_source : e₀.source = {y}ᶜ := by simp [e₀]
  have he₀_target : e₀.target = Set.univ := by simp [e₀]
  have hA_sub : A ⊆ e₀.source := by
    rw [he₀_source]
    intro a ha hay
    exact Set.disjoint_left.mp hAB_disj ha (Set.mem_singleton_iff.mp hay ▸ hyB)
  have hA₀_comp : IsCompact (e₀ '' A) :=
    hA_cl.isCompact.image_of_continuousOn (e₀.continuousOn.mono hA_sub)
  have hB₀_cl : IsClosed (e₀.symm ⁻¹' B) :=
    hB_cl.preimage (continuousOn_univ.mp (by rw [← he₀_target]; exact e₀.symm.continuousOn))
  have hAB₀_disj : Disjoint (e₀ '' A) (e₀.symm ⁻¹' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hb
    rw [Set.mem_preimage, e₀.left_inv (hA_sub ha)] at hb
    exact Set.disjoint_left.mp hAB_disj ha hb
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_of_compact_closed hA₀_comp hB₀_cl hAB₀_disj
  let s : ℝ := 10 / δ
  have hs_pos : 0 < s := div_pos (by norm_num) hδ_pos
  let φ : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (s : ℂ) * (z - e₀ x) + ⟨1, 1 / 2⟩
      invFun := fun w => ((1 / s : ℝ) : ℂ) * (w - ⟨1, 1 / 2⟩) + e₀ x
      left_inv := fun z => by
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
        simp only [one_div, Complex.ofReal_inv]
        field_simp [hsC]; ring
      right_inv := fun w => by
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
        simp only [one_div, Complex.ofReal_inv]
        field_simp [hsC]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : OpenPartialHomeomorph S2 ℂ := e₀.transHomeomorph φ
  have he_source : e.source = {y}ᶜ := by simp [e, he₀_source]
  have he_target : e.target = Set.univ := by simp [e, he₀_target]
  have he_x : e x = ⟨1, 1 / 2⟩ := by simp [e, φ]
  have hA_sub' : A ⊆ e.source := by rwa [he_source, ← he₀_source]
  let A' : Set ℂ := e '' A
  let B' : Set ℂ := e.symm ⁻¹' B
  have hA'_comp : IsCompact A' :=
    hA_cl.isCompact.image_of_continuousOn (e.continuousOn.mono hA_sub')
  have hA'_mem0 : (⟨1, 1 / 2⟩ : ℂ) ∈ A' := ⟨x, hxA, he_x⟩
  have hdist10 : ∀ a ∈ A', ∀ b ∈ B', (10 : ℝ) < ‖a - b‖ := by
    rintro _ ⟨a, ha, rfl⟩ b hb
    have hb0 : φ.symm b ∈ e₀.symm ⁻¹' B := hb
    have hgap := hδ (e₀ a) ⟨a, ha, rfl⟩ (φ.symm b) hb0
    have hdiff : e a - b = (s : ℂ) * (e₀ a - φ.symm b) := by
      have : b = φ (φ.symm b) := (φ.apply_symm_apply b).symm
      conv_lhs => rw [this]
      simp [e, φ]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have : s * δ = 10 := by simp [s, div_mul_cancel₀ _ hδ_pos.ne']
    nlinarith
  -- Construct finite set F of bricks intersecting A'
  obtain ⟨R_A, hRA⟩ := hA'_comp.isBounded.subset_closedBall 0
  have hF_fin : {b : GridPt | (brick b ∩ A').Nonempty}.Finite := by
    let B_bound : ℤ := ⌈|R_A| + 4⌉ + 2
    refine (Set.Finite.prod (Set.finite_Icc (-B_bound) B_bound)
      (Set.finite_Icc (-B_bound) B_bound)).subset ?_
    rintro ⟨m, k⟩ ⟨z, hz_b, hz_A⟩
    have hz_norm : ‖z‖ ≤ |R_A| := by
      have := hRA hz_A
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_abs_self R_A)
    have hre_le : |z.re| ≤ |R_A| := (Complex.abs_re_le_norm z).trans hz_norm
    have him_le : |z.im| ≤ |R_A| := (Complex.abs_im_le_norm z).trans hz_norm
    rcases hz_b with ⟨hb1, hb2, hb3, hb4⟩
    push_cast at hb1 hb2 hb3 hb4
    have hB : |R_A| + 4 ≤ (B_bound : ℝ) - 2 := by
      have : |R_A| + 4 ≤ (⌈|R_A| + 4⌉ : ℝ) := Int.le_ceil _
      simp only [B_bound]; push_cast; linarith
    have hk_mod0 : (0 : ℝ) ≤ ((k % 2 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg k (by omega)
    have hk_mod1 : ((k % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    have hre1 : -|R_A| ≤ z.re := neg_le_of_abs_le hre_le
    have hre2 : z.re ≤ |R_A| := le_of_abs_le hre_le
    have him1 : -|R_A| ≤ z.im := neg_le_of_abs_le him_le
    have him2 : z.im ≤ |R_A| := le_of_abs_le him_le
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact_mod_cast (by linarith : (-B_bound : ℝ) ≤ (m : ℝ))
    · exact_mod_cast (by linarith : (m : ℝ) ≤ (B_bound : ℝ))
    · exact_mod_cast (by linarith : (-B_bound : ℝ) ≤ (k : ℝ))
    · exact_mod_cast (by linarith : (k : ℝ) ≤ (B_bound : ℝ))
  let F : Finset GridPt := hF_fin.toFinset
  have hmemF : ∀ b, b ∈ F ↔ (brick b ∩ A').Nonempty := fun b =>
    Set.Finite.mem_toFinset hF_fin
  have h00F : (0, 0) ∈ F := (hmemF (0, 0)).mpr ⟨⟨1, 1 / 2⟩, mem_brick_zero_zero, hA'_mem0⟩
  -- Pick an orbit with nonzero crossing sum
  have hsum1 : ∑ v : {v : GridPt // v ∈ bdryVerts F}, crossVal F v ≠ 0 := by
    rw [sum_crossVal_eq_one F h00F]; omega
  obtain ⟨v₀, hv₀_sum⟩ := exists_orbit_sum_ne_zero (bdryNext F) (crossVal F) hsum1
  obtain ⟨L, hLpos, hLper, hLinj, hLorb⟩ := orbit_cycle_param (bdryNext F) v₀
  let cyc : ℕ → GridPt := fun n => ((bdryNext F)^[n] v₀).1
  have hcyc_per : ∀ n, cyc (n + L) = cyc n := by
    intro n
    simp only [cyc, Function.iterate_add_apply, hLper]
  have hcyc_inj : ∀ i j : Fin L, cyc i.1 = cyc j.1 → i = j := fun i j hij =>
    hLinj i j (Subtype.ext hij)
  have hcyc_edge : ∀ n, bdryEdge F (cyc n) (cyc (n + 1)) := by
    intro n
    simp only [cyc, Function.iterate_succ_apply']
    exact bdryEdge_bdryNext F _
  -- Build the Jordan curve C in S2
  obtain ⟨γC, hγC_cont, hγC_inj, hγC_range⟩ :=
    exists_circle_param L cyc hLpos hcyc_per F hcyc_inj hcyc_edge
  let C' : Set ℂ := cycSet L cyc
  let C : Set S2 := e.symm '' C'
  have he_symm_cont : Continuous e.symm :=
    continuousOn_univ.mp (by rw [← he_target]; exact e.symm.continuousOn)
  have he_symm_inj : Function.Injective e.symm := by
    intro z₁ z₂ h
    have h1 := e.right_inv (by rw [he_target]; trivial : z₁ ∈ e.target)
    have h2 := e.right_inv (by rw [he_target]; trivial : z₂ ∈ e.target)
    rw [← h1, ← h2, h]
  have hC_jordan : IsJordanCurve C :=
    ⟨e.symm ∘ γC, he_symm_cont.comp hγC_cont, he_symm_inj.comp hγC_inj, by
      rw [Set.range_comp, hγC_range]⟩
  -- Show C' is disjoint from A' and B', hence C ⊆ U
  have hC'_disj_A' : Disjoint C' A' := by
    rw [Set.disjoint_left]
    intro z hzC hzA
    rcases Set.mem_iUnion.mp hzC with ⟨i, hi⟩
    obtain ⟨_, _, b₂, hb₂, hsub⟩ := bdryEdge_segment_bricks F (hcyc_edge i.1)
    exact hb₂ ((hmemF b₂).mpr ⟨z, (hsub hi).2, hzA⟩)
  have hC'_disj_B' : Disjoint C' B' := by
    rw [Set.disjoint_left]
    intro z hzC hzB
    rcases Set.mem_iUnion.mp hzC with ⟨i, hi⟩
    obtain ⟨b₁, hb₁, _, _, hsub⟩ := bdryEdge_segment_bricks F (hcyc_edge i.1)
    obtain ⟨a, ha_b, ha_A⟩ := (hmemF b₁).mp hb₁
    have hle3 : ‖a - z‖ ≤ 3 := brick_diam_le b₁ ha_b (hsub hi).1
    have hgt10 : 10 < ‖a - z‖ := hdist10 a ha_A z hzB
    linarith
  have hC_sub_U : C ⊆ U := by
    rintro _ ⟨z, hzC, rfl⟩
    by_contra hnotU
    have hmemAB : e.symm z ∈ A ∪ B := by rwa [hAB_union]
    rcases hmemAB with hA | hB
    · have hzA : z ∈ A' := ⟨e.symm z, hA, e.right_inv (by rw [he_target]; trivial)⟩
      exact Set.disjoint_left.mp hC'_disj_A' hzC hzA
    · exact Set.disjoint_left.mp hC'_disj_B' hzC hB
  -- Show Separates C x y using the extended winding angle on S2
  have hxC : x ∉ C := fun hxC' => hx (hC_sub_U hxC')
  have hyC : y ∉ C := fun hyC' => hy (hC_sub_U hyC')
  let W : S2 → ℝ := fun p => if p = y then 0 else windAngle L cyc (e p)
  obtain ⟨R, hRpos, hR⟩ := windAngle_eq_zero_of_large_norm L cyc hLpos hcyc_per F hcyc_edge
  have hW_cont : ContinuousOn W Cᶜ := by
    intro p hp
    by_cases hpy : p = y
    · subst p
      -- Near y, W is identically 0 on the open set (e.symm '' closedBall 0 R)ᶜ
      have hK_cl : IsClosed (e.symm '' Metric.closedBall (0 : ℂ) R) :=
        (isCompact_closedBall (0 : ℂ) R).image he_symm_cont |>.isClosed
      have hy_notK : y ∉ e.symm '' Metric.closedBall (0 : ℂ) R := by
        rintro ⟨z, _, hz⟩
        have hmem : e.symm z ∈ e.source := e.map_target (by rw [he_target]; trivial)
        rw [hz, he_source] at hmem
        exact hmem rfl
      have hW_eq0 : ∀ q ∈ (e.symm '' Metric.closedBall (0 : ℂ) R)ᶜ, W q = 0 := by
        intro q hq
        by_cases hqy : q = y
        · simp [W, hqy]
        · simp only [W, hqy, ↓reduceIte]
          have hnorm : R < ‖e q‖ := by
            by_contra hle
            push Not at hle
            apply hq
            refine ⟨e q, ?_, e.left_inv (by rw [he_source]; exact hqy)⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hle
          exact (hR (e q) hnorm).2
      have hnhds : (e.symm '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 y :=
        hK_cl.isOpen_compl.mem_nhds hy_notK
      exact (continuousAt_const.congr (Filter.eventually_of_mem hnhds fun q hq =>
        (hW_eq0 q hq).symm)).continuousWithinAt
    · have hp_src : p ∈ e.source := by rw [he_source]; exact hpy
      have hep_notC : e p ∉ C' := by
        intro hmem
        exact hp ⟨e p, hmem, e.left_inv hp_src⟩
      have hcont_at : ContinuousAt (fun q => windAngle L cyc (e q)) p :=
        (continuousAt_windAngle L cyc hep_notC).comp
          (e.continuousAt hp_src)
      have hnhds : ({y}ᶜ : Set S2) ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds hpy
      exact (hcont_at.congr (Filter.eventually_of_mem hnhds fun q hq => by
        simp [W, Set.mem_compl_singleton_iff.mp hq])).continuousWithinAt
  have hW_int : ∀ p ∈ Cᶜ, ∃ m : ℤ, W p = (m : ℝ) * (2 * Real.pi) := by
    intro p hp
    by_cases hpy : p = y
    · exact ⟨0, by simp [W, hpy]⟩
    · simp only [W, hpy, ↓reduceIte]
      have hp_src : p ∈ e.source := by rw [he_source]; exact hpy
      have hep_notC : e p ∉ C' := fun hmem => hp ⟨e p, hmem, e.left_inv hp_src⟩
      exact windAngle_eq_int_mul_two_pi L cyc hLpos hcyc_per hep_notC
  have hW_x_ne : W x ≠ 0 := by
    simp only [W, hxy, ↓reduceIte, he_x]
    rw [windAngle_at_center_eq L cyc hLpos hcyc_per F hcyc_edge]
    apply mul_ne_zero _ (by positivity)
    rw [Int.cast_ne_zero]
    rw [hLorb, Finset.sum_image (fun i _ j _ hij => hLinj i j hij)] at hv₀_sum
    have hsum_eq :
        (∑ i : Fin L,
          if (cyc i.1).2 = 0 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 1) ∧ 1 ≤ (cyc i.1).1 then (1 : ℤ)
          else if (cyc i.1).2 = 1 ∧ cyc (i.1 + 1) = ((cyc i.1).1, 0) ∧ 1 ≤ (cyc i.1).1 then -1
          else 0) =
        ∑ i : Fin L, crossVal F ((bdryNext F)^[i.1] v₀) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [crossVal, cyc, Function.iterate_succ_apply']
    rw [hsum_eq]
    exact hv₀_sum
  have hW_y : W y = 0 := by simp [W]
  -- Prove connectedComponentIn Cᶜ x ≠ connectedComponentIn Cᶜ y
  refine ⟨C, hC_jordan, hC_sub_U, hxC, hyC, ?_⟩
  intro hcomp_eq
  let S := connectedComponentIn Cᶜ x
  have hS_conn : IsConnected S := isConnected_connectedComponentIn_iff.mpr hxC
  have hS_sub : S ⊆ Cᶜ := connectedComponentIn_subset Cᶜ x
  have hxS : x ∈ S := mem_connectedComponentIn hxC
  have hyS : y ∈ S := by dsimp only [S]; rw [hcomp_eq]; exact mem_connectedComponentIn hyC
  have himg : IsPreconnected (W '' S) := hS_conn.isPreconnected.image W (hW_cont.mono hS_sub)
  obtain ⟨mx, hmx⟩ := hW_int x hxC
  have hmx_ne : mx ≠ 0 := by intro h0; rw [h0] at hmx; simp at hmx; exact hW_x_ne hmx
  have hmid : (if 0 < mx then Real.pi else -Real.pi) ∈ W '' S := by
    by_cases hpos : 0 < mx
    · simp only [hpos, ↓reduceIte]
      refine himg.Icc_subset ⟨y, hyS, hW_y⟩ ⟨x, hxS, rfl⟩ ?_
      rw [hmx]
      have h1 : (1 : ℝ) ≤ (mx : ℝ) := by exact_mod_cast hpos
      constructor <;> nlinarith [Real.pi_pos]
    · simp only [hpos, ↓reduceIte]
      refine himg.Icc_subset ⟨x, hxS, rfl⟩ ⟨y, hyS, hW_y⟩ ?_
      rw [hmx]
      have h1 : (mx : ℝ) ≤ -1 := by exact_mod_cast (by omega : mx ≤ -1)
      constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨z, hzS, hzw⟩ := hmid
  obtain ⟨mz, hmz⟩ := hW_int z (hS_sub hzS)
  rw [hmz] at hzw
  by_cases hpos : 0 < mx
  · simp only [hpos, ↓reduceIte] at hzw
    have h2m : (2 * mz : ℝ) = 1 := by nlinarith [Real.pi_pos]
    have h2mZ : 2 * mz = 1 := by exact_mod_cast h2m
    omega
  · simp only [hpos, ↓reduceIte] at hzw
    have h2m : (2 * mz : ℝ) = -1 := by nlinarith [Real.pi_pos]
    have h2mZ : 2 * mz = -1 := by exact_mod_cast h2m
    omega

end OMA.P_mo_430056

theorem OMA.solution : type_of% @OMA.S_mo_430056.main := by
  intro n D _ x y hx hy
  constructor
  · intro hcomp ⟨C, _, hCU, _, _, hsep⟩
    apply hsep
    have hsub : (⋃ i, interior (D i))ᶜ ⊆ Cᶜ := Set.compl_subset_compl.mpr hCU
    have hy_mem : y ∈ connectedComponentIn Cᶜ x := by
      have hy1 : y ∈ connectedComponentIn (⋃ i, interior (D i))ᶜ x := by
        rw [hcomp]
        exact mem_connectedComponentIn hy
      exact connectedComponentIn_mono x hsub hy1
    exact connectedComponentIn_eq hy_mem
  · intro hno
    by_contra hne
    exact hno (OMA.P_mo_430056.main_open (⋃ i, interior (D i))
      (isOpen_iUnion fun _ => isOpen_interior) x y hx hy hne)
