import OMAReductions.R_Erdos210_erdos_210_variants_csima_sawyer_R1_H1_R1
import Mathlib

-- Step Erdos210.erdos_210.variants.csima_sawyer.R1.H1.R1.H2: hypothesis H2 of reduction Erdos210.erdos_210.variants.csima_sawyer.R1.H1.R1
-- Credit: @Uynet
--
-- Idea. Move p to the origin. A connecting line L that misses p is {x : <alpha, x> = 1}.
-- For a direction e, take the connecting line maximising <alpha_L, e> (`val`).
-- * If the maximiser is ordinary, maximality alone gives the attachment sign pattern.
-- * If it has a third point, one of its points c is in the middle, and then the line pc
--   is ordinary. Since p lies on exactly one ordinary line (through r), c = r.
-- * Taking e = r - p (or a generic e when all lines lie on one side of r) keeps the
--   maximiser and the minimiser away from that bad case, and they are distinct lines.

namespace OMA.KM

open EuclideanGeometry Finset
open scoped Classical

/-- Signed area of the triangle `x y z`; zero iff the three points are collinear. -/
def C (x y z : ℝ²) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- Cross product of `x - p` with the direction `e`. -/
def K (p x : ℝ²) (e : ℝ × ℝ) : ℝ := (x 0 - p 0) * e.2 - (x 1 - p 1) * e.1

/-- The direction from `p` to `r`. -/
def dir (p r : ℝ²) : ℝ × ℝ := (r 0 - p 0, r 1 - p 1)

/-- Height of the line `a b` in direction `e`, seen from `p`. -/
noncomputable def val (p : ℝ²) (e : ℝ × ℝ) (a b : ℝ²) : ℝ := (K p a e - K p b e) / C p a b

theorem ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

theorem C_cycle (x y z : ℝ²) : C y z x = C x y z := by unfold C; ring
theorem C_swap (x y z : ℝ²) : C x z y = -C x y z := by unfold C; ring
theorem C_flip (x y z : ℝ²) : C y x z = -C x y z := by unfold C; ring
theorem C_rev (x y z : ℝ²) : C z y x = -C x y z := by unfold C; ring
theorem C_left (x y : ℝ²) : C x x y = 0 := by unfold C; ring
theorem C_mid (x y : ℝ²) : C x y x = 0 := by unfold C; ring
theorem C_right (x y : ℝ²) : C x y y = 0 := by unfold C; ring

theorem K_dir (p r x : ℝ²) : K p x (dir p r) = C p x r := rfl

theorem K_neg (p x : ℝ²) (e : ℝ × ℝ) : K p x (-e) = -K p x e := by
  simp only [K, Prod.snd_neg, Prod.fst_neg]; ring

theorem val_fst (p a b z : ℝ²) (e : ℝ × ℝ) (hD : C p a b ≠ 0) (hz : C p z b ≠ 0) :
    val p e z b - val p e a b = C a b z / C p a b * (K p b e / C p b z) := by
  have hz' : C p b z ≠ 0 := by rw [C_swap]; exact neg_ne_zero.mpr hz
  unfold val
  rw [div_sub_div _ _ hz hD, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hz hD) (mul_ne_zero hD hz')]
  unfold C K
  ring

theorem val_snd (p a b z : ℝ²) (e : ℝ × ℝ) (hD : C p a b ≠ 0) (hz : C p a z ≠ 0) :
    val p e a z - val p e a b = C a b z / C p a b * (K p a e / C p a z) := by
  unfold val
  rw [div_sub_div _ _ hz hD, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hz hD) (mul_ne_zero hD hz)]
  unfold C K
  ring

theorem val_symm (p a b : ℝ²) (e : ℝ × ℝ) : val p e b a = val p e a b := by
  unfold val
  rw [C_swap p a b, div_neg, ← neg_div, neg_sub]

theorem val_neg (p a b : ℝ²) (e : ℝ × ℝ) : val p (-e) a b = -val p e a b := by
  unfold val
  rw [K_neg, K_neg]
  ring

theorem val_dir (p r a b : ℝ²) (hD : C p a b ≠ 0) :
    val p (dir p r) a b - 1 = -C a b r / C p a b := by
  unfold val
  rw [K_dir, K_dir, div_sub_one hD]
  congr 1
  unfold C; ring

theorem mul_form {x d k g : ℝ} (hd : d ≠ 0) (hg : g ≠ 0) (h : x / d * (k / g) ≤ 0) :
    x * d * (k * g) ≤ 0 := by
  have h2 : x * d * (k * g) = x / d * (k / g) * (d ^ 2 * g ^ 2) := by field_simp
  have h3 := mul_nonneg (neg_nonneg.mpr h) (show (0 : ℝ) ≤ d ^ 2 * g ^ 2 by positivity)
  rw [h2]
  linarith

/-- Two lines through `a` that both contain `c` force `c = a`. -/
theorem eq_of_C {p a b c : ℝ²} (hD : C p a b ≠ 0) (h1 : C a b c = 0) (h2 : C p a c = 0) :
    c = a := by
  have e0 : (c 0 - a 0) * C p a b = 0 := by
    unfold C at h1 h2 ⊢
    linear_combination (-(a 0 - p 0)) * h1 + (b 0 - a 0) * h2
  have e1 : (c 1 - a 1) * C p a b = 0 := by
    unfold C at h1 h2 ⊢
    linear_combination (-(a 1 - p 1)) * h1 + (b 1 - a 1) * h2
  have f0 := (mul_eq_zero.mp e0).resolve_right hD
  have f1 := (mul_eq_zero.mp e1).resolve_right hD
  exact ext2 (by linarith) (by linarith)

theorem C_ne_of_line {p a b c : ℝ²} (hD : C p a b ≠ 0) (hl : C a b c = 0) (hca : c ≠ a) :
    C p a c ≠ 0 :=
  fun h2 => hca (eq_of_C hD hl h2)

theorem exists_mu {p x z : ℝ²} (hxp : x ≠ p) (h : C p x z = 0) :
    ∃ μ : ℝ, z 0 - p 0 = μ * (x 0 - p 0) ∧ z 1 - p 1 = μ * (x 1 - p 1) := by
  have hne : x 0 ≠ p 0 ∨ x 1 ≠ p 1 := by
    by_contra hc
    push Not at hc
    exact hxp (ext2 hc.1 hc.2)
  unfold C at h
  rcases hne with h0 | h1
  · have h0' : x 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
    refine ⟨(z 0 - p 0) / (x 0 - p 0), by field_simp, ?_⟩
    field_simp
    linarith
  · have h1' : x 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
    refine ⟨(z 1 - p 1) / (x 1 - p 1), ?_, by field_simp⟩
    field_simp
    linarith

/-- Membership in a line through two distinct points, in coordinates. -/
theorem mem_line_iff {x y z : ℝ²} (hxy : x ≠ y) : z ∈ line[ℝ, x, y] ↔ C x y z = 0 := by
  have hz : z = (z -ᵥ x) +ᵥ x := (vsub_vadd z x).symm
  rw [hz, vadd_left_mem_affineSpan_pair, ← hz]
  constructor
  · rintro ⟨t, ht⟩
    have h0 : t * (y 0 - x 0) = z 0 - x 0 := by
      have h := congrArg (fun v : ℝ² => v 0) ht
      simpa using h
    have h1 : t * (y 1 - x 1) = z 1 - x 1 := by
      have h := congrArg (fun v : ℝ² => v 1) ht
      simpa using h
    unfold C
    linear_combination (-(y 0 - x 0)) * h1 + (y 1 - x 1) * h0
  · intro h
    have hyx : y ≠ x := fun h' => hxy h'.symm
    obtain ⟨μ, h0, h1⟩ := exists_mu hyx h
    refine ⟨μ, ?_⟩
    apply ext2
    · simp; linarith
    · simp; linarith

theorem ordinary_of {s : Finset ℝ²} {a b : ℝ²} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h : ∀ z ∈ s, C a b z = 0 → z = a ∨ z = b) : line[ℝ, a, b] ∈ ordinaryLines s := by
  rw [mem_ordinaryLines]
  refine ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
  rw [Finset.card_eq_two]
  refine ⟨a, b, hab, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hzl⟩
    exact h z hz ((mem_line_iff hab).mp hzl)
  · rintro (h1 | h1)
    · rw [h1]; exact ⟨ha, left_mem_affineSpan_pair ℝ _ _⟩
    · rw [h1]; exact ⟨hb, right_mem_affineSpan_pair ℝ _ _⟩

/-- `a b` is a pair of points of `s`, not collinear with `p`, maximising `val`. -/
def IsMax (s : Finset ℝ²) (p : ℝ²) (e : ℝ × ℝ) (a b : ℝ²) : Prop :=
  a ∈ s ∧ b ∈ s ∧ C p a b ≠ 0 ∧
    ∀ a' ∈ s, ∀ b' ∈ s, C p a' b' ≠ 0 → val p e a' b' ≤ val p e a b

theorem exists_isMax (s : Finset ℝ²) (p : ℝ²) (e : ℝ × ℝ)
    (h : ∃ a ∈ s, ∃ b ∈ s, C p a b ≠ 0) : ∃ a b, IsMax s p e a b := by
  obtain ⟨a0, ha0, b0, hb0, h0⟩ := h
  have hne : ((s ×ˢ s).filter (fun q : ℝ² × ℝ² => C p q.1 q.2 ≠ 0)).Nonempty :=
    ⟨(a0, b0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha0, hb0⟩, h0⟩⟩
  obtain ⟨q, hq, hmax⟩ :=
    Finset.exists_max_image _ (fun q : ℝ² × ℝ² => val p e q.1 q.2) hne
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hq1
  exact ⟨q.1, q.2, hqa, hqb, hq2, fun a' ha' b' hb' h' =>
    hmax (a', b') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, h'⟩)⟩

theorem IsMax.ineq_snd {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {a b : ℝ²} (h : IsMax s p e a b)
    {z : ℝ²} (hz : z ∈ s) : C a b z * C p a b * (K p b e * C p b z) ≤ 0 := by
  by_cases hzb : C p z b = 0
  · have h0 : C p b z = 0 := by rw [C_swap, hzb, neg_zero]
    rw [h0]; simp
  · have hz' : C p b z ≠ 0 := by rw [C_swap]; exact neg_ne_zero.mpr hzb
    have h1 := h.2.2.2 z hz b h.2.1 hzb
    have h2 := val_fst p a b z e h.2.2.1 hzb
    exact mul_form h.2.2.1 hz' (by rw [← h2]; linarith)

theorem IsMax.ineq_fst {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {a b : ℝ²} (h : IsMax s p e a b)
    {z : ℝ²} (hz : z ∈ s) : C a b z * C p a b * (K p a e * C p a z) ≤ 0 := by
  by_cases hza : C p a z = 0
  · rw [hza]; simp
  · have h1 := h.2.2.2 a h.1 z hz hza
    have h2 := val_snd p a b z e h.2.2.1 hza
    exact mul_form h.2.2.1 hza (by rw [← h2]; linarith)

theorem IsMax.replace_fst {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {a b : ℝ²} (h : IsMax s p e a b)
    {c : ℝ²} (hc : c ∈ s) (hl : C a b c = 0) (hcb : C p c b ≠ 0) : IsMax s p e c b := by
  have h2 := val_fst p a b c e h.2.2.1 hcb
  rw [hl, zero_div, zero_mul] at h2
  have h3 : val p e c b = val p e a b := by linarith
  exact ⟨hc, h.2.1, hcb, fun a' ha' b' hb' h' => by rw [h3]; exact h.2.2.2 a' ha' b' hb' h'⟩

theorem IsMax.replace_snd {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {a b : ℝ²} (h : IsMax s p e a b)
    {c : ℝ²} (hc : c ∈ s) (hl : C a b c = 0) (hac : C p a c ≠ 0) : IsMax s p e a c := by
  have h2 := val_snd p a b c e h.2.2.1 hac
  rw [hl, zero_div, zero_mul] at h2
  have h3 : val p e a c = val p e a b := by linarith
  exact ⟨h.1, hc, hac, fun a' ha' b' hb' h' => by rw [h3]; exact h.2.2.2 a' ha' b' hb' h'⟩

/-- A point `x` in the middle of a maximising pair has an empty line through `p`. -/
theorem IsMax.middle {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {y w : ℝ²} (h : IsMax s p e y w)
    {x : ℝ²} (hl : C y w x = 0) (hm : C p y x * K p y e * (C p w x * K p w e) < 0)
    (hxp : x ≠ p) : ∀ z ∈ s, C p x z = 0 → z = p ∨ z = x := by
  intro z hz hzx
  by_contra hne
  push Not at hne
  obtain ⟨μ, hμ0, hμ1⟩ := exists_mu hxp hzx
  have i1 := h.ineq_fst hz
  have i2 := h.ineq_snd hz
  have e1 : C p y z = μ * C p y x := by
    unfold C; linear_combination (y 0 - p 0) * hμ1 - (y 1 - p 1) * hμ0
  have e2 : C p w z = μ * C p w x := by
    unfold C; linear_combination (w 0 - p 0) * hμ1 - (w 1 - p 1) * hμ0
  have e3 : C y w z = (1 - μ) * C p y w := by
    unfold C at hl ⊢
    linear_combination (w 0 - y 0) * hμ1 - (w 1 - y 1) * hμ0 + μ * hl
  have hμz : μ ≠ 0 := by
    intro h0
    rw [h0] at hμ0 hμ1
    exact hne.1 (ext2 (by linarith) (by linarith))
  have hμo : μ ≠ 1 := by
    intro h0
    rw [h0] at hμ0 hμ1
    exact hne.2 (ext2 (by linarith) (by linarith))
  rw [e1, e3] at i1
  rw [e2, e3] at i2
  have hD := h.2.2.1
  have hne0 : (1 - μ) * μ * C p y w ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hμo)) hμz) (pow_ne_zero 2 hD)
  have tpos : 0 < ((1 - μ) * μ * C p y w ^ 2) ^ 2 :=
    (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hne0)
  have k1 := mul_nonneg_of_nonpos_of_nonpos i1 i2
  have k2 := mul_neg_of_pos_of_neg tpos hm
  linarith

theorem tri (p a b c : ℝ²) (e : ℝ × ℝ) (hab : C p a b ≠ 0) (hac : C p a c ≠ 0)
    (hbc : C p b c ≠ 0) (ka : K p a e ≠ 0) (kb : K p b e ≠ 0) (kc : K p c e ≠ 0) :
    C p a c * K p a e * (C p b c * K p b e) < 0 ∨
    C p c a * K p c e * (C p b a * K p b e) < 0 ∨
    C p a b * K p a e * (C p c b * K p c e) < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hprod := mul_nonneg (mul_nonneg h1 h2) h3
  rw [C_swap p a c, C_swap p a b, C_swap p b c] at hprod
  have hne : C p a b * C p a c * C p b c * K p a e * K p b e * K p c e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hab hac) hbc) ka) kb) kc
  have hpos : 0 < (C p a b * C p a c * C p b c * K p a e * K p b e * K p c e) ^ 2 :=
    (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hne)
  linarith

/-- If `r` is in the middle of a maximising pair, lines on both sides of `r` exist. -/
theorem IsMax.bad {s : Finset ℝ²} {p : ℝ²} {e : ℝ × ℝ} {y w : ℝ²} (h : IsMax s p e y w)
    {r y' w' : ℝ²} (hl : C y w r = 0)
    (hm : C p y r * K p y e * (C p w r * K p w e) < 0)
    (hy' : y' ∈ s) (hy'p : y' ≠ p) (hy'y : y' ≠ y) (hyl : C p y y' = 0)
    (hw' : w' ∈ s) (hw'p : w' ≠ p) (hw'w : w' ≠ w) (hwl : C p w w' = 0) :
    C p y' w ≠ 0 ∧ C p y w' ≠ 0 ∧
    ((1 < val p (dir p r) y' w ∧ val p (dir p r) y w' < 1) ∨
     (val p (dir p r) y' w < 1 ∧ 1 < val p (dir p r) y w')) := by
  have hD := h.2.2.1
  have hyp : y ≠ p := by
    intro h0; rw [h0] at hD; exact hD (C_left _ _)
  have hwp : w ≠ p := by
    intro h0; rw [h0] at hD; exact hD (C_mid _ _)
  obtain ⟨μ, hμ0, hμ1⟩ := exists_mu hyp hyl
  obtain ⟨ν, hν0, hν1⟩ := exists_mu hwp hwl
  have hμz : μ ≠ 0 := by
    intro h0; rw [h0] at hμ0 hμ1
    exact hy'p (ext2 (by linarith) (by linarith))
  have hμo : μ ≠ 1 := by
    intro h0; rw [h0] at hμ0 hμ1
    exact hy'y (ext2 (by linarith) (by linarith))
  have hνz : ν ≠ 0 := by
    intro h0; rw [h0] at hν0 hν1
    exact hw'p (ext2 (by linarith) (by linarith))
  have hνo : ν ≠ 1 := by
    intro h0; rw [h0] at hν0 hν1
    exact hw'w (ext2 (by linarith) (by linarith))
  have c1 : C p y' w = μ * C p y w := by
    unfold C; linear_combination (w 1 - p 1) * hμ0 - (w 0 - p 0) * hμ1
  have c2 : C p w y' = -(μ * C p y w) := by rw [C_swap, c1]
  have c3 : C y w y' = (1 - μ) * C p y w := by
    unfold C; linear_combination (w 0 - y 0) * hμ1 - (w 1 - y 1) * hμ0
  have d1 : C p y w' = ν * C p y w := by
    unfold C; linear_combination (y 0 - p 0) * hν1 - (y 1 - p 1) * hν0
  have d3 : C y w w' = (1 - ν) * C p y w := by
    unfold C; linear_combination (w 0 - y 0) * hν1 - (w 1 - y 1) * hν0
  have hc1 : C p y' w ≠ 0 := by rw [c1]; exact mul_ne_zero hμz hD
  have hd1 : C p y w' ≠ 0 := by rw [d1]; exact mul_ne_zero hνz hD
  refine ⟨hc1, hd1, ?_⟩
  have m1 := h.2.2.2 y' hy' w h.2.1 hc1
  have v1 := val_fst p y w y' e hD hc1
  have m2 := h.2.2.2 y h.1 w' hw' hd1
  have v2 := val_snd p y w w' e hD hd1
  have r1 := val_fst p y w y' (dir p r) hD hc1
  have r2 := val_snd p y w w' (dir p r) hD hd1
  have r0 := val_dir p r y w hD
  rw [hl, neg_zero, zero_div] at r0
  rw [c3, c2] at v1 r1
  rw [d3, d1] at v2 r2
  rw [K_dir] at r1 r2
  set q1 : ℝ := (1 - μ) / (-(μ * C p y w)) with hq1
  set q2 : ℝ := (1 - ν) / (ν * C p y w) with hq2
  have hq1n : q1 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hμo)) (neg_ne_zero.mpr (mul_ne_zero hμz hD))
  have hq2n : q2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hνo)) (mul_ne_zero hνz hD)
  have a1 : (1 - μ) * C p y w / C p y w * (K p w e / -(μ * C p y w)) = q1 * K p w e := by
    rw [hq1]; field_simp
  have a2 : (1 - ν) * C p y w / C p y w * (K p y e / (ν * C p y w)) = q2 * K p y e := by
    rw [hq2]; field_simp
  have b1 : (1 - μ) * C p y w / C p y w * (C p w r / -(μ * C p y w)) = q1 * C p w r := by
    rw [hq1]; field_simp
  have b2 : (1 - ν) * C p y w / C p y w * (C p y r / (ν * C p y w)) = q2 * C p y r := by
    rw [hq2]; field_simp
  rw [a1] at v1
  rw [a2] at v2
  rw [b1] at r1
  rw [b2] at r2
  have he1 : q1 * K p w e ≤ 0 := by linarith
  have he2 : q2 * K p y e ≤ 0 := by linarith
  have key := mul_nonneg_of_nonpos_of_nonpos he1 he2
  have hq12 : 0 < (q1 * q2) ^ 2 :=
    (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 (mul_ne_zero hq1n hq2n))
  have hprod := mul_neg_of_pos_of_neg hq12 hm
  have hpos : 0 < q1 * K p w e * (q2 * K p y e) := by
    rcases key.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : (q1 * q2) ^ 2 * (C p y r * K p y e * (C p w r * K p w e)) =
          q1 * C p w r * (q2 * C p y r) * (q1 * K p w e * (q2 * K p y e)) := by ring
      rw [this, ← h1, mul_zero] at hprod
      exact lt_irrefl _ hprod
  have huv : q1 * C p w r * (q2 * C p y r) < 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hcon hpos.le
    linarith
  rcases mul_neg_iff.mp huv with ⟨u1, u2⟩ | ⟨u1, u2⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Both a line of height above 1 and one of height below 1, relative to `r`. -/
def Case1 (s : Finset ℝ²) (p r : ℝ²) : Prop :=
  (∃ a ∈ s, ∃ b ∈ s, C p a b ≠ 0 ∧ 1 < val p (dir p r) a b) ∧
  (∃ a ∈ s, ∃ b ∈ s, C p a b ≠ 0 ∧ val p (dir p r) a b < 1)

/-- A maximising line is ordinary. -/
theorem good_of_max {s : Finset ℝ²} {p r : ℝ²} {e : ℝ × ℝ} {a b : ℝ²}
    (hU : ∀ x ∈ s, x ≠ p → x ≠ r → ∃ x' ∈ s, x' ≠ p ∧ x' ≠ x ∧ C p x x' = 0)
    (h : IsMax s p e a b)
    (hg : ∀ x ∈ s, C a b x = 0 → K p x e ≠ 0)
    (hn : C a b r ≠ 0 ∨ ¬ Case1 s p r) :
    ∀ z ∈ s, C a b z = 0 → z = a ∨ z = b := by
  have hD := h.2.2.1
  have hnm : ∀ y w x : ℝ², IsMax s p e y w → x ∈ s → C a b x = 0 → C y w x = 0 →
      C p y x * K p y e * (C p w x * K p w e) < 0 → False := by
    intro y w x hyw hx hxl hl hm
    have hD' := hyw.2.2.1
    have hpyx : C p y x ≠ 0 := by
      intro h0; rw [h0] at hm; simp at hm
    have hpwx : C p w x ≠ 0 := by
      intro h0; rw [h0] at hm; simp at hm
    have hxp : x ≠ p := by
      intro h0; rw [h0] at hpyx; exact hpyx (C_mid _ _)
    have hfree := hyw.middle hl hm hxp
    by_cases hxr : x = r
    · rcases hn with hn | hn
      · rw [hxr] at hxl; exact hn hxl
      · apply hn
        have hyp : y ≠ p := by
          intro h0; rw [h0] at hD'; exact hD' (C_left _ _)
        have hwp : w ≠ p := by
          intro h0; rw [h0] at hD'; exact hD' (C_mid _ _)
        have hyr : y ≠ r := by
          intro h0; rw [h0, hxr] at hpyx; exact hpyx (C_right _ _)
        have hwr : w ≠ r := by
          intro h0; rw [h0, hxr] at hpwx; exact hpwx (C_right _ _)
        obtain ⟨y', hy', hy'p, hy'y, hyl⟩ := hU y hyw.1 hyp hyr
        obtain ⟨w', hw', hw'p, hw'w, hwl⟩ := hU w hyw.2.1 hwp hwr
        rw [hxr] at hl hm
        obtain ⟨n1, n2, hcase⟩ := hyw.bad hl hm hy' hy'p hy'y hyl hw' hw'p hw'w hwl
        rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact ⟨⟨y', hy', w, hyw.2.1, n1, c1⟩, ⟨y, hyw.1, w', hw', n2, c2⟩⟩
        · exact ⟨⟨y, hyw.1, w', hw', n2, c2⟩, ⟨y', hy', w, hyw.2.1, n1, c1⟩⟩
    · obtain ⟨x', hx', hx'p, hx'x, hxl'⟩ := hU x hx hxp hxr
      rcases hfree x' hx' hxl' with h1 | h1
      · exact hx'p h1
      · exact hx'x h1
  intro c hc hl
  by_contra hne
  push Not at hne
  obtain ⟨hca, hcb⟩ := hne
  have hac : C p a c ≠ 0 := C_ne_of_line hD hl hca
  have hbc : C p b c ≠ 0 := by
    have hD2 : C p b a ≠ 0 := by rw [C_swap]; exact neg_ne_zero.mpr hD
    have hl2 : C b a c = 0 := by rw [C_flip, hl, neg_zero]
    exact C_ne_of_line hD2 hl2 hcb
  have hcb' : C p c b ≠ 0 := by rw [C_swap]; exact neg_ne_zero.mpr hbc
  have hmax_cb := h.replace_fst hc hl hcb'
  have hmax_ac := h.replace_snd hc hl hac
  have ka := hg a h.1 (C_mid a b)
  have kb := hg b h.2.1 (C_right a b)
  have kc := hg c hc hl
  rcases tri p a b c e hD hac hbc ka kb kc with t | t | t
  · exact hnm a b c h hc hl hl t
  · have h0 : C c b a = 0 := by rw [C_rev, hl, neg_zero]
    exact hnm c b a hmax_cb h.1 (C_mid a b) h0 t
  · have h0 : C a c b = 0 := by rw [C_swap, hl, neg_zero]
    exact hnm a c b hmax_ac h.2.1 (C_right a b) h0 t

/-- The attachment relation of the reduction, written out. -/
def Att (s : Finset ℝ²) (w : ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
    ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
      ∀ z ∈ s, ∃ a b c : ℝ,
        (![z 0, z 1, 1] : Fin 3 → ℝ) =
          a • (![p 0, p 1, 1] : Fin 3 → ℝ) + b • (ε • (![q 0, q 1, 1] : Fin 3 → ℝ)) +
            c • (δ • (![w 0, w 1, 1] : Fin 3 → ℝ)) ∧
        ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))

/-- An ordinary maximising line is attached to `p`. -/
theorem attached_of {s : Finset ℝ²} {p a b : ℝ²} {e : ℝ × ℝ} (h : IsMax s p e a b)
    (hord : ∀ z ∈ s, C a b z = 0 → z = a ∨ z = b) (hg : ∀ x ∈ s, C a b x = 0 → K p x e ≠ 0) :
    line[ℝ, a, b] ∈ (ordinaryLines s).filter (Att s p) := by
  have hD := h.2.2.1
  have hab : a ≠ b := by rintro rfl; exact hD (C_right _ _)
  refine Finset.mem_filter.2 ⟨ordinary_of h.1 h.2.1 hab hord, a, h.1, b, h.2.1, hab,
    left_mem_affineSpan_pair ℝ a b, right_mem_affineSpan_pair ℝ a b,
    by rw [mem_line_iff hab, C_cycle]; exact hD, ?_⟩
  have hsign : ∀ z ∈ s,
      (0 ≤ -(C a b z * C p a b) ∧ 0 ≤ C p a z * K p a e ∧ 0 ≤ C p b z * K p b e) ∨
      (-(C a b z * C p a b) ≤ 0 ∧ C p a z * K p a e ≤ 0 ∧ C p b z * K p b e ≤ 0) := by
    intro z hz
    have := h.ineq_fst hz
    have := h.ineq_snd hz
    rcases lt_trichotomy (-(C a b z * C p a b)) 0 with hN | hN | hN
    · exact Or.inr ⟨hN.le, by nlinarith, by nlinarith⟩
    · rcases hord z hz (by simpa [hD] using hN) with rfl | rfl <;> simp [C_mid, C_right, le_total]
    · exact Or.inl ⟨hN.le, by nlinarith, by nlinarith⟩
  have r : ∀ z : ℝ², -(C a b z * C p a b) = -(C p a b ^ 2) * (C a b z / C p a b) ∧
      C p a z * K p a e = C p a b * K p a e * (C p a z / C p a b) ∧
      C p b z * K p b e = -(C p a b * K p b e) * (-(C p b z) / C p a b) :=
    fun z => ⟨by field_simp, by field_simp, by field_simp⟩
  have hvec : ∀ ε δ : ℝ, ε * ε = 1 → δ * δ = 1 → ∀ z : ℝ², (![z 0, z 1, 1] : Fin 3 → ℝ) =
      (-(C p b z) / C p a b) • (![a 0, a 1, 1] : Fin 3 → ℝ) +
        (C p a z / C p a b * ε) • (ε • (![b 0, b 1, 1] : Fin 3 → ℝ)) +
          (C a b z / C p a b * δ) • (δ • (![p 0, p 1, 1] : Fin 3 → ℝ)) := by
    intro ε δ he hd z
    simp only [smul_smul, mul_assoc, he, hd, mul_one]
    ext i
    fin_cases i <;> simp <;> field_simp <;> unfold C <;> ring
  have hD2 : 0 < C p a b ^ 2 := by positivity
  rcases lt_or_gt_of_ne (mul_ne_zero hD (hg b h.2.1 (C_right a b))) with hb | hb <;>
  rcases lt_or_gt_of_ne (mul_ne_zero hD (hg a h.1 (C_mid a b))) with ha | ha <;>
  [refine ⟨-1, -1, ?_⟩; refine ⟨1, -1, ?_⟩; refine ⟨1, 1, ?_⟩; refine ⟨-1, 1, ?_⟩] <;>
  refine ⟨by norm_num, by norm_num, fun z hz => ⟨_, _, _, hvec _ _ (by norm_num) (by norm_num) z, ?_⟩⟩ <;>
  obtain ⟨_, _, _⟩ := r z <;>
  rcases hsign z hz with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
  first
  | exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩
  | exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem exists_generic (s : Finset ℝ²) (p : ℝ²) :
    ∃ e : ℝ × ℝ, ∀ x ∈ s, x ≠ p → K p x e ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (s.image (fun x : ℝ² => (x 1 - p 1) / (x 0 - p 0)))
  refine ⟨(1, t), fun x hx hxp h0 => ?_⟩
  have h0' : (x 0 - p 0) * t - (x 1 - p 1) * 1 = 0 := h0
  by_cases hx0 : x 0 = p 0
  · apply hxp
    apply ext2 hx0
    rw [hx0] at h0'
    linarith
  · apply ht
    rw [Finset.mem_image]
    refine ⟨x, hx, ?_⟩
    have hne : x 0 - p 0 ≠ 0 := sub_ne_zero.mpr hx0
    field_simp
    linarith

theorem main (s : Finset ℝ²) (hc : ¬ Collinear ℝ (s : Set ℝ²)) (p : ℝ²) (hp : p ∈ s)
    (hd : ((ordinaryLines s).filter (fun L => p ∈ L)).card = 1) :
    2 ≤ ((ordinaryLines s).filter (Att s p)).card := by
  -- the unique ordinary line through p, and its other point r
  obtain ⟨L0, hL0⟩ := Finset.card_eq_one.mp hd
  have hL : ∀ L, L ∈ ordinaryLines s ∧ p ∈ L ↔ L = L0 := by simpa [Finset.ext_iff] using hL0
  obtain ⟨hO, hpL0⟩ := (hL L0).2 rfl
  obtain ⟨x, y, hxy, hfil⟩ := Finset.card_eq_two.mp (mem_ordinaryLines.mp hO).2
  have hall : ∀ z, z ∈ s ∧ z ∈ L0 ↔ z = x ∨ z = y := by simpa [Finset.ext_iff] using hfil
  obtain ⟨r, hrp, hm⟩ : ∃ r, r ≠ p ∧ ∀ z, z ∈ s ∧ z ∈ L0 ↔ z = p ∨ z = r := by
    rcases (hall p).1 ⟨hp, hpL0⟩ with rfl | rfl
    exacts [⟨y, hxy.symm, hall⟩, ⟨x, hxy, fun z => (hall z).trans or_comm⟩]
  obtain ⟨hrs, hrL0⟩ := (hm r).2 (Or.inr rfl)
  have hR : ∀ z ∈ s, C p r z = 0 → z = p ∨ z = r := fun z hz hz0 =>
    (hm z).1 ⟨hz, affineSpan_pair_le_of_mem_of_mem hpL0 hrL0 ((mem_line_iff hrp.symm).2 hz0)⟩
  have hU : ∀ x ∈ s, x ≠ p → x ≠ r → ∃ x' ∈ s, x' ≠ p ∧ x' ≠ x ∧ C p x x' = 0 := by
    intro x hx hxp hxr
    by_contra! hno
    have := (hL _).1 ⟨ordinary_of hp hx hxp.symm (fun z hz hzl => by
      by_contra! hh; exact hno z hz hh.1 hh.2 hzl), left_mem_affineSpan_pair ℝ p x⟩
    exact ((hm x).1 ⟨hx, this ▸ right_mem_affineSpan_pair ℝ p x⟩).elim hxp hxr
  obtain ⟨x0, hx0, hx0r⟩ : ∃ x ∈ s, C p r x ≠ 0 := by
    by_contra! hno
    exact hc ((collinear_pair ℝ p r).subset fun z hz => by
      rcases hR z hz (hno z hz) with rfl | rfl <;> simp)
  have hpair : ∃ a ∈ s, ∃ b ∈ s, C p a b ≠ 0 := ⟨r, hrs, x0, hx0, hx0r⟩
  -- two maximisers (for e and -e) give two attached ordinary lines
  have fin : ∀ (e : ℝ × ℝ) (a b a' b' : ℝ²), IsMax s p e a b → IsMax s p (-e) a' b' →
      val p e a' b' < val p e a b →
      (∀ x ∈ s, C a b x = 0 → K p x e ≠ 0) → (∀ x ∈ s, C a' b' x = 0 → K p x e ≠ 0) →
      (C a b r ≠ 0 ∨ ¬ Case1 s p r) → (C a' b' r ≠ 0 ∨ ¬ Case1 s p r) →
      2 ≤ ((ordinaryLines s).filter (Att s p)).card := by
    intro e a b a' b' h1 h2 hlt hg1 hg2 hn1 hn2
    have hg2' : ∀ x ∈ s, C a' b' x = 0 → K p x (-e) ≠ 0 := fun x hx hl => by
      rw [K_neg]; exact neg_ne_zero.mpr (hg2 x hx hl)
    have o1 := good_of_max hU h1 hg1 hn1
    refine Finset.one_lt_card.2 ⟨_, attached_of h1 o1 hg1, _,
      attached_of h2 (good_of_max hU h2 hg2' hn2) hg2', fun heq => ?_⟩
    have hab : a ≠ b := by rintro rfl; exact h1.2.2.1 (C_right _ _)
    have := val_symm p a b e
    have e1 := o1 a' h2.1 ((mem_line_iff hab).1 (heq ▸ left_mem_affineSpan_pair ℝ a' b'))
    have e2 := o1 b' h2.2.1 ((mem_line_iff hab).1 (heq ▸ right_mem_affineSpan_pair ℝ a' b'))
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;>
      first | exact h2.2.2.1 (C_right _ _) | linarith
  by_cases hC1 : Case1 s p r
  · obtain ⟨⟨a1, ha1, b1, hb1, hD1, hgt⟩, ⟨a2, ha2, b2, hb2, hD2, hlt⟩⟩ := hC1
    obtain ⟨a, b, hmax⟩ := exists_isMax s p (dir p r) hpair
    obtain ⟨a', b', hmax'⟩ := exists_isMax s p (-(dir p r)) hpair
    have hv1 : 1 < val p (dir p r) a b := lt_of_lt_of_le hgt (hmax.2.2.2 a1 ha1 b1 hb1 hD1)
    have hv2 : val p (dir p r) a' b' < 1 := by
      have := hmax'.2.2.2 a2 ha2 b2 hb2 hD2
      rw [val_neg, val_neg] at this
      linarith
    have hr : ∀ a b, C p a b ≠ 0 → val p (dir p r) a b ≠ 1 → C a b r ≠ 0 :=
      fun a b hD hv h0 => hv (by
        have := val_dir p r a b hD
        rw [h0, neg_zero, zero_div] at this
        linarith)
    have hr1 := hr a b hmax.2.2.1 hv1.ne'
    have hr2 := hr a' b' hmax'.2.2.1 hv2.ne
    have gen : ∀ a b : ℝ², C p a b ≠ 0 → C a b r ≠ 0 →
        ∀ x ∈ s, C a b x = 0 → K p x (dir p r) ≠ 0 := by
      intro a b hD hr x hx hl h0
      rcases hR x hx (by rw [C_swap]; exact neg_eq_zero.2 h0) with rfl | rfl
      exacts [hD (by rwa [C_cycle] at hl), hr hl]
    exact fin (dir p r) a b a' b' hmax hmax' (by linarith) (gen a b hmax.2.2.1 hr1)
      (gen a' b' hmax'.2.2.1 hr2) (Or.inl hr1) (Or.inl hr2)
  · obtain ⟨e, he⟩ := exists_generic s p
    obtain ⟨a, b, hmax⟩ := exists_isMax s p e hpair
    obtain ⟨a', b', hmax'⟩ := exists_isMax s p (-e) hpair
    have gen : ∀ a b : ℝ², C p a b ≠ 0 → ∀ x ∈ s, C a b x = 0 → K p x e ≠ 0 :=
      fun a b hD x hx hl => he x hx (by rintro rfl; exact hD (by rwa [C_cycle] at hl))
    obtain ⟨x1, hx1, hx1p, hx1x, hx1l⟩ := hU x0 hx0 (by rintro rfl; exact hx0r (C_mid _ _))
      (by rintro rfl; exact hx0r (C_right _ _))
    have hD0 : C p x0 r ≠ 0 := by rw [C_swap]; exact neg_ne_zero.mpr hx0r
    have hD1 : C p x1 r ≠ 0 := by
      rw [C_cycle]; exact C_ne_of_line (by rwa [← C_cycle]) hx1l hx1p
    have hne : val p e x1 r ≠ val p e x0 r := fun heq => by
      have := val_fst p x0 r x1 e hD0 hD1
      rw [heq, sub_self] at this
      exact mul_ne_zero (div_ne_zero (fun h0 => hx1x (eq_of_C hD0 h0 hx1l)) hD0)
        (div_ne_zero (he r hrs hrp) (by rw [C_swap]; exact neg_ne_zero.2 hD1)) this.symm
    have hlt : val p e a' b' < val p e a b := by
      rcases lt_or_gt_of_ne hne with h0 | h0 <;> linarith [hmax.2.2.2 x1 hx1 r hrs hD1,
        hmax.2.2.2 x0 hx0 r hrs hD0, hmax'.2.2.2 x1 hx1 r hrs hD1, hmax'.2.2.2 x0 hx0 r hrs hD0,
        val_neg p x1 r e, val_neg p x0 r e, val_neg p a' b' e]
    exact fin e a b a' b' hmax hmax' hlt (gen a b hmax.2.2.1) (gen a' b' hmax'.2.2.1)
      (Or.inr hC1) (Or.inr hC1)

end OMA.KM

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1_H1_R1.H2 := by
  intro s _ hc _ _ _ _ _ _ p hp hd
  exact (OMA.KM.main s hc p hp hd).trans_eq (by congr)
