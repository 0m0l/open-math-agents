import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- gap_le, gap_le_of_mem, no_three: copied from the proved slab case of the parent tree

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- The separation condition in an arbitrary metric space. -/
def Sep {E : Type*} [MetricSpace E] (A : Finset E) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1

lemma abs_mul_nn (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : |x| * s = |x * s| := by
  rw [abs_mul, abs_of_nonneg hs]

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

lemma gap_le_of_mem {S : Finset ℝ} (hne : S.Nonempty) {c lo hi : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) :
    ((S.card : ℝ) - 1) * c ≤ hi - lo := by
  have h := gap_le hne hsep
  linarith [hlo _ (Finset.min'_mem S hne), hhi _ (Finset.max'_mem S hne)]
section Plane

variable {E : Type*} [MetricSpace E] {A : Finset E} {X Y : E → ℝ}

lemma one_le_dist (hsep : Sep A) {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    1 ≤ dist p q := by
  have h := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

lemma abs_X_le (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2) (p q : E) :
    |X p - X q| ≤ dist p q :=
  abs_le_of_sq_le_sq (by rw [hXY]; nlinarith [sq_nonneg (Y p - Y q)]) dist_nonneg

/-- Two different points do not both have three different points on one circle around them. -/
lemma no_three (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {z z' p q r : E} (hz : z ≠ z') (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : dist z p = dist z q) (h2 : dist z p = dist z r)
    (h3 : dist z' p = dist z' q) (h4 : dist z' p = dist z' r) : False := by
  have hN : 0 < (X z' - X z) ^ 2 + (Y z' - Y z) ^ 2 := by
    rw [← hXY]; have := dist_pos.mpr hz.symm; positivity
  have key : ∀ s, p ≠ s → dist z p = dist z s → dist z' p = dist z' s →
      (X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z) =
        2 * ((X p - X z) * (-(Y z' - Y z)) + (Y p - Y z) * (X z' - X z)) ∧
      ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (X p - X s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (-(Y z' - Y z)) ∧
      ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (Y p - Y s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (X z' - X z) := by
    intro s hps e1 e2
    have f1 : dist z p ^ 2 = dist z s ^ 2 := by rw [e1]
    have f2 : dist z' p ^ 2 = dist z' s ^ 2 := by rw [e2]
    rw [hXY, hXY] at f1 f2
    have f3 : (X p - X s) * (X z' - X z) + (Y p - Y s) * (Y z' - Y z) = 0 := by
      linear_combination (f1 - f2) / 2
    have g1 : ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (X p - X s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (-(Y z' - Y z)) := by
      linear_combination (X z' - X z) * f3
    have g2 : ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (Y p - Y s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (X z' - X z) := by
      linear_combination (Y z' - Y z) * f3
    refine ⟨?_, g1, g2⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z) :=
      ⟨_, rfl⟩
    rw [← ha] at g1 g2 ⊢
    have ha0 : a ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at g1 g2
      have k1 := (mul_eq_zero.mp g1).resolve_left hN.ne'
      have k2 := (mul_eq_zero.mp g2).resolve_left hN.ne'
      have k3 := hXY p s
      rw [k1, k2] at k3
      have := dist_pos.mpr hps
      nlinarith
    apply mul_left_cancel₀ ha0
    linear_combination (-((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2)) * f1 +
      a * ha + (-(X p - X s) + 2 * (X p - X z)) * g1 + (-(Y p - Y s) + 2 * (Y p - Y z)) * g2
  obtain ⟨a1, a2, a3⟩ := key q hpq h1 h3
  obtain ⟨b1, b2, b3⟩ := key r hpr h2 h4
  rw [a1] at a2 a3
  rw [b1] at b2 b3
  have k1 : X p - X q = X p - X r := mul_left_cancel₀ hN.ne' (a2.trans b2.symm)
  have k2 : Y p - Y q = Y p - Y r := mul_left_cancel₀ hN.ne' (a3.trans b3.symm)
  have k3 := hXY q r
  rw [show X q - X r = 0 by linarith, show Y q - Y r = 0 by linarith] at k3
  have := dist_pos.mpr hqr
  nlinarith


/-- One-separated distinct values in an interval are few. -/
lemma count {S : Finset E} {f : E → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi + 1)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |f p - f q|)
    (hlo : ∀ p ∈ S, lo ≤ f p) (hhi : ∀ p ∈ S, f p ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hi' : Set.InjOn f S := by
    intro p hp q hq h
    by_contra hpq
    have := hinj p hp q hq hpq
    rw [h, sub_self, abs_zero] at this
    linarith
  rw [← Finset.card_image_of_injOn hi']
  have h := gap_le_of_mem (hne.image f) (c := 1) (lo := lo) (hi := hi) (by
    intro s hs t ht hst
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact hinj p hp q hq (fun h => hst (by rw [h])))
    (fun s hs => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact hlo p hp)
    (fun s hs => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact hhi p hp)
  linarith

/-- One-separated reals in an interval are few. -/
lemma countR {S : Finset ℝ} {lo hi : ℝ} (hlh : lo ≤ hi + 1)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  linarith [gap_le_of_mem hne (c := 1) hsep hlo hhi]

/-- For points that are far along the slab the distance is almost the horizontal distance. -/
lemma dist_le_half (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {t : ℝ} {p q : E} (hY : (Y p - Y q) ^ 2 ≤ t) (hX : t ≤ |X p - X q|) :
    dist p q ≤ |X p - X q| + 1 / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hXY, ← sq_abs (X p - X q)]
  nlinarith

/-- Two viewers. If `c`, `c'` look equally far from one point that is more than `t` away along
the slab from their midpoint, then they look equally far from every such point. -/
lemma two_viewers (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t : ℝ} (ht : 0 < t) (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {z z' c c' : E} (hz : z ∈ A) (hz' : z' ∈ A) (hc : c ∈ A) (hc' : c' ∈ A)
    (h : dist z c = dist z c') (hP : 2 * t < |X c + X c' - 2 * X z|)
    (hP' : 2 * t < |X c + X c' - 2 * X z'|) : dist z' c = dist z' c' := by
  by_contra hne
  have h1 := hsep z' c z' c' hz' hc hz' hc' hne
  have e1 : dist z c ^ 2 = dist z c' ^ 2 := by rw [h]
  rw [hXY, hXY] at e1
  have e2 : (X c - X c') * (X c + X c' - 2 * X z) = (Y z - Y c') ^ 2 - (Y z - Y c) ^ 2 := by
    linear_combination e1
  have k1 : |X c - X c'| * |X c + X c' - 2 * X z| ≤ t := by
    rw [← abs_mul, e2]
    exact abs_le.mpr ⟨by linarith [hY z hz c hc, sq_nonneg (Y z - Y c')],
      by linarith [hY z hz c' hc', sq_nonneg (Y z - Y c)]⟩
  have k2 : |X c - X c'| ≤ 1 / 2 := by
    by_contra hcon
    have := mul_lt_mul'' (not_le.mp hcon) hP (by norm_num) (by linarith)
    linarith
  have s1 : |X c + X c' - 2 * X z'| ≤ dist z' c + dist z' c' := by
    have a1 := abs_X_le hXY z' c
    have a2 := abs_X_le hXY z' c'
    rw [abs_sub_comm] at a1 a2
    have a3 := abs_add_le (X c - X z') (X c' - X z')
    rw [show X c - X z' + (X c' - X z') = X c + X c' - 2 * X z' by ring] at a3
    linarith
  have hs : 0 < dist z' c + dist z' c' := by linarith
  have k3 : |dist z' c - dist z' c'| * (dist z' c + dist z' c') ≤
      |X c - X c'| * |X c + X c' - 2 * X z'| + t := by
    rw [abs_mul_nn _ hs.le, show (dist z' c - dist z' c') * (dist z' c + dist z' c') =
      (X c - X c') * (X c + X c' - 2 * X z') + ((Y z' - Y c) ^ 2 - (Y z' - Y c') ^ 2) by
        linear_combination hXY z' c - hXY z' c', ← abs_mul]
    refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
    exact abs_le.mpr ⟨by linarith [hY z' hz' c' hc', sq_nonneg (Y z' - Y c)],
      by linarith [hY z' hz' c hc, sq_nonneg (Y z' - Y c')]⟩
  have k4 := mul_le_mul_of_nonneg_right k2 (abs_nonneg (X c + X c' - 2 * X z'))
  have k5 := mul_le_mul_of_nonneg_right h1 hs.le
  linarith

/-- Points of a box of length `2 t`, seen from two far points: at most two on each circle. -/
lemma near_card (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t : ℝ} (ht : 0 < t) (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {N : Finset E} (hNA : N ⊆ A) {μ : ℝ} (hN : ∀ p ∈ N, |X p - μ| ≤ t)
    {e e' : E} (he : e ∈ A) (he' : e' ∈ A) (hee : e ≠ e')
    (h1 : 2 * t < |X e - μ|) (h2 : 2 * t < |X e' - μ|) : (N.card : ℝ) ≤ 4 * t + 3 := by
  classical
  have hP : ∀ z, 2 * t < |X z - μ| → ∀ p ∈ N, ∀ q ∈ N, 2 * t < |X p + X q - 2 * X z| := by
    intro z hz p hp q hq
    have a1 := abs_le.mp (hN p hp)
    have a2 := abs_le.mp (hN q hq)
    rcases lt_abs.mp hz with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  have hfib := Finset.card_le_mul_card_image (f := fun p => dist e p) N 2 (by
    intro r _
    by_contra hcon
    obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcon)
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp hs
    have g1 : dist e p = dist e q := hp'.trans hq'.symm
    have g2 : dist e p = dist e s := hp'.trans hs'.symm
    exact no_three hXY hee hpq hps hqs g1 g2
      (two_viewers hXY hsep ht hY he he' (hNA hp) (hNA hq) g1 (hP e h1 p hp q hq) (hP e' h2 p hp q hq))
      (two_viewers hXY hsep ht hY he he' (hNA hp) (hNA hs) g2 (hP e h1 p hp s hs) (hP e' h2 p hp s hs)))
  have himg := countR (S := N.image (fun p => dist e p)) (lo := |X e - μ| - t)
    (hi := |X e - μ| + t + 1 / 2) (by linarith)
    (by
      intro s hs r hr hsr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact hsep e p e q he (hNA hp) he (hNA hq) hsr)
    (by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      have a1 := abs_sub_abs_le_abs_sub (X e - μ) (X p - μ)
      rw [show X e - μ - (X p - μ) = X e - X p by ring] at a1
      show _ ≤ dist e p
      linarith [hN p hp, abs_X_le hXY e p])
    (by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      have a1 := abs_sub_abs_le_abs_sub (X e - μ) (X p - μ)
      have a2 := abs_sub (X e - μ) (X p - μ)
      rw [show X e - μ - (X p - μ) = X e - X p by ring] at a1 a2
      have a3 := dist_le_half hXY (hY e he p (hNA hp)) (by linarith [hN p hp])
      show dist e p ≤ _
      linarith [hN p hp])
  have : (N.card : ℝ) ≤ 2 * (N.image (fun p => dist e p)).card := by exact_mod_cast hfib
  linarith

/-- If all points lie near the two ends of the slab, there are few distances. -/
lemma ends_few (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t w : ℝ} (hw : 0 ≤ w) (hwt : w ^ 2 = t)
    (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) {u v : E} (hlen : D - 1 ≤ X v - X u)
    (hlow : ∀ p ∈ A, X u - 1 ≤ X p) (hhigh : ∀ p ∈ A, X p ≤ X v + 1)
    {L L₁ L₂ : ℝ} (h01 : 0 ≤ L₁) (h02 : 0 ≤ L₂) (hL1 : L₁ ≤ L) (hL2 : L₂ ≤ L)
    (hcov : ∀ p ∈ A, X p - X u ≤ L₁ ∨ X v - X p ≤ L₂) :
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) ≤ L + L₁ + L₂ + w + 3 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ((A ×ˢ A).filter (fun x => x.1 ≠ x.2)).image (fun x => dist x.1 x.2) :=
    ⟨_, rfl⟩
  have hmem : ∀ d ∈ S, ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q := by
    intro d hd
    rw [hS] at hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact ⟨x.1, h1, x.2, h2, hne, rfl⟩
  have hSe : { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } = (S : Set ℝ) := by
    ext d
    refine ⟨?_, fun h => hmem d h⟩
    rintro ⟨p, hp, q, hq, hne, rfl⟩
    rw [hS]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩, rfl⟩)
  rw [hSe, Set.ncard_coe_finset]
  have hSs : ∀ s ∈ S, ∀ r ∈ S, s ≠ r → 1 ≤ |s - r| := by
    intro s hs r hr hsr
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hmem s hs
    obtain ⟨p', hp', q', hq', _, rfl⟩ := hmem r hr
    exact hsep p q p' q' hp hq hp' hq' hsr
  have hup : ∀ p ∈ A, ∀ q ∈ A, |X p - X q| ≤ L + 1 → dist p q ≤ L + 1 + w := by
    intro p hp q hq h
    apply le_of_sq_le_sq _ (by linarith)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h1
    rw [hXY]
    nlinarith [hY p hp q hq, mul_nonneg (show 0 ≤ L + 1 by linarith) hw]
  have key : ∀ d ∈ S, d ≤ L + 1 + w ∨ D - 1 - L₁ - L₂ ≤ d := by
    intro d hd
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hmem d hd
    have a1 := hlow p hp
    have a2 := hlow q hq
    have a3 := hhigh p hp
    have a4 := hhigh q hq
    have a5 := abs_X_le hXY p q
    rcases hcov p hp with h | h <;> rcases hcov q hq with h' | h'
    · exact Or.inl (hup p hp q hq (abs_le.mpr ⟨by linarith, by linarith⟩))
    · exact Or.inr (by linarith [neg_le_abs (X p - X q)])
    · exact Or.inr (by linarith [le_abs_self (X p - X q)])
    · exact Or.inl (hup p hp q hq (abs_le.mpr ⟨by linarith, by linarith⟩))
  have c1 := countR (S := S.filter (fun d => d ≤ L + 1 + w)) (lo := 1) (hi := L + 1 + w) (by linarith)
    (fun s hs r hr => hSs s (Finset.mem_filter.mp hs).1 r (Finset.mem_filter.mp hr).1)
    (fun s hs => by
      obtain ⟨p, hp, q, hq, hne, rfl⟩ := hmem s (Finset.mem_filter.mp hs).1
      exact one_le_dist hsep hp hq hne)
    (fun s hs => (Finset.mem_filter.mp hs).2)
  have c2 := countR (S := S.filter (fun d => ¬ d ≤ L + 1 + w)) (lo := D - 1 - L₁ - L₂) (hi := D)
    (by linarith)
    (fun s hs r hr => hSs s (Finset.mem_filter.mp hs).1 r (Finset.mem_filter.mp hr).1)
    (fun s hs => (key s (Finset.mem_filter.mp hs).1).resolve_left (Finset.mem_filter.mp hs).2)
    (fun s hs => by
      obtain ⟨p, hp, q, hq, hne, rfl⟩ := hmem s (Finset.mem_filter.mp hs).1
      exact hD p hp q hq)
  have c3 : ((S.filter (fun d => d ≤ L + 1 + w)).card : ℝ) +
      (S.filter (fun d => ¬ d ≤ L + 1 + w)).card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun d => d ≤ L + 1 + w)
  linarith

/-- From an end of the slab, all points at horizontal distance at least `t + 1` have
different distances. -/
lemma end_inj (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t w ν : ℝ} (ht : 40 ≤ t) (hw : 0 ≤ w) (hwt : w ^ 2 = t) (hν : ν = 25 * t)
    (hcard : (A.card : ℝ) = ν)
    (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDn : ν - 2 ≤ D)
    (hdense : ν ≤ 2 * ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ))
    (hline : ∀ c c' : E, c ≠ c' → ∀ B ⊆ A, (∀ z ∈ B, dist z c = dist z c') →
      25 * (B.card : ℝ) < 19 * ν)
    {u v : E} (hu : u ∈ A) (hv : v ∈ A) (hlen : D - 1 ≤ X v - X u)
    (hlow : ∀ p ∈ A, X u - 1 ≤ X p) (hhigh : ∀ p ∈ A, X p ≤ X v + 1)
    {c c' : E} (hc : c ∈ A) (hc' : c' ∈ A) (h1 : t + 1 ≤ X c - X u) (h2 : t + 1 ≤ X c' - X u)
    (h : dist u c = dist u c') : c = c' := by
  classical
  by_contra hne
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (X c + X c') / 2 := ⟨_, rfl⟩
  have hwt' : 4 * w ≤ t + 4 := by nlinarith [sq_nonneg (w - 2)]
  have hfar : ∀ z ∈ A, t < |X z - μ| → dist z c = dist z c' := by
    intro z hz hzμ
    refine two_viewers hXY hsep (by linarith) hY hu hz hc hc' h ?_ ?_
    · exact lt_abs.mpr (Or.inl (by linarith))
    · rw [show X c + X c' - 2 * X z = -(2 * (X z - μ)) by rw [hμ]; ring, abs_neg, abs_mul, abs_two]
      linarith
  have hB := hline c c' hne (A.filter (fun z => ¬ |X z - μ| ≤ t)) (Finset.filter_subset _ _)
    (fun z hz => hfar z (Finset.mem_filter.mp hz).1 (not_le.mp (Finset.mem_filter.mp hz).2))
  have hsum : ((A.filter (fun z => |X z - μ| ≤ t)).card : ℝ) +
      (A.filter (fun z => ¬ |X z - μ| ≤ t)).card = A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun z => |X z - μ| ≤ t)
  -- two different points far from the box
  obtain ⟨e, he, e', he', hee, k1, k2⟩ : ∃ e ∈ A, ∃ e' ∈ A, e ≠ e' ∧
      2 * t < |X e - μ| ∧ 2 * t < |X e' - μ| := by
    have huv : u ≠ v := by rintro rfl; linarith
    rcases le_total (μ - X u) ((X v - X u) / 2) with hm | hm
    · have kv : 2 * t < |X v - μ| := lt_abs.mpr (Or.inl (by linarith))
      by_cases hu2 : 2 * t < |X u - μ|
      · exact ⟨u, hu, v, hv, huv, hu2, kv⟩
      have hu3 := (abs_le.mp (not_lt.mp hu2)).1
      by_contra hcon
      push Not at hcon
      have := ends_few hXY hsep hw hwt hY hD hlen hlow hhigh (L := 4 * t) (L₁ := 4 * t) (L₂ := 0)
        (by linarith) le_rfl le_rfl (by linarith) (by
          intro p hp
          by_contra h'
          push Not at h'
          have hvp : v ≠ p := by rintro rfl; linarith [h'.2]
          have := hcon v hv p hp hvp kv
          linarith [le_abs_self (X p - μ), h'.1])
      linarith
    · have ku : 2 * t < |X u - μ| := lt_abs.mpr (Or.inr (by linarith))
      by_cases hv2 : 2 * t < |X v - μ|
      · exact ⟨u, hu, v, hv, huv, ku, hv2⟩
      have hv3 := (abs_le.mp (not_lt.mp hv2)).2
      by_contra hcon
      push Not at hcon
      have := ends_few hXY hsep hw hwt hY hD hlen hlow hhigh (L := 4 * t) (L₁ := 0) (L₂ := 4 * t)
        le_rfl (by linarith) (by linarith) le_rfl (by
          intro p hp
          by_contra h'
          push Not at h'
          have hup : u ≠ p := by rintro rfl; linarith [h'.1]
          have := hcon u hu p hp hup ku
          linarith [neg_le_abs (X p - μ), h'.2])
      linarith
  have hN := near_card hXY hsep (by linarith) hY (N := A.filter (fun z => |X z - μ| ≤ t))
    (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2) he he' hee k1 k2
  linarith

/-- Points not nearer to the end `u` than `m`. -/
lemma vantage (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t : ℝ} (ht : 40 ≤ t)
    (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    {u m : E} (hu : u ∈ A) (hm : m ∈ A) (hlow : ∀ p ∈ A, X u - 1 ≤ X p)
    (hinj : ∀ c ∈ A, ∀ c' ∈ A, t + 1 ≤ X c - X u → t + 1 ≤ X c' - X u →
      dist u c = dist u c' → c = c')
    (hmu : t + 2 < X m - X u) :
    ((A.filter (fun p => dist u m ≤ dist u p)).card : ℝ) ≤ D - dist u m + 1 := by
  have hfar : ∀ p ∈ A, dist u m ≤ dist u p → t + 1 ≤ X p - X u := by
    intro p hp h
    by_contra hcon
    have a1 := abs_X_le hXY u m
    have a2 := neg_le_abs (X u - X m)
    have a3 : (t + 2) ^ 2 ≤ dist u p ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a4 : (X p - X u) ^ 2 ≤ (t + 1) ^ 2 :=
      sq_le_sq' (by linarith [hlow p hp]) (not_le.mp hcon).le
    nlinarith [hXY u p, hY u hu p hp]
  refine count (f := fun p => dist u p) (by linarith [hD u hu m hm]) ?_
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hD u hu p (Finset.mem_filter.mp hp).1)
  intro p hp q hq hpq
  obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
  exact hsep u p u q hu hp hu hq
    (fun h => hpq (hinj p hp q hq (hfar p hp hp') (hfar q hq hq') h))

/-- The slab case with ordered ends. -/
lemma slab_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {t w ν : ℝ} (ht : 40 ≤ t) (hw : 0 ≤ w) (hwt : w ^ 2 = t) (hν : ν = 25 * t)
    (hcard : (A.card : ℝ) = ν)
    (hY : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ t)
    {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDn : ν - 2 ≤ D) (hlt : D < ν - 1)
    (hdense : ν ≤ 2 * ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ))
    (hline : ∀ c c' : E, c ≠ c' → ∀ B ⊆ A, (∀ z ∈ B, dist z c = dist z c') →
      25 * (B.card : ℝ) < 19 * ν)
    {u v : E} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v = D) (hle : X u ≤ X v) : False := by
  classical
  have hwt' : 4 * w ≤ t + 4 := by nlinarith [sq_nonneg (w - 2)]
  have hlen : D - 1 ≤ X v - X u := by
    have h1 := hXY u v
    rw [huv] at h1
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith [hY u hu v hv]
  have hXD : ∀ p ∈ A, ∀ q ∈ A, |X p - X q| ≤ D := fun p hp q hq =>
    le_trans (abs_X_le hXY p q) (hD p hp q hq)
  have hlow : ∀ p ∈ A, X u - 1 ≤ X p := fun p hp => by
    linarith [(abs_le.mp (hXD v hv p hp)).2]
  have hhigh : ∀ p ∈ A, X p ≤ X v + 1 := fun p hp => by
    linarith [(abs_le.mp (hXD p hp u hu)).2]
  obtain ⟨m, hm, m1, m2⟩ : ∃ m ∈ A, t + 2 < X m - X u ∧ t + 2 < X v - X m := by
    by_contra hcon
    push Not at hcon
    have := ends_few hXY hsep hw hwt hY hD hlen hlow hhigh (L := t + 2) (L₁ := t + 2) (L₂ := t + 2)
      (by linarith) (by linarith) le_rfl le_rfl (by
        intro p hp
        by_contra h'
        push Not at h'
        linarith [hcon p hp h'.1, h'.2])
    linarith
  have c1 := vantage hXY hsep ht hY hD hu hm hlow
    (fun c hc c' hc' h1 h2 h => end_inj hXY hsep ht hw hwt hν hcard hY hD hDn hdense hline hu hv
      hlen hlow hhigh hc hc' h1 h2 h) m1
  have hXY' : ∀ p q, dist p q ^ 2 = (-X p - -X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q; rw [hXY]; ring
  have hlen' : D - 1 ≤ -X u - -X v := by linarith
  have hlow' : ∀ p ∈ A, -X v - 1 ≤ -X p := fun p hp => by linarith [hhigh p hp]
  have hhigh' : ∀ p ∈ A, -X p ≤ -X u + 1 := fun p hp => by linarith [hlow p hp]
  have c2 := vantage (X := fun p => -X p) (Y := Y) hXY' hsep ht hY hD hv hm hlow'
    (fun c hc c' hc' h1 h2 h => end_inj (X := fun p => -X p) (Y := Y) hXY' hsep ht hw hwt hν hcard
      hY hD hDn hdense hline hv hu hlen' hlow' hhigh' hc hc' h1 h2 h) (by linarith)
  have d1 := dist_le_half hXY (hY u hu m hm) (by linarith [neg_le_abs (X u - X m)])
  have d2 := dist_le_half hXY (hY v hv m hm) (by linarith [le_abs_self (X v - X m)])
  rw [abs_of_neg (by linarith)] at d1
  rw [abs_of_pos (by linarith)] at d2
  have hcov : A ⊆ A.filter (fun p => dist u m ≤ dist u p) ∪ A.filter (fun p => dist v m ≤ dist v p) := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    have g1 := hcon.1 hp
    have g2 := hcon.2 hp
    have f1 := hsep u m u p hu hm hu hp g1.ne'
    have f2 := hsep v m v p hv hm hv hp g2.ne'
    rw [abs_of_pos (by linarith)] at f1 f2
    have f3 := dist_triangle u p v
    rw [dist_comm p v] at f3
    linarith [(abs_le.mp (hXD v hv u hu)).2]
  have hint : m ∈ A.filter (fun p => dist u m ≤ dist u p) ∩ A.filter (fun p => dist v m ≤ dist v p) :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hm, le_rfl⟩, Finset.mem_filter.mpr ⟨hm, le_rfl⟩⟩
  have i1 := Finset.card_pos.mpr ⟨m, hint⟩
  have i2 := Finset.card_le_card hcov
  have i3 := Finset.card_union_add_card_inter (A.filter (fun p => dist u m ≤ dist u p))
    (A.filter (fun p => dist v m ≤ dist v p))
  have i4 : (A.card : ℝ) + 1 ≤ (A.filter (fun p => dist u m ≤ dist u p)).card +
      (A.filter (fun p => dist v m ≤ dist v p)).card := by
    have : A.card + 1 ≤ (A.filter (fun p => dist u m ≤ dist u p)).card +
      (A.filter (fun p => dist v m ≤ dist v p)).card := by omega
    exact_mod_cast this
  have i5 := dist_triangle u m v
  rw [dist_comm m v] at i5
  linarith

end Plane

open scoped EuclideanGeometry

lemma dist_sq_coords (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Rotated coordinates: `a * p 0 + b * p 1` is the coordinate in direction (a, b). -/
lemma dist_sq_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p q : ℝ²) :
    dist p q ^ 2 = ((b * p 0 - a * p 1) - (b * q 0 - a * q 1)) ^ 2 +
      ((a * p 0 + b * p 1) - (a * q 0 + b * q 1)) ^ 2 := by
  rw [dist_sq_coords]
  linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * hab

lemma dist_le_diam (A : Finset ℝ²) : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) :=
  fun _ hp _ hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

/-- The bisector of two different points is a line. -/
lemma bisector_collinear {c c' : ℝ²} (hne : c ≠ c') {B : Finset ℝ²}
    (hB : ∀ z ∈ B, dist z c = dist z c') : Collinear ℝ (B : Set ℝ²) := by
  have hN : (c 0 - c' 0) ^ 2 + (c 1 - c' 1) ^ 2 ≠ 0 := by
    rw [← dist_sq_coords]; exact pow_ne_zero 2 (dist_ne_zero.mpr hne)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[(c 0 + c' 0) / 2, (c 1 + c' 1) / 2], !₂[-(c 1 - c' 1), c 0 - c' 0], fun z hz => ?_⟩
  have h : dist z c ^ 2 = dist z c' ^ 2 := by rw [hB z hz]
  rw [dist_sq_coords, dist_sq_coords] at h
  refine ⟨((z 1 - (c 1 + c' 1) / 2) * (c 0 - c' 0) - (z 0 - (c 0 + c' 0) / 2) * (c 1 - c' 1)) /
    ((c 0 - c' 0) ^ 2 + (c 1 - c' 1) ^ 2), ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    field_simp
    linear_combination (-(c 0 - c' 0)) * h
  · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    linear_combination (-(c 1 - c' 1)) * h

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 1000] with n hn A hcard hsep hdense hwin hline hs
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, b, hab, hs⟩ := hs
  by_contra hlt
  have hlt := not_le.mp hlt
  have hw0 : 0 ≤ Real.sqrt n / 5 := by positivity
  have hwsq : (Real.sqrt n / 5) ^ 2 = n / 25 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2)
    (hne.product hne)
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hdiam : dist u v = Metric.diam (A : Set ℝ²) :=
    le_antisymm (dist_le_diam A u hu v hv)
      (Metric.diam_le_of_forall_dist_le dist_nonneg
        (fun p hp q hq => hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)))
  have hY : ∀ p ∈ A, ∀ q ∈ A,
      ((a * p 0 + b * p 1) - (a * q 0 + b * q 1)) ^ 2 ≤ (n : ℝ) / 25 := by
    intro p hp q hq
    rw [← hwsq, ← sq_abs, show a * p 0 + b * p 1 - (a * q 0 + b * q 1) =
      a * (p 0 - q 0) + b * (p 1 - q 1) by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs p hp q hq) 2
  have hl : ∀ c c' : ℝ², c ≠ c' → ∀ B ⊆ A, (∀ z ∈ B, dist z c = dist z c') →
      25 * (B.card : ℝ) < 19 * n := fun c c' hne B hB h => by
    exact_mod_cast hline B hB (bisector_collinear hne h)
  have hd : (n : ℝ) ≤ 2 * ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) := by
    exact_mod_cast hdense
  have hc : (A.card : ℝ) = n := by exact_mod_cast hcard
  rcases le_total (b * u 0 - a * u 1) (b * v 0 - a * v 1) with h | h
  · exact slab_false (dist_sq_rot hab) hsep (by linarith) hw0 hwsq (by ring) hc hY (dist_le_diam A)
      hwin hlt hd hl hu hv hdiam h
  · exact slab_false (dist_sq_rot hab) hsep (by linarith) hw0 hwsq (by ring) hc hY (dist_le_diam A)
      hwin hlt hd hl hv hu (by rw [dist_comm, hdiam]) h
