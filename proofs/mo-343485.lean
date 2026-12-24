import OMAStatements.S_mo_343485
import Mathlib

open scoped ContDiff

namespace OMA.W3007

open OMA.S_mo_343485

theorem sign_sq (s : Sign) : (s : ℝ) ^ 2 = 1 := by
  rcases s.2 with h | h <;> rw [h] <;> norm_num

theorem circ_sq (r : Circle) : (r : ℂ).re ^ 2 + (r : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe r
  rw [Complex.normSq_apply] at this
  nlinarith [this]

theorem action_eq (s d : ℝ) (r : ℂ) (w z a b c : ℝ) (p : Point) :
    action (s, d, r, w, z, a, b, c) p =
      (s * u p, s * (v p + w * (r.re * x p - d * r.im * y p) + z * (r.im * x p + d * r.re * y p)
        + (w ^ 2 + z ^ 2) / 2 * u p) + c,
       r.re * x p - d * r.im * y p + w * u p + a,
       r.im * x p + d * r.re * y p + z * u p + b) := rfl

theorem coords_eq (k : Parameters) : coordinates k =
    ((k.1 : ℝ), (k.2.1 : ℝ), (k.2.2.1 : ℂ), k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1,
      k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2) := rfl

theorem metric_eq (p q : Point) : metric p q =
    p.1 * q.2.1 + p.2.1 * q.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2 := rfl

theorem pt_ext (p : Point) : p = (u p, v p, x p, y p) := rfl

theorem action_u (k : Parameters) (p : Point) :
    u (action (coordinates k) p) = (k.1 : ℝ) * u p := rfl

theorem action_mem (k : Parameters) (p : Event) : action (coordinates k) p ∈ slab := by
  have hp := p.2
  simp only [slab, Set.mem_ofPred_eq, Set.mem_Ioo] at hp ⊢
  rw [action_u]
  rcases k.1.2 with h | h <;> rw [h] <;> constructor <;> linarith [hp.1, hp.2]

theorem action_metric (k : Parameters) (p q : Point) :
    metric (action (coordinates k) p - action (coordinates k) 0)
      (action (coordinates k) q - action (coordinates k) 0) = metric p q := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hs := sign_sq s
  have hd := sign_sq d
  have hr := circ_sq r
  rw [coords_eq]
  simp only [action_eq, metric_eq, u, v, x, y, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero]
  set S := (s : ℝ)
  set D := (d : ℝ)
  set re := (r : ℂ).re
  set im := (r : ℂ).im
  linear_combination
    (-D*im*p.1*q.2.2.2*w - D*im*p.2.2.2*q.1*w + D*p.1*q.2.2.2*re*z + D*p.2.2.2*q.1*re*z
      + im*p.1*q.2.2.1*z + im*p.2.2.1*q.1*z + p.1*q.1*w^2 + p.1*q.1*z^2 + p.1*q.2.1
      + p.1*q.2.2.1*re*w + p.2.1*q.1 + p.2.2.1*q.1*re*w) * hs
    + (-p.2.2.2*q.2.2.2*(im^2 + re^2)) * hd + (-p.2.2.1*q.2.2.1 - p.2.2.2*q.2.2.2) * hr

theorem action_interval (k : Parameters) (p q : Point) :
    interval (action (coordinates k) p) (action (coordinates k) q) = interval p q := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hs := sign_sq s
  have hd := sign_sq d
  have hr := circ_sq r
  rw [coords_eq]
  simp only [interval, action_eq, metric_eq, u, v, x, y, Prod.fst_sub, Prod.snd_sub]
  set S := (s : ℝ)
  set D := (d : ℝ)
  set re := (r : ℂ).re
  set im := (r : ℂ).im
  linear_combination
    ((p.1 - q.1)*(-2*D*im*p.2.2.2*w + 2*D*im*q.2.2.2*w + 2*D*p.2.2.2*re*z - 2*D*q.2.2.2*re*z
      + 2*im*p.2.2.1*z - 2*im*q.2.2.1*z + p.1*w^2 + p.1*z^2 + 2*p.2.1 + 2*p.2.2.1*re*w
      - q.1*w^2 - q.1*z^2 - 2*q.2.1 - 2*q.2.2.1*re*w)) * hs
    + (-(im^2 + re^2)*(p.2.2.2 - q.2.2.2)^2) * hd
    + (-p.2.2.1^2 + 2*p.2.2.1*q.2.2.1 - p.2.2.2^2 + 2*p.2.2.2*q.2.2.2 - q.2.2.1^2
      - q.2.2.2^2) * hr

end OMA.W3007

namespace OMA.W3007

open OMA.S_mo_343485

/-- The explicit inverse of an action. -/
noncomputable def invR (S D re im w z a b c : ℝ) (t : Point) : Point :=
  let U := S * t.1
  let X := t.2.2.1 - w * U - a
  let Y := t.2.2.2 - z * U - b
  (U, S * (t.2.1 - c) - w * X - z * Y - (w ^ 2 + z ^ 2) / 2 * U, re * X + im * Y,
    D * (-im * X + re * Y))

theorem act_inv (S D : ℝ) (r : ℂ) (w z a b c : ℝ) (hs : S ^ 2 = 1) (hd : D ^ 2 = 1)
    (hr : r.re ^ 2 + r.im ^ 2 = 1) (p : Point) :
    action (S, D, r, w, z, a, b, c) (invR S D r.re r.im w z a b c p) = p := by
  rw [action_eq]
  simp only [invR, u, v, x, y]
  set re := r.re
  set im := r.im
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linear_combination (p.1) * hs + (0) * hd + (0) * hr
  · linear_combination (-D^2*im^2*p.1*w^2 + 2*D^2*im*p.1*re*w*z - D^2*p.1*re^2*z^2 - c - im^2*p.1*z^2 - 2*im*p.1*re*w*z - p.1*re^2*w^2 + p.1*w^2 + p.1*z^2 + p.2.1) * hs + (S*im^2*(-a*w + p.2.2.1*w) + S*im*re*(a*z + b*w - p.2.2.1*z - p.2.2.2*w) + S*re^2*(-b*z + p.2.2.2*z) - im^2*p.1*w^2 + 2*im*p.1*re*w*z - p.1*re^2*z^2) * hd + (S*(-a*w - b*z + p.2.2.1*w + p.2.2.2*z) - p.1*w^2 - p.1*z^2) * hr
  · linear_combination (0) * hs + (-S*im^2*p.1*w + S*im*p.1*re*z + im^2*(-a + p.2.2.1) + im*re*(b - p.2.2.2)) * hd + (-S*p.1*w - a + p.2.2.1) * hr
  · linear_combination (0) * hs + (S*im*p.1*re*w - S*p.1*re^2*z + im*re*(a - p.2.2.1) + re^2*(-b + p.2.2.2)) * hd + (-S*p.1*z - b + p.2.2.2) * hr

theorem inv_act (S D : ℝ) (r : ℂ) (w z a b c : ℝ) (hs : S ^ 2 = 1) (hd : D ^ 2 = 1)
    (hr : r.re ^ 2 + r.im ^ 2 = 1) (p : Point) :
    invR S D r.re r.im w z a b c (action (S, D, r, w, z, a, b, c) p) = p := by
  rw [action_eq]
  simp only [invR, u, v, x, y]
  set re := r.re
  set im := r.im
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linear_combination (p.1) * hs + (0) * hd + (0) * hr
  · linear_combination (-D*im*p.2.2.2*w + D*p.2.2.2*re*z + im*p.2.2.1*z + p.1*w^2 + p.1*z^2 + p.2.1 + p.2.2.1*re*w) * hs + (0) * hd + (0) * hr
  · linear_combination (-im*p.1*z - p.1*re*w) * hs + (0) * hd + (p.2.2.1) * hr
  · linear_combination (D*im*p.1*w - D*p.1*re*z) * hs + (im^2*p.2.2.2 + p.2.2.2*re^2) * hd + (p.2.2.2) * hr

theorem action_bij (k : Parameters) :
    Function.Bijective (fun p : Event => (⟨action (coordinates k) p, action_mem k p⟩ : Event)) := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hs := sign_sq s
  have hd := sign_sq d
  have hr := circ_sq r
  constructor
  · intro p q hpq
    have h : action ((s : ℝ), (d : ℝ), (r : ℂ), w, z, a, b, c) p =
        action ((s : ℝ), (d : ℝ), (r : ℂ), w, z, a, b, c) q := congrArg Subtype.val hpq
    have h2 := congrArg (invR s d (r : ℂ).re (r : ℂ).im w z a b c) h
    rw [inv_act _ _ _ _ _ _ _ _ hs hd hr, inv_act _ _ _ _ _ _ _ _ hs hd hr] at h2
    exact Subtype.ext h2
  · intro t
    have hmem : invR s d (r : ℂ).re (r : ℂ).im w z a b c t ∈ slab := by
      have ht := t.2
      simp only [slab, Set.mem_ofPred_eq, Set.mem_Ioo, u] at ht ⊢
      simp only [invR]
      rcases s.2 with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    exact act_inv _ _ _ _ _ _ _ _ hs hd hr t

/-- The isometry attached to parameters. -/
noncomputable def toIso (k : Parameters) : GlobalIsometry :=
  ⟨fun p => ⟨action (coordinates k) p, action_mem k p⟩, action_bij k,
    fun p q => action_interval k p q⟩

end OMA.W3007

namespace OMA.W3007

open OMA.S_mo_343485

theorem metric_add_left (p p' q : Point) : metric (p + p') q = metric p q + metric p' q := by
  simp only [metric_eq, Prod.fst_add, Prod.snd_add]; ring

theorem metric_sub_left (p p' q : Point) : metric (p - p') q = metric p q - metric p' q := by
  simp only [metric_eq, Prod.fst_sub, Prod.snd_sub]; ring

theorem metric_smul_left (c : ℝ) (p q : Point) : metric (c • p) q = c * metric p q := by
  simp only [metric_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem polar (z w : Point) :
    2 * metric z w = metric z z + metric w w - metric (z - w) (z - w) := by
  simp only [metric_eq, Prod.fst_sub, Prod.snd_sub]; ring

theorem mem_slab_iff (p : Point) : p ∈ slab ↔ -1 < p.1 ∧ p.1 < 1 := Iff.rfl

theorem probe0 : (probe 0 : Point) = ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) := rfl
theorem probe1 : (probe 1 : Point) = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) := rfl
theorem probe2 : (probe 2 : Point) = ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) := rfl
theorem probe3 : (probe 3 : Point) = ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) := rfl
theorem probe4 : (probe 4 : Point) = ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := rfl

theorem affine_lemma (c l : ℝ)
    (hinto : ∀ t, -1 < t → t < 1 → -1 < c + l * t ∧ c + l * t < 1)
    (honto : ∀ s, -1 < s → s < 1 → ∃ t, -1 < t ∧ t < 1 ∧ c + l * t = s) :
    c = 0 ∧ (l = 1 ∨ l = -1) := by
  have hc := hinto 0 (by norm_num) (by norm_num)
  simp only [mul_zero, add_zero] at hc
  have hl1 : l ^ 2 ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hl0 : l ≠ 0 := by intro h; rw [h] at hcon; norm_num at hcon
    have ht2 : (1 / l) ^ 2 < 1 := by
      rw [div_pow, one_pow, div_lt_one (by positivity)]; exact hcon
    have hta : -1 < 1 / l ∧ 1 / l < 1 := by
      constructor <;> nlinarith [sq_nonneg (1 / l + 1), sq_nonneg (1 / l - 1)]
    have h1 := hinto (1 / l) hta.1 hta.2
    have h2 := hinto (-(1 / l)) (by linarith [hta.2]) (by linarith [hta.1])
    have e1 : l * (1 / l) = 1 := by field_simp
    have e2 : l * (-(1 / l)) = -1 := by rw [mul_neg, e1]
    rw [e1] at h1
    rw [e2] at h2
    linarith [h1.2, h2.1]
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨t, ht1, ht2, ht⟩ := honto (1 + c) (by linarith) (by linarith)
      have : l * t = 1 := by linarith
      have : (l * t) ^ 2 = 1 := by rw [this]; norm_num
      have htt : t ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg l, sq_nonneg t]
    · obtain ⟨t, ht1, ht2, ht⟩ := honto (-1 + c) (by linarith) (by linarith)
      have : l * t = -1 := by linarith
      have : (l * t) ^ 2 = 1 := by rw [this]; norm_num
      have htt : t ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg l, sq_nonneg t]
  refine ⟨hc0, ?_⟩
  have hl2 : l ^ 2 = 1 := by
    by_contra hne
    have hlt : l ^ 2 < 1 := lt_of_le_of_ne hl1 hne
    obtain ⟨t, ht1, ht2, ht⟩ := honto ((1 + l ^ 2) / 2) (by nlinarith [sq_nonneg l])
      (by nlinarith)
    rw [hc0, zero_add] at ht
    have htt : t ^ 2 < 1 := by nlinarith
    have h3 : ((1 + l ^ 2) / 2) ^ 2 = l ^ 2 * t ^ 2 := by rw [← ht]; ring
    nlinarith [sq_nonneg (1 - l ^ 2), sq_nonneg l, mul_le_mul_of_nonneg_left htt.le (sq_nonneg l)]
  have : (l - 1) * (l + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

end OMA.W3007

namespace OMA.W3007

open OMA.S_mo_343485

theorem sq_sum_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem classify (f : GlobalIsometry) :
    ∃ k : Parameters, ∀ p : Event, ((f.1 p : Event) : Point) = action (coordinates k) p := by
  obtain ⟨f, hbij, hiso⟩ := f
  set F : Event → Point := fun p => (f p : Point) with hF
  set O : Point := F (probe 0) with hO
  set g : Event → Point := fun p => F p - O with hgdef
  have hOs : -1 < O.1 ∧ O.1 < 1 := (f (probe 0)).2
  -- (a) the bilinear form is preserved
  have hQ : ∀ p : Event, metric (g p) (g p) = metric (p : Point) (p : Point) := by
    intro p
    have := hiso p (probe 0)
    simp only [interval] at this
    rw [probe0] at this
    have h0 : (((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) : Point) = 0 := rfl
    rw [h0, sub_zero] at this
    exact this
  have hQ2 : ∀ p q : Event, metric (g p - g q) (g p - g q) =
      metric ((p : Point) - q) ((p : Point) - q) := by
    intro p q
    have := hiso p q
    simp only [interval] at this
    have e : g p - g q = (f p : Point) - (f q : Point) := by
      simp only [hgdef, hF]; abel
    rw [e]; exact this
  have hg : ∀ p q : Event, metric (g p) (g q) = metric (p : Point) (q : Point) := by
    intro p q
    have h1 := polar (g p) (g q)
    have h2 := polar (p : Point) (q : Point)
    rw [hQ p, hQ q, hQ2 p q] at h1
    linarith
  -- (b) nondegeneracy against the image
  have hnd : ∀ z : Point, (∀ s : Event, metric z ((s : Point) - O) = 0) → z = 0 := by
    intro z hz
    have hv : ∀ w : Point, w.1 = 0 → metric z w = 0 := by
      intro w hw
      have hmem : O + w ∈ slab := by
        rw [mem_slab_iff]; simp only [Prod.fst_add, hw, add_zero]; exact hOs
      have := hz ⟨O + w, hmem⟩
      simpa using this
    have hu : ∃ ε : ℝ, ε ≠ 0 ∧ -1 < O.1 + ε ∧ O.1 + ε < 1 := by
      by_cases h : 0 ≤ O.1
      · exact ⟨-1 / 2, by norm_num, by linarith, by linarith⟩
      · exact ⟨1 / 2, by norm_num, by linarith, by linarith⟩
    obtain ⟨ε, hε0, hε1, hε2⟩ := hu
    have hmem : O + (ε, 0, 0, 0) ∈ slab := by
      rw [mem_slab_iff]; simp only [Prod.fst_add]; exact ⟨hε1, hε2⟩
    have h1 := hz ⟨O + (ε, 0, 0, 0), hmem⟩
    simp only [add_sub_cancel_left, metric_eq] at h1
    have h2 := hv (0, 1, 0, 0) rfl
    have h3 := hv (0, 0, 1, 0) rfl
    have h4 := hv (0, 0, 0, 1) rfl
    simp only [metric_eq] at h2 h3 h4
    have hz2 : z.2.1 = 0 := by
      have : z.2.1 * ε = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hε0
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> linarith
  -- (c) linearity
  set G : Fin 5 → Point := fun i => g (probe i) with hG
  have hlin : ∀ p : Event, g p = (2 * (p : Point).1) • G 1 + (p : Point).2.1 • G 2 +
      (p : Point).2.2.1 • G 3 + (p : Point).2.2.2 • G 4 := by
    intro p
    rw [← sub_eq_zero]
    apply hnd
    intro s
    obtain ⟨r, hr⟩ := hbij.2 s
    have hs : (s : Point) - O = g r := by simp only [hgdef, hF, hr]
    rw [hs]
    simp only [metric_sub_left, metric_add_left, metric_smul_left, hG, hg]
    rw [probe1, probe2, probe3, probe4]
    simp only [metric_eq]
    ring
  have hF : ∀ p : Event, F p = O + ((2 * (p : Point).1) • G 1 + (p : Point).2.1 • G 2 +
      (p : Point).2.2.1 • G 3 + (p : Point).2.2.2 • G 4) := by
    intro p
    rw [← hlin p]; simp only [hgdef]; abel
  have hFu : ∀ p : Event, (F p).1 = O.1 + 2 * (p : Point).1 * (G 1).1 + (p : Point).2.1 * (G 2).1
      + (p : Point).2.2.1 * (G 3).1 + (p : Point).2.2.2 * (G 4).1 := by
    intro p
    rw [hF p]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  have hFs : ∀ p : Event, -1 < (F p).1 ∧ (F p).1 < 1 := fun p => (f p).2
  have hFdef : ∀ p : Event, F p = (f p : Point) := fun p => rfl
  have gram : ∀ i j : Fin 5, metric (G i) (G j) = metric (probe i : Point) (probe j : Point) :=
    fun i j => hg _ _
  clear_value G g F O
  -- (d) the null coordinate
  have hzero : ∀ (c : ℝ), (∀ t : ℝ, -1 < O.1 + t * c ∧ O.1 + t * c < 1) → c = 0 := by
    intro c hc
    by_contra hne
    have := (hc ((2 - O.1) / c)).2
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have hU2 : (G 2).1 = 0 := by
    apply hzero
    intro t
    have hmem : (((0 : ℝ), t, (0 : ℝ), (0 : ℝ)) : Point) ∈ slab := by
      rw [mem_slab_iff]; norm_num
    have := hFs ⟨_, hmem⟩
    rw [hFu] at this
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have hU3 : (G 3).1 = 0 := by
    apply hzero
    intro t
    have hmem : (((0 : ℝ), (0 : ℝ), t, (0 : ℝ)) : Point) ∈ slab := by
      rw [mem_slab_iff]; norm_num
    have := hFs ⟨_, hmem⟩
    rw [hFu] at this
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have hU4 : (G 4).1 = 0 := by
    apply hzero
    intro t
    have hmem : (((0 : ℝ), (0 : ℝ), (0 : ℝ), t) : Point) ∈ slab := by
      rw [mem_slab_iff]; norm_num
    have := hFs ⟨_, hmem⟩
    rw [hFu] at this
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have hFu' : ∀ p : Event, (F p).1 = O.1 + (2 * (G 1).1) * (p : Point).1 := by
    intro p; rw [hFu, hU2, hU3, hU4]; ring
  have haff := affine_lemma O.1 (2 * (G 1).1)
    (fun t ht1 ht2 => by
      have hmem : ((t, 0, 0, 0) : Point) ∈ slab := ⟨ht1, ht2⟩
      have := hFs ⟨(t, 0, 0, 0), hmem⟩
      rw [hFu'] at this
      exact this)
    (fun s hs1 hs2 => by
      obtain ⟨p, hp⟩ := hbij.2 ⟨(s, 0, 0, 0), ⟨hs1, hs2⟩⟩
      refine ⟨(p : Point).1, p.2.1, p.2.2, ?_⟩
      rw [← hFu' p, hFdef p, hp])
  obtain ⟨hO1, hsgn⟩ := haff
  -- (e) Gram relations
  have g11 := gram 1 1
  have g12 := gram 1 2
  have g13 := gram 1 3
  have g14 := gram 1 4
  have g22 := gram 2 2
  have g33 := gram 3 3
  have g34 := gram 3 4
  have g44 := gram 4 4
  simp only [probe1, probe2, probe3, probe4, metric_eq] at g11 g12 g13 g14 g22 g33 g34 g44
  norm_num at g11 g12 g13 g14 g22 g33 g34 g44
  set S : ℝ := 2 * (G 1).1 with hS
  have hS2 : S ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hU1 : (G 1).1 = S / 2 := by rw [hS]; ring
  -- the second probe
  have hX2 : (G 2).2.2.1 = 0 ∧ (G 2).2.2.2 = 0 := by
    have h := gram 2 2
    simp only [probe2, metric_eq, hU2] at h
    norm_num at h
    have h' : (G 2).2.2.1 ^ 2 + (G 2).2.2.2 ^ 2 = 0 := by linarith
    exact sq_sum_zero _ _ h'
  have hV2 : (G 2).2.1 = S := by
    rw [hU1, hU2, hX2.1, hX2.2] at g12
    have : S * (G 2).2.1 = 1 := by linarith
    linear_combination S * this - (G 2).2.1 * hS2
  have hV1 : (G 1).2.1 = S * ((G 1).2.2.1 ^ 2 + (G 1).2.2.2 ^ 2) := by
    rw [hU1] at g11
    have : S * (G 1).2.1 = (G 1).2.2.1 ^ 2 + (G 1).2.2.2 ^ 2 := by linarith
    linear_combination S * this - (G 1).2.1 * hS2
  have hV3 : (G 3).2.1 = 2 * S * ((G 1).2.2.1 * (G 3).2.2.1 + (G 1).2.2.2 * (G 3).2.2.2) := by
    rw [hU1, hU3] at g13
    have : S * (G 3).2.1 = 2 * ((G 1).2.2.1 * (G 3).2.2.1 + (G 1).2.2.2 * (G 3).2.2.2) := by
      linarith
    linear_combination S * this - (G 3).2.1 * hS2
  have hV4 : (G 4).2.1 = 2 * S * ((G 1).2.2.1 * (G 4).2.2.1 + (G 1).2.2.2 * (G 4).2.2.2) := by
    rw [hU1, hU4] at g14
    have : S * (G 4).2.1 = 2 * ((G 1).2.2.1 * (G 4).2.2.1 + (G 1).2.2.2 * (G 4).2.2.2) := by
      linarith
    linear_combination S * this - (G 4).2.1 * hS2
  set X3 := (G 3).2.2.1
  set Y3 := (G 3).2.2.2
  set X4 := (G 4).2.2.1
  set Y4 := (G 4).2.2.2
  have hn3 : X3 ^ 2 + Y3 ^ 2 = 1 := by rw [hU3] at g33; linarith
  have hn4 : X4 ^ 2 + Y4 ^ 2 = 1 := by rw [hU4] at g44; linarith
  have ho : X3 * X4 + Y3 * Y4 = 0 := by rw [hU3, hU4] at g34; linarith
  set D := X3 * Y4 - Y3 * X4 with hD
  have hD2 : D ^ 2 = 1 := by
    linear_combination (X4 ^ 2 + Y4 ^ 2) * hn3 + hn4 - (X3 * X4 + Y3 * Y4) * ho
  have hX4 : X4 = -D * Y3 := by
    rw [hD]; linear_combination (-X4) * hn3 + X3 * ho
  have hY4 : Y4 = D * X3 := by
    rw [hD]; linear_combination (-Y4) * hn3 + Y3 * ho
  -- (f) the parameters
  have hSsign : S = 1 ∨ S = -1 := hsgn
  have hDsign : D = 1 ∨ D = -1 := by
    have : (D - 1) * (D + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  let r : Circle := ⟨⟨X3, Y3⟩, by
    show (⟨X3, Y3⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
    rw [show X3 * X3 + Y3 * Y3 = 1 by linarith, Real.sqrt_one]⟩
  refine ⟨(⟨S, hSsign⟩, ⟨D, hDsign⟩, r, 2 * (G 1).2.2.1, 2 * (G 1).2.2.2, O.2.2.1, O.2.2.2, O.2.1),
    ?_⟩
  intro p
  rw [← hFdef p, hF p, coords_eq]
  simp only [action_eq]
  have hre : (r : ℂ).re = X3 := rfl
  have him : (r : ℂ).im = Y3 := rfl
  rw [hre, him]
  simp only [u, v, x, y]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hO1, hU1, hU2, hU3, hU4]
    ring
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [hV1, hV2, hV3, hV4, hX4, hY4]
    ring
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [hX2.1]
    change O.2.2.1 + (2 * (p : Point).1 * (G 1).2.2.1 + (p : Point).2.1 * 0
      + (p : Point).2.2.1 * X3 + (p : Point).2.2.2 * X4) = _
    rw [hX4]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hX2.2]
    change O.2.2.2 + (2 * (p : Point).1 * (G 1).2.2.2 + (p : Point).2.1 * 0
      + (p : Point).2.2.1 * Y3 + (p : Point).2.2.2 * Y4) = _
    rw [hY4]
    ring

end OMA.W3007

namespace OMA.W3007
open OMA.S_mo_343485

theorem cd_action : ContDiff ℝ ∞ (fun kp : AmbientParameters × Point => action kp.1 kp.2) := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  change ContDiff ℝ ∞ (fun kp : AmbientParameters × Point =>
    (kp.1.1 * kp.2.1, kp.1.1 * (kp.2.2.1 + kp.1.2.2.2.1 * ((kp.1.2.2.1).re * kp.2.2.2.1
      - kp.1.2.1 * (kp.1.2.2.1).im * kp.2.2.2.2) + kp.1.2.2.2.2.1 * ((kp.1.2.2.1).im * kp.2.2.2.1
      + kp.1.2.1 * (kp.1.2.2.1).re * kp.2.2.2.2) + (kp.1.2.2.2.1 ^ 2 + kp.1.2.2.2.2.1 ^ 2) / 2
      * kp.2.1) + kp.1.2.2.2.2.2.2.2,
     (kp.1.2.2.1).re * kp.2.2.2.1 - kp.1.2.1 * (kp.1.2.2.1).im * kp.2.2.2.2
      + kp.1.2.2.2.1 * kp.2.1 + kp.1.2.2.2.2.2.1,
     (kp.1.2.2.1).im * kp.2.2.2.1 + kp.1.2.1 * (kp.1.2.2.1).re * kp.2.2.2.2
      + kp.1.2.2.2.2.1 * kp.2.1 + kp.1.2.2.2.2.2.2.1))
  fun_prop

theorem cd_recover : ContDiff ℝ ∞ recover := by
  have hmk : ContDiff ℝ ∞ (fun ab : ℝ × ℝ => (⟨ab.1, ab.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff
  change ContDiff ℝ ∞ (fun f : Fin 5 → Point =>
    (2 * (f 1).1, ((f 3).2.2.1 - (f 0).2.2.1) * ((f 4).2.2.2 - (f 0).2.2.2)
      - ((f 3).2.2.2 - (f 0).2.2.2) * ((f 4).2.2.1 - (f 0).2.2.1),
     (⟨(f 3).2.2.1 - (f 0).2.2.1, (f 3).2.2.2 - (f 0).2.2.2⟩ : ℂ),
     2 * ((f 1).2.2.1 - (f 0).2.2.1), 2 * ((f 1).2.2.2 - (f 0).2.2.2),
     (f 0).2.2.1, (f 0).2.2.2, (f 0).2.1))
  have h3 : ContDiff ℝ ∞ (fun f : Fin 5 → Point =>
      (⟨(f 3).2.2.1 - (f 0).2.2.1, (f 3).2.2.2 - (f 0).2.2.2⟩ : ℂ)) := by
    have hf : ContDiff ℝ ∞ (fun f : Fin 5 → Point =>
        ((f 3).2.2.1 - (f 0).2.2.1, (f 3).2.2.2 - (f 0).2.2.2)) := by fun_prop
    exact hmk.comp hf
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk h3
    (by fun_prop)))

end OMA.W3007

namespace OMA.W3007

open OMA.S_mo_343485

theorem recover_action (k : Parameters) :
    recover (fun i => action (coordinates k) (probe i)) = coordinates k := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hr := circ_sq r
  rw [coords_eq]
  simp only [recover, action_eq, probe0, probe1, probe3, probe4, u, v, x, y]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ (Prod.ext ?_ ?_))))))
  · simp only; ring
  · simp only; linear_combination (d : ℝ) * hr
  · apply Complex.ext <;> simp only <;> ring
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · simp only; ring
  · simp only; ring

theorem coords_inj (k k' : Parameters) (h : coordinates k = coordinates k') : k = k' := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  obtain ⟨s', d', r', w', z', a', b', c'⟩ := k'
  rw [coords_eq, coords_eq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [Subtype.ext h1, Subtype.ext h2, Circle.ext h3, h4, h5, h6, h7, h8]

theorem coords_emb : Topology.IsEmbedding coordinates := by
  have e : coordinates = Prod.map (Subtype.val : Sign → ℝ) (Prod.map (Subtype.val : Sign → ℝ)
      (Prod.map (fun r : Circle => (r : ℂ)) (id : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ))) := rfl
  rw [e]
  exact Topology.IsEmbedding.subtypeVal.prodMap (Topology.IsEmbedding.subtypeVal.prodMap
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id))

noncomputable def Hequiv : Parameters ≃ GlobalIsometry where
  toFun := toIso
  invFun f := Classical.choose (classify f)
  left_inv k := by
    apply coords_inj
    have h := Classical.choose_spec (classify (toIso k))
    rw [← recover_action k, ← recover_action (Classical.choose (classify (toIso k)))]
    congr 1
    funext i
    exact (h (probe i)).symm
  right_inv f := by
    have h := Classical.choose_spec (classify f)
    apply Subtype.ext
    funext p
    apply Subtype.ext
    exact (h p).symm

theorem Hequiv_symm (f : GlobalIsometry) :
    coordinates (Hequiv.symm f) = recover (fun i => (f.1 (probe i) : Point)) := by
  have h := Classical.choose_spec (classify f)
  show coordinates (Classical.choose (classify f)) = _
  rw [← recover_action (Classical.choose (classify f))]
  congr 1
  funext i
  exact (h (probe i)).symm

noncomputable def Hhomeo : Parameters ≃ₜ GlobalIsometry where
  toEquiv := Hequiv
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    apply Continuous.subtype_mk
    have h1 : Continuous (fun k : Parameters => (coordinates k, (p : Point))) :=
      coords_emb.continuous.prodMk continuous_const
    exact cd_action.continuous.comp h1
  continuous_invFun := by
    apply coords_emb.continuous_iff.2
    have e : coordinates ∘ Hequiv.symm =
        fun f : GlobalIsometry => recover (fun i => (f.1 (probe i) : Point)) := by
      funext f; exact Hequiv_symm f
    show Continuous (coordinates ∘ Hequiv.symm)
    rw [e]
    apply cd_recover.continuous.comp
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp ((continuous_apply (probe i)).comp continuous_subtype_val)

end OMA.W3007

namespace OMA.W3007

open OMA.S_mo_343485

noncomputable def Lin : Point ≃ₗ[ℝ] Point where
  toFun p := ((p.1 + p.2.1) / 2, p.1 - p.2.1, p.2.2.1, p.2.2.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
  invFun q := (q.1 + q.2.1 / 2, q.1 - q.2.1 / 2, q.2.2.1, q.2.2.2)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
  right_inv q := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring

theorem orbit (p q : Event) : (∃ f : GlobalIsometry, f.1 p = q) ↔ u q = u p ∨ u q = -u p := by
  constructor
  · rintro ⟨f, hf⟩
    have h := Classical.choose_spec (classify f)
    have hq : (q : Point) = action (coordinates (Classical.choose (classify f))) p := by
      rw [← hf]; exact h p
    have hu : u (q : Point) = ((Classical.choose (classify f)).1 : ℝ) * u p := by
      rw [hq, action_u]
    rcases (Classical.choose (classify f)).1.2 with hs | hs
    · left; rw [hu, hs, one_mul]
    · right; rw [hu, hs, neg_one_mul]
  · intro h
    have hS : ∃ S : Sign, u (q : Point) = (S : ℝ) * u (p : Point) := by
      rcases h with h | h
      · exact ⟨⟨1, Or.inl rfl⟩, by rw [h]; simp⟩
      · exact ⟨⟨-1, Or.inr rfl⟩, by rw [h]; simp⟩
    obtain ⟨S, hSq⟩ := hS
    let k : Parameters := (S, ⟨1, Or.inl rfl⟩, 1, 0, 0, x (q : Point) - x (p : Point),
      y (q : Point) - y (p : Point), v (q : Point) - (S : ℝ) * v (p : Point))
    refine ⟨toIso k, ?_⟩
    apply Subtype.ext
    show action (coordinates k) p = q
    rw [coords_eq, action_eq]
    simp only [k, Circle.coe_one, Complex.one_re, Complex.one_im]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact hSq.symm
    · simp only [u, v, x, y]; ring
    · simp only [u, x, y]; ring
    · simp only [u, x, y]; ring

theorem radical (r : Point) : (u r = 0 ∧ ∀ q : Point, u q = 0 → metric r q = 0) ↔
    u r = 0 ∧ x r = 0 ∧ y r = 0 := by
  constructor
  · rintro ⟨hu, h⟩
    have h3 := h (0, 0, 1, 0) rfl
    have h4 := h (0, 0, 0, 1) rfl
    simp only [metric_eq] at h3 h4
    refine ⟨hu, ?_, ?_⟩
    · simp only [x]; linarith
    · simp only [y]; linarith
  · rintro ⟨hu, hx, hy⟩
    refine ⟨hu, fun q hq => ?_⟩
    simp only [u, x, y] at hu hx hy hq
    simp only [metric_eq, hu, hx, hy, hq]
    ring

end OMA.W3007

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_343485.main := by
  refine ⟨?_, ?_, ?_, OMA.W3007.cd_action, OMA.W3007.cd_recover, ?_, OMA.W3007.orbit, OMA.W3007.radical⟩
  · show IsOpen ((fun p : OMA.S_mo_343485.Point => p.1) ⁻¹' Set.Ioo (-1) 1)
    exact isOpen_Ioo.preimage continuous_fst
  · exact ⟨0, by
      show (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
      norm_num⟩
  · refine ⟨OMA.W3007.Lin, fun p => ?_⟩
    show OMA.S_mo_343485.metric ((p.1 + p.2.1) / 2, p.1 - p.2.1, p.2.2.1, p.2.2.2)
      ((p.1 + p.2.1) / 2, p.1 - p.2.1, p.2.2.1, p.2.2.2) = _
    simp only [OMA.W3007.metric_eq, OMA.S_mo_343485.u, OMA.S_mo_343485.v,
      OMA.S_mo_343485.x, OMA.S_mo_343485.y]
    ring
  · exact ⟨OMA.W3007.Hhomeo, fun k p => rfl, fun f => OMA.W3007.Hequiv_symm f,
      fun k p q => OMA.W3007.action_metric k p q⟩
