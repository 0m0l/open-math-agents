import OMAStatements.S_finance_erlang_dividend_barrier

open Set Filter Topology MeasureTheory

namespace OMA.EDB

lemma mono_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x, a < x → x < b → 0 ≤ f' x) : f a ≤ f b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt) ?_
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  intro x hx
  rw [interior_Icc] at hx
  rw [(h x).deriv]
  exact hn x hx.1 hx.2

lemma mono_lt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x, a < x → x < b → 0 < f' x) : f a < f b := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x _ => (h x).continuousAt.continuousWithinAt) ?_
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  intro x hx
  rw [interior_Icc] at hx
  rw [(h x).deriv]
  exact hn x hx.1 hx.2

lemma anti_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x, a < x → x < b → f' x ≤ 0) : f b ≤ f a := by
  have := mono_le (f := fun x => - f x) (f' := fun x => - f' x) hab (fun x => (h x).neg)
    (fun x h1 h2 => by have := hn x h1 h2; linarith)
  linarith

lemma anti_lt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x, a < x → x < b → f' x < 0) : f b < f a := by
  have := mono_lt (f := fun x => - f x) (f' := fun x => - f' x) hab (fun x => (h x).neg)
    (fun x h1 h2 => by have := hn x h1 h2; linarith)
  linarith

lemma sign_near {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) :
    ∃ ε > 0, (∀ y, x < y → y < x + ε → f x < f y) ∧ (∀ y, x - ε < y → y < x → f y < f x) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, he, h2⟩ := h1
  refine ⟨ε, he, fun y h3 h4 => ?_, fun y h3 h4 => ?_⟩
  · have h5 := h2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (by
      simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_gt h3)
    rw [slope_def_field] at h5
    have h6 : 0 < y - x := by linarith
    have := (div_pos_iff_of_pos_right h6).1 h5
    linarith
  · have h5 := h2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (by
      simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_lt h4)
    rw [slope_def_field] at h5
    have h6 : y - x < 0 := by linarith
    have := (div_pos_iff.1 h5)
    rcases this with h | h
    · linarith [h.2]
    · linarith [h.1]

lemma sign_near' {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : d < 0) :
    ∃ ε > 0, (∀ y, x < y → y < x + ε → f y < f x) ∧ (∀ y, x - ε < y → y < x → f x < f y) := by
  obtain ⟨ε, he, h1, h2⟩ := sign_near (f := fun x => - f x) h.neg (by linarith : 0 < -d)
  exact ⟨ε, he, fun y a b => by have := h1 y a b; linarith,
    fun y a b => by have := h2 y a b; linarith⟩

/-- second order: strict local max -/
lemma second {f f1 : ℝ → ℝ} {d x : ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
    (h1 : HasDerivAt f1 d x) (hx : f1 x = 0) (hd : d < 0) :
    ∃ ε > 0, (∀ y, x < y → y < x + ε → f y < f x) ∧ (∀ y, x - ε < y → y < x → f y < f x) := by
  obtain ⟨ε, he, h2, h3⟩ := sign_near' h1 hd
  refine ⟨ε, he, fun y a b => ?_, fun y a b => ?_⟩
  · exact anti_lt a h0 (fun t ht1 ht2 => by have := h2 t ht1 (by linarith); linarith)
  · exact mono_lt b h0 (fun t ht1 ht2 => by have := h3 t (by linarith) ht2; linarith)

lemma qc {g h : ℝ → ℝ} {T S x : ℝ} (hg : ∀ x, HasDerivAt g (h x) x)
    (hs : ∀ x y, T ≤ x → x ≤ y → y ≤ S → 0 ≤ h x → 0 ≤ h y) (h1 : T ≤ x) (h2 : x ≤ S) :
    g x ≤ g T ∨ g x ≤ g S := by
  rcases le_or_gt 0 (h x) with h3 | h3
  · right
    exact mono_le h2 hg (fun y a b => hs x y h1 a.le b.le h3)
  · left
    refine anti_le h1 hg (fun y a b => ?_)
    by_contra h4
    push Not at h4
    have := hs y x a.le b.le h2 h4.le
    linarith

lemma qc' {g h : ℝ → ℝ} {T S x : ℝ} (hg : ∀ x, HasDerivAt g (h x) x)
    (hs : ∀ x y, T ≤ x → x ≤ y → y ≤ S → h x ≤ 0 → h y ≤ 0) (h1 : T ≤ x) (h2 : x ≤ S) :
    g T ≤ g x ∨ g S ≤ g x := by
  have := qc (g := fun x => - g x) (h := fun x => - h x) (T := T) (S := S) (x := x)
    (fun x => (hg x).neg) (fun x y a b c d => by
      have := hs x y a b c (by linarith); linarith) h1 h2
  rcases this with h | h
  · left; linarith
  · right; linarith

lemma ev_right {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) (h0 : 0 ≤ f x) :
    ∀ᶠ y in 𝓝[>] x, 0 ≤ f y := by
  obtain ⟨ε, he, h1, -⟩ := sign_near h hd
  filter_upwards [Ioo_mem_nhdsGT (show x < x + ε by linarith)] with y hy
  exact h0.trans (h1 y hy.1 hy.2).le

lemma cone {Q0 Q1 Q2 Q3 : ℝ → ℝ} (h0 : ∀ x, HasDerivAt Q0 (Q1 x) x)
    (h1 : ∀ x, HasDerivAt Q1 (Q2 x) x) (h2 : ∀ x, HasDerivAt Q2 (Q3 x) x)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hl : ∀ x, (1 - z) * (Q2 x + z * Q1 x + z ^ 2 * Q0 x) ≤ Q3 x) {A : ℝ}
    (a0 : 0 ≤ Q0 A) (a1 : 0 ≤ Q1 A) (a2 : 0 ≤ Q2 A) : ∀ x, A ≤ x → 0 ≤ Q0 x := by
  have key : ∀ ε > 0, ∀ B, A ≤ B → Icc A B ⊆ {x | 0 ≤ Q0 x + ε * Real.exp (2 * x) ∧
      0 ≤ Q1 x + ε * Real.exp (2 * x) ∧ 0 ≤ Q2 x + ε * Real.exp (2 * x)} := by
    intro ε he B hB
    have hE : ∀ x, HasDerivAt (fun x => ε * Real.exp (2 * x)) (2 * (ε * Real.exp (2 * x))) x := by
      intro x
      have := (((hasDerivAt_id' x).const_mul 2).exp).const_mul ε
      exact this.congr_deriv (by ring)
    have c0 : Continuous Q0 := continuous_iff_continuousAt.2 fun x => (h0 x).continuousAt
    have c1 : Continuous Q1 := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
    have c2 : Continuous Q2 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · refine IsClosed.inter ?_ isClosed_Icc
      have s0 : IsClosed {x | 0 ≤ Q0 x + ε * Real.exp (2 * x)} :=
        isClosed_le continuous_const (by fun_prop)
      have s1 : IsClosed {x | 0 ≤ Q1 x + ε * Real.exp (2 * x)} :=
        isClosed_le continuous_const (by fun_prop)
      have s2 : IsClosed {x | 0 ≤ Q2 x + ε * Real.exp (2 * x)} :=
        isClosed_le continuous_const (by fun_prop)
      exact s0.inter (s1.inter s2)
    · have := mul_pos he (Real.exp_pos (2 * A))
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro x ⟨⟨u0, u1, u2⟩, hx⟩ y hy
      have hp := mul_pos he (Real.exp_pos (2 * x))
      have e0 := ev_right ((h0 x).add (hE x)) (by linarith) u0
      have e1 := ev_right ((h1 x).add (hE x)) (by linarith) u1
      have e2 := ev_right ((h2 x).add (hE x)) (by
        have := hl x
        have q1 := mul_nonneg (sub_nonneg.2 hz1) u2
        have q2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hz1) hz0) u1
        have q3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hz1) (sq_nonneg z)) u0
        have q4 := mul_nonneg (pow_nonneg hz0 3) hp.le
        nlinarith) u2
      have e3 : ∀ᶠ t in 𝓝[>] x, t ∈ Ioc x y := Ioc_mem_nhdsGT hy
      obtain ⟨t, t0, t1, t2, t3⟩ := (e0.and (e1.and (e2.and e3))).exists
      exact ⟨t, ⟨t0, t1, t2⟩, t3⟩
  intro x hx
  by_contra hneg
  push Not at hneg
  have hp := Real.exp_pos (2 * x)
  have := (key (-Q0 x / 2 / Real.exp (2 * x)) (by apply div_pos _ hp; linarith) x hx
    (right_mem_Icc.2 hx)).1
  rw [div_mul_cancel₀ _ hp.ne'] at this
  linarith

/-- a maximal interval of negativity -/
lemma neg_interval {f : ℝ → ℝ} (hf : Continuous f) {B A x : ℝ} (hB : B ≤ x) (hA : x ≤ A)
    (fB : 0 ≤ f B) (fA : 0 ≤ f A) (fx : f x < 0) :
    ∃ T S, B ≤ T ∧ T < x ∧ x < S ∧ S ≤ A ∧ f T = 0 ∧ f S = 0 ∧ ∀ y, T < y → y < S → f y < 0 := by
  have c1 : IsCompact (Icc B x ∩ {y | 0 ≤ f y}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  have c2 : IsCompact (Icc x A ∩ {y | 0 ≤ f y}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  obtain ⟨T, ⟨⟨T1, T2⟩, T3⟩, T4⟩ := c1.exists_isGreatest ⟨B, ⟨le_rfl, hB⟩, fB⟩
  obtain ⟨S, ⟨⟨S1, S2⟩, S3⟩, S4⟩ := c2.exists_isLeast ⟨A, ⟨hA, le_rfl⟩, fA⟩
  change 0 ≤ f T at T3; change 0 ≤ f S at S3
  have hTx : T < x := lt_of_le_of_ne T2 (by rintro rfl; linarith)
  have hSx : x < S := lt_of_le_of_ne S1 (by rintro rfl; linarith)
  have hneg : ∀ y, T < y → y < S → f y < 0 := by
    intro y y1 y2
    by_contra h
    push Not at h
    rcases le_total y x with h1 | h1
    · have := T4 ⟨⟨by linarith, h1⟩, h⟩; linarith
    · have := S4 ⟨⟨h1, by linarith⟩, h⟩; linarith
  refine ⟨T, S, T1, hTx, hSx, S2, le_antisymm ?_ T3, le_antisymm ?_ S3, hneg⟩
  · have : ∀ᶠ y in 𝓝[>] T, f y ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (hTx.trans hSx)] with y hy using (hneg y hy.1 hy.2).le
    exact le_of_tendsto (hf.continuousAt.mono_left nhdsWithin_le_nhds) this
  · have : ∀ᶠ y in 𝓝[<] S, f y ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT (hTx.trans hSx)] with y hy using (hneg y hy.1 hy.2).le
    exact le_of_tendsto (hf.continuousAt.mono_left nhdsWithin_le_nhds) this

lemma cmp {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hn : ∀ x, a < x → x < b → f' x ≤ g' x) :
    f b - f a ≤ g b - g a := by
  have := mono_le (f := fun x => g x - f x) (f' := fun x => g' x - f' x) hab
    (fun x => (hg x).sub (hf x)) (fun x h1 h2 => sub_nonneg.2 (hn x h1 h2))
  linarith

lemma polyD (c0 c1 c2 c3 c4 x : ℝ) :
    HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3) x := by
  have h := ((((hasDerivAt_id' x).const_mul c1).const_add c0).add
    ((hasDerivAt_pow 2 x).const_mul c2)).add ((hasDerivAt_pow 3 x).const_mul c3)
  have h2 := h.add ((hasDerivAt_pow 4 x).const_mul c4)
  exact h2.congr_deriv (by push_cast; ring)

lemma expD {u : ℝ → ℝ} {u' x : ℝ} (l : ℝ) (h : HasDerivAt u u' x) :
    HasDerivAt (fun x => Real.exp (-(l * x)) * u x) (Real.exp (-(l * x)) * (u' - l * u x)) x := by
  have h1 := (((hasDerivAt_id' x).const_mul l).neg.exp).mul h
  exact h1.congr_deriv (by simp only [mul_one, Pi.neg_apply]; ring)

structure Sys (p : ℝ) (Q0 Q1 Q2 Q3 : ℝ → ℝ) : Prop where
  h0 : ∀ x, HasDerivAt Q0 (Q1 x) x
  h1 : ∀ x, HasDerivAt Q1 (Q2 x) x
  h2 : ∀ x, HasDerivAt Q2 (Q3 x) x
  h3 : ∀ x, HasDerivAt Q3 (Q3 x - p * Q0 x) x

variable {p : ℝ} {Q0 Q1 Q2 Q3 : ℝ → ℝ}

lemma Sys.e3 (h : Sys p Q0 Q1 Q2 Q3) (x : ℝ) :
    HasDerivAt (fun x => Real.exp (-(1 * x)) * Q3 x) (Real.exp (-(1 * x)) * (-(p * Q0 x))) x := by
  exact (expD 1 (h.h3 x)).congr_deriv (by ring)

lemma Sys.up (h : Sys p Q0 Q1 Q2 Q3) (hp : 0 < p) {x y : ℝ} (hxy : x ≤ y)
    (hn : ∀ t, x < t → t < y → Q0 t ≤ 0) (h3 : 0 ≤ Q3 x) : 0 ≤ Q3 y := by
  have := mono_le hxy h.e3 (fun t h1 h2 => mul_nonneg (Real.exp_pos _).le (by
    have := mul_nonneg hp.le (neg_nonneg.2 (hn t h1 h2)); linarith))
  have h5 := mul_nonneg (Real.exp_pos (-(1 * x))).le h3
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (-(1 * y)))).1 (h5.trans this)

lemma Sys.down (h : Sys p Q0 Q1 Q2 Q3) (hp : 0 < p) {x y : ℝ} (hxy : x ≤ y)
    (hn : ∀ t, x < t → t < y → 0 ≤ Q0 t) (h3 : Q3 x ≤ 0) : Q3 y ≤ 0 := by
  have hs : Sys p (fun x => - Q0 x) (fun x => - Q1 x) (fun x => - Q2 x) (fun x => - Q3 x) :=
    ⟨fun x => (h.h0 x).neg, fun x => (h.h1 x).neg, fun x => (h.h2 x).neg, fun x => by
      exact (h.h3 x).neg.congr_deriv (by ring)⟩
  have := hs.up hp hxy (fun t a b => by have := hn t a b; linarith) (by linarith)
  linarith

lemma bad_neg (h : Sys p Q0 Q1 Q2 Q3) (hp : 0 < p) {T S : ℝ} (hTS : T < S) (hT : Q0 T = 0)
    (hS : Q0 S = 0) (hn : ∀ y, T < y → y < S → Q0 y < 0) (h2 : Q2 S < 0) :
    0 < Q2 T ∧ Q3 T < 0 ∧ Q1 T ≤ 0 ∧ ∀ x, T ≤ x → x ≤ S → Q1 T ≤ Q1 x := by
  have s3 : ∀ x y, T ≤ x → x ≤ y → y ≤ S → 0 ≤ Q3 x → 0 ≤ Q3 y := fun x y a b c d =>
    h.up hp b (fun t t1 t2 => (hn t (by linarith) (by linarith)).le) d
  have m0 : ∀ ε : ℝ, 0 < ε → 0 < min (ε / 2) ((S - T) / 2) := fun ε he =>
    lt_min (by linarith) (by linarith)
  have d1 : Q1 T ≤ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨ε, he, h5, -⟩ := sign_near (h.h0 T) hc
    have m1 := m0 ε he
    have a1 := min_le_left (ε / 2) ((S - T) / 2)
    have a2 := min_le_right (ε / 2) ((S - T) / 2)
    have := h5 (T + min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
    have := hn (T + min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
    linarith
  have d2 : 0 ≤ Q1 S := by
    by_contra hc
    push Not at hc
    obtain ⟨ε, he, -, h5⟩ := sign_near' (h.h0 S) hc
    have m1 := m0 ε he
    have a1 := min_le_left (ε / 2) ((S - T) / 2)
    have a2 := min_le_right (ε / 2) ((S - T) / 2)
    have := h5 (S - min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
    have := hn (S - min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
    linarith
  have hbad : 0 < Q2 T ∧ Q3 T < 0 := by
    by_contra hb
    have hneg : ∀ x, T ≤ x → x ≤ S → Q2 x ≤ 0 := by
      intro x x1 x2
      rcases le_or_gt (Q2 T) 0 with h6 | h6
      · rcases qc h.h2 s3 x1 x2 with h7 | h7 <;> linarith
      · have h7 : 0 ≤ Q3 T := by
          by_contra h8
          push Not at h8
          exact hb ⟨h6, h8⟩
        have := mono_le x2 h.h2 (fun t t1 t2 => s3 T t le_rfl (by linarith) t2.le h7)
        linarith
    have hq : ∀ x, T ≤ x → x ≤ S → 0 ≤ Q1 x := fun x x1 x2 =>
      d2.trans (anti_le x2 h.h1 (fun t t1 t2 => hneg t (by linarith) t2.le))
    have := mono_le (show T ≤ (T + S) / 2 by linarith) h.h0
      (fun t t1 t2 => hq t t1.le (by linarith))
    have := hn ((T + S) / 2) (by linarith) (by linarith)
    linarith
  refine ⟨hbad.1, hbad.2, d1, fun x x1 x2 => ?_⟩
  have s2 : ∀ x y, T ≤ x → x ≤ y → y ≤ S → Q2 x ≤ 0 → Q2 y ≤ 0 := by
    intro x y a b c d
    rcases qc h.h2 (fun u v u1 u2 u3 => s3 u v (a.trans u1) u2 u3) b c with h7 | h7 <;> linarith
  rcases qc' h.h1 s2 x1 x2 with h7 | h7 <;> linarith

lemma pi_le {a θ : ℝ} (hθ0 : 0 < θ) (hc : a * θ < (1 - θ) ^ 3) : a * θ ^ 2 ≤ 27 / 256 := by
  have e2 : θ * (a * θ) ≤ θ * (1 - θ) ^ 3 := mul_le_mul_of_nonneg_left hc.le hθ0.le
  nlinarith [mul_nonneg (sq_nonneg (θ - 1 / 4)) (by nlinarith [sq_nonneg (θ - 5 / 4)] :
    0 ≤ θ ^ 2 - 5 / 2 * θ + 27 / 16)]

lemma first_lobe {a θ T : ℝ} (h : Sys (a * θ ^ 2) Q0 Q1 Q2 Q3) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 1 < a) (hc : a * θ < (1 - θ) ^ 3)
    (i0 : Q0 0 = 1) (i1 : Q1 0 = 1) (i2 : Q2 0 = 1 - a) (i3 : Q3 0 = 1 - 2 * a * θ)
    (hT : 0 < T) (hpos : ∀ x, 0 ≤ x → x ≤ T → 0 ≤ Q0 x) (_zT : Q0 T = 0)
    (t1 : Q1 T ≤ 0) (t2 : 0 < Q2 T) (t3 : Q3 T < 0) :
    θ < 0.267 ∧ 2.7 < T ∧ a < 2.27 ∧
      ∀ x, 0 ≤ x → x ≤ T → 1 + x - (a - 1) / 2 * x ^ 2 ≤ Q0 x := by
  have hp : 0 < a * θ ^ 2 := by positivity
  have hp2 := pi_le hθ0 hc
  obtain ⟨p, hpdef⟩ : ∃ p, p = a * θ ^ 2 := ⟨_, rfl⟩
  rw [← hpdef] at h hp hp2
  have s3 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → Q3 x ≤ 0 → Q3 y ≤ 0 := fun x y a b c d =>
    h.down hp b (fun t t1 t2 => hpos t (by linarith) (by linarith)) d
  have b2 : ∀ x, 0 ≤ x → x ≤ T → 1 - a ≤ Q2 x := by
    intro x x1 x2
    rcases qc' h.h2 s3 x1 x2 with h7 | h7 <;> linarith
  have s2 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → 0 ≤ Q2 x → 0 ≤ Q2 y := by
    intro x y a b c d
    rcases qc' h.h2 (fun u v u1 u2 u3 => s3 u v (a.trans u1) u2 u3) b c with h7 | h7 <;> linarith
  have b1 : ∀ x, 0 ≤ x → x ≤ T → Q1 x ≤ 1 := by
    intro x x1 x2
    rcases qc h.h1 s2 x1 x2 with h7 | h7 <;> linarith
  have b0 : ∀ x, 0 ≤ x → x ≤ T → Q0 x ≤ 1 + x := by
    intro x x1 x2
    have := cmp x1 h.h0 (polyD 0 1 0 0 0) (fun t u1 u2 => by
      have := b1 t u1.le (by linarith); linarith)
    linarith
  have l1 : ∀ x, 0 ≤ x → x ≤ T → 1 - (a - 1) * x ≤ Q1 x := by
    intro x x1 x2
    have := cmp x1 (polyD 0 (1 - a) 0 0 0) h.h1 (fun t u1 u2 => by
      have := b2 t u1.le (by linarith); linarith)
    linarith
  have l0 : ∀ x, 0 ≤ x → x ≤ T → 1 + x - (a - 1) / 2 * x ^ 2 ≤ Q0 x := by
    intro x x1 x2
    have := cmp x1 (polyD 0 1 (-(a - 1) / 2) 0 0) h.h0 (fun t u1 u2 => by
      have := l1 t u1.le (by linarith); linarith)
    linarith
  have hD : ∀ x, HasDerivAt (fun x => Real.exp (-(1 * x)) *
      (Q3 x - (2 * p + p * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4)))
      (Real.exp (-(1 * x)) * (p * (1 + x - Q0 x))) x := by
    intro x
    have hu : HasDerivAt (fun x => Q3 x - (2 * p + p * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4)) _ x :=
      (h.h3 x).sub (polyD (2 * p) p 0 0 0 x)
    exact (expD 1 hu).congr_deriv (by ring)
  have u3 : ∀ x, 0 ≤ x → x ≤ T → Q3 x < p * (2 + x) := by
    intro x x1 x2
    have := mono_le x2 hD (fun t v1 v2 => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hp.le (by have := b0 t (by linarith) v2.le; linarith)))
    have e1 := Real.exp_pos (-(1 * x))
    have e2 := Real.exp_pos (-(1 * T))
    have : Real.exp (-(1 * T)) * (Q3 T - (2 * p + p * T + 0 * T ^ 2 + 0 * T ^ 3 + 0 * T ^ 4)) < 0 :=
      mul_neg_of_pos_of_neg e2 (by have := mul_pos hp hT; linarith)
    have h9 : Q3 x - (2 * p + p * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) < 0 := by
      by_contra hh
      push Not at hh
      have := mul_nonneg e1.le hh
      linarith
    linarith
  have k1 : 1 - 2 * a * θ < 2 * (a * θ ^ 2) := by have := u3 0 le_rfl hT.le; linarith
  have k2 : θ < 0.267 := by
    by_contra hh
    push Not at hh
    have q0 : a * θ * (1 + θ) < (1 - θ) ^ 3 * (1 + θ) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have q1 : 1 < 2 * (1 - θ) ^ 3 * (1 + θ) := by linarith
    have q2 : (1 - θ) * (1 + θ) ≤ 0.928711 := by nlinarith
    have q3 : (1 - θ) ^ 2 ≤ 0.537289 := by nlinarith
    have q4 : (1 - θ) ^ 2 * ((1 - θ) * (1 + θ)) ≤ 0.537289 * 0.928711 :=
      mul_le_mul q3 q2 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    norm_num at q4
    linarith
  have k3 : a - 2 * a * θ < p * (T + T ^ 2 / 2) := by
    have := cmp hT.le h.h2 (fun x => (h.h3 x).add (polyD 0 p (p / 2) 0 0 x)) (fun t v1 v2 => by
      have := mul_le_mul_of_nonneg_left (b0 t v1.le v2.le) hp.le
      linarith)
    simp only [Pi.add_apply] at this
    linarith
  have k4 : 2.7 < T := by
    by_contra hh
    push Not at hh
    have q0 : 1 - 2 * θ < θ ^ 2 * (T + T ^ 2 / 2) := by
      have : a * (1 - 2 * θ) < a * (θ ^ 2 * (T + T ^ 2 / 2)) := by rw [hpdef] at k3; linarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    have q1 : T + T ^ 2 / 2 ≤ 6.345 := by nlinarith
    have q2 : θ ^ 2 ≤ 0.267 ^ 2 := by nlinarith
    have q3 : θ ^ 2 * (T + T ^ 2 / 2) ≤ 0.267 ^ 2 * 6.345 :=
      mul_le_mul q2 q1 (by positivity) (by norm_num)
    norm_num at q3 k2
    linarith
  refine ⟨k2, k4, ?_, l0⟩
  have c2 : ∀ x, 0 ≤ x → x ≤ T → Q2 x ≤ 1 - a + p * (2 * x + x ^ 2 / 2) := by
    intro x x1 x2
    have := cmp x1 h.h2 (polyD 0 (2 * p) (p / 2) 0 0) (fun t v1 v2 => by
      have := u3 t v1.le (by linarith); linarith)
    linarith
  have c1 : ∀ x, 0 ≤ x → x ≤ T → Q1 x ≤ 1 + (1 - a) * x + p * (x ^ 2 + x ^ 3 / 6) := by
    intro x x1 x2
    have := cmp x1 h.h1 (polyD 0 (1 - a) p (p / 6) 0) (fun t v1 v2 => by
      have := c2 t v1.le (by linarith); linarith)
    linarith
  have c0 := cmp (show (0:ℝ) ≤ 2.7 by norm_num) h.h0
    (polyD 0 1 ((1 - a) / 2) (p / 3) (p / 24)) (fun t v1 v2 => by
      have := c1 t v1.le (by linarith); linarith)
  have hq := hpos 2.7 (by norm_num) k4.le
  norm_num at c0 hq ⊢
  linarith

lemma end_nonneg (h : Sys p Q0 Q1 Q2 Q3) {T S : ℝ} (hTS : T < S)
    (hS : Q0 S = 0) (hn : ∀ y, T < y → y < S → Q0 y < 0) : 0 ≤ Q1 S := by
  by_contra hc
  push Not at hc
  obtain ⟨ε, he, -, h5⟩ := sign_near' (h.h0 S) hc
  have m1 : 0 < min (ε / 2) ((S - T) / 2) := lt_min (by linarith) (by linarith)
  have a1 := min_le_left (ε / 2) ((S - T) / 2)
  have a2 := min_le_right (ε / 2) ((S - T) / 2)
  have := h5 (S - min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
  have := hn (S - min (ε / 2) ((S - T) / 2)) (by linarith) (by linarith)
  linarith

lemma exp_bounds : (0.135 : ℝ) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ 0.14 ∧
    Real.exp (-1.9) ≤ 0.1937 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h4 : Real.exp (-1.9) * (Real.exp 1 * Real.exp 0.9) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h5 := Real.add_one_le_exp (0.9 : ℝ)
  have p2 := Real.exp_pos (-2)
  have p3 := Real.exp_pos (-1.9)
  have k1 : Real.exp 1 * Real.exp 1 ≤ 7.39 := by nlinarith
  have k2 : 7.38 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have k3 : 5.164 ≤ Real.exp 1 * Real.exp 0.9 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

lemma tail_bound {θ T A : ℝ} {J : ℝ → ℝ} (hθ1 : θ < 267 / 1000)
    (hJ : ∀ x, HasDerivAt J (Real.exp (-((1 - θ) * x)) * Q0 x) x) (hTA : T < A)
    (k2 : 27 / 10 < T) (hlow : ∀ x, T ≤ x → x ≤ A → -2.31 * (x - T) ≤ Q0 x) :
    -0.834 ≤ J A - J T := by
  obtain ⟨x1, x2, x3⟩ := exp_bounds
  have l0 : 0 < 1 - θ := by linarith
  have hu : ∀ x, HasDerivAt (fun x => 2.31 * (Real.exp (-((1 - θ) * x)) *
      ((-T / (1 - θ) + 1 / (1 - θ) ^ 2) + 1 / (1 - θ) * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4)))
      (Real.exp (-((1 - θ) * x)) * (-2.31 * (x - T))) x := by
    intro x
    refine ((expD (1 - θ) (polyD (-T / (1 - θ) + 1 / (1 - θ) ^ 2) (1 / (1 - θ)) 0 0 0 x)).const_mul
      2.31).congr_deriv ?_
    field_simp
    ring
  have f3 := cmp hTA.le hu hJ (fun t t1 t2 =>
    mul_le_mul_of_nonneg_left (hlow t t1.le t2.le) (Real.exp_pos _).le)
  have f4 : 0 ≤ Real.exp (-((1 - θ) * A)) *
      ((-T / (1 - θ) + 1 / (1 - θ) ^ 2) + 1 / (1 - θ) * A + 0 * A ^ 2 + 0 * A ^ 3 + 0 * A ^ 4) := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    have : (-T / (1 - θ) + 1 / (1 - θ) ^ 2) + 1 / (1 - θ) * A + 0 * A ^ 2 + 0 * A ^ 3 + 0 * A ^ 4
        = (A - T) / (1 - θ) + 1 / (1 - θ) ^ 2 := by ring
    rw [this]
    have : 0 ≤ A - T := by linarith
    positivity
  have f5 : Real.exp (-((1 - θ) * T)) *
      ((-T / (1 - θ) + 1 / (1 - θ) ^ 2) + 1 / (1 - θ) * T + 0 * T ^ 2 + 0 * T ^ 3 + 0 * T ^ 4)
      ≤ 0.3606 := by
    have : (-T / (1 - θ) + 1 / (1 - θ) ^ 2) + 1 / (1 - θ) * T + 0 * T ^ 2 + 0 * T ^ 3 + 0 * T ^ 4
        = 1 / (1 - θ) ^ 2 := by ring
    rw [this, mul_one_div, div_le_iff₀ (by positivity)]
    have g1 : Real.exp (-((1 - θ) * T)) ≤ Real.exp (-1.9) := by
      refine Real.exp_le_exp.2 ?_
      norm_num
      nlinarith
    have g2 : (0.5372 : ℝ) ≤ (1 - θ) ^ 2 := by norm_num; nlinarith
    have g3 := g1.trans x3
    norm_num at g2 g3 ⊢
    linarith
  have f7 := mul_le_mul_of_nonneg_left f5 (show (0:ℝ) ≤ 2.31 by norm_num)
  have f8 := mul_nonneg (show (0:ℝ) ≤ 2.31 by norm_num) f4
  have f9 := (sub_le_sub f8 f7).trans f3
  refine le_trans ?_ f9
  norm_num

lemma area {a θ T A : ℝ} {J : ℝ → ℝ} (hθ0 : 0 < θ)
    (hJ : ∀ x, HasDerivAt J (Real.exp (-((1 - θ) * x)) * Q0 x) x) (hTA : T < A)
    (k1 : θ < 267 / 1000) (k2 : 27 / 10 < T) (k3 : a < 227 / 100) (_ha : 1 < a)
    (k4 : ∀ x, 0 ≤ x → x ≤ T → 1 + x - (a - 1) / 2 * x ^ 2 ≤ Q0 x)
    (hpos : ∀ x, 0 ≤ x → x ≤ T → 0 ≤ Q0 x)
    (hlow : ∀ x, T ≤ x → x ≤ A → -2.31 * (x - T) ≤ Q0 x) (f6 : J A ≤ J 0) : False := by
  obtain ⟨x1, x2, x3⟩ := exp_bounds
  have f1 := cmp (show (0:ℝ) ≤ 2 by norm_num)
    (fun x => expD 1 (polyD (-2 + (a - 1)) (-1 + (a - 1)) ((a - 1) / 2) 0 0 x)) hJ
    (fun t t1 t2 => by
      have g1 := k4 t t1.le (by linarith)
      have g2 := hpos t t1.le (by linarith)
      have g3 : Real.exp (-(1 * t)) ≤ Real.exp (-((1 - θ) * t)) :=
        Real.exp_le_exp.2 (by have := mul_pos hθ0 t1; linarith)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right g3 g2)
      linarith)
  have f2 := mono_le (show 2 ≤ T by linarith) hJ (fun t t1 t2 =>
    mul_nonneg (Real.exp_pos _).le (hpos t (by linarith) t2.le))
  have f3 := tail_bound k1 hJ hTA k2 hlow
  norm_num at f1 f3 x1 x2
  nlinarith

theorem core {a θ A : ℝ} {J : ℝ → ℝ} (h : Sys (a * θ ^ 2) Q0 Q1 Q2 Q3) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (ha : 0 < a) (hc : a * θ < (1 - θ) ^ 3)
    (i0 : Q0 0 = 1) (i1 : Q1 0 = 1) (i2 : Q2 0 = 1 - a) (i3 : Q3 0 = 1 - 2 * a * θ)
    (hJ : ∀ x, HasDerivAt J (Real.exp (-((1 - θ) * x)) * Q0 x) x) (hA : 0 < A)
    (zA : Q0 A = 0) (hmin : ∀ x, 0 ≤ x → J A ≤ J x) : ∀ x, A ≤ x → 0 ≤ Q0 x := by
  have hp : 0 < a * θ ^ 2 := by positivity
  have hp2 := pi_le hθ0 hc
  have cQ : Continuous Q0 := continuous_iff_continuousAt.2 fun x => (h.h0 x).continuousAt
  -- the real root
  obtain ⟨z, ⟨z0, z1⟩, hz⟩ : ∃ z ∈ Icc (3 / 4 : ℝ) 1, z ^ 3 * (1 - z) = a * θ ^ 2 := by
    have := intermediate_value_Icc' (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      (f := fun z : ℝ => z ^ 3 * (1 - z)) (by fun_prop)
    exact this ⟨by norm_num; exact hp.le, by norm_num; linarith⟩
  have z2 : z < 1 := lt_of_le_of_ne z1 (by rintro rfl; rw [sub_self, mul_zero] at hz; linarith)
  have hl : ∀ x, (1 - z) * (Q2 x + z * Q1 x + z ^ 2 * Q0 x) ≤ Q3 x := by
    have hd : ∀ x, HasDerivAt (fun x => Real.exp (-(z * x)) *
        (Q3 x - (1 - z) * (Q2 x + z * Q1 x + z ^ 2 * Q0 x))) 0 x := by
      intro x
      have hu : HasDerivAt (fun x => Q3 x - (1 - z) * (Q2 x + z * Q1 x + z ^ 2 * Q0 x)) _ x :=
        (h.h3 x).sub ((((h.h2 x).add ((h.h1 x).const_mul z)).add
          ((h.h0 x).const_mul (z ^ 2))).const_mul (1 - z))
      refine (expD z hu).congr_deriv ?_
      rw [← hz]; ring
    intro x
    have e := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) x 0
    simp only [i0, i1, i2, i3, mul_zero, neg_zero, Real.exp_zero, one_mul] at e
    have h0 : 0 ≤ 1 - 2 * a * θ - (1 - z) * (1 - a + z * 1 + z ^ 2 * 1) := by
      have h1 : (1 - z) * (1 - 2 * a * θ - (1 - z) * (1 - a + z * 1 + z ^ 2 * 1))
          = a * (θ - (1 - z)) ^ 2 := by linear_combination hz
      have h2 : 0 ≤ a * (θ - (1 - z)) ^ 2 := by positivity
      rw [← h1] at h2
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 h2
    rw [← e] at h0
    have := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 h0
    linarith
  have hcone : ∀ X, X ≤ A → 0 ≤ Q0 X → 0 ≤ Q1 X → 0 ≤ Q2 X → ∀ x, X ≤ x → 0 ≤ Q0 x :=
    fun X _ a0 a1 a2 => cone h.h0 h.h1 h.h2 (by linarith) z1 hl a0 a1 a2
  by_contra hcon
  have hJr : ∀ ε > 0, ¬ ∀ y, A < y → y < A + ε → Q0 y < Q0 A := by
    intro ε he hh
    have := anti_lt (show A < A + ε / 2 by linarith) hJ (fun t t1 t2 =>
      mul_neg_of_pos_of_neg (Real.exp_pos _) (by have := hh t t1 (by linarith); linarith))
    have := hmin (A + ε / 2) (by linarith)
    linarith
  have d1 : 0 ≤ Q1 A := by
    by_contra hh
    push Not at hh
    obtain ⟨ε, he, h5, -⟩ := sign_near' (h.h0 A) hh
    exact hJr ε he h5
  have d2 : Q2 A < 0 := by
    by_contra hh
    push Not at hh
    exact hcon (hcone A le_rfl zA.ge d1 hh)
  have d3 : 0 < Q1 A := by
    rcases d1.lt_or_eq with hh | hh
    · exact hh
    · obtain ⟨ε, he, h5, -⟩ := second h.h0 (h.h1 A) hh.symm d2
      exact absurd h5 (hJr ε he)
  obtain ⟨εA, heA, -, hleft⟩ := sign_near (h.h0 A) d3
  -- no cone point in [0,A]
  have nocone : ∀ X, 0 ≤ X → X ≤ A → 0 ≤ Q0 X → 0 ≤ Q1 X → 0 ≤ Q2 X → False :=
    fun X _ X1 a0 a1 a2 => hcon fun x hx => hcone X X1 a0 a1 a2 x (X1.trans hx)
  have ha1 : 1 < a := by
    by_contra hh
    push Not at hh
    exact nocone 0 le_rfl hA.le (by linarith) (by linarith) (by linarith)
  -- first zero
  have cT : IsCompact (Icc 0 A ∩ {y | Q0 y ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le cQ continuous_const)
  obtain ⟨T, ⟨⟨T1, T2⟩, T3⟩, T4⟩ := cT.exists_isLeast ⟨A, ⟨hA.le, le_rfl⟩, zA.le⟩
  change Q0 T ≤ 0 at T3
  have hT : 0 < T := lt_of_le_of_ne T1 (by rintro rfl; linarith)
  have hpos' : ∀ x, 0 ≤ x → x < T → 0 < Q0 x := by
    intro x x1 x2
    by_contra hh
    push Not at hh
    have := T4 ⟨⟨x1, by linarith⟩, hh⟩
    linarith
  have zT : Q0 T = 0 := by
    refine le_antisymm T3 ?_
    have : ∀ᶠ y in 𝓝[<] T, 0 ≤ Q0 y := by
      filter_upwards [Ioo_mem_nhdsLT hT] with y hy using (hpos' y hy.1.le hy.2).le
    exact ge_of_tendsto (cQ.continuousAt.mono_left nhdsWithin_le_nhds) this
  have hpos : ∀ x, 0 ≤ x → x ≤ T → 0 ≤ Q0 x := by
    intro x x1 x2
    rcases x2.lt_or_eq with hh | hh
    · exact (hpos' x x1 hh).le
    · rw [hh, zT]
  have hTl : ∀ ε > 0, ¬ ∀ y, T - ε < y → y < T → Q0 y < Q0 T := by
    intro ε he hh
    have m1 : 0 < min (ε / 2) (T / 2) := lt_min (by linarith) (by linarith)
    have a1 := min_le_left (ε / 2) (T / 2)
    have a2 := min_le_right (ε / 2) (T / 2)
    have := hh (T - min (ε / 2) (T / 2)) (by linarith) (by linarith)
    have := hpos (T - min (ε / 2) (T / 2)) (by linarith) (by linarith)
    linarith
  have t1 : Q1 T < 0 := by
    by_contra hh
    push Not at hh
    rcases hh.lt_or_eq with h6 | h6
    · obtain ⟨ε, he, -, h5⟩ := sign_near (h.h0 T) h6
      exact hTl ε he h5
    · rcases le_or_gt 0 (Q2 T) with h7 | h7
      · exact nocone T T1 T2 zT.ge h6.le h7
      · obtain ⟨ε, he, -, h5⟩ := second h.h0 (h.h1 T) h6.symm h7
        exact hTl ε he h5
  have hTA : T < A := lt_of_le_of_ne T2 (by rintro rfl; linarith)
  have hint : ∀ T' S, 0 ≤ T' → S ≤ A → T' < S → Q0 T' = 0 → Q0 S = 0 →
      (∀ y, T' < y → y < S → Q0 y < 0) →
      0 < Q2 T' ∧ Q3 T' < 0 ∧ Q1 T' ≤ 0 ∧ ∀ x, T' ≤ x → x ≤ S → Q1 T' ≤ Q1 x := by
    intro T' S h1 h2 h3 h4 h5 h6
    refine bad_neg h hp h3 h4 h5 h6 ?_
    by_contra hh
    push Not at hh
    exact nocone S (by linarith) h2 h5.ge (end_nonneg h h3 h5 h6) hh
  have hTbad : 0 < Q2 T ∧ Q3 T < 0 := by
    obtain ⟨ε, he, h5, -⟩ := sign_near' (h.h0 T) t1
    have m1 : 0 < min (ε / 2) ((A - T) / 2) := lt_min (by linarith) (by linarith)
    have a1 := min_le_left (ε / 2) ((A - T) / 2)
    have a2 := min_le_right (ε / 2) ((A - T) / 2)
    obtain ⟨T', S, b1, b2, b3, b4, b5, b6, b7⟩ := neg_interval cQ
      (x := T + min (ε / 2) ((A - T) / 2)) (B := T) (A := A) (by linarith) (by linarith) zT.ge zA.ge
      (by have := h5 (T + min (ε / 2) ((A - T) / 2)) (by linarith) (by linarith); linarith)
    have : T' = T := by
      rcases b1.lt_or_eq with h8 | h8
      · have := h5 T' h8 (by linarith); linarith
      · exact h8.symm
    subst this
    have := hint T' S T1 b4 (by linarith) b5 b6 b7
    exact ⟨this.1, this.2.1⟩
  obtain ⟨k1, k2, k3, k4⟩ := first_lobe h hθ0 hθ1 ha1 hc i0 i1 i2 i3 hT hpos zT t1.le
    hTbad.1 hTbad.2
  norm_num at k1 k2 k3
  -- energy bound
  have hV : ∀ x, 0 ≤ x → a * θ ^ 2 * (Q1 x ^ 2 - 2 * (Q0 x * Q2 x)) - Q3 x ^ 2 ≤
      a * θ ^ 2 * (2 * a - 1) := by
    intro x hx
    have hd : ∀ x, HasDerivAt
        (fun x => a * θ ^ 2 * (Q1 x ^ 2 - 2 * (Q0 x * Q2 x)) - Q3 x ^ 2) (-2 * Q3 x ^ 2) x := by
      intro x
      have := ((((h.h1 x).pow 2).sub (((h.h0 x).mul (h.h2 x)).const_mul 2)).const_mul
        (a * θ ^ 2)).sub ((h.h3 x).pow 2)
      exact this.congr_deriv (by push_cast; ring)
    have := anti_le hx hd (fun t _ _ => by have := sq_nonneg (Q3 t); linarith)
    simp only [i0, i1, i2, i3] at this
    have := sq_nonneg (1 - 2 * a * θ)
    linarith
  have hDb : ∀ T', 0 ≤ T' → Q0 T' = 0 → 0 < Q2 T' → Q3 T' < 0 → Q1 T' ≤ 0 → -2.31 ≤ Q1 T' := by
    intro T' h1 h2 h3 h4 h5
    have e1 := hV T' h1
    rw [h2] at e1
    have e2 := hl T'
    rw [h2] at e2
    have e3 : -Q3 T' ≤ (1 - z) * z * (-Q1 T') := by
      have := mul_nonneg (show 0 ≤ 1 - z by linarith) h3.le
      linarith
    have e4 : Q3 T' ^ 2 ≤ ((1 - z) * z * (-Q1 T')) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ -Q3 T') e3 2
      linarith
    have e5 : ((1 - z) * z * (-Q1 T')) ^ 2 ≤ a * θ ^ 2 / 3 * Q1 T' ^ 2 := by
      have : ((1 - z) * z) ^ 2 ≤ a * θ ^ 2 / 3 := by
        rw [← hz]
        have : 0 ≤ (1 - z) * z ^ 2 * (z / 3 - (1 - z)) :=
          mul_nonneg (mul_nonneg (by linarith) (sq_nonneg z)) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (Q1 T'))
      linarith
    have e6 : a * θ ^ 2 * (Q1 T' ^ 2 * (2 / 3)) ≤ a * θ ^ 2 * (2 * a - 1) := by linarith
    have e7 := le_of_mul_le_mul_left e6 hp
    by_contra hh
    push Not at hh
    norm_num at hh
    nlinarith
  have hlow : ∀ x, T ≤ x → x ≤ A → -2.31 * (x - T) ≤ Q0 x := by
    intro x x1 x2
    rcases le_or_gt 0 (Q0 x) with hh | hh
    · have : 0 ≤ x - T := by linarith
      norm_num; linarith
    · obtain ⟨T', S, b1, b2, b3, b4, b5, b6, b7⟩ := neg_interval cQ x1 x2 zT.ge zA.ge hh
      obtain ⟨c1, c2, c3, c4⟩ := hint T' S (by linarith) b4 (by linarith) b5 b6 b7
      have c5 := hDb T' (by linarith) b5 c1 c2 c3
      have := cmp b2.le (polyD 0 (-2.31) 0 0 0) h.h0 (fun t t1 t2 => by
        have := c4 t t1.le (by linarith); linarith)
      norm_num at this ⊢
      linarith
  exact area hθ0 hJ hTA k1 k2 k3 ha1 k4 hpos hlow (hmin 0 le_rfl)

/-! ### Uniqueness of Laplace transforms -/

lemma poly_int {G : ℝ → ℝ} (hG : ∀ n : ℕ, IntegrableOn (fun x => Real.exp (-x) ^ n * G x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) ^ n * G x = 0) (P : Polynomial ℝ) :
    IntegrableOn (fun x => P.eval (Real.exp (-x)) * G x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), P.eval (Real.exp (-x)) * G x = 0 := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR =>
    have e : (fun x => (P + R).eval (Real.exp (-x)) * G x) =
        fun x => P.eval (Real.exp (-x)) * G x + R.eval (Real.exp (-x)) * G x := by
      funext x; rw [Polynomial.eval_add]; ring
    rw [e]
    refine ⟨hP.1.add hR.1, ?_⟩
    rw [integral_add hP.1 hR.1, hP.2, hR.2, add_zero]
  | monomial n a =>
    have e : (fun x => ((Polynomial.monomial n) a).eval (Real.exp (-x)) * G x) =
        fun x => a * (Real.exp (-x) ^ n * G x) := by
      funext x; rw [Polynomial.eval_monomial]; ring
    rw [e]
    refine ⟨(hG n).1.const_mul a, ?_⟩
    rw [integral_const_mul, (hG n).2, mul_zero]

lemma cont_int {G : ℝ → ℝ} (hG : ∀ n : ℕ, IntegrableOn (fun x => Real.exp (-x) ^ n * G x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) ^ n * G x = 0) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    ∫ x in Ioi (0 : ℝ), Φ (Real.exp (-x)) * G x = 0 := by
  have iG : IntegrableOn G (Ioi 0) := by simpa using (hG 0).1
  have hmem : ∀ x : ℝ, 0 < x → Real.exp (-x) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hΦ.continuousOn
  have iΦ : IntegrableOn (fun x => Φ (Real.exp (-x)) * G x) (Ioi 0) := by
    refine Integrable.bdd_mul (c := C) iG (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hC _ (hmem x hx)
  have hN : 0 ≤ ∫ x in Ioi (0 : ℝ), ‖G x‖ := integral_nonneg fun x => norm_nonneg _
  have key : ∀ ε > 0, |∫ x in Ioi (0 : ℝ), Φ (Real.exp (-x)) * G x| ≤
      ε * ∫ x in Ioi (0 : ℝ), ‖G x‖ := by
    intro ε he
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 Φ hΦ.continuousOn ε he
    obtain ⟨P1, P2⟩ := poly_int hG P
    have e : ∫ x in Ioi (0 : ℝ), Φ (Real.exp (-x)) * G x =
        ∫ x in Ioi (0 : ℝ), (Φ (Real.exp (-x)) * G x - P.eval (Real.exp (-x)) * G x) := by
      rw [integral_sub iΦ P1, P2, sub_zero]
    rw [e, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (iG.norm.const_mul ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have := hP _ (hmem x hx)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
  by_contra hne
  have hpos := abs_pos.2 hne
  have := key (|∫ x in Ioi (0 : ℝ), Φ (Real.exp (-x)) * G x| / (2 * ((∫ x in Ioi (0 : ℝ), ‖G x‖) + 1)))
    (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

lemma laplace_unique {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) {S : ℝ}
    (h : ∀ s, S < s → IntegrableOn (fun x => Real.exp (-(s * x)) * g x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * g x = 0) : ∀ x, 0 ≤ x → g x = 0 := by
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ, G = fun x => Real.exp (-((S + 1) * x)) * g x := ⟨_, rfl⟩
  have hG : ∀ n : ℕ, IntegrableOn (fun x => Real.exp (-x) ^ n * G x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) ^ n * G x = 0 := by
    intro n
    have e : (fun x => Real.exp (-x) ^ n * G x) =
        fun x => Real.exp (-((S + 1 + n) * x)) * g x := by
      funext x
      rw [hGd, ← Real.exp_nat_mul]
      simp only []
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [e]
    exact h _ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have cG : ContinuousOn G (Ioi 0) := by
    rw [hGd]
    exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-((S + 1) * x))).continuousOn.mul
      (hc.mono Ioi_subset_Ici_self)
  have hae : ∀ᵐ x, x ∈ Ioi (0 : ℝ) → G x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
      (cG.locallyIntegrableOn measurableSet_Ioi) ?_
    intro φ φ1 φ2 φ3
    have hzero : ∀ x, x ≤ 0 → φ x = 0 := by
      intro x hx
      by_contra hh
      have := φ3 (subset_tsupport φ (Function.mem_support.2 hh))
      exact absurd this (not_lt.2 hx)
    obtain ⟨R, hR⟩ := φ2.isCompact.isBounded.subset_closedBall 0
    have hbig : ∀ x, R < x → φ x = 0 := by
      intro x hx
      by_contra hh
      have := hR (subset_tsupport φ (Function.mem_support.2 hh))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_abs_self x]
    have hΦ : Continuous fun t : ℝ => φ (-Real.log t) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      rcases eq_or_ne t 0 with rfl | ht
      · have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.log t < -R :=
          Real.tendsto_log_nhdsNE_zero.eventually (eventually_lt_atBot (-R))
        rw [eventually_nhdsWithin_iff] at h1
        have h2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t : ℝ => φ (-Real.log t) := by
          filter_upwards [h1] with t ht
          rcases eq_or_ne t 0 with rfl | h0
          · simp [hzero 0 le_rfl]
          · exact (hbig _ (by have := ht h0; linarith)).symm
        exact continuousAt_const.congr h2
      · exact φ1.continuous.continuousAt.comp (Real.continuousAt_log ht).neg
    have := cont_int hG hΦ
    simp only [Real.log_exp, neg_neg] at this
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
    · simpa only [smul_eq_mul] using this
    · intro x hx
      rw [hzero x (not_lt.1 hx), zero_smul]
  have h1 : EqOn G (fun _ => 0) (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioi cG continuousOn_const
    exact (ae_restrict_iff' measurableSet_Ioi).2 hae
  have h2 : ∀ x, 0 < x → g x = 0 := by
    intro x hx
    have := h1 hx
    rw [hGd] at this
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  intro x hx
  rcases hx.lt_or_eq with h3 | h3
  · exact h2 x h3
  · subst h3
    have h4 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hc 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h5 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (h2 y hy).symm
    exact tendsto_nhds_unique h4 h5

/-! ### The explicit scale function -/

lemma exists_state (p k : ℝ) : ∃ N0 N1 N2 G : ℝ → ℝ, (∀ x, HasDerivAt N0 (N1 x) x) ∧
    (∀ x, HasDerivAt N1 (N2 x) x) ∧ (∀ x, HasDerivAt N2 (G x) x) ∧
    (∀ x, HasDerivAt G (k * G x - p * N0 x) x) ∧ N0 0 = 0 ∧ N1 0 = 0 ∧ N2 0 = 0 ∧ G 0 = p ∧
    ∃ C K : ℝ, ∀ x, 0 ≤ x → |N0 x| ≤ C * Real.exp (K * x) ∧ |N1 x| ≤ C * Real.exp (K * x) ∧
      |N2 x| ≤ C * Real.exp (K * x) ∧ |G x| ≤ C * Real.exp (K * x) := by
  let M : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -p, 0, 0, k])
  have hM : ∀ v : Fin 4 → ℝ, M v = ![v 1, v 2, v 3, k * v 3 - p * v 0] := by
    intro v
    funext i
    fin_cases i <;>
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  let y : ℝ → (Fin 4 → ℝ) := fun x => (NormedSpace.exp (x • M)) ![0, 0, 0, p]
  have hy : ∀ x, HasDerivAt y (M (y x)) x := by
    intro x
    have := (hasDerivAt_exp_smul_const' M x).clm_apply (hasDerivAt_const x ![0, 0, 0, p])
    simpa [y] using this
  have hc : ∀ x i, HasDerivAt (fun x => y x i) (M (y x) i) x := fun x i =>
    (hasDerivAt_pi.1 (hy x)) i
  have y0 : y 0 = ![0, 0, 0, p] := by simp [y]
  have hb : ∀ x, 0 ≤ x → ‖y x‖ ≤ ‖y 0‖ * Real.exp (‖M‖ * x) := by
    intro x hx
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := fun x => M (y x))
      (δ := ‖y 0‖) (K := ‖M‖) (ε := 0) (a := 0) (b := x)
      (fun t _ => (hy t).continuousAt.continuousWithinAt)
      (fun t _ => (hy t).hasDerivWithinAt) le_rfl
      (fun t _ => by simpa using M.le_opNorm (y t)) x ⟨hx, le_rfl⟩
    rwa [gronwallBound_ε0, sub_zero] at this
  have hb' : ∀ x, 0 ≤ x → ∀ i, |y x i| ≤ ‖y 0‖ * Real.exp (‖M‖ * x) := fun x hx i =>
    (norm_le_pi_norm (y x) i).trans (hb x hx)
  refine ⟨fun x => y x 0, fun x => y x 1, fun x => y x 2, fun x => y x 3, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ‖y 0‖, ‖M‖, fun x hx => ⟨hb' x hx 0, hb' x hx 1, hb' x hx 2, hb' x hx 3⟩⟩
  · intro x; have := hc x 0; rw [hM] at this; simpa using this
  · intro x; have := hc x 1; rw [hM] at this; simpa using this
  · intro x; have := hc x 2; rw [hM] at this; simpa using this
  · intro x; have := hc x 3; rw [hM] at this; simpa using this
  all_goals simp [y0]

lemma int_bd {u : ℝ → ℝ} {C K z : ℝ} (cu : Continuous u)
    (b : ∀ x, 0 ≤ x → |u x| ≤ C * Real.exp (K * x)) (hz : K < z) :
    IntegrableOn (fun x => Real.exp (-(z * x)) * u x) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hz)).const_mul C)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(z * x)) * |u x| ≤ Real.exp (-(z * x)) * (C * Real.exp (K * x)) :=
        mul_le_mul_of_nonneg_left (b x (le_of_lt hx)) (Real.exp_pos _).le
    _ = C * Real.exp (-(z - K) * x) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma lap {u u' : ℝ → ℝ} {C C' K z : ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (cu' : Continuous u')
    (b : ∀ x, 0 ≤ x → |u x| ≤ C * Real.exp (K * x))
    (b' : ∀ x, 0 ≤ x → |u' x| ≤ C' * Real.exp (K * x)) (hz : K < z) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(z * x)) * u' x =
      z * (∫ x in Ioi (0 : ℝ), Real.exp (-(z * x)) * u x) - u 0 := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have i1 := int_bd cu b hz
  have i2 := int_bd cu' b' hz
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => Real.exp (-(z * x)) * u x)
      (Real.exp (-(z * x)) * u' x - z * (Real.exp (-(z * x)) * u x)) x := fun x _ =>
    (expD z (hu x)).congr_deriv (by ring)
  have ht : Tendsto (fun x => Real.exp (-(z * x)) * u x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(z - K) * x)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by linarith : -(z - K) < 0))).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(z * x)) * |u x| ≤ Real.exp (-(z * x)) * (C * Real.exp (K * x)) :=
          mul_le_mul_of_nonneg_left (b x hx) (Real.exp_pos _).le
      _ = C * Real.exp (-(z - K) * x) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i2.sub (i1.const_mul z)) ht
  rw [integral_sub i2 (i1.const_mul z), integral_const_mul] at this
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at this
  linarith

lemma sc {u u' : ℝ → ℝ} (h : ∀ x, HasDerivAt u (u' x) x) (k r x : ℝ) :
    HasDerivAt (fun s => u (s / k) / r) (u' (x / k) / (r * k)) x := by
  have := ((h (x / k)).comp x ((hasDerivAt_id' x).div_const k)).div_const r
  refine this.congr_deriv ?_
  rw [mul_one_div, div_div, mul_comm k r]

lemma core_app {p m : ℝ} {N0 N1 N2 G w1 w2 : ℝ → ℝ} (hp : 0 < p) (hm : 0 < m) (hpm : p < m)
    (h0 : ∀ x, HasDerivAt N0 (N1 x) x) (h1 : ∀ x, HasDerivAt N1 (N2 x) x)
    (h2 : ∀ x, HasDerivAt N2 (G x) x) (h3 : ∀ x, HasDerivAt G ((1 + m) * G x - p * N0 x) x)
    (i0 : N0 0 = 0) (i1 : N1 0 = 0) (i2 : N2 0 = 0) (i3 : G 0 = p)
    (hw1 : ∀ x, HasDerivAt w1 (w2 x) x)
    (hw2 : ∀ x, w2 x = Real.exp (-x) * (m ^ 2 * G x + (1 - m) * p * N0 x - p * N1 x))
    {A : ℝ} (hA : 0 < A) (hmin : ∀ x, 0 ≤ x → w1 A ≤ w1 x) : ∀ x, A ≤ x → 0 ≤ w2 x := by
  have hk : 0 < 1 + m := by linarith
  obtain ⟨X0, e0⟩ : ∃ X : ℝ → ℝ, X = fun x => m ^ 2 * G x + (1 - m) * p * N0 x - p * N1 x :=
    ⟨_, rfl⟩
  obtain ⟨X1, e1⟩ : ∃ X : ℝ → ℝ, X = fun x => m ^ 2 * ((1 + m) * G x - p * N0 x) +
    (1 - m) * p * N1 x - p * N2 x := ⟨_, rfl⟩
  obtain ⟨X2, e2⟩ : ∃ X : ℝ → ℝ, X = fun x => m ^ 2 * ((1 + m) * ((1 + m) * G x - p * N0 x)
    - p * N1 x) + (1 - m) * p * N2 x - p * G x := ⟨_, rfl⟩
  obtain ⟨X3, e3⟩ : ∃ X : ℝ → ℝ, X = fun x => m ^ 2 * ((1 + m) * ((1 + m) *
    ((1 + m) * G x - p * N0 x) - p * N1 x) - p * N2 x) + (1 - m) * p * G x
    - p * ((1 + m) * G x - p * N0 x) := ⟨_, rfl⟩
  have d0 : ∀ x, HasDerivAt X0 (X1 x) x := by
    intro x; rw [e0, e1]
    exact (((h3 x).const_mul (m ^ 2)).add ((h0 x).const_mul ((1 - m) * p))).sub
      ((h1 x).const_mul p)
  have dH : ∀ x, HasDerivAt (fun x => (1 + m) * G x - p * N0 x)
      ((1 + m) * ((1 + m) * G x - p * N0 x) - p * N1 x) x := fun x =>
    ((h3 x).const_mul (1 + m)).sub ((h0 x).const_mul p)
  have dH2 : ∀ x, HasDerivAt (fun x => (1 + m) * ((1 + m) * G x - p * N0 x) - p * N1 x)
      ((1 + m) * ((1 + m) * ((1 + m) * G x - p * N0 x) - p * N1 x) - p * N2 x) x := fun x =>
    ((dH x).const_mul (1 + m)).sub ((h1 x).const_mul p)
  have dH3 : ∀ x, HasDerivAt
      (fun x => (1 + m) * ((1 + m) * ((1 + m) * G x - p * N0 x) - p * N1 x) - p * N2 x)
      ((1 + m) * ((1 + m) * ((1 + m) * ((1 + m) * G x - p * N0 x) - p * N1 x) - p * N2 x)
        - p * G x) x := fun x =>
    ((dH2 x).const_mul (1 + m)).sub ((h2 x).const_mul p)
  have d1 : ∀ x, HasDerivAt X1 (X2 x) x := by
    intro x; rw [e1, e2]
    exact (((dH x).const_mul (m ^ 2)).add ((h1 x).const_mul ((1 - m) * p))).sub
      ((h2 x).const_mul p)
  have d2 : ∀ x, HasDerivAt X2 (X3 x) x := by
    intro x; rw [e2, e3]
    exact (((dH2 x).const_mul (m ^ 2)).add ((h2 x).const_mul ((1 - m) * p))).sub
      ((h3 x).const_mul p)
  have d3 : ∀ x, HasDerivAt X3 ((1 + m) * X3 x - p * X0 x) x := by
    intro x; rw [e3, e0]
    refine ((((dH3 x).const_mul (m ^ 2)).add ((h3 x).const_mul ((1 - m) * p))).sub
      ((dH x).const_mul p)).congr_deriv ?_
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = p * m ^ 2 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have hS : Sys (p / (m ^ 2 * (1 + m) ^ 2) * (m / (1 + m)) ^ 2) (fun s => X0 (s / (1 + m)) / r)
      (fun s => X1 (s / (1 + m)) / (r * (1 + m)))
      (fun s => X2 (s / (1 + m)) / (r * (1 + m) * (1 + m)))
      (fun s => X3 (s / (1 + m)) / (r * (1 + m) * (1 + m) * (1 + m))) := by
    refine ⟨sc d0 _ _, sc d1 _ _, sc d2 _ _, fun x => ?_⟩
    refine (sc d3 (1 + m) (r * (1 + m) * (1 + m) * (1 + m)) x).congr_deriv ?_
    field_simp
  have w2A : w2 A = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hw1 A)
    filter_upwards [lt_mem_nhds hA] with x hx using hmin x hx.le
  have X0A : X0 A = 0 := by
    rw [hw2] at w2A
    rw [e0]
    exact (mul_eq_zero.1 w2A).resolve_left (Real.exp_pos _).ne'
  have hth : 1 - m / (1 + m) = 1 / (1 + m) := by field_simp; ring
  have hfin := core (J := fun s => w1 (s / (1 + m)) / (r / (1 + m))) (A := (1 + m) * A) hS
    (by positivity) (by rw [div_lt_one hk]; linarith) (by positivity)
    (by
      rw [hth]
      have : p / (m ^ 2 * (1 + m) ^ 2) * (m / (1 + m)) = (p / m) * (1 / (1 + m)) ^ 3 := by
        field_simp
      rw [this]
      have h5 : p / m < 1 := (div_lt_one hm).2 hpm
      have h6 : 0 < (1 / (1 + m)) ^ 3 := by positivity
      nlinarith)
    (by simp only [zero_div, e0, i0, i1, i3, hr]; field_simp; ring)
    (by simp only [zero_div, e1, i0, i1, i2, i3, hr]; field_simp; ring)
    (by simp only [zero_div, e2, i0, i1, i2, i3, hr]; field_simp; ring)
    (by simp only [zero_div, e3, i0, i1, i2, i3, hr]; field_simp; ring)
    (by
      intro x
      refine (sc hw1 (1 + m) (r / (1 + m)) x).congr_deriv ?_
      rw [hw2, hth, e0, div_mul_cancel₀ _ hk.ne', mul_div_assoc]
      congr 2; ring)
    (by positivity)
    (by
      rw [mul_div_cancel_left₀ _ hk.ne', X0A, zero_div])
    (by
      intro x hx
      rw [mul_div_cancel_left₀ _ hk.ne']
      exact div_le_div_of_nonneg_right (hmin _ (by positivity)) (by positivity))
  intro x hx
  have := hfin ((1 + m) * x) (mul_le_mul_of_nonneg_left hx hk.le)
  rw [mul_div_cancel_left₀ _ hk.ne'] at this
  rw [hw2]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have h7 := mul_nonneg this r0.le
  rw [div_mul_cancel₀ _ r0.ne', e0] at h7
  exact h7

/-! ### All facts about one scale function -/

open OMA.S_finance_erlang_dividend_barrier in
lemma renewal_int {N0 N1 N2 G : ℝ → ℝ}
    (h0 : ∀ x, HasDerivAt N0 (N1 x) x) (h1 : ∀ x, HasDerivAt N1 (N2 x) x)
    (h2 : ∀ x, HasDerivAt N2 (G x) x) (cG : Continuous G)
    (i0 : N0 0 = 0) (i1 : N1 0 = 0) (i2 : N2 0 = 0) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, (Real.exp (-(x - y)) * G (x - y)) * f y = Real.exp (-x) * N0 x := by
  have hd : ∀ y ∈ uIcc 0 x, HasDerivAt
      (fun y => -(N0 (x - y) + N1 (x - y) * y + N2 (x - y) * (y ^ 2 / 2)))
      (G (x - y) * (y ^ 2 / 2)) y := by
    intro y _
    have a0 := (h0 (x - y)).comp_const_sub x y
    have a1 := ((h1 (x - y)).comp_const_sub x y).mul (hasDerivAt_id' y)
    have a2 := ((h2 (x - y)).comp_const_sub x y).mul ((hasDerivAt_pow 2 y).div_const 2)
    refine ((a0.add a1).add a2).neg.congr_deriv ?_
    push_cast
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e : (fun y => (Real.exp (-(x - y)) * G (x - y)) * f y) =
      fun y => Real.exp (-x) * (G (x - y) * (y ^ 2 / 2)) := by
    funext y
    have : Real.exp (-x) = Real.exp (-(x - y)) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; unfold f; ring
  rw [e, intervalIntegral.integral_const_mul, hi]
  simp [i0, i1, i2]

open OMA.S_finance_erlang_dividend_barrier in
theorem explicit {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ w w1 w2 : ℝ → ℝ, IsScale q c w ∧ (∀ x, HasDerivAt w (w1 x) x) ∧
      (∀ x, HasDerivAt w1 (w2 x) x) ∧ w 0 = 1 / c ∧ w1 0 = (1 + q) / c ^ 2 ∧ 0 < w2 0 ∧
      (∀ x, c * w1 x - (1 + q) * w x + ∫ y in (0 : ℝ)..x, w (x - y) * f y = 0) ∧
      (∃ C K : ℝ, ∀ x, 0 ≤ x → |w1 x| ≤ C * Real.exp (K * x)) ∧
      (∃ S : ℝ, ∀ s, S < s → c * s - (1 + q) + ((1 + s) ^ 3)⁻¹ ≠ 0 ∧
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * w1 x =
          s * (1 / (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹)) - 1 / c) ∧
      (∀ A, 0 < A → (∀ x, 0 ≤ x → w1 A ≤ w1 x) → ∀ x, A ≤ x → 0 ≤ w2 x) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / c := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + q) / c := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have m0 : 0 < m := by rw [hm]; positivity
  have hpm : p < m := by
    rw [hp, hm]; exact div_lt_div_of_pos_right (by linarith) hc
  have cp : c * p = 1 := by rw [hp]; field_simp
  have cm : c * m = 1 + q := by rw [hm]; field_simp
  obtain ⟨N0, N1, N2, G, h0, h1, h2, h3, i0, i1, i2, i3, C, K, hb⟩ := exists_state p (1 + m)
  have c0 : Continuous N0 := continuous_iff_continuousAt.2 fun x => (h0 x).continuousAt
  have c1 : Continuous N1 := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have c2 : Continuous N2 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.2 fun x => (h3 x).continuousAt
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun x => Real.exp (-x) * G x := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : ℝ → ℝ, w = fun x => Real.exp (-x) * (m * G x - p * N0 x) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : ℝ → ℝ, w = fun x => Real.exp (-x) *
    (m ^ 2 * G x + (1 - m) * p * N0 x - p * N1 x) := ⟨_, rfl⟩
  have hE : ∀ x, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
    intro x
    exact ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  have dw : ∀ x, HasDerivAt w (w1 x) x := by
    intro x; rw [hw, hw1]
    exact ((hE x).mul (h3 x)).congr_deriv (by ring)
  have dw1 : ∀ x, HasDerivAt w1 (w2 x) x := by
    intro x; rw [hw1, hw2]
    exact ((hE x).mul (((h3 x).const_mul m).sub ((h0 x).const_mul p))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (dw x).continuousAt
  have cw1 : Continuous w1 := continuous_iff_continuousAt.2 fun x => (dw1 x).continuousAt
  have C0 : 0 ≤ C := by
    have := (hb 0 le_rfl).1
    rw [i0] at this
    simpa using this
  have bw : ∀ x, 0 ≤ x → |w x| ≤ C * Real.exp (K * x) := by
    intro x hx
    rw [hw, abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact (mul_le_of_le_one_left (abs_nonneg _) e1).trans (hb x hx).2.2.2
  have bw1 : ∀ x, 0 ≤ x → |w1 x| ≤ ((m + p) * C) * Real.exp (K * x) := by
    intro x hx
    rw [hw1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine (mul_le_of_le_one_left (abs_nonneg _) e1).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos m0, abs_of_pos p0]
    have a1 := mul_le_mul_of_nonneg_left (hb x hx).2.2.2 m0.le
    have a2 := mul_le_mul_of_nonneg_left (hb x hx).1 p0.le
    linarith
  -- Laplace transform of `w`
  have hL : ∀ s, max K 0 < s → c * s - (1 + q) + ((1 + s) ^ 3)⁻¹ ≠ 0 ∧
      IntegrableOn (fun x => Real.exp (-(s * x)) * w x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * w x =
        1 / (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹) := by
    intro s hs
    have hsK : K < s := (le_max_left _ _).trans_lt hs
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
    have hz : K < 1 + s := by linarith
    have l0 := lap h0 c1 (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2.1) hz
    have l1 := lap h1 c2 (fun x hx => (hb x hx).2.1) (fun x hx => (hb x hx).2.2.1) hz
    have l2 := lap h2 cG (fun x hx => (hb x hx).2.2.1) (fun x hx => (hb x hx).2.2.2) hz
    have bG' : ∀ x, 0 ≤ x → |(1 + m) * G x - p * N0 x| ≤ ((1 + m + p) * C) * Real.exp (K * x) := by
      intro x hx
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + m), abs_of_pos p0]
      have a1 := mul_le_mul_of_nonneg_left (hb x hx).2.2.2 (by linarith : 0 ≤ 1 + m)
      have a2 := mul_le_mul_of_nonneg_left (hb x hx).1 p0.le
      linarith
    have l3 := lap h3 (by fun_prop) (fun x hx => (hb x hx).2.2.2) bG' hz
    have iG := int_bd cG (fun x hx => (hb x hx).2.2.2) hz
    have iN := int_bd c0 (fun x hx => (hb x hx).1) hz
    have e : (fun x => Real.exp (-((1 + s) * x)) * ((1 + m) * G x - p * N0 x)) = fun x =>
        (1 + m) * (Real.exp (-((1 + s) * x)) * G x) - p * (Real.exp (-((1 + s) * x)) * N0 x) := by
      funext x; ring
    rw [e, integral_sub (iG.const_mul _) (iN.const_mul _), integral_const_mul,
      integral_const_mul, i3] at l3
    rw [i0] at l0
    rw [i1] at l1
    rw [i2] at l2
    have e2 : (fun x => Real.exp (-(s * x)) * w x) =
        fun x => Real.exp (-((1 + s) * x)) * G x := by
      funext x
      rw [hw]
      have : Real.exp (-((1 + s) * x)) = Real.exp (-(s * x)) * Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [e2]
    generalize (∫ x in Ioi (0 : ℝ), Real.exp (-((1 + s) * x)) * G x) = g at *
    generalize (∫ x in Ioi (0 : ℝ), Real.exp (-((1 + s) * x)) * N0 x) = n0 at *
    generalize (∫ x in Ioi (0 : ℝ), Real.exp (-((1 + s) * x)) * N1 x) = n1 at *
    generalize (∫ x in Ioi (0 : ℝ), Real.exp (-((1 + s) * x)) * N2 x) = n2 at *
    have hg : n0 = ((1 + s) ^ 3)⁻¹ * g := by
      rw [eq_inv_mul_iff_mul_eq₀ (by positivity), l2, l1, l0]; ring
    have hmain : (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹) * g = 1 := by
      rw [hg] at l3
      linear_combination (-c) * l3 + g * cm + (((1 + s) ^ 3)⁻¹ * g * (-1) + 1) * cp * (-1) * (-1)
    have hne : c * s - (1 + q) + ((1 + s) ^ 3)⁻¹ ≠ 0 := left_ne_zero_of_mul_eq_one hmain
    exact ⟨hne, iG, by rw [eq_div_iff hne, mul_comm]; exact hmain⟩
  refine ⟨w, w1, w2, ⟨cw.continuousOn, max K 0, fun s hs => (hL s hs).2⟩, dw, dw1, ?_, ?_, ?_, ?_, ⟨_, K, bw1⟩, ⟨max K 0, fun s hs => ?_⟩, ?_⟩
  · rw [hw]; simp [i3, hp]
  · rw [hw1]; simp only [i3, i0, neg_zero, Real.exp_zero, hp, hm]; field_simp; ring
  · rw [hw2]; simp only [i3, i0, i1, neg_zero, Real.exp_zero, mul_zero, one_mul, add_zero, sub_zero]
    positivity
  · intro x
    have := renewal_int h0 h1 h2 cG i0 i1 i2 x
    rw [hw, hw1]
    simp only []
    rw [this]
    linear_combination (Real.exp (-x) * G x) * cm - (Real.exp (-x) * N0 x) * cp
  · obtain ⟨b0, b1, b2⟩ := hL s hs
    refine ⟨b0, ?_⟩
    have := lap dw cw1 bw bw1 ((le_max_left _ _).trans_lt hs)
    rw [this, b2, hw]
    simp [i3, hp]
  · intro A hA hmin
    exact core_app p0 m0 hpm h0 h1 h2 h3 i0 i1 i2 i3 dw1 (fun x => by rw [hw2]) hA hmin

open OMA.S_finance_erlang_dividend_barrier in
theorem pack {q c : ℝ} (hq : 0 < q) (hc : 0 < c) {W : ℝ → ℝ} (hW : IsScale q c W) :
    ∃ w w1 w2 : ℝ → ℝ, (∀ x, 0 ≤ x → W x = w x) ∧ (∀ x, HasDerivAt w (w1 x) x) ∧
      (∀ x, HasDerivAt w1 (w2 x) x) ∧ w 0 = 1 / c ∧ w1 0 = (1 + q) / c ^ 2 ∧ 0 < w2 0 ∧
      (∀ x, c * w1 x - (1 + q) * w x + ∫ y in (0 : ℝ)..x, w (x - y) * f y = 0) ∧
      (∃ C K : ℝ, ∀ x, 0 ≤ x → |w1 x| ≤ C * Real.exp (K * x)) ∧
      (∃ S : ℝ, ∀ s, S < s → c * s - (1 + q) + ((1 + s) ^ 3)⁻¹ ≠ 0 ∧
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * w1 x =
          s * (1 / (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹)) - 1 / c) ∧
      (∀ A, 0 < A → (∀ x, 0 ≤ x → w1 A ≤ w1 x) → ∀ x, A ≤ x → 0 ≤ w2 x) := by
  obtain ⟨w, w1, w2, ⟨cw, T, hT⟩, hrest⟩ := explicit hq hc
  refine ⟨w, w1, w2, ?_, hrest⟩
  obtain ⟨cW, S, hS⟩ := hW
  have := laplace_unique (g := fun x => W x - w x) (S := max S T) (cW.sub cw) (by
    intro s hs
    obtain ⟨a1, a2⟩ := hS s ((le_max_left _ _).trans_lt hs)
    obtain ⟨b1, b2⟩ := hT s ((le_max_right _ _).trans_lt hs)
    have e : (fun x => Real.exp (-(s * x)) * (W x - w x)) = fun x =>
        Real.exp (-(s * x)) * W x - Real.exp (-(s * x)) * w x := by funext x; ring
    rw [e]
    exact ⟨a1.sub b1, by rw [integral_sub a1 b1, a2, b2, sub_self]⟩)
  intro x hx
  have := this x hx
  linarith

open OMA.S_finance_erlang_dividend_barrier in
/-- the hypotheses of the main statement are satisfiable -/
theorem scale_family_exists {q : ℝ} (hq : 0 < q) :
    ∃ W : ℝ → ℝ → ℝ, ∀ c, 0 < c → IsScale q c (W c) := by
  have h : ∀ c : ℝ, ∃ w : ℝ → ℝ, 0 < c → IsScale q c w := by
    intro c
    by_cases hc : 0 < c
    · obtain ⟨w, -, -, hw, -⟩ := explicit hq hc
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose W hW using h
  exact ⟨W, hW⟩

/-! ### Consequences for one scale function -/

open OMA.S_finance_erlang_dividend_barrier

structure Good (q c : ℝ) (W w w1 w2 : ℝ → ℝ) : Prop where
  eq : ∀ x, 0 ≤ x → W x = w x
  dw : ∀ x, HasDerivAt w (w1 x) x
  dw1 : ∀ x, HasDerivAt w1 (w2 x) x
  i0 : w 0 = 1 / c
  i1 : w1 0 = (1 + q) / c ^ 2
  i2 : 0 < w2 0
  ren : ∀ x, c * w1 x - (1 + q) * w x + ∫ y in (0 : ℝ)..x, w (x - y) * f y = 0
  bd : ∃ C K : ℝ, ∀ x, 0 ≤ x → |w1 x| ≤ C * Real.exp (K * x)
  lapl : ∃ S : ℝ, ∀ s, S < s → c * s - (1 + q) + ((1 + s) ^ 3)⁻¹ ≠ 0 ∧
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * w1 x =
          s * (1 / (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹)) - 1 / c
  core : ∀ A, 0 < A → (∀ x, 0 ≤ x → w1 A ≤ w1 x) → ∀ x, A ≤ x → 0 ≤ w2 x

lemma F_eq (x : ℝ) : F x = 1 - Real.exp (-x) * (1 + x + x ^ 2 / 2) := by
  have hd : ∀ y ∈ uIcc 0 x, HasDerivAt
      (fun y => - (Real.exp (-(1 * y)) * (1 + 1 * y + 1 / 2 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)))
      (f y) y := by
    intro y _
    refine (expD 1 (polyD 1 1 (1 / 2) 0 0 y)).neg.congr_deriv ?_
    unfold f; rw [one_mul]; ring
  have cf : Continuous f := by unfold f; fun_prop
  unfold F
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cf.intervalIntegrable _ _)]
  simp only [one_mul, neg_zero, Real.exp_zero]
  ring

lemma cont_f : Continuous f := by unfold f; fun_prop

lemma f_nonneg (y : ℝ) : 0 ≤ f y := by unfold f; positivity

lemma F_le_one {x : ℝ} (hx : 0 ≤ x) : F x ≤ 1 := by
  rw [F_eq]
  have : 0 ≤ Real.exp (-x) * (1 + x + x ^ 2 / 2) := by positivity
  linarith

lemma F_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x :=
  intervalIntegral.integral_nonneg hx fun y _ => f_nonneg y

lemma F_pos {x : ℝ} (hx : 0 < x) : 0 < F x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (cont_f.intervalIntegrable _ _) ?_ hx
  intro y hy
  have := hy.1
  unfold f; positivity

lemma F_le {x : ℝ} (hx : 0 ≤ x) : F x ≤ x := by
  have h : ∫ y in (0 : ℝ)..x, f y ≤ ∫ y in (0 : ℝ)..x, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hx (cont_f.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) ?_
    intro y hy
    have h1 := Real.quadratic_le_exp_of_nonneg hy.1
    have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y)).le
    have h4 := mul_nonneg (Real.exp_pos (-y)).le (by linarith [hy.1] : 0 ≤ 1 + y)
    unfold f
    nlinarith
  simpa [F] using h

variable {q c : ℝ} {W w w1 w2 : ℝ → ℝ}

lemma Good.cw (h : Good q c W w w1 w2) : Continuous w :=
  continuous_iff_continuousAt.2 fun x => (h.dw x).continuousAt

lemma Good.cw1 (h : Good q c W w w1 w2) : Continuous w1 :=
  continuous_iff_continuousAt.2 fun x => (h.dw1 x).continuousAt

lemma Good.D_eq (h : Good q c W w w1 w2) {x : ℝ} (hx : 0 ≤ x) : D W x = w1 x := by
  unfold D
  rw [derivWithin_congr (s := Ici 0) (fun y hy => h.eq y hy) (h.eq x hx)]
  exact (h.dw x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

lemma Good.ineq (h : Good q c W w w1 w2) {x : ℝ} (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → y ≤ x → w y ≤ w x) (h0 : 0 < w x) : q * w x ≤ c * w1 x := by
  have cw := h.cw
  have h1 : ∫ y in (0 : ℝ)..x, w (x - y) * f y ≤ ∫ y in (0 : ℝ)..x, w x * f y := by
    refine intervalIntegral.integral_mono_on hx
      (Continuous.intervalIntegrable (by have := cont_f; fun_prop) _ _)
      (Continuous.intervalIntegrable (by have := cont_f; fun_prop) _ _) ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right (hm _ (by linarith [hy.2]) (by linarith [hy.1])) (f_nonneg y)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (F_le_one hx) h0.le
  unfold F at h2
  have := h.ren x
  linarith

lemma Good.pos (h : Good q c W w w1 w2) (hq : 0 < q) (hc : 0 < c) :
    ∀ x, 0 ≤ x → 0 < w1 x := by
  intro x hx
  by_contra hh
  push Not at hh
  have hw0 : 0 < w 0 := by rw [h.i0]; positivity
  have h10 : 0 < w1 0 := by rw [h.i1]; positivity
  have cT : IsCompact (Icc 0 x ∩ {y | w1 y ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le h.cw1 continuous_const)
  obtain ⟨T, ⟨⟨T1, T2⟩, T3⟩, T4⟩ := cT.exists_isLeast ⟨x, ⟨hx, le_rfl⟩, hh⟩
  change w1 T ≤ 0 at T3
  have hpos : ∀ y, 0 ≤ y → y < T → 0 < w1 y := by
    intro y y1 y2
    by_contra h5
    push Not at h5
    have := T4 ⟨⟨y1, by linarith⟩, h5⟩
    linarith
  have hm : ∀ y, 0 ≤ y → y ≤ T → w y ≤ w T := fun y y1 y2 =>
    mono_le y2 h.dw (fun t t1 t2 => (hpos t (by linarith) t2).le)
  have h6 : 0 < w T := hw0.trans_le (hm 0 le_rfl T1)
  have h7 := h.ineq T1 hm h6
  have h8 := mul_pos hq h6
  have h9 := mul_nonneg hc.le (neg_nonneg.2 T3)
  linarith

lemma Good.mono (h : Good q c W w w1 w2) (hq : 0 < q) (hc : 0 < c) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : w x ≤ w y :=
  mono_le hxy h.dw (fun t t1 _ => (h.pos hq hc t (by linarith)).le)

/-- linear growth of the derivative -/
lemma Good.growth (h : Good q c W w w1 w2) (hq : 0 < q) (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    q ^ 2 / c * x ≤ c ^ 2 * w1 x := by
  have hw0 : 0 < w 0 := by rw [h.i0]; positivity
  have h1 : ∀ x, 0 ≤ x → q * w x ≤ c * w1 x := fun x hx =>
    h.ineq hx (fun y y1 y2 => h.mono hq hc y1 y2) (hw0.trans_le (h.mono hq hc le_rfl hx))
  have h2 : ∀ x, 0 ≤ x → q / c ^ 2 ≤ w1 x := by
    intro x hx
    have h3 := h1 x hx
    have h4 := mul_le_mul_of_nonneg_left (h.mono hq hc le_rfl hx) hq.le
    rw [h.i0] at h4
    rw [div_le_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hc.le
    have h6 : c * (q * (1 / c)) = q := by field_simp
    rw [h6] at h5
    linarith
  have h7 := cmp hx (polyD 0 (q / c ^ 2) 0 0 0) h.dw (fun t t1 _ => by
    have := h2 t t1.le; linarith)
  have h8 : q / c ^ 2 * x ≤ w x := by linarith
  have h9 := (mul_le_mul_of_nonneg_left h8 hq.le).trans (h1 x hx)
  have h10 := mul_le_mul_of_nonneg_left h9 hc.le
  have h11 : c * (q * (q / c ^ 2 * x)) = q ^ 2 / c * x := by field_simp
  rw [h11] at h10
  linarith

/-- the largest minimiser exists and is positive -/
lemma Good.argmin (h : Good q c W w w1 w2) (hq : 0 < q) (hc : 0 < c)
    (hlow : ∃ x > 0, w1 x ≤ w1 0) :
    ∃ a, 0 < a ∧ (∀ x, 0 ≤ x → w1 a ≤ w1 x) ∧
      ∀ b, 0 ≤ b → (∀ x, 0 ≤ x → w1 b ≤ w1 x) → b ≤ a := by
  have h10 : 0 < w1 0 := h.pos hq hc 0 le_rfl
  obtain ⟨R, hR⟩ : ∃ R, R = c ^ 3 * (w1 0 + 1) / q ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have hfar : ∀ x, R ≤ x → w1 0 < w1 x := by
    intro x hx
    have h1 := h.growth hq hc (R0.le.trans hx)
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ q ^ 2 / c)
    have h3 : q ^ 2 / c * R = c ^ 2 * (w1 0 + 1) := by rw [hR]; field_simp
    rw [h3] at h2
    have := le_of_mul_le_mul_left (h2.trans h1) (by positivity)
    linarith
  obtain ⟨b, hb, hbm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 R0.le) h.cw1.continuousOn
  have hbmin : ∀ x, 0 ≤ x → w1 b ≤ w1 x := by
    intro x hx
    rcases le_total x R with h1 | h1
    · exact hbm ⟨hx, h1⟩
    · exact (hbm (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, R0.le⟩)).trans (hfar x h1).le
  have cT : IsCompact (Icc 0 R ∩ {y | w1 y ≤ w1 b}) :=
    isCompact_Icc.inter_right (isClosed_le h.cw1 continuous_const)
  obtain ⟨a, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := cT.exists_isGreatest ⟨b, hb, le_refl (w1 b)⟩
  change w1 a ≤ w1 b at a3
  have hgr : ∀ b, 0 ≤ b → (∀ x, 0 ≤ x → w1 b ≤ w1 x) → b ≤ a := by
    intro t t1 t2
    refine a4 ⟨⟨t1, ?_⟩, t2 b hb.1⟩
    by_contra h5
    push Not at h5
    have := hfar t h5.le
    linarith [t2 0 le_rfl]
  refine ⟨a, lt_of_le_of_ne a1 ?_, fun x hx => a3.trans (hbmin x hx), hgr⟩
  rintro rfl
  obtain ⟨x, x0, x1⟩ := hlow
  have := hgr x x0.le (fun y hy => x1.trans (a3.trans (hbmin y hy)))
  linarith

/-- the stated inequality from monotonicity after the minimiser -/
lemma Good.final (h : Good q c W w w1 w2) (hq : 0 < q) (hc : 0 < c) {a : ℝ} (ha : 0 < a)
    (hmin : ∀ x, 0 ≤ x → w1 a ≤ w1 x) {x : ℝ} (hx : a < x) :
    c - (1 + q) * v W a x + ∫ y in (0 : ℝ)..x, v W a (x - y) * f y ≤ 0 := by
  have hup := h.core a ha hmin
  have m0 := h.pos hq hc a ha.le
  have x0 : 0 < x := ha.trans hx
  have M0 := h.pos hq hc x x0.le
  have hM : ∀ t, a ≤ t → t ≤ x → w1 t ≤ w1 x := fun t t1 t2 =>
    mono_le t2 h.dw1 (fun s s1 _ => hup s (by linarith))
  have cw := h.cw
  obtain ⟨vv, hvv⟩ : ∃ vv : ℝ → ℝ,
    vv = fun t => if t ≤ a then w t / w1 a else t - a + w a / w1 a := ⟨_, rfl⟩
  have cvv : Continuous vv := by
    rw [hvv]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    rw [ht]; ring
  have hveq : ∀ t, 0 ≤ t → v W a t = vv t := by
    intro t ht
    unfold v
    rw [hvv, h.D_eq ha.le, h.eq a ha.le, h.eq t ht]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → ℝ, δ = fun t => vv t - w t / w1 x := ⟨_, rfl⟩
  have hinv : 1 / w1 x ≤ 1 / w1 a := one_div_le_one_div_of_le m0 (hM a le_rfl hx.le)
  have wa0 : 0 < w a := by
    have := h.mono hq hc le_rfl ha.le
    rw [h.i0] at this
    exact lt_of_lt_of_le (by positivity) this
  have δa : 0 ≤ δ a := by
    rw [hδ, hvv]
    simp only [le_refl, if_true]
    have := mul_le_mul_of_nonneg_left hinv wa0.le
    rw [mul_one_div, mul_one_div] at this
    linarith
  have δ2 : ∀ t, a ≤ t → t ≤ x → δ t ≤ δ x := by
    intro t t1 t2
    have e : ∀ s, a ≤ s → vv s = s - a + w a / w1 a := by
      intro s hs
      rw [hvv]
      rcases hs.lt_or_eq with h5 | h5
      · simp only [not_le.2 h5, if_false]
      · subst h5; simp
    rw [hδ]
    beta_reduce
    rw [e t t1, e x hx.le]
    have h6 := cmp t2 h.dw (polyD 0 (w1 x) 0 0 0) (fun s s1 s2 => by
      have := hM s (by linarith) s2.le; linarith)
    have h7 : w x - w t ≤ (x - t) * w1 x := by linarith
    have h8 := (div_le_iff₀ M0).2 h7
    rw [sub_div] at h8
    linarith
  have δ1 : ∀ t, 0 ≤ t → t ≤ x → δ t ≤ δ x := by
    intro t t1 t2
    rcases le_total t a with h5 | h5
    · refine le_trans ?_ (δ2 a le_rfl hx.le)
      rw [hδ, hvv]
      simp only [le_refl, if_true, h5]
      have := mul_le_mul_of_nonneg_right (h.mono hq hc t1 h5) (sub_nonneg.2 hinv)
      rw [mul_sub, mul_sub, mul_one_div, mul_one_div, mul_one_div, mul_one_div] at this
      exact this
    · exact δ2 t h5 t2
  have δx : 0 ≤ δ x := δa.trans (δ2 a le_rfl hx.le)
  have cf := cont_f
  have I1 : ∫ y in (0 : ℝ)..x, v W a (x - y) * f y = ∫ y in (0 : ℝ)..x, vv (x - y) * f y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le x0.le] at hy
    rw [hveq _ (by linarith [hy.2])]
  have I2 : ∫ y in (0 : ℝ)..x, vv (x - y) * f y ≤
      ∫ y in (0 : ℝ)..x, (1 / w1 x * (w (x - y) * f y) + δ x * f y) := by
    refine intervalIntegral.integral_mono_on x0.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro y hy
    have h5 := δ1 (x - y) (by linarith [hy.2]) (by linarith [hy.1])
    have h6 := mul_le_mul_of_nonneg_right h5 (f_nonneg y)
    have h7 : δ (x - y) = vv (x - y) - w (x - y) / w1 x := by rw [hδ]
    rw [h7, sub_mul] at h6
    have h8 : w (x - y) / w1 x * f y = 1 / w1 x * (w (x - y) * f y) := by ring
    linarith
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at I2
  have h9 := mul_le_mul_of_nonneg_left (F_le_one x0.le) δx
  unfold F at h9
  have hr := h.ren x
  have hr2 : ∫ y in (0 : ℝ)..x, w (x - y) * f y = (1 + q) * w x - c * w1 x := by linarith
  rw [hr2] at I2
  have h10 : 1 / w1 x * ((1 + q) * w x - c * w1 x) = (1 + q) * (w x / w1 x) - c := by
    field_simp
  rw [h10] at I2
  rw [I1, hveq x x0.le]
  have h11 : vv x = δ x + w x / w1 x := by rw [hδ]; ring
  rw [h11]
  have h12 := mul_nonneg hq.le δx
  linarith

/-! ### Dependence on the premium -/

lemma lap_alg {q c d s i : ℝ} (hc : 0 < c) (hd : 0 < d) (h1 : c * s - (1 + q) + i ≠ 0)
    (h2 : d * s - (1 + q) + i ≠ 0) :
    c ^ 2 * (s * (1 / (c * s - (1 + q) + i)) - 1 / c) -
      d ^ 2 * (s * (1 / (d * s - (1 + q) + i)) - 1 / d) -
      (d - c) * c * d * ((s * (1 / (c * s - (1 + q) + i)) - 1 / c) *
        (s * (1 / (d * s - (1 + q) + i)) - 1 / d)) = 0 := by
  have e1 : s * (1 / (c * s - (1 + q) + i)) - 1 / c =
      ((1 + q) - i) / (c * (c * s - (1 + q) + i)) := by
    rw [mul_one_div, div_sub_div _ _ h1 hc.ne', mul_comm (c * s - (1 + q) + i) c]
    congr 1; ring
  have e2 : s * (1 / (d * s - (1 + q) + i)) - 1 / d =
      ((1 + q) - i) / (d * (d * s - (1 + q) + i)) := by
    rw [mul_one_div, div_sub_div _ _ h2 hd.ne', mul_comm (d * s - (1 + q) + i) d]
    congr 1; ring
  rw [e1, e2]
  obtain ⟨P, hP⟩ : ∃ P, P = c * s - (1 + q) + i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * s - (1 + q) + i := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  rw [← hP] at h1
  rw [← hQ] at h2
  have e3 : c * Q - d * P = (d - c) * ((1 + q) - i) := by rw [hP, hQ]; ring
  field_simp
  linear_combination ((1 + q) - i) * e3

lemma Good.conv {d : ℝ} {W' u u1 u2 : ℝ → ℝ} (h : Good q c W w w1 w2)
    (h' : Good q d W' u u1 u2) (hc : 0 < c) (hd : 0 < d) : ∀ x, 0 ≤ x →
    c ^ 2 * w1 x - d ^ 2 * u1 x =
      (d - c) * c * d * ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t) := by
  obtain ⟨C1, K1, b1⟩ := h.bd
  obtain ⟨C2, K2, b2⟩ := h'.bd
  obtain ⟨S1, l1⟩ := h.lapl
  obtain ⟨S2, l2⟩ := h'.lapl
  have cw := h.cw1
  have cu := h'.cw1
  have cC : Continuous fun x : ℝ => ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x t => w1 t * u1 (x - t)) (by unfold Function.uncurry; fun_prop) continuous_id
  have key := laplace_unique (g := fun x => c ^ 2 * w1 x - d ^ 2 * u1 x -
      (d - c) * c * d * ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t))
    (S := max (max S1 S2) (max K1 K2)) (Continuous.continuousOn (by fun_prop)) (by
      intro s hs
      have s1 : S1 < s := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs
      have s2 : S2 < s := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs
      have s3 : K1 < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
      have s4 : K2 < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
      have i1 := int_bd cw b1 s3
      have i2 := int_bd cu b2 s4
      obtain ⟨n1, e1⟩ := l1 s s1
      obtain ⟨n2, e2⟩ := l2 s s2
      have P := integral_posConvolution (μ := volume) (ν := volume) i1 i2
        (ContinuousLinearMap.mul ℝ ℝ)
      have I := integrable_posConvolution (μ := volume) (ν := volume)
        ((integrable_indicator_iff measurableSet_Ioi).2 i1 |> fun _ => i1) i2
        (ContinuousLinearMap.mul ℝ ℝ)
      unfold posConvolution at I
      rw [integrable_indicator_iff measurableSet_Ioi] at I
      simp only [ContinuousLinearMap.mul_apply'] at P I
      have pt : (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (-(s * t)) * w1 t *
          (Real.exp (-(s * (x - t))) * u1 (x - t))) = fun x =>
          Real.exp (-(s * x)) * ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t) := by
        funext x
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        have : Real.exp (-(s * x)) = Real.exp (-(s * t)) * Real.exp (-(s * (x - t))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [pt] at P I
      have e : (fun x => Real.exp (-(s * x)) * (c ^ 2 * w1 x - d ^ 2 * u1 x -
          (d - c) * c * d * ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t))) = fun x =>
          c ^ 2 * (Real.exp (-(s * x)) * w1 x) - d ^ 2 * (Real.exp (-(s * x)) * u1 x) -
          (d - c) * c * d * (Real.exp (-(s * x)) * ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t)) := by
        funext x; ring
      rw [e]
      have j1 := i1.const_mul (c ^ 2)
      have j2 := i2.const_mul (d ^ 2)
      have j3 := I.const_mul ((d - c) * c * d)
      have j12 : IntegrableOn (fun x => c ^ 2 * (Real.exp (-(s * x)) * w1 x) -
          d ^ 2 * (Real.exp (-(s * x)) * u1 x)) (Ioi 0) := j1.sub j2
      refine ⟨j12.sub j3, ?_⟩
      rw [integral_sub j12 j3, integral_sub j1 j2, integral_const_mul,
        integral_const_mul, integral_const_mul, P, e1, e2]
      exact lap_alg hc hd n1 n2)
  intro x hx
  have := key x hx
  linarith

lemma Good.V0 (h : Good q c W w w1 w2) (hc : 0 < c) : c ^ 2 * w1 0 = 1 + q := by
  rw [h.i1]; field_simp

lemma Good.antitone {d : ℝ} {W' u u1 u2 : ℝ → ℝ} (h : Good q c W w w1 w2)
    (h' : Good q d W' u u1 u2) (hq : 0 < q) (hc : 0 < c) (hcd : c ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    d ^ 2 * u1 x ≤ c ^ 2 * w1 x := by
  have hd := hc.trans_le hcd
  have h1 := h.conv h' hc hd x hx
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..x, w1 t * u1 (x - t) :=
    intervalIntegral.integral_nonneg hx fun t ht =>
      mul_nonneg (h.pos hq hc t ht.1).le (h'.pos hq hd _ (by linarith [ht.2])).le
  have h3 : 0 ≤ (d - c) * c * d := by
    have : 0 ≤ d - c := by linarith
    positivity
  have := mul_nonneg h3 h2
  linarith

/-- linear lower bound for the increment of `V` when it stays positive -/
lemma lin_lower {V : ℝ → ℝ} {d0 X : ℝ} (cV : Continuous V) (h0 : HasDerivAt V d0 0) (hd : 0 < d0)
    (hX : 0 < X) (hpos : ∀ x, 0 < x → V 0 < V x) :
    ∃ ε > 0, ∀ x, 0 ≤ x → x ≤ X → ε * x ≤ V x - V 0 := by
  have cS : ContinuousOn (dslope V 0) univ :=
    (continuousOn_dslope univ_mem).2 ⟨cV.continuousOn, h0.differentiableAt⟩
  obtain ⟨b, hb, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hX.le)
    (cS.mono (subset_univ (Icc 0 X)))
  refine ⟨dslope V 0 b, ?_, fun x x1 x2 => ?_⟩
  · rcases hb.1.lt_or_eq with h1 | h1
    · rw [dslope_of_ne _ h1.ne', slope_def_field]
      exact div_pos (by linarith [hpos b h1]) (by linarith)
    · rw [← h1, dslope_same, h0.deriv]; exact hd
  · have h2 : dslope V 0 b ≤ dslope V 0 x := hm ⟨x1, x2⟩
    have h3 := sub_smul_dslope V 0 x
    rw [sub_zero, smul_eq_mul] at h3
    have := mul_le_mul_of_nonneg_right h2 x1
    linarith

lemma attain {W w w1 w2 : ℝ → ℝ → ℝ} (hq : 0 < q)
    (hG : ∀ c, 0 < c → Good q c (W c) (w c) (w1 c) (w2 c)) (hc : 0 < c)
    (hall : ∀ d, c < d → ∃ x > 0, d ^ 2 * w1 d x ≤ 1 + q) :
    ∃ x > 0, c ^ 2 * w1 c x ≤ 1 + q := by
  by_contra hcon
  push Not at hcon
  have h := hG c hc
  have V0 := h.V0 hc
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * c * (2 + q) / q ^ 2 := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have cw := h.cw1
  obtain ⟨ε, he, hε⟩ := lin_lower (V := fun x => c ^ 2 * w1 c x) (X := X) (by fun_prop)
    ((h.dw1 0).const_mul (c ^ 2)) (by have := h.i2; positivity) X0
    (fun x hx => by rw [V0]; exact hcon x hx)
  rw [V0] at hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) X)
    (f := w1 c) cw.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, X0.le⟩)
  -- pick a slightly larger premium
  obtain ⟨η, hη⟩ : ∃ η, η = min c (ε / (2 * c ^ 2 * (B ^ 2 + 1))) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min hc (by positivity)
  have η1 : η ≤ c := by rw [hη]; exact min_le_left _ _
  have η2 : η * (2 * c ^ 2 * (B ^ 2 + 1)) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), hη]; exact min_le_right _ _
  have hd : 0 < c + η := by linarith
  have h' := hG (c + η) hd
  obtain ⟨x, x0, hx⟩ := hall (c + η) (by linarith)
  rcases le_total X x with h1 | h1
  · have h2 := h'.growth hq hd x0.le
    have h3 : q ^ 2 / (2 * c) * X ≤ q ^ 2 / (c + η) * x := by
      refine mul_le_mul ?_ h1 X0.le (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hd (by linarith)
    have h4 : q ^ 2 / (2 * c) * X = 2 + q := by rw [hX]; field_simp
    linarith
  · have h2 := h.conv h' hc hd x x0.le
    have h3 : ∫ t in (0 : ℝ)..x, w1 c t * w1 (c + η) (x - t) ≤
        ∫ t in (0 : ℝ)..x, B ^ 2 := by
      have cu := h'.cw1
      refine intervalIntegral.integral_mono_on x0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro t ht
      have a1 : w1 c t ≤ B := (le_abs_self _).trans (hB t ⟨ht.1, ht.2.trans h1⟩)
      have a2 : w1 c (x - t) ≤ B :=
        (le_abs_self _).trans (hB _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have a3 := h.antitone h' hq hc (by linarith) (show 0 ≤ x - t by linarith [ht.2])
      have a4 := h'.pos hq hd (x - t) (by linarith [ht.2])
      have a5 : w1 (c + η) (x - t) ≤ w1 c (x - t) := by
        have a6 : c ^ 2 * w1 (c + η) (x - t) ≤ (c + η) ^ 2 * w1 (c + η) (x - t) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (by linarith) 2) a4.le
        exact le_of_mul_le_mul_left (a6.trans a3) (by positivity)
      rw [pow_two]
      exact mul_le_mul a1 (a5.trans a2) a4.le B0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
    have h4 := hε x x0.le h1
    have e1 : (c + η - c) * c * (c + η) ≤ η * (2 * c ^ 2) := by nlinarith [mul_pos η0 hc]
    have e2 : (c + η - c) * c * (c + η) * (∫ t in (0 : ℝ)..x, w1 c t * w1 (c + η) (x - t)) ≤
        η * (2 * c ^ 2) * (x * B ^ 2) := by
      refine (mul_le_mul_of_nonneg_left h3 ?_).trans
        (mul_le_mul_of_nonneg_right e1 (by positivity))
      have : 0 ≤ c + η - c := by linarith
      positivity
    have e3 := mul_le_mul_of_nonneg_right η2 x0.le
    have e4 : 0 < η * (2 * c ^ 2) * x := by positivity
    rw [← h2] at e2
    linarith

end OMA.EDB

open OMA.S_finance_erlang_dividend_barrier OMA.EDB Set in
theorem OMA.solution : type_of% @OMA.S_finance_erlang_dividend_barrier.main := by
  intro q hq W hW
  have hP : ∀ c, ∃ w w1 w2 : ℝ → ℝ, 0 < c → Good q c (W c) w w1 w2 := by
    intro c
    by_cases hc : 0 < c
    · obtain ⟨w, w1, w2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := pack hq hc (hW c hc)
      exact ⟨w, w1, w2, fun _ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hc⟩
  choose w w1 w2 hG using hP
  -- positivity of c₀
  have c00 : 0 < c₀ q := by
    unfold c₀
    refine mul_pos (by linarith) (lt_of_lt_of_le hq (le_csInf ⟨_, mem_image_of_mem _
      (mem_Ioi.2 (one_pos : (0 : ℝ) < 1))⟩ ?_))
    rintro _ ⟨x, hx, rfl⟩
    have hx' : 0 < x := hx
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..x, (1 - F y) :=
      intervalIntegral.integral_nonneg hx'.le fun y hy => by
        have := F_le_one hy.1; linarith
    change q ≤ (q * x + ∫ y in (0 : ℝ)..x, (1 - F y)) / F x
    rw [le_div_iff₀ (F_pos hx')]
    have := mul_le_mul_of_nonneg_left (F_le hx'.le) hq.le
    linarith
  have hlow : ∀ c, 0 < c → ((∃ x > 0, D (W c) x ≤ D (W c) 0) ↔
      ∃ x > 0, c ^ 2 * w1 c x ≤ 1 + q) := by
    intro c hc
    have h := hG c hc
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [h.D_eq (le_of_lt hx), h.D_eq le_rfl, ← h.V0 hc]
    exact (mul_le_mul_iff_right₀ (by positivity)).symm
  have hup : ∀ c d, c ∈ lowSet q W → c ≤ d → d ∈ lowSet q W := by
    rintro c d ⟨h1, h2⟩ hcd
    have hc : 0 < c := c00.trans h1
    have hd : 0 < d := hc.trans_le hcd
    refine ⟨h1.trans_le hcd, (hlow d hd).2 ?_⟩
    obtain ⟨x, x0, hx⟩ := (hlow c hc).1 h2
    exact ⟨x, x0, ((hG c hc).antitone (hG d hd) hq hc hcd (le_of_lt x0)).trans hx⟩
  have hne : (lowSet q W).Nonempty := by
    have h1 := hG 1 one_pos
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (f := w1 1) h1.cw1.continuousOn
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
    have F1 := F_pos one_pos
    obtain ⟨c, hcd⟩ : ∃ c, c = 1 + c₀ q + (1 + q) * B / F 1 := ⟨_, rfl⟩
    have hBF : 0 ≤ (1 + q) * B / F 1 := by positivity
    have hc1 : 1 ≤ c := by linarith
    have hc : 0 < c := by linarith
    have h := hG c hc
    refine ⟨c, by linarith, (hlow c hc).2 ⟨1, one_pos, ?_⟩⟩
    have b1 : ∀ x, 0 ≤ x → x ≤ 1 → c ^ 2 * w1 c x ≤ B := by
      intro x x1 x2
      have := h1.antitone h hq one_pos hc1 x1
      have h5 := (le_abs_self _).trans (hB x ⟨x1, x2⟩)
      linarith
    have b2 : w c 1 ≤ 1 / c + B / c ^ 2 := by
      have := cmp zero_le_one h.dw (polyD 0 (B / c ^ 2) 0 0 0) (fun t t1 t2 => by
        have h5 := b1 t t1.le t2.le
        have h6 : w1 c t ≤ B / c ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith)
      rw [h.i0] at this
      linarith
    have cf := cont_f
    have cw := h.cw
    have b3 : ∫ y in (0 : ℝ)..1, 1 / c * f y ≤ ∫ y in (0 : ℝ)..1, w c (1 - y) * f y := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro y hy
      refine mul_le_mul_of_nonneg_right ?_ (f_nonneg y)
      rw [← h.i0]
      exact h.mono hq hc le_rfl (by linarith [hy.2])
    rw [intervalIntegral.integral_const_mul] at b3
    change 1 / c * F 1 ≤ _ at b3
    have b4 := h.ren 1
    have b5 : c * w1 c 1 ≤ (1 + q) * (1 / c + B / c ^ 2) - 1 / c * F 1 := by
      have := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 + q)
      linarith
    have b6 := mul_le_mul_of_nonneg_left b5 hc.le
    have b7 : c * ((1 + q) * (1 / c + B / c ^ 2) - 1 / c * F 1) =
        (1 + q) + ((1 + q) * B / c - F 1) := by field_simp; ring
    have b8 : (1 + q) * B / c ≤ F 1 := by
      rw [div_le_iff₀ hc]
      have : (1 + q) * B / F 1 ≤ c := by linarith
      rw [div_le_iff₀ F1] at this
      linarith
    rw [b7] at b6
    linarith
  have hbdd : BddBelow (lowSet q W) := ⟨c₀ q, fun c hc => hc.1.le⟩
  have hc1 : 0 < sInf (lowSet q W) := c00.trans_le (le_csInf hne fun c hc => hc.1.le)
  refine ⟨sInf (lowSet q W), hc1, isGLB_csInf hne hbdd, ?_⟩
  have habove : ∀ d, sInf (lowSet q W) < d → ∃ x > 0, d ^ 2 * w1 d x ≤ 1 + q := by
    intro d hd
    obtain ⟨c, hc, hcd⟩ := exists_lt_of_csInf_lt hne hd
    exact (hlow d (hc1.trans hd)).1 (hup c d hc hcd.le).2
  intro c hc
  have c0 : 0 < c := hc1.trans_le hc
  have h := hG c c0
  have hx : ∃ x > 0, c ^ 2 * w1 c x ≤ 1 + q := by
    rcases hc.lt_or_eq with h1 | h1
    · exact habove c h1
    · exact attain hq hG c0 (fun d hd => habove d (by rw [h1]; exact hd))
  have hx2 : ∃ x > 0, w1 c x ≤ w1 c 0 := by
    obtain ⟨x, x0, x1⟩ := hx
    rw [← h.V0 c0] at x1
    exact ⟨x, x0, le_of_mul_le_mul_left x1 (by positivity)⟩
  obtain ⟨a, a0, a1, a2⟩ := h.argmin hq c0 hx2
  refine ⟨a, ⟨⟨a0.le, fun x hx => ?_⟩, fun b hb => ?_⟩, ?_, fun x hx => h.final hq c0 a0 a1 hx⟩
  · rw [h.D_eq a0.le, h.D_eq hx]; exact a1 x hx
  · refine a2 b hb.1 fun x hx => ?_
    have := hb.2 x hx
    rwa [h.D_eq hb.1, h.D_eq hx] at this
  · rw [h.D_eq a0.le]; exact h.pos hq c0 a a0.le
