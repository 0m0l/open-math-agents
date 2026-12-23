import OMAStatements.S_mo_125298
noncomputable section
open OMA.S_mo_125298
namespace Example125298
open Metric

noncomputable def C : Set ℝ :=
  insert 0 (Set.range (fun n : ℕ => 1 / ((n : ℝ) + 1)))

lemma Cclosed : IsClosed C :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

lemma Czero : (0 : ℝ) ∈ C := Set.mem_insert _ _

lemma Csmall (ε : ℝ) (h : 0 < ε) : ∃ c ∈ C, 0 < c ∧ c < ε := by
  obtain ⟨n, hn⟩ :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds h)).exists
  exact ⟨1 / ((n : ℝ) + 1), Set.mem_insert_of_mem _ ⟨n, rfl⟩, by positivity, hn⟩

lemma Cgap (c : ℝ) (h : 0 < c) : ∃ b ∈ Set.Ioo 0 c, b ∉ C := by
  have hc : C.Countable := Set.Countable.insert 0 (Set.countable_range _)
  by_contra hn
  have hs : Set.Ioo 0 c ⊆ C := fun b hb => by
    by_contra hm
    exact hn ⟨b, hb, hm⟩
  exact h.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hc.mono hs))

def rhs (p : Plane × Plane) : ℝ :=
  Real.sqrt (min |p.1.1| (Metric.infDist p.2.1 C))

private theorem sqrt_diff_upper {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a - b ≤ d) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt d := by
  refine sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  nlinarith only [h, Real.sq_sqrt hb, Real.sq_sqrt hd,
    mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg b)]

theorem rhs_bound (p q : Plane × Plane) : |rhs p - rhs q| ≤ Real.sqrt (dist p q) := by
  let f := fun r : Plane × Plane => min |r.1.1| (Metric.infDist r.2.1 C)
  have hf (r : Plane × Plane) : 0 ≤ f r :=
    le_min (abs_nonneg _) Metric.infDist_nonneg
  have h : |f p - f q| ≤ dist p q := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · calc
        _ ≤ |p.1.1 - q.1.1| := abs_abs_sub_abs_le _ _
        _ = dist p.1.1 q.1.1 := (Real.dist_eq _ _).symm
        _ ≤ dist p.1 q.1 := le_max_left _ _
        _ ≤ dist p q := le_max_left _ _
    · calc
        _ ≤ dist p.2.1 q.2.1 := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
            (Metric.lipschitz_infDist_pt C).dist_le_mul p.2.1 q.2.1
        _ ≤ dist p.2 q.2 := le_max_left _ _
        _ ≤ dist p q := le_max_right _ _
  exact abs_sub_le_iff.mpr ⟨sqrt_diff_upper (hf q) dist_nonneg (abs_sub_le_iff.mp h).1,
    sqrt_diff_upper (hf p) dist_nonneg (abs_sub_le_iff.mp h).2⟩


def Ω : Set Plane := ball 0 1

lemma origin : (0 : Plane) ∈ Ω := mem_ball_self one_pos

def F : System2 where
  col₁ p := (0, -(1 + rhs p))
  col₂ _ := (1,0)
  b p := (rhs p,0)

lemma ell : F.elliptic Ω := by
  intro p _
  simp only [F]
  have h : 0 ≤ rhs p := Real.sqrt_nonneg _
  linarith

lemma reg : coeffRegular Ω (1/2) F.col₁ ∧ coeffRegular Ω (1/2) F.col₂ ∧
    coeffRegular Ω (1/2) F.b := by
  refine ⟨?_, ?_, ?_⟩ <;> intro R _ <;> refine ⟨1, one_pos, ?_⟩ <;>
    intro p q _ _ _ _ <;> rw [one_mul, ← Real.sqrt_eq_rpow]
  · simp only [F, Prod.dist_eq, dist_self, dist_neg_neg, dist_add_left]
    exact max_le (Real.sqrt_nonneg _) (by rw [Real.dist_eq]; exact rhs_bound p q)
  · simp only [F, dist_self]
    exact Real.sqrt_nonneg _
  · simp only [F, Prod.dist_eq, dist_self]
    exact max_le (by rw [Real.dist_eq]; exact rhs_bound p q) (Real.sqrt_nonneg _)

lemma rhs_zero (x : Plane) {c : ℝ} (hc : c ∈ C) : rhs (x,(c,0)) = 0 := by
  simp only [rhs, infDist_zero_of_mem hc, min_eq_right (abs_nonneg x.1), Real.sqrt_zero]

lemma quasi : F.quasilinear Ω := by
  obtain ⟨b, hb, hn⟩ := Cgap 1 one_pos
  let x : Plane := (1/2,0)
  have hx : x ∈ Ω := by
    norm_num [Ω, mem_ball, x, Prod.dist_eq, Real.dist_eq]
  have hp : 0 < rhs (x,(b,0)) := by
    apply Real.sqrt_pos.2
    exact lt_min (by norm_num [x]) ((Cclosed.notMem_iff_infDist_pos ⟨0,Czero⟩).mp hn)
  refine ⟨x,hx,(0,0),(b,0),Or.inl ?_⟩
  intro h
  have he := congrArg Prod.snd h
  simp only [F, rhs_zero x Czero] at he
  linarith

def cn (c : ℝ) : Plane → Plane := Ω.indicator (fun _ => (c,0))

lemma cn_at (c : ℝ) {x : Plane} (hx : x ∈ Ω) : cn c x = (c,0) :=
  Set.indicator_of_mem hx _

lemma cn_local (c : ℝ) {x : Plane} (hx : x ∈ Ω) :
    cn c =ᶠ[nhds x] fun _ => (c,0) :=
  Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun _ hy => cn_at c hy

lemma cn_D (c : ℝ) {x : Plane} (hx : x ∈ Ω) : dx (cn c) x = 0 ∧ dy (cn c) x = 0 := by
  simp [dx, dy, (cn_local c hx).fderiv_eq (𝕜 := ℝ)]

lemma cn_bound {c K : ℝ} (hc : 0 ≤ c) (hk : c ≤ K) :
    jetBound Ω (1/2) (cn c) 0 K := by
  have hn := hc.trans hk
  constructor
  · intro x hx
    simpa [cn_at c hx, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hc, hn] using hk
  intro D hD
  have hd (x : Plane) (hx : x ∈ Ω) : D (cn c) x = 0 ∧ D 0 x = 0 := by
    rcases Set.mem_insert_iff.mp hD with rfl | h
    · exact ⟨(cn_D c hx).1, by simp [dx]⟩
    · rw [Set.mem_singleton_iff] at h
      subst D
      exact ⟨(cn_D c hx).2, by simp [dy]⟩
  constructor
  · intro x hx
    rwa [(hd x hx).1, (hd x hx).2, dist_self]
  · intro x hx y hy
    rw [(hd x hx).1, (hd x hx).2, (hd y hy).1, (hd y hy).2, dist_self]
    positivity

lemma cn_sol {c : ℝ} (hc : c ∈ C) (hn : 0 ≤ c) : cn c ∈ Sol Ω (1/2) F := by
  refine ⟨fun x hx => Set.indicator_of_notMem hx _, ?_,
    ⟨c+1, by positivity, cn_bound hn (by linarith)⟩, ?_⟩
  · intro x hx
    exact (differentiableAt_const (c := (c,(0:ℝ)))).congr_of_eventuallyEq
      (cn_local c hx) |>.differentiableWithinAt
  · intro x hx
    rw [(cn_D c hx).1, (cn_D c hx).2, cn_at c hx]
    simp [F, rhs_zero x hc, Prod.mk_zero_zero]

lemma first_eq {u : Plane → Plane} (h : u ∈ Sol Ω (1/2) F) {x : Plane} (hx : x ∈ Ω) :
    (dx u x).1 = (dy u x).2 + rhs (x,u x) := by
  rw [h.2.2.2 x hx]
  simp [F]

/-- At a forbidden value the forcing agrees locally with the square root cusp.
The two derivative seminorms would have to sum to at least one. -/
lemma restriction {u : Plane → Plane} (h : u ∈ Sol Ω (1/2) F)
    (hs : jetBound Ω (1/2) u 0 (1/4)) : (u 0).1 ∈ C := by
  by_contra hn
  have hp := (Cclosed.notMem_iff_infDist_pos ⟨0,Czero⟩).mp hn
  have hu : ContinuousAt u 0 :=
    (h.2.1.differentiableAt (isOpen_ball.mem_nhds origin)).continuousAt
  have he : ∀ᶠ x : Plane in nhds 0, |x.1| < infDist (u x).1 C :=
    continuous_fst.continuousAt.abs.eventually_lt
      ((continuous_infDist_pt C).continuousAt.comp hu.fst) (by simpa using hp)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (he.and (isOpen_ball.mem_nhds origin))
  let t := r/2
  have ht : 0 < t := half_pos hr
  let x : Plane := (t,0)
  have hd : dist x 0 = t := by
    simp [x, abs_of_pos ht, ht.le]
  have hx : x ∈ ball (0 : Plane) r := by
    rw [mem_ball, hd]
    exact half_lt_self hr
  obtain ⟨hmin,hxΩ⟩ := hr' hx
  have h1 := first_eq h hxΩ
  have h0 := first_eq h origin
  have hv : rhs (x,u x) = Real.sqrt t := by
    change Real.sqrt (min |x.1| (infDist (u x).1 C)) = _
    rw [min_eq_left hmin.le, abs_of_pos ht]
  have hz : rhs (0,u 0) = 0 := by
    simp [rhs, min_eq_left hp.le]
  rw [hv] at h1
  rw [hz] at h0
  have ha := (hs.2 dx (by simp)).2 x hxΩ 0 origin
  have hb := (hs.2 dy (by simp)).2 x hxΩ 0 origin
  have dz (y : Plane) : dx 0 y = 0 ∧ dy 0 y = 0 := by simp [dx,dy]
  rw [(dz x).1, (dz 0).1, sub_zero, sub_zero, hd, ← Real.sqrt_eq_rpow, Prod.dist_eq] at ha
  rw [(dz x).2, (dz 0).2, sub_zero, sub_zero, hd, ← Real.sqrt_eq_rpow, Prod.dist_eq] at hb
  have ha' := (max_le_iff.mp ha).1
  have hb' := (max_le_iff.mp hb).2
  rw [Real.dist_eq, abs_le] at ha' hb'
  linarith [Real.sqrt_pos.2 ht]

lemma zero_sol : (0 : Plane → Plane) ∈ Sol Ω (1/2) F := by
  have e : cn 0 = 0 := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [cn_at 0 hx]; rfl
    · exact Set.indicator_of_notMem hx _
  rw [← e]
  exact cn_sol Czero le_rfl

lemma no_chart : ¬ hasLocalChart Ω (1/2) (Sol Ω (1/2) F) 0 := by
  rintro ⟨E, gE, sE, cE, V, f, ho, ⟨a,ha,he⟩, hm, _, hf, hi⟩
  obtain ⟨r,hr,hV⟩ := Metric.isOpen_iff.mp ho a ha
  obtain ⟨d,hd,hf'⟩ := hf a ha (1/4) (by norm_num)
  let B := ball a (min r d)
  have sub : B ⊆ V := ball_subset_ball (min_le_left _ _) |>.trans hV
  have haB : a ∈ B := mem_ball_self (lt_min hr hd)
  let ev : E → ℝ := fun z => (f z 0).1
  have hev : ContinuousOn ev B := by
    apply Metric.continuousOn_iff.mpr
    intro z hz ε hε
    obtain ⟨δ,hδ,hz'⟩ := hf z (sub hz) (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun y hy hyz => ?_⟩
    have hle := (hz' y (sub hy) hyz).1 0 origin
    rw [Prod.dist_eq] at hle
    exact lt_of_le_of_lt (max_le_iff.mp hle).1 (half_lt_self hε)
  obtain ⟨δ,hδ,hcov⟩ := hi a ha (min r d) (lt_min hr hd)
  obtain ⟨c,hc,hpos,hsmall⟩ := Csmall δ hδ
  rw [he] at hcov
  obtain ⟨b,_,hb,heq⟩ := hcov (cn c) (cn_sol hc hpos.le) (cn_bound hpos.le hsmall.le)
  have hbB : b ∈ B := hb
  obtain ⟨w,hw,hw'⟩ := Cgap c hpos
  have hwI : w ∈ Set.Icc (ev a) (ev b) := by
    simp only [ev, he, heq, cn_at c origin]
    exact ⟨hw.1.le,hw.2.le⟩
  obtain ⟨z,hz,hval⟩ := isPreconnected_ball.intermediate_value haB hbB hev hwI
  have hjet := hf' z (sub hz) (lt_min_iff.mp (mem_ball.mp hz)).2
  rw [he] at hjet
  apply hw'
  rw [← hval]
  exact restriction (hm (sub hz)) hjet

end Example125298

open Example125298
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125298.main) := by
  intro h
  exact no_chart (h Ω Metric.isOpen_ball (Metric.isConnected_ball one_pos)
    Metric.isBounded_ball (1/2) (by norm_num) (by norm_num) F ell quasi
    reg.1 reg.2.1 reg.2.2 0 zero_sol)
