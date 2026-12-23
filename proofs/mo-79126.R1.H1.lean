import OMAReductions.R_mo_79126_R1

/- Credit: @bigdegenenergy
Lift the null-homotopic displacement by adding small lifted increments.
To preserve the sharp Lipschitz constant, test the lift along projected
straight segments determined by shortest representatives. -/

open scoped NNReal Topology unitInterval

namespace OMA.Mo79126Lift

private lemma timeGrid {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
      ∀ n, dist (t n) (t (n + 1)) < δ := by
  let t : ℕ → I := Set.Icc.addNSMul zero_le_one (δ / 2)
  have h : 0 < δ / 2 := by positivity
  have hm : Monotone t := Set.Icc.monotone_addNSMul zero_le_one h.le
  obtain ⟨N, hN⟩ := Set.Icc.addNSMul_eq_right zero_le_one h
  refine ⟨t, Subtype.ext (Set.Icc.addNSMul_zero zero_le_one), hm,
    ⟨N, Subtype.ext (hN N le_rfl)⟩, fun n => ?_⟩
  have hb := Set.Icc.abs_sub_addNSMul_le zero_le_one h.le n
    (t := t (n + 1)) ⟨hm (Nat.le_succ n), le_rfl⟩
  change dist (↑(t n) : ℝ) (↑(t (n + 1)) : ℝ) < δ
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (half_lt_self hδ)

private noncomputable def rep (p : ℝ) [Fact (0 < p)] (z : AddCircle p) : ℝ :=
  AddCircle.equivIco p (-p / 2) z

private lemma rep_coe (p : ℝ) [Fact (0 < p)] (z : AddCircle p) :
    ((rep p z : ℝ) : AddCircle p) = z := AddCircle.coe_equivIco

private lemma rep_norm (p : ℝ) [hp : Fact (0 < p)] (z : AddCircle p) :
    ‖rep p z‖ = ‖z‖ := by
  have hz := (AddCircle.equivIco p (-p / 2) z).property
  have h : |rep p z| ≤ |p| / 2 := by
    rw [abs_of_pos hp.out, abs_le]
    change - (p / 2) ≤ (AddCircle.equivIco p (-p / 2) z : ℝ) ∧
      (AddCircle.equivIco p (-p / 2) z : ℝ) ≤ p / 2
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have he := (AddCircle.norm_coe_eq_abs_iff p hp.out.ne').2 h
  simpa only [rep_coe, ← Real.norm_eq_abs] using he.symm

private lemma rep_continuousAt (p : ℝ) [hp : Fact (0 < p)] {z : AddCircle p}
    (hz : ‖z‖ < p / 2) : ContinuousAt (rep p) z := by
  have hn : z ≠ ((-p / 2 : ℝ) : AddCircle p) := by
    intro he
    rw [he, show -p / 2 = -(p / 2) by ring, AddCircle.coe_neg, norm_neg,
      AddCircle.norm_half_period_eq, abs_of_pos hp.out] at hz
    exact (lt_irrefl _) hz
  exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco p (-p / 2) hn)

private lemma liftCircle {X : Type} [MetricSpace X] [CompactSpace X]
    (p : ℝ) [hp : Fact (0 < p)] (A : I × X → AddCircle p) (hA : Continuous A)
    (h0 : ∀ x, A (0, x) = 0) :
    ∃ u : C(X, ℝ), ∀ x, (u x : AddCircle p) = A (1, x) := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hA) (p / 2) (half_pos hp.out)
  obtain ⟨t, ht0, _, ⟨N, htN⟩, ht⟩ := timeGrid hδ
  have hstep (n : ℕ) : ∀ x, ‖A (t (n + 1), x) - A (t n, x)‖ < p / 2 := by
    intro x
    rw [← dist_eq_norm]
    apply hclose
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact ht n
  suffices ∀ n, ∃ u : C(X, ℝ), ∀ x, (u x : AddCircle p) = A (t n, x) by
    simpa only [htN] using this N
  intro n
  induction n with
  | zero =>
    exact ⟨⟨fun _ => 0, continuous_const⟩, fun x => by simp [ht0, h0]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    let d : X → AddCircle p := fun x => A (t (n + 1), x) - A (t n, x)
    have hd : Continuous d :=
      (hA.comp (continuous_const.prodMk continuous_id)).sub
        (hA.comp (continuous_const.prodMk continuous_id))
    have hr : Continuous (rep p ∘ d) := continuous_iff_continuousAt.mpr fun x =>
      (rep_continuousAt p (z := d x) (hstep n x)).comp (x := x) hd.continuousAt
    refine ⟨⟨fun x => u x + rep p (d x), u.continuous.add hr⟩, fun x => ?_⟩
    change ((↑(u x + rep p (d x))) : AddCircle p) = A (t (n + 1), x)
    rw [AddCircle.coe_add, hu, rep_coe]
    simp [d, add_sub_cancel]

private abbrev V := WithLp 2 (ℝ × ℝ)
private abbrev X (a b : ℝ) := WithLp 2 (AddCircle a × AddCircle b)

private def q (a b : ℝ) (v : V) : X a b :=
  WithLp.toLp 2 ((↑v.fst : AddCircle a), (↑v.snd : AddCircle b))

private lemma q_zero (a b : ℝ) : q a b 0 = 0 := by
  simp [q]

private lemma circleDist (a : ℝ) (x y : ℝ) :
    dist (↑x : AddCircle a) (↑y : AddCircle a) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma q_dist (a b : ℝ) (v w : V) : dist (q a b v) (q a b w) ≤ dist v w := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact add_le_add
    (pow_le_pow_left₀ dist_nonneg (circleDist a v.fst w.fst) 2)
    (pow_le_pow_left₀ dist_nonneg (circleDist b v.snd w.snd) 2)

private lemma circleDist_eq (a : ℝ) (ha : 0 < a) {x y : ℝ} (h : dist x y ≤ a / 2) :
    dist (↑x : AddCircle a) (↑y : AddCircle a) = dist x y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  exact (AddCircle.norm_coe_eq_abs_iff a ha.ne').mpr (by simpa [abs_of_pos ha, Real.dist_eq] using h)

private lemma q_dist_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {v w : V}
    (h : dist v w < min a b / 2) : dist v w = dist (q a b v) (q a b w) := by
  have h₁ : dist v.fst w.fst ≤ a / 2 :=
    (WithLp.dist_fst_le v w).trans (h.le.trans (by gcongr; exact min_le_left _ _))
  have h₂ : dist v.snd w.snd ≤ b / 2 :=
    (WithLp.dist_snd_le v w).trans (h.le.trans (by gcongr; exact min_le_right _ _))
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  change _ = Real.sqrt (dist (↑v.fst : AddCircle a) (↑w.fst : AddCircle a) ^ 2 +
    dist (↑v.snd : AddCircle b) (↑w.snd : AddCircle b) ^ 2)
  rw [circleDist_eq a ha h₁, circleDist_eq b hb h₂]

private lemma shortest (a b : ℝ) [Fact (0 < a)] [Fact (0 < b)] (z : X a b) :
    ∃ v : V, q a b v = z ∧ ‖v‖ = ‖z‖ := by
  let v : V := WithLp.toLp 2 (rep a z.fst, rep b z.snd)
  refine ⟨v, ?_, ?_⟩
  · simp only [v, q, WithLp.toLp_fst, WithLp.toLp_snd, rep_coe]
    exact WithLp.toLp_ofLp 2 z
  · rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖rep a z.fst‖ ^ 2 + ‖rep b z.snd‖ ^ 2) = _
    rw [rep_norm, rep_norm]

private lemma sharpLift (a b : ℝ) [ha : Fact (0 < a)] [hb : Fact (0 < b)]
    {K : ℝ≥0} {u : C(X a b, V)} (hu : LipschitzWith K (q a b ∘ u)) :
    LipschitzWith K u := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨v, hv, hvn⟩ := shortest a b (y - x)
  let c : I → X a b := fun t => q a b ((t : ℝ) • v) + x
  have hc : Continuous c :=
    ((LipschitzWith.of_dist_le_mul (K := 1) (by simpa using q_dist a b)).continuous.comp
      (continuous_subtype_val.smul continuous_const)).add continuous_const
  have hc0 : c 0 = x := by simp [c, q_zero]
  have hc1 : c 1 = y := by simp [c, hv]
  have hc_dist (s t : I) : dist (c s) (c t) ≤ dist x y * dist s t := by
    rw [show dist (c s) (c t) = dist (q a b ((s : ℝ) • v)) (q a b ((t : ℝ) • v)) by
      simp [c]]
    refine (q_dist a b _ _).trans_eq ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, hvn, ← dist_eq_norm y x, dist_comm y x,
      mul_comm]
    rfl
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (u.continuous.comp hc))
      (min a b / 2) (by positivity [ha.out, hb.out])
  obtain ⟨t, ht0, hm, ⟨N, htN⟩, ht⟩ := timeGrid hδ
  have hs (n : ℕ) : dist (u (c (t n))) (u (c (t (n + 1)))) ≤
      (K : ℝ) * (dist x y * ((t (n + 1) : ℝ) - (t n : ℝ))) := by
    have hnear : dist (u (c (t n))) (u (c (t (n + 1)))) < min a b / 2 := hclose (ht n)
    rw [q_dist_eq a b ha.out hb.out hnear]
    refine (hu.dist_le_mul (c (t n)) (c (t (n + 1)))).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have he : dist (t n) (t (n + 1)) = (t (n + 1) : ℝ) - (t n : ℝ) := by
      change dist (t n : ℝ) (t (n + 1) : ℝ) = _
      have ht_le : (t n : ℝ) ≤ (t (n + 1) : ℝ) := hm (Nat.le_succ n)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le)]
    simpa only [he] using hc_dist (t n) (t (n + 1))
  have htotal (n : ℕ) : dist (u x) (u (c (t n))) ≤ (K : ℝ) * (dist x y * (t n : ℝ)) := by
    induction n with
    | zero => simp [ht0, hc0]
    | succ n ih =>
      calc
        _ ≤ dist (u x) (u (c (t n))) + dist (u (c (t n))) (u (c (t (n + 1)))) := dist_triangle ..
        _ ≤ _ := add_le_add ih (hs n)
        _ = _ := by ring
  simpa [htN, hc1] using htotal N

end OMA.Mo79126Lift

open OMA.Mo79126Lift in
theorem OMA.solution : OMA.R_mo_79126_R1.H1 := by
  intro a b ha hb L
  dsimp only
  intro F hF hhom
  let : Fact (0 < a) := ⟨ha⟩
  let : Fact (0 < b) := ⟨hb⟩
  let : CompactSpace (X a b) :=
    (WithLp.homeomorphProd 2 (AddCircle a) (AddCircle b)).symm.compactSpace
  obtain ⟨H⟩ := hhom.symm
  let A : I × X a b → X a b := fun z => H z - z.2
  have hA : Continuous A := H.continuous.sub continuous_snd
  have hA0 (x : X a b) : A (0, x) = 0 := by simp [A]
  have hA1 (x : X a b) : A (1, x) = F x - x := by simp [A]
  have hc₁ : Continuous (fun z => (A z).fst) :=
    (WithLp.continuous_fst 2 (AddCircle a) (AddCircle b)).comp hA
  have hc₂ : Continuous (fun z => (A z).snd) :=
    (WithLp.continuous_snd 2 (AddCircle a) (AddCircle b)).comp hA
  obtain ⟨u₁, h₁⟩ := liftCircle a (fun z => (A z).fst) hc₁ (fun x => by rw [hA0]; rfl)
  obtain ⟨u₂, h₂⟩ := liftCircle b (fun z => (A z).snd) hc₂ (fun x => by rw [hA0]; rfl)
  let u : C(X a b, V) := ⟨fun x => WithLp.toLp 2 (u₁ x, u₂ x),
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp (u₁.continuous.prodMk u₂.continuous)⟩
  have hu (x : X a b) : q a b (u x) = F x - x := by
    change WithLp.toLp 2 ((↑(u₁ x) : AddCircle a), (↑(u₂ x) : AddCircle b)) = _
    rw [h₁, h₂]
    exact (WithLp.toLp_ofLp 2 (A (1, x))).trans (hA1 x)
  refine ⟨u, sharpLift a b ?_, hu⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (q a b (u x)) (q a b (u y)) ≤ _
  rw [hu, hu, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hF.dist_le_mul x y) le_rfl)
