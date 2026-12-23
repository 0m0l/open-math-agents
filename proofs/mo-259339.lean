import OMAStatements.S_mo_259339
open OMA.S_mo_259339 Set Filter MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace NNReal
noncomputable section
namespace OMA_Helpers
variable {d n : ℕ} {m : Fin n → ℝ} {I : Set ℝ} {x : ℝ → Phase d n}

def V (m : Fin n → ℝ) (z : Phase d n) : Phase d n :=
  (z.2, fun i => ∑ j, (m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i))

lemma regular {z : Phase d n} (hz : Function.Injective z.1) :
    ContDiffAt ℝ ∞ (V m) z := by
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun i => ?_)
  apply ContDiffAt.sum
  intro j _
  by_cases e : j = i
  · subst j
    simp
    exact contDiffAt_const
  have h : ContDiffAt ℝ ∞ (fun w : Phase d n => w.1 j - w.1 i) z := by fun_prop
  have hne := sub_ne_zero.mpr (hz.ne e)
  exact (contDiffAt_const.div ((h.norm ℝ hne).pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).smul h

lemma ode (hx : solution m I x) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt x (V m (x t)) t :=
  (hasDerivAt_pi.mpr fun i => ((hx t ht).2 i).1).prodMk
    (hasDerivAt_pi.mpr fun i => ((hx t ht).2 i).2)

lemma smooth (hx : solution m univ x) : ContDiff ℝ ∞ x := by
  have h : ∀ t, HasDerivAt x (V m (x t)) t := fun t => ode hx (mem_univ t)
  rw [contDiff_infty]
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
  | succ k ih =>
    rw [show (↑(k+1) : WithTop ℕ∞) = k + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h t).differentiableAt, by simp, ?_⟩
    rw [show deriv x = V m ∘ x from funext fun t => (h t).deriv]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      ((regular (m := m) (hx t (mem_univ t)).1).of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).comp t (ih.contDiffAt)

def mom (m : Fin n → ℝ) (v : Fin n → Space d) := ∑ i, m i • v i

lemma balance (m : Fin n → ℝ) (p : Fin n → Space d) :
    (∑ i, m i • ∑ j, (m j / ‖p j - p i‖ ^ 3) • (p j - p i)) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  suffices h : -(∑ i, ∑ j, (m i * (m j / ‖p j - p i‖ ^ 3)) • (p j - p i)) =
      (∑ i, ∑ j, (m i * (m j / ‖p j - p i‖ ^ 3)) • (p j - p i)) by
    have g := neg_add_cancel (∑ i, ∑ j, (m i * (m j / ‖p j - p i‖ ^ 3)) • (p j - p i))
    rw [h, ← two_smul ℝ] at g
    exact (smul_eq_zero.mp g).resolve_left two_ne_zero
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_sub_rev, ← smul_neg, neg_sub]
  congr 1
  ring

lemma deriv_mom (hx : solution m I x) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => mom m (x s).2) 0 t := by
  rw [← balance m (x t).1]
  exact HasDerivAt.fun_sum fun i _ => (((hx t ht).2 i).2.const_smul (m i))

lemma uniq {J : Set ℝ} {y : ℝ → Phase d n} (hx : solution m I x) (hy : solution m J y)
    (ho : IsOpen I) (hp : IsOpen J) (hi : IsPreconnected I) (hj : IsPreconnected J)
    {s : ℝ} (hs : s ∈ I ∩ J) (he : x s = y s) : EqOn x y (I ∩ J) := by
  have hc := (hi.convex.inter hj.convex).isPreconnected
  intro t ht
  suffices h : x s = y s ↔ x t = y t from h.mp he
  refine hc.induction₂ (fun a b => x a = y a ↔ x b = y b) ?_
    (fun _ _ _ _ _ _ h g => h.trans g) (fun _ _ _ _ h => h.symm) hs ht
  intro a ha
  have dx := ode hx ha.1
  have dy := ode hy ha.2
  apply Eventually.filter_mono nhdsWithin_le_nhds
  by_cases e : x a = y a
  · obtain ⟨K, S, hS, hK⟩ :=
      ((regular (m := m) (hx a ha.1).1).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    have hu : x =ᶠ[𝓝 a] y := by
      refine ODE_solution_unique_of_eventually (v := fun _ => V m) (s := fun _ => S)
        (K := K) (Eventually.of_forall fun _ => hK) ?_ ?_ e
      · filter_upwards [ho.mem_nhds ha.1, dx.continuousAt hS] with b hb hb'
        exact ⟨ode hx hb, hb'⟩
      · rw [e] at hS
        filter_upwards [hp.mem_nhds ha.2, dy.continuousAt hS] with b hb hb'
        exact ⟨ode hy hb, hb'⟩
    exact hu.mono fun _ h => iff_of_true e h
  · exact ((dx.continuousAt.sub dy.continuousAt).eventually_ne (sub_ne_zero.mpr e)).mono fun _ h => iff_of_false e (sub_ne_zero.mp h)

lemma flow {z : Phase d n} (hz : Function.Injective z.1) (m : Fin n → ℝ) :
    ∃ (A : Phase d n × ℝ → Phase d n) (r : ℝ), 0 < r ∧
    ∀ w ∈ ball z r, ∀ t : ℝ, A (w, 0) = w ∧
      solution m (ball t r) (fun u => A (w, u-t)) ∧
      ∀ a ∈ ball (0:ℝ) r, ContinuousAt A (w,a) := by
  obtain ⟨ε, hε, b, R, L, K, hR, hpl⟩ := IsPicardLindelof.of_contDiffAt_one
    ((regular (m := m) hz).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  obtain ⟨A,hA,hC⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hA hC
  have hr : 0 < (R : ℝ) := hR
  have hm : closedBall z (R : ℝ) ×ˢ Icc (-ε) ε ∈ 𝓝 (z,(0:ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr) (Icc_mem_nhds (neg_neg_of_pos hε) hε)
  have hc := hC.continuousAt hm
  have hin : ∀ᶠ p in 𝓝 (z,(0:ℝ)), Function.Injective (A p).1 := by
    simp only [Function.Injective]
    simp only [eventually_all]
    intro i j
    by_cases h : i = j
    · simp [h]
    have hi : ContinuousAt (fun p => (A p).1 i) (z,(0:ℝ)) := by fun_prop
    have hj : ContinuousAt (fun p => (A p).1 j) (z,(0:ℝ)) := by fun_prop
    exact ((hi.sub hj).eventually_ne (sub_ne_zero.mpr (by simpa [(hA z (mem_closedBall_self hr.le)).1] using hz.ne h))).mono
      fun _ hh eq => (sub_ne_zero.mp hh eq).elim
  obtain ⟨r, hr', hs⟩ := Metric.mem_nhds_iff.mp (hin.and (eventually_mem_nhds_iff.mpr hm))
  refine ⟨A,r,hr',fun w hw t => ?_⟩
  have hg (a : ℝ) (ha : a ∈ ball (0:ℝ) r) := hs (show (w,a) ∈ ball (z,(0:ℝ)) r from
    by rw [mem_ball, Prod.dist_eq]; exact max_lt hw ha)
  have hw' := (mem_of_mem_nhds (hg 0 (mem_ball_self hr')).2).1
  refine ⟨(hA w hw').1, ?_, fun a ha => hC.continuousAt (hg a ha).2⟩
  intro u hu
  have ha : u-t ∈ ball (0:ℝ) r := by simpa [mem_ball, Real.dist_eq] using hu
  have ht := hg _ ha
  have hh : Icc (-ε) ε ∈ 𝓝 (u-t) :=
    mem_of_superset (continuousAt_const.prodMk_nhds continuousAt_id ht.2) (fun _ h => h.2)
  have hd := HasDerivAt.comp_sub_const u t (((hA w hw').2 _ (mem_of_mem_nhds hh)).hasDerivAt hh)
  exact ⟨ht.1, fun i => ⟨hasDerivAt_pi.mp hd.fst i, hasDerivAt_pi.mp hd.snd i⟩⟩

lemma dep (hx : solution m I x) (hi : IsPreconnected I) (ho : IsOpen I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (U : Set (Phase d n)) (hu : U ∈ 𝓝 (x t)) :
    ∀ᶠ z in 𝓝 (x s), ∀ y, solution m univ y → y s = z → y t ∈ U := by
  let P (a b : ℝ) := ∀ W ∈ 𝓝 (x b), ∀ᶠ z in 𝓝 (x a),
    ∀ y, solution m univ y → y a = z → y b ∈ W
  suffices h : P s t from h U hu
  refine hi.induction₂' P ?_ ?_ hs ht
  · intro a ha
    obtain ⟨A,r,hr,hA⟩ := flow (hx a ha).1 m
    have H (b c : ℝ) (hb : b ∈ I) (hc : c ∈ I) (hw : x b ∈ ball (x a) r)
        (he : c ∈ ball b r) : P b c := by
      have he' : c-b ∈ ball (0:ℝ) r := by simpa [mem_ball, Real.dist_eq] using he
      have hB := hA _ hw b
      have eq := uniq hx hB.2.1 ho isOpen_ball hi (convex_ball b r).isPreconnected
        (s := b) ⟨hb,mem_ball_self hr⟩ (by simpa using hB.1.symm) (show c ∈ I ∩ ball b r from ⟨hc,he⟩)
      intro W hW
      rw [eq] at hW
      have cc : ContinuousAt (fun z => A (z,c-b)) (x b) :=
        (hB.2.2 _ he').comp (f := fun z => (z,c-b)) (continuousAt_id.prodMk_nhds continuousAt_const)
      filter_upwards [cc hW, isOpen_ball.mem_nhds hw] with z hz hz' y hy heq
      have hD := hA z hz' b
      rw [uniq hy hD.2.1 isOpen_univ isOpen_ball isPreconnected_univ
        (convex_ball b r).isPreconnected (s := b) ⟨trivial,mem_ball_self hr⟩
        (by simpa [heq] using hD.1.symm) (show c ∈ univ ∩ ball b r from ⟨trivial,he⟩)]
      exact hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr),
      mem_nhdsWithin_of_mem_nhds ((ode hx ha).continuousAt (ball_mem_nhds _ hr))]
      with b hb hba hxb
    exact ⟨H a b ha hb (mem_ball_self hr) hba, H b a hb ha hxb (by rwa [mem_ball,dist_comm])⟩
  · intro a b c _ _ _ hab hbc W hW
    filter_upwards [hab _ (hbc W hW)] with z hz y hy e
    exact hz y hy e y hy rfl

lemma extend (hx : maximalSolution m I x) {u : ℝ} {w : Phase d n}
    (hw : Function.Injective w.1)
    (hc : ∀ r > 0, ∃ t ∈ I, dist u t < r ∧ x t ∈ ball w r) : u ∈ I := by
  classical
  obtain ⟨A,r,hr,hA⟩ := flow hw m
  obtain ⟨t,ht,hut,hxt⟩ := hc r hr
  obtain ⟨he,hy,_⟩ := hA _ hxt t
  let J := ball t r
  let y := fun v => A (x t,v-t)
  have hj : IsPreconnected J := (convex_ball t r).isPreconnected
  obtain ⟨_,ho,hi,hs,hmax⟩ := hx
  have hh : t ∈ I ∩ J := ⟨ht,mem_ball_self hr⟩
  have eq : EqOn x y (I ∩ J) := uniq hs hy ho isOpen_ball hi hj hh (by simpa [y] using he.symm)
  let f := I.piecewise x y
  have ex : EqOn f x I := fun v hv => piecewise_eq_of_mem _ _ _ hv
  have ey : EqOn f y J := by
    intro v hv
    by_cases h : v ∈ I
    · exact (ex h).trans (eq ⟨h,hv⟩)
    exact piecewise_eq_of_notMem _ _ _ h
  have aux {W : Set ℝ} {g : ℝ → Phase d n} (op : IsOpen W)
      (sg : solution m W g) (eg : EqOn f g W) (v : ℝ) (hv : v ∈ W) :
      Function.Injective (f v).1 ∧ HasDerivAt f (V m (f v)) v := by
    rw [eg hv]
    exact ⟨(sg v hv).1, (ode sg hv).congr_of_eventuallyEq
      ((op.eventually_mem hv).mono fun _ h => eg h)⟩
  apply hmax (I ∪ J) f (ho.union isOpen_ball) (hi.union t ht hh.2 hj) subset_union_left ex
    _ (Or.inr hut)
  intro v hv
  obtain ⟨hin,hd⟩ := hv.elim (aux ho hs ex v) (aux isOpen_ball hy ey v)
  exact ⟨hin, fun i => ⟨hasDerivAt_pi.mp hd.fst i, hasDerivAt_pi.mp hd.snd i⟩⟩

def energy (m : Fin n → ℝ) (z : Phase d n) : ℝ :=
  (∑ i, m i * ‖z.2 i‖ ^ 2) - ∑ i, ∑ j, m i * m j / ‖z.1 j - z.1 i‖

lemma deriv_pair (hx : solution m I x) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s => m i * m j / ‖(x s).1 j - (x s).1 i‖)
      (-(m i * m j / ‖(x t).1 j - (x t).1 i‖ ^ 3) *
       ⟪(x t).1 j - (x t).1 i, (x t).2 j - (x t).2 i⟫_ℝ) t := by
  by_cases e : j = i
  · subst j
    simp
    exact hasDerivAt_const _ _
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hx t ht).1.ne e))
  have hd := (((hx t ht).2 j).1.sub ((hx t ht).2 i).1).norm_sq
  have h := (hasDerivAt_const t (m i * m j)).div (hd.sqrt (pow_ne_zero 2 hn))
    (by simpa using hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_deriv
  simp only [Pi.sub_apply]
  field_simp
  ring

lemma deriv_energy (hx : solution m I x) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => energy m (x s)) 0 t := by
  let p := (x t).1
  let v := (x t).2
  let A (i j : Fin n) := m i * m j / ‖p j - p i‖ ^ 3 * ⟪p j - p i, v i⟫_ℝ
  have kin : HasDerivAt (fun s => ∑ i, m i * ‖(x s).2 i‖ ^ 2)
      (∑ i, ∑ j, 2 * A i j) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    apply ((((hx t ht).2 i).2.norm_sq).const_mul (m i)).congr_deriv
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [A, p, v]
    rw [real_inner_smul_right, real_inner_comm]
    ring
  have pot : HasDerivAt (fun s => ∑ i, ∑ j, m i * m j / ‖(x s).1 j - (x s).1 i‖)
      (∑ i, ∑ j, (A i j + A j i)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    apply (deriv_pair hx ht i j).congr_deriv
    change -(m i * m j / ‖p j - p i‖ ^ 3) * ⟪p j - p i, v j - v i⟫_ℝ = _
    unfold A
    rw [inner_sub_right, norm_sub_rev (p i), ← neg_sub (p j) (p i), inner_neg_left]
    ring
  apply (kin.sub pot).congr_deriv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => A j i)]
  ring

lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hi : IsPreconnected I) (ho : IsOpen I) (h : ∀ t ∈ I, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  refine hi.convex.is_const_of_fderivWithin_eq_zero
    (fun u hu => (h u hu).differentiableAt.differentiableWithinAt) (fun u hu => ?_) hs ht
  rw [((h u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin (ho.uniqueDiffOn u hu)]
  simp

def liftPhase (z : Phase d n) : Phase d (n+1) :=
  (Fin.cons 0 z.1, Fin.cons 0 z.2)

lemma recenter (z : Phase d (n+1)) :
    liftPhase (relative z) =
    (fun i => z.1 i - z.1 0, fun i => z.2 i - z.2 0) := by
  apply Prod.ext
  · funext i
    cases i using Fin.cases <;> simp [liftPhase, relative]
  · funext i
    cases i using Fin.cases <;> simp [liftPhase, relative]

lemma clift : Continuous (liftPhase (d := d) (n := n)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    cases i using Fin.cases <;> simp <;> fun_prop

def invariant (m : Fin n → ℝ) (z : Phase d n) : ℝ :=
  (∑ i, m i) * energy m z - ‖mom m z.2‖ ^ 2

lemma shift (z : Phase d n) (a b : Space d) :
    invariant m (fun i => z.1 i - a, fun i => z.2 i - b) = invariant m z := by
  have hm : mom m (fun i => z.2 i - b) = mom m z.2 - (∑ i, m i) • b := by
    simp [mom, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have hk : (∑ i, m i * ‖z.2 i - b‖ ^ 2) =
      (∑ i, m i * ‖z.2 i‖ ^ 2) - 2 * ⟪mom m z.2, b⟫_ℝ + (∑ i, m i) * ‖b‖ ^ 2 := by
    unfold mom
    rw [sum_inner, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp only [invariant, energy, sub_sub_sub_cancel_right, hm, hk]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

variable {M : Fin (n+1) → ℝ} {X : ℝ → Phase d (n+1)}

def H (M : Fin (n+1) → ℝ) (z : Phase d n) := invariant M (liftPhase z)

lemma conserve (hx : solution M I X) (hi : IsPreconnected I) (ho : IsOpen I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    H M (relative (X s)) = H M (relative (X t)) := by
  unfold H
  rw [recenter, recenter, shift, shift]
  refine fixed (f := fun u => invariant M (X u)) hi ho ?_ hs ht
  intro u hu
  apply (((deriv_energy hx hu).const_mul (∑ i, M i)).sub
    (deriv_mom hx hu).norm_sq).congr_deriv
  simp

lemma goodClosure (hm : ∀ i, 0 < M i) (hx : solution M I X)
    (hi : IsPreconnected I) (ho : IsOpen I) {s : ℝ} (hs : s ∈ I)
    {z : Phase d n} (hz : z ∈ closure ((relative ∘ X) '' I)) :
    Function.Injective (liftPhase z).1 ∧ ContinuousAt (H M) z ∧ H M z = H M (relative (X s)) := by
  let c := H M (relative (X s))
  let T := ∑ i, M i
  have ht : 0 < T := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let K (w : Phase d n) := T * (∑ i, M i * ‖(liftPhase w).2 i‖ ^ 2) -
    ‖mom M (liftPhase w).2‖ ^ 2 - c
  have hL : Continuous (liftPhase (d := d) (n := n)) := clift
  have hk : Continuous K := by unfold K mom; fun_prop
  have inj : Function.Injective (liftPhase z).1 := by
    intro i j e
    by_contra hn
    have h : T * (M i * M j) ≤ K z * ‖(liftPhase z).1 j - (liftPhase z).1 i‖ := by
      refine closure_minimal (s := (relative ∘ X) '' I)
        (t := {w | T * (M i * M j) ≤ K w * ‖(liftPhase w).1 j - (liftPhase w).1 i‖})
        ?_ (isClosed_le continuous_const (by fun_prop)) hz
      rintro _ ⟨t, hti, rfl⟩
      let w := relative (X t)
      let p := (liftPhase w).1
      have hd : 0 < ‖p j - p i‖ := by
        simp only [p,w,recenter,sub_sub_sub_cancel_right]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hx t hti).1.ne (Ne.symm hn)))
      have hc : H M w = c := conserve hx hi ho hti hs
      have he : K w = T * (∑ a, ∑ b, M a * M b / ‖p b - p a‖) := by
        dsimp only [K]
        rw [← hc]
        unfold H invariant energy
        dsimp only [p,T]
        ring
      change T * (M i * M j) ≤ K w * ‖p j - p i‖
      rw [← div_le_iff₀ hd,mul_div_assoc,he]
      apply mul_le_mul_of_nonneg_left _ ht.le
      have hp (a b) : 0 ≤ M a * M b / ‖p b - p a‖ :=
        div_nonneg (mul_pos (hm a) (hm b)).le (norm_nonneg _)
      exact (Finset.single_le_sum (f := fun b => M i * M b / ‖p b - p i‖)
        (fun b _ => hp i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hp a b) (Finset.mem_univ i))
    rw [e,sub_self,norm_zero,mul_zero] at h
    exact (mul_pos ht (mul_pos (hm i) (hm j))).not_ge h
  have hc : ContinuousAt (H M) z := by
    unfold H invariant energy mom
    refine (continuousAt_const.mul ((by fun_prop : ContinuousAt
      (fun w : Phase d n => ∑ i, M i * ‖(liftPhase w).2 i‖ ^ 2) z).sub ?_)).sub (by fun_prop)
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    by_cases h : j = i
    · subst j
      simp
    exact continuousAt_const.div (by fun_prop) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne h)))
  refine ⟨inj,hc,?_⟩
  by_contra ne
  obtain ⟨w, hne, hw⟩ := mem_closure_iff_nhds.mp hz _ (hc.eventually_ne ne)
  obtain ⟨t,ht',rfl⟩ := hw
  exact hne (conserve hx hi ho ht' hs)

lemma bounded (hm : ∀ i, 0 < M i) (hx : maximalSolution M I X)
    (hb : ∃ R : ℝ, ∀ t ∈ I, ‖relative (X t)‖ ≤ R) : I = univ := by
  obtain ⟨R,hR⟩ := hb
  obtain ⟨s,hs⟩ := hx.1
  have ⟨_,ho,hi,hy,_⟩ := hx
  let T := ∑ i, M i
  have ht : 0 < T := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let v := mom M (X s).2
  let p := mom M (X s).1 - s • v
  have hv (t) (h : t ∈ I) : mom M (X t).2 = v :=
    fixed hi ho (fun _ hu => deriv_mom hy hu) h hs
  have hp (t) (h : t ∈ I) : mom M (X t).1 - t • v = p := by
    refine fixed (f := fun u => mom M (X u).1 - u • v) hi ho ?_ h hs
    intro u hu
    have hd : HasDerivAt (fun t => mom M (X t).1) (mom M (X u).2) u :=
      HasDerivAt.fun_sum fun i _ => ((hy u hu).2 i).1.const_smul (M i)
    rw [hv u hu] at hd
    exact (hd.sub ((hasDerivAt_id' u).smul_const v)).congr_deriv (by simp)
  let B (a : Space d) (q : Fin (n+1) → Space d) :=
    fun i => q i + T⁻¹ • (a - mom M q)
  have he (q : Fin (n+1) → Space d) : B (mom M q) (fun i => q i - q 0) = q := by
    funext i
    have eq : mom M (fun j => q j - q 0) = mom M q - T • q 0 := by
      simp [mom,T,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]
    simp [B,eq,inv_smul_smul₀ ht.ne']
  let G (t : ℝ) (z : Phase d n) : Phase d (n+1) :=
    (B (p + t • v) (liftPhase z).1, B v (liftPhase z).2)
  have hg (t) (h : t ∈ I) : G t (relative (X t)) = X t := by
    unfold G
    rw [recenter, ← sub_eq_iff_eq_add.mp (hp t h), ← hv t h, he, he]
  suffices hc : IsClosed I from (isClopen_iff.mp ⟨hc,ho⟩).resolve_left (nonempty_iff_ne_empty.mp ⟨s,hs⟩)
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_seq_limit.mp hu
  let b := fun k => relative (X (a k))
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0 : Phase d n) R).tendsto_subseq
    (x := b) (fun k => by simpa [b, mem_closedBall] using hR _ (ha k))
  have hz' : z ∈ closure ((relative ∘ X) '' I) :=
    mem_closure_of_tendsto hz (Eventually.of_forall fun k => ⟨_,ha (φ k),rfl⟩)
  have hin := (goodClosure hm hy hi ho hs hz').1
  have hG : Function.Injective (G u z).1 := fun i j h => hin (add_right_cancel h)
  apply extend hx hG
  intro r hr
  have ha'' := ha'.comp hφ.tendsto_atTop
  have hL : Continuous (liftPhase (d := d) (n := n)) := clift
  have hC : Continuous (fun q : ℝ × Phase d n => G q.1 q.2) := by
    unfold G B mom
    fun_prop
  have hh := (hC.tendsto (u,z)).comp (ha''.prodMk_nhds hz)
  obtain ⟨k,hk,hk'⟩ := ((ha''.eventually (ball_mem_nhds u hr)).and
    (hh.eventually (ball_mem_nhds _ hr))).exists
  refine ⟨a (φ k),ha _, by rw [dist_comm]; exact hk, ?_⟩
  rw [← hg _ (ha (φ k))]
  exact hk'

lemma track (hx : solution M I X) (hi : IsPreconnected I) (ho : IsOpen I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (k : ℕ) (hk : k < ‖relative (X t)‖) :
    ∃ r > 0, ∀ U z, z ∈ ball (relative (X s)) r → onTorus M U z →
      ∃ w ∈ U, (k : ℝ) < ‖w‖ ∧ H M w = H M z := by
  let G (z : Phase d n) : Phase d (n+1) :=
    (fun i => (liftPhase z).1 i + (X s).1 0, fun i => (liftPhase z).2 i + (X s).2 0)
  have he : G (relative (X s)) = X s := by simp [G,recenter]
  have hL : Continuous (liftPhase (d := d) (n := n)) := clift
  have hg : Continuous G := by unfold G; fun_prop
  have hd := dep hx hi ho hs ht {w | (k : ℝ) < ‖relative w‖}
    ((isOpen_lt continuous_const (by unfold relative; fun_prop)).mem_nhds hk)
  rw [← he] at hd
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((hg.tendsto _).eventually hd)
  refine ⟨r,hr,?_⟩
  rintro U z hz ⟨l,q,f,_,_,_,_,_,⟨a,rfl⟩,hu,hsol⟩
  obtain ⟨y,hy,hy'⟩ := hsol (a - s • q)
  have eq : relative (y s) = f a := by rw [hy',sub_add_cancel]
  let b := (X s).2 0 - (y s).2 0
  let c := (X s).1 0 - (y s).1 0
  let Y : ℝ → Phase d (n+1) := fun u =>
    (fun i => (y u).1 i + (c + (u-s) • b), fun i => (y u).2 i + b)
  have hY : solution M univ Y := by
    intro u hu'
    refine ⟨fun i j e => (hy u hu').1 (add_right_cancel e), fun i => ⟨?_,?_⟩⟩
    · apply (((hy u hu').2 i).1.add
        ((((hasDerivAt_id' u).sub_const s).smul_const b).const_add c)).congr_deriv
      simp [Y]
    · simpa [Y] using (((hy u hu').2 i).2.add_const b)
  have hE : Y s = G (f a) := by
    rw [← eq]
    unfold G Y
    rw [recenter]
    apply Prod.ext <;> funext i <;> simp [b,c] <;> abel
  refine ⟨relative (y t),hu ⟨_,(hy' t).symm⟩,?_,?_⟩
  · have hh : (k : ℝ) < ‖relative (Y t)‖ := h hz Y hY hE
    simpa [relative,Y] using hh
  · rw [← eq]
    exact conserve hy isPreconnected_univ isOpen_univ (mem_univ t) (mem_univ s)

def kinetic (m : Fin n → ℝ) (v : Fin n → Space d) :=
  (∑ i, m i) * (∑ i, m i * ‖v i‖ ^ 2) - ‖mom m v‖ ^ 2

lemma centered (z : Phase d n) (w : Fin n → Space d) :
    invariant m (z.1, z.2 + w) + invariant m (z.1, z.2 - w) -
      2 * invariant m z = 2 * kinetic m w := by
  have ha : mom m (z.2 + w) = mom m z.2 + mom m w := by
    simp [mom, smul_add, Finset.sum_add_distrib]
  have hs : mom m (z.2 - w) = mom m z.2 - mom m w := by
    simp [mom, smul_sub, Finset.sum_sub_distrib]
  simp only [invariant, energy, kinetic, ha, hs, Pi.add_apply, Pi.sub_apply,
    norm_add_sq_real, norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

def kick (n : ℕ) (b : Space d) : Phase d n := (0, fun _ => b)

lemma narrow (z : Phase d n) (b : Space d)
    {c ε : ℝ} (h : |H M z - c| < ε)
    (hp : |H M (z + kick n b) - c| < ε)
    (hn : |H M (z - kick n b) - c| < ε) :
    M 0 * (∑ i : Fin n, M i.succ) * ‖b‖ ^ 2 < 2 * ε := by
  let w : Fin (n+1) → Space d := Fin.cons 0 (fun _ => b)
  have he : kinetic M w = M 0 * (∑ i : Fin n, M i.succ) * ‖b‖ ^ 2 := by
    unfold kinetic mom w
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, smul_zero, zero_add,
      ← Finset.sum_mul, ← Finset.sum_smul]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have ha : liftPhase (z + kick n b) = ((liftPhase z).1, (liftPhase z).2 + w) := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> simp [liftPhase,kick,w]
  have hs : liftPhase (z - kick n b) = ((liftPhase z).1, (liftPhase z).2 - w) := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> simp [liftPhase,kick,w]
  unfold H at h hp hn
  rw [ha] at hp
  rw [hs] at hn
  linarith [(abs_lt.mp h).1, (abs_lt.mp hp).2, (abs_lt.mp hn).2,
    centered (m := M) (liftPhase z) w]

lemma triple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z : E} (P : E → Prop)
    (h : Tendsto (fun r : ℝ => μ.real (ball z r \ {y | P y}) / μ.real (ball z r))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w : E, ‖w‖ ≤ r/2 →
      ∃ y, y ∈ ball z r ∧ y+w ∈ ball z r ∧ y-w ∈ ball z r ∧
        P y ∧ P (y+w) ∧ P (y-w) := by
  let C := (1/2 : ℝ) ^ Module.finrank ℝ E
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds (show 0 < C/3 by positivity))]
    with r hr hsmall w hw
  change 0 < r at hr
  let D := ball z r \ {y | P y}
  have hv : 0 < μ.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos μ z hr).ne' (measure_ball_lt_top).ne
  have hd : μ.real D < C/3 * μ.real (ball z r) := (div_lt_iff₀ hv).mp hsmall
  have hD : μ D ≠ ⊤ := ne_of_lt ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
  have he : μ.real (ball z (r/2)) = C * μ.real (ball z r) := by
    unfold Measure.real
    rw [show r/2 = 1/2*r by ring, Measure.addHaar_ball_mul_of_pos μ z (by norm_num : (0:ℝ)<1/2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, Measure.addHaar_ball_center μ z r]
  by_contra! hh
  let A (a : E) := (fun y => y+a) ⁻¹' D
  have ha (a : E) : μ (A a) = μ D := measure_preimage_add_right μ a D
  have sub : ball z (r/2) ⊆ D ∪ A w ∪ A (-w) := by
    intro y hy
    have hy' := mem_ball.mp hy
    have hb : y ∈ ball z r := mem_ball.mpr (by linarith)
    have hp : y+w ∈ ball z r := by
      rw [mem_ball]
      exact lt_of_le_of_lt (dist_triangle _ y _) (by rw [dist_eq_norm,add_sub_cancel_left]; linarith)
    have hn : y-w ∈ ball z r := by
      rw [mem_ball,sub_eq_add_neg]
      exact lt_of_le_of_lt (dist_triangle _ y _) (by rw [dist_eq_norm,add_sub_cancel_left,norm_neg]; linarith)
    by_cases h₁ : P y
    · by_cases h₂ : P (y+w)
      · exact Or.inr (show y + -w ∈ D by rw [← sub_eq_add_neg]; exact ⟨hn,hh y hb hp hn h₁ h₂⟩)
      exact Or.inl (Or.inr ⟨hp,h₂⟩)
    exact Or.inl (Or.inl ⟨hb,h₁⟩)
  have le := (measure_mono (μ := μ) sub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  rw [ha,ha] at le
  have hl := ENNReal.toReal_mono (by finiteness) le
  rw [ENNReal.toReal_add (by finiteness) hD, ENNReal.toReal_add hD hD] at hl
  change μ.real (ball z (r/2)) ≤ μ.real D + μ.real D + μ.real D at hl
  linarith

lemma finish (hd : 0 < d) (hn : 0 < n) (hm : ∀ i, 0 < M i)
    (hx : maximalSolution M I X) (hk : kamStable M (closure ((relative ∘ X) '' I))) :
    I = univ := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨s,hs⟩ := hx.1
  have ⟨_,ho,hi,hy,_⟩ := hx
  apply bounded hm hx
  by_contra! h
  let z := relative (X s)
  let c := H M z
  have ht (k : ℕ) : ∃ r > 0, ∀ U y, y ∈ ball z r → onTorus M U y →
      ∃ w ∈ U, (k : ℝ) < ‖w‖ ∧ H M w = H M y := by
    obtain ⟨t,htt,htt'⟩ := h (k : ℝ)
    exact track hy hi ho hs htt k htt'
  choose r hr htrack using ht
  let D := M 0 * (∑ i : Fin n, M i.succ)
  have hD : 0 < D := mul_pos (hm _) (Finset.sum_pos (fun i _ => hm _) Finset.univ_nonempty)
  let R (k : ℕ) := min (r k) (1 / ((k : ℝ)+1))
  have hR (k) : 0 < R k := lt_min (hr k) (by positivity)
  let ε (k) := D * (R k / 2)^2 / 2
  have he (k) : 0 < ε k := by have := hR k; unfold ε; positivity
  let U := interior {w : Phase d n | ∀ k : ℕ, (k : ℝ) < ‖w‖ → |H M w - c| < ε k}
  have hu : closure ((relative ∘ X) '' I) ⊆ U := by
    intro w hw
    obtain ⟨_,hc,heq⟩ := goodClosure hm hy hi ho hs hw
    obtain ⟨l,hl⟩ := exists_nat_gt ‖w‖
    have hh : ∀ᶠ y in 𝓝 w, ∀ k ∈ Finset.range l, |H M y - c| < ε k := by
      refine (Finset.eventually_all _).mpr fun k _ => ?_
      exact (hc.sub continuousAt_const).abs.eventually
        (gt_mem_nhds (by simpa [heq,c,z] using he k))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hh,continuous_norm.continuousAt.eventually (gt_mem_nhds hl)] with y h₁ h₂ k hk'
    exact h₁ k (Finset.mem_range.mpr (by exact_mod_cast hk'.trans h₂))
  have hz : z ∈ closure ((relative ∘ X) '' I) := subset_closure ⟨s,hs,rfl⟩
  have htend : Tendsto R atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact squeeze_zero (fun k => (hR k).le) (fun k => min_le_right _ _)
        (tendsto_one_div_add_atTop_nhds_zero_nat)
    · exact Eventually.of_forall hR
  have : (volume : Measure (Phase d n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → Space d))
      (volume : Measure (Fin n → Space d))
  obtain ⟨k,hk'⟩ := (htend.eventually (triple volume (onTorus M U)
    (hk U isOpen_interior hu z hz))).exists
  let b : Space d := EuclideanSpace.single (0 : Fin d) (R k / 2)
  have hb : ‖b‖ = R k / 2 := by
    simp [b, Real.norm_eq_abs, (hR k).le]
  have hn' : ‖kick n b‖ ≤ R k / 2 := by
    rw [kick, Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨(half_pos (hR k)).le,
      (pi_norm_le_iff_of_nonneg ((half_pos (hR k)).le)).mpr fun _ => hb.le⟩
  obtain ⟨y,h₁,h₂,h₃,p₁,p₂,p₃⟩ := hk' _ hn'
  have small (a) (ha : a ∈ ball z (R k)) (pa : onTorus M U a) : |H M a - c| < ε k := by
    obtain ⟨w,hw,hkw,eq⟩ := htrack k U a (ball_subset_ball (min_le_left _ _) ha) pa
    rw [← eq]
    exact interior_subset hw k hkw
  have bad := narrow y b (small _ h₁ p₁) (small _ h₂ p₂) (small _ h₃ p₃)
  rw [hb] at bad
  unfold ε D at bad
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_259339.main := by
  intro d n m hd hn hm I x hx hk
  have h := OMA_Helpers.finish hd hn hm hx hk
  subst I
  exact ⟨rfl, contDiff_pi.mp (OMA_Helpers.smooth hx.2.2.2.1).fst⟩
