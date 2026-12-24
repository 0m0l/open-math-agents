import OMAStatements.S_mo_215594
import Mathlib

-- Problem: mo-215594
-- Upstream: https://mathoverflow.net/questions/215594
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_215594
open OMA.S_mo_215594 Filter Topology
variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} (w : Ultrafilter ℕ)

noncomputable def D (x y : BoundedSeq M p) :=
  ultralimReal w (fun i => dist (x.val i) (y.val i))

lemma conv (x y : BoundedSeq M p) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (w : Filter ℕ) (𝓝 (D w x y)) := by
  let a := fun i => dist (x.val i) (y.val i)
  let S := {t : ℝ | ∀ᶠ i in (w : Filter ℕ), t ≤ a i}
  have hn : S.Nonempty := ⟨0, Eventually.of_forall fun _ => dist_nonneg⟩
  obtain ⟨A,hA⟩ := x.property
  obtain ⟨B,hB⟩ := y.property
  have hb : BddAbove S := by
    refine ⟨A+B, fun t ht => ?_⟩
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in (w : Filter ℕ), t ≤ a i from ht).exists
    exact hi.trans ((dist_triangle_right _ _ (p i)).trans (add_le_add (hA i) (hB i)))
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨t,ht,hl⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) he)
  have hu : ∀ᶠ i in (w : Filter ℕ), a i < sSup S + e := by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro h
    have hm : sSup S + e ∈ S := h.mono fun _ hi => le_of_not_gt hi
    exact (lt_add_of_pos_right _ he).not_ge (le_csSup hb hm)
  filter_upwards [hu, show ∀ᶠ i in (w : Filter ℕ), t ≤ a i from ht] with i hi hi'
  rw [Real.dist_eq]
  change |a i - sSup S| < e
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma sym (x y : BoundedSeq M p) : D w x y = D w y x := by
  unfold D
  congr 1
  funext i
  exact dist_comm _ _

lemma tri (x y z : BoundedSeq M p) : D w x z ≤ D w x y + D w y z :=
  le_of_tendsto_of_tendsto (conv w x z) ((conv w x y).add (conv w y z))
    (Eventually.of_forall fun _ => dist_triangle _ _ _)

lemma iffLim (a : ℕ → ℝ) (r : ℝ) :
    IsUltralim w a r ↔ Tendsto a (w : Filter ℕ) (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  rfl

lemma rep (x z : BoundedSeq M p) :
    D w (Quot.mk (UltralimRel M p w) x).out z = D w x z := by
  let f : UltralimSpace M p w → ℝ := Quot.lift (fun y => D w y z) (by
    intro a b h
    have hz := tendsto_nhds_unique (conv w a b) ((iffLim w _ _).mp h)
    have hz' := (sym w b a).trans hz
    linarith [tri w a b z, tri w b a z])
  exact congrArg f (Quot.out_eq (Quot.mk (UltralimRel M p w) x))

lemma mkD (x y : BoundedSeq M p) :
    ultralimDist M p w (Quot.mk _ x) (Quot.mk _ y) = D w x y := by
  change D w _ _ = _
  rw [rep, sym, rep, sym]

lemma approx (H : UniformlyTotallyBoundedBalls M p) (R e : ℝ) (hr : 0 < R) (he : 0 < e) :
    ∀ᶠ i in (w : Filter ℕ), ∃ f : M i → UltralimSpace M p w,
      IsPointedEpsApprox (ultralimDist M p w) (p i) (ultralimBasepoint M p w) R e f := by
  classical
  let b : BoundedSeq M p := ⟨p, 0, fun i => (dist_self (p i)).le⟩
  let d := e / 5
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := H R hr d hd
  choose c hc hcov using hN
  let C : Option (Fin N) → BoundedSeq M p
    | none => b
    | some j => ⟨fun i => c i j, R, fun i => hc i j⟩
  have good : ∀ᶠ i in (w : Filter ℕ), ∀ j k,
      |dist ((C j).val i) ((C k).val i) - D w (C j) (C k)| < d :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (iffLim w _ _).mpr (conv w (C j) (C k)) d hd
  filter_upwards [good] with i hi
  have sel : ∀ x : M i, ∃ j, (x = p i → j = none) ∧
      (dist x (p i) ≤ R → dist x ((C j).val i) ≤ d) := by
    intro x
    by_cases h : x = p i
    · subst x
      exact ⟨none, fun _ => rfl, fun _ => (dist_self _).le.trans hd.le⟩
    by_cases hx : dist x (p i) ≤ R
    · obtain ⟨j,hj⟩ := hcov i x hx
      exact ⟨some j, fun h' => (h h').elim, fun _ => hj⟩
    exact ⟨none, fun _ => rfl, fun h' => (hx h').elim⟩
  choose g hg near using sel
  refine ⟨fun x => Quot.mk _ (C (g x)), ?_, ?_, ?_⟩
  · dsimp only
    rw [hg _ rfl]
    rfl
  · intro x y hx hy
    rw [mkD]
    have h := abs_lt.mp (hi (g x) (g y))
    have ht := dist_triangle4 x ((C (g x)).val i) ((C (g y)).val i) y
    have hu := dist_triangle4 ((C (g x)).val i) x y ((C (g y)).val i)
    rw [dist_comm ((C (g y)).val i) y] at ht
    rw [dist_comm _ x] at hu
    apply abs_le.mpr
    constructor <;> linarith [near x hx, near y hy, show d = e/5 from rfl]
  · intro q
    induction q using Quot.inductionOn with
    | _ a =>
      change ultralimDist M p w (Quot.mk _ a) (Quot.mk _ b) ≤ R - e → _
      rw [mkD]
      intro ha
      have ev : ∀ᶠ l in (w : Filter ℕ), ∃ j, dist (a.val l) (c l j) ≤ d := by
        filter_upwards [(conv w a b).eventually (gt_mem_nhds (show D w a b < R by linarith))]
          with l hl
        exact hcov l _ hl.le
      obtain ⟨j,hj⟩ := frequently_exists.mp ev.frequently
      have hn : D w a (C (some j)) ≤ d :=
        le_of_tendsto (conv w _ _) (Ultrafilter.frequently_iff_eventually.mp hj)
      let x := c i j
      refine ⟨x, hc i j, ?_⟩
      rw [mkD]
      have h := (abs_lt.mp (hi (some j) (g x))).1
      change -d < dist x ((C (g x)).val i) - _ at h
      linarith [tri w a (C (some j)) (C (g x)), near x (hc i j), show d = e/5 from rfl]

lemma extractSeq (hw : IsNonPrincipal w) (P : ℕ → ℕ → Prop)
    (h : ∀ k, ∀ᶠ i in (w : Filter ℕ), P k i) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Set.range n ∉ (w : Filter ℕ) ∧
      ∀ k, ∃ l ≥ k, P l (n k) := by
  have large (m : ℕ) : ∀ᶠ i in (w : Filter ℕ), m < i := by
    have H : ∀ᶠ i in (w : Filter ℕ), ∀ j : Fin (m+1), i ≠ j.val :=
      eventually_all.mpr fun j => Ultrafilter.compl_mem_iff_notMem.mpr (hw j.val)
    filter_upwards [H] with i hi
    by_contra! hh
    exact hi ⟨i, by omega⟩ rfl
  choose f hf using fun k m => ((large m).and (h k)).exists
  let a : ℕ → ℕ := Nat.rec (f 0 0) fun k t => f (k+1) t
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun k => (hf (k+1) (a k)).1
  have hp (k) : P k (a k) := by
    cases k with
    | zero => exact (hf 0 0).2
    | succ k => exact (hf (k+1) (a k)).2
  by_cases hh : Set.range (fun k => a (2*k)) ∈ (w : Filter ℕ)
  · refine ⟨fun k => a (2*k+1), ha.comp (show StrictMono (fun k : ℕ => 2*k+1)
      from fun i j hij => by dsimp; omega), ?_, fun k => ⟨2*k+1, by omega, hp (2*k+1)⟩⟩
    intro ho
    obtain ⟨_,⟨i,rfl⟩,j,hj⟩ := Filter.nonempty_of_mem (inter_mem hh ho)
    change a (2*j+1) = a (2*i) at hj
    have heq : 2*j+1 = 2*i := ha.injective hj
    omega
  exact ⟨_, ha.comp (show StrictMono (fun k : ℕ => 2*k) from fun i j hij => by dsimp; omega),
    hh, fun k => ⟨2*k, by omega, hp _⟩⟩

end OMA.Aux_mo_215594
open OMA.Aux_mo_215594 OMA.S_mo_215594 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_215594.main := by
  intro M inst p w hw H
  have met : IsMetricOn (ultralimDist M p w) := by
    refine ⟨?_, ?_, fun x y => sym w x.out y.out, fun x y z => tri w x.out y.out z.out, ?_⟩
    · intro x
      exact tendsto_nhds_unique (conv w x.out x.out) (by simp)
    · intro x y
      exact ge_of_tendsto (conv w x.out y.out) (Eventually.of_forall fun _ => dist_nonneg)
    · intro x y h
      have hh := conv w x.out y.out
      change D w x.out y.out = 0 at h
      rw [h] at hh
      exact (Quot.out_eq x).symm.trans ((Quot.sound ((iffLim w _ _).mpr hh)).trans (Quot.out_eq y))
  refine ⟨met, ?_, ?_⟩
  · intro x y
    rw [mkD]
    exact (iffLim w _ _).mpr (conv w x y)
  let r := fun k : ℕ => (k : ℝ) + 1
  let d := fun k => 1 / r k
  obtain ⟨n,hn,hs,hp⟩ := extractSeq w hw _ (fun k =>
    approx w H (r k) (d k) (by unfold r; positivity) (by unfold d r; positivity))
  refine ⟨n, ⟨hn, ?_⟩, hs⟩
  intro R hR e he
  have h₁ : ∀ᶠ k in atTop, R ≤ (k : ℕ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)
  have h₂ : ∀ᶠ k in atTop, d k < e/2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨l,hl,f,hf,hd,hc⟩ := hp k
  obtain ⟨hr,he'⟩ := hK l (hk.trans hl)
  have hr' : R ≤ r l := by unfold r; linarith
  refine ⟨f,hf,fun x y hx hy => (hd x y (hx.trans hr') (hy.trans hr')).trans (by linarith), ?_⟩
  intro q hq
  obtain ⟨x,hx,hqx⟩ := hc q (by linarith)
  have ht := (abs_le.mp (hd x (p (n k)) hx (by rw [dist_self]; linarith))).1
  rw [hf] at ht
  have ht' := met.2.2.2.1 (f x) q (ultralimBasepoint M p w)
  rw [met.2.2.1 (f x) q] at ht'
  exact ⟨x, by linarith, by linarith⟩
