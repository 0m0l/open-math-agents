import OMAStatements.S_mo_368187
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex

open OMA.S_mo_368187 in
lemma oma_unfold_oscillation_eq {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) :
    OMA.S_mo_368187.oscillation f x = (2 * sInf {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z r}) :=
  rfl

section
open OMA.S_mo_368187 Filter
theorem cluster_error_bound {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hg : Continuous g) {R : ℝ} (h : ∀ x, ‖f x - g x‖ ≤ R) (x : X) : limitPoints f x ⊆ Metric.closedBall (g x) R := by
  intro z hz
  change dist z (g x) ≤ R
  by_contra! hn
  let e := (dist z (g x) - R)/2
  have he : 0 < e := by dsimp [e]; linarith
  have hev := (Metric.continuousAt_iff.mp (show ContinuousAt (fun z : ℂ => z) (g x) from continuousAt_id))
  have hm : Metric.closedBall (g x) (R + e) ∈ Filter.map f (nhds x) := by
    change ∀ᶠ y in nhds x, f y ∈ _
    filter_upwards [hg.continuousAt (Metric.ball_mem_nhds (g x) he)] with y hy
    change dist (f y) (g x) ≤ _
    have h1 := dist_triangle (f y) (g y) (g x)
    have h2 := h y
    rw [← dist_eq_norm] at h2
    change dist (g y) (g x) < e at hy
    linarith
  have hh := (clusterPt_iff_forall_mem_closure.mp hz) _ hm
  rw [Metric.isClosed_closedBall.closure_eq] at hh
  change dist z (g x) ≤ R + e at hh
  dsimp [e] at hh
  linarith
end

open OMA.S_mo_368187

lemma mb_self {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) : f x ∈ limitPoints f x := by
  change (nhds (f x) ⊓ Filter.map f (nhds x)).NeBot
  have H : pure (f x) ≤ Filter.map f (nhds x) := by simpa using Filter.map_mono (m := f) (pure_le_nhds x)
  exact Filter.NeBot.mono (inferInstance : (pure (f x) : Filter ℂ).NeBot) (le_inf (pure_le_nhds _) H)

lemma mb_closed {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set ℂ} (hs : IsClosed s) (hf : Set.range f ⊆ s) (x : X) : limitPoints f x ⊆ s := by
  intro z hz
  letI : (nhds z ⊓ Filter.map f (nhds x)).NeBot := hz
  apply hs.mem_of_tendsto (f := id) (b := nhds z ⊓ Filter.map f (nhds x)) (Filter.tendsto_id.mono_left inf_le_left)
  apply Filter.Eventually.filter_mono inf_le_right
  change ∀ᶠ y in nhds x, f y ∈ s
  exact Filter.Eventually.of_forall fun y => hf ⟨y,rfl⟩

open OMA.S_mo_368187 Filter Set

lemma mb_local {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) {U : Set ℂ} (hU : IsOpen U) {x : X} (hx : limitPoints f x ⊆ U) : ∀ᶠ y in nhds x, f y ∈ U := by
  let l := map f (nhds x)
  change ∀ᶠ z in l, z ∈ U
  by_contra hn
  haveI : (l ⊓ principal Uᶜ).NeBot := frequently_iff_neBot.mp (by simpa [Filter.Frequently] using hn)
  obtain ⟨r,hr⟩ := hb.subset_closedBall 0
  have hm : Metric.closedBall (0:ℂ) r ∈ l := Filter.Eventually.of_forall (p := fun y => f y ∈ Metric.closedBall 0 r) fun y => hr ⟨y,rfl⟩
  have hc := (isCompact_closedBall (0:ℂ) r).inter_right hU.isClosed_compl
  obtain ⟨z,hz,hc'⟩ := hc.exists_clusterPt (f := l ⊓ principal Uᶜ) (by rw [le_principal_iff]; exact inter_mem (mem_inf_of_left hm) (mem_inf_of_right (by simp)))
  exact hz.2 (hx (hc'.mono inf_le_left))

section
open OMA.S_mo_368187 Filter
universe u
theorem equality_of_point_bound {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hg : Continuous g) (h : ∀ x, ‖f x - g x‖ ≤ (1 / 2 : ℝ) * ⨆ y, oscillation f y) : (⨆ x, ‖f x - g x‖) = (1 / 2 : ℝ) * ⨆ y, oscillation f y := by
  cases isEmpty_or_nonempty X with
  | inl he => simp [iSup_of_empty', Real.sSup_empty]
  | inr hn =>
    let E := ⨆ x, ‖f x - g x‖
    have hb : BddAbove (Set.range fun x => ‖f x - g x‖) := ⟨_, by rintro _ ⟨x, rfl⟩; exact h x⟩
    have hE (x : X) : ‖f x - g x‖ ≤ E := le_ciSup hb x
    have hp : 0 ≤ E := (norm_nonneg _).trans (hE hn.some)
    apply le_antisymm (ciSup_le h)
    have hO : (⨆ x, oscillation f x) ≤ 2*E := by
      apply ciSup_le
      intro x
      unfold oscillation
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply csInf_le
      · exact ⟨0,fun _ hr => hr.1⟩
      · exact ⟨hp,g x,cluster_error_bound hg hE x⟩
    change _ ≤ E
    linarith
end

open OMA.S_mo_368187 Set

lemma oscillation_nonneg {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) : 0 ≤ oscillation f x := by
  rw [oma_unfold_oscillation_eq]
  have hi : 0 ≤ sInf {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z r} := by
    apply Real.sInf_nonneg
    intro r hr
    exact hr.1
  positivity

open OMA.S_mo_368187 Set

lemma oscillation_radius_nonempty {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) (x : X) : ({r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z r}).Nonempty := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, 0, ?_⟩
  intro z hz
  exact le_trans (Metric.mem_closedBall.mp (mb_closed Metric.isClosed_closedBall hr x hz)) (le_max_left _ _)

open OMA.S_mo_368187 Set

lemma oscillation_le_two_radius {X : Type*} [TopologicalSpace X] {f : X → ℂ} (x : X) {r : ℝ} (hr : 0 ≤ r) (hc : ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z r) : oscillation f x ≤ 2 * r := by
  rw [oma_unfold_oscillation_eq]
  have hm : r ∈ {q : ℝ | 0 ≤ q ∧ ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z q} := ⟨hr, hc⟩
  exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ h => h.1⟩ hm) (by norm_num)

lemma mb_bddosc {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) : BddAbove (range (oscillation f)) := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  refine ⟨2 * max r 0, ?_⟩
  rintro _ ⟨x,rfl⟩
  apply oscillation_le_two_radius x (le_max_right _ _)
  exact ⟨0,fun z hz => le_trans (Metric.mem_closedBall.mp (mb_closed Metric.isClosed_closedBall hr x hz)) (le_max_left _ _)⟩

lemma mb_interpolate_sq (p a b : ℂ) (t : ℝ) : dist p (a + t • (b-a)) ^ 2 = (1-t) * dist p a ^ 2 + t * dist p b ^ 2 - t*(1-t)*dist a b ^ 2 := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma mb_move (a b : ℂ) {A B d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hAB : A^2 - B^2 ≤ d^2) : ∃ c : ℂ, dist a c ≤ d ∧ ∀ p : ℂ, dist p a ≤ A → dist p b ≤ B → dist p c ≤ B := by
  by_cases h : dist a b ≤ d
  · exact ⟨b,h,fun _ _ h => h⟩
  have hD : 0 < dist a b := lt_trans hd (lt_of_not_ge h)
  let t := d / dist a b
  have ht : 0 ≤ t := div_nonneg hd.le hD.le
  have ht' : t ≤ 1 := (div_le_one hD).mpr (le_of_lt (lt_of_not_ge h))
  have htd : t * dist a b = d := div_mul_cancel₀ d hD.ne'
  refine ⟨a + t • (b-a), ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm]; simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, ← dist_eq_norm, dist_comm b a]; exact htd.le
  · intro p ha hb
    rw [← sq_le_sq₀ dist_nonneg hB, mb_interpolate_sq]
    have h1 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg hA).mpr ha) (sub_nonneg.mpr ht')
    have h2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg hB).mpr hb) ht
    have h3 : d^2 ≤ t * dist a b ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hd.le, congr_arg (· * dist a b) htd]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ t * dist a b ^ 2 - (A^2-B^2) by linarith)]

open OMA.S_mo_368187 Set Filter

lemma mb_refine_local {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hb : Bornology.IsBounded (range f)) (hg : Continuous g) {A B d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hAB : A^2 - B^2 ≤ d^2) (hgA : ∀ y, ‖f y-g y‖ ≤ A) (hRB : (1/2:ℝ)*(⨆ y, oscillation f y) < B) (x : X) : ∃ c : ℂ, dist (g x) c ≤ d ∧ limitPoints f x ⊆ Metric.closedBall c B := by
  have h := le_ciSup (mb_bddosc hb) x
  rw [oma_unfold_oscillation_eq] at h
  obtain ⟨r,⟨_,b,hb'⟩,hr⟩ := exists_lt_of_csInf_lt (oscillation_radius_nonempty hb x) (b := B) (by linarith)
  obtain ⟨c,hc,h⟩ := mb_move (g x) b hA hB hd hAB
  exact ⟨c,hc, fun z hz => h z (cluster_error_bound hg hgA x hz) (le_trans (Metric.mem_closedBall.mp (hb' hz)) hr.le)⟩

lemma mb_refine_eventual {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hb : Bornology.IsBounded (range f)) (hg : Continuous g) {x : X} {c : ℂ} {B d e : ℝ} (he : 0 < e) (hd : dist (g x) c ≤ d) (hB : limitPoints f x ⊆ Metric.closedBall c B) : ∀ᶠ y in nhds x, dist (g y) c < d+e ∧ dist (f y) c < B+e := by
  have h1 : ∀ᶠ y in nhds x, g y ∈ Metric.ball c (d+e) := hg.continuousAt (Metric.isOpen_ball.mem_nhds (lt_of_le_of_lt hd (lt_add_of_pos_right _ he)))
  exact h1.and (mb_local hb Metric.isOpen_ball (fun z hz => lt_of_le_of_lt (Metric.mem_closedBall.mp (hB hz)) (lt_add_of_pos_right _ he)))

open OMA.S_mo_368187 Set

lemma mb_oscillation_sup_nonneg {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) : 0 ≤ (⨆ x : X, oscillation f x) := by
  by_cases hX : Nonempty X
  · letI := hX
    obtain ⟨x⟩ := hX
    exact le_trans (oscillation_nonneg f x) (le_ciSup (mb_bddosc hb) x)
  · simp [not_nonempty_iff.mp hX]

lemma mb_half_sup_nonneg {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) : 0 ≤ (1/2 : ℝ) * (⨆ x : X, oscillation f x) := by
  exact mul_nonneg (by norm_num) (mb_oscillation_sup_nonneg hb)

open OMA.S_mo_368187 Set Filter

lemma mb_refine_data {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hb : Bornology.IsBounded (range f)) (hg : Continuous g) {A B d e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (he : 0 < e) (hAB : A^2 - B^2 ≤ d^2) (hgA : ∀ y, ‖f y-g y‖ ≤ A) (hRB : (1/2:ℝ)*(⨆ y, oscillation f y) < B) : ∃ K : Set ℂ, IsCompact K ∧ ∀ x, ∃ c ∈ K, ∀ᶠ y in nhds x, Metric.ball c e ⊆ Metric.closedBall (f y) (B+2*e) ∩ Metric.closedBall (g y) (d+2*e) := by
  obtain ⟨M,hM⟩ := hb.subset_closedBall 0
  refine ⟨_, isCompact_closedBall (0:ℂ) (M+B), ?_⟩
  intro x
  obtain ⟨c,hc,hc'⟩ := mb_refine_local hb hg hA hB hd hAB hgA hRB x
  refine ⟨c, ?_, ?_⟩
  · calc dist c 0 ≤ dist c (f x) + dist (f x) 0 := dist_triangle _ _ _
         _ ≤ B+M := add_le_add (by rw [dist_comm]; exact hc' (mb_self f x)) (hM ⟨x,rfl⟩)
         _ = M+B := add_comm _ _
  · filter_upwards [mb_refine_eventual hb hg he hc hc'] with y hy
    intro w hw
    have hw' : dist w c < e := hw
    constructor
    · change dist w (f y) ≤ _
      linarith [dist_triangle w c (f y), dist_comm c (f y), hy.2]
    · change dist w (g y) ≤ _
      linarith [dist_triangle w c (g y), dist_comm c (g y), hy.1]

open OMA.S_mo_368187 Set Filter

lemma mb_step_data {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hb : Bornology.IsBounded (range f)) (hg : Continuous g) {R L t : ℝ} (hR : R = (1/2:ℝ)*(⨆ y, oscillation f y)) (hL : 0 < L) (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ y, ‖f y-g y‖ ≤ R+L*t^2) : ∃ K : Set ℂ, IsCompact K ∧ ∃ e > 0, ∀ x, ∃ c ∈ K, ∀ᶠ y in nhds x, Metric.ball c e ⊆ Metric.closedBall (f y) (R+L*(t/2)^2) ∩ Metric.closedBall (g y) ((R+2*L+1)*t) := by
  have hr : 0 ≤ R := hR ▸ mb_half_sup_nonneg hb
  let B := R+L*t^2/8
  let d := (R+L+1)*t
  let e := L*t^2/16
  have hsq : (R+L*t^2)^2-B^2 ≤ d^2 := by
    dsimp [B,d]
    have H1 : 0 ≤ (1-t^2)*(L*t)^2 := mul_nonneg (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]) (sq_nonneg _)
    have H2 := mul_nonneg (sq_nonneg (R-L)) (sq_nonneg t)
    have H3 := mul_nonneg (mul_nonneg hr hL.le) (sq_nonneg t)
    nlinarith [mul_nonneg (sq_nonneg t) hr, mul_nonneg (sq_nonneg t) hL.le, sq_nonneg (L*t^2), mul_nonneg H3 (sq_nonneg t)]
  have hB : R < B := by dsimp [B]; linarith [mul_pos hL (sq_pos_of_pos ht)]
  obtain ⟨K,hK,H⟩ := mb_refine_data hb hg (A := R+L*t^2) (B := B) (d := d) (e := e) (by positivity) (by linarith) (by dsimp [d]; positivity) (by dsimp [e]; positivity) hsq h (hR ▸ hB)
  refine ⟨K,hK,e,by dsimp [e]; positivity,?_⟩
  intro x
  obtain ⟨c,hc,HH⟩ := H x
  refine ⟨c,hc,?_⟩
  filter_upwards [HH] with y hy
  intro z hz
  obtain ⟨h1,h2⟩ := hy hz
  constructor
  · change dist z (f y) ≤ _ at h1 ⊢
    dsimp [B,e] at h1
    linarith
  · change dist z (g y) ≤ _ at h2 ⊢
    dsimp [d,e] at h2
    nlinarith [mul_nonneg (mul_nonneg hL.le ht.le) (sub_nonneg.mpr ht')]

open Filter

lemma mb_geo_tail {X : Type*} (g : ℕ → X → ℂ) {C : ℝ} (step : ∀ n x, dist (g n x) (g (n+1) x) ≤ C*(1/2:ℝ)^n) {m n : ℕ} (hm : m ≤ n) (x : X) : dist (g m x) (g n x) ≤ 2*C*((1/2:ℝ)^m-(1/2:ℝ)^n) := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := dist_triangle (g m x) (g n x) (g (n+1) x)
    rw [pow_succ]; linarith [step n x]

open Filter

lemma mb_geo_limit {X : Type*} [TopologicalSpace X] (g : ℕ → X → ℂ) (hg : ∀ n, Continuous (g n)) {C : ℝ} (hC : 0 ≤ C) (step : ∀ n x, dist (g n x) (g (n+1) x) ≤ C*(1/2:ℝ)^n) : ∃ k : X → ℂ, Continuous k ∧ ∀ x, Tendsto (fun n => g n x) atTop (nhds (k x)) := by
  have tail : ∀ m n, m ≤ n → ∀ x, dist (g m x) (g n x) ≤ 2*C*(1/2:ℝ)^m := by
    intro m n h x
    linarith [mb_geo_tail g step h x, mul_nonneg hC (show 0 ≤ (1/2:ℝ)^n by positivity)]
  have hlim : Tendsto (fun n : ℕ => 2*C*(1/2:ℝ)^n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 2*C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  have hx (x : X) : CauchySeq (fun n => g n x) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
    exact ⟨N,fun n hn => by rw [dist_comm]; exact lt_of_le_of_lt (tail N n hn x) (hN N le_rfl)⟩
  choose k hk using fun x => cauchySeq_tendsto_of_complete (hx x)
  refine ⟨k, ?_,hk⟩
  have hu : TendstoUniformly g k atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with n hn x
    have hkn : dist (g n x) (k x) ≤ 2*C*(1/2:ℝ)^n := le_of_tendsto (tendsto_const_nhds.dist (hk x)) (eventually_atTop.mpr ⟨n, fun m hm => tail n m hm x⟩)
    rw [dist_comm]; exact lt_of_le_of_lt hkn hn
  exact hu.continuous (Eventually.of_forall hg).frequently

open OMA.S_mo_368187 Set

section
open OMA.S_mo_368187 Filter
universe u
end

section
open OMA.S_mo_368187 Filter
universe u
open Set in
theorem finite_cover_weights {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [Fintype ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) : ∃ w : ι → X → ℝ, (∀ i, Continuous (w i)) ∧ (∀ i x, 0 ≤ w i x) ∧ (∀ i x, x ∉ U i → w i x = 0) ∧ ∀ x, 0 < ∑ i, w i x := by
  classical
  obtain ⟨C,hb,ha,hd⟩ := exists_subset_iUnion_closed_subset (s := (univ : Set X)) isClosed_univ ho (fun _ _ => Set.toFinite _) (by simpa [Set.subset_def] using hc)
  choose w hw using fun i => exists_continuous_zero_one_of_isClosed (ho i).isClosed_compl (ha i) (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁ (hd i h₂)))
  refine ⟨fun i => w i,fun i => (w i).continuous,fun i x => ((hw i).2.2 x).1,fun i x hx => (hw i).1 hx,?_⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hb (mem_univ x))
  apply Finset.sum_pos' (fun j _ => ((hw j).2.2 x).1)
  exact ⟨i,Finset.mem_univ _,by rw [(hw i).2.1 hi]; norm_num⟩
end

section
open OMA.S_mo_368187 Filter
universe u
theorem finite_cover_normalized {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [Fintype ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) : ∃ w : ι → X → ℝ, (∀ i, Continuous (w i)) ∧ (∀ i x, 0 ≤ w i x) ∧ (∀ i x, x ∉ U i → w i x = 0) ∧ ∀ x, ∑ i, w i x = 1 := by
  classical
  obtain ⟨w,hw,hn,hz,hs⟩ := finite_cover_weights U ho hc
  refine ⟨fun i x => w i x / ∑ j, w j x,fun i => (hw i).div (continuous_finsetSum _ (fun j _ => hw j)) (fun x => (hs x).ne'),fun i x => div_nonneg (hn i x) (hs x).le, ?_, ?_⟩
  · intro i x hx; simp [hz i x hx]
  · intro x; simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hs x).ne'
end

section
open OMA.S_mo_368187 Filter
universe u
theorem blend_convex {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [Fintype ι] (S : X → Set ℂ) (hs : ∀ x, Convex ℝ (S x)) (c : ι → ℂ) (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) (hm : ∀ i x, x ∈ U i → c i ∈ S x) : ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x ∈ S x := by
  classical
  obtain ⟨w,hw,hn,hz,h1⟩ := finite_cover_normalized U ho hc
  refine ⟨fun x => ∑ i, w i x • c i, continuous_finsetSum _ (fun i _ => (hw i).smul continuous_const), ?_⟩
  intro x
  let T := Finset.univ.filter fun i => x ∈ U i
  have heq {E : Type} [AddCommMonoid E] (v : ι → E) (hv : ∀ i, x ∉ U i → v i = 0) : ∑ i ∈ T, v i = ∑ i, v i := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hn'; apply hv; simpa [T] using hn'
  change (∑ i, w i x • c i) ∈ S x
  rw [← heq (fun i => w i x • c i) (by intro i hi; simp [hz i x hi])]
  apply (hs x).sum_mem
  · intro i _; exact hn i x
  · rw [heq _ (fun i => hz i x), h1]
  · intro i hi; exact hm i x (Finset.mem_filter.mp hi).2
end

section
open OMA.S_mo_368187 Filter
universe u
open Set in
theorem blend_compact_local {X : Type*} [TopologicalSpace X] [NormalSpace X] (S : X → Set ℂ) (hs : ∀ x, Convex ℝ (S x)) {K : Set ℂ} (hK : IsCompact K) {e : ℝ} (he : 0 < e) (h : ∀ x, ∃ c ∈ K, ∀ᶠ y in nhds x, Metric.ball c e ⊆ S y) : ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x ∈ S x := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun c : ℂ => Metric.ball c e) (fun _ => Metric.isOpen_ball) (by intro c hc; exact mem_iUnion.mpr ⟨c, Metric.mem_ball_self he⟩)
  let U (i : ↥t) := interior {x | (i : ℂ) ∈ S x}
  apply blend_convex S hs Subtype.val U (fun _ => isOpen_interior)
  · intro x
    obtain ⟨c,hc,hx⟩ := h x
    obtain ⟨i,hi,hb⟩ := mem_iUnion₂.mp (ht hc)
    refine ⟨⟨i,hi⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hx] with y hy
    exact hy (by rwa [Metric.mem_ball, dist_comm] at hb)
  · intro i x hx; exact (interior_subset (s := {y | (i : ℂ) ∈ S y}) hx)
end

section
open OMA.S_mo_368187 Filter
universe u
end

open OMA.S_mo_368187 Set in
lemma mb_step {X : Type*} [TopologicalSpace X] [NormalSpace X] {f g : X → ℂ} (hb : Bornology.IsBounded (range f)) (hg : Continuous g) {R L t : ℝ} (hR : R = (1/2:ℝ)*(⨆ y, oscillation f y)) (hL : 0 < L) (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ y, ‖f y-g y‖ ≤ R+L*t^2) : ∃ g' : X → ℂ, Continuous g' ∧ (∀ y, ‖f y-g' y‖ ≤ R+L*(t/2)^2) ∧ ∀ y, dist (g y) (g' y) ≤ (R+2*L+1)*t := by
  obtain ⟨K,hK,e,he,H⟩ := mb_step_data hb hg hR hL ht ht' h
  obtain ⟨g',hg',H'⟩ := blend_compact_local _ (fun y => (convex_closedBall (f y) _).inter (convex_closedBall (g y) _)) hK he H
  refine ⟨g', hg', fun y => ?_, fun y => ?_⟩
  · simpa [← dist_eq_norm, dist_comm] using (Metric.mem_closedBall.mp (H' y).1)
  · simpa only [dist_comm] using Metric.mem_closedBall.mp (H' y).2

section
open OMA.S_mo_368187
open OMA.S_mo_368187 Filter Set
open OMA.S_mo_368187 Set
open OMA.S_mo_368187 Set Filter
open Filter
open Filter in
lemma mb_limit_bound {X : Type*} [TopologicalSpace X] {f : X → ℂ} {R L C : ℝ}
    (g : ℕ → X → ℂ) (hg : ∀ n, Continuous (g n)) (hC : 0 ≤ C)
    (hs : ∀ n x, dist (g n x) (g (n+1) x) ≤ C*(1/2:ℝ)^n)
    (hf : ∀ n x, ‖f x-g n x‖ ≤ R+L*((1/2:ℝ)^n)^2) :
    ∃ k : X → ℂ, Continuous k ∧ ∀ x, ‖f x-k x‖ ≤ R := by
  obtain ⟨k,hk,ht⟩ := mb_geo_limit g hg hC hs
  refine ⟨k,hk,fun x => ?_⟩
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hu : Tendsto (fun n : ℕ => R+L*((1/2:ℝ)^n)^2) atTop (nhds R) := by
    simpa using (tendsto_const_nhds (x := R)).add ((tendsto_const_nhds (x := L)).mul (hp.pow 2))
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := f x)).sub (ht x)).norm hu (fun n => hf n x)
end

open Set OMA.S_mo_368187 in
lemma mb_seed {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hb : Bornology.IsBounded (range f)) {R : ℝ} (hR : 0 ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ x, ‖f x - (0 : ℂ)‖ ≤ R + L * ((1/2:ℝ)^ (0:ℕ))^2 := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0:ℂ)
  refine ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  have H := Metric.mem_closedBall.mp (hr (mem_range_self x))
  simpa only [pow_zero, one_pow, mul_one, ← dist_eq_norm] using (show dist (f x) 0 ≤ R + max 1 r by linarith [le_max_right 1 r])

lemma mb_seed_zero_continuous {X : Type*} [TopologicalSpace X] : Continuous (fun _ : X => (0 : ℂ)) := by
  fun_prop

open OMA.S_mo_368187 in
theorem OMA.solution : type_of% @OMA.S_mo_368187.main := by
  classical
  intro X _ _ f hb
  let R := (1/2:ℝ)*(⨆ x, oscillation f x)
  have hr : 0 ≤ R := mb_half_sup_nonneg hb
  obtain ⟨L,hL,h0⟩ := mb_seed hb hr
  let A (n : ℕ) := {g : X → ℂ // Continuous g ∧ ∀ x, ‖f x-g x‖ ≤ R+L*((1/2:ℝ)^n)^2}
  have next (n : ℕ) (a : A n) : ∃ b : A (n+1), ∀ x, dist (a.val x) (b.val x) ≤ (R+2*L+1)*(1/2:ℝ)^n := by
    obtain ⟨k,hk,her,hd⟩ := mb_step hb a.2.1 (R := R) rfl hL (t := (1/2:ℝ)^n) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) a.2.2
    exact ⟨⟨k,hk,by simpa only [pow_succ, div_eq_mul_inv, one_mul] using her⟩, hd⟩
  let seq : (n : ℕ) → A n := Nat.rec ⟨fun _ => 0, mb_seed_zero_continuous, h0⟩ (fun n a => (next n a).choose)
  have hs (n : ℕ) := (next n (seq n)).choose_spec
  obtain ⟨k,hk,hf⟩ := mb_limit_bound (fun n => (seq n).val) (fun n => (seq n).2.1) (show 0 ≤ R+2*L+1 by linarith) (show ∀ n x, dist ((seq n).val x) ((seq (n+1)).val x) ≤ (R+2*L+1)*(1/2:ℝ)^n from hs) (fun n => (seq n).2.2)
  exact ⟨k,hk,equality_of_point_bound hk hf⟩
