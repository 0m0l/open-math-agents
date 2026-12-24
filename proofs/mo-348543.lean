import OMAStatements.S_mo_348543
import Mathlib

open OMA.S_mo_348543 BoundedContinuousFunction Filter Set
open scoped Topology

namespace OMA.P_mo_348543

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma shift_apply (T : LinearOp X) (l : ℂ) (x : T.dom) :
    shiftOp T l x = T.toFun x - l • (x : X) := rfl

lemma shift_zero (T : LinearOp X) : shiftOp T 0 = T.toFun := by
  ext x
  simp [shift_apply]

lemma onto_dense (T : LinearOp X) (l : ℂ) (h : InResolventSet T l) :
    InDResolventSet T l :=
  ⟨h.1, h.2.1.denseRange, h.2.2⟩

lemma onto_closed (T : LinearOp X) (h : ∃ l, InResolventSet T l) : IsClosedOp T := by
  obtain ⟨l, hi, hs, C, _, hb⟩ := h
  let e := LinearEquiv.ofBijective (shiftOp T l) ⟨hi, hs⟩
  have he (y : X) : shiftOp T l (e.symm y) = y := e.apply_symm_apply y
  let f := e.symm.toLinearMap.mkContinuous C (fun y => by
    change ‖((e.symm y : T.dom) : X)‖ ≤ C * ‖y‖
    simpa only [he] using hb (e.symm y))
  have hf : Continuous (fun p : X × X => (f (p.2 - l • p.1) : X)) :=
    continuous_subtype_val.comp (f.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
  change IsClosed (opGraph T)
  convert isClosed_eq hf continuous_fst using 1
  ext p
  change (∃ hm : p.1 ∈ T.dom, T.toFun ⟨p.1, hm⟩ = p.2) ↔
    (e.symm (p.2 - l • p.1) : X) = p.1
  constructor
  · rintro ⟨hm, hh⟩
    have hh' : shiftOp T l (⟨p.1, hm⟩ : T.dom) = p.2 - l • p.1 := by rw [shift_apply, hh]
    exact congrArg Subtype.val (hi ((he _).trans hh'.symm))
  · intro hp
    have hh := he (p.2 - l • p.1)
    rw [shift_apply, hp, sub_left_inj] at hh
    have hm : p.1 ∈ T.dom := hp ▸ (e.symm (p.2 - l • p.1)).2
    refine ⟨hm, ?_⟩
    rw [← (Subtype.ext hp : e.symm (p.2 - l • p.1) = ⟨p.1, hm⟩)]
    exact hh

lemma closed_eq [CompleteSpace X] (T : LinearOp X) (hc : IsClosedOp T) (l : ℂ) :
    InResolventSet T l ↔ InDResolventSet T l := by
  refine ⟨onto_dense T l, ?_⟩
  rintro ⟨hi, hd, C, hC, hb⟩
  refine ⟨hi, ?_, C, hC, hb⟩
  intro y
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp (hd y)
  choose x hx using hv
  have hy : Tendsto (fun n => shiftOp T l (x n)) atTop (𝓝 y) := by simpa only [hx] using hvl
  have hdist (m n : ℕ) : dist (x m : X) (x n : X) ≤ C * dist (shiftOp T l (x m)) (shiftOp T l (x n)) := by
    simpa only [dist_eq_norm, Submodule.coe_sub, map_sub] using hb (x m - x n)
  have hcx : CauchySeq (fun n => (x n : X)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => (hdist m n).trans_lt ?_⟩
    have hmn := hN m hm n hn
    have hh : dist (shiftOp T l (x m)) (shiftOp T l (x n)) * (C + 1) < ε :=
      (lt_div_iff₀ (by positivity)).mp hmn
    nlinarith [dist_nonneg (x := shiftOp T l (x m)) (y := shiftOp T l (x n))]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcx
  have ht : Tendsto (fun n => T.toFun (x n)) atTop (𝓝 (y + l • z)) := by
    have hl : Tendsto (fun n => l • (x n : X)) atTop (𝓝 (l • z)) :=
      tendsto_const_nhds.smul hz
    have he : (fun n => shiftOp T l (x n) + l • (x n : X)) = fun n => T.toFun (x n) := by
      funext n
      rw [shift_apply, sub_add_cancel]
    simpa only [he] using hy.add hl
  obtain ⟨hm, he⟩ := hc.isSeqClosed (fun n => ⟨(x n).2, rfl⟩) (hz.prodMk_nhds ht)
  exact ⟨⟨z, hm⟩, by rw [shift_apply, he]; exact add_sub_cancel_right _ _⟩

lemma full_closed (T : LinearOp X) (ht : T.dom = ⊤)
    (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) : IsClosedOp T := by
  obtain ⟨M, _, hM⟩ := h
  let f := T.toFun.mkContinuous M hM
  have hc : Continuous (fun x : X => f ⟨x, ht.symm ▸ Submodule.mem_top⟩) :=
    f.continuous.comp (continuous_id.subtype_mk _)
  change IsClosed (opGraph T)
  have he : opGraph T = {p | f ⟨p.1, ht.symm ▸ Submodule.mem_top⟩ = p.2} := by
    ext p
    exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨ht.symm ▸ Submodule.mem_top, hp⟩⟩
  rw [he]
  exact isClosed_eq (hc.comp continuous_fst) continuous_snd

abbrev B := ℕ →ᵇ ℂ

lemma c0_complete : CompleteSpace c0Space := by
  apply IsComplete.completeSpace_coe
  apply IsClosed.isComplete
  apply IsSeqClosed.isClosed
  intro u f hu hf
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu k : Tendsto (u k : B) atTop (𝓝 0)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => (dist_triangle (f n) (u k n) 0).trans_lt ?_⟩
  have hdist : dist (f n) (u k n) < ε / 2 := by
    rw [dist_comm]
    exact (dist_coe_le_dist n).trans_lt (hk k le_rfl)
  exact (add_lt_add hdist (hN n hn)).trans_eq (add_halves ε)

set_option maxHeartbeats 1200000 in
noncomputable def cut (f : c0Space) (N : ℕ) : c00Submodule :=
  ⟨⟨mkOfBound ⟨fun n => if n < N then (f : B) n else 0, continuous_of_discreteTopology⟩
      (2 * ‖f‖) (fun m n => by
        apply (dist_le_norm_add_norm _ _).trans
        change ‖(if m < N then (f : B) m else 0)‖ + ‖(if n < N then (f : B) n else 0)‖ ≤ _
        have hb (j : ℕ) : ‖(if j < N then (f : B) j else 0)‖ ≤ ‖f‖ := by
          split_ifs
          · exact norm_coe_le_norm (f : B) j
          · rw [norm_zero]; exact norm_nonneg f
        linarith [hb m, hb n]),
    tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => if_neg (not_lt.mpr hn))⟩,
    ⟨N, fun n hn => if_neg (not_lt.mpr hn)⟩⟩

set_option maxHeartbeats 1200000 in
lemma cut_dense : Dense (c00Submodule : Set c0Space) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.2 (ε / 2) (by positivity)
  refine ⟨(cut f N).1, (?_ : dist (cut f N).1 f < ε), (cut f N).2⟩
  apply lt_of_le_of_lt _ (by linarith : ε / 2 < ε)
  apply (dist_le (by positivity) (f := ((cut f N).1 : B)) (g := (f : B))).mpr
  intro n
  change dist (if n < N then (f : B) n else 0) ((f : B) n) ≤ ε / 2
  split_ifs with h
  · rw [dist_self]; positivity
  · rw [dist_comm]
    exact (hN n (le_of_not_gt h)).le

lemma vec_eval (n : ℕ) : (ex2Vec : B) n = (1 / 2 : ℂ) ^ n := by
  change Complex.ofReal ((1 / 2 : ℝ) ^ n) = _
  norm_num

lemma vec_not_mem : ex2Vec ∉ c00Submodule := by
  rintro ⟨N, hN⟩
  have hh := hN N le_rfl
  rw [vec_eval] at hh
  exact (pow_ne_zero _ (by norm_num)) hh

lemma ex1_dense : InDResolventSet ex1Op 0 := by
  rw [InDResolventSet, shift_zero]
  refine ⟨Subtype.val_injective, ?_, 1, zero_le_one, fun x => ?_⟩
  swap
  · change ‖(x : c0Space)‖ ≤ 1 * ‖(x : c0Space)‖
    rw [one_mul]
  exact cut_dense.mono (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

lemma ex1_not_closed : ¬ IsClosedOp ex1Op := by
  intro hc
  have hm := closure_mono (t := opGraph ex1Op) (s := (fun x : c0Space => (x, x)) '' (c00Submodule : Set c0Space))
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩)
  have hdiag : Continuous (fun x : c0Space => (x, x)) := continuous_id.prodMk continuous_id
  have hh := mem_closure_image hdiag.continuousAt (cut_dense ex2Vec)
  rw [hc.closure_eq] at hm
  exact vec_not_mem ((hm hh).choose)

lemma eval_cont : Continuous (fun f : c0Space => (f : B) 0) :=
  (BoundedContinuousFunction.evalCLM ℂ (β := ℂ) (0 : ℕ)).continuous.comp continuous_subtype_val

lemma R_eval (f : c0Space) (n : ℕ) : (ex2R f : B) n = (f : B) n - (f : B) 0 * (ex2Vec : B) n := rfl

lemma ex2_props : InDResolventSet ex2Op 0 ∧ ¬ IsClosableOp ex2Op := by
  have hchoose (x : ex2Op.dom) : ex2Op.toFun x ∈ c00Submodule ∧ ex2R (ex2Op.toFun x) = (x : c0Space) :=
    Classical.choose_spec x.2
  have hker (g : c0Space) (hg : g ∈ c00Submodule) (he : ex2R g = 0) : g = 0 := by
    obtain ⟨N, hN⟩ := hg
    have hv n := congrArg (fun f : c0Space => (f : B) n) he
    simp only [R_eval] at hv
    change ∀ n, (g : B) n - (g : B) 0 * (ex2Vec : B) n = 0 at hv
    have h0 := hv N
    rw [hN N le_rfl, vec_eval, zero_sub, neg_eq_zero] at h0
    have hz := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (by norm_num))
    exact Subtype.ext (BoundedContinuousFunction.ext fun n => by simpa [hz] using hv n)
  have hinv (g : c0Space) (hg : g ∈ c00Submodule) :
      ex2Op.toFun ⟨ex2R g, ⟨g, hg, rfl⟩⟩ = g := by
    let x : ex2Op.dom := ⟨ex2R g, ⟨g, hg, rfl⟩⟩
    exact sub_eq_zero.mp (hker _ (c00Submodule.sub_mem (hchoose x).1 hg)
      (by rw [map_sub, (hchoose x).2]; exact sub_self _))
  have hR : Continuous (fun g : c0Space => ex2R g) :=
    continuous_id.sub (eval_cont.smul continuous_const)
  constructor
  · rw [InDResolventSet, shift_zero]
    refine ⟨fun x y h => Subtype.ext (by rw [← (hchoose x).2, ← (hchoose y).2, h]),
      cut_dense.mono (fun g hg => ⟨_, hinv g hg⟩), 1 + ‖ex2Vec‖, by positivity, ?_⟩
    intro x
    rw [← (hchoose x).2]
    let g := ex2Op.toFun x
    change ‖g - (g : B) 0 • ex2Vec‖ ≤ _
    calc
      _ ≤ ‖g‖ + ‖(g : B) 0 • ex2Vec‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ * ‖ex2Vec‖ := by rw [norm_smul]; gcongr; exact norm_coe_le_norm _ _
      _ = _ := by change _ = (1 + ‖ex2Vec‖) * ‖g‖; ring
  · intro hc
    have hz : ex2R ex2Vec = 0 := by
      change ex2Vec - (ex2Vec : B) 0 • ex2Vec = 0
      rw [vec_eval, pow_zero, one_smul, sub_self]
    have hprod : Continuous (fun g : c0Space => (ex2R g, g)) := hR.prodMk continuous_id
    have hh : (ex2R ex2Vec, ex2Vec) ∈ closure ((fun g : c0Space => (ex2R g, g)) '' (c00Submodule : Set c0Space)) :=
      mem_closure_image hprod.continuousAt (cut_dense ex2Vec)
    rw [hz] at hh
    exact vec_not_mem (hc _ (closure_mono
      (show (fun g : c0Space => (ex2R g, g)) '' (c00Submodule : Set c0Space) ⊆ opGraph ex2Op by
        rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hinv g hg⟩) hh) ▸ c00Submodule.zero_mem)

lemma ex2_not_closed (h : ¬ IsClosableOp ex2Op) : ¬ IsClosedOp ex2Op := by
  intro hc
  apply h
  intro y hy
  rw [hc.closure_eq] at hy
  obtain ⟨hm, he⟩ := hy
  exact he.symm.trans (ex2Op.toFun.map_zero)

abbrev D := ↥c00Submodule
noncomputable abbrev atD (g : D) (n : ℕ) : ℂ := (g.1 : B) n

abbrev NormedLinear (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →ₗ[ℂ] V

noncomputable def A : NormedLinear D where
  toFun g := ex3Op.toFun ⟨g, Submodule.mem_top⟩
  map_add' g h := ex3Op.toFun.map_add ⟨g, Submodule.mem_top⟩ ⟨h, Submodule.mem_top⟩
  map_smul' c g := ex3Op.toFun.map_smul c ⟨g, Submodule.mem_top⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def remaining (a : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := LinearMap.id - a

lemma remaining_apply (a : V →ₗ[ℂ] V) (g : V) : remaining a g = g - a g := rfl

lemma a_zero (g : D) : atD (A g) 0 = atD g 0 := rfl

lemma a_succ (g : D) (n : ℕ) :
    atD (A g) (n + 1) = atD g (n + 1) - (1 / 2 : ℂ) * atD g n := rfl

lemma s_bound (g : D) : ‖remaining A g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro n
  change ‖atD g n - atD (A g) n‖ ≤ _
  cases n with
  | zero => rw [a_zero, sub_self, norm_zero]; positivity
  | succ n =>
    rw [a_succ, sub_sub_cancel, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    gcongr
    exact norm_coe_le_norm _ _

lemma decompose (a : V →ₗ[ℂ] V) (g : V) : a g + remaining a g = g := by
  rw [remaining_apply, add_sub_cancel]

lemma a_bound (a : V →ₗ[ℂ] V) (hs : ∀ g, ‖remaining a g‖ ≤ (1 / 2 : ℝ) * ‖g‖) (g : V) :
    ‖a g‖ ≤ 2 * ‖g‖ := by
  have he : a g = g - remaining a g := (sub_sub_cancel _ _).symm
  rw [he]
  linarith [norm_sub_le g (remaining a g), hs g, norm_nonneg g]

lemma a_lower (a : V →ₗ[ℂ] V) (hs : ∀ g, ‖remaining a g‖ ≤ (1 / 2 : ℝ) * ‖g‖) (g : V) :
    ‖g‖ ≤ 2 * ‖a g‖ := by
  have ht := norm_add_le (a g) (remaining a g)
  rw [decompose] at ht
  linarith [hs g]

lemma a_inj (a : V →ₗ[ℂ] V) (hs : ∀ g, ‖remaining a g‖ ≤ (1 / 2 : ℝ) * ‖g‖) :
    Function.Injective a := by
  intro x y h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using a_lower a hs (x - y)

lemma a_dense (a : V →ₗ[ℂ] V) (hs : ∀ g, ‖remaining a g‖ ≤ (1 / 2 : ℝ) * ‖g‖) : DenseRange a := by
  intro g
  let S := remaining a
  let u : ℕ → V := Nat.rec 0 (fun _ x => g + S x)
  have he (n : ℕ) : g - a (u (n + 1)) = S (g - a (u n)) := by
    change g - a (g + S (u n)) = _
    rw [map_add, map_sub, show a (S (u n)) = S (a (u n)) by simp [S, remaining_apply, map_sub]]
    have hg : S g = g - a g := rfl
    rw [hg]
    abel
  have hb (n : ℕ) : ‖g - a (u n)‖ ≤ (1 / 2 : ℝ) ^ n * ‖g‖ := by
    induction n with
    | zero => change ‖g - a 0‖ ≤ _; simp
    | succ n ih =>
      rw [he, pow_succ']
      exact (hs _).trans (by rw [mul_assoc]; gcongr)
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => a (u n), fun n => ⟨u n, rfl⟩, ?_⟩
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => (1 / 2 : ℝ) ^ n * ‖g‖) (fun _ => dist_nonneg) ?_ ?_
  · intro n
    rw [dist_comm, dist_eq_norm]
    exact hb n
  · simpa only [zero_mul] using hpow.mul_const ‖g‖

lemma a_not_onto : ¬ Function.Surjective A := by
  intro hs
  obtain ⟨g, hg⟩ := hs (cut ex2Vec 1)
  have he (n : ℕ) : atD g n = (ex2Vec : B) n := by
    induction n with
    | zero => exact (a_zero g).symm.trans (congrArg (fun x => atD x 0) hg)
    | succ n ih =>
      have h := congrArg (fun x => atD x (n + 1)) hg
      change atD (A g) (n + 1) = (if n + 1 < 1 then (ex2Vec : B) (n + 1) else 0) at h
      rw [a_succ, ih, if_neg (by omega)] at h
      rw [vec_eval, pow_succ', ← vec_eval]
      exact sub_eq_zero.mp h
  apply vec_not_mem
  obtain ⟨N, hN⟩ := g.2
  exact ⟨N, fun n hn => (he n).symm.trans (hN n hn)⟩

lemma a_on_subtype (x : ex3Op.dom) : A x.1 = ex3Op.toFun x := rfl

set_option maxHeartbeats 1200000 in
lemma ex3_claim : ex3Op.dom = ⊤ ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : D)‖) ∧
    IsClosedOp ex3Op ∧ InDResolventSet ex3Op 0 ∧ ¬ InResolventSet ex3Op 0 := by
  have hupper := a_bound A s_bound
  have hlower := a_lower A s_bound
  have hinj := a_inj A s_bound
  have hd := a_dense A s_bound
  have hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : D)‖ := by
    refine ⟨2, by norm_num, fun x => ?_⟩
    rw [← a_on_subtype x]
    exact hupper x.1
  refine ⟨rfl, hb, full_closed _ rfl hb, ?_, ?_⟩
  · rw [InDResolventSet, shift_zero]
    refine ⟨?_, ?_, 2, by norm_num, ?_⟩
    · intro x y h
      apply Subtype.ext
      apply hinj
      rw [a_on_subtype, a_on_subtype, h]
    · apply hd.mono
      rintro _ ⟨g, hg⟩
      let x : ex3Op.dom := ⟨g, Submodule.mem_top⟩
      exact ⟨x, (a_on_subtype x).symm.trans hg⟩
    · intro x
      rw [← a_on_subtype x]
      exact hlower x.1
  · intro h
    have hs := h.2.1
    rw [shift_zero] at hs
    apply a_not_onto
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x.1, (a_on_subtype x).trans hx⟩

end OMA.P_mo_348543

open OMA.P_mo_348543

theorem OMA.solution : type_of% @OMA.S_mo_348543.main := by
  obtain ⟨hd, hn⟩ := ex2_props
  have hc := ex2_not_closed hn
  refine ⟨fun _ _ _ => onto_dense, fun _ _ _ => onto_closed, fun _ _ _ _ => closed_eq, ?_,
    ⟨c0_complete, ⟨ex1_dense, fun h => ex1_not_closed (onto_closed _ ⟨0, h⟩),
      ex1_not_closed, ?_⟩, ⟨hd, fun l h => hc (onto_closed _ ⟨l, h⟩), hc, hn⟩⟩, ex3_claim⟩
  · intro X _ _ _ T ht hb
    exact ⟨full_closed T ht hb, closed_eq T (full_closed T ht hb)⟩
  · intro y hy
    have hs : opGraph ex1Op ⊆ {p : c0Space × c0Space | p.1 = p.2} :=
      fun _ ⟨_, hp⟩ => hp
    exact ((closure_minimal hs (isClosed_eq continuous_fst continuous_snd)) hy).symm
