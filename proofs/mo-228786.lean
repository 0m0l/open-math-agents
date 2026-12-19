import OMAStatements.S_mo_228786
import Mathlib

open Filter Topology

namespace OMA.P228786

abbrev Seq := BoundedContinuousFunction ℕ ℝ

lemma le_iff (x y : Seq) : x ≤ y ↔ ∀ n, x n ≤ y n := Iff.rfl

lemma lub (s : Set Seq) (hs : s.Nonempty) (hb : BddAbove s) : ∃ a, IsLUB s a := by
  obtain ⟨x0, hx0⟩ := hs
  obtain ⟨u, hu⟩ := hb
  have hbdd : ∀ n, BddAbove ((fun x : Seq => x n) '' s) := fun n =>
    ⟨u n, by rintro _ ⟨x, hx, rfl⟩; exact (le_iff _ _).mp (hu hx) n⟩
  have hne : ∀ n, ((fun x : Seq => x n) '' s).Nonempty := fun n => ⟨x0 n, x0, hx0, rfl⟩
  set f : ℕ → ℝ := fun n => sSup ((fun x : Seq => x n) '' s) with hf
  have hlo : ∀ n, x0 n ≤ f n := fun n => le_csSup (hbdd n) ⟨x0, hx0, rfl⟩
  have hhi : ∀ n, f n ≤ u n := fun n =>
    csSup_le (hne n) (by rintro _ ⟨x, hx, rfl⟩; exact (le_iff _ _).mp (hu hx) n)
  have hb1 : ∀ n, |f n| ≤ ‖x0‖ + ‖u‖ := by
    intro n
    have h1 := x0.norm_coe_le_norm n
    have h2 := u.norm_coe_le_norm n
    rw [Real.norm_eq_abs] at h1 h2
    rw [abs_le]
    constructor
    · linarith [hlo n, (abs_le.mp h1).1, norm_nonneg u]
    · linarith [hhi n, (abs_le.mp h2).2, norm_nonneg x0]
  let a : Seq := BoundedContinuousFunction.mkOfDiscrete f (2 * (‖x0‖ + ‖u‖)) (fun m n => by
    have h1 := abs_le.mp (hb1 m)
    have h2 := abs_le.mp (hb1 n)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  refine ⟨a, fun x hx => (le_iff _ _).mpr fun n => ?_, fun b hb => (le_iff _ _).mpr fun n => ?_⟩
  · exact le_csSup (hbdd n) ⟨x, hx, rfl⟩
  · exact csSup_le (hne n) (by rintro _ ⟨x, hx, rfl⟩; exact (le_iff _ _).mp (hb hx) n)

lemma ex (U : Ultrafilter ℕ) (x : Seq) : ∃ a, Tendsto (fun n => x n) U (𝓝 a) := by
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0:ℝ) ‖x‖).ultrafilter_le_nhds
    (U.map (fun n => x n)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.mpr (Filter.univ_mem' fun n => by
        simpa [mem_closedBall_zero_iff] using x.norm_coe_le_norm n))
  exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩

noncomputable def Lf (U : Ultrafilter ℕ) (x : Seq) : ℝ := (ex U x).choose

lemma hL (U : Ultrafilter ℕ) (x : Seq) : Tendsto (fun n => x n) U (𝓝 (Lf U x)) :=
  (ex U x).choose_spec

noncomputable def L (U : Ultrafilter ℕ) : Seq →ₗ[ℝ] ℝ where
  toFun := Lf U
  map_add' x y := tendsto_nhds_unique (hL U (x + y))
    (((hL U x).add (hL U y)).congr (fun n => by simp))
  map_smul' c x := by
    show Lf U (c • x) = c * Lf U x
    exact tendsto_nhds_unique (hL U (c • x)) (((hL U x).const_mul c).congr (fun n => by simp))

lemma L_apply (U : Ultrafilter ℕ) (x : Seq) : L U x = Lf U x := rfl

lemma L_const (U : Ultrafilter ℕ) (c : ℝ) : L U (BoundedContinuousFunction.const ℕ c) = c :=
  tendsto_nhds_unique (hL U _) (tendsto_const_nhds.congr (fun n => by simp))

noncomputable def ev (k : ℕ) : Seq :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => if n = k then (1:ℝ) else 0) 1 (fun m n => by
    split_ifs <;> simp)

lemma ev_apply (k n : ℕ) : ev k n = if n = k then (1:ℝ) else 0 := rfl

end OMA.P228786

open OMA.P228786 in
theorem OMA.solution : type_of% @OMA.S_mo_228786.main := by
  set U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ) with hUdef
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨lub, U, hU, L U, fun x => hL U x, ?_, ?_, ?_⟩
  · intro x y hxy hy
    rw [LinearMap.mem_ker] at hy ⊢
    have h1 : Tendsto (fun n => |x n|) U (𝓝 |L U x|) := (hL U x).abs
    have h2 : Tendsto (fun n => |y n|) U (𝓝 |L U y|) := (hL U y).abs
    have hle : |L U x| ≤ |L U y| := le_of_tendsto_of_tendsto' h1 h2 (fun n => by
      have := (le_iff _ _).mp hxy n
      simpa using this)
    rw [hy, abs_zero] at hle
    exact abs_nonpos_iff.mp hle
  · refine ⟨Set.range ev, ⟨ev 0, 0, rfl⟩, ?_, BoundedContinuousFunction.const ℕ 1, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨k, rfl⟩
      refine ⟨(le_iff _ _).mpr fun n => ?_, ?_⟩
      · simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, ev_apply]
        split_ifs <;> norm_num
      · rw [LinearMap.mem_ker]
        refine tendsto_nhds_unique (hL U (ev k)) ((tendsto_const_nhds (x := (0:ℝ))).congr' ?_)
        filter_upwards [hU (eventually_gt_atTop k)] with n hn
        rw [ev_apply, if_neg (Nat.ne_of_gt hn)]
    · rintro _ ⟨k, rfl⟩
      refine (le_iff _ _).mpr fun n => ?_
      simp only [ev_apply, BoundedContinuousFunction.const_apply]
      split_ifs <;> norm_num
    · intro b hb
      refine (le_iff _ _).mpr fun n => ?_
      have := (le_iff _ _).mp (hb ⟨n, rfl⟩) n
      simpa [ev_apply] using this
    · rw [LinearMap.mem_ker, L_const]
      norm_num
  · have hsurj : Function.Surjective (L U) := fun c => ⟨_, L_const U c⟩
    refine ⟨LinearMap.quotKerEquivOfSurjective (L U) hsurj, fun x y => ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    constructor
    · intro h
      refine ⟨(x - y) ⊔ 0, ?_, (le_iff _ _).mpr fun n => ?_⟩
      · rw [LinearMap.mem_ker]
        have ht : Tendsto (fun n => max (x n - y n) 0) U (𝓝 (max (L U x - L U y) 0)) :=
          ((hL U x).sub (hL U y)).max tendsto_const_nhds
        have h0 : max (L U x - L U y) 0 = 0 := max_eq_right (by linarith)
        rw [h0] at ht
        exact tendsto_nhds_unique (hL U _) (ht.congr (fun n => by simp))
      · simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
          BoundedContinuousFunction.coe_sup, Pi.sup_apply, BoundedContinuousFunction.coe_sub,
          Pi.sub_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
        have := le_max_left (x n - y n) 0
        change x n ≤ y n + max (x n - y n) 0
        linarith
    · rintro ⟨k, hk, hle⟩
      rw [LinearMap.mem_ker] at hk
      have h := le_of_tendsto_of_tendsto' (hL U x) (hL U (y + k)) (fun n => (le_iff _ _).mp hle n)
      rw [← L_apply, ← L_apply, map_add, hk, add_zero] at h
      exact h
