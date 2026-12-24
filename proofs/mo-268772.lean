import OMAStatements.S_mo_268772

open OMA.S_mo_268772
open Set Filter Topology unitInterval

namespace OMA.P_mo_268772

def f (n : ℕ) (z : ℝ × ℝ) (i : ℕ) : ℝ :=
  if i = 0 then z.1 else if i = n+1 then z.2 else 0

def X := {v : ℕ → ℝ // ∃ n z, f n z = v}

def plane (n : ℕ) (z : ℝ × ℝ) : X := ⟨f n z, n, z, rfl⟩
def coord (i : ℕ) (v : X) : ℝ := v.val i
def base : X := plane 0 (0,0)

instance : TopologicalSpace X := ⨆ n, TopologicalSpace.coinduced (plane n) inferInstance

theorem cplane (n : ℕ) : Continuous (plane n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

theorem ccoord (i : ℕ) : Continuous (coord i) := by
  apply continuous_iSup_dom.mpr
  intro n
  apply continuous_coinduced_dom.mpr
  change Continuous (fun z : ℝ × ℝ => f n z i)
  unfold f
  split_ifs <;> fun_prop

instance : T2Space X :=
  T2Space.of_injective_continuous (f := fun v : X => v.val)
    Subtype.val_injective (continuous_pi ccoord)

def K (N : ℕ) : Set X := {v | ∃ n ≤ N, v ∈ range (plane n)}

theorem axis (n : ℕ) (r : ℝ) : plane n (r,0) = plane 0 (r,0) := by
  apply Subtype.ext
  funext i
  simp [plane, f]

theorem base_mem (N : ℕ) : base ∈ K N := ⟨0, Nat.zero_le _, ⟨(0,0), rfl⟩⟩

noncomputable def a (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
noncomputable def time (k : ℕ) : I := ⟨1 / (k+4 : ℝ), by
  constructor
  · positivity
  · apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) k]⟩

theorem apos (n : ℕ) : 0 < a n := by unfold a; positivity

def spike (k : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(k+4 : ℝ)*t - 1|)
def tail (t : ℝ) : ℝ := max 0 (1 - |4*t-3|)

theorem spike_bound (k : ℕ) (t : ℝ) : spike k t ∈ Icc (0:ℝ) 1 := by
  unfold spike
  constructor <;> simp [abs_nonneg]
theorem tail_bound (t : ℝ) : tail t ∈ Icc (0:ℝ) 1 := by
  unfold tail
  constructor <;> simp [abs_nonneg]

noncomputable def p (n k : ℕ) : Path base base where
  toFun t := plane n (a n * spike k t, a k * tail t)
  continuous_toFun := (cplane n).comp (by unfold spike tail; fun_prop)
  source' := by simp [spike, tail, axis, base]
  target' := by
    have h : (0:ℝ) ≤ (k:ℝ)+3 := by positivity
    simp [spike, tail, abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ)+4-1 by linarith), axis, base]
    rw [max_eq_left (by linarith : (1:ℝ)-((k:ℝ)+4-1) ≤ 0)]
    norm_num [axis, base]

theorem at_time (n k : ℕ) : coord 0 (p n k (time k)) = a n := by
  have h : (k:ℝ)+4 ≠ 0 := by positivity
  change f n (a n * spike k (1 / (k+4:ℝ)), a k * tail (1 / (k+4:ℝ))) 0 = a n
  simp [f, spike, mul_inv_cancel₀ h]

theorem at_tail (n k : ℕ) :
    coord (n+1) (p n k ⟨3/4, by norm_num, by norm_num⟩) = a k := by
  change f n (_, a k * tail (3/4)) (n+1) = a k
  norm_num [f, tail]

theorem time_lim : Tendsto time atTop (𝓝 (0 : I)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun k : ℕ => 1 / ((k:ℝ)+4)) atTop (𝓝 (0:ℝ))
  simpa [Function.comp_def, Nat.cast_add, add_assoc, show (3:ℝ)+1 = 4 by norm_num] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 3)

theorem closed_row (n : ℕ) : IsClosed (range (p n)) := by
  letI : T2Space (Path base base) :=
    T2Space.of_injective_continuous (f := fun q : Path base base => (q : I → X))
      DFunLike.coe_injective (continuous_pi fun t => continuous_eval_const t)
  rw [← iUnion_singleton_eq_range]
  apply LocallyFinite.isClosed_iUnion _ (fun _ => isClosed_singleton)
  intro q
  have hc : Continuous (fun z : Path base base × I => coord 0 (z.1 z.2)) :=
    (ccoord 0).comp continuous_eval
  have hm : {z : Path base base × I | coord 0 (z.1 z.2) < a n} ∈ 𝓝 (q, (0:I)) :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      change coord 0 (q 0) < a n
      rw [q.source]
      exact apos n)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨m,hm⟩ := eventually_atTop.mp (time_lim hV)
  refine ⟨U,hU,(finite_lt_nat m).subset ?_⟩
  rintro k ⟨r,hr,hru⟩
  simp only [mem_singleton_iff] at hr
  subst r
  by_contra! hkm
  have hh := hUV (show (p n k, time k) ∈ U ×ˢ V from ⟨hru, hm k (Nat.le_of_not_lt hkm)⟩)
  change coord 0 (p n k (time k)) < a n at hh
  rw [at_time] at hh
  exact (lt_irrefl _) hh

theorem hits (U : Set X) (hU : U ∈ 𝓝 base) :
    ∃ n k, range (p n k) ⊆ U := by
  have haxis : Continuous (fun r : ℝ => plane 0 (r,0)) :=
    (cplane 0).comp (by fun_prop)
  obtain ⟨d,hd,hds⟩ := Metric.mem_nhds_iff.mp (haxis.continuousAt.preimage_mem_nhds hU)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  have hbranch : Continuous (fun r : ℝ => plane n (0,r)) :=
    (cplane n).comp (by fun_prop)
  have hb : plane n (0,0) = base := axis n 0
  have hv : (fun r : ℝ => plane n (0,r)) ⁻¹' U ∈ 𝓝 (0:ℝ) :=
    hbranch.continuousAt.preimage_mem_nhds (by simpa only [hb] using hU)
  obtain ⟨e,he,hes⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  refine ⟨n,k,?_⟩
  rintro _ ⟨t,rfl⟩
  have hs := spike_bound k t
  have ht := tail_bound t
  change plane n (a n * spike k t, a k * tail t) ∈ U
  by_cases h : (t:ℝ) ≤ 1/2
  · have hz : tail t = 0 := by
      unfold tail
      rw [abs_of_nonpos (by linarith : 4*(t:ℝ)-3 ≤ 0), max_eq_left (by linarith)]
    simp only [hz, mul_zero, axis]
    apply hds
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (apos n).le hs.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (apos n).le hs.2) hn
  · have hz : spike k t = 0 := by
      have hh : (4:ℝ) ≤ (k:ℝ)+4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hh' := mul_le_mul_of_nonneg_right hh t.property.1
      unfold spike
      rw [abs_of_nonneg (by linarith : 0 ≤ ((k:ℝ)+4)*t-1), max_eq_left (by linarith)]
    simp only [hz, mul_zero]
    apply hes
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (apos k).le ht.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (apos k).le ht.2) hk

end OMA.P_mo_268772

open OMA.P_mo_268772

theorem OMA.solution : type_of% @OMA.S_mo_268772.main := by
  refine ⟨X,inferInstance,inferInstance,K,base,base_mem,?_,?_,?_,?_⟩
  · intro m n h v ⟨i,hi,hv⟩
    exact ⟨i,hi.trans h,hv⟩
  · ext v
    obtain ⟨i,z,hz⟩ := v.property
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨i,i,le_rfl,z,Subtype.ext hz⟩
  · intro U
    constructor
    · intro h n
      exact h.preimage continuous_subtype_val
    · intro h
      apply isOpen_iSup_iff.mpr
      intro n
      apply isOpen_coinduced.mpr
      exact (h n).preimage ((cplane n).subtype_mk fun z => ⟨n,le_rfl,z,rfl⟩)
  · let B := ⋃ n, range (p n)
    refine ⟨B,?_,?_⟩
    · intro N
      have hc : Continuous (extendLoop (base_mem N)) := by
        apply Path.continuous_uncurry_iff.mp
        exact continuous_subtype_val.comp continuous_eval
      have he : extendLoop (base_mem N) ⁻¹' B =
          extendLoop (base_mem N) ⁻¹' (⋃ n : Fin (N+1), range (p n)) := by
        ext q
        simp only [mem_preimage, B, mem_iUnion, mem_range]
        constructor
        · rintro ⟨n,k,h⟩
          have hq := (q ⟨3/4, by norm_num, by norm_num⟩).property
          obtain ⟨i,hi,z,hz⟩ := hq
          have hv := congrArg (fun r : Path base base => coord (n+1) (r ⟨3/4, by norm_num, by norm_num⟩)) h
          rw [at_tail] at hv
          have hni : n ≤ N := by
            by_contra! hnn
            have hn : n+1 ≠ i+1 := by omega
            change a k = coord (n+1) (q ⟨3/4, by norm_num, by norm_num⟩).val at hv
            change plane i z = (q ⟨3/4, by norm_num, by norm_num⟩).val at hz
            rw [← hz] at hv
            simp [coord, plane, f, show n ≠ i by omega] at hv
            exact (apos k).ne' hv
          exact ⟨⟨n,by omega⟩,k,h⟩
        · rintro ⟨n,k,h⟩
          exact ⟨n,k,h⟩
      rw [he]
      exact (isClosed_iUnion_of_finite fun n : Fin (N+1) => closed_row n).preimage hc
    · intro hB
      have hn : Path.refl base ∉ B := by
        simp only [B, mem_iUnion, mem_range, not_exists]
        intro n k h
        have hh := congrArg (fun r : Path base base => coord 0 (r (time k))) h
        rw [at_time] at hh
        change a n = coord 0 base at hh
        exact (apos n).ne' hh
      apply hn
      apply hB.closure_subset
      rw [mem_closure_iff]
      intro O hO hmem
      have hh := hO.mem_nhds hmem
      change O ∈ @nhds _ (TopologicalSpace.induced (fun r : Path base base => (r : C(I,X))) _) _ at hh
      rw [mem_nhds_induced] at hh
      obtain ⟨V,hV,hVO⟩ := hh
      change V ∈ 𝓝 (ContinuousMap.const I base) at hV
      obtain ⟨⟨L,U⟩,⟨hL,hU⟩,hsub⟩ :=
        ((nhds_basis_opens base).nhds_continuousMapConst.mem_iff.mp hV)
      obtain ⟨n,k,hk⟩ := hits U (hU.2.mem_nhds hU.1)
      refine ⟨p n k,hVO (hsub ?_),mem_iUnion.mpr ⟨n,mem_range_self k⟩⟩
      intro t ht
      exact hk (mem_range_self t)
