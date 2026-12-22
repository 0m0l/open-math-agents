import OMAStatements.S_mo_476201

open OMA.S_mo_476201

namespace OMA.P_mo_476201

universe u

open Filter Topology

theorem label_none {G : Type*} (p : JoinPoint G) (i : ℕ) :
    p.val.2 i = none ↔ p.val.1 i = 0 := by
  obtain ⟨_, ⟨s, q⟩, rfl⟩ := p
  by_cases hi : i ∈ s
  · simp only [chartPoint, hi, dif_pos]
    split_ifs with h <;> simp [h]
  · simp [chartPoint, hi]

noncomputable def mkPt (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i = 1) : JoinPoint PUnit.{u+1} :=
  chartMap s ⟨⟨fun i => f i, fun i => h0 i, (Finset.sum_coe_sort s f).trans h1⟩,
    fun _ => PUnit.unit⟩

theorem mkPt_w (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i = 1) (i : ℕ) :
    (mkPt.{u} s f h0 h1).val.1 i = if i ∈ s then f i else 0 := by
  by_cases hi : i ∈ s <;> simp [mkPt, chartMap, chartPoint, hi]

def Uset : Set (JoinPoint PUnit.{u+1}) := {p | ∀ i : ℕ, (i : ℝ) * p.val.1 i < 1 / 2}

theorem U_open : IsOpen[realizationTopology PUnit.{u+1}] Uset.{u} := by
  rw [realizationTopology, isOpen_iSup_iff]
  intro s
  rw [isOpen_coinduced]
  have : chartMap s ⁻¹' Uset.{u} =
      ⋂ j : s, {q : JoinChart PUnit.{u+1} s | ((j : ℕ) : ℝ) * q.1.val j < 1 / 2} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq, Uset, chartMap, chartPoint]
    constructor
    · intro h j
      have := h j
      simpa [j.2] using this
    · intro h i
      by_cases hi : i ∈ s
      · simpa [hi] using h ⟨i, hi⟩
      · simp [hi]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt
    (continuous_const.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
    continuous_const

theorem strong_eq : strongTopology PUnit.{u+1} =
    TopologicalSpace.induced (fun p : JoinPoint PUnit.{u+1} => p.val.1) inferInstance := by
  rw [strongTopology]
  apply inf_eq_left.2
  apply le_generateFrom
  rintro w ⟨i, V, -, rfl⟩
  rcases V.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  · rw [isOpen_induced_iff]
    refine ⟨{f | f i ≠ 0}, isOpen_ne_fun (continuous_apply i) continuous_const, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [Ne, ← label_none]
    cases h : p.val.2 i with
    | none => simp
    | some g =>
      exact ⟨fun _ => ⟨y, hy, by rw [Subsingleton.elim y g]⟩, fun _ => Option.some_ne_none g⟩

noncomputable def e0 : JoinPoint PUnit.{u+1} :=
  mkPt {0} (fun i => if i = 0 then 1 else 0) (by intro i; split_ifs <;> norm_num) (by simp)

theorem c_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def pt (n : ℕ) : JoinPoint PUnit.{u+1} :=
  mkPt {0, n + 1} (fun i => if i = 0 then 1 - 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 1))
    (by
      intro i
      split_ifs
      · linarith [c_le n]
      · positivity)
    (by
      rw [Finset.sum_pair (by omega)]
      simp)

theorem e0_mem : e0.{u} ∈ Uset.{u} := by
  intro i
  rw [e0, mkPt_w]
  by_cases hi : i = 0 <;> simp [hi]

theorem pt_not_mem (n : ℕ) : pt.{u} n ∉ Uset.{u} := by
  intro h
  have := h (n + 1)
  rw [pt, mkPt_w] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, or_true, if_true,
    Nat.add_one_ne_zero, if_false] at this
  push_cast at this
  rw [mul_one_div_cancel (by positivity)] at this
  norm_num at this

theorem tend : Tendsto (fun n => (pt.{u} n).val.1) atTop (𝓝 e0.{u}.val.1) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [pt, e0, mkPt_w]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, if_true]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
    simpa using this
  · simp only [pt, e0, mkPt_w]
    have hz : (if i ∈ ({0} : Finset ℕ) then (if i = 0 then (1 : ℝ) else 0) else 0) = 0 := by
      simp [hi]
    rw [hz]
    apply tendsto_const_nhds.congr'
    rw [EventuallyEq, eventually_atTop]
    refine ⟨i, fun n hn => ?_⟩
    have : i ≠ n + 1 := by omega
    simp [hi, this]

end OMA.P_mo_476201

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := by
  intro h
  have hU := OMA.P_mo_476201.U_open
  rw [h PUnit, OMA.P_mo_476201.strong_eq, isOpen_induced_iff] at hU
  obtain ⟨t, ht, hpre⟩ := hU
  have he := OMA.P_mo_476201.e0_mem
  rw [← hpre] at he
  obtain ⟨n, hn⟩ := (OMA.P_mo_476201.tend.eventually (ht.mem_nhds he)).exists
  have hmem : OMA.P_mo_476201.pt n ∈ OMA.P_mo_476201.Uset := by
    rw [← hpre]
    exact hn
  exact OMA.P_mo_476201.pt_not_mem n hmem
