import OMAStatements.S_mo_496501
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

open OMA.S_mo_496501
open Set Filter Function MeasureTheory SymbolicDynamics ProbabilityTheory
open scoped ENNReal

namespace OMA.P_mo_496501

def z : ℕ → Alphabet := fun _ => (0,0)
def Valid (x : ℕ → Alphabet) : Prop :=
  ∀ i, (x i).1 < (x (i + (x i).2 + 1)).1
def X : ShiftSpace where
  carrier := {z} ∪ {x | Valid x}
  isClosed := by
    apply isClosed_singleton.union
    have he : {x | Valid x} = ⋂ i : ℕ, ⋂ j : ℕ,
        {x : ℕ → Alphabet | (x i).2 = j → (x i).1 < (x (i+j+1)).1} := by
      ext x; simp only [mem_setOf_eq, mem_iInter, Valid]; constructor
      · intro h i j hj; rw [← hj]; exact h i
      · intro h i; exact h i _ rfl
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hc : Continuous (fun x : ℕ → Alphabet => (x i, x (i+j+1))) :=
      (continuous_apply i).prodMk (continuous_apply (i+j+1))
    exact (isClosed_discrete ({p : Alphabet × Alphabet | p.1.2 = j → p.1.1 < p.2.1})).preimage hc
  mapsTo g x hx := by
    rcases hx with hx | hx
    · left; have : x = z := hx; subst x; rfl
    · right; intro i; simpa [FullShift.shift, Nat.add_assoc] using hx (g+i)

def zeroX : X.carrier := ⟨z, Or.inl rfl⟩

lemma iterate_X (n : ℕ) (x : X.carrier) (i : ℕ) :
    ((step X)^[n] x).val i = x.val (n+i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((step X)^[n] x).val (1+i) = _
    rw [ih, show n + (1+i) = n+1+i by omega]

lemma count_X (n : ℕ) (hn : 0 < n) : periodicCount X n = 1 := by
  unfold periodicCount
  rw [Set.encard_eq_one]
  refine ⟨zeroX, ?_⟩
  ext x
  constructor
  · intro hx
    have hp : ∀ i, x.val (n+i) = x.val i := fun i => by
      rw [← iterate_X]; exact congrArg (fun y : X.carrier => y.val i) hx
    rcases x.property with hz | hv
    · exact Subtype.ext hz
    · exfalso
      have hmod : ∀ i, x.val i = x.val (i % n) := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          by_cases hi : i < n
          · rw [Nat.mod_eq_of_lt hi]
          · have he : i = n + (i-n) := by omega
            conv_lhs => rw [he, hp, ih (i-n) (by omega)]
            have hm : (i-n)%n = i%n := by
              conv_rhs => rw [he]
              simp
            rw [hm]
      obtain ⟨a, ha, hm⟩ := (Finset.range n).exists_max_image (fun i => (x.val i).1)
        ⟨0, by simpa⟩
      have hh := hv a
      rw [hmod (a + (x.val a).2 + 1)] at hh
      exact (not_lt_of_ge (hm _ (Finset.mem_range.mpr (Nat.mod_lt _ hn)))) hh
  · intro hx
    have he : x = zeroX := hx
    subst x
    exact Subtype.ext (funext fun i => by rw [iterate_X]; rfl)

abbrev Ω := ℕ → ℕ
noncomputable def p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
lemma p0 : p ≠ 0 := by
  intro h; have h' := congrArg Subtype.val h; norm_num [p] at h'
lemma p1 : p ≠ 1 := by
  intro h; have h' := congrArg Subtype.val h; norm_num [p] at h'
noncomputable def d : Measure ℕ := geometricMeasure p
noncomputable def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => d)
instance : IsProbabilityMeasure d := by unfold d; infer_instance
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def sh (x : Ω) : Ω := fun i => x (i+1)

lemma msh : Measurable sh := measurable_pi_iff.mpr fun i => measurable_pi_apply _
lemma indep : iIndepFun (fun i (x : Ω) => x i) μ :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

lemma esh : Ergodic sh μ := by
  refine ⟨⟨msh, ?_⟩, ⟨?_⟩⟩
  · exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℕ => i+1)
      (by intro a b h; exact Nat.succ.inj h)
  · intro s hs hi
    let m : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (fun x => x i) inferInstance
    have ht : MeasurableSet[limsup m atTop] s := by
      rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
      intro n
      have he : (fun x : Ω => fun i => x (i+n)) ⁻¹' s = s := by
        induction n with
        | zero => simp
        | succ n ih =>
          have heq : (fun x : Ω => fun i => x (i+(n+1))) =
              (fun x : Ω => fun i => x (i+n)) ∘ sh := by
            funext x i; simp [sh, Nat.add_assoc]
          rw [heq, preimage_comp, ih, hi]
      rw [← he]
      have hm : @Measurable Ω Ω (⨆ i, ⨆ (_ : i ≥ n), m i) inferInstance
          (fun x i => x (i+n)) := by
        rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        refine iSup_le fun i => ?_
        rw [MeasurableSpace.comap_comp]
        exact le_iSup_of_le (i+n) (le_iSup_of_le (by omega : n ≤ i+n) le_rfl)
      exact hm hs
    have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop
      (s := m) (fun i => (measurable_pi_apply i).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).mp indep) ht
    rw [eventuallyConst_set]
    rcases h01 with h | h
    · right; exact ae_iff.mpr (by simpa using h)
    · left; exact (ae_mem_iff_measure_eq hs.nullMeasurableSet).mpr (by simpa using h)

def Good (x : Ω) : Prop := ∀ m i : ℕ, ∃ j : ℕ, x (i+j) = m
lemma good_shift (x : Ω) : Good (sh x) ↔ Good x := by
  constructor
  · intro h m i
    obtain ⟨j,hj⟩ := h m i
    exact ⟨j+1, by simpa [sh, Nat.add_assoc] using hj⟩
  · intro h m i
    obtain ⟨j,hj⟩ := h m (i+1)
    exact ⟨j, by simpa [sh, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj⟩
lemma mGood : MeasurableSet {x | Good x} := by
  simp only [Good, setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

lemma aeGood : ∀ᵐ x ∂μ, Good x := by
  rw [show (fun x => Good x) = (fun x => ∀ m : ℕ, ∀ i : ℕ, ∃ j : ℕ, x (i+j) = m) from rfl]
  apply ae_all_iff.mpr
  intro m
  let s : ℕ → Set Ω := fun i => {x | x i = m}
  have hs : ∀ i, MeasurableSet (s i) := fun i =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hd : ∀ i, μ (s i) = d {m} := fun i => by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ => d) i).measure_preimage
      (measurableSet_singleton m).nullMeasurableSet]; rfl
  have hi : iIndepSet s μ := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro t
    exact indep.measure_inter_preimage_eq_mul t (sets := fun _ => {m})
      (fun _ _ => measurableSet_singleton _)
  have hpos : d {m} ≠ 0 := by
    unfold d
    rw [geometricMeasure_singleton p0]
    exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos p0
      p1 m)).ne'
  have he := measure_limsup_eq_one hs hi (by simp_rw [hd]; exact ENNReal.tsum_const_eq_top_of_ne_zero hpos)
  have hm : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat']; exact .iInter fun i => .iUnion fun j => hs _
  filter_upwards [(ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr (by simpa using he)] with x hx
  rw [limsup_eq_iInf_iSup_of_nat'] at hx
  intro i
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx i)
  exact ⟨j, by simpa [s, Nat.add_comm] using hj⟩

lemma exists_pick (x : Ω) (i : ℕ) : ∃ j, ¬ Good x ∨ x i < x (i+j+1) := by
  by_cases h : Good x
  · obtain ⟨j,hj⟩ := h (x i+1) (i+1)
    exact ⟨j, Or.inr (by rw [show i+j+1 = i+1+j by omega, hj]; omega)⟩
  · exact ⟨0, Or.inl h⟩

noncomputable def pick (x : Ω) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_pick x i)

lemma mpick (i : ℕ) : Measurable (fun x => pick x i) := by
  classical
  unfold pick
  apply measurable_find
  intro j
  exact mGood.compl.union (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply _))

noncomputable def code (x : Ω) : X.carrier := by
  classical
  refine ⟨if Good x then fun i => (x i, pick x i) else z, ?_⟩
  split_ifs with h
  · right; intro i
    exact (Nat.find_spec (exists_pick x i)).resolve_left (by simpa using h)
  · exact Or.inl rfl

lemma mcode : Measurable code := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.ite mGood
  · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk (mpick i)
  · exact measurable_const

lemma commute : Semiconj code sh (step X) := by
  classical
  intro x
  apply Subtype.ext
  funext i
  change (if Good (sh x) then fun i => (sh x i, pick (sh x) i) else z) i =
    (if Good x then fun i => (x i, pick x i) else z) (1+i)
  rw [if_congr (good_shift x) rfl rfl]
  split_ifs
  · change (sh x i, pick (sh x) i) = (x (1+i), pick x (1+i))
    apply Prod.ext
    · simp [sh, Nat.add_comm]
    · unfold pick
      apply Nat.find_congr'
      intro n
      simp only [good_shift, sh]
      rw [show i+1 = 1+i by omega, show i+n+1+1 = 1+i+n+1 by omega]
  · rfl

def bit (a : ℕ) : Fin 2 := if a = 0 then 0 else 1
def obs (x : X.carrier) : Fin 2 := bit (x.val 0).1

lemma bit_uniform (v : Fin 2) : d (bit ⁻¹' {v}) = 2⁻¹ := by
  have h0 : d {0} = 2⁻¹ := by
    unfold d
    rw [geometricMeasure_singleton p0]
    change ENNReal.ofReal ((1 - (1/2 : ℝ))^0 * (1/2)) = _
    rw [pow_zero, one_mul, div_eq_mul_inv, one_mul, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  fin_cases v
  · simpa [bit, Set.preimage, Set.setOf_eq_eq_singleton] using h0
  · have he : bit ⁻¹' ({1} : Set (Fin 2)) = ({0} : Set ℕ)ᶜ := by
      ext i; simp [bit]
    change d (bit ⁻¹' ({1} : Set (Fin 2))) = _
    rw [he, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, h0]
    exact ENNReal.one_sub_inv_two

lemma mstep : Measurable (step X) := by
  apply Measurable.subtype_mk
  exact measurable_pi_iff.mpr fun j => (measurable_pi_apply (1+j)).comp measurable_subtype_coe

lemma mobs : Measurable obs := (Measurable.of_discrete (f := bit)).comp
  (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_subtype_coe))

lemma masses (n : ℕ) (w : Fin n → Fin 2) :
    blockMass (step X) (μ.map code) obs w = (1/2 : ℝ)^n := by
  let f : Ω → Fin n → Fin 2 := fun x i => bit (x i.val)
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (Measurable.of_discrete (f := bit)).comp (measurable_pi_apply _)
  letI : IsProbabilityMeasure (d.map bit) := Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := bit)).aemeasurable
  have hmap : μ.map f = Measure.infinitePi (fun _ : Fin n => d.map bit) := by
    have he := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => d)
      (f := fun i : Fin n => i.val) Fin.val_injective
    change μ.map (fun x : Ω => fun i : Fin n => x i.val) = _ at he
    rw [show f = (fun x : Fin n → ℕ => fun i => bit (x i)) ∘
      (fun x : Ω => fun i : Fin n => x i.val) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), he]
    exact Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)
  unfold blockMass
  rw [Measure.map_apply mcode]
  · have he : code ⁻¹' {x | ∀ i : Fin n, obs ((step X)^[i.val] x) = w i}
        =ᵐ[μ] f ⁻¹' {w} := by
      rw [eventuallyEq_set]
      filter_upwards [aeGood] with x hx
      change (∀ i : Fin n, obs ((step X)^[i.val] (code x)) = w i) ↔ f x = w
      rw [funext_iff]
      simp [obs, iterate_X, code, hx, f]
    rw [measure_congr he, ← Measure.map_apply hf (measurableSet_singleton w), hmap,
      Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
    simp_rw [Measure.map_apply (Measurable.of_discrete (f := bit)) (measurableSet_singleton _),
      bit_uniform, ENNReal.toReal_inv]
    norm_num
    rw [one_div, inv_pow]
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      (mobs.comp (mstep.iterate i.val)) measurable_const

end OMA.P_mo_496501

open OMA.P_mo_496501

theorem OMA.solution : type_of% @OMA.S_mo_496501.main := by
  refine ⟨X, μ.map code, Measure.isProbabilityMeasure_map mcode.aemeasurable, ?_, ?_, count_X, ?_⟩
  · exact (show MeasurePreserving code μ (μ.map code) from ⟨mcode, rfl⟩).ergodic_of_ergodic_semiconj esh
      mstep commute
  · intro m
    exact ⟨⟨fun i => (m+i,0), Or.inr (by intro i; simp)⟩, by simp⟩
  · have hp : periodicEntropy X = 0 := by
      unfold periodicEntropy
      rw [limsup_congr (v := fun _ => 0) ?_, limsup_const]
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [count_X n hn]
    rw [hp]
    have hle : observationEntropy (step X) (μ.map code) obs ≤ measureEntropy (step X) (μ.map code) := by
      unfold measureEntropy
      refine le_iSup_of_le (1 : ℕ) ?_
      refine le_iSup_of_le obs ?_
      exact le_iSup (fun _ : Measurable obs => observationEntropy (step X) (μ.map code) obs) mobs
    apply lt_of_lt_of_le _ hle
    unfold observationEntropy
    rw [limsup_congr (v := fun _ => ENNReal.ofReal (Real.log 2)) ?_, limsup_const]
    · exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp_rw [masses, Real.log_pow]
      simp [Fintype.card_fun, Real.log_div, Real.log_one]
      field_simp
