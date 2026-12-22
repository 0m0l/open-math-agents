import OMAStatements.S_mo_265362

noncomputable section
namespace MixedPoisson
open OMA.S_mo_265362 MeasureTheory Set Filter Metric
open scoped Topology ENNReal

def obj (G h v : Field) : ℝ := 2*(inner ℝ G v + inner ℝ h v) - ‖v‖^2

theorem upper (G h v : Field) : obj G h v ≤ ‖G+h‖^2 := by
  have H := sq_nonneg ‖(G+h)-v‖
  rw [norm_sub_sq_real,inner_add_left] at H
  unfold obj
  linarith

theorem reflect (G h v : Field) :
    obj G h v = obj G (-h) (G+G-v) + 4*inner ℝ h G := by
  simp only [obj, ← real_inner_self_eq_norm_sq, inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,inner_neg_left]
  rw [real_inner_comm G v]
  ring

variable {F : Plane → ℝ} {P : ℝ → ℝ} {G : Field}

theorem bounded (W : weak F P G) (h : Field) : BddAbove (range (score F P h)) := by
  refine ⟨‖G+h‖^2, ?_⟩
  rintro _ ⟨q,rfl⟩
  simpa only [obj,score,W.2] using upper G h (grad q)

theorem extended (W : weak F P G) (h v : Field) (hv : v ∈ closure (range grad)) :
    obj G h v ≤ optimum F P h := by
  have cont : Continuous (obj G h) := by unfold obj; fun_prop
  refine closure_minimal (t := (obj G h) ⁻¹' Iic (optimum F P h)) ?_
    (isClosed_Iic.preimage cont) hv
  rintro _ ⟨q,rfl⟩
  change obj G h (grad q) ≤ _
  have he : score F P h q ≤ optimum F P h := le_csSup (bounded W h) (mem_range_self q)
  simpa only [obj,W.2,score] using he

theorem reflectedLe (W : weak F P G) (h : Field) :
    optimum F P h ≤ optimum F P (-h) + 4*inner ℝ h G := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨q,rfl⟩
  have g : G ∈ grad.range.topologicalClosure := W.1
  have v : grad q ∈ grad.range.topologicalClosure :=
    subset_closure (mem_range_self q)
  have incl : G+G-grad q ∈ grad.range.topologicalClosure :=
    grad.range.topologicalClosure.sub_mem (grad.range.topologicalClosure.add_mem g g) v
  calc score F P h q = obj G h (grad q) := by simp only [score,obj,W.2]
       _ = _ := reflect G h (grad q)
       _ ≤ _ := by linarith [extended W (-h) (G+G-grad q) incl]

theorem responseEq (W : weak F P G) (h : Field) : response F P h = inner ℝ h G := by
  have H := reflectedLe W (-h)
  rw [neg_neg,inner_neg_left] at H
  unfold response
  linarith [reflectedLe W h]

theorem enumeration (W : weak F P G) : ∃ e : ℕ → Poly, Function.Surjective e ∧ ∀ h,
    Tendsto (best (fun i => score F P h (e i))) atTop (𝓝 (optimum F P h)) := by
  obtain ⟨e,he⟩ := exists_surjective_nat Poly
  refine ⟨e,he,fun h => ?_⟩
  let s := fun i => score F P h (e i)
  have mono : Monotone (best s) := monotone_nat_of_le_succ (fun n => le_max_left _ _)
  have major (n : ℕ) : s n ≤ best s n := by
    cases n with
    | zero => rfl
    | succ n => exact le_max_right _ _
  have scoreLe (n : ℕ) : s n ≤ optimum F P h := le_csSup (bounded W h) (mem_range_self _)
  apply tendsto_atTop_isLUB mono
  constructor
  · rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact scoreLe 0
    | succ n ih => exact max_le ih (scoreLe _)
  · intro b hb
    apply csSup_le (range_nonempty _)
    rintro _ ⟨q,rfl⟩
    obtain ⟨i,rfl⟩ := he q
    exact (major i).trans (hb (mem_range_self i))
end MixedPoisson
end

noncomputable section
namespace MixedPoisson
open OMA.S_mo_265362 MeasureTheory Set Filter Metric
open scoped Topology ENNReal
variable {F : Plane → ℝ} {P : ℝ → ℝ} {G : Field}

theorem energy (W : weak F P G) : optimum F P 0 = ‖G‖^2 := by
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨q,rfl⟩
    simpa only [obj,score,W.2,add_zero] using upper G 0 (grad q)
  · have H := extended W 0 G W.1
    simp only [obj,inner_zero_left,add_zero,real_inner_self_eq_norm_sq] at H
    linarith

theorem certificate (W : weak F P G) (q : Poly) (h : Field) :
    |response F P h - inner ℝ h (grad q)| ≤
      ‖h‖ * Real.sqrt (optimum F P 0 - score F P 0 q) := by
  have E : optimum F P 0 - score F P 0 q = ‖G-grad q‖^2 := by
    rw [energy W,score,← W.2,inner_zero_left,add_zero,norm_sub_sq_real]
    ring
  rw [E,Real.sqrt_sq (norm_nonneg _),responseEq W,← inner_sub_right]
  exact abs_real_inner_le_norm h (G-grad q)
end MixedPoisson
end

noncomputable section
namespace MixedPoisson
open OMA.S_mo_265362 MeasureTheory Set Filter Metric
open scoped Topology ENNReal
variable {F : Plane → ℝ} {P : ℝ → ℝ} {G : Field}

theorem averages (W : weak F P G) (z : Plane) (n : ℕ) :
    dataAverage F P z n = ⨍ y in box z n, G y := by
  rw [setAverage_eq]
  unfold dataAverage
  congr 1
  simp only [responseEq W,probe,L2.inner_indicatorConstLp_eq_inner_setIntegral,Complex.inner,
    map_one,mul_one,Complex.conj_I,Complex.mul_re,Complex.neg_re,
    Complex.I_re,Complex.I_im,mul_zero,zero_sub,mul_neg,mul_one,neg_neg]
  rfl

theorem limits (W : weak F P G) :
    ∀ᵐ z ∂(volume : Measure Plane), Tendsto (dataAverage F P z) atTop (𝓝 (G z)) := by
  have gl := (Lp.memLp G).locallyIntegrable (by norm_num)
  have rs : Tendsto radius atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · filter_upwards with n
      change 0 < (1/2:ℝ)^n
      positivity
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume gl 1] with z hz
  simp_rw [funext (averages W z)]
  exact hz (fun _ => z) radius rs (Eventually.of_forall fun n => by
    have H : 0 ≤ radius n := by unfold radius; positivity
    simpa [mem_closedBall] using H)

theorem tailBound {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    let b := fun m => sSup (range fun n => u (m+n))
    (∀ m, BddAbove (range fun n => u (m+n)) ∧ a ≤ b m) ∧ Antitone b ∧
      Tendsto b atTop (𝓝 a) := by
  let b := fun m => sSup (range fun n => u (m+n))
  have bt (m : ℕ) : BddAbove (range fun n => u (m+n)) :=
    hu.bddAbove_range.mono (by rintro _ ⟨n,rfl⟩; exact mem_range_self (m+n))
  have leB (m n : ℕ) : u (m+n) ≤ b m := le_csSup (bt m) (mem_range_self n)
  have low (m : ℕ) : a ≤ b m := by
    have ht : Tendsto (fun n : ℕ => m+n) atTop atTop := tendsto_atTop.2 fun k =>
      eventually_atTop.2 ⟨k,fun n hn => by omega⟩
    exact le_of_tendsto (hu.comp ht) (Eventually.of_forall (leB m))
  refine ⟨fun m => ⟨bt m,low m⟩, ?_, ?_⟩
  · intro j k hjk
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    simpa only [show j+(k-j+i) = k+i by omega] using leB j (k-j+i)
  · apply tendsto_order.mpr
    constructor
    · intro l hl
      exact Eventually.of_forall (fun n => hl.trans_le (low n))
    · intro l hl
      obtain ⟨v,hv,hlv⟩ := exists_between hl
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually_lt_const hv)
      refine eventually_atTop.2 ⟨N,fun m hm => lt_of_le_of_lt ?_ hlv⟩
      apply csSup_le (range_nonempty _)
      rintro _ ⟨n,rfl⟩
      exact (hN (m+n) (by omega)).le

end MixedPoisson
end

open OMA.S_mo_265362 MeasureTheory Set Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_265362.main := by
  intro F P G W
  refine ⟨fun h => ⟨MixedPoisson.bounded W h,MixedPoisson.responseEq W h⟩,
    ⟨MixedPoisson.energy W,MixedPoisson.certificate W⟩, ?_,MixedPoisson.enumeration W,
    MixedPoisson.averages W, ?_⟩
  · simp [load,value,mon,Finsupp.sum_single_index]
  · filter_upwards [MixedPoisson.limits W] with z hz
    exact ⟨hz,MixedPoisson.tailBound hz.norm⟩
