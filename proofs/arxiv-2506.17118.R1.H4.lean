import OMAReductions.R_arxiv_2506_17118_R1
import Mathlib

/-!
Select a fixed set of columns. Fractionally weight each row according
to the sign of its normalized sum and round to an optimal k-subset.
This gives a positive limit lower bound using two weak laws only.
-/

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology Classical

private theorem step1 : ∀ n k : ℕ, 0 < k → k ≤ n → ∀ g : ℝ, 0 < g →
    2*g ≤ (k:ℝ) / n → (k:ℝ) / n ≤ 1 - 2*g → ∀ x : Fin n → ℝ,
    ∃ I : Finset (Fin n), I.card = k ∧
      g * (∑ i, |x i|) - |∑ i, x i| ≤ ∑ i ∈ I, x i := by
  intro n k hk hn g hg hlo hhi x
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hs : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨I,hi,hmax⟩ := S.exists_max_image (fun I => ∑ i ∈ I, x i) hs
  have hic := (mem_powersetCard.mp hi).2
  obtain ⟨a,ha,hmin⟩ := I.exists_min_image x (card_pos.mp (hic.symm ▸ hk))
  have outside (j : Fin n) (hj : j ∉ I) : x j ≤ x a := by
    have mem : insert j (I.erase a) ∈ S := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_insert_of_notMem (fun h => hj (mem_erase.mp h).2),card_erase_of_mem ha,hic]
      omega
    have h := hmax _ mem
    rw [sum_insert (fun h => hj (mem_erase.mp h).2)] at h
    linarith only [h,sum_erase_add I x ha]
  let s (i : Fin n) := if 0 ≤ x i then g else -g
  have hsg (i) : -g ≤ s i ∧ s i ≤ g := by unfold s; split <;> constructor <;> linarith
  let b := ((k:ℝ) - ∑ i, s i) / n
  have hb : g ≤ b ∧ b ≤ 1 - g := by
    have hu : ∑ i, s i ≤ (n:ℝ)*g := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hsg i).2)
    have hl : (n:ℝ)*(-g) ≤ ∑ i, s i := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hsg i).1)
    exact ⟨(le_div_iff₀ hn').mpr (by linarith only [(le_div_iff₀ hn').mp hlo,hu]),
      (div_le_iff₀ hn').mpr (by linarith only [(div_le_iff₀ hn').mp hhi,hl])⟩
  let w (i) := b + s i
  have mass : (∑ i, w i) = (k:ℝ) := by
    simp only [w,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,b]
    field_simp
    ring
  have best : ∑ i, w i * (x i - x a) ≤ ∑ i ∈ I, (x i - x a) := by
    rw [← univ_inter I,← sum_ite_mem]
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ I
    · rw [if_pos h]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hmin _ h)) (by unfold w; linarith [(hsg i).2])
    · rw [if_neg h]
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold w; linarith [(hsg i).1])
        (sub_nonpos.mpr (outside _ h))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,sum_const,hic,nsmul_eq_mul] at best
  have eq (i) : w i * x i = b * x i + g * |x i| := by
    unfold w s
    split
    · rename_i h
      rw [abs_of_nonneg h]; ring
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]; ring
  simp only [eq,sum_add_distrib,← mul_sum] at best
  have hh : |b * ∑ i, x i| ≤ |∑ i, x i| := by
    rw [abs_mul,abs_of_nonneg (hg.le.trans hb.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact ⟨I,hic,by linarith only [best,hh,neg_le_abs (b * ∑ i, x i)]⟩


private theorem step2 : ∀ n k : ℕ, 0 < k → k ≤ n → ∀ A : GaussianMatrix n,
    ∀ I J : Finset (Fin n), I.card = k → J.card = k → ∀ b : ℝ, 0 ≤ b →
    (n:ℝ) * b ≤ (∑ i ∈ I, (∑ j ∈ J, A (i,j)) / Real.sqrt k) →
    b ≤ Real.sqrt n * largestAverage k A := by
  intro n k hk hn A I J hi hj b hb h
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  let f (z : Finset (Fin n) × Finset (Fin n)) :=
    (∑ i ∈ z.1, ∑ j ∈ z.2, A (i,j)) / (k:ℝ)^2
  have le : f (I,J) ≤ largestAverage k A := by
    unfold largestAverage
    refine le_csSup ?_ ⟨I,J,hi,hj,rfl⟩
    refine (Set.finite_range f).bddAbove.mono ?_
    rintro _ ⟨s,t,_,_,rfl⟩
    exact ⟨(s,t),rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _))
  change b ≤ Real.sqrt n * ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k:ℝ)^2)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← sum_div] at h
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
  have h' := (le_div_iff₀ (Real.sqrt_pos.mpr hkp)).mp
    ((mul_le_mul_of_nonneg_right hkn hb).trans h)
  calc
    _ = Real.sqrt k * ((k:ℝ) * b * Real.sqrt k) := by
      rw [← mul_assoc, mul_right_comm, Real.mul_self_sqrt hkp.le]
      ring
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hkn) h' (by positivity) (Real.sqrt_nonneg _)


private theorem step3 : ∀ n : ℕ, ∀ J : Finset (Fin n), 0 < J.card →
    let X (i : Fin n) (A : GaussianMatrix n) := (∑ j ∈ J, A (i,j)) / Real.sqrt J.card
    (∀ i, HasLaw (X i) (gaussianReal 0 1) (standardLaw n)) ∧
      Pairwise (fun i j => IndepFun (X i) (X j) (standardLaw n)) := by
  intro n J hj X
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have mf (z) : Measurable (f z) := measurable_pi_apply _
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  constructor
  · intro i
    have r : iIndepFun (fun j => f (i,j)) (standardLaw n) :=
      indep.precomp (g := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
    have add (s : Finset (Fin n)) :
        (standardLaw n).map (∑ j ∈ s, f (i,j)) = gaussianReal 0 (s.card : ℝ≥0) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var]
        change (standardLaw n).map (fun _ => (0:ℝ)) = _
        simpa only [this.measure_univ,one_smul] using Measure.map_const (standardLaw n) (0:ℝ)
      | @insert j s hj ih =>
        rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
        have e : (standardLaw n).map (f (i,j)) = gaussianReal 0 1 :=
          (measurePreserving_eval (α := fun _ => ℝ)
            (fun _ : Fin n × Fin n => gaussianReal 0 1) (i,j)).map_eq
        rw [add_comm]
        simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
          (r.indepFun_finsetSum_of_notMem (fun _ => mf _) hj) ih e
    have law : HasLaw (fun A : GaussianMatrix n => ∑ j ∈ J, A (i,j))
        (gaussianReal 0 J.card) (standardLaw n) := by
      have he : (fun A : GaussianMatrix n => ∑ j ∈ J, A (i,j)) = ∑ j ∈ J, f (i,j) := by
        funext A
        simp [f]
      exact ⟨(Finset.measurable_sum J fun j _ => mf (i,j)).aemeasurable,by rw [he]; exact add J⟩
    have v : NNReal.mk ((Real.sqrt (J.card:ℝ))^2) (sq_nonneg _) = J.card := by
      ext
      simp [Real.sq_sqrt]
    have h := gaussianReal_div_const law (Real.sqrt J.card)
    rw [zero_div,v,div_self (by positivity)] at h
    exact h
  · let row (i : Fin n) := Finset.univ.filter (fun z : Fin n × Fin n => z.1 = i)
    let sumRow (i : Fin n) (y : row i → ℝ) :=
      (∑ j ∈ J, y ⟨(i,j),by simp [row]⟩) / Real.sqrt J.card
    have ms (i) : Measurable (sumRow i) := by unfold sumRow; fun_prop
    intro i j h
    have dis : Disjoint (row i) (row j) := by
      apply disjoint_left.mpr
      intro z hi hj
      exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    exact (indep.indepFun_finset _ _ dis mf).comp (ms i) (ms j)


private theorem step4 : ∃ d : ℝ, 0 < d ∧ ∀ X : (n : ℕ) → Fin n → GaussianMatrix n → ℝ,
    (∀ᶠ n in atTop, (∀ i, HasLaw (X n i) (gaussianReal 0 1) (standardLaw n)) ∧
      Pairwise (fun i j => IndepFun (X n i) (X n j) (standardLaw n))) →
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => standardLaw n {A |
      (∑ i, |X n i A|) < (n:ℝ) * d ∨ (n:ℝ) * δ < |∑ i, X n i A|}) atTop (𝓝 0) := by
  let μ := gaussianReal 0 1
  have lp : MemLp (id : ℝ → ℝ) 2 μ := IsGaussian.memLp_id _ _ (by norm_num)
  let m := ∫ x : ℝ, |x| ∂μ
  have pos : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg (fun _ => abs_nonneg _)) ?_
    intro h
    have hz : (fun x : ℝ => |x|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
        (lp.abs.integrable (by norm_num))).mp h.symm
    have eq : (id : ℝ → ℝ) =ᵐ[μ] 0 := hz.mono fun _ hx => abs_eq_zero.mp hx
    have he := variance_congr eq
    rw [variance_zero] at he
    unfold μ at he
    rw [variance_id_gaussianReal] at he
    norm_num at he
  refine ⟨m/2,half_pos pos,?_⟩
  intro X hx δ hδ
  have weak (u : ℝ → ℝ) (hu : Measurable u) (hp : MemLp u 2 μ) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n => standardLaw n {A |
        (n:ℝ)*b ≤ |(∑ i, u (X n i A)) - (n:ℝ)*(∫ x, u x ∂μ)|}) atTop (𝓝 0) := by
    have hv := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (variance u μ / b^2))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [ENNReal.ofReal_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hx,eventually_gt_atTop 0] with n hn hn'
    have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
    let Y (i : Fin n) := u ∘ X n i
    have hy (i) : MemLp (Y i) 2 (standardLaw n) := by
      apply (memLp_map_measure_iff hu.aestronglyMeasurable (hn.1 i).aemeasurable).mp
      rw [(hn.1 i).map_eq]
      exact hp
    have hyi (i) : (∫ x, Y i x ∂standardLaw n) = ∫ x, u x ∂μ :=
      (hn.1 i).integral_comp hu.aestronglyMeasurable
    have hyv (i) : variance (Y i) (standardLaw n) = variance u μ := by
      unfold Y
      rw [← variance_map hu.aemeasurable (hn.1 i).aemeasurable,(hn.1 i).map_eq]
    have av : (∫ A, ∑ i, Y i A ∂standardLaw n) = (n:ℝ)*(∫ x, u x ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
      simp [hyi]
    have v : variance (fun A => ∑ i, Y i A) (standardLaw n) = (n:ℝ)*variance u μ := by
      have eq : (fun A => ∑ i, Y i A) = ∑ i, Y i := by ext; simp
      rw [eq,IndepFun.variance_sum (fun i _ => hy i) (fun i _ j _ h =>
        (hn.2 h).comp hu hu)]
      simp [hyv]
    have bound := meas_ge_le_variance_div_sq
      (memLp_finsetSum univ (fun i _ => hy i)) (show 0 < (n:ℝ)*b by positivity)
    rw [av,v,show (n:ℝ)*variance u μ / ((n:ℝ)*b)^2 = variance u μ / b^2 / n by
      have hnp : 0 < (n:ℝ) := by exact_mod_cast hn'
      field_simp] at bound
    exact bound
  have p := weak (fun x => |x|) measurable_id.abs lp.abs (m/2) (half_pos pos)
  have q := weak id measurable_id lp δ hδ
  have both := p.add q
  rw [zero_add] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono
  intro A h
  rcases h with h|h
  · apply Or.inl
    change (n:ℝ)*(m/2) ≤ |(∑ i, |X n i A|) - (n:ℝ)*m|
    apply le_trans _ (neg_le_abs _)
    linarith only [h]
  · apply Or.inr
    have z : (∫ x, id x ∂μ) = 0 := integral_id_gaussianReal
    change (n:ℝ)*δ ≤ |(∑ i, X n i A) - (n:ℝ)*(∫ x, id x ∂μ)|
    rw [z,mul_zero,sub_zero]
    exact h.le

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1.H4 := by
  have select := step1
  have scale := step2
  have law := step3
  have weak := step4
  intro α ha hb
  let k (n : ℕ) := ⌊α * (n:ℝ)⌋₊
  have hk (n) : k n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  have ex (n) : ∃ J : Finset (Fin n), J.card = k n := by
    have h : ((univ : Finset (Fin n)).powersetCard (k n)).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using hk n)
    obtain ⟨J,hJ⟩ := h
    exact ⟨J,(mem_powersetCard.mp hJ).2⟩
  choose J hj using ex
  let g := min α (1-α) / 4
  have hg : 0 < g := div_pos (lt_min ha (by linarith)) (by norm_num)
  have good : ∀ᶠ n : ℕ in atTop, 0 < k n ∧ 2*g ≤ (k n:ℝ) / n ∧ (k n:ℝ) / n ≤ 1 - 2*g := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/α)),
      eventually_gt_atTop 0] with n hl hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    have h1 : α/2 ≤ (k n:ℝ) / n := by
      apply (le_div_iff₀ hnr).mpr
      have h := Nat.lt_floor_add_one (α * (n:ℝ))
      unfold k
      linarith [(div_le_iff₀ ha).mp hl]
    have h2 : (k n:ℝ) / n ≤ α :=
      (div_le_iff₀ hnr).mpr (Nat.floor_le (by positivity))
    have h3 := min_le_left α (1-α)
    have h4 := min_le_right α (1-α)
    refine ⟨?_,by unfold g; linarith,by unfold g; linarith⟩
    have hpos := (lt_div_iff₀ hnr).mp ((half_pos ha).trans_le h1)
    rw [zero_mul] at hpos
    exact_mod_cast hpos
  let X (n : ℕ) (i : Fin n) (A : GaussianMatrix n) :=
    (∑ j ∈ J n, A (i,j)) / Real.sqrt (k n)
  obtain ⟨d,hd,h⟩ := weak
  let b := g*d/2
  have hp : 0 < b := by unfold b; positivity
  refine ⟨b,hp,?_⟩
  have w := h X (by
    filter_upwards [good] with n hn
    have hl := law n (J n) (by rw [hj]; exact hn.1)
    rw [hj] at hl
    exact hl) b hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [good] with n hn
  apply measure_mono
  intro A hA
  by_contra bad
  change ¬ ((∑ i, |X n i A|) < (n:ℝ)*d ∨ (n:ℝ)*b < |∑ i, X n i A|) at bad
  push Not at bad
  obtain ⟨h1,h2⟩ := bad
  obtain ⟨I,hi,hs⟩ := select n _ hn.1 (hk n) g hg hn.2.1 hn.2.2 (fun i => X n i A)
  apply (not_lt_of_ge (scale n _ hn.1 (hk n) A I (J n) hi (hj n) b hp.le ?_)) hA
  apply le_trans _ hs
  calc
    _ = g * ((n:ℝ) * d) - (n:ℝ) * b := by unfold b; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left h1 hg.le) h2
