import OMAStatements.S_finance_exchangeable_negative_association

/-!
# A negatively associated joint mix without an exchangeable NA realization

The first eight rows have weight 3 and the last four have weight 1.
Each marginal has masses (13,7,2,6)/28 at (0,1,3,6). The sum is 7.
A finite upper-set check proves negative association. Under exchangeability
each pair could be zero and each pair could be simultaneously at least 3.
These two events on disjoint pairs cannot occur together, contradicting NA.
-/

open OMA.S_finance_exchangeable_negative_association
open MeasureTheory
open scoped ENNReal NNReal

namespace FourMix

abbrev Row := Fin 12
abbrev Col := Fin 4
abbrev Space := Col → ℝ

def data : Row → Col → ℕ :=
  ![![0,0,1,6], ![0,0,6,1], ![0,1,6,0], ![0,6,1,0],
    ![1,0,0,6], ![1,6,0,0], ![6,0,0,1], ![6,1,0,0],
    ![0,3,1,3], ![1,3,0,3], ![3,0,3,1], ![3,1,3,0]]

def wt (i : Row) : ℕ := if i.val < 8 then 3 else 1

def row (i : Row) : Space := fun j => (data i j : ℝ)

def code : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => Nat.bit (b 0) (code fun i => b i.succ)

def below (A : Finset Col) (i j : Row) : Bool :=
  decide (∀ k ∈ A, data i k ≤ data j k)

/-- Traverse the rows in descending order, recording the upper and lower closures
of all decisions so far. Branch only if the next bit is still free. -/
def explore (A : Finset Col) : ℕ → ℕ → ℕ → List ℕ
  | 0, yes, _ => [yes]
  | n+1, yes, no =>
    if (yes ||| no).testBit n then explore A n yes no
    else if h : n < 12 then
      explore A n (yes ||| code (below A ⟨n,h⟩)) no ++
      explore A n yes (no ||| code (fun j => below A j ⟨n,h⟩))
    else []

def ups (A : Finset Col) := explore A 12 0 0

def mass (s : ℕ) : ℕ :=
  (if s.testBit 0 then 3 else 0) +
  (if s.testBit 1 then 3 else 0) +
  (if s.testBit 2 then 3 else 0) +
  (if s.testBit 3 then 3 else 0) +
  (if s.testBit 4 then 3 else 0) +
  (if s.testBit 5 then 3 else 0) +
  (if s.testBit 6 then 3 else 0) +
  (if s.testBit 7 then 3 else 0) +
  (if s.testBit 8 then 1 else 0) +
  (if s.testBit 9 then 1 else 0) +
  (if s.testBit 10 then 1 else 0) +
  (if s.testBit 11 then 1 else 0)

def verify (A : Finset Col) : Bool :=
  let upper := ups A
  let lower := ups Aᶜ
  upper.all fun a => lower.all fun b => decide (28 * mass (a &&& b) ≤ mass a * mass b)

set_option maxHeartbeats 4000000 in
lemma checked : ∀ A : Finset Col, verify A = true := by decide +kernel
lemma bitCode {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    (code b).testBit j.val = b j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      rw [code, Fin.val_succ, Nat.testBit_bit_succ]
      exact ih _ _

def Upper (A : Finset Col) (s : Set Row) : Prop :=
  ∀ i j, (∀ k ∈ A, data i k ≤ data j k) → i ∈ s → j ∈ s

lemma exploreComplete {A : Finset Col} {s : Set Row} (hs : Upper A s)
    {n : ℕ} (hn : n ≤ 12) {yes no : ℕ}
    (hy : ∀ i : Row, yes.testBit i.val → i ∈ s)
    (hno : ∀ i : Row, no.testBit i.val → i ∉ s)
    (hknown : ∀ i : Row, n ≤ i.val → yes.testBit i.val ∨ no.testBit i.val) :
    ∃ x ∈ explore A n yes no, ∀ i : Row, x.testBit i.val ↔ i ∈ s := by
  induction n generalizing yes no with
  | zero =>
    refine ⟨yes, by simp [explore], fun i => ⟨hy i,fun hi => ?_⟩⟩
    exact (hknown i (Nat.zero_le _)).resolve_right (fun h => hno i h hi)
  | succ n ih =>
    have hn' : n < 12 := hn
    let i : Row := ⟨n,hn'⟩
    rw [explore, dif_pos hn']
    by_cases h : (yes ||| no).testBit n = true
    · rw [if_pos h]
      refine ih hn'.le hy hno ?_
      intro j hj
      rcases eq_or_lt_of_le hj with eq | lt
      · rw [← eq]
        simpa only [Nat.testBit_lor, Bool.or_eq_true] using h
      · exact hknown j lt
    rw [if_neg h]
    by_cases hi : i ∈ s
    · let y := yes ||| code (below A i)
      have hy' (j : Row) : y.testBit j.val → j ∈ s := by
        simp only [y,Nat.testBit_lor,Bool.or_eq_true,bitCode]
        rintro (hj|hj)
        · exact hy j hj
        · exact hs i j (of_decide_eq_true hj) hi
      have hk (j : Row) (hj : n ≤ j.val) : y.testBit j.val ∨ no.testBit j.val := by
        simp only [y,Nat.testBit_lor,Bool.or_eq_true,bitCode]
        rcases eq_or_lt_of_le hj with eq | lt
        · have e : i = j := Fin.ext eq
          exact Or.inl (Or.inr (by simp [below,e]))
        · exact (hknown j lt).imp Or.inl id
      obtain ⟨x,hx,hrep⟩ := ih hn'.le hy' hno hk
      exact ⟨x,List.mem_append.mpr (Or.inl hx),hrep⟩
    · let z := no ||| code (fun j => below A j i)
      have hno' (j : Row) : z.testBit j.val → j ∉ s := by
        simp only [z,Nat.testBit_lor,Bool.or_eq_true,bitCode]
        rintro (hj|hj)
        · exact hno j hj
        · exact fun hjs => hi (hs j i (of_decide_eq_true hj) hjs)
      have hk (j : Row) (hj : n ≤ j.val) : yes.testBit j.val ∨ z.testBit j.val := by
        simp only [z,Nat.testBit_lor,Bool.or_eq_true,bitCode]
        rcases eq_or_lt_of_le hj with eq | lt
        · have e : i = j := Fin.ext eq
          exact Or.inr (Or.inr (by simp [below,e]))
        · exact (hknown j lt).imp id Or.inl
      obtain ⟨x,hx,hrep⟩ := ih hn'.le hy hno' hk
      exact ⟨x,List.mem_append.mpr (Or.inr hx),hrep⟩

lemma upComplete {A : Finset Col} {s : Set Row} (hs : Upper A s) :
    ∃ x ∈ ups A, ∀ i : Row, x.testBit i.val ↔ i ∈ s :=
  exploreComplete hs (le_refl 12) (by simp) (by simp) (fun j hj => False.elim (Nat.not_le.mpr j.isLt hj))

lemma massEval (s : ℕ) :
    mass s = ∑ i : Row, if s.testBit i.val then wt i else 0 := by
  simp only [mass, Row, wt, Fin.sum_univ_succ]
  simp
  omega


noncomputable section

def inc (A : Finset Col) (f : Row → ℝ) : Prop :=
  ∀ i j, (∀ k ∈ A, data i k ≤ data j k) → f i ≤ f j

def ind (s : Set Row) : Row → ℝ := s.indicator (fun _ => 1)

def tot (f : Row → ℝ) : ℝ := ∑ i, (wt i : ℝ) * f i

def cov (f g : Row → ℝ) : ℝ := 28 * tot (fun i => f i * g i) - tot f * tot g

lemma tot_ind {s : Set Row} {x : ℕ} (hx : ∀ i : Row, x.testBit i.val ↔ i ∈ s) :
    tot (ind s) = (mass x : ℝ) := by
  rw [massEval, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp [ind,h,(hx i).mpr h]
  · have h' := (hx i).not.mpr h
    simp [ind,h,h']

lemma cov_ind {A : Finset Col} {s t : Set Row} (hs : Upper A s) (ht : Upper Aᶜ t) :
    cov (ind s) (ind t) ≤ 0 := by
  obtain ⟨a,ha,hma⟩ := upComplete hs
  obtain ⟨b,hb,hmb⟩ := upComplete ht
  have k : 28 * mass (a &&& b) ≤ mass a * mass b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (checked A) a ha) b hb)
  have hm : ∀ i : Row, (a &&& b).testBit i.val ↔ i ∈ (s ∩ t) := by
    intro i
    rw [Nat.testBit_land, Bool.and_eq_true, hma, hmb, Set.mem_inter_iff]
  have he : (fun i => ind s i * ind t i) = ind (s ∩ t) := by
    ext i
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [ind,hi,hj]
  rw [cov, he, tot_ind hma, tot_ind hmb, tot_ind hm, sub_nonpos]
  exact_mod_cast k

lemma cov_comm (f g : Row → ℝ) : cov f g = cov g f := by
  simp only [cov, mul_comm]

lemma cov_const (g : Row → ℝ) (c : ℝ) : cov (fun _ => c) g = 0 := by
  have hw : (∑ i : Row, (wt i : ℝ)) = 28 := by
    exact_mod_cast (show (∑ i : Row, wt i) = 28 by decide)
  have ht : tot (fun _ => c) = 28*c := by rw [tot, ← Finset.sum_mul,hw]
  have hs : tot (fun i => c*g i) = c * tot g := by
    rw [tot,tot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [cov,ht,hs]
  ring

lemma cov_step (g f h : Row → ℝ) (c : ℝ) :
    cov (fun i => f i + c*h i) g = cov f g + c*cov h g := by
  have tstep (u v : Row → ℝ) : tot (fun i => u i + c*v i) = tot u + c*tot v := by
    rw [tot,tot,tot,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he : (fun i => (f i + c*h i)*g i) =
      fun i => f i*g i + c*(h i*g i) := by funext i; ring
  rw [cov, he, tstep, tstep, cov, cov]
  ring

/-- Induct on the set of levels of f. Replace its maximum by the next level
and add a nonnegative multiple of the upper-level indicator. -/
lemma lift_levels {A : Finset Col} {g : Row → ℝ}
    (h : ∀ s, Upper A s → cov (ind s) g ≤ 0) (f : Row → ℝ) (hf : inc A f) :
    cov f g ≤ 0 := by
  classical
  suffices aux : ∀ D : Finset ℝ, ∀ u : Row → ℝ, inc A u →
      (∀ i, u i ∈ D) → cov u g ≤ 0 from
    aux (Finset.univ.image f) f hf (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro u hu hv
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image D id ⟨_,hv 0⟩
    by_cases hne : (D.erase a).Nonempty
    · obtain ⟨b,hb,hnext⟩ := Finset.exists_max_image _ id hne
      let v : Row → ℝ := fun i => min (u i) b
      have hv' : ∀ i, v i ∈ D.erase a := by
        intro i
        by_cases eq : u i = a
        · simpa only [v,eq,min_eq_right (show b ≤ a from hmax b (Finset.mem_of_mem_erase hb))]
            using hb
        · have hi := Finset.mem_erase.mpr ⟨eq,hv i⟩
          simpa only [v,min_eq_left (show u i ≤ b from hnext _ hi)] using hi
      have hvc : cov v g ≤ 0 := ih _ (Finset.erase_ssubset ha) v
        (fun i j hij => min_le_min (hu i j hij) le_rfl) hv'
      let S := {i | a ≤ u i}
      have hs : Upper A S := fun i j hij hia => le_trans hia (hu i j hij)
      have e : u = fun i => v i + (a-b)*ind S i := by
        funext i
        by_cases eq : u i = a
        · have hs' : i ∈ S := eq.ge
          have hba : b ≤ a := hmax b (Finset.mem_of_mem_erase hb)
          simp only [v,eq,min_eq_right hba,ind,Set.indicator_of_mem hs']
          ring
        · have hl : u i < a := lt_of_le_of_ne (hmax _ (hv i)) eq
          have hs' : i ∉ S := not_le.mpr hl
          have hl' : u i ≤ b := hnext _ (Finset.mem_erase.mpr ⟨eq,hv i⟩)
          simp only [v,min_eq_left hl',ind,Set.indicator_of_notMem hs',mul_zero,add_zero]
      rw [e,cov_step]
      exact add_nonpos hvc (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hmax b (Finset.mem_of_mem_erase hb))) (h S hs))
    · have e : u = fun _ => a := by
        funext i
        exact by_contra fun hi => hne ⟨_, Finset.mem_erase.mpr ⟨hi,hv i⟩⟩
      rw [e,cov_const]

lemma nonpos {A : Finset Col} (f g : Row → ℝ) (hf : inc A f) (hg : inc Aᶜ g) :
    cov f g ≤ 0 := by
  apply lift_levels _ f hf
  intro s hs
  rw [cov_comm]
  apply lift_levels _ g hg
  intro t ht
  rw [cov_comm]
  exact cov_ind hs ht

end

noncomputable section

def weight (i : Row) : ℝ≥0∞ := (wt i : ℝ≥0∞) * (28 : ℝ≥0∞)⁻¹

def μ : Measure Space := ∑ i : Row, weight i • Measure.dirac (row i)

def F : Measure ℝ := μ.map (fun x => x 0)

lemma wt_sum : (∑ i : Row, wt i) = 28 := by decide

instance μprob : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  simp only [weight,← Finset.sum_mul,← Nat.cast_sum,wt_sum]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma Fprob : IsProbabilityMeasure F :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply 0).aemeasurable

lemma rowSum (i : Row) : ∑ j, row i j = 7 := by
  have h : ∀ i : Row, ∑ j, data i j = 7 := by decide
  unfold row
  exact_mod_cast h i

lemma almostRows (p : Space → Prop) (hp : ∀ i, p (row i)) : ∀ᵐ x ∂μ, p x := by
  rw [ae_iff, μ,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply,Set.indicator_of_notMem (by simpa using hp i)]
  exact smul_zero _

lemma F_apply (s : Set ℝ) (hs : MeasurableSet s) :
    F s = ∑ i : Row, weight i * s.indicator 1 (row i 0) := by
  rw [F, Measure.map_apply (measurable_pi_apply 0) hs, μ,Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.smul_apply,Measure.dirac_apply,smul_eq_mul]
    by_cases hi : row i 0 ∈ s <;> simp [hi]

set_option maxHeartbeats 600000 in
lemma marginal (j : Col) : μ.map (fun x => x j) = F := by
  ext s hs
  rw [F_apply s hs, Measure.map_apply (measurable_pi_apply j) hs, μ,Measure.finsetSum_apply]
  trans ∑ i : Row, weight i * s.indicator 1 (row i j)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply,Measure.dirac_apply,smul_eq_mul]
    by_cases hi : row i j ∈ s <;> simp [hi]
  · fin_cases j <;> norm_num [Row, Fin.sum_univ_succ, weight, wt, row, data, Col] <;> ac_rfl

lemma joint : IsJointMix F μ :=
  ⟨inferInstance, marginal, 7, almostRows _ rowSum⟩

lemma int_atom (i : Row) (f : Space → ℝ) :
    Integrable f (weight i • Measure.dirac (row i)) :=
  (integrable_dirac (by finiteness)).smul_measure (by unfold weight; finiteness)

lemma integral_μ (f : Space → ℝ) :
    (∫ x, f x ∂μ) = tot (fun i => f (row i)) / 28 := by
  rw [μ,integral_finsetSum_measure (fun i _ => int_atom i f),tot,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac,smul_eq_mul,weight]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  ring

lemma increasing {A B : Finset Col} (h : A ⊆ B)
    (f : (A → ℝ) → ℝ) (hf : Monotone f) :
    inc B (fun i => f fun j => row i j) := by
  intro i j hij
  apply hf
  intro k
  exact Nat.cast_le.mpr (hij _ (h k.2))

lemma negativelyAssociated : IsNA μ := by
  intro A B _ _ dis f g hf hg _ _
  have hsub : B ⊆ Aᶜ := fun _ ha => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis.symm ha)
  have h := nonpos _ _ (increasing (Finset.Subset.refl A) f hf) (increasing hsub g hg)
  rw [integral_μ,integral_μ,integral_μ]
  unfold cov at h
  linarith only [h]

end

noncomputable section

def vals : Set ℝ := {0,1,3,6}

lemma membership (x : ℝ) : x ∈ vals ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 6 := by
  simp [vals]

lemma F_supported : ∀ᵐ y ∂F, y ∈ vals := by
  apply (ae_map_iff (measurable_pi_apply (0 : Col)).aemeasurable
    (by change MeasurableSet vals; unfold vals; measurability)).2
  apply almostRows
  intro i
  fin_cases i <;> norm_num [row,data,vals]

lemma positiveAtom (i : Row) : 0 < F {row i 0} := by
  rw [F_apply _ (measurableSet_singleton _)]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j : Row =>
    weight j * ({row i 0} : Set ℝ).indicator 1 (row j 0))
    (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [Set.indicator_of_mem (Set.mem_singleton _)]
  simp only [Pi.one_apply,mul_one,weight]
  have h : 0 < wt i := by unfold wt; split <;> decide
  exact ENNReal.mul_pos (by exact_mod_cast h.ne') (by simp)

lemma F_three : 0 < F {3} := by
  have h := positiveAtom 10
  norm_num [row,data] at h
  exact h

lemma F_six : 0 < F {6} := by
  have h := positiveAtom 6
  norm_num [row,data] at h
  exact h

lemma F_int : Integrable (fun x : ℝ => x) F := by
  apply (integrable_map_measure (μ := μ) (g := fun y : ℝ => y) measurable_id.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mpr
  rw [μ,integrable_finsetSum_measure]
  exact fun i _ => int_atom i _

lemma F_mean : (∫ y, y ∂F) = (7 : ℝ) / 4 := by
  have h := integral_map (μ := μ) (f := fun y : ℝ => y)
    (measurable_pi_apply (0 : Col)).aemeasurable measurable_id.aestronglyMeasurable
  refine h.trans ?_
  rw [integral_μ]
  norm_num [tot, Row, Fin.sum_univ_succ, wt, row, data]

variable {ν : Measure Space}

lemma supp (hm : IsJointMix F ν) : ∀ᵐ x ∂ν, ∀ i, x i ∈ vals := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [hm.2.1 i]
  exact F_supported

lemma fixedSum (hm : IsJointMix F ν) :
    ∀ᵐ x ∂ν, x 0 + x 1 + x 2 + x 3 = 7 := by
  have := hm.1
  obtain ⟨c,hc⟩ := hm.2.2
  have e : (∫ x, ∑ i, x i ∂ν) = c :=
    (integral_congr_ae hc).trans (by simp)
  have hi (i : Col) : Integrable (fun x => x i) ν := by
    apply (integrable_map_measure (g := fun y : ℝ => y)
      measurable_id.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
    rw [hm.2.1 i]
    exact F_int
  have he (i : Col) : (∫ x, x i ∂ν) = (7 : ℝ) / 4 := by
    have h := integral_map (μ := ν) (f := fun y : ℝ => y)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    rw [hm.2.1 i, F_mean] at h
    exact h.symm
  rw [integral_finsetSum (μ := ν) (Finset.univ : Finset Col) (f := fun (i : Col) (x : Space) => x i) (fun i _ => hi i)] at e
  simp_rw [he] at e
  norm_num [Col] at e
  filter_upwards [hc] with x hx
  simp only [Fin.sum_univ_four] at hx
  linarith

lemma occurs (hm : IsJointMix F ν) {c : ℝ} (hc : 0 < F {c})
    (p : Space → Prop) (hp : ∀ᵐ x ∂ν, p x) :
    ∃ x, p x ∧ x 0 = c := by
  by_contra! h
  rw [← hm.2.1 0, Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)] at hc
  have hn : ∀ᵐ x ∂ν, x 0 ≠ c := hp.mono h
  rw [ae_iff] at hn
  simp only [not_not] at hn
  exact hc.ne' hn

lemma twoPerm (a b i j : Col) (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm Col, σ a = i ∧ σ b = j := by
  let e := Equiv.swap a i
  have ha : e a = i := Equiv.swap_apply_left _ _
  have hb : e b ≠ i := fun h => hab (e.injective (ha.trans h.symm))
  refine ⟨e.trans (Equiv.swap (e b) j), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (e b) j (e a) = i
  rw [ha,Equiv.swap_apply_of_ne_of_ne hb.symm hij]

lemma allPairs (he : IsExchangeable ν) {a b : Col} (hab : a ≠ b)
    (P : ℝ → ℝ → Prop) (hp : ∀ᵐ x ∂ν, P (x a) (x b)) :
    ∀ᵐ x ∂ν, ∀ i j, i ≠ j → P (x i) (x j) := by
  simp only [ae_all_iff]
  intro i j hij
  obtain ⟨σ,ha,hb⟩ := twoPerm a b i j hab hij
  have h : ∀ᵐ x ∂ν.map (fun x => x ∘ σ), P (x a) (x b) := by rw [he]; exact hp
  have hm : Measurable (fun x : Space => x ∘ σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  simpa only [Function.comp_apply,ha,hb] using ae_of_ae_map hm.aemeasurable h

end

noncomputable section

variable {ν : Measure Space}

def high : Set Space := {x | 3 ≤ x 0 ∧ 3 ≤ x 1}
def low : Set Space := {x | x 2 ≤ 0 ∧ x 3 ≤ 0}

lemma highMeas : MeasurableSet high :=
  (measurableSet_le measurable_const (measurable_pi_apply _)).inter
    (measurableSet_le measurable_const (measurable_pi_apply _))

lemma lowMeas : MeasurableSet low :=
  (measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)

lemma highPos (hm : IsJointMix F ν) (he : IsExchangeable ν) : ν high ≠ 0 := by
  intro hz
  have hp : ∀ᵐ x ∂ν, ¬ (3 ≤ x 0 ∧ 3 ≤ x 1) := by
    rw [ae_iff]
    simpa only [not_not,high] using hz
  have ha := allPairs he (show (0 : Col) ≠ 1 by decide) (fun a b => ¬ (3 ≤ a ∧ 3 ≤ b)) hp
  obtain ⟨x,⟨ha',hs,ht⟩,hx⟩ := occurs hm F_three _ (ha.and ((supp hm).and (fixedSum hm)))
  have h (i : Col) (hi : (0 : Col) ≠ i) : x i ≤ 1 := by
    have hni : ¬ 3 ≤ x i := fun h => ha' 0 i hi ⟨hx.ge,h⟩
    rcases (membership _).mp (hs i) with e|e|e|e <;> linarith
  linarith [h 1 (by decide),h 2 (by decide),h 3 (by decide)]

lemma lowPos (hm : IsJointMix F ν) (he : IsExchangeable ν) : ν low ≠ 0 := by
  intro hz
  have hp : ∀ᵐ x ∂ν, ¬ (x 2 ≤ 0 ∧ x 3 ≤ 0) := by
    rw [ae_iff]
    simpa only [not_not,low] using hz
  have ha := allPairs he (show (2 : Col) ≠ 3 by decide) (fun a b => ¬ (a ≤ 0 ∧ b ≤ 0)) hp
  obtain ⟨x,⟨ha',hs,ht⟩,hx⟩ := occurs hm F_six _ (ha.and ((supp hm).and (fixedSum hm)))
  have h (i : Col) : x i = 0 ∨ 1 ≤ x i := by
    rcases (membership _).mp (hs i) with e|e|e|e
    · exact Or.inl e
    all_goals right; linarith
  rcases h 1 with a|a <;> rcases h 2 with b|b <;> rcases h 3 with c|c
  · exact ha' 1 2 (by decide) ⟨a.le,b.le⟩
  · exact ha' 1 2 (by decide) ⟨a.le,b.le⟩
  · exact ha' 1 3 (by decide) ⟨a.le,c.le⟩
  · linarith
  · exact ha' 2 3 (by decide) ⟨b.le,c.le⟩
  all_goals linarith

lemma incompatible (hm : IsJointMix F ν) : ∀ᵐ x ∂ν, x ∈ high → x ∉ low := by
  filter_upwards [supp hm,fixedSum hm] with x hs ht
  rintro ⟨a,b⟩ ⟨c,d⟩
  have hz (i : Col) (hi : x i ≤ 0) : x i = 0 := by
    rcases (membership _).mp (hs i) with e|e|e|e <;> linarith
  have hl (i : Col) (hi : 3 ≤ x i) : x i = 3 ∨ x i = 6 := by
    rcases (membership _).mp (hs i) with e|e|e|e <;> first | exact Or.inl e | exact Or.inr e | linarith
  rw [hz 2 c,hz 3 d] at ht
  rcases hl 0 a with e|e <;> rcases hl 1 b with h|h <;> linarith

lemma contradictionNA (hm : IsJointMix F ν) (hn : IsNA ν) (he : IsExchangeable ν) : False := by
  have := hm.1
  let A : Finset Col := {0,1}
  let B : Finset Col := {2,3}
  let f : (A → ℝ) → ℝ := fun u => if 3 ≤ u ⟨0,by decide⟩ ∧ 3 ≤ u ⟨1,by decide⟩ then 1 else 0
  let g : (B → ℝ) → ℝ := fun v => if v ⟨2,by decide⟩ ≤ 0 ∧ v ⟨3,by decide⟩ ≤ 0 then -1 else 0
  have hf : Monotone f := by
    intro x y h
    dsimp only [f]
    split
    · rename_i ht
      rw [if_pos ⟨ht.1.trans (h _), ht.2.trans (h _)⟩]
    · split <;> norm_num
  have hg : Monotone g := by
    intro x y h
    dsimp only [g]
    split
    · split <;> norm_num
    · rename_i ht
      rw [if_neg (fun ha => ht ⟨(h _).trans ha.1,(h _).trans ha.2⟩)]
  have ef : (fun x : Space => f fun i => x i) = high.indicator (1 : Space → ℝ) := by
    funext x
    by_cases h : x ∈ high
    · rw [Set.indicator_of_mem h]
      exact if_pos h
    · rw [Set.indicator_of_notMem h]
      exact if_neg h
  have eg : (fun x : Space => g fun i => x i) = -(low.indicator (1 : Space → ℝ)) := by
    funext x
    by_cases h : x ∈ low
    · rw [Pi.neg_apply,Set.indicator_of_mem h]
      exact if_pos h
    · rw [Pi.neg_apply,Set.indicator_of_notMem h,neg_zero]
      exact if_neg h
  have hf' : MemLp (fun x : Space => f fun i => x i) 2 ν := by
    rw [ef]
    exact (memLp_const (1:ℝ)).indicator highMeas
  have hg' : MemLp (fun x : Space => g fun i => x i) 2 ν := by
    rw [eg]
    exact ((memLp_const (1:ℝ)).indicator lowMeas).neg
  have hc := hn A B (by decide) (by decide) (by decide) f g hf hg hf' hg'
  have hz : (∫ x, f (fun i => x i) * g (fun i => x i) ∂ν) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    filter_upwards [incompatible hm] with x hx
    by_cases hy : x ∈ high
    · have hgy : g (fun i => x i) = 0 := if_neg (hx hy)
      rw [hgy,mul_zero]
    · have hfy : f (fun i => x i) = 0 := if_neg hy
      rw [hfy,zero_mul]
  rw [hz, ef, eg, integral_neg', integral_indicator_one highMeas, integral_indicator_one lowMeas] at hc
  have p : 0 < ν.real high := ENNReal.toReal_pos (highPos hm he) (measure_ne_top _ _)
  have q : 0 < ν.real low := ENNReal.toReal_pos (lowPos hm he) (measure_ne_top _ _)
  exact (not_lt.mpr hc) (mul_neg_of_pos_of_neg p (neg_neg_of_pos q))

end

end FourMix

open FourMix

theorem OMA.disproof : ¬ (type_of% @OMA.S_finance_exchangeable_negative_association.main) := by
  intro h
  obtain ⟨ν,hm,hn,he⟩ := h 4 (by decide) F Fprob ⟨μ,joint,negativelyAssociated⟩
  exact contradictionNA hm hn he
