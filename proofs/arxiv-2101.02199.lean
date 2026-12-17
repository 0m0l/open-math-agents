import OMAStatements.S_arxiv_2101_02199

open MeasureTheory ProbabilityTheory

section
open MeasureTheory ProbabilityTheory
def esField {ι Ω : Type*} (η η' : Ω → ι → ℝ) (k : ι ⊕ ι) : Ω → ℝ := Sum.elim (fun i ω => η ω i) (fun i ω => η' ω i) k
end

section
open MeasureTheory ProbabilityTheory
def esSwap {ι : Type*} (s : Finset ι) [DecidableEq ι] : ι ⊕ ι → ι ⊕ ι := Sum.elim (fun i => if i ∈ s then Sum.inr i else Sum.inl i) (fun i => if i ∈ s then Sum.inl i else Sum.inr i)
end

section
open MeasureTheory ProbabilityTheory
theorem esSwap_invol {ι : Type*} (s : Finset ι) [DecidableEq ι] : Function.Involutive (esSwap s) := by
  intro k; cases k with
  | inl i => by_cases h : i ∈ s <;> simp [esSwap,h]
  | inr i => by_cases h : i ∈ s <;> simp [esSwap,h]
end

section
open MeasureTheory ProbabilityTheory
theorem esField_meas {Ω ι : Type*} [MeasurableSpace Ω] {η η' : Ω → ι → ℝ} (h : Measurable η) (h' : Measurable η') (k : ι ⊕ ι) : Measurable (esField η η' k) := by
  cases k with
  | inl i => exact (measurable_pi_apply i).comp h
  | inr i => exact (measurable_pi_apply i).comp h'
end

section
open MeasureTheory ProbabilityTheory
theorem esSwap_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {η η' : Ω → ι → ℝ} (h : Measurable η) (h' : Measurable η') (hi : iIndepFun (esField η η') P) (hd : ∀ i, IdentDistrib (fun ω => η ω i) (fun ω => η' ω i) P P) (s : Finset ι) : IdentDistrib (fun ω k => esField η η' k ω) (fun ω k => esField η η' (esSwap s k) ω) P P := by
  have hm := esField_meas h h'
  refine ⟨(measurable_pi_lambda _ hm).aemeasurable, (measurable_pi_lambda _ (fun i => hm (esSwap s i))).aemeasurable, ?_⟩
  rw [hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable), (iIndepFun.precomp (esSwap_invol s).injective hi).map_fun_eq_pi_map (fun i => (hm (esSwap s i)).aemeasurable)]
  congr 1; funext k; cases k with
  | inl i => by_cases hs : i ∈ s <;> simp [esSwap,esField,hs,(hd i).map_eq]
  | inr i => by_cases hs : i ∈ s <;> simp [esSwap,esField,hs,(hd i).map_eq]
end

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
end

section
open MeasureTheory ProbabilityTheory
end

section
open MeasureTheory ProbabilityTheory
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
end

section
open MeasureTheory ProbabilityTheory
theorem esField_apply_left {Ω ι : Type*} (η η' : Ω → ι → ℝ) (i : ι) (ω : Ω) :
    esField η η' (Sum.inl i) ω = η ω i := rfl
end

section
open MeasureTheory ProbabilityTheory
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
end

section
open MeasureTheory ProbabilityTheory
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
theorem esSwap_compose {ι : Type*} [DecidableEq ι] (s t : Finset ι) (k : ι ⊕ ι) :
    esSwap s (esSwap t k) = esSwap (s ∆ t) k := by
  cases k with
  | inl i => by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [esSwap,Finset.mem_symmDiff,h,h']
  | inr i => by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [esSwap,Finset.mem_symmDiff,h,h']
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
def esVal {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (s : Finset ι) (z : (ι ⊕ ι) → ℝ) := f (fun i => z (esSwap s (.inl i)))
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
theorem esVal_compose {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (s t : Finset ι) (z : (ι ⊕ ι) → ℝ) : esVal f t (z ∘ esSwap s) = esVal f (s ∆ t) z := by simp [esVal,Function.comp_def,esSwap_compose]
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
theorem esVal_singleton_field {Ω ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (η η' : Ω → ι → ℝ) (i : ι) (ω : Ω) :
    esVal f {i} (fun k => esField η η' k ω) =
      f (Function.update (η ω) i (η' ω i)) := by
  unfold esVal
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst h; simp [esVal, esSwap, esField]
  · simp [esVal, esSwap, esField, h]
end

namespace OMA.S_arxiv_2101_02199

open MeasureTheory ProbabilityTheory

theorem es_endpoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) (hi : IndepFun X Y P) (hx : MemLp X 2 P) :
    2 * variance X P = ∫ ω, (X ω - Y ω)^2 ∂P := by
  have hy := h.memLp_iff.mp hx
  have hzero : ∫ ω, (X - Y) ω ∂P = 0 := by
    simp only [Pi.sub_apply, integral_sub (hx.integrable (by norm_num)) (hy.integrable (by norm_num)), h.integral_eq, sub_self]
  have hv := variance_of_integral_eq_zero (hx.sub hy).aestronglyMeasurable.aemeasurable hzero
  rw [sub_eq_add_neg, hi.neg_right.variance_add hx hy.neg, variance_neg, ← h.variance_eq] at hv
  calc
    2 * variance X P = variance X P + variance X P := by ring
    _ = ∫ ω, (X ω + -Y ω)^2 ∂P := hv
    _ = ∫ ω, (X ω - Y ω)^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      congr 1 <;> ring

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
theorem esVal_meas {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : Measurable f) (s : Finset ι) : Measurable (esVal f s) := hf.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
end

namespace OMA.S_arxiv_2101_02199

end OMA.S_arxiv_2101_02199

section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
theorem esDist_shift {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω} {Z : Ω → (ι ⊕ ι) → ℝ} {f : (ι → ℝ) → ℝ} (hf : Measurable f) (r s t : Finset ι) (hi : IdentDistrib Z (fun ω => Z ω ∘ esSwap r) P P) : (∫ ω, (esVal f s (Z ω) - esVal f t (Z ω))^2 ∂P) = ∫ ω, (esVal f (r ∆ s) (Z ω) - esVal f (r ∆ t) (Z ω))^2 ∂P := by
  have H := hi.comp (((esVal_meas hf s).sub (esVal_meas hf t)).pow_const 2)
  simpa only [Function.comp_apply,Pi.pow_apply,Pi.sub_apply,esVal_compose] using H.integral_eq
end

namespace OMA.S_arxiv_2101_02199

open MeasureTheory ProbabilityTheory

theorem es_whole_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {η η' : Ω → ι → ℝ} (hη : Measurable η) (hη' : Measurable η') (hi : iIndepFun (esField η η') P) : IndepFun η η' P := by
  classical
  let s : Finset (ι ⊕ ι) := Finset.univ.map Function.Embedding.inl
  let t : Finset (ι ⊕ ι) := Finset.univ.map Function.Embedding.inr
  have hst : Disjoint s t := by simp [s,t,Finset.disjoint_left]
  have hh := hi.indepFun_finset s t hst (esField_meas hη hη')
  let g := fun (v : s → ℝ) (i : ι) => v ⟨Sum.inl i, by simp [s]⟩
  let k := fun (v : t → ℝ) (i : ι) => v ⟨Sum.inr i, by simp [t]⟩
  exact hh.comp (φ := g) (ψ := k) (by dsimp [g]; fun_prop) (by dsimp [k]; fun_prop)

open MeasureTheory ProbabilityTheory

theorem esVal_empty_field {Ω ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (η η' : Ω → ι → ℝ) (ω : Ω) : esVal f ∅ (fun k => esField η η' k ω) = f (η ω) := by simp [esVal,esSwap,esField]

theorem esVal_univ_field {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (η η' : Ω → ι → ℝ) (ω : Ω) : esVal f Finset.univ (fun k => esField η η' k ω) = f (η' ω) := by simp [esVal,esSwap,esField]

open MeasureTheory ProbabilityTheory

noncomputable def esD {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω) (Z : Ω → (ι ⊕ ι) → ℝ) (f : (ι → ℝ) → ℝ) (s t : Finset ι) := ∫ ω, (esVal f s (Z ω) - esVal f t (Z ω))^2 ∂P

theorem esD_four {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω} {Z : Ω → (ι ⊕ ι) → ℝ} {f : (ι → ℝ) → ℝ} (hL : ∀ s, MemLp (fun ω => esVal f s (Z ω)) 2 P) (a b c d : Finset ι) :
    esD P Z f a d + esD P Z f b c ≤ esD P Z f a b + esD P Z f c d + esD P Z f a c + esD P Z f b d := by
  have hI (s t : Finset ι) : Integrable (fun ω => (esVal f s (Z ω) - esVal f t (Z ω)) ^ 2) P := ((hL s).sub (hL t)).integrable_sq
  unfold esD
  erw [← integral_add (hI a d) (hI b c), ← integral_add (hI a b) (hI c d), ← integral_add ((hI a b).add (hI c d)) (hI a c), ← integral_add (((hI a b).add (hI c d)).add (hI a c)) (hI b d)]
  apply integral_mono ((hI a d).add (hI b c)) ((((hI a b).add (hI c d)).add (hI a c)).add (hI b d))
  intro x
  dsimp
  nlinarith [sq_nonneg (esVal f a (Z x) - esVal f b (Z x) - esVal f c (Z x) + esVal f d (Z x))]

open MeasureTheory ProbabilityTheory

open scoped symmDiff

theorem esD_insert {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω} {Z : Ω → (ι ⊕ ι) → ℝ} {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hL : ∀ s, MemLp (fun ω => esVal f s (Z ω)) 2 P) (hshift : ∀ r, IdentDistrib Z (fun ω => Z ω ∘ esSwap r) P P) (s : Finset ι) (i : ι) (hi : i ∉ s) : esD P Z f ∅ (insert i s) ≤ esD P Z f ∅ s + esD P Z f ∅ {i} := by
  have shift (r a b : Finset ι) : esD P Z f a b = esD P Z f (r ∆ a) (r ∆ b) := esDist_shift hf r a b (hshift r)
  have h1 : s ∆ {i} = insert i s := by ext j; simp [Finset.mem_symmDiff]; grind
  have h2 : {i} ∆ insert i s = s := by ext j; simp [Finset.mem_symmDiff]; grind
  have h3 : s ∆ insert i s = {i} := by ext j; simp [Finset.mem_symmDiff]; grind
  have h := esD_four hL ∅ s {i} (insert i s)
  rw [shift s s {i}, shift {i} {i} (insert i s), shift s s (insert i s), h1, h2, h3] at h
  simp at h
  linarith

theorem esD_sum {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω} {Z : Ω → (ι ⊕ ι) → ℝ} {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hL : ∀ s, MemLp (fun ω => esVal f s (Z ω)) 2 P) (hshift : ∀ r, IdentDistrib Z (fun ω => Z ω ∘ esSwap r) P P) (s : Finset ι) : esD P Z f ∅ s ≤ ∑ i ∈ s, esD P Z f ∅ {i} := by
  induction s using Finset.induction_on with
  | empty => simp [esD]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    linarith [esD_insert hf hL hshift t i hi]

open MeasureTheory ProbabilityTheory

open scoped symmDiff

end OMA.S_arxiv_2101_02199

open OMA.S_arxiv_2101_02199

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hm hm' hf hi hd hL
  let Z := fun ω k => esField η η' k ω
  have hs (s : Finset ι) : IdentDistrib Z (fun ω => Z ω ∘ esSwap s) P P := esSwap_law hm hm' hi hd s
  have hlaw (s : Finset ι) : IdentDistrib (fun ω => f (η ω)) (fun ω => esVal f s (Z ω)) P P := by
    have h := (hs s).comp (esVal_meas hf ∅)
    change IdentDistrib (fun ω => esVal f ∅ (Z ω)) (fun ω => esVal f ∅ (Z ω ∘ esSwap s)) P P at h
    convert h using 1 <;> ext ω <;> simp [Z, esVal, esSwap, esField_apply_left]
  have hmL (s : Finset ι) := (hlaw s).memLp_iff.mp hL
  have hu := esD_sum hf hmL hs Finset.univ
  simp only [esD,Z,esVal_empty_field,esVal_univ_field,esVal_singleton_field] at hu
  have hdu := hlaw Finset.univ
  simp only [Z,esVal_univ_field] at hdu
  have he := es_endpoint hdu ((es_whole_indep hm hm' hi).comp hf hf) hL
  linarith
