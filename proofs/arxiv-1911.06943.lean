import OMAStatements.S_arxiv_1911_06943
import Mathlib

/-!
# A common binary spin for two independent Gaussian fourth-order tensors

D. Gamarnik and A. Jagannath, Annals of Probability 49 (2021), 180–205,
Conjecture 3.2 on p. 187, append an independent-disorder assertion to the
continuous-cube overlap-gap conjecture. The printed assertion uses the same δ
in its energy threshold and in its overlap bound. We refute that assertion
for p=4 and some fixed δ in (0,1). The continuous-cube gap question remains open.

Take N=3m and split the sites into three equal groups J,U,V. The spin is one
on J. In U and V it opposes a block sum from tensor A and B respectively,
with the last three indices in J. Each block sum is a centered Gaussian of
variance 1/27. The remaining Gaussian entries are independent of all selected
signs. With positive probability both normalized energies are bounded above
by the same strictly negative constant. The self-overlap of this spin is N.
A fixed-spin exponential-moment estimate gives E[η_N] ≥ -3 uniformly. Taking
δ sufficiently close to one contradicts the asserted exponential probability.

Source: https://doi.org/10.1214/20-AOP1448 (Conjecture 3.2).
Credit: @remuonageru (AI-assisted proof).
-/
namespace SpinConjectureAudit

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_1911_06943
open scoped Topology BigOperators

noncomputable section

abbrev Draws (N p : ℕ) := Tensor N p × Tensor N p
def pairLaw (N p : ℕ) : Measure (Draws N p) := (tensorLaw N p).prod (tensorLaw N p)

theorem binary_self_overlap {N : ℕ} {u : Spin N} (hu : u ∈ binaryCube N) :
    |dot u u| = (N : ℝ) := by
  have hs : dot u u = ∑ _ : Fin N, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases hu i with e | e <;> simp [e]
  simp [hs]

end
end SpinConjectureAudit

/-! ## Fixed-spin exponential moments -/
namespace SpinElementary
open OMA.S_arxiv_1911_06943 MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

def signSpin {N : ℕ} (b : Fin N → Bool) (i : Fin N) : ℝ := if b i then -1 else 1

theorem represented {N : ℕ} {u : Spin N} (hu : u ∈ binaryCube N) :
    ∃ b : Fin N → Bool, signSpin b=u := by
  classical
  refine ⟨fun i => decide (u i=(-1:ℝ)),funext fun i => ?_⟩
  rcases hu i with h|h <;> norm_num [signSpin,h]

def coefficient {N : ℕ} (u : Spin N) (i : Fin 4 → Fin N) := ∏ j, u (i j)

theorem coefficient_sq {N : ℕ} {u : Spin N} (hu : u ∈ binaryCube N) (i : Fin 4 → Fin N) :
    coefficient u i ^ 2 = 1 := by
  simp only [coefficient,←Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  rcases hu (i j) with h|h <;> simp [h]

theorem negative_energy_exp {N : ℕ} (A : Tensor N 4) (u : Spin N) :
    Real.exp (-energy A u) = ∏ i, Real.exp (-coefficient u i * A i) := by
  rw [energy,←Real.exp_sum,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficient];ring

theorem exp_energy_integrable {N : ℕ} (u : Spin N) :
    Integrable (fun A : Tensor N 4 => Real.exp (-energy A u)) (tensorLaw N 4) := by
  simp only [negative_energy_exp,tensorLaw]
  exact Integrable.fintype_prod (fun i => integrable_exp_mul_gaussianReal (-coefficient u i))

theorem exp_integral {N : ℕ} (hN : 0<N) {u : Spin N} (hu : u ∈ binaryCube N) :
    ∫ A : Tensor N 4, Real.exp (-energy A u) ∂tensorLaw N 4 = Real.exp ((N:ℝ)/2) := by
  let v : ℝ≥0 := ((N:ℝ≥0)^3)⁻¹
  have h (i : Fin 4 → Fin N) :
      ∫ x : ℝ, Real.exp (-coefficient u i * x) ∂gaussianReal 0 v = Real.exp ((v:ℝ)/2) := by
    have H := mgf_gaussianReal (X:=id) (p:=gaussianReal 0 v) (μ:=0) (v:=v)
      (by simp) (-coefficient u i)
    simpa only [mgf,id_eq,zero_mul,zero_add,neg_sq,coefficient_sq hu,mul_one] using H
  simp only [negative_energy_exp]
  change (∫ A : Tensor N 4, ∏ i, Real.exp (-coefficient u i * A i)
    ∂Measure.pi (fun _ => gaussianReal 0 v))=_
  rw [integral_fintype_prod_eq_prod (fun i (x:ℝ) => Real.exp (-coefficient u i*x))]
  simp only [h,Finset.prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,←Real.exp_nat_mul]
  congr 1
  have npos : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [v,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast,Nat.cast_pow]
  field_simp

end
end SpinElementary

/-! ## A uniform lower bound on the mean ground energy -/
namespace SpinElementary
open OMA.S_arxiv_1911_06943 MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

local instance (N : ℕ) : IsProbabilityMeasure (tensorLaw N 4) := by unfold tensorLaw;infer_instance

theorem sign_binary {N : ℕ} (b : Fin N → Bool) : signSpin b ∈ binaryCube N := by
  intro i
  cases h : b i <;> simp [signSpin,h]

def loss {N : ℕ} (A : Tensor N 4) : ℝ :=
  ∑ b : Fin N → Bool, Real.exp (-2*(N:ℝ)) * Real.exp (-energy A (signSpin b))

theorem loss_nonneg {N : ℕ} (A : Tensor N 4) : 0≤loss A := by
  apply Finset.sum_nonneg
  intro _ _; positivity

theorem loss_int (N : ℕ) : Integrable (@loss N) (tensorLaw N 4) := by
  apply integrable_finsetSum
  intro b _
  exact (exp_energy_integrable (signSpin b)).const_mul _

theorem loss_int_le {N : ℕ} (hN : 0<N) : ∫ A, loss A ∂tensorLaw N 4 ≤ 1 := by
  rw [show (@loss N) = fun A => ∑ b : Fin N → Bool,
        Real.exp (-2*(N:ℝ))*Real.exp (-energy A (signSpin b)) from rfl]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,exp_integral hN (sign_binary _),sum_const,card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [←Real.exp_add]
    have h : (2:ℝ) ≤ Real.exp (3/2) := by linarith [Real.add_one_le_exp (3/2)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h N
    calc
      _ ≤ (Real.exp (3/2))^N*Real.exp (-2*(N:ℝ)+N/2) := by gcongr
      _ = 1 := by rw [←Real.exp_nat_mul,←Real.exp_add];convert Real.exp_zero using 2 <;> ring
  · intro b _; exact (exp_energy_integrable (signSpin b)).const_mul _

theorem point_bound {N : ℕ} (A : Tensor N 4) :
    -(2*(N:ℝ)+loss A) ≤ sInf (energy A '' binaryCube N) := by
  have nonempty : (energy A '' binaryCube N).Nonempty :=
    ⟨_,Set.mem_image_of_mem _ (sign_binary (N:=N) (fun _ => false))⟩
  apply le_csInf nonempty
  rintro e ⟨u,hu,rfl⟩
  obtain ⟨b,rfl⟩ := represented hu
  have hs (a : Fin N → Bool) :
    0 ≤ Real.exp (-2*(N:ℝ))*Real.exp (-energy A (signSpin a)) := by positivity
  have hb : Real.exp (-2*(N:ℝ))*Real.exp (-energy A (signSpin b))≤loss A :=
    Finset.single_le_sum (s:=univ) (f:=fun a => Real.exp (-2*(N:ℝ))*Real.exp (-energy A (signSpin a)))
      (fun a _ => hs a) (mem_univ b)
  rw [←Real.exp_add] at hb
  linarith [Real.add_one_le_exp (-2*(N:ℝ)+ -energy A (signSpin b))]

theorem ground_as_inf {N : ℕ} (A : Tensor N 4) :
    minimumEnergy A (binaryCube N)=(⨅ b : Fin N → Bool, energy A (signSpin b))/N := by
  have e : energy A '' binaryCube N = Set.range (fun b : Fin N → Bool => energy A (signSpin b)) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨b,rfl⟩ := represented hu
      exact ⟨b,rfl⟩
    · rintro ⟨b,rfl⟩
      exact Set.mem_image_of_mem _ (sign_binary b)
  exact congrArg (fun s : Set ℝ => sInf s / N) e

theorem ground_integrable (N : ℕ) :
    Integrable (fun A : Tensor N 4 => minimumEnergy A (binaryCube N)) (tensorLaw N 4) := by
  simp only [ground_as_inf]
  apply Integrable.div_const
  have hints (b : Fin N → Bool) : Integrable (fun A : Tensor N 4 => energy A (signSpin b)) (tensorLaw N 4) := by
    apply integrable_finsetSum
    intro i _
    exact (integrable_eval IsGaussian.integrable_id).mul_const _
  have hsum : Integrable (fun A : Tensor N 4 => ∑ b : Fin N → Bool, ‖energy A (signSpin b)‖) (tensorLaw N 4) :=
    integrable_finsetSum _ (fun b _ => (hints b).norm)
  have hmeas : Measurable (fun A : Tensor N 4 => ⨅ b : Fin N → Bool, energy A (signSpin b)) :=
    Measurable.iInf (fun b => by unfold energy;fun_prop)
  apply hsum.mono' hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro A
  obtain ⟨b,hb⟩ := exists_eq_ciInf_of_finite (f:=fun b : Fin N → Bool => energy A (signSpin b))
  rw [←hb]
  exact Finset.single_le_sum (fun a _ => norm_nonneg (energy A (signSpin a))) (Finset.mem_univ b)


/-- The elementary exponential-moment estimate bounds the mean uniformly, without a spin-glass limit theorem. -/
theorem mean_ground_lower {N : ℕ} (hN : 0<N) : -3 ≤ meanGroundEnergy N 4 := by
  have hm := ground_integrable N
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast hN
  have hfun (A : Tensor N 4) : (-2:ℝ) - loss A / N ≤ minimumEnergy A (binaryCube N) := by
    unfold minimumEnergy
    rw [le_div_iff₀ npos]
    have h := point_bound A
    field_simp
    linarith
  have hc : Integrable (fun A : Tensor N 4 => (-2:ℝ)-loss A / N) (tensorLaw N 4) :=
    (integrable_const _).sub ((loss_int N).div_const _)
  have hi := integral_mono hc hm hfun
  dsimp only [meanGroundEnergy]
  rw [integral_sub (integrable_const _) ((loss_int N).div_const _),integral_const, integral_div] at hi
  simp at hi
  have hs : (∫ A, loss A ∂tensorLaw N 4)/(N:ℝ) ≤ 1 :=
    (div_le_iff₀ npos).mpr (by simpa using (loss_int_le hN).trans hn1)
  linarith


end
end SpinElementary

/-! ## The event implication -/
namespace SpinElementary
open OMA.S_arxiv_1911_06943 SpinConjectureAudit MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
local instance tensor_prob (N : ℕ) : IsProbabilityMeasure (tensorLaw N 4) := by unfold tensorLaw;infer_instance
local instance draws_prob (N : ℕ) : IsProbabilityMeasure (pairLaw N 4) := by unfold pairLaw;infer_instance

def successEvent (m : ℕ) (a : ℝ) (σ : Draws (3*m) 4 → Spin (3*m)) : Set (Draws (3*m) 4) :=
  {w | energy w.1 (σ w) / (3*m : ℕ) ≤ -a ∧ energy w.2 (σ w) / (3*m : ℕ) ≤ -a}

theorem success_measurable {m : ℕ} {a : ℝ} {σ : Draws (3*m) 4 → Spin (3*m)} (hs : Measurable σ) :
    MeasurableSet (successEvent m a σ) := by
  have hf : Measurable (fun w : Draws (3*m) 4 => energy w.1 (σ w) / (3*m:ℕ)) := by unfold energy;fun_prop
  have hg : Measurable (fun w : Draws (3*m) 4 => energy w.2 (σ w) / (3*m:ℕ)) := by unfold energy;fun_prop
  have hc : Measurable (fun _ : Draws (3*m) 4 => -a) := measurable_const
  exact (measurableSet_le hf hc).inter (measurableSet_le hg hc)

/-- A common deep spin with fixed positive probability along N=3m refutes the printed
independent-disorder clause, even if the cube-gap assertion holds. -/
theorem refutes_from_common
    (σ : (m : ℕ) → Draws (3*m) 4 → Spin (3*m))
    (hbin : ∀ m w, σ m w ∈ binaryCube (3*m))
    (hmeas : ∀ m, Measurable (σ m))
    (a : ℝ) (ha : 0<a)
    (hprob : ∀ᶠ m : ℕ in atTop, (1/4:ℝ) ≤
      (pairLaw (3*m) 4).real (successEvent m a (σ m))) :
    ¬ (type_of% @OMA.S_arxiv_1911_06943.main) := by
  let q := min (a/6) (1/2)
  have hq : 0<q := lt_min (by positivity) (by norm_num)
  have hqs : q ≤ a/6 := min_le_left _ _
  have hqh : q ≤ 1/2 := min_le_right _ _
  let δ := 1-q
  have hd : 0<δ := by dsimp [δ]; linarith
  intro H
  obtain ⟨c,hc,hbound⟩ := (H 4 (by decide) (by decide)).2 δ hd
  have t : Tendsto (fun m : ℕ => 3*m) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun m h => by omega
  have hlim : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hh := t.eventually (hlim.eventually_lt_const (show (0:ℝ)<1/4 by norm_num))
  have hall : ∀ᶠ m : ℕ in atTop, False := by
    filter_upwards [hh,t.eventually hbound,hprob,eventually_ge_atTop (1:ℕ)] with m hsmall hb hp hm
    have npos : 0<3*m := by omega
    have Npos : 0<((3*m:ℕ):ℝ) := by exact_mod_cast npos
    have hthreshold : -a ≤ (1-δ) * meanGroundEnergy (3*m) 4 := by
      have h := mul_le_mul_of_nonneg_left (mean_ground_lower npos) hq.le
      dsimp [δ];nlinarith
    have hsub : decorrelationEvent (3*m) 4 δ ⊆ (successEvent m a (σ m))ᶜ := by
      intro w hw good
      have hmem := hbin m w
      have cube_mem : σ m w ∈ cube (3*m) := by
        intro i
        rcases hmem i with e|e <;> rw [e] <;> constructor <;> norm_num
      have abs_bound := hw (σ m w) cube_mem (σ m w) cube_mem
        (good.1.trans hthreshold) (good.2.trans hthreshold)
      rw [binary_self_overlap hmem] at abs_bound
      dsimp [δ] at abs_bound
      nlinarith [mul_pos hq Npos]
    have ux := measureReal_mono (μ:=pairLaw (3*m) 4) hsub (measure_ne_top _ _)
    rw [measureReal_compl (success_measurable (hmeas m)),probReal_univ] at ux
    change 1-Real.exp (-c*((3*m:ℕ):ℝ)) ≤ (pairLaw (3*m) 4).real (decorrelationEvent (3*m) 4 δ) at hb
    change Real.exp (-c*((3*m:ℕ):ℝ)) < 1/4 at hsmall
    linarith
  exact hall.exists.elim fun _ h => h

end
end SpinElementary

/-! ## Gaussian sign invariance -/

/-! Random signs chosen from an independent observation preserve the entire product
law of unused centered Gaussian coordinates. In particular, the residual has exact
second moment equal to the sum of the variances of its participating coordinates. -/
namespace SpinResidual
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

noncomputable def gaussianNoise (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (v i))

instance {v : ι → ℝ≥0} : IsProbabilityMeasure (gaussianNoise v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem integral_preserved {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [←integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable,hf.map_eq]

theorem signed_noise_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (sg : ι → Ω → ℝ) (hm : ∀ i, Measurable (sg i))
    (hs : ∀ i x, sg i x=1 ∨ sg i x= -1) :
    MeasurePreserving (fun w : Ω × (ι → ℝ) => fun i => sg i w.1 * w.2 i)
      (μ.prod (gaussianNoise v)) (gaussianNoise v) := by
  let F (x : Ω) (y : ι → ℝ) := fun i => sg i x*y i
  have fixed x : MeasurePreserving (F x) (gaussianNoise v) (gaussianNoise v) := by
    apply measurePreserving_pi _ _ (f := fun i y => sg i x*y)
    intro i
    rcases hs i x with h|h
    · have eq : (fun y : ℝ => sg i x*y)=id := by funext y; simp [h]
      rw [eq]
      exact MeasurePreserving.id _
    · refine ⟨by fun_prop,?_⟩
      simpa only [h,neg_one_mul,neg_zero] using (gaussianReal_map_neg (μ:=0) (v:=v i))
  have joint : Measurable (Function.uncurry F) := by
    apply measurable_pi_lambda; intro i
    exact ((hm i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  exact measurePreserving_snd.comp ((MeasurePreserving.id μ).skew_product joint
    (ae_of_all _ (fun x => (fixed x).map_eq)))

theorem gaussian_sum_secondMoment (v : ι → ℝ≥0) (S : Finset ι) :
    (∫ y, (∑ i ∈ S, y i)^2 ∂gaussianNoise v) = ∑ i ∈ S, (v i : ℝ) := by
  classical
  let P := gaussianNoise v
  let F (i : ι) (x : ℝ) := if i∈S then x else 0
  have lp (i : ι) : MemLp (F i) 2 (gaussianReal 0 (v i)) := by
    by_cases h : i∈S
    · have eq : F i=id := by funext y; simp [F,h]
      rw [eq]
      exact memLp_id_gaussianReal 2
    · simp [F,h]
  have ident (y : ι → ℝ) : (∑ i, F i (y i)) = ∑ i ∈ S, y i := by simp [F]
  have summean : (∫ y, ∑ i ∈ S, y i ∂P) = 0 := by
    have proj (i : ι) : MeasurePreserving (fun y : ι → ℝ => y i) P (gaussianReal 0 (v i)) :=
      measurePreserving_eval _ i
    rw [integral_finsetSum]
    · apply sum_eq_zero; intro i _
      exact (integral_preserved (proj i) id measurable_id).trans integral_id_gaussianReal
    · intro i _
      exact ((memLp_id_gaussianReal (μ:=0) (v:=v i) 2).comp_measurePreserving (proj i)).integrable (by norm_num)
  have rhs (i : ι) : Var[F i; gaussianReal 0 (v i)] = if i∈S then (v i : ℝ) else 0 := by
    by_cases h : i∈S
    · have eq : F i=id := by funext y; simp [F,h]
      rw [eq,if_pos h]
      exact variance_id_gaussianReal
    · simp only [F,h,if_false]
      rw [variance_eq_integral (by fun_prop)]
      simp
  have var := variance_sum_pi (μ:=fun i => gaussianReal 0 (v i)) lp
  have heq : (∑ i, fun y : ι → ℝ => F i (y i)) = fun y => ∑ i ∈ S, y i := by
    funext y
    simpa only [Finset.sum_apply] using ident y
  rw [heq] at var
  change Var[fun y : ι → ℝ => ∑ i ∈ S,y i; P] = _ at var
  rw [variance_eq_integral (by fun_prop),summean] at var
  simpa [rhs] using var

theorem split_residual_secondMoment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (S : Finset ι) (sg : ι → Ω → ℝ) (hm : ∀ i, Measurable (sg i))
    (hs : ∀ i x, sg i x=1 ∨ sg i x= -1) :
    (∫ w : Ω × (ι → ℝ), (∑ i ∈ S, sg i w.1*w.2 i)^2 ∂μ.prod (gaussianNoise v)) =
      ∑ i ∈ S, (v i : ℝ) := by
  exact (integral_preserved (signed_noise_preserving μ v sg hm hs)
    (fun y => (∑ i ∈ S, y i)^2) (by fun_prop)).trans (gaussian_sum_secondMoment v S)

/-- Reveal an arbitrary coordinate set, then place observation-dependent signs on
a fixed subset of its complement. -/
theorem subtype_residual_secondMoment (v : ι → ℝ≥0) (act : ι → Prop) [DecidablePred act]
    (S : Finset {i // ¬act i}) (sg : {i // ¬act i} → ({i // act i} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, sg i x=1 ∨ sg i x= -1) :
    (∫ x : ι → ℝ, (∑ i ∈ S, sg i (fun j => x j.val)*x i.val)^2 ∂gaussianNoise v) =
      ∑ i ∈ S, (v i.val : ℝ) := by
  let used := gaussianNoise (fun i : {i // act i} => v i.val)
  let unused := gaussianNoise (fun i : {i // ¬act i} => v i.val)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) act
  have mp : MeasurePreserving e (gaussianNoise v) (used.prod unused) :=
    measurePreserving_piEquivPiSubtypeProd (fun i => gaussianReal 0 (v i)) act
  let f (w : ({i // act i} → ℝ) × ({i // ¬act i} → ℝ)) := (∑ i ∈ S, sg i w.1*w.2 i)^2
  have meas : Measurable f := by
    unfold f
    fun_prop
  exact (integral_preserved mp f meas).trans (split_residual_secondMoment used _ S sg hm hs)

/-- Bundle two independent disorders into the sum of their index types. -/
theorem pair_residual_secondMoment (v : ι ⊕ ι → ℝ≥0) (act : ι ⊕ ι → Prop) [DecidablePred act]
    (S : Finset {i // ¬act i}) (sg : {i // ¬act i} → ({i // act i} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, sg i x=1 ∨ sg i x= -1) :
    (∫ w : (ι → ℝ) × (ι → ℝ), (∑ i ∈ S,
      sg i (fun j => Sum.elim w.1 w.2 j.val)*Sum.elim w.1 w.2 i.val)^2
      ∂(gaussianNoise (fun i => v (.inl i))).prod (gaussianNoise (fun i => v (.inr i)))) =
      ∑ i ∈ S, (v i.val : ℝ) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm
  have mp : MeasurePreserving e
      ((gaussianNoise (fun i => v (.inl i))).prod (gaussianNoise (fun i => v (.inr i))))
      (gaussianNoise v) := measurePreserving_sumPiEquivProdPi_symm (fun j => gaussianReal 0 (v j))
  let f (x : ι ⊕ ι → ℝ) := (∑ i ∈ S, sg i (fun j => x j.val)*x i.val)^2
  have m : Measurable f := by
    unfold f
    fun_prop
  exact (integral_preserved mp f m).trans (subtype_residual_secondMoment v act S sg hm hs)

end SpinResidual

/-! ## A quantitative residual tail -/
namespace SpinResidual
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- Joint measure-preservation of all signed unused coordinates in a pair of
tensors, including independence of those coordinates after the adaptive signs. -/
theorem pair_signed_preserving (v : ι ⊕ ι → ℝ≥0) (act : ι ⊕ ι → Prop) [DecidablePred act]
    (sg : {i // ¬act i} → ({i // act i} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, sg i x=1 ∨ sg i x= -1) :
    MeasurePreserving (fun w : (ι → ℝ) × (ι → ℝ) => fun i : {j // ¬act j} =>
      sg i (fun j => Sum.elim w.1 w.2 j.val)*Sum.elim w.1 w.2 i.val)
      ((gaussianNoise (fun i => v (.inl i))).prod (gaussianNoise (fun i => v (.inr i))))
      (gaussianNoise (fun i : {j // ¬act j} => v i.val)) := by
  let sel := gaussianNoise (fun i : {i // act i} => v i.val)
  let uns := gaussianNoise (fun i : {i // ¬act i} => v i.val)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ⊕ ι => ℝ) act
  have split_mp : MeasurePreserving split (gaussianNoise v) (sel.prod uns) :=
    measurePreserving_piEquivPiSubtypeProd (fun i => gaussianReal 0 (v i)) act
  let pair := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm
  have pair_mp : MeasurePreserving pair
      ((gaussianNoise (fun i => v (.inl i))).prod (gaussianNoise (fun i => v (.inr i)))) (gaussianNoise v) :=
    measurePreserving_sumPiEquivProdPi_symm (fun j => gaussianReal 0 (v j))
  exact (signed_noise_preserving sel _ sg hm hs).comp (split_mp.comp pair_mp)

theorem gaussian_sum_memLp (v : ι → ℝ≥0) (S : Finset ι) :
    MemLp (fun x : ι → ℝ => ∑ i ∈ S, x i) 2 (gaussianNoise v) := by
  apply memLp_finsetSum
  intro i _
  exact (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun j => gaussianReal 0 (v j)) i)

/-- The usual second-moment bound in terms of an absolute-value event. -/
theorem abs_tail_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : MemLp F 2 μ)
    (a : ℝ) (ha : 0<a) : μ.real {x | a≤|F x|} ≤ (∫ x, F x^2 ∂μ)/a^2 := by
  have raw := mul_meas_ge_le_integral_of_nonneg (f:=fun x => F x^2)
    (ae_of_all _ (fun x => sq_nonneg _)) hF.integrable_sq (a^2)
  have inc : {x | a≤|F x|} ⊆ {x | a^2≤F x^2} := by
    intro x hx
    change a≤|F x| at hx
    change a^2 ≤ F x^2
    simpa only [sq_abs] using (sq_le_sq₀ ha.le (abs_nonneg _)).2 hx
  have meas := measureReal_mono (μ:=μ) inc
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  nlinarith [mul_le_mul_of_nonneg_left meas (sq_nonneg a)]

/-- Source-relevant tail bound for two disorders with arbitrary revealed subsets. -/
theorem pair_residual_tail (v : ι ⊕ ι → ℝ≥0) (act : ι ⊕ ι → Prop) [DecidablePred act]
    (S : Finset {i // ¬act i}) (sg : {i // ¬act i} → ({i // act i} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, sg i x=1 ∨ sg i x= -1)
    (a : ℝ) (ha : 0<a) :
    ((gaussianNoise (fun i => v (.inl i))).prod (gaussianNoise (fun i => v (.inr i)))).real
      {w | a ≤ |∑ i ∈ S, sg i (fun j => Sum.elim w.1 w.2 j.val)*Sum.elim w.1 w.2 i.val|} ≤
      (∑ i ∈ S, (v i.val : ℝ))/a^2 := by
  have h := (gaussian_sum_memLp (fun i : {j // ¬act j} => v i.val) S).comp_measurePreserving
    (pair_signed_preserving v act sg hm hs)
  have bound := abs_tail_of_secondMoment _ h a ha
  change _ ≤ (∫ w : (ι → ℝ) × (ι → ℝ), (∑ i ∈ S, sg i (fun j => Sum.elim w.1 w.2 j.val)*
      Sum.elim w.1 w.2 i.val)^2 ∂_)/a^2 at bound
  rwa [pair_residual_secondMoment v act S sg hm hs] at bound

/-- A fourth-order tensor has at most N^4 retained summands of variance N^(-3). -/
theorem tensor_four_variance_bound (N : ℕ) (S : Finset (Fin 4 → Fin N)) :
    (∑ _i ∈ S, (((N:ℝ≥0)^3)⁻¹ : ℝ≥0)) ≤ (N : ℝ≥0) := by
  have hc : S.card ≤ N^4 := by simpa using card_le_univ S
  rw [sum_const,nsmul_eq_mul]
  calc
    (S.card:ℝ≥0)*((N:ℝ≥0)^3)⁻¹ ≤ (N:ℝ≥0)^4*((N:ℝ≥0)^3)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by
      by_cases h : N=0
      · simp [h]
      · have hn : (N:ℝ≥0) ≠ 0 := by exact_mod_cast h
        rw [show (N:ℝ≥0)^4=N*N^3 by ring]
        simp [hn]

end SpinResidual

/-! ## The tensor-coordinate split -/

namespace SpinResidual
open Finset MeasureTheory ProbabilityTheory OMA.S_arxiv_1911_06943
open scoped NNReal

abbrev TensorIndex (N : ℕ) := Fin 4 → Fin N

abbrev jointSelection {ι : Type*} (A B : Finset ι) := Sum.elim (· ∈ A) (· ∈ B)

private def tag {ι : Type*} (b : Bool) (i : ι) : ι ⊕ ι := if b then .inr i else .inl i

private def sideEmbedding {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Finset ι) (b : Bool) :
    ↥((if b then B else A)ᶜ) ↪ {j : ι ⊕ ι // ¬jointSelection A B j} where
  toFun i := ⟨tag b i.val,by cases b <;> exact Finset.mem_compl.mp i.property⟩
  inj' := by
    intro i j h
    have eq := congrArg Subtype.val h
    apply Subtype.ext
    cases b <;> simpa [tag] using eq

/-- Fourth-order source tensor, either component: signs may depend on all
revealed coordinates of both independent tensors. Only unused coordinates
of the chosen component contribute to the residual. -/
theorem side_tail (N : ℕ) (A B : Finset (TensorIndex N)) (b : Bool)
    (sg : TensorIndex N → ({j // jointSelection A B j} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, (sg i x)^2=1) (a : ℝ) (ha : 0<a) :
    ((tensorLaw N 4).prod (tensorLaw N 4)).real
      {w | a ≤ |∑ i ∈ (if b then B else A)ᶜ,
        sg i (fun j => Sum.elim w.1 w.2 j.val)*(if b then w.2 i else w.1 i)|} ≤
      (N : ℝ)/a^2 := by
  classical
  let s := (if b then B else A)ᶜ
  let e := sideEmbedding A B b
  let S := s.attach.map e
  let v (_ : TensorIndex N ⊕ TensorIndex N) : ℝ≥0 := ((N:ℝ≥0)^3)⁻¹
  let signs (j : {j // ¬jointSelection A B j}) := sg (Sum.elim id id j.val)
  have even (j : {j // ¬jointSelection A B j}) x : signs j x=1 ∨ signs j x= -1 :=
    sq_eq_one_iff.mp (hs _ x)
  have raw := pair_residual_tail v (jointSelection A B) S signs (fun j => hm _) even a ha
  have swap (w : Tensor N 4 × Tensor N 4) :
      (∑ j ∈ S, signs j (fun k => Sum.elim w.1 w.2 k.val)*Sum.elim w.1 w.2 j.val) =
        ∑ i ∈ s, sg i (fun j => Sum.elim w.1 w.2 j.val)*(if b then w.2 i else w.1 i) := by
    rw [show S=s.attach.map e from rfl,Finset.sum_map]
    calc
      _ = ∑ i ∈ s.attach, sg i.val (fun j => Sum.elim w.1 w.2 j.val)*
             (if b then w.2 i.val else w.1 i.val) := by
        apply sum_congr rfl
        intro i _
        cases b <;> rfl
      _ = _ := sum_attach s (fun i : TensorIndex N =>
        sg i (fun j => Sum.elim w.1 w.2 j.val)*(if b then w.2 i else w.1 i))
  have vb : (∑ j ∈ S, (v j.val : ℝ)) ≤ (N:ℝ) := by
    have bound := tensor_four_variance_bound N s
    simp only [S,v,sum_const,card_map,card_attach,nsmul_eq_mul] at bound ⊢
    exact_mod_cast bound
  simp_rw [swap] at raw
  exact raw.trans (div_le_div_of_nonneg_right vb (sq_nonneg a))

/-- Normalizing the energy by N yields a probability bound of 1/(N ε²). -/
theorem side_tail_normalized (N : ℕ) (hN : 0<N) (A B : Finset (TensorIndex N)) (b : Bool)
    (sg : TensorIndex N → ({j // jointSelection A B j} → ℝ) → ℝ)
    (hm : ∀ i, Measurable (sg i)) (hs : ∀ i x, (sg i x)^2=1) (ε : ℝ) (hε : 0<ε) :
    ((tensorLaw N 4).prod (tensorLaw N 4)).real
      {w | ε ≤ |(∑ i ∈ (if b then B else A)ᶜ,
        sg i (fun j => Sum.elim w.1 w.2 j.val)*(if b then w.2 i else w.1 i))/(N:ℝ)|} ≤
      1/((N:ℝ)*ε^2) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hb := side_tail N A B b sg hm hs (ε*N) (mul_pos hε hn)
  simp_rw [abs_div,abs_of_pos hn,le_div_iff₀ hn]
  have alg : (N:ℝ)/(ε*N)^2=1/((N:ℝ)*ε^2) := by field_simp
  rwa [←alg]

end SpinResidual

/-! ## Selecting a common binary spin -/

namespace SpinBlocks
open OMA.S_arxiv_1911_06943 Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
noncomputable section

abbrev Ix (m : ℕ) := Fin 4 → Fin (3*m)
abbrev Tail (m : ℕ) := Fin 3 → Fin m

def early {m : ℕ} (i : Fin m) : Fin (3*m) := ⟨i.val,by omega⟩
def site {m : ℕ} (b : Bool) (s : Fin m) : Fin (3*m) :=
  ⟨(if b then 2*m else m)+s.val,by cases b <;> simp <;> omega⟩

def blockIndex {m : ℕ} (b : Bool) (s : Fin m) (t : Tail m) : Ix m :=
  Fin.cons (site b s) (fun i => early (t i))

def blockEmbedding (m : ℕ) (b : Bool) : (Fin m × Tail m) ↪ Ix m where
  toFun st := blockIndex b st.1 st.2
  inj' := by
    intro a c h
    apply Prod.ext
    · have h0 := congrArg (fun v : Ix m => (v 0).val) h
      apply Fin.ext
      simpa [blockIndex,site] using h0
    · funext i
      apply Fin.ext
      have hi := congrArg (fun v : Ix m => (v i.succ).val) h
      simpa [blockIndex,early] using hi

def active (m : ℕ) (b : Bool) : Finset (Ix m) := univ.map (blockEmbedding m b)
def field {m : ℕ} (b : Bool) (A : Tensor (3*m) 4) (s : Fin m) : ℝ :=
  ∑ t : Tail m, A (blockIndex b s t)

def oppose (x : ℝ) : ℝ := if 0 ≤ x then -1 else 1

theorem oppose_mul (x : ℝ) : x * oppose x = -|x| := by
  unfold oppose
  split <;> rename_i h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

def spinFrom {m : ℕ} (a b : Fin m → ℝ) (i : Fin (3*m)) : ℝ :=
  if h₀ : i.val < m then 1 else
    if h₁ : i.val < 2*m then oppose (a ⟨i.val-m, by omega⟩)
    else oppose (b ⟨i.val-2*m,by have := i.isLt; omega⟩)

def witness {m : ℕ} (A B : Tensor (3*m) 4) : Spin (3*m) :=
  spinFrom (field false A) (field true B)

@[simp] theorem spinFrom_early {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :
    spinFrom a b (early i) = 1 := by simp [spinFrom,early,i.isLt]

@[simp] theorem spinFrom_site {m : ℕ} (a b : Fin m → ℝ) (side : Bool) (s : Fin m) :
    spinFrom a b (site side s) = oppose ((if side then b else a) s) := by
  cases side
  · have h₁ : m+s.val<2*m := by omega
    simp [spinFrom,site,h₁]
  · simp [spinFrom,site,show ¬ 2*m+s.val < m from by omega]

theorem spinFrom_binary {m : ℕ} (a b : Fin m → ℝ) : spinFrom a b ∈ binaryCube (3*m) := by
  intro i
  unfold spinFrom oppose
  split <;> first | right; rfl | split <;> split <;> simp

theorem measurable_oppose : Measurable oppose := measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

theorem measurable_field {m : ℕ} (b : Bool) (s : Fin m) :
    Measurable (fun A : Tensor (3*m) 4 => field b A s) := by unfold field; fun_prop

theorem measurable_spinFrom {m : ℕ} {Ω} [MeasurableSpace Ω] {a b : Ω → Fin m → ℝ}
    (ha : ∀ s, Measurable (fun x => a x s)) (hb : ∀ s, Measurable (fun x => b x s))
    (i : Fin (3*m)) : Measurable (fun x => spinFrom (a x) (b x) i) := by
  unfold spinFrom
  split <;> first | exact measurable_const | split <;> exact measurable_oppose.comp (by first | apply ha | apply hb)

theorem spinWeight_block {m : ℕ} (a b : Fin m → ℝ) (side : Bool) (s : Fin m) (t : Tail m) :
    (∏ j : Fin 4, spinFrom a b (blockIndex side s t j)) = oppose ((if side then b else a) s) := by
  rw [Fin.prod_univ_succ]
  simp [blockIndex]

def residual {m : ℕ} (side : Bool) (A : Tensor (3*m) 4) (u : Spin (3*m)) : ℝ :=
  ∑ i ∈ (active m side)ᶜ, A i * ∏ j : Fin 4, u (i j)

theorem energy_split {m : ℕ} (A B : Tensor (3*m) 4) (side : Bool) :
    energy (if side then B else A) (witness A B) =
      -(∑ s, |field side (if side then B else A) s|) +
      residual side (if side then B else A) (witness A B) := by
  unfold energy residual
  rw [← sum_add_sum_compl (active m side)]
  congr 1
  unfold active
  rw [sum_map]
  rw [Fintype.sum_prod_type]
  change (∑ s : Fin m, ∑ t : Tail m, ((if side then B else A) (blockIndex side s t)) *
    ∏ j, spinFrom (field false A) (field true B) (blockIndex side s t j)) = _
  simp only [spinWeight_block,←sum_mul,←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro s _
  cases side <;> apply oppose_mul

end
end SpinBlocks

/-! ## The scalar Gaussian block law -/

namespace SpinBlocks
open MeasureTheory ProbabilityTheory Finset Filter OMA.S_arxiv_1911_06943
open scoped NNReal ENNReal Topology
noncomputable section

theorem gaussian_sum_law {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [DecidableEq I] (X : I → Ω → ℝ) (v : ℝ≥0) (hi : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = gaussianReal 0 v) (s : Finset I) :
    P.map (∑ i ∈ s, X i) = gaussianReal 0 (s.card*v) := by
  induction s using Finset.induction_on with
  | empty => simp [show (0 : Ω → ℝ) = (fun _ => 0) from rfl, Measure.map_const]
  | insert i s hn hs =>
    rw [sum_insert hn, card_insert_of_notMem hn]
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (hi.indepFun_finsetSum_of_notMem hmeas hn).symm (hmap i) hs
    simpa [add_mul,add_comm] using h

theorem field_law {m : ℕ} (hm : 0 < m) (b : Bool) (s : Fin m) :
    HasLaw (fun A : Tensor (3*m) 4 => field b A s) (gaussianReal 0 (1/27)) (tensorLaw (3*m) 4) := by
  let v : ℝ≥0 := ((3*m : ℕ) : ℝ≥0)^3
  let P := tensorLaw (3*m) 4
  let X := fun (t : Tail m) (A : Tensor (3*m) 4) => A (blockIndex b s t)
  have hmap (t) : P.map (X t) = gaussianReal 0 v⁻¹ :=
    (measurePreserving_eval (fun _ : Ix m => gaussianReal 0 v⁻¹) (blockIndex b s t)).map_eq
  have hall : iIndepFun (fun (i : Ix m) (A : Tensor (3*m) 4) => A i) P :=
    iIndepFun_pi (μ := fun _ : Ix m => gaussianReal 0 v⁻¹) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind : iIndepFun X P := hall.precomp (g := blockIndex b s) (fun a c hac =>
    congrArg Prod.snd ((blockEmbedding m b).injective (show blockEmbedding m b (s,a) = blockEmbedding m b (s,c) from hac)))
  let : IsProbabilityMeasure P := by dsimp [P,tensorLaw]; infer_instance
  have r := gaussian_sum_law P X v⁻¹ hind (fun _ => measurable_pi_apply _) hmap univ
  have norm : ((univ : Finset (Tail m)).card : ℝ≥0)*v⁻¹ = 1/27 := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,v,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    have hm' : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  rw [norm] at r
  have he : (∑ i, X i) = (fun A => field b A s) := by funext A; simp [field,X,Finset.sum_apply]
  rw [he] at r
  exact ⟨(measurable_field b s).aemeasurable,r⟩

theorem normal_small_interval :
    ∃ a : ℝ, 0<a ∧ (gaussianReal 0 (1/27)).real {x : ℝ | |x| ≤ a} < 1/16 := by
  let P := gaussianReal 0 (1/27)
  let : NullSingletonClass P := nullSingletonClass_gaussianReal (by norm_num)
  have h := tendsto_measure_Icc_nhdsWithin_right' P (0:ℝ)
  simp only [zero_sub,zero_add,measure_singleton] at h
  have r : Tendsto (fun a : ℝ => P.real (Set.Icc (-a) a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have pos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hp⟩ := (pos.and (r.eventually_lt_const (by norm_num : (0:ℝ)<1/16))).exists
  refine ⟨a,ha,?_⟩
  have sets : {x : ℝ | |x|≤a} = Set.Icc (-a) a := by ext x; simp only [Set.mem_ofPred_eq,Set.mem_Icc,abs_le]
  rwa [sets]

end
end SpinBlocks

/-! ## A counting estimate for small signals -/

namespace SpinBlocks
open MeasureTheory Finset
noncomputable section

/-- Counting small individual signals bounds the lower tail of their total absolute size.
Only the one-dimensional probabilities enter this estimate. -/
theorem sum_abs_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ) (hmX : ∀ i, Measurable (X i))
    (a : ℝ) (ha : 0 < a) (hsmall : ∀ i, P.real {w | |X i w| ≤ a} ≤ 1/16) :
    P.real {w | (∑ i, |X i w|) < a*m/2} ≤ 1/8 := by
  let bad (i : Fin m) := {w : Ω | |X i w| ≤ a}
  let B (i : Fin m) := (bad i).indicator (fun _ => (1:ℝ))
  let Z (w : Ω) := ∑ i, B i w
  have mb (i) : MeasurableSet (bad i) := measurableSet_le (hmX i).abs measurable_const
  have ib (i) : Integrable (B i) P := (integrable_const 1).indicator (mb i)
  have iz : Integrable Z P := integrable_finsetSum _ (fun i _ => ib i)
  have zb (w) : 0 ≤ Z w := sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have expb (i) : ∫ w, B i w ∂P = P.real (bad i) := by
    simpa only [B,Pi.one_def] using (integral_indicator_one (μ:=P) (mb i))
  have ez : ∫ w, Z w ∂P ≤ (m : ℝ)/16 := by
    calc
      _ = ∑ i, P.real (bad i) := by simp only [Z,integral_finsetSum _ (fun i _ => ib i),expb]
      _ ≤ ∑ _ : Fin m, (1/16:ℝ) := sum_le_sum fun i _ => hsmall i
      _ = _ := by simp; ring
  have lepoint (w) (i) : a*(1-B i w) ≤ |X i w| := by
    by_cases h : w ∈ bad i
    · simp [B,Set.indicator_of_mem h]
    · have haX : a < |X i w| := lt_of_not_ge h
      simp [B,Set.indicator_of_notMem h,haX.le]
  have incl : {w | (∑ i, |X i w|) < a*m/2} ⊆ {w | (m:ℝ)/2 ≤ Z w} := by
    intro w hw
    change (∑ i, |X i w|) < a*m/2 at hw
    have hs := sum_le_sum (s:=univ) (fun (i : Fin m) _ => lepoint w i)
    simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    change (m:ℝ)/2 ≤ Z w
    change a*((m:ℝ)-Z w) ≤ _ at hs
    nlinarith
  have mark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall zb) iz ((m:ℝ)/2)
  apply le_trans (measureReal_mono incl)
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  apply le_of_not_gt
  intro h
  nlinarith [mul_pos mpos (sub_pos.mpr h)]

end
end SpinBlocks

/-! ## Observation-measurable signs -/

namespace SpinBlocks
open MeasureTheory ProbabilityTheory Finset OMA.S_arxiv_1911_06943
noncomputable section

def selected (m : ℕ) : Ix m ⊕ Ix m → Prop := Sum.elim (· ∈ active m false) (· ∈ active m true)

def tag {I : Type*} (side : Bool) (i : I) : I ⊕ I := if side then .inr i else .inl i

theorem tag_selected (m : ℕ) (side : Bool) (i : Ix m) : selected m (tag side i) ↔ i∈active m side := by
  cases side <;> rfl

def observedField {m : ℕ} (side : Bool) (x : {i // selected m i} → ℝ) (s : Fin m) : ℝ :=
  ∑ t : Tail m, x ⟨tag side (blockIndex side s t), (tag_selected m side _).2
    (mem_map.mpr ⟨(s,t), mem_univ _,rfl⟩)⟩

def observedWeight {m : ℕ} (i : Ix m) (x : {i // selected m i} → ℝ) : ℝ :=
  ∏ j, spinFrom (observedField false x) (observedField true x) (i j)

theorem observedWeight_sq {m : ℕ} (i : Ix m) (x) : (observedWeight i x)^2=1 := by
  unfold observedWeight
  rw [← Finset.prod_pow]
  apply prod_eq_one
  intro j _
  rcases spinFrom_binary (observedField false x) (observedField true x) (i j) with h|h <;> rw [h] <;> norm_num

theorem measurable_observedWeight {m : ℕ} (i : Ix m) : Measurable (observedWeight i) := by
  unfold observedWeight
  apply Finset.measurable_prod
  intro j _
  apply measurable_spinFrom <;> (intro s; unfold observedField; fun_prop)

theorem observedWeight_normal {m : ℕ} (i : Ix m) (A B : Tensor (3*m) 4) :
    observedWeight i (fun j => Sum.elim A B j.val) = ∏ k, witness A B (i k) := by rfl

theorem measurable_witness (m : ℕ) :
    Measurable (fun w : Tensor (3*m) 4 × Tensor (3*m) 4 => witness w.1 w.2) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_spinFrom (fun s => (measurable_field false s).comp measurable_fst)
    (fun s => (measurable_field true s).comp measurable_snd) i

theorem witness_binary {m : ℕ} (A B : Tensor (3*m) 4) : witness A B ∈ binaryCube (3*m) :=
  spinFrom_binary _ _

theorem measurable_residual (m : ℕ) (side : Bool) :
    Measurable (fun w : Tensor (3*m) 4 × Tensor (3*m) 4 => residual side (if side then w.2 else w.1) (witness w.1 w.2)) := by
  unfold residual
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply Finset.measurable_sum <;> intro i _ <;>
    apply Measurable.mul <;> first | exact (measurable_pi_apply i).comp measurable_fst | exact (measurable_pi_apply i).comp measurable_snd |
        apply Finset.measurable_prod; intro j _; exact (measurable_pi_apply (i j)).comp (measurable_witness m)

end
end SpinBlocks

/-! ## The common-spin success probability -/

namespace SpinBlocks
open MeasureTheory ProbabilityTheory Finset Filter OMA.S_arxiv_1911_06943
open scoped Topology NNReal
noncomputable section

private theorem positive_outside_four {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E A B C D : Set Ω)
    (h : ∀ x, x ∉ A → x ∉ B → x ∉ C → x ∉ D → x∈E)
    (ha : P.real A ≤ 1/8) (hb : P.real B ≤ 1/8) (hc : P.real C ≤ 1/8) (hd : P.real D ≤ 1/8) :
    1/4 ≤ P.real E := by
  have cover : Set.univ ⊆ (((E ∪ A) ∪ B) ∪ C) ∪ D := by
    intro x _
    by_cases a : x∈A
    · exact Or.inl (Or.inl (Or.inl (Or.inr a)))
    by_cases b : x∈B
    · exact Or.inl (Or.inl (Or.inr b))
    by_cases c : x∈C
    · exact Or.inl (Or.inr c)
    by_cases d : x∈D
    · exact Or.inr d
    exact Or.inl (Or.inl (Or.inl (Or.inl (h x a b c d))))
  have hu := measureReal_mono (μ:=P) cover
  rw [probReal_univ] at hu
  linarith [measureReal_union_le (μ:=P) E A, measureReal_union_le (μ:=P) (E ∪ A) B,
    measureReal_union_le (μ:=P) ((E ∪ A) ∪ B) C, measureReal_union_le (μ:=P) (((E ∪ A) ∪ B) ∪ C) D]

abbrev DisorderPair (m : ℕ) := Tensor (3*m) 4 × Tensor (3*m) 4

def disorder {m : ℕ} (side : Bool) (w : DisorderPair m) : Tensor (3*m) 4 := if side then w.2 else w.1

def experiment (m : ℕ) := (tensorLaw (3*m) 4).prod (tensorLaw (3*m) 4)

private local instance tensorProb (n p : ℕ) : IsProbabilityMeasure (tensorLaw n p) := by
  unfold tensorLaw; infer_instance
private local instance experimentProb (m : ℕ) : IsProbabilityMeasure (experiment m) := by
  unfold experiment; infer_instance

def noise {m : ℕ} (side : Bool) (w : DisorderPair m) := residual side (disorder side w) (witness w.1 w.2)

private theorem signal_small (a : ℝ) (ha : 0 < a)
    (hs : (gaussianReal 0 (1/27)).real {x : ℝ | |x|≤a} ≤ 1/16)
    (m : ℕ) (hm : 0 < m) (b : Bool) :
    (experiment m).real {w | (∑ s, |field b (disorder b w) s|)<a*m/2} ≤ 1/8 := by
  have hproj : MeasurePreserving (disorder b) (experiment m) (tensorLaw (3*m) 4) := by
    cases b
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  apply sum_abs_small hm (fun s w => field b (disorder b w) s)
    (fun s => (measurable_field b s).comp hproj.measurable) a ha
  intro i
  have h := (field_law hm b i).comp hproj.hasLaw
  rw [← (h.measureReal_eq (p:=fun x => |x|≤a) (measurableSet_le measurable_id.abs measurable_const))] at hs
  exact hs

/-- A uniform second-moment tail for the unused energy implies a fixed positive probability
of finding this single binary spin below a strictly negative level for both disorders. -/
theorem common_from_tail
    (tail : ∀ (m : ℕ) (b : Bool) (t : ℝ), 0 < t →
      (experiment m).real {w | t ≤ |noise b w|} ≤ (3*m : ℕ)/t^2) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      (1/4 : ℝ) ≤ (experiment m).real {w |
        energy w.1 (witness w.1 w.2)/(3*m:ℕ) ≤ -a ∧
        energy w.2 (witness w.1 w.2)/(3*m:ℕ) ≤ -a} := by
  obtain ⟨t,ht,hs⟩ := normal_small_interval
  refine ⟨t/12, by positivity, ?_⟩
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  have threshold : ∀ᶠ m : ℕ in atTop, 384/t^2 ≤ (m:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 0,threshold] with m hm hl
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have big : 384 ≤ (m:ℝ)*t^2 := (div_le_iff₀ ht2).1 hl
  let T := t*(m:ℝ)/4
  have tpos : 0 < T := by dsimp [T]; positivity
  let A (b : Bool) := {w : DisorderPair m | (∑ s, |field b (disorder b w) s|) < t*m/2}
  let C (b : Bool) := {w : DisorderPair m | T ≤ |noise b w|}
  have sig b : (experiment m).real (A b) ≤ 1/8 := signal_small t ht hs.le m hm b
  have nz b : (experiment m).real (C b) ≤ 1/8 := by
    refine (tail m b T tpos).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos tpos)]
    push_cast
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right big mp.le]
  apply positive_outside_four (experiment m) _ (A false) (A true) (C false) (C true) _
    (sig false) (sig true) (nz false) (nz true)
  intro w af at' cf ct
  have good (b : Bool) (badS : w ∉ A b) (badR : w ∉ C b) :
      energy (disorder b w) (witness w.1 w.2)/(3*m:ℕ) ≤ -(t/12) := by
    have S : t*m/2 ≤ ∑ s, |field b (disorder b w) s| := le_of_not_gt badS
    have R : noise b w ≤ T := (le_abs_self _).trans (le_of_lt (lt_of_not_ge badR))
    have id := energy_split w.1 w.2 b
    change energy (disorder b w) (witness w.1 w.2) = -(∑ s, |field b (disorder b w) s|) + noise b w at id
    rw [id,div_le_iff₀ (by positivity : 0 < ((3*m:ℕ):ℝ))]
    push_cast
    dsimp [T] at R
    linarith
  exact ⟨good false af cf,good true at' ct⟩

end
end SpinBlocks

/-! ## Conclusion -/

namespace SpinBlocks
open MeasureTheory ProbabilityTheory Finset Filter OMA.S_arxiv_1911_06943

/-- The unused tensor coordinates retain centered Gaussian noise after the spins are selected. -/
theorem noise_tail (m : ℕ) (side : Bool) (a : ℝ) (ha : 0 < a) :
    (experiment m).real {w | a ≤ |noise side w|} ≤ (3*m:ℕ)/a^2 := by
  have h := SpinResidual.side_tail (3*m) (active m false) (active m true) side
    (observedWeight (m:=m)) measurable_observedWeight observedWeight_sq a ha
  have h' : (experiment m).real
        {w | a ≤ |∑ i ∈ (if side then active m true else active m false)ᶜ,
          (∏ j, witness w.1 w.2 (i j)) * (if side then w.2 i else w.1 i)|}
        ≤ (3*m:ℕ)/a^2 := by
    convert h using 1
    congr 1
  cases side <;> simpa only [Bool.false_eq_true,↓reduceIte,experiment,noise,residual,disorder,mul_comm] using h' 

end SpinBlocks

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_06943.main) := by
  obtain ⟨a, ha, hprob⟩ := SpinBlocks.common_from_tail SpinBlocks.noise_tail
  exact SpinElementary.refutes_from_common (fun _ w => SpinBlocks.witness w.1 w.2)
    (fun _ w => SpinBlocks.witness_binary w.1 w.2) SpinBlocks.measurable_witness a ha hprob

