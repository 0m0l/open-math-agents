import OMAReductions.R_Green87_green_87_variants_order_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

-- Derived from the merged proof of Green87.green_87.variants.order.R2.H2 (copied below,
-- its solution theorem renamed to parent_main), reusing its lemmas eq54, large_tail,
-- scale_ratio and the Ford dyadic estimate.

/-! Green 87. HymnOfLight. H2 follows from the dyadic ordered simplex bound of Ford. Includes both halves and needs only Mathlib. -/

/-! # Green 87: a uniform Poisson subset-sum lower bound
HymnOfLight. Based on Eberhard, Ford and Green, arXiv:1507.04465, Section 4.
The central block collision estimate is transferred to the exact Poisson mass
by applying the multinomial theorem twice in a count-vector algebra.
-/

namespace EFG
theorem boxes {k : ℕ} (f : Fin k → ℕ → ℝ) (s : Fin k → ℝ)
    (hp : ∀ j m, 0 ≤ f j m) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun a : Fin k → ℕ ↦ ∏ j, f j (a j)) (∏ j, s j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := ih (fun j ↦ f j.succ) (fun j ↦ s j.succ)
      (fun j ↦ hp j.succ) (fun j ↦ hs j.succ)
    have sm := (hs 0).summable.mul_of_nonneg t.summable (hp 0)
      (fun a ↦ Finset.prod_nonneg (fun j _ ↦ hp j.succ (a j)))
    apply (Fin.consEquiv (fun _ : Fin (k+1) ↦ ℕ)).hasSum_iff.mp
    simpa only [Fin.prod_univ_succ, Function.comp_def, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ] using (hs 0).mul t sm

noncomputable def wt (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * (x^n / n.factorial)

theorem wt_sum (x : ℝ) : HasSum (wt x) 1 := by
  change HasSum (fun n : ℕ ↦ Real.exp (-x) * (x^n / n.factorial)) 1
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  simpa [wt, ←Real.exp_eq_exp_ℝ, ←Real.exp_add] using h

theorem wt_first (x : ℝ) : HasSum (fun n : ℕ ↦ (n : ℝ) * wt x n) x := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have he (n : ℕ) : ((n + 1 : ℕ) : ℝ) * wt x (n+1) = x * wt x n := by
    simp [wt, Nat.factorial_succ, pow_succ]
    field_simp
  simp_rw [he]
  simpa using (wt_sum x).mul_left x

theorem wt_plus (x : ℝ) : HasSum (fun n : ℕ ↦ (1+(n:ℝ)) * wt x n) (1+x) := by
  simpa only [add_mul, one_mul] using (wt_sum x).add (wt_first x)
end EFG
namespace EFG
noncomputable def rate {k : ℕ} (j : Fin k) : ℝ := 1 / (j.val + 1 : ℕ)
noncomputable def weight {k : ℕ} (a : Fin k → ℕ) : ℝ := ∏ j, wt (rate j) (a j)
def N {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
    ∑ j, (j.val + 1) * (b j).val)).card

theorem weight_nonneg {k : ℕ} (a : Fin k → ℕ) : 0 ≤ weight a := by
  unfold weight wt rate
  positivity

theorem telesc (k : ℕ) : (∏ j : Fin k, (1 + rate j)) = (k+1:ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin k, (1 + rate j)) * (1 + 1 / ((k+1:ℕ):ℝ)) = _
    rw [ih]
    push_cast
    field_simp

theorem mass_bounds (k : ℕ) :
    Summable (fun a : Fin k → ℕ ↦ (N a : ℝ) * weight a) ∧
    1 ≤ ∑' a : Fin k → ℕ, (N a : ℝ) * weight a ∧
    (∑' a : Fin k → ℕ, (N a : ℝ) * weight a) ≤ ((k+1:ℕ):ℝ) := by
  classical
  have h0 : HasSum (@weight k) 1 := by
    unfold weight
    simpa [weight] using boxes (fun j : Fin k ↦ wt (rate j)) (fun _ ↦ 1)
      (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_sum (rate j))
  have h1 := boxes (fun (j : Fin k) (n : ℕ) ↦ (1+(n:ℝ))*wt (rate j) n)
    (fun j ↦ 1+rate j) (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_plus (rate j))
  have hi (a : Fin k → ℕ) : (N a : ℝ) * weight a ≤ ∏ j, ((1+(a j:ℝ))*wt (rate j) (a j)) := by
    rw [Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg a)
    have hn : N a ≤ ∏ j, (a j+1) := by
      exact Finset.card_image_le.trans (by simp [Fintype.card_pi])
    exact_mod_cast (by simpa [Nat.add_comm] using hn : N a ≤ ∏ j, (1+a j))
  have s := h1.summable.of_nonneg_of_le (fun a ↦ mul_nonneg (Nat.cast_nonneg (N a)) (weight_nonneg a)) hi
  refine ⟨s, ?_, ?_⟩
  · rw [← h0.tsum_eq]
    apply h0.summable.tsum_le_tsum _ s
    intro a
    have hn : 0 < N a := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    exact le_mul_of_one_le_left (weight_nonneg a) (by exact_mod_cast hn)
  · rw [← telesc, ← h1.tsum_eq]
    exact s.tsum_le_tsum hi h1.summable
end EFG
namespace EFG
def L {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem cut {k : ℕ} (a : Fin (k+1) → ℕ) :
    N a ≤ N (fun j : Fin k ↦ a j.castSucc) * (a (Fin.last k)+1) := by
  classical
  let S := L (fun j : Fin k ↦ a j.castSucc)
  let T := S ×ˢ Finset.range (a (Fin.last k)+1)
  let F (p : ℕ × ℕ) := p.1 + (k+1)*p.2
  have hs : L a ⊆ T.image F := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    let u := ∑ j : Fin k, (j.val+1)*(b j.castSucc).val
    refine Finset.mem_image.mpr ⟨(u,(b (Fin.last k)).val), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨fun j ↦ b j.castSucc, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_range.mpr (b _).isLt
    · rw [Fin.sum_univ_castSucc]; rfl
  calc
    N a ≤ (T.image F).card := Finset.card_le_card hs
    _ ≤ T.card := Finset.card_image_le
    _ = _ := by simp [T,S,N,L]

noncomputable def E (k : ℕ) := ∑' a : Fin k → ℕ, (N a : ℝ)*weight a

theorem grow (k : ℕ) : E (k+1) ≤ (1 + 1 / ((k+1:ℕ):ℝ)) * E k := by
  let f (n : ℕ) := (1+(n:ℝ)) * wt (1 / ((k+1:ℕ):ℝ)) n
  let g (a : Fin k → ℕ) := (N a:ℝ)*weight a
  have hf : HasSum f (1+1/((k+1:ℕ):ℝ)) := wt_plus _
  have hg : HasSum g (E k) := (mass_bounds k).1.hasSum
  have sm := hf.summable.mul_of_nonneg hg.summable (fun n ↦ by dsimp [f,wt]; positivity)
    (fun a ↦ mul_nonneg (Nat.cast_nonneg _) (weight_nonneg a))
  let e := Fin.snocEquiv (fun _ : Fin (k+1) ↦ ℕ)
  have ht := e.symm.hasSum_iff.mpr (hf.mul hg sm)
  apply ((mass_bounds (k+1)).1.tsum_le_tsum _ ht.summable).trans_eq ht.tsum_eq
  intro a
  change (N a:ℝ)*weight a ≤ f (a (Fin.last k)) * g (fun j ↦ a j.castSucc)
  have hc : (N a:ℝ) ≤ (N (fun j : Fin k ↦ a j.castSucc):ℝ) * ((a (Fin.last k):ℝ)+1) := by exact_mod_cast cut a
  refine (mul_le_mul_of_nonneg_right hc (weight_nonneg a)).trans_eq ?_
  have hw : weight a = weight (fun j : Fin k ↦ a j.castSucc) * wt (1 / ((k+1:ℕ):ℝ)) (a (Fin.last k)) := by
    unfold weight; rw [Fin.prod_univ_castSucc]; rfl
  rw [hw]; dsimp [f,g]; ring
end EFG
namespace EFG
theorem scale_antitone : Antitone (fun k : ℕ ↦ E k / ((k:ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := grow k
  push_cast at h ⊢
  have h₁ : (0:ℝ) < k+1 := by positivity
  have h₂ : (0:ℝ) < k+1+1 := by positivity
  apply (div_le_div_iff₀ h₂ h₁).mpr
  calc
    _ ≤ ((1 + 1 / ((k:ℝ)+1)) * E k) * (k+1) := mul_le_mul_of_nonneg_right h h₁.le
    _ = _ := by field_simp

theorem scale_ratio {l k : ℕ} (hl : 0 < l) (h : l ≤ k) :
    E k / (k:ℝ) ≤ E l / (l:ℝ) := by
  have hn : 0 ≤ E l := le_trans zero_le_one (mass_bounds l).2.1
  have h₁ : (0:ℝ) < l := by exact_mod_cast hl
  have h₂ : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le hl h
  have h₃ : (l:ℝ) ≤ k := by exact_mod_cast h
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp (scale_antitone h)
  apply (div_le_div_iff₀ h₂ h₁).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (l:ℝ)+1 by positivity)).mp
  calc
    _ = (E k * ((l:ℝ)+1)) * l := by ring
    _ ≤ (E l * ((k:ℝ)+1)) * l := mul_le_mul_of_nonneg_right hh h₁.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ hn]
end EFG
namespace EFG
theorem weight_eq {k : ℕ} (a : Fin k → ℕ) :
    weight a = ∏ j : Fin k, Real.exp (-(1 / ((j.val+1:ℕ):ℝ))) /
      ((a j).factorial * (((j.val+1:ℕ):ℝ) ^ a j)) := by
  apply Finset.prod_congr rfl
  intro j _
  simp only [wt,rate, div_eq_mul_inv, mul_inv_rev]
  ring
open Finset
noncomputable def layer {k : ℕ} (q : ℕ) : Finset (Fin k → ℕ) :=
  piAntidiag univ q

end EFG

namespace Green87Blocks
open Finset
end Green87Blocks

namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

end Green87Blocks
namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

noncomputable def mass (b : Fin J → ℕ) : ℝ := (∏ j, ((b j).factorial:ℝ))⁻¹

end Green87Blocks
namespace Green87Blocks
open Real
end Green87Blocks
namespace Green87Blocks
open Finset Real Fin.NatCast

end Green87Blocks

namespace Green87Blocks
open Finset
variable {α : Type*} [Fintype α]

end Green87Blocks
namespace Green87Blocks
open Finset

end Green87Blocks
namespace Green87Blocks
open Real Finset

end Green87Blocks
namespace Green87Blocks
open Real Finset
open Fin.NatCast

noncomputable def D : List ℕ → ℝ
  | [] => 0
  | b::bs => ((2:ℝ)^b/2) * (1+D bs)

end Green87Blocks
namespace Green87Blocks
open Real Finset
variable {J : ℕ} [NeZero J]

end Green87Blocks
namespace Green87Blocks
open Finset

def reachable {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  univ.image (fun b : (j : Fin k) → Fin (a j+1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem reachable_iff {k : ℕ} {a : Fin k → ℕ} {z : ℕ} :
    z ∈ reachable a ↔ ∃ u : Fin k → ℕ, (∀ i, u i ≤ a i) ∧ ∑ i, (i.val+1)*u i = z := by
  constructor
  · intro h; obtain ⟨b,_,hb⟩ := mem_image.mp h
    exact ⟨fun i ↦ (b i).val, fun i ↦ Nat.le_of_lt_succ (b i).isLt, hb⟩
  · rintro ⟨u,hu,hz⟩
    exact mem_image.mpr ⟨fun i ↦ ⟨u i,Nat.lt_succ_of_le (hu i)⟩,mem_univ _,hz⟩

def inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) (i : Fin k) : ℕ :=
  a i + if i = j then 1 else 0

theorem reachable_inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    reachable (inc a j) =
      reachable a ∪ (reachable a).image (fun z ↦ z + (j.val+1)) := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
    by_cases h : u j ≤ a j
    · apply mem_union_left; apply reachable_iff.mpr
      exact ⟨u, fun i ↦ by by_cases he : i=j; subst i; exact h; simpa [inc,he] using hu i,hs⟩
    · let v := Function.update u j (u j-1)
      have hv (i : Fin k) : v i ≤ a i := by
        by_cases he : i=j
        · subst i; have ht := hu j; simp [inc] at ht; simp [v]; omega
        · simpa [v,Function.update_of_ne he,inc,he] using hu i
      have heq (i : Fin k) : u i = inc v j i := by
        by_cases he : i=j
        · subst i; simp [inc,v]; omega
        · simp [inc,v,he]
      have hsum : (∑ i, (i.val+1)*v i) + (j.val+1) = z := by
        conv_rhs => rw [← hs]
        conv_rhs => enter [2,i]; rw [heq i]
        simp [inc,mul_add,mul_ite,sum_add_distrib]
      exact mem_union_right _ (mem_image.mpr ⟨_,reachable_iff.mpr ⟨v,hv,rfl⟩,hsum⟩)
  · intro hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
      exact reachable_iff.mpr ⟨u,fun i ↦ (hu i).trans (Nat.le_add_right _ _),hs⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := reachable_iff.mp hy
      refine reachable_iff.mpr ⟨inc u j,fun i ↦ Nat.add_le_add_right (hu i) _,?_⟩
      simp [inc,mul_add,mul_ite,sum_add_distrib]

end Green87Blocks
namespace Green87Blocks
open Finset

theorem reachable_zero (k : ℕ) : reachable (fun _ : Fin k ↦ 0) = {0} := by
  ext z
  rw [reachable_iff]
  constructor
  · rintro ⟨u,hu,hs⟩
    have he (i) : u i = 0 := Nat.eq_zero_of_le_zero (hu i)
    simpa [he] using hs.symm
  · intro hz
    exact ⟨fun _ ↦ 0,fun _ ↦ le_rfl, by simpa using (mem_singleton.mp hz).symm⟩

end Green87Blocks
namespace Green87Blocks
open Real Finset

end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
abbrev P (k : ℕ) := AddMonoidAlgebra ℝ (Fin k → ℕ)
def unitVec {k : ℕ} (j : Fin k) : Fin k → ℕ := fun i ↦ if i=j then 1 else 0
def evalP {k : ℕ} (a : Fin k → ℕ) : P k →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun u ↦ ((reachable (a+u)).card:ℝ))).comp (coeffLinearEquiv ℝ).toLinearMap
theorem eval_single {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) :
    evalP a (single u c) = c * (reachable (a+u)).card := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single u c) = _
  exact Finsupp.linearCombination_single .. 
theorem eval_shift {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) (p : P k) :
    evalP a (single u c*p) = c * evalP (a+u) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => simp [mul_add,h,g,map_add]
  | single v r => rw [single_mul_single,eval_single,eval_single,add_assoc,mul_assoc]

def C {k : ℕ} (r : ℝ) : P k := algebraMap ℝ _ r
theorem eval_const {k : ℕ} (a : Fin k → ℕ) (r : ℝ) (p : P k) :
    evalP a (C r * p) = r * evalP a p := by
  change evalP a (single 0 r * p) = _
  simpa using eval_shift a 0 r p

end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
theorem divided_multi {k n q : ℕ} (x : Fin n → P k) :
    C ((q.factorial:ℝ)⁻¹)*(∑ i, x i)^q =
    ∑ a ∈ piAntidiag univ q, C ((∏ i, ((a i).factorial:ℝ))⁻¹) * ∏ i, x i ^ a i := by
  rw [sum_pow_eq_sum_piAntidiag,mul_sum]
  apply sum_congr rfl; intro a ha
  rw [← mul_assoc]
  congr 1
  have hh := Nat.multinomial_spec univ a
  rw [(mem_piAntidiag.mp ha).1] at hh
  have hr : (∏ i, ((a i).factorial:ℝ))*(Nat.multinomial univ a:ℝ) = q.factorial := by exact_mod_cast hh
  change algebraMap ℝ _ _ * _ = algebraMap ℝ _ _
  rw [← map_natCast (algebraMap ℝ (P k)), ← map_mul]
  congr 1
  field_simp
  linarith

end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra Real
noncomputable section
theorem vector_mono {k : ℕ} (a : Fin k → ℕ) :
    ∑ j, a j • unitVec j = a := by
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,unitVec,mul_ite]

theorem flat_eval {k : ℕ} (q : ℕ) (w : Fin k → ℝ) :
    evalP (0 : Fin k → ℕ) (C ((q.factorial:ℝ)⁻¹)*(∑ j, single (unitVec j) (w j))^q) =
      ∑ a ∈ EFG.layer q, (EFG.N a:ℝ) * ((∏ j, w j ^ a j) / ∏ j, ((a j).factorial:ℝ)) := by
  rw [divided_multi,map_sum]
  apply sum_congr rfl; intro a _
  rw [eval_const]
  simp only [single_pow,prod_single,vector_mono,eval_single,zero_add]
  change _ = (↑(reachable a).card:ℝ)*_
  ring
end
end Green87Blocks
namespace Green87Blocks
open Real Finset
theorem weight_flat {k : ℕ} (a : Fin k → ℕ) :
    exp (harmonic k:ℝ)*EFG.weight a = (∏ j, (EFG.rate j)^(a j)) / ∏ j, ((a j).factorial:ℝ) := by
  have hr : ∑ j : Fin k, EFG.rate j = (harmonic k:ℝ) := by
    simp [EFG.rate,harmonic,one_div]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) k
  simp only [EFG.weight,EFG.wt,prod_mul_distrib,prod_div_distrib,← exp_sum,sum_neg_distrib,hr,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

end Green87Blocks
namespace Green87Blocks
open Real
end Green87Blocks
namespace Green87Blocks
open Real Asymptotics Filter
end Green87Blocks
open Real Asymptotics Filter
namespace EFG
open Finset Real
theorem mem_layer {k q : ℕ} (a : Fin k → ℕ) : a ∈ layer q ↔ ∑ j, a j = q := by
  simp [layer]

theorem layer_hasSum {k : ℕ} (f : (Fin k → ℕ) → ℝ) (z : ℝ) (h : HasSum f z) :
    HasSum (fun q ↦ ∑ a ∈ layer q, f a) z := by
  classical
  have h' := h.tsum_fiberwise (fun a : Fin k → ℕ ↦ ∑ i, a i)
  convert (preTransparency := .instances) h' using 1
  funext q
  have hs : ((fun a : Fin k → ℕ ↦ ∑ i, a i) ⁻¹' {q}) = (↑(layer (k:=k) q) : Set (Fin k → ℕ)) := by
    ext a; simp [mem_layer]
  rw [hs]
  exact (Finset.tsum_subtype (layer q) f).symm

end EFG

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def H (n : ℕ) : ℝ := harmonic n
theorem H_step (n : ℕ) : H (n+1) = H n + ((n:ℝ)+1)⁻¹ := by simp [H,harmonic_succ]
theorem H_mono : Monotone H := monotone_nat_of_le_succ fun n ↦ by rw [H_step]; exact le_add_of_nonneg_right (by positivity)
theorem H_pos {k : ℕ} (hk : 0 < k) : 0 < H k :=
  lt_of_lt_of_le (by norm_num [H,harmonic] : 0 < H 1) (H_mono hk)

def cell {k r : ℕ} (a : Fin r → Fin k) : Set (Fin r → ℝ) :=
  Set.univ.pi (fun i ↦ Set.Ioc (H (a i).val/H k) (H ((a i).val+1)/H k))

theorem mem_cell {k r} (a : Fin r → Fin k) (x : Fin r → ℝ) :
    x ∈ cell a ↔ ∀ i, H (a i).val/H k < x i ∧ x i ≤ H ((a i).val+1)/H k := by simp [cell,Set.mem_pi]

theorem cell_meas {k r} (a : Fin r → Fin k) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

theorem cell_unique {k r} (hk : 0 < k) {a b : Fin r → Fin k} {x : Fin r → ℝ}
    (ha : x ∈ cell a) (hb : x ∈ cell b) : a=b := by
  have haux {u v : Fin k} {y : ℝ} (hl : H u.val/H k < y) (hr : y ≤ H (v.val+1)/H k) : u ≤ v := by
    by_contra! hh
    have h := div_le_div_of_nonneg_right (H_mono (show v.val+1 ≤ u.val from hh)) (H_pos hk).le
    linarith
  funext i
  exact le_antisymm (haux ((mem_cell _ _).mp ha i).1 ((mem_cell _ _).mp hb i).2)
    (haux ((mem_cell _ _).mp hb i).1 ((mem_cell _ _).mp ha i).2)

theorem cell_mass {k r} (hk : 0 < k) (a : Fin r → Fin k) :
    volume.real (cell a) * (H k)^r = ∏ i, (((a i).val:ℝ)+1)⁻¹ := by
  rw [Measure.real,cell,volume_pi_pi,ENNReal.toReal_prod]
  rw [show H k ^ r = ∏ _i : Fin r, H k by simp]
  simp only [Real.volume_Ioc,card_univ,Fintype.card_fin]
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (H_mono (Nat.le_succ _)) (H_pos hk).le)),H_step]
  field_simp [(H_pos hk).ne']
  <;> ring
end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def count {r} (a : Fin r → ℕ) : ℕ := (univ.image fun s : Finset (Fin r) ↦ ∑ i ∈ s, a i).card

theorem subset_cut {r} (a : Fin r → ℕ) (s : Finset (Fin r)) :
    count a ≤ (1+∑ i ∈ s, a i)*2^(r-s.card) := by
  classical
  let T := range (1+∑ i ∈ s, a i) ×ˢ sᶜ.powerset
  let f (p : ℕ × Finset (Fin r)) := p.1 + ∑ i ∈ p.2, a i
  have h : (univ.image fun u : Finset (Fin r) ↦ ∑ i ∈ u, a i) ⊆ T.image f := by
    intro z hz; obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(∑ i ∈ u ∩ s, a i,u \ s), mem_product.mpr ⟨mem_range.mpr ?_,mem_powerset.mpr ?_⟩,?_⟩
    · have h := sum_le_sum_of_subset (inter_subset_right (s₁:=u) (s₂:=s)) (f:=a)
      omega
    · intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2
    · exact sum_inter_add_sum_sdiff u s a
  exact (card_le_card h).trans (card_image_le.trans (by simp [T,Finset.card_compl]))

theorem count_perm {r} (a : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    count (a ∘ σ) = count a := by
  classical
  unfold count
  congr 1; ext z
  constructor
  · rintro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨s.map σ.toEmbedding,mem_univ _,by simp [Function.comp_def]⟩
  · rintro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨s.map σ.symm.toEmbedding,mem_univ _,by simp [Function.comp_def]⟩

def pre {r} (j : Fin (r+1)) := (univ : Finset (Fin r)).filter fun i ↦ i.val < j.val
theorem card_pre {r} (j : Fin (r+1)) : (pre j).card = j.val := by
  classical
  have h : (pre j).map Fin.valEmbedding = range j.val := by
    ext n
    constructor
    · intro hn; obtain ⟨i,hi,rfl⟩ := mem_map.mp hn; exact mem_range.mpr (mem_filter.mp hi).2
    · intro hn; have ht := mem_range.mp hn
      exact mem_map.mpr ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  simpa using congrArg card h

def integrand (k r : ℕ) (x : Fin r → ℝ) :=
    univ.inf' univ_nonempty (fun j : Fin (r+1) ↦
      (1+∑ i ∈ pre j, (k:ℝ)^(x i)) / (2:ℝ)^j.val)

theorem integrand_nonneg {k r} (x : Fin r → ℝ) : 0 ≤ integrand k r x := by
  apply le_inf'; intro j _; positivity

theorem integrand_cont {k r} (hk : 0 < k) : Continuous (integrand k r) := by
  apply Continuous.finset_inf'_apply; intro j _
  fun_prop (disch := positivity)

theorem cut_cell {k r} (hk : 0 < k) (a : Fin r → Fin k) (x : Fin r → ℝ)
    (hx : x ∈ cell a) (σ : Equiv.Perm (Fin r)) :
    (count (fun i ↦ (a i).val+1):ℝ) ≤ exp 1*(2:ℝ)^r*integrand k r (x ∘ σ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h0 (i) : 0 ≤ x i := by
    have h := ((mem_cell _ _).mp hx i).1
    have hH : 0 ≤ H (a i).val := by unfold H harmonic; positivity
    exact (div_nonneg hH (H_pos hk).le).trans h.le
  have h1 (i) : x i ≤ 1 := ((mem_cell _ _).mp hx i).2.trans ((div_le_one (H_pos hk)).mpr (H_mono (a i).isLt))
  have hlen (i) : ((a i).val:ℝ)+1 ≤ exp 1*(k:ℝ)^(x i) := by
    have hh := log_add_one_le_harmonic (a i).val
    push_cast at hh
    have ha := (div_lt_iff₀ (H_pos hk)).mp (((mem_cell _ _).mp hx i).1)
    have hb := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (h0 i)
    rw [Real.rpow_def_of_pos hk', ← exp_add,← Real.log_le_iff_le_exp (by positivity)]
    dsimp [H] at ha; nlinarith [h1 i]
  apply (div_le_iff₀' (by positivity)).mp
  apply le_inf'; intro j _
  have hc := subset_cut ((fun i ↦ (a i).val+1) ∘ σ) (pre j)
  rw [count_perm,card_pre] at hc
  have hreal : (count (fun i ↦ (a i).val+1):ℝ) ≤
      (1+∑ i ∈ pre j, (((a (σ i)).val:ℝ)+1))*(2:ℝ)^(r-j.val) := by exact_mod_cast hc
  apply (div_le_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hs := sum_le_sum (s:=pre j) (fun i _ ↦ hlen (σ i))
  rw [← mul_sum] at hs
  have hb : (1+∑ i ∈ pre j, (((a (σ i)).val:ℝ)+1)) ≤ exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))) := by
    rw [mul_add,mul_one]; linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
  have hpow : (2:ℝ)^(r-j.val)*2^j.val=2^r := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  dsimp [Function.comp_def]
  calc
    _ ≤ ((exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))))*2^(r-j.val))*2^j.val :=
      mul_le_mul_of_nonneg_right (hreal.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (by positivity)
    _ = _ := by linear_combination (exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))))*hpow
end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def cube (r : ℕ) : Set (Fin r → ℝ) := Set.Icc 0 1
def simplex (r : ℕ) : Set (Fin r → ℝ) := cube r ∩ {x | Monotone x}
theorem simplex_closed (r : ℕ) : IsClosed (simplex r) := by
  apply isClosed_Icc.inter
  simp only [Monotone,Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)
theorem cell_cube {r k} (hk : 0 < k) (a : Fin r → Fin k) {x} (hx : x ∈ cell a) : x ∈ cube r := by
  constructor <;> intro i
  · exact (div_nonneg (by unfold H harmonic; positivity) (H_pos hk).le).trans (((mem_cell _ _).mp hx i).1.le)
  · exact ((mem_cell _ _).mp hx i).2.trans ((div_le_one (H_pos hk)).mpr (H_mono (a i).isLt))
def permute {r} (σ : Equiv.Perm (Fin r)) := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm
theorem permute_eq {r} (σ : Equiv.Perm (Fin r)) (x : Fin r → ℝ) : permute σ x = x ∘ σ := by
  funext i; simp [permute,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
def U (k r : ℕ) := ∫ x in simplex r, integrand k r x
def Lsum (k r : ℕ) := ∑ a : Fin r → Fin k,
  (count (fun i ↦ (a i).val+1):ℝ) * ∏ i, (((a i).val:ℝ)+1)⁻¹

/-- Eberhard–Ford–Green Lemma 5.1, including the empty tuple, with explicit constant e. -/
theorem lemma51 (k r : ℕ) (hk : 0 < k) :
    Lsum k r ≤ exp 1 * (2*H k)^r * r.factorial * U k r := by
  classical
  let n (a : Fin r → Fin k) : ℝ := count (fun i ↦ (a i).val+1)
  let F (a : Fin r → Fin k) := (cell a).indicator (fun _ ↦ n a)
  let g := (simplex r).indicator (integrand k r)
  let G (σ : Equiv.Perm (Fin r)) := g ∘ permute σ
  let C := exp 1*(2:ℝ)^r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : Integrable g := (integrable_indicator_iff (simplex_closed r).measurableSet).mpr
    (((integrand_cont hk).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:Fin r → ℝ)) (b:=1))).mono_set Set.inter_subset_left)
  have hG (σ) : Integrable (G σ) := (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integrable_comp_emb
    (permute σ).measurableEmbedding |>.2 hg
  have hF (a : Fin r → Fin k) : Integrable (F a) := (integrable_indicator_iff (cell_meas a)).mpr
    (integrableOn_const (ne_of_lt ((measure_mono (show cell a ⊆ cube r from fun _ h ↦ cell_cube hk a h)).trans_lt isCompact_Icc.measure_lt_top)))
  have hGn (σ) (x) : 0 ≤ G σ x := Set.indicator_nonneg (fun y _ ↦ integrand_nonneg y) _
  have hpoint (x : Fin r → ℝ) : ∑ a, F a x ≤ C * ∑ σ, G σ x := by
    by_cases ex : ∃ a : Fin r → Fin k, x ∈ cell a
    · obtain ⟨a,ha⟩ := ex
      rw [sum_eq_single a]
      · rw [show F a x = n a from Set.indicator_of_mem ha _]
        let σ := Tuple.sort x
        have hs : permute σ x ∈ simplex r := by
          rw [permute_eq]
          exact ⟨⟨fun i ↦ (cell_cube hk a ha).1 (σ i),fun i ↦ (cell_cube hk a ha).2 (σ i)⟩,Tuple.monotone_sort x⟩
        have hh : G σ x = integrand k r (x ∘ σ) := by
          change (simplex r).indicator _ (permute σ x) = _
          rw [Set.indicator_of_mem hs,permute_eq]
        exact (cut_cell hk a x ha σ).trans (mul_le_mul_of_nonneg_left (hh ▸ single_le_sum (fun t _ ↦ hGn t x) (mem_univ σ)) hC)
      · intro b _ hb; exact Set.indicator_of_notMem (fun h ↦ hb (cell_unique hk h ha)) _
      · simp
    · push_neg at ex
      simp only [F,Set.indicator_of_notMem (ex _),sum_const_zero]
      exact mul_nonneg hC (sum_nonneg fun σ _ ↦ hGn σ x)
  have h := integral_mono (integrable_finsetSum _ (fun a _ ↦ hF a))
    ((integrable_finsetSum _ (fun σ _ ↦ hG σ)).const_mul C) hpoint
  rw [integral_finsetSum,integral_const_mul,integral_finsetSum] at h
  · have hfi (a) : ∫ x, F a x = volume.real (cell a) * n a := by
      exact integral_indicator_const _ (cell_meas a)
    have hgi (σ) : ∫ x, G σ x = U k r := by
      exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integral_comp (permute σ).measurableEmbedding _).trans
        (integral_indicator (simplex_closed r).measurableSet)
    simp_rw [hfi,hgi] at h
    simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      Lsum k r = (∑ a, volume.real (cell a)*n a) * (H k)^r := by
        rw [sum_mul]; apply sum_congr rfl; intro a _
        rw [mul_right_comm,cell_mass hk]; ring
      _ ≤ _ := by
        convert (preTransparency := .instances) mul_le_mul_of_nonneg_right h (pow_nonneg (H_pos hk).le r) using 1
        dsimp [C]; rw [mul_pow]; ring
  · exact fun σ _ ↦ hG σ
  · exact fun a _ ↦ hF a
end
end Green87Upper

namespace Green87Upper
open Finset Green87Blocks AddMonoidAlgebra Real
noncomputable section
def hist {k r} (a : Fin r → Fin k) := ∑ i, unitVec (a i)
def sums {r} (v : Fin r → ℕ) := univ.image fun s : Finset (Fin r) ↦ ∑ i ∈ s, v i
theorem sums_next {r} (v : Fin (r+1) → ℕ) :
    sums v = sums (fun i ↦ v i.succ) ∪ (sums (fun i ↦ v i.succ)).image (fun z ↦ z+v 0) := by
  classical
  ext z; constructor
  · intro h; obtain ⟨s,_,rfl⟩ := mem_image.mp h
    let t := s.preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    have he : (∑ i ∈ s, v i) = (if 0 ∈ s then v 0 else 0) + ∑ i ∈ t, v i.succ := by
      rw [← sum_filter_add_sum_filter_not s (fun i ↦ i=0)]
      have hu : s.filter (fun i ↦ i ≠ 0) = t.map (Fin.succEmb _) := by
        ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [t]
        exact (Finset.mem_preimage).symm
      rw [hu,sum_map]; simp [Finset.sum_filter]
    by_cases hz : 0 ∈ s
    · apply mem_union_right
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_univ _,rfl⟩,by simpa [hz,add_comm] using he.symm⟩
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ _,by simpa [hz] using he.symm⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨t.map (Fin.succEmb _),mem_univ _,by simp⟩
    · obtain ⟨_,ht,rfl⟩ := mem_image.mp h
      obtain ⟨t,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨insert 0 (t.map (Fin.succEmb _)),mem_univ _,by simp [add_comm]⟩

theorem hist_sums {k r} (a : Fin r → Fin k) :
    reachable (hist a) = sums (fun i ↦ (a i).val+1) := by
  induction r with
  | zero =>
    have he : hist a = (fun _ ↦ 0) := by simp [hist]; rfl
    rw [he,reachable_zero]; unfold sums; ext z; constructor
    · intro hz; exact mem_image.mpr ⟨∅,mem_univ _,by simpa using (mem_singleton.mp hz).symm⟩
    · intro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz; have : s = ∅ := Subsingleton.elim _ _; simp [this]
  | succ r ih =>
    rw [sums_next,← ih (fun i ↦ a i.succ)]
    have h : hist a = inc (hist (fun i ↦ a i.succ)) (a 0) := by
      rw [hist,Fin.sum_univ_succ]; funext i; simp [inc,hist,unitVec,add_comm,Finset.sum_apply]
    rw [h,reachable_inc]

theorem layer_eq (k r : ℕ) :
    (∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a) =
      exp (-H k) / r.factorial * Lsum k r := by
  let p : P k := ∑ j, single (unitVec j) (EFG.rate j)
  have h := flat_eval r (@EFG.rate k)
  change evalP 0 (C _ * p^r) = _ at h
  rw [eval_const] at h
  have hsum : evalP 0 (p^r) = Lsum k r := by
    dsimp [p]
    rw [Finset.sum_pow']
    simp only [Fintype.piFinset_univ,map_sum,prod_single,eval_single,zero_add]
    apply sum_congr rfl; intro a _
    change _ * ((reachable (hist a)).card:ℝ) = _
    rw [hist_sums]; dsimp [EFG.rate,count,sums]; push_cast; ring
  rw [hsum] at h
  simp_rw [← weight_flat,← mul_assoc] at h
  have hh : (r.factorial:ℝ)⁻¹ * Lsum k r = exp (H k) * ∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a := by
    rw [mul_sum]; convert (preTransparency := .instances) h using 1
    apply sum_congr rfl; intro a _; unfold H; ring
  rw [exp_neg]; unfold H at *
  field_simp at hh ⊢
  linarith
end
end Green87Upper

namespace Green87Upper
open Finset Real Filter
noncomputable section
theorem layer_upper (k r : ℕ) (hk : 0 < k) :
    (∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a) ≤
    exp 1 * exp (-H k) * (2*H k)^r * U k r := by
  rw [layer_eq]
  calc
    _ ≤ exp (-H k) / r.factorial * (exp 1 * (2*H k)^r * r.factorial * U k r) :=
      mul_le_mul_of_nonneg_left (lemma51 k r hk) (by positivity)
    _ = _ := by field_simp

/-- Partial-sum version of (5.4): any uniform majorant passes to the Poisson expectation. -/
theorem expectation_upper (k : ℕ) (hk : 0 < k) (B : ℝ)
    (hb : ∀ R, exp 1 * exp (-H k) * ∑ r ∈ range R, (2*H k)^r * U k r ≤ B) :
    EFG.E k ≤ B := by
  let f := fun a : Fin k → ℕ ↦ (EFG.N a : ℝ) * EFG.weight a
  have hs := EFG.layer_hasSum f (EFG.E k) (EFG.mass_bounds k).1.hasSum
  apply le_of_tendsto hs.tendsto_sum_nat
  apply Eventually.of_forall
  intro R
  apply le_trans _ (hb R)
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  simpa [mul_assoc] using layer_upper k r hk
end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory Filter
noncomputable section
theorem ae_coords (r : ℕ) : ∀ᵐ x : Fin r → ℝ, Function.Injective x := by
  have H (i j : Fin r) (h : i ≠ j) : ∀ᵐ x : Fin r → ℝ, x i ≠ x j := by
    let l : (Fin r → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    have hn : LinearMap.ker l ≠ ⊤ := by
      intro he
      have hm : (Pi.single i (1:ℝ)) ∈ LinearMap.ker l := he ▸ Submodule.mem_top
      simpa [LinearMap.mem_ker,l,Pi.single_eq_of_ne h.symm] using hm
    have hh := Measure.addHaar_submodule volume _ hn
    rw [ae_iff]
    convert (preTransparency := .instances) hh using 2
    ext x; simp [l,LinearMap.mem_ker,sub_eq_zero]
  change ∀ᵐ x : Fin r → ℝ, ∀ ⦃i j : Fin r⦄, x i = x j → i = j
  apply ae_all_iff.mpr; intro i
  apply ae_all_iff.mpr; intro j
  by_cases h : i=j
  · exact Eventually.of_forall fun _ _ ↦ h
  · filter_upwards [H i j h] with x hx using fun he ↦ (hx he).elim

theorem simplex_vol (r : ℕ) : (r.factorial:ℝ) * volume.real (simplex r) = 1 := by
  classical
  let g := (simplex r).indicator (fun _ ↦ (1:ℝ))
  let G (σ : Equiv.Perm (Fin r)) := g ∘ permute σ
  have hg : Integrable g := (integrable_indicator_iff (simplex_closed r).measurableSet).mpr
    (integrableOn_const ((measure_mono (show simplex r ⊆ cube r from Set.inter_subset_left)).trans_lt isCompact_Icc.measure_lt_top).ne)
  have hi (σ) : Integrable (G σ) := (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integrable_comp_emb
    (permute σ).measurableEmbedding |>.2 hg
  have he : (fun x ↦ ∑ σ, G σ x) =ᵐ[volume] (cube r).indicator (fun _ ↦ (1:ℝ)) := by
    filter_upwards [ae_coords r] with x hx
    by_cases hc : x ∈ cube r
    · rw [Set.indicator_of_mem hc, sum_eq_single (Tuple.sort x)]
      · change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute _ x) = 1
        refine Set.indicator_of_mem ?_ _
        rw [permute_eq]
        exact ⟨⟨fun i ↦ hc.1 (Tuple.sort x i), fun i ↦ hc.2 (Tuple.sort x i)⟩,Tuple.monotone_sort _⟩
      · intro σ _ hn
        change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute σ x) = 0
        refine Set.indicator_of_notMem ?_ _
        intro hs; apply hn; apply Equiv.ext; intro i; apply hx
        have h : Monotone (x ∘ σ) := by simpa [permute_eq] using hs.2
        exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) i
      · simp
    · rw [Set.indicator_of_notMem hc]
      apply sum_eq_zero; intro σ _
      change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute σ x) = 0
      refine Set.indicator_of_notMem ?_ _
      intro hs; apply hc
      rw [permute_eq] at hs
      exact ⟨fun i ↦ by simpa using hs.1.1 (σ.symm i),fun i ↦ by simpa using hs.1.2 (σ.symm i)⟩
  have h := integral_congr_ae he
  rw [integral_finsetSum _ (fun σ _ ↦ hi σ),integral_indicator_const _ (show MeasurableSet (cube r) from measurableSet_Icc)] at h
  have hg' (σ) : ∫ x, G σ x = volume.real (simplex r) := by
    rw [show ∫ x, G σ x = ∫ x, g x from (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integral_comp (permute σ).measurableEmbedding g]
    simp [g,integral_indicator_const _ (simplex_closed r).measurableSet]
  simpa [hg',Fintype.card_perm,cube,Measure.real,Real.volume_Icc_pi] using h
end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory
noncomputable section
theorem U_nonneg (k r : ℕ) : 0 ≤ U k r := integral_nonneg fun _ ↦ integrand_nonneg _

theorem U_le (k r : ℕ) (hk : 0 < k) : U k r ≤ 1 / (r.factorial : ℝ) := by
  have him (x : Fin r → ℝ) : integrand k r x ≤ 1 := by
    have h := Finset.inf'_le (s:=univ) (f:=fun j : Fin (r+1) ↦ (1+∑ i ∈ pre j, (k:ℝ)^(x i)) / (2:ℝ)^j.val) (mem_univ 0)
    change integrand k r x ≤ _ at h
    simpa [pre] using h
  have hg : IntegrableOn (integrand k r) (simplex r) :=
    (((integrand_cont hk).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:Fin r → ℝ)) (b:=1))).mono_set Set.inter_subset_left)
  have hc : IntegrableOn (fun _ : Fin r → ℝ ↦ (1:ℝ)) (simplex r) := integrableOn_const
    ((measure_mono (show simplex r ⊆ cube r from Set.inter_subset_left)).trans_lt isCompact_Icc.measure_lt_top).ne
  calc
    U k r ≤ ∫ _x in simplex r, (1:ℝ) := integral_mono hg hc him
    _ = _ := by simp only [setIntegral_const,smul_eq_mul,mul_one]; apply (eq_div_iff (by positivity)).2; rw [mul_comm,simplex_vol]

theorem simplex_summable (k : ℕ) (hk : 0 < k) : Summable (fun r : ℕ ↦ (2*H k)^r * U k r) := by
  have hH := H_pos hk
  apply Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (U_nonneg k r)) _ (Real.summable_pow_div_factorial (2*H k))
  intro r
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (U_le k r hk) (show 0 ≤ (2*H k)^r by positivity)

/-- EFG (5.4), with the exact Poisson factor and an absolutely convergent right-hand side. -/
theorem eq54 (k : ℕ) (hk : 0 < k) :
    EFG.E k ≤ exp 1 * exp (-H k) * ∑' r : ℕ, (2*H k)^r * U k r := by
  refine expectation_upper k hk _ (fun R ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hH := H_pos hk
  apply (simplex_summable k hk).sum_le_tsum
  intro r _
  exact mul_nonneg (by positivity) (U_nonneg k r)
end
end Green87Upper

namespace Green87Upper
open Real Finset
noncomputable section
def cutoff (k : ℕ) := Nat.clog 4 (k^20)
theorem large_tail (k : ℕ) (hk : 0 < k) :
    (∑' n : ℕ, (2*H k)^(n+cutoff k) * U k (n+cutoff k)) ≤ exp 8 / (k:ℝ)^12 := by
  let T := cutoff k
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hH := H_pos hk
  let b := fun n : ℕ ↦ (8*H k)^n / (n.factorial:ℝ)
  have hb : HasSum b (exp (8*H k)) := by simpa [b,← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (8*H k)
  have hT : (k:ℝ)^20 ≤ (4:ℝ)^T := by
    exact_mod_cast Nat.le_pow_clog (b:=4) (by decide) (k^20)
  have hcomp (n : ℕ) : (2*H k)^(n+T)*U k (n+T) ≤ ((4:ℝ)^T)⁻¹ * b (n+T) := by
    apply (mul_le_mul_of_nonneg_left (U_le k _ hk) (show 0 ≤ (2*H k)^(n+T) by positivity)).trans
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [b]; rw [show 8*H k = (2*H k)*4 by ring, mul_pow]
    rw [mul_right_comm]; simp only [one_div,div_eq_mul_inv,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [mul_pow,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show T ≤ n+T by omega)) (by positivity)
  have hshift := (summable_nat_add_iff T).2 hb.summable
  have htail := ((simplex_summable k hk).comp_injective (add_left_injective T)).tsum_le_tsum hcomp (hshift.mul_left _)
  rw [tsum_mul_left] at htail
  have he : (∑' n : ℕ, b (n+T)) ≤ exp (8*H k) := by
    have h := hb.summable.sum_add_tsum_nat_add T
    rw [hb.tsum_eq] at h
    have hz : 0 ≤ ∑ i ∈ range T, b i := sum_nonneg fun i _ ↦ by dsimp [b]; positivity
    linarith
  have hexp : exp (8*H k) ≤ exp 8 * (k:ℝ)^8 := by
    have h := harmonic_le_one_add_log k
    calc
      _ ≤ exp (8+8*log (k:ℝ)) := by apply exp_le_exp.mpr; unfold H; linarith
      _ = _ := by rw [exp_add,show 8*log (k:ℝ) = (8:ℕ)*log (k:ℝ) by norm_num,exp_nat_mul,exp_log hk']
  apply htail.trans
  apply (mul_le_mul_of_nonneg_left (he.trans hexp) (inv_nonneg.mpr (by positivity))).trans
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    exp 8 * (k:ℝ)^8 * (k:ℝ)^12 = exp 8 * (k:ℝ)^20 := by ring
    _ ≤ _ := by gcongr

end
end Green87Upper

namespace EFG
open Real

end EFG

open Finset Real
namespace EFG

end EFG

namespace Green87Ford
open EFG Real Finset
noncomputable section
def G (n : ℕ) := (1+((n:ℝ)+1)^2)*(3/4:ℝ)^n
def B := 2*∑' n, G n

def F (m r : ℕ) (x : ℝ) := (1+((m:ℝ)-r)^2)*min ((2:ℝ)^r) (2^m)*x^r/(r+1).factorial

end
end Green87Ford

namespace Green87Ford
open Real Finset EFG Green87Upper
noncomputable section
/-- Dyadic specialization of Ford's simplex estimate, with a two-piece denominator. -/
def Ford (D : ℝ) : Prop := ∀ m r : ℕ, r < cutoff (2^m) →
  U (2^m) r ≤ D*(1+((m:ℝ)-r)^2)/(r+1).factorial * min 1 ((2:ℝ)^m/2^r)

end
end Green87Ford

namespace Green87Ford
open Real EFG Green87Upper
end Green87Ford

namespace Green87Ford
open Real EFG Asymptotics Filter
end Green87Ford

namespace Green87Ford
open Asymptotics Real Finset EFG Green87Upper MeasureTheory
noncomputable section
end
end Green87Ford

namespace Green87Level
open Green87Upper Green87Ford Finset MeasureTheory Real
noncomputable section
def prefixMass (m : ℕ) {r : ℕ} (j : Fin (r+1)) (x : Fin r → ℝ) :=
  ∑ i ∈ pre j, ((2^m:ℕ):ℝ)^(x i)
def T (r m g : ℕ) := simplex r ∩ {x | ∀ j : Fin (r+1), 0 < j.val →
  (2:ℝ)^j.val ≤ (2:ℝ)^g * prefixMass m j x}
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
def p (j : ℕ) := ((j:ℝ)+6)^3
def w (j : ℕ) := p j / (2:ℝ)^j
end
end Green87Level

namespace Green87Level
open Real Finset
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Level
open Real Finset EFG Green87Upper Green87Ford
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Real Finset
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Real Finset
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Measure
open Finset MeasureTheory Real Green87Upper Green87Level
noncomputable section
def S (r m u : ℕ) := simplex r ∩ {x | ∀ i : Fin r, (i.val:ℝ)+1 ≤ u+m*x i}
def R (r m u b t : ℕ) := S r m u ∩ {x | ∃ i : Fin r, ∃ hb : b ≤ i.val,
  u+m*x i ≤ (i.val:ℝ)+2 ∧
  (i.val:ℝ)+1 ≤ u+t+m*x ⟨i.val-b,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩}
end
end Green87Measure
namespace Green87Measure
open Finset Real
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Level Finset Real
noncomputable section
def poly (r m u : ℕ) := ((u:ℝ)+1)*((u:ℝ)+1+m-r)^2
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section
theorem rate (d n s : ℕ) (h : d-n ≤ s+4) :
    (1:ℝ)/8^s ≤ 256/(4:ℝ)^(d-n) /2^s := by
  apply (div_le_iff₀ (by positivity)).2
  rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) h
  rw [pow_add] at hh
  calc
    _ ≤ ((4:ℝ)^s*4^4)*2^s := by simpa using mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^s)
    _ = _ := by rw [show (8:ℝ)=4*2 by norm_num,mul_pow]; ring
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Green87Ford Real
end Green87Measure
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
end
end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
end
end Green87Ball
open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section
end
end Green87Ball

open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section
def term (d : ℕ) (t : ℝ) := t^d/(d.factorial:ℝ)
def evalP (a u : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,d,t => term d t
  | r+1,d,t => evalP a u r (d+1) t -
      evalP a u r 1 (max 0 (((r:ℝ)+1)*a-u)) * term d t
end
end Green87Ball

open MeasureTheory Real Set
namespace Green87Ball
noncomputable section
def P (a u : ℝ) (i : ℕ) := evalP a u i 0
end
end Green87Ball
open Real Set MeasureTheory
namespace Green87Ball
end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
end
end Green87Ball
open Green87Measure Green87Ball MeasureTheory Real Set
namespace Green87Ball
noncomputable section
end
end Green87Ball
open MeasureTheory Real Set Green87Measure
namespace Green87Ball
noncomputable section
end
end Green87Ball

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
def weight (p : ℕ) := 1/(((p:ℝ)+1)*sqrt ((p:ℝ)+1))
end
end Green87Cluster
end

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open MeasureTheory Set Green87Ball Real
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section
def factor (r m u b t : ℕ) := 65536*(b:ℝ)^2*poly r m u*((t:ℝ)+1)^b/b.factorial/(m:ℝ)^r
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set Finset
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open MeasureTheory Real Finset Green87Measure
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

/-! Step helpers: the finite simplex series at a dyadic size, bounded with the
lemmas of the copied parent proof (eq54, large_tail, scale_ratio, Ford). -/

namespace Green87Ford
open Real Finset EFG Green87Upper
noncomputable section

def SerS (k : ℕ) : ℝ := (∑ r ∈ range (cutoff k), (2*H k)^r * U k r) + exp 8 / (k:ℝ)^12

theorem SerS_nonneg (k : ℕ) : 0 ≤ SerS k := by
  unfold SerS
  apply add_nonneg _ (by positivity)
  apply sum_nonneg
  intro r _
  apply mul_nonneg _ (U_nonneg k r)
  apply pow_nonneg
  unfold H harmonic
  positivity

theorem series_split (k : ℕ) (hk : 0 < k) : E k ≤ exp 1 * exp (-H k) * SerS k := by
  apply (eq54 k hk).trans
  unfold SerS
  rw [← (simplex_summable k hk).sum_add_tsum_nat_add (cutoff k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (large_tail k hk)

theorem exp_neg_H_le (k : ℕ) : exp (-H k) ≤ 1 / ((k:ℝ)+1) := by
  have hh : log ((k:ℝ)+1) ≤ H k := by
    have h := log_add_one_le_harmonic k
    push_cast at h
    exact h
  have h1 : (k:ℝ)+1 ≤ exp (H k) := by
    have h2 := exp_le_exp.mpr hh
    rwa [exp_log (by positivity)] at h2
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h1

theorem key2' (d : ℕ) (hd : 0 < d) : E d / (d:ℝ) ≤ exp 1 / (((d:ℝ)+1) * (d:ℝ)) * SerS d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h1 := series_split d hd
  have h2 := exp_neg_H_le d
  have hS := SerS_nonneg d
  rw [div_le_iff₀ hd']
  calc E d ≤ exp 1 * exp (-H d) * SerS d := h1
    _ ≤ exp 1 * (1/((d:ℝ)+1)) * SerS d := by
        apply mul_le_mul_of_nonneg_right _ hS
        exact mul_le_mul_of_nonneg_left h2 (exp_pos 1).le
    _ = exp 1 / (((d:ℝ)+1) * (d:ℝ)) * SerS d * (d:ℝ) := by
        have h3 : (d:ℝ)⁻¹ * (d:ℝ) = 1 := inv_mul_cancel₀ hd'.ne'
        calc exp 1 * (1/((d:ℝ)+1)) * SerS d
            = exp 1 * (1/((d:ℝ)+1)) * SerS d * ((d:ℝ)⁻¹ * (d:ℝ)) := by rw [h3, mul_one]
          _ = _ := by rw [div_eq_mul_inv (exp 1) (((d:ℝ)+1) * (d:ℝ)), mul_inv]; ring

theorem key2 (k : ℕ) (hk : 0 < k) :
    E k / (k:ℝ) ≤ exp 1 / ((((2^(Nat.log 2 k) : ℕ):ℝ)+1) * ((2^(Nat.log 2 k) : ℕ):ℝ)) *
      SerS (2^(Nat.log 2 k)) :=
  (scale_ratio (by positivity) (Nat.pow_log_le_self 2 hk.ne')).trans (key2' _ (by positivity))


end
end Green87Ford


theorem OMA.solution : OMA.R_Green87_green_87_variants_order_R2_H2_R1.H2 := by
  unfold OMA.R_Green87_green_87_variants_order_R2_H2_R1.H2
  intro mass bound k hk
  have h := Green87Ford.key2 k hk
  simp only [EFG.E, EFG.N, EFG.weight_eq] at h
  exact h
