import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

-- SevenCorrection
section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
noncomputable section
namespace DegreeSevenQuadrature
variable {ι : Type} [DecidableEq ι]
abbrev phi := gaussianPDFReal 0 1
def distribution (x : ℝ) := (gaussianReal 0 1).real (Iic x)
variable {Q : ℝ → ℝ} {d U : ℝ}
end DegreeSevenQuadrature
end
end

-- SevenBase
section
namespace DegreeSevenIntervals
section Prefix
end Prefix
section Incidences
open Finset
variable {α ι : Type*} [DecidableEq α]
end Incidences
section GraphCharges
end GraphCharges
section Final
end Final
section SimpleGraphs
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def into (x : V) (B : Finset V) : ℕ := (B.filter (G.Adj x)).card
def arcs (A B : Finset V) : ℕ := ∑ x ∈ A, into G x B
theorem into_eq (x : V) (B : Finset V) :
    into G x B = ((G.neighborFinset x).filter (· ∈ B)).card := by
  unfold into
  congr 1
  ext v
  simp [and_comm]
omit [Fintype V] [DecidableEq V] in
theorem arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  classical
  have h (v : V) (T : Finset V) :
      into G v T = ∑ w ∈ T, (if G.Adj v w then 1 else 0 : ℕ) := by
    simp [into]
  simp only [arcs, h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases adj : G.Adj w v
  · simp [adj, adj.symm]
  · have reverse : ¬ G.Adj v w := fun h => adj h.symm
    simp [adj,reverse]
omit [Fintype V] in
theorem into_insert (x y : V) (B : Finset V) (hy : y ∉ B) :
    into G x (insert y B) = into G x B + if G.Adj x y then 1 else 0 := by
  classical
  by_cases hadj : G.Adj x y <;> simp [into, filter_insert, hadj, hy]
omit [Fintype V] in
theorem erase_arcs (B : Finset V) {v : V} (hv : v ∈ B) :
    arcs G B B = arcs G (B.erase v) (B.erase v) + 2 * into G v B := by
  classical
  let T := B.erase v
  have hn : v ∉ T := notMem_erase _ _
  have ins : insert v T = B := insert_erase hv
  have left (P : Finset V) : arcs G B P = into G v P + arcs G T P := by
    rw [← ins]
    exact sum_insert hn
  have right : arcs G T B = into G v T + arcs G T T := by
    rw [arcs_comm G T B, left T]
  have deg : into G v B = into G v T := by
    rw [← ins, into_insert G _ _ _ hn]; simp
  change arcs G B B = arcs G T T + 2 * into G v B
  rw [left B, right, deg]
  omega
theorem split_arcs (A B : Finset V) (reg : G.IsRegularOfDegree 7) :
    arcs G A B + arcs G A Bᶜ = 7 * A.card := by
  classical
  unfold arcs
  rw [← sum_add_distrib]
  have per (v : V) : into G v B + into G v Bᶜ = 7 := by
    simp only [into_eq,mem_compl]
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg v]
  simp [per,Nat.mul_comm]
omit [Fintype V] [DecidableEq V] in
theorem into_mono (x : V) {A B : Finset V} (h : A ⊆ B) :
    into G x A ≤ into G x B :=
  card_le_card (filter_subset_filter _ h)
theorem degree_split (reg : G.IsRegularOfDegree 7) (x : V) (A : Finset V) :
    into G x A + into G x Aᶜ = 7 := by
  classical
  simp only [into_eq, mem_compl]
  rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg x]
omit [Fintype V] in
theorem union_arcs (P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) (P ∪ Q) = arcs G P P + arcs G Q Q + 2*arcs G P Q := by
  have split (B : Finset V) : arcs G (P ∪ Q) B = arcs G P B + arcs G Q B :=
    sum_union disjoint
  rw [split,arcs_comm G P (P ∪ Q),arcs_comm G Q (P ∪ Q),split,split,arcs_comm G Q P]
  omega
end SimpleGraphs
section LegalCuts
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def isolatedCost (A I : Finset V) : ℤ :=
  2*(arcs G I A:ℤ)-7*(I.card:ℤ)-(arcs G I I:ℤ)
omit [Fintype V] in
theorem left_union_arcs (B P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) B = arcs G P B + arcs G Q B := sum_union disjoint
end LegalCuts
section Star
theorem star_differences (d k s : ℤ) :
    let f := fun j : ℤ => d-max k j;
    -1 ≤ f (s+1)-f s ∧ f (s+1)-f s ≤ 0 ∧
    -1 ≤ f (s+2)-2*f (s+1)+f s ∧ f (s+2)-2*f (s+1)+f s ≤ 0 := by
  dsimp
  omega
end Star
section Dual
open Finset
theorem edge_comparisons {ι : Type*} (edges : Finset ι)
    (cost excess flags high : ι → ℚ) (a b z : ℚ)
    (compare : ∀ e ∈ edges,
      cost e ≤ a*excess e+b*flags e+z*high e+1/1000000) :
    ∑ e ∈ edges, cost e ≤
      a*(∑ e ∈ edges, excess e)+b*(∑ e ∈ edges, flags e)+
      z*(∑ e ∈ edges, high e)+(edges.card:ℚ)/1000000 := by
  have h := sum_le_sum compare
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith only [h]
end Dual
end DegreeSevenIntervals
end

-- SevenMoves
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def PrefixChain (A : Finset V) (P : ℕ → Finset V) (a : ℕ) : Prop :=
  P 0 = ∅ ∧ ∀ i, i < a → ∃ u ∈ A, u ∉ P i ∧ P (i+1) = insert u (P i)
section Chains
omit [Fintype V]
variable {A : Finset V} {P : ℕ → Finset V} {a : ℕ}
theorem PrefixChain.subset (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    P i ⊆ A := by
  induction i with
  | zero => rw [hp.1]; exact empty_subset _
  | succ i ih =>
    obtain ⟨v, hv, _, he⟩ := hp.2 i hi
    rw [he]
    exact insert_subset hv (ih (by omega))
theorem PrefixChain.card (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    (P i).card = i := by
  induction i with
  | zero => rw [hp.1]; exact card_empty
  | succ i ih =>
    obtain ⟨v, _, hv, he⟩ := hp.2 i hi
    rw [he, card_insert_of_notMem hv, ih (by omega)]
end Chains
variable (G : SimpleGraph V) [DecidableRel G.Adj]
end DegreeSevenIntervals
end

-- SevenPeel
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem peeling_step_cost {A S : Finset V} (hS : S ⊆ A)
    {v : V} (hv : v ∉ S) :
    isolatedCost G A (insert v S) =
      isolatedCost G A S + 2 * (into G v (A \ S) : ℤ) - 7 := by
  have split : into G v A = into G v (A \ S) + into G v S := by
    have hdis : Disjoint ((A \ S).filter (G.Adj v)) (S.filter (G.Adj v)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz').1
    unfold into
    rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hS]
  have outer : arcs G (insert v S) A = into G v A + arcs G S A :=
    sum_insert hv
  have inner := erase_arcs G (insert v S) (mem_insert_self v S)
  rw [erase_insert hv, into_insert G v v S hv] at inner
  simp only [SimpleGraph.irrefl, if_false, Nat.add_zero] at inner
  unfold isolatedCost
  rw [outer, inner, card_insert_of_notMem hv]
  omega
section Defects
variable [Fintype V] [Nonempty V]
end Defects
section Deficiency
variable [Fintype V]
end Deficiency
end DegreeSevenIntervals
end

-- SevenCert
section
namespace DegreeSevenCertificate
structure Row where
  m : ℕ
  v : ℕ
  h : ℕ
structure Witness where
  p : ℕ
  a : ℕ
  b : ℕ
  z : ℕ
def validGrid (w : Witness) : Bool := w.a ≤ 20000*w.p
def Witness.quantile (w : Witness) : ℚ := (w.p:ℚ)/1000
def Witness.alpha (w : Witness) : ℚ := (w.a:ℚ)/10000000
def Witness.beta (w : Witness) : ℚ := (w.b:ℚ)/10000000
def Witness.gamma (w : Witness) : ℚ := (w.z:ℚ)/10000000
def gridP : List ℕ :=
  (List.range 40).map (fun i => 200+2*i) ++
  ((List.range 67).map (fun i => 280+6*i) ++ [674,680])
def chain : ℕ → List Row → Bool
  | old, [] => old == 15010
  | old, r::tail => old == r.m && chain r.v tail
def rows : List Row :=
  [ ⟨10560, 10702, 350⟩,
    ⟨10702, 10827, 350⟩,
    ⟨10827, 10938, 349⟩,
    ⟨10938, 11038, 349⟩,
    ⟨11038, 11130, 346⟩,
    ⟨11130, 11215, 333⟩,
    ⟨11215, 11296, 333⟩,
    ⟨11296, 11374, 332⟩,
    ⟨11374, 11450, 331⟩,
    ⟨11450, 11524, 331⟩,
    ⟨11524, 11598, 330⟩,
    ⟨11598, 11672, 329⟩,
    ⟨11672, 11747, 329⟩,
    ⟨11747, 11824, 328⟩,
    ⟨11824, 11903, 325⟩,
    ⟨11903, 11983, 320⟩,
    ⟨11983, 12067, 316⟩,
    ⟨12067, 12147, 297⟩,
    ⟨12147, 12223, 278⟩,
    ⟨12223, 12297, 259⟩,
    ⟨12297, 12370, 236⟩,
    ⟨12370, 12434, 227⟩,
    ⟨12434, 12489, 223⟩,
    ⟨12489, 12537, 217⟩,
    ⟨12537, 12579, 217⟩,
    ⟨12579, 12617, 217⟩,
    ⟨12617, 12651, 217⟩,
    ⟨12651, 12682, 217⟩,
    ⟨12682, 12710, 217⟩,
    ⟨12710, 12735, 217⟩,
    ⟨12735, 12758, 217⟩,
    ⟨12758, 12779, 217⟩,
    ⟨12779, 12798, 217⟩,
    ⟨12798, 12816, 217⟩,
    ⟨12816, 12832, 217⟩,
    ⟨12832, 12847, 217⟩,
    ⟨12847, 12861, 217⟩,
    ⟨12861, 12874, 217⟩,
    ⟨12874, 12886, 217⟩,
    ⟨12886, 12898, 217⟩,
    ⟨12898, 12909, 218⟩,
    ⟨12909, 12919, 218⟩,
    ⟨12919, 12929, 218⟩,
    ⟨12929, 12938, 218⟩,
    ⟨12938, 12947, 218⟩,
    ⟨12947, 12955, 218⟩,
    ⟨12955, 12963, 214⟩,
    ⟨12963, 12970, 214⟩,
    ⟨12970, 12977, 214⟩,
    ⟨12977, 12984, 214⟩,
    ⟨12984, 12990, 214⟩,
    ⟨12990, 12996, 213⟩,
    ⟨12996, 13002, 213⟩,
    ⟨13002, 13008, 213⟩,
    ⟨13008, 13013, 209⟩,
    ⟨13013, 13018, 209⟩,
    ⟨13018, 13023, 209⟩,
    ⟨13023, 13028, 209⟩,
    ⟨13028, 13033, 209⟩,
    ⟨13033, 13038, 209⟩,
    ⟨13038, 13043, 209⟩,
    ⟨13043, 13047, 209⟩,
    ⟨13047, 13051, 209⟩,
    ⟨13051, 13055, 205⟩,
    ⟨13055, 13059, 205⟩,
    ⟨13059, 13063, 205⟩,
    ⟨13063, 13067, 205⟩,
    ⟨13067, 13071, 205⟩,
    ⟨13071, 13075, 204⟩,
    ⟨13075, 13079, 204⟩,
    ⟨13079, 13083, 204⟩,
    ⟨13083, 13087, 204⟩,
    ⟨13087, 13091, 204⟩,
    ⟨13091, 13095, 204⟩,
    ⟨13095, 13099, 204⟩,
    ⟨13099, 13103, 200⟩,
    ⟨13103, 13107, 200⟩,
    ⟨13107, 13111, 200⟩,
    ⟨13111, 13115, 200⟩,
    ⟨13115, 13119, 200⟩,
    ⟨13119, 13123, 200⟩,
    ⟨13123, 13127, 200⟩,
    ⟨13127, 13131, 200⟩,
    ⟨13131, 13135, 199⟩,
    ⟨13135, 13139, 199⟩,
    ⟨13139, 13143, 199⟩,
    ⟨13143, 13147, 198⟩,
    ⟨13147, 13151, 198⟩,
    ⟨13151, 13155, 198⟩,
    ⟨13155, 13159, 198⟩,
    ⟨13159, 13163, 198⟩,
    ⟨13163, 13167, 198⟩,
    ⟨13167, 13171, 198⟩,
    ⟨13171, 13175, 198⟩,
    ⟨13175, 13179, 198⟩,
    ⟨13179, 13183, 198⟩,
    ⟨13183, 13187, 197⟩,
    ⟨13187, 13191, 194⟩,
    ⟨13191, 13195, 194⟩,
    ⟨13195, 13199, 194⟩,
    ⟨13199, 13204, 194⟩,
    ⟨13204, 13209, 193⟩,
    ⟨13209, 13214, 193⟩,
    ⟨13214, 13219, 193⟩,
    ⟨13219, 13224, 193⟩,
    ⟨13224, 13229, 193⟩,
    ⟨13229, 13234, 193⟩,
    ⟨13234, 13240, 189⟩,
    ⟨13240, 13246, 189⟩,
    ⟨13246, 13252, 189⟩,
    ⟨13252, 13258, 189⟩,
    ⟨13258, 13265, 188⟩,
    ⟨13265, 13272, 188⟩,
    ⟨13272, 13279, 188⟩,
    ⟨13279, 13287, 184⟩,
    ⟨13287, 13295, 184⟩,
    ⟨13295, 13304, 184⟩,
    ⟨13304, 13313, 184⟩,
    ⟨13313, 13323, 183⟩,
    ⟨13323, 13333, 179⟩,
    ⟨13333, 13344, 179⟩,
    ⟨13344, 13356, 179⟩,
    ⟨13356, 13369, 179⟩,
    ⟨13369, 13383, 175⟩,
    ⟨13383, 13398, 174⟩,
    ⟨13398, 13414, 174⟩,
    ⟨13414, 13432, 170⟩,
    ⟨13432, 13452, 169⟩,
    ⟨13452, 13474, 165⟩,
    ⟨13474, 13499, 165⟩,
    ⟨13499, 13527, 160⟩,
    ⟨13527, 13559, 160⟩,
    ⟨13559, 13596, 155⟩,
    ⟨13596, 13639, 150⟩,
    ⟨13639, 13690, 145⟩,
    ⟨13690, 13752, 140⟩,
    ⟨13752, 13828, 131⟩,
    ⟨13828, 13924, 122⟩,
    ⟨13924, 14049, 112⟩,
    ⟨14049, 14219, 93⟩,
    ⟨14219, 14464, 73⟩,
    ⟨14464, 14853, 28⟩,
    ⟨14853, 15010, 10⟩ ]
def grid : List Witness :=
  [ ⟨200, 2605164, 0, 0⟩,
    ⟨202, 2608122, 8568, 0⟩,
    ⟨204, 2611036, 17062, 0⟩,
    ⟨206, 2613899, 25487, 0⟩,
    ⟨208, 2616704, 33848, 0⟩,
    ⟨210, 2619446, 42150, 0⟩,
    ⟨212, 2622119, 50398, 0⟩,
    ⟨214, 2624719, 58596, 0⟩,
    ⟨216, 2627243, 66746, 0⟩,
    ⟨218, 2629686, 74853, 0⟩,
    ⟨220, 2632045, 82918, 0⟩,
    ⟨222, 2634318, 90945, 0⟩,
    ⟨224, 2636503, 98937, 0⟩,
    ⟨226, 2638597, 106894, 0⟩,
    ⟨228, 2640598, 114819, 0⟩,
    ⟨230, 2642506, 122714, 0⟩,
    ⟨232, 2644319, 130580, 0⟩,
    ⟨234, 2646035, 138418, 0⟩,
    ⟨236, 2647655, 146230, 0⟩,
    ⟨238, 2649177, 154017, 0⟩,
    ⟨240, 2656219, 157767, 0⟩,
    ⟨242, 2663215, 161455, 0⟩,
    ⟨244, 2670102, 165128, 0⟩,
    ⟨246, 2676878, 168788, 0⟩,
    ⟨248, 2683544, 172434, 0⟩,
    ⟨250, 2690098, 176068, 0⟩,
    ⟨252, 2696542, 179690, 0⟩,
    ⟨254, 2702875, 183301, 0⟩,
    ⟨256, 2709097, 186901, 0⟩,
    ⟨258, 2715208, 190491, 0⟩,
    ⟨260, 2721208, 194071, 0⟩,
    ⟨262, 2727098, 197641, 0⟩,
    ⟨264, 2732878, 201202, 0⟩,
    ⟨266, 2738549, 204752, 0⟩,
    ⟨268, 2744111, 208295, 0⟩,
    ⟨270, 2749564, 211828, 0⟩,
    ⟨272, 2754910, 215352, 0⟩,
    ⟨274, 2760147, 218868, 0⟩,
    ⟨276, 2765278, 222374, 0⟩,
    ⟨278, 2770304, 225872, 0⟩,
    ⟨280, 2779166, 226544, 0⟩,
    ⟨286, 2808524, 226081, 0⟩,
    ⟨292, 2836978, 225521, 0⟩,
    ⟨298, 2864532, 224874, 0⟩,
    ⟨304, 2891187, 224147, 0⟩,
    ⟨310, 2916948, 223350, 0⟩,
    ⟨316, 2941827, 222484, 0⟩,
    ⟨322, 2965816, 221562, 0⟩,
    ⟨328, 2988918, 220593, 0⟩,
    ⟨334, 3011135, 219585, 0⟩,
    ⟨340, 3032469, 218544, 0⟩,
    ⟨346, 3052927, 217474, 0⟩,
    ⟨352, 3072798, 217304, 1128⟩,
    ⟨358, 3092354, 218965, 4502⟩,
    ⟨364, 3111098, 220824, 8125⟩,
    ⟨370, 3129744, 225227, 14847⟩,
    ⟨376, 3148192, 231846, 24262⟩,
    ⟨382, 3166298, 240155, 35736⟩,
    ⟨388, 3183725, 249082, 47948⟩,
    ⟨394, 3202000, 258146, 61502⟩,
    ⟨400, 3220211, 267759, 76154⟩,
    ⟨406, 3237595, 277775, 91208⟩,
    ⟨412, 3253740, 287868, 103267⟩,
    ⟨418, 3268026, 298305, 107180⟩,
    ⟨424, 3281397, 308184, 110785⟩,
    ⟨430, 3293780, 316218, 113468⟩,
    ⟨436, 3305053, 320289, 114221⟩,
    ⟨442, 3315439, 324316, 114905⟩,
    ⟨448, 3324938, 328303, 115521⟩,
    ⟨454, 3333551, 332252, 116069⟩,
    ⟨460, 3341276, 336167, 116549⟩,
    ⟨466, 3348112, 340051, 116962⟩,
    ⟨472, 3354060, 343905, 117307⟩,
    ⟨478, 3359118, 347732, 117585⟩,
    ⟨484, 3363286, 351536, 117796⟩,
    ⟨490, 3358169, 209020, 48390⟩,
    ⟨496, 3358252, 172665, 29397⟩,
    ⟨502, 3359103, 165240, 24100⟩,
    ⟨508, 3359065, 157893, 18782⟩,
    ⟨514, 3362250, 222210, 47483⟩,
    ⟨520, 3365086, 295984, 80626⟩,
    ⟨526, 3367012, 345561, 104014⟩,
    ⟨532, 3368026, 374833, 119203⟩,
    ⟨538, 3368126, 373208, 121954⟩,
    ⟨544, 3367308, 371058, 124414⟩,
    ⟨550, 3365570, 368376, 126579⟩,
    ⟨556, 3362910, 360819, 126711⟩,
    ⟨562, 3359324, 352520, 126462⟩,
    ⟨568, 3354811, 344248, 126139⟩,
    ⟨574, 3349366, 336008, 125741⟩,
    ⟨580, 3342987, 327803, 125270⟩,
    ⟨586, 3335670, 319638, 124726⟩,
    ⟨592, 3327413, 311514, 124110⟩,
    ⟨598, 3318212, 303438, 123423⟩,
    ⟨604, 3308065, 295410, 122666⟩,
    ⟨610, 3296966, 287436, 121840⟩,
    ⟨616, 3284913, 279517, 120944⟩,
    ⟨622, 3271901, 271660, 119982⟩,
    ⟨628, 3257929, 263863, 118953⟩,
    ⟨634, 3242990, 238438, 110781⟩,
    ⟨640, 3227081, 211429, 101883⟩,
    ⟨646, 3210197, 183201, 92406⟩,
    ⟨652, 3192334, 153751, 82348⟩,
    ⟨658, 3173486, 123076, 71707⟩,
    ⟨664, 3153652, 103378, 60483⟩,
    ⟨670, 3132823, 75465, 34584⟩,
    ⟨676, 3122435, 30814, 0⟩,
    ⟨674, 3118382, 45906, 6301⟩,
    ⟨680, 3148787, 0, 0⟩ ]
set_option maxRecDepth 4096 in
theorem coverage :
    rows.length = 143 ∧ grid.length = 109 ∧ grid.map Witness.p = gridP ∧
    grid.all validGrid = true ∧ chain 10560 rows = true := by decide +kernel
end DegreeSevenCertificate
end

-- SevenFirst
section
namespace DegreeSevenFirst
open DegreeSevenCertificate
def pi0 : ℚ := 314159/100000
def K : ℚ := 3546/10000
def arg (v : ℚ) := v*v/(4*pi0*K*K)
def bracket (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 =>
    let term := x^(n+1) / ((2*(n:ℚ)+1) * Nat.factorial (n+1))
    if n % 2 = 0 then bracket x n + term else bracket x n - term
def gain (v : ℚ) := K * bracket (arg v) 21 - v/2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem tail_arithmetic :
    gain (4/5) + 16/100 < 250/1000 ∧ gain 2 < 4/1000 ∧
    gain (2/5) + (2/5)*(32/100) < 319/1000 ∧
    K * (3 - 1056/1000) < 69/100 := by
  decide +kernel
end DegreeSevenFirst
end

-- SevenBlock
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
section Removing
variable {R B C : Finset V}
variable {P : ℕ → Finset V} {m : ℕ}
end Removing
section Neighborhoods
variable [Fintype V]
def blockBall (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => blockBall D n ∪ (blockBall D n).biUnion (fun v => G.neighborFinset v)
theorem blockBall_mono (D : Finset V) {i j : ℕ} (h : i ≤ j) :
    blockBall G D i ⊆ blockBall G D j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Subset.rfl
    · rw [blockBall.eq_2]
      exact (ih (by omega)).trans subset_union_left
theorem blockBall_size (reg : G.IsRegularOfDegree 7) (D : Finset V) (n : ℕ) :
    (blockBall G D n).card ≤ 8^n * D.card := by
  induction n with
  | zero => simp [blockBall]
  | succ n ih =>
    let F := blockBall G D n
    have sum : (F.biUnion (fun v => G.neighborFinset v)).card ≤ F.card * 7 := by
      apply le_trans card_biUnion_le
      have deg (u : V) : (G.neighborFinset u).card = 7 :=
        (SimpleGraph.card_neighborFinset_eq_degree G u).trans (reg u)
      simp [deg]
    have size := card_union_le F (F.biUnion (fun v => G.neighborFinset v))
    rw [blockBall, Nat.pow_succ, Nat.mul_right_comm]
    change (F ∪ F.biUnion (fun v => G.neighborFinset v)).card ≤ 8^n * D.card * 8
    change F.card ≤ 8^n * D.card at ih
    omega
end Neighborhoods
section HardTarget
variable [Fintype V]
end HardTarget
end DegreeSevenIntervals
end

-- SevenTwoCore
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] in
def doubleExcess (S : Finset V) : ℤ :=
  (arcs G S S:ℤ) - 2*(S.card:ℤ)
def IsTwoCore (Y K : Finset V) : Prop :=
  K ⊆ Y ∧ (∀ v ∈ K, 2 ≤ into G v K) ∧
  (∀ S ⊆ Y, (∀ v ∈ S, 2 ≤ into G v S) → S ⊆ K) ∧
  ∀ S ⊆ Y, doubleExcess G S ≤ doubleExcess G (S ∩ K)
theorem leaf_strip (Y : Finset V) : ∃ K, IsTwoCore G Y K := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases closed : ∀ v ∈ Y, 2 ≤ into G v Y
    · refine ⟨Y,Subset.rfl,closed,fun _ h _ => h,?_⟩
      intro S sub
      rw [inter_eq_left.mpr sub]
    push Not at closed
    obtain ⟨v,hv,low⟩ := closed
    obtain ⟨K,sub,core,maximal,keep⟩ := ih (Y.erase v) (erase_ssubset hv)
    have vk : v ∉ K := fun h => notMem_erase _ _ (sub h)
    refine ⟨K,sub.trans (erase_subset _ _),core,?_,?_⟩
    · intro S inc deg
      apply maximal S _ deg
      intro w hw
      have ne : w ≠ v := by
        intro same
        subst w
        exact (not_le_of_gt low) ((deg _ hw).trans (into_mono G v inc))
      exact mem_erase.mpr ⟨ne,inc hw⟩
    · intro S inc
      have small : S.erase v ⊆ Y.erase v := erase_subset_erase _ inc
      have e : S.erase v ∩ K = S ∩ K := by
        rw [erase_inter]
        exact erase_eq_of_notMem (fun h => vk (mem_inter.mp h).2)
      have bound := keep _ small
      rw [e] at bound
      refine le_trans ?_ bound
      by_cases inside : v ∈ S
      · have le := (into_mono G v inc).trans_lt low
        have size := card_erase_of_mem inside
        have pos := card_pos.mpr (show S.Nonempty from ⟨v,inside⟩)
        have ar := erase_arcs G S inside
        unfold doubleExcess
        omega
      · rw [erase_eq_of_notMem inside]
variable {A : Finset V} {P : ℕ → Finset V} {n x t : ℕ}
variable [Fintype V] [Nonempty V]
end DegreeSevenIntervals
end

-- SevenTrees
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def treeArc (K : Finset V) (f : V → V) (v u : V) : ℕ :=
  if G.Adj v u ∧ (v ∉ K ∨ u ∉ K) ∧ f v ≠ f u then 1 else 0
def treeError (K Y : Finset V) (f : V → V) : ℕ :=
  ∑ v ∈ Y, ∑ u ∈ Y, treeArc G K f v u
def treeMass (Y : Finset V) (w : V → ℕ) (f : V → V) (z : V) : ℕ :=
  ∑ u ∈ Y, if f u = z then w u else 0
def treeAdd (w : V → ℕ) (p : V) (c : ℕ) : V → ℕ :=
  fun u => w u + if u = p then c else 0
theorem treeArc_symm (K : Finset V) (f : V → V) (v u : V) :
    treeArc G K f v u = treeArc G K f u v := by
  unfold treeArc
  have iff : (G.Adj v u ∧ (v ∉ K ∨ u ∉ K) ∧ f v ≠ f u) ↔
      (G.Adj u v ∧ (u ∉ K ∨ v ∉ K) ∧ f u ≠ f v) :=
    ⟨fun h => ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩,
     fun h => ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩⟩
  exact if_congr iff rfl rfl
theorem treeError_eq (K T : Finset V) (f g : V → V)
    (eq : ∀ v ∈ T, f v = g v) :
    treeError G K T f = treeError G K T g := by
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  simp only [treeArc,eq v hv,eq u hu]
theorem treeError_insert (K T : Finset V) (f : V → V) {v : V} (out : v ∉ T) :
    treeError G K (insert v T) f =
      treeError G K T f + 2*(∑ u ∈ T, treeArc G K f v u) := by
  unfold treeError
  have diagonal : treeArc G K f v v = 0 := by simp [treeArc]
  rw [sum_insert out]
  simp only [sum_insert out,diagonal,zero_add,sum_add_distrib]
  have rev : (∑ u ∈ T, treeArc G K f u v) = ∑ u ∈ T, treeArc G K f v u :=
    sum_congr rfl (fun u _ => treeArc_symm G K f u v)
  rw [rev]
  omega
theorem treeError_grow (K T : Finset V) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u) :
    treeError G K (insert v T) f ≤ treeError G K T g + 2*into G v T := by
  have le : (∑ u ∈ T, treeArc G K f v u) ≤ into G v T := by
    unfold into
    rw [card_filter]
    apply sum_le_sum
    intro u _
    by_cases h : G.Adj v u
    · simp only [treeArc,if_pos h]
      split <;> omega
    · simp [treeArc,h]
  rw [treeError_insert G K T f out,treeError_eq G K T f g same]
  omega
theorem treeError_merge (K T : Finset V) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u)
    (close : ∀ u ∈ T, G.Adj v u → f v = f u) :
    treeError G K (insert v T) f = treeError G K T g := by
  have zero : (∑ u ∈ T, treeArc G K f v u) = 0 := by
    apply sum_eq_zero
    intro u hu
    by_cases h : G.Adj v u
    · simp [treeArc,close u hu h]
    · simp [treeArc,h]
  rw [treeError_insert G K T f out,zero,treeError_eq G K T f g same]
  omega
theorem treeAdd_sum (T : Finset V) (w : V → ℕ) {p : V} (hp : p ∈ T) (c : ℕ) :
    (∑ u ∈ T, treeAdd w p c u) = (∑ u ∈ T, w u) + c := by
  unfold treeAdd
  rw [sum_add_distrib]
  have bonus := sum_ite_eq' T p (fun _ => c)
  rw [if_pos hp] at bonus
  rw [bonus]
theorem treeMass_add (T : Finset V) (w : V → ℕ) {p : V} (hp : p ∈ T)
    (c : ℕ) (g : V → V) (z : V) :
    treeMass T (treeAdd w p c) g z =
      treeMass T w g z + if g p = z then c else 0 := by
  have part (u : V) :
      (if g u = z then treeAdd w p c u else 0) =
        (if g u = z then w u else 0) +
          (if u = p then (if g p = z then c else 0) else 0) := by
    by_cases same : u = p
    · subst u
      by_cases h : g p = z <;> simp [treeAdd,h]
    · simp [treeAdd,same]
  have bonus := sum_ite_eq' T p (fun _ => if g p = z then c else 0)
  rw [if_pos hp] at bonus
  unfold treeMass
  simp only [part,sum_add_distrib]
  rw [bonus]
theorem treeMass_insert (T : Finset V) (w : V → ℕ) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u) (z : V) :
    treeMass (insert v T) w f z =
      treeMass T w g z + if f v = z then w v else 0 := by
  unfold treeMass
  rw [sum_insert out,add_comm]
  congr 1
  exact sum_congr rfl (fun u hu => by rw [same u hu])
structure TreeLabels (K Y : Finset V) (f : V → V) : Prop where
  maps : ∀ u ∈ Y, f u ∈ Y
  fixed : ∀ u ∈ K, f u = u
  idem : ∀ u ∈ Y, f (f u) = f u
  flags : ∀ u ∈ Y, u ∉ K → f u ∈ K → ∃ w ∈ Y \ K, G.Adj (f u) w
omit [DecidableRel G.Adj] in
theorem tree_labels_extend {K T : Finset V} {v : V} (inc : K ⊆ T)
    {f g : V → V} (labels : TreeLabels G K T g)
    (same : ∀ u ∈ T, f u = g u) (out : v ∉ T)
    (root : f v = v ∨ ∃ p ∈ T, G.Adj v p ∧ f v = g p) :
    TreeLabels G K (insert v T) f := by
  have off : v ∉ K := fun h => out (inc h)
  constructor
  · intro u hu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,_,r⟩
      · rw [r]; exact mem_insert_self _ _
      · rw [r]; exact mem_insert_of_mem (labels.maps p hp)
    · rw [same u h]
      exact mem_insert_of_mem (labels.maps u h)
  · exact fun u h => (same u (inc h)).trans (labels.fixed u h)
  · intro u hu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,_,r⟩
      · rw [r,r]
      · rw [r,same (g p) (labels.maps p hp),labels.idem p hp]
    · rw [same u h,same (g u) (labels.maps u h),labels.idem u h]
  · have keep (p : V) (hp : p ∈ T) (np : p ∉ K) (gp : g p ∈ K) :
        ∃ w ∈ insert v T \ K, G.Adj (g p) w := by
      obtain ⟨w,hw,adj⟩ := labels.flags p hp np gp
      obtain ⟨wt,nk⟩ := mem_sdiff.mp hw
      exact ⟨w,mem_sdiff.mpr ⟨mem_insert_of_mem wt,nk⟩,adj⟩
    intro u hu nu fu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,adj,r⟩
      · exact (off (r ▸ fu)).elim
      · rw [r] at fu ⊢
        by_cases pcore : p ∈ K
        · rw [labels.fixed p pcore]
          exact ⟨v,mem_sdiff.mpr ⟨mem_insert_self _ _,off⟩,adj.symm⟩
        · exact keep p hp pcore fu
    · rw [same u h] at fu ⊢
      exact keep u h nu fu
structure TreeCertificate (K Y : Finset V) (H : ℕ) (w : V → ℕ) (f : V → V)
    : Prop extends TreeLabels G K Y f where
  mass : ∀ z : V, treeMass Y w f z ≤ 7*H+1
  cuts : H*treeError G K Y f ≤ 2*(∑ u ∈ Y, w u)
variable {K Y T : Finset V} {v p : V} {H : ℕ} {w : V → ℕ} {g : V → V}
theorem tree_detach (inc : K ⊆ T) (out : v ∉ T)
    (small : w v ≤ 7*H+1) (pays : H*into G v T ≤ w v)
    (cert : TreeCertificate G K T H w g) :
    ∃ f, TreeCertificate G K (insert v T) H w f := by
  let f : V → V := fun u => if u = v then v else g u
  have same (u : V) (hu : u ∈ T) : f u = g u :=
    if_neg (fun e : u = v => out (e ▸ hu))
  have fv : f v = v := if_pos rfl
  refine ⟨f, tree_labels_extend G inc cert.toTreeLabels same out (Or.inl fv), ?_, ?_⟩
  · intro z
    rw [treeMass_insert T w out f g same z,fv]
    by_cases h : v = z
    · subst z
      have empty : treeMass T w g v = 0 := by
        apply sum_eq_zero
        intro u hu
        exact if_neg (fun e : g u = v => out (e ▸ cert.maps u hu))
      rw [empty,if_pos rfl,zero_add]
      exact small
    · rw [if_neg h,add_zero]
      exact cert.mass z
  · have le := Nat.mul_le_mul_left H (treeError_grow G K T out f g same)
    rw [sum_insert out]
    have cap := cert.cuts
    rw [Nat.mul_add,show H*(2*into G v T) = 2*(H*into G v T) by ring] at le
    omega
theorem tree_merge (inc : K ⊆ T) (out : v ∉ T) (hp : p ∈ T)
    (edge : G.Adj v p) (low : into G v T ≤ 1)
    (cert : TreeCertificate G K T H (treeAdd w p (w v)) g) :
    ∃ f, TreeCertificate G K (insert v T) H w f := by
  let f : V → V := fun u => if u = v then g p else g u
  have same (u : V) (hu : u ∈ T) : f u = g u :=
    if_neg (fun e : u = v => out (e ▸ hu))
  have fv : f v = g p := if_pos rfl
  have root : ∃ a ∈ T, G.Adj v a ∧ f v = g a := ⟨p,hp,edge,fv⟩
  refine ⟨f, tree_labels_extend G inc cert.toTreeLabels same out (Or.inr root), ?_, ?_⟩
  · intro z
    rw [treeMass_insert T w out f g same z,fv,← treeMass_add T w hp]
    exact cert.mass z
  · have close (u : V) (hu : u ∈ T) (vu : G.Adj v u) : f v = f u := by
      have eq : u = p := card_le_one.mp low u (mem_filter.mpr ⟨hu,vu⟩)
        p (mem_filter.mpr ⟨hp,edge⟩)
      rw [same u hu,fv,eq]
    have paid := cert.cuts
    rw [treeError_merge G K T out f g same close,sum_insert out]
    rw [treeAdd_sum T w hp] at paid
    omega
theorem tree_base (small : ∀ u ∈ K, w u + H*into G u K ≤ 7*H+1) :
    ∃ f, TreeCertificate G K K H w f := by
  refine ⟨id, ⟨fun u hu => hu,fun _ _ => rfl,fun _ _ => rfl,
    fun _ hu bad => (bad hu).elim⟩, ?_, ?_⟩
  · intro z
    unfold treeMass
    simp only [id_eq, sum_ite_eq']
    by_cases hz : z ∈ K
    · rw [if_pos hz]
      exact (Nat.le_add_right _ _).trans (small z hz)
    · rw [if_neg hz]
      exact Nat.zero_le _
  · have zero : treeError G K K id = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      simp [treeArc,hu,hv]
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _
theorem merge_capacity (out : v ∉ T) (edge : G.Adj v p)
    (light : w v ≤ H)
    (old : ∀ u ∈ insert v T, w u + H*into G u (insert v T) ≤ 7*H+1) :
    ∀ u ∈ T, treeAdd w p (w v) u + H*into G u T ≤ 7*H+1 := by
  intro u hu
  have upper := old u (mem_insert_of_mem hu)
  rw [into_insert G u v T out] at upper
  unfold treeAdd
  by_cases eq : u = p
  · subst u
    rw [if_pos edge.symm,Nat.mul_add,Nat.mul_one] at upper
    rw [if_pos rfl]
    omega
  · rw [if_neg eq,Nat.add_zero]
    have d := Nat.mul_le_mul_left H (Nat.le_add_right (into G u T)
      (if G.Adj u v then 1 else 0))
    omega
theorem tree_leaf (core : IsTwoCore G Y K) (inc : K ⊆ T) (sub : T ⊆ Y)
    (diff : T ≠ K) : ∃ v ∈ T, v ∉ K ∧ into G v T ≤ 1 := by
  by_contra bad
  have min2 : ∀ v ∈ T, 2 ≤ into G v T := by
    intro u hu
    by_cases h : u ∈ K
    · exact (core.2.1 u h).trans (into_mono G u inc)
    · by_contra! low
      exact bad ⟨u,hu,h,by omega⟩
  exact diff (Subset.antisymm (core.2.2.1 T sub min2) inc)
theorem tree_split_weighted (core : IsTwoCore G Y K) (H : ℕ)
    (T : Finset V) (inc : K ⊆ T) (sub : T ⊆ Y) (w : V → ℕ)
    (small : ∀ u ∈ T, w u + H*into G u T ≤ 7*H+1) :
    ∃ f, TreeCertificate G K T H w f := by
  classical
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    by_cases done : T = K
    · subst T
      exact tree_base G small
    obtain ⟨v,hv,vk,low⟩ := tree_leaf G core inc sub done
    let R := T.erase v
    have out : v ∉ R := notMem_erase _ _
    have ins : insert v R = T := insert_erase hv
    have kr : K ⊆ R := by
      intro u hu
      exact mem_erase.mpr ⟨fun h => vk (h ▸ hu),inc hu⟩
    have rt : R ⊆ T := erase_subset _ _
    have step := ih R (erase_ssubset hv) kr (rt.trans sub)
    have deg := (into_mono G v rt).trans low
    by_cases pay : H*into G v R ≤ w v
    · have cap (u : V) (hu : u ∈ R) : w u + H*into G u R ≤ 7*H+1 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left H (into_mono G u rt)) _).trans
          (small u (rt hu))
      obtain ⟨g,cert⟩ := step w cap
      have bound : w v ≤ 7*H+1 := (Nat.le_add_right _ _).trans (small v hv)
      rw [← ins]
      exact tree_detach G kr out bound pay cert
    · have pos : 0 < into G v R := by
        by_contra! zero
        rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at pay
        exact pay (Nat.zero_le _)
      obtain ⟨p,hp⟩ := card_pos.mp pos
      obtain ⟨pr,edge⟩ := mem_filter.mp hp
      have light : w v ≤ H := by
        have le := Nat.mul_le_mul_left H deg
        rw [Nat.mul_one] at le
        omega
      have cap := merge_capacity G out edge light (by rw [ins]; exact small)
      obtain ⟨g,cert⟩ := step (treeAdd w p (w v)) cap
      rw [← ins]
      exact tree_merge G kr out pr edge deg cert
variable [Fintype V]
theorem tree_split (reg : G.IsRegularOfDegree 7) (core : IsTwoCore G Y K)
    (H : ℕ) :
    ∃ f : V → V, TreeLabels G K Y f ∧
      (∀ z : V, (Y.filter (fun u => f u = z)).card ≤ 7*H+1) ∧
      H*treeError G K Y f ≤ 2*Y.card := by
  have bound (u : V) (_hu : u ∈ Y) : 1+H*into G u Y ≤ 7*H+1 := by
    have d := degree_split G reg u Y
    have le := Nat.mul_le_mul_left H (show into G u Y ≤ 7 by omega)
    omega
  obtain ⟨f,cert⟩ := tree_split_weighted G core H Y core.1 Subset.rfl
    (fun _ => 1) bound
  refine ⟨f,cert.toTreeLabels,?_,?_⟩
  · intro z
    rw [card_filter]
    exact cert.mass z
  · simpa using cert.cuts
end DegreeSevenIntervals
end

-- SevenCertEdges
section
namespace DegreeSevenCertificate
structure Kind where
  degree : ℕ
  level : ℕ
  flag : Bool
def kinds : List Kind :=
  [⟨2,0,false⟩,⟨2,1,false⟩,⟨3,0,false⟩,⟨3,1,false⟩,
   ⟨4,0,false⟩,⟨4,1,false⟩,⟨4,2,false⟩,⟨5,1,false⟩,⟨5,2,false⟩,
   ⟨6,2,false⟩,⟨6,3,false⟩,⟨7,3,false⟩,
   ⟨2,0,true⟩,⟨3,0,true⟩,⟨4,0,true⟩,⟨5,0,true⟩,⟨6,0,true⟩]
def withRepetition : List Kind → List (Kind × Kind)
  | [] => []
  | i :: tail => ((i::tail).map fun j => (i,j)) ++ withRepetition tail
def typePairs := withRepetition kinds
def Kind.flagged (i : Kind) : ℕ := if i.flag then 1 else 0
def Kind.high (i : Kind) : ℕ := if 6 ≤ i.degree then 1 else 0
def Kind.low (i : Kind) : ℕ := if i.degree < 6 then 1 else 0
def Kind.amplitude (i : Kind) : ℕ :=
  if i.flag then 0 else
  match i.degree,i.level with
  | 2,0 => 140
  | 3,0 => 50
  | 4,0 => 50
  | 4,1 => 40
  | 5,1 => 40
  | 6,2 => 30
  | _,_ => 0
def ramp (p : ℕ) := min 160 (min (2*(p-200)) (680-p))
def Kind.offset (i : Kind) (w : Witness) := i.amplitude * ramp w.p * 625
def Kind.shift (i : Kind) (w : Witness) := if 2 < i.degree then i.offset w else 0
def Kind.d (i : Kind) : ℚ := i.degree
def Kind.shiftTerm (i : Kind) (w : Witness) : ℚ :=
  (2*(i.level:ℚ)+1-i.d)*((i.shift w:ℚ)/100000000)/i.d
def edgeCharge (w : Witness) (i j : Kind) (v : ℚ) : ℚ :=
  (v:ℚ)/100000000 + i.shiftTerm w + j.shiftTerm w
def omegaColumn (i j : Kind) : ℚ := 1 - 1/i.d - 1/j.d
def flagColumn (i j : Kind) : ℚ := (i.flagged:ℚ)/i.d + (j.flagged:ℚ)/j.d
def highColumn (i j : Kind) : ℚ :=
  (i.high:ℚ)*j.high - (7/2)*((i.high:ℚ)/i.d+(j.high:ℚ)/j.d)
    - (69/100)*i.low*j.low*omegaColumn i j
theorem listed_pair {ks : List Kind} {i j : Kind} (hi : i ∈ ks) (hj : j ∈ ks) :
    (i,j) ∈ withRepetition ks ∨ (j,i) ∈ withRepetition ks := by
  induction ks with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [withRepetition,List.mem_append]
    rcases List.mem_cons.mp hi with hik | hi
    · subst i
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨j,hj,rfl⟩))
    rcases List.mem_cons.mp hj with hjk | hj
    · subst j
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨i,List.mem_cons_of_mem _ hi,rfl⟩))
    exact (ih hi hj).imp Or.inr Or.inr

class Prices where
  q : Witness → ℚ
  f : Witness → ℚ
  g : Witness → ℚ
end DegreeSevenCertificate
end



section
namespace DegreeSevenCertificate
open Finset DegreeSevenIntervals
def Cell [DegreeSevenCertificate.Prices] (w : Witness) (ij : Kind × Kind) (v : ℚ) : Prop :=
  edgeCharge w ij.1 ij.2 v =
    Prices.q w*omegaColumn ij.1 ij.2 + Prices.f w*flagColumn ij.1 ij.2 +
    Prices.g w*highColumn ij.1 ij.2 + 1/1000000
variable {ι : Type*}
def omegaSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, omegaColumn (ij i).1 (ij i).2
def flagSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, flagColumn (ij i).1 (ij i).2
def highSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, highColumn (ij i).1 (ij i).2
def sampleSum (w : Witness) (edges : Finset ι) (ij : ι → Kind × Kind)
    (samples : ι → ℚ) :=
  ∑ i ∈ edges, edgeCharge w (ij i).1 (ij i).2 (samples i)
theorem sampleSum_bound [DegreeSevenCertificate.Prices] (w : Witness) (edges : Finset ι) (ij : ι → Kind × Kind)
    (samples : ι → ℚ) (table : ∀ i ∈ edges, Cell w (ij i) (samples i)) :
    sampleSum w edges ij samples ≤
      (Prices.q w)*omegaSum edges ij + (Prices.f w)*flagSum edges ij + (Prices.g w)*highSum edges ij +
      (edges.card:ℚ)/1000000 :=
  edge_comparisons edges
    (fun i => edgeCharge w (ij i).1 (ij i).2 (samples i))
    (fun i => omegaColumn (ij i).1 (ij i).2)
    (fun i => flagColumn (ij i).1 (ij i).2)
    (fun i => highColumn (ij i).1 (ij i).2)
    (Prices.q w) (Prices.f w) (Prices.g w) (fun i hi => le_of_eq (table i hi))
theorem cell_exists [DegreeSevenCertificate.Prices] (w : Witness) (_hw : w ∈ grid) (ij : Kind × Kind)
    (_hij : ij ∈ typePairs) : ∃ v, Cell w ij v := by
  refine ⟨(Prices.q w*omegaColumn ij.1 ij.2 + Prices.f w*flagColumn ij.1 ij.2 +
    Prices.g w*highColumn ij.1 ij.2 + 1/1000000 - ij.1.shiftTerm w -
    ij.2.shiftTerm w)*100000000,?_⟩
  unfold Cell edgeCharge
  ring
end DegreeSevenCertificate
end

-- SevenTails
section
namespace DegreeSevenCertificate
open Finset
open DegreeSevenFirst (gain tail_arithmetic)
variable {ι : Type*}
def ChordComparison [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (p t N δ actual : ℚ) : Prop :=
  ∃ (u v : Witness) (samplesU samplesV : ι → ℚ) (θ : ℚ),
    u ∈ grid ∧ v ∈ grid ∧
    (∀ i ∈ edges, Cell u (ij i) (samplesU i)) ∧
    (∀ i ∈ edges, Cell v (ij i) (samplesV i)) ∧
    0 ≤ θ ∧ θ ≤ 1 ∧
    p = (1-θ)*u.quantile+θ*v.quantile ∧
    actual ≤ p*N + (1-θ)*sampleSum u edges ij samplesU +
      θ*sampleSum v edges ij samplesV + δ +
      (76/1000000)*(2*(edges.card:ℚ)) + (268/1000000)*t
end DegreeSevenCertificate
end

-- SevenBridge
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
open DegreeSevenFirst (gain)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cost (A W S : Finset V) : ℚ :=
  (isolatedCost G A S : ℚ) + 2*(arcs G S W : ℚ)
end DegreeSevenIntervals
end

-- SevenMesh
section
namespace DegreeSevenIntervals
open Finset
open DegreeSevenFirst (gain)
variable {V : Type} [DecidableEq V]
theorem extend_to_mesh_set {Y T : Finset V} {P : ℕ → Finset V} {a : ℕ}
    (sub : T ⊆ Y) (chain : PrefixChain Y P a) (ha : P a ⊆ T) :
    ∃ Q : ℕ → Finset V, PrefixChain Y Q T.card ∧
      Q T.card = T ∧ ∀ j, j ≤ a → Q j = P j := by
  have step (b : ℕ) (ab : a ≤ b) (bt : b ≤ T.card) :
      ∃ Q : ℕ → Finset V, PrefixChain Y Q b ∧ Q b ⊆ T ∧
        ∀ j, j ≤ a → Q j = P j := by
    induction b with
    | zero =>
      have eq : a = 0 := by omega
      subst a
      exact ⟨P,chain,ha,fun _ _ => rfl⟩
    | succ b ih =>
      by_cases e : a = b+1
      · subst a
        exact ⟨P,chain,ha,fun _ _ => rfl⟩
      obtain ⟨Q,hq,hs,hp⟩ := ih (by omega) (by omega)
      have fresh : (T \ Q b).Nonempty := by
        apply sdiff_nonempty.mpr
        intro inc
        have sizes := card_le_card inc
        rw [hq.card le_rfl] at sizes
        omega
      obtain ⟨v,hv⟩ := fresh
      obtain ⟨vt,vq⟩ := mem_sdiff.mp hv
      let U := fun i => if i = b+1 then insert v (Q b) else Q i
      have old (i : ℕ) (hi : i ≤ b) : U i = Q i := if_neg (by omega)
      have last : U (b+1) = insert v (Q b) := if_pos rfl
      refine ⟨U,⟨(old 0 (by omega)).trans hq.1,?_⟩,?_,?_⟩
      · intro i hi
        by_cases hb : i = b
        · subst i
          rw [last,old b le_rfl]
          exact ⟨v,sub vt,vq,rfl⟩
        · rw [old i (by omega),old (i+1) (by omega)]
          exact hq.2 i (by omega)
      · rw [last]
        exact insert_subset vt hs
      · intro j hj
        exact (old j (by omega)).trans (hp j hj)
  have ab := card_le_card ha
  rw [chain.card le_rfl] at ab
  obtain ⟨Q,hq,hs,hp⟩ := step T.card ab le_rfl
  exact ⟨Q,hq,eq_of_subset_of_card_le hs (hq.card le_rfl).ge,hp⟩
theorem refine_mesh {Y : Finset V} (S : ℕ → Finset V) (n : ℕ)
    (start : S 0 = ∅) (last : S n ⊆ Y)
    (nested : ∀ j, j < n → S j ⊆ S (j+1)) :
    ∃ P : ℕ → Finset V, PrefixChain Y P (S n).card ∧
      ∀ j, j ≤ n → P (S j).card = S j := by
  induction n with
  | zero =>
    refine ⟨fun _ => ∅,⟨rfl,?_⟩,?_⟩
    · simp [start]
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact start.symm
  | succ n ih =>
    have sn := nested n (Nat.lt_succ_self n)
    obtain ⟨P,hp,hj⟩ := ih (sn.trans last) (fun j hj => nested j (by omega))
    have sub : P (S n).card ⊆ S (n+1) := by rw [hj n le_rfl]; exact sn
    obtain ⟨Q,hq,hf,old⟩ := extend_to_mesh_set last hp sub
    refine ⟨Q,hq,?_⟩
    intro j h
    by_cases e : j = n+1
    · rw [e,hf]
    · have le : j ≤ n := by omega
      have mono : S j ⊆ S n := by
        have m (k : ℕ) (jk : j ≤ k) (kn : k ≤ n) : S j ⊆ S k := by
          induction k with
          | zero =>
            obtain rfl : j = 0 := by omega
            exact Subset.rfl
          | succ k ihk =>
            by_cases eq : j = k+1
            · rw [eq]
            exact (ihk (by omega) (by omega)).trans (nested k (by omega))
        exact m n le le_rfl
      exact (old _ (card_le_card mono)).trans (hj j le)
theorem predecessor_mesh (a : ℕ → ℕ) (n i : ℕ) (g : ℚ)
    (h0 : a 0 = 0) (last : i ≤ a n) (hg : 0 ≤ g)
    (gaps : ∀ j, j < n → (a (j+1):ℚ) ≤ a j + g) :
    ∃ j, j ≤ n ∧ a j ≤ i ∧ (i:ℚ) ≤ a j + g := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    exact ⟨0,le_rfl,by omega,by simpa [h0,e] using hg⟩
  | succ n ih =>
    by_cases h : i ≤ a n
    · obtain ⟨j,hj,small,large⟩ := ih h (fun k hk => gaps k (by omega))
      exact ⟨j,by omega,small,large⟩
    · have hi : (i:ℚ) ≤ a (n+1) := by exact_mod_cast last
      exact ⟨n,by omega,by omega,hi.trans (gaps n (Nat.lt_succ_self n))⟩
theorem mesh_concentration {α : Type} (Ω : Finset α) (n : ℕ)
    (U V : α → ℕ → ℚ) (τ : ℚ) (hτ : 0 < τ)
    (second : (∑ ω ∈ Ω, ∑ j ∈ range (n+1), ((U ω j)^2+(V ω j)^2)) <
      (Ω.card:ℚ)*τ^2) :
    ∃ ω ∈ Ω, ∀ j, j ≤ n → |U ω j| < τ ∧ |V ω j| < τ := by
  have someGood : ∃ ω ∈ Ω,
      (∑ j ∈ range (n+1), ((U ω j)^2+(V ω j)^2)) < τ^2 := by
    by_contra! h
    have z := Finset.sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at z
    exact second.not_ge z
  obtain ⟨ω,hω,h⟩ := someGood
  refine ⟨ω,hω,?_⟩
  intro j hj
  have ht : (U ω j)^2+(V ω j)^2 < τ^2 := by
    refine lt_of_le_of_lt ?_ h
    exact single_le_sum (f:=fun k => (U ω k)^2+(V ω k)^2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr (by omega))
  constructor
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [ht,sq_nonneg (V ω j)]
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [ht,sq_nonneg (U ω j)]
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem cost_one_move (reg : G.IsRegularOfDegree 7)
    {A S W : Finset V} (sub : S ⊆ A) (opp : W ⊆ Aᶜ)
    {v : V} (fresh : v ∉ S) :
    |cost G A W (insert v S) - cost G A W S| ≤ 7 := by
  have deg := degree_split G reg v A
  have h1 : into G v (A \ S) ≤ into G v A := into_mono G v sdiff_subset
  have h2 := into_mono G v opp
  have h3 : (into G v (A \ S):ℚ) + (into G v W:ℚ) ≤ 7 := by
    exact_mod_cast (show into G v (A \ S) + into G v W ≤ 7 by omega)
  have add : arcs G (insert v S) W = into G v W + arcs G S W := sum_insert fresh
  unfold cost
  rw [peeling_step_cost G sub fresh,add]
  push_cast
  apply abs_le.mpr
  constructor
  · have ha : 0 ≤ (into G v (A \ S):ℚ) := by positivity
    have hw : 0 ≤ (into G v W:ℚ) := by positivity
    linarith only [ha,hw]
  · linarith only [h3]
theorem cost_chain_bound (reg : G.IsRegularOfDegree 7)
    {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    {P : ℕ → Finset V} (chain : PrefixChain Y P Y.card)
    {a b : ℕ} (ab : a ≤ b) (last : b ≤ Y.card) :
    cost G A W (P b) ≤ cost G A W (P a) + 7*((b:ℚ)-a) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases h : a = b+1
    · simp [h]
    have hc := ih (by omega) (by omega)
    obtain ⟨v,_,fresh,hv⟩ := chain.2 b last
    have step := cost_one_move G reg
      ((chain.subset (show b ≤ Y.card by omega)).trans sub) opp fresh
    rw [hv,Nat.cast_succ]
    linarith only [hc,(abs_le.mp step).2]
omit [Fintype V] in
def Mesh (A Y W : Finset V) (n : ℕ) (upper : ℕ → ℚ) (δ : ℚ) : Prop :=
  ∃ (Ω : Finset ℕ) (M : ℕ → ℕ → Finset V)
      (μ ν : ℕ → ℚ) (τ g : ℚ),
    Ω.Nonempty ∧
    (∀ ω ∈ Ω, M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1)) ∧
    (∀ j, j ≤ n → μ j ≤ upper j) ∧
    (∀ j, j < n → ν (j+1) ≤ ν j + g) ∧
    0 < τ ∧ 0 ≤ g ∧ τ+7*(g+2*τ) ≤ δ ∧
    (∑ ω ∈ Ω, ∑ j ∈ range (n+1),
      ((cost G A W (M ω j)-μ j)^2+(((M ω j).card:ℚ)-ν j)^2)) <
       (Ω.card:ℚ)*τ^2
theorem mesh_order (reg : G.IsRegularOfDegree 7)
    {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    {n : ℕ} {upper : ℕ → ℚ} {δ : ℚ} (h : Mesh G A Y W n upper δ) :
    ∃ P : ℕ → Finset V, PrefixChain Y P Y.card ∧
      ∀ i, i ≤ Y.card → ∃ j, j ≤ n ∧ cost G A W (P i) ≤ upper j + δ := by
  obtain ⟨Ω,M,μ,ν,τ,g,_,chains,means,gaps,hτ,hg,budget,second⟩ := h
  obtain ⟨ω,hω,near⟩ := mesh_concentration Ω n
    (fun ω j => cost G A W (M ω j)-μ j)
    (fun ω j => ((M ω j).card:ℚ)-ν j) τ hτ second
  obtain ⟨start,last,nested⟩ := chains ω hω
  obtain ⟨P,hp,hj⟩ := refine_mesh (Y:=Y) (M ω) n start last.subset nested
  rw [last] at hp
  have gap (j : ℕ) (lt : j < n) :
      ((M ω (j+1)).card:ℚ) ≤ (M ω j).card + (g+2*τ) := by
    have left := (abs_lt.mp (near j lt.le).2).1
    have right := (abs_lt.mp (near (j+1) lt).2).2
    linarith only [left,right,gaps j lt]
  refine ⟨P,hp,?_⟩
  intro i hi
  obtain ⟨j,hjn,ji,close⟩ := predecessor_mesh (fun k => (M ω k).card) n i (g+2*τ)
    (by rw [start,card_empty]) (by rw [last]; exact hi) (by positivity) gap
  have base := (abs_lt.mp (near j hjn).1).2
  have inc := cost_chain_bound G reg sub opp hp ji hi
  rw [hj j hjn] at inc
  exact ⟨j,hjn,by linarith only [base,inc,means j hjn,close,budget]⟩
end DegreeSevenIntervals
end

-- SevenHigh
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] in
def lowOmega (K I : Finset V) : ℚ :=
  ∑ v ∈ I, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ))
variable {A : Finset V} {P Q : ℕ → Finset V} {n x t : ℕ}
variable [Fintype V]
theorem subset_excess_range (reg : G.IsRegularOfDegree 7) {L S : Finset V}
    (core : IsTwoCore G L S) (bound : L.card ≤ t) :
    0 ≤ (doubleExcess G S:ℚ)/2 ∧ (doubleExcess G S:ℚ)/2 ≤ 5*(t:ℚ)/2 := by
  have num := (card_le_card core.1).trans bound
  have lower : 2*S.card ≤ arcs G S S := by
    calc
      _ = ∑ _v ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun v hv => core.2.1 v hv)
  have upper := split_arcs G S S reg
  have range : 0 ≤ doubleExcess G S ∧ doubleExcess G S ≤ 5*(t:ℤ) := by
    unfold doubleExcess
    omega
  have r : (0:ℚ) ≤ (doubleExcess G S:ℚ) ∧ (doubleExcess G S:ℚ) ≤ 5*(t:ℚ) := by
    exact_mod_cast range
  constructor <;> linarith only [r.1,r.2]
end DegreeSevenIntervals
end

-- SevenLaws
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
open DegreeSevenFirst (gain)
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def highSet (K : Finset V) : Finset V := K.filter fun v => 6 ≤ into G v K
def LocalStar [DegreeSevenCertificate.Prices] (A Y W K : Finset V) (t : ℕ) : Prop :=
  let H := highSet G K
  let δ := (t:ℚ)/1000000
  let N := cost G A W Y
  ∃ (edges : Finset (V × V)) (ij : V × V → Kind × Kind) (actual : ℚ → ℚ),
    2*(edges.card:ℚ) ≤ 7*t ∧
    omegaSum edges ij = (doubleExcess G K:ℚ)/2 ∧
    flagSum edges ij = ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ∧
    highSum edges ij = (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ∧
    (∀ p : ℚ, 0 ≤ p → p ≤ 1/5 →
      ∃ k : ℚ, 0 ≤ k ∧ k-(4/5)*p ≤ gain (4/5) ∧ k-2*p ≤ gain 2 ∧
        actual p ≤ p*N + k*omegaSum edges ij + δ) ∧
    (∀ p : ℚ, 1/5 ≤ p → p ≤ 68/100 →
      ChordComparison edges ij p t N δ (actual p)) ∧
    (∀ p : ℚ, 68/100 ≤ p → p ≤ 1 →
      ∃ k : ℚ, 0 ≤ k ∧ k-(2/5)*(1-p) ≤ gain (2/5) ∧
        actual p ≤ p*N + k*omegaSum edges ij + δ) ∧
    ∃ (n : ℕ) (p : ℕ → ℚ), (∀ j, j ≤ n → 0 ≤ p j ∧ p j ≤ 1) ∧
      Mesh G A Y W n (fun j => actual (p j) + δ/2) (δ/2)
def StarLaw [DegreeSevenCertificate.Prices] : Prop :=
  ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V) (t : ℕ), T ≤ t → Y.card ≤ t →
    Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
    (∀ v ∈ Y, 4 ≤ into G v A + into G v W) →
    LocalStar G A Y W K t
variable [Fintype V] {A : Finset V} {P Q : ℕ → Finset V} {t x y : ℕ}
end DegreeSevenIntervals
end

-- SevenIncidence
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def starEdges (K : Finset V) : Finset (V × V) :=
  ((K ×ˢ K).filter (fun e => G.Adj e.1 e.2)).filter
    (fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2)
omit [DecidableEq V] in
theorem mem_starEdges {K : Finset V} {e : V × V} :
    e ∈ starEdges G K ↔
    ((e.1 ∈ K ∧ e.2 ∈ K) ∧ G.Adj e.1 e.2) ∧
      Fintype.equivFin V e.1 < Fintype.equivFin V e.2 := by
  simp only [starEdges,mem_filter,mem_product]
theorem starEdges_restrict {K I : Finset V} (inc : I ⊆ K) :
    (starEdges G K).filter (fun e => e.1 ∈ I ∧ e.2 ∈ I) = starEdges G I := by
  ext e
  rw [mem_filter,mem_starEdges,mem_starEdges]
  constructor
  · rintro ⟨⟨⟨_,adj⟩,lt⟩,m⟩
    exact ⟨⟨m,adj⟩,lt⟩
  · rintro ⟨⟨m,adj⟩,lt⟩
    exact ⟨⟨⟨⟨inc m.1,inc m.2⟩,adj⟩,lt⟩,m⟩
omit [DecidableEq V] in
theorem starEdges_endpoints (K : Finset V) (f : V → ℚ) :
    (∑ e ∈ starEdges G K, (f e.1 + f e.2)) =
      ∑ v ∈ K, (into G v K:ℚ)*f v := by
  let D := (K ×ˢ K).filter (fun e => G.Adj e.1 e.2)
  let R : V × V → Prop := fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2
  let _ : DecidablePred R := fun _ => by unfold R; infer_instance
  have rev : (∑ e ∈ D.filter R, f e.2) =
      ∑ e ∈ D.filter (fun e => ¬ R e), f e.1 := by
    refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hd,lt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact not_lt_of_ge (le_of_lt lt)
    · intro e he
      obtain ⟨hd,nlt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      have neq := (Fintype.equivFin V).injective.ne adj.ne
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact lt_of_le_of_ne (le_of_not_gt nlt) neq.symm
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact Prod.swap_swap e
    · intro e _; rfl
  have both := sum_filter_add_sum_filter_not D R (fun e => f e.1)
  change (∑ e ∈ D.filter R, (f e.1 + f e.2)) = _
  rw [sum_add_distrib,rev,both]
  unfold D
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro v _
  have h : (∑ w ∈ K.filter (G.Adj v), f v) = (into G v K:ℚ)*f v := by
    rw [sum_const,nsmul_eq_mul]; rfl
  rw [sum_filter] at h
  exact h
omit [DecidableEq V] in
theorem starEdges_card (K : Finset V) :
    ((starEdges G K).card:ℚ) = (arcs G K K:ℚ)/2 := by
  have h := starEdges_endpoints G K (fun _ => 1)
  simp only [sum_add_distrib,sum_const,nsmul_one,mul_one] at h
  unfold arcs
  rw [Nat.cast_sum]
  linarith only [h]
def Typed (Y K : Finset V) (τ : V → Kind) : Prop :=
  ∀ v ∈ K, (τ v).degree = into G v K ∧
    ((τ v).flag = true ↔ 0 < into G v (Y \ K)) ∧ τ v ∈ kinds
noncomputable def starKinds (τ : V → Kind) (e : V × V) : Kind × Kind := by
  classical
  exact if (τ e.1,τ e.2) ∈ typePairs then (τ e.1,τ e.2) else (τ e.2,τ e.1)
variable {Y K I : Finset V} {τ : V → Kind}
theorem starKinds_listed (typed : Typed G Y K τ) :
    ∀ e ∈ starEdges G K, starKinds τ e ∈ typePairs := by
  classical
  intro e he
  obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
  have key : (τ e.1,τ e.2) ∈ typePairs ∨ (τ e.2,τ e.1) ∈ typePairs :=
    listed_pair (typed _ hx).2.2 (typed _ hy).2.2
  unfold starKinds
  split
  · assumption
  · exact key.resolve_left (by assumption)
omit [Fintype V] [DecidableEq V] in
theorem starKinds_columns (τ : V → Kind) (e : V × V) :
    omegaColumn (starKinds τ e).1 (starKinds τ e).2 = omegaColumn (τ e.1) (τ e.2) ∧
    flagColumn (starKinds τ e).1 (starKinds τ e).2 = flagColumn (τ e.1) (τ e.2) ∧
    highColumn (starKinds τ e).1 (starKinds τ e).2 = highColumn (τ e.1) (τ e.2) := by
  classical
  unfold starKinds
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only [omegaColumn,flagColumn,highColumn]
    exact ⟨by ring,by ring,by ring⟩
theorem star_low_omega (typed : Typed G Y K τ) (inc : I ⊆ K) :
    (∑ e ∈ starEdges G I, omegaColumn (τ e.1) (τ e.2)) = lowOmega G K I := by
  let f : V → ℚ := fun v => 1/2-1/(τ v).d
  calc
    _ = ∑ e ∈ starEdges G I, (f e.1+f e.2) := by
      apply sum_congr rfl
      intro e _
      unfold omegaColumn f
      ring
    _ = ∑ v ∈ I, (into G v I:ℚ)*f v := starEdges_endpoints G I f
    _ = _ := by
      unfold lowOmega
      apply sum_congr rfl
      intro v hv
      unfold f Kind.d
      rw [(typed v (inc hv)).1]
      ring
theorem star_omega (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    omegaSum (starEdges G K) (starKinds τ) = (doubleExcess G K:ℚ)/2 := by
  calc
    _ = ∑ e ∈ starEdges G K, omegaColumn (τ e.1) (τ e.2) :=
      sum_congr rfl (fun e _ => (starKinds_columns τ e).1)
    _ = lowOmega G K K := star_low_omega G typed Subset.rfl
    _ = ∑ v ∈ K, ((into G v K:ℚ)/2-1) := by
      apply sum_congr rfl
      intro v hv
      have h : 0 < (into G v K:ℚ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (core.2.1 v hv))
      rw [div_self h.ne']
    _ = _ := by
      unfold doubleExcess arcs
      simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
      simp
      ring
theorem star_marker (core : IsTwoCore G Y K)
    (f : V → ℕ) (p : V → Prop) [DecidablePred p]
    (hf : ∀ v ∈ K, f v = if p v then 1 else 0) :
    (∑ e ∈ starEdges G K, ((f e.1:ℚ)/(into G e.1 K:ℚ) +
      (f e.2:ℚ)/(into G e.2 K:ℚ))) = ((K.filter p).card:ℚ) := by
  rw [starEdges_endpoints G K (fun v => (f v:ℚ)/(into G v K:ℚ))]
  calc
    _ = ∑ v ∈ K, if p v then (1:ℚ) else 0 := by
      apply sum_congr rfl
      intro v hv
      have h : 0 < (into G v K:ℚ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (core.2.1 v hv))
      rw [mul_div_cancel₀ _ h.ne', hf v hv]
      split <;> norm_num
    _ = _ := sum_boole p K
theorem star_flags (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    flagSum (starEdges G K) (starKinds τ) =
      ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) := by
  let p : V → Prop := fun v => 0 < into G v (Y \ K)
  let _ : DecidablePred p := fun _ => by unfold p; infer_instance
  have h : ∀ v ∈ K, (τ v).flagged = if p v then 1 else 0 := by
    intro v hv
    simp only [Kind.flagged,p,(typed v hv).2.1]
  rw [← star_marker G core (fun v => (τ v).flagged) p h]
  unfold flagSum
  apply sum_congr rfl
  intro e he
  obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
  rw [(starKinds_columns τ e).2.1]
  unfold flagColumn Kind.d
  rw [(typed _ hx).1,(typed _ hy).1]
theorem star_high (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    let H := highSet G K
    highSum (starEdges G K) (starKinds τ) =
      (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) := by
  let H := highSet G K
  let J := K \ H
  have hk : H ⊆ K := filter_subset _ _
  have jk : J ⊆ K := sdiff_subset
  let f : V → ℕ := fun v => (τ v).high
  let p : V → Prop := fun v => 6 ≤ into G v K
  let _ : DecidablePred p := fun _ => by unfold p; infer_instance
  have h : ∀ v ∈ K, f v = if p v then 1 else 0 := by
    intro v hv
    simp only [f,Kind.high,p,(typed v hv).1]
  have highMark := star_marker G core f p h
  let Hterm : V × V → ℚ := fun e => if e.1 ∈ H ∧ e.2 ∈ H then 1 else 0
  let Jterm : V × V → ℚ := fun e =>
    if e.1 ∈ J ∧ e.2 ∈ J then omegaColumn (τ e.1) (τ e.2) else 0
  let middle : V × V → ℚ := fun e =>
    (f e.1:ℚ)/(into G e.1 K:ℚ)+(f e.2:ℚ)/(into G e.2 K:ℚ)
  have hsum : (∑ e ∈ starEdges G K, Hterm e) = (arcs G H H:ℚ)/2 := by
    unfold Hterm
    rw [← sum_filter,starEdges_restrict G hk,sum_const,nsmul_one,starEdges_card]
  have jsum : (∑ e ∈ starEdges G K, Jterm e) = lowOmega G K J := by
    unfold Jterm
    rw [← sum_filter,starEdges_restrict G jk,star_low_omega G typed jk]
  have msum : (∑ e ∈ starEdges G K, middle e) = (H.card:ℚ) := highMark
  have split_edge (e : V × V) (he : e ∈ starEdges G K) :
      highColumn (starKinds τ e).1 (starKinds τ e).2 =
        Hterm e - (7/2)*middle e - (69/100)*Jterm e := by
    obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
    rw [(starKinds_columns τ e).2.2]
    have ht1 := (typed _ hx).1
    have ht2 := (typed _ hy).1
    unfold highColumn Hterm Jterm middle f J H highSet
    simp only [Kind.high,Kind.low,Kind.d,ht1,ht2,mem_filter,mem_sdiff,hx,hy,true_and]
    by_cases x : 6 ≤ into G e.1 K <;> by_cases y : 6 ≤ into G e.2 K <;>
      simp [x,y,lt_iff_not_ge]
  calc
    _ = ∑ e ∈ starEdges G K, (Hterm e - (7/2)*middle e - (69/100)*Jterm e) :=
      sum_congr rfl split_edge
    _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hsum,msum,jsum]
theorem star_incidence (reg : G.IsRegularOfDegree 7) {t : ℕ} (small : Y.card ≤ t)
    (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    let H := highSet G K
    let edges := starEdges G K
    let ij := starKinds τ
    (∀ e ∈ edges, ij e ∈ typePairs) ∧
    2*(edges.card:ℚ) ≤ 7*t ∧
    omegaSum edges ij = (doubleExcess G K:ℚ)/2 ∧
    flagSum edges ij = ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ∧
    highSum edges ij = (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) -
      (69/100)*lowOmega G K (K \ H) := by
  refine ⟨starKinds_listed G typed,?_,star_omega G core typed,star_flags G core typed,
    star_high G core typed⟩
  have deg := split_arcs G K K reg
  have kt := (card_le_card core.1).trans small
  have cap : (arcs G K K:ℚ) ≤ 7*(t:ℚ) := by
    exact_mod_cast (show arcs G K K ≤ 7*t by omega)
  rw [starEdges_card]
  linarith only [cap]
def vertexKind (A Y W K : Finset V) (v : V) : Kind :=
  let d := into G v K
  let h := into G v A + into G v W - 4
  if 0 < into G v (Y \ K) then ⟨d,0,true⟩ else ⟨d,min h (d/2),false⟩
theorem listed_unflagged (d l : ℕ) (lo : 2 ≤ d) (hi : d ≤ 7)
    (lower : d ≤ l+4) (upper : l ≤ d/2) : (⟨d,l,false⟩ : Kind) ∈ kinds := by
  have cases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kinds] <;> omega
theorem listed_flag (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 6) :
    (⟨d,0,true⟩ : Kind) ∈ kinds := by
  have cases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [kinds]
theorem vertexKind_typed (reg : G.IsRegularOfDegree 7)
    (A Y W K : Finset V) (sub : Y ⊆ A) (core : IsTwoCore G Y K) :
    Typed G Y K (vertexKind G A Y W K) := by
  intro v hv
  have deg := core.2.1 v hv
  have maxdeg := degree_split G reg v A
  have inc := into_mono G v (core.1.trans sub)
  have maxK : into G v K ≤ 7 := by omega
  unfold vertexKind
  dsimp only
  split
  · rename_i flag
    have extra : into G v (Y \ K) + into G v K = into G v Y := by
      have dis : Disjoint ((Y \ K).filter (G.Adj v)) (K.filter (G.Adj v)) := by
        apply disjoint_left.mpr
        intro w hw hw'
        exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw').1
      unfold into
      rw [← card_union_of_disjoint dis,← filter_union,sdiff_union_of_subset core.1]
    have ya := into_mono G v sub
    exact ⟨rfl,iff_of_true rfl flag,listed_flag _ deg (by omega)⟩
  · rename_i notFlag
    refine ⟨rfl,iff_of_false (by simp) notFlag,listed_unflagged _ _ deg maxK ?_ ?_⟩
    · omega
    · exact min_le_right _ _
end DegreeSevenIntervals
end

-- SevenTreeMean
section
namespace DegreeSevenIntervals
open Finset MeasureTheory
variable {V : Type} [DecidableEq V]
noncomputable def treeBit (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0
noncomputable def treeDrop (S : Finset V) (e : V × V) : ℝ :=
  if e.1 ∈ S ∧ e.2 ∉ S then 1 else 0
noncomputable def treeDiff (S : Finset V) (e : V × V) : ℝ :=
  2 * treeDrop S e + treeBit S e.2 - treeBit S e.1
theorem treeDiff_eq (S : Finset V) (e : V × V) :
    treeDiff S e = treeBit S e.1 + treeBit S e.2 -
      2 * (if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0) := by
  by_cases hx : e.1 ∈ S <;> by_cases hy : e.2 ∈ S <;>
    norm_num [treeDiff,treeBit,treeDrop,hx,hy]
theorem treeDiff_le (S : Finset V) (e : V × V) : treeDiff S e ≤ 1 := by
  by_cases hx : e.1 ∈ S <;> by_cases hy : e.2 ∈ S <;>
    norm_num [treeDiff,treeBit,treeDrop,hx,hy]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def treeWeight (A W Y : Finset V) (v : V) : ℝ :=
  2 * (into G v A : ℝ) - 7 + 2 * (into G v W : ℝ) - into G v Y
variable {Y K S : Finset V}
theorem treeWeight_sum (A W : Finset V) (sub : S ⊆ Y) :
    (∑ v ∈ Y, treeBit S v * treeWeight G A W Y v) =
      (cost G A W S : ℝ) + (arcs G S S : ℝ) - (arcs G S Y : ℝ) := by
  simp only [treeBit,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub]
  unfold treeWeight cost isolatedCost arcs
  push_cast
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
omit [DecidableEq V] in
theorem treeWeight_full (A W Y : Finset V) :
    (∑ v ∈ Y, treeWeight G A W Y v) = (cost G A W Y : ℝ) := by
  unfold treeWeight cost isolatedCost arcs
  push_cast
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
variable [Fintype V]
theorem treeDiff_sum (sub : S ⊆ Y) :
    (∑ e ∈ starEdges G Y, treeDiff S e) = (arcs G S Y : ℝ) - (arcs G S S : ℝ) := by
  have h := starEdges_endpoints G Y (fun v => if v ∈ S then (1:ℚ) else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,← Nat.cast_sum] at h
  have h1 := congrArg (fun r : ℚ => (r : ℝ)) h
  have h2 := congrArg (fun r : ℚ => (r : ℝ)) (starEdges_card G S)
  push_cast at h1 h2
  simp only [apply_ite (fun r : ℚ => (r : ℝ)),Rat.cast_one,Rat.cast_zero,← Nat.cast_sum] at h1
  simp only [treeDiff_eq,treeBit,sum_sub_distrib,← mul_sum,← sum_filter,
    starEdges_restrict G sub,sum_const,nsmul_one]
  rw [h1,h2]
  unfold arcs
  ring
theorem tree_cost (A W : Finset V) (sub : S ⊆ Y) :
    (cost G A W S : ℝ) =
      (∑ v ∈ Y, treeBit S v * treeWeight G A W Y v) +
        ∑ e ∈ starEdges G Y, treeDiff S e := by
  rw [treeWeight_sum G A W sub,treeDiff_sum G sub]
  ring
theorem treeArc_count (K Y : Finset V) (f : V → V) :
    2 * (∑ e ∈ starEdges G Y, treeArc G K f e.1 e.2) = treeError G K Y f := by
  let D := (Y ×ˢ Y).filter (fun e => G.Adj e.1 e.2)
  let R : V × V → Prop := fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2
  let _ : DecidablePred R := fun _ => by unfold R; infer_instance
  have rev : (∑ e ∈ D.filter R, treeArc G K f e.1 e.2) =
      ∑ e ∈ D.filter (fun e => ¬ R e), treeArc G K f e.1 e.2 := by
    refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hd,lt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact not_lt_of_ge (le_of_lt lt)
    · intro e he
      obtain ⟨hd,nlt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      have neq := (Fintype.equivFin V).injective.ne adj.ne
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact lt_of_le_of_ne (le_of_not_gt nlt) neq.symm
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact treeArc_symm G K f e.1 e.2
  have both := sum_filter_add_sum_filter_not D R (fun e => treeArc G K f e.1 e.2)
  rw [← rev] at both
  change 2 * (∑ e ∈ D.filter R, treeArc G K f e.1 e.2) = _
  rw [two_mul,both]
  unfold D treeError
  rw [sum_filter,sum_product]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun w _ => ?_))
  by_cases h : G.Adj v w <;> simp [h,treeArc]
theorem treeDiff_bound (inc : K ⊆ Y) (f : V → V)
    (same : ∀ v ∈ Y, v ∈ S ↔ f v ∈ S) :
    (∑ e ∈ starEdges G Y, treeDiff S e) ≤
      (∑ e ∈ starEdges G K, treeDiff S e) + (treeError G K Y f : ℝ) / 2 := by
  have h : (∑ e ∈ starEdges G Y, treeDiff S e) ≤
      ∑ e ∈ starEdges G Y, ((if e.1 ∈ K ∧ e.2 ∈ K then treeDiff S e else 0) +
        (treeArc G K f e.1 e.2 : ℝ)) := by
    refine sum_le_sum (fun e he => ?_)
    obtain ⟨⟨h₁,h₂⟩,adj⟩ := ((mem_starEdges G).mp he).1
    by_cases k : e.1 ∈ K ∧ e.2 ∈ K
    · rw [if_pos k]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [if_neg k,zero_add]
    have out : e.1 ∉ K ∨ e.2 ∉ K := or_iff_not_imp_left.mpr (fun a b => k ⟨not_not.mp a,b⟩)
    by_cases eq : f e.1 = f e.2
    · have iff : e.1 ∈ S ↔ e.2 ∈ S := by rw [same _ h₁,same _ h₂,eq]
      simp [treeDiff,treeDrop,treeBit,iff]
    · simpa [treeArc,adj,out,eq] using treeDiff_le S e
  rw [sum_add_distrib,← sum_filter,starEdges_restrict G inc,← Nat.cast_sum] at h
  rw [← treeArc_count G K Y f]
  push_cast
  push_cast at h
  linarith only [h]
section Mean
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (Z : Ω → Finset V) {p E : ℝ}
omit [Fintype V] in
theorem treeBit_mean (v : V) (h : MeasurableSet {x | v ∈ Z x}) :
    Integrable (fun x => treeBit (Z x) v) μ ∧
    (∫ x, treeBit (Z x) v ∂μ) = μ.real {x | v ∈ Z x} := by
  have eq : (fun x => treeBit (Z x) v) = {x | v ∈ Z x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : v ∈ Z x <;> simp [treeBit,Set.indicator,hx]
  rw [eq]
  exact ⟨(integrable_const _).indicator h,integral_indicator_one h⟩
omit [Fintype V] in
theorem treeDrop_mean (e : V × V) (h : MeasurableSet {x | e.1 ∈ Z x})
    (g : MeasurableSet {x | e.2 ∈ Z x}) :
    Integrable (fun x => treeDrop (Z x) e) μ ∧
    (∫ x, treeDrop (Z x) e ∂μ) = μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  have ht : MeasurableSet {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := h.inter g.compl
  have eq : (fun x => treeDrop (Z x) e) =
      {x | e.1 ∈ Z x ∧ e.2 ∉ Z x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : e.1 ∈ Z x ∧ e.2 ∉ Z x <;> simp [treeDrop,Set.indicator,hx]
  rw [eq]
  exact ⟨(integrable_const _).indicator ht,integral_indicator_one ht⟩
omit [Fintype V] in
theorem treeDiff_mean (e : V × V) (h : MeasurableSet {x | e.1 ∈ Z x})
    (g : MeasurableSet {x | e.2 ∈ Z x})
    (eq : μ.real {x | e.1 ∈ Z x} = μ.real {x | e.2 ∈ Z x}) :
    Integrable (fun x => treeDiff (Z x) e) μ ∧
    (∫ x, treeDiff (Z x) e ∂μ) = 2 * μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  obtain ⟨ha,va⟩ := treeBit_mean μ Z e.1 h
  obtain ⟨hb,vb⟩ := treeBit_mean μ Z e.2 g
  obtain ⟨hc,vc⟩ := treeDrop_mean μ Z e h g
  unfold treeDiff
  refine ⟨((hc.const_mul 2).add hb).sub ha,?_⟩
  have hadd : Integrable (fun x => 2 * treeDrop (Z x) e + treeBit (Z x) e.2) μ :=
    (hc.const_mul 2).add hb
  rw [integral_sub hadd ha,integral_add (hc.const_mul 2) hb,
    integral_const_mul,vc,vb,va,eq,add_sub_cancel_right]
theorem treeDiff_mean_sum (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) (inc : K ⊆ Y) :
    Integrable (fun x => ∑ e ∈ starEdges G K, treeDiff (Z x) e) μ ∧
    (∫ x, ∑ e ∈ starEdges G K, treeDiff (Z x) e ∂μ) =
      2 * ∑ e ∈ starEdges G K, μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  have one : ∀ e ∈ starEdges G K, Integrable (fun x => treeDiff (Z x) e) μ ∧
      (∫ x, treeDiff (Z x) e ∂μ) = 2 * μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
    intro e he
    obtain ⟨a,b⟩ := ((mem_starEdges G).mp he).1.1
    exact treeDiff_mean μ Z e (meas _ (inc a)) (meas _ (inc b))
      ((marg _ (inc a)).trans (marg _ (inc b)).symm)
  have hi : ∀ e ∈ starEdges G K, Integrable (fun x => treeDiff (Z x) e) μ :=
    fun e he => (one e he).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,mul_sum]
  exact sum_congr rfl fun e he => (one e he).2
omit [Fintype V] in
theorem treeWeight_mean_sum (A W : Finset V)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) :
    Integrable (fun x => ∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v) μ ∧
    (∫ x, ∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v ∂μ) =
      p * (cost G A W Y : ℝ) := by
  have hi : ∀ v ∈ Y, Integrable (fun x => treeBit (Z x) v * treeWeight G A W Y v) μ :=
    fun v hv => (treeBit_mean μ Z v (meas v hv)).1.mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← treeWeight_full G A W Y,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [integral_mul_const,(treeBit_mean μ Z v (meas v hv)).2,marg v hv]
theorem tree_mean_exact (A W : Finset V)
    (sub : ∀ x, Z x ⊆ Y)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) :
    Integrable (fun x => (cost G A W (Z x) : ℝ)) μ ∧
    (∫ x, (cost G A W (Z x) : ℝ) ∂μ) = p * (cost G A W Y : ℝ) +
      (∫ x, ∑ e ∈ starEdges G Y, treeDiff (Z x) e ∂μ) := by
  obtain ⟨hw,vw⟩ := treeWeight_mean_sum G μ Z A W meas marg
  have hd := (treeDiff_mean_sum G μ Z meas marg (Subset.refl Y)).1
  have key : (fun x => (cost G A W (Z x) : ℝ)) =
      (fun x => (∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v) +
        ∑ e ∈ starEdges G Y, treeDiff (Z x) e) :=
    funext fun x => tree_cost G A W (sub x)
  rw [key]
  exact ⟨hw.add hd,by rw [integral_add hw hd,vw]⟩
theorem tree_mean (A W : Finset V) (f : V → V) {H : ℕ}
    (inc : K ⊆ Y) (pos : 0 < H) (err : H * treeError G K Y f ≤ 2 * Y.card)
    (sub : ∀ x, Z x ⊆ Y)
    (same : ∀ x, ∀ v ∈ Y, v ∈ Z x ↔ f v ∈ Z x)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p)
    (bound : (∑ e ∈ starEdges G K, μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x}) ≤ E / 2) :
    (∫ x, (cost G A W (Z x) : ℝ) ∂μ) ≤ p * (cost G A W Y : ℝ) + E + (Y.card : ℝ)/H := by
  rw [(tree_mean_exact G μ Z A W sub meas marg).2,add_assoc]
  refine add_le_add le_rfl ?_
  have hy := (treeDiff_mean_sum G μ Z meas marg (Subset.refl Y)).1
  obtain ⟨hk,vk⟩ := treeDiff_mean_sum G μ Z meas marg inc
  have diff : (∫ x, ∑ e ∈ starEdges G Y, treeDiff (Z x) e ∂μ) ≤
      ∫ x, (∑ e ∈ starEdges G K, treeDiff (Z x) e) + (treeError G K Y f : ℝ) / 2 ∂μ :=
    integral_mono hy (hk.add (integrable_const _)) (fun x => treeDiff_bound G inc f (same x))
  rw [integral_add hk (integrable_const _),vk,integral_const] at diff
  have univ : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [univ,one_smul] at diff
  refine diff.trans (add_le_add ?_ ?_)
  · linarith only [bound]
  · have hp : (0 : ℝ) < H := by exact_mod_cast pos
    have he : (H : ℝ) * treeError G K Y f ≤ 2 * Y.card := by exact_mod_cast err
    rw [le_div_iff₀ hp]
    linarith only [he]
end Mean
end DegreeSevenIntervals
end

-- SevenDeletion
section
namespace DegreeSevenDeletion
open Finset DegreeSevenIntervals
inductive Rule where
  | unchanged
  | ordinary (k : ℤ)
  | special
def policy (d l : ℤ) : Rule :=
  if 1 ≤ l then .ordinary (l+1)
  else if l = -1 ∧ 5 ≤ d then .ordinary (d-3)
  else if d = 2 ∧ l = 0 then .special
  else .unchanged
def kept (r : Rule) (b y : Bool) (s : ℤ) : Bool :=
  match r with
  | .unchanged => y
  | .ordinary k => y && decide (k ≤ s)
  | .special => y && (b || decide (1 ≤ s))
def saving (r : Rule) (h s j : ℤ) (b y : Bool) : ℤ :=
  if y && !(kept r b y s) then 2*h+1-2*(s+j) else 0
def correction (r : Rule) (b y : Bool) : ℤ :=
  match r with
  | .special => (if y then 1 else 0) - (if b then 1 else 0)
  | _ => 0
def star (d k s : ℤ) (center : Bool) : ℤ :=
  if center then d - max k s else 0
def upper (r : Rule) (d s : ℤ) (b y : Bool) : ℤ :=
  match r with
  | .unchanged => star d 0 s y
  | .ordinary k => star d k s y
  | .special => star d 0 s b
def admissible (r : Rule) (d h j : ℤ) : Prop :=
  match r with
  | .unchanged => True
  | .ordinary k => k-1+j ≤ h
  | .special => d = 2 ∧ j ≤ h
theorem flagged_type {d h q j : ℤ} (hd : 5 ≤ d) (limit : d+q ≤ 4+h)
    (outside : j ≤ q) :
    policy d (-1) = .ordinary (d-3) ∧ admissible (policy d (-1)) d h j := by
  have eq : policy d (-1) = .ordinary (d-3) := by norm_num [policy,hd]
  rw [eq]
  exact ⟨rfl,show d-3-1+j ≤ h by omega⟩
theorem special_type : policy 2 0 = .special ∧ admissible (policy 2 0) 2 0 0 := by
  norm_num [policy,admissible]
theorem monotone_kept (r : Rule) {b y b' y' : Bool} {s s' : ℤ}
    (base : b = true → b' = true) (initial : y = true → y' = true)
    (counts : s ≤ s') : kept r b y s = true → kept r b' y' s' = true := by
  cases r with
  | unchanged => exact initial
  | ordinary k =>
    simp only [kept,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => ⟨initial h.1,h.2.trans counts⟩
  | special =>
    simp only [kept,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact fun h => ⟨initial h.1,h.2.imp base (fun z => z.trans counts)⟩
theorem full_kept (d l : ℤ) (_deg : 2 ≤ d) (cap : 2*l ≤ d) :
    kept (policy d l) true true d = true := by
  unfold policy
  split_ifs <;> simp [kept]
  omega
theorem ordinary_hinge {d h j k s : ℤ} (b y : Bool)
    (limit : admissible (.ordinary k) d h j) :
    (if y then max 0 (k-s) else 0) ≤ saving (.ordinary k) h s j b y := by
  change k-1+j ≤ h at limit
  cases y
  · simp [saving]
  · simp [saving,kept]
    split <;> omega
theorem special_saving {s h j : ℤ} {b y : Bool}
    (base : b = true → y = true) (count : 0 ≤ s) (limit : j ≤ h) :
    correction .special b y * (1-s) ≤ saving .special h s j b y := by
  cases b <;> cases y <;> simp [correction,saving,kept] at base ⊢
  split_ifs <;> omega
theorem event_bound (r : Rule) {d h s j : ℤ} {b y : Bool}
    (base : b = true → y = true) (count : 0 ≤ s) (limit : admissible r d h j) :
    (if y then d-s else 0) - saving r h s j b y - correction r b y ≤
      upper r d s b y := by
  cases r with
  | unchanged =>
    cases y <;> simp [saving,kept,correction,upper,star,max_eq_right count]
  | ordinary k =>
    have gain := ordinary_hinge (s := s) b y limit
    cases y <;> simp [upper,star,correction] at gain ⊢ <;> omega
  | special =>
    have gain := special_saving base count limit.2
    have hd : d = 2 := limit.1
    cases b <;> cases y <;> simp [upper,star,correction,max_eq_right count] at base gain ⊢ <;> omega
theorem mixed_center (d k s : ℤ) :
    let Δ := star d k (s+1) true - star d k (s+1) false -
      star d k s true + star d k s false;
    -1 ≤ Δ ∧ Δ ≤ 0 := by
  have h := (star_differences d k s).1
  simp only [star, Bool.false_eq_true, if_false, if_true]
  omega
theorem mixed_neighbors (d k s : ℤ) (y : Bool) :
    let Δ := star d k (s+2) y - star d k (s+1) y -
      star d k (s+1) y + star d k s y;
    -1 ≤ Δ ∧ Δ ≤ 0 := by
  have h := (star_differences d k s).2
  cases y <;> simp [star]
  omega
theorem upper_mixed_neighbors (r : Rule) (d s : ℤ) (b y : Bool) :
    let Δ := upper r d (s+2) b y - upper r d (s+1) b y -
      upper r d (s+1) b y + upper r d s b y;
    -1 ≤ Δ ∧ Δ ≤ 0 := by
  cases r with
  | unchanged => exact mixed_neighbors d 0 s y
  | special => exact mixed_neighbors d 0 s b
  | ordinary k => exact mixed_neighbors d k s y
theorem upper_mixed_center (r : Rule) (d s : ℤ) :
    let Δ := upper r d (s+1) true true - upper r d (s+1) false false -
      upper r d s true true + upper r d s false false;
    -1 ≤ Δ ∧ Δ ≤ 0 := by
  cases r with
  | unchanged => exact mixed_center d 0 s
  | special => exact mixed_center d 0 s
  | ordinary k => exact mixed_center d k s
section Graph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def updated (K : Finset V) (r : V → Rule) (B S : Finset V) : Finset V :=
  S.filter (fun v => v ∉ K ∨
    kept (r v) (decide (v ∈ B)) true (into G v (K ∩ S)) = true)
theorem updated_nested {K B S B' S' : Finset V} (r : V → Rule)
    (b : B ⊆ B') (s : S ⊆ S') :
    updated G K r B S ⊆ updated G K r B' S' := by
  intro v hv
  obtain ⟨h,cut⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨s h,cut.imp_right ?_⟩
  apply monotone_kept
  · intro h0
    exact decide_eq_true (b (of_decide_eq_true h0))
  · exact id
  · exact_mod_cast into_mono G v (inter_subset_inter Subset.rfl s : K ∩ S ⊆ K ∩ S')
theorem updated_empty (K : Finset V) (r : V → Rule) :
    updated G K r ∅ ∅ = ∅ := by simp [updated]
theorem updated_full {K Y : Finset V} (sub : K ⊆ Y) (l : V → ℤ)
    (degree : ∀ v ∈ K, 2 ≤ into G v K)
    (cap : ∀ v ∈ K, 2*l v ≤ (into G v K : ℤ)) :
    updated G K (fun v => policy (into G v K) (l v)) Y Y = Y := by
  refine filter_true_of_mem ?_
  intro v hv
  by_cases h : v ∈ K
  · right
    rw [inter_eq_left.mpr sub, decide_eq_true hv]
    exact full_kept _ _ (by exact_mod_cast degree v h) (cap v h)
  · exact Or.inl h
def chargedCost (a : V → ℤ) (S : Finset V) : ℤ :=
  (∑ v ∈ S, a v) - (arcs G S S : ℤ)
omit [DecidableEq V] in
theorem chargedCost_eq (A W S : Finset V) :
    chargedCost G (fun v => 2*((into G v A : ℤ)+(into G v W : ℤ))-7) S =
      isolatedCost G A S + 2*(arcs G S W : ℤ) := by
  unfold chargedCost isolatedCost arcs
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
    Nat.cast_sum]
  ring
theorem simultaneous_savings (a : V → ℤ) {D S : Finset V} (hd : D ⊆ S) :
    chargedCost G a S - chargedCost G a (S \ D) =
      (∑ v ∈ D, (a v - 2 * (into G v S : ℤ))) + (arcs G D D : ℤ) := by
  have dis : Disjoint (S \ D) D := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have edges := union_arcs G (S \ D) D dis
  have ends := left_union_arcs G D (S \ D) D dis
  have sums := sum_union (f := a) dis
  rw [sdiff_union_of_subset hd] at edges ends sums
  rw [arcs_comm G S D] at ends
  unfold chargedCost
  rw [sums, sum_sub_distrib, ← mul_sum]
  have d : ∑ v ∈ D, (into G v S : ℤ) = (arcs G D S : ℤ) := by simp [arcs]
  rw [d]
  omega
theorem updated_savings (K S B : Finset V) (r : V → Rule) (h : V → ℤ) :
    let F := updated G K r B S
    let n := fun v => (into G v (K ∩ S) : ℤ)
    let j := fun v => (into G v S : ℤ) - n v
    let a := fun v => 2*h v+1
    chargedCost G a S - chargedCost G a F =
      (∑ v ∈ K, saving (r v) (h v) (n v) (j v) (decide (v ∈ B)) (decide (v ∈ S))) +
      (arcs G (S \ F) (S \ F) : ℤ) := by
  let F := updated G K r B S
  let D := S \ F
  let a := fun v => 2*h v+1
  let n := fun v => (into G v (K ∩ S) : ℤ)
  let j := fun v => (into G v S : ℤ) - n v
  have fs : F ⊆ S := filter_subset _ _
  have dk : D ⊆ K := by
    intro v hv
    obtain ⟨hs,out⟩ := mem_sdiff.mp hv
    by_contra bad
    exact out (mem_filter.mpr ⟨hs, Or.inl bad⟩)
  have eq : S \ D = F := by
    ext v
    by_cases f : v ∈ F
    · simp [D, f, fs f]
    · simp [D, f]
  have clean := simultaneous_savings G a (show D ⊆ S from sdiff_subset)
  rw [eq] at clean
  have localEq (v : V) (hv : v ∈ K) :
      saving (r v) (h v) (n v) (j v) (decide (v ∈ B)) (decide (v ∈ S)) =
        if v ∈ D then a v - 2*(into G v S : ℤ) else 0 := by
    by_cases hs : v ∈ S
    · cases e : kept (r v) (decide (v ∈ B)) true (n v) <;>
        simp [saving,hs,D,F,updated,hv,show (into G v (K ∩ S) : ℤ) = n v from rfl,e,j,a]
    · simp [hs,D,saving]
  have filt : K.filter (fun v => v ∈ D) = D := by
    ext v
    exact mem_filter.trans ⟨And.right, fun h => ⟨dk h,h⟩⟩
  change chargedCost G a S - chargedCost G a F =
      (∑ v ∈ K, saving (r v) (h v) (n v) (j v) (decide (v ∈ B)) (decide (v ∈ S))) +
      (arcs G D D : ℤ)
  rw [clean, sum_congr rfl localEq, ← sum_filter, filt]
theorem updated_cost_bound (K S B : Finset V) (r : V → Rule) (h : V → ℤ)
    (sub : B ⊆ S)
    (valid : ∀ v ∈ K, admissible (r v) (into G v K) (h v)
      ((into G v S : ℤ) - (into G v (K ∩ S) : ℤ))) :
    let n := fun v => (into G v (K ∩ S) : ℤ)
    let d := fun v => (into G v K : ℤ)
    let a := fun v => 2*h v+1
    let y := fun v => decide (v ∈ S)
    let b := fun v => decide (v ∈ B)
    chargedCost G a (updated G K r B S) +
      (∑ v ∈ K, ((if y v then d v - n v else 0) - correction (r v) (b v) (y v))) ≤
    chargedCost G a S + ∑ v ∈ K, upper (r v) (d v) (n v) (b v) (y v) := by
  have sum := updated_savings G K S B r h
  dsimp only at sum ⊢
  have bound := sum_le_sum (s := K) (fun v hv =>
    event_bound (r v)
      (b := decide (v ∈ B)) (y := decide (v ∈ S))
      (fun hb => decide_eq_true (sub (of_decide_eq_true hb)))
      (Int.natCast_nonneg (into G v (K ∩ S))) (valid v hv))
  simp only [sum_sub_distrib] at bound ⊢
  have spare := Int.natCast_nonneg (arcs G (S \ updated G K r B S) (S \ updated G K r B S))
  linarith only [sum,bound,spare]
end Graph
def coefficient (d l : ℤ) : ℚ :=
  if d=2 ∧ l=0 then 140/1000
  else if (d=3 ∨ d=4) ∧ l=0 then 50/1000
  else if (d=4 ∨ d=5) ∧ l=1 then 40/1000
  else if d=6 ∧ l=2 then 30/1000
  else 0
def taper (p : ℚ) :=
  max 0 (min 1 (min ((p-20/100)/(8/100)) ((68/100-p)/(16/100))))
def cutoff (d l : ℤ) (p : ℚ) := p + coefficient d l * taper p
theorem coefficient_range (d l : ℤ) :
    0 ≤ coefficient d l ∧ coefficient d l ≤ 14/100 := by
  unfold coefficient
  split_ifs <;> norm_num
theorem taper_shift_min {a b c d z : ℚ} (h : a ≤ b + z) (k : c ≤ d + z) :
    min a c ≤ min b d + z := by
  rcases le_total b d with bd | db
  · rw [min_eq_left bd]
    exact (min_le_left _ _).trans h
  · rw [min_eq_right db]
    exact (min_le_right _ _).trans k
theorem taper_shift {p q z : ℚ} (hz : 0 ≤ z)
    (h1 : (25/2)*(p-q) ≤ z) (h2 : (25/4)*(q-p) ≤ z) :
    taper p ≤ taper q + z := by
  unfold taper
  apply max_le
  · exact add_nonneg (le_max_left _ _) hz
  · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    apply taper_shift_min (by linarith only [hz] : (1:ℚ) ≤ 1+z)
    apply taper_shift_min <;> linarith
theorem cutoff_slope (d l : ℤ) {p q : ℚ} (hp : p ≤ q) :
    (q-p)/8 ≤ cutoff d l q - cutoff d l p ∧
    cutoff d l q - cutoff d l p ≤ (11/4)*(q-p) := by
  obtain ⟨c0,c1⟩ := coefficient_range d l
  have z : 0 ≤ q-p := sub_nonneg.mpr hp
  have a : taper p ≤ taper q + 25/4*(q-p) := by
    apply taper_shift <;> linarith
  have b : taper q ≤ taper p + 25/2*(q-p) := by
    apply taper_shift <;> linarith
  have h := mul_le_mul_of_nonneg_right c1 z
  have ha := mul_le_mul_of_nonneg_left a c0
  have hb := mul_le_mul_of_nonneg_left b c0
  unfold cutoff
  constructor <;> linarith only [ha,hb,h]
theorem cutoff_range (d l : ℤ) {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ p ∧ p ≤ cutoff d l p ∧ cutoff d l p ≤ 1 := by
  have one : cutoff d l 1 = 1 := by norm_num [cutoff,taper]
  have slope := (cutoff_slope d l hp').1
  refine ⟨hp,?_,by linarith⟩
  exact le_add_of_nonneg_right (mul_nonneg (coefficient_range d l).1 (le_max_left _ _))
theorem cutoff_monotone (d l : ℤ) {p q : ℚ} (h : p ≤ q) :
    cutoff d l p ≤ cutoff d l q := by linarith only [(cutoff_slope d l h).1,h]
theorem shift_capped {d h : ℤ} (hd : 3 ≤ d) (p : ℚ) :
    let l := min h (d/2)
    ((2*(h:ℚ)+1-d) * (cutoff d l p-p)) =
      (2*(l:ℚ)+1-d) * (cutoff d l p-p) := by
  by_cases he : min h (d/2) = h
  · simp [he]
  have zero : coefficient d (min h (d/2)) = 0 := by
    unfold coefficient
    split_ifs <;> first | rfl | omega
  simp [cutoff,zero]
section ActualGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem neighbor_split (K S : Finset V) (v : V) :
    into G v S = into G v (K ∩ S) + into G v (S \ K) := by
  have dis : Disjoint ((K ∩ S).filter (G.Adj v)) ((S \ K).filter (G.Adj v)) := by
    apply disjoint_left.mpr
    intro z h k
    exact (mem_sdiff.mp (mem_filter.mp k).1).2 (mem_inter.mp (mem_filter.mp h).1).1
  have eq : K ∩ S ∪ (S \ K) = S := by
    ext z
    by_cases h : z ∈ K <;> simp [h]
  unfold into
  rw [← card_union_of_disjoint dis, ← filter_union, eq]
def vertexCharge (A W : Finset V) (v : V) : ℤ :=
  (into G v A : ℤ) + into G v W - 4
def typeLabel (A Y W K : Finset V) (v : V) : ℤ :=
  if 0 < (into G v (Y \ K) : ℤ) then -1 else min (vertexCharge G A W v) ((into G v K : ℤ)/2)
def vertexRule (A Y W K : Finset V) (v : V) :=
  policy (into G v K) (typeLabel G A Y W K v)
theorem counts_admissible (d h q j : ℤ) (nonneg : 0 ≤ h)
    (upper : d+q ≤ 4+h) (bound : j ≤ q) :
    admissible (policy d (if 0 < q then -1 else min h (d/2))) d h j := by
  by_cases flag : 0 < q
  · rw [if_pos flag]
    by_cases high : 5 ≤ d
    · exact (flagged_type high upper bound).2
    · norm_num [policy,high,admissible]
  · rw [if_neg flag]
    unfold policy
    split_ifs <;> simp only [admissible] <;> first | trivial | omega
theorem graph_admissible {A Y W K S : Finset V} (ya : Y ⊆ A)
    (ky : K ⊆ Y) (sy : S ⊆ Y)
    (pos : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (v : V) (hv : v ∈ K) :
    admissible (vertexRule G A Y W K v) (into G v K) (vertexCharge G A W v)
      ((into G v S : ℤ) - (into G v (K ∩ S) : ℤ)) := by
  have rest := neighbor_split G K S v
  have full := neighbor_split G K Y v
  rw [inter_eq_left.mpr ky] at full
  have card := into_mono G v ya
  have other := into_mono G v (sdiff_subset_sdiff sy (Subset.rfl : K ⊆ K))
  have nn := pos v (ky hv)
  unfold vertexRule typeLabel
  unfold vertexCharge
  apply counts_admissible <;> omega
theorem actual_updated_cost {A Y W K S B : Finset V} (ya : Y ⊆ A)
    (ky : K ⊆ Y) (sy : S ⊆ Y) (sub : B ⊆ S)
    (pos : ∀ v ∈ Y, 4 ≤ into G v A + into G v W) :
    let n := fun v => (into G v (K ∩ S) : ℤ)
    let d := fun v => (into G v K : ℤ)
    let r := vertexRule G A Y W K
    let y := fun v => decide (v ∈ S)
    let b := fun v => decide (v ∈ B)
    let F := updated G K r B S
    isolatedCost G A F + 2*(arcs G F W : ℤ) +
      (∑ v ∈ K, ((if y v then d v - n v else 0) - correction (r v) (b v) (y v))) ≤
    isolatedCost G A S + 2*(arcs G S W : ℤ) +
      ∑ v ∈ K, upper (r v) (d v) (n v) (b v) (y v) := by
  have rule := updated_cost_bound G K S B (vertexRule G A Y W K) (vertexCharge G A W)
    sub (graph_admissible G ya ky sy pos)
  have charge : (fun v => 2 * vertexCharge G A W v + 1) =
      (fun v => 2*((into G v A : ℤ) + (into G v W : ℤ))-7) := by
    funext v
    unfold vertexCharge
    ring
  dsimp only at rule
  rw [charge,chargedCost_eq,chargedCost_eq] at rule
  exact rule
end ActualGraph
end DegreeSevenDeletion
end

-- SevenRealMesh
section
namespace DegreeSevenIntervals
open Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def secondMoment (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - (∫ u, f u ∂μ))^2 ∂μ
theorem bounded_observable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [Fintype α] (H : α → ℝ) (Z : Ω → α)
    (h : Measurable (fun ω => H (Z ω))) :
    Integrable (fun ω => H (Z ω)) μ := by
  classical
  refine (integrable_const (∑ i : α, ‖H i‖)).mono' h.aestronglyMeasurable ?_
  apply ae_of_all
  intro ω
  exact single_le_sum (f:=fun i => ‖H i‖) (fun i _ => norm_nonneg _) (mem_univ (Z ω))
theorem square_observable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [Fintype α] (H : α → ℝ) (Z : Ω → α)
    (h : Measurable (fun ω => H (Z ω))) :
    Integrable (fun ω => (H (Z ω) - ∫ u, H (Z u) ∂μ)^2) μ :=
  bounded_observable_integrable μ (fun i => (H i - ∫ u, H (Z u) ∂μ)^2) Z
    ((h.sub_const _).pow_const (2:ℕ))
theorem simultaneous_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (C S : ℕ → Ω → ℝ) (good : Ω → Prop)
    (τ L : ℝ) (hτ : 0 < τ) (enough : ((n:ℝ)+1)*(2*L) < τ^2)
    (chains : ∀ᵐ ω ∂μ, good ω)
    (intg : ∀ j, j ≤ n →
      Integrable (fun ω => (C j ω - ∫ u, C j u ∂μ)^2) μ ∧
      Integrable (fun ω => (S j ω - ∫ u, S j u ∂μ)^2) μ)
    (moments : ∀ j, j ≤ n → secondMoment μ (C j) ≤ L ∧ secondMoment μ (S j) ≤ L) :
    ∃ ω, good ω ∧ ∀ j, j ≤ n →
      |C j ω - ∫ u, C j u ∂μ| < τ ∧ |S j ω - ∫ u, S j u ∂μ| < τ := by
  let F := fun (j : ℕ) (ω : Ω) =>
    (C j ω - ∫ u, C j u ∂μ)^2 + (S j ω - ∫ u, S j u ∂μ)^2
  have ints : ∀ j ∈ range (n+1), Integrable (F j) μ := by
    intro j hj
    obtain ⟨a,b⟩ := intg j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact a.add b
  have low : (∫ ω, ∑ j ∈ range (n+1), F j ω ∂μ) < τ^2 := by
    rw [integral_finsetSum _ ints]
    calc
      _ ≤ ∑ _ ∈ range (n+1), 2*L := by
        apply sum_le_sum
        intro j hj
        have le := Nat.le_of_lt_succ (mem_range.mp hj)
        obtain ⟨a,b⟩ := intg j le
        obtain ⟨c,d⟩ := moments j le
        unfold F
        rw [integral_add a b,two_mul]
        exact add_le_add c d
      _ < _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
        exact enough
  have goodOne : ∃ ω, good ω ∧ (∑ j ∈ range (n+1), F j ω) < τ^2 := by
    by_contra! bad
    have ge : (fun _ : Ω => τ^2) ≤ᵐ[μ] (fun ω => ∑ j ∈ range (n+1), F j ω) :=
      chains.mono (fun ω hw => bad ω hw)
    have cap := integral_mono_ae (integrable_const (τ^2)) (integrable_finsetSum _ ints) ge
    rw [integral_const,probReal_univ,one_smul] at cap
    exact low.not_ge cap
  obtain ⟨ω,hg,hs⟩ := goodOne
  refine ⟨ω,hg,?_⟩
  intro j hj
  have small : F j ω < τ^2 := by
    apply lt_of_le_of_lt _ hs
    exact single_le_sum (f:=fun i => F i ω)
      (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr (by omega))
  unfold F at small
  constructor
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [small,sq_nonneg (S j ω - ∫ u, S j u ∂μ)]
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [small,sq_nonneg (C j ω - ∫ u, C j u ∂μ)]
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def realCost (A W : Finset V) (M : Ω → ℕ → Finset V)
    (j : ℕ) (ω : Ω) : ℝ := (cost G A W (M ω j) : ℝ)
noncomputable def realSize (M : Ω → ℕ → Finset V) (j : ℕ) (ω : Ω) : ℝ :=
  ((M ω j).card:ℝ)
structure RealMeshData (A Y W : Finset V) (n t : ℕ) (upper : ℕ → ℚ)
    (μ : Measure Ω) (M : Ω → ℕ → Finset V) (D : ℝ) : Prop where
  chains : ∀ᵐ ω ∂μ, M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1)
  meas : ∀ j, j ≤ n → Measurable (realCost G A W M j) ∧ Measurable (realSize M j)
  mean : ∀ j, j ≤ n → (∫ ω, realCost G A W M j ω ∂μ) ≤ (upper j:ℝ)+(t:ℝ)/40000000
  growth : ∀ j, j < n → (∫ ω, realSize M (j+1) ω ∂μ) ≤
    (∫ ω, realSize M j ω ∂μ) + (t:ℝ)/1000000000
  variance : ∀ j, j ≤ n → secondMoment μ (realCost G A W M j) ≤ D*t ∧
    secondMoment μ (realSize M j) ≤ D*t
theorem singleton_mesh {A Y W : Finset V} {n t : ℕ} {upper : ℕ → ℚ}
    (M : ℕ → Finset V) (ht : 0 < (t:ℚ))
    (chain : M 0 = ∅ ∧ M n = Y ∧ ∀ j, j < n → M j ⊆ M (j+1))
    (price : ∀ j, j ≤ n → cost G A W (M j) ≤ upper j+(t:ℚ)/20000000)
    (gaps : ∀ j, j < n → ((M (j+1)).card:ℚ) ≤ (M j).card + 3*t/1000000000) :
    Mesh G A Y W n (fun j => upper j+(t:ℚ)/20000000) ((t:ℚ)/20000000) := by
  refine ⟨{0},fun _ => M,fun j => cost G A W (M j),fun j => ((M j).card:ℚ),
    (t:ℚ)/1000000000,3*(t:ℚ)/1000000000,singleton_nonempty _,
    fun _ _ => chain,price,gaps,by positivity,by positivity,by linarith only [ht],?_⟩
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sum_const_zero,
    card_singleton,Nat.cast_one,one_mul]
  positivity
variable [Fintype V]
theorem real_mesh (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A Y W : Finset V} {n t : ℕ} {upper : ℕ → ℚ}
    {M : Ω → ℕ → Finset V} {D : ℝ} (data : RealMeshData G A Y W n t upper μ M D)
    (hD : 0 ≤ D) (large : 10^20*((n:ℝ)+1)*D < (t:ℝ)) :
    Mesh G A Y W n (fun j => upper j+(t:ℚ)/20000000) ((t:ℚ)/20000000) := by
  classical
  have ht : 0 < (t:ℝ) := lt_of_le_of_lt (by positivity) large
  have scale : ((n:ℝ)+1)*(2*(D*t)) < ((t:ℝ)/1000000000)^2 := by
    have h := mul_lt_mul_of_pos_right large ht
    linarith only [h,sq_pos_of_pos ht]
  have intg : ∀ j, j ≤ n →
      Integrable (fun ω => (realCost G A W M j ω - ∫ u, realCost G A W M j u ∂μ)^2) μ ∧
      Integrable (fun ω => (realSize M j ω - ∫ u, realSize M j u ∂μ)^2) μ := by
    intro j hj
    obtain ⟨c,s⟩ := data.meas j hj
    exact ⟨square_observable_integrable μ (fun S => (cost G A W S:ℝ)) (fun ω => M ω j) c,
      square_observable_integrable μ (fun S : Finset V => (S.card:ℝ)) (fun ω => M ω j) s⟩
  obtain ⟨ω,chain,close⟩ := simultaneous_sample μ n (realCost G A W M) (realSize M)
    (fun ω => M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1))
    ((t:ℝ)/1000000000) (D*t) (by positivity) scale data.chains intg data.variance
  apply singleton_mesh G (M ω) (by exact_mod_cast ht) chain
  · intro j hj
    have hi := (abs_lt.mp (close j hj).1).2
    have h : realCost G A W M j ω ≤ (upper j:ℝ)+(t:ℝ)/20000000 := by
      linarith only [hi,data.mean j hj,ht]
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact h
  · intro j hj
    have hi := (abs_lt.mp (close (j+1) hj).2).2
    have lo := (abs_lt.mp (close j hj.le).2).1
    have h : realSize M (j+1) ω ≤ realSize M j ω + 3*(t:ℝ)/1000000000 := by
      linarith only [hi,lo,data.growth j hj]
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact h
end DegreeSevenIntervals
end

-- SevenStarMean
section
namespace DegreeSevenDeletion
open Finset MeasureTheory DegreeSevenIntervals
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def starUpper (A Y W K B S : Finset V) (v : V) : ℝ :=
  (upper (vertexRule G A Y W K v) (into G v K) (into G v (K ∩ S))
    (decide (v ∈ B)) (decide (v ∈ S)) : ℤ)
noncomputable def starCorrection (A Y W K B S : Finset V) (v : V) : ℝ :=
  (correction (vertexRule G A Y W K v) (decide (v ∈ B)) (decide (v ∈ S)) : ℤ)
noncomputable def starSpecial (r : Rule) : ℝ :=
  match r with
  | .special => 1
  | _ => 0
noncomputable def starOffset (A Y W K : Finset V) (v : V) : ℝ :=
  2 * (vertexCharge G A W v : ℝ) + 1 - (into G v K : ℝ) +
    starSpecial (vertexRule G A Y W K v)
theorem starCorrection_eq (A Y W K B S : Finset V) (v : V) :
    starCorrection G A Y W K B S v = starSpecial (vertexRule G A Y W K v) *
      (treeBit S v - treeBit B v) := by
  unfold starCorrection
  cases vertexRule G A Y W K v <;> simp [correction,starSpecial,treeBit]
theorem starOffset_eq {K Y : Finset V} (A W : Finset V) (ky : K ⊆ Y)
    (v : V) {δ : ℝ} (flags : 0 < into G v (Y \ K) → δ = 0) :
    starOffset G A Y W K v * δ =
      treeWeight G A W Y v * δ + starSpecial (vertexRule G A Y W K v) * δ := by
  by_cases h : 0 < into G v (Y \ K)
  · simp [flags h]
  have eq := neighbor_split G K Y v
  rw [inter_eq_left.mpr ky,Nat.eq_zero_of_not_pos h,add_zero] at eq
  unfold starOffset vertexCharge treeWeight
  rw [eq]
  push_cast
  ring
variable [Fintype V]
omit [Fintype V] in
theorem treeDiff_directed (K S : Finset V) :
    (∑ v ∈ K, if decide (v ∈ S) then
      (into G v K : ℤ) - (into G v (K ∩ S) : ℤ) else 0 : ℤ) =
    (arcs G (K ∩ S) K : ℤ) - (arcs G (K ∩ S) (K ∩ S) : ℤ) := by
  simp only [decide_eq_true_eq,← sum_filter,filter_mem_eq_inter,
    sum_sub_distrib,arcs,Nat.cast_sum]
theorem treeDiff_directed_real (K S : Finset V) :
    (↑(∑ v ∈ K, if decide (v ∈ S) then
      (into G v K : ℤ) - (into G v (K ∩ S) : ℤ) else 0 : ℤ) : ℝ) =
    ∑ e ∈ starEdges G K, treeDiff S e := by
  rw [treeDiff_directed G K S]
  have eq : (∑ e ∈ starEdges G K, treeDiff S e) =
      ∑ e ∈ starEdges G K, treeDiff (K ∩ S) e := by
    refine sum_congr rfl (fun e he => ?_)
    obtain ⟨ha,hb⟩ := ((mem_starEdges G).mp he).1.1
    simp [treeDiff,treeDrop,treeBit,ha,hb]
  rw [eq,treeDiff_sum G (inter_subset_left : K ∩ S ⊆ K)]
  push_cast
  rfl
variable {Y K : Finset V}
theorem star_event (A W : Finset V) (f : V → V) {B S : Finset V}
    (ya : Y ⊆ A) (ky : K ⊆ Y) (pos : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (sub : S ⊆ Y) (bs : B ⊆ S) (same : ∀ v ∈ Y, v ∈ S ↔ f v ∈ S) :
    (cost G A W (updated G K (vertexRule G A Y W K) B S) : ℝ) ≤
      (∑ v ∈ Y, treeBit S v * treeWeight G A W Y v) +
      (∑ v ∈ K, (starUpper G A Y W K B S v + starCorrection G A Y W K B S v)) +
      (treeError G K Y f : ℝ) / 2 := by
  have h := actual_updated_cost G ya ky sub bs pos
  dsimp only at h
  rw [sum_sub_distrib] at h
  have h' : (cost G A W (updated G K (vertexRule G A Y W K) B S) : ℝ) +
      ((∑ e ∈ starEdges G K, treeDiff S e) -
        (∑ v ∈ K, starCorrection G A Y W K B S v)) ≤
      (cost G A W S : ℝ) + (∑ v ∈ K, starUpper G A Y W K B S v) := by
    rw [← treeDiff_directed_real G K S]
    unfold cost starCorrection starUpper
    have hr := Int.cast_le (R := ℝ) |>.mpr h
    push_cast at hr ⊢
    exact hr
  rw [tree_cost G A W sub] at h'
  rw [sum_add_distrib]
  linarith only [h',treeDiff_bound G ky f same]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (B S : Ω → Finset V) {p : ℝ}
omit [DecidableEq V] [Fintype V] in
theorem star_all_measurable (sub : ∀ x, S x ⊆ Y)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x}) (v : V) :
    MeasurableSet {x | v ∈ S x} := by
  by_cases h : v ∈ Y
  · exact meas v h
  · have eq : {x | v ∈ S x} = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => h (sub x hx))
    rw [eq]
    exact MeasurableSet.empty
omit [DecidableEq V] in
theorem star_fiber_measurable (sub : ∀ x, S x ⊆ Y)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x}) (T : Finset V) :
    MeasurableSet {x | S x = T} := by
  simp only [Finset.ext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun v => (star_all_measurable S sub meas v).iff (MeasurableSet.const _))
omit [DecidableEq V] in
theorem star_pair_integrable (sub : ∀ x, S x ⊆ Y) (bs : ∀ x, B x ⊆ S x)
    (measB : ∀ v ∈ Y, MeasurableSet {x | v ∈ B x})
    (measS : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x})
    (F : Finset V → Finset V → ℝ) : Integrable (fun x => F (B x) (S x)) μ := by
  classical
  refine bounded_observable_integrable μ (fun q : Finset V × Finset V => F q.1 q.2)
    (fun x => (B x,S x)) ?_
  intro U _
  have eq : (fun x => F (B x) (S x)) ⁻¹' U =
      ⋃ b : Finset V, ⋃ s : Finset V, {x | B x = b} ∩ {x | S x = s} ∩
        {_x : Ω | F b s ∈ U} := by
    ext x
    simp
  rw [eq]
  refine MeasurableSet.iUnion (fun b => MeasurableSet.iUnion (fun s => ?_))
  exact ((star_fiber_measurable B (fun x => (bs x).trans (sub x)) measB b).inter
    (star_fiber_measurable S sub measS s)).inter (MeasurableSet.const _)
omit [Fintype V] in
theorem star_weight_mean (A W : Finset V) (δ : V → ℝ) (ky : K ⊆ Y)
    (measS : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ S x} = p + (if v ∈ K then δ v else 0)) :
    Integrable (fun x => ∑ v ∈ Y, treeBit (S x) v * treeWeight G A W Y v) μ ∧
    (∫ x, ∑ v ∈ Y, treeBit (S x) v * treeWeight G A W Y v ∂μ) =
      p * (cost G A W Y : ℝ) + ∑ v ∈ K, treeWeight G A W Y v * δ v := by
  have hi : ∀ v ∈ Y, Integrable (fun x => treeBit (S x) v * treeWeight G A W Y v) μ :=
    fun v hv => (treeBit_mean μ S v (measS v hv)).1.mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← treeWeight_full G A W Y,mul_sum]
  have eq : (Y.filter fun v => v ∈ K) = K := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr ky]
  have conv : (∑ v ∈ K, treeWeight G A W Y v * δ v) =
      ∑ v ∈ Y, if v ∈ K then treeWeight G A W Y v * δ v else 0 := by
    rw [← sum_filter,eq]
  rw [conv,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [integral_mul_const,(treeBit_mean μ S v (measS v hv)).2,marg v hv]
  split <;> ring
omit [Fintype V] in
theorem star_correction_mean (A W : Finset V) (δ : V → ℝ) (ky : K ⊆ Y)
    (measB : ∀ v ∈ Y, MeasurableSet {x | v ∈ B x})
    (measS : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x})
    (base : ∀ v ∈ Y, μ.real {x | v ∈ B x} = p)
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ S x} = p + (if v ∈ K then δ v else 0))
    (v : V) (hv : v ∈ K) :
    (∫ x, starCorrection G A Y W K (B x) (S x) v ∂μ) =
      starSpecial (vertexRule G A Y W K v) * δ v := by
  obtain ⟨hb,vb⟩ := treeBit_mean μ B v (measB v (ky hv))
  obtain ⟨hs,vs⟩ := treeBit_mean μ S v (measS v (ky hv))
  simp only [starCorrection_eq]
  rw [integral_const_mul,integral_sub hs hb,vs,vb,marg v (ky hv),base v (ky hv),if_pos hv]
  ring
theorem star_core_mean (A W : Finset V) (δ : V → ℝ) (ky : K ⊆ Y)
    (sub : ∀ x, S x ⊆ Y) (bs : ∀ x, B x ⊆ S x)
    (measB : ∀ v ∈ Y, MeasurableSet {x | v ∈ B x})
    (measS : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x})
    (base : ∀ v ∈ Y, μ.real {x | v ∈ B x} = p)
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ S x} = p + (if v ∈ K then δ v else 0)) :
    Integrable (fun x => ∑ v ∈ K, (starUpper G A Y W K (B x) (S x) v +
      starCorrection G A Y W K (B x) (S x) v)) μ ∧
    (∫ x, ∑ v ∈ K, (starUpper G A Y W K (B x) (S x) v +
      starCorrection G A Y W K (B x) (S x) v) ∂μ) =
      ∑ v ∈ K, ((∫ x, starUpper G A Y W K (B x) (S x) v ∂μ) +
        starSpecial (vertexRule G A Y W K v) * δ v) := by
  have hu (v : V) := star_pair_integrable μ B S sub bs measB measS
    (fun b s => starUpper G A Y W K b s v)
  have hc (v : V) := star_pair_integrable μ B S sub bs measB measS
    (fun b s => starCorrection G A Y W K b s v)
  have hi : ∀ v ∈ K, Integrable (fun x => starUpper G A Y W K (B x) (S x) v +
      starCorrection G A Y W K (B x) (S x) v) μ := fun v _ => (hu v).add (hc v)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl (fun v hv => ?_)
  rw [integral_add (hu v) (hc v),
    star_correction_mean G μ B S A W δ ky measB measS base marg v hv]
theorem star_mean (A W : Finset V) (f : V → V) (δ : V → ℝ)
    (ya : Y ⊆ A) (ky : K ⊆ Y) (pos : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    {H : ℕ} (Hpos : 0 < H) (err : H * treeError G K Y f ≤ 2 * Y.card)
    (sub : ∀ x, S x ⊆ Y) (bs : ∀ x, B x ⊆ S x)
    (same : ∀ x, ∀ v ∈ Y, v ∈ S x ↔ f v ∈ S x)
    (measB : ∀ v ∈ Y, MeasurableSet {x | v ∈ B x})
    (measS : ∀ v ∈ Y, MeasurableSet {x | v ∈ S x})
    (base : ∀ v ∈ Y, μ.real {x | v ∈ B x} = p)
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ S x} = p + (if v ∈ K then δ v else 0))
    (flags : ∀ v ∈ K, 0 < into G v (Y \ K) → δ v = 0) :
    (∫ x, (cost G A W (updated G K (vertexRule G A Y W K) (B x) (S x)) : ℝ) ∂μ) ≤
      p * (cost G A W Y : ℝ) +
        (∑ v ∈ K, ((∫ x, starUpper G A Y W K (B x) (S x) v ∂μ) +
          starOffset G A Y W K v * δ v)) + (Y.card : ℝ) / H := by
  obtain ⟨hy,vy⟩ := star_weight_mean G μ S A W δ ky measS marg
  obtain ⟨hk,vk⟩ := star_core_mean G μ B S A W δ ky sub bs measB measS base marg
  have hcost := star_pair_integrable μ B S sub bs measB measS
    (fun b s => (cost G A W (updated G K (vertexRule G A Y W K) b s) : ℝ))
  have hsum : Integrable (fun x =>
      (∑ v ∈ Y, treeBit (S x) v * treeWeight G A W Y v) +
      (∑ v ∈ K, (starUpper G A Y W K (B x) (S x) v +
        starCorrection G A Y W K (B x) (S x) v))) μ := hy.add hk
  have diff : (∫ x, (cost G A W (updated G K (vertexRule G A Y W K) (B x) (S x)) : ℝ) ∂μ) ≤
      ∫ x, (∑ v ∈ Y, treeBit (S x) v * treeWeight G A W Y v) +
        (∑ v ∈ K, (starUpper G A Y W K (B x) (S x) v +
          starCorrection G A Y W K (B x) (S x) v)) + (treeError G K Y f : ℝ) / 2 ∂μ :=
    integral_mono hcost (hsum.add (integrable_const _))
      (fun x => star_event G A W f ya ky pos (sub x) (bs x) (same x))
  have univ : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [integral_add hsum (integrable_const _),integral_add hy hk,vy,vk,integral_const,
      univ,one_smul,add_assoc _ (∑ v ∈ K, treeWeight G A W Y v * δ v),← sum_add_distrib] at diff
  refine diff.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · apply sum_le_sum
    intro v hv
    rw [starOffset_eq G A W ky v (flags v hv)]
    exact le_of_eq (by ring)
  · have hp : (0 : ℝ) < H := by exact_mod_cast Hpos
    have he : (H : ℝ) * treeError G K Y f ≤ 2 * Y.card := by exact_mod_cast err
    rw [le_div_iff₀ hp]
    linarith only [he]
end DegreeSevenDeletion
end

-- SevenStarShift
section
namespace DegreeSevenDeletion
open Finset DegreeSevenIntervals DegreeSevenCertificate
theorem coefficient_flag (d : ℤ) : coefficient d (-1) = 0 := by
  norm_num [coefficient]
theorem coefficient_kind (i : Kind) (hi : i ∈ kinds) :
    coefficient i.degree (if i.flag then -1 else (i.level : ℤ)) =
      (i.amplitude : ℚ)/1000 := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Kind.amplitude,coefficient]
theorem witness_taper (w : Witness) :
    taper w.quantile = (ramp w.p : ℚ)/160 := by
  unfold taper Witness.quantile ramp
  by_cases low : w.p < 200
  · have h : (w.p:ℚ) < 200 := by exact_mod_cast low
    rw [Nat.sub_eq_zero_of_le low.le,mul_zero,min_eq_left (Nat.zero_le _),
      min_eq_right (Nat.zero_le _),Nat.cast_zero,zero_div]
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  by_cases high : 680 < w.p
  · have h : (680 : ℚ) < w.p := by exact_mod_cast high
    rw [Nat.sub_eq_zero_of_le high.le,min_eq_right (Nat.zero_le _),
      min_eq_right (Nat.zero_le _),Nat.cast_zero,zero_div]
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  have b : 200 ≤ w.p := Nat.le_of_not_lt low
  have e : w.p ≤ 680 := Nat.le_of_not_lt high
  have h1 : (200:ℚ) ≤ w.p := by exact_mod_cast b
  have h2 : (w.p:ℚ) ≤ 680 := by exact_mod_cast e
  rw [max_eq_right (le_min (by norm_num) (le_min (by linarith) (by linarith)))]
  rw [Nat.cast_min,Nat.cast_min,Nat.cast_mul,Nat.cast_sub b,Nat.cast_sub e]
  push_cast
  rw [← min_div_div_right (by norm_num : (0:ℚ) ≤ 160),
    ← min_div_div_right (by norm_num : (0:ℚ) ≤ 160)]
  norm_num
  congr 2 <;> ring
theorem witness_offset (i : Kind) (hi : i ∈ kinds) (w : Witness) :
    cutoff i.degree (if i.flag then -1 else (i.level : ℤ)) w.quantile - w.quantile =
      (i.offset w : ℚ) / 100000000 := by
  unfold cutoff Kind.offset
  rw [coefficient_kind i hi,witness_taper]
  push_cast
  ring
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem typeLabel_flag (A Y W K : Finset V) (v : V) (flag : 0 < into G v (Y \ K)) :
    typeLabel G A Y W K v = -1 := by
  exact if_pos (show 0 < (into G v (Y \ K):ℤ) by exact_mod_cast flag)
theorem vertexKind_degree (A Y W K : Finset V) (v : V) :
    (vertexKind G A Y W K v).degree = into G v K := by
  unfold vertexKind
  dsimp only
  split <;> rfl
theorem vertexKind_label (A Y W K : Finset V) (v : V)
    (pos : 4 ≤ into G v A + into G v W) :
    typeLabel G A Y W K v = if (vertexKind G A Y W K v).flag then -1 else
      ((vertexKind G A Y W K v).level : ℤ) := by
  unfold vertexKind typeLabel vertexCharge
  dsimp only
  split_ifs <;> simp_all
theorem shift_core {d h : ℤ} (hd : 2 ≤ d) (nn : 0 ≤ h) (p : ℚ) :
    let l := min h (d/2)
    let δ := (cutoff d l p : ℝ) - (p : ℝ)
    (2*(h:ℝ)+1-d+starSpecial (policy d l))*δ =
      (2*(l:ℝ)+1-d)*(if 2 < d then δ else 0) := by
  dsimp only
  rcases hd.eq_or_lt with eq|gt
  · subst d
    by_cases h0 : h = 0
    · subst h
      norm_num [policy,starSpecial]
    have one : min h (2/2) = (1:ℤ) := by omega
    rw [one]
    norm_num [cutoff,coefficient]
  have notspecial : starSpecial (policy d (min h (d/2))) = 0 := by
    unfold policy
    split_ifs <;> first | rfl | omega
  rw [if_pos gt,notspecial,add_zero]
  have he := congrArg (fun q : ℚ => (q : ℝ))
    (shift_capped (h:=h) (show 3 ≤ d by omega) p)
  push_cast at he ⊢
  exact he
theorem starOffset_cutoff (A Y W K : Finset V) (v : V) (p : ℚ)
    (deg : 2 ≤ into G v K) (pos : 4 ≤ into G v A + into G v W) :
    let d := into G v K
    let l := typeLabel G A Y W K v
    let δ := (cutoff d l p : ℝ) - (p : ℝ)
    starOffset G A Y W K v * δ =
      (2*(l:ℝ)+1-d)*(if 2 < d then δ else 0) := by
  dsimp only
  by_cases flag : 0 < into G v (Y \ K)
  · rw [typeLabel_flag G A Y W K v flag]
    simp [cutoff,coefficient_flag]
  have nn : 0 ≤ vertexCharge G A W v := by unfold vertexCharge; omega
  have z : ¬ 0 < (into G v (Y \ K) : ℤ) := by omega
  have h := shift_core (d := (into G v K:ℤ)) (by exact_mod_cast deg) nn p
  unfold starOffset vertexRule typeLabel
  simp only [if_neg z]
  have cmp : (2:ℤ) < into G v K ↔ 2 < into G v K := by omega
  simpa only [Int.cast_natCast,cmp] using h
theorem shift_kind (i : Kind) (hi : i ∈ kinds) (w : Witness) (hd : 2 ≤ i.degree) :
    let l := if i.flag then (-1:ℤ) else (i.level:ℤ)
    let δ := (cutoff i.degree l w.quantile : ℝ) - (w.quantile : ℝ)
    (2*(l:ℝ)+1-i.degree)*(if 2 < i.degree then δ else 0) =
      (i.degree : ℝ) * (i.shiftTerm w : ℝ) := by
  have cast : (i.degree:ℝ) ≠ 0 := by exact_mod_cast (show i.degree ≠ 0 by omega)
  have δ := congrArg (fun q : ℚ => (q : ℝ)) (witness_offset i hi w)
  push_cast at δ
  dsimp only
  rw [δ]
  unfold Kind.shiftTerm Kind.d Kind.shift
  by_cases flag : i.flag = true
  · simp [Kind.offset,Kind.amplitude,flag]
  by_cases gt : 2 < i.degree
  · simp only [if_pos gt,if_neg flag]
    push_cast
    rw [← mul_div_assoc (i.degree:ℝ),mul_comm (i.degree:ℝ),mul_div_cancel_right₀ _ cast]
  · simp [gt]
theorem starOffset_witness (A Y W K : Finset V) (v : V) (w : Witness)
    (listed : vertexKind G A Y W K v ∈ kinds)
    (deg : 2 ≤ into G v K) (pos : 4 ≤ into G v A + into G v W) :
    starOffset G A Y W K v *
      ((cutoff (into G v K) (typeLabel G A Y W K v) w.quantile : ℝ) - (w.quantile : ℝ)) =
      (into G v K : ℝ) * ((vertexKind G A Y W K v).shiftTerm w : ℝ) := by
  have dg := vertexKind_degree G A Y W K v
  have eq := shift_kind _ listed w (by rwa [dg])
  dsimp only at eq
  rw [dg,← vertexKind_label G A Y W K v pos] at eq
  exact (starOffset_cutoff G A Y W K v w.quantile deg pos).trans eq
end DegreeSevenDeletion
end

-- SevenPolar
section
open Real MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DegreeSevenPolar
def turn (a : ℝ) (p : ℝ × ℝ) : ℝ := cos a * p.1 + sin a * p.2
def event (a z : ℝ) := {p : ℝ × ℝ | z < p.1 ∧ turn a p ≤ z}
lemma event_measurable (a z : ℝ) : MeasurableSet (event a z) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le (show Measurable (turn a) by unfold turn; fun_prop) measurable_const)
lemma aperture {r t a z : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-π) π)
    (ha : 0 ≤ a) (h : polarCoord.symm (r,t) ∈ event a z) :
    |z| ≤ r ∧ t ∈ Icc (-arccos (z/r)) (a-arccos (z/r)) := by
  rw [polarCoord_symm_apply] at h
  change z < r*cos t ∧ cos a * (r*cos t) + sin a * (r*sin t) ≤ z at h
  have h1 : z/r < cos t := (div_lt_iff₀ hr).mpr (by linarith only [h.1])
  have h2 : cos (t-a) ≤ z/r := by
    apply (le_div_iff₀ hr).mpr
    rw [cos_sub]
    linarith only [h.2]
  have lo := (neg_one_le_cos _).trans h2
  have hi := h1.trans_le (cos_le_one _)
  have atp : |t| ≤ π := (abs_lt.mpr ht).le
  have near := arccos_lt_arccos lo h1 (cos_le_one _)
  rw [← cos_abs t, arccos_cos (abs_nonneg _) atp] at near
  have backwards : t-a ≤ -arccos (z/r) := by
    by_contra! bad
    have lt : |t-a| < arccos (z/r) :=
      abs_lt.mpr ⟨bad,by linarith only [ha,(abs_lt.mp near).2]⟩
    have hh := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) lt
    rw [cos_abs,cos_arccos lo hi.le] at hh
    exact h2.not_gt hh
  exact ⟨abs_le.mpr ⟨by linarith only [(le_div_iff₀ hr).mp lo],
    by linarith only [(div_lt_iff₀ hr).mp hi]⟩,(abs_lt.mp near).1.le, by linarith only [backwards]⟩
def radial (r : ℝ) : ℝ := r * rexp (-r^2 / 2)
theorem radial_mass (z : ℝ) :
    ∫⁻ r in Ici |z|, ENNReal.ofReal (radial r) = ENNReal.ofReal (rexp (-z^2/2)) := by
  let f : ℝ → ℝ := fun r => -rexp (-r^2/2)
  have der : ∀ x ∈ Ici |z|, HasDerivAt f (radial x) x := by
    intro x _
    have h := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).neg
    unfold f radial
    convert h using 1 <;> first | rfl | (norm_num; ring)
  have pos : ∀ x ∈ Ioi |z|, 0 ≤ radial x := by
    intro x hx
    exact mul_nonneg ((abs_nonneg z).trans (le_of_lt hx)) (exp_pos _).le
  have ve : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    have t := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).neg
    simpa only [Function.comp_def,neg_div,neg_zero,f] using t
  have int := integral_Ioi_of_hasDerivAt_of_nonneg' der pos ve
  have good := integrableOn_Ioi_deriv_of_nonneg' der pos ve
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal good
    (ae_restrict_of_forall_mem measurableSet_Ioi pos), int]
  simp only [f,sq_abs,zero_sub,neg_neg]
theorem polar_pdf (r t : ℝ) :
    gaussianPDF 0 1 (r * cos t) * gaussianPDF 0 1 (r * sin t) =
    ENNReal.ofReal ((2 * π)⁻¹ * rexp (-r^2/2)) := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e : -(r * cos t)^2 / 2 + -(r * sin t)^2 / 2 = -r^2 / 2 := by
    linarith only [congrArg (fun x : ℝ => r^2 * x) (sin_sq_add_cos_sq t)]
  rw [e]
def pdf (p : ℝ × ℝ) := gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
def integrand (a z : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p.1 * (event a z).indicator pdf (polarCoord.symm p)
lemma integrand_measurable (a z : ℝ) : Measurable (integrand a z) := by
  have m : Measurable pdf :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  exact measurable_fst.ennreal_ofReal.mul
    ((m.indicator (event_measurable a z)).comp continuous_polarCoord_symm.measurable)
lemma angular_integral {r a : ℝ} (z : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    (∫⁻ t in Ioo (-π) π, integrand a z (r,t)) ≤
      (Ici |z|).indicator (fun x => ENNReal.ofReal (radial x)) r *
        ENNReal.ofReal ((2*π)⁻¹ * a) := by
  let J := Icc (-arccos (z/r)) (a - arccos (z/r))
  let c := (Ici |z|).indicator (fun x => ENNReal.ofReal (radial x)) r *
        ENNReal.ofReal (2*π)⁻¹
  have upper : ∀ t ∈ Ioo (-π) π, integrand a z (r,t) ≤ J.indicator (fun _ => c) t := by
    intro t ht
    unfold integrand
    by_cases h : polarCoord.symm (r,t) ∈ event a z
    · obtain ⟨hz,hj⟩ := aperture hr ht ha h
      rw [indicator_of_mem h, indicator_of_mem hj]
      unfold c
      rw [indicator_of_mem (show r ∈ Ici |z| from hz),polarCoord_symm_apply]
      simp only [pdf,polar_pdf,radial,ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_mul (show 0 ≤ (2*π)⁻¹ by positivity)]
      exact le_of_eq (by ac_rfl)
    · rw [indicator_of_notMem h,mul_zero]
      exact bot_le
  calc
    _ ≤ ∫⁻ t in Ioo (-π) π, J.indicator (fun _ => c) t :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo upper)
    _ ≤ ∫⁻ t, J.indicator (fun _ => c) t :=
      setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        show a - arccos (z/r) - -arccos (z/r) = a by ring,
        ENNReal.ofReal_mul (show 0 ≤ (2*π)⁻¹ by positivity)]
      exact mul_assoc _ _ _
abbrev normal := gaussianReal 0 1
theorem wedge {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    (normal.prod normal) (event a z) ≤
    ENNReal.ofReal (rexp (-z^2/2) * ((2*π)⁻¹ * a)) := by
  have prob : normal.prod normal = volume.withDensity pdf := by
    unfold normal pdf
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0),
      prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
      Measure.volume_eq_prod]
  rw [prob, withDensity_apply _ (event_measurable a z),
    ← lintegral_indicator (event_measurable a z),
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  change (∫⁻ p, integrand a z p ∂(volume.restrict (Ioi 0)).prod
    (volume.restrict (Ioo (-π) π))) ≤ _
  rw [lintegral_prod _ (integrand_measurable a z).aemeasurable]
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun r hr => angular_integral z hr ha))).trans ?_
  apply (setLIntegral_le_lintegral (Ioi 0) _).trans
  have m : Measurable (fun r => ENNReal.ofReal (radial r)) := by unfold radial; fun_prop
  rw [lintegral_mul_const _ (m.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, radial_mass,
    ENNReal.ofReal_mul (exp_pos _).le]
end DegreeSevenPolar
end
end

-- SevenGaussianPair
section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
variable {ι : Type} [Fintype ι]
abbrev law (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => normal)
def label (u : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, u i * x i
lemma meas_label (u : ι → ℝ) : Measurable (label u) := by
  unfold label
  exact Finset.measurable_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))
open Complex in
theorem fourier (u : ι → ℝ) :
    (∫ x, exp ((label u x : ℂ) * I) ∂law ι) =
      exp (-((∑ i, (u i)^2 : ℝ) : ℂ)/2) := by
  unfold label law normal
  simp_rw [ofReal_sum, Finset.sum_mul, exp_sum, ofReal_mul,
    integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (f := fun i x => exp ((u i : ℂ) * (x : ℂ) * I)),
    ← charFun_apply_real, charFun_gaussianReal, ← exp_sum]
  simp [ofReal_pow, Finset.sum_div,neg_div]
open Complex in
theorem fourier_two (s t : ℝ) :
    (∫ p, exp (((s*p.1+t*p.2 : ℝ) : ℂ) * I) ∂normal.prod normal) =
      exp (-((s^2+t^2 : ℝ) : ℂ)/2) := by
  simp only [ofReal_add,ofReal_mul,add_mul,exp_add]
  rw [integral_prod_mul (fun x : ℝ => exp ((s:ℂ)*x*I)) (fun y : ℝ => exp ((t:ℂ)*y*I)),
    ← charFun_apply_real,← charFun_apply_real]
  unfold normal
  rw [charFun_gaussianReal,charFun_gaussianReal,← exp_add]
  simp only [ofReal_zero,NNReal.coe_one,ofReal_one,ofReal_pow]
  congr 1
  ring
def two (u v : ι → ℝ) (x : ι → ℝ) : ℝ × ℝ := (label u x,label v x)
def rotated (a : ℝ) (p : ℝ × ℝ) := (p.1, turn a p)
lemma meas_two (u v : ι → ℝ) : Measurable (two u v) :=
  (meas_label u).prodMk (meas_label v)
lemma meas_rotated (a : ℝ) : Measurable (rotated a) := by
  unfold rotated turn
  fun_prop
lemma expansion (L : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    L (x,y) = L (1,0)*x + L (0,1)*y := by
  have h : (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring
lemma sum_square {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    {a : ℝ} (h : ∑ i, u i * v i = Real.cos a) (s t : ℝ) :
    ∑ i, (s*u i + t*v i)^2 = (s + t*Real.cos a)^2 + (t*Real.sin a)^2 := by
  calc
    _ = ∑ i, (s^2 * (u i)^2 + (2*s*t)*(u i*v i) + t^2 * (v i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum,hu,hv,h]
      linarith only [congrArg (fun x : ℝ => t^2*x) (Real.sin_sq_add_cos_sq a)]
theorem pair_law {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    {a : ℝ} (h : ∑ i, u i * v i = Real.cos a) :
    (law ι).map (two u v) = (normal.prod normal).map (rotated a) := by
  apply Measure.ext_of_charFunDual
  funext L
  let s := L (1,0)
  let t := L (0,1)
  have e1 : ∀ x, L (two u v x) = label (fun i => s*u i+t*v i) x := by
    intro x
    unfold two label
    rw [expansion,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold s t
    ring
  have e2 : ∀ p, L (rotated a p) = (s+t*Real.cos a)*p.1 + (t*Real.sin a)*p.2 := by
    intro p
    unfold rotated turn
    rw [expansion]
    unfold s t
    ring
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (meas_two u v).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (meas_rotated a).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [e1,e2]
  rw [fourier,fourier_two,sum_square hu hv h]
end DegreeSevenPolar
end
end

-- SevenAffinity
section
namespace DegreeSevenAffinity
open Finset
variable {ι α : Type*}
noncomputable def affinity (S : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ a ∈ S, Real.sqrt (p a) * Real.sqrt (q a)
def mixture (I : Finset ι) (μ : ι → α → ℝ) (b : ι → ℝ) (a : α) : ℝ :=
  ∑ i ∈ I, b i * μ i a
noncomputable def variation (S : Finset α) (p q : α → ℝ) : ℝ :=
  (∑ a ∈ S, |p a - q a|) / 2
theorem affinity_comm (S : Finset α) (p q : α → ℝ) :
    affinity S p q = affinity S q p := by
  unfold affinity
  exact sum_congr rfl (fun _ _ => mul_comm _ _)
theorem mixture_nonnegative {I : Finset ι} {μ : ι → α → ℝ} {b : ι → ℝ} {a : α}
    (hμ : ∀ i ∈ I, 0 ≤ μ i a) (hb : ∀ i ∈ I, 0 ≤ b i) :
    0 ≤ mixture I μ b a :=
  sum_nonneg (fun i hi => mul_nonneg (hb i hi) (hμ i hi))
theorem mixture_mass {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    (hμ : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1) (b : ι → ℝ) :
    ∑ a ∈ S, mixture I μ b a = ∑ i ∈ I, b i := by
  unfold mixture
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, hμ i hi, mul_one]
theorem endpoint_bound {I : Finset ι} {μ : ι → α → ℝ} {b c : ι → ℝ} {a : α}
    (hμ : ∀ i ∈ I, 0 ≤ μ i a)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    (∑ i ∈ I, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a) ≤
      Real.sqrt (mixture I μ b a) * Real.sqrt (mixture I μ c a) := by
  rw [← Real.sqrt_mul (mixture_nonnegative hμ hb)]
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (hb i hi) (hμ i hi))
    (fun i hi => mul_nonneg (hc i hi) (hμ i hi))
  intro i hi
  rw [mul_pow, mul_pow, Real.sq_sqrt (hb i hi), Real.sq_sqrt (hc i hi)]
  exact le_of_eq (by ring)
theorem affinity_mixture {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    {b c : ι → ℝ} (hμ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ μ i a)
    (mass : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    affinity I b c ≤ affinity S (mixture I μ b) (mixture I μ c) := by
  calc
    affinity I b c = ∑ i ∈ I, ∑ a ∈ S, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum, mass i hi, mul_one]
    _ = ∑ a ∈ S, ∑ i ∈ I, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a := sum_comm
    _ ≤ affinity S (mixture I μ b) (mixture I μ c) := by
      apply sum_le_sum
      exact fun a ha => endpoint_bound (fun i hi => hμ i hi a ha) hb hc
theorem root_difference_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
  rcases le_total y x with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg y)
    nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg x)
    nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]
theorem root_distance {S : Finset α} {p q : α → ℝ}
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a) :
    (∑ a ∈ S, (Real.sqrt (p a) - Real.sqrt (q a))^2) ≤ 2 * variation S p q := by
  have h : 2 * variation S p q = ∑ a ∈ S, |p a - q a| := by unfold variation; ring
  rw [h]
  exact sum_le_sum fun a ha => root_difference_sq (hp a ha) (hq a ha)
theorem affinity_perturb_one {S : Finset α} {p q r : α → ℝ}
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hr : ∀ a ∈ S, 0 ≤ r a) (mass : ∑ a ∈ S, r a = 1) :
    |affinity S p r - affinity S q r| ≤ Real.sqrt (2 * variation S p q) := by
  have eq : affinity S p r - affinity S q r =
      ∑ a ∈ S, (Real.sqrt (p a) - Real.sqrt (q a)) * Real.sqrt (r a) := by
    unfold affinity
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  have unit : ∑ a ∈ S, (Real.sqrt (r a))^2 = 1 := by
    rw [← mass]
    exact sum_congr rfl (fun a ha => Real.sq_sqrt (hr a ha))
  have cs := sum_mul_sq_le_sq_mul_sq S
    (fun a => Real.sqrt (p a) - Real.sqrt (q a)) (fun a => Real.sqrt (r a))
  rw [unit, mul_one] at cs
  rw [eq]
  exact Real.abs_le_sqrt (cs.trans (root_distance hp hq))
noncomputable def window (p : ℕ → α → ℝ) (L : ℕ) (a : α) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ range L, p i a
theorem window_shift {S : Finset α} (p : ℕ → α → ℝ) (L : ℕ)
    (nonneg : ∀ i, ∀ a ∈ S, 0 ≤ p i a) (mass : ∀ i, ∑ a ∈ S, p i a = 1) :
    variation S (window p L) (window (fun i => p (i+1)) L) ≤ (L : ℝ)⁻¹ := by
  have hi : 0 ≤ (L : ℝ)⁻¹ := by positivity
  have bound (a : α) (ha : a ∈ S) :
      |window p L a - window (fun i => p (i+1)) L a| ≤
        (L : ℝ)⁻¹ * (p 0 a + p L a) := by
    unfold window
    rw [← mul_sub, ← sum_sub_distrib, sum_range_sub' (fun j => p j a) L,
      abs_mul, abs_of_nonneg hi]
    apply mul_le_mul_of_nonneg_left _ hi
    have h := abs_sub (p 0 a) (p L a)
    rwa [abs_of_nonneg (nonneg 0 a ha), abs_of_nonneg (nonneg L a ha)] at h
  have total := sum_le_sum bound
  rw [← mul_sum, sum_add_distrib, mass 0, mass L] at total
  unfold variation
  linarith only [total]
theorem variation_comm (S : Finset α) (p q : α → ℝ) :
    variation S p q = variation S q p := by
  unfold variation
  congr 1
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)
section StarModel
variable [DecidableEq ι]
noncomputable def centerWeight (I : Finset ι) (_ : ι) : ℝ := 1 / (I.card : ℝ)
noncomputable def spokeWeight (I : Finset ι) (i : ι) (j : ℝ) (a : ι) : ℝ :=
  if a = i then (j-1)/j else 1/(j*((I.card : ℝ)-1))
omit [DecidableEq ι] in
theorem center_mass (I : Finset ι) (h : 2 ≤ I.card) :
    ∑ a ∈ I, centerWeight I a = 1 := by
  have hd : (0:ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  unfold centerWeight
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd.ne']
theorem star_sum {I : Finset ι} {i : ι} (hi : i ∈ I)
    (f : ι → ℝ) (c : ℝ) (hc : ∀ a ∈ I, a ≠ i → f a = c) :
    ∑ a ∈ I, f a = f i + ((I.card : ℝ)-1)*c := by
  have h : 1 ≤ I.card := card_pos.mpr ⟨i,hi⟩
  have eq : ∑ a ∈ I.erase i, f a = ∑ _a ∈ I.erase i, c := by
    apply sum_congr rfl
    exact fun a ha => hc a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  rw [← add_sum_erase I f hi, eq, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    Nat.cast_sub h, Nat.cast_one]
theorem spoke_mass {I : Finset ι} {i : ι} {j : ℝ} (hi : i ∈ I)
    (h : 2 ≤ I.card) (hj : 1 < j) :
    ∑ a ∈ I, spokeWeight I i j a = 1 := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd' := sub_pos.mpr hd
  have hj' : 0 < j := by linarith
  rw [star_sum hi _ (1/(j*((I.card : ℝ)-1))) (by intro a _ neq; simp [spokeWeight,neq])]
  simp only [spokeWeight, if_true]
  field_simp
  ring
theorem spoke_nonneg {I : Finset ι} (i : ι) (j : ℝ) (a : ι)
    (h : 2 ≤ I.card) (hj : 1 < j) : 0 ≤ spokeWeight I i j a := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd' := sub_pos.mpr hd
  have hj' : 0 < j := by linarith
  have hj1 := sub_pos.mpr hj
  unfold spokeWeight
  split <;> positivity
theorem star_center_affinity {I : Finset ι} {i : ι} {j : ℝ} (hi : i ∈ I)
    (h : 2 ≤ I.card) (hj : 1 < j) :
    affinity I (centerWeight I) (spokeWeight I i j) =
      (Real.sqrt ((I.card : ℝ)-1) + Real.sqrt (j-1)) / Real.sqrt ((I.card : ℝ)*j) := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd0 : 0 < (I.card : ℝ) := by linarith
  have hj0 : 0 < j := by linarith
  have hd' := sub_pos.mpr hd
  have hj' := sub_pos.mpr hj
  unfold affinity
  rw [star_sum hi _ (Real.sqrt (1/(I.card : ℝ)) * Real.sqrt (1/(j*((I.card : ℝ)-1))))
    (by intro a _ neq; simp [spokeWeight,centerWeight,neq])]
  simp only [centerWeight, spokeWeight, if_true, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_div hj'.le, Real.sqrt_one,Real.sqrt_mul hd0.le,Real.sqrt_mul hj0.le]
  have h1 := Real.sqrt_pos.mpr hd'
  have h2 := Real.sqrt_pos.mpr hd0
  have h3 := Real.sqrt_pos.mpr hj0
  field_simp
  nlinarith only [Real.sq_sqrt hd'.le]
theorem star_two_sum {I : Finset ι} {i k : ι} (hi : i ∈ I)
    (hk : k ∈ I) (neq : i ≠ k) (f : ι → ℝ) (c : ℝ)
    (hc : ∀ a ∈ I, a ≠ i → a ≠ k → f a = c) :
    ∑ a ∈ I, f a = f i + (f k + ((I.card : ℝ)-2)*c) := by
  have hk' : k ∈ I.erase i := mem_erase.mpr ⟨neq.symm,hk⟩
  have h : 1 ≤ I.card := card_pos.mpr ⟨i,hi⟩
  rw [← add_sum_erase I f hi, star_sum hk' f c (by
    intro a ha
    exact hc a (mem_erase.mp ha).2 (mem_erase.mp ha).1),
    card_erase_of_mem hi, Nat.cast_sub h, Nat.cast_one]
  ring
theorem star_spoke_affinity {I : Finset ι} {i k : ι} {j l : ℝ}
    (hi : i ∈ I) (hk : k ∈ I) (neq : i ≠ k)
    (h : 2 ≤ I.card) (hj : 1 < j) (hl : 1 < l) :
    affinity I (spokeWeight I i j) (spokeWeight I k l) =
      (((I.card : ℝ)-2) / ((I.card : ℝ)-1) +
        (Real.sqrt (j-1) + Real.sqrt (l-1)) / Real.sqrt ((I.card : ℝ)-1)) /
          Real.sqrt (j*l) := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hj0 : 0 < j := by linarith
  have hl0 : 0 < l := by linarith
  have hd' := sub_pos.mpr hd
  have hj' := sub_pos.mpr hj
  have hl' := sub_pos.mpr hl
  unfold affinity
  rw [star_two_sum hi hk neq _
    (Real.sqrt (1/(j*((I.card : ℝ)-1))) * Real.sqrt (1/(l*((I.card : ℝ)-1))))
    (by intro a _ ai ak; simp [spokeWeight,ai,ak])]
  simp only [spokeWeight, if_true, neq, neq.symm, if_false, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_div hj'.le,Real.sqrt_div hl'.le,Real.sqrt_one,Real.sqrt_mul hl0.le,
    Real.sqrt_mul hj0.le]
  have h1 := Real.sqrt_pos.mpr hd'
  have h2 := Real.sqrt_pos.mpr hl0
  have h3 := Real.sqrt_pos.mpr hj0
  rw [show ((I.card : ℝ)-2)/((I.card : ℝ)-1) =
      ((I.card : ℝ)-2)/(Real.sqrt ((I.card : ℝ)-1))^2 by rw [Real.sq_sqrt hd'.le]]
  field_simp
  ring
end StarModel
end DegreeSevenAffinity
end

-- SevenAngle
section
namespace DegreeSevenAngle
open DegreeSevenFirst
def weight (i j : ℕ) : ℚ := K * (1 - 1/(i:ℚ) - 1/(j:ℚ))
def quarter (x : ℚ) := x/4 - (x/4)^3/6
def c (x : ℚ) := 2*(1-2*(quarter x)^2)^2-1
def CheckPair (i j : ℕ) : Prop :=
  let x := pi0 * weight i j
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ quarter x ∧
  (c x ^ 2 * ((i:ℚ)*j) - ((i:ℚ)+j-2))^2 ≤ 4 * ((i:ℚ)-1) * ((j:ℚ)-1)
instance (i j : ℕ) : Decidable (CheckPair i j) := by
  unfold CheckPair
  dsimp only
  infer_instance
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem all_pairs : ∀ i j : Fin 6, CheckPair (i.val+2) (j.val+2) := by
  decide +kernel
theorem pair_bounds {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    CheckPair i j := by
  have pair := all_pairs ⟨i-2,by omega⟩ ⟨j-2,by omega⟩
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using pair
open Real
theorem radical {a b d : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ineq : (d^2*(a*b)-(a+b-2))^2 ≤ 4*(a-1)*(b-1)) :
    d ≤ (√(a-1) + √(b-1)) / √(a*b) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have hsa := Real.sq_sqrt (show 0 ≤ a-1 by linarith)
  have hsb := Real.sq_sqrt (show 0 ≤ b-1 by linarith)
  have inner : d^2*(a*b)-(a+b-2) ≤ 2*√(a-1)*√(b-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hsa, hsb]
    linarith only [ineq]
  rw [le_div_iff₀ (by positivity : 0 < √(a*b))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [inner,hsa,hsb]
theorem cosine_surrogate {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    (c (pi0 * weight i j) : ℝ) ≤
      (√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j) := by
  refine radical (by exact_mod_cast hi) (by exact_mod_cast hj) ?_
  exact_mod_cast (pair_bounds hi hi' hj hj').2.2.2
end DegreeSevenAngle
end

-- SevenArccos
section
namespace DegreeSevenAngle
open Real DegreeSevenFirst
theorem cos_bound (x : ℚ) (hx : 0 ≤ x) (ht : x ≤ 1) (hq : 0 ≤ quarter x) :
    Real.cos (x:ℝ) ≤ (c x : ℝ) := by
  have lo : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hi : (x:ℝ) ≤ 1 := by exact_mod_cast ht
  have left : (quarter x : ℝ) ≤ Real.sin ((x:ℝ)/4) := by
    unfold quarter
    push_cast
    exact Real.sin_ge_sub_cube (by positivity)
  have nonneg : 0 ≤ (quarter x : ℝ) := by exact_mod_cast hq
  have pos : 0 ≤ Real.cos ((x:ℝ)/2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_gt_three]
  have lower := pow_le_pow_left₀ nonneg left 2
  have half : Real.cos ((x:ℝ)/2) ≤ 1-2*(quarter x : ℝ)^2 := by
    have step := Real.cos_two_mul_eq_one_sub ((x:ℝ)/4)
    rw [show 2*((x:ℝ)/4) = (x:ℝ)/2 by ring] at step
    linarith only [lower,step]
  have upper := pow_le_pow_left₀ pos half 2
  have step := Real.cos_two_mul ((x:ℝ)/2)
  rw [show 2*((x:ℝ)/2) = (x:ℝ) by ring] at step
  unfold c
  push_cast
  linarith only [upper,step]
theorem normalized_angle {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    Real.arccos ((√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j)) / Real.pi ≤
    (3546/10000:ℝ)*(1-1/(i:ℝ)-1/(j:ℝ)) := by
  obtain ⟨hx,ht,hq,_⟩ := pair_bounds hi hi' hj hj'
  have h := Real.arccos_le_arccos
    ((cos_bound _ hx ht hq).trans (cosine_surrogate hi hi' hj hj'))
  have lo : 0 ≤ (↑(pi0 * weight i j) : ℝ) := by exact_mod_cast hx
  have hi1 : (↑(pi0 * weight i j) : ℝ) ≤ 1 := by exact_mod_cast ht
  rw [Real.arccos_cos lo (by linarith [Real.pi_gt_three])] at h
  apply (div_le_iff₀ Real.pi_pos).mpr
  apply h.trans
  rw [Rat.cast_mul]
  have hw : 0 ≤ (weight i j : ℝ) := by
    have hp : (0:ℚ) < pi0 := by unfold pi0; norm_num
    exact_mod_cast nonneg_of_mul_nonneg_right hx hp
  have small : (pi0:ℝ) ≤ Real.pi := by
    unfold pi0
    push_cast
    linarith [Real.pi_gt_d6]
  apply (mul_le_mul_of_nonneg_right small hw).trans
  unfold weight K
  push_cast
  exact le_of_eq (mul_comm _ _)
end DegreeSevenAngle
end

-- SevenWalk
section
namespace DegreeSevenWalk
open Finset DegreeSevenAffinity DegreeSevenIntervals
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def neighbors (K : Finset V) (x : V) : Finset V := K.filter (G.Adj x)
noncomputable def branch (K : Finset V) : ℕ → V → V → V → ℝ
  | 0, _, y, a => if a = y then 1 else 0
  | n+1, x, y, a =>
    let D := (neighbors G K y).erase x
    (D.card : ℝ)⁻¹ * ∑ z ∈ D, branch K n y z a
noncomputable def law (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  window (fun n => branch G K n x y) L
noncomputable def shiftedLaw (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  window (fun n => branch G K (n+1) x y) L
noncomputable def endpoint (K : Finset V) (x : V) (L : ℕ) : V → ℝ :=
  mixture (neighbors G K x) (fun y => law G K x y L) (centerWeight (neighbors G K x))
variable {K Y : Finset V} {x y z : V} {L : ℕ}
theorem branch_nonneg (K : Finset V) (n : ℕ) (x y a : V) :
    0 ≤ branch G K n x y a := by
  induction n generalizing x y with
  | zero => simp only [branch]; split <;> norm_num
  | succ n ih =>
    rw [branch]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => ih y u)
theorem branch_mass (core : IsTwoCore G Y K) (n : ℕ)
    (yK : y ∈ K) (x : V) : ∑ a ∈ K, branch G K n x y a = 1 := by
  induction n generalizing x y with
  | zero => simp [branch, yK]
  | succ n ih =>
    let D := (neighbors G K y).erase x
    have size : 2 ≤ (neighbors G K y).card := core.2.1 y yK
    have pos : 0 < D.card := by
      by_cases h : x ∈ neighbors G K y
      · unfold D
        rw [card_erase_of_mem h]
        omega
      · unfold D
        rw [erase_eq_of_notMem h]
        omega
    have dpos : 0 < (D.card : ℝ) := by exact_mod_cast pos
    have one : ∀ z ∈ D, ∑ a ∈ K, branch G K n y z a = 1 :=
      fun z hz => ih (mem_filter.mp (mem_erase.mp hz).2).1 y
    change (∑ a ∈ K, (D.card : ℝ)⁻¹ * ∑ z ∈ D, branch G K n y z a) = 1
    rw [← mul_sum, sum_comm, sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ dpos.ne'
theorem law_nonneg (K : Finset V) (x y a : V) (L : ℕ) :
    0 ≤ law G K x y L a := by
  unfold law window
  exact mul_nonneg (by positivity) (sum_nonneg fun n _ => branch_nonneg G K n x y a)
theorem law_mass (core : IsTwoCore G Y K) (x : V) (yK : y ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, law G K x y L a = 1 := by
  unfold law window
  have one : ∀ n ∈ range L, ∑ a ∈ K, branch G K n x y a = 1 :=
    fun n _ => branch_mass G core n yK x
  rw [← mul_sum, sum_comm, sum_congr rfl one, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity : (L : ℝ) ≠ 0)
theorem law_shift_tv (core : IsTwoCore G Y K) (x : V) (yK : y ∈ K) (L : ℕ) :
    variation K (law G K x y L) (shiftedLaw G K x y L) ≤ (L : ℝ)⁻¹ :=
  window_shift (fun n => branch G K n x y) L
    (fun n a _ => branch_nonneg G K n x y a) (fun n => branch_mass G core n yK x)
theorem endpoint_nonneg (K : Finset V) (x a : V) (L : ℕ) :
    0 ≤ endpoint G K x L a :=
  mixture_nonnegative (fun y _ => law_nonneg G K x y a L)
    (fun _ _ => by unfold centerWeight; positivity)
theorem endpoint_mass (core : IsTwoCore G Y K) (xK : x ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, endpoint G K x L a = 1 := by
  have one : ∀ y ∈ neighbors G K x, ∑ a ∈ K, law G K x y L a = 1 :=
    fun y hy => law_mass G core x (mem_filter.mp hy).1 pos
  exact (mixture_mass one _).trans (center_mass _ (core.2.1 x xK))
theorem endpoint_unit (core : IsTwoCore G Y K) (xK : x ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, Real.sqrt (endpoint G K x L a)^2 = 1 := by
  exact (sum_congr rfl (fun a _ => Real.sq_sqrt (endpoint_nonneg G K x a L))).trans
    (endpoint_mass G core xK pos)
theorem shifted_times (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    ((into G y K : ℝ)-1) * shiftedLaw G K x y L a =
      ∑ z ∈ (neighbors G K y).erase x, law G K y z L a := by
  let D := (neighbors G K y).erase x
  have xmem : x ∈ neighbors G K y := mem_filter.mpr ⟨xK,adj.symm⟩
  have size : 2 ≤ (neighbors G K y).card := core.2.1 y yK
  have dc : (D.card : ℝ) = (into G y K : ℝ) - 1 := by
    unfold D
    rw [card_erase_of_mem xmem, Nat.cast_sub (by omega : 1 ≤ (neighbors G K y).card),
      Nat.cast_one]
    rfl
  have pos : (D.card : ℝ) ≠ 0 := by
    have hc : 0 < D.card := by
      unfold D
      rw [card_erase_of_mem xmem]
      omega
    positivity
  rw [← dc]
  unfold shiftedLaw law window
  rw [← mul_sum, sum_comm (s := D) (t := range L), mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (D.card : ℝ) * ((D.card : ℝ)⁻¹ * ∑ z ∈ D, branch G K i y z a) = _
  rw [mul_inv_cancel_left₀ pos]
theorem actual_split (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    let j := (into G y K : ℝ)
    endpoint G K y L a =
      ((j-1)/j) * shiftedLaw G K x y L a + (1/j) * law G K y x L a := by
  have xmem : x ∈ neighbors G K y := mem_filter.mpr ⟨xK,adj.symm⟩
  have hs := shifted_times G core xK yK adj L a
  unfold endpoint mixture centerWeight
  rw [← mul_sum, ← add_sum_erase _ _ xmem, ← hs]
  change (1 / (into G y K : ℝ)) * _ = _
  dsimp only
  ring
noncomputable def model (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  mixture (neighbors G K x) (fun u => law G K x u L)
    (spokeWeight (neighbors G K x) y (into G y K : ℝ))
theorem model_split (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    let j := (into G y K : ℝ)
    model G K x y L a =
      ((j-1)/j) * law G K x y L a + (1/j) * shiftedLaw G K y x L a := by
  let I := neighbors G K x
  let j := (into G y K : ℝ)
  let d := (I.card : ℝ)
  have ym : y ∈ I := mem_filter.mpr ⟨yK,adj⟩
  have hd : 1 < d := by unfold d; exact_mod_cast (show 1 < I.card from core.2.1 x xK)
  have hj : 1 < j := by unfold j; exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have dm := sub_pos.mpr hd
  have j0 : 0 < j := by linarith
  have hs : (d-1) * shiftedLaw G K y x L a = ∑ z ∈ I.erase y, law G K x z L a :=
    shifted_times G core yK xK adj.symm L a
  have rest : (∑ z ∈ I.erase y, spokeWeight I y j z * law G K x z L a) =
      ∑ z ∈ I.erase y, (1/(j*(d-1))) * law G K x z L a := by
    apply sum_congr rfl
    intro z hz
    simp [spokeWeight,(mem_erase.mp hz).1,d]
  change (∑ z ∈ I, spokeWeight I y j z * law G K x z L a) =
      (j-1)/j * law G K x y L a + 1/j * shiftedLaw G K y x L a
  rw [← add_sum_erase _ _ ym, rest, ← mul_sum, ← hs]
  simp only [spokeWeight, if_true]
  congr 1
  field_simp
omit [DecidableEq V] in
theorem variation_blend {a b ε : ℝ} {D : Finset V} {p q f g h k : V → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (pdef : ∀ z, p z = a*f z + b*h z) (qdef : ∀ z, q z = a*g z + b*k z)
    (left : variation D f g ≤ ε) (right : variation D h k ≤ ε) :
    variation D p q ≤ ε := by
  have pt (z : V) :
      |p z - q z| ≤ a * |f z - g z| + b * |h z - k z| := by
    have eq : p z - q z = a * (f z - g z) + b * (h z - k z) := by
      rw [pdef, qdef]
      ring
    rw [eq]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have all := sum_le_sum (s := D) (fun z _ => pt z)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at all
  unfold variation at left right ⊢
  have hh := mul_le_mul_of_nonneg_left left ha
  have kk := mul_le_mul_of_nonneg_left right hb
  have unit := congrArg (fun r : ℝ => r * ε) sum
  linarith only [all,hh,kk,unit]
theorem endpoint_model_tv (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) :
    variation K (endpoint G K y L) (model G K x y L) ≤ (L : ℝ)⁻¹ := by
  have hj : 1 < (into G y K : ℝ) := by
    exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have h1 := sub_pos.mpr hj
  have h0 : 0 < (into G y K : ℝ) := by linarith
  have left := law_shift_tv G core x yK L
  rw [variation_comm] at left
  apply variation_blend (a := ((into G y K : ℝ)-1)/(into G y K : ℝ))
    (b := 1/(into G y K : ℝ)) (by positivity) (by positivity) _
    (actual_split G core xK yK adj L) (model_split G core xK yK adj L)
    left (law_shift_tv G core y xK L)
  field_simp
  ring
theorem center_spoke_covariance (core : IsTwoCore G Y K) (xK : x ∈ K)
    (yK : y ∈ K) (adj : G.Adj x y) (pos : 0 < L) :
    (Real.sqrt ((into G x K : ℝ)-1) + Real.sqrt ((into G y K : ℝ)-1)) /
        Real.sqrt ((into G x K : ℝ)*(into G y K : ℝ)) -
      Real.sqrt (2/(L : ℝ)) ≤
    affinity K (endpoint G K x L) (endpoint G K y L) := by
  let I := neighbors G K x
  let μ := fun u => law G K x u L
  have ym : y ∈ I := mem_filter.mpr ⟨yK,adj⟩
  have hi : 2 ≤ I.card := core.2.1 x xK
  have hj : 1 < (into G y K : ℝ) := by
    exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have nn : ∀ i ∈ I, ∀ a ∈ K, 0 ≤ μ i a :=
    fun i _ a _ => law_nonneg G K x i a L
  have mass : ∀ i ∈ I, ∑ a ∈ K, μ i a = 1 :=
    fun i hi => law_mass G core x (mem_filter.mp hi).1 pos
  have co : ∀ i ∈ I, 0 ≤ centerWeight I i :=
    fun i _ => by unfold centerWeight; positivity
  have sp : ∀ i ∈ I, 0 ≤ spokeWeight I y (into G y K : ℝ) i :=
    fun i _ => spoke_nonneg y _ i hi hj
  have mix := affinity_mixture nn mass co sp
  rw [star_center_affinity ym hi hj] at mix
  have mn : ∀ a ∈ K, 0 ≤ model G K x y L a :=
    fun a ha => mixture_nonnegative (fun i hi => nn i hi a ha) sp
  have err := affinity_perturb_one (fun a _ => endpoint_nonneg G K y a L)
    mn (fun a _ => endpoint_nonneg G K x a L) (endpoint_mass G core xK pos)
  have small := err.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (endpoint_model_tv G core xK yK adj L) (by norm_num : (0:ℝ) ≤ 2)))
  rw [affinity_comm K (endpoint G K y L), affinity_comm K (model G K x y L),
    ← div_eq_mul_inv] at small
  change (Real.sqrt ((into G x K : ℝ)-1) + Real.sqrt ((into G y K : ℝ)-1)) /
      Real.sqrt ((into G x K : ℝ)*(into G y K : ℝ)) ≤
      affinity K (endpoint G K x L) (model G K x y L) at mix
  linarith only [mix, (abs_le.mp small).1]
end DegreeSevenWalk
end

-- SevenTotal
section
namespace DegreeSevenAngle
open Real Finset Filter DegreeSevenIntervals DegreeSevenAffinity
open DegreeSevenWalk DegreeSevenCertificate
noncomputable def modelCorr (i j : ℕ) :=
  (√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j)
theorem angle_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ i j : ℕ, 2 ≤ i → i ≤ 7 → 2 ≤ j → j ≤ 7 →
      arccos (modelCorr i j - √(2/(L:ℝ))) / π ≤
        (3546/10000:ℝ)*(1-1/(i:ℝ)-1/(j:ℝ)) + ε := by
  have lim (r : ℝ) : Tendsto (fun L : ℕ => arccos (r - √(2/(L:ℝ))) / π)
      atTop (nhds (arccos r / π)) := by
    simpa only [Real.sqrt_zero,sub_zero] using
      ((tendsto_const_nhds (x:=r)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).sqrt).arccos.div_const π
  have all : ∀ᶠ L : ℕ in atTop, ∀ i j : Fin 6,
      arccos (modelCorr (i.val+2) (j.val+2) - √(2/(L:ℝ))) / π <
      arccos (modelCorr (i.val+2) (j.val+2)) / π + ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (lim _).eventually_lt_const (lt_add_of_pos_right _ he)
  apply all.mono
  intro L h i j h1 h2 h3 h4
  have hh := h ⟨i-2,by omega⟩ ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3] at hh
  exact hh.le.trans (add_le_add_left (normalized_angle h1 h2 h3 h4) _)
theorem total_angle {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ Y K : Finset V, IsTwoCore G Y K →
    (∑ e ∈ starEdges G K,
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π) ≤
      (3546/10000:ℝ) * ((doubleExcess G K:ℝ)/2) + ε*Y.card := by
  apply ((angle_uniform (show 0 < ε/4 by positivity)).and
    (eventually_gt_atTop (0:ℕ))).mono
  rintro L ⟨ang,pos⟩ V _ _ G _ reg Y K core
  let τ := vertexKind G Y Y ∅ K
  have ty : Typed G Y K τ := vertexKind_typed G reg Y Y ∅ K Subset.rfl core
  obtain ⟨_,sz,wt,_,_⟩ := star_incidence G reg (show Y.card ≤ Y.card from le_rfl) core ty
  let w := fun e : V × V => omegaColumn (starKinds τ e).1 (starKinds τ e).2
  have weights : (∑ e ∈ starEdges G K, (w e:ℝ)) = (doubleExcess G K:ℝ)/2 := by
    change (∑ e ∈ starEdges G K, w e) = _ at wt
    exact_mod_cast wt
  have size : 2*((starEdges G K).card:ℝ) ≤ 7*(Y.card:ℝ) := by exact_mod_cast sz
  have edge (e : V × V) (h : e ∈ starEdges G K) :
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π ≤
      (3546/10000:ℝ)*(w e:ℝ) + ε/4 := by
    obtain ⟨⟨⟨hi,hj⟩,adj⟩,_⟩ := (mem_starEdges G).mp h
    have i := degree_split G reg e.1 K
    have j := degree_split G reg e.2 K
    have hcov := center_spoke_covariance G core hi hj adj pos
    refine (div_le_div_of_nonneg_right (Real.arccos_le_arccos hcov) Real.pi_pos.le).trans ?_
    unfold w
    rw [(starKinds_columns τ e).1]
    unfold omegaColumn Kind.d
    rw [(ty e.1 hi).1, (ty e.2 hj).1]
    push_cast
    exact ang _ _ (core.2.1 e.1 hi) (by omega) (core.2.1 e.2 hj) (by omega)
  apply (sum_le_sum edge).trans
  rw [sum_add_distrib,← mul_sum,weights,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right size he.le,
    mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) Y.card)]
end DegreeSevenAngle
end

-- SevenDirected
section
open MeasureTheory Set ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
variable {ι : Type} [Fintype ι]
theorem normal_label {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) :
    (law ι).map (label u) = normal := by
  have eq : ∑ i, u i * u i = cos 0 := by simp only [← sq,hu,cos_zero]
  have h := congrArg (Measure.map (Prod.fst : ℝ × ℝ → ℝ)) (pair_law hu hu eq)
  rw [Measure.map_map measurable_fst (meas_two ..),
    Measure.map_map measurable_fst (meas_rotated ..)] at h
  change (law ι).map (label u) = (normal.prod normal).map Prod.fst at h
  simpa using h
theorem label_cdf {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (z : ℝ) :
    (law ι).real {x | label u x ≤ z} = cdf normal z := by
  rw [cdf_eq_real, ← normal_label (ι:=ι) hu]
  rw [measureReal_def, measureReal_def]
  rw [Measure.map_apply (meas_label u) measurableSet_Iic]
  rfl
theorem directed {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    (z : ℝ) :
    (law ι).real {x | label u x ≤ z ∧ z < label v x} ≤
      (rexp (-(z^2/2))/2) * (arccos (∑ i, u i*v i) / π) := by
  let a := arccos (∑ i, u i*v i)
  let R : Set (ℝ × ℝ) := {p | z < p.1 ∧ p.2 ≤ z}
  have m : MeasurableSet R :=
    (measurableSet_lt measurable_const measurable_fst).inter
       (measurableSet_le measurable_snd measurable_const)
  have range : (∑ i, u i*v i)^2 ≤ 1 := by
    simpa only [hu,hv,one_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have eq : ∑ i, v i*u i = cos a := by
    unfold a
    rw [cos_arccos (by nlinarith) (by nlinarith)]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ R) (pair_law hv hu eq)
  rw [Measure.map_apply (meas_two ..) m,Measure.map_apply (meas_rotated ..) m] at h
  have out : (law ι) {x | label u x ≤ z ∧ z < label v x} =
      (normal.prod normal) (event a z) := by
    rw [← show rotated a ⁻¹' R = event a z from rfl, ← h]
    congr 1
    ext x
    exact and_comm
  rw [measureReal_def,out]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wedge (arccos_nonneg _) z)).trans
  rw [ENNReal.toReal_ofReal (by have := arccos_nonneg (∑ i, u i*v i); positivity),neg_div]
  exact le_of_eq (by ring)
end DegreeSevenPolar
end
end

-- SevenNormalGainPoly
section
namespace DegreeSevenNormal
open MeasureTheory Set Real DegreeSevenFirst
open scoped BigOperators
noncomputable def poly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-u)^i / (i.factorial:ℝ)
theorem poly_add (n : ℕ) (u : ℝ) :
    poly (n+1) u = poly n u + (-u)^n/(n.factorial:ℝ) := by
  exact Finset.sum_range_succ _ n
theorem poly_continuous (n : ℕ) : Continuous (poly n) := by
  unfold poly
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)
theorem integrate_poly (n : ℕ) (u : ℝ) :
    poly (n+1) u = 1 - ∫ x in (0:ℝ)..u, poly n x := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have h := (poly_continuous n).intervalIntegrable (μ:=volume) 0 u
    have g : IntervalIntegrable (fun x : ℝ => (-1:ℝ)^n / (n.factorial:ℝ) * x^n)
        volume 0 u := (by fun_prop : Continuous _).intervalIntegrable _ _
    have eq (x : ℝ) : poly (n+1) x =
        poly n x + ((-1:ℝ)^n / (n.factorial:ℝ))*x^n := by
      rw [poly_add,neg_pow]
      ring
    rw [poly_add (n+1),ih]
    simp_rw [eq]
    rw [intervalIntegral.integral_add h g,intervalIntegral.integral_const_mul,
        integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [neg_pow, pow_succ (-1:ℝ),div_mul_eq_div_div]
    ring
theorem alternating_bound (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      (n % 2 = 0 → poly n u ≤ exp (-u)) ∧
      (n % 2 = 1 → exp (-u) ≤ poly n u) := by
  induction n with
  | zero =>
    intro u _
    simp [poly,(exp_pos (-u)).le]
  | succ n ih =>
    intro u hu
    have hexp : exp (-u) = 1 - ∫ x in (0:ℝ)..u, exp (-x) := by
      rw [intervalIntegral.integral_comp_neg exp,integral_exp,neg_zero,exp_zero]
      ring
    have h := (poly_continuous n).intervalIntegrable (μ:=volume) 0 u
    have g : IntervalIntegrable (fun x : ℝ => exp (-x)) volume 0 u :=
      (by fun_prop : Continuous (fun x : ℝ => exp (-x))).intervalIntegrable _ _
    rw [integrate_poly n,hexp]
    constructor
    · intro he
      apply sub_le_sub_left
      exact intervalIntegral.integral_mono_on hu g h (fun x hx => (ih x hx.1).2 (by omega))
    · intro ho
      apply sub_le_sub_left
      exact intervalIntegral.integral_mono_on hu h g (fun x hx => (ih x hx.1).1 (by omega))
theorem exp_majorant (u : ℝ) (hu : 0 ≤ u) : exp (-u) ≤ poly 21 u :=
  (alternating_bound 21 u hu).2 rfl
theorem triangle_term (b : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..b, (b-x)*((-(x^2/2))^n/(n.factorial:ℝ))) =
    (-1:ℝ)^n*(b^2/2)^(n+1) /
      ((2*(n:ℝ)+1)*((n+1).factorial:ℝ)) := by
  let c : ℝ := (-1:ℝ)^n / (2^n * (n.factorial:ℝ))
  have eq (x : ℝ) : (b-x)*((-(x^2/2))^n/(n.factorial:ℝ)) =
      c * (b*x^(2*n) - x^(2*n+1)) := by
    unfold c
    rw [neg_pow,div_pow,pow_succ x (2*n),pow_mul,div_mul_eq_div_div]
    ring
  have h₁ : IntervalIntegrable (fun x : ℝ => b*x^(2*n)) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => b*x^(2*n))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => x^(2*n+1)) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => x^(2*n+1))).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  unfold c
  rw [pow_succ b (2*n+1),pow_succ b (2*n),pow_mul,div_pow,pow_succ (b^2),pow_succ (2:ℝ)]
  have f : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp
  ring
theorem triangle_polynomial (b : ℝ) (q : ℚ) (hq : b^2/2 = (q:ℝ)) (n : ℕ) :
    1 + (∫ x in (0:ℝ)..b, (b-x)*poly n (x^2/2)) =
      (bracket q n:ℝ) := by
  induction n with
  | zero => simp [poly,bracket]
  | succ n ih =>
    have h₁ : Continuous (fun x : ℝ => (b-x)*poly n (x^2/2)) :=
      (continuous_const.sub continuous_id).mul ((poly_continuous n).comp (by fun_prop))
    have h₂ : Continuous (fun x : ℝ => (b-x)*((-(x^2/2))^n/(n.factorial:ℝ))) := by
      fun_prop
    have eq (x : ℝ) : (b-x)*poly (n+1) (x^2/2) =
        (b-x)*poly n (x^2/2) + (b-x)*((-(x^2/2))^n/(n.factorial:ℝ)) := by
      rw [poly_add,mul_add]
    simp_rw [eq]
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 b)
      (h₂.intervalIntegrable 0 b), ← add_assoc, ih,triangle_term,hq,bracket]
    have hs : (-1:ℝ)^n = if n % 2 = 0 then 1 else -1 := by
      split
      · exact Even.neg_one_pow (Nat.even_iff.mpr (by assumption))
      · exact Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun e =>
          (by assumption : ¬ n % 2 = 0) (Nat.even_iff.mp e)))
    rw [hs]
    split <;> push_cast <;> ring
theorem triangle_majorant (b : ℝ) (q : ℚ) (hb : 0 ≤ b) (hq : b^2/2 = (q:ℝ)) :
    1 + (∫ x in (0:ℝ)..b, (b-x)*exp (-(x^2/2))) ≤ (bracket q 21:ℝ) := by
  rw [← triangle_polynomial b q hq 21]
  apply add_le_add_right
  have h₁ : Continuous (fun x : ℝ => (b-x)*exp (-(x^2/2))) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (b-x)*poly 21 (x^2/2)) :=
    (continuous_const.sub continuous_id).mul ((poly_continuous 21).comp (by fun_prop))
  exact intervalIntegral.integral_mono_on hb (h₁.intervalIntegrable 0 b)
    (h₂.intervalIntegrable 0 b) fun x hx =>
      mul_le_mul_of_nonneg_left (exp_majorant _ (by positivity)) (sub_nonneg.mpr hx.2)
end DegreeSevenNormal
end

-- SevenNormalGainCDF
section
namespace DegreeSevenNormal
open MeasureTheory Set Real ProbabilityTheory
noncomputable def bell (x : ℝ) := exp (-(x^2/2))
theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have h : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
    have e := (((hasDerivAt_id' x).pow 2).div_const 2).neg
    convert! e using 1
    norm_num
  unfold bell
  rw [mul_comm (-x)]
  exact h.exp
theorem bell_continuous : Continuous bell :=
  continuous_iff_continuousAt.mpr (fun x => (bell_deriv x).continuousAt)
theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _
theorem bell_neg (x : ℝ) : bell (-x) = bell x := by
  simp [bell]
theorem pdf_bell (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / √(2 * π)) * bell x := by
  unfold gaussianPDFReal bell
  simp only [NNReal.coe_one,mul_one,sub_zero,neg_div,one_div]
theorem normal_zero_integral :
    ∫ x in Iic (0:ℝ), gaussianPDFReal 0 1 x = 1/2 := by
  have mirror := integral_comp_neg_Iic 0 (gaussianPDFReal 0 1)
  have same (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    rw [pdf_bell,pdf_bell,bell_neg]
  simp only [neg_zero,same] at mirror
  have total := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one 0 one_ne_zero,← mirror] at total
  linarith only [total]
theorem normal_cdf (z : ℝ) :
    cdf (gaussianReal 0 1) z =
    1/2 + (1/√(2*π)) * ∫ x in (0:ℝ)..z, bell x := by
  have h : 0 ≤ ∫ x in Iic z, gaussianPDFReal 0 1 x :=
    integral_nonneg (gaussianPDFReal_nonneg 0 1)
  rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal h]
  have hv := integrable_gaussianPDFReal 0 1
  have e := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=z)
    hv.integrableOn hv.integrableOn
  rw [normal_zero_integral] at e
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← pdf_bell]
  linarith only [e]
theorem reflected_cdf (y : ℝ) :
    cdf (gaussianReal 0 1) (-y) =
    1/2 - (1/√(2*π)) * ∫ x in (0:ℝ)..y, bell x := by
  have e := intervalIntegral.integral_comp_neg (a:=0) (b:=y) bell
  simp only [bell_neg,neg_zero] at e
  rw [normal_cdf,e,intervalIntegral.integral_symm (-y) 0]
  ring
theorem area_identity (a y : ℝ) :
    bell y + a*(∫ x in (0:ℝ)..y, bell x) =
    1 + ∫ x in (0:ℝ)..y, (a-x)*bell x := by
  have c : Continuous (fun x => -x*bell x) := continuous_id.neg.mul bell_continuous
  have d : Continuous (fun x => a*bell x) := continuous_const.mul bell_continuous
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=bell) (f':=fun x => -x*bell x)
    (fun x _ => bell_deriv x) (c.intervalIntegrable (μ:=volume) 0 y)
  have bell0 : bell 0 = 1 := by simp [bell]
  have split (x : ℝ) : (a-x)*bell x = a*bell x + -x*bell x := by ring
  simp_rw [split]
  rw [intervalIntegral.integral_add (d.intervalIntegrable 0 y)
    (c.intervalIntegrable 0 y),intervalIntegral.integral_const_mul,deriv,bell0]
  ring
theorem triangle_max (a y : ℝ) :
    (∫ x in (0:ℝ)..y, (a-x)*bell x) ≤ ∫ x in (0:ℝ)..a, (a-x)*bell x := by
  have c : Continuous (fun x => (a-x)*bell x) :=
    (continuous_const.sub continuous_id).mul bell_continuous
  rcases le_total y a with h | h
  · have p := intervalIntegral.integral_nonneg (μ:=volume)
      (f:=fun x => (a-x)*bell x) h
      (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (bell_pos x).le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 y) (c.intervalIntegrable y a)]
    linarith only [p]
  · have p := intervalIntegral.integral_mono_on (μ:=volume)
      (f:=fun x => (a-x)*bell x) (g:=fun _ => (0:ℝ)) h
      (c.intervalIntegrable a y) (continuous_const.intervalIntegrable a y)
      (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) (bell_pos x).le)
    rw [intervalIntegral.integral_zero] at p
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 a) (c.intervalIntegrable a y)]
    linarith only [p]
theorem upper_triangle (a b y : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    bell y + a*(∫ x in (0:ℝ)..y, bell x) ≤
    1 + ∫ x in (0:ℝ)..b, (b-x)*bell x := by
  have c (z : ℝ) : Continuous (fun x => (z-x)*bell x) :=
    (continuous_const.sub continuous_id).mul bell_continuous
  rw [area_identity]
  apply add_le_add_right
  refine (triangle_max a y).trans (le_trans ?_ (triangle_max b a))
  apply intervalIntegral.integral_mono_on ha
    ((c a).intervalIntegrable 0 a) ((c b).intervalIntegrable 0 a)
  exact fun x _ => mul_le_mul_of_nonneg_right (sub_le_sub hab le_rfl) (bell_pos x).le
end DegreeSevenNormal
end

-- SevenNormalGain
section
namespace DegreeSevenNormal
open ProbabilityTheory Real DegreeSevenFirst
theorem K_pos : (0:ℝ) < K := by norm_num [K]
theorem pi0_bounds : (0:ℝ) < pi0 ∧ (pi0:ℝ) ≤ π := by
  constructor
  · norm_num [pi0]
  · have h := pi_gt_d6
    unfold pi0
    push_cast
    linarith only [h]
theorem gaussian_gain (z : ℝ) (v : ℚ) (hv : 0 ≤ v) :
    (K:ℝ) * exp (-(z^2/2)) - (v:ℝ)*cdf (gaussianReal 0 1) z ≤ (gain v:ℝ) := by
  let a : ℝ := (v:ℝ)/((K:ℝ)*√(2*π))
  let b : ℝ := (v:ℝ)/((K:ℝ)*√(2*(pi0:ℝ)))
  have hk := K_pos
  obtain ⟨hπ,hπ'⟩ := pi0_bounds
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have hsq : 0 < √(2*(pi0:ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsq' : √(2*(pi0:ℝ)) ≤ √(2*π) := by
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hπ' (by norm_num))
  have ha : 0 ≤ a := div_nonneg hv' (mul_nonneg hk.le (Real.sqrt_nonneg _))
  have hab : a ≤ b := div_le_div_of_nonneg_left hv' (mul_pos hk hsq)
    (mul_le_mul_of_nonneg_left hsq' hk.le)
  have hq : b^2/2 = (arg v:ℝ) := by
    unfold b arg
    push_cast
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(pi0:ℝ))]
    field_simp
    ring
  have area := upper_triangle a b (-z) ha hab
  have tri := triangle_majorant b (arg v) (ha.trans hab) hq
  have h := mul_le_mul_of_nonneg_left (area.trans tri) hk.le
  have ec := reflected_cdf (-z)
  rw [neg_neg] at ec
  have scale : (K:ℝ)*a = (v:ℝ)*(1/√(2*π)) := by
    unfold a
    field_simp
  rw [bell_neg,mul_add,← mul_assoc (K:ℝ) a,scale] at h
  change (K:ℝ)*bell z - (v:ℝ)*cdf (gaussianReal 0 1) z ≤ _
  rw [ec,gain]
  push_cast
  linarith only [h]
theorem normal_density_range (z : ℝ) :
    0 < (K:ℝ)*bell z ∧ (K:ℝ)*bell z ≤ (K:ℝ) := by
  refine ⟨mul_pos K_pos (bell_pos z),?_⟩
  have h : bell z ≤ 1 := by
    unfold bell
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  exact mul_le_of_le_one_right K_pos.le h
end DegreeSevenNormal
end

-- SevenSelect
section
open MeasureTheory Set ProbabilityTheory Real Filter DegreeSevenNormal
open scoped ENNReal Topology
noncomputable section
namespace DegreeSevenPolar
theorem exists_cut {p : ℚ} (hp : 0 < p) (hq : p < 1) :
    ∃ z : ℝ, cdf normal z = (p:ℝ) := by
  have cont : Continuous (cdf normal) := by
    have repr : ⇑(cdf normal) = fun z => 1/2 + (1/√(2*π)) * ∫ x in (0:ℝ)..z, bell x :=
      funext normal_cdf
    rw [repr]
    exact continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b => bell_continuous.intervalIntegrable a b) 0))
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot normal).eventually_lt_const (show (0:ℝ) < p by
    exact_mod_cast hp)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop normal).eventually_const_lt (show (p:ℝ) < 1 by
    exact_mod_cast hq)).exists
  exact intermediate_value_univ a b cont (show (p:ℝ) ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
def cut (p : ℚ) : ℝ := if h : 0 < p ∧ p < 1 then (exists_cut h.1 h.2).choose else 0
theorem cut_spec {p : ℚ} (hp : 0 < p) (hq : p < 1) : cdf normal (cut p) = (p:ℝ) := by
  rw [cut,dif_pos ⟨hp,hq⟩]
  exact (exists_cut hp hq).choose_spec
def chosen (p : ℚ) (x : ℝ) : Prop := 0 < p ∧ (1 ≤ p ∨ x ≤ cut p)
lemma chosen_mono {p q : ℚ} (hpq : p ≤ q) {x : ℝ} (h : chosen p x) : chosen q x := by
  rcases hpq.eq_or_lt with rfl|lt
  · exact h
  refine ⟨h.1.trans lt,?_⟩
  rcases le_or_gt 1 q with hq|hq
  · exact Or.inl hq
  have sub : cut p ≤ cut q := by
    by_contra! bad
    have e := monotone_cdf normal bad.le
    rw [cut_spec (h.1.trans lt) hq,cut_spec h.1 (lt.trans hq)] at e
    exact (not_le_of_gt (show (p:ℝ) < q by exact_mod_cast lt)) e
  exact Or.inr ((h.2.resolve_left (not_le.mpr (lt.trans hq))).trans sub)
variable {V : Type} [Fintype V]
theorem chosen_prob {u : V → ℝ} (hu : ∑ i, (u i)^2 = 1)
    {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) :
    (law V).real {x | chosen p (label u x)} = (p:ℝ) := by
  rcases lp.eq_or_lt with e|hp
  · subst p; simp [chosen]
  rcases up.eq_or_lt with e|hq
  · subst p; simp [chosen]
  simpa only [chosen,hp,true_and,not_le.mpr hq,false_or]
    using (label_cdf hu (cut p)).trans (cut_spec hp hq)
def height (p : ℚ) : ℝ := if 0 < p ∧ p < 1 then exp (-((cut p)^2/2)) else 0
lemma height_bounds (p : ℚ) : 0 ≤ height p ∧ height p ≤ 1 := by
  unfold height
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by have := sq_nonneg (cut p); linarith)⟩
  · norm_num
theorem chosen_edge {u v : V → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1) (p : ℚ) :
    (law V).real {x | chosen p (label u x) ∧ ¬chosen p (label v x)} ≤
    (height p / 2) * (arccos (∑ i, u i*v i) / π) := by
  by_cases h : 0 < p ∧ p < 1
  · simpa only [height,chosen,h.1,h.2,true_and,if_true,not_le.mpr h.2,false_or,not_le]
      using directed hu hv (cut p)
  · rcases not_and_or.mp h with lp|up
    · simp [chosen,lp,height]
    · have pp : 0 < p := lt_of_lt_of_le zero_lt_one (not_lt.mp up)
      simp [chosen,not_lt.mp up,height,pp,up]
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity Finset
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def weights (K : Finset V) (L : ℕ) (u a : V) : ℝ :=
  if u ∈ K then (if a ∈ K then √(endpoint G K u L a) else 0)
  else (if a = u then 1 else 0)
theorem weights_unit {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    (u : V) : ∑ a, (weights G K L u a)^2 = 1 := by
  by_cases hu : u ∈ K
  · simp only [weights,if_pos hu,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_mem,Finset.univ_inter]
    exact endpoint_unit G core hu pos
  · simp [weights,hu]
theorem weights_dot {K : Finset V} {u v : V} (hu : u ∈ K) (hv : v ∈ K) (L : ℕ) :
    ∑ a, weights G K L u a * weights G K L v a =
    affinity K (endpoint G K u L) (endpoint G K v L) := by
  simp only [weights,if_pos hu,if_pos hv,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_mem,Finset.univ_inter,Finset.inter_self,affinity]
def pick (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) : Finset V := by
  classical
  exact Y.filter (fun u => chosen p (label (weights G K L (f u)) x))
theorem mem_pick {Y K : Finset V} {L : ℕ} {f : V → V} {p : ℚ} {x : V → ℝ} {u : V} :
    u ∈ pick G Y K L f p x ↔ u ∈ Y ∧ chosen p (label (weights G K L (f u)) x) := by
  classical
  exact mem_filter
theorem measurable_pick (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (u : V) :
    MeasurableSet {x | u ∈ pick G Y K L f p x} := by
  simp only [mem_pick,chosen,Set.ofPred_and,Set.ofPred_or]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).union (measurableSet_le (meas_label _) measurable_const)))
theorem pick_subset (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) :
    pick G Y K L f p x ⊆ Y := fun _ h => (mem_pick G |>.mp h).1
theorem pick_prob {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    (f : V → V) {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) (v : V) (hv : v ∈ Y) :
    (law V).real {x | v ∈ pick G Y K L f p x} = (p:ℝ) := by
  simp only [mem_pick,hv,true_and]
  exact chosen_prob (weights_unit G core pos _) lp up
theorem pick_edges {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    {f : V → V} (hf : TreeLabels G K Y f) (p : ℚ) :
    (∑ e ∈ starEdges G K, (law V).real {x | e.1 ∈ pick G Y K L f p x ∧
      e.2 ∉ pick G Y K L f p x}) ≤ (height p / 2) *
      (∑ e ∈ starEdges G K, arccos (affinity K (endpoint G K e.1 L)
          (endpoint G K e.2 L)) / π) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  obtain ⟨⟨⟨hu,hv⟩,_⟩,_⟩ := (mem_starEdges G).mp he
  simp only [mem_pick,core.1 hu,core.1 hv,true_and,hf.fixed _ hu,hf.fixed _ hv]
  rw [← weights_dot G hu hv L]
  exact chosen_edge (weights_unit G core pos _) (weights_unit G core pos _) p
end DegreeSevenPolar
end
end

-- SevenRound
section
namespace DegreeSevenNormal
open DegreeSevenFirst ProbabilityTheory Filter Topology
theorem gain_nonneg {v : ℚ} (hv : 0 ≤ v) : 0 ≤ gain v := by
  have hlim : Tendsto (fun z : ℝ =>
      -(v:ℝ)*cdf (gaussianReal 0 1) z) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_cdf_atBot (gaussianReal 0 1)).const_mul (-(v:ℝ))
  have lower : (0:ℝ) ≤ (gain v:ℝ) := by
    apply le_of_tendsto' hlim
    intro z
    have e := gaussian_gain z v hv
    have h := (normal_density_range z).1
    unfold bell at h
    linarith only [e,h]
  exact_mod_cast lower
theorem round_down {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ k : ℚ, 0 ≤ k ∧ (k:ℝ) ≤ c ∧ c ≤ (k:ℝ)+ε := by
  rcases hc.eq_or_lt with e | pos
  · subst c
    exact ⟨0,le_rfl,by norm_num,by simpa using hε.le⟩
  · have h : max 0 (c-ε) < c := max_lt pos (sub_lt_self _ hε)
    obtain ⟨k,hk,hc⟩ := exists_rat_btwn h
    have h0 : (0:ℝ) ≤ k := (le_max_left _ _).trans hk.le
    have h1 : c-ε ≤ (k:ℝ) := (le_max_right _ _).trans hk.le
    exact ⟨k,by exact_mod_cast h0,hc.le,by linarith only [h1]⟩
theorem round_coeff {p : ℚ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ (K:ℝ))
    (he : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → c - (v:ℝ)*p ≤ (gain v:ℝ)) :
    ∃ k : ℚ, 0 ≤ k ∧ k ≤ 1773/5000 ∧
      (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v) ∧ c ≤ (k:ℝ) + 1/1000000000 := by
  obtain ⟨k,hk,hkc,hck⟩ := round_down hc (by norm_num : (0:ℝ) < 1/1000000000)
  have hK : k ≤ K := by exact_mod_cast hkc.trans hc'
  have eq : K = 1773/5000 := by norm_num [K]
  refine ⟨k,hk,hK.trans_eq eq,?_,hck⟩
  intro v hv hu
  have h : (k:ℝ) - (v:ℝ)*p ≤ (gain v:ℝ) :=
    (sub_le_sub hkc le_rfl).trans (he v hv hu)
  exact_mod_cast h
end DegreeSevenNormal
end

-- SevenBasicMean
section
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace DegreeSevenPolar
def AngleOK (L : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ Y K : Finset V, IsTwoCore G Y K →
    (∑ e ∈ starEdges G K,
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π) ≤
      (3546/10000:ℝ) * ((doubleExcess G K:ℝ)/2) + (1/1000000000:ℝ)*Y.card
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Y K : Finset V} {L : ℕ}
end DegreeSevenPolar
end
end

-- SevenSupport
section
namespace DegreeSevenWalk
open Finset DegreeSevenAffinity DegreeSevenIntervals
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def walkBall (L : ℕ) (x : V) : Finset V := blockBall G {x} L
def walkSupport (Y : Finset V) (f : V → V) (L : ℕ) (v : V) : Finset V :=
  (insert v (neighbors G Y v)).biUnion (fun u => walkBall G L (f u))
def walkDegree (H L : ℕ) : ℕ := 64 * (7 * H + 1) * 8 ^ (2*L)
variable {K Y : Finset V} {x y a : V} {L H : ℕ}
theorem walkBall_mono {i j : ℕ} (x : V) (h : i ≤ j) :
    walkBall G i x ⊆ walkBall G j x := blockBall_mono G {x} h
theorem walkBall_self (L : ℕ) (x : V) : x ∈ walkBall G L x :=
  walkBall_mono G x (Nat.zero_le L) (by simp [walkBall,blockBall])
theorem walkBall_size (reg : G.IsRegularOfDegree 7) (L : ℕ) (x : V) :
    (walkBall G L x).card ≤ 8 ^ L := by
  simpa [walkBall] using blockBall_size G reg {x} L
theorem walkBall_step (h : y ∈ walkBall G L x) (e : G.Adj y a) :
    a ∈ walkBall G (L + 1) x := by
  unfold walkBall
  rw [blockBall]
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr
    ⟨y,h,(SimpleGraph.mem_neighborFinset G y a).mpr e⟩))
theorem walkBall_adj (e : G.Adj x y) (L : ℕ) :
    walkBall G L y ⊆ walkBall G (L+1) x := by
  induction L with
  | zero =>
    intro a ha
    have eq : a = y := by simpa [walkBall,blockBall] using ha
    subst a
    exact walkBall_step G (walkBall_self G 0 x) e
  | succ n ih =>
    intro a ha
    unfold walkBall at ha
    rw [blockBall] at ha
    rcases mem_union.mp ha with m | m
    · exact walkBall_mono G x (Nat.le_succ _) (ih m)
    obtain ⟨b,hb,adj⟩ := mem_biUnion.mp m
    exact walkBall_step G (ih hb) ((SimpleGraph.mem_neighborFinset G b a).mp adj)
theorem walkBall_reverse (h : a ∈ walkBall G L x) : x ∈ walkBall G L a := by
  induction L generalizing a with
  | zero => simpa [walkBall,blockBall,eq_comm] using h
  | succ n ih =>
    unfold walkBall at h
    rw [blockBall] at h
    rcases mem_union.mp h with m | m
    · exact walkBall_mono G a (Nat.le_succ _) (ih m)
    obtain ⟨b,hb,adj⟩ := mem_biUnion.mp m
    exact walkBall_adj G ((SimpleGraph.mem_neighborFinset G b a).mp adj).symm n (ih hb)
theorem branch_outside (K : Finset V) (x : V) (out : a ∉ walkBall G L y) :
    branch G K L x y a = 0 := by
  induction L generalizing x y with
  | zero =>
    have ne : a ≠ y := fun e => out (e ▸ walkBall_self G 0 a)
    simp [branch,ne]
  | succ n ih =>
    rw [branch]
    refine mul_eq_zero_of_right _ (sum_eq_zero (fun z hz => ?_))
    have adj : G.Adj y z := (mem_filter.mp (mem_erase.mp hz).2).2
    exact ih y (fun mem => out (walkBall_adj G adj n mem))
theorem endpoint_outside (K : Finset V) (out : a ∉ walkBall G L x) :
    endpoint G K x L a = 0 := by
  unfold endpoint mixture
  apply sum_eq_zero
  intro y hy
  have adj : G.Adj x y := (mem_filter.mp hy).2
  unfold law window
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sum_eq_zero (fun n hn => ?_)))
  exact branch_outside G K x (fun mem => out
    (walkBall_mono G x (mem_range.mp hn) (walkBall_adj G adj n mem)))
theorem walkSupport_self (Y : Finset V) (f : V → V) (L : ℕ) (v : V) :
    walkBall G L (f v) ⊆ walkSupport G Y f L v := by
  intro a ha
  exact mem_biUnion.mpr ⟨v,mem_insert_self _ _,ha⟩
theorem walkSupport_neighbor (f : V → V) (L : ℕ) (hy : y ∈ Y) (adj : G.Adj x y) :
    walkBall G L (f y) ⊆ walkSupport G Y f L x := by
  intro a ha
  exact mem_biUnion.mpr ⟨y,mem_insert_of_mem (mem_filter.mpr ⟨hy,adj⟩),ha⟩
theorem walkSupport_mono (Y : Finset V) (f : V → V) {i j : ℕ} (v : V) (h : i ≤ j) :
    walkSupport G Y f i v ⊆ walkSupport G Y f j v := by
  intro a ha
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨u,hu,walkBall_mono G (f u) h m⟩
theorem walkClosed_size (reg : G.IsRegularOfDegree 7) (Y : Finset V) (x : V) :
    (insert x (neighbors G Y x)).card ≤ 8 := by
  have h : neighbors G Y x ⊆ G.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_filter.mp hy).2
  have h1 := card_le_card h
  rw [SimpleGraph.card_neighborFinset_eq_degree,reg x] at h1
  exact (card_insert_le _ _).trans (Nat.succ_le_succ h1)
omit [Fintype V] in
theorem walkUnion_size {ι : Type*} {I : Finset ι} {b c : ℕ} {F : ι → Finset V}
    (size : I.card ≤ b) (fibers : ∀ i ∈ I, (F i).card ≤ c) :
    (I.biUnion F).card ≤ b * c := by
  calc
    _ ≤ ∑ i ∈ I, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ I, c := sum_le_sum fibers
    _ = I.card * c := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size
theorem walkSupport_size (reg : G.IsRegularOfDegree 7) (Y : Finset V) (f : V → V)
    (L : ℕ) (v : V) : (walkSupport G Y f L v).card ≤ 8 * 8 ^ L :=
  walkUnion_size (walkClosed_size G reg Y v) (fun u _ => walkBall_size G reg L (f u))
def walkUsers (Y : Finset V) (f : V → V) (L : ℕ) (a : V) : Finset V :=
  (walkBall G L a).biUnion fun z =>
    (Y.filter fun u => f u = z).biUnion fun u => insert u (neighbors G Y u)
theorem walkUsers_size (reg : G.IsRegularOfDegree 7) {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (a : V) :
    (walkUsers G Y f L a).card ≤ 8 ^ L * ((7*H+1) * 8) := by
  unfold walkUsers
  apply walkUnion_size (walkBall_size G reg L a)
  intro z _
  exact walkUnion_size (fib z) (fun u _ => walkClosed_size G reg Y u)
theorem mem_walkUsers {f : V → V} (hx : x ∈ Y) (ha : a ∈ walkSupport G Y f L x) :
    x ∈ walkUsers G Y f L a := by
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp ha
  refine mem_biUnion.mpr ⟨f u,walkBall_reverse G m,?_⟩
  rcases mem_insert.mp hu with eq|adj
  · subst u
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,mem_insert_self _ _⟩
  obtain ⟨hy,e⟩ := mem_filter.mp adj
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hy,rfl⟩,
    mem_insert_of_mem (mem_filter.mpr ⟨hx,e.symm⟩)⟩
theorem walkSupport_degree (reg : G.IsRegularOfDegree 7) {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (v : V) :
    (Y.filter fun w => (walkSupport G Y f L v ∩ walkSupport G Y f L w).Nonempty).card ≤
      walkDegree H L := by
  let U := (walkSupport G Y f L v).biUnion (walkUsers G Y f L)
  have sub : (Y.filter fun w => (walkSupport G Y f L v ∩ walkSupport G Y f L w).Nonempty) ⊆ U := by
    intro w hw
    obtain ⟨hy,a,ha⟩ := mem_filter.mp hw
    obtain ⟨hv,m⟩ := mem_inter.mp ha
    exact mem_biUnion.mpr ⟨a,hv,mem_walkUsers G hy m⟩
  refine (card_le_card sub).trans ?_
  have bound : U.card ≤ 8 * 8 ^ L * (8 ^ L * ((7 * H + 1) * 8)) :=
    walkUnion_size (walkSupport_size G reg Y f L v) (fun a _ => walkUsers_size G reg fib L a)
  refine bound.trans_eq ?_
  unfold walkDegree
  rw [two_mul,pow_add]
  ring
end DegreeSevenWalk
end

-- SevenLocal
section
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity
open Finset Real
noncomputable section
namespace DegreeSevenPolar
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem label_eq {Y K : Finset V} {f : V → V} {v u : V} {L : ℕ}
    {x y : V → ℝ} (same : ∀ j ∈ walkSupport G Y f L v, x j = y j)
    (hy : u ∈ Y) (adj : v = u ∨ G.Adj v u) :
    label (weights G K L (f u)) x = label (weights G K L (f u)) y := by
  have hu : u ∈ insert v (neighbors G Y v) :=
    mem_insert.mpr (adj.imp Eq.symm fun e => mem_filter.mpr ⟨hy,e⟩)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ walkBall G L (f u)
  · rw [same j (mem_biUnion.mpr ⟨u,hu,hj⟩)]
  · have neq : j ≠ f u := fun e => hj (e.symm ▸ walkBall_self G L (f u))
    simp [weights, endpoint_outside G K hj,neq]
end DegreeSevenPolar
end
end

-- SevenDependence
section
namespace DegreeSevenIntervals
open Finset
variable {ι : Type*}
variable {V : Type} [DecidableEq V]
def meshBit (S : Finset V) (i : V) : ℚ := if i ∈ S then 1 else 0
theorem meshBit_sum {S Y : Finset V} (sub : S ⊆ Y) :
    (S.card:ℚ) = ∑ i ∈ Y, meshBit S i := by
  simp only [meshBit,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def meshCharge (A W S : Finset V) (i : V) : ℚ :=
  if i ∈ S then
    2*(into G i A:ℚ)-7-(into G i S:ℚ)+2*(into G i W:ℚ)
  else 0
theorem meshCharge_sum {S Y : Finset V} (A W : Finset V) (sub : S ⊆ Y) :
    cost G A W S = ∑ i ∈ Y, meshCharge G A W S i := by
  unfold meshCharge
  rw [sum_ite_mem,inter_eq_right.mpr sub]
  unfold cost isolatedCost arcs
  push_cast
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
variable [Fintype V]
theorem charge_range (reg : G.IsRegularOfDegree 7) {A W S : Finset V}
    (sub : S ⊆ A) (opp : W ⊆ Aᶜ) (i : V) :
    -7 ≤ meshCharge G A W S i ∧ meshCharge G A W S i ≤ 7 := by
  unfold meshCharge
  split
  · have h1 : (into G i A:ℚ) + into G i Aᶜ = 7 := by
      exact_mod_cast degree_split G reg i A
    have h2 : (into G i S:ℚ) ≤ into G i A := by exact_mod_cast into_mono G i sub
    have h3 : (into G i W:ℚ) ≤ into G i Aᶜ := by exact_mod_cast into_mono G i opp
    have h4 : 0 ≤ (into G i W:ℚ) := by positivity
    have h5 : 0 ≤ (into G i S:ℚ) := by positivity
    constructor <;> linarith only [h1,h2,h3,h4,h5]
  · norm_num
end DegreeSevenIntervals
end

-- SevenRealVariance
section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace DegreeSevenVariance
variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem bounded_L2 {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ ω, |f ω| ≤ 7) :
    MemLp f 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable 7
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
theorem sum_integrable (Y : Finset V) (X : V → Ω → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ ω, |X v ω| ≤ 7) :
    Integrable (fun ω => ∑ v ∈ Y, X v ω) μ :=
  integrable_finsetSum Y (fun v hv =>
    (bounded_L2 (hm v hv) (hb v hv)).integrable (by norm_num))
theorem centered_bound {f : Ω → ℝ} (hb : ∀ ω, |f ω| ≤ 7) (ω : Ω) :
    |f ω - ∫ x, f x ∂μ| ≤ 14 := by
  have e := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 7)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at e
  exact (abs_sub _ _).trans ((add_le_add (hb ω) e).trans (by norm_num))
theorem covariance_bound {f g : Ω → ℝ}
    (hf : ∀ ω, |f ω| ≤ 7) (hg : ∀ ω, |g ω| ≤ 7) :
    covariance f g μ ≤ 196 := by
  have e := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (f ω - ∫ x, f x ∂μ)*(g ω - ∫ y, g y ∂μ)) (C := 196)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (centered_bound (μ := μ) hf ω) (centered_bound (μ := μ) hg ω)
        (abs_nonneg _) (by norm_num)).trans (by norm_num))
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at e
  exact (le_abs_self _).trans e
theorem variance_bound (Y : Finset V) (X : V → Ω → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ ω, |X v ω| ≤ 7)
    (near : V → V → Prop) [DecidableRel near] (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter (near v)).card ≤ D)
    (hi : ∀ v ∈ Y, ∀ w ∈ Y, ¬ near v w → IndepFun (X v) (X w) μ) :
    (∫ ω, ((∑ v ∈ Y, X v ω) - ∫ z, ∑ v ∈ Y, X v z ∂μ)^2 ∂μ) ≤
      196 * (D : ℝ) * (Y.card : ℝ) := by
  have l2 (v : V) (hv : v ∈ Y) : MemLp (X v) 2 μ := bounded_L2 (hm v hv) (hb v hv)
  have row (v : V) (hv : v ∈ Y) : ∑ w ∈ Y, covariance (X v) (X w) μ ≤ 196 * (D : ℝ) := by
    calc
      _ ≤ ∑ w ∈ Y, if near v w then (196:ℝ) else 0 := by
        apply sum_le_sum
        intro w hw
        split_ifs with h
        · exact covariance_bound (hb v hv) (hb w hw)
        · exact ((hi v hv w hw h).covariance_eq_zero (l2 v hv) (l2 w hw)).le
      _ = ((Y.filter (near v)).card : ℝ) * 196 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd v hv)) (by norm_num)
  rw [← variance_eq_integral (sum_integrable (μ := μ) Y X hm hb).aemeasurable]
  have eq : (fun ω => ∑ v ∈ Y, X v ω) = (fun ω => ∑ v : Y, X v.val ω) := by
    funext ω
    exact (sum_coe_sort Y (fun v => X v ω)).symm
  rw [eq,variance_fun_sum (X := fun v : Y => X v.val) (fun v => l2 v.val v.property)]
  calc
    _ ≤ ∑ _v : Y, (196:ℝ) * D := by
      apply sum_le_sum
      intro v _
      rw [sum_coe_sort Y (fun w => covariance (X v.val) (X w) μ)]
      exact row v.val v.property
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_comm]
end DegreeSevenVariance
end
end

-- SevenLocalVariance
section
open MeasureTheory ProbabilityTheory Finset DegreeSevenPolar DegreeSevenVariance
noncomputable section
namespace DegreeSevenIntervals
variable {V : Type} [DecidableEq V] [Fintype V]
omit [DecidableEq V] in
theorem measurable_selection {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Finset V}
    (hm : ∀ v, MeasurableSet {x | v ∈ S x}) (H : Finset V → ℝ) :
    Measurable (fun x => H (S x)) := by
  intro U _
  have eq : (fun x => H (S x)) ⁻¹' U =
      ⋃ t : Finset V, {x | S x = t} ∩ { _x : Ω | H t ∈ U} := by
    ext x
    simp
  rw [eq]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.inter _ (MeasurableSet.const _)
  simp only [Finset.ext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun v => (hm v).iff (MeasurableSet.const _))
def fillSupport (B : Finset V) (x : B → ℝ) (j : V) :=
  if hj : j ∈ B then x ⟨j,hj⟩ else 0
omit [Fintype V] in
theorem measurable_fillSupport (B : Finset V) : Measurable (fillSupport B) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ∈ B
  · simp only [fillSupport,dif_pos hj]
    exact measurable_pi_apply _
  · simp only [fillSupport,dif_neg hj]
    exact measurable_const
omit [Fintype V] in
theorem local_factor {B : Finset V} {f : (V → ℝ) → ℝ}
    (h : ∀ x y, (∀ j ∈ B, x j = y j) → f x = f y) :
    (f ∘ fillSupport B) ∘ (fun x : V → ℝ => fun j : B => x j.val) = f := by
  funext x
  apply h
  intro j hj
  simp [fillSupport,hj]
theorem local_independence {B C : Finset V} {f g : (V → ℝ) → ℝ}
    (disj : Disjoint B C) (fm : Measurable f) (gm : Measurable g)
    (fl : ∀ x y, (∀ j ∈ B, x j = y j) → f x = f y)
    (gl : ∀ x y, (∀ j ∈ C, x j = y j) → g x = g y) :
    IndepFun f g (law V) := by
  have a : iIndepFun (fun (j : V) (x : V → ℝ) => x j) (law V) :=
    iIndepFun_pi (μ := fun _ : V => normal) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have b := a.indepFun_finset B C disj (fun j => measurable_pi_apply j)
  have c := b.comp (fm.comp (measurable_fillSupport B)) (gm.comp (measurable_fillSupport C))
  rw [local_factor fl,local_factor gl] at c
  exact c
theorem local_sum_variance (Y : Finset V) (B : V → Finset V) (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter fun w => ¬ Disjoint (B v) (B w)).card ≤ D)
    (X : V → (V → ℝ) → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ x, |X v x| ≤ 7)
    (hl : ∀ v ∈ Y, ∀ x y, (∀ j ∈ B v, x j = y j) → X v x = X v y) :
    secondMoment (law V) (fun x => ∑ v ∈ Y, X v x) ≤ 196 * (D:ℝ) * (Y.card:ℝ) := by
  apply variance_bound Y X hm hb (fun v w => ¬ Disjoint (B v) (B w)) D hd
  intro v hv w hw disj
  exact local_independence (not_not.mp disj) (hm v hv) (hm w hw) (hl v hv) (hl w hw)
theorem local_variance (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 7) {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    (S : (V → ℝ) → Finset V) (hs : ∀ x, S x ⊆ Y)
    (hm : ∀ v, MeasurableSet {x | v ∈ S x})
    (B : V → Finset V) (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter fun w => ¬ Disjoint (B v) (B w)).card ≤ D)
    (hl : ∀ v ∈ Y, ∀ x y, (∀ j ∈ B v, x j = y j) → ∀ w ∈ Y,
      (v = w ∨ G.Adj v w) → (w ∈ S x ↔ w ∈ S y)) :
    (Measurable (fun x => (cost G A W (S x) : ℝ)) ∧
      Measurable (fun x => ((S x).card : ℝ))) ∧
    secondMoment (law V) (fun x => (cost G A W (S x) : ℝ)) ≤ 196 * (D:ℝ) * (Y.card:ℝ) ∧
    secondMoment (law V) (fun x => ((S x).card : ℝ)) ≤ 196 * (D:ℝ) * (Y.card:ℝ) := by
  refine ⟨⟨measurable_selection hm (fun s => (cost G A W s : ℝ)),
    measurable_selection hm (fun s => (s.card:ℝ))⟩, ?_, ?_⟩
  · let X := fun v x => (meshCharge G A W (S x) v : ℝ)
    have eq : (fun x => (cost G A W (S x):ℝ)) = (fun x => ∑ v ∈ Y, X v x) := by
      funext x
      rw [meshCharge_sum G A W (hs x),Rat.cast_sum]
    rw [eq]
    refine local_sum_variance Y B D hd X
      (fun v _ => measurable_selection hm (fun s => (meshCharge G A W s v:ℝ))) ?_ ?_
    · intro v _ x
      apply abs_le.mpr
      unfold X
      exact_mod_cast charge_range G reg ((hs x).trans sub) opp v
    · intro v hv x y same
      have m := hl v hv x y same v hv (Or.inl rfl)
      have e : (S x).filter (G.Adj v) = (S y).filter (G.Adj v) := by
        ext w
        simp only [mem_filter]
        exact ⟨fun a => ⟨(hl v hv x y same w (hs x a.1) (Or.inr a.2)).mp a.1,a.2⟩,
          fun a => ⟨(hl v hv x y same w (hs y a.1) (Or.inr a.2)).mpr a.1,a.2⟩⟩
      simp only [X,meshCharge,m,into,e]
  · let X := fun v x => (meshBit (S x) v : ℝ)
    have eq : (fun x => ((S x).card:ℝ)) = (fun x => ∑ v ∈ Y, X v x) := by
      funext x
      have cast := congrArg (fun q : ℚ => (q:ℝ)) (meshBit_sum (hs x))
      simpa only [Rat.cast_natCast,Rat.cast_sum] using cast
    rw [eq]
    refine local_sum_variance Y B D hd X
      (fun v _ => measurable_selection hm (fun s => (meshBit s v:ℝ))) ?_ ?_
    · intro v _ x
      unfold X meshBit
      split <;> norm_num
    · intro v hv x y same
      simp only [X,meshBit,hl v hv x y same v hv (Or.inl rfl)]
end DegreeSevenIntervals
end
end

-- SevenBasic
section
open Finset MeasureTheory DegreeSevenIntervals DegreeSevenWalk
noncomputable section
namespace DegreeSevenPolar
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem near_bound (reg : G.IsRegularOfDegree 7) {Y : Finset V} {H : ℕ} {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (v : V) :
    (Y.filter fun w => ¬ Disjoint (walkSupport G Y f L v) (walkSupport G Y f L w)).card ≤
      walkDegree H L := by
  refine (card_le_card ?_).trans (walkSupport_degree G reg fib L v)
  intro w ww
  obtain ⟨hy,h⟩ := mem_filter.mp ww
  refine mem_filter.mpr ⟨hy,?_⟩
  obtain ⟨a,hv,hw⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨a,mem_inter.mpr ⟨hv,hw⟩⟩
end DegreeSevenPolar
end
end

-- SevenStarMesh
section
namespace DegreeSevenIntervals
open MeasureTheory Finset DegreeSevenCertificate DegreeSevenNormal
open DegreeSevenFirst (gain)
section Comparison
variable {ι : Type*}
def TailMean (p q N E t : ℚ) (m : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ (DegreeSevenFirst.K:ℝ) ∧
    (∀ v : ℚ, 0 ≤ v → v ≤ 2 → c - (v:ℝ)*q ≤ (gain v:ℝ)) ∧
    m ≤ (p:ℝ)*N + c*E + (t:ℝ)/2000000
def ChordMean [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (p t N : ℚ) (m : ℝ) : Prop :=
  ∃ (u v : Witness) (su sv : ι → ℚ) (θ : ℚ),
    u ∈ grid ∧ v ∈ grid ∧
    (∀ i ∈ edges, Cell u (ij i) (su i)) ∧
    (∀ i ∈ edges, Cell v (ij i) (sv i)) ∧
    0 ≤ θ ∧ θ ≤ 1 ∧ p = (1-θ)*u.quantile+θ*v.quantile ∧
    m ≤ ((p*N+(1-θ)*sampleSum u edges ij su+θ*sampleSum v edges ij sv+
      t/1000000+(76/1000000)*(2*(edges.card:ℚ))+(268/1000000)*t : ℚ):ℝ)
def StarMeanAt [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (p t N : ℚ) (m : ℝ) : Prop :=
  (p ≤ 1/5 → TailMean p p N (omegaSum edges ij) t m) ∧
  (1/5 ≤ p → p ≤ 68/100 → ChordMean edges ij p t N m) ∧
  (68/100 ≤ p → TailMean p (1-p) N (omegaSum edges ij) t m)
def StarFit [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (p t N a : ℚ) : Prop :=
  (0 ≤ p → p ≤ 1/5 →
    ∃ k : ℚ, 0 ≤ k ∧ k-(4/5)*p ≤ gain (4/5) ∧ k-2*p ≤ gain 2 ∧
      a ≤ p*N+k*omegaSum edges ij+t/1000000) ∧
  (1/5 ≤ p → p ≤ 68/100 → ChordComparison edges ij p t N (t/1000000) a) ∧
  (68/100 ≤ p → p ≤ 1 →
    ∃ k : ℚ, 0 ≤ k ∧ k-(2/5)*(1-p) ≤ gain (2/5) ∧
      a ≤ p*N+k*omegaSum edges ij+t/1000000)
theorem round_tail {p q N E t a : ℚ} {m : ℝ}
    (nonneg : 0 ≤ E) (cap : E ≤ 5*t/2) (le : (a:ℝ) ≤ m)
    (bound : TailMean p q N E t m) :
    ∃ k : ℚ, 0 ≤ k ∧ (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*q ≤ gain v) ∧
      a ≤ p*N+k*E+t/1000000 := by
  obtain ⟨c,hc,hc',env,mean⟩ := bound
  obtain ⟨k,hk,_,hkq,loss⟩ := round_coeff hc hc' env
  refine ⟨k,hk,hkq,?_⟩
  have hp : 0 ≤ (E:ℝ) := by exact_mod_cast nonneg
  have hs : (E:ℝ) ≤ 5*(t:ℝ)/2 := by exact_mod_cast cap
  have err := mul_le_mul_of_nonneg_right loss hp
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  linarith only [le,mean,hp,hs,err]
theorem fit_from_mean [DegreeSevenCertificate.Prices] {edges : Finset ι} {ij : ι → Kind × Kind}
    {p t N a : ℚ} {m : ℝ}
    (nonneg : 0 ≤ omegaSum edges ij) (cap : omegaSum edges ij ≤ 5*t/2)
    (le : (a:ℝ) ≤ m) (bound : StarMeanAt edges ij p t N m) :
    StarFit edges ij p t N a := by
  refine ⟨?_,?_,?_⟩
  · intro _ h
    obtain ⟨k,hk,env,c⟩ := round_tail nonneg cap le (bound.1 h)
    exact ⟨k,hk,env (4/5) (by norm_num) (by norm_num),env 2 (by norm_num) le_rfl,c⟩
  · intro h h'
    obtain ⟨u,v,su,sv,θ,hu,hv,tu,tv,l,r,e,c⟩ := bound.2.1 h h'
    exact ⟨u,v,su,sv,θ,hu,hv,tu,tv,l,r,e,(Rat.cast_le (K:=ℝ)).mp (le.trans c)⟩
  · intro h _
    obtain ⟨k,hk,env,c⟩ := round_tail nonneg cap le (bound.2.2 h)
    exact ⟨k,hk,env (2/5) (by norm_num) (by norm_num),c⟩
theorem mesh_cells [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (kinds : ∀ e ∈ edges, ij e ∈ typePairs) (w : Witness) (hw : w ∈ grid) :
    ∃ s : ι → ℚ, ∀ e ∈ edges, Cell w (ij e) (s e) := by
  classical
  have all (e : ι) : ∃ a : ℚ, e ∈ edges → Cell w (ij e) a := by
    by_cases he : e ∈ edges
    · obtain ⟨a,h⟩ := cell_exists w hw (ij e) (kinds e he)
      exact ⟨a,fun _ => h⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose s hs using all
  exact ⟨s,hs⟩
theorem grid_extremes : ∃ u v : Witness,
    u ∈ grid ∧ v ∈ grid ∧ u.quantile = 1/5 ∧ v.quantile = 68/100 := by
  have ends : 200 ∈ gridP ∧ 680 ∈ gridP := by decide +kernel
  rw [← coverage.2.2.1] at ends
  obtain ⟨u,hu,pu⟩ := List.mem_map.mp ends.1
  obtain ⟨v,hv,pv⟩ := List.mem_map.mp ends.2
  exact ⟨u,v,hu,hv,by norm_num [Witness.quantile,pu],by norm_num [Witness.quantile,pv]⟩
theorem empty_fit [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (kinds : ∀ e ∈ edges, ij e ∈ typePairs) (p t N : ℚ) :
    ∃ a : ℚ, StarFit edges ij p t N a := by
  obtain ⟨u,v,hu,hv,pu,pv⟩ := grid_extremes
  obtain ⟨su,tu⟩ := mesh_cells edges ij kinds u hu
  obtain ⟨sv,tv⟩ := mesh_cells edges ij kinds v hv
  let θ := (p-1/5)/(68/100-1/5)
  let a := min (p*N+t/1000000)
    (p*N+(1-θ)*sampleSum u edges ij su+θ*sampleSum v edges ij sv+
      t/1000000+(76/1000000)*(2*(edges.card:ℚ))+(268/1000000)*t)
  have cost : a ≤ p*N+0*omegaSum edges ij+t/1000000 := by
    rw [zero_mul,add_zero]
    exact min_le_left _ _
  have g (q w : ℚ) (hq : 0 ≤ q) (hw : 0 ≤ w) : 0-w*q ≤ gain w :=
    le_trans (sub_nonpos.mpr (mul_nonneg hw hq)) (gain_nonneg hw)
  refine ⟨a,?_,?_,?_⟩
  · intro lo _
    exact ⟨0,le_rfl,g p _ lo (by norm_num),g p _ lo (by norm_num),cost⟩
  · intro l h
    refine ⟨u,v,su,sv,θ,hu,hv,tu,tv,?_,?_,?_,min_le_right _ _⟩
    · exact div_nonneg (sub_nonneg.mpr l) (by norm_num)
    · apply (div_le_iff₀ (by norm_num : (0:ℚ) < 68/100-1/5)).2
      linarith only [h]
    · rw [pu,pv]
      unfold θ
      ring
  · intro _ hi
    exact ⟨0,le_rfl,g _ _ (sub_nonneg.mpr hi) (by norm_num),cost⟩
theorem extend_fit [DegreeSevenCertificate.Prices] (edges : Finset ι) (ij : ι → Kind × Kind)
    (kinds : ∀ e ∈ edges, ij e ∈ typePairs) (n : ℕ)
    (p c : ℕ → ℚ) (t N : ℚ)
    (h : ∀ j, j ≤ n → StarFit edges ij (p j) t N (c j)) :
    ∃ actual : ℚ → ℚ, (∀ q, StarFit edges ij q t N (actual q)) ∧
      ∀ j, j ≤ n → c j ≤ actual (p j) := by
  classical
  have each (q : ℚ) : ∃ a : ℚ, StarFit edges ij q t N a ∧
      ∀ j, j ≤ n → p j = q → c j ≤ a := by
    let T := (range (n+1)).filter (fun j => p j = q)
    have inT (j : ℕ) : j ∈ T ↔ j ≤ n ∧ p j = q := by
      simp only [T,mem_filter,mem_range,Nat.lt_succ_iff]
    by_cases ne : T.Nonempty
    · obtain ⟨i,hi,mx⟩ := Finset.exists_max_image T c ne
      obtain ⟨le,eq⟩ := (inT i).mp hi
      exact ⟨c i,eq ▸ h i le,fun j hj e => mx j ((inT j).mpr ⟨hj,e⟩)⟩
    · obtain ⟨a,ha⟩ := empty_fit edges ij kinds q t N
      exact ⟨a,ha,fun j hj e => (ne ⟨j,(inT j).mpr ⟨hj,e⟩⟩).elim⟩
  choose actual hactual using each
  exact ⟨actual,fun q => (hactual q).1,fun j hj => (hactual (p j)).2 j hj rfl⟩
end Comparison
section Graph
variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  {Ω : Type*} [MeasurableSpace Ω]
structure StarMeshData [DegreeSevenCertificate.Prices] (A Y W K : Finset V) (n t : ℕ) (p : ℕ → ℚ)
    (μ : Measure Ω) (M : Ω → ℕ → Finset V) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  large : 10^20*((n:ℝ)+1)*D < (t:ℝ)
  params : ∀ j, j ≤ n → 0 ≤ p j ∧ p j ≤ 1
  chains : ∀ᵐ ω ∂μ, M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1)
  meas : ∀ j, j ≤ n → Measurable (realCost G A W M j) ∧ Measurable (realSize M j)
  comparison : ∀ j, j ≤ n →
    StarMeanAt (starEdges G K) (starKinds (vertexKind G A Y W K))
      (p j) t (cost G A W Y) (∫ ω, realCost G A W M j ω ∂μ)
  growth : ∀ j, j < n → (∫ ω, realSize M (j+1) ω ∂μ) ≤
    (∫ ω, realSize M j ω ∂μ) + (t:ℝ)/1000000000
  variance : ∀ j, j ≤ n → secondMoment μ (realCost G A W M j) ≤ D*t ∧
    secondMoment μ (realSize M j) ≤ D*t
omit [Fintype V] [DecidableEq V] in
theorem loosen_mesh {A Y W : Finset V} {n : ℕ} {f g : ℕ → ℚ} {ε δ : ℚ}
    (mesh : Mesh G A Y W n f ε) (target : ∀ j, j ≤ n → f j ≤ g j)
    (budget : ε ≤ δ) : Mesh G A Y W n g δ := by
  obtain ⟨I,M,μ,ν,τ,k,ne,chains,means,growth,ht,hk,hc,v⟩ := mesh
  exact ⟨I,M,μ,ν,τ,k,ne,chains,fun j hj => (means j hj).trans (target j hj),
    growth,ht,hk,hc.trans budget,v⟩
theorem local_star_of_mesh [DegreeSevenCertificate.Prices] (reg : G.IsRegularOfDegree 7)
    {A Y W K : Finset V} {n t : ℕ} {p : ℕ → ℚ}
    (small : Y.card ≤ t) (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : Ω → ℕ → Finset V} {D : ℝ} (data : StarMeshData G A Y W K n t p μ M D) :
    LocalStar G A Y W K t := by
  classical
  let edges := starEdges G K
  let ij := starKinds (vertexKind G A Y W K)
  let N := cost G A W Y
  let mean (j : ℕ) := ∫ ω, realCost G A W M j ω ∂μ
  have ht : 0 < (t:ℝ) := lt_of_le_of_lt
    (mul_nonneg (by positivity) data.nonneg) data.large
  obtain ⟨kinds,sz,ex,flags,high⟩ :=
    star_incidence G reg small core (vertexKind_typed G reg A Y W K sub core)
  have er : 0 ≤ omegaSum edges ij ∧ omegaSum edges ij ≤ 5*(t:ℚ)/2 := by
    unfold edges ij
    rw [ex]
    exact subset_excess_range G reg core small
  have lower (j : ℕ) : ∃ a : ℚ, (a:ℝ) ≤ mean j ∧ mean j ≤ (a:ℝ)+(t:ℝ)/40000000 := by
    obtain ⟨a,ha,le⟩ := exists_rat_btwn
      (sub_lt_self (mean j) (by positivity : 0 < (t:ℝ)/40000000))
    exact ⟨a,le.le,by linarith only [ha]⟩
  choose c hc using lower
  have fit (j : ℕ) (hj : j ≤ n) :
      StarFit edges ij (p j) t N (c j) :=
    fit_from_mean er.1 er.2 (hc j).1 (data.comparison j hj)
  obtain ⟨actual,fits,dom⟩ := extend_fit edges ij kinds n p c t N fit
  have d : RealMeshData G A Y W n t c μ M D :=
    ⟨data.chains,data.meas,fun j _ => (hc j).2,data.growth,data.variance⟩
  have mesh := real_mesh G μ d data.nonneg data.large
  refine ⟨edges,ij,actual,sz,ex,flags,high,
      fun q => (fits q).1,fun q => (fits q).2.1,fun q => (fits q).2.2,
      n,p,data.params,?_⟩
  apply loosen_mesh G mesh
  · intro j hj
    linarith only [dom j hj,Nat.cast_nonneg (α:=ℚ) t]
  · linarith only [Nat.cast_nonneg (α:=ℚ) t]
def HasStarMesh [DegreeSevenCertificate.Prices] (A Y W K : Finset V) (t : ℕ) : Prop :=
  ∃ (Ξ : Type) (_m : MeasurableSpace Ξ) (μ : Measure Ξ),
    IsProbabilityMeasure μ ∧
    ∃ (M : Ξ → ℕ → Finset V) (n : ℕ) (p : ℕ → ℚ) (D : ℝ),
      StarMeshData G A Y W K n t p μ M D
def StarMeshLaw [DegreeSevenCertificate.Prices] : Prop :=
  ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V) (t : ℕ), T ≤ t → Y.card ≤ t →
      Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
      (∀ v ∈ Y, 4 ≤ into G v A + into G v W) →
      HasStarMesh G A Y W K t
theorem star_of_real_mesh [DegreeSevenCertificate.Prices] (h : StarMeshLaw) : StarLaw := by
  obtain ⟨T,law⟩ := h
  refine ⟨T,?_⟩
  intro U _ _ H _ reg A Y W K t big small sub opp core charge
  obtain ⟨Ξ,m,μ,prob,M,n,p,D,data⟩ :=
    law U H reg A Y W K t big small sub opp core charge
  let _ : MeasurableSpace Ξ := m
  let _ : IsProbabilityMeasure μ := prob
  exact local_star_of_mesh H reg small sub core μ data
end Graph
end DegreeSevenIntervals
end

-- SevenModified
section
open DegreeSevenPolar DegreeSevenIntervals DegreeSevenWalk DegreeSevenDeletion
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
def param (j : ℕ) : ℚ := (j:ℚ)/100000000000
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def level (A Y W K : Finset V) (p : ℚ) (v : V) : ℚ :=
  if v ∈ K then cutoff (into G v K) (typeLabel G A Y W K v) p else p
def initial (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) : Finset V := by
  classical
  exact Y.filter (fun u => chosen (level G A Y W K p u) (label (weights G K L (f u)) x))
def finalSet (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) : Finset V :=
  updated G K (vertexRule G A Y W K) (pick G Y K L f p x) (initial G A Y W K L f p x)
def chain (A Y W K : Finset V) (L : ℕ) (f : V → V) (x : V → ℝ) (j : ℕ) :=
  finalSet G A Y W K L f (param j) x
variable {A Y W K : Finset V} {L : ℕ} {f : V → V} {p q : ℚ} {x : V → ℝ} {u : V}
theorem mem_initial :
    u ∈ initial G A Y W K L f p x ↔
      u ∈ Y ∧ chosen (level G A Y W K p u) (label (weights G K L (f u)) x) := by
  classical
  exact mem_filter
omit [Fintype V] in
theorem level_range (A Y W K : Finset V) (lp : 0 ≤ p) (up : p ≤ 1) (v : V) :
    p ≤ level G A Y W K p v ∧ level G A Y W K p v ≤ 1 := by
  unfold level
  split
  · exact (cutoff_range _ _ lp up).2
  · exact ⟨le_rfl,up⟩
omit [Fintype V] in
theorem level_slope (A Y W K : Finset V) (pq : p ≤ q) (v : V) :
    level G A Y W K p v ≤ level G A Y W K q v ∧
    level G A Y W K q v - level G A Y W K p v ≤ 11/4*(q-p) := by
  unfold level
  split
  · exact ⟨cutoff_monotone _ _ pq,(cutoff_slope _ _ pq).2⟩
  · exact ⟨pq, by linarith only [pq]⟩
theorem measurable_initial (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (u : V) :
    MeasurableSet {x | u ∈ initial G A Y W K L f p x} := by
  simp only [mem_initial,chosen,Set.ofPred_and,Set.ofPred_or]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).union (measurableSet_le (meas_label _) measurable_const)))
theorem initial_prob (A W : Finset V) (core : IsTwoCore G Y K) (pos : 0 < L)
    (f : V → V) (lp : 0 ≤ p) (up : p ≤ 1) (v : V) (hv : v ∈ Y) :
    (law V).real {x | v ∈ initial G A Y W K L f p x} = (level G A Y W K p v:ℝ) := by
  simp only [mem_initial,hv,true_and]
  obtain ⟨a,b⟩ := level_range G A Y W K lp up v
  exact chosen_prob (weights_unit G core pos _) (lp.trans a) b
theorem initial_subset (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) :
    initial G A Y W K L f p x ⊆ Y := fun _ h => ((mem_initial G).mp h).1
theorem final_subset (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) :
    finalSet G A Y W K L f p x ⊆ Y :=
  (filter_subset _ _).trans (initial_subset G A Y W K L f p x)
theorem base_sub_initial (A Y W K : Finset V) (L : ℕ) (f : V → V)
    (lp : 0 ≤ p) (up : p ≤ 1) (x : V → ℝ) :
    pick G Y K L f p x ⊆ initial G A Y W K L f p x := by
  intro u h
  obtain ⟨hy,s⟩ := (mem_pick G).mp h
  exact (mem_initial G).mpr ⟨hy,chosen_mono (level_range G A Y W K lp up u).1 s⟩
theorem final_mono (A Y W K : Finset V) (L : ℕ) (f : V → V) (pq : p ≤ q) (x : V → ℝ) :
    finalSet G A Y W K L f p x ⊆ finalSet G A Y W K L f q x := by
  apply updated_nested
  · intro u h
    obtain ⟨hy,s⟩ := (mem_pick G).mp h
    exact (mem_pick G).mpr ⟨hy,chosen_mono pq s⟩
  · intro u h
    obtain ⟨hy,s⟩ := (mem_initial G).mp h
    exact (mem_initial G).mpr ⟨hy,chosen_mono (level_slope G A Y W K pq u).1 s⟩
theorem outside (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ)
    (h : p ≤ 1/5 ∨ 68/100 ≤ p) :
    initial G A Y W K L f p = pick G Y K L f p := by
  have tp : taper p = 0 := by
    unfold taper
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases h with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  funext x
  ext v
  simp [mem_initial,mem_pick,level,cutoff,tp]
end DegreeSevenModified
end
end

-- SevenCentered
section
open DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar DegreeSevenCertificate
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def offset (A Y W K : Finset V) (p : ℚ) (v : V) : ℝ :=
  (cutoff (into G v K) (typeLabel G A Y W K v) p : ℝ) - (p : ℝ)
def deterministic (A Y W K : Finset V) (p : ℚ) (v : V) : ℝ :=
  starOffset G A Y W K v * offset G A Y W K p v
def coreStar (A Y W K : Finset V) (L : ℕ) (p : ℚ) (v : V) (x : V → ℝ) : ℝ := by
  classical
  let selected := fun u => chosen (level G A Y W K p u) (label (weights G K L u) x)
  let n := ((DegreeSevenWalk.neighbors G K v).filter selected).card
  let b := chosen p (label (weights G K L v) x)
  exact ↑(DegreeSevenDeletion.upper (vertexRule G A Y W K v) (into G v K) n
    (decide b) (decide (selected v)) : ℤ)
def coreMean (A Y W K : Finset V) (L : ℕ) (p : ℚ) (v : V) : ℝ :=
  ∫ x, coreStar G A Y W K L p v x ∂law V
variable {A Y W K : Finset V} {f : V → V} {p : ℚ} {L H : ℕ}
omit [Fintype V] in
theorem level_flag (A Y W K : Finset V) (p : ℚ) (v : V) (flag : 0 < into G v (Y \ K)) :
    level G A Y W K p v = p := by
  simp [level,typeLabel_flag G A Y W K v flag,cutoff,coefficient_flag]
omit [Fintype V] in
theorem level_follow (A W : Finset V) (hf : TreeLabels G K Y f)
    (p : ℚ) (v : V) (hv : v ∈ Y) : level G A Y W K p (f v) = level G A Y W K p v := by
  by_cases hk : v ∈ K
  · rw [hf.fixed v hk]
  by_cases fk : f v ∈ K
  · obtain ⟨z,hz,adj⟩ := hf.flags v hv hk fk
    have flag : 0 < into G (f v) (Y \ K) := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,adj⟩⟩
    rw [level_flag G A Y W K p (f v) flag]
    simp [level,hk]
  · simp [level,hk,fk]
theorem initial_follow (A W : Finset V) (hf : TreeLabels G K Y f)
    (L : ℕ) (p : ℚ) (x : V → ℝ) (v : V) (hv : v ∈ Y) :
    v ∈ initial G A Y W K L f p x ↔ f v ∈ initial G A Y W K L f p x := by
  simp only [mem_initial,hv,hf.maps v hv,hf.idem v hv,level_follow G A W hf p v hv]
theorem coreStar_eq (A W : Finset V) (ky : K ⊆ Y) (hf : TreeLabels G K Y f)
    (L : ℕ) (p : ℚ) (v : V) (hv : v ∈ K) (x : V → ℝ) :
    starUpper G A Y W K (pick G Y K L f p x) (initial G A Y W K L f p x) v =
      coreStar G A Y W K L p v x := by
  classical
  have counts : into G v (K ∩ initial G A Y W K L f p x) =
      ((DegreeSevenWalk.neighbors G K v).filter (fun u =>
        chosen (level G A Y W K p u) (label (weights G K L u) x))).card := by
    unfold into
    congr 1
    ext u
    by_cases hu : u ∈ K
    · simp [DegreeSevenWalk.neighbors,mem_initial,hu,ky hu,hf.fixed u hu,and_comm]
    · simp [DegreeSevenWalk.neighbors,hu]
  unfold starUpper coreStar
  dsimp only
  simp only [counts,mem_pick,mem_initial,hf.fixed v hv,ky hv,true_and]
theorem centered_mean (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W) (pos : 0 < L)
    (hf : TreeLabels G K Y f) (hpos : 0 < H) (err : H * treeError G K Y f ≤ 2 * Y.card)
    (lp : 0 ≤ p) (up : p ≤ 1) :
    (∫ x, (cost G A W (finalSet G A Y W K L f p x) : ℝ) ∂law V) ≤
      (p:ℝ) * (cost G A W Y : ℝ) +
        (∑ v ∈ K, (coreMean G A Y W K L p v + deterministic G A Y W K p v)) +
          (Y.card : ℝ) / H := by
  have marg : ∀ v ∈ Y, (law V).real {x | v ∈ initial G A Y W K L f p x} =
      (p:ℝ) + (if v ∈ K then offset G A Y W K p v else 0) := by
    intro v hv
    rw [initial_prob G A W core pos f lp up v hv]
    by_cases h : v ∈ K <;> simp [offset,level,h]
  have flags : ∀ v ∈ K, 0 < into G v (Y \ K) → offset G A Y W K p v = 0 := by
    intro v _ h
    simp [offset,typeLabel_flag G A Y W K v h,cutoff,coefficient_flag]
  have bound := star_mean G (law V) (pick G Y K L f p) (initial G A Y W K L f p)
    A W f (offset G A Y W K p) sub core.1 charge hpos err
    (initial_subset G A Y W K L f p) (base_sub_initial G A Y W K L f lp up)
    (initial_follow G A W hf L p) (fun v _ => measurable_pick G Y K L f p v)
    (fun v _ => measurable_initial G A Y W K L f p v)
    (pick_prob G core pos f lp up) marg flags
  refine bound.trans_eq ?_
  refine congrArg (· + (Y.card:ℝ)/H) (congrArg ((p:ℝ) * (cost G A W Y:ℝ) + ·)
    (sum_congr rfl fun v hv => ?_))
  simp only [coreStar_eq G A W core.1 hf L p v hv,coreMean,deterministic]
end DegreeSevenModified
end
end

-- SevenStarBracket
section
open DegreeSevenCertificate DegreeSevenIntervals DegreeSevenDeletion
namespace DegreeSevenModified
def GridPiece (a b : ℚ) : Prop :=
  (1/5 ≤ a ∧ b ≤ 28/100 ∧ b-a = 2/1000) ∨
  (28/100 ≤ a ∧ b ≤ 52/100 ∧ b-a = 6/1000) ∨
  (52/100 ≤ a ∧ b ≤ 68/100 ∧ b-a = 6/1000)
structure Bracket (p : ℚ) (u v : Witness) (θ : ℚ) : Prop where
  lower : u ∈ grid
  upper : v ∈ grid
  piece : GridPiece u.quantile v.quantile
  left : u.quantile ≤ p
  right : p ≤ v.quantile
  nonneg : 0 ≤ θ
  cap : θ ≤ 1
  mix : p = (1-θ)*u.quantile + θ*v.quantile
private theorem unit_cover (m : ℕ) (x : ℚ) (pos : 0 < m)
    (lo : 0 ≤ x) (hi : x ≤ m) :
    ∃ i : ℕ, i < m ∧ (i:ℚ) ≤ x ∧ x ≤ (i:ℚ)+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m:ℚ) ≤ x
    · exact ⟨m,by omega,h,by simpa only [Nat.cast_add,Nat.cast_one] using hi⟩
    have pm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp [lo] at h)
    obtain ⟨i,lt,il,iu⟩ := ih pm (le_of_not_ge h)
    exact ⟨i,by omega,il,iu⟩
private theorem from_grid {k : ℕ} (mem : k ∈ gridP) :
    ∃ u ∈ grid, u.quantile = (k:ℚ)/1000 := by
  rw [← coverage.2.2.1] at mem
  obtain ⟨u,hu,pu⟩ := List.mem_map.mp mem
  exact ⟨u,hu,by rw [Witness.quantile,pu]⟩
private theorem wide_node {i : ℕ} (hi : i ≤ 66) :
    ∃ w ∈ grid, w.quantile = (280+6*(i:ℚ))/1000 := by
  have mem : 280 + 6*i ∈ gridP :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩))))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using from_grid mem
private theorem fine_node {i : ℕ} (hi : i ≤ 40) :
    ∃ w ∈ grid, w.quantile = (200+2*(i:ℚ))/1000 := by
  have mem : 200 + 2*i ∈ gridP := by
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩))))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using from_grid mem
theorem adjacent_witnesses {p : ℚ} (lo : 1/5 ≤ p) (hi : p ≤ 68/100) :
    ∃ u v : Witness, u ∈ grid ∧ v ∈ grid ∧ GridPiece u.quantile v.quantile ∧
      u.quantile ≤ p ∧ p ≤ v.quantile := by
  by_cases h : p ≤ 28/100
  · obtain ⟨i,lt,l,r⟩ := unit_cover 40 ((1000*p-200)/2) (by decide) (by linarith)
      (by norm_num; linarith)
    obtain ⟨u,hu,eu⟩ := fine_node lt.le
    obtain ⟨v,hv,ev⟩ := fine_node (show i+1 ≤ 40 by omega)
    have il : (i:ℚ) ≤ 39 := by exact_mod_cast (show i ≤ 39 by omega)
    refine ⟨u,v,hu,hv,Or.inl ⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp only [eu,ev,Nat.cast_add,Nat.cast_one] <;>
      linarith only [l,r,il,Nat.cast_nonneg (α:=ℚ) i]
  · by_cases tail : 676/1000 ≤ p
    · obtain ⟨u,hu,eu⟩ := from_grid (k:=674) (by decide +kernel)
      obtain ⟨v,hv,ev⟩ := from_grid (k:=680) (by decide +kernel)
      refine ⟨u,v,hu,hv,Or.inr (Or.inr ⟨?_,?_,?_⟩),?_,?_⟩ <;>
        norm_num at eu ev <;> linarith
    obtain ⟨i,lt,l,r⟩ := unit_cover 66 ((1000*p-280)/6) (by decide) (by linarith)
      (by norm_num; linarith)
    obtain ⟨u,hu,eu⟩ := wide_node lt.le
    obtain ⟨v,hv,ev⟩ := wide_node (show i+1 ≤ 66 by omega)
    have il : (i:ℚ) ≤ 65 := by exact_mod_cast (show i ≤ 65 by omega)
    refine ⟨u,v,hu,hv,Or.inr ?_,?_,?_⟩
    · by_cases split : i < 40
      · have is : (i:ℚ) ≤ 39 := by exact_mod_cast (show i ≤ 39 by omega)
        refine Or.inl ⟨?_,?_,?_⟩ <;> simp only [eu,ev,Nat.cast_add,Nat.cast_one] <;>
          linarith only [is,Nat.cast_nonneg (α:=ℚ) i]
      · have is : 40 ≤ (i:ℚ) := by exact_mod_cast (show 40 ≤ i by omega)
        refine Or.inr ⟨?_,?_,?_⟩ <;> simp only [eu,ev,Nat.cast_add,Nat.cast_one] <;>
          linarith only [is,il]
    · linarith only [eu,l]
    · push_cast at ev
      linarith only [ev,r]
theorem grid_bracket {p : ℚ} (lo : 1/5 ≤ p) (hi : p ≤ 68/100) :
    ∃ u v : Witness, ∃ θ : ℚ, Bracket p u v θ := by
  obtain ⟨u,v,hu,hv,piece,l,r⟩ := adjacent_witnesses lo hi
  have h : 0 < v.quantile-u.quantile := by
    rcases piece with h|h|h <;> rw [h.2.2] <;> norm_num
  refine ⟨u,v,(p-u.quantile)/(v.quantile-u.quantile),hu,hv,piece,l,r,
    div_nonneg (sub_nonneg.mpr l) h.le,(div_le_iff₀ h).mpr (by linarith only [r]),?_⟩
  field_simp
  ring
private theorem taper_rising {p : ℚ} (lo : 1/5 ≤ p) (hi : p ≤ 28/100) :
    taper p = (p-20/100)/(8/100) := by
  unfold taper
  rw [min_eq_left (by linarith : (p-20/100)/(8/100) ≤ (68/100-p)/(16/100)),
      min_eq_right (by linarith),max_eq_right (by linarith)]
private theorem taper_plateau {p : ℚ} (lo : 28/100 ≤ p) (hi : p ≤ 52/100) :
    taper p = 1 := by
  unfold taper
  rw [min_eq_left (le_min (by linarith) (by linarith)),max_eq_right (by norm_num)]
private theorem taper_falling {p : ℚ} (lo : 52/100 ≤ p) (hi : p ≤ 68/100) :
    taper p = (68/100-p)/(16/100) := by
  unfold taper
  rw [min_eq_right (by linarith : (68/100-p)/(16/100) ≤ (p-20/100)/(8/100)),
      min_eq_right (by linarith),max_eq_right (by linarith)]
variable {u v : Witness} {p θ : ℚ}
theorem Bracket.taper_mix (b : Bracket p u v θ) :
    taper p = (1-θ)*taper u.quantile + θ*taper v.quantile := by
  have l := b.left
  have r := b.right
  have h := l.trans r
  rcases b.piece with ⟨lo,hi,_⟩ | ⟨lo,hi,_⟩ | ⟨lo,hi,_⟩
  · rw [taper_rising (lo.trans l) (r.trans hi),taper_rising lo (h.trans hi),
        taper_rising (lo.trans h) hi,b.mix]
    ring
  · rw [taper_plateau (lo.trans l) (r.trans hi),taper_plateau lo (h.trans hi),
        taper_plateau (lo.trans h) hi]
    ring
  · rw [taper_falling (lo.trans l) (r.trans hi),taper_falling lo (h.trans hi),
        taper_falling (lo.trans h) hi,b.mix]
    ring
theorem Bracket.cutoff_mix (b : Bracket p u v θ) (d l : ℤ) :
    cutoff d l p = (1-θ)*cutoff d l u.quantile + θ*cutoff d l v.quantile := by
  unfold cutoff
  rw [b.taper_mix,b.mix]
  ring
theorem chord_of_adjacent [DegreeSevenCertificate.Prices] {ι : Type*} {edges : Finset ι} {ij : ι → Kind × Kind}
    (typed : ∀ e ∈ edges, ij e ∈ typePairs)
    {t N : ℚ} {m : ℝ} (lo : 1/5 ≤ p) (hi : p ≤ 68/100)
    (bound : ∀ u v θ, Bracket p u v θ →
      ∀ su sv : ι → ℚ, (∀ e ∈ edges, Cell u (ij e) (su e)) →
        (∀ e ∈ edges, Cell v (ij e) (sv e)) →
        m ≤ ((p*N+(1-θ)*sampleSum u edges ij su+θ*sampleSum v edges ij sv+
          t/1000000+(76/1000000)*(2*(edges.card:ℚ))+(268/1000000)*t : ℚ):ℝ)) :
    ChordMean edges ij p t N m := by
  obtain ⟨u,v,θ,b⟩ := grid_bracket lo hi
  obtain ⟨su,tu⟩ := mesh_cells edges ij typed u b.lower
  obtain ⟨sv,tv⟩ := mesh_cells edges ij typed v b.upper
  exact ⟨u,v,su,sv,θ,b.lower,b.upper,tu,tv,b.nonneg,b.cap,b.mix,
    bound u v θ b su sv tu tv⟩
end DegreeSevenModified
end

-- SevenDirectedCharge
section
open DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar DegreeSevenCertificate
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def rawSum (K : Finset V) (s : V × V → ℚ) : ℝ :=
  ∑ e ∈ starEdges G K, (s e : ℝ) / 100000000
variable {A Y W K : Finset V} {f : V → V} {p : ℚ} {L t : ℕ}
omit [Fintype V] in
theorem deterministic_mix {u v : Witness} {θ : ℚ} (b : Bracket p u v θ)
    (A Y W K : Finset V) (x : V) :
    deterministic G A Y W K p x =
      (1 - (θ:ℝ)) * deterministic G A Y W K u.quantile x +
      (θ:ℝ) * deterministic G A Y W K v.quantile x := by
  unfold deterministic offset
  rw [b.cutoff_mix,b.mix]
  push_cast
  ring
omit [Fintype V] in
theorem deterministic_mix_sum {u v : Witness} {θ : ℚ} (b : Bracket p u v θ)
    (A Y W K : Finset V) :
    (∑ x ∈ K, deterministic G A Y W K p x) =
      (1 - (θ:ℝ)) * (∑ x ∈ K, deterministic G A Y W K u.quantile x) +
      (θ:ℝ) * (∑ x ∈ K, deterministic G A Y W K v.quantile x) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => deterministic_mix G b A Y W K x
omit [Fintype V] [DecidableEq V] in
theorem edgeCharge_eq (τ : V → Kind) (e : V × V) (w : Witness) (s : ℚ) :
    edgeCharge w (starKinds τ e).1 (starKinds τ e).2 s =
    (s:ℚ)/100000000 + ((τ e.1).shiftTerm w + (τ e.2).shiftTerm w) := by
  classical
  unfold edgeCharge starKinds
  split <;> dsimp only <;> ring
theorem sampleSum_eq (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (w : Witness) (s : V × V → ℚ) :
    (sampleSum w (starEdges G K) (starKinds (vertexKind G A Y W K)) s : ℝ) =
      rawSum G K s + ∑ x ∈ K, deterministic G A Y W K w.quantile x := by
  let τ := vertexKind G A Y W K
  have eq : sampleSum w (starEdges G K) (starKinds τ) s =
      (∑ e ∈ starEdges G K, (s e:ℚ) / 100000000) +
        ∑ x ∈ K, (into G x K : ℚ) * (τ x).shiftTerm w := by
    rw [← starEdges_endpoints G K (fun x => (τ x).shiftTerm w),← sum_add_distrib]
    exact sum_congr rfl fun e _ => edgeCharge_eq τ e w (s e)
  rw [eq]
  push_cast
  unfold rawSum
  refine congrArg (_ + ·) (sum_congr rfl (fun x hx => ?_))
  have typed := vertexKind_typed G reg A Y W K sub core
  exact (starOffset_witness G A Y W K x w (typed x hx).2.2
    (core.2.1 x hx) (charge x (core.1 hx))).symm
def RawChord [DegreeSevenCertificate.Prices] (A Y W K : Finset V) (L : ℕ) (p : ℚ) (t : ℕ) : Prop :=
  ∀ u v θ, Bracket p u v θ →
    ∀ su sv : V × V → ℚ,
      (∀ e ∈ starEdges G K, Cell u (starKinds (vertexKind G A Y W K) e) (su e)) →
      (∀ e ∈ starEdges G K, Cell v (starKinds (vertexKind G A Y W K) e) (sv e)) →
      (∑ x ∈ K, coreMean G A Y W K L p x) ≤
        (1 - (θ:ℝ)) * rawSum G K su + (θ:ℝ) * rawSum G K sv +
        (76/1000000) * (2*((starEdges G K).card:ℝ)) + (268/1000000) * t + (t:ℝ)/2000000
theorem chord_mean [DegreeSevenCertificate.Prices] (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (small : Y.card ≤ t) (lo : 1/5 ≤ p) (hi : p ≤ 68/100)
    (raw : RawChord G A Y W K L p t) :
    ChordMean (starEdges G K) (starKinds (vertexKind G A Y W K)) p t (cost G A W Y)
      (∫ x, (cost G A W (finalSet G A Y W K L f p x) : ℝ) ∂law V) := by
  refine chord_of_adjacent (starKinds_listed G (vertexKind_typed G reg A Y W K sub core)) lo hi ?_
  intro u v θ b su sv hu hv
  have h := centered_mean G sub core charge pos hf (by decide : 0 < 100000000) err
    (show 0 ≤ p by linarith only [lo]) (show p ≤ 1 by linarith only [hi])
  rw [sum_add_distrib,deterministic_mix_sum G b] at h
  have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  push_cast
  rw [sampleSum_eq G reg sub core charge u su,sampleSum_eq G reg sub core charge v sv]
  push_cast at h
  linarith only [raw u v θ b su sv hu hv,h,sz,Nat.cast_nonneg (α:=ℝ) t]
omit [DecidableEq V] in
theorem directed_edges (K : Finset V) (D₀ : V → V → ℝ) :
    (∑ e ∈ starEdges G K, (D₀ e.1 e.2 + D₀ e.2 e.1)) =
      ∑ v ∈ K, ∑ w ∈ DegreeSevenWalk.neighbors G K v, D₀ v w := by
  let D := (K ×ˢ K).filter (fun e => G.Adj e.1 e.2)
  let R : V × V → Prop := fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2
  let _ : DecidablePred R := fun _ => by unfold R; infer_instance
  have rev : (∑ e ∈ D.filter R, D₀ e.2 e.1) =
      ∑ e ∈ D.filter (fun e => ¬ R e), D₀ e.1 e.2 := by
    refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hd,lt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact not_lt_of_ge (le_of_lt lt)
    · intro e he
      obtain ⟨hd,nlt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      have neq := (Fintype.equivFin V).injective.ne adj.ne
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact lt_of_le_of_ne (le_of_not_gt nlt) neq.symm
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact Prod.swap_swap e
    · intro e _; rfl
  have both := sum_filter_add_sum_filter_not D R (fun e => D₀ e.1 e.2)
  change (∑ e ∈ D.filter R, (D₀ e.1 e.2 + D₀ e.2 e.1)) = _
  rw [sum_add_distrib,rev,both]
  unfold D
  rw [sum_filter,sum_product]
  simp only [DegreeSevenWalk.neighbors,sum_filter]
def PairEstimate (K : Finset V) (D : V → V → ℝ) (s : V × V → ℚ) : Prop :=
  ∀ e ∈ starEdges G K, D e.1 e.2 + D e.2 e.1 ≤ (s e:ℝ) / 100000000 + 152/1000000
omit [DecidableEq V] in
theorem directed_sum {D : V → V → ℝ} {s : V × V → ℚ} (pair : PairEstimate G K D s) :
    (∑ v ∈ K, ∑ w ∈ DegreeSevenWalk.neighbors G K v, D v w) ≤
      rawSum G K s + (76/1000000) * (2*((starEdges G K).card:ℝ)) := by
  rw [← directed_edges]
  refine (sum_le_sum pair).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold rawSum
  ring
def StarEstimate (A Y W K : Finset V) (L : ℕ) (p θ : ℚ) (D E : V → V → ℝ) : Prop :=
  ∀ x ∈ K, coreMean G A Y W K L p x ≤
    (1 - (θ:ℝ)) * (∑ y ∈ DegreeSevenWalk.neighbors G K x, D x y) +
    (θ:ℝ) * (∑ y ∈ DegreeSevenWalk.neighbors G K x, E x y) + 268/1000000 + 1/2000000
def DirectedChord [DegreeSevenCertificate.Prices] (A Y W K : Finset V) (L : ℕ) (p : ℚ) : Prop :=
  ∀ u v θ, Bracket p u v θ →
    ∀ su sv : V × V → ℚ,
      (∀ e ∈ starEdges G K, Cell u (starKinds (vertexKind G A Y W K) e) (su e)) →
      (∀ e ∈ starEdges G K, Cell v (starKinds (vertexKind G A Y W K) e) (sv e)) →
      ∃ D E : V → V → ℝ, StarEstimate G A Y W K L p θ D E ∧
        PairEstimate G K D su ∧ PairEstimate G K E sv
theorem raw_of_directed [DegreeSevenCertificate.Prices] (small : K.card ≤ t)
    (directed : DirectedChord G A Y W K L p) : RawChord G A Y W K L p t := by
  intro u v θ b su sv hu hv
  obtain ⟨D,E,star,pairD,pairE⟩ := directed u v θ b su sv hu hv
  have h := sum_le_sum star
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have hθ : (0:ℝ) ≤ θ := by exact_mod_cast b.nonneg
  have cap : (θ:ℝ) ≤ 1 := by exact_mod_cast b.cap
  have left := mul_le_mul_of_nonneg_left (directed_sum G pairD) (sub_nonneg.mpr cap)
  have right := mul_le_mul_of_nonneg_left (directed_sum G pairE) hθ
  have sz : (K.card:ℝ) ≤ t := by exact_mod_cast small
  linarith only [h,left,right,sz]
theorem directed_chord_mean [DegreeSevenCertificate.Prices] (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (small : Y.card ≤ t) (lo : 1/5 ≤ p) (hi : p ≤ 68/100)
    (directed : DirectedChord G A Y W K L p) :
    ChordMean (starEdges G K) (starKinds (vertexKind G A Y W K)) p t (cost G A W Y)
      (∫ x, (cost G A W (finalSet G A Y W K L f p x) : ℝ) ∂law V) :=
  chord_mean G reg sub core charge pos hf err small lo hi
    (raw_of_directed G ((card_le_card core.1).trans small) directed)
end DegreeSevenModified
end
end

-- SevenMixture
section
open Finset MeasureTheory DegreeSevenWalk DegreeSevenAffinity
open DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar Real Filter
open scoped Topology
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def mixtureDirection (K : Finset V) (x : V) :
    Option ↥(neighbors G K x) → V → ℝ
  | none => centerWeight (neighbors G K x)
  | some y => spokeWeight (neighbors G K x) y.val (into G y.val K)
def mixtureLaw (K : Finset V) (L : ℕ) (x : V) (i : Option ↥(neighbors G K x)) : V → ℝ :=
  mixture (neighbors G K x) (fun u => DegreeSevenWalk.law G K x u L)
    (mixtureDirection G K x i)
def idealArray (K : Finset V) (L : ℕ) (x : V) (i : Option ↥(neighbors G K x)) (a : V) : ℝ :=
  if a ∈ K then √(mixtureLaw G K L x i a) else 0
def modelArray (K : Finset V) (x : V) (i : Option ↥(neighbors G K x))
    (a : ↥(neighbors G K x)) : ℝ :=
  √(mixtureDirection G K x i a.val)
def actualArray (K : Finset V) (L : ℕ) (x : V) :
    Option ↥(neighbors G K x) → V → ℝ
  | none => weights G K L x
  | some y => weights G K L y.val
variable {Y K : Finset V} {x : V} {L : ℕ}
theorem direction_prob (core : IsTwoCore G Y K) (hx : x ∈ K)
    (i : Option ↥(neighbors G K x)) :
    (∀ a ∈ neighbors G K x, 0 ≤ mixtureDirection G K x i a) ∧
    ∑ a ∈ neighbors G K x, mixtureDirection G K x i a = 1 := by
  have hd : 2 ≤ (neighbors G K x).card := core.2.1 x hx
  cases i with
  | none =>
    exact ⟨fun a _ => by unfold mixtureDirection centerWeight; positivity,
      center_mass (neighbors G K x) hd⟩
  | some y =>
    have hj : 1 < (into G y.val K : ℝ) := by
      exact_mod_cast (show 1 < into G y.val K from core.2.1 y.val (mem_filter.mp y.property).1)
    exact ⟨fun a _ => spoke_nonneg y.val _ a hd hj,spoke_mass y.property hd hj⟩
theorem mixture_prob (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L)
    (i : Option ↥(neighbors G K x)) :
    (∀ a ∈ K, 0 ≤ mixtureLaw G K L x i a) ∧ ∑ a ∈ K, mixtureLaw G K L x i a = 1 := by
  obtain ⟨hn,hm⟩ := direction_prob G core hx i
  have mass : ∀ z ∈ neighbors G K x, ∑ a ∈ K, DegreeSevenWalk.law G K x z L a = 1 :=
    fun z hz => law_mass G core x (mem_filter.mp hz).1 pos
  exact ⟨fun a _ => mixture_nonnegative (fun z _ => law_nonneg G K x z a L) hn,
    (mixture_mass mass _).trans hm⟩
theorem modelArray_unit (core : IsTwoCore G Y K) (hx : x ∈ K)
    (i : Option ↥(neighbors G K x)) :
    ∑ a, modelArray G K x i a ^ 2 = 1 := by
  obtain ⟨hn,hm⟩ := direction_prob G core hx i
  rw [← hm,← sum_coe_sort (neighbors G K x) (mixtureDirection G K x i)]
  apply sum_congr rfl
  intro a _
  exact Real.sq_sqrt (hn a.val a.property)
variable [Fintype V]
theorem idealArray_unit (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L)
    (i : Option ↥(neighbors G K x)) :
    ∑ a, idealArray G K L x i a ^ 2 = 1 := by
  obtain ⟨hn,hm⟩ := mixture_prob G core hx pos i
  simp only [idealArray,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_mem,univ_inter]
  exact (sum_congr rfl fun a ha => Real.sq_sqrt (hn a ha)).trans hm
theorem idealArray_dot (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L)
    (i j : Option ↥(neighbors G K x)) :
    (∑ a, modelArray G K x i a * modelArray G K x j a) ≤
      ∑ a, idealArray G K L x i a * idealArray G K L x j a := by
  have mass : ∀ z ∈ neighbors G K x, ∑ a ∈ K, DegreeSevenWalk.law G K x z L a = 1 :=
    fun z hz => law_mass G core x (mem_filter.mp hz).1 pos
  have key := affinity_mixture (fun z _ a _ => law_nonneg G K x z a L) mass
    (direction_prob G core hx i).1 (direction_prob G core hx j).1
  simp only [idealArray,ite_mul,mul_ite,zero_mul,mul_zero,sum_ite_mem,univ_inter,inter_self]
  unfold modelArray
  rw [sum_coe_sort (neighbors G K x) (fun a => √(mixtureDirection G K x i a) * √(mixtureDirection G K x j a))]
  exact key
omit [Fintype V] in
theorem idealArray_center (hx : x ∈ K) (L : ℕ) :
    idealArray G K L x none = weights G K L x := by
  funext a
  unfold weights
  rw [if_pos hx]
  rfl
theorem ideal_actual_dot (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L)
    (i : ↥(neighbors G K x)) :
    1 - (L:ℝ)⁻¹ ≤ ∑ a, idealArray G K L x (some i) a * weights G K L i.val a := by
  obtain ⟨hi,adj⟩ := mem_filter.mp i.property
  obtain ⟨hn,hm⟩ := mixture_prob G core hx pos (some i)
  have close := root_distance (fun a _ => endpoint_nonneg G K i.val a L) hn
  have tv : variation K (endpoint G K i.val L) (mixtureLaw G K L x (some i)) ≤ (L:ℝ)⁻¹ :=
    endpoint_model_tv G core hx hi adj L
  have dist := close.trans (mul_le_mul_of_nonneg_left tv (by norm_num))
  have sq : (∑ a ∈ K, √(mixtureLaw G K L x (some i) a) ^ 2) = 1 :=
    (sum_congr rfl fun a ha => Real.sq_sqrt (hn a ha)).trans hm
  have eq (a : V) : (√(endpoint G K i.val L a) - √(mixtureLaw G K L x (some i) a))^2 =
      √(endpoint G K i.val L a)^2 + √(mixtureLaw G K L x (some i) a)^2 -
      2 * (√(mixtureLaw G K L x (some i) a) * √(endpoint G K i.val L a)) := by ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,sq,endpoint_unit G core hi pos] at dist
  simp only [idealArray,weights,if_pos hi,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_mem,univ_inter,inter_self]
  linarith only [dist]
def Coupled (L : ℕ) : Prop := arccos (1 - (L:ℝ)⁻¹) / π ≤ 1/10000000
theorem eventually_coupled : ∀ᶠ L : ℕ in atTop, Coupled L := by
  have z : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have a : Tendsto (fun L : ℕ => arccos (1-(L:ℝ)⁻¹) / π) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_zero,arccos_one,zero_div] using
      (continuous_arccos.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x:=(1:ℝ))).sub z)).div_const π
  exact (a.eventually_le_const (by norm_num : (0:ℝ) < 1/10000000))
theorem ideal_directed (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L)
    (ok : Coupled L) (i : ↥(neighbors G K x)) (p : ℚ) :
    (DegreeSevenPolar.law V).real {a | chosen p (label (idealArray G K L x (some i)) a) ∧
      ¬ chosen p (label (weights G K L i.val) a)} ≤ 1/20000000 := by
  have h := chosen_edge (idealArray_unit G core hx pos (some i))
    (weights_unit G core pos i.val) p
  refine h.trans ?_
  have le := (div_le_div_of_nonneg_right
    (arccos_le_arccos (ideal_actual_dot G core hx pos i)) pi_pos.le).trans ok
  have bound := mul_le_mul_of_nonneg_left le
    (div_nonneg (height_bounds p).1 (by norm_num : (0:ℝ) ≤ 2))
  linarith only [bound,(height_bounds p).2]
end DegreeSevenModified
end
end

-- SevenMixtureStar
section
open Finset MeasureTheory DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar
open DegreeSevenWalk
noncomputable section
namespace DegreeSevenModified
variable {ι : Type} [Fintype ι]
def starBits (t : ι → ℚ) (X : Option ι → ℝ) : Finset ι := by
  classical
  exact univ.filter fun i => chosen (t i) (X (some i))
theorem mem_starBits {t : ι → ℚ} {X : Option ι → ℝ} {i : ι} :
    i ∈ starBits t X ↔ chosen (t i) (X (some i)) := by
  classical
  simp [starBits]
def starObjective (r : Rule) (p q : ℚ) (t : ι → ℚ) (X : Option ι → ℝ) : ℝ := by
  classical
  exact ↑(DegreeSevenDeletion.upper r (Fintype.card ι) (starBits t X).card
    (decide (chosen p (X none))) (decide (chosen q (X none))) : ℤ)
theorem measurable_chosen {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ}
    (p : ℚ) (hg : Measurable g) : MeasurableSet {x | chosen p (g x)} := by
  simp only [chosen, Set.ofPred_and, Set.ofPred_or]
  exact (MeasurableSet.const _).inter
    ((MeasurableSet.const _).union (measurableSet_le hg measurable_const))
theorem starObjective_measurable (r : Rule) (p q : ℚ) (t : ι → ℚ) :
    Measurable (starObjective r p q t) := by
  classical
  let F := fun b y (X : Option ι → ℝ) =>
    (DegreeSevenDeletion.upper r (Fintype.card ι) (starBits t X).card b y : ℝ)
  have m (b y : Bool) : Measurable (F b y) := by
    refine measurable_selection (S := starBits t) ?_
      (fun U => (DegreeSevenDeletion.upper r (Fintype.card ι) U.card b y : ℝ))
    intro i
    simp only [mem_starBits]
    exact measurable_chosen _ (measurable_pi_apply _)
  have g (b : Bool) : Measurable (fun X : Option ι → ℝ =>
      F b (decide (chosen q (X none))) X) := by
    have h : Measurable (fun X : Option ι → ℝ => if chosen q (X none) then F b true X else F b false X) :=
      Measurable.ite (measurable_chosen q (measurable_pi_apply (none : Option ι)))
        (m b true) (m b false)
    convert h using 1
    funext X
    by_cases hq : chosen q (X none) <;> simp [hq]
  have h : Measurable (fun X : Option ι → ℝ => if chosen p (X none) then
      F true (decide (chosen q (X none))) X else F false (decide (chosen q (X none))) X) :=
    Measurable.ite (measurable_chosen p (measurable_pi_apply (none : Option ι)))
      (g true) (g false)
  convert h using 1
  funext X
  by_cases hp : chosen p (X none) <;> simp [starObjective,F,hp]
theorem starObjective_bounded (r : Rule) (p q : ℚ) (t : ι → ℚ) :
    ∃ C : ℝ, ∀ X, ‖starObjective r p q t X‖ ≤ C := by
  classical
  let F := fun z : Finset ι × Bool × Bool =>
    (DegreeSevenDeletion.upper r (Fintype.card ι) z.1.card z.2.1 z.2.2 : ℝ)
  refine ⟨∑ z, ‖F z‖,fun X => ?_⟩
  let z := (starBits t X,decide (chosen p (X none)),decide (chosen q (X none)))
  exact single_le_sum (f := fun z => ‖F z‖) (fun i _ => norm_nonneg _) (mem_univ z)
theorem starObjective_integrable {V : Type} [Fintype V] (r : Rule) (p q : ℚ)
    (t : ι → ℚ) (U : Option ι → V → ℝ) :
    Integrable (fun x => starObjective r p q t (fun i => label (U i) x))
      (DegreeSevenPolar.law V) := by
  obtain ⟨C,bound⟩ := starObjective_bounded r p q t
  refine (integrable_const C).mono' ?_ (ae_of_all _ (fun x => bound _))
  exact ((starObjective_measurable r p q t).comp
      (measurable_pi_lambda _ (fun i => meas_label (U i)))).aestronglyMeasurable
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def coreObjective (A Y W K : Finset V) (p : ℚ) (x : V) :
    (Option ↥(neighbors G K x) → ℝ) → ℝ :=
  starObjective (vertexRule G A Y W K x) p (level G A Y W K p x)
    (fun i : ↥(neighbors G K x) => level G A Y W K p i.val)
def idealMean [Fintype V] (A Y W K : Finset V) (L : ℕ) (p : ℚ) (x : V) : ℝ :=
  ∫ a, coreObjective G A Y W K p x (fun i => label (idealArray G K L x i) a)
    ∂DegreeSevenPolar.law V
def modelMean (A Y W K : Finset V) (p : ℚ) (x : V) : ℝ :=
  ∫ a, coreObjective G A Y W K p x (fun i => label (modelArray G K x i) a)
    ∂DegreeSevenPolar.law ↥(neighbors G K x)
end DegreeSevenModified
end
end

-- SevenMixtureBound
section
open Finset MeasureTheory DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar
open DegreeSevenWalk
noncomputable section
namespace DegreeSevenModified
variable {ι : Type} [Fintype ι]
theorem upper_loss (r : Rule) (d n m j : ℤ) (b y : Bool) (pos : 0 ≤ j) (diff : m ≤ n+j) :
    DegreeSevenDeletion.upper r d n b y ≤ DegreeSevenDeletion.upper r d m b y + j := by
  cases r <;> cases b <;> cases y <;> simp [DegreeSevenDeletion.upper,DegreeSevenDeletion.star] <;> omega
theorem starObjective_loss [DecidableEq ι] (r : Rule) (p q : ℚ) (t : ι → ℚ)
    (X Y : Option ι → ℝ) (same : X none = Y none) :
    starObjective r p q t X ≤ starObjective r p q t Y +
      ((starBits t Y \ starBits t X).card : ℝ) := by
  classical
  have h := card_sdiff_add_card_inter (starBits t Y) (starBits t X)
  have h' := card_le_card (inter_subset_right : starBits t Y ∩ starBits t X ⊆ starBits t X)
  unfold starObjective
  rw [same]
  exact_mod_cast upper_loss r _ _ _ _ _ _ (by omega) (by omega)
theorem starObjective_coupling {V : Type} [Fintype V] (r : Rule) (p q : ℚ)
    (t : ι → ℚ) (U W : Option ι → V → ℝ) (same : U none = W none)
    (deg : Fintype.card ι ≤ 7)
    (bound : ∀ i, (DegreeSevenPolar.law V).real {a |
      chosen (t i) (label (W (some i)) a) ∧ ¬ chosen (t i) (label (U (some i)) a)} ≤ 1/20000000) :
    (∫ a, starObjective r p q t (fun i => label (U i) a) ∂DegreeSevenPolar.law V) ≤
      (∫ a, starObjective r p q t (fun i => label (W i) a) ∂DegreeSevenPolar.law V) +
        1/2000000 := by
  classical
  let E : ι → Set (V → ℝ) := fun i => {a |
      chosen (t i) (label (W (some i)) a) ∧ ¬ chosen (t i) (label (U (some i)) a)}
  let I := fun i => (E i).indicator (fun _ => (1:ℝ))
  have m (i : ι) : MeasurableSet (E i) :=
    (measurable_chosen _ (meas_label (W (some i)))).inter
      (measurable_chosen _ (meas_label (U (some i)))).compl
  have hi : ∀ i ∈ univ, Integrable (I i) (DegreeSevenPolar.law V) :=
    fun i _ => (integrable_const _).indicator (m i)
  have sum (a : V → ℝ) :
      ((starBits t (fun i => label (W i) a) \ starBits t (fun i => label (U i) a)).card:ℝ) =
        ∑ i, I i a := by
    have eq : starBits t (fun i => label (W i) a) \ starBits t (fun i => label (U i) a) =
        univ.filter (fun i => a ∈ E i) := by
      ext i
      simp [E,mem_starBits]
    rw [eq,← sum_boole]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases ha : a ∈ E i <;> simp [I,ha]
  have upper : (∫ a, ∑ i, I i a ∂DegreeSevenPolar.law V) ≤ 1/2000000 := by
    rw [integral_finsetSum _ hi]
    have le : ∀ i ∈ univ, (∫ a, I i a ∂DegreeSevenPolar.law V) ≤ 1/20000000 :=
      fun i _ => (integral_indicator_one (m i)).trans_le (bound i)
    refine (sum_le_sum le).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    have hd : (Fintype.card ι:ℝ) ≤ 7 := by exact_mod_cast deg
    linarith
  have hU := starObjective_integrable r p q t U
  have hW := starObjective_integrable r p q t W
  refine le_trans ?_ (add_le_add le_rfl upper)
  rw [← integral_add hW (integrable_finsetSum _ hi)]
  refine integral_mono hU (hW.add (integrable_finsetSum _ hi)) (fun a => ?_)
  have h := starObjective_loss r p q t (fun i => label (U i) a)
    (fun i => label (W i) a) (by simp [same])
  rw [sum] at h
  exact h
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Y K : Finset V} {x : V} {L : ℕ}
theorem actual_coreStar (A Y W K : Finset V) (L : ℕ) (p : ℚ) (x : V) (a : V → ℝ) :
    coreStar G A Y W K L p x a =
      coreObjective G A Y W K p x (fun i => label (actualArray G K L x i) a) := by
  classical
  have count : (starBits (fun i : ↥(neighbors G K x) => level G A Y W K p i.val)
      (fun i => label (actualArray G K L x i) a)).card =
      ((neighbors G K x).filter (fun y =>
        chosen (level G A Y W K p y) (label (weights G K L y) a))).card := by
    unfold starBits
    rw [card_filter, card_filter]
    exact sum_coe_sort (neighbors G K x) (fun y =>
      if chosen (level G A Y W K p y) (label (weights G K L y) a) then (1:ℕ) else 0)
  unfold coreObjective starObjective coreStar
  dsimp only
  rw [count,Fintype.card_coe]
  rfl
theorem coreMean_le_ideal (reg : G.IsRegularOfDegree 7) (A W : Finset V)
    (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L) (ok : Coupled L) (p : ℚ) :
    coreMean G A Y W K L p x ≤ idealMean G A Y W K L p x + 1/2000000 := by
  have d : Fintype.card ↥(neighbors G K x) ≤ 7 := by
    rw [Fintype.card_coe]
    change into G x K ≤ 7
    have h := degree_split G reg x K
    omega
  have c := starObjective_coupling (vertexRule G A Y W K x) p (level G A Y W K p x)
    (fun i : ↥(neighbors G K x) => level G A Y W K p i.val)
    (actualArray G K L x) (idealArray G K L x) (idealArray_center G hx L).symm d
    (fun i => ideal_directed G core hx pos ok i (level G A Y W K p i.val))
  unfold coreMean
  simp only [actual_coreStar]
  exact c
end DegreeSevenModified
end
end

-- SevenResidualAlgebra
section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace DegreeSevenResidual
variable {ι : Type*} [Fintype ι]
def corr (d j : ℝ) := (Real.sqrt (j-1) + Real.sqrt (d-1)) / (Real.sqrt d * Real.sqrt j)
end DegreeSevenResidual
end
end

-- SevenMixtureResidual
section
open Finset MeasureTheory ProbabilityTheory DegreeSevenIntervals DegreeSevenDeletion
open DegreeSevenPolar DegreeSevenWalk DegreeSevenAffinity DegreeSevenResidual
noncomputable section
namespace DegreeSevenModified
def ruleK : Rule → ℕ
  | .ordinary k => k.toNat
  | _ => 0
def ruleP (r : Rule) (p q : ℚ) : ℚ :=
  match r with
  | .special => p
  | _ => q
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Y K : Finset V} {x : V} {p : ℚ}
def neighborDegree (K : Finset V) (x : V) (i : ↥(neighbors G K x)) : ℝ := into G i.val K
def centerCut (A Y W K : Finset V) (p : ℚ) (x : V) : ℝ :=
  cut (ruleP (vertexRule G A Y W K x) p (level G A Y W K p x))
theorem neighborDegree_min (core : IsTwoCore G Y K) (x : V) (i : ↥(neighbors G K x)) :
    2 ≤ neighborDegree G K x i := by
  unfold neighborDegree
  exact_mod_cast core.2.1 i.val (mem_filter.mp i.property).1
end DegreeSevenModified
end
end

-- SevenInterpolation
section
open DegreeSevenCertificate DegreeSevenNormal DegreeSevenDeletion
open Set Real Filter
open scoped Topology
noncomputable section
namespace DegreeSevenModified
theorem chord_error {F D DD : ℝ → ℝ} {a b θ C : ℝ}
    (ab : a ≤ b) (lo : 0 ≤ θ) (hi : θ ≤ 1) (c : 0 ≤ C)
    (cont : ContinuousOn F (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt F (D x) x)
    (dd : ∀ x ∈ Ioo a b, HasDerivAt D (DD x) x)
    (lower : ∀ x ∈ Ioo a b, -C ≤ DD x) :
    F ((1-θ)*a+θ*b) ≤ (1-θ)*F a+θ*F b + C*(b-a)^2/8 := by
  let Q (x : ℝ) := C*x^2/2
  have hq (x : ℝ) : HasDerivAt Q (C*x) x := by
    unfold Q
    convert! (((hasDerivAt_id' x).pow 2).const_mul C).div_const 2 using 1
    ring
  have hq' (x : ℝ) : HasDerivAt (fun y => C*y) C x := by
    simpa using (hasDerivAt_id' x).const_mul C
  have convex : ConvexOn ℝ (Icc a b) (fun x => F x + Q x) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := fun x => D x + C*x) (f'' := fun x => DD x + C)
      (cont.add (by unfold Q; fun_prop))
    · rw [interior_Icc]
      exact fun x hx => ((d x hx).add (hq x)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => ((dd x hx).add (hq' x)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => neg_le_iff_add_nonneg.mp (lower x hx)
  have h := convex.2 (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
    (sub_nonneg.mpr hi) lo (sub_add_cancel 1 θ)
  simp only [smul_eq_mul,Q] at h
  have bound := mul_nonneg (mul_nonneg c (sq_nonneg (b-a))) (sq_nonneg (θ-1/2))
  linarith only [h,bound]
def slopeCap (v : Witness) : ℝ := if v.quantile ≤ 28/100 then 11/4 else 1
def curveBound (v : Witness) : ℝ := 2*28*(slopeCap v)^2*(53/50)
def StarCurve (u v : Witness) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc (u.quantile:ℝ) (v.quantile:ℝ)) ∧
  ∃ D DD : ℝ → ℝ, ∀ x ∈ Ioo (u.quantile:ℝ) (v.quantile:ℝ),
    HasDerivAt F (D x) x ∧ HasDerivAt D (DD x) x ∧ -curveBound v ≤ DD x
variable {u v : Witness} {p θ : ℚ}
theorem Bracket.error_bound (b : Bracket p u v θ) :
    curveBound v*((v.quantile:ℝ)-u.quantile)^2/8 ≤ 268/1000000 := by
  unfold curveBound slopeCap
  by_cases h : v.quantile ≤ 28/100
  · rw [if_pos h]
    have width : (v.quantile:ℝ)-u.quantile = 2/1000 := by
      have h' := congrArg (fun q : ℚ => (q:ℝ)) (show v.quantile-u.quantile = 2/1000 by
        rcases b.piece with k|k|k <;> linarith [k.1,k.2.2])
      push_cast at h'
      exact h'
    rw [width]
    norm_num
  · rw [if_neg h]
    have width : (v.quantile:ℝ)-u.quantile = 6/1000 := by
      have h' := congrArg (fun q : ℚ => (q:ℝ)) (show v.quantile-u.quantile = 6/1000 by
        rcases b.piece with k|k|k <;> linarith [k.2.1,k.2.2])
      push_cast at h'
      exact h'
    rw [width]
    norm_num
theorem interpolate {F : ℝ → ℝ} (b : Bracket p u v θ) (h : StarCurve u v F) :
    F (p:ℝ) ≤ (1-(θ:ℝ))*F (u.quantile:ℝ) + (θ:ℝ)*F (v.quantile:ℝ) + 268/1000000 := by
  obtain ⟨cont,D,DD,dd⟩ := h
  have e := chord_error (θ:=(θ:ℝ)) (C:=curveBound v)
    (by exact_mod_cast b.left.trans b.right) (by exact_mod_cast b.nonneg)
    (by exact_mod_cast b.cap) (by unfold curveBound; positivity)
    cont (fun x hx => (dd x hx).1) (fun x hx => (dd x hx).2.1) (fun x hx => (dd x hx).2.2)
  rw [b.mix]
  push_cast
  exact e.trans (add_le_add le_rfl b.error_bound)
theorem interpolate_limit {F : ℕ → ℝ → ℝ} {m l r : ℝ}
    (b : Bracket p u v θ) (h : ∀ᶠ n in atTop, StarCurve u v (F n))
    (hm : Tendsto (fun n => F n p) atTop (𝓝 m))
    (hl : Tendsto (fun n => F n u.quantile) atTop (𝓝 l))
    (hr : Tendsto (fun n => F n v.quantile) atTop (𝓝 r)) :
    m ≤ (1-(θ:ℝ))*l + (θ:ℝ)*r + 268/1000000 :=
  le_of_tendsto_of_tendsto hm (((hl.const_mul (1-(θ:ℝ))).add (hr.const_mul (θ:ℝ))).add_const _)
    (h.mono fun _ hn => interpolate b hn)
theorem exp_at_threshold : exp ((85/100:ℝ)^2/2) ≤ 144/100 := by
  have h := (alternating_bound 4 ((85/100:ℝ)^2/2) (by norm_num)).1 rfl
  norm_num [poly,Finset.sum_range_succ,Nat.factorial] at h
  rw [exp_neg] at h
  have hpos := exp_pos ((85/100:ℝ)^2/2)
  norm_num at hpos ⊢
  rw [← one_div,le_div_iff₀ hpos] at h
  linarith only [h]
theorem density_decay {r : ℝ} (hr : 3/10 ≤ r) (one : r < 1) :
    (1-r)*(144/100) ≤ (53/50)*√(1-r^2) := by
  have pos : 0 < 1-r^2 := by nlinarith only [one,hr]
  have h : (1-r)*(144/100)^2 ≤ (53/50)^2*(1+r) := by linarith only [hr]
  have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr one.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt pos.le]
  linarith only [hh]
def bivariateFactor (r x y : ℝ) : ℝ :=
  exp (r*x*y/(1+r)-r^2*(x-y)^2/(2*(1-r^2))) / √(1-r^2)
theorem bivariate_estimate {r x y : ℝ} (hr : 3/10 ≤ r) (one : r < 1)
    (hx : |x| ≤ 85/100) (hy : |y| ≤ 85/100) :
    (1-r)*bivariateFactor r x y ≤ 53/50 := by
  have pos : 0 < 1-r^2 := by nlinarith only [one,hr]
  have rpos : 0 < r := by linarith only [hr]
  have xy : x*y ≤ (85/100)^2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul x y).le.trans (mul_le_mul hx hy (abs_nonneg _) (by norm_num)))
  have e : r*x*y/(1+r)-r^2*(x-y)^2/(2*(1-r^2)) ≤ (85/100)^2/2 := by
    apply le_trans (sub_le_self _ (by positivity))
    apply (div_le_iff₀ (by positivity : 0 < 1+r)).mpr
    linarith only [mul_le_mul_of_nonneg_left xy rpos.le,one]
  unfold bivariateFactor
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr pos)).mpr
  exact (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr e).trans exp_at_threshold) (sub_nonneg.mpr one.le)).trans (density_decay hr one)
theorem pair_inequality {s r z w q h : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ s) (hw : 0 ≤ w) (hw' : w ≤ s)
    (hr : 0 ≤ r) (hq : 0 < q) (hh : 0 ≤ -h)
    (bound : (1-r)*(-h) ≤ 53/50) :
    -(2*s^2*(53/50)) ≤ h*(2*z*w-r*(z^2*q+w^2/q)) := by
  have am : 2*z*w ≤ z^2*q+w^2/q := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hq]
    linarith only [sq_nonneg (z*q-w)]
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left am hr) hh
  have b := mul_le_mul_of_nonneg_left bound (mul_nonneg hz hw)
  have c := mul_le_mul hz' hw' hw (hz.trans hz')
  linarith only [a,b,c]
def StarPair (s z : ℝ) : Prop :=
  ∃ x y a b r q h : ℝ,
    |x| ≤ 85/100 ∧ |y| ≤ 85/100 ∧
    0 ≤ a ∧ a ≤ s ∧ 0 ≤ b ∧ b ≤ s ∧ 3/10 ≤ r ∧ r < 1 ∧ 0 < q ∧
    0 ≤ -h ∧ -h ≤ bivariateFactor r x y ∧ z = h*(2*a*b-r*(a^2*q+b^2/q))
theorem StarPair.bound {s z : ℝ} (h : StarPair s z) :
    -(2*s^2*(53/50)) ≤ z := by
  obtain ⟨x,y,a,b,r,q,k,hx,hy,l,u,l',u',hr,one,hq,hk,le,rfl⟩ := h
  exact pair_inequality l u l' u' (by linarith only [hr]) hq hk
    ((mul_le_mul_of_nonneg_left le (sub_nonneg.mpr one.le)).trans
      (bivariate_estimate hr one hx hy))
theorem cutoff_later (d l : ℤ) {a b : ℚ} (lo : 28/100 ≤ a) (ab : a ≤ b) :
    cutoff d l b-cutoff d l a ≤ b-a := by
  have mono : taper b ≤ taper a := by
    unfold taper
    apply max_le_max le_rfl
    apply le_min (min_le_left _ _)
    apply le_min
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  unfold cutoff
  linarith only [mul_le_mul_of_nonneg_left mono (coefficient_range d l).1]
def cutoffSlope (u v : Witness) (d l : ℤ) : ℝ :=
  ((cutoff d l v.quantile:ℝ)-cutoff d l u.quantile) /
    ((v.quantile:ℝ)-u.quantile)
theorem Bracket.slope_bound (b : Bracket p u v θ) (d l : ℤ) :
    0 ≤ cutoffSlope u v d l ∧ cutoffSlope u v d l ≤ slopeCap v := by
  have ab : u.quantile < v.quantile := by
    rcases b.piece with k|k|k <;> linarith only [k.2.2]
  have wid : 0 < (v.quantile:ℝ)-u.quantile := sub_pos.mpr (by exact_mod_cast ab)
  unfold cutoffSlope slopeCap
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast cutoff_monotone d l ab.le)) wid.le,
    (div_le_iff₀ wid).mpr ?_⟩
  split
  · have h := (Rat.cast_le (K:=ℝ)).mpr (cutoff_slope d l ab.le).2
    push_cast at h
    exact h
  · rename_i notFine
    have hu : 28/100 ≤ u.quantile := by
      rcases b.piece with k|k|k <;> linarith [k.1,k.2.1]
    rw [one_mul]
    have h := (Rat.cast_le (K:=ℝ)).mpr (cutoff_later d l hu ab.le)
    push_cast at h
    exact h
end DegreeSevenModified
end
end

-- SevenStarThreshold
section
open DegreeSevenNormal DegreeSevenPolar DegreeSevenDeletion DegreeSevenCertificate
open ProbabilityTheory Real MeasureTheory
noncomputable section
namespace DegreeSevenModified
theorem bell_area_lower :
    (755/1000:ℝ) ≤ ∫ x in (0:ℝ)..85/100, bell x := by
  let F (x : ℝ) := x - x^3/6 + x^5/40 - x^7/336
  let P (x : ℝ) := 1 - x^2/2 + x^4/8 - x^6/48
  have low (x : ℝ) : P x ≤ bell x := by
    have h := (alternating_bound 4 (x^2/2) (by positivity)).1 rfl
    norm_num [poly,Finset.sum_range_succ,Nat.factorial] at h
    unfold P bell
    linarith only [h]
  have deriv (x : ℝ) : HasDerivAt F (P x) x := by
    have i := hasDerivAt_id' x
    unfold F P
    convert! (((i.sub ((i.pow 3).div_const 6)).add ((i.pow 5).div_const 40)).sub
      ((i.pow 7).div_const 336)) using 1
    norm_num
    ring
  have cont : Continuous P := by unfold P; fun_prop
  have int := cont.intervalIntegrable (μ:=volume) 0 (85/100)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=P) (fun x _ => deriv x) int
  apply le_trans _ (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 85/100)
    int (bell_continuous.intervalIntegrable _ _) (fun x _ => low x))
  rw [eq]
  norm_num [F]
theorem central_area :
    (3/10:ℝ) < (1/√(2*π)) * ∫ x in (0:ℝ)..85/100, bell x := by
  have root : (398/1000:ℝ) ≤ 1 / √(2*π) := by
    apply (le_div_iff₀ (sqrt_pos.mpr (by positivity : 0 < 2*π))).mpr
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 2*π)]
    linarith only [pi_lt_d4]
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul root bell_area_lower (by norm_num) (by positivity))
theorem threshold_bound {x : ℝ} (lo : 1/5 ≤ cdf normal x) (hi : cdf normal x ≤ 68/100) :
    |x| < 85/100 := by
  have a : cdf normal (-(85/100)) < 1/5 := by
    rw [show normal = gaussianReal 0 1 from rfl,reflected_cdf]
    linarith only [central_area]
  have b : 68/100 < cdf normal (85/100) := by
    rw [show normal = gaussianReal 0 1 from rfl,normal_cdf]
    linarith only [central_area]
  exact abs_lt.mpr ⟨lt_of_not_ge (fun bad => (a.trans_le lo).not_ge (monotone_cdf normal bad)),
    lt_of_not_ge (fun bad => (hi.trans_lt b).not_ge (monotone_cdf normal bad))⟩
theorem cutoff_central (d l : ℤ) {p : ℚ} (lo : 1/5 ≤ p) (hi : p ≤ 68/100) :
    1/5 ≤ cutoff d l p ∧ cutoff d l p ≤ 68/100 := by
  have endpt : cutoff d l (68/100) = 68/100 := by norm_num [cutoff,taper]
  exact ⟨lo.trans (cutoff_range d l (by linarith only [lo]) (by linarith only [hi])).2.1,
    (cutoff_monotone d l hi).trans endpt.le⟩
end DegreeSevenModified
end
end

-- SevenMidpoint
section
open DegreeSevenNormal DegreeSevenPolar
open ProbabilityTheory Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DegreeSevenModified
def phi (x : ℝ) := gaussianPDFReal 0 1 x
theorem phi_deriv (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  have e := (bell_deriv x).const_mul (1 / √(2*π))
  have eq : phi = fun t => (1 / √(2*π))*bell t := funext pdf_bell
  rw [eq]
  convert! e using 1
  ring
theorem phi_cont : Continuous phi :=
  continuous_iff_continuousAt.mpr (fun x => (phi_deriv x).continuousAt)
end DegreeSevenModified
end
end

-- SevenMixtureNode
section
open Finset MeasureTheory ProbabilityTheory DegreeSevenIntervals DegreeSevenDeletion
open DegreeSevenPolar DegreeSevenWalk DegreeSevenResidual DegreeSevenCertificate
noncomputable section
namespace DegreeSevenModified
def nodeLevel (i : Kind) (w : Witness) : ℚ :=
  w.quantile + (i.offset w : ℚ) / 100000000
def nodeCenter (i : Kind) (w : Witness) : ℚ :=
  if i.degree = 2 then w.quantile else nodeLevel i w
def nodeK (i : Kind) : ℕ :=
  ruleK (policy i.degree (if i.flag then -1 else i.level))
end DegreeSevenModified
end
end

-- SevenMixturePairs
section
open Finset MeasureTheory ProbabilityTheory DegreeSevenIntervals DegreeSevenDeletion
open DegreeSevenPolar DegreeSevenWalk DegreeSevenAffinity DegreeSevenResidual
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Y K : Finset V} {x : V} {p : ℚ}
theorem model_dot_center (core : IsTwoCore G Y K) (hx : x ∈ K) (i : ↥(neighbors G K x)) :
    (∑ a, modelArray G K x none a * modelArray G K x (some i) a) =
      corr (into G x K) (neighborDegree G K x i) := by
  have hj : 1 < neighborDegree G K x i := lt_of_lt_of_le (by norm_num)
    (neighborDegree_min G core x i)
  have hd : 2 ≤ (neighbors G K x).card := core.2.1 x hx
  unfold modelArray
  rw [sum_coe_sort (neighbors G K x)
    (fun a => Real.sqrt (mixtureDirection G K x none a) * Real.sqrt (mixtureDirection G K x (some i) a))]
  have h := star_center_affinity i.property hd hj
  rw [Real.sqrt_mul (by positivity : 0 ≤ ((neighbors G K x).card:ℝ)),add_comm] at h
  exact h
end DegreeSevenModified
end
end

-- SevenFixedMidpoint
section
open MeasureTheory ProbabilityTheory Finset DegreeSevenModified DegreeSevenPolar
open Real DegreeSevenNormal
noncomputable section
namespace DegreeSevenResidual
theorem cdf_deriv (x : ℝ) : HasDerivAt (fun z => cdf normal z) (phi x) x := by
  have eq : (fun z => cdf normal z) =
      fun z => 1/2 + (1/√(2*π)) * ∫ y in (0:ℝ)..z, bell y := funext normal_cdf
  rw [eq,phi,pdf_bell]
  have e := intervalIntegral.integral_hasDerivAt_right
    (bell_continuous.intervalIntegrable (μ:=volume) 0 x)
    bell_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter bell_continuous.continuousAt
  exact (e.const_mul _).const_add _
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end DegreeSevenResidual
end
end

-- SevenMixtureSum
section
open Finset MeasureTheory ProbabilityTheory DegreeSevenIntervals DegreeSevenDeletion
open DegreeSevenPolar DegreeSevenWalk DegreeSevenResidual DegreeSevenCertificate
noncomputable section
namespace DegreeSevenModified
theorem nodeLevel_eq (i : Kind) (hi : i ∈ kinds) (w : Witness) :
    nodeLevel i w = cutoff i.degree (if i.flag then -1 else i.level) w.quantile := by
  unfold nodeLevel
  linarith only [witness_offset i hi w]
theorem nodeCenter_eq (i : Kind) (hi : i ∈ kinds) (w : Witness) :
    nodeCenter i w = ruleP (policy i.degree (if i.flag then -1 else i.level))
      w.quantile (nodeLevel i w) := by
  rw [nodeLevel_eq i hi]
  unfold nodeCenter
  rw [nodeLevel_eq i hi]
  let l := if i.flag then (-1:ℤ) else i.level
  by_cases h : i.degree = 2
  · rw [if_pos h,h]
    change w.quantile = ruleP (policy 2 l) w.quantile (cutoff 2 l w.quantile)
    by_cases eq : l = 0
    · rw [eq,special_type.1]; rfl
    have z : DegreeSevenDeletion.coefficient 2 l = 0 := by norm_num [DegreeSevenDeletion.coefficient,eq]
    rw [cutoff,z,zero_mul,add_zero]
    cases policy 2 l <;> rfl
  · have ne : (i.degree:ℤ) ≠ 2 := by omega
    rw [if_neg h]
    unfold policy
    split_ifs <;> first | rfl | omega
variable {w : Witness} {v : Kind → ℝ} {U : Kind → ℝ → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end DegreeSevenModified
end
end

-- SevenModifiedLocal
section
open DegreeSevenPolar DegreeSevenIntervals DegreeSevenWalk DegreeSevenDeletion
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A Y W K : Finset V} {L : ℕ} {f : V → V} {p q : ℚ}
omit [Fintype V] in
theorem decision {v : V} {S B S' B' : Finset V} (r : V → Rule)
    (base : v ∈ B ↔ v ∈ B') (sel : v ∈ S ↔ v ∈ S')
    (neighbors_same : v ∈ K → ∀ w ∈ neighbors G K v, w ∈ S ↔ w ∈ S') :
    v ∈ updated G K r B S ↔ v ∈ updated G K r B' S' := by
  simp only [updated,mem_filter,sel,base]
  by_cases hv : v ∈ K
  · have cnt : into G v (K ∩ S) = into G v (K ∩ S') := by
      unfold into
      congr 1
      ext w
      simp only [mem_filter,mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1,(neighbors_same hv w
        (mem_filter.mpr ⟨h.1.1,h.2⟩)).mp h.1.2⟩,h.2⟩,
        fun h => ⟨⟨h.1.1,(neighbors_same hv w
        (mem_filter.mpr ⟨h.1.1,h.2⟩)).mpr h.1.2⟩,h.2⟩⟩
    rw [cnt]
  · simp only [hv,not_false_eq_true,true_or]
theorem measurable_final (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (v : V) :
    MeasurableSet {x | v ∈ finalSet G A Y W K L f p x} := by
  let B := pick G Y K L f p
  let S := initial G A Y W K L f p
  let r := vertexRule G A Y W K
  have e : {x | v ∈ finalSet G A Y W K L f p x} =
      ⋃ b : Finset V, ⋃ s : Finset V,
        ({x | B x = b} ∩ {x | S x = s}) ∩ { _x : V → ℝ | v ∈ updated G K r b s} := by
    ext x
    simp [finalSet,B,S,r]
  rw [e]
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iUnion
  intro s
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.const _)
  · simp only [Finset.ext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun u =>
      (measurable_pick G Y K L f p u).iff (MeasurableSet.const _))
  · simp only [Finset.ext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun u =>
      (measurable_initial G A Y W K L f p u).iff (MeasurableSet.const _))
theorem final_depends (A Y W K : Finset V) (L : ℕ) {f : V → V} (hf : TreeLabels G K Y f)
    (p : ℚ) (v : V) (_ : v ∈ Y) (x y : V → ℝ)
    (same : ∀ j ∈ walkSupport G Y f (L+1) v, x j = y j)
    (w : V) (hw : w ∈ Y) (adj : v = w ∨ G.Adj v w) :
    w ∈ finalSet G A Y W K L f p x ↔ w ∈ finalSet G A Y W K L f p y := by
  have he : label (weights G K L (f w)) x = label (weights G K L (f w)) y :=
    label_eq G (K:=K) (L:=L) (fun j hj => same j
      (walkSupport_mono G Y f v (Nat.le_succ _) hj)) hw adj
  apply decision G
  · rw [mem_pick,mem_pick,he]
  · rw [mem_initial,mem_initial,he]
  intro hkw a ha
  obtain ⟨ak,e⟩ := mem_filter.mp ha
  have sub : walkBall G (L+1) (f w) ⊆ walkSupport G Y f (L+1) v := by
    rcases adj with rfl|ed
    · exact walkSupport_self G Y f _ _
    · exact walkSupport_neighbor G f _ hw ed
  rw [hf.fixed w hkw] at sub
  have lbl : label (weights G K L a) x = label (weights G K L a) y := by
    refine sum_congr rfl ?_
    intro j _
    by_cases m : j ∈ walkBall G L a
    · rw [same j (sub (walkBall_adj G e L m))]
    · simp [weights,ak,endpoint_outside G K m]
  rw [mem_initial,mem_initial,hf.fixed a ak,lbl]
lemma param_le {j : ℕ} (hj : j ≤ 100000000000) : param j ≤ 1 := by
  have b : (j:ℚ) ≤ 100000000000 := by exact_mod_cast hj
  unfold param
  linarith
lemma param_pos (j : ℕ) : 0 ≤ param j := by unfold param; positivity
lemma param_mono (j : ℕ) : param j ≤ param (j+1) := by
  unfold param
  push_cast
  linarith
theorem chain_nested (A W : Finset V) (core : IsTwoCore G Y K) (L : ℕ)
    (f : V → V) (x : V → ℝ) :
    chain G A Y W K L f x 0 = ∅ ∧ chain G A Y W K L f x 100000000000 = Y ∧
    ∀ j, j < 100000000000 → chain G A Y W K L f x j ⊆ chain G A Y W K L f x (j+1) := by
  refine ⟨?_,?_,fun j _ => final_mono G A Y W K L f (param_mono j) x⟩
  · have zero : param 0 = 0 := by norm_num [param]
    have em : pick G Y K L f 0 x = ∅ := by ext v; simp [mem_pick,chosen]
    rw [chain,zero,finalSet,outside G A Y W K L f 0 (Or.inl (by norm_num)),em,updated_empty]
  · have last : param 100000000000 = 1 := by norm_num [param]
    have all : pick G Y K L f 1 x = Y := by ext v; simp [mem_pick,chosen]
    rw [chain,last,finalSet,outside G A Y W K L f 1 (Or.inr (by norm_num)),all]
    apply updated_full G core.1 (typeLabel G A Y W K) core.2.1
    intro v _
    unfold typeLabel
    split <;> omega
end DegreeSevenModified
end
end

-- SevenGrowth
section
open DegreeSevenPolar DegreeSevenIntervals DegreeSevenWalk DegreeSevenDeletion
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A Y W K : Finset V} {L : ℕ} {f : V → V} {p q : ℚ}
theorem change_cover (A Y W K : Finset V) (L : ℕ) (f : V → V)
    (pq : p ≤ q) (v : V) :
    {x | v ∈ finalSet G A Y W K L f q x} ⊆
      {x | v ∈ finalSet G A Y W K L f p x} ∪
      (({x | v ∈ pick G Y K L f q x} \ {x | v ∈ pick G Y K L f p x}) ∪
      (⋃ u ∈ insert v (neighbors G K v),
        ({x | u ∈ initial G A Y W K L f q x} \ {x | u ∈ initial G A Y W K L f p x}))) := by
  intro x hx
  by_cases h : x ∈ ({x | v ∈ pick G Y K L f q x} \ {x | v ∈ pick G Y K L f p x})
  · exact Or.inr (Or.inl h)
  by_cases h' : x ∈ ⋃ u ∈ insert v (neighbors G K v),
        ({x | u ∈ initial G A Y W K L f q x} \ {x | u ∈ initial G A Y W K L f p x})
  · exact Or.inr (Or.inr h')
  have hb : v ∈ pick G Y K L f q x ↔ v ∈ pick G Y K L f p x := by
    refine ⟨fun k => Classical.byContradiction (fun e => h ⟨k,e⟩),?_⟩
    intro k
    obtain ⟨hv,s⟩ := (mem_pick G).mp k
    exact (mem_pick G).mpr ⟨hv,chosen_mono pq s⟩
  have hs (u : V) (m : u ∈ insert v (neighbors G K v)) :
      u ∈ initial G A Y W K L f q x ↔ u ∈ initial G A Y W K L f p x := by
    constructor
    · intro k
      by_contra e
      exact h' (Set.mem_iUnion₂.mpr ⟨u,m,k,e⟩)
    intro k
    obtain ⟨hu,s⟩ := (mem_initial G).mp k
    exact (mem_initial G).mpr ⟨hu,chosen_mono (level_slope G A Y W K pq u).1 s⟩
  exact Or.inl ((decision G (vertexRule G A Y W K) hb (hs v (mem_insert_self ..))
    (fun _ u m => hs u (mem_insert_of_mem m))).mp hx)
theorem prob_growth (reg : G.IsRegularOfDegree 7)
    (A W : Finset V) (core : IsTwoCore G Y K) (pos : 0 < L) (f : V → V)
    (lp : 0 ≤ p) (pq : p ≤ q) (uq : q ≤ 1) (v : V) (hv : v ∈ Y) :
    (law V).real {x | v ∈ finalSet G A Y W K L f q x} ≤
    (law V).real {x | v ∈ finalSet G A Y W K L f p x} + 23*((q:ℝ)-p) := by
  let J := insert v (neighbors G K v)
  let E := fun u => {x | u ∈ initial G A Y W K L f q x} \ {x | u ∈ initial G A Y W K L f p x}
  have sub (u : V) :
      {x | u ∈ initial G A Y W K L f p x} ⊆ {x | u ∈ initial G A Y W K L f q x} := by
    intro x k
    obtain ⟨hu,s⟩ := (mem_initial G).mp k
    exact (mem_initial G).mpr ⟨hu,chosen_mono (level_slope G A Y W K pq u).1 s⟩
  have diff (u : V) (hu : u ∈ J) : (law V).real (E u) ≤ 11/4*((q:ℝ)-p) := by
    have uy : u ∈ Y := (mem_insert.mp hu).elim (fun e => e.symm ▸ hv)
      (fun e => core.1 (mem_filter.mp e).1)
    unfold E
    rw [measureReal_sdiff (sub u) (measurable_initial G A Y W K L f p u),
      initial_prob G A W core pos f (lp.trans pq) uq u uy,
      initial_prob G A W core pos f lp (pq.trans uq) u uy]
    have z := (Rat.cast_le (K:=ℝ)).mpr (level_slope G A Y W K pq u).2
    push_cast at z
    exact z
  have bsub : {x | v ∈ pick G Y K L f p x} ⊆ {x | v ∈ pick G Y K L f q x} := by
    intro x k
    obtain ⟨hy,s⟩ := (mem_pick G).mp k
    exact (mem_pick G).mpr ⟨hy,chosen_mono pq s⟩
  have card : (J.card:ℝ) ≤ 8 := by exact_mod_cast walkClosed_size G reg K v
  have pq' : (p:ℝ) ≤ q := by exact_mod_cast pq
  have b := mul_le_mul_of_nonneg_right card
    (show 0 ≤ 11/4*((q:ℝ)-p) by linarith only [pq'])
  refine (measureReal_mono (change_cover G A Y W K L f pq v)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans ?_)))
  rw [measureReal_sdiff bsub (measurable_pick G Y K L f p v),
    pick_prob G core pos f (lp.trans pq) uq v hv,
    pick_prob G core pos f lp (pq.trans uq) v hv]
  have i := (measureReal_biUnion_finset_le J E (μ:=law V)).trans (sum_le_sum diff)
  rw [sum_const,nsmul_eq_mul] at i
  change (q:ℝ) - p + (law V).real (⋃ u ∈ J,E u) ≤ _
  linarith only [i,b]
theorem mean_final_size (A Y W K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) :
    (∫ x, ((finalSet G A Y W K L f p x).card:ℝ) ∂law V) =
      ∑ v ∈ Y, (law V).real {x | v ∈ finalSet G A Y W K L f p x} := by
  let Z := finalSet G A Y W K L f p
  have points (v : V) := treeBit_mean (law V) Z v (measurable_final G A Y W K L f p v)
  have e (x : V → ℝ) : ((Z x).card:ℝ) = ∑ v ∈ Y, treeBit (Z x) v := by
    have sub : Z x ⊆ Y := final_subset G A Y W K L f p x
    simp only [treeBit,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  change (∫ x, ((Z x).card:ℝ) ∂law V) = _
  simp_rw [e]
  rw [integral_finsetSum _ (fun v _ => (points v).1)]
  exact sum_congr rfl fun v _ => (points v).2
theorem chain_growth (reg : G.IsRegularOfDegree 7) (A W : Finset V)
    (core : IsTwoCore G Y K) (pos : 0 < L) (f : V → V) {t : ℕ} (small : Y.card ≤ t)
    (j : ℕ) (hj : j < 100000000000) :
    (∫ x, realSize (chain G A Y W K L f) (j+1) x ∂law V) ≤
    (∫ x, realSize (chain G A Y W K L f) j x ∂law V) + (t:ℝ)/1000000000 := by
  unfold realSize chain
  rw [mean_final_size,mean_final_size]
  refine (sum_le_sum (prob_growth G reg A W core pos f (param_pos j)
    (param_mono j) (param_le hj))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  unfold param
  push_cast
  linarith only [sz,Nat.cast_nonneg (α:=ℝ) t]
end DegreeSevenModified
end
end

-- SevenStarTails
section
open DegreeSevenIntervals DegreeSevenPolar DegreeSevenDeletion DegreeSevenNormal
open DegreeSevenCertificate DegreeSevenWalk
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace DegreeSevenModified
theorem height_gain {p q : ℚ} (q0 : 0 ≤ q) (side : q = p ∨ q = 1-p)
    (v : ℚ) (hv : 0 ≤ v) :
    (DegreeSevenFirst.K:ℝ) * height p - (v:ℝ)*q ≤ (DegreeSevenFirst.gain v:ℝ) := by
  unfold height
  split
  next h =>
    have point : cdf (gaussianReal 0 1) (cut p) = (p:ℝ) := cut_spec h.1 h.2
    rcases side with rfl|rfl
    · rw [← point]
      exact gaussian_gain _ _ hv
    · have mirror : cdf (gaussianReal 0 1) (-(cut p)) = ((1-p:ℚ):ℝ) := by
        rw [reflected_cdf]
        rw [normal_cdf] at point
        push_cast
        linarith only [point]
      have g := gaussian_gain (-(cut p)) v hv
      rw [neg_sq,mirror] at g
      exact g
  next =>
    have b : (0:ℝ) ≤ DegreeSevenFirst.gain v := by exact_mod_cast gain_nonneg hv
    have lv : (0:ℝ) ≤ v := by exact_mod_cast hv
    have lp : (0:ℝ) ≤ q := by exact_mod_cast q0
    linarith only [b,mul_nonneg lv lp]
variable {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A Y W K : Finset V} {L t : ℕ} {f : V → V} {p q : ℚ}
omit [Fintype V] in
theorem updated_le_base {S : Finset V}
    (sub : Y ⊆ A) (ky : K ⊆ Y) (sy : S ⊆ Y)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W) :
    cost G A W (updated G K (vertexRule G A Y W K) S S) ≤ cost G A W S := by
  have h := actual_updated_cost G sub ky sy (Subset.refl S) charge
  dsimp only at h
  have point (v : V) :
      DegreeSevenDeletion.upper (vertexRule G A Y W K v) (into G v K)
          (into G v (K ∩ S)) (decide (v ∈ S)) (decide (v ∈ S)) ≤
      (if decide (v ∈ S) then (into G v K:ℤ) - into G v (K ∩ S) else 0) -
          correction (vertexRule G A Y W K v) (decide (v ∈ S)) (decide (v ∈ S)) := by
    cases vertexRule G A Y W K v <;> cases decide (v ∈ S) <;>
      simp [DegreeSevenDeletion.upper,DegreeSevenDeletion.star,correction]
    omega
  have sums := sum_le_sum (s:=K) (fun v _ => point v)
  have h' := le_of_add_le_add_right (h.trans (add_le_add le_rfl sums))
  unfold cost
  exact_mod_cast h'
omit [DecidableEq V] in
theorem integrable_selection {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Finset V}
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : ∀ v, MeasurableSet {x | v ∈ S x})
    (H : Finset V → ℝ) :
    Integrable (fun x => H (S x)) μ := by
  refine (integrable_const (μ:=μ) (∑ t : Finset V, ‖H t‖)).mono'
    (measurable_selection hm H).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x =>
    single_le_sum (f:=fun t => ‖H t‖) (fun i _ => norm_nonneg _) (mem_univ (S x)))
theorem tail_core_estimate (reg : G.IsRegularOfDegree 7)
    (core : IsTwoCore G Y K) (pos : 0 < L) (ok : AngleOK L)
    (hf : TreeLabels G K Y f) (p : ℚ) :
    (∑ e ∈ starEdges G K, (law V).real {x | e.1 ∈ pick G Y K L f p x ∧
      e.2 ∉ pick G Y K L f p x}) ≤
    ((DegreeSevenFirst.K:ℝ) * height p * ((doubleExcess G K:ℝ)/2)
      + (Y.card:ℝ)/1000000000) / 2 := by
  have hh := height_bounds p
  have hb := mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg (α:=ℝ) Y.card)
  refine (pick_edges G core pos hf p).trans ?_
  apply (mul_le_mul_of_nonneg_left (ok V G reg Y K core) (div_nonneg hh.1 (by norm_num))).trans
  unfold DegreeSevenFirst.K
  push_cast
  linarith only [hb]
theorem final_le_mean (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (edge : p ≤ 1/5 ∨ 68/100 ≤ p) (L : ℕ) (f : V → V) :
    (∫ x, (cost G A W (finalSet G A Y W K L f p x):ℝ) ∂law V) ≤
    (∫ x, (cost G A W (pick G Y K L f p x):ℝ) ∂law V) := by
  unfold finalSet
  rw [outside G A Y W K L f p edge]
  have m := measurable_pick G Y K L f p
  apply integral_mono
    (integrable_selection (law V) m
      (fun S => (cost G A W (updated G K (vertexRule G A Y W K) S S):ℝ)))
    (integrable_selection (law V) m (fun S => (cost G A W S:ℝ)))
  intro x
  exact (Rat.cast_le (K:=ℝ)).mpr
    (updated_le_base G sub core.1 (pick_subset G Y K L f p x) charge)
theorem tail_bound (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (ok : AngleOK L)
    (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (small : Y.card ≤ t) (lp : 0 ≤ p) (up : p ≤ 1)
    (edge : p ≤ 1/5 ∨ 68/100 ≤ p) (q0 : 0 ≤ q) (side : q = p ∨ q = 1-p) :
    TailMean p q (cost G A W Y)
      (omegaSum (starEdges G K) (starKinds (vertexKind G A Y W K))) t
      (∫ x, (cost G A W (finalSet G A Y W K L f p x):ℝ) ∂law V) := by
  refine ⟨(DegreeSevenFirst.K:ℝ) * height p, mul_nonneg K_pos.le (height_bounds p).1,
    mul_le_of_le_one_right K_pos.le (height_bounds p).2, fun v hv _ => height_gain q0 side v hv, ?_⟩
  let Z := pick G Y K L f p
  have same (x : V → ℝ) (v : V) (hv : v ∈ Y) : v ∈ Z x ↔ f v ∈ Z x := by
    simp only [Z,mem_pick,hv,hf.maps v hv,hf.idem v hv]
  have mean := tree_mean G (law V) Z A W f core.1
    (by decide : 0 < 100000000) err (pick_subset G Y K L f p)
    same (fun v _ => measurable_pick G Y K L f p v)
    (pick_prob G core pos f lp up)
    (tail_core_estimate G reg core pos ok hf p)
  apply (final_le_mean G sub core charge edge L f).trans
  apply mean.trans
  have ex := (star_incidence G reg small core (vertexKind_typed G reg A Y W K sub core)).2.2.1
  rw [ex]
  have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  push_cast
  linarith only [sz,Nat.cast_nonneg (α:=ℝ) t]
theorem tail_left (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (ok : AngleOK L)
    (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (small : Y.card ≤ t) (lp : 0 ≤ p) (left : p ≤ 1/5) :
    TailMean p p (cost G A W Y)
      (omegaSum (starEdges G K) (starKinds (vertexKind G A Y W K))) t
      (∫ x, (cost G A W (finalSet G A Y W K L f p x):ℝ) ∂law V) :=
  tail_bound G reg sub core charge pos ok hf err small lp (by linarith only [left])
    (Or.inl left) lp (Or.inl rfl)
theorem tail_right (reg : G.IsRegularOfDegree 7)
    (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (ok : AngleOK L)
    (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (small : Y.card ≤ t) (right : 68/100 ≤ p) (up : p ≤ 1) :
    TailMean p (1-p) (cost G A W Y)
      (omegaSum (starEdges G K) (starKinds (vertexKind G A Y W K))) t
      (∫ x, (cost G A W (finalSet G A Y W K L f p x):ℝ) ∂law V) :=
  tail_bound G reg sub core charge pos ok hf err small (by linarith only [right]) up
    (Or.inr right) (sub_nonneg.mpr up) (Or.inr rfl)
end DegreeSevenModified
end
end

-- SevenCentral
section
open DegreeSevenPolar DegreeSevenIntervals DegreeSevenWalk DegreeSevenDeletion
open Finset MeasureTheory
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A Y W K : Finset V} {L : ℕ} {f : V → V} {p q : ℚ}
open Filter DegreeSevenCertificate
def Central [DegreeSevenCertificate.Prices] (L : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V) (t : ℕ), Y.card ≤ t →
    Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
    (∀ v ∈ Y, 4 ≤ into G v A + into G v W) →
    ∀ f : V → V, TreeLabels G K Y f → 100000000 * treeError G K Y f ≤ 2 * Y.card →
    ∀ j : ℕ, j ≤ 100000000000 → 1/5 ≤ param j → param j ≤ 68/100 →
    ChordMean (starEdges G K) (starKinds (vertexKind G A Y W K))
      (param j) t (cost G A W Y)
      (∫ x, (cost G A W (finalSet G A Y W K L f (param j) x):ℝ) ∂law V)
theorem mesh_data [DegreeSevenCertificate.Prices] (reg : G.IsRegularOfDegree 7) (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    (core : IsTwoCore G Y K) (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    {t : ℕ} (small : Y.card ≤ t) (pos : 0 < L) (ok : AngleOK L)
    (hf : TreeLabels G K Y f)
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * 100000000 + 1)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    (large : 10^20*((100000000000:ℝ)+1)*(196*(walkDegree 100000000 (L+1):ℝ)) < t)
    (mid : Central L) :
    StarMeshData G A Y W K 100000000000 t param (law V) (chain G A Y W K L f)
      (196*(walkDegree 100000000 (L+1):ℝ)) := by
  have loc (j : ℕ) :=
    local_variance G reg sub opp (finalSet G A Y W K L f (param j))
      (final_subset G A Y W K L f (param j)) (measurable_final G A Y W K L f (param j))
      (walkSupport G Y f (L+1)) (walkDegree 100000000 (L+1))
      (fun v _ => near_bound G reg fib (L+1) v)
      (final_depends G A Y W K L hf (param j))
  refine ⟨by positivity,?_,fun j hj => ⟨param_pos j,param_le hj⟩,
    ae_of_all _ (chain_nested G A W core L f),fun j _ => (loc j).1,?_,
    chain_growth G reg A W core pos f small,?_⟩
  · push_cast
    exact large
  · intro j hj
    exact ⟨fun lh => tail_left G reg sub core charge pos ok hf err small (param_pos j) lh,
      mid V G reg A Y W K t small sub opp core charge f hf err j hj,
      fun rh => tail_right G reg sub core charge pos ok hf err small rh (param_le hj)⟩
  · intro j _
    have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
    have inc := mul_le_mul_of_nonneg_left sz
      (show 0 ≤ 196 * (walkDegree 100000000 (L+1) : ℝ) by positivity)
    exact ⟨(loc j).2.1.trans inc,(loc j).2.2.trans inc⟩
theorem star_law_of_central [DegreeSevenCertificate.Prices] (h : ∀ᶠ L : ℕ in atTop, Central L) : StarLaw := by
  have angles : ∀ᶠ L : ℕ in atTop, AngleOK L :=
    DegreeSevenAngle.total_angle (by norm_num : (0:ℝ) < 1/1000000000)
  obtain ⟨L,mid,pos,ok⟩ := (h.and ((eventually_gt_atTop 0).and angles)).exists
  let D := 196 * (walkDegree 100000000 (L+1):ℝ)
  obtain ⟨T,large⟩ := exists_nat_gt (10^20*((100000000000:ℝ)+1)*D)
  apply star_of_real_mesh
  refine ⟨T,?_⟩
  intro V _ _ G _ reg A Y W K t ht small sub opp core charge
  obtain ⟨f,hf,fib,err⟩ := tree_split G reg core 100000000
  exact ⟨V → ℝ,inferInstance,law V,inferInstance,chain G A Y W K L f,100000000000,
    param,D, mesh_data G reg sub opp core charge small pos ok hf fib err
      (large.trans_le (by exact_mod_cast ht)) mid⟩
end DegreeSevenModified
end
end

-- SevenNoise
section
open MeasureTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] {V : Type} [Fintype V]
variable {F : (ι → ℝ) → ℝ} {μ ν ω : Measure (ι → ℝ)}
structure Test (F : (ι → ℝ) → ℝ) : Prop where
  meas : Measurable F
  bound : ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B
def Below (F : (ι → ℝ) → ℝ) (μ ν : Measure (ι → ℝ)) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ z : ι → ℝ,
    (∫ x, F (c • (z+x)) ∂μ) ≤ ∫ x, F (c • (z+x)) ∂ν
omit [Fintype ι] in
lemma Below.trans (h : Below F μ ν) (g : Below F ν ω) : Below F μ ω :=
  fun c hc z => (h c hc z).trans (g c hc z)
omit [Fintype ι] in
lemma Test.int (t : Test F) {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsFiniteMeasure ρ] {g : Ω → ι → ℝ} (hg : Measurable g) :
    Integrable (fun x => F (g x)) ρ := by
  obtain ⟨B,b⟩ := t.bound
  exact Integrable.mono' (integrable_const B) (t.meas.comp hg).aestronglyMeasurable
    (ae_of_all _ fun _ => b _)
lemma Below.left (h : Below F μ ν) (t : Test F) (ρ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    Below F (ρ ∗ μ) (ρ ∗ ν) := by
  intro c hc z
  have ui (σ : Measure (ι → ℝ)) [IsProbabilityMeasure σ] :=
    t.int (ρ ∗ σ) (g := fun x => c • (z+x)) (by fun_prop)
  have bi (σ : Measure (ι → ℝ)) [IsProbabilityMeasure σ] :=
    (t.int (ρ.prod σ) (g := fun x => c • (z+(x.1+x.2))) (by fun_prop)).integral_prod_left
  rw [integral_conv (ui μ),integral_conv (ui ν)]
  exact integral_mono (bi μ) (bi ν) (fun x => by simpa only [add_assoc] using h c hc (z+x))
lemma Below.right (h : Below F μ ν) (t : Test F) (ρ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    Below F (μ ∗ ρ) (ν ∗ ρ) := by
  rw [Measure.conv_comm μ,Measure.conv_comm ν]
  exact h.left t ρ
def repeated (μ : Measure (ι → ℝ)) : ℕ → Measure (ι → ℝ)
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ repeated μ n
instance repeated_prob [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (repeated μ n) := by
  induction n with
  | zero => simp only [repeated]; infer_instance
  | succ n ih => rw [repeated]; infer_instance
theorem reuse (h : Below F (μ ∗ ω) (ν ∗ ω)) (t : Test F)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ω] (n : ℕ) :
    Below F (repeated μ n ∗ ω) (repeated ν n ∗ ω) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih =>
    rw [repeated,repeated,Measure.conv_assoc,Measure.conv_assoc]
    apply (ih.left t μ).trans
    rw [← Measure.conv_assoc, ← Measure.conv_assoc, Measure.conv_comm μ, Measure.conv_comm ν,
      Measure.conv_assoc, Measure.conv_assoc]
    exact h.left t _
end DegreeSevenComparison
end
end

-- SevenKick
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def kick (i j : ι) (p : ℝ × ℝ) : ι → ℝ := Pi.single i p.1 + Pi.single j p.2
def pairMeasure (i j : ι) (r : ℝ) :=
  (normal.prod normal).map (fun p => kick i j (rotated (Real.arccos r) p))
omit [Fintype ι] in
lemma kick_meas (i j : ι) : Measurable (kick i j) := by
  apply measurable_pi_lambda
  intro k
  simp only [kick,Pi.add_apply,Pi.single_apply]
  apply Measurable.add
  · by_cases hi : k = i <;> simp only [hi,if_true,if_false] <;> fun_prop
  · by_cases hj : k = j <;> simp only [hj,if_true,if_false] <;> fun_prop
instance pair_prob (i j : ι) (r : ℝ) : IsProbabilityMeasure (pairMeasure i j r) :=
  Measure.isProbabilityMeasure_map ((kick_meas i j).comp (meas_rotated _)).aemeasurable
end DegreeSevenComparison
end
end

-- SevenArrayLaw
section
open MeasureTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] {V : Type} [Fintype V]
open Complex
variable [DecidableEq ι]
def gram (a : ι → V → ℝ) (i j : ι) := ∑ k, a i k * a j k
def rowMap (a : ι → V → ℝ) (x : V → ℝ) (i : ι) := label (a i) x
def rows (a : ι → V → ℝ) (c : ℝ) :=
  (law V).map (fun x => c • rowMap a x)
omit [Fintype ι] [DecidableEq ι] in
lemma meas_row (a : ι → V → ℝ) : Measurable (rowMap a) :=
  measurable_pi_lambda _ (fun i => meas_label (a i))
omit [Fintype ι] [DecidableEq ι] in
lemma meas_scaled (a : ι → V → ℝ) (c : ℝ) : Measurable (fun x => c • rowMap a x) :=
  (meas_row a).const_smul c
instance rows_prob (a : ι → V → ℝ) (c : ℝ) : IsProbabilityMeasure (rows a c) :=
  Measure.isProbabilityMeasure_map (meas_scaled a c).aemeasurable
def wt (L : StrongDual ℝ (ι → ℝ)) (i : ι) : ℝ := L (Pi.single i 1)
omit [Fintype ι] in
lemma single_wt (L : StrongDual ℝ (ι → ℝ)) (i : ι) (r : ℝ) :
    L (Pi.single i r) = wt L i * r := by
  rw [show (Pi.single i r : ι → ℝ) = r • Pi.single i (1 : ℝ) by rw [← Pi.single_smul]; simp,
    map_smul,smul_eq_mul,mul_comm]
  rfl
def phase (v : ℝ) := exp (-(v : ℂ) / 2)
lemma phase_add (v w : ℝ) : phase (v+w) = phase v * phase w := by
  simp [phase,add_div,exp_add,mul_comm]
lemma rows_fourier (a : ι → V → ℝ) (c : ℝ) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (rows a c) L =
      phase (c^2 * ∑ i, ∑ j, wt L i * wt L j * gram a i j) := by
  have lin (x : V → ℝ) :
      L (c • rowMap a x) = label (fun k => c * ∑ i, wt L i * a i k) x := by
    rw [map_smul,smul_eq_mul,← univ_sum_single (rowMap a x),map_sum]
    simp only [single_wt,rowMap,label,mul_sum,sum_mul,← mul_assoc]
    rw [sum_comm]
  rw [rows,charFunDual_apply,integral_map (meas_scaled a c).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [lin]
  rw [DegreeSevenPolar.fourier]
  apply congrArg phase
  simp only [mul_pow,← mul_sum]
  congr 1
  simp only [sq,sum_mul,mul_sum,gram]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring
lemma pair_fourier (i j : ι) (r : ℝ) (lo : -1 ≤ r) (hi : r ≤ 1)
    (L : StrongDual ℝ (ι → ℝ)) : charFunDual (pairMeasure i j r) L =
    phase (wt L i ^ 2 + wt L j ^ 2 + 2 * wt L i * wt L j * r) := by
  let a := Real.arccos r
  have lin (p : ℝ × ℝ) :
      L (kick i j (rotated a p)) =
        (wt L i + wt L j * Real.cos a)*p.1 + (wt L j * Real.sin a)*p.2 := by
    simp only [kick,map_add,single_wt,rotated,turn]
    ring
  have m : Measurable (fun p => kick i j (rotated (Real.arccos r) p)) :=
    (kick_meas i j).comp (meas_rotated a)
  rw [pairMeasure,charFunDual_apply,
    integral_map m.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  change (∫ p, exp (((L (kick i j (rotated a p))) : ℂ) * I) ∂normal.prod normal) = _
  simp only [lin]
  rw [fourier_two]
  apply congrArg phase
  have rel := Real.sin_sq_add_cos_sq a
  have cr : Real.cos a = r := Real.cos_arccos lo hi
  rw [cr] at rel ⊢
  linarith only [congrArg (fun u : ℝ => (wt L j)^2 * u) rel]
end DegreeSevenComparison
end
end

-- SevenPairOrder
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
theorem meas_turn (α : ℝ) : Measurable (turn α) := by unfold turn; fun_prop
open Complex in
theorem turn_map (α : ℝ) : (normal.prod normal).map (turn α) = normal := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,integral_map (meas_turn α).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have eq (p : ℝ × ℝ) : (t:ℂ) * (turn α p:ℂ) =
      ((t*Real.cos α*p.1+t*Real.sin α*p.2:ℝ):ℂ) := by
    rw [← ofReal_mul]
    unfold turn
    congr 1
    ring
  simp_rw [eq]
  have s : (t*Real.cos α)^2+(t*Real.sin α)^2 = t^2 := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [fourier_two,s]
  unfold normal
  rw [charFun_gaussianReal]
  simp only [ofReal_zero,NNReal.coe_one,ofReal_one,ofReal_pow]
  congr 1
  ring
def leftAt (a : ℝ) := {p : ℝ × ℝ | p.1 ≤ a}
def belowAt (α b : ℝ) := {p : ℝ × ℝ | turn α p ≤ b}
def pairProb (α a b : ℝ) := (normal.prod normal).real (belowAt α b ∩ leftAt a)
theorem below_mass (α b : ℝ) :
    (normal.prod normal).real (belowAt α b) = normal.real (Iic b) := by
  have eq := congrArg (fun m : Measure ℝ => m (Iic b)) (turn_map α)
  simp only [Measure.map_apply (meas_turn α) measurableSet_Iic] at eq
  exact congrArg ENNReal.toReal eq
theorem left_mass (a : ℝ) :
    (normal.prod normal).real (leftAt a) = normal.real (Iic a) := by
  have eq : (normal.prod normal).map Prod.fst = normal := measurePreserving_fst.map_eq
  have h := congrArg (fun m : Measure ℝ => m (Iic a)) eq
  simp only [Measure.map_apply measurable_fst measurableSet_Iic] at h
  exact congrArg ENNReal.toReal h
theorem right_reverse {α β a b : ℝ}
    (h : belowAt β b \ leftAt a ⊆ belowAt α b \ leftAt a) :
    pairProb α a b ≤ pairProb β a b := by
  have hm : MeasurableSet (leftAt a) := measurableSet_le measurable_fst measurable_const
  have s (u : ℝ) : pairProb u a b + (normal.prod normal).real (belowAt u b \ leftAt a) =
      normal.real (Iic b) :=
    (measureReal_inter_add_sdiff hm).trans (below_mass u b)
  linarith only [s α,s β,measureReal_mono (μ := normal.prod normal) h]
open Real in
theorem pair_angle_order (a b : ℝ) {α β : ℝ} (ha : α ∈ Ioo 0 π) (hb : β ∈ Ioo 0 π)
    (h : β ≤ α) : pairProb α a b ≤ pairProb β a b := by
  have np := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
    (show α - β ≤ π by linarith only [ha.2,hb.1])
  rw [sin_sub] at np
  have sa := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have sb := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  rcases le_total ((b-cos α*a)*sin β) ((b-cos β*a)*sin α) with lo | hi
  · refine measureReal_mono ?_
    intro p hp
    change cos α*p.1 + sin α*p.2 ≤ b ∧ p.1 ≤ a at hp
    change cos β*p.1 + sin β*p.2 ≤ b ∧ p.1 ≤ a
    refine ⟨?_,hp.2⟩
    apply le_of_mul_le_mul_left _ sa
    linarith only [lo,mul_le_mul_of_nonneg_left hp.1 sb.le,
      mul_nonneg np (sub_nonneg.mpr hp.2)]
  · apply right_reverse
    intro p hp
    change cos β*p.1 + sin β*p.2 ≤ b ∧ ¬ p.1 ≤ a at hp
    change cos α*p.1 + sin α*p.2 ≤ b ∧ ¬ p.1 ≤ a
    refine ⟨?_,hp.2⟩
    apply le_of_mul_le_mul_left _ sb
    linarith only [hi,mul_le_mul_of_nonneg_left hp.1 sa.le,
      mul_nonneg np (sub_nonneg.mpr (le_of_not_ge hp.2))]
open Real in
theorem pair_order (a b : ℝ) {r s : ℝ} (hr : r ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1)
    (h : r ≤ s) : pairProb (arccos r) a b ≤ pairProb (arccos s) a b :=
  pair_angle_order a b ⟨arccos_pos.mpr hr.2,arccos_lt_pi.mpr hr.1⟩
    ⟨arccos_pos.mpr hs.2,arccos_lt_pi.mpr hs.1⟩ (arccos_le_arccos h)
open Real in
theorem pair_singular_low (α a b : ℝ) : pairProb π a b ≤ pairProb α a b := by
  rcases lt_or_ge a (-b) with lo | hi
  · refine measureReal_mono ?_
    intro p hp
    have l : p.1 ≤ a := hp.2
    have r : turn π p ≤ b := hp.1
    simp [turn] at r
    exfalso
    linarith
  · apply right_reverse
    intro p hp
    refine ⟨?_,hp.2⟩
    have l : ¬ p.1 ≤ a := hp.2
    change turn π p ≤ b
    simp [turn]
    linarith
theorem pair_singular_high (α a b : ℝ) : pairProb α a b ≤ pairProb 0 a b := by
  rcases le_total a b with lo | hi
  · refine measureReal_mono ?_
    intro p hp
    refine ⟨?_,hp.2⟩
    change turn 0 p ≤ b
    simpa [turn] using (show p.1 ≤ a from hp.2).trans lo
  · apply right_reverse
    intro p hp
    have l : ¬ p.1 ≤ a := hp.2
    have r : turn 0 p ≤ b := hp.1
    simp [turn] at r
    exfalso
    linarith
open Real in
theorem pair_order_closed (a b : ℝ) {r s : ℝ} (hr : -1 ≤ r) (hs : s ≤ 1)
    (h : r ≤ s) : pairProb (arccos r) a b ≤ pairProb (arccos s) a b := by
  rcases hr.eq_or_lt with hh | rr
  · rw [← hh,arccos_neg_one]
    exact pair_singular_low _ _ _
  rcases hs.eq_or_lt with hh | ss
  · rw [hh,arccos_one]
    exact pair_singular_high _ _ _
  exact pair_order a b ⟨rr,h.trans_lt ss⟩ ⟨rr.trans_le h,ss⟩ h
end DegreeSevenPolar
end
end

-- SevenPairScore
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
def score (f : Bool → Bool → ℝ) (a b : ℝ) (p : ℝ × ℝ) :=
  f (decide (p.1 ≤ a)) (decide (p.2 ≤ b))
def mixed (f : Bool → Bool → ℝ) :=
  f true true - f true false - f false true + f false false
theorem score_rotated_expectation (f : Bool → Bool → ℝ) (a b α : ℝ) :
    (∫ p, score f a b (rotated α p) ∂normal.prod normal) =
      f false false + normal.real (Iic a) * (f true false - f false false)
        + normal.real (Iic b) * (f false true - f false false) + pairProb α a b * mixed f := by
  let μ := normal.prod normal
  have l : MeasurableSet (leftAt a) := measurableSet_le measurable_fst measurable_const
  have r : MeasurableSet (belowAt α b) := measurableSet_le (meas_turn α) measurable_const
  have x := (integrable_const (μ := μ) (f true false - f false false)).indicator l
  have y := (integrable_const (μ := μ) (f false true - f false false)).indicator r
  have z := (integrable_const (μ := μ) (mixed f)).indicator (r.inter l)
  have c := integrable_const (μ := μ) (f false false)
  have eq (p : ℝ × ℝ) : score f a b (rotated α p) = f false false
      + (leftAt a).indicator (fun _ => f true false - f false false) p
      + (belowAt α b).indicator (fun _ => f false true - f false false) p
      + (belowAt α b ∩ leftAt a).indicator (fun _ => mixed f) p := by
    by_cases h : p.1 ≤ a <;> by_cases k : turn α p ≤ b <;>
      simp [score,mixed,rotated,belowAt,leftAt,h,k]
    all_goals ring
  simp_rw [eq]
  erw [integral_add ((c.add x).add y) z,integral_add' (c.add x) y,integral_add' c x,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ l,
    integral_indicator_const _ r, integral_indicator_const _ (r.inter l)]
  simp only [smul_eq_mul,left_mass,below_mass,pairProb,μ]
theorem threshold_score_order (f : Bool → Bool → ℝ)
    (mix : f true true - f true false - f false true + f false false ≤ 0) (a b : ℝ)
    {r s : ℝ} (hr : -1 ≤ r) (hs : s ≤ 1) (h : r ≤ s) :
    (∫ p, score f a b (rotated (Real.arccos s) p) ∂normal.prod normal) ≤
    (∫ p, score f a b (rotated (Real.arccos r) p) ∂normal.prod normal) := by
  rw [score_rotated_expectation,score_rotated_expectation]
  exact add_le_add_right (mul_le_mul_of_nonpos_right (pair_order_closed a b hr hs h) mix) _
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end DegreeSevenPolar
end
end

-- SevenPairReplace
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Submodular (f : (ι → Bool) → ℝ) :=
  ∀ (i j : ι), i ≠ j → ∀ y : ι → Bool,
    let h := fun a b => f (Function.update (Function.update y i a) j b)
    h true true - h true false - h false true + h false false ≤ 0
def thresholdCost (f : (ι → Bool) → ℝ) (T x : ι → ℝ) :=
  f (fun i => decide (x i ≤ T i))
omit [DecidableEq ι] in
theorem threshold_meas (f : (ι → Bool) → ℝ) (T : ι → ℝ) :
    Measurable (thresholdCost f T) := by
  apply (measurable_of_finite f).comp
  apply measurable_pi_lambda
  intro i
  have eq : (fun x : ι → ℝ => decide (x i ≤ T i)) =
      fun x => if x i ≤ T i then true else false := by
    funext x
    by_cases h : x i ≤ T i <;> simp [h]
  rw [eq]
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const
theorem threshold_bound (f : (ι → Bool) → ℝ) (T x : ι → ℝ) :
    ‖thresholdCost f T x‖ ≤ ∑ y, ‖f y‖ :=
  Finset.single_le_sum (f := fun y => ‖f y‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (fun i => decide (x i ≤ T i)))
omit [Fintype ι] in
theorem kick_cost (f : (ι → Bool) → ℝ) (T z : ι → ℝ) {c : ℝ} (hc : 0 < c)
    {i j : ι} (ne : i ≠ j) (p : ℝ × ℝ) :
    thresholdCost f T (c • (z + kick i j p)) =
      score (fun a b => f (Function.update (Function.update
        (fun k => decide (c*z k ≤ T k)) i a) j b)) (T i / c - z i) (T j / c - z j) p := by
  unfold thresholdCost score
  apply congrArg f
  funext k
  by_cases ki : k = i
  · subst k
    rw [Function.update_of_ne ne,Function.update_self]
    apply decide_eq_decide.mpr
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,kick,Pi.single_eq_same,
      Pi.single_eq_of_ne ne,add_zero,le_sub_iff_add_le',le_div_iff₀' hc]
  by_cases kj : k = j
  · subst k
    rw [Function.update_self]
    apply decide_eq_decide.mpr
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,kick,Pi.single_eq_same,
      Pi.single_eq_of_ne ne.symm,zero_add,le_sub_iff_add_le',le_div_iff₀' hc]
  rw [Function.update_of_ne kj,Function.update_of_ne ki]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,kick,Pi.single_eq_of_ne ki,
    Pi.single_eq_of_ne kj,add_zero]
theorem pair_replace (f : (ι → Bool) → ℝ) (h : Submodular f)
    (T z : ι → ℝ) {c : ℝ} (hc : 0 < c) {i j : ι} (ne : i ≠ j)
    {r s : ℝ} (hr : -1 ≤ r) (hs : s ≤ 1) (ord : r ≤ s) :
    (∫ x, thresholdCost f T (c • (z+x)) ∂pairMeasure i j s) ≤
      ∫ x, thresholdCost f T (c • (z+x)) ∂pairMeasure i j r := by
  have ht : Measurable (fun x => thresholdCost f T (c • (z+x))) :=
    (threshold_meas f T).comp (by fun_prop)
  have mk (t : ℝ) : Measurable (fun p => kick i j (rotated (Real.arccos t) p)) :=
    (kick_meas i j).comp (meas_rotated _)
  unfold pairMeasure
  rw [integral_map (mk s).aemeasurable ht.aestronglyMeasurable,
    integral_map (mk r).aemeasurable ht.aestronglyMeasurable]
  simp_rw [kick_cost f T z hc ne]
  exact threshold_score_order _ (h i j ne (fun k => decide (c*z k ≤ T k))) _ _ hr hs ord
open Filter Topology in
omit [DecidableEq ι] in
theorem threshold_continuous (f : (ι → Bool) → ℝ) (T : ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, x i ≠ T i) : ContinuousAt (thresholdCost f T) x := by
  have localBits : ∀ᶠ y in 𝓝 x, ∀ i, decide (x i ≤ T i) = decide (y i ≤ T i) := by
    rw [eventually_all]
    intro i
    have m : ContinuousAt (fun y : ι → ℝ => y i) x := (continuous_apply i).continuousAt
    have n : ContinuousAt (fun _ : ι → ℝ => T i) x := continuousAt_const
    rcases lt_or_gt_of_ne (hx i) with lo | hi
    · filter_upwards [m.eventually_lt n lo] with y hy
      simp [lo.le,hy.le]
    · filter_upwards [n.eventually_lt m hi] with y hy
      simp [not_le.mpr hi,not_le.mpr hy]
  apply (continuousAt_const (y := thresholdCost f T x)).congr
  filter_upwards [localBits] with y hy
  exact congrArg f (funext hy)
omit [DecidableEq ι] in
theorem threshold_ae_continuous (f : (ι → Bool) → ℝ) (T : ι → ℝ)
    {μ : Measure (ι → ℝ)} (hm : ∀ i, μ.map (fun x => x i) = normal) :
    ∀ᵐ x ∂μ, ContinuousAt (thresholdCost f T) x := by
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have good : ∀ᵐ x ∂μ, ∀ i, x i ≠ T i := by
    rw [ae_all_iff]
    intro i
    have m := congrArg (fun ν : Measure ℝ => ν {T i}) (hm i)
    simp only [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      measure_singleton] at m
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact m
  exact good.mono (fun x h => threshold_continuous f T h)
end DegreeSevenComparison
end
end

-- SevenPairSum
section
open MeasureTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] {V : Type} [Fintype V]
variable [DecidableEq ι]
def bundle (r : ι → ι → ℝ) : List (ι × ι) → Measure (ι → ℝ)
  | [] => Measure.dirac 0
  | e :: l => pairMeasure e.1 e.2 (r e.1 e.2) ∗ bundle r l
instance bundle_prob (r : ι → ι → ℝ) (l : List (ι × ι)) :
    IsProbabilityMeasure (bundle r l) := by
  induction l with
  | nil => rw [bundle]; infer_instance
  | cons e l ih => rw [bundle]; infer_instance
def pairVar (L : StrongDual ℝ (ι → ℝ)) (r : ι → ι → ℝ) (e : ι × ι) :=
  wt L e.1 ^ 2 + wt L e.2 ^ 2 + 2 * wt L e.1 * wt L e.2 * r e.1 e.2
lemma bundle_fourier {r : ι → ι → ℝ} (hr : ∀ i j, -1 ≤ r i j ∧ r i j ≤ 1)
    (l : List (ι × ι)) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (bundle r l) L = phase (l.map (pairVar L r)).sum := by
  induction l with
  | nil => simp [bundle,charFunDual_apply,phase]
  | cons e l ih =>
    rw [bundle,charFunDual_conv,ih,pair_fourier _ _ _ (hr _ _).1 (hr _ _).2,
      List.map_cons,List.sum_cons,← phase_add]
    rfl
def UnitRows (a : ι → V → ℝ) := ∀ i, ∑ k, (a i k)^2 = 1
omit [DecidableEq ι] [Fintype ι] in
lemma gram_diag {a : ι → V → ℝ} (ha : UnitRows a) (i : ι) : gram a i i = 1 := by
  simpa only [gram, ← sq] using ha i
omit [DecidableEq ι] [Fintype ι] in
lemma gram_bounds {a : ι → V → ℝ} (ha : UnitRows a) (i j : ι) :
    -1 ≤ gram a i j ∧ gram a i j ≤ 1 := by
  have h (s : ℝ) : 0 ≤ ∑ k, ((a i k)^2 + 2*s*(a i k*a j k) + s^2*(a j k)^2) := by
    apply sum_nonneg
    intro k _
    nlinarith only [sq_nonneg (a i k + s * a j k)]
  simp only [sum_add_distrib,← mul_sum,ha i,ha j] at h
  unfold gram
  constructor <;> linarith only [h 1,h (-1)]
def padding (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (ι → ℝ) :=
  bundle (fun _ _ => 0) univ.toList
instance padding_prob : IsProbabilityMeasure (padding ι) := by unfold padding; infer_instance
theorem factor {a : ι → V → ℝ} (ha : UnitRows a) :
    bundle (gram a) univ.toList = rows a (Real.sqrt 2) ∗ padding ι := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [bundle_fourier (gram_bounds ha),charFunDual_conv,rows_fourier,padding,
    bundle_fourier (fun _ _ => ⟨by norm_num,by norm_num⟩),← phase_add,
    Real.sq_sqrt (by norm_num)]
  apply congrArg phase
  rw [sum_map_toList,sum_map_toList,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [pairVar,mul_zero,add_zero,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma threshold_test (f : (ι → Bool) → ℝ) (T : ι → ℝ) : Test (thresholdCost f T) :=
  ⟨threshold_meas f T,_,threshold_bound f T⟩
variable {W : Type} [Fintype W]
theorem ordered_bundle {a : ι → V → ℝ} {b : ι → W → ℝ}
    (ha : UnitRows a) (hb : UnitRows b) (ord : ∀ i j, gram b i j ≤ gram a i j)
    {f : (ι → Bool) → ℝ} (h : Submodular f) (T : ι → ℝ) (l : List (ι × ι)) :
    Below (thresholdCost f T) (bundle (gram a) l) (bundle (gram b) l) := by
  induction l with
  | nil => exact fun _ _ _ => le_rfl
  | cons e l ih =>
    rw [bundle,bundle]
    apply (ih.left (threshold_test f T) _).trans
    apply Below.right _ (threshold_test f T)
    by_cases he : e.1 = e.2
    · rw [he,gram_diag ha,gram_diag hb]
      exact fun _ _ _ => le_rfl
    · exact fun _ hc z => pair_replace f h T z hc he (gram_bounds hb _ _).1
        (gram_bounds ha _ _).2 (ord _ _)
end DegreeSevenComparison
end
end

-- SevenNoiseLimit
section
open MeasureTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] {V : Type} [Fintype V]
variable [DecidableEq ι]
def radius (n : ℕ) : ℝ := Real.sqrt (2*n)
lemma radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n := by unfold radius; positivity
lemma radius_lim : Tendsto (fun n => (radius n)⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))).inv_tendsto_atTop
theorem repeated_array (a : ι → V → ℝ) (n : ℕ) :
    repeated (rows a (Real.sqrt 2)) n = rows a (radius n) := by
  induction n with
  | zero =>
    apply Measure.ext_of_charFunDual
    funext L
    rw [rows_fourier]
    simp [repeated,phase,radius,charFunDual_apply]
  | succ n ih =>
    rw [repeated,ih]
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_conv,rows_fourier,rows_fourier,rows_fourier,← phase_add]
    apply congrArg phase
    unfold radius
    rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Nat.cast_succ]
    ring
omit [DecidableEq ι] in
lemma almost_continuous {a : ι → V → ℝ} (ha : UnitRows a)
    (f : (ι → Bool) → ℝ) (T : ι → ℝ) :
    ∀ᵐ x ∂law V, ContinuousAt (thresholdCost f T) (rowMap a x) := by
  refine ae_of_ae_map (meas_row a).aemeasurable (threshold_ae_continuous f T ?_)
  intro i
  rw [Measure.map_map (measurable_pi_apply i) (meas_row a)]
  exact normal_label (ha i)
omit [DecidableEq ι] in
lemma scaled_int {F : (ι → ℝ) → ℝ} (hF : Test F)
    (a : ι → V → ℝ) (ω : Measure (ι → ℝ)) [IsProbabilityMeasure ω]
    {n : ℕ} (hn : 0 < n) :
    (∫ x, F ((radius n)⁻¹ • x) ∂(rows a (radius n) ∗ ω)) =
      ∫ p, F (rowMap a p.1 + (radius n)⁻¹ • p.2) ∂(law V).prod ω := by
  have h₁ := hF.int (rows a (radius n) ∗ ω) (g := fun x => (radius n)⁻¹ • x) (by fun_prop)
  have h₂ := hF.int ((rows a (radius n)).prod ω)
    (g := fun x => (radius n)⁻¹ • (x.1+x.2)) (by fun_prop)
  have h₃ := hF.int ((law V).prod ω)
    (g := fun p => rowMap a p.1 + (radius n)⁻¹ • p.2)
    (((meas_row a).comp measurable_fst).add (measurable_snd.const_smul (radius n)⁻¹))
  rw [integral_conv h₁,rows,integral_map (meas_scaled a (radius n)).aemeasurable
    h₂.integral_prod_left.aestronglyMeasurable,integral_prod _ h₃]
  simp only [smul_add,inv_smul_smul₀ (radius_pos hn).ne']
omit [DecidableEq ι] in
theorem unpad {F : (ι → ℝ) → ℝ} (hF : Test F)
    (a : ι → V → ℝ) (ω : Measure (ι → ℝ)) [IsProbabilityMeasure ω]
    (hc : ∀ᵐ x ∂law V, ContinuousAt F (rowMap a x)) :
    Tendsto (fun n => ∫ x, F ((radius n)⁻¹ • x) ∂(rows a (radius n) ∗ ω))
      atTop (𝓝 (∫ x, F (rowMap a x) ∂law V)) := by
  let g := fun (n : ℕ) (p : (V → ℝ) × (ι → ℝ)) => rowMap a p.1 + (radius n)⁻¹ • p.2
  have mg (n : ℕ) : Measurable (g n) :=
    ((meas_row a).comp measurable_fst).add (measurable_snd.const_smul (radius n)⁻¹)
  have lim : ∀ᵐ p ∂(law V).prod ω, Tendsto (fun n => F (g n p)) atTop
      (𝓝 (F (rowMap a p.1))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with p hp
    apply hp.tendsto.comp
    simpa [g] using (tendsto_const_nhds (x := rowMap a p.1)).add
      (radius_lim.smul (tendsto_const_nhds (x := p.2)))
  obtain ⟨B,b⟩ := hF.bound
  have D := tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hF.meas.comp (mg n)).aestronglyMeasurable) (integrable_const B)
    (fun _ => ae_of_all _ (fun _ => b _)) lim
  rw [integral_prod _ (hF.int ((law V).prod ω) (g := fun x => rowMap a x.1)
    ((meas_row a).comp measurable_fst))] at D
  simp only [integral_const,probReal_univ,one_smul] at D
  exact D.congr' ((eventually_gt_atTop 0).mono fun _ hn => (scaled_int hF a ω hn).symm)
end DegreeSevenComparison
end
end

-- SevenComparison
section
open MeasureTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] {V : Type} [Fintype V]
variable [DecidableEq ι] {W : Type} [Fintype W]
theorem compare_threshold {a : ι → V → ℝ} {b : ι → W → ℝ}
    (ha : UnitRows a) (hb : UnitRows b) (ord : ∀ i j, gram b i j ≤ gram a i j)
    {f : (ι → Bool) → ℝ} (h : Submodular f) (T : ι → ℝ) :
    (∫ x, thresholdCost f T (rowMap a x) ∂law V) ≤
      ∫ x, thresholdCost f T (rowMap b x) ∂law W := by
  have t := threshold_test f T
  have step := ordered_bundle ha hb ord h T univ.toList
  rw [factor ha,factor hb] at step
  refine le_of_tendsto_of_tendsto
    (unpad t a (padding ι) (almost_continuous ha f T))
    (unpad t b (padding ι) (almost_continuous hb f T)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := reuse step t n _ (inv_pos.mpr (radius_pos hn)) 0
  simpa only [repeated_array,zero_add] using p
theorem gaussian_comparison {a : ι → V → ℝ} {b : ι → W → ℝ}
    (ha : ∀ i, ∑ k, (a i k)^2 = 1) (hb : ∀ i, ∑ k, (b i k)^2 = 1)
    (ord : ∀ i j, ∑ k, b i k * b j k ≤ ∑ k, a i k * a j k)
    {F : (ι → ℝ) → ℝ} (rep : ∃ f T, Submodular f ∧ F = thresholdCost f T) :
    (∫ x, F (fun i => label (a i) x) ∂law V) ≤
      ∫ x, F (fun i => label (b i) x) ∂law W := by
  obtain ⟨f,T,h,rfl⟩ := rep
  exact compare_threshold (a := a) (b := b) ha hb ord h T
end DegreeSevenComparison
end
end

-- SevenStarSub
section
open Finset DegreeSevenDeletion DegreeSevenComparison
noncomputable section
namespace DegreeSevenModified
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def neighborBits (y : Option ι → Bool) : ℤ := ∑ i, if y (some i) then 1 else 0
def starBoolean (r : Rule) (y : Option ι → Bool) : ℝ :=
  (upper r (Fintype.card ι) (neighborBits y) (y none) (y none) : ℝ)
theorem neighborBits_none (y : Option ι → Bool) (a : Bool) :
    neighborBits (Function.update y none a) = neighborBits y := by
  classical
  simp [neighborBits]
theorem neighborBits_some (y : Option ι → Bool) (i : ι) (a : Bool) :
    neighborBits (Function.update y (some i) a) =
      (neighborBits y - (if y (some i) then 1 else 0)) + (if a then 1 else 0) := by
  unfold neighborBits
  have eq : (∑ j ∈ univ.erase i, if Function.update y (some i) a (some j) then (1:ℤ) else 0)
      = ∑ j ∈ univ.erase i, if y (some j) then (1:ℤ) else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show some j ≠ some i by simpa using (mem_erase.mp hj).1)]
  rw [← sum_erase_add _ _ (mem_univ i),eq,Function.update_self,
    ← sum_erase_add _ (fun j => if y (some j) then (1:ℤ) else 0) (mem_univ i)]
  omega
theorem star_submodular (r : Rule) : Submodular (starBoolean (ι := ι) r) := by
  intro i j ne y
  dsimp only
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j =>
      have h := (upper_mixed_center r (Fintype.card ι)
        (neighborBits y - (if y (some j) then 1 else 0))).2
      simp only [starBoolean,neighborBits_some,neighborBits_none,Function.update_self,
        Function.update_of_ne (show some j ≠ (none:Option ι) by simp),
        Function.update_of_ne (show (none:Option ι) ≠ some j by simp),Bool.false_eq_true,
        if_true,if_false,add_zero]
      rw [sub_right_comm]
      exact_mod_cast h
  | some i =>
    cases j with
    | none =>
      have h := (upper_mixed_center r (Fintype.card ι)
        (neighborBits y - (if y (some i) then 1 else 0))).2
      simp only [starBoolean,neighborBits_some,neighborBits_none,Function.update_self,
        Bool.false_eq_true,if_true,if_false,add_zero]
      exact_mod_cast h
    | some j =>
      have en : some j ≠ some i := ne.symm
      let s := neighborBits y - (if y (some i) then 1 else 0) - (if y (some j) then 1 else 0)
      have h := (upper_mixed_neighbors r (Fintype.card ι) s (y none) (y none)).2
      have eq (a b : Bool) : neighborBits (Function.update (Function.update y (some i) a) (some j) b) =
          s + (if a then 1 else 0) + (if b then 1 else 0) := by
        rw [neighborBits_some,neighborBits_some,Function.update_of_ne en]
        unfold s
        omega
      simp only [starBoolean,eq,Function.update_of_ne (show (none:Option ι) ≠ some j by simp),
        Function.update_of_ne (show (none:Option ι) ≠ some i by simp),
        Bool.false_eq_true,if_true,if_false,add_zero,show s + 1 + 1 = s + 2 by omega]
      exact_mod_cast h
def gate (p : ℚ) (b : Bool) : Bool := if 0 < p then if 1 ≤ p then true else b else false
theorem gate_cases (p : ℚ) : gate p true = gate p false ∨ gate p = id := by
  by_cases h : 0 < p
  · by_cases k : 1 ≤ p
    · exact Or.inl (by simp [gate,h,k])
    · exact Or.inr (by funext b; simp [gate,h,k])
  · exact Or.inl (by simp [gate,h])
def gated (p : ι → ℚ) (y : ι → Bool) (i : ι) := gate (p i) (y i)
omit [Fintype ι] in
theorem gate_update (p : ι → ℚ) (y : ι → Bool) (i : ι) (a : Bool) :
    gated p (Function.update y i a) = Function.update (gated p y) i (gate (p i) a) := by
  funext j
  by_cases e : j = i <;> simp [gated,e]
omit [Fintype ι] in
theorem gated_submodular {f : (ι → Bool) → ℝ} (h : Submodular f) (p : ι → ℚ) :
    Submodular (fun y => f (gated p y)) := by
  intro i j ne y
  dsimp only
  simp only [gate_update]
  rcases gate_cases (p i) with hi | hi
  · rw [hi]
    linarith
  rcases gate_cases (p j) with hj | hj
  · rw [hj]
    linarith
  rw [hi,hj]
  exact h i j ne (gated p y)
end DegreeSevenModified
end
end

-- SevenStarSubObjective
section
open Finset DegreeSevenDeletion DegreeSevenComparison DegreeSevenPolar
noncomputable section
namespace DegreeSevenModified
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem gate_chosen (p : ℚ) (x : ℝ) [Decidable (chosen p x)] :
    gate p (decide (x ≤ cut p)) = decide (chosen p x) := by
  by_cases h : 0 < p <;> by_cases k : 1 ≤ p <;>
    by_cases l : x ≤ cut p <;> simp [gate,chosen,h,k,l]
def centerQuantile (r : Rule) (p q : ℚ) :=
  match r with
  | .special => p
  | .unchanged => q
  | .ordinary _ => q
def starQuantiles (r : Rule) (p q : ℚ) (t : ι → ℚ) : Option ι → ℚ
  | none => centerQuantile r p q
  | some i => t i
omit [DecidableEq ι] in
theorem starObjective_eq (r : Rule) (p q : ℚ) (t : ι → ℚ) :
    starObjective r p q t = thresholdCost
      (fun y => starBoolean r (gated (starQuantiles r p q t) y))
      (fun i => cut (starQuantiles r p q t i)) := by
  classical
  funext X
  let u := starQuantiles r p q t
  let y := gated u (fun i => decide (X i ≤ cut (u i)))
  have eq (i : Option ι) : y i = decide (chosen (u i) (X i)) := gate_chosen _ _
  have c : neighborBits y = ((starBits t X).card:ℤ) := by
    unfold neighborBits
    simp only [eq,u,starQuantiles,decide_eq_true_eq,starBits]
    exact sum_boole _ _
  change _ = (upper r (Fintype.card ι) (neighborBits y) (y none) (y none) : ℝ)
  rw [c,eq]
  cases r <;> rfl
theorem starObjective_repr (r : Rule) (p q : ℚ) (t : ι → ℚ) :
    ∃ (f : (Option ι → Bool) → ℝ) (T : Option ι → ℝ),
      Submodular f ∧ starObjective r p q t = thresholdCost f T := by
  exact ⟨_,_,gated_submodular (star_submodular r) (starQuantiles r p q t),
    starObjective_eq r p q t⟩
open DegreeSevenWalk in
theorem coreObjective_repr {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Y W K : Finset V) (p : ℚ) (x : V) :
    ∃ (f : (Option ↥(neighbors G K x) → Bool) → ℝ) (T : Option ↥(neighbors G K x) → ℝ),
      Submodular f ∧ coreObjective G A Y W K p x = thresholdCost f T := by
  unfold coreObjective
  exact starObjective_repr _ _ _ _
end DegreeSevenModified
end
end

-- SevenModelReduction
section
open DegreeSevenPolar DegreeSevenIntervals DegreeSevenWalk DegreeSevenDeletion
open Finset MeasureTheory Filter DegreeSevenCertificate DegreeSevenComparison
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A Y W K : Finset V} {L : ℕ} {x : V} {p θ : ℚ} {u v : Witness}
theorem coreMean_le_model (reg : G.IsRegularOfDegree 7) (A W : Finset V)
    (core : IsTwoCore G Y K) (hx : x ∈ K) (pos : 0 < L) (ok : Coupled L) (p : ℚ) :
    coreMean G A Y W K L p x ≤ modelMean G A Y W K p x + 1/2000000 := by
  refine (coreMean_le_ideal G reg A W core hx pos ok p).trans (add_le_add ?_ le_rfl)
  exact gaussian_comparison (a := idealArray G K L x) (b := modelArray G K x)
    (idealArray_unit G core hx pos) (modelArray_unit G core hx)
    (idealArray_dot G core hx pos) (coreObjective_repr G A Y W K p x)
def ModelInterpolation : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V), Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
    (∀ v ∈ Y, 4 ≤ into G v A + into G v W) →
    ∀ x ∈ K, ∀ p u v θ, Bracket p u v θ →
      modelMean G A Y W K p x ≤
        (1-(θ:ℝ))*modelMean G A Y W K u.quantile x +
        (θ:ℝ)*modelMean G A Y W K v.quantile x + 268/1000000
def NodeEstimate (A Y W K : Finset V) (u : Witness) (s : V × V → ℚ) : Prop :=
  ∃ D : V → V → ℝ, PairEstimate G K D s ∧
    ∀ x ∈ K, modelMean G A Y W K u.quantile x ≤
      ∑ y ∈ DegreeSevenWalk.neighbors G K x, D x y
def ModelNodes [DegreeSevenCertificate.Prices] : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V), Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
    (∀ v ∈ Y, 4 ≤ into G v A + into G v W) →
    ∀ u ∈ grid, ∀ s : V × V → ℚ,
      (∀ e ∈ starEdges G K, Cell u (starKinds (vertexKind G A Y W K) e) (s e)) →
      NodeEstimate G A Y W K u s
theorem directed_of_model [DegreeSevenCertificate.Prices] (curve : ModelInterpolation) (table : ModelNodes)
    (reg : G.IsRegularOfDegree 7) (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    (core : IsTwoCore G Y K) (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (pos : 0 < L) (ok : Coupled L) (p : ℚ) :
    DirectedChord G A Y W K L p := by
  intro u v θ b su sv hu hv
  have node := table V G reg A Y W K sub opp core charge
  obtain ⟨D,d,ld⟩ := node u b.lower su hu
  obtain ⟨E,e,le⟩ := node v b.upper sv hv
  refine ⟨D,E,?_,d,e⟩
  intro x hx
  have H := curve V G reg A Y W K sub opp core charge x hx p u v θ b
  refine (coreMean_le_model G reg A W core hx pos ok p).trans ?_
  refine add_le_add (H.trans (add_le_add (add_le_add ?_ ?_) le_rfl)) le_rfl
  · exact mul_le_mul_of_nonneg_left (ld x hx) (sub_nonneg.mpr (by exact_mod_cast b.cap))
  · exact mul_le_mul_of_nonneg_left (le x hx) (by exact_mod_cast b.nonneg)
theorem central_of_model [DegreeSevenCertificate.Prices] (curve : ModelInterpolation) (table : ModelNodes) :
    ∀ᶠ L : ℕ in atTop, Central L := by
  filter_upwards [eventually_gt_atTop 0,eventually_coupled] with L pos ok
  intro V _ _ G _ reg A Y W K t small sub opp core charge f hf err j _ lo hi
  exact directed_chord_mean G reg sub core charge pos hf err small lo hi
    (directed_of_model G curve table reg sub opp core charge pos ok _)
end DegreeSevenModified
end
end

-- SevenMixtureTable
section
open Finset MeasureTheory ProbabilityTheory DegreeSevenIntervals DegreeSevenDeletion
open DegreeSevenPolar DegreeSevenWalk DegreeSevenResidual DegreeSevenCertificate
noncomputable section
namespace DegreeSevenModified
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A Y W K : Finset V} {x : V} {w : Witness} {v : Kind → ℝ} {U : Kind → ℝ → ℝ}
omit [Fintype V] in
theorem graph_node_eq (hx : x ∈ K) (pos : 4 ≤ into G x A + into G x W)
    (listed : vertexKind G A Y W K x ∈ kinds) (w : Witness) :
    let i := vertexKind G A Y W K x
    nodeK i = ruleK (vertexRule G A Y W K x) ∧
    cut (nodeCenter i w) = centerCut G A Y W K w.quantile x ∧
    cut (nodeLevel i w) = cut (level G A Y W K w.quantile x) := by
  dsimp only
  rw [nodeCenter_eq _ listed,nodeLevel_eq _ listed]
  unfold nodeK centerCut level vertexRule
  rw [if_pos hx,← vertexKind_label G A Y W K x pos,vertexKind_degree]
  exact ⟨rfl,rfl,rfl⟩
end DegreeSevenModified
end
end

-- SevenRegression
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
def rho (a : ι → V → ℝ) (i j : ι) := Real.sqrt (1-(gram a i j)^2)
def proj (a : ι → V → ℝ) (i j : ι) (k : V) :=
  if j = i then a i k else (a j k - gram a i j * a i k)/rho a i j
def condT (a : ι → V → ℝ) (i : ι) (T : ι → ℝ) (j : ι) :=
  if j = i then 0 else (T j - gram a i j * T i)/rho a i j
def Regular (a : ι → V → ℝ) : Prop := ∀ i j, i ≠ j → |gram a i j| < 1
end DegreeSevenComparison
end
end

-- SevenSplitLaw
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
def common (a : ι → V → ℝ) (i j : ι) (k : V) := gram a i j * a i k
def orth (a : ι → V → ℝ) (i j : ι) (k : V) := a j k - common a i j k
omit [Fintype ι] [DecidableEq ι] in
lemma common_gram {a : ι → V → ℝ} (h : UnitRows a) (i j k : ι) :
    gram (common a i) j k + gram (orth a i) j k = gram a j k := by
  have u : ∑ l, a i l * a i l = 1 := gram_diag h i
  have e : ∑ l, a j l * a i l = gram a i j := sum_congr rfl (fun _ _ => mul_comm ..)
  have f : ∑ l, a i l * a k l = gram a i k := rfl
  change (∑ l, common a i j l * common a i k l) + (∑ l, orth a i j l * orth a i k l) = _
  rw [← sum_add_distrib]
  calc
    _ = ∑ l, (a j l*a k l - gram a i k * (a j l * a i l) -
        gram a i j * (a i l * a k l) + 2*gram a i k*gram a i j*(a i l * a i l)) := by
      refine sum_congr rfl fun l _ => ?_
      unfold orth common
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,u,e,f]
      change gram a j k - _ - _ + _ = _
      ring
lemma split_law {a : ι → V → ℝ} (h : UnitRows a) (i : ι) :
    rows a 1 = rows (common a i) 1 ∗ rows (orth a i) 1 := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_conv,rows_fourier,rows_fourier,rows_fourier,← phase_add]
  apply congrArg phase
  simp only [one_pow,one_mul,← sum_add_distrib,← mul_add,common_gram h]
def scalarMap (a : ι → V → ℝ) (i : ι) (z : ℝ) (j : ι) := gram a i j * z
omit [Fintype ι] [DecidableEq ι] in
lemma scalar_meas (a : ι → V → ℝ) (i : ι) : Measurable (scalarMap a i) :=
  measurable_pi_lambda _ (fun _ => measurable_const.mul measurable_id)
omit [Fintype ι] [DecidableEq ι] in
lemma common_law {a : ι → V → ℝ} (h : UnitRows a) (i : ι) :
    rows (common a i) 1 = normal.map (scalarMap a i) := by
  rw [← normal_label (h i),Measure.map_map (scalar_meas a i) (meas_label _)]
  unfold rows
  congr 1
  funext x
  rw [one_smul]
  ext j
  simp only [rowMap,Function.comp_apply,scalarMap,common,label,mul_sum,mul_assoc]
def slice (a : ι → V → ℝ) (i : ι) (z : ℝ) (x : V → ℝ) :=
  scalarMap a i z + rowMap (orth a i) x
lemma slice_int {a : ι → V → ℝ} (h : UnitRows a) (i : ι) {F : (ι → ℝ) → ℝ}
    (t : Test F) :
    (∫ x, F (rowMap a x) ∂law V) = ∫ z, ∫ x, F (slice a i z x) ∂law V ∂normal := by
  have one (b : ι → V → ℝ) : rows b 1 = (law V).map (rowMap b) := by simp [rows]
  rw [← integral_map (meas_row a).aemeasurable t.meas.aestronglyMeasurable,← one,
    split_law h i,common_law h i,one]
  let μ := normal.map (scalarMap a i)
  let ν := (law V).map (rowMap (orth a i))
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (scalar_meas a i).aemeasurable
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (meas_row _).aemeasurable
  have m : Integrable F (μ ∗ ν) := t.int _ (g := id) measurable_id
  have n := t.int (μ.prod ν) (g:=fun p => p.1+p.2) (by fun_prop)
  rw [integral_conv m,integral_map (scalar_meas a i).aemeasurable
    n.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  exact integral_map (meas_row (orth a i)).aemeasurable
    (f := fun y => F (scalarMap a i z + y))
    (t.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
end DegreeSevenComparison
end
end

-- SevenMixtureRegression
section
open Finset
noncomputable section
namespace DegreeSevenComparison
variable {ι V : Type} [Fintype V] [DecidableEq ι] {a : ι → V → ℝ} {i j k : ι}
omit [DecidableEq ι] in
theorem gram_symm (a : ι → V → ℝ) (i j : ι) : gram a i j = gram a j i :=
  sum_congr rfl (fun _ _ => mul_comm _ _)
omit [DecidableEq ι] in
theorem rho_symm (a : ι → V → ℝ) (i j : ι) : rho a i j = rho a j i := by
  rw [rho,gram_symm]
  rfl
omit [DecidableEq ι] in
theorem rho_sq (ha : UnitRows a) (i j : ι) : rho a i j ^ 2 = 1 - gram a i j ^ 2 := by
  have h := gram_bounds ha i j
  exact Real.sq_sqrt (by nlinarith [h.1,h.2])
omit [DecidableEq ι] in
theorem rho_pos (reg : Regular a) (h : i ≠ j) : 0 < rho a i j := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (reg i j h)
  exact Real.sqrt_pos.mpr (by nlinarith)
theorem condT_continuous (a : ι → V → ℝ) (i : ι) : Continuous (condT a i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [condT,if_pos h]
    exact continuous_const
  · simp only [condT,if_neg h]
    fun_prop
omit [DecidableEq ι] in
theorem raw_proj_inner (ha : UnitRows a) (i j k : ι) :
    (∑ z, (a j z - gram a i j * a i z) * (a k z - gram a i k * a i z)) =
      gram a j k - gram a i j * gram a i k := by
  have eq (z : V) :
      (a j z - gram a i j * a i z) * (a k z - gram a i k * a i z) =
        a j z * a k z - gram a i k * (a i z * a j z) -
          gram a i j * (a i z * a k z) + gram a i j * gram a i k * a i z ^ 2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,ha i]
  unfold gram
  ring
theorem proj_gram (ha : UnitRows a) (ij : i ≠ j) (ik : i ≠ k) :
    gram (proj a i) j k = (gram a j k - gram a i j * gram a i k) /
      (rho a i j * rho a i k) := by
  change (∑ z, proj a i j z * proj a i k z) = _
  simp only [proj,if_neg ij.symm,if_neg ik.symm,div_mul_div_comm,
    ← sum_div,raw_proj_inner ha]
theorem proj_unit (ha : UnitRows a) (reg : Regular a) (i : ι) : UnitRows (proj a i) := by
  intro j
  by_cases h : i = j
  · subst j
    simpa only [proj,if_true] using ha i
  · have h2 := proj_gram ha h h
    rw [gram_diag ha,← sq,← sq,← rho_sq ha,div_self (pow_ne_zero _ (rho_pos reg h).ne')] at h2
    simpa only [gram,← sq] using h2
theorem proj_perp (ha : UnitRows a) (ij : i ≠ j) : gram (proj a i) i j = 0 := by
  change (∑ z, proj a i i z * proj a i j z) = _
  simp only [proj,if_neg ij.symm,if_true,← mul_div_assoc,← sum_div]
  have eq (z : V) : a i z * (a j z - gram a i j * a i z) =
      a i z * a j z - gram a i j * a i z^2 := by ring
  simp only [eq,sum_sub_distrib,← mul_sum,ha i,mul_one]
  unfold gram
  rw [sub_self,zero_div]
theorem projection_det (ha : UnitRows a) (reg : Regular a)
    (ij : i ≠ j) (ik : i ≠ k) :
    (rho a i j * rho a i k * rho (proj a i) j k)^2 =
      (1 - gram a i j ^ 2) * (1 - gram a i k ^ 2) -
        (gram a j k - gram a i j * gram a i k)^2 := by
  rw [mul_pow,rho_sq (proj_unit ha reg i),proj_gram ha ij ik,div_pow,mul_sub,mul_one,
    mul_div_cancel₀ _ (pow_ne_zero _ (mul_pos (rho_pos reg ij) (rho_pos reg ik)).ne'),
    mul_pow,rho_sq ha,rho_sq ha]
theorem proj_scale_symm (ha : UnitRows a) (reg : Regular a)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    rho a i j * rho a i k * rho (proj a i) j k =
      rho a j i * rho a j k * rho (proj a j) i k := by
  have sq : (rho a i j * rho a i k * rho (proj a i) j k)^2 =
      (rho a j i * rho a j k * rho (proj a j) i k)^2 := by
    rw [projection_det ha reg ij ik,projection_det ha reg ij.symm jk,gram_symm a j i]
    ring
  have hn (u v w : ι) : 0 ≤ rho a u v * rho a u w * rho (proj a u) v w := by
    unfold rho
    positivity
  exact le_antisymm (le_of_sq_le_sq sq.le (hn _ _ _))
    (le_of_sq_le_sq sq.ge (hn _ _ _))
theorem projection_scalar (p q g r s t u v z : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hg : 0 < g) (h2 : p^2 = 1-r^2) :
    ((z-s*u)/q - ((t-r*s)/(p*q))*((v-r*u)/p))/g =
      ((1-r^2)*z-(s-r*t)*u-(t-r*s)*v)/(p*(p*q*g)) := by
  field_simp
  linear_combination (z-s*u) * h2
theorem projection_interchange (ha : UnitRows a) (reg : Regular a)
    (pr : ∀ u, Regular (proj a u)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u v z : ℝ) :
    ((z-gram a i k*u)/rho a i k -
        gram (proj a i) j k * ((v-gram a i j*u)/rho a i j)) / rho (proj a i) j k =
    ((z-gram a j k*v)/rho a j k -
        gram (proj a j) i k * ((u-gram a j i*v)/rho a j i)) / rho (proj a j) i k := by
  rw [proj_gram ha ij ik,proj_gram ha ij.symm jk,
    projection_scalar _ _ _ _ _ _ _ _ _ (rho_pos reg ij) (rho_pos reg ik)
      (rho_pos (pr i) jk) (rho_sq ha i j),
    projection_scalar _ _ _ _ _ _ _ _ _ (rho_pos reg ij.symm) (rho_pos reg jk)
      (rho_pos (pr j) ik) (rho_sq ha j i),
    proj_scale_symm ha reg ij ik jk,rho_symm a i j,gram_symm a i j]
  ring
theorem proj_proj (ha : UnitRows a) (reg : Regular a)
    (pr : ∀ u, Regular (proj a u)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    proj (proj a i) j k = proj (proj a j) i k := by
  funext z
  simpa only [proj,if_neg jk.symm,if_neg ik.symm,if_neg ij,if_neg ij.symm] using
    projection_interchange ha reg pr ij ik jk (a i z) (a j z) (a k z)
theorem condT_condT (ha : UnitRows a) (reg : Regular a)
    (pr : ∀ u, Regular (proj a u)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (T : ι → ℝ) :
    condT (proj a i) j (condT a i T) k = condT (proj a j) i (condT a j T) k := by
  simpa only [condT,if_neg jk.symm,if_neg ik.symm,if_neg ij,if_neg ij.symm] using
    projection_interchange ha reg pr ij ik jk (T i) (T j) (T k)
end DegreeSevenComparison
end
end

-- SevenCoordinate
section
open Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
lemma along_segment (g D : ℝ → ℝ) (hd : ∀ t, HasDerivAt g (D t) t) (a b : ℝ) :
    ∃ x, min a b ≤ x ∧ x ≤ max a b ∧ g b - g a = D x * (b-a) := by
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rcases lt_trichotomy a b with lt|rfl|gt
  · obtain ⟨x,⟨l,u⟩,e⟩ := exists_hasDerivAt_eq_slope g D lt cont.continuousOn (fun t _ => hd t)
    exact ⟨x,(min_le_left ..).trans l.le,u.le.trans (le_max_right ..),
      ((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e).symm⟩
  · exact ⟨a,min_le_left ..,le_max_left ..,by ring⟩
  · obtain ⟨x,⟨l,u⟩,e⟩ := exists_hasDerivAt_eq_slope g D gt cont.continuousOn (fun t _ => hd t)
    refine ⟨x,(min_le_right ..).trans l.le,u.le.trans (le_max_left ..),?_⟩
    linarith only [(eq_div_iff (sub_ne_zero.mpr gt.ne')).mp e]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma coordinate_deriv {F : (ι → ℝ) → ℝ} {D : ι → (ι → ℝ) → ℝ}
    (cont : ∀ i, Continuous (D i))
    (partialD : ∀ (i : ι) (x : ι → ℝ) (t : ℝ),
      HasDerivAt (fun u => F (Function.update x i u)) (D i (Function.update x i t)) t)
    {g : ι → ℝ → ℝ} {d : ι → ℝ} {a : ℝ} (hg : ∀ i, HasDerivAt (g i) (d i) a) :
    HasDerivAt (fun t => F (fun i => g i t)) (∑ i, D i (fun j => g j a) * d i) a := by
  let x (s : Finset ι) (t : ℝ) (j : ι) := if j ∈ s then g j t else g j a
  have claim (s : Finset ι) :
      HasDerivAt (fun t => F (x s t)) (∑ i ∈ s, D i (fun j => g j a) * d i) a := by
    induction s using Finset.induction_on with
    | empty => simpa [x] using hasDerivAt_const a (F (fun i => g i a))
    | @insert i s hi ih =>
      have step (t : ℝ) :=
        along_segment _ _ (partialD i (x s t)) (g i a) (g i t)
      choose u ulo uhi eq using step
      have gl := (hg i).continuousAt.tendsto
      have ul : Tendsto u (𝓝 a) (𝓝 (g i a)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using (tendsto_const_nhds (x:=g i a)).min gl)
          (by simpa using (tendsto_const_nhds (x:=g i a)).max gl) ulo uhi
      let z := fun t => Function.update (x s t) i (u t)
      have zl : Tendsto z (𝓝 a) (𝓝 (fun j => g j a)) := by
        apply tendsto_pi_nhds.mpr
        intro j
        by_cases hj : j = i
        · subst j; simpa [z] using ul
        · simp only [z,Function.update_of_ne hj,x]
          split
          · exact (hg j).continuousAt.tendsto
          · exact tendsto_const_nhds
      have e (t : ℝ) : F (x (insert i s) t) - F (x s t) = D i (z t)*(g i t - g i a) := by
        have h₁ : Function.update (x s t) i (g i t) = x (insert i s) t := by
          ext j
          by_cases h : j = i <;> simp [x,h]
        have h₂ : Function.update (x s t) i (g i a) = x s t := by
          ext j
          by_cases h : j = i <;> simp [x,h,hi]
        simpa only [h₁,h₂] using eq t
      rw [sum_insert hi,hasDerivAt_iff_tendsto_slope]
      have dl := ((cont i).continuousAt.tendsto.comp zl).mono_left (nhdsWithin_le_nhds
        (s := ({a}ᶜ : Set ℝ)))
      refine ((dl.mul (hg i).tendsto_slope).add ih.tendsto_slope).congr' ?_
      filter_upwards with t
      simp only [slope_def_field,Function.comp_apply]
      rw [show F (x (insert i s) a) = F (x s a) by simp [x],
        show F (x (insert i s) t) = D i (z t)*(g i t - g i a) + F (x s t) from
          sub_eq_iff_eq_add.mp (e t)]
      ring
  simpa [x] using claim univ
end DegreeSevenComparison
end
end

-- SevenResponse
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
def mean (a : ι → V → ℝ) (f : (ι → Bool) → ℝ) (T : ι → ℝ) :=
  ∫ x, thresholdCost f T (rowMap a x) ∂law V
def diff (f : (ι → Bool) → ℝ) (i : ι) (y : ι → Bool) :=
  f (Function.update y i true) - f (Function.update y i false)
def response (a : ι → V → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (T : ι → ℝ) :=
  mean (proj a i) (diff f i) (condT a i T)
variable {a : ι → V → ℝ}
lemma mean_cont (ha : UnitRows a) (f : (ι → Bool) → ℝ) : Continuous (mean a f) := by
  rw [continuous_iff_continuousAt]
  intro T
  apply tendsto_of_seq_tendsto
  intro S hS
  have ae : ∀ᵐ x ∂law V, Tendsto (fun n => thresholdCost f (S n) (rowMap a x)) atTop
      (𝓝 (thresholdCost f T (rowMap a x))) := by
    filter_upwards [almost_continuous ha f T] with x hx
    have lim : Tendsto (fun n => rowMap a x + (T - S n)) atTop (𝓝 (rowMap a x)) := by
      simpa using (tendsto_const_nhds (x := rowMap a x)).add
        ((tendsto_const_nhds (x := T)).sub hS)
    apply (hx.tendsto.comp lim).congr'
    filter_upwards with n
    apply congrArg f
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,decide_eq_decide]
    constructor <;> intro h <;> linarith only [h]
  exact tendsto_integral_of_dominated_convergence (fun _ => ∑ y, ‖f y‖)
    (fun n => ((threshold_meas f (S n)).comp (meas_row a)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ => threshold_bound _ _ _) ae
lemma response_cont (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ) (i : ι) :
    Continuous (response a f i) :=
  (mean_cont (proj_unit ha reg i) (diff f i)).comp (condT_continuous a i)
omit [DecidableEq ι] [Fintype ι] in
lemma slice_center (ha : UnitRows a) (i : ι) (z : ℝ) (x : V → ℝ) :
    slice a i z x i = z := by
  simp [slice,scalarMap,rowMap,label,orth,common,gram_diag ha]
omit [Fintype ι] in
lemma slice_other (reg : Regular a) (T : ι → ℝ) (i j : ι) (z : ℝ) (x : V → ℝ)
    (ne : j ≠ i) :
    slice a i z x j ≤ T j ↔
    rowMap (proj a i) x j ≤ condT a i (Function.update T i z) j := by
  simp only [slice,Pi.add_apply,scalarMap,condT,ne,if_false,Function.update_self,
    Function.update_of_ne ne,rowMap,label,proj,orth,common,div_mul_eq_mul_div,← sum_div]
  rw [div_le_div_iff_of_pos_right (rho_pos reg ne.symm)]
  constructor <;> intro h <;> linarith only [h]
omit [Fintype ι] in
lemma slice_diff (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ)
    (T : ι → ℝ) (i : ι) (z : ℝ) (x : V → ℝ) {l u : ℝ} (le : l ≤ u) :
    thresholdCost f (Function.update T i u) (slice a i z x) -
    thresholdCost f (Function.update T i l) (slice a i z x) =
    (Set.Ioc l u).indicator
      (fun w => thresholdCost (diff f i) (condT a i (Function.update T i w))
        (rowMap (proj a i) x)) z := by
  let y := fun j => decide
    (rowMap (proj a i) x j ≤ condT a i (Function.update T i z) j)
  have e (w : ℝ) :
      thresholdCost f (Function.update T i w) (slice a i z x) =
        f (Function.update y i (decide (z ≤ w))) := by
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp only [Function.update_self,slice_center ha]
    · simp only [Function.update_of_ne h,y,decide_eq_decide]
      exact slice_other reg T i j z x h
  rw [e,e]
  by_cases h : z ≤ l
  · rw [Set.indicator_of_notMem (fun g => not_lt_of_ge h g.1)]; simp [h,h.trans le]
  by_cases k : z ≤ u
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioc l u from ⟨lt_of_not_ge h,k⟩)]
    simp only [h,k,decide_false,decide_true]; rfl
  rw [Set.indicator_of_notMem (fun g => k g.2)]
  simp [h,k]
end DegreeSevenComparison
end
end

-- SevenTabNormal
section
open MeasureTheory ProbabilityTheory Set Real DegreeSevenNormal DegreeSevenPolar Filter
open DegreeSevenModified
noncomputable section
namespace DegreeSevenQuadrature
theorem distribution_cdf (x : ℝ) : distribution x = cdf normal x :=
  (cdf_eq_real normal x).symm
theorem distribution_deriv (x : ℝ) : HasDerivAt distribution (phi x) x := by
  rw [show distribution = fun y => cdf normal y from funext distribution_cdf]
  exact DegreeSevenResidual.cdf_deriv x
end DegreeSevenQuadrature
end
end

-- SevenQuantile
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar DegreeSevenNormal Filter
open DegreeSevenQuadrature (phi distribution distribution_cdf distribution_deriv)
open DegreeSevenModified (bivariateFactor)
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
theorem normal_strict : StrictMono (fun x : ℝ => cdf normal x) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(DegreeSevenResidual.cdf_deriv x).deriv]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero
theorem quantile_exists {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ z : ℝ, cdf normal z = p := by
  have cont : Continuous (fun z => cdf normal z) :=
    continuous_iff_continuousAt.mpr (fun z => (DegreeSevenResidual.cdf_deriv z).continuousAt)
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot normal).eventually_lt_const hp).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop normal).eventually_const_lt hp').exists
  exact intermediate_value_univ a b cont (show p ∈ Set.Icc _ _ from ⟨ha.le,hb.le⟩)
def q (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then (quantile_exists h.1 h.2).choose else 0
theorem cdf_q {p : ℝ} (hp : 0 < p) (hp' : p < 1) : cdf normal (q p) = p := by
  rw [q,dif_pos ⟨hp,hp'⟩]
  exact (quantile_exists hp hp').choose_spec
theorem q_cut {p : ℚ} (hp : 0 < p) (hp' : p < 1) : q (p:ℝ) = cut p := by
  apply normal_strict.injective
  exact (cdf_q (by exact_mod_cast hp) (by exact_mod_cast hp')).trans (cut_spec hp hp').symm
theorem q_continuousAt {p : ℝ} (hp : 0 < p) (hp' : p < 1) : ContinuousAt q p := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have m : cdf normal x < p := (normal_strict hx).trans_eq (cdf_q hp hp')
    filter_upwards [lt_mem_nhds hp,gt_mem_nhds hp',lt_mem_nhds m] with y h₀ h₁ hy
    exact normal_strict.lt_iff_lt.mp (hy.trans_eq (cdf_q h₀ h₁).symm)
  · intro x hx
    have m : p < cdf normal x := (cdf_q hp hp').symm.trans_lt (normal_strict hx)
    filter_upwards [lt_mem_nhds hp,gt_mem_nhds hp',gt_mem_nhds m] with y h₀ h₁ hy
    exact normal_strict.lt_iff_lt.mp ((cdf_q h₀ h₁).trans_lt hy)
theorem q_deriv {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt q (1 / phi (q p)) p := by
  rw [one_div]
  apply HasDerivAt.of_local_left_inverse (q_continuousAt hp hp') (distribution_deriv _)
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  filter_upwards [lt_mem_nhds hp,gt_mem_nhds hp'] with y h₀ h₁
  rw [distribution_cdf,cdf_q h₀ h₁]
theorem bivariate_identity {r : ℝ} (hr : -1 < r) (hs : r < 1) (x y : ℝ) :
    phi ((y-r*x)/Real.sqrt (1-r^2))/(Real.sqrt (1-r^2)*phi y) = bivariateFactor r x y := by
  have pos : 0 < 1-r^2 := by nlinarith
  have pr : 0 < 1+r := by linarith
  have pw : Real.sqrt (1-r^2) ≠ 0 := Real.sqrt_ne_zero'.mpr pos
  have c : 0 < 1 / Real.sqrt (2*Real.pi) := by positivity
  have expEq : -(((y-r*x)/Real.sqrt (1-r^2))^2/2) - -(y^2/2) =
      r*x*y/(1+r)-r^2*(x-y)^2/(2*(1-r^2)) := by
    rw [div_pow,Real.sq_sqrt pos.le]
    field_simp
    ring
  unfold phi bivariateFactor
  rw [pdf_bell,pdf_bell,bell,bell,← expEq,Real.exp_sub]
  field_simp
theorem bivariate_symm (r x y : ℝ) : bivariateFactor r x y = bivariateFactor r y x := by
  unfold bivariateFactor
  rw [show (x-y)^2 = (y-x)^2 by ring,show r*x*y = r*y*x by ring]
end DegreeSevenComparison
end
end

-- SevenGradient
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
open DegreeSevenQuadrature (phi)
variable {a : ι → V → ℝ}
lemma mean_increment (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ)
    (T : ι → ℝ) (i : ι) {b c : ℝ} (hbc : b ≤ c) :
    mean a f (Function.update T i c) - mean a f (Function.update T i b) =
      ∫ z in b..c, phi z * response a f i (Function.update T i z) := by
  let g := fun (t z : ℝ) (x : V → ℝ) =>
    thresholdCost f (Function.update T i t) (slice a i z x)
  have it (t : ℝ) : Integrable (fun p => g t p.1 p.2) (normal.prod (law V)) :=
    (threshold_test f _).int _ (g := fun (p : ℝ × (V → ℝ)) => slice a i p.1 p.2)
      (((scalar_meas a i).comp measurable_fst).add ((meas_row _).comp measurable_snd))
  have im (t z : ℝ) : Integrable (g t z) (law V) :=
    (threshold_test f _).int _ (g := fun x => slice a i z x)
      (measurable_const.add (meas_row _))
  unfold mean
  rw [slice_int ha i (threshold_test f _),slice_int ha i (threshold_test f _),
    ← integral_sub (it c).integral_prod_left (it b).integral_prod_left,
    intervalIntegral.integral_of_le hbc]
  change (∫ z, ((∫ x, g c z x ∂law V) - ∫ x, g b z x ∂law V) ∂gaussianReal 0 1) = _
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_sub (im c z) (im b z)]
  simp only [g,slice_diff ha reg f T i z _ hbc,smul_eq_mul]
  by_cases hz : z ∈ Set.Ioc b c
  · simp only [Set.indicator_of_mem hz]; rfl
  · simp [Set.indicator_of_notMem hz]
lemma mean_partial (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ)
    (T : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun u => mean a f (Function.update T i u))
      (phi t * response a f i (Function.update T i t)) t := by
  let g := fun z => phi z * response a f i (Function.update T i z)
  have ct : Continuous g := by
    have cp : Continuous phi := DegreeSevenModified.phi_cont
    exact cp.mul ((response_cont ha reg f i).comp (by fun_prop))
  have step := intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable t t)
    (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
  refine (step.const_add (mean a f (Function.update T i t))).congr_of_eventuallyEq ?_
  filter_upwards with y
  rcases le_total t y with le|le
  · exact sub_eq_iff_eq_add'.mp (mean_increment ha reg f T i le)
  · rw [intervalIntegral.integral_symm]
    have h := mean_increment ha reg f T i le
    unfold g
    linarith only [h]
theorem mean_derivative (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ)
    {T : ι → ℝ → ℝ} {d : ι → ℝ} {x : ℝ} (ht : ∀ i, HasDerivAt (T i) (d i) x) :
    HasDerivAt (fun y => mean a f (fun i => T i y))
      (∑ i, phi (T i x) * response a f i (fun j => T j x) * d i) x := by
  have cp : Continuous phi := DegreeSevenModified.phi_cont
  apply coordinate_deriv (F := mean a f) (D := fun i S => phi (S i) * response a f i S)
    (fun i => (cp.comp (continuous_apply i)).mul (response_cont ha reg f i)) _ ht
  intro i S t
  rw [Function.update_self]
  exact mean_partial ha reg f S i t
end DegreeSevenComparison
end
end

-- SevenMixed
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
def UnitMixed (f : (ι → Bool) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ y, -1 ≤ diff (diff f i) j y ∧ diff (diff f i) j y ≤ 0
def second (a : ι → V → ℝ) (f : (ι → Bool) → ℝ) (T : ι → ℝ) (i j : ι) :=
  response (proj a i) (diff f i) j (condT a i T)
variable {a : ι → V → ℝ} {f : (ι → Bool) → ℝ}
lemma second_bound (hf : UnitMixed f) (a : ι → V → ℝ) (T : ι → ℝ)
    (i j : ι) (ne : i ≠ j) : -1 ≤ second a f T i j ∧ second a f T i j ≤ 0 := by
  let A := proj (proj a i) j
  let U := condT (proj a i) j (condT a i T)
  let H := fun x => thresholdCost (diff (diff f i) j) U (rowMap A x)
  have int : Integrable H (law V) :=
    (threshold_test _ U).int (law V) (meas_row A)
  have l : (∫ _ : V → ℝ, (-1:ℝ) ∂law V) ≤ ∫ x, H x ∂law V :=
    integral_mono (integrable_const _) int (fun _ => (hf i j ne _).1)
  have u : (∫ x, H x ∂law V) ≤ 0 := integral_nonpos (fun _ => (hf i j ne _).2)
  simp only [integral_const,probReal_univ,one_smul] at l
  exact ⟨l,u⟩
omit [Fintype ι] in
lemma diff_comm (f : (ι → Bool) → ℝ) {i j : ι} (ne : i ≠ j) {x y : ι → Bool}
    (h : ∀ k, i ≠ k → j ≠ k → x k = y k) :
    diff (diff f i) j x = diff (diff f j) i y := by
  have e (c d : Bool) : Function.update (Function.update x j d) i c =
      Function.update (Function.update y i c) j d := by
    ext k
    by_cases ik : i = k
    · subst k; simp [ne]
    by_cases jk : j = k
    · subst k; simp [ne.symm]
    simp [Ne.symm ik,Ne.symm jk,h k ik jk]
  unfold diff
  simp only [e]
  ring
omit [Fintype ι] in
theorem second_symm (ha : UnitRows a) (reg : Regular a)
    (pr : ∀ i, Regular (proj a i)) (f : (ι → Bool) → ℝ) (T : ι → ℝ) (i j : ι) :
    second a f T i j = second a f T j i := by
  by_cases ne : i = j
  · rw [ne]
  unfold second response mean
  apply integral_congr_ae
  filter_upwards with x
  apply diff_comm f ne
  intro k ik jk
  apply decide_eq_decide.mpr
  simp only [rowMap,proj_proj ha reg pr ne ik jk,condT_condT ha reg pr ne ik jk]
end DegreeSevenComparison
end
end

-- SevenQuantilePairs
section
open DegreeSevenCertificate Finset
open DegreeSevenModified (StarPair slopeCap curveBound bivariateFactor)
open DegreeSevenQuadrature (phi)
open ProbabilityTheory
noncomputable section
namespace DegreeSevenComparison
theorem joint_direction (v : Witness) (x y a b r m : ℝ)
    (hx : |x| ≤ 85/100) (hy : |y| ≤ 85/100)
    (ha : 0 ≤ a ∧ a ≤ slopeCap v) (hb : 0 ≤ b ∧ b ≤ slopeCap v)
    (hr : 3/10 ≤ r ∧ r < 1) (hm : -1 ≤ m ∧ m ≤ 0) :
    StarPair (slopeCap v)
      (m * bivariateFactor r x y * (a * b - r*a^2*(phi y / phi x)) +
       m * bivariateFactor r y x * (b * a - r*b^2*(phi x / phi y))) := by
  have px : 0 < phi x := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have py : 0 < phi y := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have nonnegative : 0 ≤ bivariateFactor r x y := by
    unfold bivariateFactor
    positivity
  refine ⟨x,y,a,b,r,phi y / phi x,m * bivariateFactor r x y,hx,hy,
    ha.1,ha.2,hb.1,hb.2,hr.1,hr.2,div_pos py px,?_,?_,?_⟩
  · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hm.2 nonnegative)
  · rw [← neg_mul]
    exact mul_le_of_le_one_left nonnegative (by linarith only [hm.1])
  · rw [bivariate_symm r y x,div_eq_mul_inv (b^2),inv_div]
    ring
theorem pair_aggregation {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : Fintype.card ι ≤ 8) (v : Witness) (x s : ι → ℝ) (r m : ι → ι → ℝ)
    (rs : ∀ i j, r i j = r j i) (ms : ∀ i j, m i j = m j i)
    (hx : ∀ i, |x i| ≤ 85/100) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ slopeCap v)
    (hr : ∀ i j, i ≠ j → 3/10 ≤ r i j ∧ r i j < 1)
    (hm : ∀ i j, i ≠ j → -1 ≤ m i j ∧ m i j ≤ 0) :
    -curveBound v ≤ ∑ i, ∑ j, if j = i then 0 else
      m i j * bivariateFactor (r i j) (x i) (x j) *
      (s i * s j - r i j * (s i)^2 * (phi (x j) / phi (x i))) := by
  let T := fun i j => if j = i then (0:ℝ) else
    m i j * bivariateFactor (r i j) (x i) (x j) *
    (s i * s j - r i j * (s i)^2 * (phi (x j) / phi (x i)))
  let C := 2 * (slopeCap v)^2 * (53/50)
  have cp : 0 ≤ C := by unfold C; positivity
  have off (i j : ι) (ne : i ≠ j) : -C ≤ T i j + T j i := by
    unfold T
    rw [if_neg ne.symm,if_neg ne,rs j i,ms j i]
    exact (joint_direction v _ _ _ _ _ _ (hx i) (hx j) (hs i) (hs j)
      (hr i j ne) (hm i j ne)).bound
  have row (i : ι) : -(7*C) ≤ ∑ j, (T i j + T j i) := by
    have card : ((univ.erase i).card : ℝ) ≤ 7 := by
      have c : (univ.erase i).card ≤ 7 := by
        rw [card_erase_of_mem (mem_univ _),card_univ]
        omega
      exact_mod_cast c
    rw [← sum_erase_add _ _ (mem_univ i),show T i i = 0 by simp [T],add_zero,add_zero]
    calc
      _ ≤ ∑ _ ∈ univ.erase i, -C := by
        rw [sum_const,nsmul_eq_mul,mul_neg]
        exact neg_le_neg (mul_le_mul_of_nonneg_right card cp)
      _ ≤ _ := sum_le_sum (fun j hj => off i j (mem_erase.mp hj).1.symm)
  have total : (∑ _i : ι, -(7*C)) ≤ ∑ i, ∑ j, (T i j + T j i) :=
    sum_le_sum (fun i _ => row i)
  simp_rw [sum_add_distrib] at total
  rw [sum_comm (f := fun i j => T j i)] at total
  rw [sum_const,card_univ,nsmul_eq_mul] at total
  have cap : (Fintype.card ι : ℝ) ≤ 8 := by exact_mod_cast n
  have bound := mul_le_mul_of_nonneg_right cap cp
  change -curveBound v ≤ ∑ i, ∑ j, T i j
  unfold curveBound
  unfold C at total bound
  linarith only [total,bound]
end DegreeSevenComparison
end
end

-- SevenCurvature
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
open DegreeSevenCertificate
open DegreeSevenQuadrature (phi)
open DegreeSevenModified (slopeCap curveBound bivariateFactor)
variable {a : ι → V → ℝ}
def rate (s T : ι → ℝ) (i : ι) := (1/phi (T i))*s i
def velocity (a : ι → V → ℝ) (s T : ι → ℝ) (i j : ι) :=
  if j = i then 0 else (rate s T j - gram a i j * rate s T i)/rho a i j
def first (a : ι → V → ℝ) (f : (ι → Bool) → ℝ) (s T : ι → ℝ) :=
  ∑ i, s i * response a f i T
def term (a : ι → V → ℝ) (f : (ι → Bool) → ℝ) (s T : ι → ℝ) (i j : ι) :=
  if j = i then 0 else
    second a f T i j * bivariateFactor (gram a i j) (T i) (T j) *
      (s i*s j - gram a i j*(s i)^2*(phi (T j)/phi (T i)))
lemma positive_pdf (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero
omit [Fintype ι] in
lemma velocity_eq (reg : Regular a) (f : (ι → Bool) → ℝ) (s T : ι → ℝ) (i j : ι) :
    s i * (phi (condT a i T j) * second a f T i j * velocity a s T i j) =
      term a f s T i j := by
  by_cases e : j = i
  · simp [term,velocity,e]
  obtain ⟨l,u⟩ := abs_lt.mp (reg i j (Ne.symm e))
  simp only [term,velocity,condT,e,if_false,rate,← bivariate_identity l u,rho]
  have h := rho_pos reg (Ne.symm e)
  unfold rho at h
  have p := positive_pdf (T i)
  have q' := positive_pdf (T j)
  field_simp
variable {x : ℝ} {T : ℝ → ι → ℝ} {s : ι → ℝ}
lemma first_deriv (ha : UnitRows a) (reg : Regular a) (f : (ι → Bool) → ℝ)
    (h : ∀ i, HasDerivAt (fun y => T y i) (rate s (T x) i) x) :
    HasDerivAt (fun y => mean a f (T y)) (first a f s (T x)) x := by
  have e : first a f s (T x) =
      ∑ i, phi (T x i) * response a f i (T x) * rate s (T x) i := by
    unfold first
    refine sum_congr rfl fun i _ => ?_
    have p := positive_pdf (T x i)
    unfold rate
    field_simp
  rw [e]
  exact mean_derivative ha reg f (T := fun i y => T y i) h
lemma response_deriv (ha : UnitRows a) (reg : Regular a) (pr : ∀ i, Regular (proj a i))
    (f : (ι → Bool) → ℝ) (i : ι)
    (h : ∀ j, HasDerivAt (fun y => T y j) (rate s (T x) j) x) :
    HasDerivAt (fun y => s i * response a f i (T y)) (∑ j, term a f s (T x) i j) x := by
  have hc (j : ι) : HasDerivAt (fun y => condT a i (T y) j) (velocity a s (T x) i j) x := by
    unfold condT velocity
    by_cases ne : j = i
    · simp only [ne,if_true]; exact hasDerivAt_const _ _
    simp only [ne,if_false]
    exact ((h j).sub ((h i).const_mul _)).div_const _
  have p := (mean_derivative (proj_unit ha reg i) (pr i) (diff f i)
    (T := fun j y => condT a i (T y) j) hc).const_mul (s i)
  rw [mul_sum] at p
  simp_rw [← velocity_eq reg f]
  exact p
theorem second_deriv (ha : UnitRows a) (reg : Regular a) (pr : ∀ i, Regular (proj a i))
    (f : (ι → Bool) → ℝ) (h : ∀ j, HasDerivAt (fun y => T y j) (rate s (T x) j) x) :
    HasDerivAt (fun y => first a f s (T y)) (∑ i, ∑ j, term a f s (T x) i j) x :=
  HasDerivAt.fun_sum (u := univ) (A := fun i y => s i * response a f i (T y))
    (A' := fun i => ∑ j, term a f s (T x) i j)
    (fun i _ => response_deriv ha reg pr f i h)
theorem curvature (ha : UnitRows a) (reg : Regular a) (pr : ∀ i, Regular (proj a i))
    (low : ∀ i j, i ≠ j → 3/10 < gram a i j) (dim : Fintype.card ι ≤ 8)
    {f : (ι → Bool) → ℝ} (hf : UnitMixed f) {v : Witness} (T : ι → ℝ)
    (hx : ∀ i, |T i| ≤ 85/100) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ slopeCap v) :
    -curveBound v ≤ ∑ i, ∑ j, term a f s T i j :=
  pair_aggregation dim v T s (gram a) (second a f T) (gram_symm a)
    (second_symm ha reg pr f T) hx hs
    (fun i j ne => ⟨(low i j ne).le,(abs_lt.mp (reg i j ne)).2⟩) (second_bound hf a T)
end DegreeSevenComparison
end
end

-- SevenMixtureGram
section
open Finset DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity
open DegreeSevenComparison DegreeSevenResidual Real
noncomputable section
namespace DegreeSevenModified
theorem corr_lower {d j : ℝ} (d0 : 2 ≤ d) (d1 : d ≤ 7) (j0 : 2 ≤ j) (j1 : j ≤ 7) :
    31/100 ≤ corr d j := by
  have dp : 0 < d := by linarith
  have jp : 0 < j := by linarith
  have aux (a b : ℝ) (a0 : 2 ≤ a) (b1 : b ≤ 7) :
      (1/4) * √a * √b ≤ √(a-1) := by
    have an : 0 ≤ a := by linarith
    have ab : 0 ≤ a-1 := by linarith
    have half : (1/4) * √a * √(7:ℝ) ≤ √(a-1) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [mul_pow,mul_pow,sq_sqrt an,sq_sqrt (by norm_num : (0:ℝ) ≤ 7),sq_sqrt ab]
      linarith only [a0]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt b1) (by positivity)).trans half
  unfold corr
  rw [le_div_iff₀ (by positivity)]
  linarith only [aux j d j0 d1,aux d j d0 j1,mul_pos (sqrt_pos.mpr dp) (sqrt_pos.mpr jp)]
theorem spoke_radical {d j l r b : ℝ} (d0 : 2 ≤ d) (d1 : d-1 ≤ b)
    (j0 : 2 ≤ j) (l0 : 2 ≤ l) (l1 : l ≤ 7)
    (rate : r^2 * 14 * b ≤ 1) :
    r * √(j*l) ≤ √(j-1) / √(d-1) := by
  have dp : 0 < d-1 := by linarith
  have jp : 0 < j := by linarith
  have lp : 0 < l := by linarith
  have jm : 0 ≤ j-1 := by linarith
  have jl : j*l ≤ 14*(j-1) := by
    linarith only [mul_le_mul_of_nonneg_left l1 jp.le,j0]
  have h := mul_le_mul jl d1 dp.le (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have h'' := mul_le_mul_of_nonneg_right rate jm
  rw [le_div_iff₀ (sqrt_pos.mpr dp)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,mul_pow,sq_sqrt dp.le,sq_sqrt (mul_pos jp lp).le,sq_sqrt jm]
  linarith only [h',h'']
theorem spoke_lower {d j l : ℝ} (d0 : 2 ≤ d) (d1 : d ≤ 7)
    (j0 : 2 ≤ j) (j1 : j ≤ 7) (l0 : 2 ≤ l) (l1 : l ≤ 7) :
    31/100 ≤ ((d-2)/(d-1) + (√(j-1) + √(l-1))/√(d-1))/√(j*l) := by
  have dp : 0 < d-1 := by linarith
  have jp : 0 < j := by linarith
  have lp : 0 < l := by linarith
  have sp := sqrt_pos.mpr (mul_pos jp lp)
  rw [le_div_iff₀ sp,add_div]
  by_cases hd : d ≤ 99/25
  · have db : d-1 ≤ 74/25 := by linarith
    have a := spoke_radical d0 db j0 l0 l1 (by norm_num : (31/200:ℝ)^2 * 14 * (74/25) ≤ 1)
    have c := spoke_radical d0 db l0 j0 j1 (by norm_num : (31/200:ℝ)^2 * 14 * (74/25) ≤ 1)
    rw [mul_comm l j] at c
    have nn := div_nonneg (sub_nonneg.mpr d0) dp.le
    linarith only [a,c,nn]
  · have db : d-1 ≤ 6 := by linarith
    have a := spoke_radical d0 db j0 l0 l1 (by norm_num : (27/250:ℝ)^2 * 14 * 6 ≤ 1)
    have c := spoke_radical d0 db l0 j0 j1 (by norm_num : (27/250:ℝ)^2 * 14 * 6 ≤ 1)
    rw [mul_comm l j] at c
    have rat : 33/50 ≤ (d-2)/(d-1) := (le_div_iff₀ dp).mpr (by linarith)
    have cap : √(j*l) ≤ 7 := by
      apply (sqrt_le_iff).mpr
      exact ⟨by norm_num, (mul_le_mul j1 l1 lp.le (by norm_num)).trans (by norm_num)⟩
    linarith only [a,c,rat,cap]
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Y K : Finset V} {x : V}
theorem model_dot_spokes (core : IsTwoCore G Y K) (hx : x ∈ K)
    (i j : ↥(neighbors G K x)) (ne : i ≠ j) :
    let d := (into G x K:ℝ)
    let a := neighborDegree G K x i
    let b := neighborDegree G K x j
    gram (modelArray G K x) (some i) (some j) =
      ((d-2)/(d-1) + (√(a-1) + √(b-1))/√(d-1))/√(a*b) := by
  have hd : 2 ≤ (neighbors G K x).card := core.2.1 x hx
  have hi : 1 < neighborDegree G K x i := lt_of_lt_of_le (by norm_num)
    (neighborDegree_min G core x i)
  have hj : 1 < neighborDegree G K x j := lt_of_lt_of_le (by norm_num)
    (neighborDegree_min G core x j)
  have neq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
  unfold gram modelArray
  rw [sum_coe_sort (neighbors G K x)
    (fun a => √(mixtureDirection G K x (some i) a) * √(mixtureDirection G K x (some j) a))]
  exact star_spoke_affinity i.property j.property neq hd hi hj
variable [Fintype V]
theorem regular_degree_cap (reg : G.IsRegularOfDegree 7) (K : Finset V) (x : V) :
    (into G x K:ℝ) ≤ 7 := by
  have split := degree_split G reg x K
  exact_mod_cast (show into G x K ≤ 7 by omega)
theorem model_gram_lower (reg : G.IsRegularOfDegree 7) (core : IsTwoCore G Y K)
    (hx : x ∈ K) (i j : Option ↥(neighbors G K x)) (hij : i ≠ j) :
    (31/100:ℝ) ≤ gram (modelArray G K x) i j := by
  have hd : 2 ≤ (into G x K:ℝ) := by exact_mod_cast core.2.1 x hx
  have h (a : ↥(neighbors G K x)) : (31/100:ℝ) ≤ gram (modelArray G K x) none (some a) := by
    unfold gram
    rw [model_dot_center G core hx a]
    exact corr_lower hd (regular_degree_cap G reg K x) (neighborDegree_min G core x a)
      (regular_degree_cap G reg K a.val)
  rcases i with _|i <;> rcases j with _|j
  · exact (hij rfl).elim
  · exact h j
  · refine (h i).trans_eq ?_
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · rw [model_dot_spokes G core hx i j (fun e => hij (congrArg some e))]
    exact spoke_lower hd (regular_degree_cap G reg K x)
      (neighborDegree_min G core x i) (regular_degree_cap G reg K i.val)
      (neighborDegree_min G core x j) (regular_degree_cap G reg K j.val)
end DegreeSevenModified
end
end

-- SevenQuantileStar
section
open DegreeSevenCertificate DegreeSevenModified DegreeSevenIntervals
open DegreeSevenDeletion DegreeSevenWalk DegreeSevenPolar Finset
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem star_double_delta (r : Rule) (i j : Option ι) (ne : i ≠ j) (y : Option ι → Bool) :
    let h := fun a b => starBoolean r (Function.update (Function.update y i a) j b);
    -1 ≤ h true true - h true false - h false true + h false false ∧
      h true true - h true false - h false true + h false false ≤ 0 := by
  dsimp only
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j =>
      have h := (upper_mixed_center r (Fintype.card ι)
        (neighborBits y - (if y (some j) then 1 else 0)))
      simp only [starBoolean,neighborBits_some,neighborBits_none,Function.update_self,
        Function.update_of_ne (show some j ≠ (none:Option ι) by simp),
        Function.update_of_ne (show (none:Option ι) ≠ some j by simp),Bool.false_eq_true,
        if_true,if_false,add_zero]
      rw [sub_right_comm]
      exact_mod_cast h
  | some i =>
    cases j with
    | none =>
      have h := (upper_mixed_center r (Fintype.card ι)
        (neighborBits y - (if y (some i) then 1 else 0)))
      simp only [starBoolean,neighborBits_some,neighborBits_none,Function.update_self,
        Bool.false_eq_true,if_true,if_false,add_zero]
      exact_mod_cast h
    | some j =>
      have en : some j ≠ some i := ne.symm
      let s := neighborBits y - (if y (some i) then 1 else 0) - (if y (some j) then 1 else 0)
      have h := (upper_mixed_neighbors r (Fintype.card ι) s (y none) (y none))
      have eq (a b : Bool) : neighborBits (Function.update (Function.update y (some i) a) (some j) b) =
          s + (if a then 1 else 0) + (if b then 1 else 0) := by
        rw [neighborBits_some,neighborBits_some,Function.update_of_ne en]
        unfold s
        omega
      simp only [starBoolean,eq,Function.update_of_ne (show (none:Option ι) ≠ some j by simp),
        Function.update_of_ne (show (none:Option ι) ≠ some i by simp),
        Bool.false_eq_true,if_true,if_false,add_zero,show s + 1 + 1 = s + 2 by omega]
      exact_mod_cast h
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def centralT (A Y W K : Finset V) (x : V) (p : ℚ) : Option ↥(neighbors G K x) → ℚ :=
  starQuantiles (vertexRule G A Y W K x) p (level G A Y W K p x)
    (fun i : ↥(neighbors G K x) => level G A Y W K p i.val)
theorem centralT_cutoff (A Y W K : Finset V) (x : V) (i : Option ↥(neighbors G K x)) :
    ∃ d l : ℤ, ∀ p : ℚ, centralT G A Y W K x p i = cutoff d l p := by
  have plain : ∃ d l : ℤ, ∀ p : ℚ, p = cutoff d l p :=
    ⟨0,0,by intro p; norm_num [cutoff,DegreeSevenDeletion.coefficient]⟩
  have lev (v : V) : ∃ d l : ℤ, ∀ p : ℚ, level G A Y W K p v = cutoff d l p := by
    by_cases h : v ∈ K
    · exact ⟨_,_,fun p => if_pos h⟩
    · simpa only [level,h,if_false] using plain
  match i with
  | none =>
    unfold centralT
    cases vertexRule G A Y W K x with
    | unchanged => exact lev x
    | ordinary _ => exact lev x
    | special => exact plain
  | some i => exact lev i.val
theorem centralT_range (A Y W K : Finset V) (x : V) {p : ℚ}
    (lo : 1/5 ≤ p) (hi : p ≤ 68/100) (i : Option ↥(neighbors G K x)) :
    1/5 ≤ centralT G A Y W K x p i ∧ centralT G A Y W K x p i ≤ 68/100 := by
  obtain ⟨d,l,h⟩ := centralT_cutoff G A Y W K x i
  rw [h]
  exact cutoff_central d l lo hi
theorem centralT_mix (A Y W K : Finset V) (x : V) {p θ : ℚ} {u v : Witness}
    (b : Bracket p u v θ) (i : Option ↥(neighbors G K x)) :
    centralT G A Y W K x p i = (1-θ)*centralT G A Y W K x u.quantile i +
      θ*centralT G A Y W K x v.quantile i := by
  obtain ⟨d,l,h⟩ := centralT_cutoff G A Y W K x i
  rw [h,h,h]
  exact b.cutoff_mix d l
theorem centralT_slope (A Y W K : Finset V) (x : V) {p θ : ℚ} {u v : Witness}
    (b : Bracket p u v θ) (i : Option ↥(neighbors G K x)) :
    0 ≤ ((centralT G A Y W K x v.quantile i : ℝ)-centralT G A Y W K x u.quantile i) /
        ((v.quantile:ℝ)-u.quantile) ∧
    ((centralT G A Y W K x v.quantile i : ℝ)-centralT G A Y W K x u.quantile i) /
        ((v.quantile:ℝ)-u.quantile) ≤ slopeCap v := by
  obtain ⟨d,l,h⟩ := centralT_cutoff G A Y W K x i
  rw [h,h]
  exact b.slope_bound d l
theorem modelMean_central (A Y W K : Finset V) (x : V) {p : ℚ}
    (lo : 1/5 ≤ p) (hi : p ≤ 68/100) :
    modelMean G A Y W K p x = mean (modelArray G K x)
      (starBoolean (vertexRule G A Y W K x)) (fun i => cut (centralT G A Y W K x p i)) := by
  have identity : (fun y => gated (centralT G A Y W K x p) y) = id := by
    funext y i
    obtain ⟨l,r⟩ := centralT_range G A Y W K x lo hi i
    have a : 0 < centralT G A Y W K x p i := by linarith
    have b : ¬1 ≤ centralT G A Y W K x p i := by linarith
    simp only [gated,gate,if_pos a,if_neg b,id_eq]
  unfold modelMean coreObjective
  rw [starObjective_eq]
  have e (y : Option ↥(neighbors G K x) → Bool) : gated (centralT G A Y W K x p) y = y :=
    congrFun identity y
  unfold centralT at e
  simp_rw [e]
  rfl
end DegreeSevenComparison
end
end

-- SevenQuantileModel
section
open DegreeSevenCertificate DegreeSevenModified DegreeSevenIntervals
open DegreeSevenDeletion DegreeSevenWalk DegreeSevenPolar Finset
noncomputable section
namespace DegreeSevenComparison
theorem star_unitMixed {ι : Type} [Fintype ι] [DecidableEq ι] (r : Rule) :
    UnitMixed (starBoolean (ι := ι) r) := by
  intro i j ne y
  have z := star_double_delta r j i ne.symm y
  dsimp only [diff] at z ⊢
  constructor <;> linarith only [z.1,z.2]
def ChordLaw : Prop :=
  ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    (a : ι → V → ℝ) (f : (ι → Bool) → ℝ),
    Fintype.card ι ≤ 8 → UnitRows a → (∀ i j, i ≠ j → 31/100 ≤ gram a i j) →
    UnitMixed f → ∀ (T : ℚ → ι → ℚ) {p θ : ℚ} {u v : Witness},
    Bracket p u v θ →
    (∀ i, 1/5 ≤ T u.quantile i ∧ T u.quantile i ≤ 68/100) →
    (∀ i, 1/5 ≤ T v.quantile i ∧ T v.quantile i ≤ 68/100) →
    (∀ i, T p i = (1-θ)*T u.quantile i+θ*T v.quantile i) →
    (∀ i, 0 ≤ ((T v.quantile i:ℝ)-T u.quantile i)/((v.quantile:ℝ)-u.quantile) ∧
      ((T v.quantile i:ℝ)-T u.quantile i)/((v.quantile:ℝ)-u.quantile) ≤ slopeCap v) →
    mean a f (fun i => cut (T p i)) ≤
      (1-(θ:ℝ))*mean a f (fun i => cut (T u.quantile i)) +
      (θ:ℝ)*mean a f (fun i => cut (T v.quantile i)) + 268/1000000
theorem model_interpolation_of_chord (h : ChordLaw) : ModelInterpolation := by
  intro V _ _ G _ reg A Y W K _ _ core _ x hx p u v θ b
  have lo : 1/5 ≤ u.quantile := by
    rcases b.piece with h|h|h <;> linarith only [h.1]
  have hi : v.quantile ≤ 68/100 := by
    rcases b.piece with h|h|h <;> linarith only [h.2.1]
  have uv := b.left.trans b.right
  have n : Fintype.card (Option ↥(neighbors G K x)) ≤ 8 := by
    rw [Fintype.card_option,Fintype.card_coe]
    have z : (neighbors G K x).card ≤ 7 := by
      change into G x K ≤ 7
      exact_mod_cast regular_degree_cap G reg K x
    omega
  rw [modelMean_central G A Y W K x (lo.trans b.left) (b.right.trans hi),
    modelMean_central G A Y W K x lo (uv.trans hi),
    modelMean_central G A Y W K x (lo.trans uv) hi]
  exact h (modelArray G K x) _ n (modelArray_unit G core hx)
    (model_gram_lower G reg core hx) (star_unitMixed _) (centralT G A Y W K x) b
    (centralT_range G A Y W K x lo (uv.trans hi))
    (centralT_range G A Y W K x (lo.trans uv) hi)
    (centralT_mix G A Y W K x b) (centralT_slope G A Y W K x b)
end DegreeSevenComparison
end
end

-- SevenMixtureNoise
section
open Finset MeasureTheory DegreeSevenPolar Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι V : Type} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {a : ι → V → ℝ} {i j : ι} {c : ℝ}
def perturb (a : ι → V → ℝ) (c : ℝ) (i : ι) : V ⊕ ι → ℝ
  | .inl z => a i z / Real.sqrt (1+c^2)
  | .inr j => if j = i then c / Real.sqrt (1+c^2) else 0
theorem perturb_unit (ha : UnitRows a) (c : ℝ) : UnitRows (perturb a c) := by
  intro i
  rw [Fintype.sum_sum_type]
  have hp : 0 < (1+c^2) := by positivity
  simp only [perturb,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq',mem_univ,if_true,
    div_pow,Real.sq_sqrt hp.le,← sum_div,ha i,← add_div,div_self hp.ne']
theorem perturb_gram (a : ι → V → ℝ) (c : ℝ) (h : i ≠ j) :
    gram (perturb a c) i j = gram a i j / (1+c^2) := by
  unfold gram
  rw [Fintype.sum_sum_type]
  have hp : 0 < (1+c^2) := by positivity
  have zero (t : ι) : perturb a c i (.inr t) * perturb a c j (.inr t) = 0 := by
    by_cases ht : t = i
    · subst t
      simp [perturb,h]
    · simp [perturb,ht]
  simp only [zero,sum_const_zero,add_zero]
  simp only [perturb,div_mul_div_comm,← sq,Real.sq_sqrt hp.le,← sum_div]
omit [Fintype ι] [DecidableEq ι] in
theorem strict_gram_of_private (ha : UnitRows a)
    {z : V} (p : a i z ≠ 0) (q : a j z = 0) : |gram a i j| < 1 := by
  have h : 0 < ∑ w, (a i w - gram a j i * a j w)^2 := by
    apply sum_pos' (fun w _ => sq_nonneg _)
    exact ⟨z,mem_univ _,by simpa only [q,mul_zero,sub_zero] using sq_pos_of_ne_zero p⟩
  have eq := raw_proj_inner ha j i i
  simp only [← sq,gram_diag ha,gram_symm a j i] at eq
  rw [gram_symm a j i,eq] at h
  exact (sq_lt_one_iff_abs_lt_one _).mp (sub_pos.mp h)
theorem perturb_regular (ha : UnitRows a) (hc : 0 < c) : Regular (perturb a c) := by
  intro i j ne
  refine strict_gram_of_private (perturb_unit ha c) (z := .inr i) ?_ ?_
  · rw [perturb,if_pos rfl]
    positivity
  · simp [perturb,ne]
theorem perturb_proj_regular (ha : UnitRows a) (hc : 0 < c) (x : ι) :
    Regular (proj (perturb a c) x) := by
  have unit := perturb_unit ha c
  have reg := perturb_regular ha hc
  have after := proj_unit unit reg x
  intro i j ne
  by_cases eq : i = x
  · subst i
    rw [proj_perp unit ne,abs_zero]
    exact zero_lt_one
  by_cases eq' : j = x
  · subst j
    rw [gram_symm,proj_perp unit ne.symm,abs_zero]
    exact zero_lt_one
  refine strict_gram_of_private after (z := .inr i) ?_ ?_
  · rw [proj,if_neg eq,perturb,if_pos rfl,perturb,if_neg eq,mul_zero,sub_zero]
    exact (div_pos (by positivity) (rho_pos reg (Ne.symm eq))).ne'
  · simp [proj,perturb,eq',ne,eq]
theorem perturb_lower (lower : ∀ i j, i ≠ j → 31/100 ≤ gram a i j)
    (hc : 0 < c) (cap : c ≤ 1/10) (i j : ι) (ne : i ≠ j) :
    3/10 < gram (perturb a c) i j := by
  rw [perturb_gram a c ne,lt_div_iff₀ (by positivity)]
  nlinarith only [lower i j ne,hc,cap]
def noiseLevel (n : ℕ) : ℝ := ((n:ℝ)+10)⁻¹
theorem noise_pos (n : ℕ) : 0 < noiseLevel n := by unfold noiseLevel; positivity
theorem noise_cap (n : ℕ) : noiseLevel n ≤ 1/10 := by
  unfold noiseLevel
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (by positivity))
theorem noise_limit : Tendsto noiseLevel atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop)
theorem perturb_props (ha : UnitRows a)
    (low : ∀ i j, i ≠ j → 31/100 ≤ gram a i j) (n : ℕ) :
    let b := perturb a (noiseLevel n)
    UnitRows b ∧ Regular b ∧ (∀ i, Regular (proj b i)) ∧
      (∀ i j, i ≠ j → 3/10 < gram b i j) :=
  ⟨perturb_unit ha _,perturb_regular ha (noise_pos n),perturb_proj_regular ha (noise_pos n),
    perturb_lower low (noise_pos n) (noise_cap n)⟩
omit [DecidableEq ι] in
theorem law_left : MeasurePreserving
    (fun x : V ⊕ ι → ℝ => fun z : V => x (.inl z)) (law (V ⊕ ι)) (law V) := by
  have split : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ ι => ℝ))
      (law (V ⊕ ι)) ((law V).prod (law ι)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : V ⊕ ι => normal)
  exact measurePreserving_fst.comp split
theorem perturb_rows (a : ι → V → ℝ) (c : ℝ) (x : V ⊕ ι → ℝ) (i : ι) :
    rowMap (perturb a c) x i =
      (rowMap a (fun z => x (.inl z)) i + c * x (.inr i)) / Real.sqrt (1+c^2) := by
  unfold rowMap label
  rw [Fintype.sum_sum_type]
  simp only [perturb,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,
    div_mul_eq_mul_div,← sum_div,← add_div]
theorem perturb_rows_limit (a : ι → V → ℝ) (x : V ⊕ ι → ℝ) :
    Tendsto (fun n => rowMap (perturb a (noiseLevel n)) x) atTop
      (𝓝 (rowMap a (fun z => x (.inl z)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : ContinuousAt (fun c : ℝ =>
      (rowMap a (fun z => x (.inl z)) i + c * x (.inr i)) / Real.sqrt (1+c^2)) 0 := by
    fun_prop (disch := norm_num)
  simp only [perturb_rows]
  simpa only [Function.comp_def,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    Real.sqrt_one,div_one] using h.tendsto.comp noise_limit
theorem perturb_integral_limit {F : (ι → ℝ) → ℝ} (hF : Test F)
    (hc : ∀ᵐ x ∂law V, ContinuousAt F (rowMap a x)) :
    Tendsto (fun n => ∫ x, F (rowMap (perturb a (noiseLevel n)) x) ∂law (V ⊕ ι))
      atTop (𝓝 (∫ x, F (rowMap a x) ∂law V)) := by
  let P : (V ⊕ ι → ℝ) → V → ℝ := fun x z => x (.inl z)
  have mp : MeasurePreserving P (law (V ⊕ ι)) (law V) := law_left
  have conv : ∀ᵐ x ∂law (V ⊕ ι), Tendsto
      (fun n => F (rowMap (perturb a (noiseLevel n)) x))
      atTop (𝓝 (F (rowMap a (P x)))) := by
    filter_upwards [mp.quasiMeasurePreserving.ae hc] with x hx
    exact hx.tendsto.comp (perturb_rows_limit a x)
  obtain ⟨B,b⟩ := hF.bound
  have h := tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hF.meas.comp (meas_row (perturb a (noiseLevel n)))).aestronglyMeasurable)
    (integrable_const B) (fun _ => ae_of_all _ (fun _ => b _)) conv
  have id : (∫ x, F (rowMap a (P x)) ∂law (V ⊕ ι)) = ∫ x, F (rowMap a x) ∂law V := by
    have m : Measurable (fun x => F (rowMap a x)) := hF.meas.comp (meas_row a)
    exact (integral_map mp.measurable.aemeasurable m.aestronglyMeasurable).symm.trans
      (by rw [mp.map_eq])
  rw [id] at h
  exact h
theorem perturb_limit (ha : UnitRows a) (f : (ι → Bool) → ℝ) (T : ι → ℝ) :
    Tendsto (fun n => ∫ x, thresholdCost f T (rowMap (perturb a (noiseLevel n)) x)
      ∂law (V ⊕ ι)) atTop (𝓝 (∫ x, thresholdCost f T (rowMap a x) ∂law V)) :=
  perturb_integral_limit (threshold_test f T) (almost_continuous ha f T)
end DegreeSevenComparison
end
end

-- SevenChord
section
open MeasureTheory ProbabilityTheory DegreeSevenPolar Finset Filter
open scoped Topology
noncomputable section
namespace DegreeSevenComparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
open DegreeSevenCertificate
open DegreeSevenModified (slopeCap Bracket StarCurve interpolate_limit threshold_bound
  ModelInterpolation)
open DegreeSevenQuadrature (phi)
variable {a : ι → V → ℝ} {f : (ι → Bool) → ℝ} {u v : Witness}
lemma regular_curve (ha : UnitRows a) (reg : Regular a) (pr : ∀ i, Regular (proj a i))
    (low : ∀ i j, i ≠ j → 3/10 < gram a i j) (dim : Fintype.card ι ≤ 8) (hf : UnitMixed f)
    (P : ℝ → ι → ℝ) (s : ι → ℝ)
    (hp : ∀ y i, HasDerivAt (fun z => P z i) (s i) y)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ slopeCap v)
    (range : ∀ y ∈ Set.Icc (u.quantile:ℝ) (v.quantile:ℝ), ∀ i, 1/5 ≤ P y i ∧ P y i ≤ 68/100) :
    StarCurve u v (fun y => mean a f (fun i => q (P y i))) := by
  let Z := fun y i => q (P y i)
  have der (y : ℝ) (hy : y ∈ Set.Icc (u.quantile:ℝ) (v.quantile:ℝ)) (i : ι) :
      HasDerivAt (fun z => Z z i) (rate s (Z y) i) y := by
    have h := range y hy i
    exact (q_deriv (by linarith [h.1] : 0 < P y i) (by linarith [h.2])).comp y (hp y i)
  refine ⟨?_,fun y => first a f s (Z y),fun y => ∑ i, ∑ j, term a f s (Z y) i j,?_⟩
  · intro y hy
    exact (first_deriv (T := Z) ha reg f (der y hy)).continuousAt.continuousWithinAt
  · intro y hy
    have c := Set.Ioo_subset_Icc_self hy
    refine ⟨first_deriv (T := Z) ha reg f (der y c),second_deriv (T := Z) ha reg pr f
      (der y c),curvature ha reg pr low dim hf _ ?_ hs⟩
    intro i
    have h := range y c i
    have e : cdf normal (Z y i) = P y i := cdf_q (by linarith [h.1]) (by linarith [h.2])
    exact (DegreeSevenModified.threshold_bound (x := Z y i) (by rw [e]; exact h.1) (by rw [e]; exact h.2)).le
theorem chord_law : ChordLaw := by
  intro ι V _ _ _ a f dim ha low hf T p θ u v b l r mix slopes
  let s := fun i => ((T v.quantile i:ℝ)-T u.quantile i)/((v.quantile:ℝ)-u.quantile)
  let P := fun y i => (T u.quantile i:ℝ) + s i*(y-(u.quantile:ℝ))
  have pos : u.quantile < v.quantile := by
    rcases b.piece with h|h|h <;> linarith [h.2.2]
  have nz : (v.quantile:ℝ)-u.quantile ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast pos))
  have left (i : ι) : P u.quantile i = T u.quantile i := by simp [P]
  have right (i : ι) : P v.quantile i = T v.quantile i := by
    unfold P s
    rw [div_mul_cancel₀ _ nz]
    ring
  have middle (i : ι) : P p i = T p i := by
    have mp := congrArg (fun a : ℚ => (a:ℝ)) b.mix
    have mt := congrArg (fun a : ℚ => (a:ℝ)) (mix i)
    push_cast at mp mt
    unfold P s
    rw [mp,mt]
    field_simp
    ring
  have rng (y : ℝ) (hy : y ∈ Set.Icc (u.quantile:ℝ) (v.quantile:ℝ)) (i : ι) :
      1/5 ≤ P y i ∧ P y i ≤ 68/100 := by
    have m : Monotone (fun z => P z i) := fun _ _ h =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (slopes i).1)
    constructor
    · refine le_trans ?_ (m hy.1)
      change 1/5 ≤ P u.quantile i
      rw [left]
      have e := (Rat.cast_le (K:=ℝ)).mpr (l i).1
      push_cast at e
      exact e
    · refine le_trans (m hy.2) ?_
      change P v.quantile i ≤ 68/100
      rw [right]
      have e := (Rat.cast_le (K:=ℝ)).mpr (r i).2
      push_cast at e
      exact e
  have dp (y : ℝ) (i : ι) : HasDerivAt (fun z => P z i) (s i) y := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' y).sub_const (u.quantile:ℝ)).const_mul (s i)).const_add (T u.quantile i:ℝ))
  let F := fun (n : ℕ) y => mean (perturb a (noiseLevel n)) f (fun i => q (P y i))
  have cur : ∀ n, StarCurve u v (F n) := by
    intro n
    obtain ⟨hu,reg,pr,h⟩ := perturb_props ha low n
    exact regular_curve hu reg pr h dim hf P s dp slopes rng
  have lim (y : ℚ) (hy : u.quantile ≤ y) (hy' : y ≤ v.quantile)
      (e : ∀ i, P y i = T y i) :
      Tendsto (fun n => F n y) atTop (𝓝 (mean a f (fun i => cut (T y i)))) := by
    have h (i : ι) : q (P y i) = cut (T y i) := by
      have bnd := rng y ⟨by exact_mod_cast hy,by exact_mod_cast hy'⟩ i
      rw [e i] at bnd ⊢
      apply q_cut
      · exact_mod_cast (by linarith [bnd.1] : (0:ℝ) < T y i)
      · exact_mod_cast (by linarith [bnd.2] : (T y i:ℝ) < 1)
    unfold F
    simp_rw [h]
    exact perturb_limit ha f _
  exact interpolate_limit (F := F) b (.of_forall cur) (lim p b.left b.right middle)
    (lim u.quantile le_rfl pos.le left) (lim v.quantile pos.le le_rfl right)
theorem model_interpolation : ModelInterpolation := model_interpolation_of_chord chord_law
end DegreeSevenComparison
end
end
section
open Finset MeasureTheory ProbabilityTheory Real
open DegreeSevenIntervals DegreeSevenDeletion DegreeSevenPolar DegreeSevenWalk
open DegreeSevenAffinity DegreeSevenCertificate DegreeSevenModified DegreeSevenComparison
namespace Slice

lemma graph_gate {q : ℚ} (h : 1/5 ≤ q ∧ q ≤ 68/100) (z : ℝ) :
    z ≤ cut q ↔ cdf (gaussianReal 0 1) z ≤ (q:ℝ) := by
  rw [← cut_spec (by linarith only [h.1] : 0 < q) (by linarith only [h.2])]
  exact normal_strict.le_iff_le.symm

lemma graph_star {I : Type} [Fintype I] (r : Rule) (y : Option I → Bool) :
    starBoolean r y = if y none then (Fintype.card I:ℝ) -
      max (ruleK r:ℝ) (∑ t, if y (some t) then (1:ℝ) else 0) else 0 := by
  have hn : 0 ≤ neighborBits y := sum_nonneg (fun _ _ => by split <;> norm_num)
  have h : upper r (Fintype.card I) (neighborBits y) (y none) (y none) =
      star (Fintype.card I) (ruleK r) (neighborBits y) (y none) := by
    cases r with
    | ordinary k =>
      have eq : max k (neighborBits y) = max (k.toNat:ℤ) (neighborBits y) := by omega
      simp only [DegreeSevenDeletion.upper,DegreeSevenDeletion.star,ruleK,eq]
    | _ => rfl
  unfold starBoolean
  rw [h,DegreeSevenDeletion.star,neighborBits]
  push_cast
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem graph_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 7)
    (A Y W K : Finset V) (sub : Y ⊆ A) (core : IsTwoCore G Y K)
    (charge : ∀ v ∈ Y, 4 ≤ into G v A + into G v W)
    (w : Witness) (hw : w ∈ grid) (x : V) (hx : x ∈ K) :
    let i := vertexKind G A Y W K x
    let I := ↥(DegreeSevenWalk.neighbors G K x)
    let j := fun r : I => vertexKind G A Y W K r.val
    modelMean G A Y W K w.quantile x =
      (∫ a : (I → ℝ), if cdf (gaussianReal 0 1) (∑ r, a r/√(i.degree:ℝ)) ≤ (nodeCenter i w:ℝ)
        then (i.degree:ℝ) - max (nodeK i:ℝ) (∑ r, let z : ℝ := (j r).degree
          if cdf (gaussianReal 0 1) (∑ t, √(if t=r then (z-1)/z else 1/(z*((i.degree:ℝ)-1)))*a t)
            ≤ (nodeLevel (j r) w:ℝ) then 1 else 0)
        else 0 ∂Measure.pi (fun _ => gaussianReal 0 1)) := by
  intro i I j
  have bounds : ∀ u ∈ grid, 200 ≤ u.p ∧ u.p ≤ 680 := by decide +kernel
  have range : 1/5 ≤ w.quantile ∧ w.quantile ≤ 68/100 := by
    have lo : (200:ℚ) ≤ w.p := by exact_mod_cast (bounds w hw).1
    have hi : (w.p:ℚ) ≤ 680 := by exact_mod_cast (bounds w hw).2
    unfold Witness.quantile
    constructor <;> linarith only [lo,hi]
  have typed := vertexKind_typed G reg A Y W K sub core
  have hi : i ∈ kinds := (typed x hx).2.2
  have deg : i.degree = (neighbors G K x).card := (typed x hx).1
  have size : Fintype.card I = i.degree := (Fintype.card_coe _).trans deg.symm
  have mem (r : I) : r.val ∈ K := (mem_filter.mp r.property).1
  have hj (r : I) : j r ∈ kinds := (typed r.val (mem r)).2.2
  have levels (u : Kind) (hu : u ∈ kinds) : 1/5 ≤ nodeLevel u w ∧ nodeLevel u w ≤ 68/100 := by
    rw [nodeLevel_eq u hu]
    exact cutoff_central _ _ range.1 range.2
  have cent : 1/5 ≤ nodeCenter i w ∧ nodeCenter i w ≤ 68/100 := by
    unfold nodeCenter
    split
    · exact range
    · exact levels i hi
  have rel := graph_node_eq G hx (charge x (core.1 hx)) hi w
  let T := centralT G A Y W K x w.quantile
  have t0 : cut (T none) = cut (nodeCenter i w) := by
    rw [rel.2.1]
    unfold T centralT centerCut
    cases vertexRule G A Y W K x <;> rfl
  have ts (r : I) : cut (T (some r)) = cut (nodeLevel (j r) w) :=
    (graph_node_eq G (mem r) (charge _ (core.1 (mem r))) (hj r) w).2.2.symm
  rw [modelMean_central G A Y W K x range.1 range.2]
  unfold mean
  refine integral_congr_ae (ae_of_all _ (fun a => ?_))
  have center : rowMap (modelArray G K x) a none = ∑ r, a r/√(i.degree:ℝ) := by
    rw [deg]
    unfold rowMap label modelArray
    simp only [mixtureDirection,centerWeight,Real.sqrt_inv,div_eq_mul_inv,mul_comm,mul_one]
  have neighbor (r : I) : rowMap (modelArray G K x) a (some r) =
      ∑ t, √(if t=r then ((j r).degree-1:ℝ)/(j r).degree
        else 1/((j r).degree*((i.degree:ℝ)-1)))*a t := by
    have d : (j r).degree = into G r.val K := (typed r.val (mem r)).1
    rw [deg,d]
    unfold rowMap label modelArray
    refine sum_congr rfl (fun t _ => ?_)
    by_cases e : t = r
    · subst t
      simp [mixtureDirection,spokeWeight]
    · have ne : t.val ≠ r.val := fun h => e (Subtype.ext h)
      simp [mixtureDirection,spokeWeight,e,ne]
  simp only [thresholdCost,graph_star,decide_eq_true_eq]
  rw [size, ← rel.1]
  unfold T at t0 ts
  simp only [t0,ts,center,neighbor,graph_gate cent,fun r => graph_gate (levels _ (hj r))]
  rfl

end Slice
end

section
open DegreeSevenIntervals DegreeSevenCertificate DegreeSevenModified DegreeSevenComparison
open Finset MeasureTheory ProbabilityTheory
open DegreeSevenFirst (gain tail_arithmetic)
namespace TransferProof
noncomputable def edgeShift (w : Witness) (i : Kind) : ℝ :=
  if i.degree = 2 then 0
  else (2*(i.level:ℝ)+1-(i.degree:ℝ))*(i.offset w:ℝ)/100000000/(i.degree:ℝ)

lemma shift_cast (w : Witness) (i : Kind) (hi : i ∈ kinds) :
    (i.shiftTerm w : ℝ) = edgeShift w i := by
  by_cases h : i.degree = 2
  · simp [edgeShift, Kind.shiftTerm, Kind.shift, h]
  · have dim : ∀ x ∈ kinds, 2 ≤ x.degree := by decide +kernel
    have h' := lt_of_le_of_ne (dim i hi) (Ne.symm h)
    simp only [edgeShift, Kind.shiftTerm, Kind.shift, Kind.d, if_neg h, if_pos h']
    push_cast
    ring

abbrev T := ℕ × ℕ × ℕ
def types : List T := [(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
def pack (i : T) : Kind := ⟨i.1,i.2.1,decide (i.2.2 = 1)⟩

lemma packed {i : T} (hi : i ∈ types) : pack i ∈ kinds := by
  change pack i ∈ types.map pack
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

def amount (i : T) : ℕ :=
  if i.2.2=1 then 0 else match i.1,i.2.1 with
  | 2,0 => 140 | 3,0 | 4,0 => 50 | 4,1 | 5,1 => 40 | 6,2 => 30 | _,_ => 0

def levelCount (i : T) : ℕ :=
  if i.2.2=1 ∧ 5 ≤ i.1 then i.1-3 else if i.2.1=0 then 0 else i.2.1+1

lemma type_data : ∀ i ∈ types,
    (pack i).flagged = i.2.2 ∧ (pack i).amplitude = amount i ∧ nodeK (pack i) = levelCount i := by
  decide +kernel

def increase (n : ℕ) (i : T) : ℚ :=
  ((amount i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000

lemma increment (w : Witness) (i : T) (hi : i ∈ types) :
    increase w.p i = ((pack i).offset w:ℚ)/100000000 := by
  rw [increase,Kind.offset,(type_data i hi).2.1,ramp]
  push_cast
  ring

lemma center_val (w : Witness) (i : T) (hi : i ∈ types) :
    nodeCenter (pack i) w = w.quantile+(if i.1=2 then 0 else increase w.p i) := by
  rw [nodeCenter,nodeLevel,← increment w i hi]
  change (if i.1 = 2 then _ else _) = _
  split <;> simp only [add_zero]

lemma level_val (w : Witness) (i : T) (hi : i ∈ types) :
    nodeLevel (pack i) w = w.quantile+increase w.p i := by
  rw [nodeLevel,← increment w i hi]

noncomputable def tall (i : T) : ℝ := if 6 ≤ i.1 then 1 else 0

lemma high_cast (i : T) : ((pack i).high:ℝ) = tall i := by
  by_cases he : 6 ≤ i.1 <;> simp [Kind.high,pack,tall,he]

lemma low_cast (i : T) : ((pack i).low:ℝ) = 1-tall i := by
  unfold Kind.low pack tall
  dsimp only
  split_ifs <;> norm_num <;> omega

noncomputable def adjustment (n : ℕ) (i : T) : ℝ :=
  if i.1 = 2 then 0 else (2*(i.2.1:ℝ)+1-i.1)*increase n i/(i.1:ℝ)

lemma adjust_cast (w : Witness) (i : T) (hi : i ∈ types) :
    edgeShift w (pack i) = adjustment w.p i := by
  rw [edgeShift,adjustment,increment w i hi]
  change (if i.1 = 2 then _ else _) = _
  split
  · rfl
  · push_cast
    simp only [pack]
    ring
abbrev Family := ℚ → ℚ → ℚ → ℚ → Prop

def Tails (P : Family) : Prop := (∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0)

def Nodes (P : Family) : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,P p q f g∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def Order (P : Family) : Prop :=
∃T:ℕ,∀(V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
[DecidableRel G.Adj],G.IsRegularOfDegree 7→
let d:=fun x (S:Finset V)=>(S.filter (G.Adj x)).card
let a:=fun (S:Finset V) R=>∑v∈S,d v R
∀A Y W:Finset V,Y⊆A→W⊆Aᶜ→∀t≥T,Y.card≤t→
let C:=fun (S:Finset V)=>2*(a S A:ℚ)-7*S.card-a S S+2*a S W
∀K⊆Y,(∀v∈K,2≤d v K)→(∀S⊆Y,(∀v∈S,2≤d v S)→S⊆K)→
let H:=K.filter fun v=>6≤d v K
let I:=K \ H
let E:=((a K K:ℚ)-2*K.card)/2
(∀v∈Y,4≤d v A+d v W)→
∃U:ℕ→Finset V,(U 0=∅∧∀i<Y.card,∃v∈Y,v∉U i∧U (i+1)=insert v (U i))∧
∀j≤Y.card,∃p q f g:ℚ,P p q f g∧
C (U j)≤p*C Y+q*E+f*(K.filter fun v=>0<d v (Y \ K)).card+
g*((a H H:ℚ)/2-7/2*H.card-69/100*∑v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+81*(t:ℚ)/100000

def Valid (n : ℕ) (q f g : ℚ) : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def key (i : Kind) : T := (i.degree,i.level,i.flagged)

lemma key_pack (i : Kind) : pack (key i) = i := by
  obtain ⟨d,l,b⟩ := i
  cases b <;> rfl

lemma key_list {i : Kind} (hi : i ∈ kinds) : key i ∈ types := by
  change key i ∈ kinds.map key
  exact List.mem_map_of_mem hi

lemma level_key (w : Witness) {i : Kind} (hi : i ∈ kinds) :
    nodeLevel i w = w.quantile+increase w.p (key i) := by
  simpa only [key_pack] using level_val w _ (key_list hi)

lemma center_key (w : Witness) {i : Kind} (hi : i ∈ kinds) :
    nodeCenter i w = w.quantile+(if (key i).1=2 then 0 else increase w.p (key i)) := by
  simpa only [key_pack] using center_val w _ (key_list hi)

lemma count_key {i : Kind} (hi : i ∈ kinds) : nodeK i = levelCount (key i) := by
  simpa only [key_pack] using (type_data _ (key_list hi)).2.2

lemma shift_key (w : Witness) {i : Kind} (hi : i ∈ kinds) :
    (i.shiftTerm w:ℝ) = adjustment w.p (key i) := by
  rw [shift_cast w _ hi]
  simpa only [key_pack] using adjust_cast w _ (key_list hi)

lemma high_key (i : Kind) : (i.high:ℝ) = tall (key i) := by
  simpa only [key_pack] using high_cast (key i)

lemma low_key (i : Kind) : (i.low:ℝ) = 1-tall (key i) := by
  simpa only [key_pack] using low_cast (key i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem knots : ∀ w ∈ grid, 200≤w.p ∧ w.p≤680 ∧
    (w.p<280 ∧ w.p%2=0 ∨ 280≤w.p ∧ w.p%6=4 ∨ w.p∈[674,680]) := by
  decide +kernel

set_option maxHeartbeats 1400000 in
theorem provides (P : Family) (nodes : Nodes P) :
    ∃ c : Prices, ∀ w ∈ grid,
    P w.quantile (c.q w) (c.f w) (c.g w) ∧ Valid w.p (c.q w) (c.f w) (c.g w) := by
  classical
  have ex (w : Witness) : ∃ q f g : ℚ, w ∈ grid → P w.quantile q f g ∧ Valid w.p q f g := by
    by_cases hw : w ∈ grid
    · obtain ⟨lo,hi,h⟩ := knots w hw
      obtain ⟨q,f,g,hp,claim⟩ := nodes w.p lo hi h
      exact ⟨q,f,g,fun _ => ⟨hp,claim⟩⟩
    · exact ⟨0,0,0,fun h => (hw h).elim⟩
  choose q f g bound using ex
  exact ⟨⟨q,f,g⟩,bound⟩

set_option maxHeartbeats 2400000 in
theorem model_nodes [c : Prices] (asserted : ∀ w ∈ grid, Valid w.p (c.q w) (c.f w) (c.g w)) :
    ModelNodes := by
  intro V _ _ G _ reg A Y W K sub _ core charge w hw s cells
  obtain ⟨D,pair,node⟩ := asserted w hw
  let τ := vertexKind G A Y W K
  have typed := vertexKind_typed G reg A Y W K sub core
  refine ⟨fun x y => D (key (τ x)) (key (τ y)),?_,?_⟩
  · intro e he
    obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
    have major (i j : Kind) (hi : i ∈ kinds) (hj : j ∈ kinds) :
        D (key i) (key j)+D (key j) (key i)+(i.shiftTerm w:ℝ)+(j.shiftTerm w:ℝ) ≤
        (c.q w:ℝ)*omegaColumn i j+(c.f w:ℝ)*flagColumn i j+(c.g w:ℝ)*highColumn i j+153/1000000 := by
      rw [shift_key w hi,shift_key w hj]
      unfold highColumn flagColumn omegaColumn Kind.d
      push_cast
      rw [high_key,high_key,low_key,low_key]
      exact pair (key i) (key_list hi) (key j) (key_list hj)
    have full := major (τ e.1) (τ e.2) (typed _ hx).2.2 (typed _ hy).2.2
    have ce := cells e he
    change Cell w (starKinds τ e) (s e) at ce
    unfold Cell edgeCharge at ce
    have cr := congrArg (fun x : ℚ => (x:ℝ)) ce
    push_cast at cr
    unfold starKinds at cr
    split at cr
    · dsimp only at cr
      linarith only [cr,full]
    · dsimp only at cr
      have swap := major (τ e.2) (τ e.1) (typed _ hy).2.2 (typed _ hx).2.2
      linarith only [cr,swap]
  · intro x hx
    let S := DegreeSevenWalk.neighbors G K x
    let j := fun r : ↥S => τ r.val
    have ix : vertexKind G A Y W K x ∈ kinds := (typed _ hx).2.2
    have js (r : ↥(DegreeSevenWalk.neighbors G K x)) : vertexKind G A Y W K r.val ∈ kinds := (typed r.val (mem_filter.mp r.property).1).2.2
    have size : Fintype.card ↥S = (τ x).degree := by
      rw [Fintype.card_coe,(typed _ hx).1]
      rfl
    have eq := Slice.graph_eq G reg A Y W K sub core charge w hw x hx
    refine eq.trans_le ?_
    rw [← sum_coe_sort (DegreeSevenWalk.neighbors G K x) (fun y => D (key (τ x)) (key (τ y)))]
    simp only [center_key w ix, count_key ix, fun r => level_key w (js r)]
    exact node _ (key_list ix) ↥S size (fun r => key (j r)) (fun r => key_list (js r))

def Fits (P : Family) (N E F H t v : ℚ) : Prop :=
  ∃ p q f g : ℚ, P p q f g ∧ v ≤ p*N+q*E+f*F+g*H+810*(t/1000000)

variable {ι : Type*}

theorem grid_fit [c : Prices] (P : Family) (hg : ∀ w ∈ grid, P w.quantile (c.q w) (c.f w) (c.g w)) (edges : Finset ι) (ij : ι → Kind × Kind) (N t v : ℚ)
    (ht : 0 ≤ t) (size : 2*(edges.card:ℚ) ≤ 7*t) (w : Witness)
    (samples : ι → ℚ) (hw : w ∈ grid) (tab : ∀ i ∈ edges, Cell w (ij i) (samples i))
    (bound : v ≤ w.quantile*N + sampleSum w edges ij samples +
      2*(t/1000000) + (76/1000000)*(2*(edges.card:ℚ)) + (268/1000000)*t) :
    Fits P N (omegaSum edges ij) (flagSum edges ij) (highSum edges ij) t v := by
  refine ⟨_,_,_,_,hg w hw,?_⟩
  · linarith only [sampleSum_bound w edges ij samples tab,ht,size,bound]

set_option maxHeartbeats 1500000 in
theorem fit [c : Prices] (P : Family) (htail : Tails P) (hg : ∀ w ∈ grid, P w.quantile (c.q w) (c.f w) (c.g w)) (edges : Finset ι) (ij : ι → Kind × Kind) (N t v : ℚ)
    (ht : 0 ≤ t) (size : 2*(edges.card:ℚ) ≤ 7*t) (actual : ℚ → ℚ)
    (left : ∀ p : ℚ, 0 ≤ p → p ≤ 1/5 →
      ∃ k : ℚ, 0 ≤ k ∧ k-(4/5)*p ≤ gain (4/5) ∧ k-2*p ≤ gain 2 ∧
        actual p ≤ p*N + k*omegaSum edges ij + t/1000000)
    (mid : ∀ p : ℚ, 1/5 ≤ p → p ≤ 68/100 →
      ChordComparison edges ij p t N (t/1000000) (actual p))
    (right : ∀ p : ℚ, 68/100 ≤ p → p ≤ 1 →
      ∃ k : ℚ, 0 ≤ k ∧ k-(2/5)*(1-p) ≤ gain (2/5) ∧
        actual p ≤ p*N + k*omegaSum edges ij + t/1000000)
    (p : ℚ) (hp : 0 ≤ p) (up : p ≤ 1)
    (costBound : v ≤ actual p + t/1000000/2 + t/1000000/2) :
    Fits P N (omegaSum edges ij) (flagSum edges ij) (highSum edges ij) t v := by
  rcases le_total p (1/5) with lo | ml
  · obtain ⟨q,hq,env,env',bound⟩ := left p hp lo
    refine ⟨p,q,0,0,htail p q hp up hq (Or.inl ⟨lo,?_,?_⟩),?_⟩
    · linarith only [env,tail_arithmetic.1]
    · linarith only [env',tail_arithmetic.2.1]
    · linarith only [costBound,bound,ht]
  rcases le_total (68/100) p with hi | mh
  · obtain ⟨q,hq,env,bound⟩ := right p hi up
    refine ⟨p,q,0,0,htail p q hp up hq (Or.inr ⟨hi,?_⟩),?_⟩
    · linarith only [hi,env,tail_arithmetic.2.2.1]
    · linarith only [costBound,bound,ht]
  obtain ⟨u,w,su,sv,θ,hu,hw,tu,tv,hl,hh,mix,le⟩ := mid p ml mh
  rw [mix] at le costBound
  rcases le_total (u.quantile*N+sampleSum u edges ij su)
      (w.quantile*N+sampleSum w edges ij sv) with h | h
  · apply grid_fit P hg edges ij N t v ht size w sv hw tv
    linarith only [le,costBound,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hh)]
  · apply grid_fit P hg edges ij N t v ht size u su hu tu
    linarith only [le,costBound,mul_le_mul_of_nonneg_left h hl]

set_option maxHeartbeats 2000000 in
theorem order_of_prices [c : Prices] (P : Family) (htail : Tails P)
    (hg : ∀ w ∈ grid, P w.quantile (c.q w) (c.f w) (c.g w))
    (stars : StarLaw) : Order P := by
  obtain ⟨T,star⟩ := stars
  refine ⟨T+1,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t big small C K ky deg closed H I E positive
  have core : IsTwoCore G Y K := by
    obtain ⟨K',ck⟩ := leaf_strip G Y
    have eq : K = K' := Subset.antisymm (ck.2.2.1 K ky deg) (closed K' ck.1 ck.2.1)
    exact eq.symm ▸ ck
  obtain ⟨edges,ij,actual,es,ew,ef,eh,le,mid,ri,n,p,par,mesh⟩ :=
    star V G reg A Y W K t (by omega) small sub opp core positive
  obtain ⟨S,chain,hS⟩ := mesh_order G reg sub opp mesh
  refine ⟨S,chain,?_⟩
  intro j hj
  obtain ⟨i,hi,co⟩ := hS j hj
  have fit' := fit P htail hg edges ij (cost G A W Y) t (cost G A W (S j))
    (Nat.cast_nonneg t) es actual le mid ri (p i) (par i hi).1 (par i hi).2 co
  rw [ew,ef,eh] at fit'

  obtain ⟨p,q,f,g,mem,bound⟩ := fit'
  refine ⟨p,q,f,g,mem,?_⟩
  unfold cost isolatedCost doubleExcess at bound
  push_cast at bound
  change 2*(a (S j) A:ℚ)-7*(S j).card-a (S j) (S j)+2*a (S j) W ≤
    p*(2*(a Y A:ℚ)-7*Y.card-a Y Y+2*a Y W)+q*(((a K K:ℚ)-2*K.card)/2)+
      f*(K.filter fun v=>0<d v (Y \ K)).card+
      g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+
      810*((t:ℚ)/1000000) at bound
  unfold C E
  linarith only [bound]

theorem transfer (P : Family) (tail : Tails P) (nodes : Nodes P) : Order P := by
  obtain ⟨c,ok⟩ := provides P nodes
  let _ : Prices := c
  have model : ModelNodes := model_nodes (fun w hw => (ok w hw).2)
  exact order_of_prices P tail (fun w hw => (ok w hw).1)
    (star_law_of_central (central_of_model model_interpolation model))

end TransferProof
end
theorem OMA.solution : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1.H1 := TransferProof.transfer
