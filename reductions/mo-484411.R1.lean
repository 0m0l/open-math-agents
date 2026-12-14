import OMAStatements.S_mo_484411
import Mathlib
-- Reduction mo-484411.R1 of the random matching problem
-- Credit: @Oceanswave

namespace MatchingBridge
open Finset
-- Summing the adjacent-coefficient identity telescopes the weighted binomial tail.
theorem tail (N m a : ℕ) (h : 2*m + a ≤ N+2) (hm : m ≤ N) :
    a * (∑ k ∈ range m, N.choose k) ≤ m*N.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prior := ih (by omega) (by omega)
    have s : a + m ≤ N-m := by omega
    have bound :=  Nat.mul_le_mul_right (N.choose m) s
    rw [sum_range_succ,Nat.mul_add]
    calc
      _ ≤ m * N.choose m + a * N.choose m := by omega
      _ ≤ (N-m)*N.choose m := by simpa only [Nat.add_mul,Nat.add_comm] using bound
      _ = _ := by rw [Nat.mul_comm (N-m),← Nat.choose_succ_right_eq,Nat.mul_comm]
theorem reverse_sum (m N : ℕ) :
    ∑ j ∈ Icc 1 m, (N.choose (m-j):ℝ) = ∑ k ∈ range m, (N.choose k:ℝ) := by
  apply Finset.sum_bij' (fun j _ => m-j) (fun k _ => m-k)
  · intro j hj;simp only [mem_range,mem_Icc] at *;omega
  · intro k hk;simp only [mem_range,mem_Icc] at *;omega
  · intro j hj;simp only [mem_Icc] at hj;omega
  · intro k hk;simp only [mem_range] at hk;omega
  · intro j hj;rfl
end MatchingBridge
open OMA.S_mo_484411 Set MeasureTheory
open scoped BigOperators
namespace OMA.R_mo_484411_R1

private abbrev Sample (m n : ℕ) := Fin (m+n) → ℝ
private def cube (m n : ℕ) : Set (Sample m n) := Set.pi univ (fun _ => Icc 0 1)
private abbrev X {m n} (u : Sample m n) (i : Fin m) := u (Fin.castAdd n i)
private abbrev Y {m n} (u : Sample m n) (j : Fin n) := u (Fin.natAdd m j)
private noncomputable def nearest {m n} (u : Sample m n) (i : Fin m) : ℝ := ⨅ j, |X u i-Y u j|
private noncomputable def gap {m n} (h : m ≤ n) (u : Sample m n) (i : Fin m) : ℝ :=
  let x := X u
  let y := fun k : Fin m => Y u (Fin.castLE h k)
  x (Tuple.sort x i) - y (Tuple.sort y i)

private theorem sharper (m n : ℕ) (h : m ≤ n) :
    bridgeBound m n ≤ 2*(m:ℝ)/((n-m:ℕ)+2:ℝ) := by
  have H := MatchingBridge.tail (m+n) m (n-m+2) (by omega) (by omega)
  have H' : (((n-m:ℕ):ℝ)+2)*(∑ k ∈ Finset.range m, ((m+n).choose k:ℝ)) ≤
      (m:ℝ)*((m+n).choose m:ℝ) := by exact_mod_cast H
  have hd : (0:ℝ)<((m+n).choose m:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ m+n)
  unfold bridgeBound
  rw [←Finset.sum_div,MatchingBridge.reverse_sum]
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp [hd.ne']
  linarith only [H']

private theorem cost_cont {m n} (h : m ≤ n) :
    Continuous (fun u : Sample m n => matchingCost (X u) (Y u)) := by
  classical
  let : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb h⟩
  change Continuous (fun u : Sample m n => ⨅ e : Fin m ↪ Fin n, ∑ i, |X u i-Y u (e i)|)
  simp_rw [← Finset.inf'_univ_eq_ciInf]
  apply Continuous.finset_inf'_apply
  intro e _
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply (Fin.castAdd n i) : Continuous fun u : Sample m n => u (Fin.castAdd n i)).sub (continuous_apply (Fin.natAdd m (e i)))).abs)

private theorem cost_int {m n} (h : m ≤ n) :
    IntegrableOn (fun u : Sample m n => matchingCost (X u) (Y u)) (cube m n) :=
  (cost_cont h).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem nearest_le {m n} (h : m ≤ n) (u : Sample m n) :
    ∑ i, nearest u i ≤ matchingCost (X u) (Y u) := by
  unfold matchingCost
  refine le_csInf (s := Set.range (fun e : Fin m ↪ Fin n => ∑ i, |X u i-Y u (e i)|)) ⟨_,Fin.castLEEmb h,rfl⟩ ?_
  rintro _ ⟨e,rfl⟩
  exact Finset.sum_le_sum fun i _ => ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩;exact abs_nonneg _⟩ (e i)

private theorem cost_nonneg {m n} (h : m ≤ n) (u : Sample m n) : 0 ≤ matchingCost (X u) (Y u) := by
  unfold matchingCost
  refine le_csInf (s := Set.range (fun e : Fin m ↪ Fin n => ∑ i, |X u i-Y u (e i)|)) ⟨_,Fin.castLEEmb h,rfl⟩ ?_
  rintro _ ⟨e,rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem rank_match {m n} (h : m ≤ n) (u : Sample m n) :
    matchingCost (X u) (Y u) ≤ ∑ i, |gap h u i| := by
  let a := Tuple.sort (X u)
  let b := Tuple.sort (fun k : Fin m => Y u (Fin.castLE h k))
  let e := (a.symm.trans b).toEmbedding.trans (Fin.castLEEmb h)
  have bound := csInf_le (s := Set.range fun e : Fin m ↪ Fin n => ∑ i, |X u i - Y u (e i)|)
    (show BddBelow _ from ⟨0,by rintro _ ⟨_,rfl⟩;exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩)
    (Set.mem_range_self e)
  apply bound.trans_eq
  rw [← Equiv.sum_comp a (fun i => |X u i - Y u (e i)|)]
  simp [gap,e,a,b]


-- The minimum distance from one uniform point to n independent uniform points.
-- Integrating the two boundary gaps and n-1 interior gaps gives this exact moment.
def H1 : Prop := ∀ m n (_h : m ≤ n) (i : Fin m),
    (∫ u in cube m n, nearest u i) = ((n:ℝ)+3)/(2*((n:ℝ)+1)*((n:ℝ)+2))

-- For independent m-point samples, matching equal order statistics gives a sum
-- of squared differences of mean m/(3(m+1)), by the beta variances.
def H2 : Prop := ∀ m n (h : m ≤ n),
    IntegrableOn (fun u => ∑ i, gap h u i ^ 2) (cube m n) ∧
    (∫ u in cube m n, ∑ i, gap h u i ^ 2) = (m:ℝ)/(3*((m:ℝ)+1))

-- Only the regime in which the bridge estimate improves on the rank estimate remains.
def H3 : Prop := ∀ m n, m ≤ n → bridgeBound m n < Real.sqrt ((m:ℝ)/3) →
    expectedCost m n ≤ bridgeBound m n

lemma nearest_int {m n} (h : m ≤ n) (i : Fin m) :
    IntegrableOn (fun u : Sample m n => nearest u i) (cube m n) := by
  classical
  let : Nonempty (Fin n) := ⟨Fin.castLE h i⟩
  have cont : Continuous (fun u : Sample m n => nearest u i) := by
    unfold nearest
    simp_rw [← Finset.inf'_univ_eq_ciInf]
    apply Continuous.finset_inf'_apply
    intro j _
    exact ((continuous_apply (Fin.castAdd n i) : Continuous fun u : Sample m n => u (Fin.castAdd n i)).sub
      (continuous_apply (Fin.natAdd m j))).abs
  exact cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem lower_bound (moment : H1) (m n : ℕ) (h : m ≤ n) :
    (m:ℝ)/(2*((n:ℝ)+1)) ≤ expectedCost m n := by
  have I := fun (i : Fin m) => nearest_int h i
  have mono := integral_mono (integrable_finsetSum _ fun i _ => I i) (cost_int h) (nearest_le h)
  rw [integral_finsetSum _ (fun i _ => I i)] at mono
  simp only [moment m n h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at mono
  apply le_trans _ mono
  have : 0 ≤ (m:ℝ) := by positivity
  field_simp
  nlinarith

private theorem rank_bound (moment : H2) (m n : ℕ) (h : m ≤ n) :
    expectedCost m n ≤ Real.sqrt ((m:ℝ)/3) := by
  obtain ⟨hi,he⟩ := moment m n h
  by_cases hm : m=0
  · subst m
    have hzero (u : Sample 0 n) : matchingCost (X u) (Y u)=0 := le_antisymm
      ((rank_match h u).trans (by simp)) (cost_nonneg h u)
    unfold expectedCost
    simp_rw [show ∀ u : Sample 0 n, matchingCost (fun i : Fin 0 => u (Fin.castAdd n i)) (fun j : Fin n => u (Fin.natAdd 0 j)) = 0 from hzero]
    simp
  let r := Real.sqrt ((m:ℝ)/3)
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2=(m:ℝ)/3 := Real.sq_sqrt (by positivity)
  have vol : volume (cube m n)=1 := by unfold cube;rw [volume_pi_pi];simp [Real.volume_Icc]
  have rv : (volume.restrict (cube m n)).real univ=1 := by simp [measureReal_def,vol]
  have fin : IsFiniteMeasure (volume.restrict (cube m n)) :=
    ⟨by simp [vol]⟩
  have integralBound := integral_mono
    ((cost_int h).const_mul (2*r)) ((hi.const_mul (m:ℝ)).add (integrable_const (r^2)))
    (fun u => show 2*r*matchingCost (X u) (Y u) ≤ (m:ℝ)*(∑ i, gap h u i ^ 2)+r^2 by
      have c := rank_match h u
      have sq : (∑ i, |gap h u i|)^2 ≤ (m:ℝ)*∑ i, gap h u i^2 := by
        simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => |gap h u i|)
      nlinarith [sq_nonneg ((∑ i, |gap h u i|)-r),mul_le_mul_of_nonneg_left c hr.le])
  simp only [Pi.add_apply] at integralBound
  rw [integral_const_mul,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,he,
    integral_const,rv,one_smul] at integralBound
  change 2*r*expectedCost m n ≤ _ at integralBound
  have rat : (m:ℝ)/(3*((m:ℝ)+1)) ≤ 1/3 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have prod := mul_le_mul_of_nonneg_left rat (show 0≤(m:ℝ) by positivity)
  change expectedCost m n ≤ r
  by_contra! bad
  nlinarith [mul_pos hr (sub_pos.mpr bad)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_484411.main := by
  intro h1 h2 h3 m n h
  have rank := rank_bound h2 m n h
  refine ⟨lower_bound h1 m n h,le_min (rank.trans (Real.sqrt_le_sqrt (by linarith [show 0 ≤ (m:ℝ) by positivity] : (m:ℝ)/3 ≤ (m:ℝ)/2))) ?_,?_⟩
  · rcases lt_or_ge (bridgeBound m n) (Real.sqrt ((m:ℝ)/3)) with lt|ge
    · exact h3 m n h lt
    · exact rank.trans ge
  · apply (sharper m n h).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end OMA.R_mo_484411_R1
