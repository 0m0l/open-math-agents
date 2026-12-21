import OMAStatements.S_mo_283744
import Mathlib

/-!
# Exact-support transportation with countably many rows

Credit: @ilpoli and @Laren-Hagen.
Source: The Substitute, https://mathoverflow.net/questions/283744 .
The finite exact-support criterion is Theorem 8.1.7 in Richard A. Brualdi,
Combinatorial Matrix Classes. See also G. Dahl, Theorem 1,
https://doi.org/10.1016/j.laa.2008.05.019 .

The countable-to-finite reduction below is by Laren-Hagen, LTS board notes
541201, 542346, 542347 and 542348 for mo-283744. Rows with the same set of
allowed columns form one class. After solving the finite problem one splits
each class in proportion to its row margins.

For the finite problem, minimize squared column errors over matrices with
the correct row sums and permitted support. An overfull column can receive
mass only from rows confined to overfull columns. The cut inequality then
rules out any overfull column. To obtain exact support, first reserve a
small positive amount on every allowed edge. Finiteness preserves strict
cut inequalities, and on every tight cut the reserved totals agree.
-/

namespace Brualdi

/-- Split every row of a finite transportation matrix across a class of rows
in proportion to their margins. The finite matrix determines the exact support. -/
theorem expandRows {β κ : Type*} [Fintype β] [Fintype κ] [DecidableEq β]
    (g : ℕ → β) (r : ℕ → ℝ) (R : β → ℝ) (s : κ → ℝ) (B : β → κ → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ b, 0 < R b)
    (hgroup : ∀ b, HasSum (fun i => if g i = b then r i else 0) (R b))
    (hn : ∀ b j, 0 ≤ B b j) (hrow : ∀ b, ∑ j, B b j = R b)
    (hcol : ∀ j, ∑ b, B b j = s j) :
    ∃ A : ℕ → κ → ℝ, (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 < A i j ↔ 0 < B (g i) j) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, HasSum (fun i => A i j) (s j)) := by
  refine ⟨fun i j => r i * (B (g i) j / R (g i)), ?_, ?_, ?_, ?_⟩
  · exact fun i j => mul_nonneg (hr i).le (div_nonneg (hn _ _) (hR _).le)
  · intro i j
    rw [mul_pos_iff_of_pos_left (hr i), div_pos_iff_of_pos_right (hR _)]
  · intro i
    rw [← Finset.mul_sum, ← Finset.sum_div, hrow, div_self (hR _).ne', mul_one]
  · intro j
    have one (b : β) : HasSum
        (fun i => if g i = b then r i * (B b j / R b) else 0) (B b j) := by
      have h := (hgroup b).mul_right (B b j / R b)
      have cancel : R b * (B b j / R b) = B b j := by field_simp [(hR b).ne']
      simpa only [ite_mul, zero_mul, cancel] using h
    simpa [← hcol j] using (hasSum_sum (s := Finset.univ) (fun b _ => one b))

end Brualdi

namespace Brualdi

/-- Any countable-row transportation matrix satisfies the cut inequality,
and equality holds precisely when the opposite crossing block vanishes. -/
theorem cutNecessary {κ : Type*} [Fintype κ] (A : ℕ → κ → ℝ) (r : ℕ → ℝ) (s : κ → ℝ)
    (hr : Summable r) (hn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = r i)
    (hcol : ∀ j, HasSum (fun i => A i j) (s j))
    (K : Set ℕ) (L : Finset κ) (hzero : ∀ i ∈ K, ∀ j ∉ L, A i j = 0) :
    (∑' i : K, r i) ≤ ∑ j ∈ L, s j ∧
    ((∑' i : K, r i) = ∑ j ∈ L, s j ↔ ∀ i ∉ K, ∀ j ∈ L, A i j = 0) := by
  classical
  let f := K.indicator r
  let g := fun i => ∑ j ∈ L, A i j
  have hf : HasSum f (∑' i : K, r i) :=
    hasSum_subtype_iff_indicator.mp (hr.subtype (· ∈ K)).hasSum
  have hg : HasSum g (∑ j ∈ L, s j) := hasSum_sum (fun j _ => hcol j)
  have inside (i : ℕ) (hi : i ∈ K) : f i = g i := by
    rw [show f i = r i from Set.indicator_of_mem hi _, ← hrow i]
    exact (Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => hzero i hi j hj)).symm
  have outside (i : ℕ) (hi : i ∉ K) : f i = 0 := Set.indicator_of_notMem hi _
  have hle : f ≤ g := by
    intro i
    by_cases hi : i ∈ K
    · exact (inside i hi).le
    · rw [outside i hi]
      exact Finset.sum_nonneg (fun j _ => hn i j)
  refine ⟨hasSum_le hle hf hg, ⟨?_, ?_⟩⟩
  · intro heq i hi j hj
    by_contra h
    have hp := lt_of_le_of_ne (hn i j) (Ne.symm h)
    have hlt : f i < g i := by
      rw [outside i hi]
      exact hp.trans_le (Finset.single_le_sum (fun j _ => hn i j) hj)
    exact (hasSum_lt hle hlt hf hg).ne heq
  · intro hz
    have eq : f = g := by
      funext i
      by_cases hi : i ∈ K
      · exact inside i hi
      · rw [outside i hi]
        exact (Finset.sum_eq_zero (fun j hj => hz i hi j hj)).symm
    exact (eq ▸ hf : HasSum g _).unique hg

end Brualdi

namespace Brualdi

/-- The mass of any collection of row classes is the sum of its class margins. -/
theorem mass_union {β : Type*} [DecidableEq β] (g : ℕ → β) (r : ℕ → ℝ) (R : β → ℝ)
    (hgroup : ∀ b, HasSum (fun i => if g i = b then r i else 0) (R b))
    (T : Finset β) : (∑' i : {i : ℕ | g i ∈ T}, r i) = ∑ b ∈ T, R b := by
  classical
  have h := hasSum_sum (s := T) (fun b _ => hgroup b)
  have fun_eq : (fun i => ∑ b ∈ T, if g i = b then r i else 0) =
      ({i : ℕ | g i ∈ T} : Set ℕ).indicator r := by
    funext i
    simp [Set.indicator]
  rw [fun_eq] at h
  exact (hasSum_subtype_iff_indicator.mpr h).tsum_eq

/-- Pull a finite cut back to all rows in its classes and use surjectivity to
detect the opposite block in either direction. -/
theorem transferCuts {β κ : Type*} [DecidableEq β]
    (g : ℕ → β) (hg : Function.Surjective g) (r : ℕ → ℝ) (R : β → ℝ) (s : κ → ℝ)
    (W : β → κ → Prop)
    (hgroup : ∀ b, HasSum (fun i => if g i = b then r i else 0) (R b))
    (hcut : ∀ (K : Set ℕ) (L : Finset κ), (∀ i ∈ K, ∀ j ∉ L, ¬ W (g i) j) →
      (∑' i : K, r i) ≤ ∑ j ∈ L, s j ∧
      ((∑' i : K, r i) = ∑ j ∈ L, s j ↔ ∀ i ∉ K, ∀ j ∈ L, ¬ W (g i) j))
    (T : Finset β) (L : Finset κ) (hz : ∀ b ∈ T, ∀ j ∉ L, ¬ W b j) :
    (∑ b ∈ T, R b) ≤ ∑ j ∈ L, s j ∧
      ((∑ b ∈ T, R b) = ∑ j ∈ L, s j ↔ ∀ b ∉ T, ∀ j ∈ L, ¬ W b j) := by
  have h := hcut {i | g i ∈ T} L (fun i hi => hz (g i) hi)
  rw [mass_union g r R hgroup T] at h
  refine ⟨h.1, h.2.trans ⟨?_, ?_⟩⟩
  · intro hp b hb
    obtain ⟨i, rfl⟩ := hg b
    exact hp i hb
  · intro hp i hi
    exact hp _ hi

end Brualdi

namespace Brualdi

/-- The sufficiency direction of the finite transportation theorem, for exact support. -/
def FiniteBrualdi : Prop :=
  ∀ (β : Type) [Fintype β] (n : ℕ) (R : β → ℝ) (s : Fin n → ℝ) (W : β → Fin n → Prop),
    (∀ b, 0 < R b) → (∀ j, 0 < s j) → (∑ b, R b) = 1 → (∑ j, s j) = 1 →
    (∀ (T : Finset β) (L : Finset (Fin n)), (∀ b ∈ T, ∀ j ∉ L, ¬ W b j) →
      (∑ b ∈ T, R b) ≤ ∑ j ∈ L, s j ∧
      ((∑ b ∈ T, R b) = ∑ j ∈ L, s j ↔ ∀ b ∉ T, ∀ j ∈ L, ¬ W b j)) →
    ∃ B : β → Fin n → ℝ, (∀ b j, 0 ≤ B b j) ∧ (∀ b j, 0 < B b j ↔ W b j) ∧
      (∀ b, ∑ j, B b j = R b) ∧ (∀ j, ∑ b, B b j = s j)

theorem countable_of_finite (hf : FiniteBrualdi) :
    ∀ (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop),
    (∀ i, 0 < r i) → (∀ j, 0 < s j) → HasSum r 1 → (∑ j, s j) = 1 →
    ((∃ A : Matrix ℕ (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 < A i j ↔ W i j) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, HasSum (fun i => A i j) (s j))) ↔
      OMA.S_mo_283744.supportCondition r s W) := by
  classical
  intro n r s W hr hs hrSum hsSum
  constructor
  · rintro ⟨A, hn, hp, hrow, hcol⟩ K L hz
    have zero (i j) : A i j = 0 ↔ ¬ W i j := by
      rw [← hp]
      exact ⟨fun h => by simp [h], fun h => le_antisymm (le_of_not_gt h) (hn _ _)⟩
    obtain ⟨hle, heq⟩ := cutNecessary A r s hrSum.summable hn hrow hcol K L
      (fun i hi j hj => (zero i j).mpr (hz i hi j hj))
    exact ⟨hle, heq.trans ⟨fun h i hi j hj => (zero i j).mp (h i hi j hj),
      fun h i hi j hj => (zero i j).mpr (h i hi j hj)⟩⟩
  · intro cut
    let tag (i : ℕ) := Finset.univ.filter (fun j => W i j)
    let β := Set.range tag
    let _ : Fintype β := Fintype.ofFinite β
    let g (i : ℕ) : β := ⟨tag i, i, rfl⟩
    have onto : Function.Surjective g := by
      rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩
    let pattern (b : β) (j : Fin n) := j ∈ b.val
    have mem_iff (i j) : pattern (g i) j ↔ W i j := by simp [pattern, g, tag]
    let R (b : β) : ℝ := ∑' i, if g i = b then r i else 0
    have nonneg (b : β) (i : ℕ) : 0 ≤ (if g i = b then r i else 0) := by
      split <;> first | exact (hr i).le | exact le_rfl
    have summable (b : β) : Summable (fun i => if g i = b then r i else 0) := by
      apply Summable.of_nonneg_of_le (nonneg b) _ hrSum.summable
      intro i
      split <;> first | exact le_rfl | exact (hr i).le
    have groupSum (b : β) : HasSum (fun i => if g i = b then r i else 0) (R b) :=
      (summable b).hasSum
    have pos (b : β) : 0 < R b := by
      obtain ⟨i, hi⟩ := onto b
      apply (summable b).tsum_pos (nonneg b) i
      simpa [hi] using hr i
    have total : (∑ b, R b) = 1 := by
      have allGroups : HasSum r (∑ b, R b) := by
        simpa using hasSum_sum (s := Finset.univ) (fun b _ => groupSum b)
      exact allGroups.unique hrSum
    have cut' : ∀ (K : Set ℕ) (L : Finset (Fin n)),
        (∀ i ∈ K, ∀ j ∉ L, ¬ pattern (g i) j) →
        (∑' i : K, r i) ≤ ∑ j ∈ L, s j ∧
        ((∑' i : K, r i) = ∑ j ∈ L, s j ↔ ∀ i ∉ K, ∀ j ∈ L, ¬ pattern (g i) j) := by
      simpa only [mem_iff, OMA.S_mo_283744.supportCondition, OMA.S_mo_283744.rowMass] using cut
    obtain ⟨B, hn, hp, hrow, hcol⟩ := hf β n R s pattern pos hs total hsSum
      (transferCuts g onto r R s pattern groupSum cut')
    obtain ⟨A, hA, hpos, hrowA, hcolA⟩ := expandRows g r R s B hr pos groupSum hn hrow hcol
    exact ⟨A, hA, fun i j => (hpos i j).trans ((hp _ j).trans (mem_iff i j)), hrowA, hcolA⟩

end Brualdi

namespace FiniteTransport
open Finset Set
variable {I J : Type} [Fintype I] [Fintype J]

def Feasible (R : I → ℝ) (W : I → J → Prop) (B : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ B i j) ∧ (∀ i j, ¬ W i j → B i j = 0) ∧ ∀ i, ∑ j, B i j = R i

def err (s : J → ℝ) (B : I → J → ℝ) (j : J) := ∑ i, B i j - s j
def energy (s : J → ℝ) (B : I → J → ℝ) := ∑ j, err s B j ^ 2

private theorem closedForall {X : Type*} {A : Sort*} [TopologicalSpace X] {P : A → X → Prop}
    (h : ∀ a, IsClosed {x | P a x}) : IsClosed {x | ∀ a, P a x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

theorem minimizer (R : I → ℝ) (s : J → ℝ) (W : I → J → Prop)
    (hR : ∀ i, 0 ≤ R i) (hW : ∀ i, ∃ j, W i j) :
    ∃ B, Feasible R W B ∧ ∀ C, Feasible R W C → energy s B ≤ energy s C := by
  classical
  let S := {B : I → J → ℝ | Feasible R W B}
  have closedS : IsClosed S := by
    unfold S Feasible
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact closedForall (fun i => closedForall (fun j => isClosed_le continuous_const (by fun_prop)))
    · exact closedForall (fun i => closedForall (fun j => closedForall
        (fun _ => isClosed_eq (by fun_prop) continuous_const)))
    · exact closedForall (fun i => isClosed_eq (by fun_prop) continuous_const)
  have incl : S ⊆ Set.Icc (0 : I → J → ℝ) (fun i _ => R i) := by
    intro B hB
    refine ⟨hB.1,fun i j => ?_⟩
    change B i j ≤ R i
    rw [← hB.2.2 i]
    exact single_le_sum (fun k _ => hB.1 i k) (mem_univ j)
  choose pick allowed using hW
  have nonemptyS : S.Nonempty := by
    refine ⟨fun i j => if pick i = j then R i else 0,?_,?_,?_⟩
    · intro i j; dsimp only; split_ifs <;> simp [hR]
    · intro i j hn; dsimp only; rw [if_neg]; rintro rfl; exact hn (allowed i)
    · intro i; simp
  have cont : Continuous (energy (I := I) s) := by unfold energy err; fun_prop
  exact (isCompact_Icc.of_isClosed_subset closedS incl).exists_isMinOn nonemptyS cont.continuousOn

theorem move_error (R : I → ℝ) (s : J → ℝ) (W : I → J → Prop)
    {B : I → J → ℝ} (hb : Feasible R W B)
    (best : ∀ C, Feasible R W C → energy s B ≤ energy s C)
    (i : I) (j k : J) (pos : 0 < B i j) (ok : W i k) : err s B j ≤ err s B k := by
  classical
  by_contra! h
  have ne : j ≠ k := fun e => (ne_of_lt h) (e ▸ rfl)
  let t := min (B i j) ((err s B j - err s B k)/2)
  have ht : 0 < t := lt_min pos (by linarith)
  have htj : t ≤ B i j := min_le_left _ _
  have htgap : t ≤ (err s B j - err s B k)/2 := min_le_right _ _
  let a (l : J) := (if l = k then t else 0) - (if l = j then t else 0)
  let C (r : I) (l : J) := B r l + (if r = i then a l else 0)
  have feas : Feasible R W C := by
    refine ⟨?_,?_,?_⟩
    · intro r l
      have bn := hb.1 r l
      by_cases hr : r = i <;> by_cases hj : l = j <;> by_cases hk : l = k <;>
        simp_all [C,a] ; linarith
    · intro r l hn
      have zero := hb.2.1 r l hn
      by_cases hr : r = i <;> by_cases hj : l = j <;> by_cases hk : l = k <;>
        simp_all [C,a]
    · intro r
      by_cases e : r = i <;> simp [C,e,a,Finset.sum_add_distrib,Finset.sum_sub_distrib,hb.2.2]
  have changeErr (l : J) : err s C l = err s B l + a l := by
    simp [C,err,Finset.sum_add_distrib]; ring
  have delta (l : J) : err s C l ^ 2 - err s B l ^ 2 =
      (if l=k then 2*err s B k*t+t^2 else 0) +
      (if l=j then -2*err s B j*t+t^2 else 0) := by
    rw [changeErr]
    by_cases hj : l=j <;> by_cases hk : l=k <;> simp_all [a] <;> ring
  have lower := sub_nonneg.mpr (best C feas)
  unfold energy at lower
  rw [← Finset.sum_sub_distrib] at lower
  simp only [delta,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at lower
  nlinarith [mul_pos ht (show 0 < err s B j - err s B k - t by linarith)]
end FiniteTransport

namespace FiniteTransport
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

theorem cut_mass (B : I → J → ℝ) (T : Finset I) (L : Finset J)
    (out : ∀ i ∈ T, ∀ j ∉ L, B i j = 0)
    (inc : ∀ i ∉ T, ∀ j ∈ L, B i j = 0) :
    (∑ i ∈ T, ∑ j, B i j) = ∑ j ∈ L, ∑ i, B i j := by
  classical
  calc
    _ = ∑ i ∈ T, ∑ j ∈ L, B i j := by
      apply Finset.sum_congr rfl; intro i hi
      exact (Finset.sum_subset (Finset.subset_univ L) (fun j _ hn => out i hi j hn)).symm
    _ = ∑ j ∈ L, ∑ i ∈ T, B i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro j hj
      exact Finset.sum_subset (Finset.subset_univ T) (fun i _ hn => inc i hn j hj)

theorem weak_transport (R : I → ℝ) (s : J → ℝ) (W : I → J → Prop)
    (hR : ∀ i, 0 ≤ R i) (hW : ∀ i, ∃ j, W i j) (total : ∑ i, R i = ∑ j, s j)
    (cut : ∀ (T : Finset I) (L : Finset J), (∀ i ∈ T, ∀ j ∉ L, ¬ W i j) →
      ∑ i ∈ T, R i ≤ ∑ j ∈ L, s j) :
    ∃ B, Feasible R W B ∧ ∀ j, ∑ i, B i j = s j := by
  classical
  obtain ⟨B,hB,best⟩ := minimizer R s W hR hW
  let L : Finset J := univ.filter (fun j => 0 < err s B j)
  let T : Finset I := univ.filter (fun i => ∃ j ∈ L, 0 < B i j)
  have noOut : ∀ i ∈ T, ∀ k ∉ L, ¬ W i k := by
    intro i hi k hk ok
    obtain ⟨j,hj,pos⟩ := (mem_filter.mp hi).2
    exact hk (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2
      (move_error R s W hB best i j k pos ok)⟩)
  have eq := cut_mass B T L (fun i hi j hj => hB.2.1 i j (noOut i hi j hj)) (by
    intro i hi j hj
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,j,hj,lt_of_le_of_ne (hB.1 i j) (Ne.symm hn)⟩))
  simp only [hB.2.2] at eq
  have cap := cut T L noOut
  have none (j : J) : err s B j ≤ 0 := by
    by_contra! h
    have pos : 0 < ∑ k ∈ L, err s B k :=
      Finset.sum_pos (fun k hk => (mem_filter.mp hk).2) ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp only [err,Finset.sum_sub_distrib] at pos
    linarith
  have sumzero : ∑ j, err s B j = 0 := by
    simp only [err,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [hB.2.2,total,sub_self]
  refine ⟨B,hB,fun j => sub_eq_zero.mp ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => none k)).mp sumzero j (mem_univ j)
end FiniteTransport

open scoped Topology
namespace FiniteTransport
open Finset Filter
theorem finite_exact : Brualdi.FiniteBrualdi := by
  classical
  intro I _ n R s W hR _ htot stot cut
  let D (i : I) (j : Fin n) : ℝ := if W i j then 1 else 0
  let u (i : I) : ℝ := ∑ j, D i j
  let v (j : Fin n) : ℝ := ∑ i, D i j
  have totalD : ∑ i, u i = ∑ j, v j := Finset.sum_comm
  have allowed (i : I) : ∃ j, W i j := by
    by_contra! h
    have q := (cut {i} ∅ (by simpa using h)).1
    simp at q
    linarith [hR i]
  have posR (i : I) : ∀ᶠ e : ℝ in 𝓝 0, 0 < R i - e * u i := by
    apply ContinuousAt.eventually_lt (f := fun _ : ℝ => 0) (g := fun e => R i - e*u i)
      (by fun_prop) (by fun_prop)
    simpa using hR i
  have residual (T : Finset I) (L : Finset (Fin n)) :
      ∀ᶠ e : ℝ in 𝓝 0, (∀ i ∈ T, ∀ j ∉ L, ¬ W i j) →
        ∑ i ∈ T, (R i - e*u i) ≤ ∑ j ∈ L, (s j - e*v j) := by
    by_cases closed : ∀ i ∈ T, ∀ j ∉ L, ¬ W i j
    · obtain ⟨le,iff⟩ := cut T L closed
      rcases le.eq_or_lt with he|hl
      · have eqD := cut_mass D T L
          (fun i hi j hj => if_neg (closed i hi j hj))
          (fun i hi j hj => if_neg (iff.mp he i hi j hj))
        exact Eventually.of_forall (fun e _ => by
          simp only [Finset.sum_sub_distrib,← Finset.mul_sum,he]
          exact le_of_eq (by change _ - e*(∑ i ∈ T, ∑ j, D i j) = _; rw [eqD]))
      · have lt : ∀ᶠ e : ℝ in 𝓝 0, (∑ i ∈ T, R i) - e*(∑ i ∈ T, u i) <
            (∑ j ∈ L, s j) - e*(∑ j ∈ L, v j) := by
          apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
          simpa using hl
        filter_upwards [lt] with e h _
        simpa [Finset.sum_sub_distrib,← Finset.mul_sum] using h.le
    · exact Eventually.of_forall (fun _ hc => False.elim (closed hc))
  have okR := (Filter.eventually_all.mpr posR).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have okC := (Filter.eventually_all.mpr (fun T => Filter.eventually_all.mpr (residual T))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hePos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hre,hce⟩ := (hePos.and (okR.and okC)).exists
  have total : ∑ i, (R i-e*u i) = ∑ j, (s j-e*v j) := by
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,htot,stot,totalD]
  obtain ⟨B,hB,cols⟩ := weak_transport (fun i => R i-e*u i) (fun j => s j-e*v j) W
    (fun i => (hre i).le) allowed total hce
  refine ⟨fun i j => B i j + e*D i j,?_,?_,?_,?_⟩
  · intro i j
    by_cases w : W i j <;> simp [D,w] <;> linarith [hB.1 i j]
  · intro i j
    by_cases w : W i j
    · simp [D,w]; linarith [hB.1 i j]
    · simp [D,w,hB.2.1 i j w]
  · intro i
    simp [Finset.sum_add_distrib,← Finset.mul_sum,hB.2.2,u]
  · intro j
    simp [Finset.sum_add_distrib,← Finset.mul_sum,cols,v]
end FiniteTransport

theorem OMA.solution : type_of% @OMA.S_mo_283744.main :=
  Brualdi.countable_of_finite FiniteTransport.finite_exact
