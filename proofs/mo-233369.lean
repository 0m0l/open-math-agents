import OMAStatements.S_mo_233369
import Mathlib

-- Credit: @Halldon
-- Problem: https://mathoverflow.net/questions/233369

/-!
# Two rows of a continuous-time Markov chain can coincide

The state space is countably infinite. Start with a smooth function
that equals one at time zero and vanishes after time one. Successive
errors of dyadic forward differences, sampled on their own grids,
give an infinite signed system with summable jump flux. Subtracting
multiples of the first coordinate puts the initial data on a single
state, and exponential damping gives the required row bounds.

Use two sheets to represent the signs. For the resulting rates, take
matrix exponentials killed outside finite sets. They increase with the
sets, giving a sub-Markov semigroup. A cemetery state accounts for
any missing mass. Testing the signed trajectory against the finite
backward equations shows that the two starting states give identical
distributions at time one. No uniqueness theorem for infinite
unbounded generators is needed.
-/

open Finset Filter Topology OMA.S_mo_233369
namespace Coalescence

/-- Sub-Markov rate matrix, written in the convention of row measures. -/
structure Rates {I : Type} (Q : I → I → ℝ) : Prop where
  off : ∀ i j, i ≠ j → 0 ≤ Q i j
  rows : ∀ E : Finset I, ∀ i ∈ E, ∑ j ∈ E, Q i j ≤ 0

/-- Semigroups killed on leaving E and extended by zero outside E. -/
structure Killed {I : Type} [DecidableEq I] (Q : I → I → ℝ)
    (P : Finset I → ℝ → I → I → ℝ) : Prop where
  zero : ∀ E t i j, i ∉ E ∨ j ∉ E → P E t i j = 0
  nonneg : ∀ E t, 0 ≤ t → ∀ i j, 0 ≤ P E t i j
  le_one : ∀ E t, 0 ≤ t → ∀ i j, P E t i j ≤ 1
  rows : ∀ E t, 0 ≤ t → ∀ i, ∑ j ∈ E, P E t i j ≤ 1
  initial : ∀ E, ∀ i ∈ E, ∀ j, P E 0 i j = if i = j then 1 else 0
  add : ∀ E s t, 0 ≤ s → 0 ≤ t → ∀ i j,
    P E (s+t) i j = ∑ k ∈ E, P E s i k * P E t k j
  deriv : ∀ E t, ∀ i ∈ E, ∀ j,
    HasDerivAt (fun u => P E u i j) (∑ k ∈ E, Q i k * P E t k j) t
  mono : ∀ E F, E ⊆ F → ∀ t, 0 ≤ t → ∀ i j, P E t i j ≤ P F t i j

def FiniteLemma : Prop := ∀ (I : Type) [DecidableEq I] (Q : I → I → ℝ), Rates Q →
    ∃ P, Killed Q P

def CompleteLemma : Prop := ∀ (I : Type) [DecidableEq I] [Countable I]
    (Q : I → I → ℝ) (P : Finset I → ℝ → I → I → ℝ), Killed Q P →
    ∃ R : ℝ → Option I → Option I → ℝ, IsTransitionFunction R ∧
      ∀ t, 0 ≤ t → ∀ i j, Tendsto (fun E => P E t i j) atTop (𝓝 (R t (some i) (some j)))

/-- Signed continuous-time orbit with summable envelope for the jump flux. -/
structure Orbit (I : Type) [DecidableEq I] where
  a : I
  r : I → ℝ
  A : I → I → ℝ
  f : ℝ → I → ℝ
  g : ℝ → I → ℝ
  u : I → ℝ
  rate : ∀ i, 0 ≤ r i
  rows : ∀ i (E : Finset I), ∑ j ∈ E, |A i j| ≤ r i
  bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |f t i| * r i ≤ u i
  summable : Summable u
  init : ∀ i, f 0 i = if a = i then 1 else 0
  last : ∀ i, f 1 i = 0
  deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, HasDerivAt (fun s => f s i) (g t i) t
  equation : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j,
    HasSum (fun i => f t i * A i j) (g t j + r j * f t j)

def OrbitLemma : Prop := Nonempty (Orbit (ℕ × ℕ))

namespace FiniteCore
open scoped Matrix.Norms.Operator
open NormedSpace
noncomputable section
variable {I : Type} [DecidableEq I]

section MatrixLemmas
variable {J : Type} [Fintype J] [DecidableEq J]

def entry (i j : J) : (Matrix J J ℝ) →L[ℝ] ℝ :=
  ⟨Matrix.entryLinearMap ℝ ℝ i j, by
    exact continuous_apply_apply (ρ := fun _ _ => ℝ) i j⟩

lemma dexpL (M : (Matrix J J ℝ)) (i j : J) (t : ℝ) :
    HasDerivAt (fun u => exp (u • M) i j) ((M * exp (t • M)) i j) t :=
  (entry i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)

lemma dexpR (M : (Matrix J J ℝ)) (i j : J) (t : ℝ) :
    HasDerivAt (fun u => exp (u • M) i j) ((exp (t • M) * M) i j) t :=
  (entry i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const M t)

lemma pos_exp (M : (Matrix J J ℝ)) (h : ∀ i j, 0 ≤ M i j) (i j : J) : 0 ≤ exp M i j := by
  have hp (n : ℕ) (i j : J) : 0 ≤ (M ^ n) i j := by
    induction n generalizing j with
    | zero =>
      rw [pow_zero,Matrix.one_apply]
      split <;> simp
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih k) (h k j)
  have hsum := (entry i j).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) M)
  apply HasSum.nonneg _ hsum
  intro n
  change 0 ≤ (↑n.factorial : ℝ)⁻¹ * (M ^ n) i j
  exact mul_nonneg (by positivity) (hp _ _ _)

lemma off_exp (M : (Matrix J J ℝ)) (h : ∀ i j, i ≠ j → 0 ≤ M i j) (i j : J) : 0 ≤ exp M i j := by
  obtain ⟨a,_,hmin⟩ := exists_min_image univ (fun x => M x x) ⟨i,mem_univ i⟩
  let c := M a a
  let B : (Matrix J J ℝ) := M - c • (1 : (Matrix J J ℝ))
  have hn : ∀ k l, 0 ≤ B k l := by
    intro k l
    simp only [B,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    by_cases e : k = l
    · subst l
      simpa [c] using sub_nonneg.mpr (hmin k (mem_univ k))
    · simpa [e] using h k l e
  have hs : exp (c • (1 : (Matrix J J ℝ))) = Real.exp c • (1 : (Matrix J J ℝ)) := by
    have H := (algebraMap_exp_comm (𝔸 := (Matrix J J ℝ)) c).symm
    simp only [Algebra.algebraMap_eq_smul_one] at H
    rw [Real.exp_eq_exp_ℝ]
    exact H
  have he : exp M = Real.exp c • exp B := by
    calc
      _ = exp (c • (1 : (Matrix J J ℝ)) + B) := by rw [show c • (1 : (Matrix J J ℝ)) + B = M from add_sub_cancel _ _]
      _ = _ := by rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
        hs,smul_mul_assoc,one_mul]
  rw [he,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (pos_exp B hn i j)
end MatrixLemmas


variable (Q : I → I → ℝ)
def generator (E : Finset I) : Matrix (↥E) (↥E) ℝ := Matrix.of fun i j => Q i j

def ker (E : Finset I) (t : ℝ) (i j : I) : ℝ :=
  if hi : i ∈ E then
    if hj : j ∈ E then
      exp (t • generator Q E) ⟨i,hi⟩ ⟨j,hj⟩
    else 0
  else 0

variable {E : Finset I} {i j : I}

lemma ker_eq (hi : i ∈ E) (hj : j ∈ E) (t : ℝ) :
    ker Q E t i j = exp (t • generator Q E) ⟨i,hi⟩ ⟨j,hj⟩ := by
  simp only [ker,dif_pos hi,dif_pos hj]

lemma zero (E : Finset I) (t : ℝ) (i j : I) (h : i ∉ E ∨ j ∉ E) : ker Q E t i j = 0 := by
  rcases h with h | h <;> simp [ker,h]

lemma nonneg (hQ : Rates Q) (E : Finset I) (t : ℝ) (ht : 0 ≤ t) (i j : I) :
    0 ≤ ker Q E t i j := by
  unfold ker
  split
  · split
    · apply off_exp
      exact fun x y h => mul_nonneg ht (hQ.off _ _ (fun h' => h (Subtype.ext h')))
    · exact le_rfl
  · exact le_rfl

lemma initial (E : Finset I) (i : I) (hi : i ∈ E) (j : I) :
    ker Q E 0 i j = if i = j then 1 else 0 := by
  by_cases hj : j ∈ E
  · rw [ker_eq Q hi hj,zero_smul,exp_zero,Matrix.one_apply]
    simp
  · rw [zero Q E _ i j (Or.inr hj),if_neg (by rintro rfl; contradiction)]

lemma add (E : Finset I) (s t : ℝ) (i j : I) :
    ker Q E (s+t) i j = ∑ k ∈ E, ker Q E s i k * ker Q E t k j := by
  by_cases hi : i ∈ E
  · by_cases hj : j ∈ E
    · rw [ker_eq Q hi hj,add_smul,Matrix.exp_add_of_commute _ _
        (((Commute.refl _).smul_left s).smul_right t),Matrix.mul_apply,
        E.sum_subtype (p := fun x => x ∈ E) (fun _ => Iff.rfl)]
      exact sum_congr rfl fun k _ => by rw [ker_eq Q hi k.property,ker_eq Q k.property hj]
    · simp only [zero Q _ _ _ _ (Or.inr hj),mul_zero,sum_const_zero]
  · simp only [zero Q _ _ _ _ (Or.inl hi),zero_mul,sum_const_zero]

lemma left (E : Finset I) (t : ℝ) (i : I) (hi : i ∈ E) (j : I) :
    HasDerivAt (fun u => ker Q E u i j) (∑ k ∈ E, Q i k * ker Q E t k j) t := by
  by_cases hj : j ∈ E
  · have hd := dexpL (generator Q E) ⟨i,hi⟩ ⟨j,hj⟩ t
    rw [Matrix.mul_apply] at hd
    simp only [ker_eq Q hi hj, E.sum_subtype (p := fun x => x ∈ E) (fun _ => Iff.rfl)]
    convert hd using 1
    exact sum_congr rfl fun k _ => by rw [ker_eq Q k.property hj]; rfl
  · simp only [zero Q _ _ _ _ (Or.inr hj),mul_zero,sum_const_zero]
    exact hasDerivAt_const _ _


lemma right (E : Finset I) (t : ℝ) (i : I) (hi : i ∈ E) (j : I) (hj : j ∈ E) :
    HasDerivAt (fun u => ker Q E u i j) (∑ k ∈ E, ker Q E t i k * Q k j) t := by
  have hd := dexpR (generator Q E) ⟨i,hi⟩ ⟨j,hj⟩ t
  rw [Matrix.mul_apply] at hd
  simp only [ker_eq Q hi hj, E.sum_subtype (p := fun x => x ∈ E) (fun _ => Iff.rfl)]
  convert hd using 1
  exact sum_congr rfl fun k _ => by rw [ker_eq Q hi k.property]; rfl

lemma decreases {T : ℝ} (ht : 0 ≤ T) {f g : ℝ → ℝ}
    (h : ∀ u, HasDerivAt f (g u) u) (hg : ∀ u, 0 ≤ u → u ≤ T → g u ≤ 0) :
    f T ≤ f 0 := by
  have ha : AntitoneOn f (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    · exact fun x _ => (h x).hasDerivWithinAt
    · exact fun x hx => hg x (interior_subset hx).1 (interior_subset hx).2
  exact ha ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

lemma rows (hQ : Rates Q) (E : Finset I) (t : ℝ) (ht : 0 ≤ t) (i : I) :
    ∑ j ∈ E, ker Q E t i j ≤ 1 := by
  by_cases hi : i ∈ E
  · have hd (u : ℝ) : HasDerivAt (fun s => ∑ j ∈ E, ker Q E s i j)
        (∑ j ∈ E, ∑ k ∈ E, ker Q E u i k * Q k j) u :=
      HasDerivAt.fun_sum (fun j hj => right Q E u i hi j hj)
    refine le_trans (decreases ht hd ?_) ?_
    · intro u hu _
      rw [sum_comm]
      refine sum_nonpos fun k hk => ?_
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (nonneg Q hQ _ u hu _ _) (hQ.rows E k hk)
    · simp [initial Q E i hi,hi]
  · simp only [zero Q _ _ _ _ (Or.inl hi),sum_const_zero,zero_le_one]

lemma le_one (hQ : Rates Q) (E : Finset I) (t : ℝ) (ht : 0 ≤ t) (i j : I) :
    ker Q E t i j ≤ 1 := by
  by_cases hj : j ∈ E
  · exact le_trans (single_le_sum (f := ker Q E t i) (fun k _ => nonneg Q hQ _ t ht i k) hj)
      (rows Q hQ E t ht i)
  · rw [zero Q _ _ _ _ (Or.inr hj)]
    exact zero_le_one


lemma mono (hQ : Rates Q) (E F : Finset I) (h : E ⊆ F) (T : ℝ)
    (ht : 0 ≤ T) (i j : I) : ker Q E T i j ≤ ker Q F T i j := by
  by_cases hi : i ∈ E
  swap
  · rw [zero Q _ _ _ _ (Or.inl hi)]
    exact nonneg Q hQ F T ht i j
  by_cases hj : j ∈ E
  swap
  · rw [zero Q _ _ _ _ (Or.inr hj)]
    exact nonneg Q hQ F T ht i j
  let R := fun (u : ℝ) k => ∑ x ∈ E, ker Q E u i x * Q x k
  let L := fun (u : ℝ) k => ∑ x ∈ F, Q k x * ker Q F (T-u) x j
  let f := fun (u : ℝ) => ∑ k ∈ E, ker Q E u i k * ker Q F (T-u) k j
  let g := fun (u : ℝ) => ∑ k ∈ E, (R u k * ker Q F (T-u) k j - ker Q E u i k * L u k)
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    apply HasDerivAt.fun_sum
    intro k hk
    have h₁ := right Q E u i hi k hk
    have h₂ : HasDerivAt (fun s => ker Q F (T-s) k j) (-(L u k)) u := by
      simpa [Function.comp_def,L] using (left Q F (T-u) k (h hk) j).scomp u
        ((hasDerivAt_id' u).const_sub T)
    simpa [R,sub_eq_add_neg] using h₁.fun_mul h₂
  have hg (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ T) : g u ≤ 0 := by
    unfold g
    rw [sum_sub_distrib,sub_nonpos]
    simp only [R,sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nonneg Q hQ E u hu i k)
    refine sum_le_sum_of_subset_of_nonneg h ?_
    intro x _ hx
    exact mul_nonneg (hQ.off k x (by rintro rfl; contradiction))
      (nonneg Q hQ F _ (sub_nonneg.mpr hu') x j)
  have il : f T = ker Q E T i j := by
    unfold f
    rw [sum_eq_single_of_mem j hj]
    · simp [initial Q F j (h hj)]
    intro k hk hn
    simp [initial Q F k (h hk),hn]
  have ir : f 0 = ker Q F T i j := by
    unfold f
    rw [sum_eq_single_of_mem i hi]
    · simp [initial Q E i hi]
    intro k hk hn
    simp [initial Q E i hi,hn.symm]
  rw [← il,← ir]
  exact decreases ht hd hg

end
end FiniteCore

theorem finiteKernels : FiniteLemma := by
  intro I inst Q hQ
  exact ⟨FiniteCore.ker Q,FiniteCore.zero Q,FiniteCore.nonneg Q hQ,FiniteCore.le_one Q hQ,
    FiniteCore.rows Q hQ,FiniteCore.initial Q,fun E s t _ _ => FiniteCore.add Q E s t,
    FiniteCore.left Q,FiniteCore.mono Q hQ⟩



namespace Completion

variable {I : Type} [DecidableEq I] {Q : I → I → ℝ}
    {P : Finset I → ℝ → I → I → ℝ}

noncomputable def core (P : Finset I → ℝ → I → I → ℝ) (t : ℝ) (i j : I) : ℝ :=
  ⨆ E : Finset I, P E t i j

lemma bdd (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    BddAbove (Set.range fun E => P E t i j) :=
  ⟨1,by rintro _ ⟨E,rfl⟩; exact h.le_one E t ht i j⟩

lemma tends (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    Tendsto (fun E => P E t i j) atTop (𝓝 (core P t i j)) :=
  tendsto_atTop_ciSup (fun E F hef => h.mono E F hef t ht i j) (bdd h ht i j)

lemma le_core (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (E : Finset I) (i j : I) :
    P E t i j ≤ core P t i j :=
  le_ciSup (bdd h ht i j) E

lemma core_nonneg (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    0 ≤ core P t i j :=
  (h.nonneg ∅ t ht i j).trans (le_core h ht ∅ i j)

lemma core_le_one (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    core P t i j ≤ 1 :=
  ciSup_le fun E => h.le_one E t ht i j

lemma core_rows (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i : I) (F : Finset I) :
    ∑ j ∈ F, core P t i j ≤ 1 := by
  have hl : Tendsto (fun E => ∑ j ∈ F, P E t i j) atTop (𝓝 (∑ j ∈ F, core P t i j)) :=
    tendsto_finsetSum _ fun j _ => tends h ht i j
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop F] with E he
  exact (sum_le_sum_of_subset_of_nonneg he (fun j _ _ => h.nonneg E t ht i j)).trans
    (h.rows E t ht i)

lemma core_summable (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    Summable (core P t i) :=
  summable_of_sum_le (core_nonneg h ht i) (core_rows h ht i)

lemma core_sum_le (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    ∑' j, core P t i j ≤ 1 :=
  Real.tsum_le_of_sum_le (core_nonneg h ht i) (core_rows h ht i)

lemma core_initial (h : Killed Q P) (i j : I) :
    core P 0 i j = if i = j then 1 else 0 := by
  apply tendsto_nhds_unique (tends h le_rfl i j)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with E he
  exact (h.initial E i (he (mem_singleton_self _)) j).symm

lemma core_standard (h : Killed Q P) (i : I) :
    Tendsto (fun t => core P t i i) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun t => P {i} t i i) (𝓝[>] 0) (𝓝 (P {i} 0 i i)) :=
    (h.deriv {i} 0 i (mem_singleton_self _) i).continuousAt.continuousWithinAt
  rw [h.initial {i} i (mem_singleton_self _) i,if_pos rfl] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_core h (le_of_lt ht) {i} i i
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact core_le_one h (le_of_lt ht) i i

lemma core_add (h : Killed Q P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : I) :
    core P (s+t) i j = ∑' k, core P s i k * core P t k j := by
  let f := fun E k => P E s i k * P E t k j
  have hlim : ∀ k, Tendsto (fun E => f E k) atTop (𝓝 (core P s i k * core P t k j)) :=
    fun k => (tends h hs i k).mul (tends h ht k j)
  have hbound : ∀ᶠ E in atTop, ∀ k, ‖f E k‖ ≤ core P s i k := by
    apply Eventually.of_forall
    intro E k
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f E k from
      mul_nonneg (h.nonneg _ _ hs _ _) (h.nonneg _ _ ht _ _))]
    exact (mul_le_of_le_one_right (h.nonneg E s hs i k) (h.le_one E t ht k j)).trans
      (le_core h hs E i k)
  have ha := tendsto_tsum_of_dominated_convergence (f := f) (core_summable h hs i) hlim hbound
  apply tendsto_nhds_unique (tends h (add_nonneg hs ht) i j)
  apply ha.congr' (Eventually.of_forall _)
  intro E
  rw [h.add E s t hs ht i j]
  exact tsum_eq_sum (s := E) fun k hk => by
    simp only [f,h.zero E s i k (Or.inr hk),zero_mul]

lemma summable_weight (h : Killed Q P) {s : ℝ} (hs : 0 ≤ s) (i : I)
    (w : I → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : ∀ k, w k ≤ 1) :
    Summable (fun k => core P s i k * w k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (core_nonneg h hs i k) (hw k))
    (fun k => mul_le_of_le_one_right (core_nonneg h hs i k) (hu k))
    (core_summable h hs i)

lemma weighted_rows (h : Killed Q P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i : I) :
    Summable (fun k => core P s i k * ∑' j, core P t k j) :=
  summable_weight h hs i _ (fun k => tsum_nonneg (core_nonneg h ht k)) (core_sum_le h ht)

lemma core_mass (h : Killed Q P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i : I) :
    (∑' j, core P (s+t) i j) = ∑' k, core P s i k * ∑' j, core P t k j := by
  have hh : Summable (Function.uncurry (fun k j => core P s i k * core P t k j)) := by
    let F := Function.uncurry (fun k j => core P s i k * core P t k j)
    have hF : 0 ≤ F := fun e =>
      mul_nonneg (core_nonneg h hs i e.1) (core_nonneg h ht e.1 e.2)
    apply (summable_prod_of_nonneg hF).mpr
    constructor
    · intro k
      change Summable (fun j => core P s i k * core P t k j)
      exact (core_summable h ht k).mul_left (core P s i k)
    · change Summable (fun k => ∑' j, core P s i k * core P t k j)
      simp_rw [tsum_mul_left]
      exact weighted_rows h hs ht i
  simp_rw [core_add h hs ht i]
  rw [hh.tsum_comm]
  simp only [tsum_mul_left]

lemma options {J : Type} (f : Option J → ℝ) (h : Summable fun j => f (some j)) :
    HasSum f ((∑' j, f (some j)) + f none) := by
  let e : J ⊕ Unit ≃ Option J := (Equiv.optionEquivSumPUnit J).symm
  apply e.hasSum_iff.mp
  exact HasSum.sum (f := f ∘ e) h.hasSum (hasSum_unique _)

noncomputable def absorb (P : Finset I → ℝ → I → I → ℝ) (t : ℝ) :
    Option I → Option I → ℝ
  | none, none => 1
  | none, some _ => 0
  | some i, none => 1 - ∑' j, core P t i j
  | some i, some j => core P t i j

lemma complete_rows (h : Killed Q P) {t : ℝ} (ht : 0 ≤ t) (i : Option I) :
    HasSum (absorb P t i) 1 := by
  cases i with
  | none =>
    simpa only [absorb,tsum_zero,zero_add] using
      options (absorb P t none) (by simpa only [absorb] using (summable_zero : Summable (fun _ : I => (0:ℝ))))
  | some i =>
    simpa only [absorb,add_sub_cancel] using options (absorb P t (some i)) (core_summable h ht i)

lemma complete_add (h : Killed Q P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : Option I) :
    absorb P (s+t) i j = ∑' k, absorb P s i k * absorb P t k j := by
  cases i with
  | none =>
    have hh := options (fun k => absorb P s none k * absorb P t k j) (by simp [absorb])
    rw [hh.tsum_eq]
    cases j <;> simp [absorb]
  | some i =>
    cases j with
    | some j =>
      have hh := options (fun k => absorb P s (some i) k * absorb P t k (some j))
        (summable_weight h hs i (fun k => core P t k j) (fun k => core_nonneg h ht k j)
          (fun k => core_le_one h ht k j))
      rw [hh.tsum_eq]
      simp only [absorb,mul_zero,add_zero,core_add h hs ht]
    | none =>
      have hw := weighted_rows h hs ht i
      have hh := options (fun k => absorb P s (some i) k * absorb P t k none)
        (by simpa only [absorb,mul_sub,mul_one] using (core_summable h hs i).sub hw)
      rw [hh.tsum_eq]
      simp only [absorb,mul_sub,mul_one,(core_summable h hs i).tsum_sub hw,core_mass h hs ht]
      ring

end Completion

open Completion in
theorem completeKernels : CompleteLemma := by
  intro I deI _ Q P h
  refine ⟨absorb P, ?_, fun _ ht i j => tends h ht i j⟩
  constructor
  · intro t ht i j
    cases i with
    | none => cases j <;> simp [absorb]
    | some i =>
      cases j with
      | none => exact sub_nonneg.mpr (core_sum_le h ht i)
      | some j => exact core_nonneg h ht i j
  · exact fun _ ht i => (complete_rows h ht i).summable
  · exact fun _ ht i => (complete_rows h ht i).tsum_eq
  · intro i j
    cases i <;> cases j <;> simp [absorb,core_initial h]
  · exact fun _ _ hs ht i j => complete_add h hs ht i j
  · rintro (_|i)
    · exact tendsto_const_nhds
    exact core_standard h i


namespace Cascade

theorem rowBound {I : Type} [DecidableEq I] (R U : I → I)
    (ri : Function.Injective R) (ui : Function.Injective U) (a b : I)
    (r p q W : I → ℝ) (rn : ∀ i, 0 ≤ r i) (rc : ∀ j, r (R j) = r j)
    (weighted : ∀ j, |p j| + |q j| ≤ 4 * W j) (sw : Summable W) (i : I) (E : Finset I) :
    (∑ j ∈ E, |(if i = R j then r j else 0) + (if i = U j then 1 else 0) +
      (if i = a then p j else 0) - (if i = b then q j else 0)|) ≤
      r i + (1 + 4 * ∑' j, W j) := by
  have single (F : I → I) (inj : Function.Injective F) (u : I → ℝ) (L : ℝ)
      (hl : 0 ≤ L) (hf : ∀ j, i = F j → |u j| ≤ L) :
      (∑ j ∈ E, |if i = F j then u j else 0|) ≤ L := by
    by_cases he : ∃ j ∈ E, i = F j
    · obtain ⟨j,hj,h⟩ := he
      rw [sum_eq_single_of_mem j hj]
      · rw [if_pos h]
        exact hf j h
      · intro k _ hk
        rw [if_neg (fun e => hk (inj (e.symm.trans h))),abs_zero]
    · have hz : ∀ j ∈ E, i ≠ F j := fun j hj heq => he ⟨j,hj,heq⟩
      rw [sum_eq_zero fun j hj => by rw [if_neg (hz j hj),abs_zero]]
      exact hl
  have hR := single R ri r (r i) (rn i) (fun j h => by rw [abs_of_nonneg (rn j),h,rc])
  have hU := single U ui (fun _ => 1) 1 zero_le_one (fun _ _ => by simp)
  have hW : 0 ≤ W := fun j => by
    change 0 ≤ W j
    linarith [weighted j, abs_nonneg (p j), abs_nonneg (q j)]
  have hs := sw.sum_le_tsum E (fun j _ => hW j)
  calc
    _ ≤ ∑ j ∈ E, (|(if i = R j then r j else 0)| +
        |(if i = U j then (1:ℝ) else 0)| + 4 * W j) := by
      refine sum_le_sum fun j _ => ?_
      have hp : |if i = a then p j else 0| ≤ |p j| := by
        split
        · exact le_rfl
        · rw [abs_zero]
          exact abs_nonneg _
      have hq : |if i = b then q j else 0| ≤ |q j| := by
        split
        · exact le_rfl
        · rw [abs_zero]
          exact abs_nonneg _
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add (abs_add_le _ _) hq).trans ?_
      refine (add_le_add (add_le_add (abs_add_le _ _) hp) le_rfl).trans ?_
      linarith only [weighted j]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      linarith only [hR,hU,hs]

end Cascade

namespace Cascade

theorem sparse_sum {I : Type} [DecidableEq I] (R U : I → I) (a b : I) (r p q f : I → ℝ) (j : I) :
    HasSum (fun i => f i * ((if i = R j then r j else 0) + (if i = U j then 1 else 0)
        + (if i = a then p j else 0) - (if i = b then q j else 0)))
      (f (R j) * r j + f (U j) + f a * p j - f b * q j) := by
  have h (k : I) (x : ℝ) :
      HasSum (fun i => f i * (if i = k then x else 0)) (f k * x) := by
    simpa only [if_true] using
      (hasSum_single (f := fun i => f i * (if i = k then x else 0)) k
        (fun i hi => by simp [hi]))
  simpa only [mul_sub, mul_add, mul_one] using
    (((h (R j) (r j)).add (h (U j) 1)).add (h a (p j))).sub (h b (q j))

end Cascade

namespace Cascade
open Real
open scoped Polynomial

noncomputable section

/-- A smooth cutoff multiplied by an inverse power of the distance to its end. -/
def atom (k : ℕ) (t : ℝ) := ((1-t)⁻¹)^k * expNegInvGlue (1-t)

theorem atom_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (atom k) (k * atom (k+1) t - atom (k+2) t) t := by
  have d := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
    (Polynomial.X ^ k : ℝ[X]) (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  simp only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.derivative_X_pow, Polynomial.eval_C] at d
  convert! d using 1
  unfold atom
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    ring

theorem atom_bound (k : ℕ) (t : ℝ) : |atom k t| ≤ (k.factorial : ℝ) := by
  by_cases ht : 1-t ≤ 0
  · rw [atom,expNegInvGlue.zero_of_nonpos ht,mul_zero,abs_zero]
    positivity
  have hp : 0 < (1-t)⁻¹ := inv_pos.mpr (not_le.mp ht)
  have hb := Real.pow_div_factorial_le_exp _ hp.le k
  rw [atom,expNegInvGlue,if_neg ht,Real.exp_neg,abs_of_nonneg (by positivity),
    ← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hb

/-- The derivatives are generated without any appeal to a Gevrey extension theorem. -/
def jet : ℕ → ℕ → ℝ → ℝ
  | 0, k, t => atom k t
  | n+1, k, t => k * jet n (k+1) t - jet n (k+2) t

theorem jet_deriv (n k : ℕ) (t : ℝ) :
    HasDerivAt (jet n k) (jet (n+1) k t) t := by
  induction n generalizing k with
  | zero => exact atom_deriv k t
  | succ n ih =>
    exact ((ih (k+1)).const_mul _).sub (ih (k+2))

theorem jet_bound (n k : ℕ) (t : ℝ) :
    |jet n k t| ≤ (2:ℝ)^n * (k+2*n).factorial := by
  induction n generalizing k with
  | zero => simpa [jet] using atom_bound k t
  | succ n ih =>
    have h : (k:ℝ)*(k+1+2*n).factorial ≤ ((k+2+2*n).factorial : ℝ) := by
      rw [show k+2+2*n = k+1+2*n+1 by omega, Nat.factorial_succ,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by push_cast;linarith) (by positivity)
    rw [jet,show k+2*(n+1) = k+2+2*n by omega]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity))
      (ih (k+2))).trans ?_
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^n by positivity)]

theorem jet_end (n k : ℕ) {t : ℝ} (ht : 1 ≤ t) : jet n k t = 0 := by
  induction n generalizing k with
  | zero => simp [jet,atom,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]
  | succ n ih => simp [jet,ih]

/-- At each finer grid, retain the error of the forward difference on the preceding grid. -/
def rem : ℕ → ℕ → ℝ → ℝ
  | 0, k, t => exp 1 * jet k 0 t
  | n+1, k, t => rem n (k+1) t - 2^n * (rem n k (t+(2^n : ℝ)⁻¹) - rem n k t)

theorem rem_deriv (n k : ℕ) (t : ℝ) :
    HasDerivAt (rem n k) (rem n (k+1) t) t := by
  induction n generalizing k t with
  | zero => exact (jet_deriv _ _ _).const_mul _
  | succ n ih =>
    have shift : HasDerivAt (fun x => rem n k (x+(2^n : ℝ)⁻¹))
        (rem n (k+1) (t+(2^n : ℝ)⁻¹)) t := by
      simpa only [Function.comp_def,mul_one] using
        (ih k (t+(2^n : ℝ)⁻¹)).comp t ((hasDerivAt_id' t).add_const (2^n : ℝ)⁻¹)
    exact (ih (k+1) t).sub ((shift.sub (ih k t)).const_mul _)

theorem rem_end (n k : ℕ) {t : ℝ} (ht : 1 ≤ t) : rem n k t = 0 := by
  induction n generalizing k t with
  | zero => simp [rem,jet_end _ _ ht]
  | succ n ih =>
    have hs : 1 ≤ t+(2^n : ℝ)⁻¹ := ht.trans (le_add_of_nonneg_right (by positivity))
    simp [rem,ih _ ht,ih _ hs]

theorem rem_error (n k : ℕ) (t B : ℝ)
    (h : ∀ x : ℝ, |rem n (k+2) x| ≤ B) :
    |rem (n+1) k t| ≤ B * (2^n : ℝ)⁻¹ := by
  let u := t + (2^n : ℝ)⁻¹
  have tu : t < u := lt_add_of_pos_right _ (by positivity)
  have hc : ContinuousOn (rem n k) (Set.Icc t u) :=
    fun x _ => (rem_deriv _ _ _).continuousAt.continuousWithinAt
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope _ (rem n (k+1)) tu hc
    (fun x _ => rem_deriv n k x)
  have he : rem n (k+1) v = (2^n : ℝ) * (rem n k u - rem n k t) := by
    rw [eq]
    have sub : u-t = (2^n : ℝ)⁻¹ := by simp [u]
    rw [sub,div_inv_eq_mul,mul_comm]
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := rem n (k+1)) (f' := rem n (k+2)) (a := t) (b := u) (C := B)
    (fun x _ => (rem_deriv _ _ _).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using h x)
    v ⟨hv.1.le,hv.2.le⟩
  have hb : 0 ≤ B := (abs_nonneg _).trans (h t)
  rw [Real.norm_eq_abs,abs_sub_comm] at est
  have hv' : v - t ≤ (2^n : ℝ)⁻¹ := by unfold u at hv; linarith [hv.2]
  rw [rem,← he]
  exact est.trans (mul_le_mul_of_nonneg_left hv' hb)

def scale : ℕ → ℝ
  | 0 => 1
  | n+1 => scale n * (2^n : ℝ)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [scale]; positivity

def H (n k : ℕ) : ℝ :=
  scale n * exp 1 * 2^(k+2*n) * (2*(k+2*n)).factorial

theorem H_pos (n k : ℕ) : 0 < H n k := by
  have := scale_pos n
  unfold H
  positivity

theorem rem_bound (n k : ℕ) (t : ℝ) : |rem n k t| ≤ H n k := by
  induction n generalizing k t with
  | zero =>
    simpa [rem,H,scale,abs_mul,abs_of_pos (exp_pos _),mul_assoc] using
      mul_le_mul_of_nonneg_left (jet_bound k 0 t) (exp_pos 1).le
  | succ n ih =>
    refine (rem_error n k t (H n (k+2)) (ih (k+2))).trans ?_
    unfold H
    rw [scale,show k+2*(n+1) = k+2+2*n by omega]
    exact le_of_eq (by ring)

theorem H_mono (n : ℕ) : H n 0 ≤ H n 1 := by
  have e : H n 1 = H n 0 * (2 * (4*n+1:ℝ) * (4*n+2:ℝ)) := by
    unfold H
    rw [show 1+2*n = 2*n+1 by omega,show 2*(2*n+1) = 2*(2*n)+1+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ,pow_succ,Nat.zero_add]
    push_cast
    ring
  rw [e]
  apply le_mul_of_one_le_right (H_pos _ _).le
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem H_step (n : ℕ) :
    H (n+1) 1 = H n 1 * (4*(4*n+3:ℝ)*(4*n+4)*(4*n+5)*(4*n+6)) * (2^n : ℝ)⁻¹ := by
  unfold H
  rw [scale,show 1+2*(n+1) = 1+2*n+1+1 by omega,
    show 2*(1+2*n+1+1) = 2*(1+2*n)+1+1+1+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  ring

theorem ratio_aux (n : ℕ) (hn : 50 ≤ n) : 32*(4*n+6)^4 ≤ (2:ℕ)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 8*(4*(n+1)+6) ≤ 9*(4*n+6) := by omega
    have p := Nat.pow_le_pow_left h 4
    rw [mul_pow,mul_pow] at p
    rw [pow_succ (2:ℕ) n]
    omega

theorem summable_H : Summable (fun n : ℕ => (2:ℝ)^n*(2:ℝ)^n * H n 1) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop 50] with n hn
  have p : 32*(4*n+6:ℝ)^4 ≤ 2^n := by exact_mod_cast ratio_aux n hn
  have c : 32*(4*n+3:ℝ)*(4*n+4)*(4*n+5)*(4*n+6) ≤ 2^n := by
    apply le_trans _ p
    rw [pow_succ,pow_succ,pow_succ,pow_one]
    simp only [← mul_assoc]
    gcongr <;> linarith
  have hn := H_pos n 1
  have ns := H_pos (n+1) 1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  rw [H_step,pow_succ]
  field_simp
  linarith

abbrev J := ℕ × ℕ
def a : J := (0,0)
def b : J := (1,0)
def R (i : J) : J := (i.1,i.2+1)
def U (i : J) : J := (i.1+1,2*i.2)
def r (i : J) : ℝ := 2^i.1

theorem ri : Function.Injective R := by
  rintro ⟨n,j⟩ ⟨k,l⟩ h
  simpa [R] using h

theorem ui : Function.Injective U := by
  rintro ⟨n,j⟩ ⟨k,l⟩ h
  simpa [U] using h

theorem r_pos (i : J) : 0 < r i := by unfold r; positivity

theorem r_one (i : J) : 1 ≤ r i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

/-- The row indexed by n samples its error at intervals of length 2⁻ⁿ. -/
def X (t : ℝ) (i : J) := rem i.1 0 (t+i.2 / r i)
def X' (t : ℝ) (i : J) := rem i.1 1 (t+i.2 / r i)

theorem X_deriv (t : ℝ) (i : J) :
    HasDerivAt (fun s => X s i) (X' t i) t := by
  simpa only [X,X',Function.comp_def,mul_one] using
    (rem_deriv i.1 0 (t+i.2 / r i)).comp t ((hasDerivAt_id' t).add_const (i.2/r i))

theorem X_end (i : J) : X 1 i = 0 := by
  have := r_pos i
  exact rem_end _ _ (le_add_of_nonneg_right (by positivity))

theorem X_init : X 0 a = 1 := by
  simp [X,a,rem,jet,atom,expNegInvGlue,Real.exp_neg]

theorem X'_init : X' 0 a = -1 := by
  simp [X',a,rem,jet,atom,expNegInvGlue,Real.exp_neg]

theorem transport (t : ℝ) (i : J) :
    X' t i = r i * (X t (R i) - X t i) + X t (U i) := by
  rcases i with ⟨n,j⟩
  have eq : t+((2*j:ℕ):ℝ)/2^(n+1) = t+j/2^n := by push_cast; rw [pow_succ];ring
  have eq' : t+((j+1:ℕ):ℝ)/2^n = (t+j/2^n)+(2^n:ℝ)⁻¹ := by push_cast;ring
  simp only [X,X',R,U,r,eq,eq',rem]
  ring

theorem X_b (t : ℝ) (ht : 0 ≤ t) : X t b = X' t a + X t a := by
  have hr : X t (R a) = 0 := by
    apply rem_end
    simp [R,a,r,ht]
  have h := transport t a
  rw [hr,show r a = 1 by simp [r,a],show U a = b by rfl] at h
  linarith

def M (i : J) : ℝ := if i.2 < 2^i.1 then H i.1 1 else 0
def W (i : J) : ℝ := r i * M i

theorem M_nonneg (i : J) : 0 ≤ M i := by
  unfold M
  split
  · exact (H_pos _ _).le
  · exact le_rfl

theorem M_le_W (i : J) : M i ≤ W i := le_mul_of_one_le_left (M_nonneg i) (r_one i)

theorem W_nonneg (i : J) : 0 ≤ W i := (M_nonneg i).trans (M_le_W i)

theorem W_summable : Summable W := by
  rw [summable_prod_of_nonneg (show 0 ≤ W from W_nonneg)]
  have z (n j : ℕ) (hj : j ∉ range (2^n)) : W (n,j) = 0 := by
    simp only [mem_range] at hj
    simp [W,M,hj]
  refine ⟨fun n => summable_of_ne_finset_zero (z n),?_⟩
  have e : (fun n => ∑' j, W (n,j)) = fun n : ℕ => (2:ℝ)^n * 2^n * H n 1 := by
    funext n
    rw [tsum_eq_sum (z n)]
    calc
      _ = ∑ _j ∈ range (2^n), (2:ℝ)^n * H n 1 := by
        refine sum_congr rfl fun j hj => ?_
        simp [W,r,M,mem_range.mp hj]
      _ = _ := by simp [mul_assoc]
  rw [e]
  exact summable_H

theorem X_bound (t : ℝ) (ht : 0 ≤ t) (i : J) :
    |X t i| ≤ M i ∧ |X' t i| ≤ M i := by
  unfold M X X'
  split
  · exact ⟨(rem_bound _ _ _).trans (H_mono _),rem_bound _ _ _⟩
  · rename_i h
    have e : r i ≤ (i.2 : ℝ) := by unfold r;exact_mod_cast le_of_not_gt h
    have u := (one_le_div (r_pos i)).mpr e
    have hs : 1 ≤ t+i.2/r i := by linarith
    simp [rem_end _ _ hs]

def q (i : J) := X 0 i - if a = i then 1 else 0
def p (i : J) := X' 0 i + X 0 i
def Y (t : ℝ) (i : J) := X t i - X t a * q i
def Y' (t : ℝ) (i : J) := X' t i - X' t a * q i

theorem q_bound (i : J) : |q i| ≤ M i := by
  by_cases h : a = i
  · subst i
    simpa [q,X_init] using M_nonneg a
  · simpa [q,h] using (X_bound 0 le_rfl i).1

theorem weighted (i : J) : |p i| + |q i| ≤ 4 * W i := by
  have h := X_bound 0 le_rfl i
  unfold p
  linarith [abs_add_le (X' 0 i) (X 0 i),q_bound i,M_le_W i,W_nonneg i]

theorem Y_a (t : ℝ) : Y t a = X t a := by simp [Y,q,X_init]

theorem Y_b (t : ℝ) (ht : 0 ≤ t) : Y t b = X' t a + X t a := by
  have ne : a ≠ b := by decide +kernel
  simp [Y,q,ne,X_b t ht,X_b 0 le_rfl,X'_init,X_init]

theorem Y_deriv (t : ℝ) (i : J) : HasDerivAt (fun s => Y s i) (Y' t i) t :=
  (X_deriv t i).sub ((X_deriv t a).mul_const _)

theorem Y_transport (t : ℝ) (ht : 0 ≤ t) (i : J) :
    Y' t i + r i * Y t i =
      Y t (R i) * r i + Y t (U i) + Y t a * p i - Y t b * q i := by
  have er : a ≠ R i := by simp [a,R]
  have eu : a ≠ U i := by simp [a,U]
  rw [Y_a,Y_b t ht]
  unfold Y Y' p q
  rw [transport t i,transport 0 i,if_neg er,if_neg eu]
  by_cases e : a = i
  · subst i
    rw [if_pos rfl,show r a = 1 by simp [r,a]]
    ring
  · rw [if_neg e]
    ring

def K := 1 + 4 * ∑' j, W j

theorem K_nonneg : 0 ≤ K := by
  have : 0 ≤ ∑' j, W j := tsum_nonneg W_nonneg
  unfold K
  positivity

/-- The time-independent change of coordinates puts the initial vector on the first axis.
An additional exponential factor makes the diagonal rates dominate the absolute row sums. -/
def F (t : ℝ) (i : J) := exp (-K*t) * Y t i
def G (t : ℝ) (i : J) := exp (-K*t) * (Y' t i - K * Y t i)

theorem F_deriv (t : ℝ) (i : J) :
    HasDerivAt (fun s => F s i) (G t i) t := by
  have h := (((hasDerivAt_id' t).const_mul (-K)).exp).mul (Y_deriv t i)
  convert! h using 1
  unfold G
  ring

theorem F_bound (t : ℝ) (ht : 0 ≤ t) (i : J) :
    |F t i| * (r i + K) ≤ ((1 + M a)*(1+K))*W i := by
  have hK := K_nonneg
  have hr := r_one i
  have ma := M_nonneg a
  have v : |Y t i| ≤ (1 + M a) * M i := by
    unfold Y
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have p := mul_le_mul (X_bound t ht a).1 (q_bound i) (abs_nonneg _) ma
    linarith [(X_bound t ht i).1]
  have hF : |F t i| ≤ (1+M a)*M i := by
    rw [F,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) ht))).trans v
  calc
    _ ≤ ((1+M a)*M i)*(r i*(1+K)) := by
      apply mul_le_mul hF _ (by linarith) (by have := M_nonneg i; positivity)
      linarith [mul_le_mul_of_nonneg_right hr hK]
    _ = _ := by unfold W;ring

def A (i j : J) := (if i = R j then r j else 0) + (if i = U j then (1:ℝ) else 0) +
    (if i = a then p j else 0) - (if i = b then q j else 0)

theorem F_equation (t : ℝ) (ht : 0 ≤ t) (j : J) :
    HasSum (fun i => F t i * A i j) (G t j + (r j + K) * F t j) := by
  have eq : F t (R j) * r j + F t (U j) + F t a * p j - F t b * q j =
      G t j + (r j + K) * F t j := by
    unfold F G
    linarith only [congrArg (fun z => exp (-K*t)*z) (Y_transport t ht j)]
  rw [← eq]
  exact sparse_sum R U a b r p q (F t) j

end
end Cascade

open Cascade in
theorem dyingOrbit : OrbitLemma := by
  refine ⟨⟨a,fun i => r i + K,A,F,G,fun i => ((1+M a)*(1+K))*W i,
    fun i => add_nonneg (r_pos i).le K_nonneg,?_,
    fun t ht i => F_bound t ht.1 i, W_summable.mul_left _,?_,?_,
    fun t _ i => F_deriv t i,fun t ht j => F_equation t ht.1 j⟩⟩
  · exact rowBound R U ri ui a b r p q W (fun i => (r_pos i).le) (fun _ => rfl)
      weighted W_summable
  · intro i
    simp [F,Y,q,X_init]
  · intro i
    simp [F,Y,X_end]


namespace Signed

variable {I : Type} [DecidableEq I] (O : Orbit I)

def box (E : Finset I) : Finset (I × Bool) := E ×ˢ univ

omit [DecidableEq I] in
@[simp] lemma in_box (E : Finset I) (x : I × Bool) : x ∈ box E ↔ x.1 ∈ E := by
  simp [box]

/-- Split each signed coefficient between two sheets, shifting the
    diagonal on both sheets by the prescribed absolute row bound. -/
noncomputable def Q (x y : I × Bool) : ℝ :=
  (|O.A x.1 y.1| + if x.2 = y.2 then O.A x.1 y.1 else -O.A x.1 y.1) / 2
    - if x = y then O.r x.1 else 0

lemma off (x y : I × Bool) (h : x ≠ y) : 0 ≤ Q O x y := by
  simp only [Q, if_neg h, sub_zero]
  split <;> linarith [le_abs_self (O.A x.1 y.1), neg_le_abs (O.A x.1 y.1)]

lemma rate : Rates (Q O) := by
  refine ⟨off O, ?_⟩
  intro F x hx
  let E := F.image Prod.fst
  have ex : x.1 ∈ E := mem_image_of_mem _ hx
  have sub : F ⊆ box E := by
    intro y hy
    exact (in_box E y).mpr (mem_image_of_mem _ hy)
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub ?_)
  · have a : ∑ y ∈ box E, Q O x y = (∑ i ∈ E, |O.A x.1 i|) - O.r x.1 := by
      unfold Q
      rw [sum_sub_distrib, sum_ite_eq, if_pos (sub hx)]
      congr 1
      rw [box, sum_product]
      refine sum_congr rfl fun i _ => ?_
      cases e : x.2 <;> simp <;> ring
    rw [a]
    exact sub_nonpos.mpr (O.rows _ _)
  · exact fun y _ hy => off O x y (fun e => hy (e ▸ hx))


lemma act (E : Finset I) (i : I) (hi : i ∈ E) (v : I × Bool → ℝ) :
    (∑ x ∈ box E, Q O (i,true) x * v x) - (∑ x ∈ box E, Q O (i,false) x * v x) =
    (∑ k ∈ E, O.A i k * (v (k,true) - v (k,false))) -
      O.r i * (v (i,true) - v (i,false)) := by
  simp only [Q, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, in_box, hi, if_true]
  rw [sub_sub_sub_comm, mul_sub (O.r i)]
  congr 1
  rw [box, sum_product, sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp
  ring

variable (P : Finset (I × Bool) → ℝ → (I × Bool) → (I × Bool) → ℝ)

def diff (E : Finset I) (j : I × Bool) (t : ℝ) (i : I) :=
  P (box E) t (i,true) j - P (box E) t (i,false) j

variable {O P} (hp : Killed (Q O) P)
include hp

lemma diff_deriv (E : Finset I) (j : I × Bool) (i : I) (hi : i ∈ E) (s : ℝ) :
    HasDerivAt (fun t => diff P E j t i)
      ((∑ k ∈ E, O.A i k * diff P E j s k) - O.r i * diff P E j s i) s := by
  have h := (hp.deriv (box E) s (i,true) (by simpa using hi) j).sub
    (hp.deriv (box E) s (i,false) (by simpa using hi) j)
  rw [act O E i hi (fun x => P (box E) s x j)] at h
  exact h

lemma diff_bound (E : Finset I) (j : I × Bool) (s : ℝ) (hs : 0 ≤ s) (i : I) :
    |diff P E j s i| ≤ 1 := by
  have a := hp.nonneg (box E) s hs (i,true) j
  have b := hp.nonneg (box E) s hs (i,false) j
  have c := hp.le_one (box E) s hs (i,true) j
  have d := hp.le_one (box E) s hs (i,false) j
  unfold diff
  rw [abs_le]
  constructor <;> linarith


omit hp in
lemma bound_tail {G u : I → ℝ} {z : ℝ} (E : Finset I) (hg : HasSum G z)
    (hu : Summable u) (hle : ∀ i, |G i| ≤ u i) :
    |z - ∑ i ∈ E, G i| ≤ (∑' i, u i) - ∑ i ∈ E, u i := by
  have h1 : Tendsto (fun F : Finset I => ∑ i ∈ F, G i) atTop (𝓝 z) := hg
  have h2 : Tendsto (fun F : Finset I => ∑ i ∈ F, u i) atTop (𝓝 (∑' i, u i)) := hu.hasSum
  apply le_of_tendsto_of_tendsto (h1.sub_const (∑ i ∈ E, G i) |>.abs)
    (h2.sub_const (∑ i ∈ E, u i))
  filter_upwards [eventually_ge_atTop E] with F hF
  change |(∑ i ∈ F, G i) - ∑ i ∈ E, G i| ≤ (∑ i ∈ F, u i) - ∑ i ∈ E, u i
  rw [← sum_sdiff_eq_sub hF, ← sum_sdiff_eq_sub hF]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hle i)

def flux (O : Orbit I) (E : Finset I) (t : ℝ) (v : I → ℝ) (i : I) :=
  O.f t i * ∑ k ∈ E, O.A i k * v k

omit hp in
lemma flux_limit (O : Orbit I) (E : Finset I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (v : I → ℝ) :
    HasSum (flux O E t v) (∑ k ∈ E, (O.g t k + O.r k * O.f t k) * v k) := by
  have h := hasSum_sum (s := E) (fun k _ => (O.equation t ht k).mul_right (v k))
  unfold flux
  simpa only [mul_sum, mul_assoc] using h

omit hp in
lemma flux_bound (O : Orbit I) (E : Finset I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (v : I → ℝ) (hv : ∀ k, |v k| ≤ 1) (i : I) : |flux O E t v i| ≤ O.u i := by
  rw [flux, abs_mul]
  apply le_trans _ (O.bound t ht i)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (O.rows i E)
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv k)

def pair (O : Orbit I) (P : Finset (I × Bool) → ℝ → (I × Bool) → (I × Bool) → ℝ)
    (E : Finset I) (j : I × Bool) (t : ℝ) :=
  ∑ i ∈ E, O.f t i * diff P E j (1-t) i

def delta (O : Orbit I) (P : Finset (I × Bool) → ℝ → (I × Bool) → (I × Bool) → ℝ)
    (E : Finset I) (j : I × Bool) (t : ℝ) :=
  (∑ k ∈ E, (O.g t k + O.r k * O.f t k) * diff P E j (1-t) k) -
    ∑ i ∈ E, flux O E t (diff P E j (1-t)) i

lemma pair_deriv (E : Finset I) (j : I × Bool) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (pair O P E j) (delta O P E j t) t := by
  unfold pair delta
  rw [← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  have h : HasDerivAt (fun s : ℝ => 1-s) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have d := (diff_deriv hp E j i hi (1-t)).comp t h
  convert (O.deriv t ht i).mul d using 1
  all_goals try rfl
  simp only [Function.comp_apply, flux]
  ring

lemma pair_bound (E : Finset I) (j : I × Bool) (ha : O.a ∈ E) :
    |diff P E j 1 O.a| ≤ (∑' i, O.u i) - ∑ i ∈ E, O.u i := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (pair_deriv hp E j t ht).hasDerivWithinAt)
      (C := (∑' i, O.u i) - ∑ i ∈ E, O.u i)
      (by
        intro t ht
        have ht' := Set.Ico_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        apply bound_tail E (flux_limit O E t ht' _) O.summable
        exact flux_bound O E t ht' _ (diff_bound hp E j _ (sub_nonneg.mpr ht'.2)))
  simpa [pair, O.last, O.init, ha, ite_mul, Real.norm_eq_abs] using h

omit hp in
lemma box_tendsto : Tendsto (box (I := I)) atTop atTop := by
  apply tendsto_atTop.2
  intro F
  filter_upwards [eventually_ge_atTop (F.image Prod.fst)] with E hE
  intro x hx
  exact (in_box E x).mpr (hE (mem_image_of_mem _ hx))

/-- Exhausting by finite domains gives the same
    surviving distribution from either copy of the initial state. -/
lemma coincident (R : ℝ → Option (I × Bool) → Option (I × Bool) → ℝ)
    (hR : IsTransitionFunction R)
    (hl : ∀ i j, Tendsto (fun E => P E 1 i j) atTop (𝓝 (R 1 (some i) (some j)))) :
    R 1 (some (O.a,true)) = R 1 (some (O.a,false)) := by
  let x := some (O.a,true)
  let y := some (O.a,false)
  have surviving (j : I × Bool) : R 1 x (some j) = R 1 y (some j) := by
    have l : Tendsto (fun E => diff P E j 1 O.a) atTop
        (𝓝 (R 1 x (some j) - R 1 y (some j))) :=
      ((hl (O.a,true) j).comp box_tendsto).sub ((hl (O.a,false) j).comp box_tendsto)
    have u : Tendsto (fun E : Finset I => ∑ i ∈ E, O.u i) atTop (𝓝 (∑' i, O.u i)) :=
      O.summable.hasSum
    have h : |R 1 x (some j) - R 1 y (some j)| ≤ (∑' i, O.u i) - ∑' i, O.u i := by
      apply le_of_tendsto_of_tendsto l.abs (u.const_sub (∑' i, O.u i))
      filter_upwards [eventually_ge_atTop ({O.a} : Finset I)] with E hE
      exact pair_bound hp E j (singleton_subset_iff.mp hE)
    simpa [sub_eq_zero] using h
  have full : HasSum (fun j => R 1 x j - R 1 y j) 0 := by
    have hx := (hR.summable _ zero_le_one x).hasSum
    have hy := (hR.summable _ zero_le_one y).hasSum
    simpa only [hR.stochastic _ zero_le_one, sub_self] using hx.sub hy
  have single : HasSum (fun j => R 1 x j - R 1 y j) (R 1 x none - R 1 y none) := by
    apply hasSum_single none
    intro j hj
    cases j with
    | none => exact (hj rfl).elim
    | some j => exact sub_eq_zero.mpr (surviving j)
  funext j
  cases j with
  | none => exact sub_eq_zero.mp (single.unique full)
  | some j => exact surviving j

omit hp in
theorem counterexample [Countable I] (O : Orbit I) (hF : FiniteLemma) (hC : CompleteLemma) :
    ∃ R : ℝ → Option (I × Bool) → Option (I × Bool) → ℝ,
      IsTransitionFunction R ∧ R 1 (some (O.a,true)) = R 1 (some (O.a,false)) := by
  obtain ⟨P, hp⟩ := hF _ _ (rate O)
  obtain ⟨R, hr, hl⟩ := hC _ _ P hp
  exact ⟨R, hr, coincident hp R hr (hl _ zero_le_one)⟩

end Signed

theorem refute (hF : FiniteLemma) (hC : CompleteLemma) (hO : OrbitLemma) :
    ¬ (∀ (S : Type) [Countable S] (P : ℝ → S → S → ℝ), IsTransitionFunction P →
        ∀ t, 0 ≤ t → ∀ i j : S, i ≠ j → P t i ≠ P t j) := by
  intro inj
  obtain ⟨O⟩ := hO
  obtain ⟨R, hr, he⟩ := Signed.counterexample O hF hC
  exact inj _ R hr 1 zero_le_one (some (O.a,true)) (some (O.a,false)) (by simp) he

end Coalescence

open Coalescence in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233369.main) :=
  Coalescence.refute finiteKernels completeKernels dyingOrbit
