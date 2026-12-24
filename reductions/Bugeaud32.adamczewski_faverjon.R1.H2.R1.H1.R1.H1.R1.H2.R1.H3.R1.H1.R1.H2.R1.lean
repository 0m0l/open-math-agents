import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
open Polynomial Filter
open scoped BigOperators Topology

-- Credit: @bigdegenenergy

/-!
A normalized scalar Mahler equation can be made regular along a rational orbit.
For a minimal-order equation, iterate the companion recurrence until its tail
values are linearly independent at the chosen point. If the leading coefficient
vanishes there, every tail coefficient vanishes by independence. Divide out the
common factor and use continuity at the root. Minimal degree then gives a leading
coefficient that does not vanish at the chosen point.

The possible leading coefficients form an ideal of ℚ[X]. Its generator divides
every coefficient that is regular at an orbit point, so the generator is regular
at every orbit point. The arithmetic input is the regular-point linear lifting
theorem of Adamczewski and Faverjon, arXiv:1508.07158, Corollary 1.5.
-/
namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- The term of index zero has a nonzero coefficient. -/
private def Normalized (q : ℕ) (F : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
    ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0

/-- Linear independence of sufficiently late companion vectors for an equation
of minimal order. This is the arithmetic step of the reduction.
The one-variable linear lifting theorem gives independence at regular points
from independence of the companion functions over the rational function field.
Minimality implies functional independence, using residue decomposition to shift
a relation whose first nonzero term has positive index. -/
def H1 : Prop :=
  ∀ (q : ℕ) (t : ℚ) (a : ℕ → ℕ) (m : ℕ),
    let F := fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n
    2 ≤ q → 0 < t → t < 1 → (∃ B : ℕ, ∀ n, a n ≤ B) →
    Normalized q F m → (∀ n < m, ¬ Normalized q F n) →
    ∀ᶠ N : ℕ in atTop,
      LinearIndependent ℚ (fun j : Fin m => F ((t : ℝ) ^ (q ^ (N + j.val + 1))))

/-- Iterate the normalized equation, clearing denominators at each step. -/
def H2 : Prop :=
  ∀ (q : ℕ) (F : ℝ → ℝ) (m : ℕ),
    2 ≤ q → Normalized q F m → ∀ N : ℕ,
    ∃ (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ), D ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 →
        aeval z D * F z + ∑ j, aeval z (C j) * F (z ^ (q ^ (N + j.val + 1))) = 0

/-- Continuity on the interval from -1 to 1 for the bounded coefficient series. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ), (∃ B : ℕ, ∀ n, a n ≤ B) →
    ContinuousOn (fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n) {z : ℝ | |z| < 1}


section

private lemma abs_pow_lt {q : ℕ} (hq : 2 ≤ q) {z : ℝ} (hz : |z| < 1) (j : ℕ) :
    |z ^ (q ^ j)| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hz (pow_ne_zero _ (by omega))

private lemma aeval_rat (p : Polynomial ℚ) (t : ℚ) :
    aeval (t : ℝ) p = ((p.eval t : ℚ) : ℝ) := by
  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) t p

private noncomputable def tailSum (q : ℕ) (F : ℝ → ℝ) {m : ℕ} (N : ℕ)
    (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ) (z : ℝ) : ℝ :=
  aeval z D * F z + ∑ j, aeval z (C j) * F (z ^ (q ^ (N + j.val + 1)))

private lemma remove_factor {q m N : ℕ} (hq : 2 ≤ q) {F : ℝ → ℝ}
    (hc : ContinuousOn F {z : ℝ | |z| < 1})
    (t : ℚ) (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ)
    (h : ∀ z : ℝ, |z| < 1 →
      tailSum q F N ((X - Polynomial.C t) * D) (fun j => (X - Polynomial.C t) * C j) z = 0) :
    ∀ z : ℝ, |z| < 1 → tailSum q F N D C z = 0 := by
  have haway : ∀ z : ℝ, |z| < 1 → z ≠ (t : ℝ) → tailSum q F N D C z = 0 := by
    intro z hz hne
    have e := h z hz
    simp only [tailSum, map_mul, map_sub, aeval_X, aeval_C] at e
    simp_rw [mul_assoc] at e
    rw [← Finset.mul_sum, ← mul_add] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  intro z hz
  by_cases hne : z ≠ (t : ℝ)
  · exact haway z hz hne
  · have hcont : ContinuousOn (tailSum q F N D C) {z : ℝ | |z| < 1} := by
      unfold tailSum
      refine (D.continuous_aeval.continuousOn.mul hc).add
        (continuousOn_finsetSum _ fun j _ => ?_)
      refine (C j).continuous_aeval.continuousOn.mul
        (hc.comp ((continuous_id.pow _).continuousOn) fun x hx => ?_)
      exact abs_pow_lt hq hx _
    have hopen : IsOpen {z : ℝ | |z| < 1} := isOpen_lt continuous_abs continuous_const
    have hmem : {z : ℝ | |z| < 1} ∈ 𝓝 z := hopen.mem_nhds hz
    have hevent : tailSum q F N D C =ᶠ[𝓝[Set.Ioi z] z] (fun _ => 0) := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx hgt
      exact haway x hx (ne_of_gt hgt |>.trans_eq (not_ne_iff.mp hne))
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hcont z hz).continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds hevent

private lemma local_equation {q m : ℕ} (hq : 2 ≤ q) {F : ℝ → ℝ}
    (hc : ContinuousOn F {z : ℝ | |z| < 1}) {t : ℚ} (ht : |(t : ℝ)| < 1)
    (N : ℕ) (hi : LinearIndependent ℚ (fun j : Fin m => F ((t : ℝ) ^ (q ^ (N + j.val + 1)))))
    (he : ∃ (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ), D ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → tailSum q F N D C z = 0) :
    ∃ (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ), D.eval t ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → tailSum q F N D C z = 0 := by
  classical
  let good := fun d : ℕ => ∃ (D : Polynomial ℚ) (C : Fin m → Polynomial ℚ),
    D ≠ 0 ∧ D.natDegree = d ∧ ∀ z : ℝ, |z| < 1 → tailSum q F N D C z = 0
  have hex : ∃ d, good d := by
    obtain ⟨D, C, hD, h⟩ := he
    exact ⟨D.natDegree, D, C, hD, rfl, h⟩
  obtain ⟨D, C, hD, hd, h⟩ := Nat.find_spec hex
  refine ⟨D, C, ?_, h⟩
  intro hz
  have hsum := h (t : ℝ) ht
  simp only [tailSum, aeval_rat, hz, Rat.cast_zero, zero_mul, zero_add] at hsum
  have hzero : ∀ j, (C j).eval t = 0 := by
    apply (Fintype.linearIndependent_iff.mp hi) (fun j => (C j).eval t)
    simpa only [Rat.smul_def] using hsum
  obtain ⟨D', hD'⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hdiv : ∀ j, X - Polynomial.C t ∣ C j := fun j =>
    Polynomial.dvd_iff_isRoot.mpr (hzero j)
  choose C' hC' using hdiv
  have e : ∀ z : ℝ, |z| < 1 →
      tailSum q F N ((X - Polynomial.C t) * D') (fun j => (X - Polynomial.C t) * C' j) z = 0 := by
    intro z hz
    have hcEq : (fun j => (X - Polynomial.C t) * C' j) = C := by
      funext j
      exact (hC' j).symm
    rw [← hD', hcEq]
    exact h z hz
  have hne : D' ≠ 0 := by
    intro heq
    simp [heq] at hD'
    exact hD hD'
  have hmin := Nat.find_min' hex (show good D'.natDegree from
    ⟨D', C', hne, rfl, remove_factor hq hc t D' C' e⟩)
  have hdeg : D.natDegree = 1 + D'.natDegree := by
    rw [hD', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hne,
      Polynomial.natDegree_X_sub_C]
  omega

private def leadingIdeal (q : ℕ) (F : ℝ → ℝ) : Ideal (Polynomial ℚ) where
  carrier := {D | ∃ (s : Finset ℕ) (C : ℕ → Polynomial ℚ), ∀ z : ℝ, |z| < 1 →
    aeval z D * F z + ∑ j ∈ s, aeval z (C j) * F (z ^ (q ^ (j + 1))) = 0}
  zero_mem' := ⟨∅, 0, fun _ _ => by simp⟩
  add_mem' := by
    classical
    rintro A B ⟨s, P, hs⟩ ⟨t, Q, ht⟩
    refine ⟨s ∪ t, fun j => (if j ∈ s then P j else 0) + (if j ∈ t then Q j else 0), ?_⟩
    intro z hz
    have extend (u : Finset ℕ) (R : ℕ → Polynomial ℚ) (hu : u ⊆ s ∪ t) :
        (∑ j ∈ s ∪ t, aeval z (if j ∈ u then R j else 0) * F (z ^ (q ^ (j + 1)))) =
        ∑ j ∈ u, aeval z (R j) * F (z ^ (q ^ (j + 1))) := by
      rw [← Finset.sum_subset hu (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [extend s P Finset.subset_union_left, extend t Q Finset.subset_union_right]
    linarith [hs z hz, ht z hz]
  smul_mem' := by
    rintro A D ⟨s, C, h⟩
    refine ⟨s, fun j => A * C j, ?_⟩
    intro z hz
    change aeval z (A * D) * F z + ∑ j ∈ s, aeval z (A * C j) * F (z ^ (q ^ (j + 1))) = 0
    simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, h z hz, mul_zero]

private lemma shifted_mem {q m : ℕ} {F : ℝ → ℝ} {N : ℕ} {D : Polynomial ℚ}
    {C : Fin m → Polynomial ℚ}
    (h : ∀ z : ℝ, |z| < 1 → tailSum q F N D C z = 0) :
    D ∈ leadingIdeal q F := by
  classical
  let f : Fin m → ℕ := fun j => N + j.val
  let g : ℕ → Polynomial ℚ := fun j => if hj : j - N < m then C ⟨j - N, hj⟩ else 0
  refine ⟨Finset.univ.image f, g, ?_⟩
  intro z hz
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  rw [Finset.sum_image (fun i _ j _ hij => hf hij)]
  have hg : ∀ j, g (f j) = C j := by
    intro j
    simp [g, f, j.isLt]
  simpa only [hg, f, tailSum] using h z hz

private lemma leading_output {q : ℕ} {F : ℝ → ℝ} (D : Polynomial ℚ)
    (hD : D ∈ leadingIdeal q F) :
    ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 = D ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0 := by
  classical
  obtain ⟨s, C, h⟩ := hD
  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
  let T : ℕ → Polynomial ℚ := fun j => if j ∈ s then C j else 0
  refine ⟨m, Fin.cons D (fun j => T j.val), rfl, ?_⟩
  intro z hz
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, pow_one, Fin.cons_succ, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => aeval z (T j) * F (z ^ (q ^ (j + 1))))]
  have e : ∑ j ∈ Finset.range m, aeval z (T j) * F (z ^ (q ^ (j + 1))) =
      ∑ j ∈ s, aeval z (C j) * F (z ^ (q ^ (j + 1))) := by
    rw [← Finset.sum_subset hm (fun j _ hj => by simp [T, hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [T, hj]
  rw [e]
  exact h z hz

theorem main : H1 → H2 → H3 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 q α a F hq hα0 hα1 hb he
  have hnorm : ∃ m, Normalized q F m := he
  let m := Nat.find hnorm
  have hm : Normalized q F m := Nat.find_spec hnorm
  have hmin : ∀ n < m, ¬ Normalized q F n := fun _ hn => Nat.find_min hnorm hn
  let I := leadingIdeal q F
  let D := Submodule.IsPrincipal.generator I
  have hD : D ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨ord, P, hP, hPeq⟩ := leading_output D hD
  refine ⟨ord, P, ?_, hPeq⟩
  intro k
  let t := α ^ (q ^ k)
  have ht0 : 0 < t := pow_pos hα0 _
  have ht1 : t < 1 := pow_lt_one₀ hα0.le hα1 (pow_ne_zero _ (by omega))
  have ht : |(t : ℝ)| < 1 := by
    rw [abs_of_pos (by exact_mod_cast ht0 : 0 < (t : ℝ))]
    exact_mod_cast ht1
  obtain ⟨N, hind⟩ := (h1 q t a m hq ht0 ht1 hb hm hmin).exists
  obtain ⟨A, C, hA, hC⟩ := local_equation hq (h3 a hb) ht N hind (h2 q F m hq hm N)
  rw [hP]
  have hAI : A ∈ I := shifted_mem hC
  have hdvd : D ∣ A := by
    apply Ideal.mem_span_singleton.mp
    change A ∈ Submodule.span (Polynomial ℚ) {Submodule.IsPrincipal.generator I}
    rwa [Submodule.IsPrincipal.span_singleton_generator I]
  obtain ⟨E, hE⟩ := hdvd
  intro hd
  apply hA
  rw [hE, Polynomial.eval_mul, hd, zero_mul]

end

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
