import OMAStatements.S_mo_308567
import Mathlib

namespace OMA.S_mo_308567

section
variable {I : Type} [Fintype I] (E : Matrix I I ℕ) (hE : E * E = E)
include hE

lemma ent (i k : I) : E i k = ∑ l, E i l * E l k := by
  rw [← Matrix.mul_apply, hE]

lemma term_le (i l k : I) : E i l * E l k ≤ E i k := by
  rw [ent E hE i k]
  exact Finset.single_le_sum (f := fun l => E i l * E l k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ l)

lemma trans1 {a b c : I} (h1 : 1 ≤ E a b) (h2 : 1 ≤ E b c) : 1 ≤ E a c :=
  le_trans (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))) (term_le E hE a b c)

lemma diag_le (j : I) : E j j ≤ 1 := by
  have := term_le E hE j j j
  by_contra h
  push_neg at h
  nlinarith

lemma pair_le (i k a b : I) (hab : a ≠ b) : E i a * E a k + E i b * E b k ≤ E i k := by
  classical
  rw [ent E hE i k]
  have : ∑ l ∈ ({a, b} : Finset I), E i l * E l k ≤ ∑ l, E i l * E l k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab] at this
  exact this

lemma triple_le (i k a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    E i a * E a k + E i b * E b k + E i c * E c k ≤ E i k := by
  classical
  rw [ent E hE i k]
  have : ∑ l ∈ ({a, b, c} : Finset I), E i l * E l k ≤ ∑ l, E i l * E l k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at this
  omega

lemma offdiag (j j' : I) (hj : E j j = 1) (hj' : E j' j' = 1) (hne : j ≠ j') : E j j' = 0 := by
  have := pair_le E hE j j' j j' hne
  rw [hj, hj'] at this
  omega

lemma succ_exists {m l : I} (h : 1 ≤ E m l) : ∃ m', 1 ≤ E m m' ∧ 1 ≤ E m' l := by
  have hne : ∑ m', E m m' * E m' l ≠ 0 := by rw [← ent E hE]; omega
  obtain ⟨m', -, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨m', ?_, ?_⟩
  · have := left_ne_zero_of_mul hm'; omega
  · have := right_ne_zero_of_mul hm'; omega

lemma exists_v (l i : I) (hil : 1 ≤ E i l) : ∃ v, E v v = 1 ∧ 1 ≤ E v l := by
  by_contra hcon
  push_neg at hcon
  let T := {m : I // 1 ≤ E m l}
  let r : T → T → Prop := fun a b => 1 ≤ E b.1 a.1
  haveI : IsTrans T r := ⟨fun a b c h1 h2 => trans1 E hE h2 h1⟩
  haveI : Std.Irrefl r := ⟨fun a h => by
    have h1 := diag_le E hE a.1
    have h2 : E a.1 a.1 = 1 := by
      have : 1 ≤ E a.1 a.1 := h
      omega
    have := hcon a.1 h2
    have := a.2
    omega⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨a, -, ha⟩ := wf.has_min Set.univ ⟨⟨i, hil⟩, trivial⟩
  obtain ⟨m', h1, h2⟩ := succ_exists E hE a.2
  exact ha ⟨m', h2⟩ trivial h1

lemma key (i l k : I) (hll : E l l = 0) : E i l * E l k = 0 := by
  by_contra hne
  have hil : 1 ≤ E i l := by have := left_ne_zero_of_mul hne; omega
  have hlk : 1 ≤ E l k := by have := right_ne_zero_of_mul hne; omega
  obtain ⟨v, hvv, hvl⟩ := exists_v E hE l i hil
  have hET : E.transpose * E.transpose = E.transpose := by
    rw [← Matrix.transpose_mul, hE]
  obtain ⟨w, hww, hlw⟩ := exists_v E.transpose hET l k (by simpa using hlk)
  simp only [Matrix.transpose_apply] at hww hlw
  have hvl' : v ≠ l := by intro h; rw [h] at hvv; omega
  have hwl : w ≠ l := by intro h; rw [h] at hww; omega
  have hvw : v ≠ w := by
    intro h
    rw [← h] at hlw
    have := pair_le E hE v v v l hvl'
    rw [hvv] at this
    have : 1 ≤ E v l * E l v := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    omega
  have := triple_le E hE v w v l w hvl' hvw hwl.symm
  rw [hvv, hww] at this
  have : 1 ≤ E v l * E l w := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  omega

end

end OMA.S_mo_308567

open OMA.S_mo_308567 in
theorem OMA.solution : type_of% @OMA.S_mo_308567.main := by
  intro I _ E hE
  classical
  refine ⟨{j : I // E j j = 1}, inferInstance, inferInstance,
    Matrix.of fun i j => E i j.1, Matrix.of fun j k => E j.1 k, ?_, ?_⟩
  · ext i k
    rw [Matrix.mul_apply, ent E hE i k]
    simp only [Matrix.of_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => E j j = 1)) (by simp)
      (fun j => E i j * E j k)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l _ hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have : E l l = 0 := by have := diag_le E hE l; omega
    exact key E hE i l k this
  · ext j j'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← ent E hE, Matrix.one_apply]
    by_cases h : j = j'
    · subst h; simp [j.2]
    · rw [if_neg h]
      exact offdiag E hE j.1 j'.1 j.2 j'.2 (fun h' => h (Subtype.ext h'))
