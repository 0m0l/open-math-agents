import OMAStatements.S_mo_372806

namespace OMA.X_mo_372806

open OMA.S_mo_372806 Polynomial

def w1 : Fin [3, 1].sum → Fin [3, 1].length := ![0, 0, 0, 1]
def w2 : Fin [3, 1].sum → Fin [3, 1].length := ![0, 0, 1, 0]
def w3 : Fin [3, 1].sum → Fin [3, 1].length := ![0, 1, 0, 0]

theorem words31 : sytWords [3, 1] = {w1, w2, w3} := by decide

theorem amajPoly31 : amajPoly [3, 1] = 1 + X ^ 2 + X ^ 3 := by
  unfold amajPoly
  rw [words31]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : amaj [3, 1] w1 = 0 := by decide
  have h2 : amaj [3, 1] w2 = 3 := by decide
  have h3 : amaj [3, 1] w3 = 2 := by decide
  rw [h1, h2, h3]
  ring

theorem root_exists : ∃ r : ℝ, r < -1 ∧ 1 + r ^ 2 + r ^ 3 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => 1 + x ^ 2 + x ^ 3) (Set.Icc (-2) (-1)) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => 1 + x ^ 2 + x ^ 3) (-2))
      ((fun x : ℝ => 1 + x ^ 2 + x ^ 3) (-1)) := by
    simp only [Set.mem_Icc]; norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := h h0
  refine ⟨r, ?_, hr⟩
  rcases lt_or_eq_of_le hr2 with h' | h'
  · exact h'
  · subst h'; norm_num at hr

end OMA.X_mo_372806

open OMA.X_mo_372806 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372806.main) := by
  intro h
  obtain ⟨K, c, A, B, hK, hA, hB, heq⟩ := h [3, 1] (by decide) (by decide)
  rw [amajPoly31] at heq
  obtain ⟨r, hr1, hr⟩ := root_exists
  have e := congrArg (fun p : Polynomial ℤ => aeval r p) heq
  simp only [map_mul, map_add, map_one, map_pow, aeval_X, aeval_C, map_multiset_prod,
    Multiset.map_map, Function.comp_def, map_sub] at e
  rw [hr, zero_mul] at e
  have habs : 1 < |r| := by rw [abs_of_neg (by linarith)]; linarith
  have hfac : ∀ a ∈ A, (1 : ℝ) - r ^ a ≠ 0 := by
    intro a ha h0
    have h2 : r ^ a = 1 := (sub_eq_zero.mp h0).symm
    have h1 : |r ^ a| = 1 := by rw [h2, abs_one]
    rw [abs_pow] at h1
    have : 1 < |r| ^ a := one_lt_pow₀ habs (Nat.pos_iff_ne_zero.mp (hA a ha))
    linarith
  have hprod : (A.map (fun a => (1 : ℝ) - r ^ a)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hmem
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp hmem
    exact hfac a ha h0
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr1; norm_num at hr1
  have hK' : (algebraMap ℤ ℝ K) ≠ 0 := by simpa using hK
  exact (mul_ne_zero (mul_ne_zero hK' (pow_ne_zero _ hr0)) hprod) e.symm
