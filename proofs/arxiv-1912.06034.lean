import OMAStatements.S_arxiv_1912_06034

/-! Counterexample of Fan and Sun type (the quadruple `{1, 7, 8, 15}`, which is `V(1, 7)` in the
classification of Yi, Gill and Bu, arXiv 2610.40694): `ML(1, 7, 8, 15) = 5/22`. This is below
`1/4`, and `5/22` is not of the form `s/(4s+1)`. The lower bound is attained at `t = 7/22`. For the
upper bound, the fractional part of `t` lies in one of fifteen closed intervals with rational end
points, and on each of them one runner is within `5/22` of an explicit integer. -/

namespace OMA.P_arxiv_1912_06034

open OMA.S_arxiv_1912_06034

/-- The four speeds. -/
def V : Fin 4 → ℕ := ![1, 7, 8, 15]

lemma V_inj : Function.Injective V := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [V]

lemma V_pos : ∀ i, 0 < V i := by
  intro i
  fin_cases i <;> simp [V]

lemma dist_le (x : ℝ) (k : ℤ) : distNearestInt x ≤ |x - k| := round_le x k

lemma dist_le_half (x : ℝ) : distNearestInt x ≤ 1 / 2 := abs_sub_round x

lemma le_dist (x c : ℝ) (a : ℤ) (hc : 0 ≤ c) (h1 : c ≤ x - a) (h2 : c ≤ (a + 1) - x) :
    c ≤ distNearestInt x := by
  unfold distNearestInt
  rcases le_or_gt (round x) a with h | h
  · have : ((round x : ℤ) : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (a : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma bddBelow_inf (t : ℝ) :
    BddBelow (Set.range fun i : Fin 4 => distNearestInt (t * (V i : ℝ))) :=
  (Set.finite_range _).bddBelow

lemma bddAbove_sup :
    BddAbove (Set.range fun t : ℝ => ⨅ i : Fin 4, distNearestInt (t * (V i : ℝ))) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (ciInf_le (bddBelow_inf t) 0).trans (dist_le_half _)

lemma cov {u : ℝ} {m : ℤ} (c : ℕ) (k : ℤ) (h1 : (k : ℝ) - 5 / 22 ≤ u * c)
    (h2 : u * c ≤ (k : ℝ) + 5 / 22) :
    |(u + m) * (c : ℝ) - ((k + m * c : ℤ) : ℝ)| ≤ 5 / 22 := by
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

lemma upper (t : ℝ) : (⨅ i : Fin 4, distNearestInt (t * (V i : ℝ))) ≤ 5 / 22 := by
  have key : ∃ i : Fin 4, ∃ k : ℤ, |t * (V i : ℝ) - k| ≤ 5 / 22 := by
    obtain ⟨u, m, hu0, hu1, rfl⟩ : ∃ u : ℝ, ∃ m : ℤ, 0 ≤ u ∧ u < 1 ∧ t = u + m :=
      ⟨Int.fract t, ⌊t⌋, Int.fract_nonneg t, Int.fract_lt_one t, by
        rw [add_comm, Int.floor_add_fract]⟩
    have c (i : Fin 4) (k : ℤ) (h1 : (k : ℝ) - 5 / 22 ≤ u * V i) (h2 : u * V i ≤ k + 5 / 22) :
        ∃ i : Fin 4, ∃ k : ℤ, |(u + m) * (V i : ℝ) - k| ≤ 5 / 22 := ⟨i, _, cov (V i) k h1 h2⟩
    by_cases h0 : u ≤ (5/22 : ℝ)
    · exact c 0 0 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h0
    by_cases h1 : u ≤ (49/176 : ℝ)
    · exact c 2 2 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h1
    by_cases h2 : u ≤ (7/22 : ℝ)
    · exact c 1 2 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h2
    by_cases h3 : u ≤ (23/66 : ℝ)
    · exact c 3 5 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h3
    by_cases h4 : u ≤ (71/176 : ℝ)
    · exact c 2 3 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h4
    by_cases h5 : u ≤ (71/154 : ℝ)
    · exact c 1 3 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h5
    by_cases h6 : u ≤ (53/110 : ℝ)
    · exact c 3 7 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h6
    by_cases h7 : u ≤ (93/176 : ℝ)
    · exact c 2 4 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h7
    by_cases h8 : u ≤ (181/330 : ℝ)
    · exact c 3 8 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h8
    by_cases h9 : u ≤ (93/154 : ℝ)
    · exact c 1 4 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h9
    by_cases h10 : u ≤ (115/176 : ℝ)
    · exact c 2 5 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h10
    by_cases h11 : u ≤ (15/22 : ℝ)
    · exact c 3 10 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h11
    by_cases h12 : u ≤ (115/154 : ℝ)
    · exact c 1 5 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h12
    by_cases h13 : u ≤ (137/176 : ℝ)
    · exact c 2 6 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
    push Not at h13
    exact c 0 1 (by simp [V] <;> linarith) (by simp [V] <;> linarith)
  obtain ⟨i, k, hk⟩ := key
  exact (ciInf_le (bddBelow_inf t) i).trans ((dist_le _ k).trans hk)

lemma lower : (5 / 22 : ℝ) ≤ ⨅ i : Fin 4, distNearestInt ((7 / 22 : ℝ) * (V i : ℝ)) := by
  apply le_ciInf
  intro i
  fin_cases i
  · exact le_dist _ _ 0 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 2 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 2 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
  · exact le_dist _ _ 4 (by norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)

lemma ML_V : ML V = 5 / 22 := by
  unfold ML
  apply le_antisymm
  · exact ciSup_le upper
  · exact lower.trans (le_ciSup bddAbove_sup (7 / 22 : ℝ))

end OMA.P_arxiv_1912_06034

open OMA.P_arxiv_1912_06034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_06034.main) := by
  intro h
  rcases h 4 (by norm_num) V V_inj V_pos with ⟨s, hs⟩ | hs
  · rw [ML_V] at hs
    have hpos : (0 : ℝ) < (4 : ℕ) * (s : ℝ) + 1 := by positivity
    rw [eq_div_iff hpos.ne'] at hs
    have h2 : (5 : ℝ) * (4 * s + 1) = 22 * s := by push_cast at hs; linarith
    have h3 : (5 : ℕ) * (4 * s + 1) = 22 * s := by exact_mod_cast h2
    omega
  · rw [ML_V] at hs
    norm_num at hs
