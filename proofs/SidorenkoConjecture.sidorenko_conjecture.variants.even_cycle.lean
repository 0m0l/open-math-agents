import FormalConjectures.Wikipedia.SidorenkoConjecture

/-! Every closed walk gives a cycle homomorphism; the largest adjacency eigenvalue bounds the average degree and contributes to every even trace moment. -/

open Finset SimpleGraph Matrix

def c {W : Type} {G : SimpleGraph W} {r : W} {n : ℕ}
    (p : G.Walk r r) (hp : p.length = n + 3) : cycleGraph (n + 3) →g G where
  toFun i := p.getVert i.val
  map_rel' := by
    have s (i : Fin (n + 3)) : G.Adj (p.getVert i.val) (p.getVert (i + 1).val) := by
      have h := p.adj_getVert_succ (i := i.val) (by rw [hp]; exact i.isLt)
      by_cases hi : i.val + 1 < n + 3
      · simpa [Fin.val_add_one_of_lt' hi] using h
      · have he : i.val + 1 = n + 3 := by omega
        rw [show (i + 1).val = 0 by rw [Fin.val_add, Fin.val_one, he, Nat.mod_self],
          Walk.getVert_zero]
        rwa [he.trans hp.symm, Walk.getVert_length] at h
    intro i j h
    rcases cycleGraph_adj.mp h with h | h <;> rw [sub_eq_iff_eq_add'] at h
    · subst i
      exact (s j).symm
    · subst j
      exact s i

theorem t {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (n : ℕ) :
    (G.adjMatrix ℝ ^ (n + 3)).trace ≤ homCount (cycleGraph (n + 3)) G := by
  classical
  have hc := Fintype.card_le_of_injective
    (fun x : Σ r : W, {p : G.Walk r r // p.length = n + 3} => c x.2.1 x.2.2) (by
    rintro ⟨r, p, hp⟩ ⟨s, q, hq⟩ h
    have he (i : Fin (n + 3)) : p.getVert i.val = q.getVert i.val :=
      congrArg (fun f : cycleGraph (n + 3) →g G => f i) h
    obtain rfl : r = s := by simpa using he 0
    obtain rfl : p = q := by
      apply Walk.ext_getVert_le_length (hp.trans hq.symm)
      intro k hk
      by_cases hlt : k < n + 3
      · exact he ⟨k, hlt⟩
      · rw [show k = p.length by omega, Walk.getVert_length, hp, ← hq, Walk.getVert_length]
    rfl)
  rw [Fintype.card_sigma] at hc
  simp only [Matrix.trace, Matrix.diag_apply, G.adjMatrix_pow_apply_eq_card_walk]
  exact_mod_cast hc

theorem m {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) :
    ((Fintype.card G.Dart : ℝ) / Fintype.card W) ^ (2 * k) ≤
      (G.adjMatrix ℝ ^ (2 * k)).trace := by
  classical
  let A := G.adjMatrix ℝ
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let d := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix W W ℝ) U
  have hs : A = C (diagonal d) := hA.spectral_theorem
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ d univ_nonempty
  have hd : (d j • (1 : Matrix W W ℝ) - diagonal d).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => by simpa [d] using sub_nonneg.mpr (hj i (mem_univ i))
  have hp : (d j • (1 : Matrix W W ℝ) - A).PosSemidef := by
    rw [← show C (d j • (1 : Matrix W W ℝ) - diagonal d) = d j • 1 - A by rw [map_sub, map_smul, map_one, ← hs]]
    exact hd.mul_mul_conjTranspose_same (U : Matrix W W ℝ)
  have hb := hp.dotProduct_mulVec_nonneg (1 : W → ℝ)
  have ha : (Fintype.card G.Dart : ℝ) / Fintype.card W ≤ d j := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    rw [G.natCast_card_dart_eq_dotProduct]
    simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct, Finset.sum_sub_distrib] at hb ⊢
    linarith
  calc
    _ ≤ d j ^ (2 * k) := pow_le_pow_left₀ (by positivity) ha _
    _ ≤ ∑ i, d i ^ (2 * k) := Finset.single_le_sum
      (f := fun i => d i ^ (2 * k)) (fun i _ => (even_two_mul k).pow_nonneg _) (mem_univ j)
    _ = (A ^ (2 * k)).trace := by
      rw [hs, ← map_pow, diagonal_pow]
      simp [C, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]

theorem OMA.solution :
    type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle := by
  intro k hk W _ _ _ G _
  obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 3 := ⟨2 * k - 3, by omega⟩
  have ht := t G n
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← hn] at ht h
  rw [show (cycleGraph (2 * k)).edgeFinset.card = 2 * k by omega, homDensity, homDensity,
    SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
    ← G.dart_card_eq_twice_card_edges, Fintype.card_fin, Fintype.card_fin,
    sq, ← div_div, div_pow, div_le_div_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  exact (m G k).trans ht
