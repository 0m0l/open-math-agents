import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1
/-!
# Projective roots and the defect of the Sylvester matrix

Use interpolation on all finite nodes after reserving the highest coefficient
for the value at infinity. Each Sylvester column vanishes under these independent
linear conditions, even when either polynomial is zero.
-/

open Polynomial Module
open scoped Polynomial

namespace ProjectiveDefect

noncomputable def restrictAt (S : Finset (Option ℝ)) (d : ℕ) :
    degreeLT ℝ d →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun i => (i.val.elim (lcoeff ℝ (d-1)) leval).comp (degreeLT ℝ d).subtype

lemma onto {d : ℕ} {S : Finset (Option ℝ)} (h : S.card ≤ d) :
    Function.Surjective (restrictAt S d) := by
  classical
  intro r
  let y (x : Option ℝ) := if hx : x ∈ S then r ⟨x,hx⟩ else 0
  let b := monomial (d-1) (y none)
  have bd : b.degree < (d : WithBot ℕ) := by
    by_cases hn : none ∈ S
    · have hp := (Finset.card_pos.mpr ⟨none,hn⟩).trans_le h
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.sub_lt hp (by decide : 0 < 1))
    · simp [b, y, hn]
  let w (x : ℝ) := y (some x) - b.eval x
  let q := Lagrange.interpolate S.eraseNone id w
  have inj : Set.InjOn (id : ℝ → ℝ) ↑S.eraseNone := Set.injOn_id _
  have hq : q.degree < (S.eraseNone.card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt w inj
  have qd : q.degree < (d : WithBot ℕ) :=
    hq.trans_le (by exact_mod_cast (Finset.card_eraseNone_le S).trans h)
  refine ⟨⟨b + q, mem_degreeLT.mpr ((degree_add_le _ _).trans_lt (max_lt bd qd))⟩, ?_⟩
  funext ⟨i,hi⟩
  cases i with
  | none =>
    have hq' : q.degree < ((d-1 : ℕ) : WithBot ℕ) := by
      rw [Finset.card_eraseNone_of_mem hi] at hq
      exact hq.trans_le (by exact_mod_cast Nat.sub_le_sub_right h 1)
    change (b+q).coeff (d-1) = _
    rw [coeff_add, coeff_eq_zero_of_degree_lt hq']
    simp [b, y, hi]
  | some x =>
    change (b+q).eval x = _
    have eq : q.eval x = w x :=
      Lagrange.eval_interpolate_at_node w inj (Finset.mem_eraseNone.mpr hi)
    rw [eval_add, eq]
    simp [w, y, hi]

lemma last_zero {m n : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ m) (z : f.coeff m = 0)
    (q : degreeLT ℝ n) : (f * q.val).coeff (m+n-1) = 0 := by
  by_cases e : q.val = 0
  · simp [e]
  have hq := mem_degreeLT.mp q.property
  rw [degree_eq_natDegree e] at hq
  have lt : q.val.natDegree < n := by exact_mod_cast hq
  rw [show m+n-1 = m+(n-1) by omega, coeff_mul_add_eq_of_natDegree_le hf (by omega), z, zero_mul]

end ProjectiveDefect

open ProjectiveDefect

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1.H1 := by
  intro m n f g S hf hg hs roots top
  have inc : LinearMap.range (sylvesterMap f g hf hg) ≤ LinearMap.ker (restrictAt S (m+n)) := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    rw [LinearMap.mem_ker]
    funext ⟨i,hi⟩
    cases i with
    | none =>
      change (f*q.val + g*p.val).coeff (m+n-1) = 0
      rw [coeff_add, last_zero hf (top hi).1 q, add_comm m n, last_zero hg (top hi).2 p,
        add_zero]
    | some x =>
      change (f*q.val + g*p.val).eval x = 0
      simp [(roots x hi).1, (roots x hi).2]
  have dims := (restrictAt S (m+n)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto hs), finrank_top, finrank_pi, Fintype.card_coe,
    finrank_eq_card_basis (degreeLT.basis ℝ (m+n)), Fintype.card_fin] at dims
  have bound := Submodule.finrank_mono inc
  rw [← toMatrix_sylvesterMap' f g hf hg, Matrix.rank_eq_finrank_range_toLin _
    (degreeLT.basis ℝ (m+n))
    (((degreeLT.basis ℝ m).prod (degreeLT.basis ℝ n)).reindex finSumFinEquiv),
    Matrix.toLin_toMatrix]
  omega
