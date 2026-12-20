import OMAStatements.S_mo_427064

namespace OMA.P_mo_427064

open OMA.S_mo_427064
open scoped ContDiff Matrix.Norms.Elementwise

lemma eval_smul_left {n : ℕ} (T : Tensor n) (v w : Vec n) (c : ℝ) :
    eval T (c • v) w = c • eval T v w := by
  funext k
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma eval_smul_right {n : ℕ} (T : Tensor n) (v w : Vec n) (c : ℝ) :
    eval T v (c • w) = c • eval T v w := by
  funext k
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma geodesic_admissible (n : ℕ) : Admissible (@geodesic n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    unfold geodesic eval
    fun_prop
  · intro J K A B _ _ _ _ h v
    apply Prod.ext
    · rfl
    · change -eval J.2 (A.mulVec v) (A.mulVec v) =
        A.mulVec (-eval K.2 v v) + eval B v v
      rw [Matrix.mulVec_neg, h.2 v v]
      abel
  · intro J _ t _ v
    apply Prod.ext
    · rfl
    · change -eval J.2 (t • v) (t • v) = t ^ 2 • (-eval J.2 v v)
      rw [eval_smul_left, eval_smul_right, smul_smul, ← pow_two, smul_neg]

noncomputable def scale {n : ℕ} (J : Jet n) : ℝ :=
  if 0 < J.1.det then 1 else 2

lemma scale_pullback {n : ℕ} {J K : Jet n} {A : Mat n} {B : Tensor n}
    (hA : A.det ≠ 0) (h : PullsBack A B J K) : scale K = scale J := by
  have hd : K.1.det = (A.det * A.det) * J.1.det := by
    rw [h.1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm]
  have hp : 0 < K.1.det ↔ 0 < J.1.det := by
    rw [hd]
    exact mul_pos_iff_of_pos_left (mul_self_pos.mpr hA)
  simp only [scale, hp]

lemma push_smul {n : ℕ} (A : Mat n) (B : Tensor n) (v : Vec n)
    (c : ℝ) (s : Vec n × Vec n) :
    push A B v (c • s) = c • push A B v s := by
  apply Prod.ext
  · exact Matrix.mulVec_smul A c s.1
  · change A.mulVec (c • s.2) + eval B (c • s.1) v =
      c • (A.mulVec s.2 + eval B s.1 v)
    rw [Matrix.mulVec_smul, eval_smul_left, smul_add]

noncomputable def rescale {n : ℕ} (S : Rule n) : Rule n :=
  fun z => scale z.1 • S z

lemma rescale_admissible {n : ℕ} {S : Rule n} (h : Admissible S) :
    Admissible (rescale S) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : Continuous (fun z : Jet n × Vec n => z.1.1.det) :=
      (continuous_fst.comp continuous_fst).matrix_det
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    change Valid x.1 at hx
    rcases lt_or_gt_of_ne hx.2.1 with hn | hp
    · refine ⟨{z | z.1.1.det < 0}, isOpen_lt hd continuous_const, hn, ?_⟩
      refine ((h.1.const_smul (2 : ℝ)).mono Set.inter_subset_left).congr ?_
      intro z hz
      have hz' : z.1.1.det < 0 := hz.2
      simp [rescale, scale, not_lt_of_ge hz'.le]
    · refine ⟨{z | 0 < z.1.1.det}, isOpen_lt continuous_const hd, hp, ?_⟩
      refine ((h.1.const_smul (1 : ℝ)).mono Set.inter_subset_left).congr ?_
      intro z hz
      have hz' : 0 < z.1.1.det := hz.2
      simp [rescale, scale, hz']
  · intro J K A B hJ hK hA hB hJK v
    change scale J • S (J, A.mulVec v) = push A B v (scale K • S (K, v))
    rw [h.2.1 J K A B hJ hK hA hB hJK v, push_smul, scale_pullback hA hJK]
  · intro J hJ t ht v
    change scale J • S (J, t • v) =
      (t • (scale J • S (J, v)).1, t ^ 2 • (scale J • S (J, v)).2)
    rw [h.2.2 J hJ t ht v]
    exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

def flat (a : ℝ) : Jet 1 :=
  ((fun _ _ => a), 0)

lemma flat_det (a : ℝ) : (flat a).1.det = a :=
  Matrix.det_fin_one (flat a).1

lemma flat_valid {a : ℝ} (ha : a ≠ 0) : Valid (flat a) := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [flat_det] using ha
  · intro k i j
    rfl

lemma different_scales :
    ¬ ∃ c : ℝ, ∀ (n : ℕ) (J : Jet n), Valid J → ∀ v : Vec n,
      rescale geodesic (J, v) = c • geodesic (J, v) := by
  rintro ⟨c, hc⟩
  have hpos := congrArg (fun s : Vec 1 × Vec 1 => s.1 0)
    (hc 1 (flat 1) (flat_valid one_ne_zero) (fun _ => 1))
  have hneg := congrArg (fun s : Vec 1 × Vec 1 => s.1 0)
    (hc 1 (flat (-1)) (flat_valid (by norm_num)) (fun _ => 1))
  change scale (flat 1) * 1 = c * 1 at hpos
  change scale (flat (-1)) * 1 = c * 1 at hneg
  rw [scale, flat_det] at hpos hneg
  norm_num at hpos hneg
  linarith

end OMA.P_mo_427064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  open OMA.P_mo_427064 OMA.S_mo_427064 in
  intro h
  exact different_scales (h.2 (fun _ => rescale geodesic)
    (fun n => rescale_admissible (geodesic_admissible n)))
