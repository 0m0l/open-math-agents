import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).
--
-- Proof. Put u = (0,0) and v = (s,0) with s = c² (coordinates X = (p-u)·(v-u), Y = (p-u)×(v-u), no
-- division). All three triangle vertices lie in the lens |p-u| ≤ c, |p-v| ≤ c. Two of them, p and q,
-- lie on the same side of the line uv. With p = (a,b), q = (d,e), b,e ≥ 0, a ≤ d and |p-q| = c the
-- lens bounds give a² + 2be ≤ b² and (s-d)² + 2be ≤ e². If b,e > 0 then b ≥ 2e and e ≥ 2b, absurd;
-- if b = 0 then p = u; if e = 0 then q = v. Either way a vertex is u or v, which is excluded.

namespace Erdos132N7Lens

abbrev Pt := EuclideanSpace ℝ (Fin 2)

lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Coordinate along `v - u` (scaled by `|v - u|`). -/
noncomputable def cx (u v p : Pt) : ℝ := (p 0 - u 0) * (v 0 - u 0) + (p 1 - u 1) * (v 1 - u 1)

/-- Coordinate across `v - u` (scaled by `|v - u|`). -/
noncomputable def cy (u v p : Pt) : ℝ := (p 1 - u 1) * (v 0 - u 0) - (p 0 - u 0) * (v 1 - u 1)

lemma coord_sq (u v p q : Pt) :
    (cx u v p - cx u v q) ^ 2 + (cy u v p - cy u v q) ^ 2 = dist p q ^ 2 * dist v u ^ 2 := by
  rw [dist_sq_eq p q, dist_sq_eq v u]
  unfold cx cy
  ring

lemma eq_of_coord (u v p r : Pt) (c : ℝ) (hc : 0 < c) (hvu : dist v u = c)
    (h0 : cx u v p = cx u v r) (h1 : cy u v p = cy u v r) : p = r := by
  have h := coord_sq u v p r
  rw [h0, h1, hvu, sub_self, sub_self] at h
  have hs : 0 < c ^ 2 := pow_pos hc 2
  have h2 : dist p r ^ 2 = 0 := by
    have h3 : dist p r ^ 2 * c ^ 2 = 0 := by linarith [h]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · exact absurd h4 (ne_of_gt hs)
  have h5 : dist p r = 0 := by nlinarith [dist_nonneg (x := p) (y := r)]
  exact dist_eq_zero.mp h5

/-- Two points of the lens on one side of its axis, at distance equal to the axis length: one of
them is an end of the axis. -/
lemma lens_pair {s a b d e : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hp1 : a ^ 2 + b ^ 2 ≤ s ^ 2) (hp2 : (a - s) ^ 2 + b ^ 2 ≤ s ^ 2)
    (hq1 : d ^ 2 + e ^ 2 ≤ s ^ 2) (hq2 : (d - s) ^ 2 + e ^ 2 ≤ s ^ 2)
    (hpq : (d - a) ^ 2 + (e - b) ^ 2 = s ^ 2) (had : a ≤ d) :
    (a = 0 ∧ b = 0) ∨ (d = s ∧ e = 0) := by
  have ha : 0 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hd : d ≤ s := by nlinarith [sq_nonneg e, sq_nonneg (d - s)]
  have hda : 0 ≤ d - a := sub_nonneg.mpr had
  have hsd : 0 ≤ s - d := sub_nonneg.mpr hd
  have h1 : a ^ 2 + 2 * b * e ≤ b ^ 2 := by nlinarith [mul_nonneg ha hda]
  have h2 : (s - d) ^ 2 + 2 * b * e ≤ e ^ 2 := by nlinarith [mul_nonneg hda hsd]
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · left
    subst hb0
    exact ⟨by nlinarith [sq_nonneg a], rfl⟩
  · rcases eq_or_lt_of_le he with he0 | hepos
    · right
      subst he0
      exact ⟨by nlinarith [sq_nonneg (s - d)], rfl⟩
    · exfalso
      have hb2 : 2 * e ≤ b := by nlinarith [sq_nonneg a]
      have he2 : 2 * b ≤ e := by nlinarith [sq_nonneg (s - d)]
      linarith

lemma lens_pair_any {s a b d e : ℝ} (hs : 0 < s) (hbe : 0 ≤ b * e)
    (hp1 : a ^ 2 + b ^ 2 ≤ s ^ 2) (hp2 : (a - s) ^ 2 + b ^ 2 ≤ s ^ 2)
    (hq1 : d ^ 2 + e ^ 2 ≤ s ^ 2) (hq2 : (d - s) ^ 2 + e ^ 2 ≤ s ^ 2)
    (hpq : (d - a) ^ 2 + (e - b) ^ 2 = s ^ 2) :
    (a = 0 ∧ b = 0) ∨ (a = s ∧ b = 0) ∨ (d = 0 ∧ e = 0) ∨ (d = s ∧ e = 0) := by
  have hqp : (a - d) ^ 2 + (b - e) ^ 2 = s ^ 2 := by
    have h1 : (a - d) ^ 2 = (d - a) ^ 2 := by ring
    have h2 : (b - e) ^ 2 = (e - b) ^ 2 := by ring
    rw [h1, h2]
    exact hpq
  rcases mul_nonneg_iff.mp hbe with ⟨hb, he⟩ | ⟨hb, he⟩
  · rcases le_total a d with had | hda
    · rcases lens_pair hs hb he hp1 hp2 hq1 hq2 hpq had with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases lens_pair hs he hb hq1 hq2 hp1 hp2 hqp hda with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
  · have hb' : 0 ≤ -b := by linarith
    have he' : 0 ≤ -e := by linarith
    have hp1' : a ^ 2 + (-b) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hp1
    have hp2' : (a - s) ^ 2 + (-b) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hp2
    have hq1' : d ^ 2 + (-e) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hq1
    have hq2' : (d - s) ^ 2 + (-e) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hq2
    have hpq' : (d - a) ^ 2 + (-e - -b) ^ 2 = s ^ 2 := by
      have h : (-e - -b) ^ 2 = (e - b) ^ 2 := by ring
      rw [h]
      exact hpq
    have hqp' : (a - d) ^ 2 + (-b - -e) ^ 2 = s ^ 2 := by
      have h : (-b - -e) ^ 2 = (b - e) ^ 2 := by ring
      rw [h]
      exact hqp
    rcases le_total a d with had | hda
    · rcases lens_pair hs hb' he' hp1' hp2' hq1' hq2' hpq' had with h | h
      · exact Or.inl ⟨h.1, by linarith [h.2]⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, by linarith [h.2]⟩))
    · rcases lens_pair hs he' hb' hq1' hq2' hp1' hp2' hqp' hda with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩))
      · exact Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩)

/-- Two points within `c` of both ends of a segment `uv` of length `c`, at distance `c` from each
other and on the same side of the line `uv`: one of them is `u` or `v`. -/
lemma core (u v p q : Pt) (c : ℝ) (hc : 0 < c) (hvu : dist v u = c) (hpq : dist p q = c)
    (hpu : dist p u ≤ c) (hpv : dist p v ≤ c) (hqu : dist q u ≤ c) (hqv : dist q v ≤ c)
    (hsign : 0 ≤ cy u v p * cy u v q) : p = u ∨ p = v ∨ q = u ∨ q = v := by
  have hs : 0 < c ^ 2 := pow_pos hc 2
  have hu0 : cx u v u = 0 := by unfold cx; ring
  have hu1 : cy u v u = 0 := by unfold cy; ring
  have hv0 : cx u v v = c ^ 2 := by
    rw [← hvu, dist_sq_eq]
    unfold cx
    ring
  have hv1 : cy u v v = 0 := by unfold cy; ring
  have bound : ∀ r w : Pt, dist r w ≤ c →
      (cx u v r - cx u v w) ^ 2 + (cy u v r - cy u v w) ^ 2 ≤ (c ^ 2) ^ 2 := by
    intro r w hrw
    rw [coord_sq, hvu]
    have h0 : 0 ≤ dist r w := dist_nonneg
    have h2 : dist r w ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith [sq_nonneg c]
  have hp1 := bound p u hpu
  have hp2 := bound p v hpv
  have hq1 := bound q u hqu
  have hq2 := bound q v hqv
  rw [hu0, hu1, sub_zero, sub_zero] at hp1 hq1
  rw [hv0, hv1, sub_zero] at hp2 hq2
  have hpq' : (cx u v q - cx u v p) ^ 2 + (cy u v q - cy u v p) ^ 2 = (c ^ 2) ^ 2 := by
    rw [coord_sq, hvu, dist_comm, hpq]
    ring
  rcases lens_pair_any hs hsign hp1 hp2 hq1 hq2 hpq' with h | h | h | h
  · exact Or.inl (eq_of_coord u v p u c hc hvu (h.1.trans hu0.symm) (h.2.trans hu1.symm))
  · exact Or.inr (Or.inl
      (eq_of_coord u v p v c hc hvu (h.1.trans hv0.symm) (h.2.trans hv1.symm)))
  · exact Or.inr (Or.inr (Or.inl
      (eq_of_coord u v q u c hc hvu (h.1.trans hu0.symm) (h.2.trans hu1.symm))))
  · exact Or.inr (Or.inr (Or.inr
      (eq_of_coord u v q v c hc hvu (h.1.trans hv0.symm) (h.2.trans hv1.symm))))

end Erdos132N7Lens

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro x y z u v c hux huy huz hvx hvy hvz hxy hyz hzx huv hux' huy' huz' hvx' hvy' hvz'
  have hc : 0 < c := by
    by_contra hc
    push_neg at hc
    have h0 : dist u x = 0 := le_antisymm (hux'.trans hc) dist_nonneg
    exact hux (dist_eq_zero.mp h0)
  have hvu : dist v u = c := by rw [dist_comm]; exact huv
  have hxu : dist x u ≤ c := by rw [dist_comm]; exact hux'
  have hyu : dist y u ≤ c := by rw [dist_comm]; exact huy'
  have hzu : dist z u ≤ c := by rw [dist_comm]; exact huz'
  have hxv : dist x v ≤ c := by rw [dist_comm]; exact hvx'
  have hyv : dist y v ≤ c := by rw [dist_comm]; exact hvy'
  have hzv : dist z v ≤ c := by rw [dist_comm]; exact hvz'
  have hpig : 0 ≤ Erdos132N7Lens.cy u v x * Erdos132N7Lens.cy u v y ∨
      0 ≤ Erdos132N7Lens.cy u v y * Erdos132N7Lens.cy u v z ∨
      0 ≤ Erdos132N7Lens.cy u v z * Erdos132N7Lens.cy u v x := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3⟩ := h
    nlinarith [mul_pos_of_neg_of_neg h1 h2, sq_nonneg (Erdos132N7Lens.cy u v y)]
  rcases hpig with h | h | h
  · rcases Erdos132N7Lens.core u v x y c hc hvu hxy hxu hxv hyu hyv h with h' | h' | h' | h'
    · exact hux h'.symm
    · exact hvx h'.symm
    · exact huy h'.symm
    · exact hvy h'.symm
  · rcases Erdos132N7Lens.core u v y z c hc hvu hyz hyu hyv hzu hzv h with h' | h' | h' | h'
    · exact huy h'.symm
    · exact hvy h'.symm
    · exact huz h'.symm
    · exact hvz h'.symm
  · rcases Erdos132N7Lens.core u v z x c hc hvu hzx hzu hzv hxu hxv h with h' | h' | h' | h'
    · exact huz h'.symm
    · exact hvz h'.symm
    · exact hux h'.symm
    · exact hvx h'.symm
