import OMAStatements.S_mo_491943

open OMA.S_mo_491943
open MvPolynomial

namespace BisectorProof

noncomputable abbrev x : PlanePoly := X 0
noncomputable abbrev y : PlanePoly := X 1

lemma xfoot (p q : Point) : IsNormalFoot x p q ↔ q 0 = 0 ∧ p 1 = q 1 := by
  simp [IsNormalFoot, x, pderiv_X, sub_eq_zero]

lemma yfoot (p q : Point) : IsNormalFoot y p q ↔ q 1 = 0 ∧ q 0 = p 0 := by
  simp [IsNormalFoot, y, pderiv_X, neg_sub, sub_eq_zero]

lemma same : DefinesBisector x x 0 := by
  intro p
  let q : Point := ![0, p 1]
  have hq : IsNormalFoot x p q := (xfoot p q).2 (by simp [q])
  exact iff_of_true (by simp) ⟨q, q, hq, hq, rfl⟩

lemma perpendicular : DefinesBisector x y (x ^ 2 - y ^ 2) := by
  intro p
  simp only [map_sub, map_pow, eval_X, x, y, sub_eq_zero]
  change p 0 ^ 2 = p 1 ^ 2 ↔ _
  constructor
  · intro h
    let q : Point := ![0, p 1]
    let r : Point := ![p 0, 0]
    exact ⟨q, r, (xfoot p q).2 (by simp [q]), (yfoot p r).2 (by simp [r]),
      by simpa [sqDist, q, r] using h⟩
  · rintro ⟨q, r, hq, hr, hd⟩
    obtain ⟨hq0, hq1⟩ := (xfoot p q).1 hq
    obtain ⟨hr1, hr0⟩ := (yfoot p r).1 hr
    simpa [sqDist, hq0, ← hq1, hr1, hr0] using hd

lemma cdeg (h : PlanePoly) (hh : h.totalDegree = 0) : h = C (h.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  · rw [coeff_C, if_neg (Ne.symm hd)]
    by_contra hn
    have hm : d ∈ h.support := mem_support_iff.mpr hn
    have hs : d.sum (fun _ e => e) ≤ h.totalDegree := by exact?
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hz
      exact hd (Finsupp.ext (by simpa using hz))
    have hj : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
    have hb : d i ≤ d.sum (fun _ e => e) := by
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hj
    omega

end BisectorProof

theorem OMA.solution : type_of% @OMA.S_mo_491943.main := by
  open BisectorProof in
  rintro ⟨D, hD⟩
  obtain ⟨h, _, hd, hmin⟩ := hD x x ⟨0, same⟩
  obtain ⟨k, hk, hkd, _⟩ := hD x y ⟨x ^ 2 - y ^ 2, perpendicular⟩
  have hz : h.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using hmin 0 same)
  have he : x.totalDegree = y.totalDegree := by simp [x, y]
  rw [← he, ← hd, hz] at hkd
  have hc := cdeg k hkd
  have htest (p : Point) : eval p k = 0 ↔ p 0 ^ 2 = p 1 ^ 2 := by
    rw [hk p, ← perpendicular p]
    simp [x, y, sub_eq_zero]
  have hzero : k.coeff 0 = 0 := by
    have hp := (htest ![0, 0]).2 (by simp)
    rw [hc, eval_C] at hp
    exact hp
  have hp := (htest ![1, 0]).1 (by
    rw [hc, eval_C]
    exact hzero)
  norm_num at hp
