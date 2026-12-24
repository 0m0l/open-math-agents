import OMAReductions.R_erdos_132_R1_H1_R1_H4_R1

-- Step erdos-132.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R1.H4.R1
-- Credit: @ordinarybob
-- H1 := ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → A.card ≤ 8 →
--   (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
--   2 ≤ (rareDistances A).card

open Finset Prod
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-132.R1.H1.R2.H1.lean (via LTS Wiki)
namespace Erdos132R1H1R2H1

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma eq_of_coord_eq {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  have hsq : dist p q ^ 2 = 0 := by rw [dist_sq_eq, h0, h1]; ring
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private def ptLt (p q : Pt) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private lemma ptLt_asymm {p q : Pt} (h : ptLt p q) : ¬ ptLt q p := by
  rcases h with h | ⟨h0, h1⟩ <;> rintro (h' | ⟨h0', h1'⟩) <;> linarith

private lemma ptLt_or_of_ne {p q : Pt} (hne : p ≠ q) : ptLt p q ∨ ptLt q p := by
  rcases lt_trichotomy (p 0) (q 0) with h | h0 | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · exact False.elim (hne (eq_of_coord_eq h0 h1))
    · exact Or.inr (Or.inr ⟨h0.symm, h1⟩)
  · exact Or.inr (Or.inl h)

private lemma two_mul_pairMultiplicity (A : Finset Pt) (d : ℝ) :
    2 * pairMultiplicity A d = (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
  set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  set S1 := S.filter (fun p => ptLt p.1 p.2)
  set S2 := S.filter (fun p => ptLt p.2 p.1)
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro p hp1 hp2
    exact ptLt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [S1, S2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
      rcases ptLt_or_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hcard : S1.card = S2.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hlt⟩
      rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
      rcases mem_offDiag.mp hpo with ⟨hp1, hp2, hne⟩
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, ?_⟩, hlt⟩
      change dist p.2 p.1 = d
      rw [dist_comm]; exact hdist
    · intro p _ q _ h
      exact swap_injective h
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hlt⟩
      rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
      rcases mem_offDiag.mp hpo with ⟨hp1, hp2, hne⟩
      refine ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, ?_⟩, hlt⟩, swap_swap p⟩
      change dist p.2 p.1 = d
      rw [dist_comm]; exact hdist
  have hS : S.card = 2 * S1.card := by
    rw [← hunion, card_union_of_disjoint hdisj, hcard, two_mul]
  change 2 * (S.card / 2) = S.card
  omega

private lemma pairMultiplicity_pos_of_mem_image {A : Finset Pt} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  rcases mem_image.mp hd with ⟨p, hp, rfl⟩
  have hmem : p ∈ A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2) :=
    mem_filter.mpr ⟨hp, rfl⟩
  have hpos : 0 < (A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2)).card :=
    card_pos.mpr ⟨p, hmem⟩
  have h2 := two_mul_pairMultiplicity A (dist p.1 p.2)
  omega

private lemma mem_rareDistances_iff (A : Finset Pt) (d : ℝ) :
    d ∈ rareDistances A ↔
      d ∈ A.offDiag.image (fun p => dist p.1 p.2) ∧ pairMultiplicity A d ≤ A.card := by
  simp only [rareDistances, mem_filter]
  constructor
  · rintro ⟨hd, _, hle⟩; exact ⟨hd, hle⟩
  · rintro ⟨hd, hle⟩; exact ⟨hd, pairMultiplicity_pos_of_mem_image hd, hle⟩

private lemma two_mul_sum_pairMultiplicity (A : Finset Pt) :
    2 * ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), pairMultiplicity A d =
      A.card * (A.card - 1) := by
  rw [mul_sum]
  have h1 :
      ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), 2 * pairMultiplicity A d =
        ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
    sum_congr rfl fun d _ => two_mul_pairMultiplicity A d
  rw [h1, ← card_eq_sum_card_image (fun p => dist p.1 p.2) A.offDiag,
    offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma two_mul_pairMultiplicity_eq_sum_deg (A : Finset Pt) (d : ℝ) :
    2 * pairMultiplicity A d =
      ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = d)).card := by
  rw [two_mul_pairMultiplicity]
  set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hmaps : ∀ p ∈ S, p.1 ∈ A := fun p hp =>
    (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun v hv => ?_
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpS, hp1⟩
    rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
    rcases mem_offDiag.mp hpo with ⟨_, hp2, hne⟩
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hp2⟩, ?_⟩
    · intro heq; exact hne (hp1.trans heq.symm)
    · simpa only [hp1] using hdist
  · intro p hp q hq h2
    have hp1 : p.1 = v := (mem_filter.mp hp).2
    have hq1 : q.1 = v := (mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) h2
  · intro u hu
    rcases mem_filter.mp hu with ⟨hue, hdist⟩
    rcases mem_erase.mp hue with ⟨hne, huA⟩
    exact ⟨(v, u), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hv, huA, hne.symm⟩, hdist⟩, rfl⟩, rfl⟩

private lemma equilateral_fourth_point_cases {x y R da db dc : ℝ}
    (h1 : 3 * x ^ 2 + y ^ 2 = 3 * da)
    (h2 : 3 * (x - 1) ^ 2 + y ^ 2 = 3 * db)
    (h3 : 3 * (x - 1 / 2) ^ 2 + (y - 3 / 2) ^ 2 = 3 * dc)
    (ha : da = 1 ∨ da = R) (hb : db = 1 ∨ db = R) (hc : dc = 1 ∨ dc = R)
    (hda : 0 < da) (hdb : 0 < db) (hdc : 0 < dc) :
    (R = 1 / 3 ∧ x = 1 / 2 ∧ y = 1 / 2) ∨
    (R = 3 ∧ ((x = 1 / 2 ∧ y = -3 / 2) ∨ (x = -1 / 2 ∧ y = 3 / 2) ∨ (x = 3 / 2 ∧ y = 3 / 2))) ∨
    (R ^ 2 - 4 * R + 1 = 0 ∧
      ((x = 1 / 2 ∧ y = (2 * R - 1) / 2) ∨
       (x = R / 2 ∧ y = (2 - R) / 2) ∨
       (x = (2 - R) / 2 ∧ y = (2 - R) / 2))) := by
  have hx : x = (1 + da - db) / 2 := by linarith
  have hy : y = (1 + da + db - 2 * dc) / 2 := by linarith
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rw [ha] at h1 hx hy hda <;> rw [hb] at h2 hx hy hdb <;> rw [hc] at h3 hy hdc
  · exfalso; nlinarith only [h1, hx, hy]
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hdc]
    exact ⟨hR, Or.inl ⟨by linarith only [hx], by linarith only [hy, hR]⟩⟩
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hdb]
    exact ⟨hR, Or.inr (Or.inl ⟨by linarith only [hx, hR], by linarith only [hy, hR]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inr (Or.inr ⟨by linarith only [hx], by linarith only [hy]⟩)⟩
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hda]
    exact ⟨hR, Or.inr (Or.inr ⟨by linarith only [hx, hR], by linarith only [hy, hR]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inr (Or.inl ⟨by linarith only [hx], by linarith only [hy]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inl ⟨by linarith only [hx], by linarith only [hy]⟩⟩
  · left
    exact ⟨by nlinarith only [h1, hx, hy], by linarith only [hx], by linarith only [hy]⟩

private lemma no_two_fourth_points {xp yp xq yq R dpq : ℝ}
    (hpq_eq : 3 * (xp - xq) ^ 2 + (yp - yq) ^ 2 = 3 * dpq)
    (hpq_pos : 0 < dpq) (hpq_or : dpq = 1 ∨ dpq = R)
    (hp_cases :
      (R = 1 / 3 ∧ xp = 1 / 2 ∧ yp = 1 / 2) ∨
      (R = 3 ∧ ((xp = 1 / 2 ∧ yp = -3 / 2) ∨ (xp = -1 / 2 ∧ yp = 3 / 2) ∨
        (xp = 3 / 2 ∧ yp = 3 / 2))) ∨
      (R ^ 2 - 4 * R + 1 = 0 ∧
        ((xp = 1 / 2 ∧ yp = (2 * R - 1) / 2) ∨
         (xp = R / 2 ∧ yp = (2 - R) / 2) ∨
         (xp = (2 - R) / 2 ∧ yp = (2 - R) / 2))))
    (hq_cases :
      (R = 1 / 3 ∧ xq = 1 / 2 ∧ yq = 1 / 2) ∨
      (R = 3 ∧ ((xq = 1 / 2 ∧ yq = -3 / 2) ∨ (xq = -1 / 2 ∧ yq = 3 / 2) ∨
        (xq = 3 / 2 ∧ yq = 3 / 2))) ∨
      (R ^ 2 - 4 * R + 1 = 0 ∧
        ((xq = 1 / 2 ∧ yq = (2 * R - 1) / 2) ∨
         (xq = R / 2 ∧ yq = (2 - R) / 2) ∨
         (xq = (2 - R) / 2 ∧ yq = (2 - R) / 2)))) : False := by
  rcases hp_cases with ⟨hR, hxp, hyp⟩ | ⟨hR, hp3⟩ | ⟨hR, hp3⟩ <;>
    rcases hq_cases with ⟨hR', hxq, hyq⟩ | ⟨hR', hq3⟩ | ⟨hR', hq3⟩
  · nlinarith only [hpq_eq, hpq_pos, hxp, hyp, hxq, hyq]
  · linarith only [hR, hR']
  · rw [hR] at hR'; norm_num at hR'
  · linarith only [hR, hR']
  · rcases hp3 with ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ <;>
      rcases hq3 with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ <;>
      rcases hpq_or with hd | hd <;>
      nlinarith only [hpq_eq, hpq_pos, hR, hxp, hyp, hxq, hyq, hd]
  · rw [hR] at hR'; norm_num at hR'
  · rw [hR'] at hR; norm_num at hR
  · rw [hR'] at hR; norm_num at hR
  · have h_not_2R : dpq ≠ 2 * R := by
      intro h2R
      rcases hpq_or with hd | hd
      · have hval : R = 1 / 2 := by linarith only [h2R, hd]
        rw [hval] at hR; norm_num at hR
      · have hval : R = 0 := by linarith only [h2R, hd]
        rw [hval] at hR; norm_num at hR
    rcases hp3 with ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ <;>
      rcases hq3 with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]

private lemma no_equilateral_in_five_two_dist {a b c p q : Pt} {s t : ℝ}
    (hab_ne : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) (hcp : c ≠ p)
    (haq : a ≠ q) (hbq : b ≠ q) (hcq : c ≠ q) (hpq : p ≠ q)
    (hab : dist a b = s) (hbc : dist b c = s) (hca : dist c a = s)
    (hpa : dist p a = s ∨ dist p a = t) (hpb : dist p b = s ∨ dist p b = t)
    (hpc : dist p c = s ∨ dist p c = t)
    (hqa : dist q a = s ∨ dist q a = t) (hqb : dist q b = s ∨ dist q b = t)
    (hqc : dist q c = s ∨ dist q c = t)
    (hpq_d : dist p q = s ∨ dist p q = t) : False := by
  have hs : 0 < s := hab ▸ dist_pos.mpr hab_ne
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  set u0 := b 0 - a 0
  set u1 := b 1 - a 1
  set v0 := 2 * (c 0 - a 0) - u0
  set v1 := 2 * (c 1 - a 1) - u1
  have hu : u0 ^ 2 + u1 ^ 2 = s ^ 2 := by
    have h := dist_sq_eq a b; rw [hab] at h; linarith
  have hca_sq : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = s ^ 2 := by
    have h := dist_sq_eq c a; rw [hca] at h; linarith
  have hbc_sq : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = s ^ 2 := by
    have h := dist_sq_eq b c; rw [hbc] at h; linarith
  have hcb_diff : (c 0 - a 0 - u0) ^ 2 + (c 1 - a 1 - u1) ^ 2 = s ^ 2 := by
    have h0 : c 0 - a 0 - u0 = -(b 0 - c 0) := by dsimp only [u0]; ring
    have h1 : c 1 - a 1 - u1 = -(b 1 - c 1) := by dsimp only [u1]; ring
    rw [h0, h1]; nlinarith
  have huv : u0 * v0 + u1 * v1 = 0 := by
    dsimp only [v0, v1]; linarith
  have hv : v0 ^ 2 + v1 ^ 2 = 3 * s ^ 2 := by
    dsimp only [v0, v1]; linarith
  let X : Pt → ℝ := fun z => ((z 0 - a 0) * u0 + (z 1 - a 1) * u1) / s ^ 2
  let Y : Pt → ℝ := fun z => ((z 0 - a 0) * v0 + (z 1 - a 1) * v1) / s ^ 2
  have hdist_xy : ∀ z w : Pt,
      3 * (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = 3 * (dist z w ^ 2 / s ^ 2) := by
    intro z w
    set dx := z 0 - w 0
    set dy := z 1 - w 1
    have hX : X z - X w = (dx * u0 + dy * u1) / s ^ 2 := by
      dsimp only [X, dx, dy]; ring
    have hY : Y z - Y w = (dx * v0 + dy * v1) / s ^ 2 := by
      dsimp only [Y, dx, dy]; ring
    rw [hX, hY, dist_sq_eq z w]
    have hdet : (u0 * v1 - u1 * v0) ^ 2 = 3 * s ^ 4 := by
      have hid0 : (u0 * v1 - u1 * v0) ^ 2 =
          (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) - (u0 * v0 + u1 * v1) ^ 2 := by ring
      rw [hid0, hu, hv, huv]; ring
    have hid :
        (v0 ^ 2 + v1 ^ 2) * (dx * u0 + dy * u1) ^ 2 +
          (u0 ^ 2 + u1 ^ 2) * (dx * v0 + dy * v1) ^ 2 -
          2 * (u0 * v0 + u1 * v1) * (dx * u0 + dy * u1) * (dx * v0 + dy * v1) =
          (u0 * v1 - u1 * v0) ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
    have hnum :
        3 * s ^ 2 * (dx * u0 + dy * u1) ^ 2 + s ^ 2 * (dx * v0 + dy * v1) ^ 2 =
          3 * s ^ 4 * (dx ^ 2 + dy ^ 2) := by
      rw [hu, hv, huv, hdet] at hid; linarith only [hid]
    have hs2_ne : s ^ 2 ≠ 0 := ne_of_gt hs2
    have hnum' :
        3 * (dx * u0 + dy * u1) ^ 2 + (dx * v0 + dy * v1) ^ 2 =
          3 * s ^ 2 * (dx ^ 2 + dy ^ 2) := by
      apply mul_left_cancel₀ hs2_ne
      linarith only [hnum]
    have hgoal :
        3 * ((dx * u0 + dy * u1) / s ^ 2) ^ 2 + ((dx * v0 + dy * v1) / s ^ 2) ^ 2 =
          (3 * (dx * u0 + dy * u1) ^ 2 + (dx * v0 + dy * v1) ^ 2) / s ^ 4 := by ring
    rw [hgoal, hnum']
    have hs4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [hs4]
    field_simp [hs2_ne]
    rfl
  have hXa : X a = 0 := by dsimp only [X]; ring
  have hYa : Y a = 0 := by dsimp only [Y]; ring
  have hXb : X b = 1 := by
    dsimp only [X]
    have hnum : (b 0 - a 0) * u0 + (b 1 - a 1) * u1 = s ^ 2 := by
      dsimp only [u0, u1] at hu ⊢; linarith
    rw [hnum, div_self (ne_of_gt hs2)]
  have hYb : Y b = 0 := by
    dsimp only [Y]
    have hnum : (b 0 - a 0) * v0 + (b 1 - a 1) * v1 = 0 := by
      dsimp only [u0, u1] at huv; linarith
    rw [hnum, zero_div]
  have hXc : X c = 1 / 2 := by
    dsimp only [X]
    have hnum : (c 0 - a 0) * u0 + (c 1 - a 1) * u1 = s ^ 2 / 2 := by linarith
    rw [hnum]; field_simp [ne_of_gt hs2]
  have hYc : Y c = 3 / 2 := by
    dsimp only [Y]
    have hnum : (c 0 - a 0) * v0 + (c 1 - a 1) * v1 = 3 * s ^ 2 / 2 := by
      dsimp only [v0, v1]; linarith
    rw [hnum]; field_simp [ne_of_gt hs2]
  set R := t ^ 2 / s ^ 2
  have hD_or : ∀ z w : Pt, dist z w = s ∨ dist z w = t →
      dist z w ^ 2 / s ^ 2 = 1 ∨ dist z w ^ 2 / s ^ 2 = R := by
    intro z w h
    rcases h with h | h
    · left; rw [h, div_self (ne_of_gt hs2)]
    · right; rw [h]
  have hD_pos : ∀ z w : Pt, z ≠ w → 0 < dist z w ^ 2 / s ^ 2 := fun z w hne =>
    div_pos (sq_pos_of_pos (dist_pos.mpr hne)) hs2
  have h_pt := fun (z : Pt) (hza : a ≠ z) (hzb : b ≠ z) (hzc : c ≠ z)
      (h1 : dist z a = s ∨ dist z a = t) (h2 : dist z b = s ∨ dist z b = t)
      (h3 : dist z c = s ∨ dist z c = t) => by
    have e1 := hdist_xy z a; rw [hXa, hYa, sub_zero, sub_zero] at e1
    have e2 := hdist_xy z b; rw [hXb, hYb, sub_zero] at e2
    have e3 := hdist_xy z c; rw [hXc, hYc] at e3
    exact equilateral_fourth_point_cases e1 e2 e3
      (hD_or z a h1) (hD_or z b h2) (hD_or z c h3)
      (hD_pos z a hza.symm) (hD_pos z b hzb.symm) (hD_pos z c hzc.symm)
  exact no_two_fourth_points (hdist_xy p q) (hD_pos p q hpq) (hD_or p q hpq_d)
    (h_pt p hap hbp hcp hpa hpb hpc) (h_pt q haq hbq hcq hqa hqb hqc)

private lemma exists_two_of_two_le_card {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := card_pos.mp h1
  rcases mem_erase.mp hq with ⟨hqp, hqS⟩
  exact ⟨p, hp, q, hqS, hqp.symm⟩

private lemma exists_three_of_three_le_card {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ u3 ∈ S, u1 ≠ u2 ∧ u2 ≠ u3 ∧ u1 ≠ u3 := by
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 2 ≤ (S.erase u1).card := by rw [card_erase_of_mem hu1]; omega
  obtain ⟨u2, hu2, u3, hu3, h23⟩ := exists_two_of_two_le_card h1
  rcases mem_erase.mp hu2 with ⟨h21, hu2S⟩
  rcases mem_erase.mp hu3 with ⟨h31, hu3S⟩
  exact ⟨u1, hu1, u2, hu2S, u3, hu3S, h21.symm, h23, h31.symm⟩

private lemma no_triangle_of_two_dist_card_ge_five {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t)
    {a b c : Pt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : dist a b = s) (hbc : dist b c = s) (hca : dist c a = s) : False := by
  set T := ((S.erase a).erase b).erase c
  have hT : 2 ≤ T.card := by
    have hb1 : b ∈ S.erase a := mem_erase.mpr ⟨hab_ne.symm, hb⟩
    have hc2 : c ∈ (S.erase a).erase b :=
      mem_erase.mpr ⟨hbc_ne.symm, mem_erase.mpr ⟨hca_ne, hc⟩⟩
    rw [card_erase_of_mem hc2, card_erase_of_mem hb1, card_erase_of_mem ha]
    omega
  obtain ⟨p, hpT, q, hqT, hpq⟩ := exists_two_of_two_le_card hT
  have hmem : ∀ z ∈ T, z ∈ S ∧ a ≠ z ∧ b ≠ z ∧ c ≠ z := by
    intro z hz
    rcases mem_erase.mp hz with ⟨hzc, hz1⟩
    rcases mem_erase.mp hz1 with ⟨hzb, hz2⟩
    rcases mem_erase.mp hz2 with ⟨hza, hzS⟩
    exact ⟨hzS, hza.symm, hzb.symm, hzc.symm⟩
  obtain ⟨hpS, hap, hbp, hcp⟩ := hmem p hpT
  obtain ⟨hqS, haq, hbq, hcq⟩ := hmem q hqT
  exact no_equilateral_in_five_two_dist hab_ne hap hbp hcp haq hbq hcq hpq hab hbc hca
    (h2 p hpS a ha hap.symm) (h2 p hpS b hb hbp.symm) (h2 p hpS c hc hcp.symm)
    (h2 q hqS a ha haq.symm) (h2 q hqS b hb hbq.symm) (h2 q hqS c hc hcq.symm)
    (h2 p hpS q hqS hpq)

private lemma deg_le_two_of_two_dist_card_ge_five {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t)
    {v : Pt} (hv : v ∈ S) :
    ((S.erase v).filter (fun u => dist v u = s)).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ ((S.erase v).filter (fun u => dist v u = s)).card := by omega
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h23, h13⟩ := exists_three_of_three_le_card h3
  rcases mem_filter.mp hu1 with ⟨hu1e, hd1⟩
  rcases mem_filter.mp hu2 with ⟨hu2e, hd2⟩
  rcases mem_filter.mp hu3 with ⟨hu3e, hd3⟩
  rcases mem_erase.mp hu1e with ⟨hv1, hu1S⟩
  rcases mem_erase.mp hu2e with ⟨hv2, hu2S⟩
  rcases mem_erase.mp hu3e with ⟨hv3, hu3S⟩
  rcases h2 u1 hu1S u2 hu2S h12 with h12s | h12t
  · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu1S hu2S
      hv1.symm h12 hv2 hd1 h12s (dist_comm v u2 ▸ hd2)
  · rcases h2 u2 hu2S u3 hu3S h23 with h23s | h23t
    · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu2S hu3S
        hv2.symm h23 hv3 hd2 h23s (dist_comm v u3 ▸ hd3)
    · rcases h2 u1 hu1S u3 hu3S h13 with h13s | h13t
      · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu1S hu3S
          hv1.symm h13 hv3 hd1 h13s (dist_comm v u3 ▸ hd3)
      · have h2' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = t ∨ dist x y = s :=
          fun x hx y hy hne => (h2 x hx y hy hne).symm
        exact no_triangle_of_two_dist_card_ge_five hcard h2' hu1S hu2S hu3S
          h12 h23 h13.symm h12t h23t (dist_comm u1 u3 ▸ h13t)

private lemma card_eq_five_and_deg_eq_two {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t) :
    S.card = 5 ∧ s ≠ t ∧
      ∀ v ∈ S, ((S.erase v).filter (fun u => dist v u = s)).card = 2 ∧
               ((S.erase v).filter (fun u => dist v u = t)).card = 2 := by
  have h2' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = t ∨ dist x y = s :=
    fun x hx y hy hne => (h2 x hx y hy hne).symm
  have hsub : ∀ v ∈ S,
      S.erase v ⊆ (S.erase v).filter (fun u => dist v u = s) ∪
                  (S.erase v).filter (fun u => dist v u = t) := by
    intro v hv u hu
    rcases mem_erase.mp hu with ⟨huv, huS⟩
    rcases h2 v hv u huS huv.symm with hs | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, ht⟩)
  have hcard5 : S.card = 5 := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have hle1 := deg_le_two_of_two_dist_card_ge_five hcard h2 hv
    have hle2 := deg_le_two_of_two_dist_card_ge_five hcard h2' hv
    have hle : (S.erase v).card ≤ 4 :=
      (card_le_card (hsub v hv)).trans
        ((card_union_le _ _).trans (by omega))
    rw [card_erase_of_mem hv] at hle
    omega
  have hdeg : ∀ v ∈ S,
      ((S.erase v).filter (fun u => dist v u = s)).card = 2 ∧
      ((S.erase v).filter (fun u => dist v u = t)).card = 2 := by
    intro v hv
    have hle1 := deg_le_two_of_two_dist_card_ge_five hcard h2 hv
    have hle2 := deg_le_two_of_two_dist_card_ge_five hcard h2' hv
    have hge : 4 ≤ ((S.erase v).filter (fun u => dist v u = s)).card +
                   ((S.erase v).filter (fun u => dist v u = t)).card := by
      have h4 : (S.erase v).card = 4 := by rw [card_erase_of_mem hv]; omega
      calc 4 = (S.erase v).card := h4.symm
        _ ≤ _ := (card_le_card (hsub v hv)).trans (card_union_le _ _)
    omega
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have hfilt : (S.erase v).filter (fun u => dist v u = s) = S.erase v := by
      ext u
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hu
      rcases mem_erase.mp hu with ⟨huv, huS⟩
      rcases h2 v hv u huS huv.symm with h | h <;> exact h
    have h4 : (S.erase v).card = 4 := by rw [card_erase_of_mem hv]; omega
    have h2v := (hdeg v hv).1
    rw [hfilt, h4] at h2v
    omega
  exact ⟨hcard5, hst, hdeg⟩

private lemma exists_two_dists_of_card_le_two {A : Finset Pt}
    (hle : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 2) :
    ∃ s t : ℝ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = s ∨ dist x y = t := by
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  by_cases h0 : D.card = 0
  · refine ⟨0, 0, fun x hx y hy hne => ?_⟩
    have hmem : dist x y ∈ D :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    exact False.elim (notMem_empty _ (card_eq_zero.mp h0 ▸ hmem))
  · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < D.card)
    by_cases h1 : (D.erase s).card = 0
    · refine ⟨s, s, fun x hx y hy hne => ?_⟩
      have hmem : dist x y ∈ D :=
        mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      by_cases heq : dist x y = s
      · exact Or.inl heq
      · exact False.elim (notMem_empty _
          (card_eq_zero.mp h1 ▸ mem_erase.mpr ⟨heq, hmem⟩))
    · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (D.erase s).card)
      have hcard_erase : ((D.erase s).erase t).card = 0 := by
        rw [card_erase_of_mem ht, card_erase_of_mem hs]
        omega
      refine ⟨s, t, fun x hx y hy hne => ?_⟩
      have hmem : dist x y ∈ D :=
        mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      by_cases heqs : dist x y = s
      · exact Or.inl heqs
      · by_cases heqt : dist x y = t
        · exact Or.inr heqt
        · exact False.elim (notMem_empty _
            (card_eq_zero.mp hcard_erase ▸
              mem_erase.mpr ⟨heqt, mem_erase.mpr ⟨heqs, hmem⟩⟩))

lemma part1 (A : Finset Pt) (hcard : 5 ≤ A.card)
    (hle : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 2) :
    A.card = 5 ∧ (rareDistances A).card = 2 := by
  obtain ⟨s, t, h2⟩ := exists_two_dists_of_card_le_two hle
  obtain ⟨hcard5, hst, hdeg⟩ := card_eq_five_and_deg_eq_two hcard h2
  have hms : pairMultiplicity A s = 5 := by
    have h := two_mul_pairMultiplicity_eq_sum_deg A s
    have hsum : ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = s)).card = ∑ _v ∈ A, 2 :=
      sum_congr rfl fun v hv => (hdeg v hv).1
    rw [hsum, sum_const, smul_eq_mul, hcard5] at h
    omega
  have hmt : pairMultiplicity A t = 5 := by
    have h := two_mul_pairMultiplicity_eq_sum_deg A t
    have hsum : ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = t)).card = ∑ _v ∈ A, 2 :=
      sum_congr rfl fun v hv => (hdeg v hv).2
    rw [hsum, sum_const, smul_eq_mul, hcard5] at h
    omega
  have himg_eq : A.offDiag.image (fun p => dist p.1 p.2) = {s, t} := by
    ext d
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      exact h2 p.1 hp1 p.2 hp2 hne
    · rintro (hd | hd)
      · rw [hd]
        have hpos : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = s)).card := by
          have := two_mul_pairMultiplicity A s; omega
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        rcases mem_filter.mp hp with ⟨hpo, hp_d⟩
        exact ⟨p, hpo, hp_d⟩
      · rw [hd]
        have hpos : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = t)).card := by
          have := two_mul_pairMultiplicity A t; omega
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        rcases mem_filter.mp hp with ⟨hpo, hp_d⟩
        exact ⟨p, hpo, hp_d⟩
  have hrare_eq : rareDistances A = {s, t} := by
    ext d
    rw [mem_rareDistances_iff, himg_eq]
    simp only [mem_insert, mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by omega⟩
      · exact ⟨Or.inr rfl, by omega⟩
  rw [hrare_eq, card_pair hst]
  exact ⟨hcard5, rfl⟩

private lemma not_four_equidistant_two_dist {B : Finset Pt} {u v : Pt} {d1 d2 : ℝ}
    (hB : B.card = 4) (huv : u ≠ v)
    (heq : ∀ x ∈ B, dist x u = dist x v)
    (h2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = d1 ∨ dist x y = d2) : False := by
  set wx := v 0 - u 0
  set wy := v 1 - u 1
  let f : Pt → ℝ := fun x => (-wy) * x 0 + wx * x 1
  have hduv_pos : 0 < dist u v := dist_pos.mpr huv
  have hduv_sq : wx ^ 2 + wy ^ 2 = dist u v ^ 2 := by
    have h := dist_sq_eq u v; dsimp only [wx, wy]; linarith
  have hdist_f : ∀ x ∈ B, ∀ y ∈ B, dist u v * dist x y = |f x - f y| := by
    intro x hx y hy
    have hxu : (x 0 - u 0) ^ 2 + (x 1 - u 1) ^ 2 = (x 0 - v 0) ^ 2 + (x 1 - v 1) ^ 2 := by
      have h1 := dist_sq_eq x u; have h2 := dist_sq_eq x v; rw [heq x hx] at h1; linarith
    have hyu : (y 0 - u 0) ^ 2 + (y 1 - u 1) ^ 2 = (y 0 - v 0) ^ 2 + (y 1 - v 1) ^ 2 := by
      have h1 := dist_sq_eq y u; have h2 := dist_sq_eq y v; rw [heq y hy] at h1; linarith
    have horth : wx * (x 0 - y 0) + wy * (x 1 - y 1) = 0 := by
      dsimp only [wx, wy]; linarith
    have hpar : (-wy) * (x 0 - y 0) + wx * (x 1 - y 1) = f x - f y := by
      dsimp only [f]; ring
    have hsq : (dist u v * dist x y) ^ 2 = |f x - f y| ^ 2 := by
      rw [sq_abs, mul_pow, ← hduv_sq, dist_sq_eq x y]
      have hid : (wx ^ 2 + wy ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
          (wx * (x 0 - y 0) + wy * (x 1 - y 1)) ^ 2 +
            ((-wy) * (x 0 - y 0) + wx * (x 1 - y 1)) ^ 2 := by ring
      rw [hid, horth, hpar]; ring
    have hnn1 : 0 ≤ dist u v * dist x y := mul_nonneg dist_nonneg dist_nonneg
    have hnn2 : 0 ≤ |f x - f y| := abs_nonneg _
    nlinarith
  have hinj : Set.InjOn f B := by
    intro x hx y hy hxy
    have h0 : dist u v * dist x y = 0 := by
      rw [hdist_f x hx y hy, hxy, sub_self, abs_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact dist_eq_zero.mp h
  set T := B.image f
  have hT4 : T.card = 4 := by rw [card_image_of_injOn hinj, hB]
  have hTne : T.Nonempty := card_pos.mp (by omega)
  set t0 := T.min' hTne
  have ht0 : t0 ∈ T := min'_mem T hTne
  set T1 := T.erase t0
  have hT1 : T1.card = 3 := by rw [card_erase_of_mem ht0, hT4]
  have hT1ne : T1.Nonempty := card_pos.mp (by omega)
  set t1 := T1.min' hT1ne
  have ht1_1 : t1 ∈ T1 := min'_mem T1 hT1ne
  have ht1 : t1 ∈ T := (mem_erase.mp ht1_1).2
  set T2 := T1.erase t1
  have hT2 : T2.card = 2 := by rw [card_erase_of_mem ht1_1, hT1]
  have hT2ne : T2.Nonempty := card_pos.mp (by omega)
  set t2 := T2.min' hT2ne
  have ht2_2 : t2 ∈ T2 := min'_mem T2 hT2ne
  have ht2_1 : t2 ∈ T1 := (mem_erase.mp ht2_2).2
  have ht2 : t2 ∈ T := (mem_erase.mp ht2_1).2
  set T3 := T2.erase t2
  have hT3 : T3.card = 1 := by rw [card_erase_of_mem ht2_2, hT2]
  obtain ⟨t3, ht3_3⟩ := card_pos.mp (by omega : 0 < T3.card)
  have ht3_2 : t3 ∈ T2 := (mem_erase.mp ht3_3).2
  have ht3_1 : t3 ∈ T1 := (mem_erase.mp ht3_2).2
  have ht3 : t3 ∈ T := (mem_erase.mp ht3_1).2
  have hlt01 : t0 < t1 := lt_of_le_of_ne (min'_le T t1 ht1)
    (mem_erase.mp ht1_1).1.symm
  have hlt12 : t1 < t2 := lt_of_le_of_ne (min'_le T1 t2 ht2_1)
    (mem_erase.mp ht2_2).1.symm
  have hlt23 : t2 < t3 := lt_of_le_of_ne (min'_le T2 t3 ht3_2)
    (mem_erase.mp ht3_3).1.symm
  rcases mem_image.mp ht0 with ⟨x0, hx0, hfx0⟩
  rcases mem_image.mp ht1 with ⟨x1, hx1, hfx1⟩
  rcases mem_image.mp ht2 with ⟨x2, hx2, hfx2⟩
  rcases mem_image.mp ht3 with ⟨x3, hx3, hfx3⟩
  have hne01 : x0 ≠ x1 := fun h => by rw [h] at hfx0; linarith
  have hne02 : x0 ≠ x2 := fun h => by rw [h] at hfx0; linarith
  have hne03 : x0 ≠ x3 := fun h => by rw [h] at hfx0; linarith
  have hd01 : dist u v * dist x0 x1 = t1 - t0 := by
    rw [hdist_f x0 hx0 x1 hx1, hfx0, hfx1, abs_of_neg (by linarith)]; ring
  have hd02 : dist u v * dist x0 x2 = t2 - t0 := by
    rw [hdist_f x0 hx0 x2 hx2, hfx0, hfx2, abs_of_neg (by linarith)]; ring
  have hd03 : dist u v * dist x0 x3 = t3 - t0 := by
    rw [hdist_f x0 hx0 x3 hx3, hfx0, hfx3, abs_of_neg (by linarith)]; ring
  have hlt_d12 : dist x0 x1 < dist x0 x2 := by nlinarith
  have hlt_d23 : dist x0 x2 < dist x0 x3 := by nlinarith
  rcases h2 x0 hx0 x1 hx1 hne01 with h1 | h1 <;>
    rcases h2 x0 hx0 x2 hx2 hne02 with h2' | h2' <;>
    rcases h2 x0 hx0 x3 hx3 hne03 with h3 | h3 <;> linarith

lemma part2 (A : Finset Pt) (hcard : A.card = 6) :
    2 ≤ (rareDistances A).card := by
  by_contra hlt
  have hR_le : (rareDistances A).card ≤ 1 := by omega
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  set R := rareDistances A
  set N := D \ R
  have hR_sub : R ⊆ D := filter_subset _ _
  have hD_card : D.card = R.card + N.card := by
    have h := card_sdiff_add_card_eq_card hR_sub
    change N.card + R.card = D.card at h
    omega
  have hsum_D : ∑ d ∈ D, pairMultiplicity A d = 15 := by
    have h := two_mul_sum_pairMultiplicity A
    change 2 * ∑ d ∈ D, pairMultiplicity A d = A.card * (A.card - 1) at h
    rw [hcard] at h
    omega
  have hN_ge7 : ∀ d ∈ N, 7 ≤ pairMultiplicity A d := by
    intro d hd
    rcases mem_sdiff.mp hd with ⟨hdD, hdR⟩
    rw [mem_rareDistances_iff] at hdR
    have hnot : ¬ pairMultiplicity A d ≤ A.card := fun hle => hdR ⟨hdD, hle⟩
    omega
  have hsum_N_le : ∑ d ∈ N, pairMultiplicity A d ≤ 15 := by
    rw [← hsum_D]
    exact sum_le_sum_of_subset sdiff_subset
  have hN_le : N.card ≤ 2 := by
    have h7 : 7 * N.card ≤ ∑ d ∈ N, pairMultiplicity A d := by
      calc 7 * N.card = ∑ _d ∈ N, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ N, pairMultiplicity A d := sum_le_sum hN_ge7
    omega
  have hD_ge3 : 3 ≤ D.card := by
    by_contra hle2
    have h5 := (part1 A (by omega) (by change D.card ≤ 2; omega)).1
    omega
  have hR1 : R.card = 1 := by omega
  have hN2 : N.card = 2 := by omega
  obtain ⟨d3, hd3_eq⟩ := card_eq_one.mp hR1
  obtain ⟨d1, d2, hd12, hN_eq⟩ := card_eq_two.mp hN2
  have hd3R : d3 ∈ R := by rw [hd3_eq]; exact mem_singleton_self d3
  have hd3D : d3 ∈ D := hR_sub hd3R
  have hd1N : d1 ∈ N := by rw [hN_eq]; exact mem_insert_self d1 {d2}
  have hd2N : d2 ∈ N := by rw [hN_eq]; exact mem_insert_of_mem (mem_singleton_self d2)
  have hD_eq : D = insert d3 {d1, d2} := by
    have hu : R ∪ N = D := by
      rw [union_comm]; exact sdiff_union_of_subset hR_sub
    rw [← hu, hd3_eq, hN_eq]
    ext x; simp only [mem_union, mem_singleton, mem_insert]
  have hd3_not_N : d3 ∉ ({d1, d2} : Finset ℝ) := by
    rw [← hN_eq]; intro h; exact (mem_sdiff.mp h).2 hd3R
  have hsum_3 : pairMultiplicity A d3 + pairMultiplicity A d1 + pairMultiplicity A d2 = 15 := by
    rw [hD_eq, sum_insert hd3_not_N, sum_pair hd12] at hsum_D
    omega
  have hm1 : 7 ≤ pairMultiplicity A d1 := hN_ge7 d1 hd1N
  have hm2 : 7 ≤ pairMultiplicity A d2 := hN_ge7 d2 hd2N
  have hm3_ge : 1 ≤ pairMultiplicity A d3 := pairMultiplicity_pos_of_mem_image hd3D
  have hm3 : pairMultiplicity A d3 = 1 := by omega
  set S3 := A.offDiag.filter (fun p => dist p.1 p.2 = d3)
  have hS3_card : S3.card = 2 := by
    have h := two_mul_pairMultiplicity A d3
    change 2 * pairMultiplicity A d3 = S3.card at h
    omega
  obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < S3.card)
  rcases mem_filter.mp hp0 with ⟨hp0o, hp0d⟩
  rcases mem_offDiag.mp hp0o with ⟨huA, hvA, huv⟩
  set u := p0.1
  set v := p0.2
  have huv_mem : (u, v) ∈ S3 := hp0
  have hvu_mem : (v, u) ∈ S3 := by
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hvA, huA, huv.symm⟩, ?_⟩
    simpa only [dist_comm] using hp0d
  have huv_ne_vu : (u, v) ≠ (v, u) := fun h => huv (congrArg fst h)
  have hS3_eq : S3 = {(u, v), (v, u)} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact huv_mem
      · rw [mem_singleton.mp hq]; exact hvu_mem
    · rw [hS3_card, card_pair huv_ne_vu]
  have hdist_other : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne hnot
    have hmemD : dist x y ∈ D :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    rw [hD_eq] at hmemD
    rcases mem_insert.mp hmemD with hd | hd
    · exfalso
      have hmemS3 : (x, y) ∈ S3 :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, hne⟩, hd⟩
      rw [hS3_eq] at hmemS3
      rcases mem_insert.mp hmemS3 with h | h
      · exact hnot (Or.inl ⟨congrArg fst h, congrArg snd h⟩)
      · have h' := mem_singleton.mp h
        exact hnot (Or.inr ⟨congrArg fst h', congrArg snd h'⟩)
    · rcases mem_insert.mp hd with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp h)
  set Au := A.erase v
  set Av := A.erase u
  have hAu_card : Au.card = 5 := by rw [card_erase_of_mem hvA, hcard]
  have hAv_card : Av.card = 5 := by rw [card_erase_of_mem huA, hcard]
  have hAu_2 : ∀ x ∈ Au, ∀ y ∈ Au, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne
    rcases mem_erase.mp hx with ⟨hxv, hxA⟩
    rcases mem_erase.mp hy with ⟨hyv, hyA⟩
    exact hdist_other x hxA y hyA hne (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction)
  have hAv_2 : ∀ x ∈ Av, ∀ y ∈ Av, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne
    rcases mem_erase.mp hx with ⟨hxu, hxA⟩
    rcases mem_erase.mp hy with ⟨hyu, hyA⟩
    exact hdist_other x hxA y hyA hne (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction)
  have hdeg_Au := (card_eq_five_and_deg_eq_two (by omega) hAu_2).2.2
  have hdeg_Av := (card_eq_five_and_deg_eq_two (by omega) hAv_2).2.2
  set B := (A.erase u).erase v
  have hv_Au : v ∈ A.erase u := mem_erase.mpr ⟨huv.symm, hvA⟩
  have hB_card : B.card = 4 := by
    rw [card_erase_of_mem hv_Au, card_erase_of_mem huA, hcard]
  have hB_sub_Au : B ⊆ Au := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hxv, hxu⟩
    exact mem_erase.mpr ⟨hxv, (mem_erase.mp hxu).2⟩
  have hB_sub_Av : B ⊆ Av := erase_subset v Av
  have heq_B : ∀ x ∈ B, dist x u = dist x v := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hxv, hxu⟩
    rcases mem_erase.mp hxu with ⟨hxu_ne, hxA⟩
    have hAu_erase : Au.erase x = insert u (B.erase x) := by
      ext y
      simp only [Au, B, mem_erase, mem_insert]
      constructor
      · rintro ⟨hyx, hyv, hyA⟩
        by_cases hyu : y = u
        · exact Or.inl hyu
        · exact Or.inr ⟨hyx, hyv, hyu, hyA⟩
      · rintro (rfl | ⟨hyx, hyv, _, hyA⟩)
        · exact ⟨hxu_ne.symm, huv, huA⟩
        · exact ⟨hyx, hyv, hyA⟩
    have hAv_erase : Av.erase x = insert v (B.erase x) := by
      ext y
      simp only [Av, B, mem_erase, mem_insert]
      constructor
      · rintro ⟨hyx, hyu, hyA⟩
        by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr ⟨hyx, hyv, hyu, hyA⟩
      · rintro (rfl | ⟨hyx, _, hyu, hyA⟩)
        · exact ⟨hxv.symm, huv.symm, hvA⟩
        · exact ⟨hyx, hyu, hyA⟩
    have hu_not_B : u ∉ B.erase x := fun h =>
      (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    have hv_not_B : v ∉ B.erase x := fun h =>
      (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hcu := (hdeg_Au x (hB_sub_Au hx)).1
    have hcv := (hdeg_Av x (hB_sub_Av hx)).1
    rw [hAu_erase, filter_insert] at hcu
    rw [hAv_erase, filter_insert] at hcv
    have hiff : dist x u = d1 ↔ dist x v = d1 := by
      by_cases h1 : dist x u = d1 <;> by_cases h2 : dist x v = d1
      · simp [h1, h2]
      · simp only [h1, h2, ite_true, ite_false] at hcu hcv
        rw [card_insert_of_notMem (fun h => hu_not_B (mem_filter.mp h).1)] at hcu
        omega
      · simp only [h1, h2, ite_true, ite_false] at hcu hcv
        rw [card_insert_of_notMem (fun h => hv_not_B (mem_filter.mp h).1)] at hcv
        omega
      · simp [h1, h2]
    have hxu_or : dist x u = d1 ∨ dist x u = d2 :=
      hAu_2 x (hB_sub_Au hx) u (mem_erase.mpr ⟨huv, huA⟩) hxu_ne
    have hxv_or : dist x v = d1 ∨ dist x v = d2 :=
      hAv_2 x (hB_sub_Av hx) v (mem_erase.mpr ⟨huv.symm, hvA⟩) hxv
    rcases hxu_or with h1 | h1 <;> rcases hxv_or with h2 | h2
    · rw [h1, h2]
    · have := hiff.mp h1; rw [h1, this]
    · have := hiff.mpr h2; rw [this, h2]
    · rw [h1, h2]
  have hB_2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = d1 ∨ dist x y = d2 :=
    fun x hx y hy hne => hAu_2 x (hB_sub_Au hx) y (hB_sub_Au hy) hne
  exact not_four_equidistant_two_dist hB_card huv heq_B hB_2

end Erdos132R1H1R2H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-132.R1.H1.R1.H2.lean (via LTS Wiki)
namespace HopfPannwitz

abbrev P2 := EuclideanSpace ℝ (Fin 2)

def det2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma inner_eq (u v : P2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_eq (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

lemma lagrange (u v : P2) : (det2 u v) ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [det2, inner_eq, norm_sq_eq]
  ring

lemma norm_sub_sq_2d (u v : P2) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, PiLp.sub_apply]
  ring

lemma norm_add_sq_2d (u v : P2) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, PiLp.add_apply]
  ring

lemma norm_lincomb_sq_2d (a b : ℝ) (u v : P2) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma inner_lincomb_left_2d (a b : ℝ) (u v w : P2) :
    inner ℝ (a • u + b • v) w = a * inner ℝ u w + b * inner ℝ v w := by
  simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cramer_2d {u v : P2} (h : det2 u v ≠ 0) (w : P2) :
    w = (det2 w v / det2 u v) • u + (det2 u w / det2 u v) • v := by
  ext i
  have h' : u 0 * v 1 - u 1 * v 0 ≠ 0 := h
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 0 + (u 0 * w 1 - u 1 * w 0) * v 0 =
        w 0 * (u 0 * v 1 - u 1 * v 0) := by ring
    calc w 0 = w 0 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) :=
          (mul_div_cancel_right₀ _ h').symm
      _ = ((w 0 * v 1 - w 1 * v 0) * u 0 + (u 0 * w 1 - u 1 * w 0) * v 0) /
          (u 0 * v 1 - u 1 * v 0) := by rw [hnum]
      _ = (w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0) * u 0 +
          (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0) * v 0 := by ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 1 + (u 0 * w 1 - u 1 * w 0) * v 1 =
        w 1 * (u 0 * v 1 - u 1 * v 0) := by ring
    calc w 1 = w 1 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) :=
          (mul_div_cancel_right₀ _ h').symm
      _ = ((w 0 * v 1 - w 1 * v 0) * u 1 + (u 0 * w 1 - u 1 * w 0) * v 1) /
          (u 0 * v 1 - u 1 * v 0) := by rw [hnum]
      _ = (w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0) * u 1 +
          (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0) * v 1 := by ring

lemma basis_unique_2d {u v : P2} (h : det2 u v ≠ 0) {a₁ b₁ a₂ b₂ : ℝ}
    (heq : a₁ • u + b₁ • v = a₂ • u + b₂ • v) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : (a₁ • u + b₁ • v) 0 = (a₂ • u + b₂ • v) 0 := congrArg (fun p : P2 => p 0) heq
  have h1 : (a₁ • u + b₁ • v) 1 = (a₂ • u + b₂ • v) 1 := congrArg (fun p : P2 => p 1) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := h
  have ha : (a₁ - a₂) * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination v 1 * h0 - v 0 * h1
  have hb : (b₁ - b₂) * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination -u 1 * h0 + u 0 * h1
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hdet)

lemma parallel_eq_or_neg {d : ℝ} {u v : P2}
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hdet : det2 u v = 0) : u = v ∨ v = -u := by
  have hlag := lagrange u v
  rw [hdet, hu, hv] at hlag
  have hsq : (inner ℝ u v) ^ 2 = (d ^ 2) ^ 2 := by nlinarith only [hlag]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hin | hin
  · left
    have hns : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_2d, hu, hv, hin]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hns))
  · right
    have hns : ‖u + v‖ ^ 2 = 0 := by
      rw [norm_add_sq_2d, hu, hv, hin]; ring
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hns))

lemma no_parallel_diam {d : ℝ} {a b c e : P2}
    (hab : dist a b = d) (hce : dist c e = d)
    (hac : dist a c ≤ d) (hae : dist a e ≤ d) (hbc : dist b c ≤ d) (hbe : dist b e ≤ d)
    (hne_ac : a ≠ c) (hne_ae : a ≠ e)
    (hdet : det2 (b - a) (e - c) = 0) : False := by
  have hu : ‖b - a‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hv : ‖e - c‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hce
  rcases parallel_eq_or_neg hu hv hdet with hpar | hpar
  · have h1 : a - e = (a - c) - (b - a) := by
      have : e = c + (b - a) := eq_add_of_sub_eq' hpar.symm
      rw [this]; abel
    have h2 : b - c = (a - c) + (b - a) := by abel
    have hsum : ‖a - e‖ ^ 2 + ‖b - c‖ ^ 2 = 2 * ‖a - c‖ ^ 2 + 2 * d ^ 2 := by
      rw [h1, h2, norm_sub_sq_2d, norm_add_sq_2d, hu]; ring
    have hpos : 0 < ‖a - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ac)
    have hae' : ‖a - e‖ ≤ d := by rwa [← dist_eq_norm]
    have hbc' : ‖b - c‖ ≤ d := by rwa [← dist_eq_norm]
    nlinarith [norm_nonneg (a - e), norm_nonneg (b - c)]
  · have h1 : a - c = (a - e) - (b - a) := by
      have : c = e + (b - a) := by
        have h' : c - e = b - a := by rw [← neg_sub e c, hpar, neg_neg]
        exact eq_add_of_sub_eq' h'
      rw [this]; abel
    have h2 : b - e = (a - e) + (b - a) := by abel
    have hsum : ‖a - c‖ ^ 2 + ‖b - e‖ ^ 2 = 2 * ‖a - e‖ ^ 2 + 2 * d ^ 2 := by
      rw [h1, h2, norm_sub_sq_2d, norm_add_sq_2d, hu]; ring
    have hpos : 0 < ‖a - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ae)
    have hac' : ‖a - c‖ ≤ d := by rwa [← dist_eq_norm]
    have hbe' : ‖b - e‖ ≤ d := by rwa [← dist_eq_norm]
    nlinarith [norm_nonneg (a - c), norm_nonneg (b - e)]

lemma no_both_neg {d : ℝ} (hd : 0 < d) {a b c e : P2}
    (hab : dist a b = d) (hce : dist c e = d)
    (hae : dist a e ≤ d) (hbc : dist b c ≤ d)
    (hdet : det2 (b - a) (e - c) ≠ 0)
    {t s : ℝ} (ht : t < 0) (hs : s < 0)
    (hp : a + t • (b - a) = c + s • (e - c)) : False := by
  set u := b - a
  set v := e - c
  set p := a + t • u
  have hp' : p = c + s • v := hp
  have hu : ‖u‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hv : ‖v‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hce
  have hap : a - p = (-t) • u := by simp only [p]; module
  have hbp : b - p = (1 - t) • u := by simp only [p, u]; module
  have hcp : c - p = (-s) • v := by rw [hp']; module
  have hep : e - p = (1 - s) • v := by rw [hp']; simp only [v]; module
  have hnap : ‖a - p‖ = (-t) * d := by
    rw [hap, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu]
  have hnbp : ‖b - p‖ = (1 - t) * d := by
    rw [hbp, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu]
  have hncp : ‖c - p‖ = (-s) * d := by
    rw [hcp, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hv]
  have hnep : ‖e - p‖ = (1 - s) * d := by
    rw [hep, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hv]
  have htri1 : ‖b - p‖ ≤ ‖b - c‖ + ‖c - p‖ := by
    have : b - p = (b - c) + (c - p) := by abel
    rw [this]; exact norm_add_le _ _
  have htri2 : ‖e - p‖ ≤ ‖e - a‖ + ‖a - p‖ := by
    have : e - p = (e - a) + (a - p) := by abel
    rw [this]; exact norm_add_le _ _
  have hbc' : ‖b - c‖ ≤ d := by rwa [← dist_eq_norm]
  have hea' : ‖e - a‖ ≤ d := by rw [← dist_eq_norm, dist_comm]; exact hae
  have hst : s = t := by nlinarith
  set r := -t
  have hr : 0 < r := by linarith
  have hbc_vec : b - c = (r + 1) • u + (-r) • v := by
    have : b - c = (b - p) - (c - p) := by abel
    rw [this, hbp, hcp, hst]
    simp only [r]
    module
  have hbc_sq : ‖b - c‖ ^ 2 = d ^ 2 + 2 * (r + 1) * r * (d ^ 2 - inner ℝ u v) := by
    rw [hbc_vec, norm_lincomb_sq_2d, hu, hv]; ring
  have hbc_le : ‖b - c‖ ^ 2 ≤ d ^ 2 := by nlinarith only [hbc', norm_nonneg (b - c)]
  have hin_ge : d ^ 2 ≤ inner ℝ u v := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < 2 * (r + 1) * r * (d ^ 2 - inner ℝ u v) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have hlag := lagrange u v
  rw [hu, hv] at hlag
  have hdet_pos : 0 < (det2 u v) ^ 2 := sq_pos_of_ne_zero hdet
  nlinarith only [hlag, hdet_pos, hin_ge, hd]

lemma no_neg_param {d : ℝ} (hd : 0 < d) {a b c e : P2}
    (hab : dist a b = d) (hce : dist c e = d)
    (hac : dist a c ≤ d) (hae : dist a e ≤ d) (hbc : dist b c ≤ d) (hbe : dist b e ≤ d)
    (hdet : det2 (b - a) (e - c) ≠ 0)
    {t s : ℝ} (hp : a + t • (b - a) = c + s • (e - c)) : 0 ≤ t := by
  by_contra hlt
  push Not at hlt
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · exact no_both_neg hd hab hce hae hbc hdet hlt hs0 hp
  · have hbp : b - c = (1 - t) • (b - a) := by
      have : a + t • (b - a) = c := by simpa using hp
      have : b - c = b - (a + t • (b - a)) := by rw [this]
      rw [this]; module
    have hnbp : ‖b - c‖ = (1 - t) * d := by
      rw [hbp, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm,
        dist_comm, hab]
    have hbc' : ‖b - c‖ ≤ d := by rwa [← dist_eq_norm]
    nlinarith
  · by_cases hs1 : s ≤ 1
    · set p := a + t • (b - a)
      have hp' : p = c + s • (e - c) := hp
      have hbp1 : b - p = (1 - t) • (b - a) := by simp only [p]; module
      have hbp2 : b - p = (1 - s) • (b - c) + s • (b - e) := by
        rw [hp']; module
      have hnorm1 : ‖b - p‖ = (1 - t) * d := by
        rw [hbp1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm,
          dist_comm, hab]
      have hnorm2 : ‖b - p‖ ≤ (1 - s) * ‖b - c‖ + s * ‖b - e‖ := by
        rw [hbp2]
        calc ‖(1 - s) • (b - c) + s • (b - e)‖
            ≤ ‖(1 - s) • (b - c)‖ + ‖s • (b - e)‖ := norm_add_le _ _
          _ = (1 - s) * ‖b - c‖ + s * ‖b - e‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have hbc' : ‖b - c‖ ≤ d := by rwa [← dist_eq_norm]
      have hbe' : ‖b - e‖ ≤ d := by rwa [← dist_eq_norm]
      nlinarith
    · push Not at hs1
      have hdet' : det2 (b - a) (c - e) ≠ 0 := by
        intro h0
        apply hdet
        have : det2 (b - a) (e - c) = -det2 (b - a) (c - e) := by
          simp only [det2, PiLp.sub_apply]; ring
        rw [this, h0, neg_zero]
      have hp' : a + t • (b - a) = e + (1 - s) • (c - e) := by
        rw [hp]; module
      exact no_both_neg hd hab (by rwa [dist_comm]) hac hbe hdet' hlt (by linarith) hp'

/-- Key Lemma A: Two disjoint diameter segments in the plane must intersect. -/
lemma diam_segments_intersect {d : ℝ} (hd : 0 < d) {a b c e : P2}
    (hab : dist a b = d) (hce : dist c e = d)
    (hac : dist a c ≤ d) (hae : dist a e ≤ d) (hbc : dist b c ≤ d) (hbe : dist b e ≤ d)
    (hne_ac : a ≠ c) (hne_ae : a ≠ e) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (1 - t) • a + t • b = (1 - s) • c + s • e := by
  have hdet : det2 (b - a) (e - c) ≠ 0 :=
    fun h0 => no_parallel_diam hab hce hac hae hbc hbe hne_ac hne_ae h0
  set u := b - a
  set v := e - c
  set t := det2 (c - a) v / det2 u v
  set s := -(det2 u (c - a) / det2 u v)
  have hcr : c - a = t • u + (-s) • v := by
    have := cramer_2d hdet (c - a)
    simpa only [t, s, neg_neg] using this
  have hp : a + t • u = c + s • v := by
    have h1 : c = a + (t • u + (-s) • v) := eq_add_of_sub_eq' hcr
    rw [h1]; module
  have ht0 : 0 ≤ t := no_neg_param hd hab hce hac hae hbc hbe hdet hp
  have hdet_ba : det2 (a - b) (e - c) ≠ 0 := by
    intro h0; apply hdet
    have : det2 (b - a) (e - c) = -det2 (a - b) (e - c) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this, h0, neg_zero]
  have hp_ba : b + (1 - t) • (a - b) = c + s • (e - c) := by
    rw [← hp]; simp only [u]; module
  have ht1 : t ≤ 1 := by
    have := no_neg_param hd (by rwa [dist_comm]) hce hbc hbe hac hae hdet_ba hp_ba
    linarith
  have hdet_ce : det2 (e - c) (b - a) ≠ 0 := by
    intro h0; apply hdet
    have : det2 (b - a) (e - c) = -det2 (e - c) (b - a) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this, h0, neg_zero]
  have hs0 : 0 ≤ s :=
    no_neg_param hd hce hab (by rwa [dist_comm]) (by rwa [dist_comm])
      (by rwa [dist_comm]) (by rwa [dist_comm]) hdet_ce hp.symm
  have hdet_ec : det2 (c - e) (b - a) ≠ 0 := by
    intro h0; apply hdet
    have : det2 (b - a) (e - c) = det2 (c - e) (b - a) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this, h0]
  have hp_ec : e + (1 - s) • (c - e) = a + t • (b - a) := by
    rw [hp]; simp only [v]; module
  have hs1 : s ≤ 1 := by
    have := no_neg_param hd (by rwa [dist_comm]) hab (by rwa [dist_comm]) (by rwa [dist_comm])
      (by rwa [dist_comm]) (by rwa [dist_comm]) hdet_ec hp_ec
    linarith
  refine ⟨t, s, ht0, ht1, hs0, hs1, ?_⟩
  have hL : (1 - t) • a + t • b = a + t • u := by simp only [u]; module
  have hR : (1 - s) • c + s • e = c + s • v := by simp only [v]; module
  rw [hL, hR, hp]

/-- Key Lemma B: Among three diameter-neighbors of x, the middle one has no other diameter-neighbor. -/
lemma middle_neighbor_unique {d : ℝ} (hd : 0 < d) {x y₁ y₂ y₃ w : P2}
    (hx1 : dist x y₁ = d) (hx2 : dist x y₂ = d) (hx3 : dist x y₃ = d)
    (h12_ne : y₁ ≠ y₂) (h13_ne : y₁ ≠ y₃) (h23_ne : y₂ ≠ y₃)
    (h12_le : dist y₁ y₂ ≤ d) (h13_le : dist y₁ y₃ ≤ d) (h23_le : dist y₂ y₃ ≤ d)
    (hmin12 : inner ℝ (y₁ - x) (y₃ - x) ≤ inner ℝ (y₁ - x) (y₂ - x))
    (hmin23 : inner ℝ (y₁ - x) (y₃ - x) ≤ inner ℝ (y₂ - x) (y₃ - x))
    (hw2 : dist y₂ w = d)
    (hwx : dist x w ≤ d) (hw1 : dist y₁ w ≤ d) (hw3 : dist y₃ w ≤ d) :
    w = x := by
  set u₁ := y₁ - x
  set u₂ := y₂ - x
  set u₃ := y₃ - x
  have hu1 : ‖u₁‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx1
  have hu2 : ‖u₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
  have hu3 : ‖u₃‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx3
  have hin_bounds : ∀ {a b : P2}, ‖a‖ = d → ‖b‖ = d → a ≠ b → ‖a - b‖ ≤ d →
      d ^ 2 ≤ 2 * inner ℝ a b ∧ inner ℝ a b < d ^ 2 := by
    intro a b ha hb hne hle
    have hsq := norm_sub_sq_2d a b
    rw [ha, hb] at hsq
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle2 : ‖a - b‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg (a - b)]
    constructor <;> nlinarith
  have h12_u : u₁ - u₂ = y₁ - y₂ := by simp only [u₁, u₂]; abel
  have h13_u : u₁ - u₃ = y₁ - y₃ := by simp only [u₁, u₃]; abel
  have h23_u : u₂ - u₃ = y₂ - y₃ := by simp only [u₂, u₃]; abel
  have ⟨hc12_lo, hc12_hi⟩ := hin_bounds hu1 hu2
    (fun h => h12_ne (sub_eq_zero.mp (by rw [← h12_u, h, sub_self])))
    (by rw [h12_u, ← dist_eq_norm]; exact h12_le)
  have ⟨hc13_lo, hc13_hi⟩ := hin_bounds hu1 hu3
    (fun h => h13_ne (sub_eq_zero.mp (by rw [← h13_u, h, sub_self])))
    (by rw [h13_u, ← dist_eq_norm]; exact h13_le)
  have ⟨hc23_lo, hc23_hi⟩ := hin_bounds hu2 hu3
    (fun h => h23_ne (sub_eq_zero.mp (by rw [← h23_u, h, sub_self])))
    (by rw [h23_u, ← dist_eq_norm]; exact h23_le)
  set c₁₂ := inner ℝ u₁ u₂
  set c₁₃ := inner ℝ u₁ u₃
  set c₂₃ := inner ℝ u₂ u₃
  have hdet13 : det2 u₁ u₃ ≠ 0 := by
    intro h0
    have hlag := lagrange u₁ u₃
    rw [h0, hu1, hu3] at hlag
    nlinarith only [hlag, hc13_lo, hc13_hi, hd]
  set α := det2 u₂ u₃ / det2 u₁ u₃
  set β := det2 u₁ u₂ / det2 u₁ u₃
  have hu2_eq : u₂ = α • u₁ + β • u₃ := cramer_2d hdet13 u₂
  have hlin1 : c₁₂ = α * d ^ 2 + β * c₁₃ := by
    have h1 : inner ℝ u₂ u₁ = c₁₂ := real_inner_comm u₁ u₂
    rw [← h1, hu2_eq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hu1, real_inner_comm u₁ u₃]
  have hlin3 : c₂₃ = α * c₁₃ + β * d ^ 2 := by
    rw [show c₂₃ = inner ℝ u₂ u₃ from rfl, hu2_eq, inner_lincomb_left_2d,
      real_inner_self_eq_norm_sq, hu3]
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hc13_pos : 0 < c₁₃ := by linarith
  have hden_pos : 0 < d ^ 4 - c₁₃ ^ 2 := by nlinarith only [hc13_pos, hc13_hi, hd2]
  have hα_pos : 0 < α := by
    have hnum : d ^ 2 * c₁₂ - c₁₃ * c₂₃ = α * (d ^ 4 - c₁₃ ^ 2) := by
      rw [hlin1, hlin3]; ring
    have hpos : 0 < d ^ 2 * c₁₂ - c₁₃ * c₂₃ := by
      nlinarith only [hc13_pos, hc23_hi, hmin12, hd2]
    nlinarith only [hnum, hpos, hden_pos]
  have hβ_pos : 0 < β := by
    have hnum : d ^ 2 * c₂₃ - c₁₃ * c₁₂ = β * (d ^ 4 - c₁₃ ^ 2) := by
      rw [hlin1, hlin3]; ring
    have hpos : 0 < d ^ 2 * c₂₃ - c₁₃ * c₁₂ := by
      nlinarith only [hc13_pos, hc12_hi, hmin23, hd2]
    nlinarith only [hnum, hpos, hden_pos]
  have hαβ_gt : 1 < α + β := by
    have hns : d ^ 2 = α ^ 2 * d ^ 2 + 2 * α * β * c₁₃ + β ^ 2 * d ^ 2 := by
      have := norm_lincomb_sq_2d α β u₁ u₃
      rw [← hu2_eq, hu1, hu2, hu3] at this
      exact this
    have hdiff : 0 < 2 * α * β * (d ^ 2 - c₁₃) :=
      mul_pos (by positivity) (by linarith)
    have hsq : d ^ 2 < (α + β) ^ 2 * d ^ 2 := by linarith
    have hgt1 : 1 < (α + β) ^ 2 := by nlinarith only [hsq, hd2]
    nlinarith only [hgt1, hα_pos, hβ_pos]
  by_contra hwx_ne
  have hwy1 : w ≠ y₁ := by
    intro h
    subst h
    have hdist : ‖u₁ - u₂‖ ^ 2 = d ^ 2 := by
      rw [h12_u, ← dist_eq_norm, dist_comm, hw2]
    have hsq := norm_sub_sq_2d u₁ u₂
    rw [hu1, hu2, hdist] at hsq
    have hc12_eq : 2 * c₁₂ = d ^ 2 := by linarith
    have hc13_eq : 2 * c₁₃ = d ^ 2 := by linarith
    have hzero_d : (1 - 2 * α - β) * d ^ 2 = 0 := by
      linear_combination 2 * hlin1 - hc12_eq + β * hc13_eq
    have hsum1 : 1 - 2 * α - β = 0 := (mul_eq_zero.mp hzero_d).resolve_right (ne_of_gt hd2)
    linarith
  have hwy3 : w ≠ y₃ := by
    intro h
    subst h
    have hdist : ‖u₂ - u₃‖ ^ 2 = d ^ 2 := by
      rw [h23_u, ← dist_eq_norm, hw2]
    have hsq := norm_sub_sq_2d u₂ u₃
    rw [hu2, hu3, hdist] at hsq
    have hc23_eq : 2 * c₂₃ = d ^ 2 := by linarith
    have hc13_eq : 2 * c₁₃ = d ^ 2 := by linarith
    have hzero_d : (1 - α - 2 * β) * d ^ 2 = 0 := by
      linear_combination 2 * hlin3 - hc23_eq + α * hc13_eq
    have hsum1 : 1 - α - 2 * β = 0 := (mul_eq_zero.mp hzero_d).resolve_right (ne_of_gt hd2)
    linarith
  have hxy2 : x ≠ y₂ := fun h => by rw [h, dist_self] at hx2; linarith
  obtain ⟨t₁, l₁, ht₁0, _, hl₁0, _, heq1⟩ :=
    diam_segments_intersect hd hx1 hw2 (le_of_eq hx2) hwx h12_le hw1 hxy2 (Ne.symm hwx_ne)
  obtain ⟨t₃, l₃, ht₃0, _, hl₃0, _, heq3⟩ :=
    diam_segments_intersect hd hx3 hw2 (le_of_eq hx2) hwx (by rwa [dist_comm]) hw3 hxy2
      (Ne.symm hwx_ne)
  set a := det2 (w - x) u₃ / det2 u₁ u₃
  set b := det2 u₁ (w - x) / det2 u₁ u₃
  have hwx_eq : w - x = a • u₁ + b • u₃ := cramer_2d hdet13 (w - x)
  have hsub1 : t₁ • u₁ + (0 : ℝ) • u₃ =
      ((1 - l₁) * α + l₁ * a) • u₁ + ((1 - l₁) * β + l₁ * b) • u₃ := by
    have h1 : t₁ • u₁ = (1 - l₁) • u₂ + l₁ • (w - x) := by
      have : ((1 - t₁) • x + t₁ • y₁) - x = ((1 - l₁) • y₂ + l₁ • w) - x :=
        congrArg (fun p : P2 => p - x) heq1
      convert this using 1 <;> simp only [u₁, u₂] <;> module
    rw [zero_smul, add_zero, h1, hu2_eq, hwx_eq]; module
  have hsub3 : (0 : ℝ) • u₁ + t₃ • u₃ =
      ((1 - l₃) * α + l₃ * a) • u₁ + ((1 - l₃) * β + l₃ * b) • u₃ := by
    have h3 : t₃ • u₃ = (1 - l₃) • u₂ + l₃ • (w - x) := by
      have : ((1 - t₃) • x + t₃ • y₃) - x = ((1 - l₃) • y₂ + l₃ • w) - x :=
        congrArg (fun p : P2 => p - x) heq3
      convert this using 1 <;> simp only [u₃, u₂] <;> module
    rw [zero_smul, zero_add, h3, hu2_eq, hwx_eq]; module
  have ⟨hc1a, hc1b⟩ := basis_unique_2d hdet13 hsub1
  have ⟨hc3a, hc3b⟩ := basis_unique_2d hdet13 hsub3
  have hl₁_pos : 0 < l₁ := by
    rcases eq_or_lt_of_le hl₁0 with h0 | hpos
    · rw [← h0] at hc1b; linarith
    · exact hpos
  have hl₃_pos : 0 < l₃ := by
    rcases eq_or_lt_of_le hl₃0 with h0 | hpos
    · rw [← h0] at hc3a; linarith
    · exact hpos
  have hid1 : l₁ * t₃ = (l₁ - l₃) * β := by
    linear_combination l₁ * hc3b - l₃ * hc1b
  have hid3 : l₃ * t₁ = (l₃ - l₁) * α := by
    linear_combination l₃ * hc1a - l₁ * hc3a
  have hle1 : l₃ ≤ l₁ := by nlinarith only [hid1, hl₁_pos, ht₃0, hβ_pos]
  have hle2 : l₁ ≤ l₃ := by nlinarith only [hid3, hl₃_pos, ht₁0, hα_pos]
  have hl_eq : l₁ = l₃ := le_antisymm hle2 hle1
  have ht₁_zero : t₁ = 0 := by
    rw [hl_eq, sub_self, zero_mul] at hid3
    exact (mul_eq_zero.mp hid3).resolve_left (ne_of_gt hl₃_pos)
  have hzero : (1 - l₁) • (y₂ - x) + l₁ • (w - x) = 0 := by
    have : ((1 - t₁) • x + t₁ • y₁) - x = ((1 - l₁) • y₂ + l₁ • w) - x :=
      congrArg (fun p : P2 => p - x) heq1
    rw [ht₁_zero] at this
    have hL : (1 - (0 : ℝ)) • x + (0 : ℝ) • y₁ - x = 0 := by module
    have hR : (1 - l₁) • y₂ + l₁ • w - x = (1 - l₁) • (y₂ - x) + l₁ • (w - x) := by module
    rw [hL, hR] at this
    exact this.symm
  have hvec : y₂ - x = l₁ • (y₂ - w) := by
    have : (y₂ - x) - l₁ • (y₂ - w) = (1 - l₁) • (y₂ - x) + l₁ • (w - x) := by module
    exact sub_eq_zero.mp (this.trans hzero)
  have hnorm : d = l₁ * d := by
    have := congrArg norm hvec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl₁_pos, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm, hx2, hw2] at this
    exact this
  have hl₁_one : l₁ = 1 := by nlinarith only [hnorm, hd]
  rw [hl₁_one, one_smul] at hvec
  have : w = x := by
    have h1 : x - w = (y₂ - w) - (y₂ - x) := by abel
    rw [← hvec, sub_self] at h1
    exact (sub_eq_zero.mp h1).symm
  exact hwx_ne this

lemma card_offDiag_filter_eq_sum {d : ℝ} (hd : 0 < d) (A : Finset P2) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
      ∑ x ∈ A, (A.filter (fun y => dist x y = d)).card := by
  set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hfib : S.card = ∑ x ∈ A, (S.filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1)
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpS, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpO, hpd⟩ := Finset.mem_filter.mp hpS
    obtain ⟨_, hp2, _⟩ := Finset.mem_offDiag.mp hpO
    exact Finset.mem_filter.mpr ⟨hp2, by rwa [← hpx]⟩
  · intro p₁ hp₁ p₂ hp₂ h2
    have hx1 := (Finset.mem_filter.mp hp₁).2
    have hx2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (hx1.trans hx2.symm) h2
  · intro y hy
    obtain ⟨hyA, hdist⟩ := Finset.mem_filter.mp hy
    have hxy : x ≠ y := fun h => by rw [h, dist_self] at hdist; linarith
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hyA, hxy⟩, hdist⟩, rfl⟩, rfl⟩

lemma exists_deg_le_one_of_three_neighbors {d : ℝ} (hd : 0 < d) {A : Finset P2}
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d)
    {x : P2} (hx : x ∈ A) (h3 : 2 < (A.filter (fun y => dist x y = d)).card) :
    ∃ y ∈ A, ∀ w ∈ A, dist y w = d → w = x := by
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨ha₁A, hd1⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨ha₂A, hd2⟩ := Finset.mem_filter.mp ha₂
  obtain ⟨ha₃A, hd3⟩ := Finset.mem_filter.mp ha₃
  by_cases h1 : inner ℝ (a₁ - x) (a₃ - x) ≤ inner ℝ (a₁ - x) (a₂ - x) ∧
      inner ℝ (a₁ - x) (a₃ - x) ≤ inner ℝ (a₂ - x) (a₃ - x)
  · refine ⟨a₂, ha₂A, fun w hw hdw => ?_⟩
    exact middle_neighbor_unique hd hd1 hd2 hd3 h12 h13 h23
      (hle a₁ ha₁A a₂ ha₂A) (hle a₁ ha₁A a₃ ha₃A) (hle a₂ ha₂A a₃ ha₃A)
      h1.1 h1.2 hdw (hle x hx w hw) (hle a₁ ha₁A w hw) (hle a₃ ha₃A w hw)
  · by_cases h2 : inner ℝ (a₁ - x) (a₂ - x) ≤ inner ℝ (a₂ - x) (a₃ - x)
    · have h1' : inner ℝ (a₁ - x) (a₂ - x) ≤ inner ℝ (a₁ - x) (a₃ - x) := by
        by_contra hlt; push Not at hlt
        exact h1 ⟨le_of_lt hlt, le_trans (le_of_lt hlt) h2⟩
      refine ⟨a₃, ha₃A, fun w hw hdw => ?_⟩
      exact middle_neighbor_unique hd hd1 hd3 hd2 h13 h12 h23.symm
        (hle a₁ ha₁A a₃ ha₃A) (hle a₁ ha₁A a₂ ha₂A) (hle a₃ ha₃A a₂ ha₂A)
        h1' (by rwa [real_inner_comm (a₂ - x) (a₃ - x)])
        hdw (hle x hx w hw) (hle a₁ ha₁A w hw) (hle a₂ ha₂A w hw)
    · push Not at h2
      have h3' : inner ℝ (a₂ - x) (a₃ - x) ≤ inner ℝ (a₁ - x) (a₃ - x) := by
        by_contra hlt; push Not at hlt
        exact h1 ⟨le_trans (le_of_lt hlt) (le_of_lt h2), le_of_lt hlt⟩
      refine ⟨a₁, ha₁A, fun w hw hdw => ?_⟩
      exact middle_neighbor_unique hd hd2 hd1 hd3 h12.symm h23 h13
        (hle a₂ ha₂A a₁ ha₁A) (hle a₂ ha₂A a₃ ha₃A) (hle a₁ ha₁A a₃ ha₃A)
        (by rw [real_inner_comm (a₁ - x) (a₂ - x)]; exact le_of_lt h2)
        h3' hdw (hle x hx w hw) (hle a₂ ha₂A w hw) (hle a₃ ha₃A w hw)

lemma card_diam_pairs_le (d : ℝ) (hd : 0 < d) :
    ∀ n : ℕ, ∀ A : Finset P2, A.card = n →
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) →
      (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * A.card := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [Finset.card_eq_zero.mp hA]
    simp
  | succ n ih =>
    intro A hA hle
    by_cases hdeg : ∀ x ∈ A, (A.filter (fun y => dist x y = d)).card ≤ 2
    · rw [card_offDiag_filter_eq_sum hd A]
      calc ∑ x ∈ A, (A.filter (fun y => dist x y = d)).card
          ≤ ∑ _x ∈ A, 2 := Finset.sum_le_sum hdeg
        _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · push Not at hdeg
      obtain ⟨x, hx, h3⟩ := hdeg
      obtain ⟨y, hy, hy_uniq⟩ := exists_deg_le_one_of_three_neighbors hd hle hx h3
      set B := A.erase y
      have hBcard : B.card = n := by
        rw [Finset.card_erase_of_mem hy, hA]; omega
      have hBle : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ d :=
        fun u hu v hv => hle u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      have hIH := ih B hBcard hBle
      set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
      set S' := B.offDiag.filter (fun p => dist p.1 p.2 = d)
      have hsub : S ⊆ S' ∪ ({(x, y), (y, x)} : Finset (P2 × P2)) := by
        intro p hp
        rcases p with ⟨p1, p2⟩
        obtain ⟨hpO, hdist⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hpO
        by_cases h1 : p1 = y
        · have h2 : p2 = x := hy_uniq p2 hp2 (by rwa [← h1])
          subst h1; subst h2
          exact Finset.mem_union_right _ (by simp)
        · by_cases h2 : p2 = y
          · have h1' : p1 = x := hy_uniq p1 hp1 (by rw [dist_comm, ← h2]; exact hdist)
            subst h1'; subst h2
            exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr
                ⟨Finset.mem_erase.mpr ⟨h1, hp1⟩, Finset.mem_erase.mpr ⟨h2, hp2⟩, hne⟩, hdist⟩)
      have hpair : ({(x, y), (y, x)} : Finset (P2 × P2)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      calc S.card
          ≤ (S' ∪ {(x, y), (y, x)}).card := Finset.card_le_card hsub
        _ ≤ S'.card + ({(x, y), (y, x)} : Finset (P2 × P2)).card := Finset.card_union_le _ _
        _ ≤ 2 * B.card + 2 := Nat.add_le_add hIH hpair
        _ = 2 * A.card := by rw [hBcard, hA]; omega

end HopfPannwitz

lemma hopf_pannwitz_mult (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (d : ℝ) (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (hmax : ∀ e ∈ A.offDiag.image (fun p => dist p.1 p.2), e ≤ d) :
    pairMultiplicity A d ≤ A.card := by
  obtain ⟨⟨a, b⟩, hab, hdist⟩ := Finset.mem_image.mp hd
  obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hab
  have hd_pos : 0 < d := by
    rw [← hdist]
    exact dist_pos.mpr hne
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy, dist_self]; exact le_of_lt hd_pos
    · exact hmax (dist x y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  unfold OMA.S_erdos_132.pairMultiplicity
  refine Nat.div_le_of_le_mul ?_
  simpa only [Finset.filter_congr_decidable] using
    HopfPannwitz.card_diam_pairs_le d hd_pos A.card A rfl hle

namespace SevenThreeDist

open EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1082.erdos_1082.parts.i.R1.H1.lean (via LTS Wiki)
lemma r2_ext {u v : Pt} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

def dot2 (u v : Pt) : ℝ := u 0 * v 0 + u 1 * v 1

def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma norm_sq_r2 (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_r2 (x y : Pt) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_r2]
  rfl

lemma dot2_self (u : Pt) : dot2 u u = ‖u‖ ^ 2 := by
  rw [norm_sq_r2, dot2]
  ring

lemma dot2_sub_norm_sq (x y : Pt) : dot2 (x - y) (x - y) = dist x y ^ 2 := by
  rw [dot2_self, dist_eq_norm]

lemma lagrange_r2 (u v : Pt) :
    dot2 u v ^ 2 + det2 u v ^ 2 = dot2 u u * dot2 v v := by
  simp only [dot2, det2]
  ring

lemma eq_zero_of_dot2_det2 {u v : ℝ} {e w : Pt}
    (he : 0 < dot2 e e) (hd : dot2 w e = u) (hx : det2 e w = v) (hu : u = 0) (hv : v = 0) :
    w = 0 := by
  subst hu hv
  have hsq : dot2 w w * dot2 e e = 0 := by
    have h1 := lagrange_r2 e w
    have h2 : dot2 e w = 0 := by
      simp only [dot2] at hd ⊢
      linarith
    rw [h2, hx] at h1
    nlinarith
  have hww : dot2 w w = 0 := (mul_eq_zero.mp hsq).resolve_right he.ne'
  rw [dot2_self] at hww
  have hn : ‖w‖ = 0 := sq_eq_zero_iff.mp hww
  exact norm_eq_zero.mp hn

lemma collinear_of_det2_eq_zero (x y z : Pt) (h : det2 (y - x) (z - x) = 0) :
    Collinear ℝ ({x, y, z} : Set Pt) := by
  by_cases hxy : y = x
  · rw [hxy]
    have hset : ({x, x, z} : Set Pt) = {x, z} := by
      ext w
      simp
    rw [hset]
    exact collinear_pair ℝ x z
  · apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert x ({y, z} : Set Pt))).mpr
    refine ⟨y - x, ?_⟩
    intro w hw
    rcases hw with hwx | hwy | hwz
    · subst hwx; exact ⟨0, by simp⟩
    · subst hwy; exact ⟨1, by simp⟩
    · subst hwz
      have hne : y 0 - x 0 ≠ 0 ∨ y 1 - x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hxy (r2_ext (by linarith [h0.1]) (by linarith [h0.2]))
      simp only [det2, PiLp.sub_apply] at h
      rcases hne with h0 | h1
      · refine ⟨(w 0 - x 0) / (y 0 - x 0), ?_⟩
        rw [vadd_eq_add]
        apply r2_ext
        · change w 0 = ((w 0 - x 0) / (y 0 - x 0)) * (y 0 - x 0) + x 0
          field_simp [h0]
          ring
        · change w 1 = ((w 0 - x 0) / (y 0 - x 0)) * (y 1 - x 1) + x 1
          field_simp [h0]
          linarith
      · refine ⟨(w 1 - x 1) / (y 1 - x 1), ?_⟩
        rw [vadd_eq_add]
        apply r2_ext
        · change w 0 = ((w 1 - x 1) / (y 1 - x 1)) * (y 0 - x 0) + x 0
          field_simp [h1]
          linarith
        · change w 1 = ((w 1 - x 1) / (y 1 - x 1)) * (y 1 - x 1) + x 1
          field_simp [h1]
          ring

lemma card_dist_eq_pair_le_two (A : Finset Pt) (p q : Pt) (r s : ℝ) (hpq : p ≠ q) :
    (A.filter fun z => dist z p = r ∧ dist z q = s).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨_, hxp, hxq⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hyp, hyq⟩ := Finset.mem_filter.mp hy
  obtain ⟨_, hzp, hzq⟩ := Finset.mem_filter.mp hz
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2)) hpq hxy
      hxp hyp hzp hxq hyq hzq with he | he
  · exact hxz he.symm
  · exact hyz he.symm


/- ## Case d = 3, Step 2: CCW ordering of 7 extreme points -/

noncomputable def toComplex (v : Pt) : ℂ := ⟨v 0, v 1⟩

lemma toComplex_norm (v : Pt) : ‖toComplex v‖ = ‖v‖ := by
  have h1 : ‖toComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_r2]
    simp [toComplex, sq]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.ge)

lemma toComplex_re_im (v : Pt) :
    v 0 = ‖v‖ * Real.cos (Complex.arg (toComplex v)) ∧
    v 1 = ‖v‖ * Real.sin (Complex.arg (toComplex v)) := by
  have h1 := Complex.norm_mul_cos_arg (toComplex v)
  have h2 := Complex.norm_mul_sin_arg (toComplex v)
  rw [toComplex_norm] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

lemma det2_eq_norm_sin (u v : Pt) :
    det2 u v = ‖u‖ * ‖v‖ * Real.sin (Complex.arg (toComplex v) - Complex.arg (toComplex u)) := by
  obtain ⟨hu0, hu1⟩ := toComplex_re_im u
  obtain ⟨hv0, hv1⟩ := toComplex_re_im v
  simp only [det2]
  rw [hu0, hu1, hv0, hv1, Real.sin_sub]
  ring

lemma ccw_ordering_of_supported {m : ℕ} (hm : 2 ≤ m) (S : Finset Pt) (hS : S.card = m)
    (hsup : ∀ x ∈ S, ∃ n : Pt, ∀ y ∈ S, y ≠ x → dot2 (y - x) n < 0) :
    ∃ p : Fin m → Pt, (∀ i, p i ∈ S) ∧ Function.Injective p ∧
      ∀ i j k : Fin m, i < j → j < k → 0 < det2 (p j - p i) (p k - p i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let O : Pt := ((1 : ℝ) / (m : ℝ)) • ∑ z ∈ S, z
  have hO_lt : ∀ x ∈ S, ∀ n : Pt, (∀ y ∈ S, y ≠ x → dot2 (y - x) n < 0) →
      dot2 (O - x) n < 0 := by
    intro x hx n hn
    have hsum_eq : dot2 (O - x) n = (1 / (m : ℝ)) * ∑ z ∈ S, dot2 (z - x) n := by
      have hO0 : O 0 - x 0 = (1 / (m : ℝ)) * ∑ z ∈ S, (z 0 - x 0) := by
        have h1 : O 0 = (1 / (m : ℝ)) * ∑ z ∈ S, z 0 := by
          simp [O, Finset.sum_apply]
        have h2 : ∑ z ∈ S, (z 0 - x 0) = (∑ z ∈ S, z 0) - (m : ℝ) * x 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
        rw [h1, h2]
        field_simp [hm_pos.ne']
      have hO1 : O 1 - x 1 = (1 / (m : ℝ)) * ∑ z ∈ S, (z 1 - x 1) := by
        have h1 : O 1 = (1 / (m : ℝ)) * ∑ z ∈ S, z 1 := by
          simp [O, Finset.sum_apply]
        have h2 : ∑ z ∈ S, (z 1 - x 1) = (∑ z ∈ S, z 1) - (m : ℝ) * x 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
        rw [h1, h2]
        field_simp [hm_pos.ne']
      simp only [dot2, PiLp.sub_apply]
      rw [hO0, hO1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [hsum_eq]
    have hne : (S.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hS]; omega)
    obtain ⟨y0, hy0⟩ := hne
    have hsum_neg : ∑ z ∈ S, dot2 (z - x) n < 0 := by
      rw [← Finset.add_sum_erase S _ hx]
      have hx0 : dot2 (x - x) n = 0 := by simp [dot2]
      rw [hx0, zero_add]
      exact Finset.sum_neg (fun z hz => hn z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
        ⟨y0, hy0⟩
    exact mul_neg_of_pos_of_neg (div_pos one_pos hm_pos) hsum_neg
  have hO_ne : ∀ x ∈ S, x - O ≠ 0 := by
    intro x hx h0
    obtain ⟨n, hn⟩ := hsup x hx
    have hlt := hO_lt x hx n hn
    have heq : O - x = 0 := by
      have : x = O := sub_eq_zero.mp h0
      simp [this]
    rw [heq] at hlt
    simp [dot2] at hlt
  have harg_inj : Set.InjOn (fun x : Pt => Complex.arg (toComplex (x - O))) (S : Set Pt) := by
    intro x hx y hy harg
    by_contra hxy
    have hnx : 0 < ‖x - O‖ := norm_pos_iff.mpr (hO_ne x hx)
    have hny : 0 < ‖y - O‖ := norm_pos_iff.mpr (hO_ne y hy)
    obtain ⟨hx0, hx1⟩ := toComplex_re_im (x - O)
    obtain ⟨hy0, hy1⟩ := toComplex_re_im (y - O)
    dsimp only at harg
    rw [harg] at hx0 hx1
    have hscale : y - O = (‖y - O‖ / ‖x - O‖) • (x - O) := by
      apply r2_ext
      · change (y - O) 0 = (‖y - O‖ / ‖x - O‖) * (x - O) 0
        rw [hy0, hx0]
        field_simp [hnx.ne']
      · change (y - O) 1 = (‖y - O‖ / ‖x - O‖) * (x - O) 1
        rw [hy1, hx1]
        field_simp [hnx.ne']
    let t := ‖y - O‖ / ‖x - O‖
    have ht_pos : 0 < t := div_pos hny hnx
    have hy0_eq : y 0 = O 0 + t * (x 0 - O 0) := by
      have := congrArg (fun z : Pt => z 0) hscale
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hy1_eq : y 1 = O 1 + t * (x 1 - O 1) := by
      have := congrArg (fun z : Pt => z 1) hscale
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    rcases lt_trichotomy t 1 with htlt | hteq | htgt
    · -- y = (1 - t) O + t x, contradicts support at y
      obtain ⟨n, hn⟩ := hsup y hy
      have h1 := hO_lt y hy n hn
      have h2 := hn x hx hxy
      have hcomb : (1 - t) * dot2 (O - y) n + t * dot2 (x - y) n = 0 := by
        simp only [dot2, PiLp.sub_apply]
        rw [hy0_eq, hy1_eq]
        ring
      nlinarith only [hcomb, h1, h2, ht_pos, htlt]
    · apply hxy
      have : y - O = x - O := by simpa [t, hteq] using hscale
      exact (sub_left_inj.mp this).symm
    · -- x = (1 - 1/t) O + (1/t) y, contradicts support at x
      obtain ⟨n, hn⟩ := hsup x hx
      have h1 := hO_lt x hx n hn
      have h2 := hn y hy (Ne.symm hxy)
      have hcomb : (t - 1) * dot2 (O - x) n + dot2 (y - x) n = 0 := by
        simp only [dot2, PiLp.sub_apply]
        rw [hy0_eq, hy1_eq]
        ring
      nlinarith only [hcomb, h1, h2, htgt]
  let f : Pt → ℝ := fun x => Complex.arg (toComplex (x - O))
  let T := S.image f
  have hTm : T.card = m := by rw [Finset.card_image_of_injOn harg_inj, hS]
  let emb : Fin m ↪o ℝ := T.orderEmbOfFin hTm
  have hpre : ∀ i : Fin m, ∃ x ∈ S, f x = emb i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hTm i)
  let p : Fin m → Pt := fun i => (hpre i).choose
  have hp_mem : ∀ i, p i ∈ S := fun i => (hpre i).choose_spec.1
  have hp_val : ∀ i, f (p i) = emb i := fun i => (hpre i).choose_spec.2
  have hp_mono : ∀ i j : Fin m, i < j → f (p i) < f (p j) := fun i j hij => by
    rw [hp_val, hp_val]
    exact emb.strictMono hij
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hp_mono i j hlt).ne (congrArg f hij)
    · exact (hp_mono j i hgt).ne (congrArg f hij.symm)
  -- Helper: if a, b, c ∈ S have gap from a to c through b in (0, π], then det2 (b - a) (c - a) > 0
  have hsector : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      ∀ θ1 θ2 : ℝ, 0 < θ1 → 0 < θ2 → θ1 + θ2 ≤ Real.pi →
      (Complex.arg (toComplex (b - O)) - Complex.arg (toComplex (a - O)) = θ1 ∨
       Complex.arg (toComplex (b - O)) - Complex.arg (toComplex (a - O)) = θ1 - 2 * Real.pi) →
      (Complex.arg (toComplex (c - O)) - Complex.arg (toComplex (b - O)) = θ2 ∨
       Complex.arg (toComplex (c - O)) - Complex.arg (toComplex (b - O)) = θ2 - 2 * Real.pi) →
      0 < det2 (b - a) (c - a) := by
    intro a ha b hb c hc hab hbc hac θ1 θ2 h1 h2 h12 hd1 hd2
    have hna : 0 < ‖a - O‖ := norm_pos_iff.mpr (hO_ne a ha)
    have hnb : 0 < ‖b - O‖ := norm_pos_iff.mpr (hO_ne b hb)
    have hnc : 0 < ‖c - O‖ := norm_pos_iff.mpr (hO_ne c hc)
    have hs1 : Real.sin (f b - f a) = Real.sin θ1 := by
      rcases hd1 with h | h
      · rw [h]
      · rw [h, Real.sin_sub_two_pi]
    have hs2 : Real.sin (f c - f b) = Real.sin θ2 := by
      rcases hd2 with h | h
      · rw [h]
      · rw [h, Real.sin_sub_two_pi]
    have hs12 : Real.sin (f c - f a) = Real.sin (θ1 + θ2) := by
      have hdiff : f c - f a = (f c - f b) + (f b - f a) := by ring
      rw [hdiff]
      rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2'
      · rw [h1', h2', add_comm]
      · rw [h1', h2', show θ2 - 2 * Real.pi + θ1 = (θ1 + θ2) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi]
      · rw [h1', h2', show θ2 + (θ1 - 2 * Real.pi) = (θ1 + θ2) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi]
      · rw [h1', h2', show θ2 - 2 * Real.pi + (θ1 - 2 * Real.pi) =
          ((θ1 + θ2) - 2 * Real.pi) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    have hdet_ab : 0 < det2 (a - O) (b - O) := by
      rw [det2_eq_norm_sin]
      change 0 < ‖a - O‖ * ‖b - O‖ * Real.sin (f b - f a)
      rw [hs1]
      exact mul_pos (mul_pos hna hnb) (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    have hdet_bc : 0 < det2 (b - O) (c - O) := by
      rw [det2_eq_norm_sin]
      change 0 < ‖b - O‖ * ‖c - O‖ * Real.sin (f c - f b)
      rw [hs2]
      exact mul_pos (mul_pos hnb hnc) (Real.sin_pos_of_pos_of_lt_pi h2 (by linarith))
    rcases eq_or_lt_of_le h12 with hpi | hlt_pi
    · -- θ1 + θ2 = π, so c - O = -λ (a - O) with λ > 0
      have hcos_ac : Real.cos (f c - f a) = -1 := by
        have hdiff : f c - f a = (f c - f b) + (f b - f a) := by ring
        rw [hdiff]
        rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2'
        · rw [h1', h2', show θ2 + θ1 = Real.pi by linarith, Real.cos_pi]
        · rw [h1', h2', show θ2 - 2 * Real.pi + θ1 = Real.pi - 2 * Real.pi by linarith,
            Real.cos_sub_two_pi, Real.cos_pi]
        · rw [h1', h2', show θ2 + (θ1 - 2 * Real.pi) = Real.pi - 2 * Real.pi by linarith,
            Real.cos_sub_two_pi, Real.cos_pi]
        · rw [h1', h2', show θ2 - 2 * Real.pi + (θ1 - 2 * Real.pi) =
            (Real.pi - 2 * Real.pi) - 2 * Real.pi by linarith,
            Real.cos_sub_two_pi, Real.cos_sub_two_pi, Real.cos_pi]
      have hsin_ac : Real.sin (f c - f a) = 0 := by rw [hs12, hpi, Real.sin_pi]
      obtain ⟨ha0, ha1⟩ := toComplex_re_im (a - O)
      obtain ⟨hc0, hc1⟩ := toComplex_re_im (c - O)
      have hc_eq : c - O = (-(‖c - O‖ / ‖a - O‖)) • (a - O) := by
        have hfc : f c = (f c - f a) + f a := by ring
        have hcosc : Real.cos (f c) = -Real.cos (f a) := by
          rw [hfc, Real.cos_add, hcos_ac, hsin_ac]; ring
        have hsinc : Real.sin (f c) = -Real.sin (f a) := by
          rw [hfc, Real.sin_add, hcos_ac, hsin_ac]; ring
        apply r2_ext
        · change (c - O) 0 = -(‖c - O‖ / ‖a - O‖) * (a - O) 0
          rw [hc0, ha0]
          change ‖c - O‖ * Real.cos (f c) = -(‖c - O‖ / ‖a - O‖) * (‖a - O‖ * Real.cos (f a))
          rw [hcosc]; field_simp [hna.ne']
        · change (c - O) 1 = -(‖c - O‖ / ‖a - O‖) * (a - O) 1
          rw [hc1, ha1]
          change ‖c - O‖ * Real.sin (f c) = -(‖c - O‖ / ‖a - O‖) * (‖a - O‖ * Real.sin (f a))
          rw [hsinc]; field_simp [hna.ne']
      have hdet_eq : det2 (b - a) (c - a) = (1 + ‖c - O‖ / ‖a - O‖) * det2 (a - O) (b - O) := by
        set k := ‖c - O‖ / ‖a - O‖
        have h0 : c 0 = O 0 - k * (a 0 - O 0) := by
          have := congrArg (fun z : Pt => z 0) hc_eq
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        have h1' : c 1 = O 1 - k * (a 1 - O 1) := by
          have := congrArg (fun z : Pt => z 1) hc_eq
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        simp only [det2, PiLp.sub_apply]
        rw [h0, h1']
        ring
      rw [hdet_eq]
      exact mul_pos (by positivity) hdet_ab
    · -- θ1 + θ2 < π
      have hdet_ac : 0 < det2 (a - O) (c - O) := by
        rw [det2_eq_norm_sin]
        change 0 < ‖a - O‖ * ‖c - O‖ * Real.sin (f c - f a)
        rw [hs12]
        exact mul_pos (mul_pos hna hnc) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi)
      let α := det2 (b - O) (c - O) / det2 (a - O) (c - O)
      let β := det2 (a - O) (b - O) / det2 (a - O) (c - O)
      have hα : 0 < α := div_pos hdet_bc hdet_ac
      have hβ : 0 < β := div_pos hdet_ab hdet_ac
      have hcramer : b - O = α • (a - O) + β • (c - O) := by
        have hlin0 : det2 (a - O) (c - O) * (b - O) 0 =
            det2 (b - O) (c - O) * (a - O) 0 + det2 (a - O) (b - O) * (c - O) 0 := by
          simp only [det2, PiLp.sub_apply]; ring
        have hlin1 : det2 (a - O) (c - O) * (b - O) 1 =
            det2 (b - O) (c - O) * (a - O) 1 + det2 (a - O) (b - O) * (c - O) 1 := by
          simp only [det2, PiLp.sub_apply]; ring
        apply r2_ext
        · change (b - O) 0 = α * (a - O) 0 + β * (c - O) 0
          dsimp only [α, β]
          field_simp [hdet_ac.ne']
          linarith only [hlin0]
        · change (b - O) 1 = α * (a - O) 1 + β * (c - O) 1
          dsimp only [α, β]
          field_simp [hdet_ac.ne']
          linarith only [hlin1]
      have hb0 : b 0 = O 0 + α * (a 0 - O 0) + β * (c 0 - O 0) := by
        have := congrArg (fun z : Pt => z 0) hcramer
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
        linarith
      have hb1 : b 1 = O 1 + α * (a 1 - O 1) + β * (c 1 - O 1) := by
        have := congrArg (fun z : Pt => z 1) hcramer
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
        linarith
      have hsum_gt : 1 < α + β := by
        by_contra! hle
        obtain ⟨n, hn⟩ := hsup b hb
        have hOn := hO_lt b hb n hn
        have han := hn a ha hab
        have hcn := hn c hc hbc.symm
        have hcomb : (1 - α - β) * dot2 (O - b) n + α * dot2 (a - b) n + β * dot2 (c - b) n = 0 := by
          simp only [dot2, PiLp.sub_apply]
          rw [hb0, hb1]
          ring
        nlinarith only [hcomb, hOn, han, hcn, hα, hβ, hle]
      have hdet_eq : det2 (b - a) (c - a) = (α + β - 1) * det2 (a - O) (c - O) := by
        simp only [det2, PiLp.sub_apply]
        rw [hb0, hb1]
        ring
      rw [hdet_eq]
      exact mul_pos (by linarith) hdet_ac
  refine ⟨p, hp_mem, hp_inj, ?_⟩
  intro i j k hij hjk
  let a := p i; let b := p j; let c := p k
  have ha : a ∈ S := hp_mem i; have hb : b ∈ S := hp_mem j; have hc : c ∈ S := hp_mem k
  have hab : a ≠ b := hp_inj.ne hij.ne
  have hbc : b ≠ c := hp_inj.ne hjk.ne
  have hac : a ≠ c := hp_inj.ne (hij.trans hjk).ne
  have hfa_lt : f a < f b := hp_mono i j hij
  have hfb_lt : f b < f c := hp_mono j k hjk
  have hfa_gt : -Real.pi < f a := Complex.neg_pi_lt_arg _
  have hfc_le : f c ≤ Real.pi := Complex.arg_le_pi _
  let g1 := f b - f a
  let g2 := f c - f b
  let g3 := 2 * Real.pi - (f c - f a)
  have hg1 : 0 < g1 := by dsimp [g1]; linarith
  have hg2 : 0 < g2 := by dsimp [g2]; linarith
  have hg3 : 0 < g3 := by dsimp [g3]; linarith
  have hcyc1 : det2 (b - a) (c - a) = det2 (c - b) (a - b) := by simp only [det2, PiLp.sub_apply]; ring
  have hcyc2 : det2 (b - a) (c - a) = det2 (a - c) (b - c) := by simp only [det2, PiLp.sub_apply]; ring
  by_cases h12 : g1 + g2 ≤ Real.pi
  · exact hsector a ha b hb c hc hab hbc hac g1 g2 hg1 hg2 h12 (Or.inl rfl) (Or.inl rfl)
  by_cases h23 : g2 + g3 ≤ Real.pi
  · rw [hcyc1]
    exact hsector b hb c hc a ha hbc hac.symm hab.symm g2 g3 hg2 hg3 h23 (Or.inl rfl)
      (Or.inr (by dsimp [g3]; ring))
  by_cases h31 : g3 + g1 ≤ Real.pi
  · rw [hcyc2]
    exact hsector c hc a ha b hb hac.symm hab hbc.symm g3 g1 hg3 hg1 h31
      (Or.inr (by dsimp [g3]; ring)) (Or.inl rfl)
  -- Otherwise all three gaps g1, g2, g3 < π
  have hna : 0 < ‖a - O‖ := norm_pos_iff.mpr (hO_ne a ha)
  have hnb : 0 < ‖b - O‖ := norm_pos_iff.mpr (hO_ne b hb)
  have hnc : 0 < ‖c - O‖ := norm_pos_iff.mpr (hO_ne c hc)
  have hg1_lt : g1 < Real.pi := by dsimp [g1, g2, g3] at h23 ⊢; linarith
  have hg2_lt : g2 < Real.pi := by dsimp [g1, g2, g3] at h31 ⊢; linarith
  have hg3_lt : g3 < Real.pi := by dsimp [g1, g2, g3] at h12 ⊢; linarith
  have hd1 : 0 < det2 (a - O) (b - O) := by
    rw [det2_eq_norm_sin]
    exact mul_pos (mul_pos hna hnb) (Real.sin_pos_of_pos_of_lt_pi hg1 hg1_lt)
  have hd2 : 0 < det2 (b - O) (c - O) := by
    rw [det2_eq_norm_sin]
    exact mul_pos (mul_pos hnb hnc) (Real.sin_pos_of_pos_of_lt_pi hg2 hg2_lt)
  have hd3 : 0 < det2 (c - O) (a - O) := by
    rw [det2_eq_norm_sin]
    have hsin : Real.sin (f a - f c) = Real.sin g3 := by
      rw [show f a - f c = g3 - 2 * Real.pi by dsimp [g3]; ring, Real.sin_sub_two_pi]
    change 0 < ‖c - O‖ * ‖a - O‖ * Real.sin (f a - f c)
    rw [hsin]
    exact mul_pos (mul_pos hnc hna) (Real.sin_pos_of_pos_of_lt_pi hg3 hg3_lt)
  have hsum : det2 (b - a) (c - a) = det2 (a - O) (b - O) + det2 (b - O) (c - O) + det2 (c - O) (a - O) := by
    simp only [det2, PiLp.sub_apply]; ring
  linarith

/- ## Case d = 3, Step 3: Crossing-diagonal inequality and 7-gon rigidity -/

lemma dist_lt_add_of_det2_ne_zero (u q v : Pt) (h : det2 (u - q) (v - q) ≠ 0) :
    dist u v < dist u q + dist q v := by
  have hL := lagrange_r2 (u - q) (v - q)
  rw [dot2_sub_norm_sq, dot2_sub_norm_sq] at hL
  have hdet_pos : 0 < det2 (u - q) (v - q) ^ 2 := sq_pos_of_ne_zero h
  have hprod : -dot2 (u - q) (v - q) < dist u q * dist v q := by
    by_contra! hle
    have hnn : 0 ≤ dist u q * dist v q := mul_nonneg dist_nonneg dist_nonneg
    have hsq_le : (dist u q * dist v q) ^ 2 ≤ (-dot2 (u - q) (v - q)) ^ 2 := by
      nlinarith only [hle, hnn]
    nlinarith only [hL, hdet_pos, hsq_le]
  have hexp : dist u v ^ 2 = dist u q ^ 2 + dist v q ^ 2 - 2 * dot2 (u - q) (v - q) := by
    rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]
    simp only [dot2, PiLp.sub_apply]
    ring
  have hsq : dist u v ^ 2 < (dist u q + dist q v) ^ 2 := by
    rw [dist_comm q v]
    nlinarith only [hexp, hprod]
  nlinarith only [hsq, dist_nonneg (x := u) (y := v), dist_nonneg (x := u) (y := q),
    dist_nonneg (x := q) (y := v)]

lemma crossing_diag_gt (x y z w : Pt)
    (hd1 : 0 < det2 (z - x) (w - x)) (hd2 : 0 < det2 (y - x) (z - x))
    (hd3 : 0 < det2 (y - x) (w - x)) (hd4 : 0 < det2 (z - y) (w - y)) :
    dist x y + dist z w < dist x z + dist y w ∧
    dist y z + dist w x < dist x z + dist y w := by
  set d1 := det2 (z - x) (w - x)
  set d2 := det2 (y - x) (z - x)
  set d3 := det2 (y - x) (w - x)
  set d4 := det2 (z - y) (w - y)
  have hsum : d1 + d2 = d3 + d4 := by
    simp only [d1, d2, d3, d4, det2, PiLp.sub_apply]; ring
  have hden : 0 < d1 + d2 := by linarith
  let q : Pt := (d1 / (d1 + d2)) • y + (d2 / (d1 + d2)) • w
  have hq_xz : q = (d4 / (d1 + d2)) • x + (d3 / (d1 + d2)) • z := by
    apply r2_ext
    · change (d1 / (d1 + d2)) * y 0 + (d2 / (d1 + d2)) * w 0 =
        (d4 / (d1 + d2)) * x 0 + (d3 / (d1 + d2)) * z 0
      field_simp [hden.ne']
      simp only [d1, d2, d3, d4, det2, PiLp.sub_apply]; ring
    · change (d1 / (d1 + d2)) * y 1 + (d2 / (d1 + d2)) * w 1 =
        (d4 / (d1 + d2)) * x 1 + (d3 / (d1 + d2)) * z 1
      field_simp [hden.ne']
      simp only [d1, d2, d3, d4, det2, PiLp.sub_apply]; ring
  have hseg : ∀ (u v : Pt) (t : ℝ), 0 < t → t < 1 →
      dist u ((1 - t) • u + t • v) + dist ((1 - t) • u + t • v) v = dist u v := by
    intro u v t ht0 ht1
    have h1 : (1 - t) • u + t • v - u = t • (v - u) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : v - ((1 - t) • u + t • v) = (1 - t) • (v - u) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_comm u _, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg ht0.le,
      dist_comm _ v, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
      dist_comm u v, dist_eq_norm]
    ring
  have hxz : dist x q + dist q z = dist x z := by
    have h1 : q = (1 - d3 / (d1 + d2)) • x + (d3 / (d1 + d2)) • z := by
      rw [hq_xz]
      congr 1
      have : 1 - d3 / (d1 + d2) = d4 / (d1 + d2) := by field_simp [hden.ne']; linarith
      rw [this]
    rw [h1]
    exact hseg x z (d3 / (d1 + d2)) (div_pos hd3 hden) ((div_lt_one hden).mpr (by linarith))
  have hyw : dist y q + dist q w = dist y w := by
    have h1 : q = (1 - d2 / (d1 + d2)) • y + (d2 / (d1 + d2)) • w := by
      dsimp [q]
      congr 1
      have : 1 - d2 / (d1 + d2) = d1 / (d1 + d2) := by field_simp [hden.ne']; ring
      rw [this]
    rw [h1]
    exact hseg y w (d2 / (d1 + d2)) (div_pos hd2 hden) ((div_lt_one hden).mpr (by linarith))
  have hq_sub_x : x - q = (-(d3 / (d1 + d2))) • (z - x) := by
    rw [hq_xz]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden.ne']; rw [hsum]; ring
  have hq_sub_z : z - q = (d4 / (d1 + d2)) • (z - x) := by
    rw [hq_xz]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden.ne']; rw [hsum]; ring
  have hq_sub_y : y - q = (-(d2 / (d1 + d2))) • (w - y) := by
    dsimp [q]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden.ne']; ring
  have hq_sub_w : w - q = (d1 / (d1 + d2)) • (w - y) := by
    dsimp [q]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hden.ne']; ring
  have hdet_zx_wy : det2 (z - x) (w - y) = d1 + d2 := by
    simp only [d1, d2, det2, PiLp.sub_apply]; ring
  have hdet_smul : ∀ (a' b' : ℝ) (u v : Pt), det2 (a' • u) (b' • v) = a' * b' * det2 u v := by
    intro a' b' u v; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet_xy : det2 (x - q) (y - q) ≠ 0 := by
    rw [hq_sub_x, hq_sub_y, hdet_smul, hdet_zx_wy]
    have hval : -(d3 / (d1 + d2)) * -(d2 / (d1 + d2)) * (d1 + d2) = d3 * d2 / (d1 + d2) := by
      field_simp [hden.ne']
    rw [hval]
    exact (div_pos (mul_pos hd3 hd2) hden).ne'
  have hdet_zw : det2 (z - q) (w - q) ≠ 0 := by
    rw [hq_sub_z, hq_sub_w, hdet_smul, hdet_zx_wy]
    have hval : d4 / (d1 + d2) * (d1 / (d1 + d2)) * (d1 + d2) = d4 * d1 / (d1 + d2) := by
      field_simp [hden.ne']
    rw [hval]
    exact (div_pos (mul_pos hd4 hd1) hden).ne'
  have hdet_yz : det2 (y - q) (z - q) ≠ 0 := by
    rw [hq_sub_y, hq_sub_z, hdet_smul]
    have hanti : det2 (w - y) (z - x) = -(d1 + d2) := by
      rw [← hdet_zx_wy]; simp only [det2]; ring
    rw [hanti]
    have hval : -(d2 / (d1 + d2)) * (d4 / (d1 + d2)) * -(d1 + d2) = d2 * d4 / (d1 + d2) := by
      field_simp [hden.ne']
    rw [hval]
    exact (div_pos (mul_pos hd2 hd4) hden).ne'
  have hdet_wx : det2 (w - q) (x - q) ≠ 0 := by
    rw [hq_sub_w, hq_sub_x, hdet_smul]
    have hanti : det2 (w - y) (z - x) = -(d1 + d2) := by
      rw [← hdet_zx_wy]; simp only [det2]; ring
    rw [hanti]
    have hval : d1 / (d1 + d2) * -(d3 / (d1 + d2)) * -(d1 + d2) = d1 * d3 / (d1 + d2) := by
      field_simp [hden.ne']
    rw [hval]
    exact (div_pos (mul_pos hd1 hd3) hden).ne'
  have hxy_lt := dist_lt_add_of_det2_ne_zero x q y hdet_xy
  have hzw_lt := dist_lt_add_of_det2_ne_zero z q w hdet_zw
  have hyz_lt := dist_lt_add_of_det2_ne_zero y q z hdet_yz
  have hwx_lt := dist_lt_add_of_det2_ne_zero w q x hdet_wx
  constructor
  · rw [← hxz, ← hyw]
    linarith [dist_comm q y, dist_comm q z]
  · rw [← hxz, ← hyw]
    linarith [dist_comm q z, dist_comm q x, dist_comm q w]

lemma convex_seven_unique (d : ZMod 7 → ZMod 7 → ℝ) (a b c : ℝ)
    (hab : a < b) (hbc : b < c)
    (hsym : ∀ i j, d i j = d j i)
    (hval : ∀ i j, i ≠ j → d i j = a ∨ d i j = b ∨ d i j = c)
    (hcross : ∀ (i : ZMod 7) (s1 s2 s3 : ℕ), 0 < s1 → s1 < s2 → s2 < s3 → s3 < 7 →
      d i (i + s1) + d (i + s2) (i + s3) < d i (i + s2) + d (i + s1) (i + s3) ∧
      d (i + s1) (i + s2) + d (i + s3) i < d i (i + s2) + d (i + s1) (i + s3)) :
    (∀ i : ZMod 7, d i (i + 1) = a) ∧ (∀ i : ZMod 7, d i (i + 2) = b) := by
  have hle : ∀ i j, i ≠ j → a ≤ d i j ∧ d i j ≤ c := by
    intro i j hij
    rcases hval i j hij with h | h | h <;> constructor <;> linarith
  have hq : ∀ (i : ZMod 7) (s1 s2 s3 : ℕ), 0 < s1 → s1 < s2 → s2 < s3 → s3 < 7 →
      d i (i + (s1 : ZMod 7)) + d (i + (s2 : ZMod 7)) (i + (s3 : ZMod 7)) <
        d i (i + (s2 : ZMod 7)) + d (i + (s1 : ZMod 7)) (i + (s3 : ZMod 7)) ∧
      d (i + (s1 : ZMod 7)) (i + (s2 : ZMod 7)) + d (i + (s3 : ZMod 7)) i <
        d i (i + (s2 : ZMod 7)) + d (i + (s1 : ZMod 7)) (i + (s3 : ZMod 7)) := hcross
  have hne : ∀ (i : ZMod 7) (k : ℕ), 0 < k → k < 7 → i ≠ i + (k : ZMod 7) := by
    intro i k hk0 hk7 he
    have h0 : (k : ZMod 7) = 0 := by
      have := congrArg (· - i) he
      simpa using this.symm
    have hdvd : 7 ∣ k := (ZMod.natCast_eq_zero_iff k 7).mp h0
    omega
  have hne_add : ∀ (i : ZMod 7) (u v : ℕ), u < v → v < 7 →
      i + (u : ZMod 7) ≠ i + (v : ZMod 7) := by
    intro i u v huv hv he
    have hsub : ((v - u : ℕ) : ZMod 7) = 0 := by
      rw [Nat.cast_sub huv.le]
      have := congrArg (· - i - (u : ZMod 7)) he
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
    have hdvd : 7 ∣ v - u := (ZMod.natCast_eq_zero_iff (v - u) 7).mp hsub
    omega
  -- Lemma 1: no step-1 edge is c
  have hL1 : ∀ i : ZMod 7, d i (i + 1) ≠ c := by
    intro i hc01
    have hab_sub : ∀ (u v : ℕ), 2 ≤ u → u < v → v ≤ 6 →
        d (i + (u : ZMod 7)) (i + (v : ZMod 7)) = a ∨
        d (i + (u : ZMod 7)) (i + (v : ZMod 7)) = b := by
      intro u v hu huv hv
      have hcr := (hq i 1 u v (by omega) (by omega) huv (by omega)).1
      have hiu : i ≠ i + (u : ZMod 7) := hne i u (by omega) (by omega)
      have h1v : i + (1 : ZMod 7) ≠ i + (v : ZMod 7) := by
        simpa using hne_add i 1 v (by omega) (by omega)
      have huv_ne : i + (u : ZMod 7) ≠ i + (v : ZMod 7) := hne_add i u v huv (by omega)
      have h1 := (hle _ _ hiu).2
      have h2 := (hle _ _ h1v).2
      rcases hval _ _ huv_ne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Nat.cast_one] at hcr
        linarith
    -- On 5-subset {i+2, i+3, i+4, i+5, i+6}, all edges lie in {a, b}
    have hab_ge : ∀ (u v : ℕ), 2 ≤ u → u < v → v ≤ 6 →
        a ≤ d (i + (u : ZMod 7)) (i + (v : ZMod 7)) := fun u v hu huv hv => by
      rcases hab_sub u v hu huv hv with h | h <;> linarith
    have h24 : d (i + 2) (i + 4) = b := by
      rcases hab_sub 2 4 (by omega) (by omega) (by omega) with h24a | h24b
      · exfalso
        have hcr1 := hq (i + 2) 1 2 3 (by omega) (by omega) (by omega) (by omega)
        have hcr2 := hq (i + 2) 1 2 4 (by omega) (by omega) (by omega) (by omega)
        have hcr3 := hq (i + 2) 2 3 4 (by omega) (by omega) (by omega) (by omega)
        have hge23 := hab_ge 2 3 (by omega) (by omega) (by omega)
        have hge34 := hab_ge 3 4 (by omega) (by omega) (by omega)
        have hge45 := hab_ge 4 5 (by omega) (by omega) (by omega)
        have hge46 := hab_ge 4 6 (by omega) (by omega) (by omega)
        have hge56 := hab_ge 5 6 (by omega) (by omega) (by omega)
        have hs35 := hab_sub 3 5 (by omega) (by omega) (by omega)
        have hs25 := hab_sub 2 5 (by omega) (by omega) (by omega)
        have hs36 := hab_sub 3 6 (by omega) (by omega) (by omega)
        have hs46 := hab_sub 4 6 (by omega) (by omega) (by omega)
        simp only [Nat.cast_one, Nat.cast_ofNat, add_assoc] at hcr1 hcr2 hcr3 hge23 hge34 hge45 hge46 hge56 hs35 hs25 hs36 hs46 h24a
        norm_num at hcr1 hcr2 hcr3
        rw [hsym (i + 5) (i + 2)] at hcr1
        rw [hsym (i + 6) (i + 2)] at hcr2 hcr3
        have h35 : d (i + 3) (i + 5) = b := by rcases hs35 with h | h <;> linarith [hcr1.1]
        have h25 : d (i + 2) (i + 5) = a := by rcases hs25 with h | h <;> linarith [hcr1.2]
        have h36 : d (i + 3) (i + 6) = b := by rcases hs36 with h | h <;> linarith [hcr2.1]
        have h46 : d (i + 4) (i + 6) = a := by rcases hs46 with h | h <;> linarith [hcr2.1]
        linarith [hcr3.1]
      · exact h24b
    have h35 : d (i + 3) (i + 5) = b := by
      rcases hab_sub 3 5 (by omega) (by omega) (by omega) with h35a | h35b
      · exfalso
        have hcr1 := hq (i + 2) 1 2 3 (by omega) (by omega) (by omega) (by omega)
        have hcr2 := hq (i + 3) 1 2 3 (by omega) (by omega) (by omega) (by omega)
        have hcr3 := hq (i + 2) 1 2 4 (by omega) (by omega) (by omega) (by omega)
        have hge23 := hab_ge 2 3 (by omega) (by omega) (by omega)
        have hge34 := hab_ge 3 4 (by omega) (by omega) (by omega)
        have hge45 := hab_ge 4 5 (by omega) (by omega) (by omega)
        have hge56 := hab_ge 5 6 (by omega) (by omega) (by omega)
        have hs25 := hab_sub 2 5 (by omega) (by omega) (by omega)
        have hs46 := hab_sub 4 6 (by omega) (by omega) (by omega)
        have hs36 := hab_sub 3 6 (by omega) (by omega) (by omega)
        have hs26 := hab_sub 2 6 (by omega) (by omega) (by omega)
        simp only [Nat.cast_one, Nat.cast_ofNat, add_assoc] at hcr1 hcr2 hcr3 hge23 hge34 hge45 hge56 hs25 hs46 hs36 hs26 h35a
        norm_num at hcr1 hcr2 hcr3
        rw [hsym (i + 5) (i + 2)] at hcr1
        rw [hsym (i + 6) (i + 3)] at hcr2
        rw [hsym (i + 6) (i + 2)] at hcr3
        have h25 : d (i + 2) (i + 5) = a := by rcases hs25 with h | h <;> linarith [hcr1.2, h24]
        have h46 : d (i + 4) (i + 6) = b := by rcases hs46 with h | h <;> linarith [hcr2.1]
        have h36 : d (i + 3) (i + 6) = a := by rcases hs36 with h | h <;> linarith [hcr2.2]
        have hcr4 := (hq (i + 2) 1 3 4 (by omega) (by omega) (by omega) (by omega)).1
        simp only [Nat.cast_one, Nat.cast_ofNat, add_assoc] at hcr4
        norm_num at hcr4
        linarith [hcr4]
      · exact h35b
    have hcr0124 := (hq i 1 2 4 (by omega) (by omega) (by omega) (by omega)).1
    have hcr0135 := (hq i 1 3 5 (by omega) (by omega) (by omega) (by omega)).1
    have hcr0235 := (hq i 2 3 5 (by omega) (by omega) (by omega) (by omega)).1
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr0124 hcr0135 hcr0235
    have h14_le : d (i + 1) (i + 4) ≤ c := (hle _ _ (by simpa using hne_add i 1 4 (by omega) (by omega))).2
    have h15_le : d (i + 1) (i + 5) ≤ c := (hle _ _ (by simpa using hne_add i 1 5 (by omega) (by omega))).2
    have h02 : d i (i + 2) = c := by
      rcases hval i (i + 2) (hne i 2 (by omega) (by omega)) with h | h | h <;> linarith
    have h03 : d i (i + 3) = c := by
      rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h | h | h <;> linarith
    have hs25 := hab_sub 2 5 (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hs25
    rcases hs25 with h25 | h25 <;> linarith
  -- Lemma 2: no step-3 edge is a
  have hL2 : ∀ i : ZMod 7, d i (i + 3) ≠ a := by
    intro i ha03
    have hcross_bc : ∀ (u v : ℕ), (u = 1 ∨ u = 2) → (v = 4 ∨ v = 5 ∨ v = 6) →
        d (i + (u : ZMod 7)) (i + (v : ZMod 7)) = b ∨
        d (i + (u : ZMod 7)) (i + (v : ZMod 7)) = c := by
      intro u v hu hv
      have hcr := (hq i u 3 v (by omega) (by omega) (by omega) (by omega)).1
      have hiu : a ≤ d i (i + (u : ZMod 7)) := (hle _ _ (hne i u (by omega) (by omega))).1
      have h3v : a ≤ d (i + 3) (i + (v : ZMod 7)) :=
        (hle _ _ (by simpa using hne_add i 3 v (by omega) (by omega))).1
      have huv : i + (u : ZMod 7) ≠ i + (v : ZMod 7) := hne_add i u v (by omega) (by omega)
      rcases hval _ _ huv with h | h | h
      · norm_num at hcr; linarith
      · exact Or.inl h
      · exact Or.inr h
    have hforce : ∀ (u v : ℕ), (u = 1 ∨ u = 2) → (v = 4 ∨ v = 5 ∨ v = 6) →
        d (i + (u : ZMod 7)) (i + (v : ZMod 7)) = b →
        d i (i + (u : ZMod 7)) = a ∧ d (i + (u : ZMod 7)) (i + 3) = a ∧
        d (i + 3) (i + (v : ZMod 7)) = a ∧ d (i + (v : ZMod 7)) i = a := by
      intro u v hu hv hbv
      have hcr := hq i u 3 v (by omega) (by omega) (by omega) (by omega)
      norm_num at hcr
      have hne1 : i ≠ i + (u : ZMod 7) := hne i u (by omega) (by omega)
      have hne2 : i + (u : ZMod 7) ≠ i + 3 := by simpa using hne_add i u 3 (by omega) (by omega)
      have hne3 : i + 3 ≠ i + (v : ZMod 7) := by simpa using hne_add i 3 v (by omega) (by omega)
      have hne4 : i + (v : ZMod 7) ≠ i := (hne i v (by omega) (by omega)).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hval _ _ hne1 with h | h | h <;> linarith [(hle _ _ hne3).1]
      · rcases hval _ _ hne2 with h | h | h <;> linarith [(hle _ _ hne4).1]
      · rcases hval _ _ hne3 with h | h | h <;> linarith [(hle _ _ hne1).1]
      · rcases hval _ _ hne4 with h | h | h <;> linarith [(hle _ _ hne2).1]
    have h15_or_24 : d (i + 1) (i + 5) = b ∨ d (i + 2) (i + 4) = b := by
      have hcr := (hq (i + 1) 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat, add_assoc] at hcr; norm_num at hcr
      rw [hsym (i + 5) (i + 1)] at hcr
      have h14 := (hle (i + 1) (i + 4) (by simpa using hne_add i 1 4 (by omega) (by omega))).2
      have h25 := (hle (i + 2) (i + 5) (by simpa using hne_add i 2 5 (by omega) (by omega))).2
      rcases hcross_bc 1 5 (Or.inl rfl) (Or.inr (Or.inl rfl)) with h15 | h15
      · exact Or.inl (by simpa using h15)
      rcases hcross_bc 2 4 (Or.inr rfl) (Or.inl rfl) with h24 | h24
      · exact Or.inr (by simpa using h24)
      simp only [Nat.cast_one, Nat.cast_ofNat] at h15 h24
      linarith
    have h16_or_25 : d (i + 1) (i + 6) = b ∨ d (i + 2) (i + 5) = b := by
      have hcr := (hq (i + 1) 1 4 5 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat, add_assoc] at hcr; norm_num at hcr
      rw [hsym (i + 6) (i + 1)] at hcr
      have h15 := (hle (i + 1) (i + 5) (by simpa using hne_add i 1 5 (by omega) (by omega))).2
      have h26 := (hle (i + 2) (i + 6) (by simpa using hne_add i 2 6 (by omega) (by omega))).2
      rcases hcross_bc 1 6 (Or.inl rfl) (Or.inr (Or.inr rfl)) with h16 | h16
      · exact Or.inl (by simpa using h16)
      rcases hcross_bc 2 5 (Or.inr rfl) (Or.inr (Or.inl rfl)) with h25 | h25
      · exact Or.inr (by simpa using h25)
      simp only [Nat.cast_one, Nat.cast_ofNat] at h16 h25
      linarith
    rcases h15_or_24 with h15 | h24 <;> rcases h16_or_25 with h16 | h25
    · have f1 := hforce 1 5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by simpa using h15)
      have f2 := hforce 1 6 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by simpa using h16)
      have hcr := (hq i 3 5 6 (by omega) (by omega) (by omega) (by omega)).1
      simp only [Nat.cast_ofNat] at f1 f2 hcr
      rw [hsym (i + 5) i] at f1
      have h56 := (hle (i + 5) (i + 6) (by simpa using hne_add i 5 6 (by omega) (by omega))).1
      linarith
    · have f1 := hforce 1 5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by simpa using h15)
      have f2 := hforce 2 5 (Or.inr rfl) (Or.inr (Or.inl rfl)) (by simpa using h25)
      have hcr := (hq i 1 2 3 (by omega) (by omega) (by omega) (by omega)).1
      simp only [Nat.cast_one, Nat.cast_ofNat] at f1 f2 hcr
      have h01 := (hle i (i + 1) (hne i 1 (by omega) (by omega))).1
      have h23 := (hle (i + 2) (i + 3) (by simpa using hne_add i 2 3 (by omega) (by omega))).1
      linarith
    · have f1 := hforce 2 4 (Or.inr rfl) (Or.inl rfl) (by simpa using h24)
      have f2 := hforce 1 6 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by simpa using h16)
      have hcr := (hq i 1 2 3 (by omega) (by omega) (by omega) (by omega)).1
      simp only [Nat.cast_one, Nat.cast_ofNat] at f1 f2 hcr
      have h01 := (hle i (i + 1) (hne i 1 (by omega) (by omega))).1
      have h23 := (hle (i + 2) (i + 3) (by simpa using hne_add i 2 3 (by omega) (by omega))).1
      linarith
    · have f1 := hforce 2 4 (Or.inr rfl) (Or.inl rfl) (by simpa using h24)
      have f2 := hforce 2 5 (Or.inr rfl) (Or.inr (Or.inl rfl)) (by simpa using h25)
      have hcr := (hq i 3 4 5 (by omega) (by omega) (by omega) (by omega)).1
      simp only [Nat.cast_ofNat] at f1 f2 hcr
      rw [hsym (i + 4) i] at f1
      have h45 := (hle (i + 4) (i + 5) (by simpa using hne_add i 4 5 (by omega) (by omega))).1
      linarith
  have hL2' : ∀ i : ZMod 7, d i (i + 4) ≠ a := by
    intro i h
    rw [hsym] at h
    have hi : (i + 4) + 3 = i := by rw [add_assoc, show (4 : ZMod 7) + 3 = 0 by decide, add_zero]
    have h' : d (i + 4) ((i + 4) + 3) = a := by rwa [hi]
    exact hL2 (i + 4) h'
  -- Lemma 3: no step-2 edge is a
  have hL3 : ∀ i : ZMod 7, d i (i + 2) ≠ a := by
    intro i ha02
    have hcr1 := (hq i 1 2 3 (by omega) (by omega) (by omega) (by omega)).2
    have hcr2 := (hq i 1 2 4 (by omega) (by omega) (by omega) (by omega)).2
    have hcr3 := (hq i 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr1 hcr2 hcr3
    rw [hsym (i + 3) i] at hcr1
    rw [hsym (i + 4) i] at hcr2 hcr3
    have h12 : a ≤ d (i + 1) (i + 2) := (hle _ _ (by simpa using hne_add i 1 2 (by omega) (by omega))).1
    have h03_ge : b ≤ d i (i + 3) := by
      rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h | h | h
      · exact (hL2 i h).elim
      · linarith
      · linarith
    have h04_ge : b ≤ d i (i + 4) := by
      rcases hval i (i + 4) (hne i 4 (by omega) (by omega)) with h | h | h
      · exact (hL2' i h).elim
      · linarith
      · linarith
    have h13 : d (i + 1) (i + 3) = c := by
      rcases hval (i + 1) (i + 3) (by simpa using hne_add i 1 3 (by omega) (by omega)) with h | h | h <;> linarith
    have h14 : d (i + 1) (i + 4) = c := by
      rcases hval (i + 1) (i + 4) (by simpa using hne_add i 1 4 (by omega) (by omega)) with h | h | h <;> linarith
    have h03 : d i (i + 3) = b := by
      rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h | h | h
      · exact (hL2 i h).elim
      · exact h
      · linarith
    have h04 : d i (i + 4) = b := by
      rcases hval i (i + 4) (hne i 4 (by omega) (by omega)) with h | h | h
      · exact (hL2' i h).elim
      · exact h
      · linarith
    linarith
  have hL3' : ∀ i : ZMod 7, d i (i + 5) ≠ a := by
    intro i h
    rw [hsym] at h
    have hi : (i + 5) + 2 = i := by rw [add_assoc, show (5 : ZMod 7) + 2 = 0 by decide, add_zero]
    have h' : d (i + 5) ((i + 5) + 2) = a := by rwa [hi]
    exact hL3 (i + 5) h'
  -- Lemma 4: every step-3 edge is c
  have hL4 : ∀ i : ZMod 7, d i (i + 3) = c := by
    intro i
    rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h03a | h03b | h03c
    · exact (hL2 i h03a).elim
    · exfalso
      have hcr1 := (hq i 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
      have hcr2 := (hq i 1 3 5 (by omega) (by omega) (by omega) (by omega)).2
      have hcr3 := (hq i 1 4 5 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr1 hcr2 hcr3
      rw [hsym (i + 4) i] at hcr1
      rw [hsym (i + 5) i] at hcr2 hcr3
      have h13_ge : b ≤ d (i + 1) (i + 3) := by
        rcases hval (i + 1) (i + 3) (by simpa using hne_add i 1 3 (by omega) (by omega)) with h | h | h
        · rw [show i + 3 = (i + 1) + 2 by ring] at h; exact (hL3 (i + 1) h).elim
        · linarith
        · linarith
      have h04_ge : b ≤ d i (i + 4) := by
        rcases hval i (i + 4) (hne i 4 (by omega) (by omega)) with h | h | h
        · exact (hL2' i h).elim
        · linarith
        · linarith
      have h05_ge : b ≤ d i (i + 5) := by
        rcases hval i (i + 5) (hne i 5 (by omega) (by omega)) with h | h | h
        · exact (hL3' i h).elim
        · linarith
        · linarith
      have h14 : d (i + 1) (i + 4) = c := by
        rcases hval (i + 1) (i + 4) (by simpa using hne_add i 1 4 (by omega) (by omega)) with h | h | h <;> linarith
      have h15 : d (i + 1) (i + 5) = c := by
        rcases hval (i + 1) (i + 5) (by simpa using hne_add i 1 5 (by omega) (by omega)) with h | h | h <;> linarith
      have h04 : d i (i + 4) = b := by
        rcases hval i (i + 4) (hne i 4 (by omega) (by omega)) with h | h | h
        · exact (hL2' i h).elim
        · exact h
        · linarith
      have h05 : d i (i + 5) = b := by
        rcases hval i (i + 5) (hne i 5 (by omega) (by omega)) with h | h | h
        · exact (hL3' i h).elim
        · exact h
        · linarith
      linarith
    · exact h03c
  have hL4' : ∀ i : ZMod 7, d i (i + 4) = c := by
    intro i
    rw [hsym]
    have hi : i = (i + 4) + 3 := by rw [add_assoc, show (4 : ZMod 7) + 3 = 0 by decide, add_zero]
    conv_lhs => rhs; rw [hi]
    exact hL4 (i + 4)
  -- Lemma 5: every step-2 edge is b
  have hL5 : ∀ i : ZMod 7, d i (i + 2) = b := by
    intro i
    have hcr := (hq (i - 1) 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
    have h1 : (i - 1) + 1 = i := by ring
    have h2 : (i - 1) + 3 = i + 2 := by ring
    have h3 : (i - 1) + 4 = i + 3 := by ring
    rw [h1, h2, h3] at hcr
    have hc1 : d (i - 1) (i + 2) = c := by rw [show i + 2 = (i - 1) + 3 by ring]; exact hL4 (i - 1)
    have hc2 : d i (i + 3) = c := hL4 i
    have hc3 : d (i + 3) (i - 1) = c := by
      rw [hsym, show i + 3 = (i - 1) + 4 by ring]; exact hL4' (i - 1)
    rcases hval i (i + 2) (hne i 2 (by omega) (by omega)) with h | h | h
    · exact (hL3 i h).elim
    · exact h
    · linarith
  -- Lemma 6: every step-1 edge is a
  have hL6 : ∀ i : ZMod 7, d i (i + 1) = a := by
    intro i
    have hcr := (hq i 1 2 5 (by omega) (by omega) (by omega) (by omega)).1
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
    have hb02 : d i (i + 2) = b := hL5 i
    have hc15 : d (i + 1) (i + 5) = c := by
      rw [show i + 5 = (i + 1) + 4 by ring]; exact hL4' (i + 1)
    have hc25 : d (i + 2) (i + 5) = c := by
      rw [show i + 5 = (i + 2) + 3 by ring]; exact hL4 (i + 2)
    rcases hval i (i + 1) (hne i 1 (by omega) (by omega)) with h | h | h
    · exact h
    · linarith
    · linarith
  exact ⟨hL6, hL5⟩

/- ## Case d = 3, Step 4: Concyclicity of an equilateral-chord 7-gon -/

lemma circumcenter_exists (p0 p1 p2 : Pt) (hdet : det2 (p1 - p0) (p2 - p0) ≠ 0) :
    ∃ O : Pt, dist p0 O = dist p1 O ∧ dist p1 O = dist p2 O := by
  let u := p1 - p0
  let v := p2 - p0
  let Δ := det2 u v
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  have hgram : dot2 u u * dot2 v v - dot2 u v ^ 2 = Δ ^ 2 := by
    have := lagrange_r2 u v; dsimp [Δ]; linarith
  have hgram_ne : dot2 u u * dot2 v v - dot2 u v ^ 2 ≠ 0 := by rw [hgram]; exact hΔ2
  let s := (dot2 u u * dot2 v v - dot2 v v * dot2 u v) / (2 * Δ ^ 2)
  let t := (dot2 u u * dot2 v v - dot2 u u * dot2 u v) / (2 * Δ ^ 2)
  let O := p0 + s • u + t • v
  have hdot_u : 2 * dot2 (O - p0) u = dot2 u u := by
    have hsub : O - p0 = s • u + t • v := by dsimp [O]; abel
    rw [hsub]
    have hlin : dot2 (s • u + t • v) u = s * dot2 u u + t * dot2 u v := by
      simp only [dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin]
    dsimp [s, t]
    rw [← hgram]
    field_simp [hgram_ne]
    ring
  have hdot_v : 2 * dot2 (O - p0) v = dot2 v v := by
    have hsub : O - p0 = s • u + t • v := by dsimp [O]; abel
    rw [hsub]
    have hlin : dot2 (s • u + t • v) v = s * dot2 u v + t * dot2 v v := by
      simp only [dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin]
    dsimp [s, t]
    rw [← hgram]
    field_simp [hgram_ne]
    ring
  have h01 : dist p0 O ^ 2 = dist p1 O ^ 2 := by
    have : dist p1 O ^ 2 = dist p0 O ^ 2 + dot2 u u - 2 * dot2 (O - p0) u := by
      rw [dist_sq_r2, dist_sq_r2]
      simp only [u, dot2, PiLp.sub_apply]
      ring
    linarith
  have h02 : dist p0 O ^ 2 = dist p2 O ^ 2 := by
    have : dist p2 O ^ 2 = dist p0 O ^ 2 + dot2 v v - 2 * dot2 (O - p0) v := by
      rw [dist_sq_r2, dist_sq_r2]
      simp only [v, dot2, PiLp.sub_apply]
      ring
    linarith
  have e01 : dist p0 O = dist p1 O :=
    le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h01.le)
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h01.ge)
  have e02 : dist p0 O = dist p2 O :=
    le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h02.le)
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h02.ge)
  exact ⟨O, e01, e01.symm.trans e02⟩

lemma concyclic_step (A B C D O : Pt) (a b : ℝ) (ha : 0 < a)
    (hAB : dist A B = a) (hBC : dist B C = a) (hCD : dist C D = a)
    (hAC : dist A C = b) (hBD : dist B D = b)
    (hdet1 : 0 < det2 (B - A) (C - A)) (hdet2 : 0 < det2 (C - B) (D - B))
    (hBO : dist B O = dist C O) :
    dist D O = dist A O := by
  let u := C - B
  have hu : dot2 u u = a ^ 2 := by
    rw [dot2_sub_norm_sq, dist_comm, hBC]
  have hu_pos : 0 < dot2 u u := by rw [hu]; positivity
  have hdot_A : 2 * dot2 (A - B) u = 2 * a ^ 2 - b ^ 2 := by
    have h1 : dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 - 2 * dot2 (A - B) u := by
      rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]
      simp only [u, dot2, PiLp.sub_apply]
      ring
    rw [hAC, hAB, hBC] at h1
    linarith
  have hdot_D : 2 * dot2 (D - B) u = b ^ 2 := by
    have h1 : dist D C ^ 2 = dist D B ^ 2 + dist B C ^ 2 - 2 * dot2 (D - B) u := by
      rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]
      simp only [u, dot2, PiLp.sub_apply]
      ring
    rw [dist_comm D C, hCD, dist_comm D B, hBD, hBC] at h1
    linarith
  have hdetA_pos : 0 < det2 u (A - B) := by
    have : det2 u (A - B) = det2 (B - A) (C - A) := by simp only [u, det2, PiLp.sub_apply]; ring
    linarith
  have hdetA_sq : det2 u (A - B) ^ 2 = a ^ 2 * b ^ 2 - b ^ 4 / 4 := by
    have hL := lagrange_r2 u (A - B)
    have hsym : dot2 u (A - B) = dot2 (A - B) u := by simp only [dot2]; ring
    rw [hsym, hu, dot2_sub_norm_sq, hAB] at hL
    nlinarith
  have hdetD_sq : det2 u (D - B) ^ 2 = a ^ 2 * b ^ 2 - b ^ 4 / 4 := by
    have hL := lagrange_r2 u (D - B)
    have hsym : dot2 u (D - B) = dot2 (D - B) u := by simp only [dot2]; ring
    rw [hsym, hu, dot2_sub_norm_sq, dist_comm, hBD] at hL
    nlinarith
  have hdet_eq : det2 u (D - B) = det2 u (A - B) := by
    nlinarith [hdetA_pos, hdet2]
  have hdet_DA : det2 u (D - A) = 0 := by
    simp only [det2, PiLp.sub_apply] at hdet_eq ⊢
    linarith
  have hO_perp : dot2 ((B + C) - (2 : ℝ) • O) u = 0 := by
    have h1 : dist B O ^ 2 = dist C O ^ 2 := by rw [hBO]
    rw [dist_sq_r2, dist_sq_r2] at h1
    simp only [u, dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hAD_perp : dot2 ((A + D) - (2 : ℝ) • O) u = 0 := by
    have hsum : dot2 ((A + D) - (B + C)) u = 0 := by
      simp only [u, dot2, PiLp.sub_apply, PiLp.add_apply] at hdot_A hdot_D hu ⊢
      linarith
    simp only [dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsum hO_perp ⊢
    linarith
  have hDA_perp : dot2 (D - A) ((A + D) - (2 : ℝ) • O) = 0 := by
    have hmul : dot2 u u * dot2 (D - A) ((A + D) - (2 : ℝ) • O) =
        dot2 (D - A) u * dot2 ((A + D) - (2 : ℝ) • O) u +
        det2 u (D - A) * det2 u ((A + D) - (2 : ℝ) • O) := by
      simp only [dot2, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hAD_perp, hdet_DA] at hmul
    have h0 : dot2 u u * dot2 (D - A) ((A + D) - (2 : ℝ) • O) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hu_pos.ne'
  have hsq : dist D O ^ 2 = dist A O ^ 2 := by
    have : dist D O ^ 2 - dist A O ^ 2 = dot2 (D - A) ((A + D) - (2 : ℝ) • O) := by
      rw [dist_sq_r2, dist_sq_r2]
      simp only [dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  exact le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.le)
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.ge)

-- Draft of Section 3 (SevenThreeDist new lemmas) for erdos-132.R1.H1.R1.H4.R1.H1.lean

lemma det2_linear_zero {u v w : Pt} (hdet : det2 u v ≠ 0)
    (hu : dot2 w u = 0) (hv : dot2 w v = 0) : w = 0 := by
  simp only [dot2, det2] at hdet hu hv
  apply r2_ext
  · change w 0 = 0
    have h0 : det2 u v * w 0 = 0 := by
      simp only [det2]
      linear_combination v 1 * hu - u 1 * hv
    exact (mul_eq_zero.mp h0).resolve_left hdet
  · change w 1 = 0
    have h1 : det2 u v * w 1 = 0 := by
      simp only [det2]
      linear_combination u 0 * hv - v 0 * hu
    exact (mul_eq_zero.mp h1).resolve_left hdet

lemma circle_unique_of_det2_ne_zero {p0 p1 p2 O1 O2 : Pt} {R1 R2 : ℝ}
    (hdet : det2 (p1 - p0) (p2 - p0) ≠ 0)
    (h10 : dist p0 O1 = R1) (h11 : dist p1 O1 = R1) (h12 : dist p2 O1 = R1)
    (h20 : dist p0 O2 = R2) (h21 : dist p1 O2 = R2) (h22 : dist p2 O2 = R2) :
    O1 = O2 ∧ R1 = R2 := by
  have hperp : ∀ q : Pt, dist p0 O1 = dist q O1 → dist p0 O2 = dist q O2 →
      dot2 (O1 - O2) (q - p0) = 0 := by
    intro q hq1 hq2
    have e1 : dist p0 O1 ^ 2 = dist q O1 ^ 2 := by rw [hq1]
    have e2 : dist p0 O2 ^ 2 = dist q O2 ^ 2 := by rw [hq2]
    rw [dist_sq_r2, dist_sq_r2] at e1 e2
    simp only [dot2, PiLp.sub_apply]
    linarith
  have h01 := hperp p1 (h10.trans h11.symm) (h20.trans h21.symm)
  have h02 := hperp p2 (h10.trans h12.symm) (h20.trans h22.symm)
  have hO : O1 - O2 = 0 := det2_linear_zero hdet h01 h02
  have hOeq : O1 = O2 := sub_eq_zero.mp hO
  exact ⟨hOeq, by rw [← h10, hOeq, h20]⟩

lemma concyclic_step_vec {O A B C : Pt} {R a b : ℝ}
    (hR : 0 < R) (hb : 0 < b)
    (hAO : dist A O = R) (hBO : dist B O = R) (hCO : dist C O = R)
    (hAB : dist A B = a) (hBC : dist B C = a) (hAC : dist A C = b) :
    let u := 1 - a ^ 2 / (2 * R ^ 2)
    C - O = (2 * u) • (B - O) - (A - O) ∧
    dot2 (A - O) (B - O) = u * R ^ 2 ∧
    dot2 (B - O) (C - O) = u * R ^ 2 ∧
    b ^ 2 = 2 * a ^ 2 * (1 + u) := by
  intro u
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hu_def : 2 * R ^ 2 * (1 - u) = a ^ 2 := by
    dsimp [u]; field_simp [hR2.ne']; ring
  have hAA : dot2 (A - O) (A - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hAO]
  have hBB : dot2 (B - O) (B - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hBO]
  have hCC : dot2 (C - O) (C - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hCO]
  have hdotAB : dot2 (A - O) (B - O) = u * R ^ 2 := by
    have h1 : dist A B ^ 2 = dist A O ^ 2 + dist B O ^ 2 - 2 * dot2 (A - O) (B - O) := by
      rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]; simp only [dot2, PiLp.sub_apply]; ring
    rw [hAB, hAO, hBO] at h1
    linarith
  have hdotBC : dot2 (B - O) (C - O) = u * R ^ 2 := by
    have h1 : dist B C ^ 2 = dist B O ^ 2 + dist C O ^ 2 - 2 * dot2 (B - O) (C - O) := by
      rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]; simp only [dot2, PiLp.sub_apply]; ring
    rw [hBC, hBO, hCO] at h1
    linarith
  let w : Pt := (C - O) + (A - O) - (2 * u) • (B - O)
  have hw1 : dot2 w ((A - O) - (C - O)) = 0 := by
    have hsym : ∀ x y : Pt, dot2 x y = dot2 y x := fun x y => by simp only [dot2]; ring
    have hexp : dot2 w ((A - O) - (C - O)) =
        dot2 (A - O) (A - O) - dot2 (C - O) (C - O) -
        2 * u * (dot2 (B - O) (A - O) - dot2 (B - O) (C - O)) := by
      simp only [w, dot2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hAA, hCC, hsym (B - O) (A - O), hdotAB, hdotBC]
    ring
  have hw2 : dot2 w (B - O) = 0 := by
    have hexp : dot2 w (B - O) =
        dot2 (B - O) (C - O) + dot2 (A - O) (B - O) - 2 * u * dot2 (B - O) (B - O) := by
      simp only [w, dot2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hdotBC, hdotAB, hBB]
    ring
  have hdet_ne : det2 ((A - O) - (C - O)) (B - O) ≠ 0 := by
    have hL := lagrange_r2 ((A - O) - (C - O)) (B - O)
    have hdot0 : dot2 ((A - O) - (C - O)) (B - O) = 0 := by
      have hexp : dot2 ((A - O) - (C - O)) (B - O) =
          dot2 (A - O) (B - O) - dot2 (B - O) (C - O) := by
        simp only [dot2, PiLp.sub_apply]; ring
      rw [hexp, hdotAB, hdotBC]; ring
    have hnn : dot2 ((A - O) - (C - O)) ((A - O) - (C - O)) = b ^ 2 := by
      have hsub : (A - O) - (C - O) = A - C := by abel
      rw [hsub, dot2_sub_norm_sq, hAC]
    rw [hdot0, hnn, hBB] at hL
    intro h0
    rw [h0] at hL
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    nlinarith
  have hw0 : w = 0 := det2_linear_zero hdet_ne hw1 hw2
  have hC : C - O = (2 * u) • (B - O) - (A - O) := by
    apply r2_ext
    · have h0 := congrArg (fun z : Pt => z 0) hw0
      simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 ⊢
      linarith
    · have h1 := congrArg (fun z : Pt => z 1) hw0
      simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h1 ⊢
      linarith
  have hb2_eq : b ^ 2 = 2 * a ^ 2 * (1 + u) := by
    have hAC2 : b ^ 2 = dot2 ((C - O) - (A - O)) ((C - O) - (A - O)) := by
      have hsub : (C - O) - (A - O) = C - A := by abel
      rw [hsub, dot2_sub_norm_sq, dist_comm, hAC]
    rw [hC] at hAC2
    have hexp : dot2 ((2 * u) • (B - O) - (A - O) - (A - O))
        ((2 * u) • (B - O) - (A - O) - (A - O)) =
        4 * u ^ 2 * dot2 (B - O) (B - O) - 8 * u * dot2 (A - O) (B - O) +
        4 * dot2 (A - O) (A - O) := by
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hBB, hdotAB, hAA] at hAC2
    nlinarith [hu_def]
  exact ⟨hC, hdotAB, hdotBC, hb2_eq⟩

lemma chebyshev_chord3 {v0 v1 v2 v3 : Pt} {R a u : ℝ}
    (h00 : dot2 v0 v0 = R ^ 2) (h11 : dot2 v1 v1 = R ^ 2)
    (h01 : dot2 v0 v1 = u * R ^ 2) (ha : 2 * R ^ 2 * (1 - u) = a ^ 2)
    (hv2 : v2 = (2 * u) • v1 - v0) (hv3 : v3 = (2 * u) • v2 - v1) :
    dot2 (v3 - v0) (v3 - v0) = a ^ 2 * (2 * u + 1) ^ 2 := by
  rw [hv3, hv2]
  have hexp : dot2 ((2 * u) • ((2 * u) • v1 - v0) - v1 - v0)
      ((2 * u) • ((2 * u) • v1 - v0) - v1 - v0) =
      (4 * u ^ 2 - 1) ^ 2 * dot2 v1 v1 -
      2 * (4 * u ^ 2 - 1) * (2 * u + 1) * dot2 v0 v1 +
      (2 * u + 1) ^ 2 * dot2 v0 v0 := by
    simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp, h00, h11, h01]
  have hfac : (4 * u ^ 2 - 1) ^ 2 * R ^ 2 - 2 * (4 * u ^ 2 - 1) * (2 * u + 1) * (u * R ^ 2) +
      (2 * u + 1) ^ 2 * R ^ 2 = (2 * R ^ 2 * (1 - u)) * (2 * u + 1) ^ 2 := by ring
  rw [hfac, ha]

lemma chebyshev_chord4 {v0 v1 v2 v3 v4 : Pt} {R a u : ℝ}
    (h00 : dot2 v0 v0 = R ^ 2) (h11 : dot2 v1 v1 = R ^ 2)
    (h01 : dot2 v0 v1 = u * R ^ 2) (ha : 2 * R ^ 2 * (1 - u) = a ^ 2)
    (hv2 : v2 = (2 * u) • v1 - v0) (hv3 : v3 = (2 * u) • v2 - v1)
    (hv4 : v4 = (2 * u) • v3 - v2) :
    dot2 (v4 - v0) (v4 - v0) = 4 * u ^ 2 * (2 * a ^ 2 * (1 + u)) := by
  rw [hv4, hv3, hv2]
  have hexp : dot2 ((2 * u) • ((2 * u) • ((2 * u) • v1 - v0) - v1) - ((2 * u) • v1 - v0) - v0)
      ((2 * u) • ((2 * u) • ((2 * u) • v1 - v0) - v1) - ((2 * u) • v1 - v0) - v0) =
      (8 * u ^ 3 - 4 * u) ^ 2 * dot2 v1 v1 -
      2 * (8 * u ^ 3 - 4 * u) * (4 * u ^ 2) * dot2 v0 v1 +
      (4 * u ^ 2) ^ 2 * dot2 v0 v0 := by
    simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp, h00, h11, h01]
  have hfac : (8 * u ^ 3 - 4 * u) ^ 2 * R ^ 2 - 2 * (8 * u ^ 3 - 4 * u) * (4 * u ^ 2) * (u * R ^ 2) +
      (4 * u ^ 2) ^ 2 * R ^ 2 = 4 * u ^ 2 * (2 * (2 * R ^ 2 * (1 - u)) * (1 + u)) := by ring
  rw [hfac, ha]

lemma chebyshev_chord5 {v0 v1 v2 v3 v4 v5 : Pt} {R a u : ℝ}
    (h00 : dot2 v0 v0 = R ^ 2) (h11 : dot2 v1 v1 = R ^ 2)
    (h01 : dot2 v0 v1 = u * R ^ 2) (ha : 2 * R ^ 2 * (1 - u) = a ^ 2)
    (hv2 : v2 = (2 * u) • v1 - v0) (hv3 : v3 = (2 * u) • v2 - v1)
    (hv4 : v4 = (2 * u) • v3 - v2) (hv5 : v5 = (2 * u) • v4 - v3) :
    dot2 (v5 - v0) (v5 - v0) = a ^ 2 * (4 * u ^ 2 + 2 * u - 1) ^ 2 := by
  rw [hv5, hv4, hv3, hv2]
  have hexp : dot2 ((2 * u) • ((2 * u) • ((2 * u) • ((2 * u) • v1 - v0) - v1) - ((2 * u) • v1 - v0)) -
        ((2 * u) • ((2 * u) • v1 - v0) - v1) - v0)
      ((2 * u) • ((2 * u) • ((2 * u) • ((2 * u) • v1 - v0) - v1) - ((2 * u) • v1 - v0)) -
        ((2 * u) • ((2 * u) • v1 - v0) - v1) - v0) =
      (16 * u ^ 4 - 12 * u ^ 2 + 1) ^ 2 * dot2 v1 v1 -
      2 * (16 * u ^ 4 - 12 * u ^ 2 + 1) * (8 * u ^ 3 - 4 * u + 1) * dot2 v0 v1 +
      (8 * u ^ 3 - 4 * u + 1) ^ 2 * dot2 v0 v0 := by
    simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexp, h00, h11, h01]
  have hfac : (16 * u ^ 4 - 12 * u ^ 2 + 1) ^ 2 * R ^ 2 -
      2 * (16 * u ^ 4 - 12 * u ^ 2 + 1) * (8 * u ^ 3 - 4 * u + 1) * (u * R ^ 2) +
      (8 * u ^ 3 - 4 * u + 1) ^ 2 * R ^ 2 = (2 * R ^ 2 * (1 - u)) * (4 * u ^ 2 + 2 * u - 1) ^ 2 := by ring
  rw [hfac, ha]


-- Draft of Section 3b: Definitions, Case 3.1 (|VD|=7), Case 3.2 (|VD|<=5)

def IsRegHeptagon (S : Finset Pt) (a b c : ℝ) : Prop :=
  ∃ (p : ZMod 7 → Pt) (O : Pt) (R : ℝ),
    Function.Injective p ∧
    Finset.univ.image p = S ∧
    0 < R ∧
    (∀ i : ZMod 7, dist (p i) O = R) ∧
    (∀ i : ZMod 7, dist (p i) (p (i + 1)) = a) ∧
    (∀ i : ZMod 7, dist (p i) (p (i + 2)) = b) ∧
    (∀ i : ZMod 7, dist (p i) (p (i + 3)) = c) ∧
    (∀ i : ZMod 7, 0 < det2 (p (i + 1) - p i) (p (i + 2) - p i))

def IsCenteredHexagon (S : Finset Pt) (a b c : ℝ) : Prop :=
  ∃ (O : Pt) (w : ZMod 6 → Pt),
    Function.Injective w ∧
    O ∉ Finset.univ.image w ∧
    S = insert O (Finset.univ.image w) ∧
    (∀ i : ZMod 6, dist O (w i) = a) ∧
    (∀ i : ZMod 6, dist (w i) (w (i + 1)) = a) ∧
    (∀ i : ZMod 6, dist (w i) (w (i + 2)) = b) ∧
    (∀ i : ZMod 6, dist (w i) (w (i + 3)) = c) ∧
    b ^ 2 = 3 * a ^ 2 ∧
    c = 2 * a ∧
    (∀ i : ZMod 6, w (i + 3) - O = -(w i - O)) ∧
    (∀ i : ZMod 6, w (i + 1) - O = (w i - O) + (w (i + 2) - O))

lemma strictly_supported_of_diam {S : Finset Pt} {c : ℝ}
    (hle : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ c)
    {x w : Pt} (hw : w ∈ S) (hxw : dist x w = c) :
    ∀ y ∈ S, y ≠ x → dot2 (y - x) (x - w) < 0 := by
  intro y hy hyx
  have hyw : dist y w ≤ c := hle y hy w hw
  have hpos : 0 < dist y x ^ 2 := sq_pos_of_pos (dist_pos.mpr hyx)
  have hexp : dist y w ^ 2 = dist x w ^ 2 + 2 * dot2 (y - x) (x - w) + dist y x ^ 2 := by
    rw [dist_sq_r2, dist_sq_r2, dist_sq_r2]
    simp only [dot2, PiLp.sub_apply]
    ring
  have hsq : dist y w ^ 2 ≤ dist x w ^ 2 := by
    rw [hxw]
    exact sq_le_sq₀ dist_nonneg (by rw [← hxw]; exact dist_nonneg) |>.mpr hyw
  linarith

lemma ccw_cyclic_det2 {m : ℕ} [NeZero m] {p0 : Fin m → Pt} {p : ZMod m → Pt}
    (hp : ∀ i : ZMod m, p i = p0 ⟨i.val, ZMod.val_lt i⟩)
    (hdet : ∀ i j k : Fin m, i < j → j < k → 0 < det2 (p0 j - p0 i) (p0 k - p0 i)) :
    ∀ (i : ZMod m) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < m →
      0 < det2 (p (i + (s1 : ZMod m)) - p i) (p (i + (s2 : ZMod m)) - p i) := by
  intro i s1 s2 h01 h12 h2m
  rw [hp, hp, hp]
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let a : Fin m := ⟨i.val, ZMod.val_lt i⟩
  let b : Fin m := ⟨(i + (s1 : ZMod m)).val, ZMod.val_lt _⟩
  let c : Fin m := ⟨(i + (s2 : ZMod m)).val, ZMod.val_lt _⟩
  have ha : a.val = i.val := rfl
  have hb : b.val = (i.val + s1) % m := by
    change (i + (s1 : ZMod m)).val = (i.val + s1) % m
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hc : c.val = (i.val + s2) % m := by
    change (i + (s2 : ZMod m)).val = (i.val + s2) % m
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hi_lt : i.val < m := ZMod.val_lt i
  have hcyc1 : ∀ x y z : Pt, det2 (y - x) (z - x) = det2 (z - y) (x - y) := fun x y z => by
    simp only [det2, PiLp.sub_apply]; ring
  have hcyc2 : ∀ x y z : Pt, det2 (y - x) (z - x) = det2 (x - z) (y - z) := fun x y z => by
    simp only [det2, PiLp.sub_apply]; ring
  change 0 < det2 (p0 b - p0 a) (p0 c - p0 a)
  by_cases h1 : i.val + s2 < m
  · have hb' : b.val = i.val + s1 := by rw [hb, Nat.mod_eq_of_lt (by omega)]
    have hc' : c.val = i.val + s2 := by rw [hc, Nat.mod_eq_of_lt h1]
    exact hdet a b c (show a.val < b.val by omega) (show b.val < c.val by omega)
  · by_cases h2 : i.val + s1 < m
    · have hb' : b.val = i.val + s1 := by rw [hb, Nat.mod_eq_of_lt h2]
      have hc' : c.val = i.val + s2 - m := by
        rw [hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hcyc2]
      exact hdet c a b (show c.val < a.val by omega) (show a.val < b.val by omega)
    · have hb' : b.val = i.val + s1 - m := by
        rw [hb, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hc' : c.val = i.val + s2 - m := by
        rw [hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hcyc1]
      exact hdet b c a (show b.val < c.val by omega) (show c.val < a.val by omega)

lemma case_vd_seven {S : Finset Pt} {a b c : ℝ}
    (hS7 : S.card = 7) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v = a ∨ dist u v = b ∨ dist u v = c)
    (hVD : ∀ x ∈ S, ∃ w ∈ S, dist x w = c) :
    IsRegHeptagon S a b c := by
  have hle : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ c := by
    intro u hu v hv
    by_cases huv : u = v
    · rw [huv, dist_self]; linarith
    · rcases hD u hu v hv huv with h | h | h <;> linarith
  have hsup : ∀ x ∈ S, ∃ n : Pt, ∀ y ∈ S, y ≠ x → dot2 (y - x) n < 0 := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hVD x hx
    exact ⟨x - w, strictly_supported_of_diam hle hw hxw⟩
  obtain ⟨p0, hp0_mem, hp0_inj, hp0_det⟩ := ccw_ordering_of_supported (by omega : 2 ≤ 7) S hS7 hsup
  let p : ZMod 7 → Pt := fun i => p0 ⟨i.val, ZMod.val_lt i⟩
  have hp_mem : ∀ i, p i ∈ S := fun i => hp0_mem _
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hfin := hp0_inj hij
    exact ZMod.val_injective 7 (congrArg Fin.val hfin)
  have hp_det_cyc := ccw_cyclic_det2 (p := p) (fun _ => rfl) hp0_det
  have hp_cross : ∀ (i : ZMod 7) (s1 s2 s3 : ℕ), 0 < s1 → s1 < s2 → s2 < s3 → s3 < 7 →
      dist (p i) (p (i + s1)) + dist (p (i + s2)) (p (i + s3)) <
        dist (p i) (p (i + s2)) + dist (p (i + s1)) (p (i + s3)) ∧
      dist (p (i + s1)) (p (i + s2)) + dist (p (i + s3)) (p i) <
        dist (p i) (p (i + s2)) + dist (p (i + s1)) (p (i + s3)) := by
    intro i s1 s2 s3 h01 h12 h23 h37
    have hd1 := hp_det_cyc i s2 s3 (by omega) h23 h37
    have hd2 := hp_det_cyc i s1 s2 h01 h12 (by omega)
    have hd3 := hp_det_cyc i s1 s3 h01 (by omega) h37
    have hd4 : 0 < det2 (p (i + (s2 : ZMod 7)) - p (i + (s1 : ZMod 7)))
        (p (i + (s3 : ZMod 7)) - p (i + (s1 : ZMod 7))) := by
      have h := hp_det_cyc (i + (s1 : ZMod 7)) (s2 - s1) (s3 - s1) (by omega) (by omega) (by omega)
      have he1 : (i + (s1 : ZMod 7)) + ((s2 - s1 : ℕ) : ZMod 7) = i + (s2 : ZMod 7) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt h12)]
      have he2 : (i + (s1 : ZMod 7)) + ((s3 - s1 : ℕ) : ZMod 7) = i + (s3 : ZMod 7) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt (h12.trans h23))]
      rwa [he1, he2] at h
    exact crossing_diag_gt (p i) (p (i + s1)) (p (i + s2)) (p (i + s3)) hd1 hd2 hd3 hd4
  obtain ⟨hstep1, hstep2⟩ := convex_seven_unique (fun i j => dist (p i) (p j)) a b c hab hbc
    (fun i j => dist_comm _ _)
    (fun i j hij => hD (p i) (hp_mem _) (p j) (hp_mem _) (hp_inj.ne hij))
    hp_cross
  have hdet012 : 0 < det2 (p 1 - p 0) (p 2 - p 0) := by
    have h := hp_det_cyc 0 1 2 (by omega) (by omega) (by omega)
    simpa only [Nat.cast_one, Nat.cast_ofNat, zero_add] using h
  obtain ⟨O, hO01, hO12⟩ := circumcenter_exists (p 0) (p 1) (p 2) hdet012.ne'
  have hstep_O : ∀ i : ZMod 7, dist (p i) O = dist (p (i + 1)) O →
      dist (p (i + 1)) O = dist (p (i + 2)) O →
      dist (p (i + 3)) O = dist (p i) O := by
    intro i _ h12O
    have hdetA : 0 < det2 (p (i + 1) - p i) (p (i + 2) - p i) := by
      have h := hp_det_cyc i 1 2 (by omega) (by omega) (by omega)
      simpa only [Nat.cast_one, Nat.cast_ofNat] using h
    have hdetB : 0 < det2 (p (i + 2) - p (i + 1)) (p (i + 3) - p (i + 1)) := by
      have h := hp_det_cyc (i + 1) 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at h
      have e1 : (i + 1 : ZMod 7) + 1 = i + 2 := by ring
      have e2 : (i + 1 : ZMod 7) + 2 = i + 3 := by ring
      rwa [e1, e2] at h
    exact concyclic_step (p i) (p (i + 1)) (p (i + 2)) (p (i + 3)) O a b ha
      (hstep1 i)
      (by rw [show i + 2 = (i + 1) + 1 by ring]; exact hstep1 (i + 1))
      (by rw [show i + 3 = (i + 2) + 1 by ring]; exact hstep1 (i + 2))
      (hstep2 i)
      (by rw [show i + 3 = (i + 1) + 2 by ring]; exact hstep2 (i + 1))
      hdetA hdetB h12O
  let R := dist (p 0) O
  have hR0 : dist (p 0) O = R := rfl
  have hR1 : dist (p 1) O = R := hO01.symm
  have hR2 : dist (p 2) O = R := hO12.symm.trans hR1
  have hR3 : dist (p 3) O = R := by
    have := hstep_O 0
    rw [show (0 : ZMod 7) + 1 = 1 by decide, show (0 : ZMod 7) + 2 = 2 by decide,
      show (0 : ZMod 7) + 3 = 3 by decide] at this
    exact (this (hR0.trans hR1.symm) (hR1.trans hR2.symm)).trans hR0
  have hR4 : dist (p 4) O = R := by
    have := hstep_O 1
    rw [show (1 : ZMod 7) + 1 = 2 by decide, show (1 : ZMod 7) + 2 = 3 by decide,
      show (1 : ZMod 7) + 3 = 4 by decide] at this
    exact (this (hR1.trans hR2.symm) (hR2.trans hR3.symm)).trans hR1
  have hR5 : dist (p 5) O = R := by
    have := hstep_O 2
    rw [show (2 : ZMod 7) + 1 = 3 by decide, show (2 : ZMod 7) + 2 = 4 by decide,
      show (2 : ZMod 7) + 3 = 5 by decide] at this
    exact (this (hR2.trans hR3.symm) (hR3.trans hR4.symm)).trans hR2
  have hR6 : dist (p 6) O = R := by
    have := hstep_O 3
    rw [show (3 : ZMod 7) + 1 = 4 by decide, show (3 : ZMod 7) + 2 = 5 by decide,
      show (3 : ZMod 7) + 3 = 6 by decide] at this
    exact (this (hR3.trans hR4.symm) (hR4.trans hR5.symm)).trans hR3
  have hR_all : ∀ i : ZMod 7, dist (p i) O = R := by
    intro i; fin_cases i <;> assumption
  have hR_pos : 0 < R := by
    by_contra hleR
    have hR0' : R = 0 := le_antisymm (not_lt.mp hleR) dist_nonneg
    have h0O : p 0 = O := dist_eq_zero.mp (hR0.trans hR0')
    have h1O : p 1 = O := dist_eq_zero.mp (hR1.trans hR0')
    have hs := hstep1 0
    rw [zero_add, h0O, h1O, dist_self] at hs; linarith
  have himg : Finset.univ.image p = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp_mem _
    · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, ZMod.card, hS7]
  -- By chebyshev_chord3, every step-3 chord has the same length, and since p 0 has a c-neighbor, it must be c!
  let u := 1 - a ^ 2 / (2 * R ^ 2)
  have hu_def : 2 * R ^ 2 * (1 - u) = a ^ 2 := by
    dsimp [u]; have hR2' : 0 < R ^ 2 := sq_pos_of_pos hR_pos; field_simp [hR2'.ne']; ring
  have hstep3_sq : ∀ i : ZMod 7, dist (p i) (p (i + 3)) ^ 2 = a ^ 2 * (2 * u + 1) ^ 2 := by
    intro i
    have hs1_1 : dist (p (i + 1)) (p (i + 2)) = a := by
      have := hstep1 (i + 1); rwa [show (i + 1 : ZMod 7) + 1 = i + 2 by ring] at this
    have hs1_2 : dist (p (i + 2)) (p (i + 3)) = a := by
      have := hstep1 (i + 2); rwa [show (i + 2 : ZMod 7) + 1 = i + 3 by ring] at this
    have hs2_1 : dist (p (i + 1)) (p (i + 3)) = b := by
      have := hstep2 (i + 1); rwa [show (i + 1 : ZMod 7) + 2 = i + 3 by ring] at this
    obtain ⟨hv2, hdot01, _, _⟩ := concyclic_step_vec (a := a) (b := b) hR_pos (ha.trans hab)
      (hR_all i) (hR_all (i + 1)) (hR_all (i + 2)) (hstep1 i) hs1_1 (hstep2 i)
    obtain ⟨hv3, _, _, _⟩ := concyclic_step_vec (a := a) (b := b) hR_pos (ha.trans hab)
      (hR_all (i + 1)) (hR_all (i + 2)) (hR_all (i + 3)) hs1_1 hs1_2 hs2_1
    have h00 : dot2 (p i - O) (p i - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR_all i]
    have h11 : dot2 (p (i + 1) - O) (p (i + 1) - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR_all (i + 1)]
    have hch := chebyshev_chord3 h00 h11 hdot01 hu_def hv2 hv3
    have hsub : (p (i + 3) - O) - (p i - O) = p (i + 3) - p i := by abel
    rw [hsub, dot2_sub_norm_sq, dist_comm] at hch
    exact hch
  have hstep3 : ∀ i : ZMod 7, dist (p i) (p (i + 3)) = c := by
    obtain ⟨w, hwS, h0wc⟩ := hVD (p 0) (hp_mem 0)
    rw [← himg] at hwS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwS
    have h7 : ∀ t : ZMod 7, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by decide
    have hj34 : dist (p 0) (p 3) = c ∨ dist (p 4) (p 0) = c := by
      rcases h7 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dist_self] at h0wc; linarith
      · have := hstep1 0; rw [zero_add] at this; linarith
      · have := hstep2 0; rw [zero_add] at this; linarith
      · exact Or.inl h0wc
      · exact Or.inr (by rwa [dist_comm])
      · have := hstep2 5; rw [show (5 : ZMod 7) + 2 = 0 by decide] at this; rw [dist_comm] at h0wc; linarith
      · have := hstep1 6; rw [show (6 : ZMod 7) + 1 = 0 by decide] at this; rw [dist_comm] at h0wc; linarith
    have hc2_eq : a ^ 2 * (2 * u + 1) ^ 2 = c ^ 2 := by
      rcases hj34 with h3 | h4
      · have := hstep3_sq 0; rw [zero_add, h3] at this; exact this.symm
      · have := hstep3_sq 4; rw [show (4 : ZMod 7) + 3 = 0 by decide, h4] at this; exact this.symm
    intro i
    have hsq : dist (p i) (p (i + 3)) ^ 2 = c ^ 2 := (hstep3_sq i).trans hc2_eq
    nlinarith [dist_nonneg (x := p i) (y := p (i + 3)), ha, hab, hbc]
  have hdet_all : ∀ i : ZMod 7, 0 < det2 (p (i + 1) - p i) (p (i + 2) - p i) := fun i => by
    simpa using hp_det_cyc i 1 2 (by omega) (by omega) (by omega)
  exact ⟨p, O, R, hp_inj, himg, hR_pos, hR_all, hstep1, hstep2, hstep3, hdet_all⟩

lemma right_triangle_contradiction {S : Finset Pt} {x y u1 u2 v : Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (hxy : x ≠ y) (hxy_ab : dist x y = a ∨ dist x y = b)
    (hu1S : u1 ∈ S) (hu2S : u2 ∈ S) (hvS : v ∈ S) (hu12 : u1 ≠ u2)
    (hu1x : dist u1 x = a) (hu1y : dist u1 y = b)
    (hu2x : dist u2 x = a) (hu2y : dist u2 y = b)
    (hvx : dist v x = b) (hvy : dist v y = a) : False := by
  let m : Pt := (1 / 2 : ℝ) • (x + y)
  let e : Pt := (1 / 2 : ℝ) • (y - x)
  have he_norm : 4 * dot2 e e = dist x y ^ 2 := by
    rw [dist_sq_r2]
    simp only [e, dot2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have he_pos : 0 < dot2 e e := by
    have : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy)
    linarith
  have h_coords : ∀ w : Pt, ∀ r1 r2 : ℝ, dist w x = r1 → dist w y = r2 →
      2 * (dot2 (w - m) (w - m) + dot2 e e) = r1 ^ 2 + r2 ^ 2 ∧
      4 * dot2 (w - m) e = r1 ^ 2 - r2 ^ 2 := by
    intro w r1 r2 h1 h2
    have hd1 : dist w x ^ 2 = r1 ^ 2 := by rw [h1]
    have hd2 : dist w y ^ 2 = r2 ^ 2 := by rw [h2]
    rw [dist_sq_r2] at hd1 hd2
    simp only [m, e, dot2, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    constructor <;> linarith
  obtain ⟨hu1n, hu1d⟩ := h_coords u1 a b hu1x hu1y
  obtain ⟨hu2n, hu2d⟩ := h_coords u2 a b hu2x hu2y
  obtain ⟨hvn, hvd⟩ := h_coords v b a hvx hvy
  have hdet_sq : ∀ w : Pt,
      dot2 (w - m) (w - m) = dot2 (u1 - m) (u1 - m) →
      dot2 (w - m) e ^ 2 = dot2 (u1 - m) e ^ 2 →
      det2 e (w - m) ^ 2 = det2 e (u1 - m) ^ 2 := by
    intro w hwn hwd
    have hL1 := lagrange_r2 e (w - m)
    have hL2 := lagrange_r2 e (u1 - m)
    have hsym : ∀ z : Pt, dot2 e z = dot2 z e := fun z => by simp only [dot2]; ring
    rw [hsym, hsym] at hL1 hL2
    rw [hwn, hwd] at hL1
    linarith only [hL1, hL2]
  have hdu2_sq : det2 e (u2 - m) ^ 2 = det2 e (u1 - m) ^ 2 :=
    hdet_sq u2 (by linarith only [hu1n, hu2n])
      (by rw [show dot2 (u2 - m) e = dot2 (u1 - m) e by linarith only [hu1d, hu2d]])
  have hdv_sq : det2 e (v - m) ^ 2 = det2 e (u1 - m) ^ 2 :=
    hdet_sq v (by linarith only [hu1n, hvn]) (by
      have : dot2 (v - m) e = -dot2 (u1 - m) e := by linarith only [hu1d, hvd]
      rw [this, neg_sq])
  have hu_opp : det2 e (u2 - m) = -det2 e (u1 - m) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdu2_sq with heq | hneg
    · exfalso
      apply hu12
      have hsub : u1 - u2 = 0 := eq_zero_of_dot2_det2 (u := 0) (v := 0) he_pos
        (by simp only [dot2, PiLp.sub_apply] at hu1d hu2d ⊢; linarith only [hu1d, hu2d])
        (by simp only [det2, PiLp.sub_apply] at heq ⊢; linarith only [heq]) rfl rfl
      exact sub_eq_zero.mp hsub
    · exact hneg
  -- Pick up, um in {u1, u2} so det2 e (up - m) = det2 e (v - m) and det2 e (um - m) = -det2 e (v - m)
  have hex_us : ∃ up ∈ S, ∃ um ∈ S, up ≠ um ∧
      dist up x = a ∧ dist up y = b ∧ dist um x = a ∧ dist um y = b ∧
      det2 e (up - m) = det2 e (v - m) ∧ det2 e (um - m) = -det2 e (v - m) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdv_sq with h1 | h1
    · exact ⟨u1, hu1S, u2, hu2S, hu12, hu1x, hu1y, hu2x, hu2y, h1.symm, by linarith only [h1, hu_opp]⟩
    · exact ⟨u2, hu2S, u1, hu1S, hu12.symm, hu2x, hu2y, hu1x, hu1y, by linarith only [h1, hu_opp], by linarith only [h1]⟩
  obtain ⟨up, hupS, um, humS, hupm, hupx, hupy, humx, humy, hup_det, hum_det⟩ := hex_us
  obtain ⟨hupn, hupd⟩ := h_coords up a b hupx hupy
  obtain ⟨humn, humd⟩ := h_coords um a b humx humy
  have hum_eq : (um - m) + (v - m) = 0 :=
    eq_zero_of_dot2_det2 (u := 0) (v := 0) he_pos
      (by simp only [dot2, PiLp.add_apply, PiLp.sub_apply] at humd hvd ⊢; linarith only [humd, hvd])
      (by simp only [det2, PiLp.add_apply, PiLp.sub_apply] at hum_det ⊢; linarith only [hum_det]) rfl rfl
  have hdiag_sq : dist um v ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - dist x y ^ 2 := by
    have hsub : um - v = (2 : ℝ) • (um - m) := by
      ext i
      have hi := congrArg (fun z : Pt => z i) hum_eq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hi]
    rw [← dot2_sub_norm_sq, hsub]
    have h4 : dot2 ((2 : ℝ) • (um - m)) ((2 : ℝ) • (um - m)) = 4 * dot2 (um - m) (um - m) := by
      simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h4]
    linarith only [humn, he_norm]
  have hhoriz_sq : dist x y ^ 2 * dist up v ^ 2 = (b ^ 2 - a ^ 2) ^ 2 := by
    have hL := lagrange_r2 e (up - v)
    have hdot : 2 * dot2 e (up - v) = a ^ 2 - b ^ 2 := by
      simp only [dot2, PiLp.sub_apply] at hupd hvd ⊢; linarith only [hupd, hvd]
    have hdet : det2 e (up - v) = 0 := by
      simp only [det2, PiLp.sub_apply] at hup_det ⊢; linarith only [hup_det]
    rw [dot2_sub_norm_sq, hdet] at hL
    have hsq1 : (2 * dot2 e (up - v)) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by rw [hdot]
    nlinarith only [hL, hsq1, he_norm]
  have hpyth : dist up v ^ 2 + dist up um ^ 2 = dist um v ^ 2 := by
    have hL_p := lagrange_r2 e (up - v)
    have hL_u := lagrange_r2 e (up - um)
    have hL_m := lagrange_r2 e (um - v)
    rw [dot2_sub_norm_sq] at hL_p hL_u hL_m
    have hdot_p : 2 * dot2 e (up - v) = a ^ 2 - b ^ 2 := by
      simp only [dot2, PiLp.sub_apply] at hupd hvd ⊢; linarith only [hupd, hvd]
    have hdet_p : det2 e (up - v) = 0 := by
      simp only [det2, PiLp.sub_apply] at hup_det ⊢; linarith only [hup_det]
    have hdot_u : dot2 e (up - um) = 0 := by
      simp only [dot2, PiLp.sub_apply] at hupd humd ⊢; linarith only [hupd, humd]
    have hdet_u : det2 e (up - um) = 2 * det2 e (v - m) := by
      simp only [det2, PiLp.sub_apply] at hup_det hum_det ⊢; linarith only [hup_det, hum_det]
    have hdot_m : 2 * dot2 e (um - v) = a ^ 2 - b ^ 2 := by
      simp only [dot2, PiLp.sub_apply] at humd hvd ⊢; linarith only [humd, hvd]
    have hdet_m : det2 e (um - v) = -2 * det2 e (v - m) := by
      simp only [det2, PiLp.sub_apply] at hum_det ⊢; linarith only [hum_det]
    have hdot_pm : dot2 e (up - v) = dot2 e (um - v) := by linarith only [hdot_p, hdot_m]
    have hdet_sq_um : det2 e (up - um) ^ 2 = det2 e (um - v) ^ 2 := by
      rw [hdet_u, hdet_m]; ring
    have hmul : dot2 e e * (dist up v ^ 2 + dist up um ^ 2 - dist um v ^ 2) = 0 := by
      rw [hdot_pm, hdet_p] at hL_p
      rw [hdot_u, hdet_sq_um] at hL_u
      linarith only [hL_p, hL_u, hL_m]
    linarith only [(mul_eq_zero.mp hmul).resolve_left he_pos.ne']
  have hup_v_ne : up ≠ v := fun he => by
    have h1 := he ▸ hupx; linarith only [h1, hvx, hab]
  have hum_v_ne : um ≠ v := fun he => by
    have h1 := he ▸ humx; linarith only [h1, hvx, hab]
  have hdiag_le : dist um v ≤ c := by
    rcases hD um humS v hvS hum_v_ne with h | h | h <;> linarith only [h, hab, hbc]
  have hpos_p : 0 < dist up v ^ 2 := sq_pos_of_pos (dist_pos.mpr hup_v_ne)
  have hpos_u : 0 < dist up um ^ 2 := sq_pos_of_pos (dist_pos.mpr hupm)
  have hvp_lt_c : dist up v < c := by
    nlinarith only [hpyth, hdiag_le, hpos_p, hpos_u, dist_nonneg (x := up) (y := v), dist_nonneg (x := um) (y := v)]
  have hu2_lt_c : dist up um < c := by
    nlinarith only [hpyth, hdiag_le, hpos_p, hpos_u, dist_nonneg (x := up) (y := um), dist_nonneg (x := um) (y := v)]
  have hvp_ab : dist up v = a ∨ dist up v = b := by
    rcases hD up hupS v hvS hup_v_ne with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · linarith only [h, hvp_lt_c]
  have hu2_ab : dist up um = a ∨ dist up um = b := by
    rcases hD up hupS um humS hupm with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · linarith only [h, hu2_lt_c]
  rcases hxy_ab with hxy_eq | hxy_eq
  · rw [hxy_eq] at hdiag_sq
    rcases hvp_ab with h1 | h1 <;> rcases hu2_ab with h2 | h2
    all_goals
      rw [h1, h2] at hpyth
      nlinarith only [hdiag_sq, hpyth, ha, hab]
  · rw [hxy_eq] at hdiag_sq hhoriz_sq
    have hvp_a : dist up v = a := by
      rcases hvp_ab with h1 | h1
      · exact h1
      · rw [h1] at hhoriz_sq
        have hba : a ^ 2 < b ^ 2 := by nlinarith only [ha, hab]
        have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
        have hzero : a ^ 2 * (2 * b ^ 2 - a ^ 2) = 0 := by linarith only [hhoriz_sq]
        nlinarith only [hzero, ha2, hba]
    rw [hvp_a] at hpyth
    rcases hu2_ab with h2 | h2
    all_goals
      rw [h2] at hpyth
      nlinarith only [hdiag_sq, hpyth, ha, hab]


-- Draft of Section 3c (split cleanly for fast heartbeats): Case 3.2 (|VD|<=5)

noncomputable def perpS (x y z : Pt) : ℝ :=
  2 * det2 ((1 / 2 : ℝ) • (y - x)) (z - (1 / 2 : ℝ) • (x + y)) / dist x y

lemma perp_bisector_s {x y : Pt} (hxy : x ≠ y) :
    (∀ z : Pt, dist z x = dist z y → dot2 (z - (1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (y - x)) = 0) ∧
    (∀ z : Pt, dist z x = dist z y → perpS x y z ^ 2 + dist x y ^ 2 / 4 = dist z x ^ 2) ∧
    (∀ z1 z2 : Pt, dist z1 x = dist z1 y → dist z2 x = dist z2 y →
      dist z1 z2 = |perpS x y z1 - perpS x y z2|) := by
  let d := dist x y
  let m : Pt := (1 / 2 : ℝ) • (x + y)
  let e : Pt := (1 / 2 : ℝ) • (y - x)
  have hd_pos : 0 < d := dist_pos.mpr hxy
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  have he_norm : 4 * dot2 e e = d ^ 2 := by
    dsimp [d]; rw [dist_sq_r2]
    simp only [e, dot2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hperp : ∀ z : Pt, dist z x = dist z y → dot2 (z - m) e = 0 := by
    intro z hz
    have hsq : dist z x ^ 2 = dist z y ^ 2 := by rw [hz]
    rw [dist_sq_r2, dist_sq_r2] at hsq
    simp only [m, e, dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hs_sq : ∀ z : Pt, dist z x = dist z y → perpS x y z ^ 2 + d ^ 2 / 4 = dist z x ^ 2 := by
    intro z hz
    have hp := hperp z hz
    have hL := lagrange_r2 e (z - m)
    have hsym : dot2 e (z - m) = 0 := by simp only [dot2] at hp ⊢; linarith
    rw [hsym] at hL
    have hzm : dot2 (z - m) (z - m) + dot2 e e = dist z x ^ 2 := by
      have hx2 : dist z x ^ 2 = (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 := dist_sq_r2 z x
      have hy2 : dist z y ^ 2 = (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 := dist_sq_r2 z y
      have hxy2 : dist z x ^ 2 = dist z y ^ 2 := by rw [hz]
      simp only [m, e, dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    have hds : perpS x y z ^ 2 * d ^ 2 = 4 * det2 e (z - m) ^ 2 := by
      have hne : dist x y ≠ 0 := hd_pos.ne'
      dsimp [perpS, d, m, e]; field_simp [hne]; ring
    have hmul : (perpS x y z ^ 2 + d ^ 2 / 4 - dist z x ^ 2) * d ^ 2 = 0 := by
      nlinarith only [hL, he_norm, hzm, hds]
    linarith [(mul_eq_zero.mp hmul).resolve_right hd2.ne']
  have hs_abs : ∀ z1 z2 : Pt, dist z1 x = dist z1 y → dist z2 x = dist z2 y →
      dist z1 z2 = |perpS x y z1 - perpS x y z2| := by
    intro z1 z2 h1 h2
    have hp1 := hperp z1 h1
    have hp2 := hperp z2 h2
    have hdot0 : dot2 e (z1 - z2) = 0 := by
      simp only [dot2, PiLp.sub_apply] at hp1 hp2 ⊢; linarith
    have hL := lagrange_r2 e (z1 - z2)
    rw [hdot0, dot2_sub_norm_sq] at hL
    have hdet : det2 e (z1 - z2) = det2 e (z1 - m) - det2 e (z2 - m) := by
      simp only [det2, PiLp.sub_apply]; ring
    have hdiff : (perpS x y z1 - perpS x y z2) * d = 2 * det2 e (z1 - z2) := by
      have hne : dist x y ≠ 0 := hd_pos.ne'
      rw [hdet]; dsimp [perpS, d, m, e]; field_simp [hne]
    have hsq : (perpS x y z1 - perpS x y z2) ^ 2 * d ^ 2 = 4 * det2 e (z1 - z2) ^ 2 := by
      linear_combination ((perpS x y z1 - perpS x y z2) * d + 2 * det2 e (z1 - z2)) * hdiff
    have hmul : ((perpS x y z1 - perpS x y z2) ^ 2 - dist z1 z2 ^ 2) * d ^ 2 = 0 := by
      nlinarith only [hL, he_norm, hsq]
    have hdist_sq : dist z1 z2 ^ 2 = |perpS x y z1 - perpS x y z2| ^ 2 := by
      rw [sq_abs]; linarith [(mul_eq_zero.mp hmul).resolve_right hd2.ne']
    nlinarith only [hdist_sq, dist_nonneg (x := z1) (y := z2), abs_nonneg (perpS x y z1 - perpS x y z2)]
  exact ⟨hperp, hs_sq, hs_abs⟩

lemma seq_not_bb2 {S : Finset Pt} {x y za zb1 zb2 : Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (hxy : x ≠ y) (hd_ab : dist x y = a ∨ dist x y = b)
    (hzaS : za ∈ S) (hzb1S : zb1 ∈ S) (hzb2S : zb2 ∈ S) (hzbne : zb1 ≠ zb2)
    (hzax : dist za x = a) (hzay : dist za y = a)
    (hzb1x : dist zb1 x = b) (hzb1y : dist zb1 y = b)
    (hzb2x : dist zb2 x = b) (hzb2y : dist zb2 y = b) : False := by
  let d := dist x y
  obtain ⟨_, hs_sq, hs_abs⟩ := perp_bisector_s hxy
  have hsb1 : perpS x y zb1 ^ 2 + d ^ 2 / 4 = b ^ 2 := by
    have h := hs_sq zb1 (hzb1x.trans hzb1y.symm); rw [hzb1x] at h; exact h
  have hsb2 : perpS x y zb2 ^ 2 + d ^ 2 / 4 = b ^ 2 := by
    have h := hs_sq zb2 (hzb2x.trans hzb2y.symm); rw [hzb2x] at h; exact h
  have hsa : perpS x y za ^ 2 + d ^ 2 / 4 = a ^ 2 := by
    have h := hs_sq za (hzax.trans hzay.symm); rw [hzax] at h; exact h
  have hsb_opp : perpS x y zb2 = -perpS x y zb1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hsb1, hsb2] : perpS x y zb2 ^ 2 = perpS x y zb1 ^ 2) with h | h
    · exfalso
      have h0 := hs_abs zb1 zb2 (hzb1x.trans hzb1y.symm) (hzb2x.trans hzb2y.symm)
      rw [h, sub_self, abs_zero] at h0
      exact hzbne (dist_eq_zero.mp h0)
    · exact h
  let hb := |perpS x y zb1|
  let ha' := |perpS x y za|
  have hhb_sq : hb ^ 2 = b ^ 2 - d ^ 2 / 4 := by dsimp [hb]; rw [sq_abs]; linarith only [hsb1]
  have hha_sq : ha' ^ 2 = a ^ 2 - d ^ 2 / 4 := by dsimp [ha']; rw [sq_abs]; linarith only [hsa]
  have hha_nn : 0 ≤ ha' := abs_nonneg _
  have hhb_gt : ha' < hb := by
    have hsq : ha' ^ 2 < hb ^ 2 := by nlinarith only [ha, hab, hhb_sq, hha_sq]
    nlinarith only [hsq, hha_nn, abs_nonneg (perpS x y zb1)]
  have hpair : (dist za zb1 = hb - ha' ∧ dist za zb2 = hb + ha') ∨
      (dist za zb2 = hb - ha' ∧ dist za zb1 = hb + ha') := by
    have d1 := hs_abs za zb1 (hzax.trans hzay.symm) (hzb1x.trans hzb1y.symm)
    have d2 := hs_abs za zb2 (hzax.trans hzay.symm) (hzb2x.trans hzb2y.symm)
    rw [hsb_opp] at d2
    rcases le_or_gt 0 (perpS x y za) with h1 | h1 <;> rcases le_or_gt 0 (perpS x y zb1) with h2 | h2
    · left
      have eha : ha' = perpS x y za := abs_of_nonneg h1
      have ehb : hb = perpS x y zb1 := abs_of_nonneg h2
      rw [d1, d2, eha, ehb]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring, by rw [abs_of_nonneg (by linarith)]; ring⟩
    · right
      have eha : ha' = perpS x y za := abs_of_nonneg h1
      have ehb : hb = -perpS x y zb1 := abs_of_neg h2
      rw [d1, d2, eha, ehb]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring, by rw [abs_of_nonneg (by linarith)]; ring⟩
    · right
      have eha : ha' = -perpS x y za := abs_of_neg h1
      have ehb : hb = perpS x y zb1 := abs_of_nonneg h2
      rw [d1, d2, eha, ehb]
      exact ⟨by rw [abs_of_nonneg (by linarith)]; ring, by rw [abs_of_nonpos (by linarith)]; ring⟩
    · left
      have eha : ha' = -perpS x y za := abs_of_neg h1
      have ehb : hb = -perpS x y zb1 := abs_of_neg h2
      rw [d1, d2, eha, ehb]
      exact ⟨by rw [abs_of_nonneg (by linarith)]; ring, by rw [abs_of_nonpos (by linarith)]; ring⟩
  have hd12 : dist zb1 zb2 = 2 * hb := by
    rw [hs_abs zb1 zb2 (hzb1x.trans hzb1y.symm) (hzb2x.trans hzb2y.symm), hsb_opp]
    rw [show perpS x y zb1 - -perpS x y zb1 = 2 * perpS x y zb1 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hne_a1 : za ≠ zb1 := fun h => by rw [h] at hzax; linarith
  have hne_a2 : za ≠ zb2 := fun h => by rw [h] at hzax; linarith
  have hm1 : hb - ha' = a ∨ hb - ha' = b ∨ hb - ha' = c := by
    rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
    · rw [← h]; exact hD za hzaS zb1 hzb1S hne_a1
    · rw [← h]; exact hD za hzaS zb2 hzb2S hne_a2
  have hm2 : hb + ha' = a ∨ hb + ha' = b ∨ hb + ha' = c := by
    rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h]; exact hD za hzaS zb2 hzb2S hne_a2
    · rw [← h]; exact hD za hzaS zb1 hzb1S hne_a1
  have hm3 : 2 * hb = a ∨ 2 * hb = b ∨ 2 * hb = c := by
    rw [← hd12]; exact hD zb1 hzb1S zb2 hzb2S hzbne
  change d = a ∨ d = b at hd_ab
  rcases eq_or_lt_of_le hha_nn with h0 | hpos
  · have hd2a : d ^ 2 = 4 * a ^ 2 := by rw [← h0] at hha_sq; linarith only [hha_sq]
    have hb2a : b = 2 * a := by
      rcases hd_ab with h | h
      · rw [h] at hd2a; nlinarith only [ha, hd2a]
      · rw [h] at hd2a; nlinarith only [ha, hab, hd2a]
    have hhb3 : hb ^ 2 = 3 * a ^ 2 := by
      rw [hb2a, hd2a] at hhb_sq; linarith only [hhb_sq]
    rw [← h0, sub_zero] at hm1
    rcases hm1 with h | h | h
    · rw [h] at hhb3; nlinarith only [ha, hhb3]
    · rw [h] at hhb3; nlinarith only [ha, hb2a, hhb3]
    · rw [h] at hhb3; nlinarith only [ha, hab, hbc, hb2a, hhb3]
  · have h1_eq : hb - ha' = a := by
      rcases hm1 with h | h | h
      · exact h
      · rcases hm2 with h2 | h2 | h2 <;> rcases hm3 with h3 | h3 | h3 <;> linarith only [h, h2, h3, hpos, hhb_gt, hab, hbc]
      · rcases hm2 with h2 | h2 | h2 <;> linarith only [h, h2, hpos, hab, hbc]
    have h2_eq : hb + ha' = b := by
      rcases hm2 with h | h | h
      · linarith only [h, h1_eq, hpos]
      · exact h
      · rcases hm3 with h3 | h3 | h3 <;> linarith only [h, h3, hpos, hhb_gt, hab, hbc]
    have hdiff_sq : b ^ 2 - a ^ 2 = a * b := by
      have h1 : hb ^ 2 - ha' ^ 2 = (hb - ha') * (hb + ha') := by ring
      rw [h1_eq, h2_eq] at h1
      linarith only [h1, hhb_sq, hha_sq]
    have hha_val : 2 * ha' = b - a := by linarith only [h1_eq, h2_eq]
    have hd_val : d ^ 2 = a ^ 2 + b ^ 2 := by
      have h1 : 4 * ha' ^ 2 = (b - a) ^ 2 := by linear_combination (2 * ha' + (b - a)) * hha_val
      linarith only [h1, hha_sq, hdiff_sq]
    rcases hd_ab with h | h <;> rw [h] at hd_val <;> nlinarith only [ha, hab, hd_val]

lemma seq_aa2_bb1_contradiction {S : Finset Pt} {x y za1 za2 zb u : Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (hxy : x ≠ y) (hd_ab : dist x y = a ∨ dist x y = b)
    (hza1S : za1 ∈ S) (hza2S : za2 ∈ S) (hzbS : zb ∈ S) (huS : u ∈ S) (hzane : za1 ≠ za2)
    (hza1x : dist za1 x = a) (hza1y : dist za1 y = a)
    (hza2x : dist za2 x = a) (hza2y : dist za2 y = a)
    (hzbx : dist zb x = b) (hzby : dist zb y = b)
    (hu_ab : (dist u x = a ∧ dist u y = b) ∨ (dist u x = b ∧ dist u y = a)) : False := by
  let d := dist x y
  have hd_pos : 0 < d := dist_pos.mpr hxy
  let m : Pt := (1 / 2 : ℝ) • (x + y)
  let e : Pt := (1 / 2 : ℝ) • (y - x)
  obtain ⟨hperp, hs_sq, hs_abs⟩ := perp_bisector_s hxy
  have he_pos : 0 < dot2 e e := by
    have he_norm : 4 * dot2 e e = d ^ 2 := by
      dsimp [d]; rw [dist_sq_r2]
      simp only [e, dot2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    linarith only [he_norm, this]
  have hsa1 : perpS x y za1 ^ 2 + d ^ 2 / 4 = a ^ 2 := by
    have h := hs_sq za1 (hza1x.trans hza1y.symm); rw [hza1x] at h; exact h
  have hsa2 : perpS x y za2 ^ 2 + d ^ 2 / 4 = a ^ 2 := by
    have h := hs_sq za2 (hza2x.trans hza2y.symm); rw [hza2x] at h; exact h
  have hsb : perpS x y zb ^ 2 + d ^ 2 / 4 = b ^ 2 := by
    have h := hs_sq zb (hzbx.trans hzby.symm); rw [hzbx] at h; exact h
  have hsa_opp : perpS x y za2 = -perpS x y za1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hsa1, hsa2] : perpS x y za2 ^ 2 = perpS x y za1 ^ 2) with h | h
    · exfalso
      have h0 := hs_abs za1 za2 (hza1x.trans hza1y.symm) (hza2x.trans hza2y.symm)
      rw [h, sub_self, abs_zero] at h0
      exact hzane (dist_eq_zero.mp h0)
    · exact h
  let ha' := |perpS x y za1|
  let hb := |perpS x y zb|
  have hha_sq : ha' ^ 2 = a ^ 2 - d ^ 2 / 4 := by dsimp [ha']; rw [sq_abs]; linarith only [hsa1]
  have hhb_sq : hb ^ 2 = b ^ 2 - d ^ 2 / 4 := by dsimp [hb]; rw [sq_abs]; linarith only [hsb]
  have hha_pos : 0 < ha' := by
    by_contra hle
    have h0 : perpS x y za1 = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hle) (abs_nonneg _))
    have h0' := hs_abs za1 za2 (hza1x.trans hza1y.symm) (hza2x.trans hza2y.symm)
    rw [hsa_opp, h0] at h0'; simp at h0'
    exact hzane h0'
  have hhb_gt : ha' < hb := by
    have hsq : ha' ^ 2 < hb ^ 2 := by nlinarith only [ha, hab, hha_sq, hhb_sq]
    nlinarith only [hsq, hha_pos, abs_nonneg (perpS x y zb)]
  have hpair : (dist zb za1 = hb - ha' ∧ dist zb za2 = hb + ha') ∨
      (dist zb za2 = hb - ha' ∧ dist zb za1 = hb + ha') := by
    have d1 := hs_abs zb za1 (hzbx.trans hzby.symm) (hza1x.trans hza1y.symm)
    have d2 := hs_abs zb za2 (hzbx.trans hzby.symm) (hza2x.trans hza2y.symm)
    rw [hsa_opp] at d2
    rcases le_or_gt 0 (perpS x y zb) with h1 | h1 <;> rcases le_or_gt 0 (perpS x y za1) with h2 | h2
    · left
      have ehb : hb = perpS x y zb := abs_of_nonneg h1
      have eha : ha' = perpS x y za1 := abs_of_nonneg h2
      rw [d1, d2, ehb, eha]
      exact ⟨by rw [abs_of_nonneg (by linarith)], by rw [abs_of_nonneg (by linarith)]; ring⟩
    · right
      have ehb : hb = perpS x y zb := abs_of_nonneg h1
      have eha : ha' = -perpS x y za1 := abs_of_neg h2
      rw [d1, d2, ehb, eha]
      exact ⟨by rw [abs_of_nonneg (by linarith)], by rw [abs_of_nonneg (by linarith)]; ring⟩
    · right
      have ehb : hb = -perpS x y zb := abs_of_neg h1
      have eha : ha' = perpS x y za1 := abs_of_nonneg h2
      rw [d1, d2, ehb, eha]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring, by rw [abs_of_nonpos (by linarith)]; ring⟩
    · left
      have ehb : hb = -perpS x y zb := abs_of_neg h1
      have eha : ha' = -perpS x y za1 := abs_of_neg h2
      rw [d1, d2, ehb, eha]
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring, by rw [abs_of_nonpos (by linarith)]; ring⟩
  have hd12 : dist za1 za2 = 2 * ha' := by
    rw [hs_abs za1 za2 (hza1x.trans hza1y.symm) (hza2x.trans hza2y.symm), hsa_opp]
    rw [show perpS x y za1 - -perpS x y za1 = 2 * perpS x y za1 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hne_b1 : zb ≠ za1 := fun h => by rw [h] at hzbx; linarith
  have hne_b2 : zb ≠ za2 := fun h => by rw [h] at hzbx; linarith
  have hm1 : 2 * ha' = a ∨ 2 * ha' = b ∨ 2 * ha' = c := by
    rw [← hd12]; exact hD za1 hza1S za2 hza2S hzane
  have hm2 : hb - ha' = a ∨ hb - ha' = b ∨ hb - ha' = c := by
    rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
    · rw [← h]; exact hD zb hzbS za1 hza1S hne_b1
    · rw [← h]; exact hD zb hzbS za2 hza2S hne_b2
  have hm3 : hb + ha' = a ∨ hb + ha' = b ∨ hb + ha' = c := by
    rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h]; exact hD zb hzbS za2 hza2S hne_b2
    · rw [← h]; exact hD zb hzbS za1 hza1S hne_b1
  change d = a ∨ d = b at hd_ab
  by_cases heq_h : 2 * ha' = hb - ha'
  · have hhb3 : hb = 3 * ha' := by linarith only [heq_h]
    have hb2_diff : b ^ 2 - a ^ 2 = 8 * ha' ^ 2 := by
      have : hb ^ 2 - ha' ^ 2 = 8 * ha' ^ 2 := by rw [hhb3]; ring
      linarith only [this, hhb_sq, hha_sq]
    rcases hd_ab with hda | hdb
    · have hha3 : 4 * ha' ^ 2 = 3 * a ^ 2 := by rw [hda] at hha_sq; linarith only [hha_sq]
      have hb7 : b ^ 2 = 7 * a ^ 2 := by linarith only [hb2_diff, hha3]
      have h2ha_c : 2 * ha' = c := by
        rcases hm1 with h | h | h
        · have : (2 * ha') ^ 2 = a ^ 2 := by rw [h]
          nlinarith only [ha, hha3, this]
        · have : (2 * ha') ^ 2 = b ^ 2 := by rw [h]
          nlinarith only [ha, hha3, hb7, this]
        · exact h
      have h4ha : hb + ha' = 2 * c := by linarith only [hhb3, h2ha_c]
      rcases hm3 with h | h | h <;> linarith only [h, h4ha, ha, hab, hbc]
    · have hha_eq : 4 * ha' ^ 2 = a ^ 2 := by rw [hdb] at hha_sq; linarith only [hha_sq, hb2_diff]
      have hb3 : b ^ 2 = 3 * a ^ 2 := by linarith only [hb2_diff, hha_eq]
      have h2ha : 2 * ha' = a := by nlinarith only [ha, hha_pos, hha_eq]
      have hc2a : c = 2 * a := by
        have hsum : hb + ha' = 2 * a := by linarith only [hhb3, h2ha]
        rcases hm3 with h | h | h
        · linarith only [h, hsum, ha]
        · have : b ^ 2 = 4 * a ^ 2 := by rw [← h, hsum]; ring
          nlinarith only [ha, hb3, this]
        · linarith only [h, hsum]
      have hux_sq_add : dist u x ^ 2 + dist u y ^ 2 = a ^ 2 + b ^ 2 := by
        rcases hu_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; ring
      have hpara_xy : dist u x ^ 2 + dist u y ^ 2 = 2 * dist u m ^ 2 + d ^ 2 / 2 := by
        dsimp [d]
        rw [dist_sq_r2, dist_sq_r2, dist_sq_r2, dist_sq_r2]
        simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      have hmid_za : (za1 - m) + (za2 - m) = 0 := by
        apply eq_zero_of_dot2_det2 (u := 0) (v := 0) he_pos
        · have hp1 := hperp za1 (hza1x.trans hza1y.symm)
          have hp2 := hperp za2 (hza2x.trans hza2y.symm)
          simp only [dot2, PiLp.add_apply, PiLp.sub_apply] at hp1 hp2 ⊢; linarith only [hp1, hp2]
        · have hdet_add : det2 e ((za1 - m) + (za2 - m)) = det2 e (za1 - m) + det2 e (za2 - m) := by
            simp only [det2, PiLp.add_apply]; ring
          rw [hdet_add]
          have hs0 : perpS x y za1 + perpS x y za2 = 0 := by linarith only [hsa_opp]
          dsimp [perpS] at hs0
          have h2 : (2 * det2 e (za1 - m) + 2 * det2 e (za2 - m)) / d = 0 := by rw [add_div]; exact hs0
          have h3 : 2 * det2 e (za1 - m) + 2 * det2 e (za2 - m) = 0 :=
            (div_eq_zero_iff.mp h2).resolve_right hd_pos.ne'
          linarith only [h3]
        · rfl
        · rfl
      have hza2_0 : za2 0 = 2 * m 0 - za1 0 := by
        have := congrArg (fun z : Pt => z 0) hmid_za
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at this; linarith
      have hza2_1 : za2 1 = 2 * m 1 - za1 1 := by
        have := congrArg (fun z : Pt => z 1) hmid_za
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at this; linarith
      have hpara_za : dist u za1 ^ 2 + dist u za2 ^ 2 = 2 * dist u m ^ 2 + dist za1 za2 ^ 2 / 2 := by
        rw [dist_sq_r2, dist_sq_r2, dist_sq_r2, dist_sq_r2, hza2_0, hza2_1]; ring
      have hsum3 : dist u za1 ^ 2 + dist u za2 ^ 2 = 3 * a ^ 2 := by
        rw [hdb] at hpara_xy
        rw [hd12, h2ha] at hpara_za
        linarith only [hux_sq_add, hpara_xy, hpara_za, hb3]
      have huxy_ne : dist u x ≠ dist u y := by
        rcases hu_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [h1, h2, hab]
      have hu_za1 : u ≠ za1 := fun h => huxy_ne (by rw [h, hza1x, hza1y])
      have hu_za2 : u ≠ za2 := fun h => huxy_ne (by rw [h, hza2x, hza2y])
      have hsq_u : ∀ z : Pt, (dist u z = a ∨ dist u z = b ∨ dist u z = c) →
          dist u z ^ 2 = a ^ 2 ∨ dist u z ^ 2 = 3 * a ^ 2 ∨ dist u z ^ 2 = 4 * a ^ 2 := by
        intro z hz; rcases hz with h | h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inl (by rw [h, hb3]))
        · exact Or.inr (Or.inr (by rw [h, hc2a]; ring))
      rcases hsq_u za1 (hD u huS za1 hza1S hu_za1) with h1 | h1 | h1 <;>
        rcases hsq_u za2 (hD u huS za2 hza2S hu_za2) with h2 | h2 | h2 <;>
        nlinarith only [ha, hsum3, h1, h2]
  · have hboth : (2 * ha' = a ∧ hb - ha' = b) ∨ (2 * ha' = b ∧ hb - ha' = a) := by
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
        rcases hm3 with h3 | h3 | h3
      all_goals try exact (heq_h (h1.trans h2.symm)).elim
      all_goals try (exfalso; linarith only [h1, h2, h3, hha_pos, hhb_gt, hab, hbc])
      all_goals first | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hhb_val : 2 * hb = 2 * b + a := by linarith only [h1, h2]
      have h4 : 4 * (hb ^ 2 - ha' ^ 2) = (2 * hb) ^ 2 - (2 * ha') ^ 2 := by ring
      rw [hhb_val, h1] at h4
      nlinarith only [ha, hab, hha_sq, hhb_sq, h4]
    · have hhb_val : 2 * hb = b + 2 * a := by linarith only [h1, h2]
      have h4 : 4 * (hb ^ 2 - ha' ^ 2) = (2 * hb) ^ 2 - (2 * ha') ^ 2 := by ring
      rw [hhb_val, h1] at h4
      have hsub : hb ^ 2 - ha' ^ 2 = b ^ 2 - a ^ 2 := by linarith only [hha_sq, hhb_sq]
      rw [hsub] at h4
      have hfac : (b - 2 * a) * (b + a) = 0 := by linarith only [h4]
      have hb2a : b = 2 * a := by nlinarith only [ha, hab, hfac]
      have ha'_eq : ha' = a := by linarith only [h1, hb2a]
      have hd0 : d ^ 2 = 0 := by rw [ha'_eq] at hha_sq; linarith only [hha_sq]
      nlinarith only [hd_pos, hd0]

lemma case_vd_le_five {S : Finset Pt} {a b c : ℝ}
    (hS7 : S.card = 7) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (hVD5 : (S.filter fun v => ∃ w ∈ S, dist v w = c).card ≤ 5) : False := by
  let VD := S.filter fun v => ∃ w ∈ S, dist v w = c
  have hdiff : 2 ≤ (S \ VD).card := by
    have := Finset.card_sdiff_add_card_inter S VD
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    omega
  obtain ⟨x, hxI, y, hyI, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ VD).card)
  obtain ⟨hxS, hxVD⟩ := Finset.mem_sdiff.mp hxI
  obtain ⟨hyS, hyVD⟩ := Finset.mem_sdiff.mp hyI
  have hxno : ∀ z ∈ S, dist x z ≠ c := fun z hz h =>
    hxVD (Finset.mem_filter.mpr ⟨hxS, z, hz, h⟩)
  have hyno : ∀ z ∈ S, dist y z ≠ c := fun z hz h =>
    hyVD (Finset.mem_filter.mpr ⟨hyS, z, hz, h⟩)
  have hxab : ∀ z ∈ S, z ≠ x → dist z x = a ∨ dist z x = b := by
    intro z hz hzx
    rcases hD z hz x hxS hzx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hxno z hz (by simpa [dist_comm] using h)).elim
  have hyab : ∀ z ∈ S, z ≠ y → dist z y = a ∨ dist z y = b := by
    intro z hz hzy
    rcases hD z hz y hyS hzy with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hyno z hz (by simpa [dist_comm] using h)).elim
  let R := (S.erase x).erase y
  have hRsub : R ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hR5 : R.card = 5 := by
    have h1 : (S.erase x).card = 6 := by rw [Finset.card_erase_of_mem hxS, hS7]
    have hyx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
    rw [Finset.card_erase_of_mem hyx, h1]
  let Saa := R.filter fun z => dist z x = a ∧ dist z y = a
  let Sbb := R.filter fun z => dist z x = b ∧ dist z y = b
  let Seq := R.filter fun z => dist z x = dist z y
  let Sab := R.filter fun z => dist z x = a ∧ dist z y = b
  let Sba := R.filter fun z => dist z x = b ∧ dist z y = a
  have hSeq_sub : Seq ⊆ Saa ∪ Sbb := by
    intro z hz
    obtain ⟨hzR, hzeq⟩ := Finset.mem_filter.mp hz
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1
    rcases hxab z (hRsub hzR) hzx with hxa | hxb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzR, hxa, hzeq.symm.trans hxa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzR, hxb, hzeq.symm.trans hxb⟩)
  have hcov : R ⊆ Seq ∪ (Sab ∪ Sba) := by
    intro z hz
    obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz1
    rcases hxab z hzS hzx with hxa | hxb <;> rcases hyab z hzS hzy with hya | hyb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, by rw [hxa, hya]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hxa, hyb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hxb, hya⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, by rw [hxb, hyb]⟩)
  have hxy_ab : dist x y = a ∨ dist x y = b := by simpa [dist_comm] using hxab y hyS hxy.symm
  have hSaa_le : Saa.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hRsub)).trans
      (card_dist_eq_pair_le_two S x y a a hxy)
  have hSbb_le : Sbb.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hRsub)).trans
      (card_dist_eq_pair_le_two S x y b b hxy)
  by_cases hSeq3 : 3 ≤ Seq.card
  · have hsum_seq : 3 ≤ Saa.card + Sbb.card := by
      have h1 := Finset.card_le_card hSeq_sub
      have h2 := Finset.card_union_le Saa Sbb
      omega
    by_cases hbb2 : Sbb.card = 2
    · obtain ⟨zb1, hzb1, zb2, hzb2, hzbne⟩ := Finset.one_lt_card.mp (by omega : 1 < Sbb.card)
      obtain ⟨za, hza⟩ := Finset.card_pos.mp (by omega : 0 < Saa.card)
      obtain ⟨hzb1R, hzb1x, hzb1y⟩ := Finset.mem_filter.mp hzb1
      obtain ⟨hzb2R, hzb2x, hzb2y⟩ := Finset.mem_filter.mp hzb2
      obtain ⟨hzaR, hzax, hzay⟩ := Finset.mem_filter.mp hza
      exact seq_not_bb2 ha hab hbc hD hxy hxy_ab (hRsub hzaR) (hRsub hzb1R) (hRsub hzb2R)
        hzbne hzax hzay hzb1x hzb1y hzb2x hzb2y
    · have hSaa2 : Saa.card = 2 := by omega
      have hSbb1 : Sbb.card = 1 := by omega
      have hSeq_le : Seq.card ≤ 3 := by
        have := (Finset.card_le_card hSeq_sub).trans (Finset.card_union_le Saa Sbb)
        omega
      have hdiff_pos : 0 < (R \ Seq).card := by
        have hsub_seq : Seq ⊆ R := Finset.filter_subset _ _
        have hcard_eq := Finset.card_sdiff_add_card_inter R Seq
        rw [Finset.inter_eq_right.mpr hsub_seq, hR5] at hcard_eq
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨huR, huNotSeq⟩ := Finset.mem_sdiff.mp hu
      have hux_ne : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp huR).2).1
      have huy_ne : u ≠ y := (Finset.mem_erase.mp huR).1
      have huxy_ne : dist u x ≠ dist u y := fun h => huNotSeq (Finset.mem_filter.mpr ⟨huR, h⟩)
      have hu_ab : (dist u x = a ∧ dist u y = b) ∨ (dist u x = b ∧ dist u y = a) := by
        rcases hxab u (hRsub huR) hux_ne with h1 | h1 <;> rcases hyab u (hRsub huR) huy_ne with h2 | h2
        · exact (huxy_ne (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (huxy_ne (h1.trans h2.symm)).elim
      obtain ⟨za1, hza1, za2, hza2, hzane⟩ := Finset.one_lt_card.mp (by omega : 1 < Saa.card)
      obtain ⟨zb, hzb⟩ := Finset.card_pos.mp (by omega : 0 < Sbb.card)
      obtain ⟨hza1R, hza1x, hza1y⟩ := Finset.mem_filter.mp hza1
      obtain ⟨hza2R, hza2x, hza2y⟩ := Finset.mem_filter.mp hza2
      obtain ⟨hzbR, hzbx, hzby⟩ := Finset.mem_filter.mp hzb
      exact seq_aa2_bb1_contradiction ha hab hbc hD hxy hxy_ab (hRsub hza1R) (hRsub hza2R)
        (hRsub hzbR) (hRsub huR) hzane hza1x hza1y hza2x hza2y hzbx hzby hu_ab
  · have hSab_le : Sab.card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hRsub)).trans
        (card_dist_eq_pair_le_two S x y a b hxy)
    have hSba_le : Sba.card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hRsub)).trans
        (card_dist_eq_pair_le_two S x y b a hxy)
    have hsum : 5 ≤ Seq.card + Sab.card + Sba.card := by
      have h1 := Finset.card_le_card hcov
      rw [hR5] at h1
      have h2 := Finset.card_union_le Seq (Sab ∪ Sba)
      have h3 := Finset.card_union_le Sab Sba
      omega
    by_cases hSab2 : Sab.card = 2
    · obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sab.card)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Sba.card)
      obtain ⟨hu1R, hu1x, hu1y⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hu2R, hu2x, hu2y⟩ := Finset.mem_filter.mp hu2
      obtain ⟨hvR, hvx, hvy⟩ := Finset.mem_filter.mp hv
      exact right_triangle_contradiction ha hab hbc hD hxy hxy_ab
        (hRsub hu1R) (hRsub hu2R) (hRsub hvR) hu12 hu1x hu1y hu2x hu2y hvx hvy
    · have hSba2 : Sba.card = 2 := by omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sba.card)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Sab.card)
      obtain ⟨hv1R, hv1x, hv1y⟩ := Finset.mem_filter.mp hv1
      obtain ⟨hv2R, hv2x, hv2y⟩ := Finset.mem_filter.mp hv2
      obtain ⟨huR, hux, huy⟩ := Finset.mem_filter.mp hu
      exact right_triangle_contradiction ha hab hbc hD hxy.symm (by simpa [dist_comm] using hxy_ab)
        (hRsub hv1R) (hRsub hv2R) (hRsub huR) hv12 hv1y hv1x hv2y hv2x huy hux


-- Draft of Section 3d: convex_six_vd_classify, case_vd_six, classify_seven_three_dist
-- and Section 4: Erdos132FiniteRange + OMA.solution

def boolSixFn (b0 b1 b2 b3 b4 b5 : Bool) (k : ZMod 6) : Bool :=
  if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2
  else if k = 3 then b3 else if k = 4 then b4 else b5

lemma bool_six_cases (f : ZMod 6 → Bool) (h : ∀ i : ZMod 6, !(f i && f (i + 3))) :
    (∃ i : ZMod 6, f i = false ∧ f (i + 1) = false ∧ f (i + 2) = false ∧ f (i + 3) = false) ∨
    (∃ i : ZMod 6, f i = false ∧ f (i + 1) = false ∧ f (i + 2) = false ∧
      f (i + 3) = true ∧ f (i + 4) = false ∧ f (i + 5) = true) ∨
    (∃ i : ZMod 6, f i = false ∧ f (i + 1) = false ∧ f (i + 2) = false ∧
      f (i + 3) = true ∧ f (i + 4) = true ∧ f (i + 5) = true) ∨
    (∃ i : ZMod 6, f i = false ∧ f (i + 1) = true ∧ f (i + 2) = false ∧
      f (i + 3) = true ∧ f (i + 4) = false ∧ f (i + 5) = true) := by
  have haux : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      !(b0 && b3) → !(b1 && b4) → !(b2 && b5) →
      (∃ i : ZMod 6, boolSixFn b0 b1 b2 b3 b4 b5 i = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 1) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 2) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 3) = false) ∨
      (∃ i : ZMod 6, boolSixFn b0 b1 b2 b3 b4 b5 i = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 1) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 2) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 3) = true ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 4) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 5) = true) ∨
      (∃ i : ZMod 6, boolSixFn b0 b1 b2 b3 b4 b5 i = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 1) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 2) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 3) = true ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 4) = true ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 5) = true) ∨
      (∃ i : ZMod 6, boolSixFn b0 b1 b2 b3 b4 b5 i = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 1) = true ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 2) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 3) = true ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 4) = false ∧
        boolSixFn b0 b1 b2 b3 b4 b5 (i + 5) = true) := by
    decide
  have hfg : boolSixFn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
    funext k
    have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
    rcases h6 k with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have res := haux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (h 0) (h 1) (h 2)
  rwa [hfg] at res

lemma convex_six_vd_classify (d : ZMod 6 → ZMod 6 → ℝ) (a b c : ℝ)
    (hab : a < b) (hbc : b < c)
    (hsym : ∀ i j, d i j = d j i)
    (hval : ∀ i j, i ≠ j → d i j = a ∨ d i j = b ∨ d i j = c)
    (hVD : ∀ i : ZMod 6, ∃ j : ZMod 6, j ≠ i ∧ d i j = c)
    (hcross : ∀ (i : ZMod 6) (s1 s2 s3 : ℕ), 0 < s1 → s1 < s2 → s2 < s3 → s3 < 6 →
      d i (i + s1) + d (i + s2) (i + s3) < d i (i + s2) + d (i + s1) (i + s3) ∧
      d (i + s1) (i + s2) + d (i + s3) i < d i (i + s2) + d (i + s1) (i + s3)) :
    (∀ i : ZMod 6, d i (i + 3) = c) ∧
    (∀ i : ZMod 6, d i (i + 1) = a ∨ d i (i + 1) = b) ∧
    (∀ i : ZMod 6, d i (i + 2) = b → d i (i + 1) = a ∧ d (i + 1) (i + 2) = a) ∧
    ((∃ i : ZMod 6, d i (i + 2) = b ∧ d (i + 1) (i + 3) = b ∧
        d (i + 2) (i + 4) = b ∧ d (i + 3) (i + 5) = b) ∨
     (∃ i : ZMod 6, d i (i + 2) = b ∧ d (i + 1) (i + 3) = b ∧
        d (i + 2) (i + 4) = b ∧ d (i + 3) (i + 5) = c ∧
        d (i + 4) i = b ∧ d (i + 5) (i + 1) = c) ∨
     (∃ i : ZMod 6, d i (i + 2) = b ∧ d (i + 1) (i + 3) = b ∧
        d (i + 2) (i + 4) = b ∧ d (i + 3) (i + 5) = c ∧
        d (i + 4) i = c ∧ d (i + 5) (i + 1) = c) ∨
     (∃ i : ZMod 6, d i (i + 2) = b ∧ d (i + 1) (i + 3) = c ∧
        d (i + 2) (i + 4) = b ∧ d (i + 3) (i + 5) = c ∧
        d (i + 4) i = b ∧ d (i + 5) (i + 1) = c)) := by
  have hle : ∀ i j, i ≠ j → a ≤ d i j ∧ d i j ≤ c := by
    intro i j hij
    rcases hval i j hij with h | h | h <;> constructor <;> linarith
  have hne : ∀ (i : ZMod 6) (k : ℕ), 0 < k → k < 6 → i ≠ i + (k : ZMod 6) := by
    intro i k hk0 hk6 he
    have h0 : (k : ZMod 6) = 0 := by
      have := congrArg (· - i) he
      simpa using this.symm
    have hdv : 6 ∣ k := (ZMod.natCast_eq_zero_iff k 6).mp h0
    have := Nat.le_of_dvd hk0 hdv
    omega
  have hne_add : ∀ (i : ZMod 6) (u v : ℕ), u < v → v < 6 → i + (u : ZMod 6) ≠ i + (v : ZMod 6) := by
    intro i u v huv hv6 he
    have h := hne (i + (u : ZMod 6)) (v - u) (by omega) (by omega)
    apply h
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le huv.le, ← he]
  -- 1. No step2 equals a
  have hstep2_ne_a : ∀ i : ZMod 6, d i (i + 2) ≠ a := by
    intro i ha2
    have hlt_k : ∀ k : ℕ, 2 < k → k < 6 → d (i + 2) (i + (k : ZMod 6)) < c := by
      intro k hk2 hk6
      have hcr := (hcross i 1 2 k (by omega) (by omega) hk2 hk6).1
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
      have h01 := (hle i (i + 1) (hne i 1 (by omega) (by omega))).1
      have h1k := (hle (i + 1) (i + (k : ZMod 6)) (by simpa using hne_add i 1 k (by omega) hk6)).2
      linarith
    have hlt_1 : d (i + 2) (i + 1) < c := by
      have hcr := (hcross i 1 2 3 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
      have h30 := (hle (i + 3) i (hne i 3 (by omega) (by omega)).symm).1
      have h13 := (hle (i + 1) (i + 3) (by simpa using hne_add i 1 3 (by omega) (by omega))).2
      rw [hsym (i + 2) (i + 1)]
      linarith
    obtain ⟨j, hjne, hjc⟩ := hVD (i + 2)
    have hdiff : j = i ∨ j = i + 1 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
      have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
      rcases h6 (j - i) with ht | ht | ht | ht | ht | ht
      · left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · exact (hjne (sub_eq_iff_eq_add.mp ht |>.trans (by ring))).elim
      · right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; right; right; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
    rcases hdiff with rfl | rfl | rfl | rfl | rfl
    · rw [hsym] at hjc; linarith
    · linarith
    · have := hlt_k 3 (by omega) (by omega); norm_num at this; linarith
    · have := hlt_k 4 (by omega) (by omega); norm_num at this; linarith
    · have := hlt_k 5 (by omega) (by omega); norm_num at this; linarith
  have hstep2_ge_b : ∀ i : ZMod 6, b ≤ d i (i + 2) := by
    intro i
    rcases hval i (i + 2) (hne i 2 (by omega) (by omega)) with h | h | h
    · exact (hstep2_ne_a i h).elim
    · linarith
    · linarith
  -- 2. No step3 equals a
  have hstep3_ne_a : ∀ i : ZMod 6, d i (i + 3) ≠ a := by
    intro i ha3
    have hlt_v : ∀ v : ℕ, 3 < v → v < 6 → d (i + 3) (i + (v : ZMod 6)) < c := by
      intro v hv3 hv6
      have hcr := (hcross i 1 3 v (by omega) (by omega) hv3 hv6).1
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
      have h01 := (hle i (i + 1) (hne i 1 (by omega) (by omega))).1
      have h1v := (hle (i + 1) (i + (v : ZMod 6)) (by simpa using hne_add i 1 v (by omega) hv6)).2
      linarith
    have hlt_u : ∀ u : ℕ, 0 < u → u < 3 → d (i + 3) (i + (u : ZMod 6)) < c := by
      intro u hu0 hu3
      have hcr := (hcross i u 3 4 hu0 hu3 (by omega) (by omega)).2
      simp only [Nat.cast_ofNat] at hcr
      have h40 := (hle (i + 4) i (hne i 4 (by omega) (by omega)).symm).1
      have hu4 := (hle (i + (u : ZMod 6)) (i + 4) (by simpa using hne_add i u 4 (by omega) (by omega))).2
      rw [hsym (i + 3) (i + (u : ZMod 6))]
      linarith
    obtain ⟨j, hjne, hjc⟩ := hVD (i + 3)
    have hdiff : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 4 ∨ j = i + 5 := by
      have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
      rcases h6 (j - i) with ht | ht | ht | ht | ht | ht
      · left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · exact (hjne (sub_eq_iff_eq_add.mp ht |>.trans (by ring))).elim
      · right; right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; right; right; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
    rcases hdiff with rfl | rfl | rfl | rfl | rfl
    · rw [hsym] at hjc; linarith
    · have := hlt_u 1 (by omega) (by omega); norm_num at this; linarith
    · have := hlt_u 2 (by omega) (by omega); norm_num at this; linarith
    · have := hlt_v 4 (by omega) (by omega); norm_num at this; linarith
    · have := hlt_v 5 (by omega) (by omega); norm_num at this; linarith
  have hstep3_ge_b : ∀ i : ZMod 6, b ≤ d i (i + 3) := by
    intro i
    rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h | h | h
    · exact (hstep3_ne_a i h).elim
    · linarith
    · linarith
  -- 3. No side equals c
  have hside_ne_c : ∀ i : ZMod 6, d i (i + 1) ≠ c := by
    intro i hc1
    have hcr1 := (hcross i 1 2 5 (by omega) (by omega) (by omega) (by omega)).1
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr1
    have h25_ge : b ≤ d (i + 2) (i + 5) := by
      have := hstep3_ge_b (i + 2); rwa [show (i + 2) + 3 = i + 5 by ring] at this
    have h02_le := (hle i (i + 2) (hne i 2 (by omega) (by omega))).2
    have h15_le := (hle (i + 1) (i + 5) (by simpa using hne_add i 1 5 (by omega) (by omega))).2
    have h15_eq : d (i + 1) (i + 5) = c := by
      rcases hval (i + 1) (i + 5) (by simpa using hne_add i 1 5 (by omega) (by omega)) with h | h | h
      · linarith
      · linarith
      · exact h
    have h25_le : d (i + 2) (i + 5) ≤ b := by
      rcases hval (i + 2) (i + 5) (by simpa using hne_add i 2 5 (by omega) (by omega)) with h | h | h
      · linarith
      · linarith
      · linarith
    have hcr2 := (hcross (i + 1) 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr2
    rw [show (i + 1) + 1 = i + 2 by ring, show (i + 1) + 3 = i + 4 by ring,
      show (i + 1) + 4 = i + 5 by ring] at hcr2
    have h24_ge : b ≤ d (i + 2) (i + 4) := by
      have := hstep2_ge_b (i + 2); rwa [show (i + 2) + 2 = i + 4 by ring] at this
    have h14_le := (hle (i + 1) (i + 4) (by simpa using hne_add i 1 4 (by omega) (by omega))).2
    rw [hsym (i + 5) (i + 1), h15_eq] at hcr2
    linarith
  have hside_ab : ∀ i : ZMod 6, d i (i + 1) = a ∨ d i (i + 1) = b := by
    intro i
    rcases hval i (i + 1) (hne i 1 (by omega) (by omega)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hside_ne_c i h).elim
  -- 4. All step3 equal c
  have hstep3_eq_c : ∀ i : ZMod 6, d i (i + 3) = c := by
    intro i
    by_contra hne_c
    have hb3 : d i (i + 3) = b := by
      rcases hval i (i + 3) (hne i 3 (by omega) (by omega)) with h | h | h
      · exact (hstep3_ne_a i h).elim
      · exact h
      · exact (hne_c h).elim
    have hcr1 := (hcross i 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr1
    have h13_ge : b ≤ d (i + 1) (i + 3) := by
      have := hstep2_ge_b (i + 1); rwa [show (i + 1) + 2 = i + 3 by ring] at this
    have h14_le := (hle (i + 1) (i + 4) (by simpa using hne_add i 1 4 (by omega) (by omega))).2
    have h04_lt : d i (i + 4) < c := by
      rw [hsym (i + 4) i] at hcr1; linarith
    have hcr2 := (hcross i 2 3 5 (by omega) (by omega) (by omega) (by omega)).1
    simp only [Nat.cast_ofNat] at hcr2
    have h35_ge : b ≤ d (i + 3) (i + 5) := by
      have := hstep2_ge_b (i + 3); rwa [show (i + 3) + 2 = i + 5 by ring] at this
    have h25_le := (hle (i + 2) (i + 5) (by simpa using hne_add i 2 5 (by omega) (by omega))).2
    have h02_lt : d i (i + 2) < c := by linarith
    obtain ⟨j, hjne, hjc⟩ := hVD i
    have hdiff : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
      have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
      rcases h6 (j - i) with ht | ht | ht | ht | ht | ht
      · exact (hjne (sub_eq_iff_eq_add.mp ht |>.trans (by ring))).elim
      · left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; right; left; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
      · right; right; right; right; exact sub_eq_iff_eq_add.mp ht |>.trans (by ring)
    rcases hdiff with rfl | rfl | rfl | rfl | rfl
    · exact hside_ne_c i hjc
    · linarith
    · linarith
    · linarith
    · rw [hsym] at hjc
      have := hside_ne_c (i + 5)
      rw [add_assoc, show (5 : ZMod 6) + 1 = 0 by decide, add_zero] at this
      exact this hjc
  -- 5. step2 i = b -> side i = a ∧ side (i+1) = a
  have hstep2_b_sides : ∀ i : ZMod 6, d i (i + 2) = b → d i (i + 1) = a ∧ d (i + 1) (i + 2) = a := by
    intro i hb2
    constructor
    · have hcr := (hcross (i - 1) 1 2 3 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
      rw [show (i - 1) + 1 = i by ring, show (i - 1) + 2 = i + 1 by ring,
        show (i - 1) + 3 = i + 2 by ring] at hcr
      have hstep3_m1 : d (i + 2) (i - 1) = c := by
        rw [hsym, show i + 2 = (i - 1) + 3 by ring]; exact hstep3_eq_c (i - 1)
      have hm1_le := (hle (i - 1) (i + 1) (by
        have h := hne (i - 1) 2 (by omega) (by omega)
        simp only [Nat.cast_ofNat] at h
        rwa [show (i - 1) + 2 = i + 1 by ring] at h)).2
      rcases hside_ab i with h | h
      · exact h
      · linarith
    · have hcr := (hcross i 1 2 3 (by omega) (by omega) (by omega) (by omega)).2
      simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
      have h30 : d (i + 3) i = c := by rw [hsym]; exact hstep3_eq_c i
      have h13_le := (hle (i + 1) (i + 3) (by simpa using hne_add i 1 3 (by omega) (by omega))).2
      rcases hside_ab (i + 1) with h | h
      · rwa [add_assoc, show (1 : ZMod 6) + 1 = 2 by decide] at h
      · rw [add_assoc, show (1 : ZMod 6) + 1 = 2 by decide] at h; linarith
  -- 6. No two opposite step2 are c
  have hstep2_opp : ∀ i : ZMod 6, ¬(d i (i + 2) = c ∧ d (i + 3) (i + 5) = c) := by
    rintro i ⟨h1, h2⟩
    have hcr := (hcross (i - 1) 1 3 4 (by omega) (by omega) (by omega) (by omega)).2
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
    rw [show (i - 1) + 1 = i by ring, show (i - 1) + 3 = i + 2 by ring,
      show (i - 1) + 4 = i + 3 by ring] at hcr
    have hstep3_a : d (i - 1) (i + 2) = c := by
      have := hstep3_eq_c (i - 1); rwa [show (i - 1) + 3 = i + 2 by ring] at this
    have hstep3_b : d i (i + 3) = c := hstep3_eq_c i
    have h3m1 : d (i + 3) (i - 1) = c := by
      have hm1 : i - 1 = i + 5 := by
        rw [sub_eq_add_neg, show (-1 : ZMod 6) = 5 by decide]
      rwa [hm1]
    linarith
  -- 7. Apply bool_six_cases
  have hstep2_bc : ∀ i : ZMod 6, d i (i + 2) = b ∨ d i (i + 2) = c := by
    intro i
    rcases hval i (i + 2) (hne i 2 (by omega) (by omega)) with h | h | h
    · exact (hstep2_ne_a i h).elim
    · exact Or.inl h
    · exact Or.inr h
  let f : ZMod 6 → Bool := fun i => decide (d i (i + 2) = c)
  have hf_b : ∀ i, f i = false → d i (i + 2) = b := by
    intro i hfi
    have hnc : d i (i + 2) ≠ c := by simpa [f] using hfi
    exact (hstep2_bc i).resolve_right hnc
  have hf_c : ∀ i, f i = true → d i (i + 2) = c := by
    intro i hfi; simpa [f] using hfi
  have hf_opp : ∀ i : ZMod 6, !(f i && f (i + 3)) := by
    intro i
    by_cases h1 : f i = true
    · by_cases h2 : f (i + 3) = true
      · exfalso
        have hc1 := hf_c i h1
        have hc2 := hf_c (i + 3) h2
        rw [show (i + 3) + 2 = i + 5 by ring] at hc2
        exact hstep2_opp i ⟨hc1, hc2⟩
      · simp [h1, h2]
    · simp [h1]
  refine ⟨hstep3_eq_c, hside_ab, hstep2_b_sides, ?_⟩
  rcases bool_six_cases f hf_opp with ⟨i, h0, h1, h2, h3⟩ | ⟨i, h0, h1, h2, h3, h4, h5⟩ |
      ⟨i, h0, h1, h2, h3, h4, h5⟩ | ⟨i, h0, h1, h2, h3, h4, h5⟩
  · left
    refine ⟨i, hf_b i h0, ?_, ?_, ?_⟩
    · simpa [add_assoc, show (1 : ZMod 6) + 2 = 3 by decide] using hf_b (i + 1) h1
    · simpa [add_assoc, show (2 : ZMod 6) + 2 = 4 by decide] using hf_b (i + 2) h2
    · simpa [add_assoc, show (3 : ZMod 6) + 2 = 5 by decide] using hf_b (i + 3) h3
  · right; left
    refine ⟨i, hf_b i h0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [add_assoc, show (1 : ZMod 6) + 2 = 3 by decide] using hf_b (i + 1) h1
    · simpa [add_assoc, show (2 : ZMod 6) + 2 = 4 by decide] using hf_b (i + 2) h2
    · simpa [add_assoc, show (3 : ZMod 6) + 2 = 5 by decide] using hf_c (i + 3) h3
    · simpa [add_assoc, show (4 : ZMod 6) + 2 = 0 by decide] using hf_b (i + 4) h4
    · simpa [add_assoc, show (5 : ZMod 6) + 2 = 1 by decide] using hf_c (i + 5) h5
  · right; right; left
    refine ⟨i, hf_b i h0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [add_assoc, show (1 : ZMod 6) + 2 = 3 by decide] using hf_b (i + 1) h1
    · simpa [add_assoc, show (2 : ZMod 6) + 2 = 4 by decide] using hf_b (i + 2) h2
    · simpa [add_assoc, show (3 : ZMod 6) + 2 = 5 by decide] using hf_c (i + 3) h3
    · simpa [add_assoc, show (4 : ZMod 6) + 2 = 0 by decide] using hf_c (i + 4) h4
    · simpa [add_assoc, show (5 : ZMod 6) + 2 = 1 by decide] using hf_c (i + 5) h5
  · right; right; right
    refine ⟨i, hf_b i h0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [add_assoc, show (1 : ZMod 6) + 2 = 3 by decide] using hf_c (i + 1) h1
    · simpa [add_assoc, show (2 : ZMod 6) + 2 = 4 by decide] using hf_b (i + 2) h2
    · simpa [add_assoc, show (3 : ZMod 6) + 2 = 5 by decide] using hf_c (i + 3) h3
    · simpa [add_assoc, show (4 : ZMod 6) + 2 = 0 by decide] using hf_b (i + 4) h4
    · simpa [add_assoc, show (5 : ZMod 6) + 2 = 1 by decide] using hf_c (i + 5) h5

lemma reuleaux_six_diff_ne {a2 s1 s2 s3 t1 t2 t3 : ℝ} (ha2 : 0 < a2)
    (h1 : s1 = a2 ∨ s1 = 2 * a2) (h2 : s2 = a2 ∨ s2 = 2 * a2) (h3 : s3 = a2 ∨ s3 = 2 * a2)
    (h4 : t1 = a2 ∨ t1 = 2 * a2) (h5 : t2 = a2 ∨ t2 = 2 * a2) (h6 : t3 = a2 ∨ t3 = 2 * a2) :
    ((s1 + s2 + s3) - (t1 + t2 + t3)) ^ 2 ≠ 3 * a2 ^ 2 := by
  have hk : ∀ x : ℝ, (x = a2 ∨ x = 2 * a2) → ∃ k : ℤ, (k = 1 ∨ k = 2) ∧ x = (k : ℝ) * a2 := by
    rintro x (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨2, Or.inr rfl, by norm_num⟩
  obtain ⟨k1, hk1, rfl⟩ := hk s1 h1
  obtain ⟨k2, hk2, rfl⟩ := hk s2 h2
  obtain ⟨k3, hk3, rfl⟩ := hk s3 h3
  obtain ⟨l1, hl1, rfl⟩ := hk t1 h4
  obtain ⟨l2, hl2, rfl⟩ := hk t2 h5
  obtain ⟨l3, hl3, rfl⟩ := hk t3 h6
  intro heq
  let m : ℤ := (k1 + k2 + k3) - (l1 + l2 + l3)
  have hfact : ((m : ℝ) ^ 2 - 3) * a2 ^ 2 = 0 := by
    have hm : (m : ℝ) = ((k1 : ℝ) + k2 + k3) - ((l1 : ℝ) + l2 + l3) := by dsimp [m]; push_cast; ring
    have h1' : (((k1 : ℝ) * a2 + k2 * a2 + k3 * a2) - (l1 * a2 + l2 * a2 + l3 * a2)) ^ 2 =
        (m : ℝ) ^ 2 * a2 ^ 2 := by rw [hm]; ring
    linarith
  have hm2 : (m : ℝ) ^ 2 = 3 := by
    have := (mul_eq_zero.mp hfact).resolve_right (sq_pos_of_pos ha2).ne'
    linarith
  have hm_int : m ^ 2 = 3 := by exact_mod_cast hm2
  have hm_bd : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
    dsimp [m]; rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;>
      rcases hk3 with rfl | rfl <;> rcases hl1 with rfl | rfl <;>
      rcases hl2 with rfl | rfl <;> rcases hl3 with rfl | rfl <;> omega
  rcases hm_bd with hm | hm | hm | hm | hm | hm | hm <;> rw [hm] at hm_int <;> norm_num at hm_int


-- Draft of Section 3e (split cleanly by pattern for fast heartbeats): case_vd_six + classify_seven_three_dist

lemma convex_six_det2_ne_zero {q : ZMod 6 → Pt}
    (hdet : ∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
      0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i))
    {i j k : ZMod 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det2 (q j - q i) (q k - q i) ≠ 0 := by
  let s1 := (j - i).val
  let s2 := (k - i).val
  have hs1_pos : 0 < s1 := Nat.pos_of_ne_zero fun h =>
    hij (sub_eq_zero.mp ((ZMod.val_eq_zero (j - i)).mp h)).symm
  have hs2_pos : 0 < s2 := Nat.pos_of_ne_zero fun h =>
    hik (sub_eq_zero.mp ((ZMod.val_eq_zero (k - i)).mp h)).symm
  have hs1_lt : s1 < 6 := ZMod.val_lt _
  have hs2_lt : s2 < 6 := ZMod.val_lt _
  have hs12 : s1 ≠ s2 := fun h => hjk (sub_left_inj.mp (ZMod.val_injective 6 h))
  have hj_eq : i + (s1 : ZMod 6) = j := by dsimp [s1]; rw [ZMod.natCast_zmod_val]; abel
  have hk_eq : i + (s2 : ZMod 6) = k := by dsimp [s2]; rw [ZMod.natCast_zmod_val]; abel
  rcases lt_or_gt_of_ne hs12 with hlt | hgt
  · have hpos := hdet i s1 s2 hs1_pos hlt hs2_lt
    rw [hj_eq, hk_eq] at hpos; exact hpos.ne'
  · have hpos := hdet i s2 s1 hs2_pos hgt hs1_lt
    rw [hj_eq, hk_eq] at hpos
    have hanti : det2 (q j - q i) (q k - q i) = -det2 (q k - q i) (q j - q i) := by
      simp only [det2]; ring
    linarith

lemma equilateral_reuleaux_point {O qA qB qC w : Pt} {a c : ℝ}
    (_ha : 0 < a) (hc : 0 < c) (_hac : a < c)
    (_hsum : (qA - O) + (qB - O) + (qC - O) = 0)
    (hAA : dot2 (qA - O) (qA - O) = c ^ 2 / 3)
    (hBB : dot2 (qB - O) (qB - O) = c ^ 2 / 3)
    (hCC : dot2 (qC - O) (qC - O) = c ^ 2 / 3)
    (hAB : dot2 (qA - O) (qB - O) = -c ^ 2 / 6)
    (hBC : dot2 (qB - O) (qC - O) = -c ^ 2 / 6)
    (hCA : dot2 (qC - O) (qA - O) = -c ^ 2 / 6)
    (hwA : dist w qA = a) (hwC : dist w qC = a) (hwB : dist w qB = c) :
    let t := a ^ 2 / c ^ 2 - 1
    w - O = t • (qB - O) ∧ (t - 1) ^ 2 = 3 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  let eA := qA - O
  let eB := qB - O
  let eC := qC - O
  let u := w - O
  let s := 3 * dot2 u eB / c ^ 2
  have hs1 : dot2 (u - s • eB) eB = 0 := by
    have hexp : dot2 (u - s • eB) eB = dot2 u eB - s * dot2 eB eB := by
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hBB]
    dsimp [s]; field_simp [hc2.ne']; ring
  have hs2 : dot2 (u - s • eB) (eA - eC) = 0 := by
    have hwu : dot2 u (eA - eC) = 0 := by
      have e1 : dist w qA ^ 2 = dot2 u u - 2 * dot2 u eA + dot2 eA eA := by
        have hsub : w - qA = u - eA := by dsimp [u, eA]; abel
        rw [← dot2_sub_norm_sq, hsub]
        simp only [dot2, PiLp.sub_apply]; ring
      have e2 : dist w qC ^ 2 = dot2 u u - 2 * dot2 u eC + dot2 eC eC := by
        have hsub : w - qC = u - eC := by dsimp [u, eC]; abel
        rw [← dot2_sub_norm_sq, hsub]
        simp only [dot2, PiLp.sub_apply]; ring
      rw [hwA, hAA] at e1
      rw [hwC, hCC] at e2
      have hdot_sub : dot2 u (eA - eC) = dot2 u eA - dot2 u eC := by
        simp only [dot2, PiLp.sub_apply]; ring
      linarith
    have heb_perp : dot2 eB (eA - eC) = 0 := by
      have hdot_sub : dot2 eB (eA - eC) = dot2 eA eB - dot2 eB eC := by
        simp only [dot2, PiLp.sub_apply]; ring
      rw [hdot_sub, hAB, hBC]; ring
    have hexp : dot2 (u - s • eB) (eA - eC) = dot2 u (eA - eC) - s * dot2 eB (eA - eC) := by
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hwu, heb_perp]; ring
  have hdet_ne : det2 eB (eA - eC) ≠ 0 := by
    have hL := lagrange_r2 eB (eA - eC)
    have hdot0 : dot2 eB (eA - eC) = 0 := by
      have : dot2 eB (eA - eC) = dot2 eA eB - dot2 eB eC := by simp only [dot2, PiLp.sub_apply]; ring
      rw [this, hAB, hBC]; ring
    have hAC2 : dot2 (eA - eC) (eA - eC) = c ^ 2 := by
      have : dot2 (eA - eC) (eA - eC) = dot2 eA eA - 2 * dot2 eC eA + dot2 eC eC := by
        simp only [dot2, PiLp.sub_apply]; ring
      rw [this, hAA, hCA, hCC]; ring
    rw [hdot0, hBB, hAC2] at hL
    intro h0; rw [h0] at hL; nlinarith only [hL, hc2]
  have hu_eq : u = s • eB := sub_eq_zero.mp (det2_linear_zero hdet_ne hs1 hs2)
  have hs_quad : (s - 1) ^ 2 = 3 := by
    have hwB2 : dist w qB ^ 2 = (s - 1) ^ 2 * dot2 eB eB := by
      have hsub : w - qB = (s - 1) • eB := by
        have h1 : w - qB = u - eB := by dsimp [u, eB]; abel
        rw [h1, hu_eq]; ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← dot2_sub_norm_sq, hsub]
      simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hwB, hBB] at hwB2
    have hmul : ((s - 1) ^ 2 - 3) * c ^ 2 = 0 := by linarith only [hwB2]
    linarith only [(mul_eq_zero.mp hmul).resolve_right hc2.ne']
  have ha2_eq : a ^ 2 = (s + 1) * c ^ 2 := by
    have hwA2 : dist w qA ^ 2 = s ^ 2 * dot2 eB eB - 2 * s * dot2 eA eB + dot2 eA eA := by
      have hsub : w - qA = s • eB - eA := by
        have h1 : w - qA = u - eA := by dsimp [u, eA]; abel
        rw [h1, hu_eq]
      rw [← dot2_sub_norm_sq, hsub]
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hwA, hBB, hAB, hAA] at hwA2
    have hs2_lin : s ^ 2 = 2 * s + 2 := by linarith only [hs_quad]
    nlinarith only [hwA2, hs2_lin]
  have hs_eq_t : s = a ^ 2 / c ^ 2 - 1 := by
    rw [ha2_eq]; field_simp [hc2.ne']; ring
  exact ⟨by rwa [← hs_eq_t], by rwa [← hs_eq_t]⟩

lemma five_circle_chebyshev {q : ZMod 6 → Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hdet : ∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
      0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i))
    (hs0 : dist (q 0) (q 1) = a) (hs1 : dist (q 1) (q 2) = a)
    (hs2 : dist (q 2) (q 3) = a) (hs3 : dist (q 3) (q 4) = a)
    (hd0 : dist (q 0) (q 2) = b) (hd1 : dist (q 1) (q 3) = b) (hd2 : dist (q 2) (q 4) = b)
    (hc03 : dist (q 0) (q 3) = c) :
    ∃ (O : Pt) (R u : ℝ), 0 < R ∧ 0 < u ∧
      dist (q 0) O = R ∧ dist (q 1) O = R ∧ dist (q 2) O = R ∧ dist (q 3) O = R ∧ dist (q 4) O = R ∧
      2 * R ^ 2 * (1 - u) = a ^ 2 ∧
      b ^ 2 = 2 * a ^ 2 * (1 + u) ∧
      c ^ 2 = a ^ 2 * (2 * u + 1) ^ 2 ∧
      dot2 (q 0 - O) (q 1 - O) = u * R ^ 2 ∧
      q 2 - O = (2 * u) • (q 1 - O) - (q 0 - O) ∧
      q 3 - O = (2 * u) • (q 2 - O) - (q 1 - O) ∧
      q 4 - O = (2 * u) • (q 3 - O) - (q 2 - O) := by
  have hdet012 : 0 < det2 (q 1 - q 0) (q 2 - q 0) := by
    have h := hdet 0 1 2 (by omega) (by omega) (by omega)
    simpa only [Nat.cast_one, Nat.cast_ofNat, zero_add] using h
  have hdet123 : 0 < det2 (q 2 - q 1) (q 3 - q 1) := by
    have h := hdet 1 1 2 (by omega) (by omega) (by omega)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rwa [show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide] at h
  have hdet234 : 0 < det2 (q 3 - q 2) (q 4 - q 2) := by
    have h := hdet 2 1 2 (by omega) (by omega) (by omega)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rwa [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) + 2 = 4 by decide] at h
  obtain ⟨O, hO01, hO12⟩ := circumcenter_exists (q 0) (q 1) (q 2) hdet012.ne'
  let R := dist (q 0) O
  have hR0 : dist (q 0) O = R := rfl
  have hR1 : dist (q 1) O = R := hO01.symm
  have hR2 : dist (q 2) O = R := hO12.symm.trans hR1
  have hR3 : dist (q 3) O = R :=
    (concyclic_step (q 0) (q 1) (q 2) (q 3) O a b ha hs0 hs1 hs2 hd0 hd1 hdet012 hdet123 (hR1.trans hR2.symm)).trans hR0
  have hR4 : dist (q 4) O = R :=
    (concyclic_step (q 1) (q 2) (q 3) (q 4) O a b ha hs1 hs2 hs3 hd1 hd2 hdet123 hdet234 (hR2.trans hR3.symm)).trans hR1
  have hR_pos : 0 < R := by
    by_contra hleR
    have hR0' : R = 0 := le_antisymm (not_lt.mp hleR) dist_nonneg
    have h0O : q 0 = O := dist_eq_zero.mp (hR0.trans hR0')
    have h1O : q 1 = O := dist_eq_zero.mp (hR1.trans hR0')
    rw [h0O, h1O, dist_self] at hs0; linarith only [hs0, ha]
  have hb_pos : 0 < b := ha.trans hab
  obtain ⟨hv2, hdot01, _, hb2⟩ := concyclic_step_vec (a := a) (b := b) hR_pos hb_pos hR0 hR1 hR2 hs0 hs1 hd0
  obtain ⟨hv3, _, _, _⟩ := concyclic_step_vec (a := a) (b := b) hR_pos hb_pos hR1 hR2 hR3 hs1 hs2 hd1
  obtain ⟨hv4, _, _, _⟩ := concyclic_step_vec (a := a) (b := b) hR_pos hb_pos hR2 hR3 hR4 hs2 hs3 hd2
  let u := 1 - a ^ 2 / (2 * R ^ 2)
  have hu_def : 2 * R ^ 2 * (1 - u) = a ^ 2 := by
    dsimp [u]; have hR2' : 0 < R ^ 2 := sq_pos_of_pos hR_pos; field_simp [hR2'.ne']; ring
  have h00 : dot2 (q 0 - O) (q 0 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR0]
  have h11 : dot2 (q 1 - O) (q 1 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR1]
  have hc2 : c ^ 2 = a ^ 2 * (2 * u + 1) ^ 2 := by
    have h := chebyshev_chord3 h00 h11 hdot01 hu_def hv2 hv3
    have hsub : (q 3 - O) - (q 0 - O) = q 3 - q 0 := by abel
    rw [hsub, dot2_sub_norm_sq, dist_comm, hc03] at h
    exact h
  have hu_pos : 0 < u := by
    have h1u : 0 < 1 + u := by nlinarith only [ha, hb_pos, hb2]
    have hca : a ^ 2 < c ^ 2 := by nlinarith only [ha, hab, hbc]
    have hsq : 1 < (2 * u + 1) ^ 2 := by nlinarith only [ha, hc2, hca]
    nlinarith only [h1u, hsq]
  exact ⟨O, R, u, hR_pos, hu_pos, hR0, hR1, hR2, hR3, hR4, hu_def, hb2, hc2, hdot01, hv2, hv3, hv4⟩

lemma vd_six_pattern1 {S : Finset Pt} {x : Pt} {q : ZMod 6 → Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (_hxS : x ∈ S) (hx_not : x ∉ Finset.univ.image q) (hS_eq : S = insert x (Finset.univ.image q))
    (hq_inj : Function.Injective q)
    (hq_det : ∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
      0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i))
    (hD_q : ∀ i j : ZMod 6, i ≠ j → dist (q i) (q j) = a ∨ dist (q i) (q j) = b ∨ dist (q i) (q j) = c)
    (hq_step3 : ∀ k : ZMod 6, dist (q k) (q (k + 3)) = c)
    (hq_side_ab : ∀ k : ZMod 6, dist (q k) (q (k + 1)) = a ∨ dist (q k) (q (k + 1)) = b)
    (hq_step2_sides : ∀ k : ZMod 6, dist (q k) (q (k + 2)) = b →
      dist (q k) (q (k + 1)) = a ∧ dist (q (k + 1)) (q (k + 2)) = a)
    (hq_step2_ge : ∀ k : ZMod 6, dist (q k) (q (k + 2)) ≠ a)
    (hqx : ∀ k : ZMod 6, dist x (q k) = a ∨ dist x (q k) = b)
    (h02 : dist (q 0) (q 2) = b) (h13 : dist (q 1) (q 3) = b)
    (h24 : dist (q 2) (q 4) = b) (h35 : dist (q 3) (q 5) = b) :
    IsCenteredHexagon S a b c := by
  have hs0 : dist (q 0) (q 1) = a := (hq_step2_sides 0 h02).1
  have hs1 : dist (q 1) (q 2) = a := (hq_step2_sides 0 h02).2
  have hs2 : dist (q 2) (q 3) = a := (hq_step2_sides 1 h13).2
  have hs3 : dist (q 3) (q 4) = a := (hq_step2_sides 2 h24).2
  have hs4 : dist (q 4) (q 5) = a := (hq_step2_sides 3 h35).2
  have hc03 : dist (q 0) (q 3) = c := by simpa using hq_step3 0
  obtain ⟨O, R, u, hR_pos, hu_pos, hR0, hR1, hR2, hR3, hR4, hu_def, hb2_eq, hc2_eq, hdot01, hv2, hv3, hv4⟩ :=
    five_circle_chebyshev ha hab hbc hq_det hs0 hs1 hs2 hs3 h02 h13 h24 hc03
  have hdet234 : 0 < det2 (q 3 - q 2) (q 4 - q 2) := by
    have h := hq_det 2 1 2 (by omega) (by omega) (by omega)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rwa [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) + 2 = 4 by decide] at h
  have hdet345 : 0 < det2 (q 4 - q 3) (q 5 - q 3) := by
    have h := hq_det 3 1 2 (by omega) (by omega) (by omega)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rwa [show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide] at h
  have hR5 : dist (q 5) O = R :=
    (concyclic_step (q 2) (q 3) (q 4) (q 5) O a b ha hs2 hs3 hs4 h24 h35 hdet234 hdet345 (hR3.trans hR4.symm)).trans hR2
  obtain ⟨hv5', _, _, _⟩ := concyclic_step_vec (a := a) (b := b) hR_pos (ha.trans hab) hR3 hR4 hR5 hs3 hs4 h35
  have hu_eq : 1 - a ^ 2 / (2 * R ^ 2) = u := by
    have hR2' : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    field_simp [hR2'.ne']; linarith only [hu_def]
  have hv5 : q 5 - O = (2 * u) • (q 4 - O) - (q 3 - O) := by rwa [hu_eq] at hv5'
  have h00 : dot2 (q 0 - O) (q 0 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR0]
  have h11 : dot2 (q 1 - O) (q 1 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR1]
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
  rcases hq_side_ab 5 with hs5a | hs5b
  · have hs5 : dist (q 5) (q 0) = a := by simpa [show (5 : ZMod 6) + 1 = 0 by decide] using hs5a
    have hch5 := chebyshev_chord5 h00 h11 hdot01 hu_def hv2 hv3 hv4 hv5
    have hsub5 : (q 5 - O) - (q 0 - O) = q 5 - q 0 := by abel
    rw [hsub5, dot2_sub_norm_sq, hs5] at hch5
    have hpoly : (4 * u ^ 2 + 2 * u - 1) ^ 2 = 1 ^ 2 := by nlinarith only [hch5, ha2_pos]
    have hu_half : u = 1 / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpoly with h | h <;> nlinarith only [h, hu_pos]
    have hb3_eq : b ^ 2 = 3 * a ^ 2 := by rw [hu_half] at hb2_eq; linarith only [hb2_eq]
    have hc2a : c = 2 * a := by
      rw [hu_half] at hc2_eq
      nlinarith only [ha, hab, hbc, hc2_eq]
    have hRa : R = a := by
      rw [hu_half] at hu_def
      nlinarith only [hR_pos, ha, hu_def]
    rw [hu_half] at hv2 hv3 hv4 hv5
    have hv2' : q 2 - O = (q 1 - O) - (q 0 - O) := by simpa using hv2
    have hv3' : q 3 - O = -(q 0 - O) := by
      rw [hv3, hv2']; ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hv4' : q 4 - O = -(q 1 - O) := by
      rw [hv4, hv3', hv2']; ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hv5' : q 5 - O = -(q 2 - O) := by
      rw [hv5, hv4', hv3', hv2']; ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hopp : ∀ k : ZMod 6, q (k + 3) - O = -(q k - O) := by
      intro k; rcases h6 k with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hv3'
      · simpa [show (1 : ZMod 6) + 3 = 4 by decide] using hv4'
      · simpa [show (2 : ZMod 6) + 3 = 5 by decide] using hv5'
      · rw [show (3 : ZMod 6) + 3 = 0 by decide, hv3', neg_neg]
      · rw [show (4 : ZMod 6) + 3 = 1 by decide, hv4', neg_neg]
      · rw [show (5 : ZMod 6) + 3 = 2 by decide, hv5', neg_neg]
    have hsum_hex : ∀ k : ZMod 6, q (k + 1) - O = (q k - O) + (q (k + 2) - O) := by
      intro k; rcases h6 k with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [zero_add]; rw [hv2']; abel
      · rw [show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide, hv2', hv3']; abel
      · rw [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) + 2 = 4 by decide, hv2', hv3', hv4']; abel
      · rw [show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide, hv5', hv4', hv3', hv2']; abel
      · rw [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 2 = 0 by decide, hv5', hv4', hv2']; abel
      · rw [show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) + 2 = 1 by decide, hv5', hv2']; abel
    have hO_dist : ∀ k : ZMod 6, dist O (q k) = a := by
      intro k; rw [dist_comm, ← hRa]; rcases h6 k with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hx_eq_O : x = O := by
      let vx := x - O
      have hpair_eq : ∀ k : ZMod 6,
          dist x (q k) ^ 2 + dist x (q (k + 3)) ^ 2 = 2 * dot2 vx vx + 2 * a ^ 2 ∧
          dist x (q k) ^ 2 - dist x (q (k + 3)) ^ 2 = -4 * dot2 vx (q k - O) := by
        intro k
        have hk0 : dot2 (q k - O) (q k - O) = a ^ 2 := by rw [dot2_sub_norm_sq, dist_comm, hO_dist k]
        have h1 : dist x (q k) ^ 2 = dot2 vx vx - 2 * dot2 vx (q k - O) + a ^ 2 := by
          have hsub : x - q k = vx - (q k - O) := by dsimp [vx]; abel
          rw [← dot2_sub_norm_sq, hsub]
          have : dot2 (vx - (q k - O)) (vx - (q k - O)) =
              dot2 vx vx - 2 * dot2 vx (q k - O) + dot2 (q k - O) (q k - O) := by
            simp only [dot2, PiLp.sub_apply]; ring
          rw [this, hk0]
        have h2 : dist x (q (k + 3)) ^ 2 = dot2 vx vx + 2 * dot2 vx (q k - O) + a ^ 2 := by
          have hsub : x - q (k + 3) = vx + (q k - O) := by
            have ho := hopp k
            ext j; have hj := congrArg (fun z : Pt => z j) ho
            simp only [vx, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hj ⊢; linarith
          rw [← dot2_sub_norm_sq, hsub]
          have : dot2 (vx + (q k - O)) (vx + (q k - O)) =
              dot2 vx vx + 2 * dot2 vx (q k - O) + dot2 (q k - O) (q k - O) := by
            simp only [dot2, PiLp.add_apply]; ring
          rw [this, hk0]
        exact ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
      have hdot_case : ∀ k : ZMod 6,
          (dot2 vx vx = 0) ∨
          (dot2 vx vx = a ^ 2 ∧ (2 * dot2 vx (q k - O) = a ^ 2 ∨ 2 * dot2 vx (q k - O) = -a ^ 2)) ∨
          (dot2 vx vx = 2 * a ^ 2 ∧ dot2 vx (q k - O) = 0) := by
        intro k
        obtain ⟨hs, hd⟩ := hpair_eq k
        rcases hqx k with h1 | h1 <;> rcases hqx (k + 3) with h2 | h2
        · left; rw [h1, h2] at hs; linarith only [hs]
        · right; left; rw [h1, h2] at hs hd; exact ⟨by linarith only [hs, hb3_eq], Or.inl (by linarith only [hd, hb3_eq])⟩
        · right; left; rw [h1, h2] at hs hd; exact ⟨by linarith only [hs, hb3_eq], Or.inr (by linarith only [hd, hb3_eq])⟩
        · right; right; rw [h1, h2] at hs hd; exact ⟨by linarith only [hs, hb3_eq], by linarith only [hd, hb3_eq]⟩
      rcases hdot_case 0 with h0 | ⟨h1, hs0'⟩ | ⟨h2, hz0⟩
      · rw [dot2_self] at h0
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · exfalso
        have hs1' : 2 * dot2 vx (q 1 - O) = a ^ 2 ∨ 2 * dot2 vx (q 1 - O) = -a ^ 2 := by
          rcases hdot_case 1 with h | ⟨_, hs⟩ | ⟨h, _⟩ <;> [linarith only [h, h1, ha2_pos]; exact hs; linarith only [h, h1, ha2_pos]]
        have hs2' : 2 * dot2 vx (q 2 - O) = a ^ 2 ∨ 2 * dot2 vx (q 2 - O) = -a ^ 2 := by
          rcases hdot_case 2 with h | ⟨_, hs⟩ | ⟨h, _⟩ <;> [linarith only [h, h1, ha2_pos]; exact hs; linarith only [h, h1, ha2_pos]]
        have hlin : dot2 vx (q 1 - O) = dot2 vx (q 0 - O) + dot2 vx (q 2 - O) := by
          have := hsum_hex 0; simp only [zero_add] at this
          rw [this]; simp only [dot2, PiLp.add_apply]; ring
        rcases hs0' with c0 | c0 <;> rcases hs1' with c1 | c1 <;> rcases hs2' with c2 | c2 <;>
          linarith only [c0, c1, c2, hlin, ha2_pos]
      · exfalso
        have hz1 : dot2 vx (q 1 - O) = 0 := by
          rcases hdot_case 1 with h | ⟨h, _⟩ | ⟨_, hz⟩ <;> [linarith only [h, h2, ha2_pos]; linarith only [h, h2, ha2_pos]; exact hz]
        have hdet01 : det2 (q 0 - O) (q 1 - O) ≠ 0 := by
          have hL := lagrange_r2 (q 0 - O) (q 1 - O)
          rw [h00, h11, hdot01, hu_half, hRa] at hL
          intro h0; rw [h0] at hL; nlinarith only [hL, ha2_pos]
        have hvx0 : vx = 0 := det2_linear_zero hdet01 hz0 hz1
        rw [hvx0] at h2; simp [dot2] at h2; linarith only [h2, ha]
    have hall_side : ∀ k : ZMod 6, dist (q k) (q (k + 1)) = a := by
      intro k; rcases h6 k with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hs0
      · simpa [show (1 : ZMod 6) + 1 = 2 by decide] using hs1
      · simpa [show (2 : ZMod 6) + 1 = 3 by decide] using hs2
      · simpa [show (3 : ZMod 6) + 1 = 4 by decide] using hs3
      · simpa [show (4 : ZMod 6) + 1 = 5 by decide] using hs4
      · simpa [show (5 : ZMod 6) + 1 = 0 by decide] using hs5
    have hall_step2 : ∀ k : ZMod 6, dist (q k) (q (k + 2)) = b := by
      intro k
      have hsq : dist (q k) (q (k + 2)) ^ 2 = b ^ 2 := by
        have hsub : q k - q (k + 2) = (q k - O) - (q (k + 2) - O) := by abel
        have h1 := hsum_hex k
        have hsq1 : dist (q k) (q (k + 2)) ^ 2 =
            2 * dot2 (q k - O) (q k - O) + 2 * dot2 (q (k + 2) - O) (q (k + 2) - O) -
            dot2 (q (k + 1) - O) (q (k + 1) - O) := by
          rw [← dot2_sub_norm_sq, hsub, h1]
          simp only [dot2, PiLp.sub_apply, PiLp.add_apply]; ring
        have hdk0 : dot2 (q k - O) (q k - O) = a ^ 2 := by rw [dot2_sub_norm_sq, dist_comm, hO_dist k]
        have hdk1 : dot2 (q (k + 1) - O) (q (k + 1) - O) = a ^ 2 := by rw [dot2_sub_norm_sq, dist_comm, hO_dist (k + 1)]
        have hdk2 : dot2 (q (k + 2) - O) (q (k + 2) - O) = a ^ 2 := by rw [dot2_sub_norm_sq, dist_comm, hO_dist (k + 2)]
        rw [hsq1, hdk0, hdk1, hdk2, hb3_eq]; ring
      nlinarith only [hsq, dist_nonneg (x := q k) (y := q (k + 2)), ha, hab]
    exact ⟨O, q, hq_inj, hx_eq_O ▸ hx_not, hx_eq_O ▸ hS_eq, hO_dist, hall_side, hall_step2, hq_step3, hb3_eq, hc2a, hopp, hsum_hex⟩
  · exfalso
    have hs5 : dist (q 5) (q 0) = b := by simpa [show (5 : ZMod 6) + 1 = 0 by decide] using hs5b
    have hc40 : dist (q 4) (q 0) = c := by
      have hne40 : (4 : ZMod 6) ≠ 0 := by decide
      have h40_ne_a : dist (q 4) (q 0) ≠ a := by
        simpa [show (4 : ZMod 6) + 2 = 0 by decide] using hq_step2_ge 4
      rcases hD_q 4 0 hne40 with h | h | h
      · exact (h40_ne_a h).elim
      · have h50 := (hq_step2_sides 4 (by simpa [show (4 : ZMod 6) + 2 = 0 by decide] using h)).2
        rw [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 2 = 0 by decide] at h50
        linarith only [h50, hs5, hab]
      · exact h
    have hch4 := chebyshev_chord4 h00 h11 hdot01 hu_def hv2 hv3 hv4
    have hsub4 : (q 4 - O) - (q 0 - O) = q 4 - q 0 := by abel
    rw [hsub4, dot2_sub_norm_sq, hc40] at hch4
    have hcubic : 8 * u ^ 3 + 4 * u ^ 2 - 4 * u - 1 = 0 := by
      have hfac : a ^ 2 * (8 * u ^ 3 + 4 * u ^ 2 - 4 * u - 1) = 0 := by nlinarith only [hc2_eq, hch4]
      exact (mul_eq_zero.mp hfac).resolve_left ha2_pos.ne'
    have hu_gt_half : 1 / 2 < u := by
      by_contra hle_u
      have hfact : (2 * u - 1) * (4 * u ^ 2 + 4 * u) - 1 = 0 := by linarith only [hcubic]
      nlinarith only [hu_pos, hle_u, hfact]
    have h2a_lt_c : 2 * a < c := by
      have h4 : 4 < (2 * u + 1) ^ 2 := by nlinarith only [hu_gt_half]
      have : (2 * a) ^ 2 < c ^ 2 := by nlinarith only [ha2_pos, hc2_eq, h4]
      nlinarith only [this, ha, hab, hbc]
    have hpick : ∀ k : ZMod 6, ∃ j : ZMod 6, (j = k ∨ j = k + 3) ∧ dist (q j) x = b := by
      intro k
      rcases hqx k with hk | hk
      · rcases hqx (k + 3) with hk3 | hk3
        · exfalso
          have htri := dist_triangle (q k) x (q (k + 3))
          rw [hq_step3 k, dist_comm (q k) x, hk, hk3] at htri
          linarith only [htri, h2a_lt_c]
        · exact ⟨k + 3, Or.inr rfl, by rwa [dist_comm]⟩
      · exact ⟨k, Or.inl rfl, by rwa [dist_comm]⟩
    obtain ⟨j0, hj0, hdx0⟩ := hpick 0
    obtain ⟨j1, hj1, hdx1⟩ := hpick 1
    obtain ⟨j2, hj2, hdx2⟩ := hpick 2
    have hj01 : j0 ≠ j1 := by rcases hj0 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> decide
    have hj02 : j0 ≠ j2 := by rcases hj0 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> decide
    have hj12 : j1 ≠ j2 := by rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> decide
    have hqR : ∀ j : ZMod 6, dist (q j) O = R := by
      intro j; rcases h6 j with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hdet_j := convex_six_det2_ne_zero hq_det hj01 hj02 hj12
    obtain ⟨_, hRb⟩ := circle_unique_of_det2_ne_zero hdet_j (hqR j0) (hqR j1) (hqR j2) hdx0 hdx1 hdx2
    rw [hRb] at hu_def
    have hu2 : 4 * u ^ 2 = 3 := by
      rw [hb2_eq] at hu_def
      have hmul : a ^ 2 * (4 * u ^ 2 - 3) = 0 := by linarith only [hu_def]
      linarith only [(mul_eq_zero.mp hmul).resolve_left ha2_pos.ne']
    nlinarith only [hcubic, hu2, hu_pos]

lemma vd_six_pattern2 {q : ZMod 6 → Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hq_inj : Function.Injective q)
    (hq_det : ∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
      0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i))
    (hq_step3 : ∀ k : ZMod 6, dist (q k) (q (k + 3)) = c)
    (hq_step2_sides : ∀ k : ZMod 6, dist (q k) (q (k + 2)) = b →
      dist (q k) (q (k + 1)) = a ∧ dist (q (k + 1)) (q (k + 2)) = a)
    (h02 : dist (q 0) (q 2) = b) (h13 : dist (q 1) (q 3) = b)
    (h24 : dist (q 2) (q 4) = b) (h40 : dist (q 4) (q 0) = b) (h51 : dist (q 5) (q 1) = c) : False := by
  have hs0 : dist (q 0) (q 1) = a := (hq_step2_sides 0 h02).1
  have hs1 : dist (q 1) (q 2) = a := (hq_step2_sides 0 h02).2
  have hs2 : dist (q 2) (q 3) = a := (hq_step2_sides 1 h13).2
  have hs3 : dist (q 3) (q 4) = a := (hq_step2_sides 2 h24).2
  have hs4 : dist (q 4) (q 5) = a := (hq_step2_sides 4 (by simpa [show (4 : ZMod 6) + 2 = 0 by decide] using h40)).1
  have hs5 : dist (q 5) (q 0) = a := by
    simpa [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 2 = 0 by decide] using
      (hq_step2_sides 4 (by simpa [show (4 : ZMod 6) + 2 = 0 by decide] using h40)).2
  have hc03 : dist (q 0) (q 3) = c := by simpa using hq_step3 0
  have hc25 : dist (q 2) (q 5) = c := by simpa [show (2 : ZMod 6) + 3 = 5 by decide] using hq_step3 2
  obtain ⟨O, R, u, hR_pos, hu_pos, hR0, hR1, hR2, hR3, hR4, hu_def, hb2_eq, hc2_eq, hdot01, hv2, hv3, hv4⟩ :=
    five_circle_chebyshev ha hab hbc hq_det hs0 hs1 hs2 hs3 h02 h13 h24 hc03
  have h00 : dot2 (q 0 - O) (q 0 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR0]
  have h11 : dot2 (q 1 - O) (q 1 - O) = R ^ 2 := by rw [dot2_sub_norm_sq, hR1]
  have hch4 := chebyshev_chord4 h00 h11 hdot01 hu_def hv2 hv3 hv4
  have hsub4 : (q 4 - O) - (q 0 - O) = q 4 - q 0 := by abel
  rw [hsub4, dot2_sub_norm_sq, h40, ← hb2_eq] at hch4
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos (ha.trans hab)
  have hu_half : u = 1 / 2 := by
    have : 4 * u ^ 2 = 1 := by nlinarith only [hch4, hb2_pos]
    nlinarith only [this, hu_pos]
  have hRa : R = a := by rw [hu_half] at hu_def; nlinarith only [hR_pos, ha, hu_def]
  have hc2a : c = 2 * a := by rw [hu_half] at hc2_eq; nlinarith only [ha, hab, hbc, hc2_eq]
  rw [hu_half] at hv2 hv3 hv4 hdot01
  have hv2' : q 2 - O = (q 1 - O) - (q 0 - O) := by simpa using hv2
  have hv3' : q 3 - O = -(q 0 - O) := by
    rw [hv3, hv2']; ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hv4' : q 4 - O = -(q 1 - O) := by
    rw [hv4, hv3', hv2']; ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  let w5 : Pt := O + (q 0 - O) - (q 1 - O)
  have hw5_0 : dist w5 (q 0) = a := by
    have hsub : w5 - q 0 = -(q 1 - O) := by dsimp [w5]; abel
    rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm, hR1, hRa]
  have hw5_4 : dist w5 (q 4) = a := by
    have hsub : w5 - q 4 = q 0 - O := by
      ext k; have hk := congrArg (fun z : Pt => z k) hv4'
      simp only [w5, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hk ⊢; linarith
    rw [dist_eq_norm, hsub, ← dist_eq_norm, hR0, hRa]
  have hO_0 : dist O (q 0) = a := by rw [dist_comm, hR0, hRa]
  have hO_4 : dist O (q 4) = a := by rw [dist_comm, hR4, hRa]
  have hO_ne_w5 : O ≠ w5 := by
    intro h
    have h0 : q 0 - q 1 = 0 := by
      ext k; have hk := congrArg (fun z : Pt => z k) h
      simp only [w5, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hk ⊢; linarith
    have : dist (q 0) (q 1) = 0 := by rw [dist_eq_norm, h0, norm_zero]
    linarith only [this, hs0, ha]
  have hq04_ne : q 0 ≠ q 4 := hq_inj.ne (by decide)
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2))
      hq04_ne hO_ne_w5 hO_0 hw5_0 hs5 hO_4 hw5_4 (by rwa [dist_comm] : dist (q 5) (q 4) = a) with h5 | h5
  · rw [h5, hR2, hRa] at hc25; linarith only [hc25, hc2a, ha]
  · have h51_sq : dist (q 5) (q 1) ^ 2 = 3 * a ^ 2 := by
      rw [h5]
      have hsub : w5 - q 1 = (q 0 - O) - (2 : ℝ) • (q 1 - O) := by
        ext k; simp only [w5, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← dot2_sub_norm_sq, hsub]
      have hexp : dot2 ((q 0 - O) - (2 : ℝ) • (q 1 - O)) ((q 0 - O) - (2 : ℝ) • (q 1 - O)) =
          dot2 (q 0 - O) (q 0 - O) - 4 * dot2 (q 0 - O) (q 1 - O) + 4 * dot2 (q 1 - O) (q 1 - O) := by
        simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp, h00, h11, hdot01, hRa]; ring
    rw [h51, hc2a] at h51_sq
    nlinarith only [ha, h51_sq]

lemma vd_six_pattern3 {q : ZMod 6 → Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hq_det : ∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
      0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i))
    (hq_step3 : ∀ k : ZMod 6, dist (q k) (q (k + 3)) = c)
    (hq_side_ab : ∀ k : ZMod 6, dist (q k) (q (k + 1)) = a ∨ dist (q k) (q (k + 1)) = b)
    (hq_step2_sides : ∀ k : ZMod 6, dist (q k) (q (k + 2)) = b →
      dist (q k) (q (k + 1)) = a ∧ dist (q (k + 1)) (q (k + 2)) = a)
    (h02 : dist (q 0) (q 2) = b) (h13 : dist (q 1) (q 3) = b) (h24 : dist (q 2) (q 4) = b)
    (h35 : dist (q 3) (q 5) = c) (h51 : dist (q 5) (q 1) = c) : False := by
  have hs0 : dist (q 0) (q 1) = a := (hq_step2_sides 0 h02).1
  have hs1 : dist (q 1) (q 2) = a := (hq_step2_sides 0 h02).2
  have hs2 : dist (q 2) (q 3) = a := (hq_step2_sides 1 h13).2
  have hs3 : dist (q 3) (q 4) = a := (hq_step2_sides 2 h24).2
  have hc03 : dist (q 0) (q 3) = c := by simpa using hq_step3 0
  have hc25 : dist (q 2) (q 5) = c := by simpa [show (2 : ZMod 6) + 3 = 5 by decide] using hq_step3 2
  obtain ⟨O, R, _, _, _, hR0, hR1, hR2, hR3, _, _, _, _, _, _, _, _⟩ :=
    five_circle_chebyshev ha hab hbc hq_det hs0 hs1 hs2 hs3 h02 h13 h24 hc03
  have hdet123 : det2 (q 2 - q 1) (q 3 - q 1) ≠ 0 :=
    convex_six_det2_ne_zero hq_det (by decide) (by decide) (by decide)
  obtain ⟨hOq5, hRc⟩ := circle_unique_of_det2_ne_zero hdet123 hR1 hR2 hR3
    (by rwa [dist_comm] : dist (q 1) (q 5) = c) hc25 h35
  have hq50 : dist (q 5) (q 0) = c := by rw [dist_comm, ← hOq5, hR0, hRc]
  rcases hq_side_ab 5 with h | h <;> rw [show (5 : ZMod 6) + 1 = 0 by decide] at h <;> linarith only [h, hq50, hab, hbc]

lemma vd_six_pattern4 {x : Pt} {q : ZMod 6 → Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hq_step3 : ∀ k : ZMod 6, dist (q k) (q (k + 3)) = c)
    (hq_step2_sides : ∀ k : ZMod 6, dist (q k) (q (k + 2)) = b →
      dist (q k) (q (k + 1)) = a ∧ dist (q (k + 1)) (q (k + 2)) = a)
    (hqx : ∀ k : ZMod 6, dist x (q k) = a ∨ dist x (q k) = b)
    (h02 : dist (q 0) (q 2) = b) (h13 : dist (q 1) (q 3) = c) (h24 : dist (q 2) (q 4) = b)
    (h35 : dist (q 3) (q 5) = c) (h40 : dist (q 4) (q 0) = b) (h51 : dist (q 5) (q 1) = c) : False := by
  have hs0 : dist (q 0) (q 1) = a := (hq_step2_sides 0 h02).1
  have hs1 : dist (q 1) (q 2) = a := (hq_step2_sides 0 h02).2
  have hs2 : dist (q 2) (q 3) = a := (hq_step2_sides 2 h24).1
  have hs3 : dist (q 3) (q 4) = a := (hq_step2_sides 2 h24).2
  have hs4 : dist (q 4) (q 5) = a := (hq_step2_sides 4 (by simpa [show (4 : ZMod 6) + 2 = 0 by decide] using h40)).1
  have hs5 : dist (q 5) (q 0) = a := by
    simpa [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 2 = 0 by decide] using
      (hq_step2_sides 4 (by simpa [show (4 : ZMod 6) + 2 = 0 by decide] using h40)).2
  have hc03 : dist (q 0) (q 3) = c := by simpa using hq_step3 0
  have hc14 : dist (q 1) (q 4) = c := by simpa [show (1 : ZMod 6) + 3 = 4 by decide] using hq_step3 1
  have hc25 : dist (q 2) (q 5) = c := by simpa [show (2 : ZMod 6) + 3 = 5 by decide] using hq_step3 2
  let O : Pt := (1 / 3 : ℝ) • (q 1 + q 3 + q 5)
  have hsum_odd : (q 1 - O) + (q 3 - O) + (q 5 - O) = 0 := by
    ext k; simp only [O, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
  have heq_dot : dot2 (q 1 - O) (q 1 - O) = c ^ 2 / 3 ∧
      dot2 (q 3 - O) (q 3 - O) = c ^ 2 / 3 ∧
      dot2 (q 5 - O) (q 5 - O) = c ^ 2 / 3 ∧
      dot2 (q 1 - O) (q 3 - O) = -c ^ 2 / 6 ∧
      dot2 (q 3 - O) (q 5 - O) = -c ^ 2 / 6 ∧
      dot2 (q 5 - O) (q 1 - O) = -c ^ 2 / 6 := by
    have d13 : dist (q 1) (q 3) ^ 2 = c ^ 2 := by rw [h13]
    have d35 : dist (q 3) (q 5) ^ 2 = c ^ 2 := by rw [h35]
    have d51 : dist (q 5) (q 1) ^ 2 = c ^ 2 := by rw [h51]
    rw [dist_sq_r2] at d13 d35 d51
    simp only [O, dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by linarith only [d13, d35, d51], by linarith only [d13, d35, d51],
      by linarith only [d13, d35, d51], by linarith only [d13, d35, d51],
      by linarith only [d13, d35, d51], by linarith only [d13, d35, d51]⟩
  obtain ⟨h11, h33, h55, h13d, h35d, h51d⟩ := heq_dot
  have hc_pos : 0 < c := ha.trans (hab.trans hbc)
  have hac : a < c := hab.trans hbc
  let t := a ^ 2 / c ^ 2 - 1
  obtain ⟨hq0_vec, ht_quad⟩ := equilateral_reuleaux_point ha hc_pos hac hsum_odd
    h11 h33 h55 h13d h35d h51d hs0 (by rwa [dist_comm]) hc03
  have hsum_odd2 : (q 3 - O) + (q 5 - O) + (q 1 - O) = 0 := by rw [← hsum_odd]; abel
  have hsum_odd3 : (q 5 - O) + (q 1 - O) + (q 3 - O) = 0 := by rw [← hsum_odd]; abel
  obtain ⟨hq2_vec, _⟩ := equilateral_reuleaux_point ha hc_pos hac hsum_odd2
    h33 h55 h11 h35d h51d h13d hs2 (by rwa [dist_comm]) hc25
  obtain ⟨hq4_vec, _⟩ := equilateral_reuleaux_point ha hc_pos hac hsum_odd3
    h55 h11 h33 h51d h13d h35d hs4 (by rwa [dist_comm]) (by rwa [dist_comm])
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have ha2_eq : a ^ 2 = (t + 1) * c ^ 2 := by dsimp [t]; field_simp [hc2_pos.ne']; ring
  have ht2 : t ^ 2 = 2 * t + 2 := by linarith only [ht_quad]
  have hb2_eq : b ^ 2 = 2 * a ^ 2 := by
    have hsub : q 0 - q 2 = t • (q 3 - q 5) := by
      have : q 0 - q 2 = (q 0 - O) - (q 2 - O) := by abel
      rw [this, hq0_vec, hq2_vec]
      ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hb_sq : dist (q 0) (q 2) ^ 2 = t ^ 2 * dist (q 3) (q 5) ^ 2 := by
      rw [← dot2_sub_norm_sq, ← dot2_sub_norm_sq, hsub]
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h02, h35] at hb_sq
    nlinarith only [hb_sq, ht2, ha2_eq]
  have hdiff_sq : (c ^ 2 - b ^ 2) ^ 2 = 3 * a ^ 4 := by
    have hcb : c ^ 2 - b ^ 2 = (-2 * t - 1) * c ^ 2 := by linarith only [ha2_eq, hb2_eq]
    rw [hcb, show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2_eq]
    have hpoly : (-2 * t - 1) ^ 2 = 3 * (t + 1) ^ 2 := by nlinarith only [ht2]
    calc ((-2 * t - 1) * c ^ 2) ^ 2 = (-2 * t - 1) ^ 2 * c ^ 4 := by ring
      _ = 3 * (t + 1) ^ 2 * c ^ 4 := by rw [hpoly]
      _ = 3 * ((t + 1) * c ^ 2) ^ 2 := by ring
  have hsum_even : (q 0 - O) + (q 2 - O) + (q 4 - O) = 0 := by
    rw [hq0_vec, hq2_vec, hq4_vec]
    ext k
    have hk := congrArg (fun z : Pt => z k) hsum_odd
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
    linear_combination (a ^ 2 / c ^ 2 - 1) * hk
  have hgen : ∀ y : Pt, dist x y ^ 2 = dist x O ^ 2 - 2 * dot2 (x - O) (y - O) + dot2 (y - O) (y - O) := by
    intro y
    have hsub : x - y = (x - O) - (y - O) := by abel
    rw [← dot2_sub_norm_sq, hsub, ← dot2_sub_norm_sq]
    simp only [dot2, PiLp.sub_apply]; ring
  have hss_odd : dist x (q 1) ^ 2 + dist x (q 3) ^ 2 + dist x (q 5) ^ 2 = 3 * dist x O ^ 2 + c ^ 2 := by
    rw [hgen (q 1), hgen (q 3), hgen (q 5), h11, h33, h55]
    have hdot0 : dot2 (x - O) (q 1 - O) + dot2 (x - O) (q 3 - O) + dot2 (x - O) (q 5 - O) = 0 := by
      have hk0 := congrArg (fun z : Pt => z 0) hsum_odd
      have hk1 := congrArg (fun z : Pt => z 1) hsum_odd
      simp only [PiLp.add_apply, PiLp.zero_apply] at hk0 hk1
      simp only [dot2]; linear_combination (x - O) 0 * hk0 + (x - O) 1 * hk1
    linarith only [hdot0]
  have h00e : dot2 (q 0 - O) (q 0 - O) = b ^ 2 / 3 := by
    rw [hq0_vec]
    have : dot2 (t • (q 3 - O)) (t • (q 3 - O)) = t ^ 2 * dot2 (q 3 - O) (q 3 - O) := by
      simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, h33]; nlinarith only [ht2, ha2_eq, hb2_eq]
  have h22e : dot2 (q 2 - O) (q 2 - O) = b ^ 2 / 3 := by
    rw [hq2_vec]
    have : dot2 (t • (q 5 - O)) (t • (q 5 - O)) = t ^ 2 * dot2 (q 5 - O) (q 5 - O) := by
      simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, h55]; nlinarith only [ht2, ha2_eq, hb2_eq]
  have h44e : dot2 (q 4 - O) (q 4 - O) = b ^ 2 / 3 := by
    rw [hq4_vec]
    have : dot2 (t • (q 1 - O)) (t • (q 1 - O)) = t ^ 2 * dot2 (q 1 - O) (q 1 - O) := by
      simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, h11]; nlinarith only [ht2, ha2_eq, hb2_eq]
  have hss_even : dist x (q 0) ^ 2 + dist x (q 2) ^ 2 + dist x (q 4) ^ 2 = 3 * dist x O ^ 2 + b ^ 2 := by
    rw [hgen (q 0), hgen (q 2), hgen (q 4), h00e, h22e, h44e]
    have hdot0 : dot2 (x - O) (q 0 - O) + dot2 (x - O) (q 2 - O) + dot2 (x - O) (q 4 - O) = 0 := by
      have hk0 := congrArg (fun z : Pt => z 0) hsum_even
      have hk1 := congrArg (fun z : Pt => z 1) hsum_even
      simp only [PiLp.add_apply, PiLp.zero_apply] at hk0 hk1
      simp only [dot2]; linear_combination (x - O) 0 * hk0 + (x - O) 1 * hk1
    linarith only [hdot0]
  have hsq_choice : ∀ k : ZMod 6, dist x (q k) ^ 2 = a ^ 2 ∨ dist x (q k) ^ 2 = 2 * a ^ 2 := by
    intro k; rcases hqx k with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, hb2_eq])
  have hfinal : ((dist x (q 1) ^ 2 + dist x (q 3) ^ 2 + dist x (q 5) ^ 2) -
      (dist x (q 0) ^ 2 + dist x (q 2) ^ 2 + dist x (q 4) ^ 2)) ^ 2 = 3 * (a ^ 2) ^ 2 := by
    have : (dist x (q 1) ^ 2 + dist x (q 3) ^ 2 + dist x (q 5) ^ 2) -
        (dist x (q 0) ^ 2 + dist x (q 2) ^ 2 + dist x (q 4) ^ 2) = c ^ 2 - b ^ 2 := by
      linarith only [hss_odd, hss_even]
    rw [this, hdiff_sq]; ring
  exact reuleaux_six_diff_ne (sq_pos_of_pos ha)
    (hsq_choice 1) (hsq_choice 3) (hsq_choice 5)
    (hsq_choice 0) (hsq_choice 2) (hsq_choice 4) hfinal

lemma case_vd_six {S : Finset Pt} {a b c : ℝ}
    (hS7 : S.card = 7) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (hVD6 : (S.filter fun v => ∃ w ∈ S, dist v w = c).card = 6) :
    IsCenteredHexagon S a b c := by
  let VD := S.filter fun v => ∃ w ∈ S, dist v w = c
  have hdiff1 : (S \ VD).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S VD
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hS7, hVD6] at this
    omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hx_mem : x ∈ S \ VD := hx_eq ▸ Finset.mem_singleton_self x
  obtain ⟨hxS, hxVD⟩ := Finset.mem_sdiff.mp hx_mem
  have hxno : ∀ z ∈ S, dist x z ≠ c := fun z hz h =>
    hxVD (Finset.mem_filter.mpr ⟨hxS, z, hz, h⟩)
  have hVD_erase : VD = S.erase x := by
    ext y
    constructor
    · intro hy
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hy).1⟩
      intro hyx; subst hyx; exact hxVD hy
    · intro hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      by_contra hyVD
      have hm : y ∈ S \ VD := Finset.mem_sdiff.mpr ⟨hyS, hyVD⟩
      rw [hx_eq, Finset.mem_singleton] at hm
      exact hyx hm
  have hle : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ c := by
    intro u hu v hv
    by_cases huv : u = v
    · rw [huv, dist_self]; linarith
    · rcases hD u hu v hv huv with h | h | h <;> linarith
  have hsup : ∀ v ∈ VD, ∃ n : Pt, ∀ y ∈ VD, y ≠ v → dot2 (y - v) n < 0 := by
    intro v hv
    obtain ⟨_, w, hwS, hvw⟩ := Finset.mem_filter.mp hv
    exact ⟨v - w, fun y hy hyv => strictly_supported_of_diam hle hwS hvw y (Finset.mem_filter.mp hy).1 hyv⟩
  obtain ⟨p0, hp0_mem, hp0_inj, hp0_det⟩ := ccw_ordering_of_supported (by omega : 2 ≤ 6) VD hVD6 hsup
  let p : ZMod 6 → Pt := fun i => p0 ⟨i.val, ZMod.val_lt i⟩
  have hp_mem : ∀ i, p i ∈ VD := fun i => hp0_mem _
  have hp_memS : ∀ i, p i ∈ S := fun i => (Finset.mem_filter.mp (hp_mem i)).1
  have hp_inj : Function.Injective p := fun i j hij => ZMod.val_injective 6 (congrArg Fin.val (hp0_inj hij))
  have hp_img : Finset.univ.image p = VD := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hp_mem i
    · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, ZMod.card, hVD6]
  have hp_det_cyc := ccw_cyclic_det2 (p := p) (fun _ => rfl) hp0_det
  have hp_cross : ∀ (i : ZMod 6) (s1 s2 s3 : ℕ), 0 < s1 → s1 < s2 → s2 < s3 → s3 < 6 →
      dist (p i) (p (i + s1)) + dist (p (i + s2)) (p (i + s3)) <
        dist (p i) (p (i + s2)) + dist (p (i + s1)) (p (i + s3)) ∧
      dist (p (i + s1)) (p (i + s2)) + dist (p (i + s3)) (p i) <
        dist (p i) (p (i + s2)) + dist (p (i + s1)) (p (i + s3)) := by
    intro i s1 s2 s3 h01 h12 h23 h36
    have hd1 := hp_det_cyc i s2 s3 (by omega) h23 h36
    have hd2 := hp_det_cyc i s1 s2 h01 h12 (by omega)
    have hd3 := hp_det_cyc i s1 s3 h01 (by omega) h36
    have hd4 : 0 < det2 (p (i + (s2 : ZMod 6)) - p (i + (s1 : ZMod 6)))
        (p (i + (s3 : ZMod 6)) - p (i + (s1 : ZMod 6))) := by
      have h := hp_det_cyc (i + (s1 : ZMod 6)) (s2 - s1) (s3 - s1) (by omega) (by omega) (by omega)
      have he1 : (i + (s1 : ZMod 6)) + ((s2 - s1 : ℕ) : ZMod 6) = i + (s2 : ZMod 6) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt h12)]
      have he2 : (i + (s1 : ZMod 6)) + ((s3 - s1 : ℕ) : ZMod 6) = i + (s3 : ZMod 6) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt (h12.trans h23))]
      rwa [he1, he2] at h
    exact crossing_diag_gt (p i) (p (i + s1)) (p (i + s2)) (p (i + s3)) hd1 hd2 hd3 hd4
  have hp_vd : ∀ i : ZMod 6, ∃ j : ZMod 6, j ≠ i ∧ dist (p i) (p j) = c := by
    intro i
    obtain ⟨_, w, hwS, hwc⟩ := Finset.mem_filter.mp (hp_mem i)
    have hwVD : w ∈ VD := by
      rw [hVD_erase]; refine Finset.mem_erase.mpr ⟨?_, hwS⟩
      intro hwx; subst hwx; exact hxno (p i) (hp_memS i) (by rwa [dist_comm])
    rw [← hp_img] at hwVD
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwVD
    exact ⟨j, fun hji => by subst hji; rw [dist_self] at hwc; linarith, hwc⟩
  have hxab : ∀ i : ZMod 6, dist x (p i) = a ∨ dist x (p i) = b := by
    intro i
    have hne : x ≠ p i := fun h => hxVD (h ▸ hp_mem i)
    rcases hD x hxS (p i) (hp_memS i) hne with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hxno (p i) (hp_memS i) h).elim
  obtain ⟨hstep3, hside_ab, hstep2_sides, hcases⟩ := convex_six_vd_classify
    (fun i j => dist (p i) (p j)) a b c hab hbc (fun i j => dist_comm _ _)
    (fun i j hij => hD (p i) (hp_memS i) (p j) (hp_memS j) (hp_inj.ne hij))
    hp_vd hp_cross
  have hstep2_ne_a : ∀ i : ZMod 6, dist (p i) (p (i + 2)) ≠ a := by
    intro i ha2
    have hcr := (hp_cross i 1 2 3 (by omega) (by omega) (by omega) (by omega)).1
    simp only [Nat.cast_one, Nat.cast_ofNat] at hcr
    have h01 : a ≤ dist (p i) (p (i + 1)) := by rcases hside_ab i with h | h <;> linarith
    have h23 : a ≤ dist (p (i + 2)) (p (i + 3)) := by
      rcases hside_ab (i + 2) with h | h <;> rw [show (i + 2 : ZMod 6) + 1 = i + 3 by ring] at h <;> linarith
    have h13 : dist (p (i + 1)) (p (i + 3)) ≤ c := hle _ (hp_memS _) _ (hp_memS _)
    -- Note hcr only says h01 + h23 < a + h13; better use hp_vd (i+2)!
    have hlt_k : ∀ k : ℕ, 2 < k → k < 6 → dist (p (i + 2)) (p (i + (k : ZMod 6))) < c := by
      intro k hk2 hk6
      have hc' := (hp_cross i 1 2 k (by omega) (by omega) hk2 hk6).1
      simp only [Nat.cast_one, Nat.cast_ofNat] at hc'
      have h1k := hle _ (hp_memS (i + 1)) _ (hp_memS (i + (k : ZMod 6)))
      linarith
    have hlt_1 : dist (p (i + 2)) (p (i + 1)) < c := by
      rw [dist_comm]; rcases hside_ab (i + 1) with h | h <;>
        rw [show (i + 1 : ZMod 6) + 1 = i + 2 by ring] at h <;> linarith
    obtain ⟨j, hjne, hjc⟩ := hp_vd (i + 2)
    have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
    rcases h6 (j - i) with ht | ht | ht | ht | ht | ht
    · have hj : j = i := sub_eq_zero.mp ht; rw [hj, dist_comm] at hjc; linarith
    · have hj : j = i + 1 := eq_add_of_sub_eq' ht; rw [hj] at hjc; linarith
    · exact hjne (eq_add_of_sub_eq' ht)
    · have hj : j = i + 3 := eq_add_of_sub_eq' ht; rw [hj] at hjc
      have := hlt_k 3 (by omega) (by omega); norm_num at this; linarith
    · have hj : j = i + 4 := eq_add_of_sub_eq' ht; rw [hj] at hjc
      have := hlt_k 4 (by omega) (by omega); norm_num at this; linarith
    · have hj : j = i + 5 := eq_add_of_sub_eq' ht; rw [hj] at hjc
      have := hlt_k 5 (by omega) (by omega); norm_num at this; linarith
  have hshift_props : ∀ i0 : ZMod 6,
      let q : ZMod 6 → Pt := fun k => p (i0 + k)
      Function.Injective q ∧
      Finset.univ.image q = VD ∧
      (∀ (i : ZMod 6) (s1 s2 : ℕ), 0 < s1 → s1 < s2 → s2 < 6 →
        0 < det2 (q (i + (s1 : ZMod 6)) - q i) (q (i + (s2 : ZMod 6)) - q i)) ∧
      (∀ i j : ZMod 6, i ≠ j → dist (q i) (q j) = a ∨ dist (q i) (q j) = b ∨ dist (q i) (q j) = c) ∧
      (∀ k : ZMod 6, dist (q k) (q (k + 3)) = c) ∧
      (∀ k : ZMod 6, dist (q k) (q (k + 1)) = a ∨ dist (q k) (q (k + 1)) = b) ∧
      (∀ k : ZMod 6, dist (q k) (q (k + 2)) = b →
        dist (q k) (q (k + 1)) = a ∧ dist (q (k + 1)) (q (k + 2)) = a) ∧
      (∀ k : ZMod 6, dist (q k) (q (k + 2)) ≠ a) ∧
      (∀ k : ZMod 6, dist x (q k) = a ∨ dist x (q k) = b) := by
    intro i0
    refine ⟨fun j k h => add_left_cancel (hp_inj h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k => hxab (i0 + k)⟩
    · rw [← hp_img]; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ => ⟨i0 + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - i0, by rwa [add_sub_cancel]⟩⟩
    · intro i s1 s2 h1 h2 h3
      have h := hp_det_cyc (i0 + i) s1 s2 h1 h2 h3
      rwa [add_assoc, add_assoc] at h
    · intro i j hij
      exact hD (p (i0 + i)) (hp_memS _) (p (i0 + j)) (hp_memS _) (hp_inj.ne (fun h => hij (add_left_cancel h)))
    · intro k; have := hstep3 (i0 + k); rwa [add_assoc] at this
    · intro k; have := hside_ab (i0 + k); rwa [add_assoc] at this
    · intro k hk
      have := hstep2_sides (i0 + k) (by rwa [add_assoc])
      simpa [add_assoc] using this
    · intro k; have := hstep2_ne_a (i0 + k); rwa [add_assoc] at this
  rcases hcases with ⟨i0, hb0, hb1, hb2, hb3⟩ | ⟨i0, hb0, hb1, hb2, hc3, hb4, hc5⟩ |
      ⟨i0, hb0, hb1, hb2, hc3, hc4, hc5⟩ | ⟨i0, hb0, hc1, hb2, hc3, hb4, hc5⟩
  · obtain ⟨hq_inj, hq_img, hq_det, hD_q, hq_step3, hq_side_ab, hq_step2_sides, hq_step2_ne_a, hqx⟩ := hshift_props i0
    let q : ZMod 6 → Pt := fun k => p (i0 + k)
    exact vd_six_pattern1 ha hab hbc hxS (hq_img.symm ▸ hxVD) (by rw [hq_img, hVD_erase, Finset.insert_erase hxS])
      hq_inj hq_det hD_q hq_step3 hq_side_ab hq_step2_sides hq_step2_ne_a hqx
      (by simpa [q] using hb0) (by simpa [q, add_assoc] using hb1)
      (by simpa [q, add_assoc] using hb2) (by simpa [q, add_assoc] using hb3)
  · exfalso
    obtain ⟨hq_inj, _, hq_det, _, hq_step3, _, hq_step2_sides, _, _⟩ := hshift_props i0
    let q : ZMod 6 → Pt := fun k => p (i0 + k)
    exact vd_six_pattern2 ha hab hbc hq_inj hq_det hq_step3 hq_step2_sides
      (by simpa [q] using hb0) (by simpa [q, add_assoc] using hb1)
      (by simpa [q, add_assoc] using hb2) (by simpa [q, add_assoc] using hb4)
      (by simpa [q, add_assoc] using hc5)
  · exfalso
    obtain ⟨_, _, hq_det, _, hq_step3, hq_side_ab, hq_step2_sides, _, _⟩ := hshift_props i0
    let q : ZMod 6 → Pt := fun k => p (i0 + k)
    exact vd_six_pattern3 ha hab hbc hq_det hq_step3 hq_side_ab hq_step2_sides
      (by simpa [q] using hb0) (by simpa [q, add_assoc] using hb1)
      (by simpa [q, add_assoc] using hb2) (by simpa [q, add_assoc] using hc3)
      (by simpa [q, add_assoc] using hc5)
  · exfalso
    obtain ⟨_, _, _, _, hq_step3, _, hq_step2_sides, _, hqx⟩ := hshift_props i0
    let q : ZMod 6 → Pt := fun k => p (i0 + k)
    exact vd_six_pattern4 ha hab hbc hq_step3 hq_step2_sides hqx
      (by simpa [q] using hb0) (by simpa [q, add_assoc] using hc1)
      (by simpa [q, add_assoc] using hb2) (by simpa [q, add_assoc] using hc3)
      (by simpa [q, add_assoc] using hb4) (by simpa [q, add_assoc] using hc5)

lemma classify_seven_three_dist {S : Finset Pt} {a b c : ℝ}
    (hS7 : S.card = 7) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hD : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q = a ∨ dist p q = b ∨ dist p q = c)
    (_hc_real : ∃ u ∈ S, ∃ v ∈ S, dist u v = c) :
    IsRegHeptagon S a b c ∨ IsCenteredHexagon S a b c := by
  let VD := S.filter fun v => ∃ w ∈ S, dist v w = c
  have hVD_le : VD.card ≤ 7 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hS7
  by_cases h7 : VD.card = 7
  · left
    have hVD_eq : VD = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hVD_all : ∀ x ∈ S, ∃ w ∈ S, dist x w = c := fun x hx => by
      have hxVD : x ∈ VD := hVD_eq.symm ▸ hx
      exact (Finset.mem_filter.mp hxVD).2
    exact case_vd_seven hS7 ha hab hbc hD hVD_all
  · by_cases h6 : VD.card = 6
    · right
      exact case_vd_six hS7 ha hab hbc hD h6
    · exfalso
      have hVD5 : VD.card ≤ 5 := by omega
      exact case_vd_le_five hS7 ha hab hbc hD hVD5


-- Draft of Section 4: Erdos132FiniteRange + OMA.solution

end SevenThreeDist

namespace Erdos132FiniteRange

open SevenThreeDist

lemma even_card_dist_filter (A : Finset Pt) (d : ℝ) :
    Even (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
  let S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hcard : 2 ∣ S.card := by
    have hinv : ∀ p ∈ S, Prod.swap p ∈ S ∧ Prod.swap (Prod.swap p) = p ∧ Prod.swap p ≠ p := by
      intro p hp
      obtain ⟨hoff, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, ?_⟩, Prod.swap_swap p, ?_⟩
      · simpa [dist_comm] using hd
      · intro h; exact hne (congrArg Prod.fst h).symm
    -- Partition S into upper/lower via linear order on Pt? Simpler: strong induction on S.card!
    suffices ∀ n : ℕ, ∀ T : Finset (Pt × Pt), T.card = n →
        (∀ p ∈ T, Prod.swap p ∈ T ∧ Prod.swap p ≠ p) → Even T.card by
      exact even_iff_two_dvd.mp (this S.card S rfl (fun p hp => ⟨(hinv p hp).1, (hinv p hp).2.2⟩))
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTn hT
      by_cases hne : T.Nonempty
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨hsw, hsw_ne⟩ := hT p hp
        let T' := (T.erase p).erase (Prod.swap p)
        have hsw_in : Prod.swap p ∈ T.erase p := Finset.mem_erase.mpr ⟨hsw_ne, hsw⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : (T.erase p).card + 1 = T.card := Finset.card_erase_add_one hp
          have h2 : T'.card + 1 = (T.erase p).card := Finset.card_erase_add_one hsw_in
          omega
        have hT' : ∀ q ∈ T', Prod.swap q ∈ T' ∧ Prod.swap q ≠ q := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_erase.mp hq
          obtain ⟨hq3, hqT⟩ := Finset.mem_erase.mp hq2
          obtain ⟨hsqT, hsq_ne⟩ := hT q hqT
          refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsqT⟩⟩, hsq_ne⟩
          · intro h; exact hq3 (by simpa using congrArg Prod.swap h)
          · intro h; exact hq1 (by simpa using congrArg Prod.swap h)
        have hev' : Even T'.card := ih T'.card (by omega) T' rfl hT'
        rw [← hcard']
        exact hev'.add (even_two)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Even.zero
  exact even_iff_two_dvd.mpr hcard

lemma two_mul_pairMultiplicity (A : Finset Pt) (d : ℝ) :
    2 * pairMultiplicity A d = (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
  unfold pairMultiplicity
  obtain ⟨k, hk⟩ := even_card_dist_filter A d
  rw [hk]; omega

lemma one_le_pairMultiplicity {A : Finset Pt} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 1 ≤ pairMultiplicity A d := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  have hpos : 0 < (A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have h2 := two_mul_pairMultiplicity A (dist p.1 p.2)
  omega

lemma pairMultiplicity_mono {A B : Finset Pt} (hAB : A ⊆ B) (d : ℝ) :
    pairMultiplicity A d ≤ pairMultiplicity B d := by
  unfold pairMultiplicity
  apply Nat.div_le_div_right
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hoff, hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hAB h1, hAB h2, hne⟩, hd⟩

lemma sum_pairMultiplicity (A : Finset Pt) :
    2 * ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), pairMultiplicity A d = A.card * (A.card - 1) := by
  rw [Finset.mul_sum]
  have h1 : ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), 2 * pairMultiplicity A d =
      ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
        (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
    refine Finset.sum_congr rfl fun d _ => two_mul_pairMultiplicity A d
  rw [h1, ← Finset.card_eq_sum_card_image]
  rw [Finset.offDiag_card]
  have : A.card * A.card - A.card = A.card * (A.card - 1) := by
    cases A.card with
    | zero => simp
    | succ k => rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  exact this

lemma isRegHeptagon_mult {S : Finset Pt} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (h : IsRegHeptagon S a b c) :
    pairMultiplicity S a = 7 ∧ pairMultiplicity S b = 7 ∧ pairMultiplicity S c = 7 := by
  obtain ⟨p, O, R, hp_inj, hp_img, _, _, hs1, hs2, hs3, _⟩ := h
  let φ : ZMod 7 × ZMod 7 → Pt × Pt := fun q => (p q.1, p q.2)
  have hφ_inj : Function.Injective φ := fun q1 q2 hq =>
    Prod.ext (hp_inj (congrArg Prod.fst hq)) (hp_inj (congrArg Prod.snd hq))
  have hoff_eq : S.offDiag = (Finset.univ : Finset (ZMod 7)).offDiag.image φ := by
    rw [← hp_img]; ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and, φ]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩
      exact ⟨(i, j), fun h => hne (congrArg p h), rfl⟩
    · rintro ⟨⟨i, j⟩, hne, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hp_inj.ne hne⟩
  have hdist_val : ∀ i j : ZMod 7, i ≠ j →
      (dist (p i) (p j) = a ↔ j - i = 1 ∨ j - i = 6) ∧
      (dist (p i) (p j) = b ↔ j - i = 2 ∨ j - i = 5) ∧
      (dist (p i) (p j) = c ↔ j - i = 3 ∨ j - i = 4) := by
    intro i j hij
    have hcases : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
      have h7 : ∀ t : ZMod 7, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by decide
      rcases h7 (j - i) with ht | ht | ht | ht | ht | ht | ht
      · exact (hij (sub_eq_zero.mp ht).symm).elim
      all_goals simp [ht]
    have hval_a : j - i = 1 ∨ j - i = 6 → dist (p i) (p j) = a := by
      rintro (h1 | h6)
      · have hj : j = i + 1 := eq_add_of_sub_eq' h1; rw [hj]; exact hs1 i
      · have h6' : (6 : ZMod 7) = -1 := by decide
        have hi : i = j + 1 := eq_add_of_sub_eq' (show i - j = 1 by rw [h6'] at h6; linear_combination -h6)
        rw [hi, dist_comm]; exact hs1 j
    have hval_b : j - i = 2 ∨ j - i = 5 → dist (p i) (p j) = b := by
      rintro (h2 | h5)
      · have hj : j = i + 2 := eq_add_of_sub_eq' h2; rw [hj]; exact hs2 i
      · have h5' : (5 : ZMod 7) = -2 := by decide
        have hi : i = j + 2 := eq_add_of_sub_eq' (show i - j = 2 by rw [h5'] at h5; linear_combination -h5)
        rw [hi, dist_comm]; exact hs2 j
    have hval_c : j - i = 3 ∨ j - i = 4 → dist (p i) (p j) = c := by
      rintro (h3 | h4)
      · have hj : j = i + 3 := eq_add_of_sub_eq' h3; rw [hj]; exact hs3 i
      · have h4' : (4 : ZMod 7) = -3 := by decide
        have hi : i = j + 3 := eq_add_of_sub_eq' (show i - j = 3 by rw [h4'] at h4; linear_combination -h4)
        rw [hi, dist_comm]; exact hs3 j
    refine ⟨⟨fun hd => ?_, hval_a⟩, ⟨fun hd => ?_, hval_b⟩, ⟨fun hd => ?_, hval_c⟩⟩
    · rcases hcases with h | h | h | h | h | h
      · exact Or.inl h
      · have := hval_b (Or.inl h); linarith
      · have := hval_c (Or.inl h); linarith
      · have := hval_c (Or.inr h); linarith
      · have := hval_b (Or.inr h); linarith
      · exact Or.inr h
    · rcases hcases with h | h | h | h | h | h
      · have := hval_a (Or.inl h); linarith
      · exact Or.inl h
      · have := hval_c (Or.inl h); linarith
      · have := hval_c (Or.inr h); linarith
      · exact Or.inr h
      · have := hval_a (Or.inr h); linarith
    · rcases hcases with h | h | h | h | h | h
      · have := hval_a (Or.inl h); linarith
      · have := hval_b (Or.inl h); linarith
      · exact Or.inl h
      · exact Or.inr h
      · have := hval_b (Or.inr h); linarith
      · have := hval_a (Or.inr h); linarith
  have hcount : ∀ (d : ℝ) (P : ZMod 7 × ZMod 7 → Bool),
      (∀ q ∈ (Finset.univ : Finset (ZMod 7)).offDiag, dist (p q.1) (p q.2) = d ↔ P q = true) →
      (S.offDiag.filter (fun q => dist q.1 q.2 = d)).card =
        (@Finset.filter _ (fun q => P q = true) (fun q => inferInstanceAs (Decidable (P q = true)))
          (Finset.univ : Finset (ZMod 7)).offDiag).card := by
    intro d P hiff
    rw [hoff_eq, Finset.filter_image, Finset.card_image_of_injective _ hφ_inj]
    congr 1; ext q; simp only [Finset.mem_filter, φ]
    exact ⟨fun ⟨hq, hd⟩ => ⟨hq, (hiff q hq).mp hd⟩, fun ⟨hq, hp⟩ => ⟨hq, (hiff q hq).mpr hp⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold pairMultiplicity
    rw [hcount a (fun q => decide (q.2 - q.1 = 1 ∨ q.2 - q.1 = 6))
      (fun q hq => by simp [(hdist_val q.1 q.2 (Finset.mem_offDiag.mp hq).2.2).1])]
    decide
  · unfold pairMultiplicity
    rw [hcount b (fun q => decide (q.2 - q.1 = 2 ∨ q.2 - q.1 = 5))
      (fun q hq => by simp [(hdist_val q.1 q.2 (Finset.mem_offDiag.mp hq).2.2).2.1])]
    decide
  · unfold pairMultiplicity
    rw [hcount c (fun q => decide (q.2 - q.1 = 3 ∨ q.2 - q.1 = 4))
      (fun q hq => by simp [(hdist_val q.1 q.2 (Finset.mem_offDiag.mp hq).2.2).2.2])]
    decide

lemma isCenteredHexagon_mult {S : Finset Pt} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (h : IsCenteredHexagon S a b c) :
    pairMultiplicity S a = 12 ∧ pairMultiplicity S b = 6 ∧ pairMultiplicity S c = 3 := by
  obtain ⟨O, w, hw_inj, hO_not, hS_eq, hOw, hs1, hs2, hs3, _, _, _, _⟩ := h
  let f : Option (ZMod 6) → Pt := fun o => match o with | none => O | some i => w i
  have hf_inj : Function.Injective f := by
    rintro (none | i) (none | j) hij
    · rfl
    · exfalso; exact hO_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hij.symm⟩)
    · exfalso; exact hO_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩)
    · exact congrArg some (hw_inj hij)
  have hf_img : Finset.univ.image f = S := by
    rw [hS_eq]; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨none | i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  let φ : Option (ZMod 6) × Option (ZMod 6) → Pt × Pt := fun q => (f q.1, f q.2)
  have hφ_inj : Function.Injective φ := fun q1 q2 hq =>
    Prod.ext (hf_inj (congrArg Prod.fst hq)) (hf_inj (congrArg Prod.snd hq))
  have hoff_eq : S.offDiag = (Finset.univ : Finset (Option (ZMod 6))).offDiag.image φ := by
    rw [← hf_img]; ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and, φ]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩
      exact ⟨(i, j), fun h => hne (congrArg f h), rfl⟩
    · rintro ⟨⟨i, j⟩, hne, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hf_inj.ne hne⟩
  let Pa : Option (ZMod 6) × Option (ZMod 6) → Bool := fun q =>
    match q.1, q.2 with
    | none, some _ => true
    | some _, none => true
    | some i, some j => decide (j - i = 1 ∨ j - i = 5)
    | none, none => false
  let Pb : Option (ZMod 6) × Option (ZMod 6) → Bool := fun q =>
    match q.1, q.2 with
    | some i, some j => decide (j - i = 2 ∨ j - i = 4)
    | _, _ => false
  let Pc : Option (ZMod 6) × Option (ZMod 6) → Bool := fun q =>
    match q.1, q.2 with
    | some i, some j => decide (j - i = 3)
    | _, _ => false
  have hdist_iff : ∀ q ∈ (Finset.univ : Finset (Option (ZMod 6))).offDiag,
      (dist (f q.1) (f q.2) = a ↔ Pa q = true) ∧
      (dist (f q.1) (f q.2) = b ↔ Pb q = true) ∧
      (dist (f q.1) (f q.2) = c ↔ Pc q = true) := by
    rintro ⟨o1, o2⟩ hq
    have hne : o1 ≠ o2 := (Finset.mem_offDiag.mp hq).2.2
    rcases o1 with _ | i <;> rcases o2 with _ | j
    · exact (hne rfl).elim
    · simp only [f, Pa, Pb, Pc]
      have h1 := hOw j
      exact ⟨⟨fun _ => trivial, fun _ => h1⟩, ⟨fun h => by linarith, fun h => Bool.noConfusion h⟩,
        ⟨fun h => by linarith, fun h => Bool.noConfusion h⟩⟩
    · simp only [f, Pa, Pb, Pc]
      have h1 : dist (w i) O = a := by rw [dist_comm]; exact hOw i
      exact ⟨⟨fun _ => trivial, fun _ => h1⟩, ⟨fun h => by linarith, fun h => Bool.noConfusion h⟩,
        ⟨fun h => by linarith, fun h => Bool.noConfusion h⟩⟩
    · have hij : i ≠ j := fun h => hne (congrArg some h)
      simp only [f, Pa, Pb, Pc, decide_eq_true_eq]
      have hcases : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 := by
        have h6 : ∀ t : ZMod 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
        rcases h6 (j - i) with ht | ht | ht | ht | ht | ht
        · exact (hij (sub_eq_zero.mp ht).symm).elim
        all_goals simp [ht]
      have hva : j - i = 1 ∨ j - i = 5 → dist (w i) (w j) = a := by
        rintro (h1 | h5)
        · rw [eq_add_of_sub_eq' h1]; exact hs1 i
        · have h5' : (5 : ZMod 6) = -1 := by decide
          have hi : i = j + 1 := eq_add_of_sub_eq' (show i - j = 1 by rw [h5'] at h5; linear_combination -h5)
          rw [hi, dist_comm]; exact hs1 j
      have hvb : j - i = 2 ∨ j - i = 4 → dist (w i) (w j) = b := by
        rintro (h2 | h4)
        · rw [eq_add_of_sub_eq' h2]; exact hs2 i
        · have h4' : (4 : ZMod 6) = -2 := by decide
          have hi : i = j + 2 := eq_add_of_sub_eq' (show i - j = 2 by rw [h4'] at h4; linear_combination -h4)
          rw [hi, dist_comm]; exact hs2 j
      have hvc : j - i = 3 → dist (w i) (w j) = c := fun h3 => by
        rw [eq_add_of_sub_eq' h3]; exact hs3 i
      refine ⟨⟨fun hd => ?_, hva⟩, ⟨fun hd => ?_, hvb⟩, ⟨fun hd => ?_, hvc⟩⟩
      · rcases hcases with h | h | h | h | h
        · exact Or.inl h
        · have := hvb (Or.inl h); linarith
        · have := hvc h; linarith
        · have := hvb (Or.inr h); linarith
        · exact Or.inr h
      · rcases hcases with h | h | h | h | h
        · have := hva (Or.inl h); linarith
        · exact Or.inl h
        · have := hvc h; linarith
        · exact Or.inr h
        · have := hva (Or.inr h); linarith
      · rcases hcases with h | h | h | h | h
        · have := hva (Or.inl h); linarith
        · have := hvb (Or.inl h); linarith
        · exact h
        · have := hvb (Or.inr h); linarith
        · have := hva (Or.inr h); linarith
  have hcount : ∀ (d : ℝ) (P : Option (ZMod 6) × Option (ZMod 6) → Bool),
      (∀ q ∈ (Finset.univ : Finset (Option (ZMod 6))).offDiag, dist (f q.1) (f q.2) = d ↔ P q = true) →
      (S.offDiag.filter (fun q => dist q.1 q.2 = d)).card =
        (@Finset.filter _ (fun q => P q = true) (fun q => inferInstanceAs (Decidable (P q = true)))
          (Finset.univ : Finset (Option (ZMod 6))).offDiag).card := by
    intro d P hiff
    rw [hoff_eq, Finset.filter_image, Finset.card_image_of_injective _ hφ_inj]
    congr 1; ext q; simp only [Finset.mem_filter, φ]
    exact ⟨fun ⟨hq, hd⟩ => ⟨hq, (hiff q hq).mp hd⟩, fun ⟨hq, hp⟩ => ⟨hq, (hiff q hq).mpr hp⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold pairMultiplicity
    rw [hcount a Pa (fun q hq => (hdist_iff q hq).1)]
    decide
  · unfold pairMultiplicity
    rw [hcount b Pb (fun q hq => (hdist_iff q hq).2.1)]
    decide
  · unfold pairMultiplicity
    rw [hcount c Pc (fun q hq => (hdist_iff q hq).2.2)]
    decide

lemma regHeptagon_unique_completion {A : Finset Pt} {p q : Pt} {a b c : ℝ}
    (hpA : p ∈ A) (hqA : q ∈ A) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hSp : IsRegHeptagon (A.erase p) a b c)
    (hSq : IsRegHeptagon (A.erase q) a b c) : p = q := by
  by_contra hpq
  obtain ⟨u, Op, Rp, hu_inj, hu_img, hRp_pos, huR, hu1, hu2, hu3, hudet⟩ := hSp
  obtain ⟨v, Oq, Rq, hv_inj, hv_img, hRq_pos, hvR, hv1, hv2, hv3, _⟩ := hSq
  have hq_in_Sp : q ∈ Finset.univ.image u := by
    rw [hu_img]; exact Finset.mem_erase.mpr ⟨Ne.symm hpq, hqA⟩
  obtain ⟨k, _, huk⟩ := Finset.mem_image.mp hq_in_Sp
  have hu_in_Sq : ∀ j : ZMod 7, j ≠ k → u j ∈ Finset.univ.image v := by
    intro j hjk
    have hjSp : u j ∈ A.erase p := by rw [← hu_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hv_img]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_erase hjSp⟩
    intro heq; exact hjk (hu_inj (heq.trans huk.symm))
  have hv_on_Oq : ∀ y ∈ Finset.univ.image v, dist y Oq = Rq := by
    intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hvR i
  have hdet_k : det2 (u (k + 2) - u (k + 1)) (u (k + 3) - u (k + 1)) ≠ 0 := by
    have h := hudet (k + 1)
    rw [show (k + 1) + 1 = k + 2 by ring, show (k + 1) + 2 = k + 3 by ring] at h
    exact h.ne'
  have hk1 : k + 1 ≠ k := fun h => by
    have h0 : (1 : ZMod 7) = 0 := by simpa using congrArg (· - k) h
    exact absurd h0 (by decide)
  have hk2 : k + 2 ≠ k := fun h => by
    have h0 : (2 : ZMod 7) = 0 := by simpa using congrArg (· - k) h
    exact absurd h0 (by decide)
  have hk3 : k + 3 ≠ k := fun h => by
    have h0 : (3 : ZMod 7) = 0 := by simpa using congrArg (· - k) h
    exact absurd h0 (by decide)
  obtain ⟨hO_eq, hR_eq⟩ := circle_unique_of_det2_ne_zero hdet_k
    (huR (k + 1)) (huR (k + 2)) (huR (k + 3))
    (hv_on_Oq _ (hu_in_Sq _ hk1)) (hv_on_Oq _ (hu_in_Sq _ hk2)) (hv_on_Oq _ (hu_in_Sq _ hk3))
  have hp_in_Sq : p ∈ Finset.univ.image v := by
    rw [hv_img]; exact Finset.mem_erase.mpr ⟨hpq, hpA⟩
  have hp_on_Op : dist p Op = Rp := by rw [hO_eq, hR_eq]; exact hv_on_Oq p hp_in_Sq
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_in_Sq (k + 1) hk1)
  have hnb1 : v (i0 + 1) ∈ A.erase q ∧ dist (u (k + 1)) (v (i0 + 1)) = a :=
    ⟨by rw [← hv_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [← hi0]; exact hv1 i0⟩
  have hnb2 : v (i0 - 1) ∈ A.erase q ∧ dist (u (k + 1)) (v (i0 - 1)) = a := by
    refine ⟨by rw [← hv_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [← hi0, dist_comm]
    have := hv1 (i0 - 1); rwa [sub_add_cancel] at this
  have hnb_ne : v (i0 + 1) ≠ v (i0 - 1) := hv_inj.ne (fun h => by
    have h0 : (2 : ZMod 7) = 0 := by
      have := congrArg (· - (i0 - 1)) h
      have e1 : i0 + 1 - (i0 - 1) = (2 : ZMod 7) := by ring
      simpa [e1] using this
    exact absurd h0 (by decide))
  have hdist_u_a : ∀ j : ZMod 7, j ≠ k → dist (u (k + 1)) (u j) = a → j = k + 2 := by
    intro j hjk hd
    have h7 : ∀ t : ZMod 7, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by decide
    rcases h7 (j - (k + 1)) with ht | ht | ht | ht | ht | ht | ht
    · have hj : j = k + 1 := sub_eq_zero.mp ht
      rw [hj, dist_self] at hd; linarith
    · exact eq_add_of_sub_eq' ht |>.trans (by ring)
    · have hj : j = (k + 1) + 2 := eq_add_of_sub_eq' ht
      rw [hj, hu2] at hd; linarith
    · have hj : j = (k + 1) + 3 := eq_add_of_sub_eq' ht
      rw [hj, hu3] at hd; linarith
    · have h4' : (4 : ZMod 7) = -3 := by decide
      have hk1j : k + 1 = j + 3 := eq_add_of_sub_eq' (show (k + 1) - j = 3 by rw [h4'] at ht; linear_combination -ht)
      rw [hk1j, dist_comm, hu3] at hd; linarith
    · have h5' : (5 : ZMod 7) = -2 := by decide
      have hk1j : k + 1 = j + 2 := eq_add_of_sub_eq' (show (k + 1) - j = 2 by rw [h5'] at ht; linear_combination -ht)
      rw [hk1j, dist_comm, hu2] at hd; linarith
    · exfalso; apply hjk
      have h6' : (6 : ZMod 7) = -1 := by decide
      rw [h6'] at ht; linear_combination ht
  have hmem_or_p : ∀ y ∈ A.erase q, dist (u (k + 1)) y = a → y = p ∨ y = u (k + 2) := by
    intro y hy hd
    by_cases hyp : y = p
    · exact Or.inl hyp
    · right
      have hySp : y ∈ Finset.univ.image u := by
        rw [hu_img]; exact Finset.mem_erase.mpr ⟨hyp, Finset.mem_of_mem_erase hy⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hySp
      have hjk : j ≠ k := fun h => (Finset.mem_erase.mp hy).1 (by rw [h, huk])
      rw [hdist_u_a j hjk hd]
  have hp_dist : dist p (u (k + 1)) = a := by
    rw [dist_comm]
    rcases hmem_or_p _ hnb1.1 hnb1.2 with h1 | h1
    · rw [← h1]; exact hnb1.2
    · rcases hmem_or_p _ hnb2.1 hnb2.2 with h2 | h2
      · rw [← h2]; exact hnb2.2
      · exact (hnb_ne (h1.trans h2.symm)).elim
  -- Now p, q, u (k+2) are THREE distinct points at distance (Rp, a) from (Op, u (k+1))!
  have hOp_ne : Op ≠ u (k + 1) := fun h => by
    have := huR (k + 1); rw [← h, dist_self] at this; linarith
  have hq_ne_u2 : q ≠ u (k + 2) := by rw [← huk]; exact hu_inj.ne (fun h => by
    have h0 : (2 : ZMod 7) = 0 := by simpa using congrArg (· - k) h.symm
    exact absurd h0 (by decide))
  have hp_ne_u2 : p ≠ u (k + 2) := fun h => by
    have hm : u (k + 2) ∈ A.erase p := by rw [← hu_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.mem_erase.mp hm).1 h.symm
  have hq_dist : dist q (u (k + 1)) = a := by rw [← huk]; exact hu1 k
  have hu2_dist : dist (u (k + 2)) (u (k + 1)) = a := by
    rw [dist_comm, show k + 2 = (k + 1) + 1 by ring]; exact hu1 (k + 1)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (finrank_euclideanSpace_fin (n := 2)) hOp_ne hq_ne_u2
      (huk ▸ huR k) (huR (k + 2)) hp_on_Op hq_dist hu2_dist hp_dist with h | h
  · exact hpq h
  · exact hp_ne_u2 h

lemma centeredHexagon_no_eighth {S : Finset Pt} {p : Pt} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hS : IsCenteredHexagon S a b c) (_hpS : p ∉ S)
    (hpD : ∀ y ∈ S, dist p y = a ∨ dist p y = b ∨ dist p y = c) : False := by
  obtain ⟨O, w, _, _, hS_eq, hOw, hs1, _, _, hb3, hc2a, hopp, hsum⟩ := hS
  have hOS : O ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self _ _
  have hwS : ∀ i : ZMod 6, w i ∈ S := fun i => by
    rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let v := p - O
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hwi2 : ∀ i : ZMod 6, dot2 (w i - O) (w i - O) = a ^ 2 := fun i => by
    rw [dot2_sub_norm_sq, dist_comm, hOw i]
  have hpw_sq : ∀ i : ZMod 6, dist p (w i) ^ 2 = dot2 v v - 2 * dot2 v (w i - O) + a ^ 2 := by
    intro i
    have hsub : p - w i = v - (w i - O) := by dsimp [v]; abel
    rw [← dot2_sub_norm_sq, hsub]
    have hexp : dot2 (v - (w i - O)) (v - (w i - O)) =
        dot2 v v - 2 * dot2 v (w i - O) + dot2 (w i - O) (w i - O) := by
      simp only [dot2, PiLp.sub_apply]; ring
    rw [hexp, hwi2 i]
  have hdot_opp : ∀ i : ZMod 6, dot2 v (w (i + 3) - O) = -dot2 v (w i - O) := by
    intro i; rw [hopp i]; simp only [dot2, PiLp.neg_apply]; ring
  have hval_sq : ∀ i : ZMod 6,
      dist p (w i) ^ 2 = a ^ 2 ∨ dist p (w i) ^ 2 = 3 * a ^ 2 ∨ dist p (w i) ^ 2 = 4 * a ^ 2 := by
    intro i
    rcases hpD (w i) (hwS i) with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h, hb3]))
    · exact Or.inr (Or.inr (by rw [h, hc2a]; ring))
  rcases hpD O hOS with hOa | hOb | hOc
  · -- dist p O = a => dot2 v v = a^2 => 2 * dot2 v (w i - O) in {a^2, -a^2, -2*a^2}
    -- Opposite pair forces 2 * dot2 v (w i - O) in {a^2, -a^2} (cannot be -2*a^2 since +2*a^2 not allowed!)
    have hvv : dot2 v v = a ^ 2 := by rw [dot2_sub_norm_sq, hOa]
    have hpm : ∀ i : ZMod 6, 2 * dot2 v (w i - O) = a ^ 2 ∨ 2 * dot2 v (w i - O) = -a ^ 2 := by
      intro i
      have h1 := hpw_sq i
      have h2 := hpw_sq (i + 3)
      rw [hdot_opp i, hvv] at h2; rw [hvv] at h1
      rcases hval_sq i with d1 | d1 | d1 <;> rcases hval_sq (i + 3) with d2 | d2 | d2
      all_goals try (exfalso; nlinarith [ha2])
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hlin : dot2 v (w 1 - O) = dot2 v (w 0 - O) + dot2 v (w 2 - O) := by
      have h := hsum 0
      change w 1 - O = (w 0 - O) + (w 2 - O) at h
      rw [h]; simp only [dot2, PiLp.add_apply]; ring
    rcases hpm 0 with c0 | c0 <;> rcases hpm 1 with c1 | c1 <;> rcases hpm 2 with c2 | c2 <;>
      nlinarith [ha2]
  · -- dist p O = b => dot2 v v = 3*a^2 => 2 * dot2 v (w i - O) in {0, a^2, 3*a^2} => MUST be 0!
    have hvv : dot2 v v = 3 * a ^ 2 := by rw [dot2_sub_norm_sq, hOb, hb3]
    have hzero : ∀ i : ZMod 6, dot2 v (w i - O) = 0 := by
      intro i
      have h1 := hpw_sq i
      have h2 := hpw_sq (i + 3)
      rw [hdot_opp i, hvv] at h2; rw [hvv] at h1
      rcases hval_sq i with d1 | d1 | d1 <;> rcases hval_sq (i + 3) with d2 | d2 | d2 <;>
        nlinarith [ha2]
    have hdet01 : det2 (w 0 - O) (w 1 - O) ≠ 0 := by
      have hL := lagrange_r2 (w 0 - O) (w 1 - O)
      have hd01 : 2 * dot2 (w 0 - O) (w 1 - O) = a ^ 2 := by
        have hsub : w 0 - w 1 = (w 0 - O) - (w 1 - O) := by abel
        have hsq : dist (w 0) (w 1) ^ 2 = dot2 (w 0 - O) (w 0 - O) - 2 * dot2 (w 0 - O) (w 1 - O) +
            dot2 (w 1 - O) (w 1 - O) := by
          rw [← dot2_sub_norm_sq, hsub]; simp only [dot2, PiLp.sub_apply]; ring
        have hs01 : dist (w 0) (w 1) = a := by simpa using hs1 0
        rw [hs01, hwi2 0, hwi2 1] at hsq; linarith
      rw [hwi2 0, hwi2 1] at hL
      intro h0; rw [h0] at hL; nlinarith [ha2, hd01]
    have hv0 : v = 0 := det2_linear_zero hdet01 (hzero 0) (hzero 1)
    rw [hv0] at hvv; simp [dot2] at hvv; linarith
  · -- dist p O = c => dot2 v v = 4*a^2 => 2 * dot2 v (w i - O) >= a^2 > 0 for both 0 and 3!
    have hvv : dot2 v v = 4 * a ^ 2 := by rw [dot2_sub_norm_sq, hOc, hc2a]; ring
    have hpos : ∀ i : ZMod 6, a ^ 2 ≤ 2 * dot2 v (w i - O) := by
      intro i
      have h1 := hpw_sq i; rw [hvv] at h1
      rcases hval_sq i with d1 | d1 | d1 <;> linarith
    have h0 := hpos 0
    have h3 := hpos 3
    have hopp0 : dot2 v (w 3 - O) = -dot2 v (w 0 - O) := by simpa using hdot_opp 0
    linarith

lemma sort_three_reals {S : Finset ℝ} (hS : S.card = 3) (hpos : ∀ d ∈ S, 0 < d) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have h3 : ∃ a b c : ℝ, a < b ∧ b < c ∧ ({x, y, z} : Finset ℝ) = {a, b, c} := by
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact ⟨x, y, z, h1, h3, rfl⟩
    · exact ⟨x, z, y, h2, h3, by ext w; simp; tauto⟩
    · exact (not_lt_of_gt (h1.trans h3) h2).elim
    · exact ⟨z, x, y, h2, h1, by ext w; simp; tauto⟩
    · exact ⟨y, x, z, h1, h2, by ext w; simp; tauto⟩
    · exact (not_lt_of_gt (h3.trans h1) h2).elim
    · exact ⟨y, z, x, h3, h2, by ext w; simp; tauto⟩
    · exact ⟨z, y, x, h3, h1, by ext w; simp; tauto⟩
  obtain ⟨a, b, c, hab, hbc, heq⟩ := h3
  exact ⟨a, b, c, hpos a (by rw [heq]; simp), hab, hbc, heq⟩

lemma case_seven (A : Finset Pt) (hA7 : A.card = 7)
    (hD_le : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 3) :
    2 ≤ (rareDistances A).card := by
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  have hD_gt2 : ¬(D.card ≤ 2) := fun h2 => by
    have := (Erdos132R1H1R2H1.part1 A (by omega) h2).1
    omega
  have hD3 : D.card = 3 := by omega
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp huv).2.2
  obtain ⟨a, b, c, ha, hab, hbc, hDeq⟩ := sort_three_reals hD3 hpos
  have hD_mem : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = a ∨ dist u v = b ∨ dist u v = c := by
    intro u hu v hv huv
    have hm : dist u v ∈ D := Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
    rw [hDeq] at hm; simpa using hm
  have hc_real : ∃ u ∈ A, ∃ v ∈ A, dist u v = c := by
    have hcD : c ∈ D := by rw [hDeq]; simp
    obtain ⟨⟨u, v⟩, huv, hduv⟩ := Finset.mem_image.mp hcD
    exact ⟨u, (Finset.mem_offDiag.mp huv).1, v, (Finset.mem_offDiag.mp huv).2.1, hduv⟩
  have hmemD : ∀ x : ℝ, x = a ∨ x = b ∨ x = c → x ∈ D := by
    intro x hx; rw [hDeq]; rcases hx with rfl | rfl | rfl <;> simp
  rcases classify_seven_three_dist hA7 ha hab hbc hD_mem hc_real with hReg | hHex
  · obtain ⟨hma, hmb, _⟩ := isRegHeptagon_mult hab hbc hReg
    have haR : a ∈ rareDistances A := Finset.mem_filter.mpr ⟨hmemD a (Or.inl rfl), by omega, by omega⟩
    have hbR : b ∈ rareDistances A := Finset.mem_filter.mpr ⟨hmemD b (Or.inr (Or.inl rfl)), by omega, by omega⟩
    have hsub : ({a, b} : Finset ℝ) ⊆ rareDistances A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab.ne
    exact h2 ▸ Finset.card_le_card hsub
  · obtain ⟨_, hmb, hmc⟩ := isCenteredHexagon_mult hab hbc hHex
    have hbR : b ∈ rareDistances A := Finset.mem_filter.mpr ⟨hmemD b (Or.inr (Or.inl rfl)), by omega, by omega⟩
    have hcR : c ∈ rareDistances A := Finset.mem_filter.mpr ⟨hmemD c (Or.inr (Or.inr rfl)), by omega, by omega⟩
    have hsub : ({b, c} : Finset ℝ) ⊆ rareDistances A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({b, c} : Finset ℝ).card = 2 := Finset.card_pair hbc.ne
    exact h2 ▸ Finset.card_le_card hsub

lemma case_eight_three (A : Finset Pt) (hA8 : A.card = 8)
    (hD3 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3) : False := by
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp huv).2.2
  obtain ⟨a, b, c, ha, hab, hbc, hDeq⟩ := sort_three_reals hD3 hpos
  have hD_mem : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = a ∨ dist u v = b ∨ dist u v = c := by
    intro u hu v hv huv
    have hm : dist u v ∈ D := Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
    rw [hDeq] at hm; simpa using hm
  have herase_reg : ∀ p ∈ A, IsRegHeptagon (A.erase p) a b c := by
    intro p hpA
    have h7 : (A.erase p).card = 7 := by rw [Finset.card_erase_of_mem hpA, hA8]
    have hsubD : (A.erase p).offDiag.image (fun q => dist q.1 q.2) ⊆ D := by
      intro d hd; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hv, hne⟩, rfl⟩
    have hcard_eq : ((A.erase p).offDiag.image (fun q => dist q.1 q.2)).card = 3 := by
      have hle := (Finset.card_le_card hsubD).trans_eq hD3
      have hgt2 : ¬(((A.erase p).offDiag.image (fun q => dist q.1 q.2)).card ≤ 2) := fun h2 => by
        have := (Erdos132R1H1R2H1.part1 (A.erase p) (by omega) h2).1; omega
      omega
    have hEqD : (A.erase p).offDiag.image (fun q => dist q.1 q.2) = D :=
      Finset.eq_of_subset_of_card_le hsubD (by omega)
    have hc_real : ∃ u ∈ A.erase p, ∃ v ∈ A.erase p, dist u v = c := by
      have hcD : c ∈ (A.erase p).offDiag.image (fun q => dist q.1 q.2) := by rw [hEqD, hDeq]; simp
      obtain ⟨⟨u, v⟩, huv, hduv⟩ := Finset.mem_image.mp hcD
      exact ⟨u, (Finset.mem_offDiag.mp huv).1, v, (Finset.mem_offDiag.mp huv).2.1, hduv⟩
    rcases classify_seven_three_dist h7 ha hab hbc
        (fun u hu v hv huv => hD_mem u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv)
        hc_real with hReg | hHex
    · exact hReg
    · exfalso
      exact centeredHexagon_no_eighth ha hab hbc hHex (Finset.notMem_erase p A)
        (fun y hy => hD_mem p hpA y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
  obtain ⟨p, hpA, q, hqA, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  exact hpq (regHeptagon_unique_completion hpA hqA ha hab hbc (herase_reg p hpA) (herase_reg q hqA))

lemma case_eight_four (A : Finset Pt) (hA8 : A.card = 8)
    (hD4 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 4) :
    2 ≤ (rareDistances A).card := by
  by_contra hlt
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  set dmax := D.max' hne
  have hdmax_mem : dmax ∈ D := D.max'_mem hne
  have hdmax_le : ∀ e ∈ D, e ≤ dmax := fun e he => D.le_max' e he
  have hmult_max_le : pairMultiplicity A dmax ≤ 8 := by
    have := hopf_pannwitz_mult A dmax hdmax_mem hdmax_le; omega
  have hmult_max_ge : 1 ≤ pairMultiplicity A dmax := one_le_pairMultiplicity hdmax_mem
  have hdmax_rare : dmax ∈ rareDistances A :=
    Finset.mem_filter.mpr ⟨hdmax_mem, hmult_max_ge, by omega⟩
  have hrare_eq : rareDistances A = {dmax} := by
    have hcard1 : (rareDistances A).card = 1 := by
      have hpos : 0 < (rareDistances A).card := Finset.card_pos.mpr ⟨dmax, hdmax_rare⟩
      omega
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hdmax_rare, fun y hy => by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz, Finset.mem_singleton] at hy hdmax_rare
      exact hy.trans hdmax_rare.symm⟩
  -- Every distance d in D.erase dmax has pairMultiplicity >= 9!
  have hge9 : ∀ d ∈ D.erase dmax, 9 ≤ pairMultiplicity A d := by
    intro d hd
    by_contra hlt9
    have hdD : d ∈ D := Finset.mem_of_mem_erase hd
    have hne_d : d ≠ dmax := Finset.ne_of_mem_erase hd
    have hdr : d ∈ rareDistances A :=
      Finset.mem_filter.mpr ⟨hdD, one_le_pairMultiplicity hdD, by omega⟩
    rw [hrare_eq, Finset.mem_singleton] at hdr
    exact hne_d hdr
  have hE3 : (D.erase dmax).card = 3 := by rw [Finset.card_erase_of_mem hdmax_mem, hD4]
  have hposE : ∀ d ∈ D.erase dmax, 0 < d := by
    intro d hd; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hd)
    exact dist_pos.mpr (Finset.mem_offDiag.mp huv).2.2
  obtain ⟨a, b, c, ha, hab, hbc, hEeq⟩ := sort_three_reals hE3 hposE
  have hsum28 : ∑ d ∈ D, pairMultiplicity A d = 28 := by
    have h := sum_pairMultiplicity A
    rw [hA8] at h
    change 2 * ∑ d ∈ D, pairMultiplicity A d = 8 * (8 - 1) at h
    omega
  have hsum_split : pairMultiplicity A dmax + (pairMultiplicity A a + pairMultiplicity A b + pairMultiplicity A c) = 28 := by
    rw [← Finset.add_sum_erase D _ hdmax_mem, hEeq] at hsum28
    have h1 : ∑ d ∈ ({a, b, c} : Finset ℝ), pairMultiplicity A d =
        pairMultiplicity A a + pairMultiplicity A b + pairMultiplicity A c := by
      rw [Finset.sum_insert (by simp [hab.ne, (hab.trans hbc).ne]),
        Finset.sum_insert (by simp [hbc.ne]), Finset.sum_singleton]
      ring
    linarith
  have hma9 : 9 ≤ pairMultiplicity A a := hge9 a (by rw [hEeq]; simp)
  have hmb9 : 9 ≤ pairMultiplicity A b := hge9 b (by rw [hEeq]; simp)
  have hmc9 : 9 ≤ pairMultiplicity A c := hge9 c (by rw [hEeq]; simp)
  have hmd1 : pairMultiplicity A dmax = 1 := by omega
  have hma_eq : pairMultiplicity A a = 9 := by omega
  -- Unique diametral pair {p, q}!
  obtain ⟨⟨p, q⟩, hpq_off, hpq_dist⟩ := Finset.mem_image.mp hdmax_mem
  obtain ⟨hpA, hqA, hpq⟩ := Finset.mem_offDiag.mp hpq_off
  have hfilt_card : (A.offDiag.filter (fun r => dist r.1 r.2 = dmax)).card = 2 := by
    rw [← two_mul_pairMultiplicity A dmax, hmd1]
  have hfilt_eq : A.offDiag.filter (fun r => dist r.1 r.2 = dmax) = {(p, q), (q, p)} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hpq_off, hpq_dist⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hqA, hpA, hpq.symm⟩, by rwa [dist_comm]⟩
    · rw [hfilt_card, Finset.card_pair (fun h => hpq (congrArg Prod.fst h))]
  -- Therefore for both x = p and x = q, A.erase x has no pair at distance dmax!
  have herase_reg : ∀ x : Pt, (x = p ∨ x = q) → IsRegHeptagon (A.erase x) a b c := by
    intro x hx
    have hxA : x ∈ A := by rcases hx with rfl | rfl <;> assumption
    have h7 : (A.erase x).card = 7 := by rw [Finset.card_erase_of_mem hxA, hA8]
    have hno_max : ∀ u ∈ A.erase x, ∀ v ∈ A.erase x, u ≠ v → dist u v ≠ dmax := by
      intro u hu v hv huv hduv
      have hmem : (u, v) ∈ A.offDiag.filter (fun r => dist r.1 r.2 = dmax) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hv, huv⟩, hduv⟩
      rw [hfilt_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with heq | heq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases hx with rfl | rfl
        · exact (Finset.mem_erase.mp hu).1 rfl
        · exact (Finset.mem_erase.mp hv).1 rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases hx with rfl | rfl
        · exact (Finset.mem_erase.mp hv).1 rfl
        · exact (Finset.mem_erase.mp hu).1 rfl
    have hsubE : (A.erase x).offDiag.image (fun r => dist r.1 r.2) ⊆ D.erase dmax := by
      intro d hd; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
      exact Finset.mem_erase.mpr ⟨hno_max u hu v hv hne,
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr
          ⟨Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hv, hne⟩, rfl⟩⟩
    have hcard_eq : ((A.erase x).offDiag.image (fun r => dist r.1 r.2)).card = 3 := by
      have hle := (Finset.card_le_card hsubE).trans_eq hE3
      have hgt2 : ¬(((A.erase x).offDiag.image (fun r => dist r.1 r.2)).card ≤ 2) := fun h2 => by
        have := (Erdos132R1H1R2H1.part1 (A.erase x) (by omega) h2).1; omega
      omega
    have hEqE : (A.erase x).offDiag.image (fun r => dist r.1 r.2) = D.erase dmax :=
      Finset.eq_of_subset_of_card_le hsubE (by omega)
    have hDx : ∀ u ∈ A.erase x, ∀ v ∈ A.erase x, u ≠ v →
        dist u v = a ∨ dist u v = b ∨ dist u v = c := by
      intro u hu v hv huv
      have hm : dist u v ∈ D.erase dmax := by
        rw [← hEqE]; exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
      rw [hEeq] at hm; simpa using hm
    have hc_real : ∃ u ∈ A.erase x, ∃ v ∈ A.erase x, dist u v = c := by
      have hcE : c ∈ (A.erase x).offDiag.image (fun r => dist r.1 r.2) := by rw [hEqE, hEeq]; simp
      obtain ⟨⟨u, v⟩, huv, hduv⟩ := Finset.mem_image.mp hcE
      exact ⟨u, (Finset.mem_offDiag.mp huv).1, v, (Finset.mem_offDiag.mp huv).2.1, hduv⟩
    rcases classify_seven_three_dist h7 ha hab hbc hDx hc_real with hReg | hHex
    · exact hReg
    · exfalso
      have h12 := (isCenteredHexagon_mult hab hbc hHex).1
      have hle_a := pairMultiplicity_mono (Finset.erase_subset x A) a
      omega
  exact hpq (regHeptagon_unique_completion hpA hqA ha hab hbc
    (herase_reg p (Or.inl rfl)) (herase_reg q (Or.inr rfl)))

end Erdos132FiniteRange

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H4_R1.H1 := by
  intro A h5 h8 hD
  have hcases : A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 := by omega
  rcases hcases with h | h | h | h
  · have hD2 : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 2 := by rw [h] at hD; omega
    exact (Erdos132R1H1R2H1.part1 A h5 hD2).2.ge
  · exact Erdos132R1H1R2H1.part2 A h
  · have hD3 : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 3 := by rw [h] at hD; omega
    exact Erdos132FiniteRange.case_seven A h hD3
  · set D := A.offDiag.image (fun p => dist p.1 p.2)
    have hD4 : D.card ≤ 4 := by
      change D.card ≤ A.card / 2 at hD
      rw [h] at hD; omega
    by_cases h2 : D.card ≤ 2
    · have := (Erdos132R1H1R2H1.part1 A h5 h2).1; omega
    · by_cases h3 : D.card = 3
      · exact (Erdos132FiniteRange.case_eight_three A h h3).elim
      · exact Erdos132FiniteRange.case_eight_four A h (show D.card = 4 by omega)

