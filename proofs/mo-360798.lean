import OMAStatements.S_mo_360798
import Mathlib

open OMA.S_mo_360798

namespace OMA.P_mo_360798

def height (m : Rat) (D : DivClass) : Rat := D.2 - m * D.1

lemma cone (m : Rat) (D : DivClass) :
    InCone classF (ray m) D ↔ 0 ≤ D.1 ∧ 0 ≤ height m D := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simpa [height, classAdd, classScale, classF, ray, mul_comm b m] using And.intro hb ha
  · rintro ⟨hx, hy⟩
    refine ⟨height m D, D.1, hy, hx, Prod.ext ?_ ?_⟩
    · simp [classAdd, classScale, classF, ray]
    · simp [height, classAdd, classScale, classF, ray]
      ring

lemma strictCone (m : Rat) (D : DivClass) :
    InStrictCone classF (ray m) D ↔ 0 < D.1 ∧ 0 < height m D := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simpa [height, classAdd, classScale, classF, ray, mul_comm b m] using And.intro hb ha
  · rintro ⟨hx, hy⟩
    refine ⟨height m D, D.1, hy, hx, Prod.ext ?_ ?_⟩
    · simp [classAdd, classScale, classF, ray]
    · simp [height, classAdd, classScale, classF, ray]
      ring

lemma pairFiber (d : Rat) (D : DivClass) : inter d D classF = 2 * D.1 := by
  simp [inter, classF]

lemma pairRay (d m : Rat) (D : DivClass) :
    inter d D (ray m) = 2 * height (dualSlope d m) D := by
  simp [inter, ray, height, dualSlope]
  ring

lemma pairSum (d m a b : Rat) (D : DivClass) :
    inter d D (classAdd (classScale a classF) (classScale b (ray m))) =
      a * inter d D classF + b * inter d D (ray m) := by
  simp [inter, classAdd, classScale, classF, ray]
  ring

lemma fiberMem (m : Rat) : InCone classF (ray m) classF := by
  rw [cone]
  norm_num [classF, height]

lemma rayMem (m : Rat) : InCone classF (ray m) (ray m) := by
  rw [cone]
  norm_num [ray, height]

lemma dual (d m : Rat) (D : DivClass) :
    DualCone d (InCone classF (ray m)) D ↔ InCone classF (ray (dualSlope d m)) D := by
  rw [cone]
  constructor
  · intro h
    have hf := h _ (fiberMem m)
    have hr := h _ (rayMem m)
    rw [pairFiber] at hf
    rw [pairRay] at hr
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩ E ⟨a, b, ha, hb, rfl⟩
    rw [pairSum, pairFiber, pairRay]
    positivity

lemma strictDual (d m : Rat) (D : DivClass) :
    StrictDualCone d (InCone classF (ray m)) D ↔
      InStrictCone classF (ray (dualSlope d m)) D := by
  rw [strictCone]
  constructor
  · intro h
    have hf := h _ (fiberMem m) (by norm_num [classF])
    have hr := h _ (rayMem m) (by norm_num [ray])
    rw [pairFiber] at hf
    rw [pairRay] at hr
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩ E ⟨a, b, ha, hb, rfl⟩ hne
    rw [pairSum, pairFiber, pairRay]
    rcases ha.eq_or_lt with he | hp
    · have hbp : 0 < b := by
        rcases hb.eq_or_lt with hbz | hbp
        · exact False.elim (hne (by simp [← he, ← hbz, classAdd, classScale]))
        · exact hbp
      rw [← he, zero_mul, zero_add]
      positivity
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

lemma lightPair (d : Rat) (A B : DivClass) :
    inter d A B = 2 * (A.1 * height (-(d / 4)) B + B.1 * height (-(d / 4)) A) := by
  unfold inter height
  ring

lemma lightSelf (d : Rat) (D : DivClass) :
    selfInter d D = 4 * D.1 * height (-(d / 4)) D := by
  rw [selfInter, lightPair]
  ring

lemma light (d : Rat) (D : DivClass) : PosCone d D ↔ InCone classF (ray (-(d / 4))) D := by
  rw [PosCone, cone, pairFiber, pairRay, lightSelf]
  have he : height (dualSlope d (1 - d / 4)) D = height (-(d / 4)) D + D.1 := by
    unfold height dualSlope
    ring
  rw [he]
  constructor
  · rintro ⟨hf, hr, hs⟩
    have hx : 0 ≤ D.1 := by linarith
    refine ⟨hx, ?_⟩
    rcases hx.eq_or_lt with hz | hp
    · rw [← hz] at hr
      linarith
    · exact nonneg_of_mul_nonneg_right hs (by positivity)
  · rintro ⟨hx, hy⟩
    exact ⟨by positivity, by positivity, by positivity⟩

lemma lightDual (d : Rat) (D : DivClass) : DualCone d (PosCone d) D ↔ PosCone d D := by
  have h : PosCone d = InCone classF (ray (-(d / 4))) :=
    funext fun E => propext (light d E)
  rw [h, dual]
  have hs : dualSlope d (-(d / 4)) = -(d / 4) := by unfold dualSlope; ring
  rw [hs]

lemma scaled (c m : Rat) (hc : 0 < c) :
    InCone classF (classScale c (ray m)) = InCone classF (ray m) := by
  funext D
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b * c, ha, by positivity, Prod.ext ?_ ?_⟩ <;>
      simp [classAdd, classScale, ray, mul_assoc]
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hbc : b / c * c = b := div_mul_cancel₀ b hc.ne'
    refine ⟨a, b / c, ha, by positivity, Prod.ext ?_ ?_⟩ <;>
      simp [classAdd, classScale, ray, ← mul_assoc, hbc]

lemma slope (d : Rat) (A B : DivClass) (hx : 0 < B.1) :
    inter d A B = 2 * B.1 * height (dualSlope d (B.2 / B.1)) A := by
  have he : B = classScale B.1 (ray (B.2 / B.1)) := by
    apply Prod.ext
    · simp [classScale, ray]
    · simp only [classScale, ray]
      rw [mul_comm B.1, div_mul_cancel₀ _ hx.ne']
  calc
    inter d A B = B.1 * inter d A (ray (B.2 / B.1)) := by
      conv_lhs => rw [he]
      simp [inter, classScale, ray]
      ring
    _ = _ := by rw [pairRay]; ring

lemma negHeight (d : Rat) (D : DivClass) (hx : 0 < D.1) (hn : selfInter d D < 0) :
    height (-(d / 4)) D < 0 := by
  rw [lightSelf] at hn
  exact neg_of_mul_neg_right hn (by positivity)

lemma anti (d m : Rat) :
    (DualCone d (InCone classF (ray m)) classAntiK ↔ -(d / 2) ≤ m) ∧
    (StrictDualCone d (InCone classF (ray m)) classAntiK ↔ -(d / 2) < m) := by
  rw [dual, strictDual, cone, strictCone]
  simp [height, classAntiK, dualSlope]
  constructor <;> constructor <;> intro h <;> linarith

lemma doubleFiber (d : Rat) (D : DivClass) (hf : 0 < inter d D classF)
    (hs : selfInter d D = 0) :
    D = classScale D.1 (ray (-(d / 4))) ∧ InCone classF D = PosCone d := by
  rw [pairFiber] at hf
  have hx : 0 < D.1 := by linarith
  rw [lightSelf] at hs
  have hy : height (-(d / 4)) D = 0 := (mul_eq_zero.mp hs).resolve_left (by positivity)
  have he : D = classScale D.1 (ray (-(d / 4))) := by
    refine Prod.ext (by simp [classScale, ray]) ?_
    simp only [classScale, ray]
    unfold height at hy
    linarith only [hy, mul_comm D.1 (-(d / 4))]
  refine ⟨he, ?_⟩
  rw [he, scaled _ _ hx]
  exact funext fun E => propext (light d E).symm

lemma hirz (e : Nat) :
    let C := hirzebruchSection e
    inter 8 C classF = 1 ∧ selfInter 8 C = -(e : Rat) ∧
    inter 8 C classAntiK = 2 - (e : Rat) ∧
    (∀ D : DivClass, DualCone 8 (InCone classF C) D ↔
      InCone classF (classAdd C (classScale (e : Rat) classF)) D) ∧
    (DualCone 8 (InCone classF C) classAntiK ↔ e ≤ 2) ∧
    (StrictDualCone 8 (InCone classF C) classAntiK ↔ e ≤ 1) := by
  dsimp only
  let m : Rat := -2 - e
  have hc : hirzebruchSection e = classScale (1/2) (ray m) := by
    apply Prod.ext <;> simp [hirzebruchSection, classScale, ray, m] <;> ring
  have hh : classAdd (hirzebruchSection e) (classScale (e : Rat) classF) =
      classScale (1/2) (ray (dualSlope 8 m)) := by
    apply Prod.ext <;> simp [hirzebruchSection, classAdd, classScale, classF, ray, dualSlope, m] <;> ring
  have hanti := anti 8 m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [pairFiber, hirzebruchSection]
  · simp [selfInter, inter, hirzebruchSection]; ring
  · simp [inter, classAntiK, hirzebruchSection]; ring
  · intro D
    rw [hh, hc, scaled _ _ (by norm_num), scaled _ _ (by norm_num), dual]
  · rw [hc, scaled _ _ (by norm_num), hanti.1]
    have h : (-(8 / 2 : Rat) ≤ m) ↔ (e : Rat) ≤ 2 := by dsimp [m]; constructor <;> intro hh <;> linarith
    rw [h]
    norm_cast
  · rw [hc, scaled _ _ (by norm_num), hanti.2]
    have h : (-(8 / 2 : Rat) < m) ↔ (e : Rat) < 2 := by dsimp [m]; constructor <;> intro hh <;> linarith
    rw [h]
    exact_mod_cast (show e < 2 ↔ e ≤ 1 by omega)

lemma delPezzo (d : Rat) (F' : DivClass) (hpos : 0 < d)
    (hs : selfInter d F' = 0) (hk : inter d F' classAntiK = 2)
    (hf : 0 < inter d F' classF) :
    selfInter d F' = 0 ∧ inter d F' classAntiK = 2 ∧ 0 < inter d F' classF ∧
    (∀ D : DivClass, DualCone d (InCone classF F') D ↔ InCone classF F' D) ∧
    StrictDualCone d (InCone classF F') classAntiK := by
  have hc := (doubleFiber d F' hf hs).2
  refine ⟨hs, hk, hf, fun D => by rw [hc, lightDual], ?_⟩
  rw [show InCone classF F' = InCone classF (ray (-(d / 4))) by
    calc
      _ = PosCone d := hc
      _ = _ := funext fun E => propext (light d E)]
  exact (anti d _).2.mpr (by linarith)

end OMA.P_mo_360798

open OMA.P_mo_360798

theorem OMA.solution : type_of% @OMA.S_mo_360798.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hirz, ?_⟩
  · intro d m
    exact ⟨by rw [pairRay]; simp [height, ray], dual d m, strictDual d m⟩
  · intro d
    constructor
    · intro A B hA hB ha hb
      rw [pairFiber] at hA hB
      have hx : 0 < A.1 := by linarith
      have hy : 0 < B.1 := by linarith
      rw [lightPair]
      exact mul_neg_of_pos_of_neg (by norm_num)
        (add_neg (mul_neg_of_pos_of_neg hx (negHeight d B hy hb))
          (mul_neg_of_pos_of_neg hy (negHeight d A hx ha)))
    · intro A hA ha
      rw [pairFiber] at hA
      have hx : 0 < A.1 := by linarith
      have hn := negHeight d A hx ha
      dsimp only
      have hm : A.2 / A.1 < -(d / 4) := (div_lt_iff₀ hx).2 (by unfold height at hn; linarith)
      have hd : -(d / 4) < dualSlope d (A.2 / A.1) := by unfold dualSlope; linarith
      refine ⟨hm, hd, ?_, ?_⟩
      · rw [lightSelf]
        simp [height, ray]
        linarith
      · intro B hB hb
        rw [pairFiber] at hB
        rw [slope d B A hx] at hb
        have hy : 0 < B.1 := by linarith
        have hh := nonneg_of_mul_nonneg_right hb (show 0 < 2 * A.1 by positivity)
        rw [cone, cone]
        refine ⟨⟨hy.le, hh⟩, hy.le, ?_⟩
        unfold height at hh ⊢
        linarith only [hh, mul_le_mul_of_nonneg_right (hm.le.trans hd.le) hy.le]
  · intro d
    refine ⟨light d, lightDual d, ?_⟩
    intro F' hf hs
    obtain ⟨he, hc⟩ := doubleFiber d F' hf hs
    exact ⟨he, fun D => by rw [hc], fun D => by rw [hc, lightDual]⟩
  · intro d m
    have inc : ∀ D, InCone classF (ray m) D → -(d / 4) ≤ m → PosCone d D := by
      intro D h hm
      rw [light, cone]
      rw [cone] at h
      refine ⟨h.1, ?_⟩
      have hh := h.2
      unfold height at hh ⊢
      linarith only [hh, mul_le_mul_of_nonneg_right hm h.1]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      have hr := h _ (rayMem m)
      rw [lightSelf] at hr
      simp [height, ray] at hr
      linarith
    · intro hm E hE
      have hp := inc E hE hm
      exact hp.2.2
    · intro hm
      exact ⟨fun D hD => inc D hD hm, fun D hD E hE =>
        (lightDual d D).2 hD E (inc E hE hm)⟩
  · intro d m
    obtain ⟨hn, ha⟩ := anti d m
    exact ⟨hn, ha, fun hd hm h => by have hp := ha.mp h; linarith⟩
  · rintro p (rfl | rfl | rfl) <;>
      apply delPezzo <;> norm_num [selfInter, inter, classAntiK, classF]
