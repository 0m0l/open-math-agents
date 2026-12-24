import OMAStatements.S_mo_272271
import Mathlib

open OMA.S_mo_272271

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma hexDir_norm_sq (i : Fin 3) : dot (hexDir i) (hexDir i) = 1 := by
  fin_cases i <;> simp [dot, hexDir] <;> nlinarith [sqrt3_sq]

private lemma hexNormal_norm_sq (i : Fin 3) : dot (hexNormal i) (hexNormal i) = 1 := by
  fin_cases i <;> simp [dot, hexNormal, hexDir] <;> nlinarith [sqrt3_sq]

private lemma hexNormal_dot_self (i : Fin 3) : dot (hexNormal i) (hexDir i) = 0 := by
  fin_cases i <;> simp [dot, hexNormal, hexDir] <;> ring

private lemma hexDir_dot_ne (i j : Fin 3) (h : i ≠ j) :
    dot (hexDir i) (hexDir j) = 1 / 2 ∨ dot (hexDir i) (hexDir j) = -1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [dot, hexDir] <;>
    (try (left; nlinarith [sqrt3_sq])) <;>
    (try (right; nlinarith [sqrt3_sq]))

private lemma not_parallel_hexDir_ne (i c : Fin 3) (h : i ≠ c) (u : Pt)
    (hu : u = hexDir i ∨ u = (-(hexDir i).1, -(hexDir i).2)) :
    ¬ IsParallelDir u c := by
  rintro ⟨r, hr⟩
  have hs := sqrt3_sq
  have hsp := sqrt3_pos
  rcases hu with rfl | rfl <;>
    fin_cases i <;> fin_cases c <;>
    simp_all [hexDir, Prod.ext_iff]
  all_goals
    have hr1 : r = 1 ∨ r = -1 := by
      first
      | (left; nlinarith [hr.1])
      | (right; nlinarith [hr.1])
      | (left; nlinarith [hr.2, sqrt3_pos])
      | (right; nlinarith [hr.2, sqrt3_pos])
    rcases hr1 with rfl | rfl <;> nlinarith [hr.1, hr.2, sqrt3_pos]

private lemma part1_color_unique (u₁ u₂ : Pt) (i₁ i₂ : Fin 3)
    (h₁ : u₁ = hexDir i₁ ∨ u₁ = (-(hexDir i₁).1, -(hexDir i₁).2))
    (h₂ : u₂ = hexDir i₂ ∨ u₂ = (-(hexDir i₂).1, -(hexDir i₂).2))
    (hne : u₁ ≠ u₂) (hnopp : u₁ ≠ (-u₂.1, -u₂.2)) :
    (dot u₁ u₂ = 1 / 2 ∨ dot u₁ u₂ = -1 / 2) ∧
    ∃! c : Fin 3, ¬ IsParallelDir u₁ c ∧ ¬ IsParallelDir u₂ c := by
  have hi_ne : i₁ ≠ i₂ := by
    intro heq; subst heq
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact hne rfl
    · exact hnopp (by ext <;> simp)
    · exact hnopp (by ext <;> simp)
    · exact hne rfl
  have hdot : dot u₁ u₂ = 1 / 2 ∨ dot u₁ u₂ = -1 / 2 := by
    have hd := hexDir_dot_ne i₁ i₂ hi_ne
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp only [dot, neg_mul, mul_neg, neg_neg] <;>
      rcases hd with hd | hd <;> simp only [dot] at hd
    · exact Or.inl hd
    · exact Or.inr hd
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨hdot, ?_⟩
  have huniq : ∃! c : Fin 3, c ≠ i₁ ∧ c ≠ i₂ := by
    fin_cases i₁ <;> fin_cases i₂ <;> try exact absurd rfl hi_ne
    · exact ⟨2, by decide, fun x hx => by fin_cases x <;> simp_all⟩
    · exact ⟨1, by decide, fun x hx => by fin_cases x <;> simp_all⟩
    · exact ⟨2, by decide, fun x hx => by fin_cases x <;> simp_all⟩
    · exact ⟨0, by decide, fun x hx => by fin_cases x <;> simp_all⟩
    · exact ⟨1, by decide, fun x hx => by fin_cases x <;> simp_all⟩
    · exact ⟨0, by decide, fun x hx => by fin_cases x <;> simp_all⟩
  obtain ⟨c, ⟨hc1, hc2⟩, hcu⟩ := huniq
  refine ⟨c, ⟨not_parallel_hexDir_ne i₁ c hc1.symm u₁ h₁,
    not_parallel_hexDir_ne i₂ c hc2.symm u₂ h₂⟩, ?_⟩
  intro c' ⟨hp1, hp2⟩
  apply hcu
  refine ⟨?_, ?_⟩
  · intro heq; subst heq
    rcases h₁ with rfl | rfl
    · exact hp1 ⟨1, by ext <;> simp⟩
    · exact hp1 ⟨-1, by ext <;> simp⟩
  · intro heq; subst heq
    rcases h₂ with rfl | rfl
    · exact hp2 ⟨1, by ext <;> simp⟩
    · exact hp2 ⟨-1, by ext <;> simp⟩

-- Coordinates along hexNormal (c + 1) and hexNormal (c + 2)
private noncomputable def n1 (c : Fin 3) : Pt := hexNormal (c + 1)
private noncomputable def n2 (c : Fin 3) : Pt := hexNormal (c + 2)
private noncomputable def d1 (c : Fin 3) : Pt := hexDir (c + 2)
private noncomputable def d2 (c : Fin 3) : Pt := hexDir (c + 1)

private lemma j_cases (c j : Fin 3) (h : j ≠ c) : j = c + 1 ∨ j = c + 2 := by
  fin_cases c <;> fin_cases j <;> simp_all

private lemma j1_ne_c (c : Fin 3) : c + 1 ≠ c := by fin_cases c <;> decide
private lemma j2_ne_c (c : Fin 3) : c + 2 ≠ c := by fin_cases c <;> decide

private lemma n1_dot_d1_ne (c : Fin 3) : dot (n1 c) (d1 c) ≠ 0 := by
  have hsp := sqrt3_pos
  fin_cases c <;> simp [n1, d1, hexNormal, hexDir, dot] <;> nlinarith

private lemma n2_dot_d2_ne (c : Fin 3) : dot (n2 c) (d2 c) ≠ 0 := by
  have hsp := sqrt3_pos
  fin_cases c <;> simp [n2, d2, hexNormal, hexDir, dot] <;> nlinarith

private lemma n1_dot_d2 (c : Fin 3) : dot (n1 c) (d2 c) = 0 := hexNormal_dot_self (c + 1)
private lemma n2_dot_d1 (c : Fin 3) : dot (n2 c) (d1 c) = 0 := hexNormal_dot_self (c + 2)

private noncomputable def b1 (c : Fin 3) : Pt :=
  let k := dot (n1 c) (d1 c)
  ((d1 c).1 / k, (d1 c).2 / k)

private noncomputable def b2 (c : Fin 3) : Pt :=
  let k := dot (n2 c) (d2 c)
  ((d2 c).1 / k, (d2 c).2 / k)

private lemma dot_n1_b1 (c : Fin 3) : dot (n1 c) (b1 c) = 1 := by
  have hk := n1_dot_d1_ne c; unfold dot b1; dsimp only; unfold dot at hk ⊢
  field_simp [hk]

private lemma dot_n1_b2 (c : Fin 3) : dot (n1 c) (b2 c) = 0 := by
  have h0 := n1_dot_d2 c; unfold dot at h0 ⊢; unfold b2; dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, h0, zero_div]

private lemma dot_n2_b1 (c : Fin 3) : dot (n2 c) (b1 c) = 0 := by
  have h0 := n2_dot_d1 c; unfold dot at h0 ⊢; unfold b1; dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, h0, zero_div]

private lemma dot_n2_b2 (c : Fin 3) : dot (n2 c) (b2 c) = 1 := by
  have hk := n2_dot_d2_ne c; unfold dot b2; dsimp only; unfold dot at hk ⊢
  field_simp [hk]

private noncomputable def toCoord (c : Fin 3) (p : Pt) : Pt :=
  (dot (n1 c) p, dot (n2 c) p)

private noncomputable def fromCoord (c : Fin 3) (xy : Pt) : Pt :=
  (xy.1 * (b1 c).1 + xy.2 * (b2 c).1, xy.1 * (b1 c).2 + xy.2 * (b2 c).2)

private lemma toCoord_fromCoord (c : Fin 3) (xy : Pt) :
    toCoord c (fromCoord c xy) = xy := by
  apply Prod.ext
  · change dot (n1 c) (fromCoord c xy) = xy.1
    have h1 := dot_n1_b1 c
    have h2 := dot_n1_b2 c
    unfold fromCoord dot at h1 h2 ⊢; dsimp only
    linear_combination xy.1 * h1 + xy.2 * h2
  · change dot (n2 c) (fromCoord c xy) = xy.2
    have h1 := dot_n2_b1 c
    have h2 := dot_n2_b2 c
    unfold fromCoord dot at h1 h2 ⊢; dsimp only
    linear_combination xy.1 * h1 + xy.2 * h2

private lemma det_n_ne (c : Fin 3) :
    (n1 c).1 * (n2 c).2 - (n1 c).2 * (n2 c).1 ≠ 0 := by
  have hsp := sqrt3_pos
  fin_cases c <;> simp [n1, n2, hexNormal, hexDir] <;> nlinarith

private lemma toCoord_inj (c : Fin 3) {p q : Pt} (h : toCoord c p = toCoord c q) : p = q := by
  have h1 : (n1 c).1 * (p.1 - q.1) + (n1 c).2 * (p.2 - q.2) = 0 := by
    have := congrArg Prod.fst h; simp only [toCoord, dot] at this; linarith
  have h2 : (n2 c).1 * (p.1 - q.1) + (n2 c).2 * (p.2 - q.2) = 0 := by
    have := congrArg Prod.snd h; simp only [toCoord, dot] at this; linarith
  have hd := det_n_ne c
  have hx : ((n1 c).1 * (n2 c).2 - (n1 c).2 * (n2 c).1) * (p.1 - q.1) = 0 := by
    linear_combination (n2 c).2 * h1 - (n1 c).2 * h2
  have hy : ((n1 c).1 * (n2 c).2 - (n1 c).2 * (n2 c).1) * (p.2 - q.2) = 0 := by
    linear_combination (n1 c).1 * h2 - (n2 c).1 * h1
  apply Prod.ext
  · linarith [(mul_eq_zero.mp hx).resolve_left hd]
  · linarith [(mul_eq_zero.mp hy).resolve_left hd]

private lemma fromCoord_toCoord (c : Fin 3) (p : Pt) :
    fromCoord c (toCoord c p) = p :=
  toCoord_inj c (toCoord_fromCoord c (toCoord c p))

private noncomputable def coordHomeo (c : Fin 3) : Pt ≃ₜ Pt where
  toFun := toCoord c
  invFun := fromCoord c
  left_inv := fromCoord_toCoord c
  right_inv := toCoord_fromCoord c
  continuous_toFun := by
    unfold toCoord dot; fun_prop
  continuous_invFun := by
    unfold fromCoord; fun_prop

private lemma dot_d1_d2 (c : Fin 3) :
    dot (d1 c) (d2 c) = 1 / 2 ∨ dot (d1 c) (d2 c) = -1 / 2 :=
  hexDir_dot_ne (c + 2) (c + 1) (by fin_cases c <;> decide)

private lemma dot_n1_d1_abs (c : Fin 3) : |dot (n1 c) (d1 c)| = Real.sqrt 3 / 2 := by
  have hsp := sqrt3_pos
  have hsq : dot (n1 c) (d1 c) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    fin_cases c <;> (simp [n1, d1, hexNormal, hexDir, dot]; try ring_nf)
  nlinarith [sq_abs (dot (n1 c) (d1 c)), abs_nonneg (dot (n1 c) (d1 c))]

private lemma dot_n2_d2_abs (c : Fin 3) : |dot (n2 c) (d2 c)| = Real.sqrt 3 / 2 := by
  have hsp := sqrt3_pos
  have hsq : dot (n2 c) (d2 c) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    fin_cases c <;> (simp [n2, d2, hexNormal, hexDir, dot]; try ring_nf)
  nlinarith [sq_abs (dot (n2 c) (d2 c)), abs_nonneg (dot (n2 c) (d2 c))]

private lemma b_dot_b_unit (c : Fin 3) :
    let u1 : Pt := (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
    let u2 : Pt := (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2)
    dot u1 u1 = 1 ∧ dot u2 u2 = 1 ∧
    dot (n1 c) u1 = Real.sqrt 3 / 2 ∧ dot (n2 c) u1 = 0 ∧
    dot (n1 c) u2 = 0 ∧ dot (n2 c) u2 = Real.sqrt 3 / 2 ∧
    (dot u1 u2 = 1 / 2 ∨ dot u1 u2 = -1 / 2) := by
  dsimp only
  have hs := sqrt3_sq
  have hsp := sqrt3_pos
  have ha1 := dot_n1_d1_abs c
  have ha2 := dot_n2_d2_abs c
  have hk1 : dot (n1 c) (d1 c) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [← sq_abs, ha1]
  have hk2 : dot (n2 c) (d2 c) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [← sq_abs, ha2]
  have hd1 : dot (d1 c) (d1 c) = 1 := hexDir_norm_sq (c + 2)
  have hd2 : dot (d2 c) (d2 c) = 1 := hexDir_norm_sq (c + 1)
  have hn11 : dot (n1 c) (b1 c) = 1 := dot_n1_b1 c
  have hn21 : dot (n2 c) (b1 c) = 0 := dot_n2_b1 c
  have hn12 : dot (n1 c) (b2 c) = 0 := dot_n1_b2 c
  have hn22 : dot (n2 c) (b2 c) = 1 := dot_n2_b2 c
  have hk1ne := n1_dot_d1_ne c
  have hk2ne := n2_dot_d2_ne c
  have hs3ne : Real.sqrt 3 / 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsq1 : (d1 c).1 ^ 2 + (d1 c).2 ^ 2 = 1 := by unfold dot at hd1; linear_combination hd1
    have heq1 : dot (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
        (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2) =
        ((Real.sqrt 3 / 2) ^ 2 * ((d1 c).1 ^ 2 + (d1 c).2 ^ 2)) / (dot (n1 c) (d1 c) ^ 2) := by
      unfold b1; dsimp only; unfold dot at hk1ne ⊢; field_simp [hk1ne]
    rw [heq1, hsq1, mul_one, hk1, div_self (by positivity)]
  · have hsq2 : (d2 c).1 ^ 2 + (d2 c).2 ^ 2 = 1 := by unfold dot at hd2; linear_combination hd2
    have heq2 : dot (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2)
        (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2) =
        ((Real.sqrt 3 / 2) ^ 2 * ((d2 c).1 ^ 2 + (d2 c).2 ^ 2)) / (dot (n2 c) (d2 c) ^ 2) := by
      unfold b2; dsimp only; unfold dot at hk2ne ⊢; field_simp [hk2ne]
    rw [heq2, hsq2, mul_one, hk2, div_self (by positivity)]
  · unfold dot at hn11 ⊢; dsimp only; linear_combination (Real.sqrt 3 / 2) * hn11
  · unfold dot at hn21 ⊢; dsimp only; linear_combination (Real.sqrt 3 / 2) * hn21
  · unfold dot at hn12 ⊢; dsimp only; linear_combination (Real.sqrt 3 / 2) * hn12
  · unfold dot at hn22 ⊢; dsimp only; linear_combination (Real.sqrt 3 / 2) * hn22
  · have hdd := dot_d1_d2 c
    have hprod : dot (n1 c) (d1 c) * dot (n2 c) (d2 c) = -(Real.sqrt 3 / 2) ^ 2 := by
      fin_cases c <;> simp [n1, n2, d1, d2, hexNormal, hexDir, dot] <;> nlinarith [hs]
    have heq : dot (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
        (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2) = -dot (d1 c) (d2 c) := by
      have heqp : dot (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
          (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2) =
          ((Real.sqrt 3 / 2) ^ 2 * dot (d1 c) (d2 c)) / (dot (n1 c) (d1 c) * dot (n2 c) (d2 c)) := by
        unfold b1 b2; dsimp only; unfold dot at hk1ne hk2ne ⊢; field_simp [hk1ne, hk2ne]
      rw [heqp, hprod, div_neg, mul_div_cancel_left₀ _ (by positivity)]
    rw [heq]
    rcases hdd with hdd | hdd
    · right; linarith
    · left; linarith

-- Interval classification for a 1D slice from lower/upper bound sets
private def IsProperInterval (I : Set ℝ) : Prop :=
  (∃ a b : ℝ, a < b ∧ I = Set.Icc a b) ∨
  (∃ a : ℝ, I = Set.Ici a) ∨
  (∃ b : ℝ, I = Set.Iic b) ∨
  I = Set.univ

private lemma classify_interval (L U : Set ℝ)
    (hmid : ∃ x δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t - x| < δ → (∀ a ∈ L, a ≤ t) ∧ (∀ b ∈ U, t ≤ b)) :
    IsProperInterval {t : ℝ | (∀ a ∈ L, a ≤ t) ∧ (∀ b ∈ U, t ≤ b)} := by
  obtain ⟨x, δ, hδ, hsub⟩ := hmid
  have hL_bdd : BddAbove L := ⟨x, fun a ha => (hsub x (by simp [hδ])).1 a ha⟩
  have hU_bdd : BddBelow U := ⟨x, fun b hb => (hsub x (by simp [hδ])).2 b hb⟩
  by_cases hL : L.Nonempty <;> by_cases hU : U.Nonempty
  · left
    refine ⟨sSup L, sInf U, ?_, ?_⟩
    · have ha : sSup L ≤ x - δ / 2 :=
        csSup_le hL fun a ha => (hsub (x - δ / 2) (by rw [show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)).1 a ha
      have hb : x + δ / 2 ≤ sInf U :=
        le_csInf hU fun b hb => (hsub (x + δ / 2) (by rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (by linarith)]; linarith)).2 b hb
      linarith
    · ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨hl, hu⟩ => ⟨csSup_le hL hl, le_csInf hU hu⟩,
        fun ⟨hl, hu⟩ => ⟨fun a ha => (le_csSup hL_bdd ha).trans hl,
          fun b hb => hu.trans (csInf_le hU_bdd hb)⟩⟩
  · right; left
    rw [Set.not_nonempty_iff_eq_empty] at hU; subst hU
    refine ⟨sSup L, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_implies, implies_true,
      and_true, Set.mem_Ici]
    exact ⟨csSup_le hL, fun hl a ha => (le_csSup hL_bdd ha).trans hl⟩
  · right; right; left
    rw [Set.not_nonempty_iff_eq_empty] at hL; subst hL
    refine ⟨sInf U, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_implies, implies_true,
      true_and, Set.mem_Iic]
    exact ⟨le_csInf hU, fun hu b hb => hu.trans (csInf_le hU_bdd hb)⟩
  · right; right; right
    rw [Set.not_nonempty_iff_eq_empty] at hL hU; subst hL; subst hU
    ext t; simp

private lemma isClosed_proper (I : Set ℝ) (hI : IsProperInterval I) : IsClosed I := by
  rcases hI with ⟨a, b, _, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · exact isClosed_Icc
  · exact isClosed_Ici
  · exact isClosed_Iic
  · exact isClosed_univ

private lemma interior_proper_mem (I : Set ℝ) (hI : IsProperInterval I) (t : ℝ) :
    t ∈ interior I ↔ ∃ δ : ℝ, 0 < δ ∧ t - δ ∈ I ∧ t + δ ∈ I := by
  rcases hI with ⟨a, b, _, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · rw [interior_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨min (t - a) (b - t) / 2, by positivity, ?_, ?_⟩
      · have hm1 := min_le_left (t - a) (b - t); have hm2 := min_le_right (t - a) (b - t)
        have hpos : 0 < min (t - a) (b - t) := lt_min (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      · have hm1 := min_le_left (t - a) (b - t); have hm2 := min_le_right (t - a) (b - t)
        have hpos : 0 < min (t - a) (b - t) := lt_min (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨δ, hδ, ⟨h1, _⟩, ⟨_, h2⟩⟩; constructor <;> linarith
  · rw [interior_Ici]
    constructor
    · intro h1; change a < t at h1; refine ⟨(t - a) / 2, by linarith, by show a ≤ _; linarith, by show a ≤ _; linarith⟩
    · rintro ⟨δ, hδ, h1, _⟩; show a < t; linarith [show a ≤ t - δ from h1]
  · rw [interior_Iic]
    constructor
    · intro h2; change t < b at h2; refine ⟨(b - t) / 2, by linarith, by show _ ≤ b; linarith, by show _ ≤ b; linarith⟩
    · rintro ⟨δ, hδ, _, h2⟩; show t < b; linarith [show t + δ ≤ b from h2]
  · simp only [interior_univ, Set.mem_univ, true_iff]
    exact ⟨1, by norm_num, trivial, trivial⟩

private lemma isEnd_iff (I : Set ℝ) (hI : IsProperInterval I) (t : ℝ) :
    (t ∈ I ∧ ∀ δ > 0, t - δ ∉ I ∨ t + δ ∉ I) ↔
    (t ∈ I ∧ ((∀ s > 0, t - s ∉ I) ∨ (∀ s > 0, t + s ∉ I))) := by
  rcases hI with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      by_cases ha : t = a
      · left; intro s hs hmem; linarith [hmem.1]
      · by_cases hb : t = b
        · right; intro s hs hmem; linarith [hmem.2]
        · exfalso
          have h1' : a < t := lt_of_le_of_ne h1 (Ne.symm ha)
          have h2' : t < b := lt_of_le_of_ne h2 hb
          have hm1 := min_le_left (t - a) (b - t); have hm2 := min_le_right (t - a) (b - t)
          have hpos : 0 < min (t - a) (b - t) := lt_min (by linarith) (by linarith)
          rcases h (min (t - a) (b - t) / 2) (by linarith) with hn | hn
          · exact hn ⟨by linarith, by linarith⟩
          · exact hn ⟨by linarith, by linarith⟩
    · rintro ⟨hm, h⟩; refine ⟨hm, fun δ hδ => h.imp (· δ hδ) (· δ hδ)⟩
  · constructor
    · rintro ⟨h1, h⟩
      refine ⟨h1, ?_⟩
      by_cases ha : t = a
      · left; intro s hs hmem; show False; linarith [show a ≤ t - s from hmem]
      · exfalso
        have h1' : a < t := lt_of_le_of_ne h1 (Ne.symm ha)
        rcases h ((t - a) / 2) (by linarith) with hn | hn
        · exact hn (show a ≤ t - (t - a) / 2 by linarith)
        · exact hn (show a ≤ t + (t - a) / 2 by linarith)
    · rintro ⟨hm, h⟩; refine ⟨hm, fun δ hδ => h.imp (· δ hδ) (· δ hδ)⟩
  · constructor
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_⟩
      by_cases hb : t = b
      · right; intro s hs hmem; show False; linarith [show t + s ≤ b from hmem]
      · exfalso
        have h2' : t < b := lt_of_le_of_ne h2 hb
        rcases h ((b - t) / 2) (by linarith) with hn | hn
        · exact hn (show t - (b - t) / 2 ≤ b by linarith)
        · exact hn (show t + (b - t) / 2 ≤ b by linarith)
    · rintro ⟨hm, h⟩; refine ⟨hm, fun δ hδ => h.imp (· δ hδ) (· δ hδ)⟩
  · constructor
    · rintro ⟨_, h⟩; exfalso; rcases h 1 (by norm_num) with hn | hn <;> exact hn trivial
    · rintro ⟨_, h⟩; exfalso; rcases h with h | h <;> exact h 1 (by norm_num) trivial

private lemma prod_frontier_iff {c : Fin 3} {I1 I2 : Set ℝ}
    (hI1 : IsProperInterval I1) (hI2 : IsProperInterval I2)
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2}) (p : Pt) :
    p ∈ frontier R ↔
      (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2 ∧
      ((toCoord c p).1 ∉ interior I1 ∨ (toCoord c p).2 ∉ interior I2) := by
  have hpre : R = (coordHomeo c) ⁻¹' (I1 ×ˢ I2) := by
    ext q; simp [hR, coordHomeo, Set.mem_prod]
  rw [hpre, ← (coordHomeo c).preimage_frontier]
  have hcl : IsClosed (I1 ×ˢ I2) := (isClosed_proper I1 hI1).prod (isClosed_proper I2 hI2)
  rw [frontier, hcl.closure_eq]
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_prod, interior_prod_eq, not_and_or, and_assoc]
  rfl


private lemma proper_end_side {I : Set ℝ} (hI : IsProperInterval I) {x : ℝ}
    (hlo : x ∈ I ∧ ∀ s > 0, x - s ∉ I) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t ∈ I ∧ (0 < t → x + t ∈ interior I) := by
  rcases hI with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · have hxa : x = a := by
      by_contra h
      have hlt : a < x := lt_of_le_of_ne hlo.1.1 (Ne.symm h)
      exact hlo.2 ((x - a) / 2) (by linarith) ⟨by linarith, by linarith [hlo.1.2]⟩
    rw [hxa]
    refine ⟨(b - a) / 2, by linarith, fun t ht0 htε => ?_⟩
    exact ⟨⟨by linarith, by linarith⟩, fun ht => by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩
  · have hxa : x = a := by
      by_contra h
      have hlt : a < x := lt_of_le_of_ne hlo.1 (Ne.symm h)
      exact hlo.2 ((x - a) / 2) (by linarith) (show a ≤ x - (x - a) / 2 by linarith)
    rw [hxa]
    refine ⟨1, by norm_num, fun t ht0 htε => ?_⟩
    exact ⟨show a ≤ a + t by linarith, fun ht => by rw [interior_Ici]; show a < a + t; linarith⟩
  · exfalso; exact hlo.2 1 (by norm_num) (show x - 1 ≤ b by linarith [show x ≤ b from hlo.1])
  · exfalso; exact hlo.2 1 (by norm_num) trivial

private lemma proper_end_upper {I : Set ℝ} (hI : IsProperInterval I) {x : ℝ}
    (hhi : x ∈ I ∧ ∀ s > 0, x + s ∉ I) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → x - t ∈ I ∧ (0 < t → x - t ∈ interior I) := by
  rcases hI with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · have hxb : x = b := by
      by_contra h
      have hlt : x < b := lt_of_le_of_ne hhi.1.2 h
      exact hhi.2 ((b - x) / 2) (by linarith) ⟨by linarith [hhi.1.1], by linarith⟩
    rw [hxb]
    refine ⟨(b - a) / 2, by linarith, fun t ht0 htε => ?_⟩
    exact ⟨⟨by linarith, by linarith⟩, fun ht => by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩
  · exfalso; exact hhi.2 1 (by norm_num) (show a ≤ x + 1 by linarith [show a ≤ x from hhi.1])
  · have hxb : x = b := by
      by_contra h
      have hlt : x < b := lt_of_le_of_ne hhi.1 h
      exact hhi.2 ((b - x) / 2) (by linarith) (show x + (b - x) / 2 ≤ b by linarith)
    rw [hxb]
    refine ⟨1, by norm_num, fun t ht0 htε => ?_⟩
    exact ⟨show b - t ≤ b by linarith, fun ht => by rw [interior_Iic]; show b - t < b; linarith⟩
  · exfalso; exact hhi.2 1 (by norm_num) trivial

set_option maxHeartbeats 800000 in
private lemma isCornerWith_of_end {c : Fin 3} {I1 I2 : Set ℝ}
    (hI1 : IsProperInterval I1) (hI2 : IsProperInterval I2)
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2})
    {x y : ℝ} {s1 s2 : ℝ}
    (hs1 : (s1 = 1 ∧ x ∈ I1 ∧ ∀ s > 0, x - s ∉ I1) ∨ (s1 = -1 ∧ x ∈ I1 ∧ ∀ s > 0, x + s ∉ I1))
    (hs2 : (s2 = 1 ∧ y ∈ I2 ∧ ∀ s > 0, y - s ∉ I2) ∨ (s2 = -1 ∧ y ∈ I2 ∧ ∀ s > 0, y + s ∉ I2)) :
    let u10 : Pt := (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
    let u20 : Pt := (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2)
    ∀ cosθ : ℝ, IsCornerWith R (fromCoord c (x, y)) cosθ ↔ cosθ = s1 * s2 * dot u10 u20 := by
  intro u10 u20 cosθ
  obtain ⟨hu1n, hu2n, hn1u1, hn2u1, hn1u2, hn2u2, hud⟩ := b_dot_b_unit c
  have hs3p : 0 < Real.sqrt 3 / 2 := by linarith [sqrt3_pos]
  set p := fromCoord c (x, y)
  have hpc : toCoord c p = (x, y) := toCoord_fromCoord c (x, y)
  have hxmem : x ∈ I1 := by rcases hs1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hymem : y ∈ I2 := by rcases hs2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hpmem : p ∈ R := by rw [hR]; simp [hpc, hxmem, hymem]
  have hx_nint : x ∉ interior I1 := by
    rw [interior_proper_mem I1 hI1]
    rintro ⟨δ, hδ, h1, h2⟩
    rcases hs1 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
    · exact hno δ hδ h1
    · exact hno δ hδ h2
  have hy_nint : y ∉ interior I2 := by
    rw [interior_proper_mem I2 hI2]
    rintro ⟨δ, hδ, h1, h2⟩
    rcases hs2 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
    · exact hno δ hδ h1
    · exact hno δ hδ h2
  have heps1 : ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + s1 * t ∈ I1 ∧ (0 < t → x + s1 * t ∈ interior I1) := by
    rcases hs1 with ⟨rfl, hx, hno⟩ | ⟨rfl, hx, hno⟩
    · obtain ⟨ε, hε, h⟩ := proper_end_side hI1 ⟨hx, hno⟩
      exact ⟨ε, hε, fun t h0 h1 => by simpa using h t h0 h1⟩
    · obtain ⟨ε, hε, h⟩ := proper_end_upper hI1 ⟨hx, hno⟩
      exact ⟨ε, hε, fun t h0 h1 => by simpa [sub_eq_add_neg] using h t h0 h1⟩
  have heps2 : ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → y + s2 * t ∈ I2 ∧ (0 < t → y + s2 * t ∈ interior I2) := by
    rcases hs2 with ⟨rfl, hy, hno⟩ | ⟨rfl, hy, hno⟩
    · obtain ⟨ε, hε, h⟩ := proper_end_side hI2 ⟨hy, hno⟩
      exact ⟨ε, hε, fun t h0 h1 => by simpa using h t h0 h1⟩
    · obtain ⟨ε, hε, h⟩ := proper_end_upper hI2 ⟨hy, hno⟩
      exact ⟨ε, hε, fun t h0 h1 => by simpa [sub_eq_add_neg] using h t h0 h1⟩
  have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hext : ∀ v : Pt, (p.1 + v.1, p.2 + v.2) ∈ R → (p.1 - v.1, p.2 - v.2) ∈ R → v = (0, 0) := by
    intro v hp hm
    rw [hR] at hp hm
    have hpx : x + dot (n1 c) v ∈ I1 := by
      have := hp.1; simp only [toCoord, dot] at this; have := congrArg Prod.fst hpc; simp only [toCoord, dot] at this; convert hp.1 using 1; simp [toCoord, dot]; linarith
    have hmx : x - dot (n1 c) v ∈ I1 := by
      have := congrArg Prod.fst hpc; simp only [toCoord, dot] at this; convert hm.1 using 1; simp [toCoord, dot]; linarith
    have hpy : y + dot (n2 c) v ∈ I2 := by
      have := congrArg Prod.snd hpc; simp only [toCoord, dot] at this; convert hp.2 using 1; simp [toCoord, dot]; linarith
    have hmy : y - dot (n2 c) v ∈ I2 := by
      have := congrArg Prod.snd hpc; simp only [toCoord, dot] at this; convert hm.2 using 1; simp [toCoord, dot]; linarith
    have hv1 : dot (n1 c) v = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hs1 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
        · exact hno (-dot (n1 c) v) (by linarith) (by simpa using hpx)
        · exact hno (-dot (n1 c) v) (by linarith) (by simpa [sub_eq_add_neg] using hmx)
      · rcases hs1 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
        · exact hno (dot (n1 c) v) hgt hmx
        · exact hno (dot (n1 c) v) hgt hpx
    have hv2 : dot (n2 c) v = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hs2 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
        · exact hno (-dot (n2 c) v) (by linarith) (by simpa using hpy)
        · exact hno (-dot (n2 c) v) (by linarith) (by simpa [sub_eq_add_neg] using hmy)
      · rcases hs2 with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
        · exact hno (dot (n2 c) v) hgt hmy
        · exact hno (dot (n2 c) v) hgt hpy
    exact toCoord_inj c (by apply Prod.ext <;> simp only [toCoord] <;> (try exact hv1.trans (by simp [dot])) <;> (try exact hv2.trans (by simp [dot])))
  set e1 : Pt := (s1 * u10.1, s1 * u10.2)
  set e2 : Pt := (s2 * u20.1, s2 * u20.2)
  have he1n : dot e1 e1 = 1 := by unfold dot at hu1n ⊢; dsimp only [e1]; linear_combination s1 ^ 2 * hu1n + hs1sq
  have he2n : dot e2 e2 = 1 := by unfold dot at hu2n ⊢; dsimp only [e2]; linear_combination s2 ^ 2 * hu2n + hs2sq
  have hde : dot e1 e2 = s1 * s2 * dot u10 u20 := by
    unfold dot; dsimp only [e1, e2]; ring
  constructor
  · rintro ⟨_, _, u1, u2, hu1, hu2, hune, hunopp, hucos, ε, hε, hfr⟩
    obtain ⟨ε1, hε1, hE1⟩ := heps1
    obtain ⟨ε2, hε2, hE2⟩ := heps2
    have hdir : ∀ u : Pt, dot u u = 1 →
        (∀ t : ℝ, 0 ≤ t → t ≤ ε → (p.1 + t * u.1, p.2 + t * u.2) ∈ frontier R) →
        u = e1 ∨ u = e2 := by
      intro u hun huf
      set t0 : ℝ := min ε (min ε1 ε2) / 2
      have ht0p : 0 < t0 := by positivity
      have ht0ε : t0 ≤ ε := by dsimp only [t0]; linarith [min_le_left ε (min ε1 ε2), min_le_right ε (min ε1 ε2), lt_min hε (lt_min hε1 hε2)]
      have hfu := (prod_frontier_iff hI1 hI2 hR _).mp (huf t0 ht0p.le ht0ε)
      have hcx : (toCoord c (p.1 + t0 * u.1, p.2 + t0 * u.2)).1 = x + t0 * dot (n1 c) u := by
        have h := congrArg Prod.fst hpc; simp only [toCoord, dot] at h ⊢; linear_combination h
      have hcy : (toCoord c (p.1 + t0 * u.1, p.2 + t0 * u.2)).2 = y + t0 * dot (n2 c) u := by
        have h := congrArg Prod.snd hpc; simp only [toCoord, dot] at h ⊢; linear_combination h
      rw [hcx, hcy] at hfu
      have hbn1 : |dot (n1 c) u| ≤ 1 := by
        have hns : (n1 c).1 * (n1 c).1 + (n1 c).2 * (n1 c).2 = 1 := hexNormal_norm_sq (c + 1)
        have hcs : dot (n1 c) u ^ 2 ≤ 1 := by
          unfold dot at hun ⊢
          nlinarith only [hns, hun, sq_nonneg ((n1 c).1 * u.2 - (n1 c).2 * u.1)]
        exact abs_le_of_sq_le_sq (by simpa using hcs) (by norm_num)
      have hbn2 : |dot (n2 c) u| ≤ 1 := by
        have hns : (n2 c).1 * (n2 c).1 + (n2 c).2 * (n2 c).2 = 1 := hexNormal_norm_sq (c + 2)
        have hcs : dot (n2 c) u ^ 2 ≤ 1 := by
          unfold dot at hun ⊢
          nlinarith only [hns, hun, sq_nonneg ((n2 c).1 * u.2 - (n2 c).2 * u.1)]
        exact abs_le_of_sq_le_sq (by simpa using hcs) (by norm_num)
      have ht0_min : t0 ≤ min ε1 ε2 := by
        dsimp only [t0]
        linarith only [min_le_right ε (min ε1 ε2), lt_min hε (lt_min hε1 hε2)]
      have ht0_1 : t0 ≤ ε1 := ht0_min.trans (min_le_left _ _)
      have ht0_2 : t0 ≤ ε2 := ht0_min.trans (min_le_right _ _)
      have ha_small : t0 * |dot (n1 c) u| ≤ ε1 := by
        nlinarith only [ht0p, ht0_1, hbn1, abs_nonneg (dot (n1 c) u)]
      have hb_small : t0 * |dot (n2 c) u| ≤ ε2 := by
        nlinarith only [ht0p, ht0_2, hbn2, abs_nonneg (dot (n2 c) u)]
      have hsign1 : 0 ≤ s1 * dot (n1 c) u := by
        by_contra hlt; push Not at hlt
        rcases hs1 with ⟨rfl, _, hno⟩ | ⟨rfl, _, hno⟩
        · exact hno (t0 * (-dot (n1 c) u)) (by nlinarith only [ht0p, hlt]) (by convert hfu.1 using 1; ring)
        · exact hno (t0 * dot (n1 c) u) (by nlinarith only [ht0p, hlt]) hfu.1
      have hsign2 : 0 ≤ s2 * dot (n2 c) u := by
        by_contra hlt; push Not at hlt
        rcases hs2 with ⟨rfl, _, hno⟩ | ⟨rfl, _, hno⟩
        · exact hno (t0 * (-dot (n2 c) u)) (by nlinarith only [ht0p, hlt]) (by convert hfu.2.1 using 1; ring)
        · exact hno (t0 * dot (n2 c) u) (by nlinarith only [ht0p, hlt]) hfu.2.1
      have hor : dot (n1 c) u = 0 ∨ dot (n2 c) u = 0 := by
        by_contra hboth; push Not at hboth
        have hs1ne : s1 ≠ 0 := by rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
        have hs2ne : s2 ≠ 0 := by rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
        have hpos1 : 0 < t0 * (s1 * dot (n1 c) u) :=
          mul_pos ht0p (lt_of_le_of_ne hsign1 (mul_ne_zero hs1ne hboth.1).symm)
        have hpos2 : 0 < t0 * (s2 * dot (n2 c) u) :=
          mul_pos ht0p (lt_of_le_of_ne hsign2 (mul_ne_zero hs2ne hboth.2).symm)
        have habs1 : s1 * dot (n1 c) u = |dot (n1 c) u| := by
          rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [one_mul] at hsign1 ⊢; exact (abs_of_nonneg hsign1).symm
          · rw [neg_one_mul] at hsign1 ⊢; exact (abs_of_nonpos (by linarith only [hsign1])).symm
        have habs2 : s2 * dot (n2 c) u = |dot (n2 c) u| := by
          rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [one_mul] at hsign2 ⊢; exact (abs_of_nonneg hsign2).symm
          · rw [neg_one_mul] at hsign2 ⊢; exact (abs_of_nonpos (by linarith only [hsign2])).symm
        have hin1 : x + t0 * dot (n1 c) u ∈ interior I1 := by
          have hle : t0 * (s1 * dot (n1 c) u) ≤ ε1 := by rw [habs1]; exact ha_small
          have hmem := (hE1 (t0 * (s1 * dot (n1 c) u)) hpos1.le hle).2 hpos1
          have heq : x + s1 * (t0 * (s1 * dot (n1 c) u)) = x + t0 * dot (n1 c) u := by
            linear_combination t0 * dot (n1 c) u * hs1sq
          rwa [heq] at hmem
        have hin2 : y + t0 * dot (n2 c) u ∈ interior I2 := by
          have hle : t0 * (s2 * dot (n2 c) u) ≤ ε2 := by rw [habs2]; exact hb_small
          have hmem := (hE2 (t0 * (s2 * dot (n2 c) u)) hpos2.le hle).2 hpos2
          have heq : y + s2 * (t0 * (s2 * dot (n2 c) u)) = y + t0 * dot (n2 c) u := by
            linear_combination t0 * dot (n2 c) u * hs2sq
          rwa [heq] at hmem
        rcases hfu.2.2 with h1 | h2
        · exact h1 hin1
        · exact h2 hin2
      have hs3ne : Real.sqrt 3 / 2 ≠ 0 := hs3p.ne'
      rcases hor with hz1 | hz2
      · right
        set k : ℝ := dot (n2 c) u / (Real.sqrt 3 / 2)
        have heq_k : u = (k * u20.1, k * u20.2) := by
          apply toCoord_inj c
          apply Prod.ext
          · simp only [toCoord, dot] at hn1u2 hz1 ⊢; linear_combination hz1 - k * hn1u2
          · have hgoal : (toCoord c u).2 = k * dot (n2 c) u20 := by
              change dot (n2 c) u = k * dot (n2 c) u20
              rw [hn2u2]; dsimp only [k]; field_simp [hs3ne]
            simpa [toCoord, dot, mul_add, mul_left_comm] using hgoal
        have hk_sq : k ^ 2 = 1 := by
          have h := congrArg (fun v => dot v v) heq_k
          rw [hun] at h
          have hr : dot (k * u20.1, k * u20.2) (k * u20.1, k * u20.2) = k ^ 2 * dot u20 u20 := by
            unfold dot; ring
          rw [hr, hu2n, mul_one] at h
          exact h.symm
        have hks2 : k = s2 := by
          have hsk_nn : 0 ≤ s2 * k := by dsimp only [k]; rw [← mul_div_assoc]; exact div_nonneg hsign2 hs3p.le
          have hsk_sq : (s2 * k) ^ 2 = 1 := by rw [mul_pow, hs2sq, hk_sq, one_mul]
          have hsk_one : s2 * k = 1 := by nlinarith only [hsk_nn, hsk_sq]
          linear_combination s2 * hsk_one - k * hs2sq
        rw [heq_k, hks2]
      · left
        set k : ℝ := dot (n1 c) u / (Real.sqrt 3 / 2)
        have heq_k : u = (k * u10.1, k * u10.2) := by
          apply toCoord_inj c
          apply Prod.ext
          · have hgoal : (toCoord c u).1 = k * dot (n1 c) u10 := by
              change dot (n1 c) u = k * dot (n1 c) u10
              rw [hn1u1]; dsimp only [k]; field_simp [hs3ne]
            simpa [toCoord, dot, mul_add, mul_left_comm] using hgoal
          · simp only [toCoord, dot] at hn2u1 hz2 ⊢; linear_combination hz2 - k * hn2u1
        have hk_sq : k ^ 2 = 1 := by
          have h := congrArg (fun v => dot v v) heq_k
          rw [hun] at h
          have hr : dot (k * u10.1, k * u10.2) (k * u10.1, k * u10.2) = k ^ 2 * dot u10 u10 := by
            unfold dot; ring
          rw [hr, hu1n, mul_one] at h
          exact h.symm
        have hks1 : k = s1 := by
          have hsk_nn : 0 ≤ s1 * k := by dsimp only [k]; rw [← mul_div_assoc]; exact div_nonneg hsign1 hs3p.le
          have hsk_sq : (s1 * k) ^ 2 = 1 := by rw [mul_pow, hs1sq, hk_sq, one_mul]
          have hsk_one : s1 * k = 1 := by nlinarith only [hsk_nn, hsk_sq]
          linear_combination s1 * hsk_one - k * hs1sq
        rw [heq_k, hks1]
    rcases hdir u1 hu1 (fun t h0 h1 => (hfr t h0 h1).1) with rfl | rfl <;>
      rcases hdir u2 hu2 (fun t h0 h1 => (hfr t h0 h1).2) with rfl | rfl
    · exact absurd rfl hune
    · rw [← hucos, hde]
    · rw [← hucos, show dot e2 e1 = dot e1 e2 by unfold dot; ring, hde]
    · exact absurd rfl hune
  · intro hcos
    subst hcos
    obtain ⟨ε1, hε1, hE1⟩ := heps1
    obtain ⟨ε2, hε2, hE2⟩ := heps2
    have h1ne2 : e1 ≠ e2 := by
      intro heq
      have := congrArg (fun v => dot (n1 c) v) heq
      simp only [dot] at hn1u1 hn1u2 this
      dsimp only [e1, e2] at this
      have hz : s1 * (Real.sqrt 3 / 2) = 0 := by linear_combination this - s1 * hn1u1 + s2 * hn1u2
      rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
    have h1nopp : e1 ≠ (-e2.1, -e2.2) := by
      intro heq
      have := congrArg (fun v => dot (n1 c) v) heq
      simp only [dot] at hn1u1 hn1u2 this
      dsimp only [e1, e2] at this
      have hz : s1 * (Real.sqrt 3 / 2) = 0 := by linear_combination this - s1 * hn1u1 - s2 * hn1u2
      rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
    refine ⟨hpmem, hext, e1, e2, he1n, he2n, h1ne2, h1nopp, hde,
      min ε1 ε2 / (Real.sqrt 3 / 2), by positivity, fun t ht0 htε => ?_⟩
    have hts : t * (Real.sqrt 3 / 2) ≤ min ε1 ε2 := by
      have := (le_div_iff₀ hs3p).mp htε; linarith
    constructor
    · rw [prod_frontier_iff hI1 hI2 hR]
      have hx' : (toCoord c (p.1 + t * e1.1, p.2 + t * e1.2)).1 = x + s1 * (t * (Real.sqrt 3 / 2)) := by
        have h := congrArg Prod.fst hpc; simp only [toCoord, dot] at h hn1u1 ⊢; dsimp only [e1]; linear_combination h + t * s1 * hn1u1
      have hy' : (toCoord c (p.1 + t * e1.1, p.2 + t * e1.2)).2 = y := by
        have h := congrArg Prod.snd hpc; simp only [toCoord, dot] at h hn2u1 ⊢; dsimp only [e1]; linear_combination h + t * s1 * hn2u1
      rw [hx', hy']
      exact ⟨(hE1 _ (by positivity) (hts.trans (min_le_left _ _))).1, hymem, Or.inr hy_nint⟩
    · rw [prod_frontier_iff hI1 hI2 hR]
      have hx' : (toCoord c (p.1 + t * e2.1, p.2 + t * e2.2)).1 = x := by
        have h := congrArg Prod.fst hpc; simp only [toCoord, dot] at h hn1u2 ⊢; dsimp only [e2]; linear_combination h + t * s2 * hn1u2
      have hy' : (toCoord c (p.1 + t * e2.1, p.2 + t * e2.2)).2 = y + s2 * (t * (Real.sqrt 3 / 2)) := by
        have h := congrArg Prod.snd hpc; simp only [toCoord, dot] at h hn2u2 ⊢; dsimp only [e2]; linear_combination h + t * s2 * hn2u2
      rw [hx', hy']
      exact ⟨hxmem, (hE2 _ (by positivity) (hts.trans (min_le_right _ _))).1, Or.inl hx_nint⟩

private lemma not_isCorner_of_int {c : Fin 3} {I1 I2 : Set ℝ}
    (hI1 : IsProperInterval I1) (hI2 : IsProperInterval I2)
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2})
    {p : Pt} (h : (toCoord c p).1 ∈ interior I1 ∨ (toCoord c p).2 ∈ interior I2) :
    ¬ IsCorner R p := by
  rintro ⟨_, hpmem, hext, _⟩
  rw [hR] at hpmem
  rcases h with h1 | h2
  · obtain ⟨δ, hδ, ha, hb⟩ := (interior_proper_mem I1 hI1 _).mp h1
    set v : Pt := (δ * (b1 c).1, δ * (b1 c).2)
    have hpv : (p.1 + v.1, p.2 + v.2) ∈ R := by
      rw [hR]; refine ⟨?_, ?_⟩
      · have h11 := dot_n1_b1 c; unfold dot at h11
        have : (toCoord c (p.1 + v.1, p.2 + v.2)).1 = (toCoord c p).1 + δ := by
          simp only [toCoord, dot, v]; linear_combination δ * h11
        rwa [this]
      · have h21 := dot_n2_b1 c; unfold dot at h21
        have : (toCoord c (p.1 + v.1, p.2 + v.2)).2 = (toCoord c p).2 := by
          simp only [toCoord, dot, v]; linear_combination δ * h21
        rw [this]; exact hpmem.2
    have hmv : (p.1 - v.1, p.2 - v.2) ∈ R := by
      rw [hR]; refine ⟨?_, ?_⟩
      · have h11 := dot_n1_b1 c; unfold dot at h11
        have : (toCoord c (p.1 - v.1, p.2 - v.2)).1 = (toCoord c p).1 - δ := by
          simp only [toCoord, dot, v]; linear_combination -δ * h11
        rwa [this]
      · have h21 := dot_n2_b1 c; unfold dot at h21
        have : (toCoord c (p.1 - v.1, p.2 - v.2)).2 = (toCoord c p).2 := by
          simp only [toCoord, dot, v]; linear_combination -δ * h21
        rw [this]; exact hpmem.2
    have hv0 := hext v hpv hmv
    have := congrArg (fun q => dot (n1 c) q) hv0
    have h11 := dot_n1_b1 c; simp only [dot, v] at h11 this
    have : δ = 0 := by linear_combination this - δ * h11
    exact hδ.ne' this
  · obtain ⟨δ, hδ, ha, hb⟩ := (interior_proper_mem I2 hI2 _).mp h2
    set v : Pt := (δ * (b2 c).1, δ * (b2 c).2)
    have hpv : (p.1 + v.1, p.2 + v.2) ∈ R := by
      rw [hR]; refine ⟨?_, ?_⟩
      · have h12 := dot_n1_b2 c; unfold dot at h12
        have : (toCoord c (p.1 + v.1, p.2 + v.2)).1 = (toCoord c p).1 := by
          simp only [toCoord, dot, v]; linear_combination δ * h12
        rw [this]; exact hpmem.1
      · have h22 := dot_n2_b2 c; unfold dot at h22
        have : (toCoord c (p.1 + v.1, p.2 + v.2)).2 = (toCoord c p).2 + δ := by
          simp only [toCoord, dot, v]; linear_combination δ * h22
        rwa [this]
    have hmv : (p.1 - v.1, p.2 - v.2) ∈ R := by
      rw [hR]; refine ⟨?_, ?_⟩
      · have h12 := dot_n1_b2 c; unfold dot at h12
        have : (toCoord c (p.1 - v.1, p.2 - v.2)).1 = (toCoord c p).1 := by
          simp only [toCoord, dot, v]; linear_combination -δ * h12
        rw [this]; exact hpmem.1
      · have h22 := dot_n2_b2 c; unfold dot at h22
        have : (toCoord c (p.1 - v.1, p.2 - v.2)).2 = (toCoord c p).2 - δ := by
          simp only [toCoord, dot, v]; linear_combination -δ * h22
        rwa [this]
    have hv0 := hext v hpv hmv
    have := congrArg (fun q => dot (n2 c) q) hv0
    have h22 := dot_n2_b2 c; simp only [dot, v] at h22 this
    have : δ = 0 := by linear_combination this - δ * h22
    exact hδ.ne' this

private lemma not_bounded_of_ray {c : Fin 3} {I1 I2 : Set ℝ}
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2})
    (h : (∃ x0 ∈ I1, ∀ t : ℝ, 0 ≤ t → ∃ y ∈ I2, t ≤ |y|) ∨
         (∃ y0 ∈ I2, ∀ t : ℝ, 0 ≤ t → ∃ x ∈ I1, t ≤ |x|)) :
    ¬ IsBoundedPt R := by
  rintro ⟨M, hM⟩
  have hbound : ∀ p ∈ R, |dot (n1 c) p| ≤ 2 * max M 0 ∧ |dot (n2 c) p| ≤ 2 * max M 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hM p hp
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hn1 : |(n1 c).1| ≤ 1 ∧ |(n1 c).2| ≤ 1 := by
      have hs : (n1 c).1 * (n1 c).1 + (n1 c).2 * (n1 c).2 = 1 := hexNormal_norm_sq (c + 1)
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (n1 c).2]) (by norm_num),
             abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (n1 c).1]) (by norm_num)⟩
    have hn2 : |(n2 c).1| ≤ 1 ∧ |(n2 c).2| ≤ 1 := by
      have hs : (n2 c).1 * (n2 c).1 + (n2 c).2 * (n2 c).2 = 1 := hexNormal_norm_sq (c + 2)
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (n2 c).2]) (by norm_num),
             abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (n2 c).1]) (by norm_num)⟩
    constructor
    · calc |dot (n1 c) p| = |(n1 c).1 * p.1 + (n1 c).2 * p.2| := rfl
        _ ≤ |(n1 c).1 * p.1| + |(n1 c).2 * p.2| := abs_add_le _ _
        _ = |(n1 c).1| * |p.1| + |(n1 c).2| * |p.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * max M 0 + 1 * max M 0 := by
            nlinarith [abs_nonneg (n1 c).1, abs_nonneg (n1 c).2, abs_nonneg p.1, abs_nonneg p.2,
              le_max_left M 0]
        _ = 2 * max M 0 := by ring
    · calc |dot (n2 c) p| = |(n2 c).1 * p.1 + (n2 c).2 * p.2| := rfl
        _ ≤ |(n2 c).1 * p.1| + |(n2 c).2 * p.2| := abs_add_le _ _
        _ = |(n2 c).1| * |p.1| + |(n2 c).2| * |p.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * max M 0 + 1 * max M 0 := by
            nlinarith [abs_nonneg (n2 c).1, abs_nonneg (n2 c).2, abs_nonneg p.1, abs_nonneg p.2,
              le_max_left M 0]
        _ = 2 * max M 0 := by ring
  set T : ℝ := 2 * max M 0 + 1
  have hT : 0 ≤ T := by positivity
  rcases h with ⟨x0, hx0, hray⟩ | ⟨y0, hy0, hray⟩
  · obtain ⟨y, hy, hly⟩ := hray T hT
    have hp : fromCoord c (x0, y) ∈ R := by rw [hR]; simp [toCoord_fromCoord, hx0, hy]
    have hb := (hbound _ hp).2
    have hcy : dot (n2 c) (fromCoord c (x0, y)) = y := congrArg Prod.snd (toCoord_fromCoord c (x0, y))
    rw [hcy] at hb; linarith
  · obtain ⟨x, hx, hlx⟩ := hray T hT
    have hp : fromCoord c (x, y0) ∈ R := by rw [hR]; simp [toCoord_fromCoord, hx, hy0]
    have hb := (hbound _ hp).1
    have hcx : dot (n1 c) (fromCoord c (x, y0)) = x := congrArg Prod.fst (toCoord_fromCoord c (x, y0))
    rw [hcx] at hb; linarith

private lemma bounded_of_Icc {c : Fin 3} {a1 b1' a2 b2' : ℝ}
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ Set.Icc a1 b1' ∧ (toCoord c p).2 ∈ Set.Icc a2 b2'}) :
    IsBoundedPt R := by
  set K1 := max |a1| |b1'|
  set K2 := max |a2| |b2'|
  set B := |(b1 c).1| + |(b1 c).2| + |(b2 c).1| + |(b2 c).2|
  refine ⟨(K1 + K2) * B, fun p hp => ?_⟩
  rw [hR] at hp
  have hx : |(toCoord c p).1| ≤ K1 := abs_le.mpr ⟨by linarith [neg_abs_le a1, le_max_left |a1| |b1'|, hp.1.1],
    by linarith [le_abs_self b1', le_max_right |a1| |b1'|, hp.1.2]⟩
  have hy : |(toCoord c p).2| ≤ K2 := abs_le.mpr ⟨by linarith [neg_abs_le a2, le_max_left |a2| |b2'|, hp.2.1],
    by linarith [le_abs_self b2', le_max_right |a2| |b2'|, hp.2.2]⟩
  have heq := fromCoord_toCoord c p
  have hp1 : p.1 = (toCoord c p).1 * (b1 c).1 + (toCoord c p).2 * (b2 c).1 :=
    (congrArg Prod.fst heq).symm
  have hp2 : p.2 = (toCoord c p).1 * (b1 c).2 + (toCoord c p).2 * (b2 c).2 :=
    (congrArg Prod.snd heq).symm
  have hK1 : 0 ≤ K1 := le_trans (abs_nonneg _) (le_max_left _ _)
  have hK2 : 0 ≤ K2 := le_trans (abs_nonneg _) (le_max_left _ _)
  constructor
  · rw [hp1]
    calc |(toCoord c p).1 * (b1 c).1 + (toCoord c p).2 * (b2 c).1|
        ≤ |(toCoord c p).1| * |(b1 c).1| + |(toCoord c p).2| * |(b2 c).1| := by
            simpa [abs_mul] using abs_add_le ((toCoord c p).1 * (b1 c).1) ((toCoord c p).2 * (b2 c).1)
      _ ≤ (K1 + K2) * B := by
            dsimp only [B]; nlinarith [abs_nonneg (b1 c).1, abs_nonneg (b1 c).2,
              abs_nonneg (b2 c).1, abs_nonneg (b2 c).2]
  · rw [hp2]
    calc |(toCoord c p).1 * (b1 c).2 + (toCoord c p).2 * (b2 c).2|
        ≤ |(toCoord c p).1| * |(b1 c).2| + |(toCoord c p).2| * |(b2 c).2| := by
            simpa [abs_mul] using abs_add_le ((toCoord c p).1 * (b1 c).2) ((toCoord c p).2 * (b2 c).2)
      _ ≤ (K1 + K2) * B := by
            dsimp only [B]; nlinarith [abs_nonneg (b1 c).1, abs_nonneg (b1 c).2,
              abs_nonneg (b2 c).1, abs_nonneg (b2 c).2]

private lemma corner_imp_ends {c : Fin 3} {I1 I2 : Set ℝ}
    (hI1 : IsProperInterval I1) (hI2 : IsProperInterval I2)
    {R : Set Pt} (hR : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2})
    {p : Pt} (hp : IsCorner R p) :
    (toCoord c p).1 ∈ I1 ∧ (toCoord c p).1 ∉ interior I1 ∧
    (toCoord c p).2 ∈ I2 ∧ (toCoord c p).2 ∉ interior I2 := by
  have hmem : p ∈ R := by obtain ⟨_, h, _⟩ := hp; exact h
  rw [hR] at hmem
  by_contra h
  apply not_isCorner_of_int hI1 hI2 hR _ hp
  push Not at h
  by_cases h1 : (toCoord c p).1 ∈ interior I1
  · exact Or.inl h1
  · exact Or.inr (h hmem.1 h1 hmem.2)

private lemma fromCoord_inj_pair (c : Fin 3) {x1 y1 x2 y2 : ℝ}
    (h : fromCoord c (x1, y1) = fromCoord c (x2, y2)) : x1 = x2 ∧ y1 = y2 := by
  have := congrArg (toCoord c) h
  rw [toCoord_fromCoord, toCoord_fromCoord] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

private lemma part2_classify (c : Fin 3) (R : Set Pt)
    (hhex : IsHexRegion c R) (hint : HasNonemptyInt R) :
    IsParallelogram R ∨ IsHalfStrip R ∨ IsSector60 R ∨ IsSector120 R ∨
    IsStrip c R ∨ IsHalfPlane c R ∨ R = Set.univ := by
  obtain ⟨L, U, rfl⟩ := hhex
  set R : Set Pt := {p : Pt | ∀ j : Fin 3, j ≠ c →
    (∀ a ∈ L j, a ≤ dot (hexNormal j) p) ∧ (∀ b ∈ U j, dot (hexNormal j) p ≤ b)}
  set I1 : Set ℝ := {x : ℝ | (∀ a ∈ L (c + 1), a ≤ x) ∧ (∀ b ∈ U (c + 1), x ≤ b)}
  set I2 : Set ℝ := {y : ℝ | (∀ a ∈ L (c + 2), a ≤ y) ∧ (∀ b ∈ U (c + 2), y ≤ b)}
  have hR_eq : R = {p : Pt | (toCoord c p).1 ∈ I1 ∧ (toCoord c p).2 ∈ I2} := by
    ext p; simp only [R, I1, I2, toCoord, n1, n2, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨h (c + 1) (j1_ne_c c), h (c + 2) (j2_ne_c c)⟩
    · intro ⟨h1, h2⟩ j hj
      rcases j_cases c j hj with rfl | rfl
      · exact h1
      · exact h2
  obtain ⟨p0, ε, hε, hball⟩ := hint
  have hI1_mid : ∃ x δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t - x| < δ → (∀ a ∈ L (c + 1), a ≤ t) ∧ (∀ b ∈ U (c + 1), t ≤ b) := by
    set B := |(b1 c).1| + |(b1 c).2| + 1
    have hB : 0 < B := by positivity
    refine ⟨(toCoord c p0).1, ε / B, by positivity, fun t ht => ?_⟩
    set q := fromCoord c (t, (toCoord c p0).2)
    have hq_diff : q.1 - p0.1 = (t - (toCoord c p0).1) * (b1 c).1 ∧
        q.2 - p0.2 = (t - (toCoord c p0).1) * (b1 c).2 := by
      have hp0 := fromCoord_toCoord c p0
      have e1 := congrArg Prod.fst hp0
      have e2 := congrArg Prod.snd hp0
      dsimp only [q, fromCoord] at e1 e2 ⊢
      constructor <;> linarith
    have hq_mem : q ∈ R := by
      apply hball
      · rw [hq_diff.1, abs_mul]
        have h1 : |t - (toCoord c p0).1| * B < ε := by rwa [lt_div_iff₀ hB] at ht
        nlinarith [abs_nonneg (t - (toCoord c p0).1), abs_nonneg (b1 c).1, abs_nonneg (b1 c).2]
      · rw [hq_diff.2, abs_mul]
        have h1 : |t - (toCoord c p0).1| * B < ε := by rwa [lt_div_iff₀ hB] at ht
        nlinarith [abs_nonneg (t - (toCoord c p0).1), abs_nonneg (b1 c).1, abs_nonneg (b1 c).2]
    rw [hR_eq] at hq_mem
    have hqc : (toCoord c q).1 = t := congrArg Prod.fst (toCoord_fromCoord c (t, (toCoord c p0).2))
    have h1 := hq_mem.1; rwa [hqc] at h1
  have hI2_mid : ∃ y δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t - y| < δ → (∀ a ∈ L (c + 2), a ≤ t) ∧ (∀ b ∈ U (c + 2), t ≤ b) := by
    set B := |(b2 c).1| + |(b2 c).2| + 1
    have hB : 0 < B := by positivity
    refine ⟨(toCoord c p0).2, ε / B, by positivity, fun t ht => ?_⟩
    set q := fromCoord c ((toCoord c p0).1, t)
    have hq_diff : q.1 - p0.1 = (t - (toCoord c p0).2) * (b2 c).1 ∧
        q.2 - p0.2 = (t - (toCoord c p0).2) * (b2 c).2 := by
      have hp0 := fromCoord_toCoord c p0
      have e1 := congrArg Prod.fst hp0
      have e2 := congrArg Prod.snd hp0
      dsimp only [q, fromCoord] at e1 e2 ⊢
      constructor <;> linarith
    have hq_mem : q ∈ R := by
      apply hball
      · rw [hq_diff.1, abs_mul]
        have h1 : |t - (toCoord c p0).2| * B < ε := by rwa [lt_div_iff₀ hB] at ht
        nlinarith [abs_nonneg (t - (toCoord c p0).2), abs_nonneg (b2 c).1, abs_nonneg (b2 c).2]
      · rw [hq_diff.2, abs_mul]
        have h1 : |t - (toCoord c p0).2| * B < ε := by rwa [lt_div_iff₀ hB] at ht
        nlinarith [abs_nonneg (t - (toCoord c p0).2), abs_nonneg (b2 c).1, abs_nonneg (b2 c).2]
    rw [hR_eq] at hq_mem
    have hqc : (toCoord c q).2 = t := congrArg Prod.snd (toCoord_fromCoord c ((toCoord c p0).1, t))
    have h2 := hq_mem.2; rwa [hqc] at h2
  have hI1 : IsProperInterval I1 := classify_interval _ _ hI1_mid
  have hI2 : IsProperInterval I2 := classify_interval _ _ hI2_mid
  have hu := (b_dot_b_unit c).2.2.2.2.2.2
  set d0 : ℝ := dot (Real.sqrt 3 / 2 * (b1 c).1, Real.sqrt 3 / 2 * (b1 c).2)
    (Real.sqrt 3 / 2 * (b2 c).1, Real.sqrt 3 / 2 * (b2 c).2)
  have hd0 : d0 = 1 / 2 ∨ d0 = -1 / 2 := hu
  -- Helper lemmas for endpoint properties of Icc/Ici/Iic
  have icc_lo : ∀ {a b : ℝ}, a < b → a ∈ Set.Icc a b ∧ ∀ s > 0, a - s ∉ Set.Icc a b :=
    fun hab => ⟨⟨le_rfl, hab.le⟩, fun s hs h => by linarith [h.1]⟩
  have icc_hi : ∀ {a b : ℝ}, a < b → b ∈ Set.Icc a b ∧ ∀ s > 0, b + s ∉ Set.Icc a b :=
    fun hab => ⟨⟨hab.le, le_rfl⟩, fun s hs h => by linarith [h.2]⟩
  have ici_lo : ∀ (a : ℝ), a ∈ Set.Ici a ∧ ∀ s > 0, a - s ∉ Set.Ici a :=
    fun a => ⟨show a ≤ a from le_rfl, fun s hs h => by linarith [show a ≤ a - s from h]⟩
  have iic_hi : ∀ (b : ℝ), b ∈ Set.Iic b ∧ ∀ s > 0, b + s ∉ Set.Iic b :=
    fun b => ⟨show b ≤ b from le_rfl, fun s hs h => by linarith [show b + s ≤ b from h]⟩
  -- 16 cases on (I1, I2)
  have hI1p := hI1
  have hI2p := hI2
  rcases hI1p with ⟨a1, b1', h1ab, hI1e⟩ | ⟨a1, hI1e⟩ | ⟨b1', hI1e⟩ | hI1e <;>
    rcases hI2p with ⟨a2, b2', h2ab, hI2e⟩ | ⟨a2, hI2e⟩ | ⟨b2', hI2e⟩ | hI2e
  -- Case 1: (Icc, Icc) => Parallelogram
  · left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨bounded_of_Icc hR_eq, ?_⟩
    set p_ll := fromCoord c (a1, a2)
    set p_hh := fromCoord c (b1', b2')
    set p_lh := fromCoord c (a1, b2')
    set p_hl := fromCoord c (b1', a2)
    have hcll := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, icc_lo h1ab⟩) (Or.inl ⟨rfl, icc_lo h2ab⟩)
    have hchh := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, icc_hi h1ab⟩) (Or.inr ⟨rfl, icc_hi h2ab⟩)
    have hclh := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, icc_lo h1ab⟩) (Or.inr ⟨rfl, icc_hi h2ab⟩)
    have hchl := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, icc_hi h1ab⟩) (Or.inl ⟨rfl, icc_lo h2ab⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p_ll ∨ p = p_hh ∨ p = p_lh ∨ p = p_hl := by
      intro p
      constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Icc] at hni1 hni2
        have hx : (toCoord c p).1 = a1 ∨ (toCoord c p).1 = b1' := by
          by_contra hne; push Not at hne
          exact hni1 ⟨lt_of_le_of_ne hm1.1 hne.1.symm, lt_of_le_of_ne hm1.2 hne.2⟩
        have hy : (toCoord c p).2 = a2 ∨ (toCoord c p).2 = b2' := by
          by_contra hne; push Not at hne
          exact hni2 ⟨lt_of_le_of_ne hm2.1 hne.1.symm, lt_of_le_of_ne hm2.2 hne.2⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; right; left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; right; right; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨_, (hcll _).mpr rfl⟩
        · exact ⟨_, (hchh _).mpr rfl⟩
        · exact ⟨_, (hclh _).mpr rfl⟩
        · exact ⟨_, (hchl _).mpr rfl⟩
    have d_ll_hh : p_ll ≠ p_hh := fun h => by linarith [(fromCoord_inj_pair c h).1]
    have d_ll_lh : p_ll ≠ p_lh := fun h => by linarith [(fromCoord_inj_pair c h).2]
    have d_ll_hl : p_ll ≠ p_hl := fun h => by linarith [(fromCoord_inj_pair c h).1]
    have d_hh_lh : p_hh ≠ p_lh := fun h => by linarith [(fromCoord_inj_pair c h).1]
    have d_hh_hl : p_hh ≠ p_hl := fun h => by linarith [(fromCoord_inj_pair c h).2]
    have d_lh_hl : p_lh ≠ p_hl := fun h => by linarith [(fromCoord_inj_pair c h).1]
    rcases hd0 with hd0' | hd0'
    · exact ⟨p_ll, p_hh, p_lh, p_hl, d_ll_hh, d_ll_lh, d_ll_hl, d_hh_lh, d_hh_hl, d_lh_hl, hiff,
        (hcll _).mpr (by linarith), (hchh _).mpr (by linarith),
        (hclh _).mpr (by linarith), (hchl _).mpr (by linarith)⟩
    · exact ⟨p_lh, p_hl, p_ll, p_hh, d_lh_hl, d_ll_lh.symm, d_hh_lh.symm, d_ll_hl.symm, d_hh_hl.symm, d_ll_hh,
        fun p => by rw [hiff]; tauto,
        (hclh _).mpr (by linarith), (hchl _).mpr (by linarith),
        (hcll _).mpr (by linarith), (hchh _).mpr (by linarith)⟩
  -- Case 2: (Icc, Ici) => HalfStrip
  · right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨not_bounded_of_ray hR_eq (Or.inl ⟨a1, ⟨le_rfl, h1ab.le⟩, fun t ht => ⟨max a2 t, Set.mem_Ici.mpr (le_max_left _ _), by rw [abs_of_nonneg (by linarith [le_max_right a2 t])]; exact le_max_right _ _⟩⟩), ?_⟩
    set p1 := fromCoord c (a1, a2)
    set p2 := fromCoord c (b1', a2)
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, icc_lo h1ab⟩) (Or.inl ⟨rfl, ici_lo a2⟩)
    have hc2 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, icc_hi h1ab⟩) (Or.inl ⟨rfl, ici_lo a2⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 ∨ p = p2 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Icc] at hni1; rw [interior_Ici] at hni2
        have hy : (toCoord c p).2 = a2 := le_antisymm (not_lt.mp hni2) hm2
        have hx : (toCoord c p).1 = a1 ∨ (toCoord c p).1 = b1' := by
          by_contra hne; push Not at hne
          exact hni1 ⟨lt_of_le_of_ne hm1.1 hne.1.symm, lt_of_le_of_ne hm1.2 hne.2⟩
        rcases hx with hx | hx
        · left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
      · rintro (rfl | rfl)
        · exact ⟨_, (hc1 _).mpr rfl⟩
        · exact ⟨_, (hc2 _).mpr rfl⟩
    have hne : p1 ≠ p2 := fun h => by linarith [(fromCoord_inj_pair c h).1]
    rcases hd0 with hd0' | hd0'
    · exact ⟨p1, p2, hne, hiff, (hc1 _).mpr (by linarith), (hc2 _).mpr (by linarith)⟩
    · exact ⟨p2, p1, hne.symm, fun p => by rw [hiff]; tauto, (hc2 _).mpr (by linarith), (hc1 _).mpr (by linarith)⟩
  -- Case 3: (Icc, Iic) => HalfStrip
  · right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨not_bounded_of_ray hR_eq (Or.inl ⟨a1, ⟨le_rfl, h1ab.le⟩, fun t ht => ⟨min b2' (-t), Set.mem_Iic.mpr (min_le_left _ _), by have : min b2' (-t) ≤ -t := min_le_right _ _; linarith [neg_abs_le (min b2' (-t))]⟩⟩), ?_⟩
    set p1 := fromCoord c (a1, b2')
    set p2 := fromCoord c (b1', b2')
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, icc_lo h1ab⟩) (Or.inr ⟨rfl, iic_hi b2'⟩)
    have hc2 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, icc_hi h1ab⟩) (Or.inr ⟨rfl, iic_hi b2'⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 ∨ p = p2 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Icc] at hni1; rw [interior_Iic] at hni2
        have hy : (toCoord c p).2 = b2' := le_antisymm hm2 (not_lt.mp hni2)
        have hx : (toCoord c p).1 = a1 ∨ (toCoord c p).1 = b1' := by
          by_contra hne; push Not at hne
          exact hni1 ⟨lt_of_le_of_ne hm1.1 hne.1.symm, lt_of_le_of_ne hm1.2 hne.2⟩
        rcases hx with hx | hx
        · left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
      · rintro (rfl | rfl)
        · exact ⟨_, (hc1 _).mpr rfl⟩
        · exact ⟨_, (hc2 _).mpr rfl⟩
    have hne : p1 ≠ p2 := fun h => by linarith [(fromCoord_inj_pair c h).1]
    rcases hd0 with hd0' | hd0'
    · exact ⟨p2, p1, hne.symm, fun p => by rw [hiff]; tauto, (hc2 _).mpr (by linarith), (hc1 _).mpr (by linarith)⟩
    · exact ⟨p1, p2, hne, hiff, (hc1 _).mpr (by linarith), (hc2 _).mpr (by linarith)⟩
  -- Case 4: (Icc, univ) => Strip
  · right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.2.2; simp at this,
      not_bounded_of_ray hR_eq (Or.inl ⟨a1, ⟨le_rfl, h1ab.le⟩, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 1, j1_ne_c c, a1, b1', h1ab, ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n1]
  -- Case 5: (Ici, Icc) => HalfStrip
  · right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨not_bounded_of_ray hR_eq (Or.inr ⟨a2, ⟨le_rfl, h2ab.le⟩, fun t ht => ⟨max a1 t, Set.mem_Ici.mpr (le_max_left _ _), by rw [abs_of_nonneg (by linarith [le_max_right a1 t])]; exact le_max_right _ _⟩⟩), ?_⟩
    set p1 := fromCoord c (a1, a2)
    set p2 := fromCoord c (a1, b2')
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, ici_lo a1⟩) (Or.inl ⟨rfl, icc_lo h2ab⟩)
    have hc2 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, ici_lo a1⟩) (Or.inr ⟨rfl, icc_hi h2ab⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 ∨ p = p2 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Ici] at hni1; rw [interior_Icc] at hni2
        have hx : (toCoord c p).1 = a1 := le_antisymm (not_lt.mp hni1) hm1
        have hy : (toCoord c p).2 = a2 ∨ (toCoord c p).2 = b2' := by
          by_contra hne; push Not at hne
          exact hni2 ⟨lt_of_le_of_ne hm2.1 hne.1.symm, lt_of_le_of_ne hm2.2 hne.2⟩
        rcases hy with hy | hy
        · left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
      · rintro (rfl | rfl)
        · exact ⟨_, (hc1 _).mpr rfl⟩
        · exact ⟨_, (hc2 _).mpr rfl⟩
    have hne : p1 ≠ p2 := fun h => by linarith [(fromCoord_inj_pair c h).2]
    rcases hd0 with hd0' | hd0'
    · exact ⟨p1, p2, hne, hiff, (hc1 _).mpr (by linarith), (hc2 _).mpr (by linarith)⟩
    · exact ⟨p2, p1, hne.symm, fun p => by rw [hiff]; tauto, (hc2 _).mpr (by linarith), (hc1 _).mpr (by linarith)⟩
  -- Case 6: (Ici, Ici) => Sector60 or Sector120
  · rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    have hunb : ¬ IsBoundedPt R := not_bounded_of_ray hR_eq
      (Or.inl ⟨a1, Set.mem_Ici.mpr le_rfl, fun t ht => ⟨max a2 t, Set.mem_Ici.mpr (le_max_left _ _), by rw [abs_of_nonneg (by linarith [le_max_right a2 t])]; exact le_max_right _ _⟩⟩)
    set p1 := fromCoord c (a1, a2)
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, ici_lo a1⟩) (Or.inl ⟨rfl, ici_lo a2⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Ici] at hni1 hni2
        exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext (le_antisymm (not_lt.mp hni1) hm1) (le_antisymm (not_lt.mp hni2) hm2)))
      · rintro rfl; exact ⟨_, (hc1 _).mpr rfl⟩
    rcases hd0 with hd0' | hd0'
    · right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
    · right; right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
  -- Case 7: (Ici, Iic) => Sector60 or Sector120
  · rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    have hunb : ¬ IsBoundedPt R := not_bounded_of_ray hR_eq
      (Or.inr ⟨b2', Set.mem_Iic.mpr le_rfl, fun t ht => ⟨max a1 t, Set.mem_Ici.mpr (le_max_left _ _), by rw [abs_of_nonneg (by linarith [le_max_right a1 t])]; exact le_max_right _ _⟩⟩)
    set p1 := fromCoord c (a1, b2')
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inl ⟨rfl, ici_lo a1⟩) (Or.inr ⟨rfl, iic_hi b2'⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Ici] at hni1; rw [interior_Iic] at hni2
        exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext (le_antisymm (not_lt.mp hni1) hm1) (le_antisymm hm2 (not_lt.mp hni2))))
      · rintro rfl; exact ⟨_, (hc1 _).mpr rfl⟩
    rcases hd0 with hd0' | hd0'
    · right; right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
    · right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
  -- Case 8: (Ici, univ) => HalfPlane
  · right; right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.2.2; simp at this,
      not_bounded_of_ray hR_eq (Or.inl ⟨a1, Set.mem_Ici.mpr le_rfl, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 1, j1_ne_c c, a1, Or.inl ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n1]
  -- Case 9: (Iic, Icc) => HalfStrip
  · right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨not_bounded_of_ray hR_eq (Or.inr ⟨a2, ⟨le_rfl, h2ab.le⟩, fun t ht => ⟨min b1' (-t), Set.mem_Iic.mpr (min_le_left _ _), by have : min b1' (-t) ≤ -t := min_le_right _ _; linarith [neg_abs_le (min b1' (-t))]⟩⟩), ?_⟩
    set p1 := fromCoord c (b1', a2)
    set p2 := fromCoord c (b1', b2')
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, iic_hi b1'⟩) (Or.inl ⟨rfl, icc_lo h2ab⟩)
    have hc2 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, iic_hi b1'⟩) (Or.inr ⟨rfl, icc_hi h2ab⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 ∨ p = p2 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Iic] at hni1; rw [interior_Icc] at hni2
        have hx : (toCoord c p).1 = b1' := le_antisymm hm1 (not_lt.mp hni1)
        have hy : (toCoord c p).2 = a2 ∨ (toCoord c p).2 = b2' := by
          by_contra hne; push Not at hne
          exact hni2 ⟨lt_of_le_of_ne hm2.1 hne.1.symm, lt_of_le_of_ne hm2.2 hne.2⟩
        rcases hy with hy | hy
        · left; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
        · right; exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext hx hy))
      · rintro (rfl | rfl)
        · exact ⟨_, (hc1 _).mpr rfl⟩
        · exact ⟨_, (hc2 _).mpr rfl⟩
    have hne : p1 ≠ p2 := fun h => by linarith [(fromCoord_inj_pair c h).2]
    rcases hd0 with hd0' | hd0'
    · exact ⟨p2, p1, hne.symm, fun p => by rw [hiff]; tauto, (hc2 _).mpr (by linarith), (hc1 _).mpr (by linarith)⟩
    · exact ⟨p1, p2, hne, hiff, (hc1 _).mpr (by linarith), (hc2 _).mpr (by linarith)⟩
  -- Case 10: (Iic, Ici) => Sector60 or Sector120
  · rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    have hunb : ¬ IsBoundedPt R := not_bounded_of_ray hR_eq
      (Or.inl ⟨b1', Set.mem_Iic.mpr le_rfl, fun t ht => ⟨max a2 t, Set.mem_Ici.mpr (le_max_left _ _), by rw [abs_of_nonneg (by linarith [le_max_right a2 t])]; exact le_max_right _ _⟩⟩)
    set p1 := fromCoord c (b1', a2)
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, iic_hi b1'⟩) (Or.inl ⟨rfl, ici_lo a2⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Iic] at hni1; rw [interior_Ici] at hni2
        exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext (le_antisymm hm1 (not_lt.mp hni1)) (le_antisymm (not_lt.mp hni2) hm2)))
      · rintro rfl; exact ⟨_, (hc1 _).mpr rfl⟩
    rcases hd0 with hd0' | hd0'
    · right; right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
    · right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
  -- Case 11: (Iic, Iic) => Sector60 or Sector120
  · rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    have hunb : ¬ IsBoundedPt R := not_bounded_of_ray hR_eq
      (Or.inl ⟨b1', Set.mem_Iic.mpr le_rfl, fun t ht => ⟨min b2' (-t), Set.mem_Iic.mpr (min_le_left _ _), by have : min b2' (-t) ≤ -t := min_le_right _ _; linarith [neg_abs_le (min b2' (-t))]⟩⟩)
    set p1 := fromCoord c (b1', b2')
    have hc1 := isCornerWith_of_end hI1 hI2 hR_eq (Or.inr ⟨rfl, iic_hi b1'⟩) (Or.inr ⟨rfl, iic_hi b2'⟩)
    have hiff : ∀ p, IsCorner R p ↔ p = p1 := by
      intro p; constructor
      · intro hp
        obtain ⟨hm1, hni1, hm2, hni2⟩ := corner_imp_ends hI1 hI2 hR_eq hp
        rw [interior_Iic] at hni1 hni2
        exact (fromCoord_toCoord c p).symm.trans (congrArg (fromCoord c) (Prod.ext (le_antisymm hm1 (not_lt.mp hni1)) (le_antisymm hm2 (not_lt.mp hni2))))
      · rintro rfl; exact ⟨_, (hc1 _).mpr rfl⟩
    rcases hd0 with hd0' | hd0'
    · right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
    · right; right; right; left; exact ⟨hunb, p1, hiff, (hc1 _).mpr (by linarith)⟩
  -- Case 12: (Iic, univ) => HalfPlane
  · right; right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.2.2; simp at this,
      not_bounded_of_ray hR_eq (Or.inl ⟨b1', Set.mem_Iic.mpr le_rfl, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 1, j1_ne_c c, b1', Or.inr ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n1]
  -- Case 13: (univ, Icc) => Strip
  · right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.1; simp at this,
      not_bounded_of_ray hR_eq (Or.inr ⟨a2, ⟨le_rfl, h2ab.le⟩, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 2, j2_ne_c c, a2, b2', h2ab, ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n2]
  -- Case 14: (univ, Ici) => HalfPlane
  · right; right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.1; simp at this,
      not_bounded_of_ray hR_eq (Or.inr ⟨a2, Set.mem_Ici.mpr le_rfl, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 2, j2_ne_c c, a2, Or.inl ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n2]
  -- Case 15: (univ, Iic) => HalfPlane
  · right; right; right; right; right; left
    rw [hI1e] at hR_eq hI1; rw [hI2e] at hR_eq hI2
    refine ⟨fun p hp => by have := (corner_imp_ends hI1 hI2 hR_eq hp).2.1; simp at this,
      not_bounded_of_ray hR_eq (Or.inr ⟨b2', Set.mem_Iic.mpr le_rfl, fun t ht => ⟨t, trivial, by rw [abs_of_nonneg ht]⟩⟩),
      c + 2, j2_ne_c c, b2', Or.inr ?_⟩
    rw [hR_eq]; ext p; simp [toCoord, n2]
  -- Case 16: (univ, univ) => univ
  · right; right; right; right; right; right
    rw [hI1e, hI2e] at hR_eq
    rw [hR_eq]; ext p; simp

theorem OMA.solution : type_of% @OMA.S_mo_272271.main :=
  ⟨part1_color_unique, part2_classify⟩
