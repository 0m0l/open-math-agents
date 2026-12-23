import OMAReductions.R_mo_311964_R2

-- Step mo-311964.R2.H1: hypothesis H1 of reduction mo-311964.R2
-- Credit: @markgoho

namespace OMA_mo_311964_R2_H1

open OMA.S_mo_311964

/-! ### Case d = 1 (n = 3) -/

private lemma case_d1 (A : Matrix (Fin 2) (Fin 3) ℝ) (hA : minimizesFarMaximum 1 A) :
    ∃ δ : ℝ, ∀ p : Fin 3 × Fin 3, p ∈ chordPairs 3 1 → pluckerCoordinate A p = δ :=
  ⟨1, fun p hp => hA.1 p hp⟩

/-! ### Case d = 2 (n = 5) -/

private lemma near_pairs_5 :
    chordPairs 5 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} := by decide

private lemma far_pairs_5 :
    chordPairs 5 2 = {(0, 2), (1, 3), (2, 4), (0, 3), (1, 4)} := by decide

private lemma plucker5 (A : Matrix (Fin 2) (Fin 5) ℝ) (i j k l : Fin 5) :
    pluckerCoordinate A (i, j) * pluckerCoordinate A (k, l) -
    pluckerCoordinate A (i, k) * pluckerCoordinate A (j, l) +
    pluckerCoordinate A (i, l) * pluckerCoordinate A (j, k) = 0 := by
  dsimp [pluckerCoordinate]
  ring

private noncomputable def delta2 : ℝ := (1 - Real.sqrt 5) / 2

private lemma delta2_sq : delta2 ^ 2 = 1 + delta2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [delta2]
  nlinarith

private lemma delta2_neg : delta2 < 0 := by
  have h15 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [delta2]
  linarith

private noncomputable def baseline2 : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 1
    | 1, 0 => 0
    | 0, 1 => 0
    | 1, 1 => 1
    | 0, 2 => -1
    | 1, 2 => delta2
    | 0, 3 => -delta2
    | 1, 3 => delta2
    | 0, 4 => -delta2
    | 1, 4 => 1

private lemma baseline2_near : nearNormalized baseline2 := by
  intro p hp
  rw [near_pairs_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have hsq := delta2_sq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [pluckerCoordinate, baseline2]; nlinarith)

private lemma baseline2_far (p : Fin 5 × Fin 5) (hp : p ∈ chordPairs 5 2) :
    pluckerCoordinate baseline2 p = delta2 := by
  rw [far_pairs_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have hsq := delta2_sq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [pluckerCoordinate, baseline2]; nlinarith)

private lemma baseline2_greatest : IsGreatest (farValues 2 baseline2) delta2 := by
  refine ⟨⟨(0, 2), by decide, baseline2_far (0, 2) (by decide)⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact le_of_eq (baseline2_far p hp)

private lemma sandwich_d2 {a b c : ℝ} (ha : a ≤ delta2) (hb : b ≤ delta2) (hc : c ≤ delta2)
    (heq : a * b = 1 + c) : c = delta2 := by
  have hsq := delta2_sq
  have hneg := delta2_neg
  have hprod : 0 ≤ (delta2 - a) * (delta2 - b) := mul_nonneg (by linarith) (by linarith)
  have hab : delta2 ^ 2 ≤ a * b := by nlinarith
  linarith

private lemma case_d2 (A : Matrix (Fin 2) (Fin 5) ℝ) (hA : minimizesFarMaximum 2 A) :
    ∃ δ : ℝ, ∀ p : Fin 5 × Fin 5, p ∈ chordPairs 5 2 → pluckerCoordinate A p = δ := by
  rcases hA with ⟨hnear, e, heG, hmin⟩
  have he_le : e ≤ delta2 := hmin baseline2 baseline2_near delta2 baseline2_greatest
  have hF : ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p ≤ delta2 := fun p hp =>
    le_trans (heG.2 ⟨p, hp, rfl⟩) he_le
  have n01 : pluckerCoordinate A (0, 1) = 1 := hnear (0, 1) (by decide)
  have n12 : pluckerCoordinate A (1, 2) = 1 := hnear (1, 2) (by decide)
  have n23 : pluckerCoordinate A (2, 3) = 1 := hnear (2, 3) (by decide)
  have n34 : pluckerCoordinate A (3, 4) = 1 := hnear (3, 4) (by decide)
  have n04 : pluckerCoordinate A (0, 4) = 1 := hnear (0, 4) (by decide)
  have f02 : pluckerCoordinate A (0, 2) ≤ delta2 := hF (0, 2) (by decide)
  have f13 : pluckerCoordinate A (1, 3) ≤ delta2 := hF (1, 3) (by decide)
  have f24 : pluckerCoordinate A (2, 4) ≤ delta2 := hF (2, 4) (by decide)
  have f03 : pluckerCoordinate A (0, 3) ≤ delta2 := hF (0, 3) (by decide)
  have f14 : pluckerCoordinate A (1, 4) ≤ delta2 := hF (1, 4) (by decide)
  have r0123 := plucker5 A 0 1 2 3
  have r1234 := plucker5 A 1 2 3 4
  have r0124 := plucker5 A 0 1 2 4
  have r0134 := plucker5 A 0 1 3 4
  have r0234 := plucker5 A 0 2 3 4
  rw [n01, n12, n23] at r0123
  rw [n12, n23, n34] at r1234
  rw [n01, n12, n04] at r0124
  rw [n01, n34, n04] at r0134
  rw [n23, n34, n04] at r0234
  have eq03 : pluckerCoordinate A (0, 3) = delta2 :=
    sandwich_d2 f02 f13 f03 (by linarith)
  have eq14 : pluckerCoordinate A (1, 4) = delta2 :=
    sandwich_d2 f13 f24 f14 (by linarith)
  have eq24 : pluckerCoordinate A (2, 4) = delta2 :=
    sandwich_d2 f02 f14 f24 (by linarith)
  have eq13 : pluckerCoordinate A (1, 3) = delta2 :=
    sandwich_d2 f03 f14 f13 (by linarith)
  have eq02 : pluckerCoordinate A (0, 2) = delta2 :=
    sandwich_d2 f24 f03 f02 (by linarith)
  refine ⟨delta2, fun p hp => ?_⟩
  rw [far_pairs_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact eq02
  · exact eq13
  · exact eq24
  · exact eq03
  · exact eq14

/-! ### Case d = 3 (n = 7) -/

private lemma near_pairs_7 :
    chordPairs 7 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6)} := by decide

private lemma far_pairs_7 :
    chordPairs 7 3 = {(0, 3), (1, 4), (2, 5), (3, 6), (0, 4), (1, 5), (2, 6)} := by decide

private lemma exists_u3 :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u ^ 3 + 2 * u ^ 2 - u - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + 2 * x ^ 2 - x - 1
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have h0 : f 0 = -1 := by norm_num [f]
  have h1 : f 1 = 1 := by norm_num [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [h0, h1]; norm_num
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hlt
    · exfalso; rw [h0] at hu0; norm_num at hu0
    · exact hlt
  have hu_lt : u < 1 := by
    rcases eq_or_lt_of_le huIcc.2 with rfl | hlt
    · exfalso; rw [h1] at hu0; norm_num at hu0
    · exact hlt
  exact ⟨u, hu_pos, hu_lt, hu0⟩

private def baseline3 (u c : ℝ) : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun r col =>
    match r, col with
    | 0, 0 => 1
    | 1, 0 => 0
    | 0, 1 => 0
    | 1, 1 => 1
    | 0, 2 => -1
    | 1, 2 => c
    | 0, 3 => -c
    | 1, 3 => -u
    | 0, 4 => u
    | 1, 4 => -u
    | 0, 5 => u
    | 1, 5 => c
    | 0, 6 => -c
    | 1, 6 => 1

private lemma baseline3_near {u c : ℝ} (huc : u * c + u ^ 2 = 1) (hcsq : c ^ 2 + u = 1) :
    nearNormalized (baseline3 u c) := by
  intro p hp
  rw [near_pairs_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [pluckerCoordinate, baseline3]; linarith)

private lemma baseline3_far {u c : ℝ} (huc : u * c + u ^ 2 = 1)
    (hcsq : c ^ 2 + u = 1) (hc_sum : c + u * c = u)
    (p : Fin 7 × Fin 7) (hp : p ∈ chordPairs 7 3) :
    pluckerCoordinate (baseline3 u c) p = -u := by
  rw [far_pairs_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [pluckerCoordinate, baseline3]; linarith)

private lemma baseline3_greatest {u c : ℝ} (huc : u * c + u ^ 2 = 1)
    (hcsq : c ^ 2 + u = 1) (hc_sum : c + u * c = u) :
    IsGreatest (farValues 3 (baseline3 u c)) (-u) := by
  refine ⟨⟨(0, 3), by decide, baseline3_far huc hcsq hc_sum (0, 3) (by decide)⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact le_of_eq (baseline3_far huc hcsq hc_sum p hp)

private def det2 (v w : Fin 2 → ℝ) : ℝ :=
  v 0 * w 1 - v 1 * w 0

private lemma plucker_vec (v0 v1 v2 v3 : Fin 2 → ℝ) :
    det2 v0 v1 * det2 v2 v3 - det2 v0 v2 * det2 v1 v3 + det2 v0 v3 * det2 v1 v2 = 0 := by
  dsimp [det2]
  ring

private lemma det2_anticomm (v w : Fin 2 → ℝ) : det2 v w = -det2 w v := by
  dsimp [det2]
  ring

private lemma cyclic_rigidity_7 {u cstar : ℝ}
    (hu_pos : 0 < u) (hc_pos : 0 < cstar)
    (huc : u * cstar = 1 - u ^ 2) (hcsq : cstar ^ 2 + cstar = u ^ 2)
    (a c : Fin 7 → ℝ)
    (ha : ∀ i : Fin 7, u ≤ a i)
    (hP1 : ∀ i : Fin 7, a (i + 1) * c i = 1 - a i * a (i + 2))
    (hP2 : ∀ i : Fin 7, c i * c (i + 2) = 1 - a (i + 2))
    (hP3 : ∀ i : Fin 7, a i * a (i + 3) = c i * c (i + 1) + c (i + 4)) :
    ∀ i : Fin 7, a i = u := by
  have hc_le : ∀ i : Fin 7, c i ≤ cstar := by
    intro i
    have hai : u ≤ a i := ha i
    have hai1 : u ≤ a (i + 1) := ha (i + 1)
    have hai2 : u ≤ a (i + 2) := ha (i + 2)
    have hmul : u ^ 2 ≤ a i * a (i + 2) := by nlinarith
    have h1 : a (i + 1) * c i ≤ a (i + 1) * cstar := by
      have := hP1 i
      nlinarith
    nlinarith
  have hprod_ge : ∀ i : Fin 7, cstar ^ 2 ≤ c i * c (i + 1) := by
    intro i
    have hai : u ≤ a i := ha i
    have hai3 : u ≤ a (i + 3) := ha (i + 3)
    have hmul : u ^ 2 ≤ a i * a (i + 3) := by nlinarith
    have hc4 : c (i + 4) ≤ cstar := hc_le (i + 4)
    have := hP3 i
    linarith
  have hprod_pos : ∀ i : Fin 7, 0 < c i * c (i + 1) := fun i =>
    lt_of_lt_of_le (sq_pos_of_pos hc_pos) (hprod_ge i)
  have hsame_sign : (∀ i : Fin 7, 0 < c i) ∨ (∀ i : Fin 7, c i < 0) := by
    have hstep : ∀ i : Fin 7, (0 < c i → 0 < c (i + 1)) ∧ (c i < 0 → c (i + 1) < 0) := by
      intro i
      have hp := hprod_pos i
      constructor
      · intro hi; nlinarith
      · intro hi; nlinarith
    have h0ne : c 0 ≠ 0 := by
      intro h0
      have hp := hprod_pos 0
      rw [h0, zero_mul] at hp
      exact lt_irrefl 0 hp
    rcases lt_or_gt_of_ne h0ne with h0neg | h0pos
    · right
      have h1 := (hstep 0).2 h0neg
      have h2 := (hstep 1).2 h1
      have h3 := (hstep 2).2 h2
      have h4 := (hstep 3).2 h3
      have h5 := (hstep 4).2 h4
      have h6 := (hstep 5).2 h5
      intro i
      fin_cases i <;> assumption
    · left
      have h1 := (hstep 0).1 h0pos
      have h2 := (hstep 1).1 h1
      have h3 := (hstep 2).1 h2
      have h4 := (hstep 3).1 h3
      have h5 := (hstep 4).1 h4
      have h6 := (hstep 5).1 h5
      intro i
      fin_cases i <;> assumption
  rcases hsame_sign with hall_pos | hall_neg
  · have hc_eq : ∀ i : Fin 7, c i = cstar := by
      intro i
      have hge := hprod_ge i
      have hci : c i ≤ cstar := hc_le i
      have hci1 : c (i + 1) ≤ cstar := hc_le (i + 1)
      have hci_pos : 0 < c i := hall_pos i
      have hci1_pos : 0 < c (i + 1) := hall_pos (i + 1)
      nlinarith
    intro i
    have h3 := hP3 i
    rw [hc_eq i, hc_eq (i + 1), hc_eq (i + 4)] at h3
    have hai : u ≤ a i := ha i
    have hai3 : u ≤ a (i + 3) := ha (i + 3)
    nlinarith [hcsq]
  · exfalso
    have ha_lt1 : ∀ i : Fin 7, a i < 1 := by
      intro i
      have h2 := hP2 (i - 2)
      have hsub : (i - 2 : Fin 7) + 2 = i := by fin_cases i <;> rfl
      rw [hsub] at h2
      have hpos : 0 < c (i - 2) * c i := mul_pos_of_neg_of_neg (hall_neg (i - 2)) (hall_neg i)
      linarith
    have h1 := hP1 0
    change a 1 * c 0 = 1 - a 0 * a 2 at h1
    have h01 : a 0 < 1 := ha_lt1 0
    have h21 : a 2 < 1 := ha_lt1 2
    have h0pos : 0 < a 0 := lt_of_lt_of_le hu_pos (ha 0)
    have h1pos : 0 < a 1 := lt_of_lt_of_le hu_pos (ha 1)
    have h2pos : 0 < a 2 := lt_of_lt_of_le hu_pos (ha 2)
    have hprod_lt : a 0 * a 2 < 1 := by nlinarith
    have hlhs_neg : a 1 * c 0 < 0 := mul_neg_of_pos_of_neg h1pos (hall_neg 0)
    linarith

private lemma case_d3 (A : Matrix (Fin 2) (Fin 7) ℝ) (hA : minimizesFarMaximum 3 A) :
    ∃ δ : ℝ, ∀ p : Fin 7 × Fin 7, p ∈ chordPairs 7 3 → pluckerCoordinate A p = δ := by
  obtain ⟨u, hu_pos, hu_lt, hu_eq⟩ := exists_u3
  set cstar : ℝ := (1 - u ^ 2) / u
  have hc_pos : 0 < cstar := div_pos (by nlinarith) hu_pos
  have huc : u * cstar = 1 - u ^ 2 := mul_div_cancel₀ _ (ne_of_gt hu_pos)
  have huc_add : u * cstar + u ^ 2 = 1 := by linarith
  have hcsq_u : cstar ^ 2 + cstar = u ^ 2 := by
    have h1 : u ^ 2 * (cstar ^ 2 + cstar - u ^ 2) = 0 := by
      have : u ^ 2 * (cstar ^ 2 + cstar - u ^ 2) =
          (u * cstar) ^ 2 + u * (u * cstar) - u ^ 4 := by ring
      rw [this, huc]
      nlinarith
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hu_pos)
    have h2 : cstar ^ 2 + cstar - u ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hu2
    linarith
  have hcsq1 : cstar ^ 2 + u = 1 := by
    have h1 : u * (cstar ^ 2 + u - 1) = 0 := by
      have : u * (cstar ^ 2 + u - 1) = u * (u ^ 2 - cstar) + u ^ 2 - u := by
        nlinarith [hcsq_u]
      rw [this]
      nlinarith [huc, hu_eq]
    have h2 : cstar ^ 2 + u - 1 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hu_pos)
    linarith
  have hc_sum : cstar + u * cstar = u := by linarith [huc_add, hcsq_u, hcsq1]
  rcases hA with ⟨hnear, e, heG, hmin⟩
  have he_le : e ≤ -u :=
    hmin (baseline3 u cstar) (baseline3_near huc_add hcsq1) (-u)
      (baseline3_greatest huc_add hcsq1 hc_sum)
  have hF : ∀ p ∈ chordPairs 7 3, pluckerCoordinate A p ≤ -u := fun p hp =>
    le_trans (heG.2 ⟨p, hp, rfl⟩) he_le
  let col : Fin 7 → Fin 2 → ℝ := fun j r => A r j
  let w : Fin 7 → Fin 2 → ℝ := fun k =>
    match k with
    | 0 => col 0
    | 1 => -col 3
    | 2 => col 6
    | 3 => col 2
    | 4 => -col 5
    | 5 => -col 1
    | 6 => col 4
  let a : Fin 7 → ℝ := fun i => det2 (w i) (w (i + 1))
  let c : Fin 7 → ℝ := fun i => det2 (w i) (w (i + 3))
  have ha_ge : ∀ i : Fin 7, u ≤ a i := by
    intro i
    fin_cases i
    · have := hF (0, 3) (by decide)
      have heq : a 0 = -pluckerCoordinate A (0, 3) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 0; linarith
    · have := hF (3, 6) (by decide)
      have heq : a 1 = -pluckerCoordinate A (3, 6) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 1; linarith
    · have := hF (2, 6) (by decide)
      have heq : a 2 = -pluckerCoordinate A (2, 6) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 2; linarith
    · have := hF (2, 5) (by decide)
      have heq : a 3 = -pluckerCoordinate A (2, 5) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 3; linarith
    · have := hF (1, 5) (by decide)
      have heq : a 4 = -pluckerCoordinate A (1, 5) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 4; linarith
    · have := hF (1, 4) (by decide)
      have heq : a 5 = -pluckerCoordinate A (1, 4) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 5; linarith
    · have := hF (0, 4) (by decide)
      have heq : a 6 = -pluckerCoordinate A (0, 4) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
      change u ≤ a 6; linarith
  have hb_eq : ∀ i : Fin 7, det2 (w i) (w (i + 2)) = 1 := by
    intro i
    fin_cases i
    · have := hnear (0, 6) (by decide)
      have heq : det2 (w 0) (w 2) = pluckerCoordinate A (0, 6) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 0) (w 2) = 1; linarith
    · have := hnear (2, 3) (by decide)
      have heq : det2 (w 1) (w 3) = pluckerCoordinate A (2, 3) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 1) (w 3) = 1; linarith
    · have := hnear (5, 6) (by decide)
      have heq : det2 (w 2) (w 4) = pluckerCoordinate A (5, 6) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 2) (w 4) = 1; linarith
    · have := hnear (1, 2) (by decide)
      have heq : det2 (w 3) (w 5) = pluckerCoordinate A (1, 2) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 3) (w 5) = 1; linarith
    · have := hnear (4, 5) (by decide)
      have heq : det2 (w 4) (w 6) = pluckerCoordinate A (4, 5) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 4) (w 6) = 1; linarith
    · have := hnear (0, 1) (by decide)
      have heq : det2 (w 5) (w 0) = pluckerCoordinate A (0, 1) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 5) (w 0) = 1; linarith
    · have := hnear (3, 4) (by decide)
      have heq : det2 (w 6) (w 1) = pluckerCoordinate A (3, 4) := by dsimp [w, col, det2, pluckerCoordinate]; ring
      change det2 (w 6) (w 1) = 1; linarith
  have hP1 : ∀ i : Fin 7, a (i + 1) * c i = 1 - a i * a (i + 2) := by
    intro i
    have hp := plucker_vec (w i) (w (i + 1)) (w (i + 2)) (w (i + 3))
    have h1 : det2 (w i) (w (i + 2)) = 1 := hb_eq i
    have h2 : det2 (w (i + 1)) (w (i + 3)) = 1 := by
      have : (i + 1 : Fin 7) + 2 = i + 3 := by fin_cases i <;> rfl
      rw [← this]; exact hb_eq (i + 1)
    have h3 : det2 (w (i + 2)) (w (i + 3)) = a (i + 2) := by
      have : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> rfl
      rw [← this]
    have h4 : det2 (w (i + 1)) (w (i + 2)) = a (i + 1) := by
      have : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> rfl
      rw [← this]
    change a i * det2 (w (i + 2)) (w (i + 3)) - det2 (w i) (w (i + 2)) * det2 (w (i + 1)) (w (i + 3)) +
      c i * det2 (w (i + 1)) (w (i + 2)) = 0 at hp
    rw [h1, h2, h3, h4] at hp
    linarith
  have hP2 : ∀ i : Fin 7, c i * c (i + 2) = 1 - a (i + 2) := by
    intro i
    have hp := plucker_vec (w (i + 3)) (w (i + 5)) (w i) (w (i + 2))
    have h1 : det2 (w (i + 3)) (w (i + 5)) = 1 := by
      have : (i + 3 : Fin 7) + 2 = i + 5 := by fin_cases i <;> rfl
      rw [← this]; exact hb_eq (i + 3)
    have h2 : det2 (w i) (w (i + 2)) = 1 := hb_eq i
    have h3 : det2 (w (i + 3)) (w i) = -c i := det2_anticomm (w (i + 3)) (w i)
    have h4 : det2 (w (i + 5)) (w (i + 2)) = -c (i + 2) := by
      have : (i + 2 : Fin 7) + 3 = i + 5 := by fin_cases i <;> rfl
      rw [← this]; exact det2_anticomm (w (i + 2 + 3)) (w (i + 2))
    have h5 : det2 (w (i + 3)) (w (i + 2)) = -a (i + 2) := by
      have : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> rfl
      rw [← this]; exact det2_anticomm (w (i + 2 + 1)) (w (i + 2))
    have h6 : det2 (w (i + 5)) (w i) = 1 := by
      have hi : (i + 5 : Fin 7) + 2 = i := by fin_cases i <;> rfl
      simpa [hi] using hb_eq (i + 5)
    rw [h1, h2, h3, h4, h5, h6] at hp
    linarith
  have hP3 : ∀ i : Fin 7, a i * a (i + 3) = c i * c (i + 1) + c (i + 4) := by
    intro i
    have hp := plucker_vec (w i) (w (i + 1)) (w (i + 3)) (w (i + 4))
    have h1 : det2 (w (i + 3)) (w (i + 4)) = a (i + 3) := by
      have : (i + 3 : Fin 7) + 1 = i + 4 := by fin_cases i <;> rfl
      rw [← this]
    have h2 : det2 (w (i + 1)) (w (i + 4)) = c (i + 1) := by
      have : (i + 1 : Fin 7) + 3 = i + 4 := by fin_cases i <;> rfl
      rw [← this]
    have h3 : det2 (w i) (w (i + 4)) = -c (i + 4) := by
      have hi : (i + 4 : Fin 7) + 3 = i := by fin_cases i <;> rfl
      simpa [hi, c] using det2_anticomm (w (i + 4 + 3)) (w (i + 4))
    have h4 : det2 (w (i + 1)) (w (i + 3)) = 1 := by
      have : (i + 1 : Fin 7) + 2 = i + 3 := by fin_cases i <;> rfl
      rw [← this]; exact hb_eq (i + 1)
    change a i * det2 (w (i + 3)) (w (i + 4)) - c i * det2 (w (i + 1)) (w (i + 4)) +
      det2 (w i) (w (i + 4)) * det2 (w (i + 1)) (w (i + 3)) = 0 at hp
    rw [h1, h2, h3, h4] at hp
    linarith
  have ha_eq := cyclic_rigidity_7 hu_pos hc_pos huc hcsq_u a c ha_ge hP1 hP2 hP3
  refine ⟨-u, fun p hp => ?_⟩
  rw [far_pairs_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := ha_eq 0
    have heq : a 0 = -pluckerCoordinate A (0, 3) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 5
    have heq : a 5 = -pluckerCoordinate A (1, 4) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 3
    have heq : a 3 = -pluckerCoordinate A (2, 5) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 1
    have heq : a 1 = -pluckerCoordinate A (3, 6) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 6
    have heq : a 6 = -pluckerCoordinate A (0, 4) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 4
    have heq : a 4 = -pluckerCoordinate A (1, 5) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith
  · have := ha_eq 2
    have heq : a 2 = -pluckerCoordinate A (2, 6) := by dsimp [a, w, col, det2, pluckerCoordinate]; ring
    linarith

end OMA_mo_311964_R2_H1

theorem OMA.solution : OMA.R_mo_311964_R2.H1 := by
  intro d hd1 hd4 A hA
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact OMA_mo_311964_R2_H1.case_d1 A hA
  · exact OMA_mo_311964_R2_H1.case_d2 A hA
  · exact OMA_mo_311964_R2_H1.case_d3 A hA
