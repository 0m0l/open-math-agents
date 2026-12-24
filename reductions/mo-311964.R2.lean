import OMAStatements.S_mo_311964

/-!
# A signed dimension-nine case of the Plucker-coordinate minimax problem

Source: https://mathoverflow.net/questions/311964 (Vadim Ogranovich, 2018).
Credit: @TrevorLoucks. Research and formalization with ChatGPT (GPT-6 Astra Pro).

This reduction proves the complete d=4 case over all real matrices: every global
minimizer has all nine far minors equal to -1. It uses an explicit integer
baseline and a finite Plucker determinant certificate; total positivity is not
assumed. The remaining hypotheses cover 0<d<4 and d>4. The all-dimension root
is not claimed solved. The previously published positive-Grassmannian results
are not used as a substitute for this signed statement.
-/

namespace OMA.R_mo_311964_R2

open OMA.S_mo_311964

private theorem near_pairs : chordPairs 9 1 =
    {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,8)} := by decide
private theorem second_pairs : chordPairs 9 2 =
    {(0,2),(1,3),(2,4),(3,5),(4,6),(5,7),(6,8),(0,7),(1,8)} := by decide
private theorem far_pairs : chordPairs 9 4 =
    {(0,4),(1,5),(2,6),(3,7),(4,8),(0,5),(1,6),(2,7),(3,8)} := by decide

private theorem plucker (W : Matrix (Fin 2) (Fin 9) ℝ) (i j k l : Fin 9) :
    pluckerCoordinate W (i,j) * pluckerCoordinate W (k,l) - pluckerCoordinate W (i,k) * pluckerCoordinate W (j,l) + pluckerCoordinate W (i,l) * pluckerCoordinate W (j,k) = 0 := by
  dsimp [pluckerCoordinate]
  ring

private theorem product_ge_one {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private theorem third_nonpos {a b c x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (h : a*b - 1 + x*c = 0) : x ≤ 0 := by
  have hab := product_ge_one ha hb
  by_contra hx
  have hxc : 0 < x*c := mul_pos (lt_of_not_ge hx) (by linarith)
  linarith

private theorem product_eq_one {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a*b = 1) : a = 1 ∧ b = 1 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  constructor <;> nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hb),
    mul_nonneg hb0 (sub_nonneg.mpr ha)]

private theorem force_three_zero {a b u v w q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : u ≤ 0) (hv : v ≤ 0) (hw : w ≤ 0)
    (h1 : a-u+b*q = 0) (h2 : a*w-v*q+u = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hq : q < 0 := by
    by_contra hq
    have hprod : 0 ≤ b*q := mul_nonneg (by linarith) (by linarith)
    linarith
  have haw : a*w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hw
  have hvq : 0 ≤ v*q := mul_nonneg_of_nonpos_of_nonpos hv (le_of_lt hq)
  have hu0 : u = 0 := by linarith
  have hvq0 : v*q = 0 := by linarith
  have hv0 : v = 0 := (mul_eq_zero.mp hvq0).resolve_right (ne_of_lt hq)
  have haw0 : a*w = 0 := by linarith
  have hw0 : w = 0 := (mul_eq_zero.mp haw0).resolve_left (by linarith)
  exact ⟨hu0,hv0,hw0⟩

/-- A nine-column determinant rigidity certificate. -/
theorem nine_cycle_rigidity (W : Matrix (Fin 2) (Fin 9) ℝ)
    (ha : ∀ p ∈ chordPairs 9 1, 1 ≤ pluckerCoordinate W p)
    (hs : ∀ p ∈ chordPairs 9 2, pluckerCoordinate W p = 1) :
    nearNormalized W := by
  have h01 : 1 ≤ pluckerCoordinate W (0,1) := ha (0,1) (by decide)
  have h12 : 1 ≤ pluckerCoordinate W (1,2) := ha (1,2) (by decide)
  have h23 : 1 ≤ pluckerCoordinate W (2,3) := ha (2,3) (by decide)
  have h34 : 1 ≤ pluckerCoordinate W (3,4) := ha (3,4) (by decide)
  have h45 : 1 ≤ pluckerCoordinate W (4,5) := ha (4,5) (by decide)
  have h56 : 1 ≤ pluckerCoordinate W (5,6) := ha (5,6) (by decide)
  have h67 : 1 ≤ pluckerCoordinate W (6,7) := ha (6,7) (by decide)
  have h78 : 1 ≤ pluckerCoordinate W (7,8) := ha (7,8) (by decide)
  have h08 : 1 ≤ pluckerCoordinate W (0,8) := ha (0,8) (by decide)
  have e02 : pluckerCoordinate W (0,2) = 1 := hs (0,2) (by decide)
  have e13 : pluckerCoordinate W (1,3) = 1 := hs (1,3) (by decide)
  have e24 : pluckerCoordinate W (2,4) = 1 := hs (2,4) (by decide)
  have e35 : pluckerCoordinate W (3,5) = 1 := hs (3,5) (by decide)
  have e46 : pluckerCoordinate W (4,6) = 1 := hs (4,6) (by decide)
  have e57 : pluckerCoordinate W (5,7) = 1 := hs (5,7) (by decide)
  have e68 : pluckerCoordinate W (6,8) = 1 := hs (6,8) (by decide)
  have e07 : pluckerCoordinate W (0,7) = 1 := hs (0,7) (by decide)
  have e18 : pluckerCoordinate W (1,8) = 1 := hs (1,8) (by decide)
  have r0123 := plucker W 0 1 2 3
  rw [e02,e13] at r0123
  have r3456 := plucker W 3 4 5 6
  rw [e35,e46] at r3456
  have r0678 := plucker W 0 6 7 8
  rw [e07,e68] at r0678
  have r1234 := plucker W 1 2 3 4
  rw [e13,e24] at r1234
  have r4567 := plucker W 4 5 6 7
  rw [e46,e57] at r4567
  have r0178 := plucker W 0 1 7 8
  rw [e07,e18] at r0178
  have r0168 := plucker W 0 1 6 8
  rw [e68,e18] at r0168
  have r0136 := plucker W 0 1 3 6
  rw [e13] at r0136
  have r0127 := plucker W 0 1 2 7
  rw [e02,e07] at r0127
  have r1247 := plucker W 1 2 4 7
  rw [e24] at r1247
  have h03 : pluckerCoordinate W (0,3) ≤ 0 := third_nonpos h01 h23 h12 (by nlinarith only [r0123])
  have h36 : pluckerCoordinate W (3,6) ≤ 0 := third_nonpos h34 h56 h45 (by nlinarith only [r3456])
  have h06 : pluckerCoordinate W (0,6) ≤ 0 := third_nonpos h67 h08 h78 (by nlinarith only [r0678])
  have h14 : pluckerCoordinate W (1,4) ≤ 0 := third_nonpos h12 h34 h23 (by nlinarith only [r1234])
  have h47 : pluckerCoordinate W (4,7) ≤ 0 := third_nonpos h45 h67 h56 (by nlinarith only [r4567])
  have h17 : pluckerCoordinate W (1,7) ≤ 0 := third_nonpos h78 h01 h08 (by nlinarith only [r0178])
  obtain ⟨z06,z03,z36⟩ := force_three_zero h01 h08 h06 h03 h36
    (show pluckerCoordinate W (0,1) - pluckerCoordinate W (0,6) + pluckerCoordinate W (0,8) * pluckerCoordinate W (1,6) = 0 by nlinarith only [r0168])
    (show pluckerCoordinate W (0,1) * pluckerCoordinate W (3,6) - pluckerCoordinate W (0,3) * pluckerCoordinate W (1,6) + pluckerCoordinate W (0,6) = 0 by
      nlinarith only [r0136])
  obtain ⟨z17,z14,z47⟩ := force_three_zero h12 h01 h17 h14 h47
    (show pluckerCoordinate W (1,2) - pluckerCoordinate W (1,7) + pluckerCoordinate W (0,1) * pluckerCoordinate W (2,7) = 0 by nlinarith only [r0127])
    (show pluckerCoordinate W (1,2) * pluckerCoordinate W (4,7) - pluckerCoordinate W (1,4) * pluckerCoordinate W (2,7) + pluckerCoordinate W (1,7) = 0 by
      nlinarith only [r1247])
  rw [z03] at r0123
  rw [z36] at r3456
  rw [z06] at r0678
  rw [z14] at r1234
  rw [z47] at r4567
  rw [z17] at r0178
  obtain ⟨e01,e23⟩ := product_eq_one h01 h23 (by nlinarith only [r0123])
  obtain ⟨e34,e56⟩ := product_eq_one h34 h56 (by nlinarith only [r3456])
  obtain ⟨e67,e08⟩ := product_eq_one h67 h08 (by nlinarith only [r0678])
  have e12 := (product_eq_one h12 h34 (by nlinarith only [r1234])).1
  have e45 := (product_eq_one h45 h67 (by nlinarith only [r4567])).1
  have e78 := (product_eq_one h78 h01 (by nlinarith only [r0178])).1
  intro p hp
  rw [near_pairs] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e01
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e56
  · exact e67
  · exact e78
  · exact e08


/-- An explicit feasible matrix whose nine far coordinates all equal minus one. -/
theorem exists_baseline : ∃ B : Matrix (Fin 2) (Fin 9) ℝ,
    nearNormalized B ∧ IsGreatest (farValues 4 B) (-1) := by
  let B : Matrix (Fin 2) (Fin 9) ℝ :=
    ![![1,0,-1,-1,0,1,1,0,-1], ![0,1,1,0,-1,-1,0,1,1]]
  have hnear : nearNormalized B := by
    intro p hp
    rw [near_pairs] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp [B, pluckerCoordinate]; norm_num)
  have hfar : ∀ p ∈ chordPairs 9 4, pluckerCoordinate B p = -1 := by
    intro p hp
    rw [far_pairs] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp [B, pluckerCoordinate]; norm_num)
  refine ⟨B,hnear,?_,?_⟩
  · exact ⟨(0,4),by decide,hfar (0,4) (by decide)⟩
  · rintro z ⟨p,hp,rfl⟩
    exact le_of_eq (hfar p hp)

/-- In dimension nine, every minimizer has every far coordinate equal to minus one. -/
theorem dimension_nine (A : Matrix (Fin 2) (Fin 9) ℝ)
    (hAmin : minimizesFarMaximum 4 A) :
    ∀ p ∈ chordPairs 9 4, pluckerCoordinate A p = -1 := by
  obtain ⟨B,hBN,hBG⟩ := exists_baseline
  obtain ⟨hA,e,he,hmin⟩ := hAmin
  have he_le : e ≤ -1 := hmin B hBN (-1) hBG
  have hF : ∀ p ∈ chordPairs 9 4, pluckerCoordinate A p ≤ -1 := by
    intro p hp
    have hx : pluckerCoordinate A p ∈ farValues 4 A := ⟨p,hp,rfl⟩
    exact (he.2 hx).trans he_le
  let W : Matrix (Fin 2) (Fin 9) ℝ := fun i =>
    ![A i 0,-A i 4,A i 8,A i 3,-A i 7,-A i 2,A i 6,A i 1,-A i 5]
  have ha : ∀ p ∈ chordPairs 9 1, 1 ≤ pluckerCoordinate W p := by
    intro p hp
    rw [near_pairs] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · calc
        1 ≤ -pluckerCoordinate A (0,4) := by linarith only [hF (0,4) (by decide)]
        _ = pluckerCoordinate W (0,1) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (4,8) := by linarith only [hF (4,8) (by decide)]
        _ = pluckerCoordinate W (1,2) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (3,8) := by linarith only [hF (3,8) (by decide)]
        _ = pluckerCoordinate W (2,3) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (3,7) := by linarith only [hF (3,7) (by decide)]
        _ = pluckerCoordinate W (3,4) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (2,7) := by linarith only [hF (2,7) (by decide)]
        _ = pluckerCoordinate W (4,5) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (2,6) := by linarith only [hF (2,6) (by decide)]
        _ = pluckerCoordinate W (5,6) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (1,6) := by linarith only [hF (1,6) (by decide)]
        _ = pluckerCoordinate W (6,7) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (1,5) := by linarith only [hF (1,5) (by decide)]
        _ = pluckerCoordinate W (7,8) := by dsimp [W,pluckerCoordinate]; ring
    · calc
        1 ≤ -pluckerCoordinate A (0,5) := by linarith only [hF (0,5) (by decide)]
        _ = pluckerCoordinate W (0,8) := by dsimp [W,pluckerCoordinate]; ring
  have hs : ∀ p ∈ chordPairs 9 2, pluckerCoordinate W p = 1 := by
    intro p hp
    rw [second_pairs] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · calc
        pluckerCoordinate W (0,2) = pluckerCoordinate A (0,8) := by rfl
        _ = 1 := hA (0,8) (by decide)
    · calc
        pluckerCoordinate W (1,3) = pluckerCoordinate A (3,4) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (3,4) (by decide)
    · calc
        pluckerCoordinate W (2,4) = pluckerCoordinate A (7,8) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (7,8) (by decide)
    · calc
        pluckerCoordinate W (3,5) = pluckerCoordinate A (2,3) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (2,3) (by decide)
    · calc
        pluckerCoordinate W (4,6) = pluckerCoordinate A (6,7) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (6,7) (by decide)
    · calc
        pluckerCoordinate W (5,7) = pluckerCoordinate A (1,2) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (1,2) (by decide)
    · calc
        pluckerCoordinate W (6,8) = pluckerCoordinate A (5,6) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (5,6) (by decide)
    · calc
        pluckerCoordinate W (0,7) = pluckerCoordinate A (0,1) := by rfl
        _ = 1 := hA (0,1) (by decide)
    · calc
        pluckerCoordinate W (1,8) = pluckerCoordinate A (4,5) := by
          dsimp [W,pluckerCoordinate]; ring
        _ = 1 := hA (4,5) (by decide)
  have hW : nearNormalized W := nine_cycle_rigidity W ha hs
  intro p hp
  rw [far_pairs] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · calc
      pluckerCoordinate A (0,4) = -pluckerCoordinate W (0,1) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (0,1) (by decide)]
  · calc
      pluckerCoordinate A (1,5) = -pluckerCoordinate W (7,8) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (7,8) (by decide)]
  · calc
      pluckerCoordinate A (2,6) = -pluckerCoordinate W (5,6) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (5,6) (by decide)]
  · calc
      pluckerCoordinate A (3,7) = -pluckerCoordinate W (3,4) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (3,4) (by decide)]
  · calc
      pluckerCoordinate A (4,8) = -pluckerCoordinate W (1,2) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (1,2) (by decide)]
  · calc
      pluckerCoordinate A (0,5) = -pluckerCoordinate W (0,8) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (0,8) (by decide)]
  · calc
      pluckerCoordinate A (1,6) = -pluckerCoordinate W (6,7) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (6,7) (by decide)]
  · calc
      pluckerCoordinate A (2,7) = -pluckerCoordinate W (4,5) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (4,5) (by decide)]
  · calc
      pluckerCoordinate A (3,8) = -pluckerCoordinate W (2,3) := by
        dsimp [W,pluckerCoordinate]; ring
      _ = -1 := by rw [hW (2,3) (by decide)]


/-- The lower dimensions still required by the root statement. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 4 →
    ∀ A : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ, minimizesFarMaximum d A →
      ∃ δ : ℝ, ∀ p : Fin (2 * d + 1) × Fin (2 * d + 1),
        p ∈ chordPairs (2 * d + 1) d → pluckerCoordinate A p = δ

/-- The higher dimensions still required by the root statement. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 < d →
    ∀ A : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ, minimizesFarMaximum d A →
      ∃ δ : ℝ, ∀ p : Fin (2 * d + 1) × Fin (2 * d + 1),
        p ∈ chordPairs (2 * d + 1) d → pluckerCoordinate A p = δ

/-- The proved dimension-nine case removes d=4 from the remaining work. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_311964.main := by
  intro hsmall hlarge d hd A hA
  rcases lt_trichotomy d 4 with hs | heq | hl
  · exact hsmall d hd hs A hA
  · subst d
    exact ⟨-1, dimension_nine A hA⟩
  · exact hlarge d hl A hA

end OMA.R_mo_311964_R2
