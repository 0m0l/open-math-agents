import OMAReductions.R_oeis_a358337_R1_H2_R1

-- Step oeis-a358337.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a358337.R1.H2.R1
-- Credit: @ordinarybob

namespace OMA.Proof_oeis_a358337_R1_H2_R1_H1

open OMA.S_oeis_a358337 Finset

/-! ## Part 1: Explicit bijection `spiralCell : ℕ ≃ ℤ × ℤ` and 4-neighbor structure -/

def spiralIndex (u : ℤ × ℤ) : ℕ :=
  let r : ℕ := max u.1.natAbs u.2.natAbs
  if r = 0 then 0
  else
    let base := (2 * r - 1) ^ 2
    let rz : ℤ := (r : ℤ)
    if u.1 = rz ∧ -rz < u.2 then base + (u.2 + rz - 1).toNat
    else if u.2 = rz ∧ u.1 < rz then base + (3 * rz - 1 - u.1).toNat
    else if u.1 = -rz ∧ u.2 < rz then base + (5 * rz - 1 - u.2).toNat
    else base + (7 * rz - 1 + u.1).toNat

lemma spiralRadius_eq_of_bounds {n r : ℕ} (hr : 1 ≤ r)
    (hlo : (2 * r - 1) ^ 2 ≤ n) (hhi : n < (2 * r + 1) ^ 2) :
    spiralRadius n = r := by
  unfold spiralRadius
  have hs_lo : 2 * r - 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hlo)
  have hs_hi : Nat.sqrt n < 2 * r + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using hhi)
  omega

lemma spiralRadius_bounds {n : ℕ} (hn : 1 ≤ n) :
    let r := spiralRadius n
    1 ≤ r ∧ (2 * r - 1) ^ 2 ≤ n ∧ n < (2 * r + 1) ^ 2 := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  set s := Nat.sqrt n
  set r := spiralRadius n
  have hr_def : r = (s + 1) / 2 := rfl
  have hr1 : 1 ≤ r := by omega
  have h1 : 2 * r - 1 ≤ s := by omega
  have h2 : s + 1 ≤ 2 * r + 1 := by omega
  refine ⟨hr1, ?_, ?_⟩
  · calc (2 * r - 1) ^ 2 = (2 * r - 1) * (2 * r - 1) := sq _
      _ ≤ s * s := Nat.mul_le_mul h1 h1
      _ ≤ n := hle
  · calc n < (s + 1) * (s + 1) := hlt
      _ ≤ (2 * r + 1) * (2 * r + 1) := Nat.mul_le_mul h2 h2
      _ = (2 * r + 1) ^ 2 := (sq _).symm

lemma spiralCell_spiralIndex (u : ℤ × ℤ) : spiralCell (spiralIndex u) = u := by
  rcases u with ⟨x, y⟩
  unfold spiralIndex
  dsimp only
  set r : ℕ := max x.natAbs y.natAbs
  by_cases hr0 : r = 0
  · rw [if_pos hr0]
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    simp [spiralCell]
  · rw [if_neg hr0]
    have hr1 : 1 ≤ r := by omega
    have hx_le : x.natAbs ≤ r := le_max_left _ _
    have hy_le : y.natAbs ≤ r := le_max_right _ _
    have hmax_eq : x.natAbs = r ∨ y.natAbs = r := by
      rcases le_total x.natAbs y.natAbs with h | h
      · right; exact (max_eq_right h).symm
      · left; exact (max_eq_left h).symm
    have hsq_diff : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      have : (2 * r - 1 : ℕ) + 2 = 2 * r + 1 := by omega
      zify [show 1 ≤ 2 * r by omega]
      ring
    by_cases h1 : x = (r : ℤ) ∧ -(r : ℤ) < y
    · rw [if_pos h1]
      set k : ℕ := (y + (r : ℤ) - 1).toNat
      have hk_cast : (k : ℤ) = y + (r : ℤ) - 1 := by omega
      have hk_lt : k < 2 * r := by omega
      have hrad : spiralRadius ((2 * r - 1) ^ 2 + k) = r :=
        spiralRadius_eq_of_bounds hr1 (Nat.le_add_right _ _) (by omega)
      have hne : (2 * r - 1) ^ 2 + k ≠ 0 := by
        have : 1 ≤ (2 * r - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        omega
      unfold spiralCell
      rw [if_neg hne, hrad]
      dsimp only
      rw [Nat.add_sub_cancel_left, if_pos hk_lt]
      ext <;> omega
    · rw [if_neg h1]
      by_cases h2 : y = (r : ℤ) ∧ x < (r : ℤ)
      · rw [if_pos h2]
        set k : ℕ := (3 * (r : ℤ) - 1 - x).toNat
        have hk_cast : (k : ℤ) = 3 * (r : ℤ) - 1 - x := by omega
        have hk_lo : 2 * r ≤ k := by omega
        have hk_lt : k < 4 * r := by omega
        have hrad : spiralRadius ((2 * r - 1) ^ 2 + k) = r :=
          spiralRadius_eq_of_bounds hr1 (Nat.le_add_right _ _) (by omega)
        have hne : (2 * r - 1) ^ 2 + k ≠ 0 := by
          have : 1 ≤ (2 * r - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          omega
        unfold spiralCell
        rw [if_neg hne, hrad]
        dsimp only
        rw [Nat.add_sub_cancel_left, if_neg (by omega), if_pos hk_lt]
        ext <;> omega
      · rw [if_neg h2]
        by_cases h3 : x = -(r : ℤ) ∧ y < (r : ℤ)
        · rw [if_pos h3]
          set k : ℕ := (5 * (r : ℤ) - 1 - y).toNat
          have hk_cast : (k : ℤ) = 5 * (r : ℤ) - 1 - y := by omega
          have hk_lo : 4 * r ≤ k := by omega
          have hk_lt : k < 6 * r := by omega
          have hrad : spiralRadius ((2 * r - 1) ^ 2 + k) = r :=
            spiralRadius_eq_of_bounds hr1 (Nat.le_add_right _ _) (by omega)
          have hne : (2 * r - 1) ^ 2 + k ≠ 0 := by
            have : 1 ≤ (2 * r - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            omega
          unfold spiralCell
          rw [if_neg hne, hrad]
          dsimp only
          rw [Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_pos hk_lt]
          ext <;> omega
        · rw [if_neg h3]
          have h4 : y = -(r : ℤ) ∧ -(r : ℤ) < x := by omega
          set k : ℕ := (7 * (r : ℤ) - 1 + x).toNat
          have hk_cast : (k : ℤ) = 7 * (r : ℤ) - 1 + x := by omega
          have hk_lo : 6 * r ≤ k := by omega
          have hk_lt : k < 8 * r := by omega
          have hrad : spiralRadius ((2 * r - 1) ^ 2 + k) = r :=
            spiralRadius_eq_of_bounds hr1 (Nat.le_add_right _ _) (by omega)
          have hne : (2 * r - 1) ^ 2 + k ≠ 0 := by
            have : 1 ≤ (2 * r - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            omega
          unfold spiralCell
          rw [if_neg hne, hrad]
          dsimp only
          rw [Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ext <;> omega

lemma spiralIndex_spiralCell (n : ℕ) : spiralIndex (spiralCell n) = n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [spiralCell, spiralIndex]
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨hr1, hlo, hhi⟩ := spiralRadius_bounds hn1
    set r := spiralRadius n
    set k := n - (2 * r - 1) ^ 2
    have hsq_diff : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      zify [show 1 ≤ 2 * r by omega]; ring
    have hk_lt8 : k < 8 * r := by omega
    have hn_eq : (2 * r - 1) ^ 2 + k = n := by omega
    unfold spiralCell
    rw [if_neg hn0]
    change spiralIndex (
      if k < 2 * r then ((r : ℤ), 1 - (r : ℤ) + (k : ℤ))
      else if k < 4 * r then (3 * (r : ℤ) - 1 - (k : ℤ), (r : ℤ))
      else if k < 6 * r then (-(r : ℤ), 5 * (r : ℤ) - 1 - (k : ℤ))
      else (1 - 7 * (r : ℤ) + (k : ℤ), -(r : ℤ))) = n
    by_cases h1 : k < 2 * r
    · rw [if_pos h1]
      unfold spiralIndex; dsimp only
      have hmax : max (r : ℤ).natAbs (1 - (r : ℤ) + (k : ℤ)).natAbs = r := by omega
      rw [hmax, if_neg (by omega), if_pos (by omega)]
      omega
    · rw [if_neg h1]
      by_cases h2 : k < 4 * r
      · rw [if_pos h2]
        unfold spiralIndex; dsimp only
        have hmax : max (3 * (r : ℤ) - 1 - (k : ℤ)).natAbs (r : ℤ).natAbs = r := by omega
        rw [hmax, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        omega
      · rw [if_neg h2]
        by_cases h3 : k < 6 * r
        · rw [if_pos h3]
          unfold spiralIndex; dsimp only
          have hmax : max (-(r : ℤ)).natAbs (5 * (r : ℤ) - 1 - (k : ℤ)).natAbs = r := by omega
          rw [hmax, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          omega
        · rw [if_neg h3]
          unfold spiralIndex; dsimp only
          have hmax : max (1 - 7 * (r : ℤ) + (k : ℤ)).natAbs (-(r : ℤ)).natAbs = r := by omega
          rw [hmax, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega

lemma spiralCell_injective : Function.Injective spiralCell := by
  intro a b h
  have := congrArg spiralIndex h
  rwa [spiralIndex_spiralCell, spiralIndex_spiralCell] at this

lemma spiralIndex_lt_sq (u : ℤ × ℤ) {R : ℕ} (hx : u.1.natAbs ≤ R) (hy : u.2.natAbs ≤ R) :
    spiralIndex u < (2 * R + 1) ^ 2 := by
  rcases u with ⟨x, y⟩
  dsimp only at hx hy
  unfold spiralIndex; dsimp only
  set r : ℕ := max x.natAbs y.natAbs
  have hr_le : r ≤ R := max_le hx hy
  by_cases hr0 : r = 0
  · rw [if_pos hr0]; positivity
  · rw [if_neg hr0]
    have hr1 : 1 ≤ r := by omega
    have hsq_diff : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      zify [show 1 ≤ 2 * r by omega]; ring
    have hsq_le : (2 * r + 1) ^ 2 ≤ (2 * R + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hmax_eq : x.natAbs = r ∨ y.natAbs = r := by
      rcases le_total x.natAbs y.natAbs with h | h
      · right; exact (max_eq_right h).symm
      · left; exact (max_eq_left h).symm
    split_ifs <;> omega

lemma spiralCell_l1_le (n : ℕ) :
    (spiralCell n).1.natAbs + (spiralCell n).2.natAbs ≤ 2 * spiralRadius n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [spiralCell, spiralRadius]
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨hr1, hlo, hhi⟩ := spiralRadius_bounds hn1
    set r := spiralRadius n
    set k := n - (2 * r - 1) ^ 2
    have hsq_diff : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      zify [show 1 ≤ 2 * r by omega]; ring
    have hk_lt8 : k < 8 * r := by omega
    have hcell : spiralCell n =
        if k < 2 * r then ((r : ℤ), 1 - (r : ℤ) + (k : ℤ))
        else if k < 4 * r then (3 * (r : ℤ) - 1 - (k : ℤ), (r : ℤ))
        else if k < 6 * r then (-(r : ℤ), 5 * (r : ℤ) - 1 - (k : ℤ))
        else (1 - 7 * (r : ℤ) + (k : ℤ), -(r : ℤ)) := by
      unfold spiralCell; rw [if_neg hn0]
    rw [hcell]
    split_ifs <;> dsimp only <;> omega

def gridNbrs (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)}

lemma mem_gridNbrs_iff (u v : ℤ × ℤ) : v ∈ gridNbrs u ↔ Adjacent v u := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  simp only [gridNbrs, Adjacent, mem_insert, mem_singleton, Prod.mk.injEq]
  cases abs_cases (vx - ux) <;> cases abs_cases (vy - uy) <;> omega

def cellNbrs (n : ℕ) : Finset ℕ :=
  (gridNbrs (spiralCell n)).image spiralIndex

lemma mem_cellNbrs_iff (n i : ℕ) : i ∈ cellNbrs n ↔ Adjacent (spiralCell i) (spiralCell n) := by
  simp only [cellNbrs, mem_image, mem_gridNbrs_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [spiralCell_spiralIndex]
  · intro h
    exact ⟨spiralCell i, h, spiralIndex_spiralCell i⟩

lemma sum_cellNbrs (F : ℤ × ℤ → ℤ) (n : ℕ) :
    (cellNbrs n).sum (fun i => F (spiralCell i)) =
      F ((spiralCell n).1 + 1, (spiralCell n).2) +
      F ((spiralCell n).1 - 1, (spiralCell n).2) +
      F ((spiralCell n).1, (spiralCell n).2 + 1) +
      F ((spiralCell n).1, (spiralCell n).2 - 1) := by
  unfold cellNbrs
  rw [Finset.sum_image (fun a _ b _ h => by
    have := congrArg spiralCell h
    rwa [spiralCell_spiralIndex, spiralCell_spiralIndex] at this)]
  have hcongr : ∀ v ∈ gridNbrs (spiralCell n), F (spiralCell (spiralIndex v)) = F v := by
    intro v _; rw [spiralCell_spiralIndex]
  rw [Finset.sum_congr rfl hcongr]
  rcases spiralCell n with ⟨x, y⟩
  unfold gridNbrs
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

/-! ## Part 2: Manhattan Diamond Geometry and 4-Fold Rotation Symmetry -/

def l1 (u : ℤ × ℤ) : ℕ := u.1.natAbs + u.2.natAbs

def HarmEq (F : ℤ × ℤ → ℤ) (u : ℤ × ℤ) : Prop :=
  F u = F (u.1 + 1, u.2) + F (u.1 - 1, u.2) + F (u.1, u.2 + 1) + F (u.1, u.2 - 1)

def rotQ (q : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  match q with
  | ⟨0, _⟩ => (u.1, u.2)
  | ⟨1, _⟩ => (-u.2, u.1)
  | ⟨2, _⟩ => (-u.1, -u.2)
  | ⟨3, _⟩ => (u.2, -u.1)

lemma l1_rotQ (q : Fin 4) (u : ℤ × ℤ) : l1 (rotQ q u) = l1 u := by
  rcases u with ⟨x, y⟩
  fin_cases q <;> simp [rotQ, l1] <;> omega

lemma harmEq_rotQ_iff (F : ℤ × ℤ → ℤ) (q : Fin 4) (u : ℤ × ℤ) :
    HarmEq F (rotQ q u) ↔
      F (rotQ q u) =
        F (rotQ q (u.1 + 1, u.2)) + F (rotQ q (u.1 - 1, u.2)) +
        F (rotQ q (u.1, u.2 + 1)) + F (rotQ q (u.1, u.2 - 1)) := by
  rcases u with ⟨x, y⟩
  fin_cases q
  · rfl
  · simp only [HarmEq, rotQ]
    have h1 : -y + 1 = -(y - 1) := by ring
    have h2 : -y - 1 = -(y + 1) := by ring
    rw [h1, h2]; constructor <;> intro h <;> linarith
  · simp only [HarmEq, rotQ]
    have h1 : -x + 1 = -(x - 1) := by ring
    have h2 : -x - 1 = -(x + 1) := by ring
    have h3 : -y + 1 = -(y - 1) := by ring
    have h4 : -y - 1 = -(y + 1) := by ring
    rw [h1, h2, h3, h4]; constructor <;> intro h <;> linarith
  · simp only [HarmEq, rotQ]
    have h1 : -x + 1 = -(x - 1) := by ring
    have h2 : -x - 1 = -(x + 1) := by ring
    rw [h1, h2]; constructor <;> intro h <;> linarith

def qCell (r : ℕ) (q : Fin 4) (i : ℕ) : ℤ × ℤ :=
  rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ) + 1)

def tipCell (r : ℕ) (q : Fin 4) : ℤ × ℤ :=
  rotQ q ((r : ℤ) + 1, 0)

lemma l1_qCell {r i : ℕ} (hi : i < r) (q : Fin 4) : l1 (qCell r q i) = r + 1 := by
  rw [qCell, l1_rotQ]; unfold l1; omega

lemma l1_tipCell (r : ℕ) (q : Fin 4) : l1 (tipCell r q) = r + 1 := by
  rw [tipCell, l1_rotQ]; unfold l1; omega

lemma qCell_inj_i {r : ℕ} {q : Fin 4} {i j : ℕ} (h : qCell r q i = qCell r q j) : i = j := by
  unfold qCell at h
  fin_cases q <;> simp [rotQ] at h <;> omega

lemma qCell_disjoint_q {r : ℕ} {q1 q2 : Fin 4} {i1 i2 : ℕ}
    (h1 : i1 < r) (h2 : i2 < r) (heq : qCell r q1 i1 = qCell r q2 i2) : q1 = q2 := by
  unfold qCell at heq
  fin_cases q1 <;> fin_cases q2 <;> simp [rotQ] at heq ⊢ <;> omega

lemma tipCell_inj {r : ℕ} {q1 q2 : Fin 4} (heq : tipCell r q1 = tipCell r q2) : q1 = q2 := by
  unfold tipCell at heq
  fin_cases q1 <;> fin_cases q2 <;> simp [rotQ] at heq ⊢ <;> omega

lemma qCell_ne_tipCell {r : ℕ} {q1 q2 : Fin 4} {i : ℕ} (hi : i < r) :
    qCell r q1 i ≠ tipCell r q2 := by
  unfold qCell tipCell
  fin_cases q1 <;> fin_cases q2 <;> simp [rotQ] <;> omega

def prevQ (q : Fin 4) : Fin 4 :=
  match q with
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

lemma rotQ_tip_neg1 (r : ℕ) (hr : 1 ≤ r) (q : Fin 4) :
    rotQ q ((r : ℤ), -1) = qCell r (prevQ q) (r - 1) := by
  unfold qCell
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hcast]
  fin_cases q <;> simp [rotQ, prevQ]

lemma shell_classify {r : ℕ} (hr : 1 ≤ r) {u : ℤ × ℤ} (hu : l1 u = r + 1) :
    (∃ q : Fin 4, u = tipCell r q) ∨ (∃ (q : Fin 4) (i : ℕ), i < r ∧ u = qCell r q i) := by
  rcases u with ⟨x, y⟩
  unfold l1 at hu
  dsimp only at hu
  by_cases hy0 : y = 0
  · left
    by_cases hx0 : 0 < x
    · exact ⟨0, by simp [tipCell, rotQ]; omega⟩
    · exact ⟨2, by simp [tipCell, rotQ]; omega⟩
  · by_cases hx0 : x = 0
    · left
      by_cases hy_pos : 0 < y
      · exact ⟨1, by simp [tipCell, rotQ]; omega⟩
      · exact ⟨3, by simp [tipCell, rotQ]; omega⟩
    · right
      by_cases hx_pos : 0 < x
      · by_cases hy_pos : 0 < y
        · exact ⟨0, y.natAbs - 1, by omega, by simp [qCell, rotQ]; omega⟩
        · exact ⟨3, x.natAbs - 1, by omega, by simp [qCell, rotQ]; omega⟩
      · by_cases hy_pos : 0 < y
        · exact ⟨1, x.natAbs - 1, by omega, by simp [qCell, rotQ]; omega⟩
        · exact ⟨2, y.natAbs - 1, by omega, by simp [qCell, rotQ]; omega⟩

/-! ## Part 3: Alternating Quadrant Chain and Linear Propagation Lemma -/

def rhsQ (F : ℤ × ℤ → ℤ) (r : ℕ) (q : Fin 4) (i : ℕ) : ℤ :=
  F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) -
  F (rotQ q ((r : ℤ) - 2 - (i : ℤ), (i : ℤ) + 1)) -
  F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ)))

def zChain (F : ℤ × ℤ → ℤ) (r : ℕ) (q : Fin 4) : ℕ → ℤ
  | 0 => 0
  | i + 1 => rhsQ F r q i - zChain F r q i

def sgn (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

lemma sgn_succ (i : ℕ) : sgn (i + 1) = -sgn i := by
  unfold sgn; split_ifs <;> omega

lemma sgn_zero : sgn 0 = 1 := rfl

lemma zChain_of_harmEq {F G : ℤ × ℤ → ℤ} {r : ℕ}
    (hagree : ∀ u, l1 u ≤ r → G u = F u)
    (hharm : ∀ u, l1 u = r → HarmEq G u)
    (q : Fin 4) :
    ∀ i < r, G (qCell r q i) = zChain F r q i + sgn i * G (qCell r q 0) := by
  intro i
  induction i with
  | zero =>
    intro _; simp [zChain, sgn_zero]
  | succ i ih =>
    intro hi
    have hi' : i < r := by omega
    have hcell : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) = r := by
      rw [l1_rotQ]; unfold l1; omega
    have hin1 : l1 (rotQ q ((r : ℤ) - 2 - (i : ℤ), (i : ℤ) + 1)) ≤ r := by
      rw [l1_rotQ]; unfold l1; omega
    have hin2 : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ))) ≤ r := by
      rw [l1_rotQ]; unfold l1; omega
    have heq := (harmEq_rotQ_iff G q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)).mp (hharm _ hcell)
    dsimp only at heq
    have h1 : ((r : ℤ) - 1 - (i : ℤ) + 1, (i : ℤ) + 1) = ((r : ℤ) - (i : ℤ), (i : ℤ) + 1) := by
      ext <;> ring
    have h2 : ((r : ℤ) - 1 - (i : ℤ) - 1, (i : ℤ) + 1) = ((r : ℤ) - 2 - (i : ℤ), (i : ℤ) + 1) := by
      ext <;> ring
    have h3 : ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1 + 1) = ((r : ℤ) - ((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 1) := by
      ext <;> push_cast <;> ring
    have h4 : ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1 - 1) = ((r : ℤ) - 1 - (i : ℤ), (i : ℤ)) := by
      ext <;> ring
    rw [h1, h2, h3, h4] at heq
    have hG0 := hagree _ hcell.le
    have hG1 := hagree _ hin1
    have hG2 := hagree _ hin2
    have hih := ih hi'
    unfold qCell at hih ⊢
    simp only [zChain, rhsQ, sgn_succ]
    linarith

lemma zChain_linear_step {F F' : ℤ × ℤ → ℤ} {r : ℕ} {q : Fin 4} {t B : ℤ}
    (hF_bd : ∀ u, l1 u ≤ r → |F u| ≤ B)
    (hz_bd : ∀ i < r, |zChain F r q i| ≤ B)
    (hagree : ∀ u, l1 u ≤ r → F' u = F u)
    (hQ : ∀ i < r, F' (qCell r q i) = zChain F r q i + sgn i * t) :
    ∃ β : ℕ → ℤ, ∀ i ≤ r,
      zChain F' (r + 1) q i = β i + (-sgn i) * (i : ℤ) * t ∧ |β i| ≤ 3 * (i : ℤ) * B := by
  let β : ℕ → ℤ := fun i =>
    Nat.rec 0 (fun j acc =>
      (zChain F r q j -
        F (rotQ q ((r : ℤ) - 1 - (j : ℤ), (j : ℤ) + 1)) -
        F (rotQ q ((r : ℤ) - (j : ℤ), (j : ℤ)))) - acc) i
  refine ⟨β, ?_⟩
  intro i
  induction i with
  | zero =>
    intro _; simp [β, zChain]
  | succ i ih =>
    intro hi
    have hi_lt : i < r := by omega
    obtain ⟨hih_eq, hih_bd⟩ := ih (by omega)
    have hβ_succ : β (i + 1) =
        (zChain F r q i -
          F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) -
          F (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ)))) - β i := rfl
    have hcast1 : (((r + 1 : ℕ) : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1) =
        ((r : ℤ) - (i : ℤ), (i : ℤ) + 1) := by ext <;> push_cast <;> ring
    have hcast2 : (((r + 1 : ℕ) : ℤ) - 2 - (i : ℤ), (i : ℤ) + 1) =
        ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1) := by ext <;> push_cast <;> ring
    have hcast3 : (((r + 1 : ℕ) : ℤ) - 1 - (i : ℤ), (i : ℤ)) =
        ((r : ℤ) - (i : ℤ), (i : ℤ)) := by ext <;> push_cast <;> ring
    have hl2 : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) ≤ r := by
      rw [l1_rotQ]; unfold l1; omega
    have hl3 : l1 (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ))) ≤ r := by
      rw [l1_rotQ]; unfold l1; omega
    constructor
    · simp only [zChain, rhsQ, hcast1, hcast2, hcast3]
      have hF'1 : F' (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ) + 1)) = zChain F r q i + sgn i * t :=
        hQ i hi_lt
      rw [hF'1, hagree _ hl2, hagree _ hl3, hih_eq, hβ_succ, sgn_succ]
      push_cast; ring
    · rw [hβ_succ]
      have h1 := hz_bd i hi_lt
      have h2 := hF_bd _ hl2
      have h3 := hF_bd _ hl3
      have habs := abs_sub_le (zChain F r q i -
          F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) -
          F (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ)))) 0 (β i)
      rw [sub_zero, zero_sub, abs_neg] at habs
      have hsub1 : |zChain F r q i - F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) -
          F (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ)))| ≤ 3 * B := by
        have ha := abs_sub (zChain F r q i - F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)))
          (F (rotQ q ((r : ℤ) - (i : ℤ), (i : ℤ))))
        have hb := abs_sub (zChain F r q i) (F (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)))
        linarith
      push_cast
      linarith

/-! ## Part 4: Diamond Extension State & One-Ring Inductive Step -/

structure DiamondState (r : ℕ) where
  F : ℤ × ℤ → ℤ
  hr : 1 ≤ r
  inj : ∀ u v, l1 u ≤ r → l1 v ≤ r → F u = F v → u = v
  harm : ∀ u, l1 u < r → HarmEq F u
  nondeg : ∀ (q : Fin 4) (i j : ℕ), i < j → j < r → i % 2 = j % 2 →
    zChain F r q i ≠ zChain F r q j

lemma exists_diamond_bound (r : ℕ) (F : ℤ × ℤ → ℤ) :
    ∃ B : ℤ, 0 ≤ B ∧ (∀ u, l1 u ≤ r → |F u| ≤ B) ∧
      (∀ (q : Fin 4) (i : ℕ), i < r → |zChain F r q i| ≤ B) := by
  let S1 : Finset ℕ := Finset.range ((2 * r + 1) ^ 2)
  let B1 : ℤ := S1.sup' ⟨0, by simp [S1]⟩ (fun n => |F (spiralCell n)|)
  let S2 : Finset (Fin 4 × ℕ) := Finset.univ ×ˢ Finset.range (r + 1)
  let B2 : ℤ := S2.sup' ⟨(0, 0), by simp [S2]⟩ (fun qi => |zChain F r qi.1 qi.2|)
  refine ⟨max 0 (max B1 B2), le_max_left _ _, ?_, ?_⟩
  · intro u hu
    have hidx : spiralIndex u < (2 * r + 1) ^ 2 :=
      spiralIndex_lt_sq u (by unfold l1 at hu; omega) (by unfold l1 at hu; omega)
    have hle : |F (spiralCell (spiralIndex u))| ≤ B1 :=
      Finset.le_sup' (fun n => |F (spiralCell n)|) (Finset.mem_range.mpr hidx)
    rw [spiralCell_spiralIndex] at hle
    exact hle.trans ((le_max_left B1 B2).trans (le_max_right 0 _))
  · intro q i hi
    have hmem : (q, i) ∈ S2 := by simp [S2]; omega
    have hle : |zChain F r q i| ≤ B2 :=
      Finset.le_sup' (fun qi : Fin 4 × ℕ => |zChain F r qi.1 qi.2|) hmem
    exact hle.trans ((le_max_right B1 B2).trans (le_max_right 0 _))

def qScale (q : Fin 4) : ℤ :=
  match q with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 100
  | ⟨3, _⟩ => 1000

def tipCenter (q : Fin 4) (s : Bool) : ℤ :=
  if s then qScale q + qScale (prevQ q)
  else |qScale q - qScale (prevQ q)|

lemma ne_of_bucket_centers {x y c1 c2 M B : ℤ} (hMB : 8 * B < M)
    (hne : c1 ≠ c2)
    (h1 : c1 * M - 4 * B ≤ |x| ∧ |x| ≤ c1 * M + 4 * B)
    (h2 : c2 * M - 4 * B ≤ |y| ∧ |y| ≤ c2 * M + 4 * B) : x ≠ y := by
  intro hxy; rw [hxy] at h1
  have hdiff : c1 ≤ c2 - 1 ∨ c2 ≤ c1 - 1 := by omega
  rcases hdiff with h | h <;> nlinarith

lemma qScale_ne_zero : ∀ q : Fin 4, qScale q ≠ 0 := by decide
lemma tipCenter_ne_zero : ∀ (q : Fin 4) (s : Bool), tipCenter q s ≠ 0 := by decide
lemma qScale_inj : ∀ (q1 q2 : Fin 4), q1 ≠ q2 → qScale q1 ≠ qScale q2 := by decide
lemma tipCenter_ne_qScale : ∀ (q1 q2 : Fin 4) (s : Bool), tipCenter q1 s ≠ qScale q2 := by decide
lemma tipCenter_ne_tipCenter : ∀ (q1 q2 : Fin 4) (s1 s2 : Bool),
    q1 ≠ q2 → tipCenter q1 s1 ≠ tipCenter q2 s2 := by decide

lemma abs_sub_center_bounds {e c R : ℤ} (he : |e| ≤ R) :
    |c| - R ≤ |e - c| ∧ |e - c| ≤ |c| + R := by
  have h1 := abs_sub_abs_le_abs_sub c e
  have h2 := abs_sub e c
  rw [abs_sub_comm c e] at h1
  exact ⟨by linarith, by linarith⟩

lemma diamond_extend {r : ℕ} (S : DiamondState r) :
    ∃ S' : DiamondState (r + 1), ∀ u, l1 u ≤ r → S'.F u = S.F u := by
  obtain ⟨B, hB0, hF_bd, hz_bd⟩ := exists_diamond_bound r S.F
  let M : ℤ := 100 * ((r : ℤ) + 1) * (B + 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hB_lt : 100 * B < M := by
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast S.hr
    dsimp [M]; nlinarith
  have h8B : 8 * B < M := by linarith
  have h100B : 100 * ((r : ℤ) + 1) * B < M := by
    dsimp [M]; nlinarith
  let tVal (q : Fin 4) : ℤ := qScale q * M
  let qVal (q : Fin 4) (i : ℕ) : ℤ := zChain S.F r q i + sgn i * tVal q
  let tipVal (q : Fin 4) : ℤ :=
    S.F (rotQ q ((r : ℤ), 0)) - S.F (rotQ q ((r : ℤ) - 1, 0)) -
    qVal q 0 - qVal (prevQ q) (r - 1)
  let F' : ℤ × ℤ → ℤ := fun u =>
    if l1 u ≤ r then S.F u
    else if l1 u = r + 1 then
      if u.2 = 0 then
        if 0 < u.1 then tipVal 0 else tipVal 2
      else if u.1 = 0 then
        if 0 < u.2 then tipVal 1 else tipVal 3
      else if 0 < u.1 then
        if 0 < u.2 then qVal 0 (u.2.natAbs - 1) else qVal 3 (u.1.natAbs - 1)
      else
        if 0 < u.2 then qVal 1 (u.1.natAbs - 1) else qVal 2 (u.2.natAbs - 1)
    else 0
  have hagree : ∀ u, l1 u ≤ r → F' u = S.F u := fun u hu => by simp [F', hu]
  have hF'_shell : ∀ (x y : ℤ), l1 (x, y) = r + 1 →
      F' (x, y) =
        if y = 0 then if 0 < x then tipVal 0 else tipVal 2
        else if x = 0 then if 0 < y then tipVal 1 else tipVal 3
        else if 0 < x then if 0 < y then qVal 0 (y.natAbs - 1) else qVal 3 (x.natAbs - 1)
        else if 0 < y then qVal 1 (x.natAbs - 1) else qVal 2 (y.natAbs - 1) := by
    intro x y hu
    dsimp only [F']
    rw [if_neg (by omega), if_pos hu]
  have hF'_tip : ∀ q : Fin 4, F' (tipCell r q) = tipVal q := by
    intro q
    have hl : l1 (tipCell r q) = r + 1 := l1_tipCell r q
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩
    · have hu : tipCell r ⟨_, hq⟩ = ((r : ℤ) + 1, 0) := rfl
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_pos rfl, if_pos (by omega)]
      exact congrArg tipVal (Fin.ext rfl)
    · have hu : tipCell r ⟨_, hq⟩ = (0, (r : ℤ) + 1) := by simp [tipCell, rotQ]
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      exact congrArg tipVal (Fin.ext rfl)
    · have hu : tipCell r ⟨_, hq⟩ = (-((r : ℤ) + 1), 0) := by simp [tipCell, rotQ]
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_pos rfl, if_neg (by omega)]
      exact congrArg tipVal (Fin.ext rfl)
    · have hu : tipCell r ⟨_, hq⟩ = (0, -((r : ℤ) + 1)) := by simp [tipCell, rotQ]
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]
      exact congrArg tipVal (Fin.ext rfl)
    · omega
  have hF'_q : ∀ (q : Fin 4) (i : ℕ), i < r → F' (qCell r q i) = qVal q i := by
    intro q i hi
    have hl : l1 (qCell r q i) = r + 1 := l1_qCell hi q
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩
    · have hu : qCell r ⟨_, hq⟩ i = ((r : ℤ) - (i : ℤ), (i : ℤ) + 1) := rfl
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      exact congr (congrArg qVal (Fin.ext rfl)) (by omega)
    · have hu : qCell r ⟨_, hq⟩ i = (-((i : ℤ) + 1), (r : ℤ) - (i : ℤ)) := rfl
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact congr (congrArg qVal (Fin.ext rfl)) (by omega)
    · have hu : qCell r ⟨_, hq⟩ i = (-((r : ℤ) - (i : ℤ)), -((i : ℤ) + 1)) := rfl
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact congr (congrArg qVal (Fin.ext rfl)) (by omega)
    · have hu : qCell r ⟨_, hq⟩ i = ((i : ℤ) + 1, -((r : ℤ) - (i : ℤ))) := rfl
      rw [hu] at hl ⊢; rw [hF'_shell _ _ hl]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      exact congr (congrArg qVal (Fin.ext rfl)) (by omega)
    · omega
  -- Bucket separation bounds on |F' u|
  have hbd_old : ∀ v, l1 v ≤ r → (0 : ℤ) * M - 4 * B ≤ |S.F v| ∧ |S.F v| ≤ (0 : ℤ) * M + 4 * B := by
    intro v hv
    have h1 := hF_bd v hv
    have h2 : 0 ≤ |S.F v| := abs_nonneg _
    constructor <;> linarith only [h1, h2, hB0]
  have hbd_qVal : ∀ (q : Fin 4) (i : ℕ), i < r →
      qScale q * M - 4 * B ≤ |qVal q i| ∧ |qVal q i| ≤ qScale q * M + 4 * B := by
    intro q i hi
    have hz : |zChain S.F r q i| ≤ 4 * B := by
      have := hz_bd q i hi
      linarith only [this, hB0]
    have hq_pos : 0 < qScale q := by fin_cases q <;> decide
    have ht_pos : 0 < qScale q * M := mul_pos hq_pos hM_pos
    have hrew : qVal q i = zChain S.F r q i - (-(sgn i * (qScale q * M))) := by
      dsimp only [qVal, tVal]; ring
    have hc : |-(sgn i * (qScale q * M))| = qScale q * M := by
      rw [abs_neg, abs_mul]
      have hs : |sgn i| = 1 := by unfold sgn; split_ifs <;> norm_num
      rw [hs, one_mul, abs_of_pos ht_pos]
    rw [hrew]
    simpa only [hc] using abs_sub_center_bounds (c := -(sgn i * (qScale q * M))) hz
  have hbd_tipVal : ∀ q : Fin 4, ∃ s : Bool,
      tipCenter q s * M - 4 * B ≤ |tipVal q| ∧ |tipVal q| ≤ tipCenter q s * M + 4 * B := by
    intro q
    have hr1 : 1 ≤ r := S.hr
    have hc1 : |S.F (rotQ q ((r : ℤ), 0))| ≤ B := hF_bd _ (by rw [l1_rotQ]; unfold l1; omega)
    have hc2 : |S.F (rotQ q ((r : ℤ) - 1, 0))| ≤ B := hF_bd _ (by rw [l1_rotQ]; unfold l1; omega)
    have hz0 : |zChain S.F r q 0| ≤ B := hz_bd q 0 (by omega)
    have hzr : |zChain S.F r (prevQ q) (r - 1)| ≤ B := hz_bd (prevQ q) (r - 1) (by omega)
    let err : ℤ := S.F (rotQ q ((r : ℤ), 0)) - S.F (rotQ q ((r : ℤ) - 1, 0)) -
      zChain S.F r q 0 - zChain S.F r (prevQ q) (r - 1)
    have herr : |err| ≤ 4 * B := by
      dsimp only [err]
      have h1 := abs_sub (S.F (rotQ q ((r : ℤ), 0)) - S.F (rotQ q ((r : ℤ) - 1, 0)) - zChain S.F r q 0)
        (zChain S.F r (prevQ q) (r - 1))
      have h2 := abs_sub (S.F (rotQ q ((r : ℤ), 0)) - S.F (rotQ q ((r : ℤ) - 1, 0))) (zChain S.F r q 0)
      have h3 := abs_sub (S.F (rotQ q ((r : ℤ), 0))) (S.F (rotQ q ((r : ℤ) - 1, 0)))
      linarith only [h1, h2, h3, hc1, hc2, hz0, hzr]
    have htip_eq : tipVal q = err - tVal q - sgn (r - 1) * tVal (prevQ q) := by
      dsimp only [tipVal, qVal, err]; rw [sgn_zero, one_mul]; ring
    rw [htip_eq]
    have hq1_pos : 0 < qScale q * M := mul_pos (by fin_cases q <;> decide) hM_pos
    have hq2_pos : 0 < qScale (prevQ q) * M := mul_pos (by fin_cases q <;> decide) hM_pos
    dsimp only [tVal]
    unfold sgn
    split_ifs
    · refine ⟨true, ?_⟩
      have heq : err - qScale q * M - 1 * (qScale (prevQ q) * M) =
          err - (qScale q * M + qScale (prevQ q) * M) := by ring
      have hc : tipCenter q true * M = |qScale q * M + qScale (prevQ q) * M| := by
        rw [abs_of_pos (add_pos hq1_pos hq2_pos)]; simp [tipCenter, add_mul]
      rw [heq, hc]
      exact abs_sub_center_bounds herr
    · refine ⟨false, ?_⟩
      have heq : err - qScale q * M - (-1) * (qScale (prevQ q) * M) =
          err - (qScale q * M - qScale (prevQ q) * M) := by ring
      have hc : tipCenter q false * M = |qScale q * M - qScale (prevQ q) * M| := by
        simp only [tipCenter, Bool.false_eq_true, ↓reduceIte]
        rw [← sub_mul, abs_mul, abs_of_pos hM_pos]
      rw [heq, hc]
      exact abs_sub_center_bounds herr
  -- Pairwise bucket disjointness helper
  have hq_ne_old : ∀ (q : Fin 4) (i : ℕ) (v : ℤ × ℤ), i < r → l1 v ≤ r → qVal q i ≠ S.F v :=
    fun q i v hi hv => ne_of_bucket_centers h8B (qScale_ne_zero q) (hbd_qVal q i hi) (hbd_old v hv)
  have htip_ne_old : ∀ (q : Fin 4) (v : ℤ × ℤ), l1 v ≤ r → tipVal q ≠ S.F v := by
    intro q v hv
    obtain ⟨s, hs⟩ := hbd_tipVal q
    exact ne_of_bucket_centers h8B (tipCenter_ne_zero q s) hs (hbd_old v hv)
  have hq_ne_q_diff : ∀ (q1 q2 : Fin 4) (i1 i2 : ℕ),
      i1 < r → i2 < r → q1 ≠ q2 → qVal q1 i1 ≠ qVal q2 i2 :=
    fun q1 q2 i1 i2 hi1 hi2 hne =>
      ne_of_bucket_centers h8B (qScale_inj q1 q2 hne) (hbd_qVal q1 i1 hi1) (hbd_qVal q2 i2 hi2)
  have hq_ne_q_same : ∀ (q : Fin 4) (i1 i2 : ℕ),
      i1 < r → i2 < r → i1 ≠ i2 → qVal q i1 ≠ qVal q i2 := by
    intro q i1 i2 hi1 hi2 hne heq
    by_cases hpar : i1 % 2 = i2 % 2
    · have hsgn : sgn i1 = sgn i2 := by unfold sgn; rw [hpar]
      have hz_eq : zChain S.F r q i1 = zChain S.F r q i2 := by
        dsimp only [qVal] at heq; rw [hsgn] at heq; linarith
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact S.nondeg q i1 i2 hlt hi2 hpar hz_eq
      · exact S.nondeg q i2 i1 hlt hi1 hpar.symm hz_eq.symm
    · have h1 := hz_bd q i1 hi1
      have h2 := hz_bd q i2 hi2
      have hq_ge : 1 ≤ qScale q := by fin_cases q <;> decide
      have hqM : M ≤ qScale q * M := le_mul_of_one_le_left hM_pos.le hq_ge
      have hdiff_le : |zChain S.F r q i1 - zChain S.F r q i2| ≤ 2 * B := by
        have := abs_sub (zChain S.F r q i1) (zChain S.F r q i2)
        linarith only [this, h1, h2]
      dsimp only [qVal, tVal] at heq
      unfold sgn at heq
      have hcases : (i1 % 2 = 0 ∧ i2 % 2 ≠ 0) ∨ (i1 % 2 ≠ 0 ∧ i2 % 2 = 0) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [ha, hb, ↓reduceIte, one_mul, neg_one_mul] at heq
        have hsub : zChain S.F r q i1 - zChain S.F r q i2 = -(2 * (qScale q * M)) := by
          linarith only [heq]
        rw [hsub, abs_neg, abs_of_pos (by linarith only [hqM, hM_pos])] at hdiff_le
        linarith only [hdiff_le, hqM, hB_lt, hB0]
      · simp only [ha, hb, ↓reduceIte, one_mul, neg_one_mul] at heq
        have hsub : zChain S.F r q i1 - zChain S.F r q i2 = 2 * (qScale q * M) := by
          linarith only [heq]
        rw [hsub, abs_of_pos (by linarith only [hqM, hM_pos])] at hdiff_le
        linarith only [hdiff_le, hqM, hB_lt, hB0]
  have htip_ne_q : ∀ (q1 q2 : Fin 4) (i : ℕ), i < r → tipVal q1 ≠ qVal q2 i := by
    intro q1 q2 i hi
    obtain ⟨s, hs⟩ := hbd_tipVal q1
    exact ne_of_bucket_centers h8B (tipCenter_ne_qScale q1 q2 s) hs (hbd_qVal q2 i hi)
  have htip_ne_tip : ∀ (q1 q2 : Fin 4), q1 ≠ q2 → tipVal q1 ≠ tipVal q2 := by
    intro q1 q2 hne
    obtain ⟨s1, hs1⟩ := hbd_tipVal q1
    obtain ⟨s2, hs2⟩ := hbd_tipVal q2
    exact ne_of_bucket_centers h8B (tipCenter_ne_tipCenter q1 q2 s1 s2 hne) hs1 hs2
  -- Construct DiamondState (r + 1)!
  refine ⟨⟨F', by omega, ?_, ?_, ?_⟩, hagree⟩
  · -- Injectivity on D_{r + 1}
    intro u v hu hv heq
    by_cases hu_old : l1 u ≤ r
    · by_cases hv_old : l1 v ≤ r
      · rw [hagree u hu_old, hagree v hv_old] at heq
        exact S.inj u v hu_old hv_old heq
      · have hv_sh : l1 v = r + 1 := by omega
        rcases shell_classify S.hr hv_sh with ⟨q, rfl⟩ | ⟨q, i, hi, rfl⟩
        · rw [hagree u hu_old, hF'_tip q] at heq
          exact absurd heq.symm (htip_ne_old q u hu_old)
        · rw [hagree u hu_old, hF'_q q i hi] at heq
          exact absurd heq.symm (hq_ne_old q i u hi hu_old)
    · have hu_sh : l1 u = r + 1 := by omega
      by_cases hv_old : l1 v ≤ r
      · rcases shell_classify S.hr hu_sh with ⟨q, rfl⟩ | ⟨q, i, hi, rfl⟩
        · rw [hF'_tip q, hagree v hv_old] at heq
          exact absurd heq (htip_ne_old q v hv_old)
        · rw [hF'_q q i hi, hagree v hv_old] at heq
          exact absurd heq (hq_ne_old q i v hi hv_old)
      · have hv_sh : l1 v = r + 1 := by omega
        rcases shell_classify S.hr hu_sh with ⟨q1, rfl⟩ | ⟨q1, i1, hi1, rfl⟩ <;>
        rcases shell_classify S.hr hv_sh with ⟨q2, rfl⟩ | ⟨q2, i2, hi2, rfl⟩
        · rw [hF'_tip q1, hF'_tip q2] at heq
          by_cases hqq : q1 = q2
          · subst hqq; rfl
          · exact absurd heq (htip_ne_tip q1 q2 hqq)
        · rw [hF'_tip q1, hF'_q q2 i2 hi2] at heq
          exact absurd heq (htip_ne_q q1 q2 i2 hi2)
        · rw [hF'_q q1 i1 hi1, hF'_tip q2] at heq
          exact absurd heq.symm (htip_ne_q q2 q1 i1 hi1)
        · rw [hF'_q q1 i1 hi1, hF'_q q2 i2 hi2] at heq
          by_cases hqq : q1 = q2
          · subst hqq
            by_cases hii : i1 = i2
            · subst hii; rfl
            · exact absurd heq (hq_ne_q_same q1 i1 i2 hi1 hi2 hii)
          · exact absurd heq (hq_ne_q_diff q1 q2 i1 i2 hi1 hi2 hqq)
  · -- Harmonic equations on D_r
    intro u hu
    by_cases hu_in : l1 u < r
    · have hh := S.harm u hu_in
      unfold HarmEq at hh ⊢
      have h1 : l1 (u.1 + 1, u.2) ≤ r := by unfold l1 at hu_in ⊢; omega
      have h2 : l1 (u.1 - 1, u.2) ≤ r := by unfold l1 at hu_in ⊢; omega
      have h3 : l1 (u.1, u.2 + 1) ≤ r := by unfold l1 at hu_in ⊢; omega
      have h4 : l1 (u.1, u.2 - 1) ≤ r := by unfold l1 at hu_in ⊢; omega
      rw [hagree u hu_in.le, hagree _ h1, hagree _ h2, hagree _ h3, hagree _ h4]
      exact hh
    · have hu_sh : l1 u = r := by omega
      by_cases hr1_eq : r = 1
      · -- When r = 1, every cell on ∂D_1 is one of the 4 tips rotQ q (1, 0)!
        have htip_only : ∃ q : Fin 4, u = rotQ q ((r : ℤ), 0) := by
          rcases u with ⟨x, y⟩
          unfold l1 at hu_sh; dsimp only at hu_sh
          by_cases hy0 : y = 0
          · by_cases hx0 : 0 < x
            · exact ⟨0, by simp [rotQ]; omega⟩
            · exact ⟨2, by simp [rotQ]; omega⟩
          · by_cases hy_pos : 0 < y
            · exact ⟨1, by simp [rotQ]; omega⟩
            · exact ⟨3, by simp [rotQ]; omega⟩
        obtain ⟨q, rfl⟩ := htip_only
        rw [harmEq_rotQ_iff]
        dsimp only
        have hl_u : l1 (rotQ q ((r : ℤ), 0)) ≤ r := by rw [l1_rotQ]; unfold l1; omega
        have hl_in : l1 (rotQ q ((r : ℤ) - 1, 0)) ≤ r := by rw [l1_rotQ]; unfold l1; omega
        have h_out : rotQ q ((r : ℤ) + 1, 0) = tipCell r q := rfl
        have h_up : rotQ q ((r : ℤ), (0 : ℤ) + 1) = qCell r q 0 := by simp [qCell]
        have h_dn : rotQ q ((r : ℤ), (0 : ℤ) - 1) = qCell r (prevQ q) (r - 1) := by
          simpa using rotQ_tip_neg1 r S.hr q
        rw [hagree _ hl_u, hagree _ hl_in, h_out, h_up, h_dn, hF'_tip q,
          hF'_q q 0 (by omega), hF'_q (prevQ q) (r - 1) (by omega)]
        dsimp only [tipVal]; ring
      · have hr2 : 1 ≤ r - 1 := by have := S.hr; omega
        have hsh' : l1 u = (r - 1) + 1 := by omega
        rcases shell_classify hr2 hsh' with ⟨q, rfl⟩ | ⟨q, i, hi, rfl⟩
        · have hcast : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by omega
          unfold tipCell
          rw [hcast, harmEq_rotQ_iff]
          dsimp only
          have hl_u : l1 (rotQ q ((r : ℤ), 0)) ≤ r := by rw [l1_rotQ]; unfold l1; omega
          have hl_in : l1 (rotQ q ((r : ℤ) - 1, 0)) ≤ r := by rw [l1_rotQ]; unfold l1; omega
          have h_out : rotQ q ((r : ℤ) + 1, 0) = tipCell r q := rfl
          have h_up : rotQ q ((r : ℤ), (0 : ℤ) + 1) = qCell r q 0 := by simp [qCell]
          have h_dn : rotQ q ((r : ℤ), (0 : ℤ) - 1) = qCell r (prevQ q) (r - 1) := by
            simpa using rotQ_tip_neg1 r S.hr q
          rw [hagree _ hl_u, hagree _ hl_in, h_out, h_up, h_dn, hF'_tip q,
            hF'_q q 0 (by omega), hF'_q (prevQ q) (r - 1) (by omega)]
          dsimp only [tipVal]; ring
        · have hcast : (((r - 1 : ℕ) : ℤ) - (i : ℤ)) = (r : ℤ) - 1 - (i : ℤ) := by omega
          unfold qCell
          rw [hcast, harmEq_rotQ_iff]
          dsimp only
          have hl_u : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1)) ≤ r := by
            rw [l1_rotQ]; unfold l1; omega
          have hl_in1 : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ) - 1, (i : ℤ) + 1)) ≤ r := by
            rw [l1_rotQ]; unfold l1; omega
          have hl_in2 : l1 (rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1 - 1)) ≤ r := by
            rw [l1_rotQ]; unfold l1; omega
          have h_out1 : rotQ q ((r : ℤ) - 1 - (i : ℤ) + 1, (i : ℤ) + 1) = qCell r q i := by
            unfold qCell; congr 1; ext <;> ring
          have h_out2 : rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1 + 1) = qCell r q (i + 1) := by
            unfold qCell; congr 1; ext <;> push_cast <;> ring
          have h_in1_eq : rotQ q ((r : ℤ) - 1 - (i : ℤ) - 1, (i : ℤ) + 1) =
              rotQ q ((r : ℤ) - 2 - (i : ℤ), (i : ℤ) + 1) := by congr 1; ext <;> ring
          have h_in2_eq : rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ) + 1 - 1) =
              rotQ q ((r : ℤ) - 1 - (i : ℤ), (i : ℤ)) := by congr 1; ext <;> ring
          rw [hagree _ hl_u, hagree _ hl_in1, hagree _ hl_in2, h_out1, h_out2,
            h_in1_eq, h_in2_eq, hF'_q q i (by omega), hF'_q q (i + 1) (by omega)]
          dsimp only [qVal]
          simp only [zChain, rhsQ, sgn_succ]
          ring
  · -- Non-degeneracy of zChain on D_{r + 1} for the next ring!
    intro q i j hij hjr hpar heq
    obtain ⟨β, hβ⟩ := zChain_linear_step hF_bd (hz_bd q) hagree (hF'_q q)
    obtain ⟨hi_eq, hi_bd⟩ := hβ i (by omega)
    obtain ⟨hj_eq, hj_bd⟩ := hβ j (by omega)
    rw [hi_eq, hj_eq] at heq
    have hsgn : sgn i = sgn j := by unfold sgn; rw [hpar]
    rw [hsgn] at heq
    have hdiff : (-sgn j) * (((j : ℤ) - (i : ℤ)) * tVal q) = β i - β j := by linarith only [heq]
    have hji : (2 : ℤ) ≤ (j : ℤ) - (i : ℤ) := by omega
    have hq_ge : 1 ≤ qScale q := by fin_cases q <;> decide
    have ht_ge : M ≤ tVal q := le_mul_of_one_le_left hM_pos.le hq_ge
    have hprod_ge : 2 * M ≤ ((j : ℤ) - (i : ℤ)) * tVal q :=
      mul_le_mul hji ht_ge hM_pos.le (by omega)
    have hβ_sum : |β i - β j| ≤ 6 * (r : ℤ) * B := by
      have habs := abs_sub (β i) (β j)
      have hi_le : (i : ℤ) ≤ r := by exact_mod_cast (by omega : i ≤ r)
      have hj_le : (j : ℤ) ≤ r := by exact_mod_cast (by omega : j ≤ r)
      have h1 : 3 * (i : ℤ) * B ≤ 3 * (r : ℤ) * B :=
        mul_le_mul_of_nonneg_right (by omega) hB0
      have h2 : 3 * (j : ℤ) * B ≤ 3 * (r : ℤ) * B :=
        mul_le_mul_of_nonneg_right (by omega) hB0
      linarith only [habs, hi_bd, hj_bd, h1, h2]
    have h6r : 6 * (r : ℤ) * B < 2 * M := by
      have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
      nlinarith only [h100B, hB0, hr0]
    have habs_diff : |β i - β j| = ((j : ℤ) - (i : ℤ)) * tVal q := by
      rw [← hdiff, abs_mul, abs_neg]
      have hs1 : |sgn j| = 1 := by unfold sgn; split_ifs <;> norm_num
      rw [hs1, one_mul, abs_of_nonneg (by linarith only [hprod_ge, hM_pos])]
    linarith only [habs_diff, hprod_ge, hβ_sum, h6r]

end OMA.Proof_oeis_a358337_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a358337_R1_H2_R1.H1 := by
  classical
  open OMA.S_oeis_a358337 OMA.Proof_oeis_a358337_R1_H2_R1_H1 in
  intro m
  let R : ℕ := max 1 (2 * spiralRadius m + 2)
  let K : ℕ := (2 * (R + 1) + 1) ^ 2
  have hR1 : 1 ≤ R := le_max_left _ _
  have hm_in_R : ∀ i < m, l1 (spiralCell i) ≤ R := by
    intro i hi
    have hrad_le : spiralRadius i ≤ spiralRadius m := by
      unfold spiralRadius
      have : Nat.sqrt i ≤ Nat.sqrt m := Nat.sqrt_le_sqrt hi.le
      omega
    have hl := spiralCell_l1_le i
    have hR2 : 2 * spiralRadius m + 2 ≤ R := le_max_right _ _
    unfold l1
    omega
  have hm_le_K : m ≤ K := by
    by_cases hm0 : m = 0
    · omega
    · have h1 : spiralIndex (spiralCell (m - 1)) < (2 * (R + 1) + 1) ^ 2 := by
        have hl := hm_in_R (m - 1) (by omega)
        unfold l1 at hl
        exact spiralIndex_lt_sq (spiralCell (m - 1)) (by omega) (by omega)
      rw [spiralIndex_spiralCell] at h1
      omega
  refine ⟨K, hm_le_K, fun p hp => ?_⟩
  obtain ⟨hp_inj, hp_sum⟩ := hp
  let F0 : ℤ × ℤ → ℤ := fun u => p (spiralIndex u)
  have hidx_K : ∀ u, l1 u ≤ R + 1 → spiralIndex u < K := by
    intro u hu
    unfold l1 at hu
    exact spiralIndex_lt_sq u (by omega) (by omega)
  have hF0_inj : ∀ u v, l1 u ≤ R + 1 → l1 v ≤ R + 1 → F0 u = F0 v → u = v := by
    intro u v hu hv heq
    have h1 := hp_inj (spiralIndex u) (hidx_K u hu) (spiralIndex v) (hidx_K v hv) heq
    have h2 := congrArg spiralCell h1
    rwa [spiralCell_spiralIndex, spiralCell_spiralIndex] at h2
  have hF0_harm : ∀ u, l1 u ≤ R → HarmEq F0 u := by
    intro u hu
    have hu_K : spiralIndex u < K := hidx_K u (by omega)
    have hnbrs_K : ∀ j ∈ cellNbrs (spiralIndex u), j < K := by
      intro j hj
      rw [mem_cellNbrs_iff, spiralCell_spiralIndex] at hj
      unfold Adjacent at hj
      have hlj : l1 (spiralCell j) ≤ R + 1 := by
        unfold l1 at hu ⊢
        cases abs_cases ((spiralCell j).1 - u.1) <;> cases abs_cases ((spiralCell j).2 - u.2) <;> omega
      have hidx := hidx_K (spiralCell j) hlj
      rwa [spiralIndex_spiralCell] at hidx
    have hsum := hp_sum (spiralIndex u) hu_K (cellNbrs (spiralIndex u))
      (mem_cellNbrs_iff (spiralIndex u)) hnbrs_K
    have hrew := sum_cellNbrs F0 (spiralIndex u)
    rw [spiralCell_spiralIndex] at hrew
    have hcongr : (cellNbrs (spiralIndex u)).sum p =
        (cellNbrs (spiralIndex u)).sum (fun j => F0 (spiralCell j)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F0]; rw [spiralIndex_spiralCell]
    rw [hcongr, hrew] at hsum
    exact hsum
  have hS0_nondeg : ∀ (q : Fin 4) (i j : ℕ), i < j → j < R → i % 2 = j % 2 →
      zChain F0 R q i ≠ zChain F0 R q j := by
    intro q i j hij hjR hpar hz_eq
    have hi_eq := zChain_of_harmEq (F := F0) (G := F0) (fun _ _ => rfl)
      (fun u hu => hF0_harm u hu.le) q i (by omega)
    have hj_eq := zChain_of_harmEq (F := F0) (G := F0) (fun _ _ => rfl)
      (fun u hu => hF0_harm u hu.le) q j hjR
    have hsgn : sgn i = sgn j := by unfold sgn; rw [hpar]
    have hFeq : F0 (qCell R q i) = F0 (qCell R q j) := by
      rw [hi_eq, hj_eq, hz_eq, hsgn]
    have hcell_eq := hF0_inj _ _ (l1_qCell (by omega) q).le (l1_qCell hjR q).le hFeq
    have := qCell_inj_i hcell_eq
    omega
  let S0 : DiamondState R :=
    ⟨F0, hR1, fun u v hu hv => hF0_inj u v (by omega) (by omega),
     fun u hu => hF0_harm u hu.le, hS0_nondeg⟩
  -- Build chain of DiamondState (R + d) by Nat.rec using Classical.choose on diamond_extend
  let stepFn : ∀ d : ℕ, DiamondState (R + d) → DiamondState (R + d + 1) :=
    fun _ s => Classical.choose (diamond_extend s)
  have hstep_agree : ∀ (d : ℕ) (s : DiamondState (R + d)) (u : ℤ × ℤ),
      l1 u ≤ R + d → (stepFn d s).F u = s.F u :=
    fun d s => Classical.choose_spec (diamond_extend s)
  let chain : ∀ d : ℕ, DiamondState (R + d) :=
    fun d => Nat.rec (motive := fun k => DiamondState (R + k)) S0 stepFn d
  have hchain_add : ∀ (d1 diff : ℕ) (u : ℤ × ℤ), l1 u ≤ R + d1 →
      (chain (d1 + diff)).F u = (chain d1).F u := by
    intro d1 diff
    induction diff with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u hu
      have h1 : (chain (d1 + k + 1)).F u = (chain (d1 + k)).F u :=
        hstep_agree (d1 + k) (chain (d1 + k)) u (by omega)
      exact h1.trans (ih u hu)
  have hchain_mono : ∀ (d1 d2 : ℕ), d1 ≤ d2 → ∀ u, l1 u ≤ R + d1 →
      (chain d2).F u = (chain d1).F u := by
    intro d1 d2 hle u hu
    have h := hchain_add d1 (d2 - d1) u hu
    rwa [Nat.add_sub_cancel' hle] at h
  let Fglob : ℤ × ℤ → ℤ := fun u => (chain (l1 u)).F u
  have hFglob_eq : ∀ (d : ℕ) (u : ℤ × ℤ), l1 u ≤ d → Fglob u = (chain d).F u := by
    intro d u hu
    exact (hchain_mono (l1 u) d hu u (by omega)).symm
  refine ⟨fun n => Fglob (spiralCell n), ⟨?_, ?_⟩, ?_⟩
  · -- Injectivity of b
    intro i j hij
    let u := spiralCell i
    let v := spiralCell j
    let d := max (l1 u) (l1 v)
    have hu_eq : Fglob u = (chain d).F u := hFglob_eq d u (le_max_left _ _)
    have hv_eq : Fglob v = (chain d).F v := hFglob_eq d v (le_max_right _ _)
    have hch_eq : (chain d).F u = (chain d).F v := by
      rw [← hu_eq, ← hv_eq]; exact hij
    have huv : u = v := (chain d).inj u v (by omega) (by omega) hch_eq
    exact spiralCell_injective huv
  · -- 4-neighbor sum equation at every n
    intro n
    refine ⟨cellNbrs n, mem_cellNbrs_iff n, ?_⟩
    rw [sum_cellNbrs Fglob n]
    set u := spiralCell n
    let d := l1 u + 1
    have hh := (chain d).harm u (by omega)
    unfold HarmEq at hh
    dsimp only
    rw [hFglob_eq d u (by omega),
      hFglob_eq d (u.1 + 1, u.2) (by dsimp only [d]; unfold l1; omega),
      hFglob_eq d (u.1 - 1, u.2) (by dsimp only [d]; unfold l1; omega),
      hFglob_eq d (u.1, u.2 + 1) (by dsimp only [d]; unfold l1; omega),
      hFglob_eq d (u.1, u.2 - 1) (by dsimp only [d]; unfold l1; omega)]
    exact hh
  · -- Agreement with p on [0, m)
    intro i hi
    dsimp only
    have h0 : Fglob (spiralCell i) = (chain 0).F (spiralCell i) := by
      have hl : l1 (spiralCell i) ≤ R := hm_in_R i hi
      exact hchain_mono 0 (l1 (spiralCell i)) (Nat.zero_le _) (spiralCell i) hl
    rw [h0]
    change p (spiralIndex (spiralCell i)) = p i
    rw [spiralIndex_spiralCell]
