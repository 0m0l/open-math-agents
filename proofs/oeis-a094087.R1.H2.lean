import OMAReductions.R_oeis_a094087_R1
import Mathlib

/-!
Use coordinates `z = x + 2y` on the torus. In three passes along the rows, move the
centers at levels `5j` to `5j - 2`, then to `5j - 3`, then to `5j - 5`.
Each pass moves one center at a time and uses extra centers at the moving gap.
The final row returns the levels to `5j` modulo the side length.
-/

namespace A094087Upper

open Finset OMA.S_oeis_a094087

/-- Level of the `j`-th center in row `y`. -/
private def level (r y j : ℤ) : ℤ :=
  5 * j - (if y < 0 then 0
    else if y < 2 * r then if 2 * j ≤ y then 2 else 0
    else if y < 3 * r then if 2 * r + j ≤ y then 3 else 2
    else if y < 5 * r then if 3 * r + 2 * j ≤ y then 5 else 3
    else if j = 0 then 6 else 5)

/-- The extra center at index `j`, when present, lies in `[lo, hi]`. -/
private def extra (r y j lo hi : ℤ) : Prop :=
  if y = 2 * j then lo ≤ 5 * j ∧ 5 * j ≤ hi
  else if y = 2 * r + j ∧ j + 1 < r then lo ≤ 5 * j ∧ 5 * j ≤ hi
  else if y = 3 * r + 2 * j then lo ≤ 5 * j - 3 ∧ 5 * j - 3 ≤ hi
  else False

private def cyclicLevel (r y j : ℤ) : ℤ :=
  if j = r then level r y 0 + (5 * r + 1) else level r y j

private def cyclicExtra (r y j lo hi : ℤ) : Prop :=
  if j = r then extra r y 0 (lo - (5 * r + 1)) (hi - (5 * r + 1))
  else extra r y j lo hi

-- In the interior of a gap, the neighboring rows can contribute the left level plus two
-- and the right level minus two. Extra centers fill the gaps at the moving front.
set_option maxHeartbeats 0 in
private theorem cover_gap (r y j z : ℤ) (hr : 1 ≤ r)
    (hy0 : 0 ≤ y) (hy : y ≤ 5 * r) (hj0 : 0 ≤ j) (hj : j < r)
    (hleft : cyclicLevel r y j ≤ z) (hright : z < cyclicLevel r y (j + 1)) :
    z ≤ cyclicLevel r y j + 1 ∨ cyclicLevel r y (j + 1) - 1 ≤ z ∨
    z = cyclicLevel r (y - 1) j + 2 ∨ z = cyclicLevel r (y + 1) (j + 1) - 2 ∨
    extra r y j (z - 1) (z + 1) ∨ extra r (y - 1) j (z - 2) (z - 2) ∨
    cyclicExtra r (y + 1) (j + 1) (z + 2) (z + 2) ∨
    (y = 5 * r ∧ z = -4) := by
  grind (splits := 50) [cyclicLevel, cyclicExtra, level, extra]

private abbrev side (r : ℕ) : ℕ := 5 * r + 1

private def point (r : ℕ) (z y : ℤ) : ZMod (side r) × ZMod (side r) :=
  ((z : ZMod (side r)) - 2 * (y : ZMod (side r)), (y : ZMod (side r)))

private theorem cast_period (r : ℕ) :
    ((5 * (r : ℤ) + 1 : ℤ) : ZMod (side r)) = 0 := by
  have he : 5 * (r : ℤ) + 1 = ((side r : ℕ) : ℤ) := by simp [side]
  rw [he, Int.cast_natCast, ZMod.natCast_self]

private theorem point_period_level (r : ℕ) (z y : ℤ) :
    point r (z + (5 * (r : ℤ) + 1)) y = point r z y := by
  unfold point
  rw [Int.cast_add, cast_period, add_zero]

private theorem point_period_row (r : ℕ) (z y : ℤ) :
    point r z (y + (5 * (r : ℤ) + 1)) = point r z y := by
  unfold point
  rw [Int.cast_add, cast_period, add_zero]

private def base (r : ℕ) : Finset (ZMod (side r) × ZMod (side r)) :=
  (univ : Finset (Fin (side r) × Fin r)).image fun (y, j) =>
    point r (level r (y.val : ℤ) (j.val : ℤ)) (y.val : ℤ)

private def placements (r n : ℕ) (z y : ℤ → ℤ) : Finset (ZMod (side r) × ZMod (side r)) :=
  (univ : Finset (Fin n)).image fun j => point r (z (j.val : ℤ)) (y (j.val : ℤ))

private def firstExtras (r : ℕ) := placements r r (fun j => 5 * j) (fun j => 2 * j)

private def middleExtras (r : ℕ) :=
  placements r (r - 1) (fun j => 5 * j) (fun j => 2 * r + j)

private def lastExtras (r : ℕ) :=
  placements r r (fun j => 5 * j - 3) (fun j => 3 * r + 2 * j)

private def centers (r : ℕ) :=
  base r ∪ (firstExtras r ∪ (middleExtras r ∪ lastExtras r))

private theorem mem_placements (r n : ℕ) (z y : ℤ → ℤ) (j : ℤ)
    (hj0 : 0 ≤ j) (hj : j < (n : ℤ)) : point r (z j) (y j) ∈ placements r n z y := by
  let k : Fin n := ⟨j.toNat, by omega⟩
  have hk : (k.val : ℤ) = j := by dsimp [k]; omega
  exact mem_image.mpr ⟨k, mem_univ _, by rw [hk]⟩

private theorem base_mem (r : ℕ) (y j : ℤ) (hy0 : 0 ≤ y) (hy : y ≤ 5 * (r : ℤ))
    (hj0 : 0 ≤ j) (hj : j < (r : ℤ)) : point r (level r y j) y ∈ centers r := by
  let a : Fin (side r) := ⟨y.toNat, by dsimp [side]; omega⟩
  let b : Fin r := ⟨j.toNat, by omega⟩
  have ha : (a.val : ℤ) = y := by dsimp [a]; omega
  have hb : (b.val : ℤ) = j := by dsimp [b]; omega
  apply mem_union.mpr
  left
  exact mem_image.mpr ⟨(a, b), mem_univ _, by dsimp only; rw [ha, hb]⟩

private theorem first_extra_mem (r : ℕ) (j : ℤ) (hj0 : 0 ≤ j) (hj : j < (r : ℤ)) :
    point r (5 * j) (2 * j) ∈ centers r :=
  mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
    (mem_placements r r (fun k => 5 * k) (fun k => 2 * k) j hj0 hj))))

private theorem extra_mem (r : ℕ) (y j lo hi : ℤ) (hj0 : 0 ≤ j) (hj : j < (r : ℤ))
    (h : extra r y j lo hi) : ∃ q, lo ≤ q ∧ q ≤ hi ∧ point r q y ∈ centers r := by
  unfold extra at h
  split_ifs at h with hfirst hmiddle hlast
  · subst y
    exact ⟨5 * j, h.1, h.2, first_extra_mem r j hj0 hj⟩
  · obtain ⟨rfl, hj'⟩ := hmiddle
    have hm := mem_placements r (r - 1) (fun k => 5 * k) (fun k => 2 * r + k) j hj0
      (by omega)
    exact ⟨5 * j, h.1, h.2, mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inl hm)))))⟩
  · subst y
    have hl := mem_placements r r (fun k => 5 * k - 3) (fun k => 3 * r + 2 * k) j hj0 hj
    exact ⟨5 * j - 3, h.1, h.2, mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inr hl)))))⟩

private theorem cyclic_extra_mem (r : ℕ) (hr : 1 ≤ r) (y j q : ℤ)
    (hj0 : 0 ≤ j) (hj : j ≤ (r : ℤ)) (h : cyclicExtra r y j q q) :
    point r q y ∈ centers r := by
  unfold cyclicExtra at h
  split_ifs at h
  · obtain ⟨z, hlo, hhi, hz⟩ := extra_mem r y 0 _ _ (by omega) (by omega) h
    have he : q = z + (5 * (r : ℤ) + 1) := by omega
    rw [he, point_period_level]
    exact hz
  · obtain ⟨z, hlo, hhi, hz⟩ := extra_mem r y j q q hj0 (by omega) h
    rwa [show q = z by omega]

private theorem initial_mem (r : ℕ) (j : ℤ) (hj0 : 0 ≤ j) (hj : j < (r : ℤ)) :
    point r (5 * j) 0 ∈ centers r := by
  by_cases he : j = 0
  · have h := first_extra_mem r j hj0 hj
    simpa [he] using h
  · have h := base_mem r 0 j (by omega) (by omega) hj0 hj
    simpa (disch := omega) only [level, if_pos, if_neg, sub_zero] using h

-- The row at time `-1` is the final row, with its centers indexed from the next level.
-- At time `5r+1` the final levels are all available in the initial row.
private theorem level_mem (r : ℕ) (hr : 1 ≤ r) (y j : ℤ)
    (hy0 : -1 ≤ y) (hy : y ≤ 5 * (r : ℤ) + 1) (hj0 : 0 ≤ j) (hj : j < (r : ℤ)) :
    point r (level r y j) y ∈ centers r := by
  by_cases hprev : y = -1
  · subst y
    have he : level r (-1) j = 5 * j := by simp [level]
    rw [he, ← point_period_row]
    by_cases hjLast : j + 1 = (r : ℤ)
    · have h := base_mem r (5 * (r : ℤ)) 0 (by omega) (by omega) (by omega) (by omega)
      have hl : level r (5 * (r : ℤ)) 0 = -6 := by
        simp (disch := omega) only [level, if_pos, if_neg, if_true, mul_zero, zero_sub]
      rw [hl] at h
      rw [show 5 * j = -6 + (5 * (r : ℤ) + 1) by omega, point_period_level]
      convert h using 2
      omega
    · have h := base_mem r (5 * (r : ℤ)) (j + 1) (by omega) (by omega) (by omega) (by omega)
      have hl : level r (5 * (r : ℤ)) (j + 1) = 5 * j := by
        simp (disch := omega) only [level, if_pos, if_neg]
        omega
      rw [hl] at h
      convert h using 2
      omega
  · by_cases hnext : y = 5 * (r : ℤ) + 1
    · subst y
      rw [← zero_add (5 * (r : ℤ) + 1), point_period_row, zero_add]
      by_cases hjFirst : j = 0
      · have hl : level r (5 * (r : ℤ) + 1) j = -6 := by
          simp (disch := omega) only [level, if_pos, if_neg]
          omega
        rw [hl, ← point_period_level]
        have h := initial_mem r ((r : ℤ) - 1) (by omega) (by omega)
        convert h using 2
        omega
      · have hl : level r (5 * (r : ℤ) + 1) j = 5 * (j - 1) := by
          simp (disch := omega) only [level, if_pos, if_neg]
          omega
        rw [hl]
        exact initial_mem r (j - 1) (by omega) (by omega)
    · exact base_mem r y j (by omega) (by omega) hj0 hj

private theorem cyclic_level_mem (r : ℕ) (hr : 1 ≤ r) (y j : ℤ)
    (hy0 : -1 ≤ y) (hy : y ≤ 5 * (r : ℤ) + 1) (hj0 : 0 ≤ j) (hj : j ≤ (r : ℤ)) :
    point r (cyclicLevel r y j) y ∈ centers r := by
  unfold cyclicLevel
  split_ifs
  · rw [point_period_level]
    exact level_mem r hr y 0 hy0 hy (by omega) (by omega)
  · exact level_mem r hr y j hy0 hy hj0 (by omega)

private theorem same_row (r : ℕ) (z y q : ℤ) (hlo : z - 1 ≤ q) (hhi : q ≤ z + 1) :
    point r q y = point r z y ∨ Adj (point r q y) (point r z y) := by
  have h : q = z ∨ q = z + 1 ∨ q = z - 1 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (Or.inr ⟨rfl, Or.inl ?_⟩)
    simp only [point, Int.cast_add, Int.cast_one]
    ring
  · refine Or.inr (Or.inr ⟨rfl, Or.inr ?_⟩)
    simp only [point, Int.cast_sub, Int.cast_one]
    ring

private theorem previous_row (r : ℕ) (z y : ℤ) :
    Adj (point r (z - 2) (y - 1)) (point r z y) := by
  refine Or.inl ⟨?_, Or.inr ?_⟩
  · simp only [point, Int.cast_sub, Int.cast_ofNat, Int.cast_one]
    ring
  · simp only [point, Int.cast_sub, Int.cast_one]

private theorem next_row (r : ℕ) (z y : ℤ) :
    Adj (point r (z + 2) (y + 1)) (point r z y) := by
  refine Or.inl ⟨?_, Or.inl ?_⟩
  · simp only [point, Int.cast_add, Int.cast_ofNat, Int.cast_one]
    ring
  · simp only [point, Int.cast_add, Int.cast_one]

private theorem locate_gap (p : ℕ → ℤ) (r : ℕ) (z : ℤ) (h0 : p 0 ≤ z) (hr : z < p r) :
    ∃ j : ℕ, j < r ∧ p j ≤ z ∧ z < p (j + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : z < p r
    · obtain ⟨j, hj, ha, hb⟩ := ih h
      exact ⟨j, by omega, ha, hb⟩
    · exact ⟨r, Nat.lt_succ_self _, by omega, hr⟩

private theorem dominates (r : ℕ) (hr : 1 ≤ r) (v : ZMod (side r) × ZMod (side r)) :
    ∃ d ∈ centers r, d = v ∨ Adj d v := by
  let : NeZero (side r) := ⟨by dsimp [side]; omega⟩
  obtain ⟨x, y⟩ := v
  let t : ℤ := y.val
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have ht : t ≤ 5 * (r : ℤ) := by
    have := ZMod.val_lt y
    dsimp [t, side] at *
    omega
  have htcast : (t : ZMod (side r)) = y := by simp [t]
  let a := level (r : ℤ) t 0
  let w : ZMod (side r) := x + 2 * y - (a : ZMod (side r))
  let z : ℤ := a + (w.val : ℤ)
  have heq : point r z t = (x, y) := by
    apply Prod.ext
    · simp only [point, z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, htcast]
      dsimp [w]
      ring
    · exact htcast
  rw [← heq]
  have hzero : cyclicLevel (r : ℤ) t 0 = a := if_neg (by omega)
  have hlast : cyclicLevel (r : ℤ) t (r : ℤ) = a + (5 * (r : ℤ) + 1) := if_pos rfl
  obtain ⟨j, hj, hjl, hjr⟩ :=
    locate_gap (fun j : ℕ => cyclicLevel (r : ℤ) t (j : ℤ)) r z
      (by change cyclicLevel (r : ℤ) t 0 ≤ z; rw [hzero]; dsimp [z]; omega)
      (by rw [hlast]
          have := ZMod.val_lt w
          dsimp [z, side] at *
          omega)
  change cyclicLevel (r : ℤ) t (j : ℤ) ≤ z at hjl
  change z < cyclicLevel (r : ℤ) t ((j + 1 : ℕ) : ℤ) at hjr
  push_cast at hjr
  rcases cover_gap (r : ℤ) t (j : ℤ) z (by omega) ht0 ht (by omega) (by omega) hjl hjr with
    hlo | hhi | hprev | hnext | hextra | hprevExtra | hnextExtra | ⟨hfinal, hz⟩
  · refine ⟨_, cyclic_level_mem r hr t (j : ℤ) (by omega) (by omega) (by omega) (by omega), ?_⟩
    exact same_row r z t _ (by omega) (by omega)
  · refine ⟨_, cyclic_level_mem r hr t ((j : ℤ) + 1) (by omega) (by omega)
      (by omega) (by omega), ?_⟩
    exact same_row r z t _ (by omega) (by omega)
  · refine ⟨point r (z - 2) (t - 1), ?_, Or.inr (previous_row r z t)⟩
    rw [show z - 2 = cyclicLevel (r : ℤ) (t - 1) (j : ℤ) by omega]
    exact cyclic_level_mem r hr _ _ (by omega) (by omega) (by omega) (by omega)
  · refine ⟨point r (z + 2) (t + 1), ?_, Or.inr (next_row r z t)⟩
    rw [show z + 2 = cyclicLevel (r : ℤ) (t + 1) ((j : ℤ) + 1) by omega]
    exact cyclic_level_mem r hr _ _ (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨q, hq0, hq, hmem⟩ := extra_mem r t (j : ℤ) _ _ (by omega) (by omega) hextra
    exact ⟨_, hmem, same_row r z t q hq0 hq⟩
  · obtain ⟨q, hq0, hq, hmem⟩ :=
      extra_mem r (t - 1) (j : ℤ) _ _ (by omega) (by omega) hprevExtra
    have he : q = z - 2 := by omega
    rw [he] at hmem
    exact ⟨_, hmem, Or.inr (previous_row r z t)⟩
  · exact ⟨_, cyclic_extra_mem r hr (t + 1) ((j : ℤ) + 1) (z + 2) (by omega) (by omega)
      hnextExtra, Or.inr (next_row r z t)⟩
  · refine ⟨point r (z + 2) (t + 1), ?_, Or.inr (next_row r z t)⟩
    have hfirst : level (r : ℤ) 0 0 = -2 := by
      simp (disch := omega) only [level, mul_zero, if_pos, if_neg, zero_sub]
    have hm := base_mem r 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [hfirst] at hm
    have hp := point_period_row r (-2) 0
    rw [← hp] at hm
    convert hm using 2 <;> omega

private theorem placements_card (r n : ℕ) (z y : ℤ → ℤ) : (placements r n z y).card ≤ n := by
  unfold placements
  exact card_image_le.trans (by simp)

private theorem centers_card (r : ℕ) (hr : 1 ≤ r) :
    (centers r).card ≤ 5 * r ^ 2 + 4 * r - 1 := by
  have hb : (base r).card ≤ side r * r := by
    unfold base
    exact card_image_le.trans (by simp [Fintype.card_prod])
  have ha : (firstExtras r).card ≤ r := placements_card ..
  have hm : (middleExtras r).card ≤ r - 1 := placements_card ..
  have hz : (lastExtras r).card ≤ r := placements_card ..
  have h₁ := card_union_le (base r) (firstExtras r ∪ (middleExtras r ∪ lastExtras r))
  have h₂ := card_union_le (firstExtras r) (middleExtras r ∪ lastExtras r)
  have h₃ := card_union_le (middleExtras r) (lastExtras r)
  have hformula : side r * r = 5 * r ^ 2 + r := by dsimp [side]; ring
  unfold centers
  omega

private theorem upper_bound (r : ℕ) (hr : 1 ≤ r) :
    a (5 * r + 1) ≤ 5 * r ^ 2 + 4 * r - 1 := by
  have h : a (5 * r + 1) ≤ (centers r).card := by
    unfold a
    exact csInf_le' ⟨centers r, rfl, dominates r hr⟩
  exact h.trans (centers_card r hr)

end A094087Upper

theorem OMA.solution : OMA.R_oeis_a094087_R1.H2 := by
  exact A094087Upper.upper_bound
