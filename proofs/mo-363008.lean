import OMAStatements.S_mo_363008
import Mathlib
-- Credit: @LordMike

namespace MO363

theorem c_fact (u v a : ℝ) : (u ^ 2 - v ^ 2) ^ 2 - 8 * a ^ 2 * (u ^ 2 + v ^ 2) + 16 * a ^ 4 =
    (u + v - 2 * a) * (u + v + 2 * a) * ((u - v) ^ 2 - 4 * a ^ 2) := by ring

theorem c_disc (α β γ t0 : ℝ) (hα : α ≠ 0) (h0 : α * t0 ^ 2 + β * t0 + γ = 0)
    (hu : ∀ t, α * t ^ 2 + β * t + γ = 0 → t = t0) : β ^ 2 = 4 * α * γ := by
  have h1 : -β / α - t0 = t0 := by
    apply hu
    field_simp
    linear_combination α * h0
  have h2 : β = -2 * α * t0 := by
    field_simp at h1
    linarith
  subst h2
  linear_combination (-4 * α) * h0

theorem c_iff (px py dx dy wx wy a t : ℝ) (ha : 0 < a) (hD : dx ^ 2 + dy ^ 2 < 4 * a ^ 2) :
    Real.sqrt ((px + t * wx) ^ 2 + (py + t * wy) ^ 2) +
      Real.sqrt ((px + t * wx - dx) ^ 2 + (py + t * wy - dy) ^ 2) = 2 * a ↔
    ((2 * (dx * wx + dy * wy)) ^ 2 - 16 * a ^ 2 * (wx ^ 2 + wy ^ 2)) * t ^ 2 +
      (2 * (2 * (dx * wx + dy * wy)) * (2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) -
        8 * a ^ 2 * (2 * ((2 * px - dx) * wx + (2 * py - dy) * wy))) * t +
      ((2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) ^ 2 -
        8 * a ^ 2 * (px ^ 2 + py ^ 2 + (px - dx) ^ 2 + (py - dy) ^ 2) + 16 * a ^ 4) = 0 := by
  set x := px + t * wx with hx
  set y := py + t * wy with hy
  have hP1 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hP2 : 0 ≤ (x - dx) ^ 2 + (y - dy) ^ 2 := by positivity
  set u := Real.sqrt (x ^ 2 + y ^ 2) with hu
  set v := Real.sqrt ((x - dx) ^ 2 + (y - dy) ^ 2) with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hP1
  have hv2 : v ^ 2 = (x - dx) ^ 2 + (y - dy) ^ 2 := Real.sq_sqrt hP2
  have hcs : (x * (x - dx) + y * (y - dy)) ^ 2 ≤ (u * v) ^ 2 := by
    rw [mul_pow, hu2, hv2]
    linarith [sq_nonneg (x * (y - dy) - y * (x - dx))]
  have huv0 : 0 ≤ u * v := mul_nonneg hu0 hv0
  have hcs2 : x * (x - dx) + y * (y - dy) ≤ u * v :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hcs huv0)
  have htri : (u - v) ^ 2 < 4 * a ^ 2 := by
    rw [show (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * (u * v) by ring, hu2, hv2]
    linarith
  have hE : ((2 * (dx * wx + dy * wy)) ^ 2 - 16 * a ^ 2 * (wx ^ 2 + wy ^ 2)) * t ^ 2 +
      (2 * (2 * (dx * wx + dy * wy)) * (2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) -
        8 * a ^ 2 * (2 * ((2 * px - dx) * wx + (2 * py - dy) * wy))) * t +
      ((2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) ^ 2 -
        8 * a ^ 2 * (px ^ 2 + py ^ 2 + (px - dx) ^ 2 + (py - dy) ^ 2) + 16 * a ^ 4) =
      (u + v - 2 * a) * (u + v + 2 * a) * ((u - v) ^ 2 - 4 * a ^ 2) := by
    rw [← c_fact, hu2, hv2, hx, hy]
    ring
  rw [hE]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have h3 : (u - v) ^ 2 - 4 * a ^ 2 ≠ 0 := by linarith
    have h4 : u + v + 2 * a ≠ 0 := by linarith
    rcases mul_eq_zero.1 h with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exact absurd h6 h4
    · exact absurd h5 h3

theorem c_id (px py dx dy wx wy a : ℝ) :
    (2 * (2 * (dx * wx + dy * wy)) * (2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) -
        8 * a ^ 2 * (2 * ((2 * px - dx) * wx + (2 * py - dy) * wy))) ^ 2 -
      4 * ((2 * (dx * wx + dy * wy)) ^ 2 - 16 * a ^ 2 * (wx ^ 2 + wy ^ 2)) *
      ((2 * (px * dx + py * dy) - (dx ^ 2 + dy ^ 2)) ^ 2 -
        8 * a ^ 2 * (px ^ 2 + py ^ 2 + (px - dx) ^ 2 + (py - dy) ^ 2) + 16 * a ^ 4) =
    64 * a ^ 2 * (dx ^ 2 + dy ^ 2 - 4 * a ^ 2) *
      (4 * (py * wx - px * wy) ^ 2 + 4 * (py * wx - px * wy) * (wy * dx - wx * dy) +
        (wx ^ 2 + wy ^ 2) * (dx ^ 2 + dy ^ 2 - 4 * a ^ 2)) := by ring

theorem core (f1x f1y f2x f2y a cx cy wx wy ax ay : ℝ) (ha : 0 < a)
    (hF : (f1x - f2x) ^ 2 + (f1y - f2y) ^ 2 < 4 * a ^ 2)
    (hw : wx ≠ 0 ∨ wy ≠ 0)
    (huniq : ∃! t : ℝ, Real.sqrt ((cx + t * wx - f1x) ^ 2 + (cy + t * wy - f1y) ^ 2) +
      Real.sqrt ((cx + t * wx - f2x) ^ 2 + (cy + t * wy - f2y) ^ 2) = 2 * a)
    (hA : ax ≠ f1x ∨ ay ≠ f1y)
    (h1 : (cx - ax) ^ 2 + (cy - ay) ^ 2 = (cx - f1x) ^ 2 + (cy - f1y) ^ 2)
    (h2 : (cx + wx - ax) ^ 2 + (cy + wy - ay) ^ 2 = (cx + wx - f1x) ^ 2 + (cy + wy - f1y) ^ 2) :
    (ax - f2x) ^ 2 + (ay - f2y) ^ 2 = 4 * a ^ 2 := by
  have hD : (f2x - f1x) ^ 2 + (f2y - f1y) ^ 2 < 4 * a ^ 2 := by
    rw [show (f2x - f1x) ^ 2 + (f2y - f1y) ^ 2 = (f1x - f2x) ^ 2 + (f1y - f2y) ^ 2 by ring]
    exact hF
  have hN : 0 < wx ^ 2 + wy ^ 2 := by
    rcases hw with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
  have key : ∀ t : ℝ, (Real.sqrt ((cx + t * wx - f1x) ^ 2 + (cy + t * wy - f1y) ^ 2) +
      Real.sqrt ((cx + t * wx - f2x) ^ 2 + (cy + t * wy - f2y) ^ 2) = 2 * a) ↔
      ((2 * ((f2x - f1x) * wx + (f2y - f1y) * wy)) ^ 2 - 16 * a ^ 2 * (wx ^ 2 + wy ^ 2)) * t ^ 2 +
      (2 * (2 * ((f2x - f1x) * wx + (f2y - f1y) * wy)) * (2 * ((cx - f1x) * (f2x - f1x) +
        (cy - f1y) * (f2y - f1y)) - ((f2x - f1x) ^ 2 + (f2y - f1y) ^ 2)) -
        8 * a ^ 2 * (2 * ((2 * (cx - f1x) - (f2x - f1x)) * wx +
          (2 * (cy - f1y) - (f2y - f1y)) * wy))) * t +
      ((2 * ((cx - f1x) * (f2x - f1x) + (cy - f1y) * (f2y - f1y)) -
        ((f2x - f1x) ^ 2 + (f2y - f1y) ^ 2)) ^ 2 -
        8 * a ^ 2 * ((cx - f1x) ^ 2 + (cy - f1y) ^ 2 + ((cx - f1x) - (f2x - f1x)) ^ 2 +
          ((cy - f1y) - (f2y - f1y)) ^ 2) + 16 * a ^ 4) = 0 := by
    intro t
    rw [show cx + t * wx - f1x = (cx - f1x) + t * wx by ring,
      show cy + t * wy - f1y = (cy - f1y) + t * wy by ring,
      show cx + t * wx - f2x = (cx - f1x) + t * wx - (f2x - f1x) by ring,
      show cy + t * wy - f2y = (cy - f1y) + t * wy - (f2y - f1y) by ring]
    exact c_iff (cx - f1x) (cy - f1y) (f2x - f1x) (f2y - f1y) wx wy a t ha hD
  obtain ⟨t0, ht0, hu⟩ := huniq
  have hα : (2 * ((f2x - f1x) * wx + (f2y - f1y) * wy)) ^ 2 - 16 * a ^ 2 * (wx ^ 2 + wy ^ 2) < 0 := by
    linarith [sq_nonneg ((f2x - f1x) * wy - (f2y - f1y) * wx), mul_lt_mul_of_pos_right hD hN]
  have hdisc := c_disc _ _ _ t0 hα.ne ((key t0).1 ht0) (fun t ht => hu t ((key t).2 ht))
  have hG := c_id (cx - f1x) (cy - f1y) (f2x - f1x) (f2y - f1y) wx wy a
  rw [hdisc, sub_self] at hG
  have hc : 64 * a ^ 2 * ((f2x - f1x) ^ 2 + (f2y - f1y) ^ 2 - 4 * a ^ 2) ≠ 0 := by
    have : 0 < a ^ 2 := by positivity
    exact mul_ne_zero (by positivity) (by linarith)
  have hG0 := (mul_eq_zero.1 hG.symm).resolve_left hc
  -- reflection
  have horth : (ax - f1x) * wx + (ay - f1y) * wy = 0 := by linear_combination (h1 - h2) / 2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (wx ^ 2 + wy ^ 2) = (ay - f1y) * wx - (ax - f1x) * wy :=
    ⟨((ay - f1y) * wx - (ax - f1x) * wy) / (wx ^ 2 + wy ^ 2), by field_simp⟩
  have hsx : ax - f1x = -s * wy := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination wx * horth + wy * hs
  have hsy : ay - f1y = s * wx := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination wy * horth - wx * hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hsx hsy
    rcases hA with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  have hsN : s * (wx ^ 2 + wy ^ 2) = 2 * ((cy - f1y) * wx - (cx - f1x) * wy) := by
    have : s * (s * (wx ^ 2 + wy ^ 2) - 2 * ((cy - f1y) * wx - (cx - f1x) * wy)) = 0 := by
      have e1 : ax = f1x + -s * wy := by linarith
      have e2 : ay = f1y + s * wx := by linarith
      rw [e1, e2] at h1
      linear_combination h1
    linarith [(mul_eq_zero.1 this).resolve_left hs0]
  have hfin : (wx ^ 2 + wy ^ 2) * ((ax - f2x) ^ 2 + (ay - f2y) ^ 2 - 4 * a ^ 2) = 0 := by
    have e1 : ax - f2x = -s * wy - (f2x - f1x) := by linarith
    have e2 : ay - f2y = s * wx - (f2y - f1y) := by linarith
    rw [e1, e2]
    linear_combination (s * (wx ^ 2 + wy ^ 2) + 2 * ((cy - f1y) * wx - (cx - f1x) * wy) +
      2 * (wy * (f2x - f1x) - wx * (f2y - f1y))) * hsN + hG0
  have := (mul_eq_zero.1 hfin).resolve_left hN.ne'
  linarith



theorem t_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem t_ext {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  by_contra hc
  push Not at hc
  apply h
  ext i
  fin_cases i
  · exact hc.1
  · exact hc.2

theorem t_lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t : EuclideanSpace ℝ (Fin 2)) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply]
  simp
  ring

theorem t_dl (P Q F : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist (AffineMap.lineMap P Q t) F = Real.sqrt ((P 0 + t * (Q 0 - P 0) - F 0) ^ 2 +
      (P 1 + t * (Q 1 - P 1) - F 1) ^ 2) := by
  rw [t_dist, t_lm, t_lm]

theorem t_sq {p q r s : EuclideanSpace ℝ (Fin 2)} (h : dist p q = dist r s) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (r 0 - s 0) ^ 2 + (r 1 - s 1) ^ 2 := by
  rw [t_dist, t_dist] at h
  exact (Real.sqrt_inj (by positivity) (by positivity)).1 h

theorem t_one (F G P Q Z : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (hFG : dist F G < 2 * a) (hPQ : P ≠ Q)
    (hu : ∃! p, p ∈ line[ℝ, P, Q] ∧ dist p F + dist p G = 2 * a)
    (hZ : Z ≠ F) (h1 : dist P Z = dist P F) (h2 : dist Q Z = dist Q F) : dist Z G = 2 * a := by
  have ha : 0 < a := by linarith [dist_nonneg (x := F) (y := G)]
  have hF : (F 0 - G 0) ^ 2 + (F 1 - G 1) ^ 2 < 4 * a ^ 2 := by
    rw [t_dist, Real.sqrt_lt' (by linarith)] at hFG
    linarith
  have hw : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
    rcases t_ext hPQ with h | h
    · exact Or.inl (sub_ne_zero.2 (Ne.symm h))
    · exact Or.inr (sub_ne_zero.2 (Ne.symm h))
  have huniq : ∃! t : ℝ, Real.sqrt ((P 0 + t * (Q 0 - P 0) - F 0) ^ 2 +
      (P 1 + t * (Q 1 - P 1) - F 1) ^ 2) +
      Real.sqrt ((P 0 + t * (Q 0 - P 0) - G 0) ^ 2 + (P 1 + t * (Q 1 - P 1) - G 1) ^ 2) = 2 * a := by
    obtain ⟨p, ⟨hp, hpd⟩, huq⟩ := hu
    obtain ⟨t0, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp
    refine ⟨t0, ?_, ?_⟩
    · simp only [← t_dl]
      exact hpd
    · intro t ht
      simp only [← t_dl] at ht
      have := huq _ ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ht⟩
      exact AffineMap.lineMap_injective ℝ hPQ this
  have hA := t_ext hZ
  have e1 := t_sq h1
  have e2 := t_sq h2
  have key := core (F 0) (F 1) (G 0) (G 1) a (P 0) (P 1) (Q 0 - P 0) (Q 1 - P 1) (Z 0) (Z 1) ha hF hw
    huniq hA e1 (by rw [show P 0 + (Q 0 - P 0) = Q 0 by ring, show P 1 + (Q 1 - P 1) = Q 1 by ring]; exact e2)
  rw [t_dist, key, show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by linarith)]

theorem top : ∀ (O₁ O₂ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (C A B : ZMod 6 → EuclideanSpace ℝ (Fin 2)),
    dist O₁ O₂ < 2 * a → (∀ i, C i ≠ C (i + 1)) →
    (∀ i, ∃! p, p ∈ line[ℝ, C i, C (i + 1)] ∧ dist p O₁ + dist p O₂ = 2 * a) →
    (∀ i, A i ≠ O₁ ∧ dist (C i) (A i) = dist (C i) O₁ ∧ dist (C (i + 1)) (A i) = dist (C (i + 1)) O₁) →
    (∀ i, B i ≠ O₂ ∧ dist (C i) (B i) = dist (C i) O₂ ∧ dist (C (i + 1)) (B i) = dist (C (i + 1)) O₂) →
    ∃ X Y R, ∀ i, dist (A i) X = R ∧ dist (B i) Y = R := by
  intro O₁ O₂ a C A B hO hC hu hA hB
  refine ⟨O₂, O₁, 2 * a, fun i => ⟨?_, ?_⟩⟩
  · exact t_one O₁ O₂ (C i) (C (i + 1)) (A i) a hO (hC i) (hu i) (hA i).1 (hA i).2.1 (hA i).2.2
  · refine t_one O₂ O₁ (C i) (C (i + 1)) (B i) a (by rwa [dist_comm]) (hC i) ?_ (hB i).1 (hB i).2.1
      (hB i).2.2
    simpa only [add_comm (dist _ O₁)] using hu i

end MO363

theorem OMA.solution : type_of% @OMA.S_mo_363008.main := MO363.top
