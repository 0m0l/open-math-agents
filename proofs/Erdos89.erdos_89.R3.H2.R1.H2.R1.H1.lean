import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1_H2_R1
import Mathlib

open scoped EuclideanGeometry

namespace CollinearDist

lemma dist_sq (p q : ℝ²) : dist q p ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma key (a b c : ℝ) (p q : ℝ²) (hp : a * p 0 + b * p 1 = c) (hq : a * q 0 + b * q 1 = c) :
    (a ^ 2 + b ^ 2) * dist q p ^ 2 = ((-b * q 0 + a * q 1) - (-b * p 0 + a * p 1)) ^ 2 := by
  rw [dist_sq]
  have h : a * (q 0 - p 0) + b * (q 1 - p 1) = 0 := by linear_combination hq - hp
  have e : (a ^ 2 + b ^ 2) * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
      = (a * (q 0 - p 0) + b * (q 1 - p 1)) ^ 2
        + ((-b * q 0 + a * q 1) - (-b * p 0 + a * p 1)) ^ 2 := by ring
  rw [e, h]
  ring

end CollinearDist

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R1.H1
  intro P a b c hab
  suffices hmain : ∀ Q : Finset ℝ², (∀ q, q ∈ Q ↔ q ∈ P ∧ a * q 0 + b * q 1 = c) →
      Q.card ≤ distinctDistances P + 1 from
    hmain _ (fun q => Finset.mem_filter)
  intro Q memQ
  classical
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a]
  rcases Nat.lt_or_ge Q.card 2 with hs | hs
  · omega
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0Q, hmin⟩ := Q.exists_min_image (fun p : ℝ² => -b * p 0 + a * p 1) hne
  have hp0 : a * p0 0 + b * p0 1 = c := ((memQ p0).mp hp0Q).2
  have hinj : Set.InjOn (fun q => dist q p0) (Q.erase p0 : Set ℝ²) := by
    intro q hq q' hq' hd
    have hq1 : q ∈ Q := Finset.mem_of_mem_erase (Finset.mem_coe.mp hq)
    have hq1' : q' ∈ Q := Finset.mem_of_mem_erase (Finset.mem_coe.mp hq')
    have hqL : a * q 0 + b * q 1 = c := ((memQ q).mp hq1).2
    have hq'L : a * q' 0 + b * q' 1 = c := ((memQ q').mp hq1').2
    have k1 := CollinearDist.key a b c p0 q hp0 hqL
    have k2 := CollinearDist.key a b c p0 q' hp0 hq'L
    have hd' : dist q p0 = dist q' p0 := hd
    have m1 : -b * p0 0 + a * p0 1 ≤ -b * q 0 + a * q 1 := hmin q hq1
    have m2 : -b * p0 0 + a * p0 1 ≤ -b * q' 0 + a * q' 1 := hmin q' hq1'
    have hsq : ((-b * q 0 + a * q 1) - (-b * p0 0 + a * p0 1)) ^ 2
        = ((-b * q' 0 + a * q' 1) - (-b * p0 0 + a * p0 1)) ^ 2 := by
      rw [← k1, ← k2, hd']
    have htt' : (-b * q 0 + a * q 1) - (-b * p0 0 + a * p0 1)
        = (-b * q' 0 + a * q' 1) - (-b * p0 0 + a * p0 1) := by
      first
        | exact (sq_eq_sq₀ (by linarith) (by linarith)).mp hsq
        | exact (pow_left_inj₀ (by linarith) (by linarith) (by norm_num)).mp hsq
        | nlinarith [hsq, m1, m2]
    have e1 : a * (q 0 - q' 0) + b * (q 1 - q' 1) = 0 := by linear_combination hqL - hq'L
    have e2 : -b * (q 0 - q' 0) + a * (q 1 - q' 1) = 0 := by linear_combination htt'
    have z0 : (a ^ 2 + b ^ 2) * (q 0 - q' 0) = 0 := by linear_combination a * e1 - b * e2
    have z1 : (a ^ 2 + b ^ 2) * (q 1 - q' 1) = 0 := by linear_combination b * e1 + a * e2
    have d0 : q 0 = q' 0 := by
      have := (mul_eq_zero.mp z0).resolve_left hpos.ne'
      linarith
    have d1 : q 1 = q' 1 := by
      have := (mul_eq_zero.mp z1).resolve_left hpos.ne'
      linarith
    ext i
    fin_cases i
    · first | exact d0 | simpa using d0
    · first | exact d1 | simpa using d1
  have hsub : (Q.erase p0).image (fun q => dist q p0) ⊆ distanceSet P := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    have hq' := Finset.mem_erase.mp hq
    unfold distanceSet
    exact Finset.mem_image.mpr ⟨(q, p0), Finset.mem_offDiag.mpr
      ⟨((memQ q).mp hq'.2).1, ((memQ p0).mp hp0Q).1, hq'.1⟩, rfl⟩
  have hcard : (Q.erase p0).card ≤ distinctDistances P := by
    rw [← Finset.card_image_of_injOn hinj]
    unfold distinctDistances
    exact Finset.card_le_card hsub
  have herase := Finset.card_erase_of_mem hp0Q
  omega
