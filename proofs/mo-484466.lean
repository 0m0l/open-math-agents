import OMAStatements.S_mo_484466
import Mathlib

-- Problem: mo-484466
-- Upstream: https://mathoverflow.net/questions/484466
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_484466
open OMA.S_mo_484466

lemma sums (m : ℕ) (f : ℕ → ℤ) : finSum m f = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Finset.sum_range_succ]

variable {n : ℕ}

noncomputable def cut (n : ℕ) (p : PowerSeries ℤ) : CohVec n :=
  fun i => PowerSeries.coeff i.val p

lemma liftVec (u : CohVec n) : ∃ p, u = cut n p := by
  refine ⟨PowerSeries.mk (fun j => if h : j < n+1 then u ⟨j,h⟩ else 0), ?_⟩
  funext i
  simp only [cut, PowerSeries.coeff_mk, dif_pos i.isLt]

lemma prodCut (p q : PowerSeries ℤ) :
    truncMul (cut n p) (cut n q) = cut n (p*q) := by
  funext i
  simp only [truncMul, sums, cut, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [dif_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

lemma addCut (p q : PowerSeries ℤ) :
    vecAdd (cut n p) (cut n q) = cut n (p+q) := by
  funext i
  simp [vecAdd, cut]

lemma emb (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) =
      truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext i
  simp only [kawasakiEmbed, kawasakiMul, truncMul, sums, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hd := L.scale_dvd j (i.val-j) (by omega)
  rw [Nat.add_sub_of_le h] at hd
  simp only [dif_pos h, Int.ofNat_eq_natCast]
  rw [ ← mul_assoc, ← mul_assoc, ← Int.natCast_mul,
    Nat.mul_div_cancel' hd, Int.natCast_mul]
  ring

lemma inj (L : KawasakiScale n) : Function.Injective (kawasakiEmbed L) := by
  intro u v h
  funext i
  have hp := L.scale_pos i.val (by omega)
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hp.ne') (congrFun h i)

lemma embAdd (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (vecAdd u v) = vecAdd (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext i
  exact mul_add _ _ _

lemma embOne (L : KawasakiScale n) : kawasakiEmbed L (vecOne n) = cut n 1 := by
  funext i
  by_cases h : i.val = 0 <;> simp [kawasakiEmbed, vecOne, cut, PowerSeries.coeff_one,
    h, L.scale_zero]

lemma iter (c : CohVec n) (k : ℕ) (hk : k ≤ n) :
    iterShift c k (vecOne n) = vecBasis n ⟨k,by omega⟩ := by
  induction k with
  | zero =>
    funext i
    simp only [iterShift, vecOne, vecBasis, Fin.ext_iff]
  | succ k ih =>
    rw [iterShift, ih (by omega)]
    funext i
    simp only [chernShift, vecBasis, Fin.ext_iff, if_neg (show n ≠ k by omega),
      mul_zero, sub_zero]
    split <;> split_ifs <;> first | rfl | omega

def plane (d : ℕ) (hd : 0 < d) : KawasakiScale 2 where
  scale k := if k = 0 then 1 else d
  scale_zero := rfl
  scale_pos k _ := by split <;> omega
  scale_dvd j k _ := by
    by_cases h : j = 0
    · simp [h]
    · simp only [if_neg h, if_neg (show j+k ≠ 0 by omega)]
      exact dvd_mul_right _ _

lemma square (d : ℕ) (hd : 0 < d) :
    kawasakiMul (plane d hd) (vecBasis 2 ⟨1,by omega⟩)
      (vecBasis 2 ⟨1,by omega⟩) ⟨2,by omega⟩ = Int.ofNat d := by
  simp only [kawasakiMul, finSum, plane, vecBasis, Fin.ext_iff]
  norm_num [Nat.mul_div_cancel _ hd]

end OMA.Aux_mo_484466

open OMA.S_mo_484466 OMA.Aux_mo_484466

theorem OMA.solution : type_of% @OMA.S_mo_484466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L u v w
    obtain ⟨p,hp⟩ := liftVec (kawasakiEmbed L u)
    obtain ⟨q,hq⟩ := liftVec (kawasakiEmbed L v)
    obtain ⟨r,hr⟩ := liftVec (kawasakiEmbed L w)
    refine ⟨emb L u v, fun h => inj L h, inj L ?_, inj L ?_, inj L ?_, inj L ?_⟩
    · simp only [emb, hp, hq, hr, prodCut, mul_assoc]
    · simp only [emb, hp, hq, prodCut, mul_comm p q]
    · simp only [emb, embOne, hp, prodCut, one_mul]
    · simp only [emb, embAdd, hp, hq, hr, addCut, prodCut, mul_add]
  · intro n c
    refine ⟨fun k => iter c k.val (by omega), ?_⟩
    intro i
    rw [iterShift, iter c n le_rfl]
    simp only [chernShift, vecBasis, Fin.ext_iff, if_true, mul_one]
    split
    · simp
    · rw [if_neg (by omega)]
      ring
  · intro a b ha hb
    exact ⟨plane (a*b) (Nat.mul_pos ha hb), rfl, rfl, square _ _⟩
  · refine ⟨plane 6 (by omega), square _ _, ?_, ?_⟩
    · intro u v hu hv
      refine ⟨u ⟨1,by omega⟩ * v ⟨1,by omega⟩, ?_⟩
      change u 0 = 0 at hu
      change v 0 = 0 at hv
      norm_num [kawasakiMul, finSum, plane, hu, hv, mul_assoc]
    · rfl
