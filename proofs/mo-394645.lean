import OMAStatements.S_mo_394645
import Mathlib

open OMA.S_mo_394645
open scoped BigOperators

namespace OMA.P_mo_394645

theorem isum (n : Nat) (f : Nat → Int) : iSum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [iSum]
  | succ n ih => simp [iSum, Finset.sum_range_succ, ih]

theorem zsum (n : Nat) (f : Nat → Int × Int) :
    ziSum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem square_zero {x y : Int} (h : x*x + y*y = 0) : x = 0 ∧ y = 0 := by
  exact mul_self_add_mul_self_eq_zero.mp h

theorem energy (n : Nat) (u : Nat → Int × Int) :
    0 ≤ vecInner n u u ∧ (vecInner n u u = 0 ↔ IsZeroVec n u) := by
  simp only [vecInner, isum]
  have hn : ∀ k ∈ Finset.range n, 0 ≤ (u k).1 * (u k).1 + (u k).2 * (u k).2 :=
    fun k _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [IsZeroVec, Finset.mem_range]
  constructor
  · intro h k hk
    exact Prod.ext (square_zero (h k hk)).1 (square_zero (h k hk)).2
  · intro h k hk
    simp [h k hk, ziZero]

theorem inner_symm (n : Nat) (u v : Nat → Int × Int) :
    vecInner n u v = vecInner n v u := by
  simp only [vecInner, isum, mul_comm]

theorem inner_add (n : Nat) (u v w : Nat → Int × Int) :
    vecInner n u (vecAdd v w) = vecInner n u v + vecInner n u w := by
  simp [vecInner, isum, vecAdd, ziAdd, mul_add, Finset.sum_add_distrib, add_add_add_comm]

theorem inner_zero {n u v} (h : IsZeroVec n v) : vecInner n u v = 0 := by
  simp only [vecInner, isum]
  apply Finset.sum_eq_zero
  intro k hk
  simp [h k (Finset.mem_range.mp hk), ziZero]

theorem harmonic {n D S} (h : IsFormalAdjoint n D S) (u) :
    IsZeroVec n (laplacian D S u) ↔ IsZeroVec n (D u) ∧ IsZeroVec n (S u) := by
  constructor
  · intro hz
    have e := inner_zero (u := u) hz
    change vecInner n u (vecAdd (D (S u)) (S (D u))) = 0 at e
    rw [inner_add, ← h u (D u), inner_symm n u (D (S u)), h (S u) u] at e
    exact ⟨(energy n (D u)).2.mp (by linarith [(energy n (S u)).1, (energy n (D u)).1]),
      (energy n (S u)).2.mp (by linarith [(energy n (S u)).1, (energy n (D u)).1])⟩
  · rintro ⟨hd, hs⟩ k hk
    have ed := h (S u) (D (S u))
    have es := h (S (D u)) (D u)
    rw [inner_symm n (S u), inner_zero hs] at ed
    rw [inner_zero hd] at es
    simp [laplacian, vecAdd, ziAdd, (energy n _).2.mp ed k hk,
      (energy n _).2.mp es.symm k hk, ziZero]

theorem adjoint_add {n D S E T} (h : IsFormalAdjoint n D S) (g : IsFormalAdjoint n E T) :
    IsFormalAdjoint n (fun u => vecAdd (D u) (E u)) (fun u => vecAdd (S u) (T u)) := by
  intro u v
  rw [inner_symm, inner_add, inner_symm n v (D u), inner_symm n v (E u), h, g, inner_add]

theorem small :
    (∀ u, IsZeroVec 5 (ddbarExDel (ddbarExDel u)) ∧
           IsZeroVec 5 (ddbarExDbar (ddbarExDbar u)) ∧
           IsZeroVec 5 (vecAdd (ddbarExDel (ddbarExDbar u)) (ddbarExDbar (ddbarExDel u)))) ∧
    (∀ u, IsZeroVec 5 (ddbarExDel u) → (∃ v, EqVec 5 u (ddbarExDbar v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
    (∀ u, IsZeroVec 5 (ddbarExDbar u) → (∃ v, EqVec 5 u (ddbarExDel v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
    (∀ u v, ddbarExMetric u v = ddbarExMetric v u) ∧
    (∀ u, 0 ≤ ddbarExMetric u u ∧ (ddbarExMetric u u = 0 ↔ IsZeroVec 5 u)) ∧
    IsZeroVec 5 (ddbarExDbar ddbarExCounterVec) ∧
    (∀ v, ddbarExMetric ddbarExCounterVec (ddbarExDbar v) = 0) ∧
    ddbarExDel ddbarExCounterVec 3 ≠ ziZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro u
    refine ⟨?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
      simp [ddbarExDel, ddbarExDbar, vecAdd, ziAdd, ziNeg, ziZero]
  · rintro u hu ⟨v, hv⟩
    refine ⟨fun _ => u 3, ?_⟩
    have h2 : u 2 = ziZero := hu 3 (by decide)
    intro k hk
    interval_cases k <;> first | rfl | exact h2 | exact hv _ (by decide)
  · rintro u hu ⟨v, hv⟩
    refine ⟨fun _ => u 3, ?_⟩
    have h1 : u 1 = ziZero := by
      have h := hu 3 (by decide)
      change ziNeg (u 1) = ziZero at h
      exact Prod.ext (by simpa [ziNeg, ziZero] using congrArg Prod.fst h)
        (by simpa [ziNeg, ziZero] using congrArg Prod.snd h)
    intro k hk
    interval_cases k <;> first | rfl | exact h1 | exact hv _ (by decide)
  · intros
    simp only [ddbarExMetric]
    ring
  · intro u
    let v : Nat → Int × Int := fun k => if k = 4 then ziAdd (u 2) (u 4) else u k
    have he : ddbarExMetric u u = vecInner 5 v v := by
      unfold ddbarExMetric vecInner
      simp [iSum, v, ziAdd]
      ring
    rw [he, (energy 5 v).2]
    refine ⟨(energy 5 v).1, ?_⟩
    constructor <;> intro h k hk
    · have h2 : u 2 = ziZero := h 2 (by decide)
      have h4 := h 4 (by decide)
      interval_cases k
      · exact h 0 (by decide)
      · exact h 1 (by decide)
      · exact h2
      · exact h 3 (by decide)
      · simpa [v, h2, ziAdd, ziZero] using h4
    · interval_cases k <;> simp [v, h 2 (by decide), h 4 (by decide), ziAdd, ziZero] <;>
        exact h _ (by decide)
  · intro k hk
    interval_cases k <;> decide
  · intro v
    norm_num [ddbarExMetric, ddbarExCounterVec, ddbarExDbar, ziNeg, ziZero]

def ix (j : Fin 16) (q : Fin 4) : Nat := j.val % 4 * 2 + j.val / 4 * 16 + q.val % 2 + 8 * (q.val / 2)
def wt (j : Fin 16) : Int :=
  kasuyaBitWeight 1 * (if hasBit (ix j 0) 1 then 1 else 0) +
  kasuyaBitWeight 2 * (if hasBit (ix j 0) 2 then 1 else 0) +
  kasuyaBitWeight 4 * (if hasBit (ix j 0) 4 then 1 else 0) +
  kasuyaBitWeight 5 * (if hasBit (ix j 0) 5 then 1 else 0)
def bw (j : Fin 16) : Int := signPow (countBitsBelow (ix j 0) 3) * wt j

theorem ix_lt (j q) : ix j q < 64 := by
  unfold ix
  omega

theorem cover_fin (k : Fin 64) : ∃ (j : Fin 16) (q : Fin 4), k.val = ix j q := by
  fin_cases k <;> decide

theorem cover (k : Nat) (hk : k < 64) : ∃ j q, k = ix j q :=
  cover_fin ⟨k, hk⟩

def adst (q : Fin 4) : Fin 4 := if q.val % 2 = 0 then q + 1 else q - 1
def bdst (q : Fin 4) : Fin 4 := q + 2
def ac (j : Fin 16) (q : Fin 4) : Int := if q.val % 2 = 1 then wt j else 0
def bc (j : Fin 16) (q : Fin 4) : Int :=
  if q.val < 2 then 0 else if q.val % 2 = 0 then bw j else -bw j

def single (s : Nat) (a : Int) (k : Nat) : Int := if k = s then a else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem matrix_rows (j : Fin 16) (q : Fin 4) (k : Fin 64) :
    kasuyaDelMat (ix j q) k = single (ix j (adst q)) (ac j q) k ∧
    kasuyaDelMat k (ix j q) = single (ix j (adst q)) (ac j (adst q)) k ∧
    kasuyaDbarMat (ix j q) k = single (ix j (bdst q)) (bc j q) k ∧
    kasuyaDbarMat k (ix j q) = single (ix j (bdst q)) (bc j (bdst q)) k := by
  revert k
  fin_cases j <;> fin_cases q <;> decide +kernel

theorem eval_row (M : Nat → Int) (u : Nat → Int × Int) {s : Nat} {a : Int}
    (hs : s < 64) (h : ∀ k, k < 64 → M k = single s a k) :
    ziSum 64 (fun k => ziSmul (M k) (u k)) = ziSmul a (u s) := by
  rw [zsum, Finset.sum_eq_single s]
  · simp [h s hs, single]
  · intro k hk hks
    change ziSmul (M k) (u k) = ziZero
    simp [h k (Finset.mem_range.mp hk), single, hks, ziSmul, ziZero]
  · simp [hs]

open Prod in
theorem adjoint_mat (M : Nat → Nat → Int) :
    IsFormalAdjoint 64 (applyMat64 M) (applyMat64T M) := by
  have proj (f : Nat → Int × Int) :
      (ziSum 64 f).1 = ∑ k ∈ Finset.range 64, (f k).1 ∧
      (ziSum 64 f).2 = ∑ k ∈ Finset.range 64, (f k).2 := by
    rw [zsum]
    exact ⟨map_sum (AddMonoidHom.fst Int Int) f (Finset.range 64),
      map_sum (AddMonoidHom.snd Int Int) f (Finset.range 64)⟩
  intro u v
  simp only [vecInner, isum, applyMat64, applyMat64T, (proj _).1, (proj _).2, ziSmul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intros
  ring

theorem del_eq (u) (j q) : kasuyaDel u (ix j q) = ziSmul (ac j q) (u (ix j (adst q))) :=
  eval_row (kasuyaDelMat (ix j q)) u (ix_lt j (adst q)) fun k hk => (matrix_rows j q ⟨k, hk⟩).1
theorem dels_eq (u) (j q) : kasuyaDelStar u (ix j q) = ziSmul (ac j (adst q)) (u (ix j (adst q))) :=
  eval_row (fun k => kasuyaDelMat k (ix j q)) u (ix_lt j (adst q)) fun k hk =>
    (matrix_rows j q ⟨k, hk⟩).2.1
theorem bar_eq (u) (j q) : kasuyaDbar u (ix j q) = ziSmul (bc j q) (u (ix j (bdst q))) :=
  eval_row (kasuyaDbarMat (ix j q)) u (ix_lt j (bdst q)) fun k hk =>
    (matrix_rows j q ⟨k, hk⟩).2.2.1
theorem bars_eq (u) (j q) : kasuyaDbarStar u (ix j q) = ziSmul (bc j (bdst q)) (u (ix j (bdst q))) :=
  eval_row (fun k => kasuyaDbarMat k (ix j q)) u (ix_lt j (bdst q)) fun k hk =>
    (matrix_rows j q ⟨k, hk⟩).2.2.2

theorem weights (j : Fin 16) :
    bw j * bw j = wt j * wt j ∧
    (wt j = 0 ↔ bw j = 0) ∧
    (bw j * wt j = 0 ∨ bw j * wt j = 1 ∨ bw j * wt j = -1 ∨
       bw j * wt j = 4 ∨ bw j * wt j = -4) := by
  fin_cases j <;> decide

theorem q_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  fin_cases q <;> decide

theorem adst_rows : adst 0 = 1 ∧ adst 1 = 0 ∧ adst 2 = 3 ∧ adst 3 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bdst_rows : bdst 0 = 2 ∧ bdst 1 = 3 ∧ bdst 2 = 0 ∧ bdst 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ac_rows (j) : ac j 0 = 0 ∧ ac j 1 = wt j ∧ ac j 2 = 0 ∧ ac j 3 = wt j :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bc_rows (j) : bc j 0 = 0 ∧ bc j 1 = 0 ∧ bc j 2 = bw j ∧ bc j 3 = -bw j :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem kasuya_complex (u) (j q) :
    kasuyaDel (kasuyaDel u) (ix j q) = ziZero ∧
    kasuyaDbar (kasuyaDbar u) (ix j q) = ziZero ∧
    vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u)) (ix j q) = ziZero ∧
    kasuyaD (kasuyaD u) (ix j q) = ziZero := by
  simp only [kasuyaD, vecAdd, del_eq, bar_eq, ziAdd]
  rcases q_cases q with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [adst_rows, bdst_rows, ac_rows, bc_rows, ziSmul, ziZero] <;>
    apply Prod.ext <;> dsimp <;> ring

theorem kasuya_lap (u) (j q) :
    kasuyaLapDbar u (ix j q) = kasuyaLapDel u (ix j q) ∧
    kasuyaLapD u (ix j q) = vecSmul 2 (kasuyaLapDbar u) (ix j q) := by
  simp only [kasuyaLapDbar, kasuyaLapDel, kasuyaLapD, laplacian, kasuyaD, kasuyaDStar,
    vecSmul, vecAdd, del_eq, bar_eq, dels_eq, bars_eq, ziAdd]
  have hh : bw j ^ 2 = wt j ^ 2 := by simpa [pow_two] using (weights j).1
  rcases q_cases q with rfl | rfl | rfl | rfl <;> constructor <;>
    simp only [adst_rows, bdst_rows, ac_rows, bc_rows, ziSmul] <;>
    apply Prod.ext <;> dsimp <;> ring_nf <;> (try rw [hh]) <;> ring

theorem scalar_zero {a : Int} {z : Int × Int} (ha : a ≠ 0) (h : ziSmul a z = ziZero) :
    z = ziZero := by
  exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left ha)
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left ha)

def block (k : Nat) : Fin 16 := ⟨(k / 2 % 4 + 4 * (k / 16)) % 16, Nat.mod_lt _ (by decide)⟩

theorem block_ix (j : Fin 16) (q : Fin 4) : block (ix j q) = j := by
  fin_cases j <;> fin_cases q <;> decide

theorem exact_block (u v : Nat → Int × Int) (j : Fin 16)
    (h : (IsZeroVec 64 (kasuyaDel u) ∧ EqVec 64 u (kasuyaDbar v)) ∨
         (IsZeroVec 64 (kasuyaDbar u) ∧ EqVec 64 u (kasuyaDel v))) :
    (∀ q : Fin 4, q ≠ 3 → u (ix j q) = ziZero) ∧
    (wt j = 0 → u (ix j 3) = ziZero) := by
  have hz0 : ∀ z, ziSmul 0 z = ziZero := by simp [ziSmul, ziZero]
  rcases h with ⟨hc, he⟩ | ⟨hc, he⟩
  · have hv (q : Fin 4) := (he (ix j q) (ix_lt j q)).trans (bar_eq v j q)
    have hw : u (ix j 2) = ziZero := by
      by_cases hj : wt j = 0
      · simpa [bc, bdst, (weights j).2.1.mp hj, hz0] using hv 2
      · apply scalar_zero hj
        exact (del_eq u j 3).symm.trans (hc _ (ix_lt j 3))
    refine ⟨?_, ?_⟩
    · intro q hq
      fin_cases q
      · simpa [bc, hz0] using hv 0
      · simpa [bc, hz0] using hv 1
      · exact hw
      · exact (hq rfl).elim
    · intro hj
      simpa [bc, (weights j).2.1.mp hj, hz0] using hv 3
  · have hv (q : Fin 4) := (he (ix j q) (ix_lt j q)).trans (del_eq v j q)
    have hw : u (ix j 1) = ziZero := by
      by_cases hj : wt j = 0
      · simpa [ac, hj, hz0] using hv 1
      · apply scalar_zero (neg_ne_zero.mpr (mt (weights j).2.1.mpr hj))
        exact (bar_eq u j 3).symm.trans (hc _ (ix_lt j 3))
    refine ⟨?_, ?_⟩
    · intro q hq
      fin_cases q
      · simpa [ac, hz0] using hv 0
      · exact hw
      · simpa [ac, hz0] using hv 2
      · exact (hq rfl).elim
    · intro hj
      simpa [ac, hj, hz0] using hv 3

theorem exact_kasuya (u v) (h : (IsZeroVec 64 (kasuyaDel u) ∧ EqVec 64 u (kasuyaDbar v)) ∨
         (IsZeroVec 64 (kasuyaDbar u) ∧ EqVec 64 u (kasuyaDel v))) :
    ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w)) := by
  refine ⟨fun k => ziSmul (4 / (bw (block k) * wt (block k))) (u (ix (block k) 3)), ?_⟩
  intro k hk
  obtain ⟨j,q,rfl⟩ := cover k hk
  obtain ⟨hsmall, hz⟩ := exact_block u v j h
  simp only [vecSmul, del_eq, bar_eq, block_ix]
  fin_cases q
  · simp [hsmall 0 (by decide), ac, ziSmul, ziZero]
  · simp [hsmall 1 (by decide), ac, bc, adst, ziSmul, ziZero]
  · simp [hsmall 2 (by decide), ac, ziSmul, ziZero]
  · change ziSmul 4 (u (ix j 3)) =
      ziSmul (wt j) (ziSmul (bw j) (ziSmul (4 / (bw j * wt j)) (u (ix j 3))))
    have he : bw j * wt j = 0 → u (ix j 3) = ziZero := by
      intro hz'
      exact hz ((mul_eq_zero.mp hz').elim (weights j).2.1.mpr id)
    rcases (weights j).2.2 with hh | hh | hh | hh | hh
    · simp [he hh, ziSmul, ziZero]
    all_goals
      have hc : wt j * bw j * (4 / (bw j * wt j)) = 4 := by
        rw [mul_comm (wt j), hh]
        decide
      simp [ziSmul, ← mul_assoc, hc]

theorem degrees (m : Fin 64) : bidegP m ≤ 3 ∧ bidegQ m ≤ 3 := by
  fin_cases m <;> decide

theorem hodge_out (p q : Nat) (h : 3 < p ∨ 3 < q) : kasuyaHodge p q = 0 := by
  unfold kasuyaHodge
  generalize hn : 64 = n
  have hn' : n ≤ 64 := by omega
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nSum, ih (by omega)]
    have hh := degrees ⟨n, by omega⟩
    have he : ¬ (bidegP n = p ∧ bidegQ n = q ∧
       kasuyaBitWeight 1 * (if hasBit n 1 then 1 else 0) +
       kasuyaBitWeight 2 * (if hasBit n 2 then 1 else 0) +
       kasuyaBitWeight 4 * (if hasBit n 4 then 1 else 0) +
       kasuyaBitWeight 5 * (if hasBit n 5 then 1 else 0) = 0) := by
      change bidegP n ≤ 3 ∧ bidegQ n ≤ 3 at hh
      omega
    rw [if_neg he, Nat.zero_add]

theorem hodge_symm (p q : Nat) : kasuyaHodge p q = kasuyaHodge q p := by
  by_cases hp : p ≤ 3
  · by_cases hq : q ≤ 3
    · interval_cases p <;> interval_cases q <;> decide
    · rw [hodge_out p q (Or.inr (by omega)), hodge_out q p (Or.inl (by omega))]
  · rw [hodge_out p q (Or.inl (by omega)), hodge_out q p (Or.inr (by omega))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem iwasawa_check (k : Fin 64) :
    ((bidegP k ≠ 1 ∨ bidegQ k ≠ 0) → iwasawaPhi3 k = ziZero) ∧
    iwasawaDbar iwasawaPhi3 k = ziZero ∧ iwasawaDbarStar iwasawaPhi3 k = ziZero := by
  fin_cases k <;> decide +kernel

end OMA.P_mo_394645

open OMA.P_mo_394645

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_394645.main := by
  have hd : IsFormalAdjoint 64 kasuyaDel kasuyaDelStar := adjoint_mat _
  have hb : IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar := adjoint_mat _
  have eqL (u) : EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) ∧
      EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u)) := by
    constructor <;> intro k hk <;> obtain ⟨j,q,rfl⟩ := cover k hk
    · exact (kasuya_lap u j q).1
    · exact (kasuya_lap u j q).2
  refine ⟨fun _ _ _ h u => harmonic h u, ?_, ?_, small, ?_, ?_, ?_, ?_⟩
  · intro n D S B T hD _ he u hu
    exact (harmonic hD u).mp fun k hk => (he u k hk).symm.trans (hu k hk)
  · intro n D S B T star hD hB hstar hrel hc u hu
    have hzD := hc u hu
    have hzS := (hrel u).mpr (hc _ (hstar u hu))
    obtain ⟨hzB,hzT⟩ := (harmonic hB u).mp hu
    exact ⟨hzS, (harmonic hD u).mpr ⟨hzD,hzS⟩, (harmonic (adjoint_add hD hB) u).mpr
      ⟨fun k hk => by simp [vecAdd, ziAdd, hzD k hk, hzB k hk, ziZero],
       fun k hk => by simp [vecAdd, ziAdd, hzS k hk, hzT k hk, ziZero]⟩⟩
  · refine ⟨hd, hb, ?_, eqL, ?_⟩
    · intro u
      refine ⟨?_,?_,?_,?_⟩ <;> intro k hk <;> obtain ⟨j,q,rfl⟩ := cover k hk
      · exact (kasuya_complex u j q).1
      · exact (kasuya_complex u j q).2.1
      · exact (kasuya_complex u j q).2.2.1
      · exact (kasuya_complex u j q).2.2.2
    · intro u hu
      have he : IsZeroVec 64 (kasuyaLapDel u) :=
        fun k hk => ((eqL u).1 k hk).symm.trans (hu k hk)
      exact ⟨(harmonic hd u).mp he |>.1, (harmonic hd u).mp he |>.2, he,
        fun k hk => by simp [(eqL u).2 k hk, vecSmul, hu k hk, ziSmul, ziZero]⟩
  · refine ⟨?_, ?_, by decide⟩
    · intro h
      exact (by decide +kernel : kasuyaD kasuyaStdOmega 19 ≠ ziZero) (h 19 (by decide))
    · intro eta _ h
      have hdiag (j : Fin 16) (hj : wt j ≠ 0) : eta (ix j 0) = ziZero := by
        apply scalar_zero hj
        have he := h (ix j 1) (ix_lt j 1)
        simpa [kasuyaD, vecAdd, del_eq, bar_eq, ac, bc, adst, ziAdd, ziSmul, ziZero] using he
      exact ⟨hdiag 5 (by decide), hdiag 10 (by decide)⟩
  · refine ⟨?_, ?_, hodge_symm, ?_, by decide +kernel, by decide⟩
    · rintro u hu ⟨v,hv⟩
      exact exact_kasuya u v (Or.inl ⟨hu,hv⟩)
    · rintro u hu ⟨v,hv⟩
      exact exact_kasuya u v (Or.inr ⟨hu,hv⟩)
    · intro p q hp hq
      interval_cases p <;> interval_cases q <;> decide
  · exact ⟨fun k hk => (iwasawa_check ⟨k,hk⟩).1,
      fun k hk => (iwasawa_check ⟨k,hk⟩).2.1,
      fun k hk => (iwasawa_check ⟨k,hk⟩).2.2, by decide⟩
