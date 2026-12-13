import OMAReductions.R_oeis_a232802_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
The small-cofactor leaf of Brocard's problem. Legendre's formula gives
`B ≤ 2^n`. If `k < B^3`, the expression `4*(B*k-1)*(B*k)` is
strictly below `2^(8*n+2)`. The factorial exceeds that threshold
from 694 onwards. A modular certificate handles the remaining
437 indices using the quadratic-residue method of Berndt and Galway.
-/

-- Source: https://doi.org/10.1023/A:1009873805276
-- Credit: @TheBeems

namespace OMA.P_oeis_a232802_small_cofactor

private def factorialResidue (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n+1 => ((n+1)*factorialResidue p n) % p

private theorem factorialResidue_eq (p n : ℕ) : factorialResidue p n = n.factorial % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialResidue, ih, Nat.factorial_succ,
      Nat.mul_mod (n+1) n.factorial p, Nat.mul_mod (n+1) (n.factorial % p) p, Nat.mod_mod]

private def squareResidue (p s : ℕ) : Bool :=
  (List.range p).any fun r => decide (r^2 % p = s)

private def modulusTable : Array (ℕ × ℕ) := #[
    (263, 160), (269, 27), (263, 44), (269, 9), (269, 197), (269, 235), (293, 92), (283, 222),
    (269, 45), (269, 134), (269, 1), (311, 306), (277, 118), (277, 5), (281, 165), (277, 150),
    (277, 231), (277, 138), (277, 1), (307, 11), (281, 47), (311, 81), (307, 51), (283, 141),
    (283, 1), (293, 176), (311, 190), (293, 18), (307, 235), (293, 129), (293, 105), (293, 61),
    (293, 49), (293, 146), (293, 1), (311, 85), (307, 299), (311, 197), (307, 287), (307, 220),
    (331, 147), (311, 212), (307, 12), (307, 223), (307, 197), (307, 243), (331, 281), (307, 153),
    (307, 1), (311, 298), (313, 60), (313, 13), (313, 261), (317, 129), (317, 177), (331, 51),
    (347, 252), (317, 158), (317, 1), (331, 175), (331, 198), (331, 74), (331, 105), (331, 169),
    (349, 289), (359, 357), (331, 128), (331, 97), (337, 247), (331, 262), (331, 276), (331, 165),
    (331, 1), (347, 21), (337, 132), (337, 14), (359, 227), (359, 69), (347, 174), (349, 330),
    (349, 228), (347, 199), (349, 301), (347, 40), (349, 34), (349, 111), (349, 32), (347, 173),
    (347, 1), (349, 174), (349, 1), (353, 250), (367, 21), (359, 125), (359, 77), (373, 370),
    (367, 164), (367, 70), (359, 60), (379, 205), (373, 241), (379, 339), (367, 176), (373, 42),
    (379, 341), (367, 107), (367, 306), (373, 259), (373, 166), (373, 330), (383, 59), (389, 211),
    (373, 311), (373, 186), (373, 1), (379, 10), (397, 40), (389, 164), (379, 316), (379, 189),
    (379, 1), (389, 144), (401, 358), (389, 123), (397, 358), (397, 188), (401, 83), (389, 81),
    (419, 233), (389, 194), (389, 1), (431, 223), (409, 237), (397, 338), (401, 16), (397, 215),
    (409, 361), (397, 198), (397, 1), (409, 160), (401, 67), (419, 123), (409, 253), (419, 231),
    (409, 220), (409, 96), (421, 328), (421, 318), (409, 341), (421, 119), (419, 132), (421, 187),
    (419, 274), (421, 266), (421, 287), (421, 364), (419, 213), (419, 192), (419, 70), (419, 209),
    (419, 1), (421, 210), (421, 1), (443, 133), (431, 333), (431, 20), (431, 271), (439, 433),
    (439, 84), (433, 347), (431, 72), (433, 18), (433, 361), (439, 368), (449, 230), (443, 244),
    (439, 150), (461, 246), (439, 366), (461, 394), (461, 225), (449, 25), (457, 368), (443, 221),
    (443, 1), (449, 280), (449, 116), (449, 318), (449, 75), (479, 332), (463, 40), (463, 326),
    (457, 211), (457, 351), (457, 179), (457, 19), (461, 342), (463, 368), (467, 56), (463, 236),
    (461, 77), (461, 230), (461, 1), (467, 443), (479, 280), (467, 214), (467, 78), (467, 233),
    (467, 1), (499, 425), (499, 372), (479, 152), (487, 132), (479, 268), (491, 311), (487, 62),
    (491, 306), (491, 199), (487, 465), (487, 242), (491, 102), (487, 352), (491, 200), (487, 232),
    (491, 396), (491, 364), (491, 34), (491, 253), (491, 446), (499, 282), (503, 238), (491, 245),
    (491, 1), (499, 373), (499, 10), (499, 429), (509, 148), (499, 395), (499, 416), (499, 249),
    (499, 1), (509, 249), (587, 482), (509, 14), (509, 397), (509, 275), (521, 306), (523, 454),
    (509, 85), (509, 254), (509, 1), (521, 370), (541, 433), (547, 244), (521, 298), (521, 444),
    (521, 95), (523, 32), (521, 343), (523, 223), (523, 231), (557, 426), (547, 219), (523, 261),
    (523, 1), (541, 409), (541, 212), (541, 183), (547, 465), (557, 109), (547, 21), (569, 11),
    (541, 184), (557, 10), (541, 223), (541, 157), (547, 62), (557, 363), (541, 266), (541, 293),
    (541, 451), (541, 270), (541, 1), (571, 427), (547, 351), (547, 433), (547, 456), (547, 273),
    (547, 1), (557, 476), (557, 253), (557, 508), (557, 392), (563, 388), (557, 311), (557, 116),
    (569, 421), (557, 278), (557, 1), (563, 459), (569, 538), (563, 258), (563, 94), (563, 281),
    (563, 1), (569, 260), (569, 147), (577, 230), (569, 95), (577, 356), (571, 476), (571, 285),
    (571, 1), (577, 347), (577, 226), (599, 403), (577, 481), (593, 416), (587, 350), (593, 394),
    (607, 247), (587, 417), (587, 186), (593, 467), (593, 326), (593, 565), (587, 98), (587, 293),
    (587, 1), (601, 515), (607, 53), (593, 420), (599, 310), (601, 174), (599, 157), (601, 34),
    (601, 329), (599, 574), (599, 100), (607, 67), (601, 501), (617, 414), (607, 320), (607, 188),
    (619, 320), (613, 318), (607, 506), (631, 486), (613, 302), (613, 338), (617, 404), (631, 581),
    (613, 511), (613, 306), (613, 1), (631, 472), (617, 103), (631, 564), (631, 441), (619, 309),
    (619, 1), (631, 18), (631, 415), (647, 263), (641, 91), (631, 562), (631, 552), (631, 553),
    (631, 468), (631, 184), (641, 135), (691, 446), (641, 548), (643, 125), (641, 26), (643, 425),
    (647, 438), (641, 357), (641, 422), (647, 206), (641, 107), (653, 101), (647, 490), (643, 321),
    (643, 1), (647, 620), (653, 587), (661, 17), (653, 472), (653, 614), (653, 234), (659, 619),
    (659, 400), (653, 326), (653, 1), (661, 1), (659, 335), (659, 302), (661, 325), (659, 329),
    (659, 1), (661, 330), (661, 1), (683, 656), (673, 65), (673, 631), (677, 269), (677, 565),
    (673, 628), (673, 315), (673, 129), (677, 422), (683, 595), (683, 461), (677, 378), (677, 141),
    (677, 113), (677, 338), (677, 1), (683, 443), (709, 501), (701, 307), (709, 117), (683, 341),
    (683, 1), (691, 454), (701, 184), (709, 359), (701, 277), (691, 547), (701, 688), (691, 345),
    (691, 1), (701, 577), (701, 539), (701, 56), (709, 525)
  ]

private def checkedEntry (i : ℕ) (e : ℕ × ℕ) : Prop :=
  1 < e.1 ∧ factorialResidue e.1 (257+i) = e.2 ∧
    squareResidue e.1 ((e.2+1) % e.1) = false

private instance (i : ℕ) (e : ℕ × ℕ) : Decidable (checkedEntry i e) := by
  unfold checkedEntry
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem modular_certificates :
    ∀ i : Fin 437, checkedEntry i.val modulusTable[i.val]! := by
  decide +kernel

private theorem no_square_between {n y : ℕ} (hlo : 257 ≤ n) (hhi : n < 694) :
    n.factorial + 1 ≠ y^2 := by
  intro hy
  let e := modulusTable[n-257]!
  have hc : checkedEntry (n-257) e := modular_certificates ⟨n-257, by omega⟩
  have hp : 1 < e.1 := hc.1
  have hn : 257+(n-257) = n := by omega
  have hfac : n.factorial % e.1 = e.2 := by
    have hh := hc.2.1
    rwa [hn, factorialResidue_eq] at hh
  have hsum : (n.factorial+1)%e.1 = (e.2+1)%e.1 := by
    conv_lhs => rw [Nat.add_mod, hfac, Nat.mod_eq_of_lt hp]
  let r := y % e.1
  have hr : r < e.1 := Nat.mod_lt _ (by omega)
  have heq : r^2 % e.1 = (e.2+1)%e.1 := by
    change (y % e.1)^2 % e.1 = _
    rw [pow_two, ← Nat.mul_mod, ← pow_two, ← hy, hsum]
  have htrue : squareResidue e.1 ((e.2+1)%e.1) = true :=
    List.any_eq_true.mpr ⟨r, List.mem_range.mpr hr, decide_eq_true heq⟩
  rw [hc.2.2] at htrue
  exact Bool.noConfusion htrue

private theorem larger_side_square {n a : ℕ} (ha : 0 < a)
    (h : n.factorial = 4*(a-1)*a) : n.factorial+1 = (2*a-1)^2 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [h, hu, Nat.succ_sub_one, show 2*u.succ-1 = 2*u+1 by omega, Nat.succ_eq_add_one]
  ring

private theorem factorial_two_factorization_lt {n : ℕ} (hn : 0 < n) :
    n.factorial.factorization 2 < n := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def n.factorial Nat.prime_two]
  simpa using sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) hn.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem factorial_at_cutoff : (2 : ℕ)^(8*694+2) ≤ (694 : ℕ).factorial := by
  decide +kernel

private theorem factorial_lower {n : ℕ} (hn : 694 ≤ n) :
    (2 : ℕ)^(8*n+2) ≤ n.factorial := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact factorial_at_cutoff
  | succ d ih =>
    have hExp : 8*(694+d.succ)+2 = (8*(694+d)+2)+8 := by omega
    have hMul : (2 : ℕ)^8 ≤ 694+d+1 := by
      rw [show (2 : ℕ)^8=256 by decide]
      omega
    calc
      _ = (2 : ℕ)^(8*(694+d)+2) * 2^8 := by rw [hExp,pow_add]
      _ ≤ (694+d).factorial*(694+d+1) := Nat.mul_le_mul ih hMul
      _ = (694+d.succ).factorial := by
        rw [show 694+d.succ=(694+d)+1 by omega,Nat.factorial_succ]
        exact mul_comm _ _

private theorem small_cofactor_upper {n B k : ℕ} (hn : 0 < n) (hB : 0 < B) (hk : 0 < k)
    (hBase : B = 2^(n.factorial.factorization 2-2)) (hSmall : k < B^3)
    (he : n.factorial = 4*(B*k-1)*(B*k)) : n.factorial < (2 : ℕ)^(8*n+2) := by
  let a := B*k
  let d := B^4
  have ha : 0 < a := Nat.mul_pos hB hk
  have hd : 0 < d := by dsimp [d]; positivity
  have hAd : a < d := by
    change B*k < B^4
    rw [show (4 : ℕ)=3+1 by decide,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hSmall hB
  have hSquare : a*a < d*d :=
    (Nat.mul_lt_mul_of_pos_right hAd ha).trans (Nat.mul_lt_mul_of_pos_left hAd hd)
  have hv := factorial_two_factorization_lt hn
  have hBN : B ≤ 2^n := by
    rw [hBase]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hPow : (((2 : ℕ)^n)^4)^2 = (2 : ℕ)^(8*n) := calc
    _ = ((2 : ℕ)^n)^(4*2) := (pow_mul _ _ _).symm
    _ = (2 : ℕ)^(n*(4*2)) := (pow_mul _ _ _).symm
    _ = _ := by rw [show n*(4*2)=8*n by omega]
  calc
    _ = 4*(a-1)*a := he
    _ ≤ 4*(a*a) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right a (Nat.sub_le a 1))
    _ < 4*(d*d) := Nat.mul_lt_mul_of_pos_left hSquare (by decide)
    _ = 4*(B^4)^2 := by rw [pow_two]
    _ ≤ 4*(((2 : ℕ)^n)^4)^2 := Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hBN 4) 2)
    _ = (2 : ℕ)^(8*n+2) := by
      rw [hPow,pow_add]
      exact Nat.mul_comm _ _

theorem small_cofactor : OMA.R_oeis_a232802_R1_H2_R1.H1 := by
  intro n k hn hOdd
  dsimp only
  intro hSmall _ he
  let B := 2^(n.factorial.factorization 2-2)
  change k < B^3 at hSmall
  change n.factorial = 4*(B*k-1)*(B*k) at he
  have hB : 0 < B := by dsimp [B]; positivity
  have hk : 0 < k := by obtain ⟨j,hj⟩ := hOdd; omega
  by_cases hn' : n < 694
  · exact no_square_between (by omega) hn' (larger_side_square (Nat.mul_pos hB hk) he)
  · exact (not_lt_of_ge (factorial_lower (by omega : 694 ≤ n)))
      (small_cofactor_upper (by omega) hB hk rfl hSmall he)

end OMA.P_oeis_a232802_small_cofactor

theorem OMA.solution : OMA.R_oeis_a232802_R1_H2_R1.H1 := by
  exact OMA.P_oeis_a232802_small_cofactor.small_cofactor
