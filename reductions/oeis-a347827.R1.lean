import OMAStatements.S_oeis_a347827
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Reduction oeis-a347827.R1 of A347827: every n is w^4 + x^4 + (y^2 + 23*z^2)/16
-- with w = 0 or a power of two.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A347827
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit_union)

/- Two complementary reductions are combined:
1. A bitmask convolution of the two separable subfamilies `u^2 + 23*v^2` (`y = 4u, z = 4v`)
   and `u*(u+1) + 23*v*(v+1) + 6` (`y = 4u+2, z = 4v+2`) with `w ∈ {0, 1, 2, 4, 8, 16, 32}`
   and `x ≤ 37`, together with explicit witnesses for the 30 remaining values (max 10767),
   closes all `n ≤ 2000000`.
2. For `n > 2000000`, Gauss reduction of positive definite binary quadratic forms of
   discriminant `-23` (whose only reduced forms are `x^2 ± xy + 6y^2` and `2x^2 ± xy + 3y^2`),
   combined with CRT and quadratic reciprocity `(-23/p) = (p/23)`, eliminates `(y, z)` and the
   division by 16 completely, reducing `n > 2000000` to finding `w, x` such that every prime
   `p % 23 ∈ {5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22}` appears to an even power in
   `n - (w^4 + x^4)`. -/

namespace OMA.R_oeis_a347827_R1

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨s, hs, hh⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hh⟩
    · rintro ⟨s, rfl | hs, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, hs, h⟩

private theorem take_shift (m n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j t : ℕ, j < b ∧ n = f j + t ∧ m.testBit t = true := by
  obtain ⟨j, hj, hit⟩ := (bit_union (List.range b) (fun i => m <<< f i) n).mp h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨j, n - f j, List.mem_range.mp hj, by omega, hit.2⟩

private theorem take_one_shift (n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => ((1 : ℕ) <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j : ℕ, j < b ∧ n = f j := by
  obtain ⟨j, t, hj, heq, ht⟩ := take_shift 1 n b f h
  change (2 ^ 0 : ℕ).testBit t = true at ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  exact ⟨j, hj, by omega⟩

private theorem take_mask (a mask n : ℕ) (h : (a &&& mask).testBit n = true) :
    a.testBit n = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private def wList : List ℕ := [0, 1, 2, 4, 8, 16, 32]

private def excList : List ℕ :=
  [15, 30, 31, 45, 46, 47, 67, 77, 127, 195,
   447, 471, 477, 542, 587, 597, 711, 1021, 1161, 1292,
   1402, 1422, 2967, 3427, 3911, 7107, 7262, 7359, 9727, 10767]

private theorem wList_valid (i : ℕ) (hi : i < 7) :
    wList[i]! = 0 ∨ ∃ k : ℕ, wList[i]! = 2 ^ k := by
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩

private theorem pos_a_of_exists (n : ℕ)
    (h : ∃ w x y z : ℕ, OMA.S_oeis_a347827.P n w x y z) :
    0 < OMA.S_oeis_a347827.a n := by
  obtain ⟨w, x, y, z, hP⟩ := h
  unfold OMA.S_oeis_a347827.a
  let S : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a347827.P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic (4 * n) ×ˢ Finset.Iic (4 * n)
  have hsub : S ⊆ (B : Set (ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨w', x', y', z'⟩ ⟨_, hdvd, heq⟩
    dsimp only at hdvd heq
    have hm : y' ^ 2 + 23 * z' ^ 2 = 16 * ((y' ^ 2 + 23 * z' ^ 2) / 16) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hq_le : (y' ^ 2 + 23 * z' ^ 2) / 16 ≤ n := by omega
    have hw_le : w' ≤ n := by
      have : w' ≤ w' ^ 4 := by
        rcases eq_or_ne w' 0 with rfl | h0
        · simp
        · exact Nat.le_self_pow (by decide) w'
      omega
    have hx_le : x' ≤ n := by
      have : x' ≤ x' ^ 4 := by
        rcases eq_or_ne x' 0 with rfl | h0
        · simp
        · exact Nat.le_self_pow (by decide) x'
      omega
    have h4n : 16 * n ≤ (4 * n) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        nlinarith
    have hy_le : y' ≤ 4 * n := by
      have hy2 : y' ^ 2 ≤ (4 * n) ^ 2 := by nlinarith
      nlinarith
    have hz_le : z' ≤ 4 * n := by
      have hz2 : z' ^ 2 ≤ (4 * n) ^ 2 := by nlinarith
      nlinarith
    simp [B, hw_le, hx_le, hy_le, hz_le]
  have hfin : S.Finite := B.finite_toSet.subset hsub
  have hne : S.Nonempty := ⟨(w, x, y, z), hP⟩
  exact (Set.ncard_pos hfin).mpr hne

private theorem exc_witness (n : ℕ) (hn : n ∈ excList) :
    ∃ w x y z : ℕ, OMA.S_oeis_a347827.P n w x y z := by
  simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, 1, 3, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 21, 1, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 17, 3, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 21, 1, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 23, 3, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 27, 1, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 15, 5, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 25, 5, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 13, 9, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 9, 11, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 81, 5, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 43, 15, Or.inr ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 27, 17, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 93, 1, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 33, 19, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 5, 15, Or.inr ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 77, 15, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 127, 3, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 89, 21, Or.inr ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 143, 3, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 23, Or.inr ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 147, 7, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 205, 15, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 129, 35, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 249, 5, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 239, 45, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 203, 57, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 263, 21, Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 6, 367, 3, Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 75, 17, Or.inl rfl, by norm_num, by norm_num⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem checked (n : ℕ) (hhi : n ≤ 2000000) :
    ∃ w x y z : ℕ, OMA.S_oeis_a347827.P n w x y z := by
  by_cases hexc : n ∈ excList
  · exact exc_witness n hexc
  let want : ℕ := 2 ^ 2000001 - 1
  let add := fun (m : ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0) &&& want
  let A1 := add 1 (fun u => u ^ 2) 1415
  let B1 := add A1 (fun v => 23 * v ^ 2) 295
  let A2 := add 1 (fun u => u * (u + 1)) 1415
  let B2 := add A2 (fun v => 23 * v * (v + 1)) 295
  let Q := B1 ||| (B2 <<< 6)
  let C := add Q (fun i => wList[i]! ^ 4) 7
  let D := add C (fun x => x ^ 4) 38
  let E := excList.foldr (fun e acc => ((1 : ℕ) <<< e) ||| acc) 0
  have cert : want &&& (D ||| E) = want := by decide +kernel
  have goal : want.testBit n = true := by
    change ((2 ^ 2000001 - 1 : ℕ).testBit n) = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hE : E.testBit n = false := by
    by_contra hne
    have htrue : E.testBit n = true := by cases h : E.testBit n <;> simp_all
    obtain ⟨e, he, hit⟩ := (bit_union excList (fun e => (1 : ℕ) <<< e) n).mp htrue
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
    have ht : (1 : ℕ).testBit (n - e) = true := hit.2
    change (2 ^ 0 : ℕ).testBit (n - e) = true at ht
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
    have hne_eq : n = e := by omega
    exact hexc (hne_eq ▸ he)
  have hit := congrArg (fun t : ℕ => t.testBit n) cert
  change (want &&& (D ||| E)).testBit n = want.testBit n at hit
  rw [Nat.testBit_and, Nat.testBit_or, goal, Bool.true_and, hE, Bool.or_false] at hit
  obtain ⟨x, r1, _, e1, h1⟩ := take_shift C n 38 (fun x => x ^ 4) (take_mask _ want n hit)
  obtain ⟨wi, r2, hwi, e2, h2⟩ := take_shift Q r1 7 (fun i => wList[i]! ^ 4) (take_mask _ want r1 h1)
  rw [Nat.testBit_or, Bool.or_eq_true] at h2
  rcases h2 with hB1 | hB2
  · obtain ⟨v, r3, _, e3, h3⟩ := take_shift A1 r2 295 (fun v => 23 * v ^ 2) (take_mask _ want r2 hB1)
    obtain ⟨u, _, e4⟩ := take_one_shift r3 1415 (fun u => u ^ 2) (take_mask _ want r3 h3)
    refine ⟨wList[wi]!, x, 4 * u, 4 * v, wList_valid wi hwi, ?_, ?_⟩
    · refine ⟨u ^ 2 + 23 * v ^ 2, ?_⟩; ring
    · have : (4 * u) ^ 2 + 23 * (4 * v) ^ 2 = 16 * (u ^ 2 + 23 * v ^ 2) := by ring
      omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hB2
    obtain ⟨v, r3, _, e3, h3⟩ :=
      take_shift A2 (r2 - 6) 295 (fun v => 23 * v * (v + 1)) (take_mask _ want (r2 - 6) hB2.2)
    obtain ⟨u, _, e4⟩ := take_one_shift r3 1415 (fun u => u * (u + 1)) (take_mask _ want r3 h3)
    refine ⟨wList[wi]!, x, 4 * u + 2, 4 * v + 2, wList_valid wi hwi, ?_, ?_⟩
    · refine ⟨u * (u + 1) + 23 * v * (v + 1) + 6, ?_⟩; ring
    · have : (4 * u + 2) ^ 2 + 23 * (4 * v + 2) ^ 2 =
          16 * (u * (u + 1) + 23 * v * (v + 1) + 6) := by ring
      omega

private theorem isSquare_mod23_aux :
    ∀ r : Fin 23, r.val ≠ 0 →
      r.val ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
        ∃ s : Fin 23, r.val = (s.val * s.val) % 23 := by
  decide

private theorem isSquare_neg23_of_mod23 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ≠ 23)
    (hmod : p % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ)) :
    IsSquare (-23 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hr_lt : p % 23 < 23 := Nat.mod_lt p (by decide)
  have hr_ne0 : p % 23 ≠ 0 := by
    intro h0
    have hd : 23 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 23 hd with h1 | h23
    · omega
    · exact hp23 h23.symm
  have hsq23 : IsSquare ((p : ℤ) : ZMod 23) := by
    obtain ⟨s, hs⟩ := isSquare_mod23_aux ⟨p % 23, hr_lt⟩ hr_ne0 hmod
    refine ⟨(s.val : ZMod 23), ?_⟩
    have h1 : ((p : ℤ) : ZMod 23) = ((p % 23 : ℕ) : ZMod 23) := by
      push_cast; exact (ZMod.natCast_mod p 23).symm
    have h2 : ((p % 23 : ℕ) : ZMod 23) = (((s.val * s.val) % 23 : ℕ) : ZMod 23) :=
      congrArg (fun k : ℕ => (k : ZMod 23)) hs
    rw [h1, h2, ZMod.natCast_mod]
    push_cast
    rfl
  have hp_ne0_23 : ((p : ℤ) : ZMod 23) ≠ 0 := by
    intro h0
    have hd : 23 ∣ p := (ZMod.natCast_eq_zero_iff p 23).mp (by simpa using h0)
    exact hr_ne0 (Nat.mod_eq_zero_of_dvd hd)
  have hleg23 : legendreSym 23 (p : ℤ) = 1 :=
    (legendreSym.eq_one_iff 23 hp_ne0_23).mpr hsq23
  have hqr : legendreSym p (23 : ℤ) = (-1 : ℤ) ^ (23 / 2 * (p / 2)) * legendreSym 23 (p : ℤ) :=
    legendreSym.quadratic_reciprocity' (show (23 : ℕ) ≠ 2 by decide) hp2
  have hpow : (-1 : ℤ) ^ (23 / 2 * (p / 2)) = (-1 : ℤ) ^ (p / 2) := by
    have : 23 / 2 * (p / 2) = p / 2 + 2 * (5 * (p / 2)) := by omega
    rw [this, pow_add, pow_mul]
    norm_num
  have hleg_neg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · rw [if_neg (by omega), if_pos h4]
      have : Even (p / 2) := ⟨p / 4, by omega⟩
      exact this.neg_one_pow.symm
    · rw [if_neg (by omega), if_neg (by omega)]
      have : Odd (p / 2) := ⟨p / 4, by omega⟩
      exact this.neg_one_pow.symm
  have hleg_p23 : legendreSym p 23 = legendreSym p (-1) := by
    rw [hqr, hleg23, mul_one, hpow, hleg_neg1]
  have hleg_neg23 : legendreSym p (-23) = 1 := by
    have heq : (-23 : ℤ) = (-1) * 23 := by norm_num
    rw [heq, legendreSym.mul, hleg_p23, hleg_neg1, ← pow_add]
    have : Even (p / 2 + p / 2) := ⟨p / 2, by omega⟩
    exact this.neg_one_pow
  have hne0_p : ((-23 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ -23 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-23) p).mp h0
    have hd' : p ∣ 23 := by
      have : (p : ℤ) ∣ 23 := dvd_neg.mp hd
      exact_mod_cast this
    rcases (by decide : Nat.Prime 23).eq_one_or_self_of_dvd p hd' with h1 | h23
    · exact hp.ne_one h1
    · exact hp23 h23
  have hsq := (legendreSym.eq_one_iff p hne0_p).mp hleg_neg23
  simpa using hsq

private theorem exists_sqrt_neg23_odd (m : ℕ) (hm_odd : Odd m) (hm_sf : Squarefree m)
    (hgood : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 23 → p ∣ m →
      IsSquare (-23 : ZMod p)) :
    ∃ b : ℤ, (8 * m : ℤ) ∣ b ^ 2 + 23 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 1 with rfl | hne1
    · exact ⟨1, by norm_num⟩
    have hpos : 0 < m := by
      rcases hm_odd with ⟨k, rfl⟩; omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨q, rfl⟩ := hpm
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · rcases hm_odd with ⟨k, hk⟩; omega
      · exact Nat.odd_iff.mpr hodd
    have hp2 : p ≠ 2 := by
      rcases hp_odd with ⟨k, hk⟩; omega
    have hq_odd : Odd q := by
      rcases hm_odd with ⟨k, hk⟩
      have : q % 2 = 1 := by
        by_contra h
        have : 2 ∣ q := by omega
        have : 2 ∣ p * q := dvd_mul_of_dvd_right this p
        omega
      exact Nat.odd_iff.mpr this
    have hq_pos : 0 < q := by
      rcases hq_odd with ⟨k, rfl⟩; omega
    have hq_lt : q < p * q := by
      have hp1 : 1 < p := hp.one_lt
      nlinarith
    have hq_sf : Squarefree q := hm_sf.of_mul_right
    have hp_ndvd_q : ¬ p ∣ q := by
      intro hd
      have hsq : p * p ∣ p * q := Nat.mul_dvd_mul_left p hd
      exact hp.not_isUnit (hm_sf p hsq)
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hp_ndvd_q
    have hcop_p8 : Nat.Coprime p 8 := by
      have hp_ndvd2 : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      exact ((hp.coprime_iff_not_dvd).mpr hp_ndvd2).pow_right 3
    have hcop : Nat.Coprime p (8 * q) := hcop_p8.mul_right hcop_pq
    obtain ⟨b1, hb1⟩ := ih q hq_lt hq_odd hq_sf
      (fun r hr hr2 hr23 hrq => hgood r hr hr2 hr23 (dvd_mul_of_dvd_right hrq p))
    have hb2_ex : ∃ b2 : ℤ, (p : ℤ) ∣ b2 ^ 2 + 23 := by
      by_cases hp23 : p = 23
      · subst hp23; exact ⟨0, by norm_num⟩
      · have : NeZero p := ⟨hp.ne_zero⟩
        obtain ⟨r, hr⟩ := hgood p hp hp2 hp23 (dvd_mul_right p q)
        refine ⟨(r.val : ℤ), ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have : r * r = (-23 : ZMod p) := by simpa [sq] using hr.symm
        linear_combination this
    obtain ⟨b2, hb2⟩ := hb2_ex
    let n1 : ℕ := (b1 % (8 * q : ℤ)).toNat
    let n2 : ℕ := (b2 % (p : ℤ)).toNat
    let c := Nat.chineseRemainder hcop n2 n1
    refine ⟨(c.val : ℤ), ?_⟩
    have hdvd_p : (p : ℤ) ∣ (c.val : ℤ) ^ 2 + 23 := by
      have hc2 : (c.val : ℤ) ≡ (n2 : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast c.property.1
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hn2 : (n2 : ℤ) = b2 % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg b2 hp_ne)
      rw [hn2] at hc2
      have hmod_p : (c.val : ℤ) ≡ b2 [ZMOD (p : ℤ)] :=
        hc2.trans (Int.mod_modEq b2 (p : ℤ))
      have hsq_mod : (c.val : ℤ) ^ 2 + 23 ≡ b2 ^ 2 + 23 [ZMOD (p : ℤ)] :=
        (hmod_p.pow 2).add_right 23
      exact (Int.modEq_zero_iff_dvd.mp (hsq_mod.trans (Int.modEq_zero_iff_dvd.mpr hb2)))
    have hdvd_8q : (8 * q : ℤ) ∣ (c.val : ℤ) ^ 2 + 23 := by
      have hc1 : (c.val : ℤ) ≡ (n1 : ℤ) [ZMOD (8 * q : ℤ)] := by
        exact_mod_cast c.property.2
      have h8q_ne : (8 * q : ℤ) ≠ 0 := by
        have : (0 : ℤ) < q := by exact_mod_cast hq_pos
        omega
      have hn1 : (n1 : ℤ) = b1 % (8 * q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg b1 h8q_ne)
      rw [hn1] at hc1
      have hmod_8q : (c.val : ℤ) ≡ b1 [ZMOD (8 * q : ℤ)] :=
        hc1.trans (Int.mod_modEq b1 (8 * q : ℤ))
      have hsq_mod : (c.val : ℤ) ^ 2 + 23 ≡ b1 ^ 2 + 23 [ZMOD (8 * q : ℤ)] :=
        (hmod_8q.pow 2).add_right 23
      exact (Int.modEq_zero_iff_dvd.mp (hsq_mod.trans (Int.modEq_zero_iff_dvd.mpr hb1)))
    have hcop_z : IsCoprime (p : ℤ) (8 * q : ℤ) := by
      have h := Nat.isCoprime_iff_coprime.mpr hcop
      push_cast at h
      exact h
    have hmul : (p : ℤ) * (8 * q : ℤ) ∣ (c.val : ℤ) ^ 2 + 23 :=
      hcop_z.mul_dvd hdvd_p hdvd_8q
    have heq_mod : (8 * (p * q : ℕ) : ℤ) = (p : ℤ) * (8 * q : ℤ) := by push_cast; ring
    rwa [heq_mod]

private theorem gauss_reduce_23 (a b c m : ℤ) (ha : 0 < a)
    (hdisc : b ^ 2 - 4 * a * c = -23) (u v : ℤ)
    (hrep : a * u ^ 2 + b * u * v + c * v ^ 2 = m) :
    ∃ y z : ℤ, y ^ 2 + 23 * z ^ 2 = 16 * m := by
  induction hn : a.toNat using Nat.strong_induction_on generalizing a b c u v with
  | h k ih =>
    let q : ℤ := (b + a - 1) / (2 * a)
    let b' : ℤ := b - 2 * a * q
    let c' : ℤ := c - b * q + a * q ^ 2
    let u' : ℤ := u + q * v
    have h2a_pos : (0 : ℤ) < 2 * a := by omega
    have hdiv : (2 * a) * q + (b + a - 1) % (2 * a) = b + a - 1 := Int.mul_ediv_add_emod _ _
    have hr_nn : 0 ≤ (b + a - 1) % (2 * a) := Int.emod_nonneg _ (by omega)
    have hr_lt : (b + a - 1) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ h2a_pos
    have hb'_lo : -a < b' := by dsimp only [b']; omega
    have hb'_hi : b' ≤ a := by dsimp only [b']; omega
    have hdisc' : b' ^ 2 - 4 * a * c' = -23 := by
      dsimp only [b', c']; linear_combination hdisc
    have hc'_pos : 0 < c' := by nlinarith
    have hrep' : a * u' ^ 2 + b' * u' * v + c' * v ^ 2 = m := by
      dsimp only [b', c', u']; linear_combination hrep
    by_cases hlt : c' < a
    · have hc_nat : c'.toNat < k := by omega
      refine ih c'.toNat hc_nat c' (-b') a hc'_pos ?_ v (-u') ?_ rfl
      · linear_combination hdisc'
      · linear_combination hrep'
    · have hle : a ≤ c' := by omega
      have hb2_le : b' ^ 2 ≤ a ^ 2 := by nlinarith
      have ha_le2 : a ≤ 2 := by nlinarith
      have ha_cases : a = 1 ∨ a = 2 := by omega
      rcases ha_cases with rfl | rfl
      · have hb_cases : b' = 0 ∨ b' = 1 := by omega
        rcases hb_cases with hb0 | hb1
        · rw [hb0] at hdisc'; omega
        · rw [hb1] at hdisc' hrep'
          have hc6 : c' = 6 := by omega
          rw [hc6] at hrep'
          exact ⟨4 * u' + 2 * v, 2 * v, by linear_combination 16 * hrep'⟩
      · have hb_cases : b' = -1 ∨ b' = 0 ∨ b' = 1 ∨ b' = 2 := by omega
        rcases hb_cases with hbm1 | hb0 | hb1 | hb2
        · rw [hbm1] at hdisc' hrep'
          have hc3 : c' = 3 := by omega
          rw [hc3] at hrep'
          exact ⟨3 * u' + 5 * v, u' - v, by linear_combination 16 * hrep'⟩
        · rw [hb0] at hdisc'; omega
        · rw [hb1] at hdisc' hrep'
          have hc3 : c' = 3 := by omega
          rw [hc3] at hrep'
          exact ⟨3 * u' - 5 * v, u' + v, by linear_combination 16 * hrep'⟩
        · rw [hb2] at hdisc'; omega

private theorem norm23_criterion (m : ℕ)
    (hm : ∀ p : ℕ, p.Prime →
      p % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
        Even (m.factorization p)) :
    ∃ y z : ℕ, 16 ∣ y ^ 2 + 23 * z ^ 2 ∧ (y ^ 2 + 23 * z ^ 2) / 16 = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    by_cases hsf : Squarefree m
    · have hgood : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 23 → p ∣ m →
          IsSquare (-23 : ZMod p) := by
        intro p hp hp2 hp23 hpm
        apply isSquare_neg23_of_mod23 p hp hp2 hp23
        intro hmem
        have hev := hm p hp hmem
        have h1 : 1 ≤ m.factorization p := by
          exact Nat.Prime.factorization_pos_of_dvd hp hm0 hpm
        have hle1 : m.factorization p ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have h2 : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr hgt
          exact hp.not_isUnit (hsf p (by simpa [sq] using h2))
        have heq1 : m.factorization p = 1 := by omega
        rw [heq1] at hev
        obtain ⟨k, hk⟩ := hev; omega
      have hb_ex : ∃ b : ℤ, (4 * m : ℤ) ∣ b ^ 2 + 23 := by
        rcases Nat.even_or_odd m with hev | hodd
        · obtain ⟨q, rfl⟩ := hev
          have hq_odd : Odd q := by
            by_contra hno
            have h2q : 2 ∣ q := by
              rw [Nat.not_odd_iff_even] at hno; exact even_iff_two_dvd.mp hno
            have h4 : 2 * 2 ∣ q + q := by omega
            exact Nat.prime_two.not_isUnit (hsf 2 h4)
          have hq_sf : Squarefree q := by
            have : q + q = 2 * q := by omega
            rw [this] at hsf
            exact hsf.of_mul_right
          obtain ⟨b, hb⟩ := exists_sqrt_neg23_odd q hq_odd hq_sf
            (fun p hp hp2 hp23 hpq => hgood p hp hp2 hp23 (dvd_trans hpq ⟨2, by omega⟩))
          refine ⟨b, ?_⟩
          have : (4 * (q + q : ℕ) : ℤ) = (8 * q : ℤ) := by push_cast; ring
          rwa [this]
        · obtain ⟨b, hb⟩ := exists_sqrt_neg23_odd m hodd hsf hgood
          exact ⟨b, dvd_trans (by exact ⟨2, by ring⟩) hb⟩
      obtain ⟨b, c, hbc⟩ := hb_ex
      have hdisc : b ^ 2 - 4 * (m : ℤ) * c = -23 := by linarith
      obtain ⟨y, z, hyz⟩ := gauss_reduce_23 (m : ℤ) b c (m : ℤ)
        (by exact_mod_cast Nat.pos_of_ne_zero hm0) hdisc 1 0 (by ring)
      have hyz_nat : y.natAbs ^ 2 + 23 * z.natAbs ^ 2 = 16 * m := by
        zify; simpa [sq_abs] using hyz
      refine ⟨y.natAbs, z.natAbs, ⟨m, by linarith⟩, by omega⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hpp⟩ := hsf
      obtain ⟨m', rfl⟩ := hpp
      have hm'_ne0 : m' ≠ 0 := by intro h0; simp [h0] at hm0
      have hm'_lt : m' < p * p * m' := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpp4 : 4 ≤ p * p := by nlinarith
        have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero hm'_ne0
        nlinarith
      have hgood' : ∀ q : ℕ, q.Prime →
          q % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
            Even (m'.factorization q) := by
        intro q hq hmem
        have hev := hm q hq hmem
        have hfac : (p * p * m').factorization q = (p * p).factorization q + m'.factorization q := by
          rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hp.ne_zero) hm'_ne0, Finsupp.add_apply]
        have hpp_fac : (p * p).factorization q = 2 * p.factorization q := by
          rw [Nat.factorization_mul hp.ne_zero hp.ne_zero, Finsupp.add_apply]; omega
        rw [hfac, hpp_fac] at hev
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - p.factorization q, by omega⟩
      obtain ⟨y, z, hdvd, hdiv⟩ := ih m' hm'_lt hgood'
      have hyz' : y ^ 2 + 23 * z ^ 2 = 16 * m' := by
        have := Nat.mul_div_cancel' hdvd; omega
      have hmul : (p * y) ^ 2 + 23 * (p * z) ^ 2 = 16 * (p * p * m') := by
        calc (p * y) ^ 2 + 23 * (p * z) ^ 2 = p * p * (y ^ 2 + 23 * z ^ 2) := by ring
          _ = p * p * (16 * m') := by rw [hyz']
          _ = 16 * (p * p * m') := by ring
      exact ⟨p * y, p * z, ⟨p * p * m', by linarith⟩, by omega⟩

/-- Discriminant -23 prime-factorization criterion on (2000000, 1000000000]. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n → n ≤ 1000000000 →
    ∃ w x : ℕ, (w = 0 ∨ ∃ k : ℕ, w = 2 ^ k) ∧ w ^ 4 + x ^ 4 ≤ n ∧
      ∀ p : ℕ, p.Prime →
        p % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
          Even ((n - (w ^ 4 + x ^ 4)).factorization p)

/-- Discriminant -23 prime-factorization criterion above 1000000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    ∃ w x : ℕ, (w = 0 ∨ ∃ k : ℕ, w = 2 ^ k) ∧ w ^ 4 + x ^ 4 ≤ n ∧
      ∀ p : ℕ, p.Prime →
        p % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
          Even ((n - (w ^ 4 + x ^ 4)).factorization p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347827.main := by
  intro h1 h2 n
  apply pos_a_of_exists
  by_cases hle : n ≤ 2000000
  · exact checked n hle
  have hred : ∃ w x : ℕ, (w = 0 ∨ ∃ k : ℕ, w = 2 ^ k) ∧ w ^ 4 + x ^ 4 ≤ n ∧
      ∀ p : ℕ, p.Prime →
        p % 23 ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
          Even ((n - (w ^ 4 + x ^ 4)).factorization p) := by
    by_cases hmid : n ≤ 1000000000
    · exact h1 n (by omega) hmid
    · exact h2 n (by omega)
  obtain ⟨w, x, hw, hwx, hgood⟩ := hred
  obtain ⟨y, z, hdvd, hdiv⟩ := norm23_criterion (n - (w ^ 4 + x ^ 4)) hgood
  exact ⟨w, x, y, z, hw, hdvd, by omega⟩

end OMA.R_oeis_a347827_R1
