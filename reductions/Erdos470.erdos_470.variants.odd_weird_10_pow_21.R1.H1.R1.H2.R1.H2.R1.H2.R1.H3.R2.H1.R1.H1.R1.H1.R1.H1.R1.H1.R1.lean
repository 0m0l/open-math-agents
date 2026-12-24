import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
At valuation seven, a primitive abundant five-divisible candidate
excludes seven from the base because 945 is already abundant. The
smaller density threshold then gives a central interval. The remaining
four small excess values contradict divisibility by five.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct
ancestors. The other valuation-seven case remains a separate hypothesis.
-/

namespace OddWeirdValuationSevenInterval

open Finset

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega

private def centralBits (D : List ℕ) (L : ℕ) : Bool :=
  let total := ∑ d ∈ D.toFinset, d
  let bits := subsetBits D
  (List.range (total+1)).all fun u => !(decide (L ≤ u ∧ u+L ≤ total)) || bits.testBit u

theorem central_of_bits {D : List ℕ} {L : ℕ} (distinct : D.Nodup)
    (verified : centralBits D L = true) : central D.toFinset L := by
  intro u low high
  have listed : u ∈ List.range ((∑ d ∈ D.toFinset, d)+1) := List.mem_range.mpr (by omega)
  change ((List.range ((∑ d ∈ D.toFinset, d)+1)).all fun u =>
    !(decide (L ≤ u ∧ u+L ≤ ∑ d ∈ D.toFinset, d)) || (subsetBits D).testBit u) = true at verified
  have tested := List.all_eq_true.mp verified u listed
  exact represented_of_testBit distinct (by simpa only [low,high,and_self,decide_true,Bool.not_true,
    Bool.false_or] using tested)

private def dense (b lower upper : ℕ) : Prop :=
  ∀ x, lower ≤ x → x < upper → ∃ d, d ∣ b ∧ d ≤ x ∧ x < 2*d

theorem dense_mul {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) : dense (b*p) lower (upper*p) := by
  intro x low high
  by_cases first : x < upper
  · obtain ⟨d,dvd,le,lt⟩ := covered x low first
    exact ⟨d,dvd.trans (dvd_mul_right b p),le,lt⟩
  · have dividedLow : lower ≤ x/p :=
      (Nat.le_div_iff_mul_le positive).mpr (overlap.trans (Nat.le_of_not_gt first))
    have dividedHigh : x/p < upper := (Nat.div_lt_iff_lt_mul positive).mpr high
    obtain ⟨d,dvd,le,lt⟩ := covered (x/p) dividedLow dividedHigh
    refine ⟨d*p,mul_dvd_mul_right dvd p,?_,?_⟩
    · exact (Nat.mul_le_mul_right p le).trans (Nat.div_mul_le_self x p)
    · simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul positive).mp lt

theorem dense_pow {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) (e : ℕ) :
    dense (b*p^e) lower (upper*p^e) := by
  induction e with
  | zero => simpa using covered
  | succ e ih =>
    have wider : upper ≤ upper*p^e := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    simpa only [pow_succ, Nat.mul_assoc] using dense_mul ih positive (overlap.trans wider)

theorem dense_three_five {v : ℕ} (hv : 2 ≤ v) : dense (3^v*5) 3 (3^(v-1)*5) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hv
  have base : dense 45 3 15 := by
    intro x low high
    by_cases small : x < 5
    · exact ⟨3,by decide,low,by omega⟩
    · by_cases middle : x < 9
      · exact ⟨5,by decide,by omega,by omega⟩
      · exact ⟨9,by decide,by omega,by omega⟩
  have full := dense_pow base (p := 3) (by decide) (by decide) e
  have next : 2+e-1 = 1+e := by omega
  rw [next,pow_add,pow_add]
  norm_num [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at full ⊢
  convert full using 1
  ring

theorem dense_thirds_pow {b p : ℕ} (multiple : 3 ∣ b) (covered : dense b 3 (b/3))
    (positive : 0 < p) (fits : 9*p ≤ b) (e : ℕ) : dense (b*p^e) 3 (b*p^e/3) := by
  have overlap : 3*p ≤ b/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  have factor : (b/3)*p^e = b*p^e/3 := by
    obtain ⟨k,rfl⟩ := multiple
    simp only [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simpa only [factor] using dense_pow covered positive overlap e

theorem fit_of_cap {b p k N : ℕ} (positive : 0 < b) (power : k ≠ 0)
    (cap : b*p^k < N) (scale : 9^k*N ≤ b^(k+1)) : 9*p ≤ b := by
  by_contra! tooLarge
  have less : b^(k+1) < 9^k*(b*p^k) := by
    calc
      b^(k+1) = b*b^k := pow_succ' b k
      _ < b*(9*p)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left tooLarge power) positive
      _ = 9^k*(b*p^k) := by rw [mul_pow]; ac_rfl
  have final := Nat.mul_lt_mul_of_pos_left cap (pow_pos (by decide : 0 < (9:ℕ)) k)
  exact (not_lt_of_ge scale) (less.trans final)

theorem dense_next {b lower upper previous next : ℕ} (covered : dense b lower upper)
    (low : lower ≤ previous) (order : previous < next) (high : next ≤ upper)
    (adjacent : ∀ d, d ∣ b → d < next → d ≤ previous) : next ≤ 2*previous := by
  obtain ⟨d,dvd,before,after⟩ := covered (next-1) (by omega) (by omega)
  have below := adjacent d dvd (by omega)
  omega

/-- The two translates of the central interval overlap or are adjacent. -/
theorem insert_central {D : Finset ℕ} {d L : ℕ} (fresh : d ∉ D)
    (overlap : d + 2*L ≤ (∑ e ∈ D, e) + 1) (cover : central D L) :
    central (insert d D) L := by
  intro u low high
  rw [sum_insert fresh] at high
  by_cases inside : u + L ≤ ∑ e ∈ D, e
  · obtain ⟨S, sub, total⟩ := cover u low inside
    exact ⟨S, sub.trans (subset_insert d D),total⟩
  · have lower : L ≤ u - d := by omega
    have upper : u - d + L ≤ ∑ e ∈ D, e := by omega
    obtain ⟨S, sub, total⟩ := cover (u-d) lower upper
    have freshS : d ∉ S := fun h => fresh (sub h)
    refine ⟨insert d S, insert_subset_insert d sub, ?_⟩
    rw [sum_insert freshS, total]
    omega

private def appendFits (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | S, d :: rest => d + 2*L ≤ S+1 ∧ appendFits L (S+d) rest

theorem append_central {D : Finset ℕ} {L : ℕ} {tail : List ℕ}
    (cover : central D L) (different : tail.Nodup) (new : ∀ d ∈ tail, d ∉ D)
    (fits : appendFits L (∑ e ∈ D,e) tail) : central (D ∪ tail.toFinset) L := by
  induction tail generalizing D with
  | nil => simpa using cover
  | cons d rest ih =>
    have fresh := new d (by simp)
    obtain ⟨notRest, nodupRest⟩ := List.nodup_cons.mp different
    have newRest : ∀ e ∈ rest, e ∉ insert d D := by
      intro e he inside
      rcases mem_insert.mp inside with eq | inside
      · exact notRest (eq ▸ he)
      · exact new e (by simp [he]) inside
    have expanded := insert_central fresh fits.1 cover
    have fitsRest : appendFits L (∑ e ∈ insert d D,e) rest := by
      simpa only [sum_insert fresh,add_comm] using fits.2
    have joined := ih expanded nodupRest newRest fitsRest
    simpa only [List.toFinset_cons, union_insert, insert_union] using joined

/-- Extend a seed by adding the least missing proper divisor at each step. -/
theorem central_of_dense {b lower upper L : ℕ} (covered : dense b lower upper)
    (properUpper : ∀ d ∈ b.properDivisors, d ≤ upper) (upperProper : upper ≤ b)
    {D : Finset ℕ} {top : ℕ} (sub : D ⊆ b.properDivisors) (low : lower ≤ top)
    (coversTop : ∀ d ∈ D, d ≤ top) (width : 2*top+2*L ≤ (∑ e ∈ D, e)+1)
    (cover : central D L) : central b.properDivisors L := by
  generalize sizeEq : (b.properDivisors \ D).card = size
  induction size using Nat.strong_induction_on generalizing D top with
  | h size ih =>
    let missing := b.properDivisors \ D
    by_cases nonempty : missing.Nonempty
    · let d := missing.min' nonempty
      have hd : d ∈ missing := min'_mem missing nonempty
      obtain ⟨proper,fresh⟩ := mem_sdiff.mp hd
      have nextFits : d ≤ 2*top := by
        by_cases small : d ≤ top
        · omega
        · obtain ⟨e,dvd,before,after⟩ := covered (d-1) (by omega)
            (by have := properUpper d proper; omega)
          have eProper : e ∈ b.properDivisors := Nat.mem_properDivisors.mpr
            ⟨dvd,by have := properUpper d proper; omega⟩
          have eIn : e ∈ D := by
            by_contra absent
            have eMissing : e ∈ missing := mem_sdiff.mpr ⟨eProper,absent⟩
            have le := min'_le missing e eMissing
            change d ≤ e at le
            omega
          have le := coversTop e eIn
          omega
      have extended := insert_central fresh (by omega) cover
      have remains : b.properDivisors \ insert d D = missing.erase d := by
        ext e
        simp only [missing,mem_sdiff,mem_insert,not_or,mem_erase]
        tauto
      have decreases : (b.properDivisors \ insert d D).card < size := by
        rw [remains, ← sizeEq]
        exact card_erase_lt_of_mem hd
      apply ih _ decreases (D:=insert d D) (top:=max d top)
      · exact insert_subset proper sub
      · exact low.trans (le_max_right _ _)
      · intro e he
        rcases mem_insert.mp he with rfl | existing
        · exact le_max_left _ _
        · exact (coversTop _ existing).trans (le_max_right _ _)
      · rw [sum_insert fresh]
        rcases le_total d top with smaller | larger
        · rw [max_eq_right smaller]
          omega
        · rw [max_eq_left larger]
          omega
      · exact extended
      · rfl
    · have eq : D = b.properDivisors := by
        refine Subset.antisymm sub ?_
        intro e he
        by_contra absent
        exact nonempty ⟨e,mem_sdiff.mpr ⟨he,absent⟩⟩
      simpa only [eq] using cover

/-- A central interval and zero give the required predecessor at every position below the total. -/
theorem central_gap {D : Finset ℕ} {L k : ℕ} (cover : central D L)
    (wide : 2*L ≤ ∑ d ∈ D, d) (hk : k < ∑ d ∈ D, d) :
    ∃ i, represented D i ∧ i ≤ k ∧ k < i + (L+1) := by
  by_cases low : k < L
  · exact ⟨0,⟨∅,empty_subset _,sum_empty⟩,by omega,by omega⟩
  · let P := ∑ d ∈ D, d
    change 2*L ≤ P at wide
    change k < P at hk
    let i := min k (P-L)
    have lower : L ≤ i := le_min (by omega) (by omega)
    have ile : i ≤ k := min_le_left _ _
    have cap : i ≤ P-L := min_le_right _ _
    refine ⟨i,cover i lower (by change i+L ≤ P; omega),ile,?_⟩
    by_cases inRange : k ≤ P-L
    · rw [show i = k from min_eq_left inRange]
      omega
    · rw [show i = P-L from min_eq_right (by omega)]
      omega

private def representedInt (D : Finset ℕ) (u : ℤ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, (d : ℤ) = u

private theorem cast_represented {D : Finset ℕ} {u : ℕ} (h : represented D u) :
    representedInt D u := by
  obtain ⟨S,sub,sumEq⟩ := h
  exact ⟨S,sub,by rw [← Nat.cast_sum,sumEq]⟩

theorem central_int {D : Finset ℕ} {L : ℕ} (cover : central D L) {y : ℤ}
    (low : (L : ℤ) ≤ y) (high : y ≤ (∑ e ∈ D, (e : ℤ)) - L) : representedInt D y := by
  have yNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have lowNat : L ≤ y.toNat := by exact_mod_cast (show (L : ℤ) ≤ y.toNat by rwa [yNat])
  have highNat : y.toNat + L ≤ ∑ e ∈ D, e := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (y.toNat : ℤ) + L ≤ ((∑ e ∈ D, e : ℕ) : ℤ) by
      rw [yNat]
      omega)
  simpa only [yNat] using cast_represented (cover y.toNat lowNat highNat)

theorem gap_int {D : Finset ℕ} {L : ℕ} (cover : central D L) (width : 2*L ≤ ∑ d ∈ D, d)
    {k : ℤ} (zero : 0 ≤ k) (high : k < ∑ d ∈ D, (d : ℤ)) :
    ∃ i : ℤ, representedInt D i ∧ k-(L+1 : ℤ) < i ∧ i ≤ k := by
  have kNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg zero
  have smaller : k.toNat < ∑ d ∈ D, d := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (k.toNat : ℤ) < ((∑ d ∈ D, d : ℕ) : ℤ) by rwa [kNat])
  obtain ⟨i,represented,below,above⟩ := central_gap cover width smaller
  refine ⟨i,cast_represented represented,?_,?_⟩
  · have translated : (k.toNat : ℤ) < (i : ℤ) + (L+1 : ℤ) := by exact_mod_cast above
    rw [kNat] at translated
    omega
  · rw [← kNat]
    exact_mod_cast below

theorem excess_small_of_center {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (size : 2004078 ≤ ∑ d ∈ D, d) (marginLow : 1 ≤ L) (marginHigh : L ≤ 315) (cover : central D L)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < 315 ∧ G < 315 := by
  have left : 2*(L+1)+1 ≤ 633 := by omega
  have right : 2*L+8*(L+1)+8 ≤ 3166 := by omega
  have sizeNat : (2*(L+1)+1)*(2*L+8*(L+1)+8) ≤ ∑ d ∈ D, d :=
    (Nat.mul_le_mul left right).trans size
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d ∈ D, (d : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sizeNat
  have width : 2*L ≤ ∑ d ∈ D, d := by omega
  have bound := remaining L ((L:ℤ)+1) (by exact_mod_cast marginLow) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)
  have upper : (L:ℤ) ≤ 315 := by exact_mod_cast marginHigh
  exact ⟨bound.1.trans_le upper,bound.2.trans_le upper⟩

private structure CentralSeed where
  prime : ℕ
  margin : ℕ
  top : ℕ
  divisors : List ℕ

private def validSeed (s : CentralSeed) : Bool :=
  decide s.divisors.Nodup &&
  decide (1 ≤ s.margin ∧ s.margin ≤ 315 ∧ 3 ≤ s.top ∧ s.top ≤ 729 ∧ s.top ∈ s.divisors) &&
  decide (∀ d ∈ s.divisors, d ∣ 3^7*5*s.prime ∧ d ≤ s.top) &&
  decide (2*s.top + 2*s.margin ≤ (∑ d ∈ s.divisors.toFinset, d)+1) &&
  centralBits s.divisors s.margin

private def seedData : List CentralSeed := [
  ⟨7, 3, 9, [1, 3, 5, 7, 9]⟩,
  ⟨11, 23, 45, [1, 3, 5, 9, 11, 15, 27, 33, 45]⟩,
  ⟨13, 12, 39, [1, 3, 5, 9, 13, 15, 27, 39]⟩,
  ⟨17, 12, 27, [1, 3, 5, 9, 15, 17, 27]⟩,
  ⟨19, 27, 57, [1, 3, 5, 9, 15, 19, 27, 45, 57]⟩,
  ⟨23, 35, 81, [1, 3, 5, 9, 15, 23, 27, 45, 69, 81]⟩,
  ⟨29, 68, 135, [1, 3, 5, 9, 15, 27, 29, 45, 81, 87, 135]⟩,
  ⟨31, 39, 93, [1, 3, 5, 9, 15, 27, 31, 45, 81, 93]⟩,
  ⟨37, 72, 135, [1, 3, 5, 9, 15, 27, 37, 45, 81, 111, 135]⟩,
  ⟨41, 80, 135, [1, 3, 5, 9, 15, 27, 41, 45, 81, 123, 135]⟩,
  ⟨43, 39, 129, [1, 3, 5, 9, 15, 27, 43, 45, 81, 129]⟩,
  ⟨47, 39, 135, [1, 3, 5, 9, 15, 27, 45, 47, 81, 135]⟩,
  ⟨53, 80, 159, [1, 3, 5, 9, 15, 27, 45, 53, 81, 135, 159]⟩,
  ⟨59, 39, 81, [1, 3, 5, 9, 15, 27, 45, 59, 81]⟩,
  ⟨61, 84, 183, [1, 3, 5, 9, 15, 27, 45, 61, 81, 135, 183]⟩,
  ⟨67, 39, 81, [1, 3, 5, 9, 15, 27, 45, 67, 81]⟩,
  ⟨71, 68, 213, [1, 3, 5, 9, 15, 27, 45, 71, 81, 135, 213]⟩,
  ⟨73, 108, 243, [1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219, 243]⟩,
  ⟨79, 72, 237, [1, 3, 5, 9, 15, 27, 45, 79, 81, 135, 237]⟩,
  ⟨83, 203, 405, [1, 3, 5, 9, 15, 27, 45, 81, 83, 135, 243, 249, 405]⟩,
  ⟨89, 116, 267, [1, 3, 5, 9, 15, 27, 45, 81, 89, 135, 243, 267]⟩,
  ⟨97, 120, 291, [1, 3, 5, 9, 15, 27, 45, 81, 97, 135, 243, 291]⟩,
  ⟨101, 104, 303, [1, 3, 5, 9, 15, 27, 45, 81, 101, 135, 243, 303]⟩,
  ⟨103, 219, 405, [1, 3, 5, 9, 15, 27, 45, 81, 103, 135, 243, 309, 405]⟩,
  ⟨107, 215, 405, [1, 3, 5, 9, 15, 27, 45, 81, 107, 135, 243, 321, 405]⟩,
  ⟨109, 108, 327, [1, 3, 5, 9, 15, 27, 45, 81, 109, 135, 243, 327]⟩,
  ⟨113, 116, 339, [1, 3, 5, 9, 15, 27, 45, 81, 113, 135, 243, 339]⟩,
  ⟨127, 243, 405, [1, 3, 5, 9, 15, 27, 45, 81, 127, 135, 243, 381, 405]⟩,
  ⟨131, 251, 405, [1, 3, 5, 9, 15, 27, 45, 81, 131, 135, 243, 393, 405]⟩,
  ⟨137, 120, 405, [1, 3, 5, 9, 15, 27, 45, 81, 135, 137, 243, 405]⟩,
  ⟨139, 255, 417, [1, 3, 5, 9, 15, 27, 45, 81, 135, 139, 243, 405, 417]⟩,
  ⟨149, 120, 405, [1, 3, 5, 9, 15, 27, 45, 81, 135, 149, 243, 405]⟩,
  ⟨151, 255, 453, [1, 3, 5, 9, 15, 27, 45, 81, 135, 151, 243, 405, 453]⟩,
  ⟨157, 120, 405, [1, 3, 5, 9, 15, 27, 45, 81, 135, 157, 243, 405]⟩,
  ⟨163, 243, 489, [1, 3, 5, 9, 15, 27, 45, 81, 135, 163, 243, 405, 489]⟩,
  ⟨167, 251, 501, [1, 3, 5, 9, 15, 27, 45, 81, 135, 167, 243, 405, 501]⟩,
  ⟨173, 120, 243, [1, 3, 5, 9, 15, 27, 45, 81, 135, 173, 243]⟩,
  ⟨179, 251, 537, [1, 3, 5, 9, 15, 27, 45, 81, 135, 179, 243, 405, 537]⟩,
  ⟨181, 120, 243, [1, 3, 5, 9, 15, 27, 45, 81, 135, 181, 243]⟩,
  ⟨191, 311, 729, [1, 3, 5, 9, 15, 27, 45, 81, 135, 191, 243, 405, 573, 729]⟩,
  ⟨193, 120, 243, [1, 3, 5, 9, 15, 27, 45, 81, 135, 193, 243]⟩,
  ⟨197, 120, 243, [1, 3, 5, 9, 15, 27, 45, 81, 135, 197, 243]⟩,
  ⟨199, 315, 729, [1, 3, 5, 9, 15, 27, 45, 81, 135, 199, 243, 405, 597, 729]⟩
]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_seed_rows : seedData.all validSeed = true := by decide +kernel

private def coveredPrime (p : ℕ) : Bool :=
  !(decide (7 ≤ p ∧ p.Prime)) || decide (p ∈ seedData.map CentralSeed.prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_primes_covered : (List.range 200).all coveredPrime = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Every small second prime has a seed large enough to start the dense-divisor extension. -/
theorem small_seed {p : ℕ} (prime : p.Prime) (lower : 7 ≤ p) (upper : p ≤ 199) :
    ∃ (L top : ℕ) (D : Finset ℕ), 1 ≤ L ∧ L ≤ 315 ∧ 3 ≤ top ∧ top ≤ 729 ∧ top ∈ D ∧
      (∀ d ∈ D, d ∣ 3^7*5*p ∧ d ≤ top) ∧
      2*top + 2*L ≤ (∑ d ∈ D, d)+1 ∧ central D L := by
  have listed : p ∈ List.range 200 := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp all_primes_covered p listed
  have membership : p ∈ seedData.map CentralSeed.prime := by
    simpa [coveredPrime, lower, prime] using checked
  obtain ⟨seed, inside, eq⟩ := List.mem_map.mp membership
  have verified := List.all_eq_true.mp all_seed_rows seed inside
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨⟨distinct,bounds⟩,divides⟩,width⟩,cover⟩ := verified
  obtain ⟨lo,hi,topLo,topHi,topMem⟩ := bounds
  refine ⟨seed.margin, seed.top, seed.divisors.toFinset,lo,hi,topLo,topHi,
    List.mem_toFinset.mpr topMem,?_,width,central_of_bits distinct cover⟩
  intro d hd
  simpa only [eq] using divides d (List.mem_toFinset.mp hd)

private theorem odd_proper_le_third {b d : ℕ} (odd : Odd b) (hd : d ∈ b.properDivisors) :
    d ≤ b/3 := by
  obtain ⟨⟨k,product⟩,smaller⟩ := Nat.mem_properDivisors.mp hd
  have oddK : Odd k := (Nat.odd_mul.mp (by simpa only [product] using odd)).2
  have largeK : 3 ≤ k := by
    obtain ⟨m,hm⟩ := oddK
    by_contra! h
    have one : k = 1 := by omega
    simp [product,one] at smaller
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [product]
  exact Nat.mul_le_mul_left d largeK

theorem central_seeded {b p : ℕ} (odd : Odd b) (large : 729 < b) (covered : dense b 3 (b/3))
    (prime : p.Prime) (lower : 7 ≤ p) (upper : p ≤ 199) (divides : 3^7*5*p ∣ b) :
    ∃ L, 1 ≤ L ∧ L ≤ 315 ∧ central b.properDivisors L := by
  obtain ⟨L,top,D,lo,hi,topLo,topHi,_,seedDiv,width,center⟩ := small_seed prime lower upper
  have small : D ⊆ b.properDivisors := by
    intro d hd
    obtain ⟨dvd,le⟩ := seedDiv d hd
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans divides,lt_of_le_of_lt (le.trans topHi) large⟩
  refine ⟨L,lo,hi,?_⟩
  exact central_of_dense covered (fun d hd => odd_proper_le_third odd hd) (Nat.div_le_self _ _)
    small topLo (fun d hd => (seedDiv d hd).2) width center

private def powerProduct (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun x => x.1 ^ x.2).prod

private theorem product_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    powerProduct (x :: xs) = x.1^x.2 * powerProduct xs := rfl

private theorem product_positive {xs : List (ℕ × ℕ)} (positive : ∀ x ∈ xs, 0 < x.1) :
    0 < powerProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [product_cons]
    exact Nat.mul_pos (pow_pos (positive x (by simp)) _) (ih fun y hy => positive y (by simp [hy]))

private def validFactors (q : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ xs, 11 ≤ x.1 ∧ x.1 ≤ q ∧ 1 ≤ x.2

private theorem dense_later {xs : List (ℕ × ℕ)} {m q j : ℕ}
    (valid : validFactors q xs) (lower : 3^7*5*11^2 ≤ m)
    (multiple : 3 ∣ m) (covered : dense m 3 (m/3))
    (bound : m*powerProduct xs*q^(j+2) < 10^21) :
    dense (m*powerProduct xs) 3 (m*powerProduct xs/3) := by
  induction xs generalizing m with
  | nil => simpa [powerProduct] using covered
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    have h := valid (p,a) (by simp)
    have remaining : validFactors q xs := fun x hx => valid x (by simp [hx])
    have restPositive : 0 < powerProduct xs := product_positive fun x hx => by
      have h := (remaining x hx).1
      omega
    have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 11) h.1
    have mp : 0 < m := lt_of_lt_of_le (by decide) lower
    have first : p ≤ p^a := Nat.le_pow (by exact h.2.2)
    have next : p^2 ≤ q^(j+2) :=
      (Nat.pow_le_pow_left h.2.1 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have product : p^3 ≤ powerProduct ((p,a)::xs)*q^(j+2) := by
      rw [product_cons,show p^3 = p*p^2 by ring]
      exact Nat.mul_le_mul (first.trans (Nat.le_mul_of_pos_right _ restPositive)) next
    have capped : m*p^3 < 10^21 := (Nat.mul_le_mul_left m product).trans_lt (by
      simpa only [Nat.mul_assoc] using bound)
    have scale : 9^3*10^21 ≤ m^(3+1) :=
      (by decide : 9^3*10^21 ≤ (3^7*5*11^2 : ℕ)^(3+1)).trans (Nat.pow_le_pow_left lower _)
    have fits := fit_of_cap mp (by decide : 3 ≠ 0) capped scale
    have more := dense_thirds_pow multiple covered hp fits a
    have copied : 3 ∣ m*p^a := Nat.dvd_mul_right_of_dvd multiple _
    have larger : 3^7*5*11^2 ≤ m*p^a := lower.trans (Nat.le_mul_of_pos_right m (pow_pos hp a))
    have nextBound : m*p^a*powerProduct xs*q^(j+2) < 10^21 := by
      simpa only [product_cons,Nat.mul_assoc] using bound
    simpa only [product_cons,Nat.mul_assoc] using ih remaining larger copied more nextBound

theorem dense_after_second {xs : List (ℕ × ℕ)} {m q j : ℕ}
    (valid : validFactors q xs) (ordered : xs.Pairwise (fun p r => p.1 ≤ r.1)) (enough : 2 ≤ xs.length)
    (lower : 3^7*5*11 ≤ m) (multiple : 3 ∣ m) (covered : dense m 3 (m/3))
    (bound : m*powerProduct xs*q^(j+2) < 10^21) :
    dense (m*powerProduct xs) 3 (m*powerProduct xs/3) := by
  cases xs with
  | nil => simp at enough
  | cons x xs =>
    cases xs with
    | nil => simp at enough
    | cons y ys =>
      rcases x with ⟨p,a⟩
      rcases y with ⟨r,c⟩
      have hp := valid (p,a) (by simp)
      have hr := valid (r,c) (by simp)
      have later : validFactors q ((r,c)::ys) := fun z hz => valid z (by simp [hz])
      have order : p ≤ r := (List.pairwise_cons.mp ordered).1 (r,c) (by simp)
      have restPositive : 0 < powerProduct ys := product_positive fun x hx => by
        have h := (valid x (by simp [hx])).1
        omega
      have positive : 0 < p := lt_of_lt_of_le (by decide : 0 < 11) hp.1
      have mp : 0 < m := lt_of_lt_of_le (by decide) lower
      have first : p ≤ p^a := Nat.le_pow (by exact hp.2.2)
      have second : p ≤ r^c := order.trans (Nat.le_pow (by exact hr.2.2))
      have last : p^2 ≤ q^(j+2) :=
        (Nat.pow_le_pow_left hp.2.1 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have product : p^4 ≤ powerProduct ((p,a)::(r,c)::ys)*q^(j+2) := by
        rw [product_cons, product_cons, show p^4 = p*(p*p^2) by ring]
        simpa only [Nat.mul_assoc] using
          Nat.mul_le_mul (Nat.mul_le_mul first (second.trans (Nat.le_mul_of_pos_right _ restPositive))) last
      have capped : m*p^4 < 10^21 := (Nat.mul_le_mul_left m product).trans_lt (by
        simpa only [Nat.mul_assoc] using bound)
      have scale : 9^4*10^21 ≤ m^(4+1) :=
        (by decide : 9^4*10^21 ≤ (3^7*5*11 : ℕ)^(4+1)).trans (Nat.pow_le_pow_left lower _)
      have fits := fit_of_cap mp (by decide : 4 ≠ 0) capped scale
      have more := dense_thirds_pow multiple covered positive fits a
      have copied : 3 ∣ m*p^a := Nat.dvd_mul_right_of_dvd multiple _
      have factor : 11 ≤ p^a := hp.1.trans first
      have larger : 3^7*5*11^2 ≤ m*p^a := by
        simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul lower factor
      have nextBound : m*p^a*powerProduct ((r,c)::ys)*q^(j+2) < 10^21 := by
        simpa only [product_cons,Nat.mul_assoc] using bound
      simpa only [product_cons,Nat.mul_assoc] using dense_later later larger copied more nextBound

theorem second_prime_bound {p k : ℕ} (count : k ≤ 12)
    (abundant : (2:ℚ) < (15/8)*((p:ℚ)/((p:ℚ)-1))^k) : p ≤ 199 := by
  by_contra! big
  have size : (199:ℚ) ≤ p := by exact_mod_cast big.le
  have positive : 0 < (p:ℚ)-1 := by linarith
  have ratio : (p:ℚ)/((p:ℚ)-1) ≤ 199/198 := by
    rw [div_le_div_iff₀ positive (by norm_num : (0:ℚ)<198)]
    linarith
  have power : ((p:ℚ)/((p:ℚ)-1))^k ≤ ((199:ℚ)/198)^12 :=
    (pow_le_pow_left₀ (div_nonneg (by positivity) positive.le) ratio k).trans
      (pow_le_pow_right₀ (by norm_num) count)
  have total := mul_le_mul_of_nonneg_left power (by norm_num : (0:ℚ) ≤ 15/8)
  have bounded : (15:ℚ)/8*(199/198)^12 ≤ 2 := by norm_num
  exact (not_lt_of_ge (total.trans bounded)) abundant

theorem dense_first_two {v k p a : ℕ} (value : 7 ≤ v) (five : 1 ≤ k)
    (primeLo : 11 ≤ p) (primeHi : p ≤ 199) (exponent : 1 ≤ a) :
    let m := 3^v*5^k*p^a
    dense m 3 (m/3) ∧ 3^7*5*11 ≤ m ∧ 3 ∣ m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le five
  have base := dense_three_five (v:=v) (by omega)
  have powThree : 3^7 ≤ 3^v := Nat.pow_le_pow_right (by decide) value
  have multiply : 3 ∣ 3^v*5 := Nat.dvd_mul_right_of_dvd (dvd_pow_self 3 (by omega)) _
  have same : 3^v*5/3 = 3^(v-1)*5 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ v)
    simp only [hw, Nat.add_sub_cancel, pow_succ', Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have denseBase : dense (3^v*5) 3 (3^v*5/3) := by simpa only [same] using base
  have fitsFive : 9*5 ≤ 3^v*5 := (by decide : 9*5 ≤ 3^7*5).trans (Nat.mul_le_mul_right _ powThree)
  have denseFive := dense_thirds_pow multiply denseBase (by decide : 0 < 5) fitsFive t
  have powFive : 5 ≤ 5^(1+t) := Nat.le_pow (by omega)
  have start : 3^7*5 ≤ 3^v*5^(1+t) := Nat.mul_le_mul powThree powFive
  have fitsSecond : 9*p ≤ 3^v*5^(1+t) :=
    (Nat.mul_le_mul_left 9 primeHi).trans ((by decide : 9*199 ≤ 3^7*5).trans start)
  have threeDiv : 3 ∣ 3^v*5^(1+t) := Nat.dvd_mul_right_of_dvd (dvd_pow_self 3 (by omega)) _
  have first : dense (3^v*5^(1+t)) 3 (3^v*5^(1+t)/3) :=
    by simpa only [pow_add,pow_one,Nat.mul_assoc] using denseFive
  have positive : 0 < p := lt_of_lt_of_le (by decide : 0<11) primeLo
  have total := dense_thirds_pow threeDiv first positive fitsSecond a
  exact ⟨total,Nat.mul_le_mul start (primeLo.trans (Nat.le_pow exponent)),
    Nat.dvd_mul_right_of_dvd threeDiv _⟩

end OddWeirdValuationSevenInterval


namespace OddWeirdValuationSevenCoordinates

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

private def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem


end OddWeirdValuationSevenCoordinates

namespace OddWeirdValuationSevenCoordinates

open Finset

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

private def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

private def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdValuationSevenCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdValuationSevenCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdValuationSevenCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdValuationSevenCoordinates

namespace OddWeirdValuationSevenCoordinates
open Finset
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdValuationSevenCoordinates

namespace OddWeirdValuationSevenCoordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddWeirdValuationSevenCoordinates



namespace OddWeirdValuationSevenInterval

open OddWeirdValuationSevenCoordinates Finset

private theorem product_eq_number (xs : Coordinates) : powerProduct xs = number xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [product_cons,number_cons,ih]

private theorem index_list_bound {xs : Coordinates} (large : ∀ x ∈ xs, 199 ≤ x.1) :
    (xs.map fun x => index x.1 x.2).prod ≤ ((199:ℚ)/198)^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have xLarge := large x (by simp)
    have xLe : index x.1 x.2 ≤ (199:ℚ)/198 :=
      (index_le_limitingIndex (by omega)).trans (by
        have h := limitingIndex_antitone (p:=199) (by decide) xLarge
        norm_num [limitingIndex] at h
        exact h)
    have tail := ih (fun y hy => large y (by simp [hy]))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul xLe tail (coordinate_prod_nonneg xs) (by norm_num)

private theorem last_repeated_at_end (xs : Coordinates) (q j : ℕ) :
    LastRepeated (xs ++ [(q,j+2)]) := by
  induction xs with
  | nil => simp [LastRepeated]
  | cons x xs ih =>
    cases xs with
    | nil => simp [LastRepeated]
    | cons y ys => simpa [LastRepeated] using ih

theorem factorized_center (xs : Coordinates) {v k p a q j : ℕ}
    (value : 7 ≤ v) (five : 1 ≤ k) (pLo : 11 ≤ p) (exponent : 1 ≤ a)
    (enough : 2 ≤ xs.length)
    (expPositive : ∀ x ∈ xs, 1 ≤ x.2)
    (allOdd : ∀ x ∈ (p,a)::(xs ++ [(q,j+2)]), Odd x.1)
    (whole : PrimeCoordinates ((3,v)::(5,k)::(p,a)::(xs ++ [(q,j+2)])))
    (oddB : Odd (3^v*5^k*p^a*number xs))
    (abundant : (3^v*5^k*p^a*number xs*q^(j+2)).Abundant)
    (bound : 3^v*5^k*p^a*number xs*q^(j+2) < 10^21) :
    ∃ L, 1 ≤ L ∧ L ≤ 315 ∧ central (3^v*5^k*p^a*number xs).properDivisors L := by
  let rest : Coordinates := (p,a)::(xs ++ [(q,j+2)])
  let tail : Coordinates := (5,k)::rest
  have valid : PrimeCoordinates ((3,v)::tail) := whole
  have tailOrder := (List.pairwise_cons.mp valid.2).2
  have restOrder := (List.pairwise_cons.mp tailOrder).2
  have afterP := (List.pairwise_cons.mp restOrder).1
  have afterOrder := (List.pairwise_cons.mp restOrder).2
  have tailFits : TailFits 5 tail := tailFits_of_sorted (by decide) (by
      intro x hx
      rcases List.mem_cons.mp hx with equal | hrest
      · simp [equal]
      · rcases List.mem_cons.mp hrest with equal | hafter
        · simpa [equal] using (show 5 ≤ p by omega)
        · exact (show 5 ≤ p by omega).trans (afterP x hafter).le) (by
      intro x hx
      have prime := valid.1 x (by simp [hx])
      rcases List.mem_cons.mp hx with equal | hrest
      · simp [equal,show Odd (5:ℕ) by decide,show Nat.Prime 5 by decide]
        omega
      · refine ⟨prime,allOdd x hrest,?_⟩
        rcases List.mem_cons.mp hrest with equal | hafter
        · simpa [equal] using (show 0 < a by omega)
        · rcases List.mem_append.mp hafter with hx | hq
          · exact expPositive x hx
          · simp at hq
            simp [hq]) tailOrder
  have repeatTail : LastRepeated tail := by
    simpa [tail,rest] using last_repeated_at_end ((5,k)::(p,a)::xs) q j
  have totalEq : number ((3,v)::tail) = 3^v*5^k*p^a*number xs*q^(j+2) := by
    simp [tail,rest,number,Nat.mul_assoc]
  have tailCap : number tail < 457247370827617742 := by
    have cap : 3^v*number tail < 10^21 := by
      rw [← totalEq] at bound
      simpa only [number_cons] using bound
    have lessBase : 3^7*number tail < 10^21 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) value)).trans_lt cap
    omega
  have tailCount : tail.length ≤ 13 := by
    by_contra! beyond
    have minimum : 457247370827617742 ≤ tailMinimum 5 14 := by decide +kernel
    have more := tailMinimum_mono_length (p:=5) (by decide) beyond
    exact tailCap.not_ge (minimum.trans (more.trans (tailMinimum_le_number tailFits repeatTail)))
  have restCount : rest.length ≤ 12 := by
    simp only [tail,List.length_cons] at tailCount
    omega
  have pHi : p ≤ 199 := by
    by_contra! big
    have allLarge : ∀ x ∈ rest, 199 ≤ x.1 := by
      intro x hx
      rcases List.mem_cons.mp hx with eq | hafter
      · simpa [eq] using (show 199 ≤ p by omega)
      · exact (show 199 ≤ p by omega).trans (afterP x hafter).le
    have rel := coordinate_index_eq ((3,v)::tail)
    have np : 0 < number ((3,v)::tail) := number_pos valid.1
    have fullAbundant : 2*number ((3,v)::tail) < divisorSum ((3,v)::tail) := by
      have h := (Nat.abundant_iff_sum_divisors).mp abundant
      rw [←totalEq,←divisorSum_eq valid] at h
      exact h
    have ratio : (2:ℚ) < (divisorSum ((3,v)::tail) : ℚ)/number ((3,v)::tail) := by
      rw [lt_div_iff₀ (by exact_mod_cast np)]
      exact_mod_cast fullAbundant
    rw [←rel] at ratio
    have three : index 3 v ≤ (3:ℚ)/2 := by
      have h := index_le_limitingIndex (p:=3) (e:=v) (by decide)
      norm_num [limitingIndex] at h
      exact h
    have fiveLim : index 5 k ≤ (5:ℚ)/4 := by
      have h := index_le_limitingIndex (p:=5) (e:=k) (by decide)
      norm_num [limitingIndex] at h
      exact h
    have restLim := index_list_bound allLarge
    have high : (index 3 v)*(index 5 k)*(rest.map fun x => index x.1 x.2).prod ≤
        (15/8:ℚ)*((199:ℚ)/198)^rest.length := by
      have combined := mul_le_mul three fiveLim (index_nonneg 5 k) (by norm_num : (0:ℚ) ≤ 3/2)
      simpa only [show ((3:ℚ)/2)*(5/4) = 15/8 by norm_num] using
        mul_le_mul combined restLim (coordinate_prod_nonneg rest)
          (by norm_num : (0:ℚ) ≤ (3/2)*(5/4))
    have lower : (2:ℚ) < (15/8)*((199:ℚ)/198)^rest.length := by
      apply lt_of_lt_of_le ratio
      simpa only [tail,List.map_cons,List.prod_cons,mul_assoc] using high
    have upper : (15/8:ℚ)*((199:ℚ)/198)^rest.length ≤ 2 := by
      have le := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 199/198) restCount)
        (by norm_num : (0:ℚ) ≤ 15/8)
      exact le.trans (by norm_num)
    exact (not_lt_of_ge upper) lower
  have cases : validFactors q xs := by
    intro x hx
    have present : x ∈ xs ++ [(q,j+2)] := List.mem_append.mpr (Or.inl hx)
    have ge := pLo.trans (afterP x present).le
    have le := ((List.pairwise_append.mp afterOrder).2.2 x hx (q,j+2) (by simp)).le
    exact ⟨ge,le,expPositive x hx⟩
  have nextOrder := ((List.pairwise_append.mp afterOrder).1).imp (fun h => h.le)
  obtain ⟨initial,initialLower,initialThree⟩ := dense_first_two value five pLo pHi exponent
  rw [← product_eq_number] at bound oddB ⊢
  have density := dense_after_second cases nextOrder enough initialLower initialThree initial bound
  have seedDiv : 3^7*5*p ∣ 3^v*5^k*p^a*powerProduct xs := by
    exact Nat.dvd_mul_right_of_dvd
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 value) (dvd_pow_self 5 (by omega)))
        (dvd_pow_self p (by omega))) _
  have prime := whole.1 (p,a) (by simp)
  have bigB : 729 < 3^v*5^k*p^a*powerProduct xs := by
    exact (by decide : 729 < 3^7*5*11).trans_le (initialLower.trans
      (Nat.le_mul_of_pos_right _ (product_positive fun x hx => by have := (cases x hx).1; omega)))
  exact central_seeded oddB bigB density prime (by omega) pHi seedDiv

end OddWeirdValuationSevenInterval


namespace OddWeirdValuationSevenInterval

open OddWeirdValuationSevenCoordinates Finset

private theorem product_lower {xs : Coordinates} (large : ∀ x ∈ xs, 11 ≤ x.1 ∧ 0 < x.2) :
    11^xs.length ≤ number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have head := large x (by simp)
    simp only [number_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (head.1.trans (Nat.le_pow head.2)) (ih fun y hy => large y (by simp [hy]))

theorem canonical_center {b q j : ℕ} (value : 7 ≤ b.factorization 3) (fiveDvd : 5 ∣ b) (notSeven : ¬ 7 ∣ b)
    (base : 1 < b) (primeQ : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b*q^(j+2) < 10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L ≤ 315 ∧ 2004078 ≤ (∑ d ∈ b.properDivisors,d) ∧
      central b.properDivisors L := by
  have hb0 : b ≠ 0 := by omega
  have noQ : q ∉ b.primeFactors := fun h => (Nat.lt_irrefl q) (largest q h)
  have allFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul hb0 (pow_ne_zero _ primeQ.ne_zero),Nat.primeFactors_pow _ (by omega),
      primeQ.primeFactors]
    simp [Finset.union_comm]
  rw [allFactors,Finset.card_insert_of_notMem noQ] at many
  have oddB : Odd b := (Nat.odd_mul.mp odd).1
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self q (by omega : j+2 ≠ 0)).trans (dvd_mul_left _ _))
  have threeDvd : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization hb0).mpr (by omega)
  obtain ⟨afterThree,coords,minFive⟩ := primeCoordinates_three oddB threeDvd
  have afterLen : 4 ≤ afterThree.length := by
    have h := primeCoordinates_length b
    rw [coords,List.length_cons] at h
    omega
  have order : afterThree.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise b
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have fiveMem : (5,b.factorization 5) ∈ afterThree := by
    have h : (5,b.factorization 5) ∈ primeCoordinates b := mem_primeCoordinates.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨by decide,fiveDvd,hb0⟩,rfl⟩
    rw [coords] at h
    simpa using h
  cases afterThree with
  | nil => simp at afterLen
  | cons first remaining =>
    have head : first = (5,b.factorization 5) := by
      rcases List.mem_cons.mp fiveMem with eq | later
      · exact eq.symm
      · have tooSmall := (List.pairwise_cons.mp order).1 _ later
        have minimum := minFive first (by simp)
        omega
    subst first
    cases remaining with
    | nil => simp at afterLen
    | cons second xs =>
      rcases second with ⟨p,a⟩
      have enough : 2 ≤ xs.length := by simp only [List.length_cons] at afterLen; omega
      have memberP : (p,a) ∈ primeCoordinates b := by rw [coords]; simp
      have primePos := primeCoordinates_prime_pos memberP
      have expPositive : ∀ x ∈ xs, 1 ≤ x.2 := by
        intro x hx
        have member : x ∈ primeCoordinates b := by rw [coords]; simp [hx]
        exact (primeCoordinates_prime_pos member).2
      have oddP := primeCoordinates_odd oddB memberP
      have greater : 5 < p := (List.pairwise_cons.mp order).1 (p,a) (by simp)
      have pLo : 11 ≤ p := by
        have pNotSeven : p ≠ 7 := by
          intro eq
          have divides := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp memberP).1
          exact notSeven (by simpa only [eq] using divides)
        by_contra! short
        interval_cases p <;> simp only [Prod.fst] at primePos
        all_goals first | contradiction | exact (by decide : ¬ Nat.Prime _) primePos.1
      have five : 1 ≤ b.factorization 5 :=
        (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 5) hb0).mp fiveDvd
      have allOdd : ∀ x ∈ (p,a)::(xs ++ [(q,j+2)]), Odd x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with equal | after
        · simpa [equal] using oddP
        · rcases List.mem_append.mp after with tail | last
          · exact primeCoordinates_odd oddB (by rw [coords]; simp [tail])
          · simpa [List.mem_singleton.mp last] using oddQ
      have whole : PrimeCoordinates (primeCoordinates b ++ [(q,j+2)]) := by
        constructor
        · intro x hx
          rcases List.mem_append.mp hx with before | last
          · exact (primeCoordinates_prime_pos before).1
          · simpa [List.mem_singleton.mp last] using primeQ
        · apply List.pairwise_append.mpr
          refine ⟨primeCoordinates_pairwise b, by simp, ?_⟩
          intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact largest x.1 (mem_primeCoordinates.mp hx).1
      rw [coords] at whole
      simp only [List.cons_append] at whole
      have bEq : b = 3^(b.factorization 3)*5^(b.factorization 5)*p^a*number xs := by
        have h := primeCoordinates_prod (n:=b) hb0
        change number (primeCoordinates b) = b at h
        rw [coords] at h
        simpa only [number_cons,Nat.mul_assoc] using h.symm
      have lowerTail : ∀ x ∈ xs, 11 ≤ x.1 ∧ 0 < x.2 := by
        intro x hx
        have after := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 x hx
        exact ⟨pLo.trans after.le,expPositive x hx⟩
      have tailSize : 11^2 ≤ number xs := (Nat.pow_le_pow_right (by decide) enough).trans (product_lower lowerTail)
      have initialSize : 3^7*5*11 ≤ 3^(b.factorization 3)*5^(b.factorization 5)*p^a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) value) (Nat.le_pow five))
          (pLo.trans (Nat.le_pow primePos.2))
      have bSize : 3^7*5*11^3 ≤ b := by
        rw [bEq,show (11:ℕ)^3 = 11*11^2 by decide, ← Nat.mul_assoc]
        exact Nat.mul_le_mul initialSize tailSize
      have third : b/3 ∈ b.properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.div_dvd_of_dvd threeDvd, Nat.div_lt_self (by omega) (by decide)⟩
      have sumSize : 2004078 ≤ ∑ d ∈ b.properDivisors,d := by
        have divSize : 2004078 ≤ b/3 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr ((by decide : 2004078*3 ≤ 3^7*5*11^3).trans bSize)
        exact divSize.trans (Finset.single_le_sum (fun d _ => Nat.zero_le d) third)
      have interval := factorized_center (q:=q) (j:=j) xs value five pLo primePos.2 enough expPositive allOdd whole
        (by rwa [← bEq]) (by rwa [← bEq]) (by rwa [← bEq])
      rw [← bEq] at interval
      obtain ⟨L,lo,hi,covered⟩ := interval
      exact ⟨L,lo,hi,sumSize,covered⟩

end OddWeirdValuationSevenInterval


namespace OddWeirdValuationSevenInterval

open Finset ArithmeticFunction OddWeirdValuationSevenCoordinates

private def smallDivisors : List ℕ := [1,3,5,9,15,27,45,81,135,243]
private def smallDivisorsSquared : List ℕ := 25::75::225::smallDivisors
private def exceptionalExcess : Finset ℕ := {2,7,11,22}

private theorem liftsSmallSubset {D : List ℕ} {m n u : ℕ} (distinct : D.Nodup)
    (divides : ∀ d ∈ D, d ∣ m) (lift : m ∣ n) (positive : 0 < n)
    (hit : (subsetBits D).testBit u = true) :
    ∃ t ⊆ n.divisors, ∑ d ∈ t, (d : ℤ) = u := by
  obtain ⟨t,subset,total⟩ := represented_of_testBit distinct hit
  refine ⟨t,?_,by rw [← Nat.cast_sum,total]⟩
  intro d mem
  exact Nat.mem_divisors.mpr ⟨(divides d (List.mem_toFinset.mp (subset mem))).trans lift,positive.ne'⟩

private theorem coversMultiplesOfThree {u : ℕ} (small : u < 315) (multiple : 3 ∣ u) :
    (subsetBits smallDivisors).testBit u = true := by
  have all : ((List.range 315).all fun u => !(decide (3 ∣ u)) || (subsetBits smallDivisors).testBit u) = true := by
    decide +kernel
  have hit := List.all_eq_true.mp all u (List.mem_range.mpr small)
  simpa only [multiple,decide_true,Bool.not_true,Bool.false_or] using hit

private theorem coversOutsideFour {u : ℕ} (small : u < 315) (outside : u ∉ exceptionalExcess) :
    (subsetBits smallDivisorsSquared).testBit u = true := by
  have all : ((List.range 315).all fun u => decide (u ∈ exceptionalExcess) ||
      (subsetBits smallDivisorsSquared).testBit u) = true := by decide +kernel
  have hit := List.all_eq_true.mp all u (List.mem_range.mpr small)
  simpa only [outside,decide_false,Bool.false_or] using hit

private theorem powerSumFiveOdd (k : ℕ) : 3 ∣ powerSum 5 (2*k+1) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have exponent : 2*(k+1)+1 = (2*k+1+1)+1 := by omega
    rw [exponent,powerSum,powerSum,Nat.add_assoc]
    have pair : 5^(2*k+1+1)+5^(2*k+1+1+1) = 6*5^(2*k+1+1) := by
      rw [pow_succ 5 (2*k+1+1)]
      ring
    rw [pair]
    exact dvd_add ih (dvd_mul_of_dvd_left (by decide) _)

private theorem sigmaFiveOdd {b : ℕ} (positive : 0 < b) (odd : Odd (b.factorization 5)) :
    3 ∣ sigma 1 b := by
  obtain ⟨k,exp⟩ := odd
  have fives : 5 ∈ b.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_five,(Nat.prime_five.dvd_iff_one_le_factorization positive.ne').mpr (by omega),positive.ne'⟩
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) positive.ne']
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ fives)
  simpa only [mul_one,exp,← powerSum_eq_sum, two_mul] using powerSumFiveOdd k

theorem smallExcessCases {b q e : ℕ} (vLo : 7 ≤ b.factorization 3) (five : 5 ∣ b)
    (positive : 0 < b) (coprime : b.Coprime q)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (small : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)<315)
    (noSubset : ¬ ∃ t ⊆ b.divisors,
      (∑ d ∈ t, (d : ℤ)) = (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)) :
    let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
    2 ≤ b.factorization 5 ∧ Even (b.factorization 5) ∧ (E=2 ∨ E=7 ∨ E=11 ∨ E=22) := by
  dsimp only
  let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  have positiveE : 0 ≤ E := excessPositive.le
  have toNat : (E.toNat : ℤ) = E := Int.toNat_of_nonneg positiveE
  have smallNat : E.toNat < 315 := by omega
  have threePower := (Nat.prime_three.pow_dvd_iff_le_factorization positive.ne').mpr vLo
  have intoTotal : b ∣ b*q^e := dvd_mul_right _ _
  have first : 1 ≤ b.factorization 5 := (Nat.prime_five.dvd_iff_one_le_factorization positive.ne').mp five
  have even : Even (b.factorization 5) := by
    by_contra absent
    have odd := Nat.not_even_iff_odd.mp absent
    have sigmaDivides : 3 ∣ sigma 1 (b*q^e) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _)]
      exact dvd_mul_of_dvd_left (sigmaFiveOdd positive odd) _
    have numDivides : 3 ∣ b*q^e :=
      (dvd_pow_self 3 (by decide : (7:ℕ) ≠ 0)).trans (threePower.trans intoTotal)
    have EDivides : (3:ℤ) ∣ E := by
      have hsum : (3:ℤ) ∣ (sigma 1 (b*q^e) : ℤ) := by exact_mod_cast sigmaDivides
      have hnum : (3:ℤ) ∣ ((b*q^e : ℕ) : ℤ) := by exact_mod_cast numDivides
      exact dvd_sub hsum (dvd_mul_of_dvd_right hnum 2)
    have uDivides : 3 ∣ E.toNat := by exact_mod_cast (show (3:ℤ) ∣ (E.toNat : ℤ) by rwa [toNat])
    have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^7).Coprime 5) threePower five
    have divs : ∀ d ∈ smallDivisors, d ∣ 3^7*5 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisors.Nodup) divs lifts positive
      (coversMultiplesOfThree smallNat uDivides)
    rw [toNat] at witness
    exact noSubset witness
  have second : 2 ≤ b.factorization 5 := by obtain ⟨k,hk⟩ := even; omega
  have fiveSquare := (Nat.prime_five.pow_dvd_iff_le_factorization positive.ne').mpr second
  have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^7).Coprime (5^2)) threePower fiveSquare
  have selected : E.toNat ∈ exceptionalExcess := by
    by_contra outside
    have divs : ∀ d ∈ smallDivisorsSquared, d ∣ 3^7*5^2 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisorsSquared.Nodup) divs lifts positive
      (coversOutsideFour smallNat outside)
    rw [toNat] at witness
    exact noSubset witness
  refine ⟨second,even,?_⟩
  simp only [exceptionalExcess,Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with x | x | x | x <;> omega

end OddWeirdValuationSevenInterval


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 7 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

def H2 : Prop :=
∀ b q j : ℕ, b.factorization 3 = 7 → ¬ 5 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro below absent b q j start upper base prime smallPrime coprime largest
  by_cases low : b.factorization 3 < 7
  · exact below b q j start low base prime smallPrime coprime largest
  have seven : b.factorization 3 = 7 := by omega
  by_cases five : 5 ∣ b
  · dsimp only
    intro bound odd abundant primitive three count deficiency rem primeEq stepLo stepHi
    intro noSubset gcdDivides excessPositive interval
    have b0 : b ≠ 0 := by omega
    have threePower := (Nat.prime_three.pow_dvd_iff_le_factorization b0).mpr (show 3 ≤ b.factorization 3 by omega)
    have wholeFive : 5 ∣ b*q^(j+2) := five.trans (dvd_mul_right _ _)
    have notSeven : ¬ 7 ∣ b := by
      intro sevenDvd
      have divides : 945 ∣ b := (by decide : (3^3*5 : ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd
        ((by decide : (3^3 : ℕ).Coprime 5).mul_dvd_of_dvd_of_dvd threePower five) sevenDvd
      have small : 945 ≤ b := Nat.le_of_dvd (by omega) divides
      have grows : b < b*q^(j+2) := by
        have power := (Nat.pow_le_pow_right prime.pos (show 1 ≤ j+2 by omega))
        simp only [pow_one] at power
        simpa using Nat.mul_lt_mul_of_pos_left (prime.one_lt.trans_le power) (show 0 < b by omega)
      have member : 945 ∈ (b*q^(j+2)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨divides.trans (dvd_mul_right _ _),small.trans_lt grows⟩
      have notDeficient : ¬ (945:ℕ).Deficient := by
        unfold Nat.Deficient
        decide +kernel
      exact notDeficient (primitive _ member)
    obtain ⟨L,lo,hi,size,cover⟩ := OddWeirdValuationSevenInterval.canonical_center (j:=j)
      (by omega : 7 ≤ b.factorization 3) five notSeven base prime largest bound odd abundant count
    have small := (OddWeirdValuationSevenInterval.excess_small_of_center size lo hi cover interval).1
    obtain ⟨_,_,cases⟩ := OddWeirdValuationSevenInterval.smallExcessCases
      (by omega : 7 ≤ b.factorization 3) five (by omega : 0 < b) coprime excessPositive small noSubset
    have threeMem : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : (3:ℕ) ≠ 0)).trans threePower,b0⟩
    have sigmaBase : 5 ∣ sigma 1 b := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) b0]
      apply dvd_trans _ (Finset.dvd_prod_of_mem _ threeMem)
      simp only [mul_one,seven]
      decide +kernel
    have wholeSum : 5 ∣ sigma 1 (b*q^(j+2)) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _)]
      exact dvd_mul_of_dvd_left sigmaBase _
    have a : (5:ℤ) ∣ (sigma 1 (b*q^(j+2)) : ℤ) := by exact_mod_cast wholeSum
    have c : (5:ℤ) ∣ ((b*q^(j+2):ℕ):ℤ) := by exact_mod_cast wholeFive
    have divides := dvd_sub a (dvd_mul_of_dvd_right c (2:ℤ))
    rcases cases with eq | eq | eq | eq <;> rw [eq] at divides <;> norm_num at divides
  · exact absent b q j seven five base prime smallPrime coprime largest

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
