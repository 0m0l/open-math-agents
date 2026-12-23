import OMAReductions.R_oeis_a136958_R1_H2_R1_H2_R1

open OMA.S_oeis_a136958 OMA.R_oeis_a136958_R1_H2_R1

private def digit (n i : ℕ) : ℕ := n / 10 ^ i % 10

private def allowed (d : ℕ) : Bool := decide (d = 0 ∨ d = 4 ∨ d = 7 ∨ d = 8)

private def digitsOK (n : ℕ) : Bool := (Nat.digits 10 n).all allowed

private theorem digits_ok {n : ℕ} (h : UsesDigits0478 n) : digitsOK n = true := by
  exact List.all_eq_true.mpr fun d hd => decide_eq_true (h d hd)

private theorem digit_ok {n : ℕ} (h : UsesDigits0478 n) (i : ℕ) :
    allowed (digit n i) = true := by
  unfold digit
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)]
  rcases lt_or_ge i (Nat.digits 10 n).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true (h _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ hi]
    decide

private theorem digit_congr {n m i : ℕ} (h : n ≡ m [MOD 10 ^ (i + 1)]) :
    digit n i = digit m i := by
  unfold digit
  rw [Nat.ModEq, pow_succ] at h
  rw [← Nat.mod_mul_right_div_self n (10 ^ i) 10, h, Nat.mod_mul_right_div_self]

private def suffixes : ℕ → List ℕ
  | 0 => [0]
  | i + 1 => (suffixes i).flatMap fun a =>
      ([0, 4, 7, 8].map fun d => a + 10 ^ i * d).filter fun b =>
        decide (i ≠ 0 ∨ b ≠ 0) && allowed (digit (1756 * b) i)

private theorem suffixes_complete (a t : ℕ) (ha : a % 10 ≠ 0)
    (hd : UsesDigits0478 a) (hc : UsesDigits0478 (1756 * a % 10 ^ t)) :
    a % 10 ^ t ∈ suffixes t := by
  have cross (i : ℕ) (hi : i < t) : allowed (digit (1756 * a) i) = true := by
    have modEq : (1756 * a) % 10 ^ t ≡ 1756 * a [MOD 10 ^ t] := Nat.mod_mod _ _
    rw [← digit_congr (modEq.of_dvd (pow_dvd_pow 10 (show i + 1 ≤ t by omega)))]
    exact digit_ok hc i
  clear hc
  induction t with
  | zero => simp [suffixes, Nat.mod_one]
  | succ i ih =>
    have hr : a % 10 ^ (i + 1) ≡ a [MOD 10 ^ (i + 1)] := Nat.mod_mod _ _
    have hm : digit a i ∈ ([0, 4, 7, 8] : List ℕ) := by
      have h := of_decide_eq_true (digit_ok hd i)
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
    apply List.mem_flatMap.mpr
    refine ⟨a % 10 ^ i, ih (fun j hj => cross j (by omega)), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨digit a i, hm, Nat.mod_pow_succ.symm⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne i 0 with rfl | hi
        · exact Or.inr (by simpa using ha)
        · exact Or.inl hi
      · rw [digit_congr (hr.mul_left 1756)]
        exact cross i (by omega)

private def highBlock (a : ℕ) : ℕ := (a ^ 2 / 100000) % 100000000

private theorem long_checked :
    (suffixes 13).all (fun a =>
      !(digitsOK (highBlock a) || digitsOK ((highBlock a + 1) % 100000000))) = true := by
  decide +kernel

private def shortWidths : List ℕ := [6, 7, 8, 9, 10, 11, 12]

private theorem short_checked : shortWidths.all (fun t =>
    (suffixes t).all fun b =>
      (List.range 57).all fun q =>
        let a := 10 ^ t * q + b
        let c := 1756 * a / 10 ^ t
        !(digitsOK q && decide (c % 100000 ≠ 0) && digitsOK (a ^ 2 + c))) = true := by
  decide +kernel

private theorem low_carry_long {a c t : ℕ} (ht : 13 ≤ t) (ha : a % 10 ≠ 0)
    (hd : UsesDigits0478 a) (hc : c < 100000)
    (hmid : UsesDigits0478 (1756 * a % 10 ^ t)) (hs : UsesDigits0478 (a ^ 2 + c)) :
    False := by
  let b := a % 10 ^ 13
  have hmid' := (parts hmid 13).1
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 ht)] at hmid'
  have hb : b ∈ suffixes 13 := suffixes_complete a 13 ha hd hmid'
  have killed := List.all_eq_true.mp long_checked b hb
  have hs' := digits_ok (parts (parts hs 5).2 8).1
  change digitsOK (((a ^ 2 + c) / 100000) % 100000000) = true at hs'
  have modEq : b ≡ a [MOD 10 ^ 13] := Nat.mod_mod _ _
  have hm : a ^ 2 + c ≡ b ^ 2 + c [MOD 10 ^ 13] := (modEq.symm.pow 2).add_right c
  change (a ^ 2 + c) % (100000 * 100000000) = (b ^ 2 + c) % (100000 * 100000000) at hm
  rw [← Nat.mod_mul_right_div_self (a ^ 2 + c) 100000 100000000, hm,
    Nat.mod_mul_right_div_self] at hs'
  have carry : (b ^ 2 + c) / 100000 = b ^ 2 / 100000 ∨
      (b ^ 2 + c) / 100000 = b ^ 2 / 100000 + 1 := by omega
  rcases carry with shift | shift
  · rw [shift] at hs'
    change digitsOK (highBlock b) = true at hs'
    simp [hs'] at killed
  · rw [shift, Nat.add_mod, ← highBlock] at hs'
    norm_num at hs'
    simp [hs'] at killed

private theorem low_carry_short {a t : ℕ} (ht : 6 ≤ t) (hte : t < 13) (ha : a % 10 ≠ 0)
    (hd : UsesDigits0478 a) (hc : 1756 * a / 10 ^ t < 100000)
    (hnz : (1756 * a / 10 ^ t) % 100000 ≠ 0)
    (hmid : UsesDigits0478 (1756 * a % 10 ^ t))
    (hs : UsesDigits0478 (a ^ 2 + 1756 * a / 10 ^ t)) : False := by
  have hm : t ∈ shortWidths := by
    unfold shortWidths
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  let q := a / 10 ^ t
  let b := a % 10 ^ t
  have hq : q < 57 := by
    by_contra! h
    have positive : 0 < 10 ^ t := by positivity
    have he : 57 * 10 ^ t ≤ a := (Nat.le_div_iff_mul_le positive).mp h
    have hl : 100092 * 10 ^ t ≤ 1756 * a := by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 1756 he
    exact (by omega : ¬ 100092 ≤ 1756 * a / 10 ^ t)
      ((Nat.le_div_iff_mul_le positive).mpr hl)
  have hb : b ∈ suffixes t := suffixes_complete a t ha hd hmid
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp short_checked t hm) b hb) q (List.mem_range.mpr hq)
  have eqn : 10 ^ t * q + b = a := by
    simpa only [add_comm] using Nat.mod_add_div a (10 ^ t)
  dsimp only at h
  rw [eqn] at h
  have qOK : digitsOK q = true := digits_ok (parts hd t).2
  simp [qOK, hnz, digits_ok hs] at h

theorem OMA.solution : OMA.R_oeis_a136958_R1_H2_R1_H2_R1.H1 := by
  intro t a ht ha digits
  dsimp only
  intro hc small middle hs
  rcases lt_or_ge t 13 with h | h
  · exact low_carry_short ht h ha digits small hc middle hs
  · exact low_carry_long h ha digits small middle hs
