import OMAReductions.R_oeis_a136958_R3

open OMA.S_oeis_a136958

private def digitsAllowed : List ℕ := [0, 4, 7, 8]

private def fullDigits (n : ℕ) : Bool := (Nat.digits 10 n).all digitsAllowed.contains

private theorem full_digits_iff (n : ℕ) : fullDigits n = true ↔ UsesDigits0478 n := by
  simp [fullDigits, UsesDigits0478, digitsAllowed, List.all_eq_true]

private theorem uses_quotient {n : ℕ} (h : UsesDigits0478 n) (k : ℕ) :
    UsesDigits0478 (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simpa
  | succ k ih =>
    have one : UsesDigits0478 (n / 10) := by
      by_cases zero : n = 0
      · simp [zero, UsesDigits0478]
      · intro d hd
        apply h
        rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero zero)]
        exact List.mem_cons_of_mem _ hd
    have later := ih one
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at later
    exact later

private theorem digit_allowed {n : ℕ} (h : UsesDigits0478 n) (k : ℕ) :
    n / 10 ^ k % 10 ∈ digitsAllowed := by
  have rest := uses_quotient h k
  by_cases zero : n / 10 ^ k = 0
  · simp [zero, digitsAllowed]
  · unfold digitsAllowed
    have eq := rest (n / 10 ^ k % 10) (by
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero zero)]
      exact List.mem_cons_self)
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using eq

private def extend (place n : ℕ) : List ℕ :=
  digitsAllowed.filterMap fun d =>
    let m := n + place * d
    if digitsAllowed.contains (m ^ 2 / place % 10) then some m else none

private def grow (start : ℕ) (seeds : List ℕ) : ℕ → List ℕ
  | 0 => seeds
  | k + 1 => (grow start seeds k).flatMap (extend (10 ^ (start + k)))

private theorem suffix_in_grow {n start : ℕ} {seeds : List ℕ}
    (h : IsTerm n) (initial : n % 10 ^ start ∈ seeds) (k : ℕ) :
    n % 10 ^ (start + k) ∈ grow start seeds k := by
  induction k with
  | zero => simpa [grow]
  | succ k ih =>
    let p : ℕ := 10 ^ (start + k)
    let d := n / p % 10
    have next : 10 ^ (start + (k + 1)) = p * 10 := by
      rw [← Nat.add_assoc, pow_succ]
    let m := n % (p * 10)
    have split : n % p + p * d = m := by
      have he := Nat.mod_add_div m p
      dsimp only [m, d] at he ⊢
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at he
    have relation : m ^ 2 / p % 10 = n ^ 2 / p % 10 := by
      have eq := congrArg (fun z : ℕ => z / p) (Nat.pow_mod n 2 (p * 10))
      change n ^ 2 % (p * 10) / p = m ^ 2 % (p * 10) / p at eq
      simpa only [Nat.mod_mul_right_div_self] using eq.symm
    have hd : d ∈ digitsAllowed := digit_allowed h.1 (start + k)
    have hm : digitsAllowed.contains (m ^ 2 / p % 10) = true :=
      List.contains_iff_mem.mpr (by rw [relation]; exact digit_allowed h.2 (start + k))
    rw [next, grow]
    apply List.mem_flatMap.mpr
    refine ⟨n % p, ih, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨d, hd, ?_⟩
    dsimp only
    rw [split, hm]
    rfl

private def checkSeed (s : ℕ) : Bool :=
  (grow 8 [s] 13).all fun n => (n == 88) || (n == 878) || !(fullDigits (n ^ 2 / 10 ^ 21))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_0 : checkSeed 70700448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_1 : checkSeed 80700448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_2 : checkSeed 74040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_3 : checkSeed 84040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_4 : checkSeed 7040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_5 : checkSeed 47040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_6 : checkSeed 87040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_7 : checkSeed 8040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_8 : checkSeed 48040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_9 : checkSeed 88040448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_10 : checkSeed 80440448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_11 : checkSeed 4440448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_12 : checkSeed 77840448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_13 : checkSeed 87840448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_14 : checkSeed 78840448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_15 : checkSeed 88840448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_16 : checkSeed 48780448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_17 : checkSeed 78780448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_18 : checkSeed 88780448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_19 : checkSeed 8004448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_20 : checkSeed 78004448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_21 : checkSeed 48774448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_22 : checkSeed 748448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_23 : checkSeed 74748448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_24 : checkSeed 40848448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_25 : checkSeed 70848448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_26 : checkSeed 80848448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_27 : checkSeed 4848448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_28 : checkSeed 44848448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_29 : checkSeed 70078448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_30 : checkSeed 44078448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_31 : checkSeed 7478448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_32 : checkSeed 77478448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_33 : checkSeed 8478448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_34 : checkSeed 78478448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_35 : checkSeed 878448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_36 : checkSeed 74878448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_37 : checkSeed 48878448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_38 : checkSeed 4088448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_39 : checkSeed 44088448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_40 : checkSeed 84088448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_41 : checkSeed 8888448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_42 : checkSeed 48888448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_43 : checkSeed 88888448 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_44 : checkSeed 47044078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_45 : checkSeed 88044078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_46 : checkSeed 7744078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_47 : checkSeed 47744078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_48 : checkSeed 8744078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_49 : checkSeed 48744078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_50 : checkSeed 88744078 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_51 : checkSeed 4080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_52 : checkSeed 44080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_53 : checkSeed 84080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_54 : checkSeed 47080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_55 : checkSeed 77080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_56 : checkSeed 87080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_57 : checkSeed 78080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_58 : checkSeed 88080478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_59 : checkSeed 87077478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_60 : checkSeed 78077478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_61 : checkSeed 47777478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_62 : checkSeed 77777478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_63 : checkSeed 87777478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_64 : checkSeed 78777478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_65 : checkSeed 88777478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_66 : checkSeed 7087478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_67 : checkSeed 47087478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_68 : checkSeed 8087478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_69 : checkSeed 48087478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_70 : checkSeed 88087478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_71 : checkSeed 40487478 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_72 : checkSeed 74487478 = true := by rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem seed_73 : checkSeed 878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_74 : checkSeed 40000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_75 : checkSeed 80000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_76 : checkSeed 74000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_77 : checkSeed 84000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_78 : checkSeed 8000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_79 : checkSeed 48000878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_80 : checkSeed 74784878 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_81 : checkSeed 78884878 = true := by rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem seed_82 : checkSeed 88 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_83 : checkSeed 40000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_84 : checkSeed 80000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_85 : checkSeed 4000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_86 : checkSeed 44000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_87 : checkSeed 84000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_88 : checkSeed 8000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_89 : checkSeed 48000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_90 : checkSeed 88000088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_91 : checkSeed 400088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_92 : checkSeed 4400088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_93 : checkSeed 8400088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_94 : checkSeed 800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_95 : checkSeed 40800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_96 : checkSeed 4800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_97 : checkSeed 44800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_98 : checkSeed 8800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_99 : checkSeed 48800088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_100 : checkSeed 40088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_101 : checkSeed 40040088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_102 : checkSeed 80040088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_103 : checkSeed 440088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_104 : checkSeed 840088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_105 : checkSeed 40840088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_106 : checkSeed 480088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_107 : checkSeed 70480088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_108 : checkSeed 4480088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_109 : checkSeed 74480088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_110 : checkSeed 70880088 = true := by rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_111 : checkSeed 74880088 = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_checks : ∀ s ∈ grow 1 [8] 7, checkSeed s = true := by
  intro s hs
  change s ∈ [70700448, 80700448, 74040448, 84040448, 7040448, 47040448, 87040448, 8040448, 48040448, 88040448, 80440448, 4440448, 77840448, 87840448, 78840448, 88840448, 48780448, 78780448, 88780448, 8004448, 78004448, 48774448, 748448, 74748448, 40848448, 70848448, 80848448, 4848448, 44848448, 70078448, 44078448, 7478448, 77478448, 8478448, 78478448, 878448, 74878448, 48878448, 4088448, 44088448, 84088448, 8888448, 48888448, 88888448, 47044078, 88044078, 7744078, 47744078, 8744078, 48744078, 88744078, 4080478, 44080478, 84080478, 47080478, 77080478, 87080478, 78080478, 88080478, 87077478, 78077478, 47777478, 77777478, 87777478, 78777478, 88777478, 7087478, 47087478, 8087478, 48087478, 88087478, 40487478, 74487478, 878, 40000878, 80000878, 74000878, 84000878, 8000878, 48000878, 74784878, 78884878, 88, 40000088, 80000088, 4000088, 44000088, 84000088, 8000088, 48000088, 88000088, 400088, 4400088, 8400088, 800088, 40800088, 4800088, 44800088, 8800088, 48800088, 40088, 40040088, 80040088, 440088, 840088, 40840088, 480088, 70480088, 4480088, 74480088, 70880088, 74880088] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_0
  · exact seed_1
  · exact seed_2
  · exact seed_3
  · exact seed_4
  · exact seed_5
  · exact seed_6
  · exact seed_7
  · exact seed_8
  · exact seed_9
  · exact seed_10
  · exact seed_11
  · exact seed_12
  · exact seed_13
  · exact seed_14
  · exact seed_15
  · exact seed_16
  · exact seed_17
  · exact seed_18
  · exact seed_19
  · exact seed_20
  · exact seed_21
  · exact seed_22
  · exact seed_23
  · exact seed_24
  · exact seed_25
  · exact seed_26
  · exact seed_27
  · exact seed_28
  · exact seed_29
  · exact seed_30
  · exact seed_31
  · exact seed_32
  · exact seed_33
  · exact seed_34
  · exact seed_35
  · exact seed_36
  · exact seed_37
  · exact seed_38
  · exact seed_39
  · exact seed_40
  · exact seed_41
  · exact seed_42
  · exact seed_43
  · exact seed_44
  · exact seed_45
  · exact seed_46
  · exact seed_47
  · exact seed_48
  · exact seed_49
  · exact seed_50
  · exact seed_51
  · exact seed_52
  · exact seed_53
  · exact seed_54
  · exact seed_55
  · exact seed_56
  · exact seed_57
  · exact seed_58
  · exact seed_59
  · exact seed_60
  · exact seed_61
  · exact seed_62
  · exact seed_63
  · exact seed_64
  · exact seed_65
  · exact seed_66
  · exact seed_67
  · exact seed_68
  · exact seed_69
  · exact seed_70
  · exact seed_71
  · exact seed_72
  · exact seed_73
  · exact seed_74
  · exact seed_75
  · exact seed_76
  · exact seed_77
  · exact seed_78
  · exact seed_79
  · exact seed_80
  · exact seed_81
  · exact seed_82
  · exact seed_83
  · exact seed_84
  · exact seed_85
  · exact seed_86
  · exact seed_87
  · exact seed_88
  · exact seed_89
  · exact seed_90
  · exact seed_91
  · exact seed_92
  · exact seed_93
  · exact seed_94
  · exact seed_95
  · exact seed_96
  · exact seed_97
  · exact seed_98
  · exact seed_99
  · exact seed_100
  · exact seed_101
  · exact seed_102
  · exact seed_103
  · exact seed_104
  · exact seed_105
  · exact seed_106
  · exact seed_107
  · exact seed_108
  · exact seed_109
  · exact seed_110
  · exact seed_111


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a136958_R3.H1 := by
  intro n bound endpoint h
  have tail : n % 10 = 8 := by
    have hn := digit_allowed h.1 0
    have hsq := digit_allowed h.2 0
    have mod := Nat.pow_mod n 2 10
    simp only [pow_zero, Nat.div_one, digitsAllowed, List.mem_cons, List.not_mem_nil, or_false] at hn hsq
    rcases hn with h0 | h4 | h7 | h8
    · exact False.elim (endpoint h0)
    · rw [h4] at mod
      norm_num at mod
      omega
    · rw [h7] at mod
      norm_num at mod
      omega
    · exact h8
  have first : n % 10 ^ 1 ∈ ([8] : List ℕ) := by simpa using tail
  let seed := n % 10 ^ 8
  have seed_mem : seed ∈ grow 1 [8] 7 := suffix_in_grow h first 7
  have cert := seed_checks seed seed_mem
  have start : n % 10 ^ 8 ∈ [seed] := by simp [seed]
  have final : n ∈ grow 8 [seed] 13 := by
    have mem := suffix_in_grow h start 13
    change n % 10 ^ 21 ∈ grow 8 [seed] 13 at mem
    rwa [Nat.mod_eq_of_lt bound] at mem
  have ok := (List.all_eq_true.mp cert) n final
  have upper : fullDigits (n ^ 2 / 10 ^ 21) = true := (full_digits_iff _).mpr (uses_quotient h.2 21)
  simpa only [upper, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] using ok
