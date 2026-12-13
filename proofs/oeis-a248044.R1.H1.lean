import OMAReductions.R_oeis_a248044_R1


private def fastFactorial : ℕ := 2958951268218965286289422900839168225809058783904810342795044673768952683219256533548427769472423148429164323859837861875049889466594277985999718655052169486881575027833638592974289825143757382308278822294384035940652935850401046949690144612154605002202765975894572522935168800321316222054323117256099091122104151722127157531171913786185018676785806353877354821639888915128894156196537007646375023189495406027614981525822572732432838170133826324841456921235122658246941219731374252299082660500156152159679808036926883642528151329716530456856822593404315179271584450185741590934824230222316839440005881194134480166556778683230096853459285851808893594740424739647855401989160963906842485225815255164926634391751784272767891517256562815507879105842824912007242115104585142437957967839824569151310851588897734036557637375416769177115577421162120421826220214392529318726418071917725001069683903854710915815495568884669331606888052780172903594671226479980002817144474349084638539261781646591749318968083660751560399067987607899105419369960561600129766296977149151128710808821351659620011722269659271971437538031657332085062480989599326195910942434389416204434988349477003411094693643610962535222269826250909565193639310871187636372744005988727195139492601380435706222906586602738393997020161647915136574003566815713995986861204812794337285119684186230846928340437828772947794567500922880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def quickPrime (x : ℕ) : Bool :=
  if x < 648 then decide x.Prime else Nat.gcd x fastFactorial == 1

private def countBlock (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBlock lo n + (quickPrime (lo + n)).toNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem fastFactorial_eq : fastFactorial = Nat.factorial 647 := by decide

private theorem quickPrime_eq (x : ℕ) (hx : x ≤ 419500) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · rfl
  next hlarge =>
    rw [fastFactorial_eq]
    by_cases hp : x.Prime
    · have hnot : ¬ x ∣ Nat.factorial 647 :=
        fun hd => hlarge (by have := hp.dvd_factorial.mp hd; omega)
      have hc := hp.coprime_iff_not_dvd.mpr hnot
      simp [hp, show Nat.gcd x (Nat.factorial 647) = 1 from hc]
    · have hxpos : 0 < x := by omega
      have hmin := Nat.minFac_sq_le_self hxpos hp
      have hle : x.minFac ≤ 647 := by
        by_contra! h
        have hsq : 648 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
        omega
      have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
      have hdvd := Nat.dvd_factorial hprime.pos hle
      have hne : Nat.gcd x (Nat.factorial 647) ≠ 1 := by
        intro he
        have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
        rw [he] at hd
        have h1 := Nat.dvd_one.mp hd
        exact hprime.ne_one h1
      simp [hp, hne]

private theorem countBlock_eq (lo len : ℕ) (h : lo + len ≤ 419501) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countBlock lo len := by
  induction len with
  | zero => simp [countBlock]
  | succ len ih =>
    have hbound : lo + len ≤ 419500 := by omega
    rw [Nat.add_succ, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting' (lo + len) + (if Nat.Prime (lo + len) then 1 else 0) = _
    rw [ih (by omega), countBlock, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : Nat.Prime (lo + len) <;> simp [hp, Nat.primeCounting']

private theorem checkedStep (lo len previous delta : ℕ)
    (h : lo + len ≤ 419501) (hp : Nat.primeCounting' lo = previous)
    (hd : countBlock lo len = delta) :
    Nat.primeCounting' (lo + len) = previous + delta := by
  rw [countBlock_eq lo len h, hp, hd]

private def claim (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2

private theorem checkedWitness (n m pn pm : ℕ) (hm : 0 < m)
    (hnCount : Nat.primeCounting' (n + 1) = pn)
    (hmCount : Nat.primeCounting' (m + 1) = pm)
    (hd : m + n ∣ pm ^ 2 + pn ^ 2) : claim n := by
  refine ⟨m, hm, ?_⟩
  unfold Nat.primeCounting
  rw [hmCount, hnCount]
  exact hd

private theorem pi_0 : Nat.primeCounting' 0 = 0 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2 : Nat.primeCounting' 2 = 0 :=
  checkedStep 0 2 0 0 (by decide) pi_0 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3 : Nat.primeCounting' 3 = 1 :=
  checkedStep 2 1 0 1 (by decide) pi_2 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4 : Nat.primeCounting' 4 = 2 :=
  checkedStep 3 1 1 1 (by decide) pi_3 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5 : Nat.primeCounting' 5 = 2 :=
  checkedStep 4 1 2 0 (by decide) pi_4 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6 : Nat.primeCounting' 6 = 3 :=
  checkedStep 5 1 2 1 (by decide) pi_5 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7 : Nat.primeCounting' 7 = 3 :=
  checkedStep 6 1 3 0 (by decide) pi_6 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_8 : Nat.primeCounting' 8 = 4 :=
  checkedStep 7 1 3 1 (by decide) pi_7 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_9 : Nat.primeCounting' 9 = 4 :=
  checkedStep 8 1 4 0 (by decide) pi_8 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10 : Nat.primeCounting' 10 = 4 :=
  checkedStep 9 1 4 0 (by decide) pi_9 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_11 : Nat.primeCounting' 11 = 4 :=
  checkedStep 10 1 4 0 (by decide) pi_10 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12 : Nat.primeCounting' 12 = 5 :=
  checkedStep 11 1 4 1 (by decide) pi_11 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_13 : Nat.primeCounting' 13 = 5 :=
  checkedStep 12 1 5 0 (by decide) pi_12 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_14 : Nat.primeCounting' 14 = 6 :=
  checkedStep 13 1 5 1 (by decide) pi_13 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_15 : Nat.primeCounting' 15 = 6 :=
  checkedStep 14 1 6 0 (by decide) pi_14 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_16 : Nat.primeCounting' 16 = 6 :=
  checkedStep 15 1 6 0 (by decide) pi_15 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_17 : Nat.primeCounting' 17 = 6 :=
  checkedStep 16 1 6 0 (by decide) pi_16 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_18 : Nat.primeCounting' 18 = 7 :=
  checkedStep 17 1 6 1 (by decide) pi_17 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_19 : Nat.primeCounting' 19 = 7 :=
  checkedStep 18 1 7 0 (by decide) pi_18 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_20 : Nat.primeCounting' 20 = 8 :=
  checkedStep 19 1 7 1 (by decide) pi_19 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_21 : Nat.primeCounting' 21 = 8 :=
  checkedStep 20 1 8 0 (by decide) pi_20 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22 : Nat.primeCounting' 22 = 8 :=
  checkedStep 21 1 8 0 (by decide) pi_21 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_23 : Nat.primeCounting' 23 = 8 :=
  checkedStep 22 1 8 0 (by decide) pi_22 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_24 : Nat.primeCounting' 24 = 9 :=
  checkedStep 23 1 8 1 (by decide) pi_23 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_25 : Nat.primeCounting' 25 = 9 :=
  checkedStep 24 1 9 0 (by decide) pi_24 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_26 : Nat.primeCounting' 26 = 9 :=
  checkedStep 25 1 9 0 (by decide) pi_25 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_27 : Nat.primeCounting' 27 = 9 :=
  checkedStep 26 1 9 0 (by decide) pi_26 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_28 : Nat.primeCounting' 28 = 9 :=
  checkedStep 27 1 9 0 (by decide) pi_27 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_29 : Nat.primeCounting' 29 = 9 :=
  checkedStep 28 1 9 0 (by decide) pi_28 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_30 : Nat.primeCounting' 30 = 10 :=
  checkedStep 29 1 9 1 (by decide) pi_29 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_31 : Nat.primeCounting' 31 = 10 :=
  checkedStep 30 1 10 0 (by decide) pi_30 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_32 : Nat.primeCounting' 32 = 11 :=
  checkedStep 31 1 10 1 (by decide) pi_31 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_33 : Nat.primeCounting' 33 = 11 :=
  checkedStep 32 1 11 0 (by decide) pi_32 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_34 : Nat.primeCounting' 34 = 11 :=
  checkedStep 33 1 11 0 (by decide) pi_33 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_35 : Nat.primeCounting' 35 = 11 :=
  checkedStep 34 1 11 0 (by decide) pi_34 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_36 : Nat.primeCounting' 36 = 11 :=
  checkedStep 35 1 11 0 (by decide) pi_35 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_37 : Nat.primeCounting' 37 = 11 :=
  checkedStep 36 1 11 0 (by decide) pi_36 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_38 : Nat.primeCounting' 38 = 12 :=
  checkedStep 37 1 11 1 (by decide) pi_37 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39 : Nat.primeCounting' 39 = 12 :=
  checkedStep 38 1 12 0 (by decide) pi_38 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_40 : Nat.primeCounting' 40 = 12 :=
  checkedStep 39 1 12 0 (by decide) pi_39 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_41 : Nat.primeCounting' 41 = 12 :=
  checkedStep 40 1 12 0 (by decide) pi_40 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_42 : Nat.primeCounting' 42 = 13 :=
  checkedStep 41 1 12 1 (by decide) pi_41 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_43 : Nat.primeCounting' 43 = 13 :=
  checkedStep 42 1 13 0 (by decide) pi_42 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_44 : Nat.primeCounting' 44 = 14 :=
  checkedStep 43 1 13 1 (by decide) pi_43 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_45 : Nat.primeCounting' 45 = 14 :=
  checkedStep 44 1 14 0 (by decide) pi_44 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_46 : Nat.primeCounting' 46 = 14 :=
  checkedStep 45 1 14 0 (by decide) pi_45 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_47 : Nat.primeCounting' 47 = 14 :=
  checkedStep 46 1 14 0 (by decide) pi_46 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_48 : Nat.primeCounting' 48 = 15 :=
  checkedStep 47 1 14 1 (by decide) pi_47 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_49 : Nat.primeCounting' 49 = 15 :=
  checkedStep 48 1 15 0 (by decide) pi_48 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50 : Nat.primeCounting' 50 = 15 :=
  checkedStep 49 1 15 0 (by decide) pi_49 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_51 : Nat.primeCounting' 51 = 15 :=
  checkedStep 50 1 15 0 (by decide) pi_50 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_52 : Nat.primeCounting' 52 = 15 :=
  checkedStep 51 1 15 0 (by decide) pi_51 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_53 : Nat.primeCounting' 53 = 15 :=
  checkedStep 52 1 15 0 (by decide) pi_52 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_54 : Nat.primeCounting' 54 = 16 :=
  checkedStep 53 1 15 1 (by decide) pi_53 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55 : Nat.primeCounting' 55 = 16 :=
  checkedStep 54 1 16 0 (by decide) pi_54 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_56 : Nat.primeCounting' 56 = 16 :=
  checkedStep 55 1 16 0 (by decide) pi_55 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_57 : Nat.primeCounting' 57 = 16 :=
  checkedStep 56 1 16 0 (by decide) pi_56 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_58 : Nat.primeCounting' 58 = 16 :=
  checkedStep 57 1 16 0 (by decide) pi_57 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_59 : Nat.primeCounting' 59 = 16 :=
  checkedStep 58 1 16 0 (by decide) pi_58 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_60 : Nat.primeCounting' 60 = 17 :=
  checkedStep 59 1 16 1 (by decide) pi_59 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_61 : Nat.primeCounting' 61 = 17 :=
  checkedStep 60 1 17 0 (by decide) pi_60 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_62 : Nat.primeCounting' 62 = 18 :=
  checkedStep 61 1 17 1 (by decide) pi_61 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_63 : Nat.primeCounting' 63 = 18 :=
  checkedStep 62 1 18 0 (by decide) pi_62 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_64 : Nat.primeCounting' 64 = 18 :=
  checkedStep 63 1 18 0 (by decide) pi_63 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_65 : Nat.primeCounting' 65 = 18 :=
  checkedStep 64 1 18 0 (by decide) pi_64 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_66 : Nat.primeCounting' 66 = 18 :=
  checkedStep 65 1 18 0 (by decide) pi_65 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_67 : Nat.primeCounting' 67 = 18 :=
  checkedStep 66 1 18 0 (by decide) pi_66 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_68 : Nat.primeCounting' 68 = 19 :=
  checkedStep 67 1 18 1 (by decide) pi_67 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_69 : Nat.primeCounting' 69 = 19 :=
  checkedStep 68 1 19 0 (by decide) pi_68 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_70 : Nat.primeCounting' 70 = 19 :=
  checkedStep 69 1 19 0 (by decide) pi_69 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_71 : Nat.primeCounting' 71 = 19 :=
  checkedStep 70 1 19 0 (by decide) pi_70 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_72 : Nat.primeCounting' 72 = 20 :=
  checkedStep 71 1 19 1 (by decide) pi_71 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_73 : Nat.primeCounting' 73 = 20 :=
  checkedStep 72 1 20 0 (by decide) pi_72 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_74 : Nat.primeCounting' 74 = 21 :=
  checkedStep 73 1 20 1 (by decide) pi_73 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_75 : Nat.primeCounting' 75 = 21 :=
  checkedStep 74 1 21 0 (by decide) pi_74 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_76 : Nat.primeCounting' 76 = 21 :=
  checkedStep 75 1 21 0 (by decide) pi_75 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_77 : Nat.primeCounting' 77 = 21 :=
  checkedStep 76 1 21 0 (by decide) pi_76 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_78 : Nat.primeCounting' 78 = 21 :=
  checkedStep 77 1 21 0 (by decide) pi_77 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_79 : Nat.primeCounting' 79 = 21 :=
  checkedStep 78 1 21 0 (by decide) pi_78 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_80 : Nat.primeCounting' 80 = 22 :=
  checkedStep 79 1 21 1 (by decide) pi_79 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_81 : Nat.primeCounting' 81 = 22 :=
  checkedStep 80 1 22 0 (by decide) pi_80 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_82 : Nat.primeCounting' 82 = 22 :=
  checkedStep 81 1 22 0 (by decide) pi_81 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_83 : Nat.primeCounting' 83 = 22 :=
  checkedStep 82 1 22 0 (by decide) pi_82 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_84 : Nat.primeCounting' 84 = 23 :=
  checkedStep 83 1 22 1 (by decide) pi_83 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_85 : Nat.primeCounting' 85 = 23 :=
  checkedStep 84 1 23 0 (by decide) pi_84 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_86 : Nat.primeCounting' 86 = 23 :=
  checkedStep 85 1 23 0 (by decide) pi_85 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_87 : Nat.primeCounting' 87 = 23 :=
  checkedStep 86 1 23 0 (by decide) pi_86 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_88 : Nat.primeCounting' 88 = 23 :=
  checkedStep 87 1 23 0 (by decide) pi_87 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_89 : Nat.primeCounting' 89 = 23 :=
  checkedStep 88 1 23 0 (by decide) pi_88 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90 : Nat.primeCounting' 90 = 24 :=
  checkedStep 89 1 23 1 (by decide) pi_89 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_91 : Nat.primeCounting' 91 = 24 :=
  checkedStep 90 1 24 0 (by decide) pi_90 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_92 : Nat.primeCounting' 92 = 24 :=
  checkedStep 91 1 24 0 (by decide) pi_91 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_93 : Nat.primeCounting' 93 = 24 :=
  checkedStep 92 1 24 0 (by decide) pi_92 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_94 : Nat.primeCounting' 94 = 24 :=
  checkedStep 93 1 24 0 (by decide) pi_93 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_95 : Nat.primeCounting' 95 = 24 :=
  checkedStep 94 1 24 0 (by decide) pi_94 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_96 : Nat.primeCounting' 96 = 24 :=
  checkedStep 95 1 24 0 (by decide) pi_95 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_97 : Nat.primeCounting' 97 = 24 :=
  checkedStep 96 1 24 0 (by decide) pi_96 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_98 : Nat.primeCounting' 98 = 25 :=
  checkedStep 97 1 24 1 (by decide) pi_97 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_99 : Nat.primeCounting' 99 = 25 :=
  checkedStep 98 1 25 0 (by decide) pi_98 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_100 : Nat.primeCounting' 100 = 25 :=
  checkedStep 99 1 25 0 (by decide) pi_99 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_101 : Nat.primeCounting' 101 = 25 :=
  checkedStep 100 1 25 0 (by decide) pi_100 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_102 : Nat.primeCounting' 102 = 26 :=
  checkedStep 101 1 25 1 (by decide) pi_101 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_103 : Nat.primeCounting' 103 = 26 :=
  checkedStep 102 1 26 0 (by decide) pi_102 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_104 : Nat.primeCounting' 104 = 27 :=
  checkedStep 103 1 26 1 (by decide) pi_103 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_105 : Nat.primeCounting' 105 = 27 :=
  checkedStep 104 1 27 0 (by decide) pi_104 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_106 : Nat.primeCounting' 106 = 27 :=
  checkedStep 105 1 27 0 (by decide) pi_105 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_107 : Nat.primeCounting' 107 = 27 :=
  checkedStep 106 1 27 0 (by decide) pi_106 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_108 : Nat.primeCounting' 108 = 28 :=
  checkedStep 107 1 27 1 (by decide) pi_107 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_109 : Nat.primeCounting' 109 = 28 :=
  checkedStep 108 1 28 0 (by decide) pi_108 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_110 : Nat.primeCounting' 110 = 29 :=
  checkedStep 109 1 28 1 (by decide) pi_109 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_111 : Nat.primeCounting' 111 = 29 :=
  checkedStep 110 1 29 0 (by decide) pi_110 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_112 : Nat.primeCounting' 112 = 29 :=
  checkedStep 111 1 29 0 (by decide) pi_111 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_113 : Nat.primeCounting' 113 = 29 :=
  checkedStep 112 1 29 0 (by decide) pi_112 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_114 : Nat.primeCounting' 114 = 30 :=
  checkedStep 113 1 29 1 (by decide) pi_113 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_115 : Nat.primeCounting' 115 = 30 :=
  checkedStep 114 1 30 0 (by decide) pi_114 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_116 : Nat.primeCounting' 116 = 30 :=
  checkedStep 115 1 30 0 (by decide) pi_115 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_117 : Nat.primeCounting' 117 = 30 :=
  checkedStep 116 1 30 0 (by decide) pi_116 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_118 : Nat.primeCounting' 118 = 30 :=
  checkedStep 117 1 30 0 (by decide) pi_117 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_119 : Nat.primeCounting' 119 = 30 :=
  checkedStep 118 1 30 0 (by decide) pi_118 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_120 : Nat.primeCounting' 120 = 30 :=
  checkedStep 119 1 30 0 (by decide) pi_119 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_121 : Nat.primeCounting' 121 = 30 :=
  checkedStep 120 1 30 0 (by decide) pi_120 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_122 : Nat.primeCounting' 122 = 30 :=
  checkedStep 121 1 30 0 (by decide) pi_121 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_123 : Nat.primeCounting' 123 = 30 :=
  checkedStep 122 1 30 0 (by decide) pi_122 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_124 : Nat.primeCounting' 124 = 30 :=
  checkedStep 123 1 30 0 (by decide) pi_123 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_125 : Nat.primeCounting' 125 = 30 :=
  checkedStep 124 1 30 0 (by decide) pi_124 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_126 : Nat.primeCounting' 126 = 30 :=
  checkedStep 125 1 30 0 (by decide) pi_125 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_127 : Nat.primeCounting' 127 = 30 :=
  checkedStep 126 1 30 0 (by decide) pi_126 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_128 : Nat.primeCounting' 128 = 31 :=
  checkedStep 127 1 30 1 (by decide) pi_127 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_129 : Nat.primeCounting' 129 = 31 :=
  checkedStep 128 1 31 0 (by decide) pi_128 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_130 : Nat.primeCounting' 130 = 31 :=
  checkedStep 129 1 31 0 (by decide) pi_129 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_131 : Nat.primeCounting' 131 = 31 :=
  checkedStep 130 1 31 0 (by decide) pi_130 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_132 : Nat.primeCounting' 132 = 32 :=
  checkedStep 131 1 31 1 (by decide) pi_131 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_133 : Nat.primeCounting' 133 = 32 :=
  checkedStep 132 1 32 0 (by decide) pi_132 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_134 : Nat.primeCounting' 134 = 32 :=
  checkedStep 133 1 32 0 (by decide) pi_133 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_135 : Nat.primeCounting' 135 = 32 :=
  checkedStep 134 1 32 0 (by decide) pi_134 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_136 : Nat.primeCounting' 136 = 32 :=
  checkedStep 135 1 32 0 (by decide) pi_135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_137 : Nat.primeCounting' 137 = 32 :=
  checkedStep 136 1 32 0 (by decide) pi_136 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_138 : Nat.primeCounting' 138 = 33 :=
  checkedStep 137 1 32 1 (by decide) pi_137 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_139 : Nat.primeCounting' 139 = 33 :=
  checkedStep 138 1 33 0 (by decide) pi_138 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_140 : Nat.primeCounting' 140 = 34 :=
  checkedStep 139 1 33 1 (by decide) pi_139 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_141 : Nat.primeCounting' 141 = 34 :=
  checkedStep 140 1 34 0 (by decide) pi_140 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_142 : Nat.primeCounting' 142 = 34 :=
  checkedStep 141 1 34 0 (by decide) pi_141 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_143 : Nat.primeCounting' 143 = 34 :=
  checkedStep 142 1 34 0 (by decide) pi_142 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_144 : Nat.primeCounting' 144 = 34 :=
  checkedStep 143 1 34 0 (by decide) pi_143 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_145 : Nat.primeCounting' 145 = 34 :=
  checkedStep 144 1 34 0 (by decide) pi_144 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_146 : Nat.primeCounting' 146 = 34 :=
  checkedStep 145 1 34 0 (by decide) pi_145 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_147 : Nat.primeCounting' 147 = 34 :=
  checkedStep 146 1 34 0 (by decide) pi_146 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_148 : Nat.primeCounting' 148 = 34 :=
  checkedStep 147 1 34 0 (by decide) pi_147 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_149 : Nat.primeCounting' 149 = 34 :=
  checkedStep 148 1 34 0 (by decide) pi_148 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_150 : Nat.primeCounting' 150 = 35 :=
  checkedStep 149 1 34 1 (by decide) pi_149 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_151 : Nat.primeCounting' 151 = 35 :=
  checkedStep 150 1 35 0 (by decide) pi_150 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_152 : Nat.primeCounting' 152 = 36 :=
  checkedStep 151 1 35 1 (by decide) pi_151 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_153 : Nat.primeCounting' 153 = 36 :=
  checkedStep 152 1 36 0 (by decide) pi_152 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_154 : Nat.primeCounting' 154 = 36 :=
  checkedStep 153 1 36 0 (by decide) pi_153 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_155 : Nat.primeCounting' 155 = 36 :=
  checkedStep 154 1 36 0 (by decide) pi_154 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_156 : Nat.primeCounting' 156 = 36 :=
  checkedStep 155 1 36 0 (by decide) pi_155 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_157 : Nat.primeCounting' 157 = 36 :=
  checkedStep 156 1 36 0 (by decide) pi_156 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_158 : Nat.primeCounting' 158 = 37 :=
  checkedStep 157 1 36 1 (by decide) pi_157 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_159 : Nat.primeCounting' 159 = 37 :=
  checkedStep 158 1 37 0 (by decide) pi_158 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_160 : Nat.primeCounting' 160 = 37 :=
  checkedStep 159 1 37 0 (by decide) pi_159 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_161 : Nat.primeCounting' 161 = 37 :=
  checkedStep 160 1 37 0 (by decide) pi_160 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_162 : Nat.primeCounting' 162 = 37 :=
  checkedStep 161 1 37 0 (by decide) pi_161 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_163 : Nat.primeCounting' 163 = 37 :=
  checkedStep 162 1 37 0 (by decide) pi_162 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_164 : Nat.primeCounting' 164 = 38 :=
  checkedStep 163 1 37 1 (by decide) pi_163 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_165 : Nat.primeCounting' 165 = 38 :=
  checkedStep 164 1 38 0 (by decide) pi_164 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_166 : Nat.primeCounting' 166 = 38 :=
  checkedStep 165 1 38 0 (by decide) pi_165 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_167 : Nat.primeCounting' 167 = 38 :=
  checkedStep 166 1 38 0 (by decide) pi_166 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_168 : Nat.primeCounting' 168 = 39 :=
  checkedStep 167 1 38 1 (by decide) pi_167 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_169 : Nat.primeCounting' 169 = 39 :=
  checkedStep 168 1 39 0 (by decide) pi_168 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_170 : Nat.primeCounting' 170 = 39 :=
  checkedStep 169 1 39 0 (by decide) pi_169 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_171 : Nat.primeCounting' 171 = 39 :=
  checkedStep 170 1 39 0 (by decide) pi_170 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_172 : Nat.primeCounting' 172 = 39 :=
  checkedStep 171 1 39 0 (by decide) pi_171 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_173 : Nat.primeCounting' 173 = 39 :=
  checkedStep 172 1 39 0 (by decide) pi_172 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_174 : Nat.primeCounting' 174 = 40 :=
  checkedStep 173 1 39 1 (by decide) pi_173 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_175 : Nat.primeCounting' 175 = 40 :=
  checkedStep 174 1 40 0 (by decide) pi_174 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_176 : Nat.primeCounting' 176 = 40 :=
  checkedStep 175 1 40 0 (by decide) pi_175 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_177 : Nat.primeCounting' 177 = 40 :=
  checkedStep 176 1 40 0 (by decide) pi_176 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_178 : Nat.primeCounting' 178 = 40 :=
  checkedStep 177 1 40 0 (by decide) pi_177 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_179 : Nat.primeCounting' 179 = 40 :=
  checkedStep 178 1 40 0 (by decide) pi_178 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_180 : Nat.primeCounting' 180 = 41 :=
  checkedStep 179 1 40 1 (by decide) pi_179 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_181 : Nat.primeCounting' 181 = 41 :=
  checkedStep 180 1 41 0 (by decide) pi_180 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_182 : Nat.primeCounting' 182 = 42 :=
  checkedStep 181 1 41 1 (by decide) pi_181 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_183 : Nat.primeCounting' 183 = 42 :=
  checkedStep 182 1 42 0 (by decide) pi_182 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_184 : Nat.primeCounting' 184 = 42 :=
  checkedStep 183 1 42 0 (by decide) pi_183 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_185 : Nat.primeCounting' 185 = 42 :=
  checkedStep 184 1 42 0 (by decide) pi_184 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_186 : Nat.primeCounting' 186 = 42 :=
  checkedStep 185 1 42 0 (by decide) pi_185 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_187 : Nat.primeCounting' 187 = 42 :=
  checkedStep 186 1 42 0 (by decide) pi_186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_188 : Nat.primeCounting' 188 = 42 :=
  checkedStep 187 1 42 0 (by decide) pi_187 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_189 : Nat.primeCounting' 189 = 42 :=
  checkedStep 188 1 42 0 (by decide) pi_188 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_190 : Nat.primeCounting' 190 = 42 :=
  checkedStep 189 1 42 0 (by decide) pi_189 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_191 : Nat.primeCounting' 191 = 42 :=
  checkedStep 190 1 42 0 (by decide) pi_190 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_192 : Nat.primeCounting' 192 = 43 :=
  checkedStep 191 1 42 1 (by decide) pi_191 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_193 : Nat.primeCounting' 193 = 43 :=
  checkedStep 192 1 43 0 (by decide) pi_192 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_194 : Nat.primeCounting' 194 = 44 :=
  checkedStep 193 1 43 1 (by decide) pi_193 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_195 : Nat.primeCounting' 195 = 44 :=
  checkedStep 194 1 44 0 (by decide) pi_194 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_196 : Nat.primeCounting' 196 = 44 :=
  checkedStep 195 1 44 0 (by decide) pi_195 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_197 : Nat.primeCounting' 197 = 44 :=
  checkedStep 196 1 44 0 (by decide) pi_196 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_198 : Nat.primeCounting' 198 = 45 :=
  checkedStep 197 1 44 1 (by decide) pi_197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_199 : Nat.primeCounting' 199 = 45 :=
  checkedStep 198 1 45 0 (by decide) pi_198 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_200 : Nat.primeCounting' 200 = 46 :=
  checkedStep 199 1 45 1 (by decide) pi_199 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_201 : Nat.primeCounting' 201 = 46 :=
  checkedStep 200 1 46 0 (by decide) pi_200 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_202 : Nat.primeCounting' 202 = 46 :=
  checkedStep 201 1 46 0 (by decide) pi_201 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_203 : Nat.primeCounting' 203 = 46 :=
  checkedStep 202 1 46 0 (by decide) pi_202 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_204 : Nat.primeCounting' 204 = 46 :=
  checkedStep 203 1 46 0 (by decide) pi_203 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_205 : Nat.primeCounting' 205 = 46 :=
  checkedStep 204 1 46 0 (by decide) pi_204 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_206 : Nat.primeCounting' 206 = 46 :=
  checkedStep 205 1 46 0 (by decide) pi_205 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_207 : Nat.primeCounting' 207 = 46 :=
  checkedStep 206 1 46 0 (by decide) pi_206 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_208 : Nat.primeCounting' 208 = 46 :=
  checkedStep 207 1 46 0 (by decide) pi_207 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_209 : Nat.primeCounting' 209 = 46 :=
  checkedStep 208 1 46 0 (by decide) pi_208 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_210 : Nat.primeCounting' 210 = 46 :=
  checkedStep 209 1 46 0 (by decide) pi_209 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_211 : Nat.primeCounting' 211 = 46 :=
  checkedStep 210 1 46 0 (by decide) pi_210 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_212 : Nat.primeCounting' 212 = 47 :=
  checkedStep 211 1 46 1 (by decide) pi_211 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_213 : Nat.primeCounting' 213 = 47 :=
  checkedStep 212 1 47 0 (by decide) pi_212 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_214 : Nat.primeCounting' 214 = 47 :=
  checkedStep 213 1 47 0 (by decide) pi_213 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_215 : Nat.primeCounting' 215 = 47 :=
  checkedStep 214 1 47 0 (by decide) pi_214 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_216 : Nat.primeCounting' 216 = 47 :=
  checkedStep 215 1 47 0 (by decide) pi_215 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_217 : Nat.primeCounting' 217 = 47 :=
  checkedStep 216 1 47 0 (by decide) pi_216 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_218 : Nat.primeCounting' 218 = 47 :=
  checkedStep 217 1 47 0 (by decide) pi_217 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_219 : Nat.primeCounting' 219 = 47 :=
  checkedStep 218 1 47 0 (by decide) pi_218 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_220 : Nat.primeCounting' 220 = 47 :=
  checkedStep 219 1 47 0 (by decide) pi_219 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_221 : Nat.primeCounting' 221 = 47 :=
  checkedStep 220 1 47 0 (by decide) pi_220 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_222 : Nat.primeCounting' 222 = 47 :=
  checkedStep 221 1 47 0 (by decide) pi_221 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_223 : Nat.primeCounting' 223 = 47 :=
  checkedStep 222 1 47 0 (by decide) pi_222 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_224 : Nat.primeCounting' 224 = 48 :=
  checkedStep 223 1 47 1 (by decide) pi_223 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_225 : Nat.primeCounting' 225 = 48 :=
  checkedStep 224 1 48 0 (by decide) pi_224 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_226 : Nat.primeCounting' 226 = 48 :=
  checkedStep 225 1 48 0 (by decide) pi_225 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_227 : Nat.primeCounting' 227 = 48 :=
  checkedStep 226 1 48 0 (by decide) pi_226 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_228 : Nat.primeCounting' 228 = 49 :=
  checkedStep 227 1 48 1 (by decide) pi_227 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_229 : Nat.primeCounting' 229 = 49 :=
  checkedStep 228 1 49 0 (by decide) pi_228 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_230 : Nat.primeCounting' 230 = 50 :=
  checkedStep 229 1 49 1 (by decide) pi_229 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_231 : Nat.primeCounting' 231 = 50 :=
  checkedStep 230 1 50 0 (by decide) pi_230 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_232 : Nat.primeCounting' 232 = 50 :=
  checkedStep 231 1 50 0 (by decide) pi_231 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_233 : Nat.primeCounting' 233 = 50 :=
  checkedStep 232 1 50 0 (by decide) pi_232 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_234 : Nat.primeCounting' 234 = 51 :=
  checkedStep 233 1 50 1 (by decide) pi_233 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_235 : Nat.primeCounting' 235 = 51 :=
  checkedStep 234 1 51 0 (by decide) pi_234 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_236 : Nat.primeCounting' 236 = 51 :=
  checkedStep 235 1 51 0 (by decide) pi_235 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_237 : Nat.primeCounting' 237 = 51 :=
  checkedStep 236 1 51 0 (by decide) pi_236 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_238 : Nat.primeCounting' 238 = 51 :=
  checkedStep 237 1 51 0 (by decide) pi_237 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_239 : Nat.primeCounting' 239 = 51 :=
  checkedStep 238 1 51 0 (by decide) pi_238 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_240 : Nat.primeCounting' 240 = 52 :=
  checkedStep 239 1 51 1 (by decide) pi_239 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_241 : Nat.primeCounting' 241 = 52 :=
  checkedStep 240 1 52 0 (by decide) pi_240 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_242 : Nat.primeCounting' 242 = 53 :=
  checkedStep 241 1 52 1 (by decide) pi_241 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_243 : Nat.primeCounting' 243 = 53 :=
  checkedStep 242 1 53 0 (by decide) pi_242 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_244 : Nat.primeCounting' 244 = 53 :=
  checkedStep 243 1 53 0 (by decide) pi_243 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_245 : Nat.primeCounting' 245 = 53 :=
  checkedStep 244 1 53 0 (by decide) pi_244 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_246 : Nat.primeCounting' 246 = 53 :=
  checkedStep 245 1 53 0 (by decide) pi_245 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_247 : Nat.primeCounting' 247 = 53 :=
  checkedStep 246 1 53 0 (by decide) pi_246 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_248 : Nat.primeCounting' 248 = 53 :=
  checkedStep 247 1 53 0 (by decide) pi_247 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_249 : Nat.primeCounting' 249 = 53 :=
  checkedStep 248 1 53 0 (by decide) pi_248 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_250 : Nat.primeCounting' 250 = 53 :=
  checkedStep 249 1 53 0 (by decide) pi_249 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_251 : Nat.primeCounting' 251 = 53 :=
  checkedStep 250 1 53 0 (by decide) pi_250 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_252 : Nat.primeCounting' 252 = 54 :=
  checkedStep 251 1 53 1 (by decide) pi_251 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_253 : Nat.primeCounting' 253 = 54 :=
  checkedStep 252 1 54 0 (by decide) pi_252 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_254 : Nat.primeCounting' 254 = 54 :=
  checkedStep 253 1 54 0 (by decide) pi_253 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_255 : Nat.primeCounting' 255 = 54 :=
  checkedStep 254 1 54 0 (by decide) pi_254 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_256 : Nat.primeCounting' 256 = 54 :=
  checkedStep 255 1 54 0 (by decide) pi_255 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_257 : Nat.primeCounting' 257 = 54 :=
  checkedStep 256 1 54 0 (by decide) pi_256 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_258 : Nat.primeCounting' 258 = 55 :=
  checkedStep 257 1 54 1 (by decide) pi_257 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_259 : Nat.primeCounting' 259 = 55 :=
  checkedStep 258 1 55 0 (by decide) pi_258 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_260 : Nat.primeCounting' 260 = 55 :=
  checkedStep 259 1 55 0 (by decide) pi_259 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_261 : Nat.primeCounting' 261 = 55 :=
  checkedStep 260 1 55 0 (by decide) pi_260 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_262 : Nat.primeCounting' 262 = 55 :=
  checkedStep 261 1 55 0 (by decide) pi_261 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_263 : Nat.primeCounting' 263 = 55 :=
  checkedStep 262 1 55 0 (by decide) pi_262 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_264 : Nat.primeCounting' 264 = 56 :=
  checkedStep 263 1 55 1 (by decide) pi_263 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_265 : Nat.primeCounting' 265 = 56 :=
  checkedStep 264 1 56 0 (by decide) pi_264 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_266 : Nat.primeCounting' 266 = 56 :=
  checkedStep 265 1 56 0 (by decide) pi_265 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_267 : Nat.primeCounting' 267 = 56 :=
  checkedStep 266 1 56 0 (by decide) pi_266 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_268 : Nat.primeCounting' 268 = 56 :=
  checkedStep 267 1 56 0 (by decide) pi_267 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_269 : Nat.primeCounting' 269 = 56 :=
  checkedStep 268 1 56 0 (by decide) pi_268 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_270 : Nat.primeCounting' 270 = 57 :=
  checkedStep 269 1 56 1 (by decide) pi_269 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_271 : Nat.primeCounting' 271 = 57 :=
  checkedStep 270 1 57 0 (by decide) pi_270 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_272 : Nat.primeCounting' 272 = 58 :=
  checkedStep 271 1 57 1 (by decide) pi_271 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_273 : Nat.primeCounting' 273 = 58 :=
  checkedStep 272 1 58 0 (by decide) pi_272 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_274 : Nat.primeCounting' 274 = 58 :=
  checkedStep 273 1 58 0 (by decide) pi_273 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_275 : Nat.primeCounting' 275 = 58 :=
  checkedStep 274 1 58 0 (by decide) pi_274 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_276 : Nat.primeCounting' 276 = 58 :=
  checkedStep 275 1 58 0 (by decide) pi_275 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_277 : Nat.primeCounting' 277 = 58 :=
  checkedStep 276 1 58 0 (by decide) pi_276 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_278 : Nat.primeCounting' 278 = 59 :=
  checkedStep 277 1 58 1 (by decide) pi_277 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_279 : Nat.primeCounting' 279 = 59 :=
  checkedStep 278 1 59 0 (by decide) pi_278 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_280 : Nat.primeCounting' 280 = 59 :=
  checkedStep 279 1 59 0 (by decide) pi_279 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_281 : Nat.primeCounting' 281 = 59 :=
  checkedStep 280 1 59 0 (by decide) pi_280 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_282 : Nat.primeCounting' 282 = 60 :=
  checkedStep 281 1 59 1 (by decide) pi_281 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_283 : Nat.primeCounting' 283 = 60 :=
  checkedStep 282 1 60 0 (by decide) pi_282 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_284 : Nat.primeCounting' 284 = 61 :=
  checkedStep 283 1 60 1 (by decide) pi_283 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_285 : Nat.primeCounting' 285 = 61 :=
  checkedStep 284 1 61 0 (by decide) pi_284 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_286 : Nat.primeCounting' 286 = 61 :=
  checkedStep 285 1 61 0 (by decide) pi_285 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_287 : Nat.primeCounting' 287 = 61 :=
  checkedStep 286 1 61 0 (by decide) pi_286 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_288 : Nat.primeCounting' 288 = 61 :=
  checkedStep 287 1 61 0 (by decide) pi_287 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_289 : Nat.primeCounting' 289 = 61 :=
  checkedStep 288 1 61 0 (by decide) pi_288 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_290 : Nat.primeCounting' 290 = 61 :=
  checkedStep 289 1 61 0 (by decide) pi_289 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_291 : Nat.primeCounting' 291 = 61 :=
  checkedStep 290 1 61 0 (by decide) pi_290 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_292 : Nat.primeCounting' 292 = 61 :=
  checkedStep 291 1 61 0 (by decide) pi_291 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_293 : Nat.primeCounting' 293 = 61 :=
  checkedStep 292 1 61 0 (by decide) pi_292 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_294 : Nat.primeCounting' 294 = 62 :=
  checkedStep 293 1 61 1 (by decide) pi_293 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_295 : Nat.primeCounting' 295 = 62 :=
  checkedStep 294 1 62 0 (by decide) pi_294 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_296 : Nat.primeCounting' 296 = 62 :=
  checkedStep 295 1 62 0 (by decide) pi_295 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_297 : Nat.primeCounting' 297 = 62 :=
  checkedStep 296 1 62 0 (by decide) pi_296 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_298 : Nat.primeCounting' 298 = 62 :=
  checkedStep 297 1 62 0 (by decide) pi_297 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_299 : Nat.primeCounting' 299 = 62 :=
  checkedStep 298 1 62 0 (by decide) pi_298 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_300 : Nat.primeCounting' 300 = 62 :=
  checkedStep 299 1 62 0 (by decide) pi_299 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_301 : Nat.primeCounting' 301 = 62 :=
  checkedStep 300 1 62 0 (by decide) pi_300 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_302 : Nat.primeCounting' 302 = 62 :=
  checkedStep 301 1 62 0 (by decide) pi_301 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_303 : Nat.primeCounting' 303 = 62 :=
  checkedStep 302 1 62 0 (by decide) pi_302 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_304 : Nat.primeCounting' 304 = 62 :=
  checkedStep 303 1 62 0 (by decide) pi_303 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_305 : Nat.primeCounting' 305 = 62 :=
  checkedStep 304 1 62 0 (by decide) pi_304 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_306 : Nat.primeCounting' 306 = 62 :=
  checkedStep 305 1 62 0 (by decide) pi_305 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_307 : Nat.primeCounting' 307 = 62 :=
  checkedStep 306 1 62 0 (by decide) pi_306 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_308 : Nat.primeCounting' 308 = 63 :=
  checkedStep 307 1 62 1 (by decide) pi_307 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_309 : Nat.primeCounting' 309 = 63 :=
  checkedStep 308 1 63 0 (by decide) pi_308 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_310 : Nat.primeCounting' 310 = 63 :=
  checkedStep 309 1 63 0 (by decide) pi_309 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_311 : Nat.primeCounting' 311 = 63 :=
  checkedStep 310 1 63 0 (by decide) pi_310 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_312 : Nat.primeCounting' 312 = 64 :=
  checkedStep 311 1 63 1 (by decide) pi_311 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_313 : Nat.primeCounting' 313 = 64 :=
  checkedStep 312 1 64 0 (by decide) pi_312 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_314 : Nat.primeCounting' 314 = 65 :=
  checkedStep 313 1 64 1 (by decide) pi_313 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_315 : Nat.primeCounting' 315 = 65 :=
  checkedStep 314 1 65 0 (by decide) pi_314 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_316 : Nat.primeCounting' 316 = 65 :=
  checkedStep 315 1 65 0 (by decide) pi_315 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_317 : Nat.primeCounting' 317 = 65 :=
  checkedStep 316 1 65 0 (by decide) pi_316 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_318 : Nat.primeCounting' 318 = 66 :=
  checkedStep 317 1 65 1 (by decide) pi_317 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_319 : Nat.primeCounting' 319 = 66 :=
  checkedStep 318 1 66 0 (by decide) pi_318 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_320 : Nat.primeCounting' 320 = 66 :=
  checkedStep 319 1 66 0 (by decide) pi_319 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_321 : Nat.primeCounting' 321 = 66 :=
  checkedStep 320 1 66 0 (by decide) pi_320 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_322 : Nat.primeCounting' 322 = 66 :=
  checkedStep 321 1 66 0 (by decide) pi_321 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_323 : Nat.primeCounting' 323 = 66 :=
  checkedStep 322 1 66 0 (by decide) pi_322 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_324 : Nat.primeCounting' 324 = 66 :=
  checkedStep 323 1 66 0 (by decide) pi_323 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_325 : Nat.primeCounting' 325 = 66 :=
  checkedStep 324 1 66 0 (by decide) pi_324 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_326 : Nat.primeCounting' 326 = 66 :=
  checkedStep 325 1 66 0 (by decide) pi_325 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_327 : Nat.primeCounting' 327 = 66 :=
  checkedStep 326 1 66 0 (by decide) pi_326 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_328 : Nat.primeCounting' 328 = 66 :=
  checkedStep 327 1 66 0 (by decide) pi_327 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_329 : Nat.primeCounting' 329 = 66 :=
  checkedStep 328 1 66 0 (by decide) pi_328 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_330 : Nat.primeCounting' 330 = 66 :=
  checkedStep 329 1 66 0 (by decide) pi_329 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_331 : Nat.primeCounting' 331 = 66 :=
  checkedStep 330 1 66 0 (by decide) pi_330 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_332 : Nat.primeCounting' 332 = 67 :=
  checkedStep 331 1 66 1 (by decide) pi_331 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_333 : Nat.primeCounting' 333 = 67 :=
  checkedStep 332 1 67 0 (by decide) pi_332 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_334 : Nat.primeCounting' 334 = 67 :=
  checkedStep 333 1 67 0 (by decide) pi_333 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_335 : Nat.primeCounting' 335 = 67 :=
  checkedStep 334 1 67 0 (by decide) pi_334 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_336 : Nat.primeCounting' 336 = 67 :=
  checkedStep 335 1 67 0 (by decide) pi_335 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_337 : Nat.primeCounting' 337 = 67 :=
  checkedStep 336 1 67 0 (by decide) pi_336 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_338 : Nat.primeCounting' 338 = 68 :=
  checkedStep 337 1 67 1 (by decide) pi_337 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_339 : Nat.primeCounting' 339 = 68 :=
  checkedStep 338 1 68 0 (by decide) pi_338 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_340 : Nat.primeCounting' 340 = 68 :=
  checkedStep 339 1 68 0 (by decide) pi_339 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_341 : Nat.primeCounting' 341 = 68 :=
  checkedStep 340 1 68 0 (by decide) pi_340 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_342 : Nat.primeCounting' 342 = 68 :=
  checkedStep 341 1 68 0 (by decide) pi_341 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_343 : Nat.primeCounting' 343 = 68 :=
  checkedStep 342 1 68 0 (by decide) pi_342 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_344 : Nat.primeCounting' 344 = 68 :=
  checkedStep 343 1 68 0 (by decide) pi_343 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_345 : Nat.primeCounting' 345 = 68 :=
  checkedStep 344 1 68 0 (by decide) pi_344 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_346 : Nat.primeCounting' 346 = 68 :=
  checkedStep 345 1 68 0 (by decide) pi_345 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_347 : Nat.primeCounting' 347 = 68 :=
  checkedStep 346 1 68 0 (by decide) pi_346 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_348 : Nat.primeCounting' 348 = 69 :=
  checkedStep 347 1 68 1 (by decide) pi_347 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_349 : Nat.primeCounting' 349 = 69 :=
  checkedStep 348 1 69 0 (by decide) pi_348 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_350 : Nat.primeCounting' 350 = 70 :=
  checkedStep 349 1 69 1 (by decide) pi_349 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_351 : Nat.primeCounting' 351 = 70 :=
  checkedStep 350 1 70 0 (by decide) pi_350 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_352 : Nat.primeCounting' 352 = 70 :=
  checkedStep 351 1 70 0 (by decide) pi_351 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_353 : Nat.primeCounting' 353 = 70 :=
  checkedStep 352 1 70 0 (by decide) pi_352 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_354 : Nat.primeCounting' 354 = 71 :=
  checkedStep 353 1 70 1 (by decide) pi_353 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_355 : Nat.primeCounting' 355 = 71 :=
  checkedStep 354 1 71 0 (by decide) pi_354 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_356 : Nat.primeCounting' 356 = 71 :=
  checkedStep 355 1 71 0 (by decide) pi_355 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_357 : Nat.primeCounting' 357 = 71 :=
  checkedStep 356 1 71 0 (by decide) pi_356 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_358 : Nat.primeCounting' 358 = 71 :=
  checkedStep 357 1 71 0 (by decide) pi_357 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_359 : Nat.primeCounting' 359 = 71 :=
  checkedStep 358 1 71 0 (by decide) pi_358 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_360 : Nat.primeCounting' 360 = 72 :=
  checkedStep 359 1 71 1 (by decide) pi_359 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_361 : Nat.primeCounting' 361 = 72 :=
  checkedStep 360 1 72 0 (by decide) pi_360 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_362 : Nat.primeCounting' 362 = 72 :=
  checkedStep 361 1 72 0 (by decide) pi_361 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_363 : Nat.primeCounting' 363 = 72 :=
  checkedStep 362 1 72 0 (by decide) pi_362 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_364 : Nat.primeCounting' 364 = 72 :=
  checkedStep 363 1 72 0 (by decide) pi_363 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_365 : Nat.primeCounting' 365 = 72 :=
  checkedStep 364 1 72 0 (by decide) pi_364 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_366 : Nat.primeCounting' 366 = 72 :=
  checkedStep 365 1 72 0 (by decide) pi_365 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_367 : Nat.primeCounting' 367 = 72 :=
  checkedStep 366 1 72 0 (by decide) pi_366 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_368 : Nat.primeCounting' 368 = 73 :=
  checkedStep 367 1 72 1 (by decide) pi_367 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_369 : Nat.primeCounting' 369 = 73 :=
  checkedStep 368 1 73 0 (by decide) pi_368 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_370 : Nat.primeCounting' 370 = 73 :=
  checkedStep 369 1 73 0 (by decide) pi_369 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_371 : Nat.primeCounting' 371 = 73 :=
  checkedStep 370 1 73 0 (by decide) pi_370 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_372 : Nat.primeCounting' 372 = 73 :=
  checkedStep 371 1 73 0 (by decide) pi_371 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_373 : Nat.primeCounting' 373 = 73 :=
  checkedStep 372 1 73 0 (by decide) pi_372 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_374 : Nat.primeCounting' 374 = 74 :=
  checkedStep 373 1 73 1 (by decide) pi_373 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_375 : Nat.primeCounting' 375 = 74 :=
  checkedStep 374 1 74 0 (by decide) pi_374 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_376 : Nat.primeCounting' 376 = 74 :=
  checkedStep 375 1 74 0 (by decide) pi_375 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_377 : Nat.primeCounting' 377 = 74 :=
  checkedStep 376 1 74 0 (by decide) pi_376 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_378 : Nat.primeCounting' 378 = 74 :=
  checkedStep 377 1 74 0 (by decide) pi_377 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_379 : Nat.primeCounting' 379 = 74 :=
  checkedStep 378 1 74 0 (by decide) pi_378 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_380 : Nat.primeCounting' 380 = 75 :=
  checkedStep 379 1 74 1 (by decide) pi_379 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_381 : Nat.primeCounting' 381 = 75 :=
  checkedStep 380 1 75 0 (by decide) pi_380 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_382 : Nat.primeCounting' 382 = 75 :=
  checkedStep 381 1 75 0 (by decide) pi_381 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_383 : Nat.primeCounting' 383 = 75 :=
  checkedStep 382 1 75 0 (by decide) pi_382 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_384 : Nat.primeCounting' 384 = 76 :=
  checkedStep 383 1 75 1 (by decide) pi_383 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_385 : Nat.primeCounting' 385 = 76 :=
  checkedStep 384 1 76 0 (by decide) pi_384 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_386 : Nat.primeCounting' 386 = 76 :=
  checkedStep 385 1 76 0 (by decide) pi_385 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_387 : Nat.primeCounting' 387 = 76 :=
  checkedStep 386 1 76 0 (by decide) pi_386 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_388 : Nat.primeCounting' 388 = 76 :=
  checkedStep 387 1 76 0 (by decide) pi_387 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_389 : Nat.primeCounting' 389 = 76 :=
  checkedStep 388 1 76 0 (by decide) pi_388 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_390 : Nat.primeCounting' 390 = 77 :=
  checkedStep 389 1 76 1 (by decide) pi_389 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_391 : Nat.primeCounting' 391 = 77 :=
  checkedStep 390 1 77 0 (by decide) pi_390 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_392 : Nat.primeCounting' 392 = 77 :=
  checkedStep 391 1 77 0 (by decide) pi_391 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_393 : Nat.primeCounting' 393 = 77 :=
  checkedStep 392 1 77 0 (by decide) pi_392 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_394 : Nat.primeCounting' 394 = 77 :=
  checkedStep 393 1 77 0 (by decide) pi_393 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_395 : Nat.primeCounting' 395 = 77 :=
  checkedStep 394 1 77 0 (by decide) pi_394 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_396 : Nat.primeCounting' 396 = 77 :=
  checkedStep 395 1 77 0 (by decide) pi_395 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_397 : Nat.primeCounting' 397 = 77 :=
  checkedStep 396 1 77 0 (by decide) pi_396 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_398 : Nat.primeCounting' 398 = 78 :=
  checkedStep 397 1 77 1 (by decide) pi_397 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_399 : Nat.primeCounting' 399 = 78 :=
  checkedStep 398 1 78 0 (by decide) pi_398 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_400 : Nat.primeCounting' 400 = 78 :=
  checkedStep 399 1 78 0 (by decide) pi_399 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_401 : Nat.primeCounting' 401 = 78 :=
  checkedStep 400 1 78 0 (by decide) pi_400 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_402 : Nat.primeCounting' 402 = 79 :=
  checkedStep 401 1 78 1 (by decide) pi_401 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_403 : Nat.primeCounting' 403 = 79 :=
  checkedStep 402 1 79 0 (by decide) pi_402 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_404 : Nat.primeCounting' 404 = 79 :=
  checkedStep 403 1 79 0 (by decide) pi_403 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_405 : Nat.primeCounting' 405 = 79 :=
  checkedStep 404 1 79 0 (by decide) pi_404 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_406 : Nat.primeCounting' 406 = 79 :=
  checkedStep 405 1 79 0 (by decide) pi_405 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_407 : Nat.primeCounting' 407 = 79 :=
  checkedStep 406 1 79 0 (by decide) pi_406 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_408 : Nat.primeCounting' 408 = 79 :=
  checkedStep 407 1 79 0 (by decide) pi_407 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_409 : Nat.primeCounting' 409 = 79 :=
  checkedStep 408 1 79 0 (by decide) pi_408 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_410 : Nat.primeCounting' 410 = 80 :=
  checkedStep 409 1 79 1 (by decide) pi_409 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_411 : Nat.primeCounting' 411 = 80 :=
  checkedStep 410 1 80 0 (by decide) pi_410 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_412 : Nat.primeCounting' 412 = 80 :=
  checkedStep 411 1 80 0 (by decide) pi_411 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_413 : Nat.primeCounting' 413 = 80 :=
  checkedStep 412 1 80 0 (by decide) pi_412 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_414 : Nat.primeCounting' 414 = 80 :=
  checkedStep 413 1 80 0 (by decide) pi_413 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_415 : Nat.primeCounting' 415 = 80 :=
  checkedStep 414 1 80 0 (by decide) pi_414 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_416 : Nat.primeCounting' 416 = 80 :=
  checkedStep 415 1 80 0 (by decide) pi_415 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_417 : Nat.primeCounting' 417 = 80 :=
  checkedStep 416 1 80 0 (by decide) pi_416 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_418 : Nat.primeCounting' 418 = 80 :=
  checkedStep 417 1 80 0 (by decide) pi_417 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_419 : Nat.primeCounting' 419 = 80 :=
  checkedStep 418 1 80 0 (by decide) pi_418 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_420 : Nat.primeCounting' 420 = 81 :=
  checkedStep 419 1 80 1 (by decide) pi_419 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_421 : Nat.primeCounting' 421 = 81 :=
  checkedStep 420 1 81 0 (by decide) pi_420 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_422 : Nat.primeCounting' 422 = 82 :=
  checkedStep 421 1 81 1 (by decide) pi_421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_423 : Nat.primeCounting' 423 = 82 :=
  checkedStep 422 1 82 0 (by decide) pi_422 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_424 : Nat.primeCounting' 424 = 82 :=
  checkedStep 423 1 82 0 (by decide) pi_423 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_425 : Nat.primeCounting' 425 = 82 :=
  checkedStep 424 1 82 0 (by decide) pi_424 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_426 : Nat.primeCounting' 426 = 82 :=
  checkedStep 425 1 82 0 (by decide) pi_425 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_427 : Nat.primeCounting' 427 = 82 :=
  checkedStep 426 1 82 0 (by decide) pi_426 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_428 : Nat.primeCounting' 428 = 82 :=
  checkedStep 427 1 82 0 (by decide) pi_427 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_429 : Nat.primeCounting' 429 = 82 :=
  checkedStep 428 1 82 0 (by decide) pi_428 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_430 : Nat.primeCounting' 430 = 82 :=
  checkedStep 429 1 82 0 (by decide) pi_429 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_431 : Nat.primeCounting' 431 = 82 :=
  checkedStep 430 1 82 0 (by decide) pi_430 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_432 : Nat.primeCounting' 432 = 83 :=
  checkedStep 431 1 82 1 (by decide) pi_431 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_433 : Nat.primeCounting' 433 = 83 :=
  checkedStep 432 1 83 0 (by decide) pi_432 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_434 : Nat.primeCounting' 434 = 84 :=
  checkedStep 433 1 83 1 (by decide) pi_433 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_435 : Nat.primeCounting' 435 = 84 :=
  checkedStep 434 1 84 0 (by decide) pi_434 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_436 : Nat.primeCounting' 436 = 84 :=
  checkedStep 435 1 84 0 (by decide) pi_435 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_437 : Nat.primeCounting' 437 = 84 :=
  checkedStep 436 1 84 0 (by decide) pi_436 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_438 : Nat.primeCounting' 438 = 84 :=
  checkedStep 437 1 84 0 (by decide) pi_437 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_439 : Nat.primeCounting' 439 = 84 :=
  checkedStep 438 1 84 0 (by decide) pi_438 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_440 : Nat.primeCounting' 440 = 85 :=
  checkedStep 439 1 84 1 (by decide) pi_439 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_441 : Nat.primeCounting' 441 = 85 :=
  checkedStep 440 1 85 0 (by decide) pi_440 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_442 : Nat.primeCounting' 442 = 85 :=
  checkedStep 441 1 85 0 (by decide) pi_441 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_443 : Nat.primeCounting' 443 = 85 :=
  checkedStep 442 1 85 0 (by decide) pi_442 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_444 : Nat.primeCounting' 444 = 86 :=
  checkedStep 443 1 85 1 (by decide) pi_443 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_445 : Nat.primeCounting' 445 = 86 :=
  checkedStep 444 1 86 0 (by decide) pi_444 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_446 : Nat.primeCounting' 446 = 86 :=
  checkedStep 445 1 86 0 (by decide) pi_445 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_447 : Nat.primeCounting' 447 = 86 :=
  checkedStep 446 1 86 0 (by decide) pi_446 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_448 : Nat.primeCounting' 448 = 86 :=
  checkedStep 447 1 86 0 (by decide) pi_447 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_449 : Nat.primeCounting' 449 = 86 :=
  checkedStep 448 1 86 0 (by decide) pi_448 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_450 : Nat.primeCounting' 450 = 87 :=
  checkedStep 449 1 86 1 (by decide) pi_449 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_451 : Nat.primeCounting' 451 = 87 :=
  checkedStep 450 1 87 0 (by decide) pi_450 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_452 : Nat.primeCounting' 452 = 87 :=
  checkedStep 451 1 87 0 (by decide) pi_451 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_453 : Nat.primeCounting' 453 = 87 :=
  checkedStep 452 1 87 0 (by decide) pi_452 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_454 : Nat.primeCounting' 454 = 87 :=
  checkedStep 453 1 87 0 (by decide) pi_453 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_455 : Nat.primeCounting' 455 = 87 :=
  checkedStep 454 1 87 0 (by decide) pi_454 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_456 : Nat.primeCounting' 456 = 87 :=
  checkedStep 455 1 87 0 (by decide) pi_455 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_457 : Nat.primeCounting' 457 = 87 :=
  checkedStep 456 1 87 0 (by decide) pi_456 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_458 : Nat.primeCounting' 458 = 88 :=
  checkedStep 457 1 87 1 (by decide) pi_457 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_459 : Nat.primeCounting' 459 = 88 :=
  checkedStep 458 1 88 0 (by decide) pi_458 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_460 : Nat.primeCounting' 460 = 88 :=
  checkedStep 459 1 88 0 (by decide) pi_459 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_461 : Nat.primeCounting' 461 = 88 :=
  checkedStep 460 1 88 0 (by decide) pi_460 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_462 : Nat.primeCounting' 462 = 89 :=
  checkedStep 461 1 88 1 (by decide) pi_461 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_463 : Nat.primeCounting' 463 = 89 :=
  checkedStep 462 1 89 0 (by decide) pi_462 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_464 : Nat.primeCounting' 464 = 90 :=
  checkedStep 463 1 89 1 (by decide) pi_463 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_465 : Nat.primeCounting' 465 = 90 :=
  checkedStep 464 1 90 0 (by decide) pi_464 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_466 : Nat.primeCounting' 466 = 90 :=
  checkedStep 465 1 90 0 (by decide) pi_465 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_467 : Nat.primeCounting' 467 = 90 :=
  checkedStep 466 1 90 0 (by decide) pi_466 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_468 : Nat.primeCounting' 468 = 91 :=
  checkedStep 467 1 90 1 (by decide) pi_467 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_469 : Nat.primeCounting' 469 = 91 :=
  checkedStep 468 1 91 0 (by decide) pi_468 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_470 : Nat.primeCounting' 470 = 91 :=
  checkedStep 469 1 91 0 (by decide) pi_469 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_471 : Nat.primeCounting' 471 = 91 :=
  checkedStep 470 1 91 0 (by decide) pi_470 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_472 : Nat.primeCounting' 472 = 91 :=
  checkedStep 471 1 91 0 (by decide) pi_471 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_473 : Nat.primeCounting' 473 = 91 :=
  checkedStep 472 1 91 0 (by decide) pi_472 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_474 : Nat.primeCounting' 474 = 91 :=
  checkedStep 473 1 91 0 (by decide) pi_473 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_475 : Nat.primeCounting' 475 = 91 :=
  checkedStep 474 1 91 0 (by decide) pi_474 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_476 : Nat.primeCounting' 476 = 91 :=
  checkedStep 475 1 91 0 (by decide) pi_475 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_477 : Nat.primeCounting' 477 = 91 :=
  checkedStep 476 1 91 0 (by decide) pi_476 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_478 : Nat.primeCounting' 478 = 91 :=
  checkedStep 477 1 91 0 (by decide) pi_477 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_479 : Nat.primeCounting' 479 = 91 :=
  checkedStep 478 1 91 0 (by decide) pi_478 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_480 : Nat.primeCounting' 480 = 92 :=
  checkedStep 479 1 91 1 (by decide) pi_479 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_481 : Nat.primeCounting' 481 = 92 :=
  checkedStep 480 1 92 0 (by decide) pi_480 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_482 : Nat.primeCounting' 482 = 92 :=
  checkedStep 481 1 92 0 (by decide) pi_481 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_483 : Nat.primeCounting' 483 = 92 :=
  checkedStep 482 1 92 0 (by decide) pi_482 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_484 : Nat.primeCounting' 484 = 92 :=
  checkedStep 483 1 92 0 (by decide) pi_483 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_485 : Nat.primeCounting' 485 = 92 :=
  checkedStep 484 1 92 0 (by decide) pi_484 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_486 : Nat.primeCounting' 486 = 92 :=
  checkedStep 485 1 92 0 (by decide) pi_485 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_487 : Nat.primeCounting' 487 = 92 :=
  checkedStep 486 1 92 0 (by decide) pi_486 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_488 : Nat.primeCounting' 488 = 93 :=
  checkedStep 487 1 92 1 (by decide) pi_487 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_489 : Nat.primeCounting' 489 = 93 :=
  checkedStep 488 1 93 0 (by decide) pi_488 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_490 : Nat.primeCounting' 490 = 93 :=
  checkedStep 489 1 93 0 (by decide) pi_489 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_491 : Nat.primeCounting' 491 = 93 :=
  checkedStep 490 1 93 0 (by decide) pi_490 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_492 : Nat.primeCounting' 492 = 94 :=
  checkedStep 491 1 93 1 (by decide) pi_491 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_493 : Nat.primeCounting' 493 = 94 :=
  checkedStep 492 1 94 0 (by decide) pi_492 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_494 : Nat.primeCounting' 494 = 94 :=
  checkedStep 493 1 94 0 (by decide) pi_493 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_495 : Nat.primeCounting' 495 = 94 :=
  checkedStep 494 1 94 0 (by decide) pi_494 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_496 : Nat.primeCounting' 496 = 94 :=
  checkedStep 495 1 94 0 (by decide) pi_495 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_497 : Nat.primeCounting' 497 = 94 :=
  checkedStep 496 1 94 0 (by decide) pi_496 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_498 : Nat.primeCounting' 498 = 94 :=
  checkedStep 497 1 94 0 (by decide) pi_497 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_499 : Nat.primeCounting' 499 = 94 :=
  checkedStep 498 1 94 0 (by decide) pi_498 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_500 : Nat.primeCounting' 500 = 95 :=
  checkedStep 499 1 94 1 (by decide) pi_499 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_501 : Nat.primeCounting' 501 = 95 :=
  checkedStep 500 1 95 0 (by decide) pi_500 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_503 : Nat.primeCounting' 503 = 95 :=
  checkedStep 501 2 95 0 (by decide) pi_501 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_504 : Nat.primeCounting' 504 = 96 :=
  checkedStep 503 1 95 1 (by decide) pi_503 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_505 : Nat.primeCounting' 505 = 96 :=
  checkedStep 504 1 96 0 (by decide) pi_504 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_506 : Nat.primeCounting' 506 = 96 :=
  checkedStep 505 1 96 0 (by decide) pi_505 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_507 : Nat.primeCounting' 507 = 96 :=
  checkedStep 506 1 96 0 (by decide) pi_506 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_508 : Nat.primeCounting' 508 = 96 :=
  checkedStep 507 1 96 0 (by decide) pi_507 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_509 : Nat.primeCounting' 509 = 96 :=
  checkedStep 508 1 96 0 (by decide) pi_508 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_520 : Nat.primeCounting' 520 = 97 :=
  checkedStep 509 11 96 1 (by decide) pi_509 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_521 : Nat.primeCounting' 521 = 97 :=
  checkedStep 520 1 97 0 (by decide) pi_520 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_524 : Nat.primeCounting' 524 = 99 :=
  checkedStep 521 3 97 2 (by decide) pi_521 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_525 : Nat.primeCounting' 525 = 99 :=
  checkedStep 524 1 99 0 (by decide) pi_524 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_526 : Nat.primeCounting' 526 = 99 :=
  checkedStep 525 1 99 0 (by decide) pi_525 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_527 : Nat.primeCounting' 527 = 99 :=
  checkedStep 526 1 99 0 (by decide) pi_526 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_536 : Nat.primeCounting' 536 = 99 :=
  checkedStep 527 9 99 0 (by decide) pi_527 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_537 : Nat.primeCounting' 537 = 99 :=
  checkedStep 536 1 99 0 (by decide) pi_536 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_538 : Nat.primeCounting' 538 = 99 :=
  checkedStep 537 1 99 0 (by decide) pi_537 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_539 : Nat.primeCounting' 539 = 99 :=
  checkedStep 538 1 99 0 (by decide) pi_538 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_540 : Nat.primeCounting' 540 = 99 :=
  checkedStep 539 1 99 0 (by decide) pi_539 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_541 : Nat.primeCounting' 541 = 99 :=
  checkedStep 540 1 99 0 (by decide) pi_540 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_542 : Nat.primeCounting' 542 = 100 :=
  checkedStep 541 1 99 1 (by decide) pi_541 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_543 : Nat.primeCounting' 543 = 100 :=
  checkedStep 542 1 100 0 (by decide) pi_542 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_544 : Nat.primeCounting' 544 = 100 :=
  checkedStep 543 1 100 0 (by decide) pi_543 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_545 : Nat.primeCounting' 545 = 100 :=
  checkedStep 544 1 100 0 (by decide) pi_544 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_546 : Nat.primeCounting' 546 = 100 :=
  checkedStep 545 1 100 0 (by decide) pi_545 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_547 : Nat.primeCounting' 547 = 100 :=
  checkedStep 546 1 100 0 (by decide) pi_546 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_563 : Nat.primeCounting' 563 = 102 :=
  checkedStep 547 16 100 2 (by decide) pi_547 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_564 : Nat.primeCounting' 564 = 103 :=
  checkedStep 563 1 102 1 (by decide) pi_563 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_565 : Nat.primeCounting' 565 = 103 :=
  checkedStep 564 1 103 0 (by decide) pi_564 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_573 : Nat.primeCounting' 573 = 105 :=
  checkedStep 565 8 103 2 (by decide) pi_565 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_574 : Nat.primeCounting' 574 = 105 :=
  checkedStep 573 1 105 0 (by decide) pi_573 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_575 : Nat.primeCounting' 575 = 105 :=
  checkedStep 574 1 105 0 (by decide) pi_574 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_576 : Nat.primeCounting' 576 = 105 :=
  checkedStep 575 1 105 0 (by decide) pi_575 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_577 : Nat.primeCounting' 577 = 105 :=
  checkedStep 576 1 105 0 (by decide) pi_576 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_580 : Nat.primeCounting' 580 = 106 :=
  checkedStep 577 3 105 1 (by decide) pi_577 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_584 : Nat.primeCounting' 584 = 106 :=
  checkedStep 580 4 106 0 (by decide) pi_580 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_585 : Nat.primeCounting' 585 = 106 :=
  checkedStep 584 1 106 0 (by decide) pi_584 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_590 : Nat.primeCounting' 590 = 107 :=
  checkedStep 585 5 106 1 (by decide) pi_585 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_591 : Nat.primeCounting' 591 = 107 :=
  checkedStep 590 1 107 0 (by decide) pi_590 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_592 : Nat.primeCounting' 592 = 107 :=
  checkedStep 591 1 107 0 (by decide) pi_591 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_593 : Nat.primeCounting' 593 = 107 :=
  checkedStep 592 1 107 0 (by decide) pi_592 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_608 : Nat.primeCounting' 608 = 111 :=
  checkedStep 593 15 107 4 (by decide) pi_593 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_609 : Nat.primeCounting' 609 = 111 :=
  checkedStep 608 1 111 0 (by decide) pi_608 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_648 : Nat.primeCounting' 648 = 118 :=
  checkedStep 609 39 111 7 (by decide) pi_609 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_661 : Nat.primeCounting' 661 = 120 :=
  checkedStep 648 13 118 2 (by decide) pi_648 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_684 : Nat.primeCounting' 684 = 124 :=
  checkedStep 661 23 120 4 (by decide) pi_661 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_685 : Nat.primeCounting' 685 = 124 :=
  checkedStep 684 1 124 0 (by decide) pi_684 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_690 : Nat.primeCounting' 690 = 124 :=
  checkedStep 685 5 124 0 (by decide) pi_685 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_702 : Nat.primeCounting' 702 = 126 :=
  checkedStep 690 12 124 2 (by decide) pi_690 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_703 : Nat.primeCounting' 703 = 126 :=
  checkedStep 702 1 126 0 (by decide) pi_702 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_704 : Nat.primeCounting' 704 = 126 :=
  checkedStep 703 1 126 0 (by decide) pi_703 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_705 : Nat.primeCounting' 705 = 126 :=
  checkedStep 704 1 126 0 (by decide) pi_704 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_706 : Nat.primeCounting' 706 = 126 :=
  checkedStep 705 1 126 0 (by decide) pi_705 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_707 : Nat.primeCounting' 707 = 126 :=
  checkedStep 706 1 126 0 (by decide) pi_706 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_708 : Nat.primeCounting' 708 = 126 :=
  checkedStep 707 1 126 0 (by decide) pi_707 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_721 : Nat.primeCounting' 721 = 128 :=
  checkedStep 708 13 126 2 (by decide) pi_708 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_722 : Nat.primeCounting' 722 = 128 :=
  checkedStep 721 1 128 0 (by decide) pi_721 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_964 : Nat.primeCounting' 964 = 162 :=
  checkedStep 722 242 128 34 (by decide) pi_722 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_965 : Nat.primeCounting' 965 = 162 :=
  checkedStep 964 1 162 0 (by decide) pi_964 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_994 : Nat.primeCounting' 994 = 167 :=
  checkedStep 965 29 162 5 (by decide) pi_965 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_995 : Nat.primeCounting' 995 = 167 :=
  checkedStep 994 1 167 0 (by decide) pi_994 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_996 : Nat.primeCounting' 996 = 167 :=
  checkedStep 995 1 167 0 (by decide) pi_995 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_997 : Nat.primeCounting' 997 = 167 :=
  checkedStep 996 1 167 0 (by decide) pi_996 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1000 : Nat.primeCounting' 1000 = 168 :=
  checkedStep 997 3 167 1 (by decide) pi_997 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1001 : Nat.primeCounting' 1001 = 168 :=
  checkedStep 1000 1 168 0 (by decide) pi_1000 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1016 : Nat.primeCounting' 1016 = 170 :=
  checkedStep 1001 15 168 2 (by decide) pi_1001 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1017 : Nat.primeCounting' 1017 = 170 :=
  checkedStep 1016 1 170 0 (by decide) pi_1016 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1018 : Nat.primeCounting' 1018 = 170 :=
  checkedStep 1017 1 170 0 (by decide) pi_1017 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1019 : Nat.primeCounting' 1019 = 170 :=
  checkedStep 1018 1 170 0 (by decide) pi_1018 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1026 : Nat.primeCounting' 1026 = 172 :=
  checkedStep 1019 7 170 2 (by decide) pi_1019 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1027 : Nat.primeCounting' 1027 = 172 :=
  checkedStep 1026 1 172 0 (by decide) pi_1026 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1028 : Nat.primeCounting' 1028 = 172 :=
  checkedStep 1027 1 172 0 (by decide) pi_1027 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1029 : Nat.primeCounting' 1029 = 172 :=
  checkedStep 1028 1 172 0 (by decide) pi_1028 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1030 : Nat.primeCounting' 1030 = 172 :=
  checkedStep 1029 1 172 0 (by decide) pi_1029 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1031 : Nat.primeCounting' 1031 = 172 :=
  checkedStep 1030 1 172 0 (by decide) pi_1030 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1050 : Nat.primeCounting' 1050 = 176 :=
  checkedStep 1031 19 172 4 (by decide) pi_1031 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1078 : Nat.primeCounting' 1078 = 180 :=
  checkedStep 1050 28 176 4 (by decide) pi_1050 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1079 : Nat.primeCounting' 1079 = 180 :=
  checkedStep 1078 1 180 0 (by decide) pi_1078 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1080 : Nat.primeCounting' 1080 = 180 :=
  checkedStep 1079 1 180 0 (by decide) pi_1079 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1081 : Nat.primeCounting' 1081 = 180 :=
  checkedStep 1080 1 180 0 (by decide) pi_1080 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1082 : Nat.primeCounting' 1082 = 180 :=
  checkedStep 1081 1 180 0 (by decide) pi_1081 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1083 : Nat.primeCounting' 1083 = 180 :=
  checkedStep 1082 1 180 0 (by decide) pi_1082 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1084 : Nat.primeCounting' 1084 = 180 :=
  checkedStep 1083 1 180 0 (by decide) pi_1083 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1085 : Nat.primeCounting' 1085 = 180 :=
  checkedStep 1084 1 180 0 (by decide) pi_1084 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1211 : Nat.primeCounting' 1211 = 197 :=
  checkedStep 1085 126 180 17 (by decide) pi_1085 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1212 : Nat.primeCounting' 1212 = 197 :=
  checkedStep 1211 1 197 0 (by decide) pi_1211 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1340 : Nat.primeCounting' 1340 = 217 :=
  checkedStep 1212 128 197 20 (by decide) pi_1212 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1341 : Nat.primeCounting' 1341 = 217 :=
  checkedStep 1340 1 217 0 (by decide) pi_1340 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1342 : Nat.primeCounting' 1342 = 217 :=
  checkedStep 1341 1 217 0 (by decide) pi_1341 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1343 : Nat.primeCounting' 1343 = 217 :=
  checkedStep 1342 1 217 0 (by decide) pi_1342 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1344 : Nat.primeCounting' 1344 = 217 :=
  checkedStep 1343 1 217 0 (by decide) pi_1343 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1345 : Nat.primeCounting' 1345 = 217 :=
  checkedStep 1344 1 217 0 (by decide) pi_1344 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1346 : Nat.primeCounting' 1346 = 217 :=
  checkedStep 1345 1 217 0 (by decide) pi_1345 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1347 : Nat.primeCounting' 1347 = 217 :=
  checkedStep 1346 1 217 0 (by decide) pi_1346 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1348 : Nat.primeCounting' 1348 = 217 :=
  checkedStep 1347 1 217 0 (by decide) pi_1347 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1349 : Nat.primeCounting' 1349 = 217 :=
  checkedStep 1348 1 217 0 (by decide) pi_1348 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1434 : Nat.primeCounting' 1434 = 227 :=
  checkedStep 1349 85 217 10 (by decide) pi_1349 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1435 : Nat.primeCounting' 1435 = 227 :=
  checkedStep 1434 1 227 0 (by decide) pi_1434 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1471 : Nat.primeCounting' 1471 = 232 :=
  checkedStep 1435 36 227 5 (by decide) pi_1435 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1546 : Nat.primeCounting' 1546 = 243 :=
  checkedStep 1471 75 232 11 (by decide) pi_1471 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1547 : Nat.primeCounting' 1547 = 243 :=
  checkedStep 1546 1 243 0 (by decide) pi_1546 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1548 : Nat.primeCounting' 1548 = 243 :=
  checkedStep 1547 1 243 0 (by decide) pi_1547 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1549 : Nat.primeCounting' 1549 = 243 :=
  checkedStep 1548 1 243 0 (by decide) pi_1548 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1634 : Nat.primeCounting' 1634 = 258 :=
  checkedStep 1549 85 243 15 (by decide) pi_1549 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1635 : Nat.primeCounting' 1635 = 258 :=
  checkedStep 1634 1 258 0 (by decide) pi_1634 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1679 : Nat.primeCounting' 1679 = 263 :=
  checkedStep 1635 44 258 5 (by decide) pi_1635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1680 : Nat.primeCounting' 1680 = 263 :=
  checkedStep 1679 1 263 0 (by decide) pi_1679 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1681 : Nat.primeCounting' 1681 = 263 :=
  checkedStep 1680 1 263 0 (by decide) pi_1680 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1682 : Nat.primeCounting' 1682 = 263 :=
  checkedStep 1681 1 263 0 (by decide) pi_1681 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1683 : Nat.primeCounting' 1683 = 263 :=
  checkedStep 1682 1 263 0 (by decide) pi_1682 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1684 : Nat.primeCounting' 1684 = 263 :=
  checkedStep 1683 1 263 0 (by decide) pi_1683 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1685 : Nat.primeCounting' 1685 = 263 :=
  checkedStep 1684 1 263 0 (by decide) pi_1684 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1686 : Nat.primeCounting' 1686 = 263 :=
  checkedStep 1685 1 263 0 (by decide) pi_1685 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1687 : Nat.primeCounting' 1687 = 263 :=
  checkedStep 1686 1 263 0 (by decide) pi_1686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1688 : Nat.primeCounting' 1688 = 263 :=
  checkedStep 1687 1 263 0 (by decide) pi_1687 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1695 : Nat.primeCounting' 1695 = 264 :=
  checkedStep 1688 7 263 1 (by decide) pi_1688 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1696 : Nat.primeCounting' 1696 = 264 :=
  checkedStep 1695 1 264 0 (by decide) pi_1695 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1697 : Nat.primeCounting' 1697 = 264 :=
  checkedStep 1696 1 264 0 (by decide) pi_1696 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1974 : Nat.primeCounting' 1974 = 298 :=
  checkedStep 1697 277 264 34 (by decide) pi_1697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1975 : Nat.primeCounting' 1975 = 298 :=
  checkedStep 1974 1 298 0 (by decide) pi_1974 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1976 : Nat.primeCounting' 1976 = 298 :=
  checkedStep 1975 1 298 0 (by decide) pi_1975 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1977 : Nat.primeCounting' 1977 = 298 :=
  checkedStep 1976 1 298 0 (by decide) pi_1976 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_1978 : Nat.primeCounting' 1978 = 298 :=
  checkedStep 1977 1 298 0 (by decide) pi_1977 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2015 : Nat.primeCounting' 2015 = 305 :=
  checkedStep 1978 37 298 7 (by decide) pi_1978 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2016 : Nat.primeCounting' 2016 = 305 :=
  checkedStep 2015 1 305 0 (by decide) pi_2015 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2017 : Nat.primeCounting' 2017 = 305 :=
  checkedStep 2016 1 305 0 (by decide) pi_2016 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2517 : Nat.primeCounting' 2517 = 368 :=
  checkedStep 2017 500 305 63 (by decide) pi_2017 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2541 : Nat.primeCounting' 2541 = 371 :=
  checkedStep 2517 24 368 3 (by decide) pi_2517 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2542 : Nat.primeCounting' 2542 = 371 :=
  checkedStep 2541 1 371 0 (by decide) pi_2541 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2608 : Nat.primeCounting' 2608 = 378 :=
  checkedStep 2542 66 371 7 (by decide) pi_2542 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2609 : Nat.primeCounting' 2609 = 378 :=
  checkedStep 2608 1 378 0 (by decide) pi_2608 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_2971 : Nat.primeCounting' 2971 = 428 :=
  checkedStep 2609 362 378 50 (by decide) pi_2609 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3042 : Nat.primeCounting' 3042 = 436 :=
  checkedStep 2971 71 428 8 (by decide) pi_2971 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3043 : Nat.primeCounting' 3043 = 436 :=
  checkedStep 3042 1 436 0 (by decide) pi_3042 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3203 : Nat.primeCounting' 3203 = 452 :=
  checkedStep 3043 160 436 16 (by decide) pi_3043 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3224 : Nat.primeCounting' 3224 = 456 :=
  checkedStep 3203 21 452 4 (by decide) pi_3203 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3225 : Nat.primeCounting' 3225 = 456 :=
  checkedStep 3224 1 456 0 (by decide) pi_3224 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3226 : Nat.primeCounting' 3226 = 456 :=
  checkedStep 3225 1 456 0 (by decide) pi_3225 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3228 : Nat.primeCounting' 3228 = 456 :=
  checkedStep 3226 2 456 0 (by decide) pi_3226 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3229 : Nat.primeCounting' 3229 = 456 :=
  checkedStep 3228 1 456 0 (by decide) pi_3228 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3729 : Nat.primeCounting' 3729 = 520 :=
  checkedStep 3229 500 456 64 (by decide) pi_3229 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_3852 : Nat.primeCounting' 3852 = 534 :=
  checkedStep 3729 123 520 14 (by decide) pi_3729 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4012 : Nat.primeCounting' 4012 = 553 :=
  checkedStep 3852 160 534 19 (by decide) pi_3852 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4013 : Nat.primeCounting' 4013 = 553 :=
  checkedStep 4012 1 553 0 (by decide) pi_4012 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4224 : Nat.primeCounting' 4224 = 578 :=
  checkedStep 4013 211 553 25 (by decide) pi_4013 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4225 : Nat.primeCounting' 4225 = 578 :=
  checkedStep 4224 1 578 0 (by decide) pi_4224 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4725 : Nat.primeCounting' 4725 = 637 :=
  checkedStep 4225 500 578 59 (by decide) pi_4225 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_4920 : Nat.primeCounting' 4920 = 657 :=
  checkedStep 4725 195 637 20 (by decide) pi_4725 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5420 : Nat.primeCounting' 5420 = 716 :=
  checkedStep 4920 500 657 59 (by decide) pi_4920 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5920 : Nat.primeCounting' 5920 = 777 :=
  checkedStep 5420 500 716 61 (by decide) pi_5420 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5942 : Nat.primeCounting' 5942 = 780 :=
  checkedStep 5920 22 777 3 (by decide) pi_5920 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5943 : Nat.primeCounting' 5943 = 780 :=
  checkedStep 5942 1 780 0 (by decide) pi_5942 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5944 : Nat.primeCounting' 5944 = 780 :=
  checkedStep 5943 1 780 0 (by decide) pi_5943 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_5945 : Nat.primeCounting' 5945 = 780 :=
  checkedStep 5944 1 780 0 (by decide) pi_5944 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6127 : Nat.primeCounting' 6127 = 798 :=
  checkedStep 5945 182 780 18 (by decide) pi_5945 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6128 : Nat.primeCounting' 6128 = 798 :=
  checkedStep 6127 1 798 0 (by decide) pi_6127 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6129 : Nat.primeCounting' 6129 = 798 :=
  checkedStep 6128 1 798 0 (by decide) pi_6128 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6130 : Nat.primeCounting' 6130 = 798 :=
  checkedStep 6129 1 798 0 (by decide) pi_6129 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6162 : Nat.primeCounting' 6162 = 802 :=
  checkedStep 6130 32 798 4 (by decide) pi_6130 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_6662 : Nat.primeCounting' 6662 = 859 :=
  checkedStep 6162 500 802 57 (by decide) pi_6162 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7076 : Nat.primeCounting' 7076 = 908 :=
  checkedStep 6662 414 859 49 (by decide) pi_6662 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7077 : Nat.primeCounting' 7077 = 908 :=
  checkedStep 7076 1 908 0 (by decide) pi_7076 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7218 : Nat.primeCounting' 7218 = 922 :=
  checkedStep 7077 141 908 14 (by decide) pi_7077 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7219 : Nat.primeCounting' 7219 = 922 :=
  checkedStep 7218 1 922 0 (by decide) pi_7218 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_7719 : Nat.primeCounting' 7719 = 979 :=
  checkedStep 7219 500 922 57 (by decide) pi_7219 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_8216 : Nat.primeCounting' 8216 = 1029 :=
  checkedStep 7719 497 979 50 (by decide) pi_7719 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_8353 : Nat.primeCounting' 8353 = 1045 :=
  checkedStep 8216 137 1029 16 (by decide) pi_8216 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_8853 : Nat.primeCounting' 8853 = 1103 :=
  checkedStep 8353 500 1045 58 (by decide) pi_8353 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_9353 : Nat.primeCounting' 9353 = 1158 :=
  checkedStep 8853 500 1103 55 (by decide) pi_8853 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_9784 : Nat.primeCounting' 9784 = 1206 :=
  checkedStep 9353 431 1158 48 (by decide) pi_9353 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_9785 : Nat.primeCounting' 9785 = 1206 :=
  checkedStep 9784 1 1206 0 (by decide) pi_9784 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10070 : Nat.primeCounting' 10070 = 1236 :=
  checkedStep 9785 285 1206 30 (by decide) pi_9785 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10570 : Nat.primeCounting' 10570 = 1290 :=
  checkedStep 10070 500 1236 54 (by decide) pi_10070 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10832 : Nat.primeCounting' 10832 = 1316 :=
  checkedStep 10570 262 1290 26 (by decide) pi_10570 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10833 : Nat.primeCounting' 10833 = 1316 :=
  checkedStep 10832 1 1316 0 (by decide) pi_10832 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10834 : Nat.primeCounting' 10834 = 1316 :=
  checkedStep 10833 1 1316 0 (by decide) pi_10833 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10835 : Nat.primeCounting' 10835 = 1316 :=
  checkedStep 10834 1 1316 0 (by decide) pi_10834 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_10947 : Nat.primeCounting' 10947 = 1329 :=
  checkedStep 10835 112 1316 13 (by decide) pi_10835 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_11447 : Nat.primeCounting' 11447 = 1380 :=
  checkedStep 10947 500 1329 51 (by decide) pi_10947 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_11947 : Nat.primeCounting' 11947 = 1432 :=
  checkedStep 11447 500 1380 52 (by decide) pi_11447 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12164 : Nat.primeCounting' 12164 = 1457 :=
  checkedStep 11947 217 1432 25 (by decide) pi_11947 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12165 : Nat.primeCounting' 12165 = 1457 :=
  checkedStep 12164 1 1457 0 (by decide) pi_12164 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12226 : Nat.primeCounting' 12226 = 1460 :=
  checkedStep 12165 61 1457 3 (by decide) pi_12165 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12227 : Nat.primeCounting' 12227 = 1460 :=
  checkedStep 12226 1 1460 0 (by decide) pi_12226 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12524 : Nat.primeCounting' 12524 = 1495 :=
  checkedStep 12227 297 1460 35 (by decide) pi_12227 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12525 : Nat.primeCounting' 12525 = 1495 :=
  checkedStep 12524 1 1495 0 (by decide) pi_12524 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12526 : Nat.primeCounting' 12526 = 1495 :=
  checkedStep 12525 1 1495 0 (by decide) pi_12525 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12527 : Nat.primeCounting' 12527 = 1495 :=
  checkedStep 12526 1 1495 0 (by decide) pi_12526 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12567 : Nat.primeCounting' 12567 = 1500 :=
  checkedStep 12527 40 1495 5 (by decide) pi_12527 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12568 : Nat.primeCounting' 12568 = 1500 :=
  checkedStep 12567 1 1500 0 (by decide) pi_12567 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_12569 : Nat.primeCounting' 12569 = 1500 :=
  checkedStep 12568 1 1500 0 (by decide) pi_12568 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_13069 : Nat.primeCounting' 13069 = 1556 :=
  checkedStep 12569 500 1500 56 (by decide) pi_12569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_13569 : Nat.primeCounting' 13569 = 1605 :=
  checkedStep 13069 500 1556 49 (by decide) pi_13069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_14069 : Nat.primeCounting' 14069 = 1658 :=
  checkedStep 13569 500 1605 53 (by decide) pi_13569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_14569 : Nat.primeCounting' 14569 = 1708 :=
  checkedStep 14069 500 1658 50 (by decide) pi_14069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_15069 : Nat.primeCounting' 15069 = 1759 :=
  checkedStep 14569 500 1708 51 (by decide) pi_14569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_15569 : Nat.primeCounting' 15569 = 1815 :=
  checkedStep 15069 500 1759 56 (by decide) pi_15069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_16069 : Nat.primeCounting' 16069 = 1869 :=
  checkedStep 15569 500 1815 54 (by decide) pi_15569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_16569 : Nat.primeCounting' 16569 = 1918 :=
  checkedStep 16069 500 1869 49 (by decide) pi_16069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_17069 : Nat.primeCounting' 17069 = 1968 :=
  checkedStep 16569 500 1918 50 (by decide) pi_16569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_17569 : Nat.primeCounting' 17569 = 2018 :=
  checkedStep 17069 500 1968 50 (by decide) pi_17069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_18069 : Nat.primeCounting' 18069 = 2071 :=
  checkedStep 17569 500 2018 53 (by decide) pi_17569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_18569 : Nat.primeCounting' 18569 = 2125 :=
  checkedStep 18069 500 2071 54 (by decide) pi_18069 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_19056 : Nat.primeCounting' 19056 = 2164 :=
  checkedStep 18569 487 2125 39 (by decide) pi_18569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_19057 : Nat.primeCounting' 19057 = 2164 :=
  checkedStep 19056 1 2164 0 (by decide) pi_19056 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_19557 : Nat.primeCounting' 19557 = 2218 :=
  checkedStep 19057 500 2164 54 (by decide) pi_19057 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_20057 : Nat.primeCounting' 20057 = 2268 :=
  checkedStep 19557 500 2218 50 (by decide) pi_19557 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_20557 : Nat.primeCounting' 20557 = 2320 :=
  checkedStep 20057 500 2268 52 (by decide) pi_20057 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_21057 : Nat.primeCounting' 21057 = 2367 :=
  checkedStep 20557 500 2320 47 (by decide) pi_20557 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_21557 : Nat.primeCounting' 21557 = 2417 :=
  checkedStep 21057 500 2367 50 (by decide) pi_21057 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22057 : Nat.primeCounting' 22057 = 2471 :=
  checkedStep 21557 500 2417 54 (by decide) pi_21557 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22090 : Nat.primeCounting' 22090 = 2475 :=
  checkedStep 22057 33 2471 4 (by decide) pi_22057 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22091 : Nat.primeCounting' 22091 = 2475 :=
  checkedStep 22090 1 2475 0 (by decide) pi_22090 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22112 : Nat.primeCounting' 22112 = 2479 :=
  checkedStep 22091 21 2475 4 (by decide) pi_22091 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22113 : Nat.primeCounting' 22113 = 2479 :=
  checkedStep 22112 1 2479 0 (by decide) pi_22112 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22114 : Nat.primeCounting' 22114 = 2479 :=
  checkedStep 22113 1 2479 0 (by decide) pi_22113 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22115 : Nat.primeCounting' 22115 = 2479 :=
  checkedStep 22114 1 2479 0 (by decide) pi_22114 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_22615 : Nat.primeCounting' 22615 = 2525 :=
  checkedStep 22115 500 2479 46 (by decide) pi_22115 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_23115 : Nat.primeCounting' 23115 = 2580 :=
  checkedStep 22615 500 2525 55 (by decide) pi_22615 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_23615 : Nat.primeCounting' 23615 = 2627 :=
  checkedStep 23115 500 2580 47 (by decide) pi_23115 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_24115 : Nat.primeCounting' 24115 = 2685 :=
  checkedStep 23615 500 2627 58 (by decide) pi_23615 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_24615 : Nat.primeCounting' 24615 = 2727 :=
  checkedStep 24115 500 2685 42 (by decide) pi_24115 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_25115 : Nat.primeCounting' 25115 = 2771 :=
  checkedStep 24615 500 2727 44 (by decide) pi_24615 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_25153 : Nat.primeCounting' 25153 = 2775 :=
  checkedStep 25115 38 2771 4 (by decide) pi_25115 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_25653 : Nat.primeCounting' 25653 = 2825 :=
  checkedStep 25153 500 2775 50 (by decide) pi_25153 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_26153 : Nat.primeCounting' 26153 = 2873 :=
  checkedStep 25653 500 2825 48 (by decide) pi_25653 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_26653 : Nat.primeCounting' 26653 = 2922 :=
  checkedStep 26153 500 2873 49 (by decide) pi_26153 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_26668 : Nat.primeCounting' 26668 = 2922 :=
  checkedStep 26653 15 2922 0 (by decide) pi_26653 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_26669 : Nat.primeCounting' 26669 = 2922 :=
  checkedStep 26668 1 2922 0 (by decide) pi_26668 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_27169 : Nat.primeCounting' 27169 = 2976 :=
  checkedStep 26669 500 2922 54 (by decide) pi_26669 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_27669 : Nat.primeCounting' 27669 = 3017 :=
  checkedStep 27169 500 2976 41 (by decide) pi_27169 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_27740 : Nat.primeCounting' 27740 = 3025 :=
  checkedStep 27669 71 3017 8 (by decide) pi_27669 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_28240 : Nat.primeCounting' 28240 = 3077 :=
  checkedStep 27740 500 3025 52 (by decide) pi_27740 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_28740 : Nat.primeCounting' 28740 = 3130 :=
  checkedStep 28240 500 3077 53 (by decide) pi_28240 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_29240 : Nat.primeCounting' 29240 = 3178 :=
  checkedStep 28740 500 3130 48 (by decide) pi_28740 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_29740 : Nat.primeCounting' 29740 = 3223 :=
  checkedStep 29240 500 3178 45 (by decide) pi_29240 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_30075 : Nat.primeCounting' 30075 = 3251 :=
  checkedStep 29740 335 3223 28 (by decide) pi_29740 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_30076 : Nat.primeCounting' 30076 = 3251 :=
  checkedStep 30075 1 3251 0 (by decide) pi_30075 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_30576 : Nat.primeCounting' 30576 = 3300 :=
  checkedStep 30076 500 3251 49 (by decide) pi_30076 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_31076 : Nat.primeCounting' 31076 = 3347 :=
  checkedStep 30576 500 3300 47 (by decide) pi_30576 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_31576 : Nat.primeCounting' 31576 = 3398 :=
  checkedStep 31076 500 3347 51 (by decide) pi_31076 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_32076 : Nat.primeCounting' 32076 = 3441 :=
  checkedStep 31576 500 3398 43 (by decide) pi_31576 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_32576 : Nat.primeCounting' 32576 = 3496 :=
  checkedStep 32076 500 3441 55 (by decide) pi_32076 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_32921 : Nat.primeCounting' 32921 = 3528 :=
  checkedStep 32576 345 3496 32 (by decide) pi_32576 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_33421 : Nat.primeCounting' 33421 = 3579 :=
  checkedStep 32921 500 3528 51 (by decide) pi_32921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_33921 : Nat.primeCounting' 33921 = 3631 :=
  checkedStep 33421 500 3579 52 (by decide) pi_33421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_34421 : Nat.primeCounting' 34421 = 3676 :=
  checkedStep 33921 500 3631 45 (by decide) pi_33921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_34921 : Nat.primeCounting' 34921 = 3727 :=
  checkedStep 34421 500 3676 51 (by decide) pi_34421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_35421 : Nat.primeCounting' 35421 = 3772 :=
  checkedStep 34921 500 3727 45 (by decide) pi_34921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_35921 : Nat.primeCounting' 35921 = 3815 :=
  checkedStep 35421 500 3772 43 (by decide) pi_35421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_36421 : Nat.primeCounting' 36421 = 3861 :=
  checkedStep 35921 500 3815 46 (by decide) pi_35921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_36921 : Nat.primeCounting' 36921 = 3915 :=
  checkedStep 36421 500 3861 54 (by decide) pi_36421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_37421 : Nat.primeCounting' 37421 = 3961 :=
  checkedStep 36921 500 3915 46 (by decide) pi_36921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_37921 : Nat.primeCounting' 37921 = 4009 :=
  checkedStep 37421 500 3961 48 (by decide) pi_37421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_38421 : Nat.primeCounting' 38421 = 4052 :=
  checkedStep 37921 500 4009 43 (by decide) pi_37921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_38921 : Nat.primeCounting' 38921 = 4099 :=
  checkedStep 38421 500 4052 47 (by decide) pi_38421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39421 : Nat.primeCounting' 39421 = 4150 :=
  checkedStep 38921 500 4099 51 (by decide) pi_38921 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39609 : Nat.primeCounting' 39609 = 4165 :=
  checkedStep 39421 188 4150 15 (by decide) pi_39421 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39612 : Nat.primeCounting' 39612 = 4165 :=
  checkedStep 39609 3 4165 0 (by decide) pi_39609 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39613 : Nat.primeCounting' 39613 = 4165 :=
  checkedStep 39612 1 4165 0 (by decide) pi_39612 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39614 : Nat.primeCounting' 39614 = 4165 :=
  checkedStep 39613 1 4165 0 (by decide) pi_39613 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39615 : Nat.primeCounting' 39615 = 4165 :=
  checkedStep 39614 1 4165 0 (by decide) pi_39614 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_39616 : Nat.primeCounting' 39616 = 4165 :=
  checkedStep 39615 1 4165 0 (by decide) pi_39615 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_40116 : Nat.primeCounting' 40116 = 4213 :=
  checkedStep 39616 500 4165 48 (by decide) pi_39616 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_40616 : Nat.primeCounting' 40616 = 4257 :=
  checkedStep 40116 500 4213 44 (by decide) pi_40116 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_41116 : Nat.primeCounting' 41116 = 4301 :=
  checkedStep 40616 500 4257 44 (by decide) pi_40616 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_41196 : Nat.primeCounting' 41196 = 4311 :=
  checkedStep 41116 80 4301 10 (by decide) pi_41116 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_41197 : Nat.primeCounting' 41197 = 4311 :=
  checkedStep 41196 1 4311 0 (by decide) pi_41196 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_41697 : Nat.primeCounting' 41697 = 4362 :=
  checkedStep 41197 500 4311 51 (by decide) pi_41197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_42197 : Nat.primeCounting' 42197 = 4411 :=
  checkedStep 41697 500 4362 49 (by decide) pi_41697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_42697 : Nat.primeCounting' 42697 = 4462 :=
  checkedStep 42197 500 4411 51 (by decide) pi_42197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_43197 : Nat.primeCounting' 43197 = 4510 :=
  checkedStep 42697 500 4462 48 (by decide) pi_42697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_43697 : Nat.primeCounting' 43697 = 4552 :=
  checkedStep 43197 500 4510 42 (by decide) pi_43197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_44197 : Nat.primeCounting' 44197 = 4599 :=
  checkedStep 43697 500 4552 47 (by decide) pi_43697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_44697 : Nat.primeCounting' 44697 = 4645 :=
  checkedStep 44197 500 4599 46 (by decide) pi_44197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_45197 : Nat.primeCounting' 45197 = 4691 :=
  checkedStep 44697 500 4645 46 (by decide) pi_44697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_45697 : Nat.primeCounting' 45697 = 4735 :=
  checkedStep 45197 500 4691 44 (by decide) pi_45197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_46197 : Nat.primeCounting' 46197 = 4779 :=
  checkedStep 45697 500 4735 44 (by decide) pi_45697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_46697 : Nat.primeCounting' 46697 = 4826 :=
  checkedStep 46197 500 4779 47 (by decide) pi_46197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_47197 : Nat.primeCounting' 47197 = 4868 :=
  checkedStep 46697 500 4826 42 (by decide) pi_46697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_47697 : Nat.primeCounting' 47697 = 4915 :=
  checkedStep 47197 500 4868 47 (by decide) pi_47197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_48197 : Nat.primeCounting' 48197 = 4962 :=
  checkedStep 47697 500 4915 47 (by decide) pi_47697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_48697 : Nat.primeCounting' 48697 = 5008 :=
  checkedStep 48197 500 4962 46 (by decide) pi_48197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_49197 : Nat.primeCounting' 49197 = 5056 :=
  checkedStep 48697 500 5008 48 (by decide) pi_48697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_49697 : Nat.primeCounting' 49697 = 5103 :=
  checkedStep 49197 500 5056 47 (by decide) pi_49197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50197 : Nat.primeCounting' 50197 = 5153 :=
  checkedStep 49697 500 5103 50 (by decide) pi_49697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50697 : Nat.primeCounting' 50697 = 5196 :=
  checkedStep 50197 500 5153 43 (by decide) pi_50197 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50875 : Nat.primeCounting' 50875 = 5211 :=
  checkedStep 50697 178 5196 15 (by decide) pi_50697 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50876 : Nat.primeCounting' 50876 = 5211 :=
  checkedStep 50875 1 5211 0 (by decide) pi_50875 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50877 : Nat.primeCounting' 50877 = 5211 :=
  checkedStep 50876 1 5211 0 (by decide) pi_50876 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_50878 : Nat.primeCounting' 50878 = 5211 :=
  checkedStep 50877 1 5211 0 (by decide) pi_50877 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_51378 : Nat.primeCounting' 51378 = 5255 :=
  checkedStep 50878 500 5211 44 (by decide) pi_50878 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_51878 : Nat.primeCounting' 51878 = 5308 :=
  checkedStep 51378 500 5255 53 (by decide) pi_51378 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_52378 : Nat.primeCounting' 52378 = 5352 :=
  checkedStep 51878 500 5308 44 (by decide) pi_51878 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_52878 : Nat.primeCounting' 52878 = 5394 :=
  checkedStep 52378 500 5352 42 (by decide) pi_52378 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_53378 : Nat.primeCounting' 53378 = 5443 :=
  checkedStep 52878 500 5394 49 (by decide) pi_52878 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_53878 : Nat.primeCounting' 53878 = 5487 :=
  checkedStep 53378 500 5443 44 (by decide) pi_53378 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_54378 : Nat.primeCounting' 54378 = 5532 :=
  checkedStep 53878 500 5487 45 (by decide) pi_53878 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_54878 : Nat.primeCounting' 54878 = 5580 :=
  checkedStep 54378 500 5532 48 (by decide) pi_54378 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55131 : Nat.primeCounting' 55131 = 5603 :=
  checkedStep 54878 253 5580 23 (by decide) pi_54878 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55132 : Nat.primeCounting' 55132 = 5603 :=
  checkedStep 55131 1 5603 0 (by decide) pi_55131 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55133 : Nat.primeCounting' 55133 = 5603 :=
  checkedStep 55132 1 5603 0 (by decide) pi_55132 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55134 : Nat.primeCounting' 55134 = 5603 :=
  checkedStep 55133 1 5603 0 (by decide) pi_55133 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55135 : Nat.primeCounting' 55135 = 5603 :=
  checkedStep 55134 1 5603 0 (by decide) pi_55134 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_55635 : Nat.primeCounting' 55635 = 5645 :=
  checkedStep 55135 500 5603 42 (by decide) pi_55135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_56135 : Nat.primeCounting' 56135 = 5696 :=
  checkedStep 55635 500 5645 51 (by decide) pi_55635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_56635 : Nat.primeCounting' 56635 = 5743 :=
  checkedStep 56135 500 5696 47 (by decide) pi_56135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_57135 : Nat.primeCounting' 57135 = 5793 :=
  checkedStep 56635 500 5743 50 (by decide) pi_56635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_57635 : Nat.primeCounting' 57635 = 5836 :=
  checkedStep 57135 500 5793 43 (by decide) pi_57135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_58135 : Nat.primeCounting' 58135 = 5886 :=
  checkedStep 57635 500 5836 50 (by decide) pi_57635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_58635 : Nat.primeCounting' 58635 = 5933 :=
  checkedStep 58135 500 5886 47 (by decide) pi_58135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_59135 : Nat.primeCounting' 59135 = 5979 :=
  checkedStep 58635 500 5933 46 (by decide) pi_58635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_59635 : Nat.primeCounting' 59635 = 6028 :=
  checkedStep 59135 500 5979 49 (by decide) pi_59135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_60135 : Nat.primeCounting' 60135 = 6071 :=
  checkedStep 59635 500 6028 43 (by decide) pi_59635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_60635 : Nat.primeCounting' 60635 = 6111 :=
  checkedStep 60135 500 6071 40 (by decide) pi_60135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_61135 : Nat.primeCounting' 61135 = 6156 :=
  checkedStep 60635 500 6111 45 (by decide) pi_60635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_61635 : Nat.primeCounting' 61635 = 6200 :=
  checkedStep 61135 500 6156 44 (by decide) pi_61135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_62135 : Nat.primeCounting' 62135 = 6245 :=
  checkedStep 61635 500 6200 45 (by decide) pi_61635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_62635 : Nat.primeCounting' 62635 = 6288 :=
  checkedStep 62135 500 6245 43 (by decide) pi_62135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_63135 : Nat.primeCounting' 63135 = 6331 :=
  checkedStep 62635 500 6288 43 (by decide) pi_62635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_63635 : Nat.primeCounting' 63635 = 6379 :=
  checkedStep 63135 500 6331 48 (by decide) pi_63135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_64135 : Nat.primeCounting' 64135 = 6424 :=
  checkedStep 63635 500 6379 45 (by decide) pi_63635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_64635 : Nat.primeCounting' 64635 = 6465 :=
  checkedStep 64135 500 6424 41 (by decide) pi_64135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_65135 : Nat.primeCounting' 65135 = 6508 :=
  checkedStep 64635 500 6465 43 (by decide) pi_64635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_65635 : Nat.primeCounting' 65635 = 6556 :=
  checkedStep 65135 500 6508 48 (by decide) pi_65135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_66135 : Nat.primeCounting' 66135 = 6602 :=
  checkedStep 65635 500 6556 46 (by decide) pi_65635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_66635 : Nat.primeCounting' 66635 = 6643 :=
  checkedStep 66135 500 6602 41 (by decide) pi_66135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_67135 : Nat.primeCounting' 67135 = 6687 :=
  checkedStep 66635 500 6643 44 (by decide) pi_66635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_67635 : Nat.primeCounting' 67635 = 6739 :=
  checkedStep 67135 500 6687 52 (by decide) pi_67135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_68135 : Nat.primeCounting' 68135 = 6783 :=
  checkedStep 67635 500 6739 44 (by decide) pi_67635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_68635 : Nat.primeCounting' 68635 = 6822 :=
  checkedStep 68135 500 6783 39 (by decide) pi_68135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_69135 : Nat.primeCounting' 69135 = 6865 :=
  checkedStep 68635 500 6822 43 (by decide) pi_68635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_69635 : Nat.primeCounting' 69635 = 6906 :=
  checkedStep 69135 500 6865 41 (by decide) pi_69135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_70135 : Nat.primeCounting' 70135 = 6949 :=
  checkedStep 69635 500 6906 43 (by decide) pi_69635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_70635 : Nat.primeCounting' 70635 = 6998 :=
  checkedStep 70135 500 6949 49 (by decide) pi_70135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_71135 : Nat.primeCounting' 71135 = 7042 :=
  checkedStep 70635 500 6998 44 (by decide) pi_70635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_71635 : Nat.primeCounting' 71635 = 7092 :=
  checkedStep 71135 500 7042 50 (by decide) pi_71135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_72135 : Nat.primeCounting' 72135 = 7140 :=
  checkedStep 71635 500 7092 48 (by decide) pi_71635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_72635 : Nat.primeCounting' 72635 = 7181 :=
  checkedStep 72135 500 7140 41 (by decide) pi_72135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_73135 : Nat.primeCounting' 73135 = 7231 :=
  checkedStep 72635 500 7181 50 (by decide) pi_72635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_73635 : Nat.primeCounting' 73635 = 7270 :=
  checkedStep 73135 500 7231 39 (by decide) pi_73135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_74135 : Nat.primeCounting' 74135 = 7312 :=
  checkedStep 73635 500 7270 42 (by decide) pi_73635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_74635 : Nat.primeCounting' 74635 = 7361 :=
  checkedStep 74135 500 7312 49 (by decide) pi_74135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_75135 : Nat.primeCounting' 75135 = 7403 :=
  checkedStep 74635 500 7361 42 (by decide) pi_74635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_75635 : Nat.primeCounting' 75635 = 7451 :=
  checkedStep 75135 500 7403 48 (by decide) pi_75135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_76135 : Nat.primeCounting' 76135 = 7495 :=
  checkedStep 75635 500 7451 44 (by decide) pi_75635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_76635 : Nat.primeCounting' 76635 = 7537 :=
  checkedStep 76135 500 7495 42 (by decide) pi_76135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_77135 : Nat.primeCounting' 77135 = 7577 :=
  checkedStep 76635 500 7537 40 (by decide) pi_76635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_77635 : Nat.primeCounting' 77635 = 7629 :=
  checkedStep 77135 500 7577 52 (by decide) pi_77135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_78135 : Nat.primeCounting' 78135 = 7671 :=
  checkedStep 77635 500 7629 42 (by decide) pi_77635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_78635 : Nat.primeCounting' 78635 = 7715 :=
  checkedStep 78135 500 7671 44 (by decide) pi_78135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_79135 : Nat.primeCounting' 79135 = 7754 :=
  checkedStep 78635 500 7715 39 (by decide) pi_78635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_79635 : Nat.primeCounting' 79635 = 7803 :=
  checkedStep 79135 500 7754 49 (by decide) pi_79135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_80135 : Nat.primeCounting' 80135 = 7844 :=
  checkedStep 79635 500 7803 41 (by decide) pi_79635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_80635 : Nat.primeCounting' 80635 = 7890 :=
  checkedStep 80135 500 7844 46 (by decide) pi_80135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_81135 : Nat.primeCounting' 81135 = 7942 :=
  checkedStep 80635 500 7890 52 (by decide) pi_80635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_81635 : Nat.primeCounting' 81635 = 7983 :=
  checkedStep 81135 500 7942 41 (by decide) pi_81135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_82135 : Nat.primeCounting' 82135 = 8029 :=
  checkedStep 81635 500 7983 46 (by decide) pi_81635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_82635 : Nat.primeCounting' 82635 = 8079 :=
  checkedStep 82135 500 8029 50 (by decide) pi_82135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_83135 : Nat.primeCounting' 83135 = 8118 :=
  checkedStep 82635 500 8079 39 (by decide) pi_82635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_83635 : Nat.primeCounting' 83635 = 8162 :=
  checkedStep 83135 500 8118 44 (by decide) pi_83135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_84135 : Nat.primeCounting' 84135 = 8201 :=
  checkedStep 83635 500 8162 39 (by decide) pi_83635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_84635 : Nat.primeCounting' 84635 = 8247 :=
  checkedStep 84135 500 8201 46 (by decide) pi_84135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_85135 : Nat.primeCounting' 85135 = 8291 :=
  checkedStep 84635 500 8247 44 (by decide) pi_84635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_85635 : Nat.primeCounting' 85635 = 8334 :=
  checkedStep 85135 500 8291 43 (by decide) pi_85135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_86135 : Nat.primeCounting' 86135 = 8373 :=
  checkedStep 85635 500 8334 39 (by decide) pi_85635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_86635 : Nat.primeCounting' 86635 = 8423 :=
  checkedStep 86135 500 8373 50 (by decide) pi_86135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_87135 : Nat.primeCounting' 87135 = 8462 :=
  checkedStep 86635 500 8423 39 (by decide) pi_86635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_87635 : Nat.primeCounting' 87635 = 8509 :=
  checkedStep 87135 500 8462 47 (by decide) pi_87135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_88135 : Nat.primeCounting' 88135 = 8553 :=
  checkedStep 87635 500 8509 44 (by decide) pi_87635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_88635 : Nat.primeCounting' 88635 = 8584 :=
  checkedStep 88135 500 8553 31 (by decide) pi_88135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_89135 : Nat.primeCounting' 89135 = 8635 :=
  checkedStep 88635 500 8584 51 (by decide) pi_88635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_89635 : Nat.primeCounting' 89635 = 8681 :=
  checkedStep 89135 500 8635 46 (by decide) pi_89135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90135 : Nat.primeCounting' 90135 = 8729 :=
  checkedStep 89635 500 8681 48 (by decide) pi_89635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90635 : Nat.primeCounting' 90635 = 8772 :=
  checkedStep 90135 500 8729 43 (by decide) pi_90135 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90680 : Nat.primeCounting' 90680 = 8777 :=
  checkedStep 90635 45 8772 5 (by decide) pi_90635 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90681 : Nat.primeCounting' 90681 = 8777 :=
  checkedStep 90680 1 8777 0 (by decide) pi_90680 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90682 : Nat.primeCounting' 90682 = 8777 :=
  checkedStep 90681 1 8777 0 (by decide) pi_90681 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90683 : Nat.primeCounting' 90683 = 8777 :=
  checkedStep 90682 1 8777 0 (by decide) pi_90682 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_90686 : Nat.primeCounting' 90686 = 8777 :=
  checkedStep 90683 3 8777 0 (by decide) pi_90683 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_91186 : Nat.primeCounting' 91186 = 8819 :=
  checkedStep 90686 500 8777 42 (by decide) pi_90686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_91686 : Nat.primeCounting' 91686 = 8860 :=
  checkedStep 91186 500 8819 41 (by decide) pi_91186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_92186 : Nat.primeCounting' 92186 = 8902 :=
  checkedStep 91686 500 8860 42 (by decide) pi_91686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_92686 : Nat.primeCounting' 92686 = 8953 :=
  checkedStep 92186 500 8902 51 (by decide) pi_92186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_93186 : Nat.primeCounting' 93186 = 9000 :=
  checkedStep 92686 500 8953 47 (by decide) pi_92686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_93686 : Nat.primeCounting' 93686 = 9043 :=
  checkedStep 93186 500 9000 43 (by decide) pi_93186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_94186 : Nat.primeCounting' 94186 = 9085 :=
  checkedStep 93686 500 9043 42 (by decide) pi_93686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_94686 : Nat.primeCounting' 94686 = 9129 :=
  checkedStep 94186 500 9085 44 (by decide) pi_94186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_95186 : Nat.primeCounting' 95186 = 9174 :=
  checkedStep 94686 500 9129 45 (by decide) pi_94686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_95686 : Nat.primeCounting' 95686 = 9221 :=
  checkedStep 95186 500 9174 47 (by decide) pi_95186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_96186 : Nat.primeCounting' 96186 = 9266 :=
  checkedStep 95686 500 9221 45 (by decide) pi_95686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_96686 : Nat.primeCounting' 96686 = 9307 :=
  checkedStep 96186 500 9266 41 (by decide) pi_96186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_97186 : Nat.primeCounting' 97186 = 9352 :=
  checkedStep 96686 500 9307 45 (by decide) pi_96686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_97686 : Nat.primeCounting' 97686 = 9392 :=
  checkedStep 97186 500 9352 40 (by decide) pi_97186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_98186 : Nat.primeCounting' 98186 = 9430 :=
  checkedStep 97686 500 9392 38 (by decide) pi_97686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_98686 : Nat.primeCounting' 98686 = 9473 :=
  checkedStep 98186 500 9430 43 (by decide) pi_98186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_99186 : Nat.primeCounting' 99186 = 9523 :=
  checkedStep 98686 500 9473 50 (by decide) pi_98686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_99686 : Nat.primeCounting' 99686 = 9563 :=
  checkedStep 99186 500 9523 40 (by decide) pi_99186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_100186 : Nat.primeCounting' 100186 = 9605 :=
  checkedStep 99686 500 9563 42 (by decide) pi_99686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_100686 : Nat.primeCounting' 100686 = 9648 :=
  checkedStep 100186 500 9605 43 (by decide) pi_100186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_101186 : Nat.primeCounting' 101186 = 9691 :=
  checkedStep 100686 500 9648 43 (by decide) pi_100686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_101686 : Nat.primeCounting' 101686 = 9737 :=
  checkedStep 101186 500 9691 46 (by decide) pi_101186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_102186 : Nat.primeCounting' 102186 = 9785 :=
  checkedStep 101686 500 9737 48 (by decide) pi_101686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_102686 : Nat.primeCounting' 102686 = 9833 :=
  checkedStep 102186 500 9785 48 (by decide) pi_102186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_103186 : Nat.primeCounting' 103186 = 9869 :=
  checkedStep 102686 500 9833 36 (by decide) pi_102686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_103686 : Nat.primeCounting' 103686 = 9907 :=
  checkedStep 103186 500 9869 38 (by decide) pi_103186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_104186 : Nat.primeCounting' 104186 = 9952 :=
  checkedStep 103686 500 9907 45 (by decide) pi_103686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_104686 : Nat.primeCounting' 104686 = 9993 :=
  checkedStep 104186 500 9952 41 (by decide) pi_104186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_105186 : Nat.primeCounting' 105186 = 10035 :=
  checkedStep 104686 500 9993 42 (by decide) pi_104686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_105686 : Nat.primeCounting' 105686 = 10082 :=
  checkedStep 105186 500 10035 47 (by decide) pi_105186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_106186 : Nat.primeCounting' 106186 = 10118 :=
  checkedStep 105686 500 10082 36 (by decide) pi_105686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_106686 : Nat.primeCounting' 106686 = 10167 :=
  checkedStep 106186 500 10118 49 (by decide) pi_106186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_107186 : Nat.primeCounting' 107186 = 10213 :=
  checkedStep 106686 500 10167 46 (by decide) pi_106686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_107686 : Nat.primeCounting' 107686 = 10245 :=
  checkedStep 107186 500 10213 32 (by decide) pi_107186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_108186 : Nat.primeCounting' 108186 = 10290 :=
  checkedStep 107686 500 10245 45 (by decide) pi_107686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_108686 : Nat.primeCounting' 108686 = 10333 :=
  checkedStep 108186 500 10290 43 (by decide) pi_108186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_109186 : Nat.primeCounting' 109186 = 10382 :=
  checkedStep 108686 500 10333 49 (by decide) pi_108686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_109686 : Nat.primeCounting' 109686 = 10427 :=
  checkedStep 109186 500 10382 45 (by decide) pi_109186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_110186 : Nat.primeCounting' 110186 = 10465 :=
  checkedStep 109686 500 10427 38 (by decide) pi_109686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_110686 : Nat.primeCounting' 110686 = 10508 :=
  checkedStep 110186 500 10465 43 (by decide) pi_110186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_111186 : Nat.primeCounting' 111186 = 10549 :=
  checkedStep 110686 500 10508 41 (by decide) pi_110686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_111686 : Nat.primeCounting' 111686 = 10591 :=
  checkedStep 111186 500 10549 42 (by decide) pi_111186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_112186 : Nat.primeCounting' 112186 = 10635 :=
  checkedStep 111686 500 10591 44 (by decide) pi_111686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_112686 : Nat.primeCounting' 112686 = 10677 :=
  checkedStep 112186 500 10635 42 (by decide) pi_112186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_113186 : Nat.primeCounting' 113186 = 10728 :=
  checkedStep 112686 500 10677 51 (by decide) pi_112686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_113686 : Nat.primeCounting' 113686 = 10762 :=
  checkedStep 113186 500 10728 34 (by decide) pi_113186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_114186 : Nat.primeCounting' 114186 = 10804 :=
  checkedStep 113686 500 10762 42 (by decide) pi_113686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_114686 : Nat.primeCounting' 114686 = 10846 :=
  checkedStep 114186 500 10804 42 (by decide) pi_114186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_115186 : Nat.primeCounting' 115186 = 10888 :=
  checkedStep 114686 500 10846 42 (by decide) pi_114686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_115686 : Nat.primeCounting' 115686 = 10929 :=
  checkedStep 115186 500 10888 41 (by decide) pi_115186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_116186 : Nat.primeCounting' 116186 = 10978 :=
  checkedStep 115686 500 10929 49 (by decide) pi_115686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_116686 : Nat.primeCounting' 116686 = 11016 :=
  checkedStep 116186 500 10978 38 (by decide) pi_116186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_117186 : Nat.primeCounting' 117186 = 11059 :=
  checkedStep 116686 500 11016 43 (by decide) pi_116686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_117686 : Nat.primeCounting' 117686 = 11102 :=
  checkedStep 117186 500 11059 43 (by decide) pi_117186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_118186 : Nat.primeCounting' 118186 = 11148 :=
  checkedStep 117686 500 11102 46 (by decide) pi_117686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_118686 : Nat.primeCounting' 118686 = 11188 :=
  checkedStep 118186 500 11148 40 (by decide) pi_118186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_119186 : Nat.primeCounting' 119186 = 11232 :=
  checkedStep 118686 500 11188 44 (by decide) pi_118686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_119686 : Nat.primeCounting' 119686 = 11270 :=
  checkedStep 119186 500 11232 38 (by decide) pi_119186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_120186 : Nat.primeCounting' 120186 = 11317 :=
  checkedStep 119686 500 11270 47 (by decide) pi_119686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_120686 : Nat.primeCounting' 120686 = 11356 :=
  checkedStep 120186 500 11317 39 (by decide) pi_120186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_121186 : Nat.primeCounting' 121186 = 11406 :=
  checkedStep 120686 500 11356 50 (by decide) pi_120686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_121686 : Nat.primeCounting' 121686 = 11452 :=
  checkedStep 121186 500 11406 46 (by decide) pi_121186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_122186 : Nat.primeCounting' 122186 = 11493 :=
  checkedStep 121686 500 11452 41 (by decide) pi_121686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_122686 : Nat.primeCounting' 122686 = 11537 :=
  checkedStep 122186 500 11493 44 (by decide) pi_122186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_123186 : Nat.primeCounting' 123186 = 11577 :=
  checkedStep 122686 500 11537 40 (by decide) pi_122686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_123686 : Nat.primeCounting' 123686 = 11623 :=
  checkedStep 123186 500 11577 46 (by decide) pi_123186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_124186 : Nat.primeCounting' 124186 = 11665 :=
  checkedStep 123686 500 11623 42 (by decide) pi_123686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_124686 : Nat.primeCounting' 124686 = 11706 :=
  checkedStep 124186 500 11665 41 (by decide) pi_124186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_125186 : Nat.primeCounting' 125186 = 11749 :=
  checkedStep 124686 500 11706 43 (by decide) pi_124686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_125686 : Nat.primeCounting' 125686 = 11792 :=
  checkedStep 125186 500 11749 43 (by decide) pi_125186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_126186 : Nat.primeCounting' 126186 = 11836 :=
  checkedStep 125686 500 11792 44 (by decide) pi_125686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_126686 : Nat.primeCounting' 126686 = 11877 :=
  checkedStep 126186 500 11836 41 (by decide) pi_126186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_127186 : Nat.primeCounting' 127186 = 11913 :=
  checkedStep 126686 500 11877 36 (by decide) pi_126686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_127686 : Nat.primeCounting' 127686 = 11959 :=
  checkedStep 127186 500 11913 46 (by decide) pi_127186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_128186 : Nat.primeCounting' 128186 = 11999 :=
  checkedStep 127686 500 11959 40 (by decide) pi_127686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_128686 : Nat.primeCounting' 128686 = 12049 :=
  checkedStep 128186 500 11999 50 (by decide) pi_128186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_129186 : Nat.primeCounting' 129186 = 12090 :=
  checkedStep 128686 500 12049 41 (by decide) pi_128686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_129686 : Nat.primeCounting' 129686 = 12137 :=
  checkedStep 129186 500 12090 47 (by decide) pi_129186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_130186 : Nat.primeCounting' 130186 = 12175 :=
  checkedStep 129686 500 12137 38 (by decide) pi_129686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_130686 : Nat.primeCounting' 130686 = 12223 :=
  checkedStep 130186 500 12175 48 (by decide) pi_130186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_131186 : Nat.primeCounting' 131186 = 12258 :=
  checkedStep 130686 500 12223 35 (by decide) pi_130686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_131686 : Nat.primeCounting' 131686 = 12298 :=
  checkedStep 131186 500 12258 40 (by decide) pi_131186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_132186 : Nat.primeCounting' 132186 = 12341 :=
  checkedStep 131686 500 12298 43 (by decide) pi_131686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_132686 : Nat.primeCounting' 132686 = 12385 :=
  checkedStep 132186 500 12341 44 (by decide) pi_132186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_133186 : Nat.primeCounting' 133186 = 12430 :=
  checkedStep 132686 500 12385 45 (by decide) pi_132686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_133686 : Nat.primeCounting' 133686 = 12471 :=
  checkedStep 133186 500 12430 41 (by decide) pi_133186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_134186 : Nat.primeCounting' 134186 = 12511 :=
  checkedStep 133686 500 12471 40 (by decide) pi_133686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_134686 : Nat.primeCounting' 134686 = 12553 :=
  checkedStep 134186 500 12511 42 (by decide) pi_134186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_135186 : Nat.primeCounting' 135186 = 12591 :=
  checkedStep 134686 500 12553 38 (by decide) pi_134686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_135686 : Nat.primeCounting' 135686 = 12641 :=
  checkedStep 135186 500 12591 50 (by decide) pi_135186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_136186 : Nat.primeCounting' 136186 = 12679 :=
  checkedStep 135686 500 12641 38 (by decide) pi_135686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_136686 : Nat.primeCounting' 136686 = 12730 :=
  checkedStep 136186 500 12679 51 (by decide) pi_136186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_137186 : Nat.primeCounting' 137186 = 12773 :=
  checkedStep 136686 500 12730 43 (by decide) pi_136686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_137686 : Nat.primeCounting' 137686 = 12815 :=
  checkedStep 137186 500 12773 42 (by decide) pi_137186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_138186 : Nat.primeCounting' 138186 = 12857 :=
  checkedStep 137686 500 12815 42 (by decide) pi_137686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_138686 : Nat.primeCounting' 138686 = 12904 :=
  checkedStep 138186 500 12857 47 (by decide) pi_138186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_139186 : Nat.primeCounting' 139186 = 12937 :=
  checkedStep 138686 500 12904 33 (by decide) pi_138686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_139686 : Nat.primeCounting' 139686 = 12981 :=
  checkedStep 139186 500 12937 44 (by decide) pi_139186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_140186 : Nat.primeCounting' 140186 = 13022 :=
  checkedStep 139686 500 12981 41 (by decide) pi_139686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_140686 : Nat.primeCounting' 140686 = 13070 :=
  checkedStep 140186 500 13022 48 (by decide) pi_140186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_141186 : Nat.primeCounting' 141186 = 13111 :=
  checkedStep 140686 500 13070 41 (by decide) pi_140686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_141686 : Nat.primeCounting' 141686 = 13156 :=
  checkedStep 141186 500 13111 45 (by decide) pi_141186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_142186 : Nat.primeCounting' 142186 = 13201 :=
  checkedStep 141686 500 13156 45 (by decide) pi_141686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_142686 : Nat.primeCounting' 142686 = 13239 :=
  checkedStep 142186 500 13201 38 (by decide) pi_142186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_143186 : Nat.primeCounting' 143186 = 13276 :=
  checkedStep 142686 500 13239 37 (by decide) pi_142686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_143686 : Nat.primeCounting' 143686 = 13318 :=
  checkedStep 143186 500 13276 42 (by decide) pi_143186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_144186 : Nat.primeCounting' 144186 = 13356 :=
  checkedStep 143686 500 13318 38 (by decide) pi_143686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_144686 : Nat.primeCounting' 144686 = 13396 :=
  checkedStep 144186 500 13356 40 (by decide) pi_144186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_145186 : Nat.primeCounting' 145186 = 13436 :=
  checkedStep 144686 500 13396 40 (by decide) pi_144686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_145686 : Nat.primeCounting' 145686 = 13480 :=
  checkedStep 145186 500 13436 44 (by decide) pi_145186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_146186 : Nat.primeCounting' 146186 = 13523 :=
  checkedStep 145686 500 13480 43 (by decide) pi_145686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_146686 : Nat.primeCounting' 146686 = 13566 :=
  checkedStep 146186 500 13523 43 (by decide) pi_146186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_147186 : Nat.primeCounting' 147186 = 13605 :=
  checkedStep 146686 500 13566 39 (by decide) pi_146686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_147686 : Nat.primeCounting' 147686 = 13650 :=
  checkedStep 147186 500 13605 45 (by decide) pi_147186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_148186 : Nat.primeCounting' 148186 = 13688 :=
  checkedStep 147686 500 13650 38 (by decide) pi_147686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_148686 : Nat.primeCounting' 148686 = 13728 :=
  checkedStep 148186 500 13688 40 (by decide) pi_148186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_149186 : Nat.primeCounting' 149186 = 13778 :=
  checkedStep 148686 500 13728 50 (by decide) pi_148686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_149686 : Nat.primeCounting' 149686 = 13820 :=
  checkedStep 149186 500 13778 42 (by decide) pi_149186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_150186 : Nat.primeCounting' 150186 = 13863 :=
  checkedStep 149686 500 13820 43 (by decide) pi_149686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_150686 : Nat.primeCounting' 150686 = 13906 :=
  checkedStep 150186 500 13863 43 (by decide) pi_150186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_151186 : Nat.primeCounting' 151186 = 13948 :=
  checkedStep 150686 500 13906 42 (by decide) pi_150686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_151686 : Nat.primeCounting' 151686 = 13997 :=
  checkedStep 151186 500 13948 49 (by decide) pi_151186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_152186 : Nat.primeCounting' 152186 = 14038 :=
  checkedStep 151686 500 13997 41 (by decide) pi_151686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_152686 : Nat.primeCounting' 152686 = 14082 :=
  checkedStep 152186 500 14038 44 (by decide) pi_152186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_153186 : Nat.primeCounting' 153186 = 14123 :=
  checkedStep 152686 500 14082 41 (by decide) pi_152686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_153686 : Nat.primeCounting' 153686 = 14164 :=
  checkedStep 153186 500 14123 41 (by decide) pi_153186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_154186 : Nat.primeCounting' 154186 = 14206 :=
  checkedStep 153686 500 14164 42 (by decide) pi_153686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_154686 : Nat.primeCounting' 154686 = 14246 :=
  checkedStep 154186 500 14206 40 (by decide) pi_154186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_155186 : Nat.primeCounting' 155186 = 14287 :=
  checkedStep 154686 500 14246 41 (by decide) pi_154686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_155686 : Nat.primeCounting' 155686 = 14331 :=
  checkedStep 155186 500 14287 44 (by decide) pi_155186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_156186 : Nat.primeCounting' 156186 = 14372 :=
  checkedStep 155686 500 14331 41 (by decide) pi_155686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_156686 : Nat.primeCounting' 156686 = 14410 :=
  checkedStep 156186 500 14372 38 (by decide) pi_156186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_157186 : Nat.primeCounting' 157186 = 14450 :=
  checkedStep 156686 500 14410 40 (by decide) pi_156686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_157686 : Nat.primeCounting' 157686 = 14497 :=
  checkedStep 157186 500 14450 47 (by decide) pi_157186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_158186 : Nat.primeCounting' 158186 = 14533 :=
  checkedStep 157686 500 14497 36 (by decide) pi_157686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_158686 : Nat.primeCounting' 158686 = 14576 :=
  checkedStep 158186 500 14533 43 (by decide) pi_158186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_159186 : Nat.primeCounting' 159186 = 14612 :=
  checkedStep 158686 500 14576 36 (by decide) pi_158686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_159686 : Nat.primeCounting' 159686 = 14656 :=
  checkedStep 159186 500 14612 44 (by decide) pi_159186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_160186 : Nat.primeCounting' 160186 = 14701 :=
  checkedStep 159686 500 14656 45 (by decide) pi_159686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_160686 : Nat.primeCounting' 160686 = 14741 :=
  checkedStep 160186 500 14701 40 (by decide) pi_160186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_161186 : Nat.primeCounting' 161186 = 14784 :=
  checkedStep 160686 500 14741 43 (by decide) pi_160686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_161686 : Nat.primeCounting' 161686 = 14824 :=
  checkedStep 161186 500 14784 40 (by decide) pi_161186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_162186 : Nat.primeCounting' 162186 = 14862 :=
  checkedStep 161686 500 14824 38 (by decide) pi_161686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_162686 : Nat.primeCounting' 162686 = 14903 :=
  checkedStep 162186 500 14862 41 (by decide) pi_162186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_163186 : Nat.primeCounting' 163186 = 14948 :=
  checkedStep 162686 500 14903 45 (by decide) pi_162686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_163686 : Nat.primeCounting' 163686 = 14989 :=
  checkedStep 163186 500 14948 41 (by decide) pi_163186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_164186 : Nat.primeCounting' 164186 = 15030 :=
  checkedStep 163686 500 14989 41 (by decide) pi_163686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_164686 : Nat.primeCounting' 164686 = 15074 :=
  checkedStep 164186 500 15030 44 (by decide) pi_164186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_165186 : Nat.primeCounting' 165186 = 15107 :=
  checkedStep 164686 500 15074 33 (by decide) pi_164686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_165686 : Nat.primeCounting' 165686 = 15149 :=
  checkedStep 165186 500 15107 42 (by decide) pi_165186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_166186 : Nat.primeCounting' 166186 = 15186 :=
  checkedStep 165686 500 15149 37 (by decide) pi_165686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_166686 : Nat.primeCounting' 166686 = 15228 :=
  checkedStep 166186 500 15186 42 (by decide) pi_166186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_167186 : Nat.primeCounting' 167186 = 15275 :=
  checkedStep 166686 500 15228 47 (by decide) pi_166686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_167686 : Nat.primeCounting' 167686 = 15316 :=
  checkedStep 167186 500 15275 41 (by decide) pi_167186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_168186 : Nat.primeCounting' 168186 = 15350 :=
  checkedStep 167686 500 15316 34 (by decide) pi_167686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_168686 : Nat.primeCounting' 168686 = 15388 :=
  checkedStep 168186 500 15350 38 (by decide) pi_168186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_169186 : Nat.primeCounting' 169186 = 15427 :=
  checkedStep 168686 500 15388 39 (by decide) pi_168686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_169686 : Nat.primeCounting' 169686 = 15469 :=
  checkedStep 169186 500 15427 42 (by decide) pi_169186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_170186 : Nat.primeCounting' 170186 = 15511 :=
  checkedStep 169686 500 15469 42 (by decide) pi_169686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_170686 : Nat.primeCounting' 170686 = 15556 :=
  checkedStep 170186 500 15511 45 (by decide) pi_170186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_171186 : Nat.primeCounting' 171186 = 15601 :=
  checkedStep 170686 500 15556 45 (by decide) pi_170686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_171686 : Nat.primeCounting' 171686 = 15640 :=
  checkedStep 171186 500 15601 39 (by decide) pi_171186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_172186 : Nat.primeCounting' 172186 = 15682 :=
  checkedStep 171686 500 15640 42 (by decide) pi_171686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_172686 : Nat.primeCounting' 172686 = 15729 :=
  checkedStep 172186 500 15682 47 (by decide) pi_172186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_173186 : Nat.primeCounting' 173186 = 15767 :=
  checkedStep 172686 500 15729 38 (by decide) pi_172686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_173686 : Nat.primeCounting' 173686 = 15805 :=
  checkedStep 173186 500 15767 38 (by decide) pi_173186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_174186 : Nat.primeCounting' 174186 = 15851 :=
  checkedStep 173686 500 15805 46 (by decide) pi_173686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_174686 : Nat.primeCounting' 174686 = 15892 :=
  checkedStep 174186 500 15851 41 (by decide) pi_174186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_175186 : Nat.primeCounting' 175186 = 15927 :=
  checkedStep 174686 500 15892 35 (by decide) pi_174686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_175686 : Nat.primeCounting' 175686 = 15961 :=
  checkedStep 175186 500 15927 34 (by decide) pi_175186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_176186 : Nat.primeCounting' 176186 = 16008 :=
  checkedStep 175686 500 15961 47 (by decide) pi_175686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_176686 : Nat.primeCounting' 176686 = 16059 :=
  checkedStep 176186 500 16008 51 (by decide) pi_176186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_177186 : Nat.primeCounting' 177186 = 16099 :=
  checkedStep 176686 500 16059 40 (by decide) pi_176686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_177686 : Nat.primeCounting' 177686 = 16134 :=
  checkedStep 177186 500 16099 35 (by decide) pi_177186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_178186 : Nat.primeCounting' 178186 = 16174 :=
  checkedStep 177686 500 16134 40 (by decide) pi_177686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_178686 : Nat.primeCounting' 178686 = 16219 :=
  checkedStep 178186 500 16174 45 (by decide) pi_178186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_179186 : Nat.primeCounting' 179186 = 16264 :=
  checkedStep 178686 500 16219 45 (by decide) pi_178686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_179686 : Nat.primeCounting' 179686 = 16310 :=
  checkedStep 179186 500 16264 46 (by decide) pi_179186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_180186 : Nat.primeCounting' 180186 = 16355 :=
  checkedStep 179686 500 16310 45 (by decide) pi_179686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_180686 : Nat.primeCounting' 180686 = 16397 :=
  checkedStep 180186 500 16355 42 (by decide) pi_180186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_181186 : Nat.primeCounting' 181186 = 16426 :=
  checkedStep 180686 500 16397 29 (by decide) pi_180686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_181686 : Nat.primeCounting' 181686 = 16463 :=
  checkedStep 181186 500 16426 37 (by decide) pi_181186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_182186 : Nat.primeCounting' 182186 = 16513 :=
  checkedStep 181686 500 16463 50 (by decide) pi_181686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_182686 : Nat.primeCounting' 182686 = 16556 :=
  checkedStep 182186 500 16513 43 (by decide) pi_182186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_183186 : Nat.primeCounting' 183186 = 16594 :=
  checkedStep 182686 500 16556 38 (by decide) pi_182686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_183686 : Nat.primeCounting' 183686 = 16639 :=
  checkedStep 183186 500 16594 45 (by decide) pi_183186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_184186 : Nat.primeCounting' 184186 = 16678 :=
  checkedStep 183686 500 16639 39 (by decide) pi_183686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_184686 : Nat.primeCounting' 184686 = 16719 :=
  checkedStep 184186 500 16678 41 (by decide) pi_184186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_185186 : Nat.primeCounting' 185186 = 16764 :=
  checkedStep 184686 500 16719 45 (by decide) pi_184686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_185686 : Nat.primeCounting' 185686 = 16804 :=
  checkedStep 185186 500 16764 40 (by decide) pi_185186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_186186 : Nat.primeCounting' 186186 = 16853 :=
  checkedStep 185686 500 16804 49 (by decide) pi_185686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_186686 : Nat.primeCounting' 186686 = 16892 :=
  checkedStep 186186 500 16853 39 (by decide) pi_186186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_187186 : Nat.primeCounting' 187186 = 16936 :=
  checkedStep 186686 500 16892 44 (by decide) pi_186686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_187686 : Nat.primeCounting' 187686 = 16978 :=
  checkedStep 187186 500 16936 42 (by decide) pi_187186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_188186 : Nat.primeCounting' 188186 = 17013 :=
  checkedStep 187686 500 16978 35 (by decide) pi_187686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_188686 : Nat.primeCounting' 188686 = 17052 :=
  checkedStep 188186 500 17013 39 (by decide) pi_188186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_189186 : Nat.primeCounting' 189186 = 17094 :=
  checkedStep 188686 500 17052 42 (by decide) pi_188686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_189686 : Nat.primeCounting' 189686 = 17141 :=
  checkedStep 189186 500 17094 47 (by decide) pi_189186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_190186 : Nat.primeCounting' 190186 = 17181 :=
  checkedStep 189686 500 17141 40 (by decide) pi_189686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_190686 : Nat.primeCounting' 190686 = 17219 :=
  checkedStep 190186 500 17181 38 (by decide) pi_190186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_191186 : Nat.primeCounting' 191186 = 17261 :=
  checkedStep 190686 500 17219 42 (by decide) pi_190686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_191686 : Nat.primeCounting' 191686 = 17301 :=
  checkedStep 191186 500 17261 40 (by decide) pi_191186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_192186 : Nat.primeCounting' 192186 = 17342 :=
  checkedStep 191686 500 17301 41 (by decide) pi_191686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_192686 : Nat.primeCounting' 192686 = 17387 :=
  checkedStep 192186 500 17342 45 (by decide) pi_192186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_193186 : Nat.primeCounting' 193186 = 17431 :=
  checkedStep 192686 500 17387 44 (by decide) pi_192686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_193686 : Nat.primeCounting' 193686 = 17470 :=
  checkedStep 193186 500 17431 39 (by decide) pi_193186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_194186 : Nat.primeCounting' 194186 = 17515 :=
  checkedStep 193686 500 17470 45 (by decide) pi_193686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_194686 : Nat.primeCounting' 194686 = 17546 :=
  checkedStep 194186 500 17515 31 (by decide) pi_194186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_195186 : Nat.primeCounting' 195186 = 17590 :=
  checkedStep 194686 500 17546 44 (by decide) pi_194686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_195686 : Nat.primeCounting' 195686 = 17627 :=
  checkedStep 195186 500 17590 37 (by decide) pi_195186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_196186 : Nat.primeCounting' 196186 = 17674 :=
  checkedStep 195686 500 17627 47 (by decide) pi_195686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_196686 : Nat.primeCounting' 196686 = 17710 :=
  checkedStep 196186 500 17674 36 (by decide) pi_196186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_197186 : Nat.primeCounting' 197186 = 17750 :=
  checkedStep 196686 500 17710 40 (by decide) pi_196686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_197686 : Nat.primeCounting' 197686 = 17794 :=
  checkedStep 197186 500 17750 44 (by decide) pi_197186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_198186 : Nat.primeCounting' 198186 = 17835 :=
  checkedStep 197686 500 17794 41 (by decide) pi_197686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_198686 : Nat.primeCounting' 198686 = 17879 :=
  checkedStep 198186 500 17835 44 (by decide) pi_198186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_199186 : Nat.primeCounting' 199186 = 17918 :=
  checkedStep 198686 500 17879 39 (by decide) pi_198686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_199686 : Nat.primeCounting' 199686 = 17957 :=
  checkedStep 199186 500 17918 39 (by decide) pi_199186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_200186 : Nat.primeCounting' 200186 = 18000 :=
  checkedStep 199686 500 17957 43 (by decide) pi_199686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_200686 : Nat.primeCounting' 200686 = 18036 :=
  checkedStep 200186 500 18000 36 (by decide) pi_200186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_201186 : Nat.primeCounting' 201186 = 18075 :=
  checkedStep 200686 500 18036 39 (by decide) pi_200686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_201686 : Nat.primeCounting' 201686 = 18116 :=
  checkedStep 201186 500 18075 41 (by decide) pi_201186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_202186 : Nat.primeCounting' 202186 = 18162 :=
  checkedStep 201686 500 18116 46 (by decide) pi_201686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_202686 : Nat.primeCounting' 202686 = 18199 :=
  checkedStep 202186 500 18162 37 (by decide) pi_202186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_203186 : Nat.primeCounting' 203186 = 18236 :=
  checkedStep 202686 500 18199 37 (by decide) pi_202686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_203686 : Nat.primeCounting' 203686 = 18280 :=
  checkedStep 203186 500 18236 44 (by decide) pi_203186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_204186 : Nat.primeCounting' 204186 = 18320 :=
  checkedStep 203686 500 18280 40 (by decide) pi_203686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_204686 : Nat.primeCounting' 204686 = 18358 :=
  checkedStep 204186 500 18320 38 (by decide) pi_204186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_205186 : Nat.primeCounting' 205186 = 18397 :=
  checkedStep 204686 500 18358 39 (by decide) pi_204686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_205686 : Nat.primeCounting' 205686 = 18443 :=
  checkedStep 205186 500 18397 46 (by decide) pi_205186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_206186 : Nat.primeCounting' 206186 = 18480 :=
  checkedStep 205686 500 18443 37 (by decide) pi_205686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_206686 : Nat.primeCounting' 206686 = 18525 :=
  checkedStep 206186 500 18480 45 (by decide) pi_206186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_207186 : Nat.primeCounting' 207186 = 18560 :=
  checkedStep 206686 500 18525 35 (by decide) pi_206686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_207686 : Nat.primeCounting' 207686 = 18611 :=
  checkedStep 207186 500 18560 51 (by decide) pi_207186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_208186 : Nat.primeCounting' 208186 = 18649 :=
  checkedStep 207686 500 18611 38 (by decide) pi_207686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_208686 : Nat.primeCounting' 208686 = 18695 :=
  checkedStep 208186 500 18649 46 (by decide) pi_208186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_209186 : Nat.primeCounting' 209186 = 18730 :=
  checkedStep 208686 500 18695 35 (by decide) pi_208686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_209686 : Nat.primeCounting' 209686 = 18778 :=
  checkedStep 209186 500 18730 48 (by decide) pi_209186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_210186 : Nat.primeCounting' 210186 = 18824 :=
  checkedStep 209686 500 18778 46 (by decide) pi_209686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_210686 : Nat.primeCounting' 210686 = 18866 :=
  checkedStep 210186 500 18824 42 (by decide) pi_210186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_211186 : Nat.primeCounting' 211186 = 18905 :=
  checkedStep 210686 500 18866 39 (by decide) pi_210686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_211686 : Nat.primeCounting' 211686 = 18949 :=
  checkedStep 211186 500 18905 44 (by decide) pi_211186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_212186 : Nat.primeCounting' 212186 = 18989 :=
  checkedStep 211686 500 18949 40 (by decide) pi_211686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_212686 : Nat.primeCounting' 212686 = 19025 :=
  checkedStep 212186 500 18989 36 (by decide) pi_212186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_213186 : Nat.primeCounting' 213186 = 19061 :=
  checkedStep 212686 500 19025 36 (by decide) pi_212686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_213686 : Nat.primeCounting' 213686 = 19103 :=
  checkedStep 213186 500 19061 42 (by decide) pi_213186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_214186 : Nat.primeCounting' 214186 = 19145 :=
  checkedStep 213686 500 19103 42 (by decide) pi_213686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_214686 : Nat.primeCounting' 214686 = 19187 :=
  checkedStep 214186 500 19145 42 (by decide) pi_214186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_215186 : Nat.primeCounting' 215186 = 19224 :=
  checkedStep 214686 500 19187 37 (by decide) pi_214686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_215686 : Nat.primeCounting' 215686 = 19261 :=
  checkedStep 215186 500 19224 37 (by decide) pi_215186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_216186 : Nat.primeCounting' 216186 = 19302 :=
  checkedStep 215686 500 19261 41 (by decide) pi_215686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_216686 : Nat.primeCounting' 216686 = 19337 :=
  checkedStep 216186 500 19302 35 (by decide) pi_216186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_217186 : Nat.primeCounting' 217186 = 19376 :=
  checkedStep 216686 500 19337 39 (by decide) pi_216686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_217686 : Nat.primeCounting' 217686 = 19420 :=
  checkedStep 217186 500 19376 44 (by decide) pi_217186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_218186 : Nat.primeCounting' 218186 = 19459 :=
  checkedStep 217686 500 19420 39 (by decide) pi_217686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_218686 : Nat.primeCounting' 218686 = 19500 :=
  checkedStep 218186 500 19459 41 (by decide) pi_218186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_219186 : Nat.primeCounting' 219186 = 19543 :=
  checkedStep 218686 500 19500 43 (by decide) pi_218686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_219686 : Nat.primeCounting' 219686 = 19584 :=
  checkedStep 219186 500 19543 41 (by decide) pi_219186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_220186 : Nat.primeCounting' 220186 = 19631 :=
  checkedStep 219686 500 19584 47 (by decide) pi_219686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_220686 : Nat.primeCounting' 220686 = 19668 :=
  checkedStep 220186 500 19631 37 (by decide) pi_220186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_221186 : Nat.primeCounting' 221186 = 19709 :=
  checkedStep 220686 500 19668 41 (by decide) pi_220686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_221686 : Nat.primeCounting' 221686 = 19751 :=
  checkedStep 221186 500 19709 42 (by decide) pi_221186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_222186 : Nat.primeCounting' 222186 = 19794 :=
  checkedStep 221686 500 19751 43 (by decide) pi_221686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_222686 : Nat.primeCounting' 222686 = 19831 :=
  checkedStep 222186 500 19794 37 (by decide) pi_222186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_223186 : Nat.primeCounting' 223186 = 19871 :=
  checkedStep 222686 500 19831 40 (by decide) pi_222686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_223686 : Nat.primeCounting' 223686 = 19916 :=
  checkedStep 223186 500 19871 45 (by decide) pi_223186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_224186 : Nat.primeCounting' 224186 = 19953 :=
  checkedStep 223686 500 19916 37 (by decide) pi_223686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_224686 : Nat.primeCounting' 224686 = 19995 :=
  checkedStep 224186 500 19953 42 (by decide) pi_224186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_225186 : Nat.primeCounting' 225186 = 20036 :=
  checkedStep 224686 500 19995 41 (by decide) pi_224686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_225686 : Nat.primeCounting' 225686 = 20078 :=
  checkedStep 225186 500 20036 42 (by decide) pi_225186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_226186 : Nat.primeCounting' 226186 = 20118 :=
  checkedStep 225686 500 20078 40 (by decide) pi_225686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_226686 : Nat.primeCounting' 226686 = 20158 :=
  checkedStep 226186 500 20118 40 (by decide) pi_226186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_227186 : Nat.primeCounting' 227186 = 20194 :=
  checkedStep 226686 500 20158 36 (by decide) pi_226686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_227686 : Nat.primeCounting' 227686 = 20242 :=
  checkedStep 227186 500 20194 48 (by decide) pi_227186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_228186 : Nat.primeCounting' 228186 = 20272 :=
  checkedStep 227686 500 20242 30 (by decide) pi_227686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_228686 : Nat.primeCounting' 228686 = 20319 :=
  checkedStep 228186 500 20272 47 (by decide) pi_228186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_229186 : Nat.primeCounting' 229186 = 20362 :=
  checkedStep 228686 500 20319 43 (by decide) pi_228686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_229686 : Nat.primeCounting' 229686 = 20406 :=
  checkedStep 229186 500 20362 44 (by decide) pi_229186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_230186 : Nat.primeCounting' 230186 = 20452 :=
  checkedStep 229686 500 20406 46 (by decide) pi_229686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_230686 : Nat.primeCounting' 230686 = 20495 :=
  checkedStep 230186 500 20452 43 (by decide) pi_230186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_231186 : Nat.primeCounting' 231186 = 20533 :=
  checkedStep 230686 500 20495 38 (by decide) pi_230686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_231686 : Nat.primeCounting' 231686 = 20577 :=
  checkedStep 231186 500 20533 44 (by decide) pi_231186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_232186 : Nat.primeCounting' 232186 = 20614 :=
  checkedStep 231686 500 20577 37 (by decide) pi_231686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_232686 : Nat.primeCounting' 232686 = 20651 :=
  checkedStep 232186 500 20614 37 (by decide) pi_232186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_233186 : Nat.primeCounting' 233186 = 20687 :=
  checkedStep 232686 500 20651 36 (by decide) pi_232686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_233686 : Nat.primeCounting' 233686 = 20724 :=
  checkedStep 233186 500 20687 37 (by decide) pi_233186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_234186 : Nat.primeCounting' 234186 = 20760 :=
  checkedStep 233686 500 20724 36 (by decide) pi_233686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_234686 : Nat.primeCounting' 234686 = 20804 :=
  checkedStep 234186 500 20760 44 (by decide) pi_234186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_235186 : Nat.primeCounting' 235186 = 20849 :=
  checkedStep 234686 500 20804 45 (by decide) pi_234686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_235686 : Nat.primeCounting' 235686 = 20884 :=
  checkedStep 235186 500 20849 35 (by decide) pi_235186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_236186 : Nat.primeCounting' 236186 = 20919 :=
  checkedStep 235686 500 20884 35 (by decide) pi_235686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_236686 : Nat.primeCounting' 236686 = 20955 :=
  checkedStep 236186 500 20919 36 (by decide) pi_236186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_237186 : Nat.primeCounting' 237186 = 20999 :=
  checkedStep 236686 500 20955 44 (by decide) pi_236686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_237686 : Nat.primeCounting' 237686 = 21029 :=
  checkedStep 237186 500 20999 30 (by decide) pi_237186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_238186 : Nat.primeCounting' 238186 = 21074 :=
  checkedStep 237686 500 21029 45 (by decide) pi_237686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_238686 : Nat.primeCounting' 238686 = 21115 :=
  checkedStep 238186 500 21074 41 (by decide) pi_238186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_239186 : Nat.primeCounting' 239186 = 21155 :=
  checkedStep 238686 500 21115 40 (by decide) pi_238686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_239686 : Nat.primeCounting' 239686 = 21195 :=
  checkedStep 239186 500 21155 40 (by decide) pi_239186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_240186 : Nat.primeCounting' 240186 = 21239 :=
  checkedStep 239686 500 21195 44 (by decide) pi_239686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_240686 : Nat.primeCounting' 240686 = 21275 :=
  checkedStep 240186 500 21239 36 (by decide) pi_240186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_241186 : Nat.primeCounting' 241186 = 21317 :=
  checkedStep 240686 500 21275 42 (by decide) pi_240686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_241686 : Nat.primeCounting' 241686 = 21361 :=
  checkedStep 241186 500 21317 44 (by decide) pi_241186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_242186 : Nat.primeCounting' 242186 = 21405 :=
  checkedStep 241686 500 21361 44 (by decide) pi_241686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_242686 : Nat.primeCounting' 242686 = 21446 :=
  checkedStep 242186 500 21405 41 (by decide) pi_242186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_243186 : Nat.primeCounting' 243186 = 21482 :=
  checkedStep 242686 500 21446 36 (by decide) pi_242686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_243686 : Nat.primeCounting' 243686 = 21523 :=
  checkedStep 243186 500 21482 41 (by decide) pi_243186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_244186 : Nat.primeCounting' 244186 = 21560 :=
  checkedStep 243686 500 21523 37 (by decide) pi_243686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_244686 : Nat.primeCounting' 244686 = 21607 :=
  checkedStep 244186 500 21560 47 (by decide) pi_244186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_245186 : Nat.primeCounting' 245186 = 21648 :=
  checkedStep 244686 500 21607 41 (by decide) pi_244686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_245686 : Nat.primeCounting' 245686 = 21688 :=
  checkedStep 245186 500 21648 40 (by decide) pi_245186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_246186 : Nat.primeCounting' 246186 = 21725 :=
  checkedStep 245686 500 21688 37 (by decide) pi_245686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_246686 : Nat.primeCounting' 246686 = 21767 :=
  checkedStep 246186 500 21725 42 (by decide) pi_246186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_247186 : Nat.primeCounting' 247186 = 21807 :=
  checkedStep 246686 500 21767 40 (by decide) pi_246686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_247686 : Nat.primeCounting' 247686 = 21847 :=
  checkedStep 247186 500 21807 40 (by decide) pi_247186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_248186 : Nat.primeCounting' 248186 = 21894 :=
  checkedStep 247686 500 21847 47 (by decide) pi_247686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_248686 : Nat.primeCounting' 248686 = 21936 :=
  checkedStep 248186 500 21894 42 (by decide) pi_248186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_249186 : Nat.primeCounting' 249186 = 21977 :=
  checkedStep 248686 500 21936 41 (by decide) pi_248686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_249686 : Nat.primeCounting' 249686 = 22019 :=
  checkedStep 249186 500 21977 42 (by decide) pi_249186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_250186 : Nat.primeCounting' 250186 = 22060 :=
  checkedStep 249686 500 22019 41 (by decide) pi_249686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_250686 : Nat.primeCounting' 250686 = 22084 :=
  checkedStep 250186 500 22060 24 (by decide) pi_250186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_251186 : Nat.primeCounting' 251186 = 22132 :=
  checkedStep 250686 500 22084 48 (by decide) pi_250686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_251686 : Nat.primeCounting' 251686 = 22179 :=
  checkedStep 251186 500 22132 47 (by decide) pi_251186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_252186 : Nat.primeCounting' 252186 = 22218 :=
  checkedStep 251686 500 22179 39 (by decide) pi_251686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_252686 : Nat.primeCounting' 252686 = 22254 :=
  checkedStep 252186 500 22218 36 (by decide) pi_252186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_253186 : Nat.primeCounting' 253186 = 22292 :=
  checkedStep 252686 500 22254 38 (by decide) pi_252686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_253686 : Nat.primeCounting' 253686 = 22333 :=
  checkedStep 253186 500 22292 41 (by decide) pi_253186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_254186 : Nat.primeCounting' 254186 = 22376 :=
  checkedStep 253686 500 22333 43 (by decide) pi_253686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_254686 : Nat.primeCounting' 254686 = 22407 :=
  checkedStep 254186 500 22376 31 (by decide) pi_254186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_255186 : Nat.primeCounting' 255186 = 22457 :=
  checkedStep 254686 500 22407 50 (by decide) pi_254686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_255686 : Nat.primeCounting' 255686 = 22499 :=
  checkedStep 255186 500 22457 42 (by decide) pi_255186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_256186 : Nat.primeCounting' 256186 = 22541 :=
  checkedStep 255686 500 22499 42 (by decide) pi_255686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_256686 : Nat.primeCounting' 256686 = 22577 :=
  checkedStep 256186 500 22541 36 (by decide) pi_256186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_257186 : Nat.primeCounting' 257186 = 22610 :=
  checkedStep 256686 500 22577 33 (by decide) pi_256686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_257686 : Nat.primeCounting' 257686 = 22649 :=
  checkedStep 257186 500 22610 39 (by decide) pi_257186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_258186 : Nat.primeCounting' 258186 = 22691 :=
  checkedStep 257686 500 22649 42 (by decide) pi_257686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_258686 : Nat.primeCounting' 258686 = 22735 :=
  checkedStep 258186 500 22691 44 (by decide) pi_258186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_259186 : Nat.primeCounting' 259186 = 22775 :=
  checkedStep 258686 500 22735 40 (by decide) pi_258686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_259686 : Nat.primeCounting' 259686 = 22813 :=
  checkedStep 259186 500 22775 38 (by decide) pi_259186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_260186 : Nat.primeCounting' 260186 = 22849 :=
  checkedStep 259686 500 22813 36 (by decide) pi_259686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_260686 : Nat.primeCounting' 260686 = 22889 :=
  checkedStep 260186 500 22849 40 (by decide) pi_260186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_261186 : Nat.primeCounting' 261186 = 22928 :=
  checkedStep 260686 500 22889 39 (by decide) pi_260686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_261686 : Nat.primeCounting' 261686 = 22966 :=
  checkedStep 261186 500 22928 38 (by decide) pi_261186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_262186 : Nat.primeCounting' 262186 = 23003 :=
  checkedStep 261686 500 22966 37 (by decide) pi_261686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_262686 : Nat.primeCounting' 262686 = 23044 :=
  checkedStep 262186 500 23003 41 (by decide) pi_262186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_263186 : Nat.primeCounting' 263186 = 23081 :=
  checkedStep 262686 500 23044 37 (by decide) pi_262686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_263686 : Nat.primeCounting' 263686 = 23125 :=
  checkedStep 263186 500 23081 44 (by decide) pi_263186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_264186 : Nat.primeCounting' 264186 = 23168 :=
  checkedStep 263686 500 23125 43 (by decide) pi_263686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_264686 : Nat.primeCounting' 264686 = 23201 :=
  checkedStep 264186 500 23168 33 (by decide) pi_264186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_265186 : Nat.primeCounting' 265186 = 23245 :=
  checkedStep 264686 500 23201 44 (by decide) pi_264686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_265686 : Nat.primeCounting' 265686 = 23283 :=
  checkedStep 265186 500 23245 38 (by decide) pi_265186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_266186 : Nat.primeCounting' 266186 = 23330 :=
  checkedStep 265686 500 23283 47 (by decide) pi_265686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_266686 : Nat.primeCounting' 266686 = 23366 :=
  checkedStep 266186 500 23330 36 (by decide) pi_266186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_267186 : Nat.primeCounting' 267186 = 23404 :=
  checkedStep 266686 500 23366 38 (by decide) pi_266686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_267686 : Nat.primeCounting' 267686 = 23461 :=
  checkedStep 267186 500 23404 57 (by decide) pi_267186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_268186 : Nat.primeCounting' 268186 = 23500 :=
  checkedStep 267686 500 23461 39 (by decide) pi_267686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_268686 : Nat.primeCounting' 268686 = 23531 :=
  checkedStep 268186 500 23500 31 (by decide) pi_268186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_269186 : Nat.primeCounting' 269186 = 23579 :=
  checkedStep 268686 500 23531 48 (by decide) pi_268686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_269686 : Nat.primeCounting' 269686 = 23621 :=
  checkedStep 269186 500 23579 42 (by decide) pi_269186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_270186 : Nat.primeCounting' 270186 = 23657 :=
  checkedStep 269686 500 23621 36 (by decide) pi_269686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_270686 : Nat.primeCounting' 270686 = 23702 :=
  checkedStep 270186 500 23657 45 (by decide) pi_270186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_271186 : Nat.primeCounting' 271186 = 23742 :=
  checkedStep 270686 500 23702 40 (by decide) pi_270686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_271686 : Nat.primeCounting' 271686 = 23779 :=
  checkedStep 271186 500 23742 37 (by decide) pi_271186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_272186 : Nat.primeCounting' 272186 = 23817 :=
  checkedStep 271686 500 23779 38 (by decide) pi_271686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_272686 : Nat.primeCounting' 272686 = 23862 :=
  checkedStep 272186 500 23817 45 (by decide) pi_272186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_273186 : Nat.primeCounting' 273186 = 23903 :=
  checkedStep 272686 500 23862 41 (by decide) pi_272686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_273686 : Nat.primeCounting' 273686 = 23934 :=
  checkedStep 273186 500 23903 31 (by decide) pi_273186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_274186 : Nat.primeCounting' 274186 = 23974 :=
  checkedStep 273686 500 23934 40 (by decide) pi_273686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_274686 : Nat.primeCounting' 274686 = 24008 :=
  checkedStep 274186 500 23974 34 (by decide) pi_274186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_275186 : Nat.primeCounting' 275186 = 24054 :=
  checkedStep 274686 500 24008 46 (by decide) pi_274686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_275686 : Nat.primeCounting' 275686 = 24096 :=
  checkedStep 275186 500 24054 42 (by decide) pi_275186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_276186 : Nat.primeCounting' 276186 = 24137 :=
  checkedStep 275686 500 24096 41 (by decide) pi_275686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_276686 : Nat.primeCounting' 276686 = 24179 :=
  checkedStep 276186 500 24137 42 (by decide) pi_276186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_277186 : Nat.primeCounting' 277186 = 24218 :=
  checkedStep 276686 500 24179 39 (by decide) pi_276686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_277686 : Nat.primeCounting' 277686 = 24255 :=
  checkedStep 277186 500 24218 37 (by decide) pi_277186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_278186 : Nat.primeCounting' 278186 = 24292 :=
  checkedStep 277686 500 24255 37 (by decide) pi_277686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_278686 : Nat.primeCounting' 278686 = 24333 :=
  checkedStep 278186 500 24292 41 (by decide) pi_278186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_279186 : Nat.primeCounting' 279186 = 24374 :=
  checkedStep 278686 500 24333 41 (by decide) pi_278686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_279686 : Nat.primeCounting' 279686 = 24411 :=
  checkedStep 279186 500 24374 37 (by decide) pi_279186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_280186 : Nat.primeCounting' 280186 = 24446 :=
  checkedStep 279686 500 24411 35 (by decide) pi_279686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_280686 : Nat.primeCounting' 280686 = 24488 :=
  checkedStep 280186 500 24446 42 (by decide) pi_280186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_281186 : Nat.primeCounting' 281186 = 24530 :=
  checkedStep 280686 500 24488 42 (by decide) pi_280686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_281686 : Nat.primeCounting' 281686 = 24575 :=
  checkedStep 281186 500 24530 45 (by decide) pi_281186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_282186 : Nat.primeCounting' 282186 = 24619 :=
  checkedStep 281686 500 24575 44 (by decide) pi_281686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_282686 : Nat.primeCounting' 282686 = 24656 :=
  checkedStep 282186 500 24619 37 (by decide) pi_282186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_283186 : Nat.primeCounting' 283186 = 24699 :=
  checkedStep 282686 500 24656 43 (by decide) pi_282686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_283686 : Nat.primeCounting' 283686 = 24730 :=
  checkedStep 283186 500 24699 31 (by decide) pi_283186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_284186 : Nat.primeCounting' 284186 = 24770 :=
  checkedStep 283686 500 24730 40 (by decide) pi_283686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_284686 : Nat.primeCounting' 284686 = 24813 :=
  checkedStep 284186 500 24770 43 (by decide) pi_284186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_285186 : Nat.primeCounting' 285186 = 24858 :=
  checkedStep 284686 500 24813 45 (by decide) pi_284686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_285686 : Nat.primeCounting' 285686 = 24897 :=
  checkedStep 285186 500 24858 39 (by decide) pi_285186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_286186 : Nat.primeCounting' 286186 = 24932 :=
  checkedStep 285686 500 24897 35 (by decide) pi_285686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_286686 : Nat.primeCounting' 286686 = 24969 :=
  checkedStep 286186 500 24932 37 (by decide) pi_286186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_287186 : Nat.primeCounting' 287186 = 25007 :=
  checkedStep 286686 500 24969 38 (by decide) pi_286686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_287686 : Nat.primeCounting' 287686 = 25042 :=
  checkedStep 287186 500 25007 35 (by decide) pi_287186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_288186 : Nat.primeCounting' 288186 = 25073 :=
  checkedStep 287686 500 25042 31 (by decide) pi_287686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_288686 : Nat.primeCounting' 288686 = 25114 :=
  checkedStep 288186 500 25073 41 (by decide) pi_288186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_289186 : Nat.primeCounting' 289186 = 25160 :=
  checkedStep 288686 500 25114 46 (by decide) pi_288686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_289686 : Nat.primeCounting' 289686 = 25199 :=
  checkedStep 289186 500 25160 39 (by decide) pi_289186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_290186 : Nat.primeCounting' 290186 = 25241 :=
  checkedStep 289686 500 25199 42 (by decide) pi_289686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_290686 : Nat.primeCounting' 290686 = 25285 :=
  checkedStep 290186 500 25241 44 (by decide) pi_290186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_291186 : Nat.primeCounting' 291186 = 25323 :=
  checkedStep 290686 500 25285 38 (by decide) pi_290686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_291686 : Nat.primeCounting' 291686 = 25361 :=
  checkedStep 291186 500 25323 38 (by decide) pi_291186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_292186 : Nat.primeCounting' 292186 = 25400 :=
  checkedStep 291686 500 25361 39 (by decide) pi_291686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_292686 : Nat.primeCounting' 292686 = 25438 :=
  checkedStep 292186 500 25400 38 (by decide) pi_292186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_293186 : Nat.primeCounting' 293186 = 25477 :=
  checkedStep 292686 500 25438 39 (by decide) pi_292686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_293686 : Nat.primeCounting' 293686 = 25511 :=
  checkedStep 293186 500 25477 34 (by decide) pi_293186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_294186 : Nat.primeCounting' 294186 = 25548 :=
  checkedStep 293686 500 25511 37 (by decide) pi_293686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_294686 : Nat.primeCounting' 294686 = 25588 :=
  checkedStep 294186 500 25548 40 (by decide) pi_294186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_295186 : Nat.primeCounting' 295186 = 25628 :=
  checkedStep 294686 500 25588 40 (by decide) pi_294686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_295686 : Nat.primeCounting' 295686 = 25661 :=
  checkedStep 295186 500 25628 33 (by decide) pi_295186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_296186 : Nat.primeCounting' 296186 = 25704 :=
  checkedStep 295686 500 25661 43 (by decide) pi_295686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_296686 : Nat.primeCounting' 296686 = 25744 :=
  checkedStep 296186 500 25704 40 (by decide) pi_296186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_297186 : Nat.primeCounting' 297186 = 25786 :=
  checkedStep 296686 500 25744 42 (by decide) pi_296686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_297686 : Nat.primeCounting' 297686 = 25822 :=
  checkedStep 297186 500 25786 36 (by decide) pi_297186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_298186 : Nat.primeCounting' 298186 = 25860 :=
  checkedStep 297686 500 25822 38 (by decide) pi_297686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_298686 : Nat.primeCounting' 298686 = 25897 :=
  checkedStep 298186 500 25860 37 (by decide) pi_298186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_299186 : Nat.primeCounting' 299186 = 25934 :=
  checkedStep 298686 500 25897 37 (by decide) pi_298686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_299686 : Nat.primeCounting' 299686 = 25973 :=
  checkedStep 299186 500 25934 39 (by decide) pi_299186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_300186 : Nat.primeCounting' 300186 = 26009 :=
  checkedStep 299686 500 25973 36 (by decide) pi_299686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_300686 : Nat.primeCounting' 300686 = 26053 :=
  checkedStep 300186 500 26009 44 (by decide) pi_300186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_301186 : Nat.primeCounting' 301186 = 26097 :=
  checkedStep 300686 500 26053 44 (by decide) pi_300686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_301686 : Nat.primeCounting' 301686 = 26138 :=
  checkedStep 301186 500 26097 41 (by decide) pi_301186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_302186 : Nat.primeCounting' 302186 = 26173 :=
  checkedStep 301686 500 26138 35 (by decide) pi_301686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_302686 : Nat.primeCounting' 302686 = 26209 :=
  checkedStep 302186 500 26173 36 (by decide) pi_302186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_303186 : Nat.primeCounting' 303186 = 26253 :=
  checkedStep 302686 500 26209 44 (by decide) pi_302686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_303686 : Nat.primeCounting' 303686 = 26298 :=
  checkedStep 303186 500 26253 45 (by decide) pi_303186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_304186 : Nat.primeCounting' 304186 = 26338 :=
  checkedStep 303686 500 26298 40 (by decide) pi_303686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_304686 : Nat.primeCounting' 304686 = 26379 :=
  checkedStep 304186 500 26338 41 (by decide) pi_304186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_305186 : Nat.primeCounting' 305186 = 26424 :=
  checkedStep 304686 500 26379 45 (by decide) pi_304686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_305686 : Nat.primeCounting' 305686 = 26466 :=
  checkedStep 305186 500 26424 42 (by decide) pi_305186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_306186 : Nat.primeCounting' 306186 = 26503 :=
  checkedStep 305686 500 26466 37 (by decide) pi_305686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_306686 : Nat.primeCounting' 306686 = 26543 :=
  checkedStep 306186 500 26503 40 (by decide) pi_306186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_307186 : Nat.primeCounting' 307186 = 26586 :=
  checkedStep 306686 500 26543 43 (by decide) pi_306686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_307686 : Nat.primeCounting' 307686 = 26626 :=
  checkedStep 307186 500 26586 40 (by decide) pi_307186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_308186 : Nat.primeCounting' 308186 = 26659 :=
  checkedStep 307686 500 26626 33 (by decide) pi_307686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_308686 : Nat.primeCounting' 308686 = 26698 :=
  checkedStep 308186 500 26659 39 (by decide) pi_308186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_309186 : Nat.primeCounting' 309186 = 26738 :=
  checkedStep 308686 500 26698 40 (by decide) pi_308686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_309686 : Nat.primeCounting' 309686 = 26780 :=
  checkedStep 309186 500 26738 42 (by decide) pi_309186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_310186 : Nat.primeCounting' 310186 = 26814 :=
  checkedStep 309686 500 26780 34 (by decide) pi_309686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_310686 : Nat.primeCounting' 310686 = 26851 :=
  checkedStep 310186 500 26814 37 (by decide) pi_310186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_311186 : Nat.primeCounting' 311186 = 26892 :=
  checkedStep 310686 500 26851 41 (by decide) pi_310686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_311686 : Nat.primeCounting' 311686 = 26928 :=
  checkedStep 311186 500 26892 36 (by decide) pi_311186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_312186 : Nat.primeCounting' 312186 = 26962 :=
  checkedStep 311686 500 26928 34 (by decide) pi_311686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_312686 : Nat.primeCounting' 312686 = 27009 :=
  checkedStep 312186 500 26962 47 (by decide) pi_312186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_313186 : Nat.primeCounting' 313186 = 27048 :=
  checkedStep 312686 500 27009 39 (by decide) pi_312686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_313686 : Nat.primeCounting' 313686 = 27090 :=
  checkedStep 313186 500 27048 42 (by decide) pi_313186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_314186 : Nat.primeCounting' 314186 = 27133 :=
  checkedStep 313686 500 27090 43 (by decide) pi_313686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_314686 : Nat.primeCounting' 314686 = 27173 :=
  checkedStep 314186 500 27133 40 (by decide) pi_314186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_315186 : Nat.primeCounting' 315186 = 27209 :=
  checkedStep 314686 500 27173 36 (by decide) pi_314686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_315686 : Nat.primeCounting' 315686 = 27250 :=
  checkedStep 315186 500 27209 41 (by decide) pi_315186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_316186 : Nat.primeCounting' 316186 = 27287 :=
  checkedStep 315686 500 27250 37 (by decide) pi_315686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_316686 : Nat.primeCounting' 316686 = 27329 :=
  checkedStep 316186 500 27287 42 (by decide) pi_316186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_317186 : Nat.primeCounting' 317186 = 27371 :=
  checkedStep 316686 500 27329 42 (by decide) pi_316686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_317686 : Nat.primeCounting' 317686 = 27412 :=
  checkedStep 317186 500 27371 41 (by decide) pi_317186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_318186 : Nat.primeCounting' 318186 = 27453 :=
  checkedStep 317686 500 27412 41 (by decide) pi_317686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_318686 : Nat.primeCounting' 318686 = 27497 :=
  checkedStep 318186 500 27453 44 (by decide) pi_318186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_319186 : Nat.primeCounting' 319186 = 27540 :=
  checkedStep 318686 500 27497 43 (by decide) pi_318686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_319686 : Nat.primeCounting' 319686 = 27582 :=
  checkedStep 319186 500 27540 42 (by decide) pi_319186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_320186 : Nat.primeCounting' 320186 = 27627 :=
  checkedStep 319686 500 27582 45 (by decide) pi_319686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_320686 : Nat.primeCounting' 320686 = 27665 :=
  checkedStep 320186 500 27627 38 (by decide) pi_320186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_321186 : Nat.primeCounting' 321186 = 27700 :=
  checkedStep 320686 500 27665 35 (by decide) pi_320686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_321686 : Nat.primeCounting' 321686 = 27743 :=
  checkedStep 321186 500 27700 43 (by decide) pi_321186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_322186 : Nat.primeCounting' 322186 = 27784 :=
  checkedStep 321686 500 27743 41 (by decide) pi_321686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_322686 : Nat.primeCounting' 322686 = 27825 :=
  checkedStep 322186 500 27784 41 (by decide) pi_322186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_323186 : Nat.primeCounting' 323186 = 27861 :=
  checkedStep 322686 500 27825 36 (by decide) pi_322686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_323686 : Nat.primeCounting' 323686 = 27898 :=
  checkedStep 323186 500 27861 37 (by decide) pi_323186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_324186 : Nat.primeCounting' 324186 = 27934 :=
  checkedStep 323686 500 27898 36 (by decide) pi_323686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_324686 : Nat.primeCounting' 324686 = 27977 :=
  checkedStep 324186 500 27934 43 (by decide) pi_324186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_325186 : Nat.primeCounting' 325186 = 28021 :=
  checkedStep 324686 500 27977 44 (by decide) pi_324686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_325686 : Nat.primeCounting' 325686 = 28061 :=
  checkedStep 325186 500 28021 40 (by decide) pi_325186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_326186 : Nat.primeCounting' 326186 = 28107 :=
  checkedStep 325686 500 28061 46 (by decide) pi_325686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_326686 : Nat.primeCounting' 326686 = 28141 :=
  checkedStep 326186 500 28107 34 (by decide) pi_326186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_327186 : Nat.primeCounting' 327186 = 28176 :=
  checkedStep 326686 500 28141 35 (by decide) pi_326686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_327686 : Nat.primeCounting' 327686 = 28223 :=
  checkedStep 327186 500 28176 47 (by decide) pi_327186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_328186 : Nat.primeCounting' 328186 = 28265 :=
  checkedStep 327686 500 28223 42 (by decide) pi_327686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_328686 : Nat.primeCounting' 328686 = 28301 :=
  checkedStep 328186 500 28265 36 (by decide) pi_328186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_329186 : Nat.primeCounting' 329186 = 28336 :=
  checkedStep 328686 500 28301 35 (by decide) pi_328686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_329686 : Nat.primeCounting' 329686 = 28380 :=
  checkedStep 329186 500 28336 44 (by decide) pi_329186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_330186 : Nat.primeCounting' 330186 = 28419 :=
  checkedStep 329686 500 28380 39 (by decide) pi_329686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_330686 : Nat.primeCounting' 330686 = 28459 :=
  checkedStep 330186 500 28419 40 (by decide) pi_330186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_331186 : Nat.primeCounting' 331186 = 28498 :=
  checkedStep 330686 500 28459 39 (by decide) pi_330686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_331686 : Nat.primeCounting' 331686 = 28539 :=
  checkedStep 331186 500 28498 41 (by decide) pi_331186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_332186 : Nat.primeCounting' 332186 = 28580 :=
  checkedStep 331686 500 28539 41 (by decide) pi_331686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_332686 : Nat.primeCounting' 332686 = 28615 :=
  checkedStep 332186 500 28580 35 (by decide) pi_332186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_333186 : Nat.primeCounting' 333186 = 28652 :=
  checkedStep 332686 500 28615 37 (by decide) pi_332686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_333686 : Nat.primeCounting' 333686 = 28695 :=
  checkedStep 333186 500 28652 43 (by decide) pi_333186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_334186 : Nat.primeCounting' 334186 = 28733 :=
  checkedStep 333686 500 28695 38 (by decide) pi_333686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_334686 : Nat.primeCounting' 334686 = 28771 :=
  checkedStep 334186 500 28733 38 (by decide) pi_334186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_335186 : Nat.primeCounting' 335186 = 28815 :=
  checkedStep 334686 500 28771 44 (by decide) pi_334686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_335686 : Nat.primeCounting' 335686 = 28851 :=
  checkedStep 335186 500 28815 36 (by decide) pi_335186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_336186 : Nat.primeCounting' 336186 = 28888 :=
  checkedStep 335686 500 28851 37 (by decide) pi_335686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_336686 : Nat.primeCounting' 336686 = 28930 :=
  checkedStep 336186 500 28888 42 (by decide) pi_336186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_337186 : Nat.primeCounting' 337186 = 28968 :=
  checkedStep 336686 500 28930 38 (by decide) pi_336686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_337686 : Nat.primeCounting' 337686 = 29011 :=
  checkedStep 337186 500 28968 43 (by decide) pi_337186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_338186 : Nat.primeCounting' 338186 = 29049 :=
  checkedStep 337686 500 29011 38 (by decide) pi_337686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_338686 : Nat.primeCounting' 338686 = 29093 :=
  checkedStep 338186 500 29049 44 (by decide) pi_338186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_339186 : Nat.primeCounting' 339186 = 29128 :=
  checkedStep 338686 500 29093 35 (by decide) pi_338686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_339686 : Nat.primeCounting' 339686 = 29163 :=
  checkedStep 339186 500 29128 35 (by decide) pi_339186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_340186 : Nat.primeCounting' 340186 = 29200 :=
  checkedStep 339686 500 29163 37 (by decide) pi_339686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_340686 : Nat.primeCounting' 340686 = 29237 :=
  checkedStep 340186 500 29200 37 (by decide) pi_340186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_341186 : Nat.primeCounting' 341186 = 29278 :=
  checkedStep 340686 500 29237 41 (by decide) pi_340686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_341686 : Nat.primeCounting' 341686 = 29319 :=
  checkedStep 341186 500 29278 41 (by decide) pi_341186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_342186 : Nat.primeCounting' 342186 = 29356 :=
  checkedStep 341686 500 29319 37 (by decide) pi_341686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_342686 : Nat.primeCounting' 342686 = 29399 :=
  checkedStep 342186 500 29356 43 (by decide) pi_342186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_343186 : Nat.primeCounting' 343186 = 29433 :=
  checkedStep 342686 500 29399 34 (by decide) pi_342686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_343686 : Nat.primeCounting' 343686 = 29477 :=
  checkedStep 343186 500 29433 44 (by decide) pi_343186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_344186 : Nat.primeCounting' 344186 = 29513 :=
  checkedStep 343686 500 29477 36 (by decide) pi_343686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_344686 : Nat.primeCounting' 344686 = 29554 :=
  checkedStep 344186 500 29513 41 (by decide) pi_344186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_345186 : Nat.primeCounting' 345186 = 29593 :=
  checkedStep 344686 500 29554 39 (by decide) pi_344686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_345686 : Nat.primeCounting' 345686 = 29629 :=
  checkedStep 345186 500 29593 36 (by decide) pi_345186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_346186 : Nat.primeCounting' 346186 = 29670 :=
  checkedStep 345686 500 29629 41 (by decide) pi_345686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_346686 : Nat.primeCounting' 346686 = 29717 :=
  checkedStep 346186 500 29670 47 (by decide) pi_346186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_347186 : Nat.primeCounting' 347186 = 29755 :=
  checkedStep 346686 500 29717 38 (by decide) pi_346686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_347686 : Nat.primeCounting' 347686 = 29790 :=
  checkedStep 347186 500 29755 35 (by decide) pi_347186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_348186 : Nat.primeCounting' 348186 = 29830 :=
  checkedStep 347686 500 29790 40 (by decide) pi_347686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_348686 : Nat.primeCounting' 348686 = 29873 :=
  checkedStep 348186 500 29830 43 (by decide) pi_348186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_349186 : Nat.primeCounting' 349186 = 29909 :=
  checkedStep 348686 500 29873 36 (by decide) pi_348686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_349686 : Nat.primeCounting' 349686 = 29948 :=
  checkedStep 349186 500 29909 39 (by decide) pi_349186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_350186 : Nat.primeCounting' 350186 = 29989 :=
  checkedStep 349686 500 29948 41 (by decide) pi_349686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_350686 : Nat.primeCounting' 350686 = 30023 :=
  checkedStep 350186 500 29989 34 (by decide) pi_350186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_351186 : Nat.primeCounting' 351186 = 30068 :=
  checkedStep 350686 500 30023 45 (by decide) pi_350686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_351686 : Nat.primeCounting' 351686 = 30106 :=
  checkedStep 351186 500 30068 38 (by decide) pi_351186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_352186 : Nat.primeCounting' 352186 = 30146 :=
  checkedStep 351686 500 30106 40 (by decide) pi_351686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_352686 : Nat.primeCounting' 352686 = 30190 :=
  checkedStep 352186 500 30146 44 (by decide) pi_352186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_353186 : Nat.primeCounting' 353186 = 30230 :=
  checkedStep 352686 500 30190 40 (by decide) pi_352686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_353686 : Nat.primeCounting' 353686 = 30266 :=
  checkedStep 353186 500 30230 36 (by decide) pi_353186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_354186 : Nat.primeCounting' 354186 = 30309 :=
  checkedStep 353686 500 30266 43 (by decide) pi_353686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_354686 : Nat.primeCounting' 354686 = 30350 :=
  checkedStep 354186 500 30309 41 (by decide) pi_354186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_355186 : Nat.primeCounting' 355186 = 30395 :=
  checkedStep 354686 500 30350 45 (by decide) pi_354686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_355686 : Nat.primeCounting' 355686 = 30432 :=
  checkedStep 355186 500 30395 37 (by decide) pi_355186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_356186 : Nat.primeCounting' 356186 = 30469 :=
  checkedStep 355686 500 30432 37 (by decide) pi_355686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_356686 : Nat.primeCounting' 356686 = 30500 :=
  checkedStep 356186 500 30469 31 (by decide) pi_356186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_357186 : Nat.primeCounting' 357186 = 30535 :=
  checkedStep 356686 500 30500 35 (by decide) pi_356686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_357686 : Nat.primeCounting' 357686 = 30579 :=
  checkedStep 357186 500 30535 44 (by decide) pi_357186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_358186 : Nat.primeCounting' 358186 = 30614 :=
  checkedStep 357686 500 30579 35 (by decide) pi_357686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_358686 : Nat.primeCounting' 358686 = 30655 :=
  checkedStep 358186 500 30614 41 (by decide) pi_358186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_359186 : Nat.primeCounting' 359186 = 30701 :=
  checkedStep 358686 500 30655 46 (by decide) pi_358686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_359686 : Nat.primeCounting' 359686 = 30740 :=
  checkedStep 359186 500 30701 39 (by decide) pi_359186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_360186 : Nat.primeCounting' 360186 = 30769 :=
  checkedStep 359686 500 30740 29 (by decide) pi_359686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_360686 : Nat.primeCounting' 360686 = 30802 :=
  checkedStep 360186 500 30769 33 (by decide) pi_360186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_361186 : Nat.primeCounting' 361186 = 30835 :=
  checkedStep 360686 500 30802 33 (by decide) pi_360686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_361686 : Nat.primeCounting' 361686 = 30878 :=
  checkedStep 361186 500 30835 43 (by decide) pi_361186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_362186 : Nat.primeCounting' 362186 = 30919 :=
  checkedStep 361686 500 30878 41 (by decide) pi_361686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_362686 : Nat.primeCounting' 362686 = 30956 :=
  checkedStep 362186 500 30919 37 (by decide) pi_362186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_363185 : Nat.primeCounting' 363185 = 30995 :=
  checkedStep 362686 499 30956 39 (by decide) pi_362686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_363186 : Nat.primeCounting' 363186 = 30995 :=
  checkedStep 363185 1 30995 0 (by decide) pi_363185 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_363686 : Nat.primeCounting' 363686 = 31038 :=
  checkedStep 363186 500 30995 43 (by decide) pi_363186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_364186 : Nat.primeCounting' 364186 = 31075 :=
  checkedStep 363686 500 31038 37 (by decide) pi_363686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_364686 : Nat.primeCounting' 364686 = 31116 :=
  checkedStep 364186 500 31075 41 (by decide) pi_364186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_365186 : Nat.primeCounting' 365186 = 31156 :=
  checkedStep 364686 500 31116 40 (by decide) pi_364686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_365686 : Nat.primeCounting' 365686 = 31199 :=
  checkedStep 365186 500 31156 43 (by decide) pi_365186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_366186 : Nat.primeCounting' 366186 = 31235 :=
  checkedStep 365686 500 31199 36 (by decide) pi_365686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_366686 : Nat.primeCounting' 366686 = 31275 :=
  checkedStep 366186 500 31235 40 (by decide) pi_366186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_367186 : Nat.primeCounting' 367186 = 31318 :=
  checkedStep 366686 500 31275 43 (by decide) pi_366686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_367686 : Nat.primeCounting' 367686 = 31358 :=
  checkedStep 367186 500 31318 40 (by decide) pi_367186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_368186 : Nat.primeCounting' 368186 = 31398 :=
  checkedStep 367686 500 31358 40 (by decide) pi_367686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_368686 : Nat.primeCounting' 368686 = 31434 :=
  checkedStep 368186 500 31398 36 (by decide) pi_368186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_369186 : Nat.primeCounting' 369186 = 31469 :=
  checkedStep 368686 500 31434 35 (by decide) pi_368686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_369686 : Nat.primeCounting' 369686 = 31498 :=
  checkedStep 369186 500 31469 29 (by decide) pi_369186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_370186 : Nat.primeCounting' 370186 = 31537 :=
  checkedStep 369686 500 31498 39 (by decide) pi_369686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_370686 : Nat.primeCounting' 370686 = 31576 :=
  checkedStep 370186 500 31537 39 (by decide) pi_370186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_371186 : Nat.primeCounting' 371186 = 31606 :=
  checkedStep 370686 500 31576 30 (by decide) pi_370686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_371686 : Nat.primeCounting' 371686 = 31646 :=
  checkedStep 371186 500 31606 40 (by decide) pi_371186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_372186 : Nat.primeCounting' 372186 = 31683 :=
  checkedStep 371686 500 31646 37 (by decide) pi_371686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_372686 : Nat.primeCounting' 372686 = 31720 :=
  checkedStep 372186 500 31683 37 (by decide) pi_372186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_373186 : Nat.primeCounting' 373186 = 31762 :=
  checkedStep 372686 500 31720 42 (by decide) pi_372686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_373686 : Nat.primeCounting' 373686 = 31801 :=
  checkedStep 373186 500 31762 39 (by decide) pi_373186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_374186 : Nat.primeCounting' 374186 = 31840 :=
  checkedStep 373686 500 31801 39 (by decide) pi_373686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_374686 : Nat.primeCounting' 374686 = 31874 :=
  checkedStep 374186 500 31840 34 (by decide) pi_374186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_375186 : Nat.primeCounting' 375186 = 31923 :=
  checkedStep 374686 500 31874 49 (by decide) pi_374686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_375686 : Nat.primeCounting' 375686 = 31967 :=
  checkedStep 375186 500 31923 44 (by decide) pi_375186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_376186 : Nat.primeCounting' 376186 = 32005 :=
  checkedStep 375686 500 31967 38 (by decide) pi_375686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_376686 : Nat.primeCounting' 376686 = 32040 :=
  checkedStep 376186 500 32005 35 (by decide) pi_376186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_377186 : Nat.primeCounting' 377186 = 32082 :=
  checkedStep 376686 500 32040 42 (by decide) pi_376686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_377686 : Nat.primeCounting' 377686 = 32119 :=
  checkedStep 377186 500 32082 37 (by decide) pi_377186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_378186 : Nat.primeCounting' 378186 = 32155 :=
  checkedStep 377686 500 32119 36 (by decide) pi_377686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_378686 : Nat.primeCounting' 378686 = 32193 :=
  checkedStep 378186 500 32155 38 (by decide) pi_378186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_379186 : Nat.primeCounting' 379186 = 32233 :=
  checkedStep 378686 500 32193 40 (by decide) pi_378686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_379686 : Nat.primeCounting' 379686 = 32273 :=
  checkedStep 379186 500 32233 40 (by decide) pi_379186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_380186 : Nat.primeCounting' 380186 = 32310 :=
  checkedStep 379686 500 32273 37 (by decide) pi_379686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_380686 : Nat.primeCounting' 380686 = 32349 :=
  checkedStep 380186 500 32310 39 (by decide) pi_380186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_381186 : Nat.primeCounting' 381186 = 32385 :=
  checkedStep 380686 500 32349 36 (by decide) pi_380686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_381686 : Nat.primeCounting' 381686 = 32426 :=
  checkedStep 381186 500 32385 41 (by decide) pi_381186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_382186 : Nat.primeCounting' 382186 = 32460 :=
  checkedStep 381686 500 32426 34 (by decide) pi_381686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_382686 : Nat.primeCounting' 382686 = 32496 :=
  checkedStep 382186 500 32460 36 (by decide) pi_382186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_383186 : Nat.primeCounting' 383186 = 32540 :=
  checkedStep 382686 500 32496 44 (by decide) pi_382686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_383686 : Nat.primeCounting' 383686 = 32577 :=
  checkedStep 383186 500 32540 37 (by decide) pi_383186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_384186 : Nat.primeCounting' 384186 = 32618 :=
  checkedStep 383686 500 32577 41 (by decide) pi_383686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_384686 : Nat.primeCounting' 384686 = 32658 :=
  checkedStep 384186 500 32618 40 (by decide) pi_384186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_385186 : Nat.primeCounting' 385186 = 32698 :=
  checkedStep 384686 500 32658 40 (by decide) pi_384686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_385686 : Nat.primeCounting' 385686 = 32739 :=
  checkedStep 385186 500 32698 41 (by decide) pi_385186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_386186 : Nat.primeCounting' 386186 = 32778 :=
  checkedStep 385686 500 32739 39 (by decide) pi_385686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_386686 : Nat.primeCounting' 386686 = 32819 :=
  checkedStep 386186 500 32778 41 (by decide) pi_386186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_387186 : Nat.primeCounting' 387186 = 32853 :=
  checkedStep 386686 500 32819 34 (by decide) pi_386686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_387686 : Nat.primeCounting' 387686 = 32888 :=
  checkedStep 387186 500 32853 35 (by decide) pi_387186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_388186 : Nat.primeCounting' 388186 = 32924 :=
  checkedStep 387686 500 32888 36 (by decide) pi_387686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_388686 : Nat.primeCounting' 388686 = 32957 :=
  checkedStep 388186 500 32924 33 (by decide) pi_388186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_389186 : Nat.primeCounting' 389186 = 33001 :=
  checkedStep 388686 500 32957 44 (by decide) pi_388686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_389686 : Nat.primeCounting' 389686 = 33038 :=
  checkedStep 389186 500 33001 37 (by decide) pi_389186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_390186 : Nat.primeCounting' 390186 = 33081 :=
  checkedStep 389686 500 33038 43 (by decide) pi_389686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_390686 : Nat.primeCounting' 390686 = 33122 :=
  checkedStep 390186 500 33081 41 (by decide) pi_390186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_391186 : Nat.primeCounting' 391186 = 33164 :=
  checkedStep 390686 500 33122 42 (by decide) pi_390686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_391686 : Nat.primeCounting' 391686 = 33200 :=
  checkedStep 391186 500 33164 36 (by decide) pi_391186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_392186 : Nat.primeCounting' 392186 = 33243 :=
  checkedStep 391686 500 33200 43 (by decide) pi_391686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_392686 : Nat.primeCounting' 392686 = 33286 :=
  checkedStep 392186 500 33243 43 (by decide) pi_392186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_393186 : Nat.primeCounting' 393186 = 33331 :=
  checkedStep 392686 500 33286 45 (by decide) pi_392686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_393686 : Nat.primeCounting' 393686 = 33375 :=
  checkedStep 393186 500 33331 44 (by decide) pi_393186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_394186 : Nat.primeCounting' 394186 = 33412 :=
  checkedStep 393686 500 33375 37 (by decide) pi_393686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_394686 : Nat.primeCounting' 394686 = 33448 :=
  checkedStep 394186 500 33412 36 (by decide) pi_394186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_395186 : Nat.primeCounting' 395186 = 33491 :=
  checkedStep 394686 500 33448 43 (by decide) pi_394686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_395686 : Nat.primeCounting' 395686 = 33528 :=
  checkedStep 395186 500 33491 37 (by decide) pi_395186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_396186 : Nat.primeCounting' 396186 = 33561 :=
  checkedStep 395686 500 33528 33 (by decide) pi_395686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_396686 : Nat.primeCounting' 396686 = 33603 :=
  checkedStep 396186 500 33561 42 (by decide) pi_396186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_397186 : Nat.primeCounting' 397186 = 33636 :=
  checkedStep 396686 500 33603 33 (by decide) pi_396686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_397686 : Nat.primeCounting' 397686 = 33673 :=
  checkedStep 397186 500 33636 37 (by decide) pi_397186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_398186 : Nat.primeCounting' 398186 = 33714 :=
  checkedStep 397686 500 33673 41 (by decide) pi_397686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_398686 : Nat.primeCounting' 398686 = 33758 :=
  checkedStep 398186 500 33714 44 (by decide) pi_398186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_399186 : Nat.primeCounting' 399186 = 33796 :=
  checkedStep 398686 500 33758 38 (by decide) pi_398686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_399686 : Nat.primeCounting' 399686 = 33835 :=
  checkedStep 399186 500 33796 39 (by decide) pi_399186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_400186 : Nat.primeCounting' 400186 = 33872 :=
  checkedStep 399686 500 33835 37 (by decide) pi_399686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_400686 : Nat.primeCounting' 400686 = 33910 :=
  checkedStep 400186 500 33872 38 (by decide) pi_400186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_401186 : Nat.primeCounting' 401186 = 33944 :=
  checkedStep 400686 500 33910 34 (by decide) pi_400686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_401686 : Nat.primeCounting' 401686 = 33978 :=
  checkedStep 401186 500 33944 34 (by decide) pi_401186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_402186 : Nat.primeCounting' 402186 = 34015 :=
  checkedStep 401686 500 33978 37 (by decide) pi_401686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_402686 : Nat.primeCounting' 402686 = 34053 :=
  checkedStep 402186 500 34015 38 (by decide) pi_402186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_403186 : Nat.primeCounting' 403186 = 34093 :=
  checkedStep 402686 500 34053 40 (by decide) pi_402686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_403686 : Nat.primeCounting' 403686 = 34128 :=
  checkedStep 403186 500 34093 35 (by decide) pi_403186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_404186 : Nat.primeCounting' 404186 = 34166 :=
  checkedStep 403686 500 34128 38 (by decide) pi_403686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_404686 : Nat.primeCounting' 404686 = 34203 :=
  checkedStep 404186 500 34166 37 (by decide) pi_404186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_405186 : Nat.primeCounting' 405186 = 34235 :=
  checkedStep 404686 500 34203 32 (by decide) pi_404686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_405686 : Nat.primeCounting' 405686 = 34277 :=
  checkedStep 405186 500 34235 42 (by decide) pi_405186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_406186 : Nat.primeCounting' 406186 = 34317 :=
  checkedStep 405686 500 34277 40 (by decide) pi_405686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_406686 : Nat.primeCounting' 406686 = 34354 :=
  checkedStep 406186 500 34317 37 (by decide) pi_406186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_407186 : Nat.primeCounting' 407186 = 34382 :=
  checkedStep 406686 500 34354 28 (by decide) pi_406686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_407686 : Nat.primeCounting' 407686 = 34425 :=
  checkedStep 407186 500 34382 43 (by decide) pi_407186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_408186 : Nat.primeCounting' 408186 = 34465 :=
  checkedStep 407686 500 34425 40 (by decide) pi_407686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_408686 : Nat.primeCounting' 408686 = 34506 :=
  checkedStep 408186 500 34465 41 (by decide) pi_408186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_409186 : Nat.primeCounting' 409186 = 34545 :=
  checkedStep 408686 500 34506 39 (by decide) pi_408686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_409686 : Nat.primeCounting' 409686 = 34582 :=
  checkedStep 409186 500 34545 37 (by decide) pi_409186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_410186 : Nat.primeCounting' 410186 = 34626 :=
  checkedStep 409686 500 34582 44 (by decide) pi_409686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_410686 : Nat.primeCounting' 410686 = 34666 :=
  checkedStep 410186 500 34626 40 (by decide) pi_410186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_411186 : Nat.primeCounting' 411186 = 34704 :=
  checkedStep 410686 500 34666 38 (by decide) pi_410686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_411686 : Nat.primeCounting' 411686 = 34744 :=
  checkedStep 411186 500 34704 40 (by decide) pi_411186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_412186 : Nat.primeCounting' 412186 = 34787 :=
  checkedStep 411686 500 34744 43 (by decide) pi_411686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_412686 : Nat.primeCounting' 412686 = 34826 :=
  checkedStep 412186 500 34787 39 (by decide) pi_412186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_413186 : Nat.primeCounting' 413186 = 34860 :=
  checkedStep 412686 500 34826 34 (by decide) pi_412686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_413686 : Nat.primeCounting' 413686 = 34890 :=
  checkedStep 413186 500 34860 30 (by decide) pi_413186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_414186 : Nat.primeCounting' 414186 = 34927 :=
  checkedStep 413686 500 34890 37 (by decide) pi_413686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_414686 : Nat.primeCounting' 414686 = 34971 :=
  checkedStep 414186 500 34927 44 (by decide) pi_414186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_415186 : Nat.primeCounting' 415186 = 35017 :=
  checkedStep 414686 500 34971 46 (by decide) pi_414686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_415686 : Nat.primeCounting' 415686 = 35054 :=
  checkedStep 415186 500 35017 37 (by decide) pi_415186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_416186 : Nat.primeCounting' 416186 = 35092 :=
  checkedStep 415686 500 35054 38 (by decide) pi_415686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_416686 : Nat.primeCounting' 416686 = 35132 :=
  checkedStep 416186 500 35092 40 (by decide) pi_416186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_417186 : Nat.primeCounting' 417186 = 35163 :=
  checkedStep 416686 500 35132 31 (by decide) pi_416686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_417686 : Nat.primeCounting' 417686 = 35203 :=
  checkedStep 417186 500 35163 40 (by decide) pi_417186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_418186 : Nat.primeCounting' 418186 = 35246 :=
  checkedStep 417686 500 35203 43 (by decide) pi_417686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_418686 : Nat.primeCounting' 418686 = 35283 :=
  checkedStep 418186 500 35246 37 (by decide) pi_418186 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_419186 : Nat.primeCounting' 419186 = 35326 :=
  checkedStep 418686 500 35283 43 (by decide) pi_418686 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_419501 : Nat.primeCounting' 419501 = 35352 :=
  checkedStep 419186 315 35326 26 (by decide) pi_419186 (by decide)

private theorem witness_1 : claim 1 :=
  checkedWitness 1 1 0 0 (by decide)
    pi_2 pi_2 (by decide)

private theorem witness_2 : claim 2 :=
  checkedWitness 2 3 1 2 (by decide)
    pi_3 pi_4 (by decide)

private theorem witness_3 : claim 3 :=
  checkedWitness 3 1 2 0 (by decide)
    pi_4 pi_2 (by decide)

private theorem witness_4 : claim 4 :=
  checkedWitness 4 4 2 2 (by decide)
    pi_5 pi_5 (by decide)

private theorem witness_5 : claim 5 :=
  checkedWitness 5 12 3 5 (by decide)
    pi_6 pi_13 (by decide)

private theorem witness_6 : claim 6 :=
  checkedWitness 6 11 3 5 (by decide)
    pi_7 pi_12 (by decide)

private theorem witness_7 : claim 7 :=
  checkedWitness 7 1 4 0 (by decide)
    pi_8 pi_2 (by decide)

private theorem witness_8 : claim 8 :=
  checkedWitness 8 8 4 4 (by decide)
    pi_9 pi_9 (by decide)

private theorem witness_9 : claim 9 :=
  checkedWitness 9 7 4 4 (by decide)
    pi_10 pi_8 (by decide)

private theorem witness_10 : claim 10 :=
  checkedWitness 10 16 4 6 (by decide)
    pi_11 pi_17 (by decide)

private theorem witness_11 : claim 11 :=
  checkedWitness 11 2 5 1 (by decide)
    pi_12 pi_3 (by decide)

private theorem witness_12 : claim 12 :=
  checkedWitness 12 5 5 3 (by decide)
    pi_13 pi_6 (by decide)

private theorem witness_13 : claim 13 :=
  checkedWitness 13 26 6 9 (by decide)
    pi_14 pi_27 (by decide)

private theorem witness_14 : claim 14 :=
  checkedWitness 14 25 6 9 (by decide)
    pi_15 pi_26 (by decide)

private theorem witness_15 : claim 15 :=
  checkedWitness 15 24 6 9 (by decide)
    pi_16 pi_25 (by decide)

private theorem witness_16 : claim 16 :=
  checkedWitness 16 4 6 2 (by decide)
    pi_17 pi_5 (by decide)

private theorem witness_17 : claim 17 :=
  checkedWitness 17 228 7 49 (by decide)
    pi_18 pi_229 (by decide)

private theorem witness_18 : claim 18 :=
  checkedWitness 18 227 7 49 (by decide)
    pi_19 pi_228 (by decide)

private theorem witness_19 : claim 19 :=
  checkedWitness 19 46 8 14 (by decide)
    pi_20 pi_47 (by decide)

private theorem witness_20 : claim 20 :=
  checkedWitness 20 45 8 14 (by decide)
    pi_21 pi_46 (by decide)

private theorem witness_21 : claim 21 :=
  checkedWitness 21 44 8 14 (by decide)
    pi_22 pi_45 (by decide)

private theorem witness_22 : claim 22 :=
  checkedWitness 22 43 8 14 (by decide)
    pi_23 pi_44 (by decide)

private theorem witness_23 : claim 23 :=
  checkedWitness 23 16 9 6 (by decide)
    pi_24 pi_17 (by decide)

private theorem witness_24 : claim 24 :=
  checkedWitness 24 6 9 3 (by decide)
    pi_25 pi_7 (by decide)

private theorem witness_25 : claim 25 :=
  checkedWitness 25 5 9 3 (by decide)
    pi_26 pi_6 (by decide)

private theorem witness_26 : claim 26 :=
  checkedWitness 26 1 9 0 (by decide)
    pi_27 pi_2 (by decide)

private theorem witness_27 : claim 27 :=
  checkedWitness 27 27 9 9 (by decide)
    pi_28 pi_28 (by decide)

private theorem witness_28 : claim 28 :=
  checkedWitness 28 26 9 9 (by decide)
    pi_29 pi_27 (by decide)

private theorem witness_29 : claim 29 :=
  checkedWitness 29 45 10 14 (by decide)
    pi_30 pi_46 (by decide)

private theorem witness_30 : claim 30 :=
  checkedWitness 30 44 10 14 (by decide)
    pi_31 pi_45 (by decide)

private theorem witness_31 : claim 31 :=
  checkedWitness 31 12526 11 1495 (by decide)
    pi_32 pi_12527 (by decide)

private theorem witness_32 : claim 32 :=
  checkedWitness 32 12525 11 1495 (by decide)
    pi_33 pi_12526 (by decide)

private theorem witness_33 : claim 33 :=
  checkedWitness 33 12524 11 1495 (by decide)
    pi_34 pi_12525 (by decide)

private theorem witness_34 : claim 34 :=
  checkedWitness 34 12523 11 1495 (by decide)
    pi_35 pi_12524 (by decide)

private theorem witness_35 : claim 35 :=
  checkedWitness 35 2970 11 428 (by decide)
    pi_36 pi_2971 (by decide)

private theorem witness_36 : claim 36 :=
  checkedWitness 36 502 11 95 (by decide)
    pi_37 pi_503 (by decide)

private theorem witness_37 : claim 37 :=
  checkedWitness 37 351 12 70 (by decide)
    pi_38 pi_352 (by decide)

private theorem witness_38 : claim 38 :=
  checkedWitness 38 350 12 70 (by decide)
    pi_39 pi_351 (by decide)

private theorem witness_39 : claim 39 :=
  checkedWitness 39 46 12 14 (by decide)
    pi_40 pi_47 (by decide)

private theorem witness_40 : claim 40 :=
  checkedWitness 40 45 12 14 (by decide)
    pi_41 pi_46 (by decide)

private theorem witness_41 : claim 41 :=
  checkedWitness 41 236 13 51 (by decide)
    pi_42 pi_237 (by decide)

private theorem witness_42 : claim 42 :=
  checkedWitness 42 235 13 51 (by decide)
    pi_43 pi_236 (by decide)

private theorem witness_43 : claim 43 :=
  checkedWitness 43 10 14 4 (by decide)
    pi_44 pi_11 (by decide)

private theorem witness_44 : claim 44 :=
  checkedWitness 44 9 14 4 (by decide)
    pi_45 pi_10 (by decide)

private theorem witness_45 : claim 45 :=
  checkedWitness 45 8 14 4 (by decide)
    pi_46 pi_9 (by decide)

private theorem witness_46 : claim 46 :=
  checkedWitness 46 4 14 2 (by decide)
    pi_47 pi_5 (by decide)

private theorem witness_47 : claim 47 :=
  checkedWitness 47 1078 15 180 (by decide)
    pi_48 pi_1079 (by decide)

private theorem witness_48 : claim 48 :=
  checkedWitness 48 1077 15 180 (by decide)
    pi_49 pi_1078 (by decide)

private theorem witness_49 : claim 49 :=
  checkedWitness 49 576 15 105 (by decide)
    pi_50 pi_577 (by decide)

private theorem witness_50 : claim 50 :=
  checkedWitness 50 575 15 105 (by decide)
    pi_51 pi_576 (by decide)

private theorem witness_51 : claim 51 :=
  checkedWitness 51 574 15 105 (by decide)
    pi_52 pi_575 (by decide)

private theorem witness_52 : claim 52 :=
  checkedWitness 52 198 15 45 (by decide)
    pi_53 pi_199 (by decide)

private theorem witness_53 : claim 53 :=
  checkedWitness 53 63 16 18 (by decide)
    pi_54 pi_64 (by decide)

private theorem witness_54 : claim 54 :=
  checkedWitness 54 62 16 18 (by decide)
    pi_55 pi_63 (by decide)

private theorem witness_55 : claim 55 :=
  checkedWitness 55 61 16 18 (by decide)
    pi_56 pi_62 (by decide)

private theorem witness_56 : claim 56 :=
  checkedWitness 56 176 16 40 (by decide)
    pi_57 pi_177 (by decide)

private theorem witness_57 : claim 57 :=
  checkedWitness 57 16 16 6 (by decide)
    pi_58 pi_17 (by decide)

private theorem witness_58 : claim 58 :=
  checkedWitness 58 10 16 4 (by decide)
    pi_59 pi_11 (by decide)

private theorem witness_59 : claim 59 :=
  checkedWitness 59 362 17 72 (by decide)
    pi_60 pi_363 (by decide)

private theorem witness_60 : claim 60 :=
  checkedWitness 60 70 17 19 (by decide)
    pi_61 pi_71 (by decide)

private theorem witness_61 : claim 61 :=
  checkedWitness 61 7 18 4 (by decide)
    pi_62 pi_8 (by decide)

private theorem witness_62 : claim 62 :=
  checkedWitness 62 54 18 16 (by decide)
    pi_63 pi_55 (by decide)

private theorem witness_63 : claim 63 :=
  checkedWitness 63 2 18 1 (by decide)
    pi_64 pi_3 (by decide)

private theorem witness_64 : claim 64 :=
  checkedWitness 64 197 18 45 (by decide)
    pi_65 pi_198 (by decide)

private theorem witness_65 : claim 65 :=
  checkedWitness 65 325 18 66 (by decide)
    pi_66 pi_326 (by decide)

private theorem witness_66 : claim 66 :=
  checkedWitness 66 226 18 48 (by decide)
    pi_67 pi_227 (by decide)

private theorem witness_67 : claim 67 :=
  checkedWitness 67 250 19 53 (by decide)
    pi_68 pi_251 (by decide)

private theorem witness_68 : claim 68 :=
  checkedWitness 68 6 19 3 (by decide)
    pi_69 pi_7 (by decide)

private theorem witness_69 : claim 69 :=
  checkedWitness 69 4 19 2 (by decide)
    pi_70 pi_5 (by decide)

private theorem witness_70 : claim 70 :=
  checkedWitness 70 3 19 2 (by decide)
    pi_71 pi_4 (by decide)

private theorem witness_71 : claim 71 :=
  checkedWitness 71 29 20 10 (by decide)
    pi_72 pi_30 (by decide)

private theorem witness_72 : claim 72 :=
  checkedWitness 72 178 20 40 (by decide)
    pi_73 pi_179 (by decide)

private theorem witness_73 : claim 73 :=
  checkedWitness 73 74 21 21 (by decide)
    pi_74 pi_75 (by decide)

private theorem witness_74 : claim 74 :=
  checkedWitness 74 73 21 21 (by decide)
    pi_75 pi_74 (by decide)

private theorem witness_75 : claim 75 :=
  checkedWitness 75 250 21 53 (by decide)
    pi_76 pi_251 (by decide)

private theorem witness_76 : claim 76 :=
  checkedWitness 76 198 21 45 (by decide)
    pi_77 pi_199 (by decide)

private theorem witness_77 : claim 77 :=
  checkedWitness 77 40 21 12 (by decide)
    pi_78 pi_41 (by decide)

private theorem witness_78 : claim 78 :=
  checkedWitness 78 39 21 12 (by decide)
    pi_79 pi_40 (by decide)

private theorem witness_79 : claim 79 :=
  checkedWitness 79 526 22 99 (by decide)
    pi_80 pi_527 (by decide)

private theorem witness_80 : claim 80 :=
  checkedWitness 80 525 22 99 (by decide)
    pi_81 pi_526 (by decide)

private theorem witness_81 : claim 81 :=
  checkedWitness 81 524 22 99 (by decide)
    pi_82 pi_525 (by decide)

private theorem witness_82 : claim 82 :=
  checkedWitness 82 523 22 99 (by decide)
    pi_83 pi_524 (by decide)

private theorem witness_83 : claim 83 :=
  checkedWitness 83 3042 23 436 (by decide)
    pi_84 pi_3043 (by decide)

private theorem witness_84 : claim 84 :=
  checkedWitness 84 3041 23 436 (by decide)
    pi_85 pi_3042 (by decide)

private theorem witness_85 : claim 85 :=
  checkedWitness 85 5944 23 780 (by decide)
    pi_86 pi_5945 (by decide)

private theorem witness_86 : claim 86 :=
  checkedWitness 86 5943 23 780 (by decide)
    pi_87 pi_5944 (by decide)

private theorem witness_87 : claim 87 :=
  checkedWitness 87 5942 23 780 (by decide)
    pi_88 pi_5943 (by decide)

private theorem witness_88 : claim 88 :=
  checkedWitness 88 5941 23 780 (by decide)
    pi_89 pi_5942 (by decide)

private theorem witness_89 : claim 89 :=
  checkedWitness 89 13 24 6 (by decide)
    pi_90 pi_14 (by decide)

private theorem witness_90 : claim 90 :=
  checkedWitness 90 321 24 66 (by decide)
    pi_91 pi_322 (by decide)

private theorem witness_91 : claim 91 :=
  checkedWitness 91 198 24 45 (by decide)
    pi_92 pi_199 (by decide)

private theorem witness_92 : claim 92 :=
  checkedWitness 92 197 24 45 (by decide)
    pi_93 pi_198 (by decide)

private theorem witness_93 : claim 93 :=
  checkedWitness 93 318 24 66 (by decide)
    pi_94 pi_319 (by decide)

private theorem witness_94 : claim 94 :=
  checkedWitness 94 178 24 40 (by decide)
    pi_95 pi_179 (by decide)

private theorem witness_95 : claim 95 :=
  checkedWitness 95 1 24 0 (by decide)
    pi_96 pi_2 (by decide)

private theorem witness_96 : claim 96 :=
  checkedWitness 96 96 24 24 (by decide)
    pi_97 pi_97 (by decide)

private theorem witness_97 : claim 97 :=
  checkedWitness 97 32920 25 3528 (by decide)
    pi_98 pi_32921 (by decide)

private theorem witness_98 : claim 98 :=
  checkedWitness 98 25152 25 2775 (by decide)
    pi_99 pi_25153 (by decide)

private theorem witness_99 : claim 99 :=
  checkedWitness 99 12226 25 1460 (by decide)
    pi_100 pi_12227 (by decide)

private theorem witness_100 : claim 100 :=
  checkedWitness 100 12225 25 1460 (by decide)
    pi_101 pi_12226 (by decide)

private theorem witness_101 : claim 101 :=
  checkedWitness 101 164 26 38 (by decide)
    pi_102 pi_165 (by decide)

private theorem witness_102 : claim 102 :=
  checkedWitness 102 163 26 38 (by decide)
    pi_103 pi_164 (by decide)

private theorem witness_103 : claim 103 :=
  checkedWitness 103 1434 27 227 (by decide)
    pi_104 pi_1435 (by decide)

private theorem witness_104 : claim 104 :=
  checkedWitness 104 1433 27 227 (by decide)
    pi_105 pi_1434 (by decide)

private theorem witness_105 : claim 105 :=
  checkedWitness 105 41196 27 4311 (by decide)
    pi_106 pi_41197 (by decide)

private theorem witness_106 : claim 106 :=
  checkedWitness 106 41195 27 4311 (by decide)
    pi_107 pi_41196 (by decide)

private theorem witness_107 : claim 107 :=
  checkedWitness 107 153 28 36 (by decide)
    pi_108 pi_154 (by decide)

private theorem witness_108 : claim 108 :=
  checkedWitness 108 152 28 36 (by decide)
    pi_109 pi_153 (by decide)

private theorem witness_109 : claim 109 :=
  checkedWitness 109 996 29 167 (by decide)
    pi_110 pi_997 (by decide)

private theorem witness_110 : claim 110 :=
  checkedWitness 110 995 29 167 (by decide)
    pi_111 pi_996 (by decide)

private theorem witness_111 : claim 111 :=
  checkedWitness 111 994 29 167 (by decide)
    pi_112 pi_995 (by decide)

private theorem witness_112 : claim 112 :=
  checkedWitness 112 993 29 167 (by decide)
    pi_113 pi_994 (by decide)

private theorem witness_113 : claim 113 :=
  checkedWitness 113 144 30 34 (by decide)
    pi_114 pi_145 (by decide)

private theorem witness_114 : claim 114 :=
  checkedWitness 114 143 30 34 (by decide)
    pi_115 pi_144 (by decide)

private theorem witness_115 : claim 115 :=
  checkedWitness 115 142 30 34 (by decide)
    pi_116 pi_143 (by decide)

private theorem witness_116 : claim 116 :=
  checkedWitness 116 141 30 34 (by decide)
    pi_117 pi_142 (by decide)

private theorem witness_117 : claim 117 :=
  checkedWitness 117 140 30 34 (by decide)
    pi_118 pi_141 (by decide)

private theorem witness_118 : claim 118 :=
  checkedWitness 118 139 30 34 (by decide)
    pi_119 pi_140 (by decide)

private theorem witness_119 : claim 119 :=
  checkedWitness 119 319 30 66 (by decide)
    pi_120 pi_320 (by decide)

private theorem witness_120 : claim 120 :=
  checkedWitness 120 318 30 66 (by decide)
    pi_121 pi_319 (by decide)

private theorem witness_121 : claim 121 :=
  checkedWitness 121 317 30 66 (by decide)
    pi_122 pi_318 (by decide)

private theorem witness_122 : claim 122 :=
  checkedWitness 122 3851 30 534 (by decide)
    pi_123 pi_3852 (by decide)

private theorem witness_123 : claim 123 :=
  checkedWitness 123 6129 30 798 (by decide)
    pi_124 pi_6130 (by decide)

private theorem witness_124 : claim 124 :=
  checkedWitness 124 6128 30 798 (by decide)
    pi_125 pi_6129 (by decide)

private theorem witness_125 : claim 125 :=
  checkedWitness 125 6127 30 798 (by decide)
    pi_126 pi_6128 (by decide)

private theorem witness_126 : claim 126 :=
  checkedWitness 126 6126 30 798 (by decide)
    pi_127 pi_6127 (by decide)

private theorem witness_127 : claim 127 :=
  checkedWitness 127 250 31 53 (by decide)
    pi_128 pi_251 (by decide)

private theorem witness_128 : claim 128 :=
  checkedWitness 128 249 31 53 (by decide)
    pi_129 pi_250 (by decide)

private theorem witness_129 : claim 129 :=
  checkedWitness 129 248 31 53 (by decide)
    pi_130 pi_249 (by decide)

private theorem witness_130 : claim 130 :=
  checkedWitness 130 247 31 53 (by decide)
    pi_131 pi_248 (by decide)

private theorem witness_131 : claim 131 :=
  checkedWitness 131 689 32 124 (by decide)
    pi_132 pi_690 (by decide)

private theorem witness_132 : claim 132 :=
  checkedWitness 132 508 32 96 (by decide)
    pi_133 pi_509 (by decide)

private theorem witness_133 : claim 133 :=
  checkedWitness 133 507 32 96 (by decide)
    pi_134 pi_508 (by decide)

private theorem witness_134 : claim 134 :=
  checkedWitness 134 156 32 36 (by decide)
    pi_135 pi_157 (by decide)

private theorem witness_135 : claim 135 :=
  checkedWitness 135 155 32 36 (by decide)
    pi_136 pi_156 (by decide)

private theorem witness_136 : claim 136 :=
  checkedWitness 136 154 32 36 (by decide)
    pi_137 pi_155 (by decide)

private theorem witness_137 : claim 137 :=
  checkedWitness 137 608 33 111 (by decide)
    pi_138 pi_609 (by decide)

private theorem witness_138 : claim 138 :=
  checkedWitness 138 607 33 111 (by decide)
    pi_139 pi_608 (by decide)

private theorem witness_139 : claim 139 :=
  checkedWitness 139 118 34 30 (by decide)
    pi_140 pi_119 (by decide)

private theorem witness_140 : claim 140 :=
  checkedWitness 140 117 34 30 (by decide)
    pi_141 pi_118 (by decide)

private theorem witness_141 : claim 141 :=
  checkedWitness 141 4 34 2 (by decide)
    pi_142 pi_5 (by decide)

private theorem witness_142 : claim 142 :=
  checkedWitness 142 3 34 2 (by decide)
    pi_143 pi_4 (by decide)

private theorem witness_143 : claim 143 :=
  checkedWitness 143 114 34 30 (by decide)
    pi_144 pi_115 (by decide)

private theorem witness_144 : claim 144 :=
  checkedWitness 144 113 34 30 (by decide)
    pi_145 pi_114 (by decide)

private theorem witness_145 : claim 145 :=
  checkedWitness 145 144 34 34 (by decide)
    pi_146 pi_145 (by decide)

private theorem witness_146 : claim 146 :=
  checkedWitness 146 143 34 34 (by decide)
    pi_147 pi_144 (by decide)

private theorem witness_147 : claim 147 :=
  checkedWitness 147 142 34 34 (by decide)
    pi_148 pi_143 (by decide)

private theorem witness_148 : claim 148 :=
  checkedWitness 148 141 34 34 (by decide)
    pi_149 pi_142 (by decide)

private theorem witness_149 : claim 149 :=
  checkedWitness 149 584 35 106 (by decide)
    pi_150 pi_585 (by decide)

private theorem witness_150 : claim 150 :=
  checkedWitness 150 583 35 106 (by decide)
    pi_151 pi_584 (by decide)

private theorem witness_151 : claim 151 :=
  checkedWitness 151 19 36 8 (by decide)
    pi_152 pi_20 (by decide)

private theorem witness_152 : claim 152 :=
  checkedWitness 152 108 36 28 (by decide)
    pi_153 pi_109 (by decide)

private theorem witness_153 : claim 153 :=
  checkedWitness 153 107 36 28 (by decide)
    pi_154 pi_108 (by decide)

private theorem witness_154 : claim 154 :=
  checkedWitness 154 10 36 4 (by decide)
    pi_155 pi_11 (by decide)

private theorem witness_155 : claim 155 :=
  checkedWitness 155 9 36 4 (by decide)
    pi_156 pi_10 (by decide)

private theorem witness_156 : claim 156 :=
  checkedWitness 156 8 36 4 (by decide)
    pi_157 pi_9 (by decide)

private theorem witness_157 : claim 157 :=
  checkedWitness 157 381 37 75 (by decide)
    pi_158 pi_382 (by decide)

private theorem witness_158 : claim 158 :=
  checkedWitness 158 380 37 75 (by decide)
    pi_159 pi_381 (by decide)

private theorem witness_159 : claim 159 :=
  checkedWitness 159 238 37 51 (by decide)
    pi_160 pi_239 (by decide)

private theorem witness_160 : claim 160 :=
  checkedWitness 160 237 37 51 (by decide)
    pi_161 pi_238 (by decide)

private theorem witness_161 : claim 161 :=
  checkedWitness 161 236 37 51 (by decide)
    pi_162 pi_237 (by decide)

private theorem witness_162 : claim 162 :=
  checkedWitness 162 235 37 51 (by decide)
    pi_163 pi_236 (by decide)

private theorem witness_163 : claim 163 :=
  checkedWitness 163 30 38 10 (by decide)
    pi_164 pi_31 (by decide)

private theorem witness_164 : claim 164 :=
  checkedWitness 164 29 38 10 (by decide)
    pi_165 pi_30 (by decide)

private theorem witness_165 : claim 165 :=
  checkedWitness 165 701 38 126 (by decide)
    pi_166 pi_702 (by decide)

private theorem witness_166 : claim 166 :=
  checkedWitness 166 419500 38 35352 (by decide)
    pi_167 pi_419501 (by decide)

private theorem witness_167 : claim 167 :=
  checkedWitness 167 171 39 39 (by decide)
    pi_168 pi_172 (by decide)

private theorem witness_168 : claim 168 :=
  checkedWitness 168 1 39 0 (by decide)
    pi_169 pi_2 (by decide)

private theorem witness_169 : claim 169 :=
  checkedWitness 169 169 39 39 (by decide)
    pi_170 pi_170 (by decide)

private theorem witness_170 : claim 170 :=
  checkedWitness 170 168 39 39 (by decide)
    pi_171 pi_169 (by decide)

private theorem witness_171 : claim 171 :=
  checkedWitness 171 167 39 39 (by decide)
    pi_172 pi_168 (by decide)

private theorem witness_172 : claim 172 :=
  checkedWitness 172 10946 39 1329 (by decide)
    pi_173 pi_10947 (by decide)

private theorem witness_173 : claim 173 :=
  checkedWitness 173 503 40 96 (by decide)
    pi_174 pi_504 (by decide)

private theorem witness_174 : claim 174 :=
  checkedWitness 174 58 40 16 (by decide)
    pi_175 pi_59 (by decide)

private theorem witness_175 : claim 175 :=
  checkedWitness 175 57 40 16 (by decide)
    pi_176 pi_58 (by decide)

private theorem witness_176 : claim 176 :=
  checkedWitness 176 56 40 16 (by decide)
    pi_177 pi_57 (by decide)

private theorem witness_177 : claim 177 :=
  checkedWitness 177 55 40 16 (by decide)
    pi_178 pi_56 (by decide)

private theorem witness_178 : claim 178 :=
  checkedWitness 178 40 40 12 (by decide)
    pi_179 pi_41 (by decide)

private theorem witness_179 : claim 179 :=
  checkedWitness 179 4919 41 657 (by decide)
    pi_180 pi_4920 (by decide)

private theorem witness_180 : claim 180 :=
  checkedWitness 180 382 41 75 (by decide)
    pi_181 pi_383 (by decide)

private theorem witness_181 : claim 181 :=
  checkedWitness 181 24 42 9 (by decide)
    pi_182 pi_25 (by decide)

private theorem witness_182 : claim 182 :=
  checkedWitness 182 23 42 9 (by decide)
    pi_183 pi_24 (by decide)

private theorem witness_183 : claim 183 :=
  checkedWitness 183 113 42 30 (by decide)
    pi_184 pi_114 (by decide)

private theorem witness_184 : claim 184 :=
  checkedWitness 184 16 42 6 (by decide)
    pi_185 pi_17 (by decide)

private theorem witness_185 : claim 185 :=
  checkedWitness 185 15 42 6 (by decide)
    pi_186 pi_16 (by decide)

private theorem witness_186 : claim 186 :=
  checkedWitness 186 14 42 6 (by decide)
    pi_187 pi_15 (by decide)

private theorem witness_187 : claim 187 :=
  checkedWitness 187 13 42 6 (by decide)
    pi_188 pi_14 (by decide)

private theorem witness_188 : claim 188 :=
  checkedWitness 188 152 42 36 (by decide)
    pi_189 pi_153 (by decide)

private theorem witness_189 : claim 189 :=
  checkedWitness 189 151 42 36 (by decide)
    pi_190 pi_152 (by decide)

private theorem witness_190 : claim 190 :=
  checkedWitness 190 320 42 66 (by decide)
    pi_191 pi_321 (by decide)

private theorem witness_191 : claim 191 :=
  checkedWitness 191 1211 43 197 (by decide)
    pi_192 pi_1212 (by decide)

private theorem witness_192 : claim 192 :=
  checkedWitness 192 1210 43 197 (by decide)
    pi_193 pi_1211 (by decide)

private theorem witness_193 : claim 193 :=
  checkedWitness 193 258 44 55 (by decide)
    pi_194 pi_259 (by decide)

private theorem witness_194 : claim 194 :=
  checkedWitness 194 257 44 55 (by decide)
    pi_195 pi_258 (by decide)

private theorem witness_195 : claim 195 :=
  checkedWitness 195 721 44 128 (by decide)
    pi_196 pi_722 (by decide)

private theorem witness_196 : claim 196 :=
  checkedWitness 196 720 44 128 (by decide)
    pi_197 pi_721 (by decide)

private theorem witness_197 : claim 197 :=
  checkedWitness 197 64 45 18 (by decide)
    pi_198 pi_65 (by decide)

private theorem witness_198 : claim 198 :=
  checkedWitness 198 52 45 15 (by decide)
    pi_199 pi_53 (by decide)

private theorem witness_199 : claim 199 :=
  checkedWitness 199 19 46 8 (by decide)
    pi_200 pi_20 (by decide)

private theorem witness_200 : claim 200 :=
  checkedWitness 200 188 46 42 (by decide)
    pi_201 pi_189 (by decide)

private theorem witness_201 : claim 201 :=
  checkedWitness 201 187 46 42 (by decide)
    pi_202 pi_188 (by decide)

private theorem witness_202 : claim 202 :=
  checkedWitness 202 186 46 42 (by decide)
    pi_203 pi_187 (by decide)

private theorem witness_203 : claim 203 :=
  checkedWitness 203 185 46 42 (by decide)
    pi_204 pi_186 (by decide)

private theorem witness_204 : claim 204 :=
  checkedWitness 204 184 46 42 (by decide)
    pi_205 pi_185 (by decide)

private theorem witness_205 : claim 205 :=
  checkedWitness 205 183 46 42 (by decide)
    pi_206 pi_184 (by decide)

private theorem witness_206 : claim 206 :=
  checkedWitness 206 182 46 42 (by decide)
    pi_207 pi_183 (by decide)

private theorem witness_207 : claim 207 :=
  checkedWitness 207 181 46 42 (by decide)
    pi_208 pi_182 (by decide)

private theorem witness_208 : claim 208 :=
  checkedWitness 208 4 46 2 (by decide)
    pi_209 pi_5 (by decide)

private theorem witness_209 : claim 209 :=
  checkedWitness 209 3 46 2 (by decide)
    pi_210 pi_4 (by decide)

private theorem witness_210 : claim 210 :=
  checkedWitness 210 374 46 74 (by decide)
    pi_211 pi_375 (by decide)

private theorem witness_211 : claim 211 :=
  checkedWitness 211 10834 47 1316 (by decide)
    pi_212 pi_10835 (by decide)

private theorem witness_212 : claim 212 :=
  checkedWitness 212 10833 47 1316 (by decide)
    pi_213 pi_10834 (by decide)

private theorem witness_213 : claim 213 :=
  checkedWitness 213 10832 47 1316 (by decide)
    pi_214 pi_10833 (by decide)

private theorem witness_214 : claim 214 :=
  checkedWitness 214 10831 47 1316 (by decide)
    pi_215 pi_10832 (by decide)

private theorem witness_215 : claim 215 :=
  checkedWitness 215 30075 47 3251 (by decide)
    pi_216 pi_30076 (by decide)

private theorem witness_216 : claim 216 :=
  checkedWitness 216 30074 47 3251 (by decide)
    pi_217 pi_30075 (by decide)

private theorem witness_217 : claim 217 :=
  checkedWitness 217 3228 47 456 (by decide)
    pi_218 pi_3229 (by decide)

private theorem witness_218 : claim 218 :=
  checkedWitness 218 3227 47 456 (by decide)
    pi_219 pi_3228 (by decide)

private theorem witness_219 : claim 219 :=
  checkedWitness 219 2 47 1 (by decide)
    pi_220 pi_3 (by decide)

private theorem witness_220 : claim 220 :=
  checkedWitness 220 3225 47 456 (by decide)
    pi_221 pi_3226 (by decide)

private theorem witness_221 : claim 221 :=
  checkedWitness 221 3224 47 456 (by decide)
    pi_222 pi_3225 (by decide)

private theorem witness_222 : claim 222 :=
  checkedWitness 222 3223 47 456 (by decide)
    pi_223 pi_3224 (by decide)

private theorem witness_223 : claim 223 :=
  checkedWitness 223 9 48 4 (by decide)
    pi_224 pi_10 (by decide)

private theorem witness_224 : claim 224 :=
  checkedWitness 224 8 48 4 (by decide)
    pi_225 pi_9 (by decide)

private theorem witness_225 : claim 225 :=
  checkedWitness 225 7 48 4 (by decide)
    pi_226 pi_8 (by decide)

private theorem witness_226 : claim 226 :=
  checkedWitness 226 66 48 18 (by decide)
    pi_227 pi_67 (by decide)

private theorem witness_227 : claim 227 :=
  checkedWitness 227 18 49 7 (by decide)
    pi_228 pi_19 (by decide)

private theorem witness_228 : claim 228 :=
  checkedWitness 228 17 49 7 (by decide)
    pi_229 pi_18 (by decide)

private theorem witness_229 : claim 229 :=
  checkedWitness 229 579 50 106 (by decide)
    pi_230 pi_580 (by decide)

private theorem witness_230 : claim 230 :=
  checkedWitness 230 30 50 10 (by decide)
    pi_231 pi_31 (by decide)

private theorem witness_231 : claim 231 :=
  checkedWitness 231 29 50 10 (by decide)
    pi_232 pi_30 (by decide)

private theorem witness_232 : claim 232 :=
  checkedWitness 232 178 50 40 (by decide)
    pi_233 pi_179 (by decide)

private theorem witness_233 : claim 233 :=
  checkedWitness 233 1000 51 168 (by decide)
    pi_234 pi_1001 (by decide)

private theorem witness_234 : claim 234 :=
  checkedWitness 234 999 51 168 (by decide)
    pi_235 pi_1000 (by decide)

private theorem witness_235 : claim 235 :=
  checkedWitness 235 42 51 13 (by decide)
    pi_236 pi_43 (by decide)

private theorem witness_236 : claim 236 :=
  checkedWitness 236 41 51 13 (by decide)
    pi_237 pi_42 (by decide)

private theorem witness_237 : claim 237 :=
  checkedWitness 237 160 51 37 (by decide)
    pi_238 pi_161 (by decide)

private theorem witness_238 : claim 238 :=
  checkedWitness 238 159 51 37 (by decide)
    pi_239 pi_160 (by decide)

private theorem witness_239 : claim 239 :=
  checkedWitness 239 57 52 16 (by decide)
    pi_240 pi_58 (by decide)

private theorem witness_240 : claim 240 :=
  checkedWitness 240 56 52 16 (by decide)
    pi_241 pi_57 (by decide)

private theorem witness_241 : claim 241 :=
  checkedWitness 241 352 53 70 (by decide)
    pi_242 pi_353 (by decide)

private theorem witness_242 : claim 242 :=
  checkedWitness 242 351 53 70 (by decide)
    pi_243 pi_352 (by decide)

private theorem witness_243 : claim 243 :=
  checkedWitness 243 350 53 70 (by decide)
    pi_244 pi_351 (by decide)

private theorem witness_244 : claim 244 :=
  checkedWitness 244 349 53 70 (by decide)
    pi_245 pi_350 (by decide)

private theorem witness_245 : claim 245 :=
  checkedWitness 245 7076 53 908 (by decide)
    pi_246 pi_7077 (by decide)

private theorem witness_246 : claim 246 :=
  checkedWitness 246 7075 53 908 (by decide)
    pi_247 pi_7076 (by decide)

private theorem witness_247 : claim 247 :=
  checkedWitness 247 70 53 19 (by decide)
    pi_248 pi_71 (by decide)

private theorem witness_248 : claim 248 :=
  checkedWitness 248 69 53 19 (by decide)
    pi_249 pi_70 (by decide)

private theorem witness_249 : claim 249 :=
  checkedWitness 249 68 53 19 (by decide)
    pi_250 pi_69 (by decide)

private theorem witness_250 : claim 250 :=
  checkedWitness 250 67 53 19 (by decide)
    pi_251 pi_68 (by decide)

private theorem witness_251 : claim 251 :=
  checkedWitness 251 964 54 162 (by decide)
    pi_252 pi_965 (by decide)

private theorem witness_252 : claim 252 :=
  checkedWitness 252 963 54 162 (by decide)
    pi_253 pi_964 (by decide)

private theorem witness_253 : claim 253 :=
  checkedWitness 253 592 54 107 (by decide)
    pi_254 pi_593 (by decide)

private theorem witness_254 : claim 254 :=
  checkedWitness 254 591 54 107 (by decide)
    pi_255 pi_592 (by decide)

private theorem witness_255 : claim 255 :=
  checkedWitness 255 590 54 107 (by decide)
    pi_256 pi_591 (by decide)

private theorem witness_256 : claim 256 :=
  checkedWitness 256 589 54 107 (by decide)
    pi_257 pi_590 (by decide)

private theorem witness_257 : claim 257 :=
  checkedWitness 257 194 55 44 (by decide)
    pi_258 pi_195 (by decide)

private theorem witness_258 : claim 258 :=
  checkedWitness 258 193 55 44 (by decide)
    pi_259 pi_194 (by decide)

private theorem witness_259 : claim 259 :=
  checkedWitness 259 1018 55 170 (by decide)
    pi_260 pi_1019 (by decide)

private theorem witness_260 : claim 260 :=
  checkedWitness 260 1017 55 170 (by decide)
    pi_261 pi_1018 (by decide)

private theorem witness_261 : claim 261 :=
  checkedWitness 261 1016 55 170 (by decide)
    pi_262 pi_1017 (by decide)

private theorem witness_262 : claim 262 :=
  checkedWitness 262 1015 55 170 (by decide)
    pi_263 pi_1016 (by decide)

private theorem witness_263 : claim 263 :=
  checkedWitness 263 1049 56 176 (by decide)
    pi_264 pi_1050 (by decide)

private theorem witness_264 : claim 264 :=
  checkedWitness 264 508 56 96 (by decide)
    pi_265 pi_509 (by decide)

private theorem witness_265 : claim 265 :=
  checkedWitness 265 507 56 96 (by decide)
    pi_266 pi_508 (by decide)

private theorem witness_266 : claim 266 :=
  checkedWitness 266 506 56 96 (by decide)
    pi_267 pi_507 (by decide)

private theorem witness_267 : claim 267 :=
  checkedWitness 267 505 56 96 (by decide)
    pi_268 pi_506 (by decide)

private theorem witness_268 : claim 268 :=
  checkedWitness 268 504 56 96 (by decide)
    pi_269 pi_505 (by decide)

private theorem witness_269 : claim 269 :=
  checkedWitness 269 9784 57 1206 (by decide)
    pi_270 pi_9785 (by decide)

private theorem witness_270 : claim 270 :=
  checkedWitness 270 9783 57 1206 (by decide)
    pi_271 pi_9784 (by decide)

private theorem witness_271 : claim 271 :=
  checkedWitness 271 1977 58 298 (by decide)
    pi_272 pi_1978 (by decide)

private theorem witness_272 : claim 272 :=
  checkedWitness 272 1976 58 298 (by decide)
    pi_273 pi_1977 (by decide)

private theorem witness_273 : claim 273 :=
  checkedWitness 273 1975 58 298 (by decide)
    pi_274 pi_1976 (by decide)

private theorem witness_274 : claim 274 :=
  checkedWitness 274 1974 58 298 (by decide)
    pi_275 pi_1975 (by decide)

private theorem witness_275 : claim 275 :=
  checkedWitness 275 1973 58 298 (by decide)
    pi_276 pi_1974 (by decide)

private theorem witness_276 : claim 276 :=
  checkedWitness 276 10069 58 1236 (by decide)
    pi_277 pi_10070 (by decide)

private theorem witness_277 : claim 277 :=
  checkedWitness 277 26668 59 2922 (by decide)
    pi_278 pi_26669 (by decide)

private theorem witness_278 : claim 278 :=
  checkedWitness 278 26667 59 2922 (by decide)
    pi_279 pi_26668 (by decide)

private theorem witness_279 : claim 279 :=
  checkedWitness 279 22090 59 2475 (by decide)
    pi_280 pi_22091 (by decide)

private theorem witness_280 : claim 280 :=
  checkedWitness 280 22089 59 2475 (by decide)
    pi_281 pi_22090 (by decide)

private theorem witness_281 : claim 281 :=
  checkedWitness 281 311 60 64 (by decide)
    pi_282 pi_312 (by decide)

private theorem witness_282 : claim 282 :=
  checkedWitness 282 330 60 66 (by decide)
    pi_283 pi_331 (by decide)

private theorem witness_283 : claim 283 :=
  checkedWitness 283 1687 61 263 (by decide)
    pi_284 pi_1688 (by decide)

private theorem witness_284 : claim 284 :=
  checkedWitness 284 1686 61 263 (by decide)
    pi_285 pi_1687 (by decide)

private theorem witness_285 : claim 285 :=
  checkedWitness 285 1685 61 263 (by decide)
    pi_286 pi_1686 (by decide)

private theorem witness_286 : claim 286 :=
  checkedWitness 286 1684 61 263 (by decide)
    pi_287 pi_1685 (by decide)

private theorem witness_287 : claim 287 :=
  checkedWitness 287 1683 61 263 (by decide)
    pi_288 pi_1684 (by decide)

private theorem witness_288 : claim 288 :=
  checkedWitness 288 1682 61 263 (by decide)
    pi_289 pi_1683 (by decide)

private theorem witness_289 : claim 289 :=
  checkedWitness 289 1681 61 263 (by decide)
    pi_290 pi_1682 (by decide)

private theorem witness_290 : claim 290 :=
  checkedWitness 290 1680 61 263 (by decide)
    pi_291 pi_1681 (by decide)

private theorem witness_291 : claim 291 :=
  checkedWitness 291 1679 61 263 (by decide)
    pi_292 pi_1680 (by decide)

private theorem witness_292 : claim 292 :=
  checkedWitness 292 1678 61 263 (by decide)
    pi_293 pi_1679 (by decide)

private theorem witness_293 : claim 293 :=
  checkedWitness 293 3 62 2 (by decide)
    pi_294 pi_4 (by decide)

private theorem witness_294 : claim 294 :=
  checkedWitness 294 307 62 63 (by decide)
    pi_295 pi_308 (by decide)

private theorem witness_295 : claim 295 :=
  checkedWitness 295 1348 62 217 (by decide)
    pi_296 pi_1349 (by decide)

private theorem witness_296 : claim 296 :=
  checkedWitness 296 1347 62 217 (by decide)
    pi_297 pi_1348 (by decide)

private theorem witness_297 : claim 297 :=
  checkedWitness 297 1346 62 217 (by decide)
    pi_298 pi_1347 (by decide)

private theorem witness_298 : claim 298 :=
  checkedWitness 298 1345 62 217 (by decide)
    pi_299 pi_1346 (by decide)

private theorem witness_299 : claim 299 :=
  checkedWitness 299 1344 62 217 (by decide)
    pi_300 pi_1345 (by decide)

private theorem witness_300 : claim 300 :=
  checkedWitness 300 1343 62 217 (by decide)
    pi_301 pi_1344 (by decide)

private theorem witness_301 : claim 301 :=
  checkedWitness 301 1342 62 217 (by decide)
    pi_302 pi_1343 (by decide)

private theorem witness_302 : claim 302 :=
  checkedWitness 302 1341 62 217 (by decide)
    pi_303 pi_1342 (by decide)

private theorem witness_303 : claim 303 :=
  checkedWitness 303 1340 62 217 (by decide)
    pi_304 pi_1341 (by decide)

private theorem witness_304 : claim 304 :=
  checkedWitness 304 1339 62 217 (by decide)
    pi_305 pi_1340 (by decide)

private theorem witness_305 : claim 305 :=
  checkedWitness 305 336 62 67 (by decide)
    pi_306 pi_337 (by decide)

private theorem witness_306 : claim 306 :=
  checkedWitness 306 335 62 67 (by decide)
    pi_307 pi_336 (by decide)

private theorem witness_307 : claim 307 :=
  checkedWitness 307 294 63 62 (by decide)
    pi_308 pi_295 (by decide)

private theorem witness_308 : claim 308 :=
  checkedWitness 308 293 63 62 (by decide)
    pi_309 pi_294 (by decide)

private theorem witness_309 : claim 309 :=
  checkedWitness 309 573 63 105 (by decide)
    pi_310 pi_574 (by decide)

private theorem witness_310 : claim 310 :=
  checkedWitness 310 572 63 105 (by decide)
    pi_311 pi_573 (by decide)

private theorem witness_311 : claim 311 :=
  checkedWitness 311 281 64 60 (by decide)
    pi_312 pi_282 (by decide)

private theorem witness_312 : claim 312 :=
  checkedWitness 312 6161 64 802 (by decide)
    pi_313 pi_6162 (by decide)

private theorem witness_313 : claim 313 :=
  checkedWitness 313 1548 65 243 (by decide)
    pi_314 pi_1549 (by decide)

private theorem witness_314 : claim 314 :=
  checkedWitness 314 1547 65 243 (by decide)
    pi_315 pi_1548 (by decide)

private theorem witness_315 : claim 315 :=
  checkedWitness 315 1546 65 243 (by decide)
    pi_316 pi_1547 (by decide)

private theorem witness_316 : claim 316 :=
  checkedWitness 316 1545 65 243 (by decide)
    pi_317 pi_1546 (by decide)

private theorem witness_317 : claim 317 :=
  checkedWitness 317 94 66 24 (by decide)
    pi_318 pi_95 (by decide)

private theorem witness_318 : claim 318 :=
  checkedWitness 318 22 66 8 (by decide)
    pi_319 pi_23 (by decide)

private theorem witness_319 : claim 319 :=
  checkedWitness 319 21 66 8 (by decide)
    pi_320 pi_22 (by decide)

private theorem witness_320 : claim 320 :=
  checkedWitness 320 20 66 8 (by decide)
    pi_321 pi_21 (by decide)

private theorem witness_321 : claim 321 :=
  checkedWitness 321 19 66 8 (by decide)
    pi_322 pi_20 (by decide)

private theorem witness_322 : claim 322 :=
  checkedWitness 322 89 66 24 (by decide)
    pi_323 pi_90 (by decide)

private theorem witness_323 : claim 323 :=
  checkedWitness 323 115 66 30 (by decide)
    pi_324 pi_116 (by decide)

private theorem witness_324 : claim 324 :=
  checkedWitness 324 66 66 18 (by decide)
    pi_325 pi_67 (by decide)

private theorem witness_325 : claim 325 :=
  checkedWitness 325 12 66 5 (by decide)
    pi_326 pi_13 (by decide)

private theorem witness_326 : claim 326 :=
  checkedWitness 326 11 66 5 (by decide)
    pi_327 pi_12 (by decide)

private theorem witness_327 : claim 327 :=
  checkedWitness 327 63 66 18 (by decide)
    pi_328 pi_64 (by decide)

private theorem witness_328 : claim 328 :=
  checkedWitness 328 62 66 18 (by decide)
    pi_329 pi_63 (by decide)

private theorem witness_329 : claim 329 :=
  checkedWitness 329 61 66 18 (by decide)
    pi_330 pi_62 (by decide)

private theorem witness_330 : claim 330 :=
  checkedWitness 330 225 66 48 (by decide)
    pi_331 pi_226 (by decide)

private theorem witness_331 : claim 331 :=
  checkedWitness 331 22114 67 2479 (by decide)
    pi_332 pi_22115 (by decide)

private theorem witness_332 : claim 332 :=
  checkedWitness 332 22113 67 2479 (by decide)
    pi_333 pi_22114 (by decide)

private theorem witness_333 : claim 333 :=
  checkedWitness 333 22112 67 2479 (by decide)
    pi_334 pi_22113 (by decide)

private theorem witness_334 : claim 334 :=
  checkedWitness 334 22111 67 2479 (by decide)
    pi_335 pi_22112 (by decide)

private theorem witness_335 : claim 335 :=
  checkedWitness 335 306 67 62 (by decide)
    pi_336 pi_307 (by decide)

private theorem witness_336 : claim 336 :=
  checkedWitness 336 305 67 62 (by decide)
    pi_337 pi_306 (by decide)

private theorem witness_337 : claim 337 :=
  checkedWitness 337 481 68 92 (by decide)
    pi_338 pi_482 (by decide)

private theorem witness_338 : claim 338 :=
  checkedWitness 338 480 68 92 (by decide)
    pi_339 pi_481 (by decide)

private theorem witness_339 : claim 339 :=
  checkedWitness 339 479 68 92 (by decide)
    pi_340 pi_480 (by decide)

private theorem witness_340 : claim 340 :=
  checkedWitness 340 1084 68 180 (by decide)
    pi_341 pi_1085 (by decide)

private theorem witness_341 : claim 341 :=
  checkedWitness 341 1083 68 180 (by decide)
    pi_342 pi_1084 (by decide)

private theorem witness_342 : claim 342 :=
  checkedWitness 342 1082 68 180 (by decide)
    pi_343 pi_1083 (by decide)

private theorem witness_343 : claim 343 :=
  checkedWitness 343 1081 68 180 (by decide)
    pi_344 pi_1082 (by decide)

private theorem witness_344 : claim 344 :=
  checkedWitness 344 1080 68 180 (by decide)
    pi_345 pi_1081 (by decide)

private theorem witness_345 : claim 345 :=
  checkedWitness 345 1079 68 180 (by decide)
    pi_346 pi_1080 (by decide)

private theorem witness_346 : claim 346 :=
  checkedWitness 346 1078 68 180 (by decide)
    pi_347 pi_1079 (by decide)

private theorem witness_347 : claim 347 :=
  checkedWitness 347 7218 69 922 (by decide)
    pi_348 pi_7219 (by decide)

private theorem witness_348 : claim 348 :=
  checkedWitness 348 7217 69 922 (by decide)
    pi_349 pi_7218 (by decide)

private theorem witness_349 : claim 349 :=
  checkedWitness 349 1 70 0 (by decide)
    pi_350 pi_2 (by decide)

private theorem witness_350 : claim 350 :=
  checkedWitness 350 38 70 12 (by decide)
    pi_351 pi_39 (by decide)

private theorem witness_351 : claim 351 :=
  checkedWitness 351 37 70 12 (by decide)
    pi_352 pi_38 (by decide)

private theorem witness_352 : claim 352 :=
  checkedWitness 352 241 70 53 (by decide)
    pi_353 pi_242 (by decide)

private theorem witness_353 : claim 353 :=
  checkedWitness 353 12164 71 1457 (by decide)
    pi_354 pi_12165 (by decide)

private theorem witness_354 : claim 354 :=
  checkedWitness 354 12163 71 1457 (by decide)
    pi_355 pi_12164 (by decide)

private theorem witness_355 : claim 355 :=
  checkedWitness 355 1030 71 172 (by decide)
    pi_356 pi_1031 (by decide)

private theorem witness_356 : claim 356 :=
  checkedWitness 356 1029 71 172 (by decide)
    pi_357 pi_1030 (by decide)

private theorem witness_357 : claim 357 :=
  checkedWitness 357 1028 71 172 (by decide)
    pi_358 pi_1029 (by decide)

private theorem witness_358 : claim 358 :=
  checkedWitness 358 1027 71 172 (by decide)
    pi_359 pi_1028 (by decide)

private theorem witness_359 : claim 359 :=
  checkedWitness 359 1634 72 258 (by decide)
    pi_360 pi_1635 (by decide)

private theorem witness_360 : claim 360 :=
  checkedWitness 360 1633 72 258 (by decide)
    pi_361 pi_1634 (by decide)

private theorem witness_361 : claim 361 :=
  checkedWitness 361 60 72 17 (by decide)
    pi_362 pi_61 (by decide)

private theorem witness_362 : claim 362 :=
  checkedWitness 362 59 72 17 (by decide)
    pi_363 pi_60 (by decide)

private theorem witness_363 : claim 363 :=
  checkedWitness 363 420 72 81 (by decide)
    pi_364 pi_421 (by decide)

private theorem witness_364 : claim 364 :=
  checkedWitness 364 419 72 81 (by decide)
    pi_365 pi_420 (by decide)

private theorem witness_365 : claim 365 :=
  checkedWitness 365 564 72 103 (by decide)
    pi_366 pi_565 (by decide)

private theorem witness_366 : claim 366 :=
  checkedWitness 366 563 72 103 (by decide)
    pi_367 pi_564 (by decide)

private theorem witness_367 : claim 367 :=
  checkedWitness 367 523 73 99 (by decide)
    pi_368 pi_524 (by decide)

private theorem witness_368 : claim 368 :=
  checkedWitness 368 50877 73 5211 (by decide)
    pi_369 pi_50878 (by decide)

private theorem witness_369 : claim 369 :=
  checkedWitness 369 50876 73 5211 (by decide)
    pi_370 pi_50877 (by decide)

private theorem witness_370 : claim 370 :=
  checkedWitness 370 50875 73 5211 (by decide)
    pi_371 pi_50876 (by decide)

private theorem witness_371 : claim 371 :=
  checkedWitness 371 50874 73 5211 (by decide)
    pi_372 pi_50875 (by decide)

private theorem witness_372 : claim 372 :=
  checkedWitness 372 238 73 51 (by decide)
    pi_373 pi_239 (by decide)

private theorem witness_373 : claim 373 :=
  checkedWitness 373 720 74 128 (by decide)
    pi_374 pi_721 (by decide)

private theorem witness_374 : claim 374 :=
  checkedWitness 374 210 74 46 (by decide)
    pi_375 pi_211 (by decide)

private theorem witness_375 : claim 375 :=
  checkedWitness 375 209 74 46 (by decide)
    pi_376 pi_210 (by decide)

private theorem witness_376 : claim 376 :=
  checkedWitness 376 208 74 46 (by decide)
    pi_377 pi_209 (by decide)

private theorem witness_377 : claim 377 :=
  checkedWitness 377 207 74 46 (by decide)
    pi_378 pi_208 (by decide)

private theorem witness_378 : claim 378 :=
  checkedWitness 378 206 74 46 (by decide)
    pi_379 pi_207 (by decide)

private theorem witness_379 : claim 379 :=
  checkedWitness 379 159 75 37 (by decide)
    pi_380 pi_160 (by decide)

private theorem witness_380 : claim 380 :=
  checkedWitness 380 158 75 37 (by decide)
    pi_381 pi_159 (by decide)

private theorem witness_381 : claim 381 :=
  checkedWitness 381 96 75 24 (by decide)
    pi_382 pi_97 (by decide)

private theorem witness_382 : claim 382 :=
  checkedWitness 382 95 75 24 (by decide)
    pi_383 pi_96 (by decide)

private theorem witness_383 : claim 383 :=
  checkedWitness 383 545 76 100 (by decide)
    pi_384 pi_546 (by decide)

private theorem witness_384 : claim 384 :=
  checkedWitness 384 544 76 100 (by decide)
    pi_385 pi_545 (by decide)

private theorem witness_385 : claim 385 :=
  checkedWitness 385 460 76 88 (by decide)
    pi_386 pi_461 (by decide)

private theorem witness_386 : claim 386 :=
  checkedWitness 386 459 76 88 (by decide)
    pi_387 pi_460 (by decide)

private theorem witness_387 : claim 387 :=
  checkedWitness 387 458 76 88 (by decide)
    pi_388 pi_459 (by decide)

private theorem witness_388 : claim 388 :=
  checkedWitness 388 156 76 36 (by decide)
    pi_389 pi_157 (by decide)

private theorem witness_389 : claim 389 :=
  checkedWitness 389 2541 77 371 (by decide)
    pi_390 pi_2542 (by decide)

private theorem witness_390 : claim 390 :=
  checkedWitness 390 2540 77 371 (by decide)
    pi_391 pi_2541 (by decide)

private theorem witness_391 : claim 391 :=
  checkedWitness 391 546 77 100 (by decide)
    pi_392 pi_547 (by decide)

private theorem witness_392 : claim 392 :=
  checkedWitness 392 545 77 100 (by decide)
    pi_393 pi_546 (by decide)

private theorem witness_393 : claim 393 :=
  checkedWitness 393 544 77 100 (by decide)
    pi_394 pi_545 (by decide)

private theorem witness_394 : claim 394 :=
  checkedWitness 394 543 77 100 (by decide)
    pi_395 pi_544 (by decide)

private theorem witness_395 : claim 395 :=
  checkedWitness 395 542 77 100 (by decide)
    pi_396 pi_543 (by decide)

private theorem witness_396 : claim 396 :=
  checkedWitness 396 541 77 100 (by decide)
    pi_397 pi_542 (by decide)

private theorem witness_397 : claim 397 :=
  checkedWitness 397 503 78 96 (by decide)
    pi_398 pi_504 (by decide)

private theorem witness_398 : claim 398 :=
  checkedWitness 398 12568 78 1500 (by decide)
    pi_399 pi_12569 (by decide)

private theorem witness_399 : claim 399 :=
  checkedWitness 399 12567 78 1500 (by decide)
    pi_400 pi_12568 (by decide)

private theorem witness_400 : claim 400 :=
  checkedWitness 400 12566 78 1500 (by decide)
    pi_401 pi_12567 (by decide)

private theorem witness_401 : claim 401 :=
  checkedWitness 401 19056 79 2164 (by decide)
    pi_402 pi_19057 (by decide)

private theorem witness_402 : claim 402 :=
  checkedWitness 402 19055 79 2164 (by decide)
    pi_403 pi_19056 (by decide)

private theorem witness_403 : claim 403 :=
  checkedWitness 403 1030 79 172 (by decide)
    pi_404 pi_1031 (by decide)

private theorem witness_404 : claim 404 :=
  checkedWitness 404 1029 79 172 (by decide)
    pi_405 pi_1030 (by decide)

private theorem witness_405 : claim 405 :=
  checkedWitness 405 1028 79 172 (by decide)
    pi_406 pi_1029 (by decide)

private theorem witness_406 : claim 406 :=
  checkedWitness 406 1027 79 172 (by decide)
    pi_407 pi_1028 (by decide)

private theorem witness_407 : claim 407 :=
  checkedWitness 407 1026 79 172 (by decide)
    pi_408 pi_1027 (by decide)

private theorem witness_408 : claim 408 :=
  checkedWitness 408 1025 79 172 (by decide)
    pi_409 pi_1026 (by decide)

private theorem witness_409 : claim 409 :=
  checkedWitness 409 2016 80 305 (by decide)
    pi_410 pi_2017 (by decide)

private theorem witness_410 : claim 410 :=
  checkedWitness 410 2015 80 305 (by decide)
    pi_411 pi_2016 (by decide)

private theorem witness_411 : claim 411 :=
  checkedWitness 411 2014 80 305 (by decide)
    pi_412 pi_2015 (by decide)

private theorem witness_412 : claim 412 :=
  checkedWitness 412 1470 80 232 (by decide)
    pi_413 pi_1471 (by decide)

private theorem witness_413 : claim 413 :=
  checkedWitness 413 540 80 99 (by decide)
    pi_414 pi_541 (by decide)

private theorem witness_414 : claim 414 :=
  checkedWitness 414 539 80 99 (by decide)
    pi_415 pi_540 (by decide)

private theorem witness_415 : claim 415 :=
  checkedWitness 415 538 80 99 (by decide)
    pi_416 pi_539 (by decide)

private theorem witness_416 : claim 416 :=
  checkedWitness 416 537 80 99 (by decide)
    pi_417 pi_538 (by decide)

private theorem witness_417 : claim 417 :=
  checkedWitness 417 536 80 99 (by decide)
    pi_418 pi_537 (by decide)

private theorem witness_418 : claim 418 :=
  checkedWitness 418 535 80 99 (by decide)
    pi_419 pi_536 (by decide)

private theorem witness_419 : claim 419 :=
  checkedWitness 419 364 81 72 (by decide)
    pi_420 pi_365 (by decide)

private theorem witness_420 : claim 420 :=
  checkedWitness 420 363 81 72 (by decide)
    pi_421 pi_364 (by decide)

private theorem witness_421 : claim 421 :=
  checkedWitness 421 684 82 124 (by decide)
    pi_422 pi_685 (by decide)

private theorem witness_422 : claim 422 :=
  checkedWitness 422 683 82 124 (by decide)
    pi_423 pi_684 (by decide)

private theorem witness_423 : claim 423 :=
  checkedWitness 423 707 82 126 (by decide)
    pi_424 pi_708 (by decide)

private theorem witness_424 : claim 424 :=
  checkedWitness 424 706 82 126 (by decide)
    pi_425 pi_707 (by decide)

private theorem witness_425 : claim 425 :=
  checkedWitness 425 705 82 126 (by decide)
    pi_426 pi_706 (by decide)

private theorem witness_426 : claim 426 :=
  checkedWitness 426 704 82 126 (by decide)
    pi_427 pi_705 (by decide)

private theorem witness_427 : claim 427 :=
  checkedWitness 427 703 82 126 (by decide)
    pi_428 pi_704 (by decide)

private theorem witness_428 : claim 428 :=
  checkedWitness 428 702 82 126 (by decide)
    pi_429 pi_703 (by decide)

private theorem witness_429 : claim 429 :=
  checkedWitness 429 520 82 97 (by decide)
    pi_430 pi_521 (by decide)

private theorem witness_430 : claim 430 :=
  checkedWitness 430 519 82 97 (by decide)
    pi_431 pi_520 (by decide)

private theorem witness_431 : claim 431 :=
  checkedWitness 431 494 83 94 (by decide)
    pi_432 pi_495 (by decide)

private theorem witness_432 : claim 432 :=
  checkedWitness 432 493 83 94 (by decide)
    pi_433 pi_494 (by decide)

private theorem witness_433 : claim 433 :=
  checkedWitness 433 9 84 4 (by decide)
    pi_434 pi_10 (by decide)

private theorem witness_434 : claim 434 :=
  checkedWitness 434 8 84 4 (by decide)
    pi_435 pi_9 (by decide)

private theorem witness_435 : claim 435 :=
  checkedWitness 435 7 84 4 (by decide)
    pi_436 pi_8 (by decide)

private theorem witness_436 : claim 436 :=
  checkedWitness 436 1696 84 264 (by decide)
    pi_437 pi_1697 (by decide)

private theorem witness_437 : claim 437 :=
  checkedWitness 437 1695 84 264 (by decide)
    pi_438 pi_1696 (by decide)

private theorem witness_438 : claim 438 :=
  checkedWitness 438 1694 84 264 (by decide)
    pi_439 pi_1695 (by decide)

private theorem witness_439 : claim 439 :=
  checkedWitness 439 27739 85 3025 (by decide)
    pi_440 pi_27740 (by decide)

private theorem witness_440 : claim 440 :=
  checkedWitness 440 363185 85 30995 (by decide)
    pi_441 pi_363186 (by decide)

private theorem witness_441 : claim 441 :=
  checkedWitness 441 363184 85 30995 (by decide)
    pi_442 pi_363185 (by decide)

private theorem witness_442 : claim 442 :=
  checkedWitness 442 8352 85 1045 (by decide)
    pi_443 pi_8353 (by decide)

private theorem witness_443 : claim 443 :=
  checkedWitness 443 55134 86 5603 (by decide)
    pi_444 pi_55135 (by decide)

private theorem witness_444 : claim 444 :=
  checkedWitness 444 55133 86 5603 (by decide)
    pi_445 pi_55134 (by decide)

private theorem witness_445 : claim 445 :=
  checkedWitness 445 55132 86 5603 (by decide)
    pi_446 pi_55133 (by decide)

private theorem witness_446 : claim 446 :=
  checkedWitness 446 55131 86 5603 (by decide)
    pi_447 pi_55132 (by decide)

private theorem witness_447 : claim 447 :=
  checkedWitness 447 55130 86 5603 (by decide)
    pi_448 pi_55131 (by decide)

private theorem witness_448 : claim 448 :=
  checkedWitness 448 3202 86 452 (by decide)
    pi_449 pi_3203 (by decide)

private theorem witness_449 : claim 449 :=
  checkedWitness 449 94 87 24 (by decide)
    pi_450 pi_95 (by decide)

private theorem witness_450 : claim 450 :=
  checkedWitness 450 93 87 24 (by decide)
    pi_451 pi_94 (by decide)

private theorem witness_451 : claim 451 :=
  checkedWitness 451 92 87 24 (by decide)
    pi_452 pi_93 (by decide)

private theorem witness_452 : claim 452 :=
  checkedWitness 452 91 87 24 (by decide)
    pi_453 pi_92 (by decide)

private theorem witness_453 : claim 453 :=
  checkedWitness 453 90 87 24 (by decide)
    pi_454 pi_91 (by decide)

private theorem witness_454 : claim 454 :=
  checkedWitness 454 89 87 24 (by decide)
    pi_455 pi_90 (by decide)

private theorem witness_455 : claim 455 :=
  checkedWitness 455 8215 87 1029 (by decide)
    pi_456 pi_8216 (by decide)

private theorem witness_456 : claim 456 :=
  checkedWitness 456 78 87 21 (by decide)
    pi_457 pi_79 (by decide)

private theorem witness_457 : claim 457 :=
  checkedWitness 457 388 88 76 (by decide)
    pi_458 pi_389 (by decide)

private theorem witness_458 : claim 458 :=
  checkedWitness 458 387 88 76 (by decide)
    pi_459 pi_388 (by decide)

private theorem witness_459 : claim 459 :=
  checkedWitness 459 386 88 76 (by decide)
    pi_460 pi_387 (by decide)

private theorem witness_460 : claim 460 :=
  checkedWitness 460 385 88 76 (by decide)
    pi_461 pi_386 (by decide)

private theorem witness_461 : claim 461 :=
  checkedWitness 461 4224 89 578 (by decide)
    pi_462 pi_4225 (by decide)

private theorem witness_462 : claim 462 :=
  checkedWitness 462 4223 89 578 (by decide)
    pi_463 pi_4224 (by decide)

private theorem witness_463 : claim 463 :=
  checkedWitness 463 1017 90 170 (by decide)
    pi_464 pi_1018 (by decide)

private theorem witness_464 : claim 464 :=
  checkedWitness 464 1016 90 170 (by decide)
    pi_465 pi_1017 (by decide)

private theorem witness_465 : claim 465 :=
  checkedWitness 465 660 90 120 (by decide)
    pi_466 pi_661 (by decide)

private theorem witness_466 : claim 466 :=
  checkedWitness 466 562 90 102 (by decide)
    pi_467 pi_563 (by decide)

private theorem witness_467 : claim 467 :=
  checkedWitness 467 39615 91 4165 (by decide)
    pi_468 pi_39616 (by decide)

private theorem witness_468 : claim 468 :=
  checkedWitness 468 39614 91 4165 (by decide)
    pi_469 pi_39615 (by decide)

private theorem witness_469 : claim 469 :=
  checkedWitness 469 39613 91 4165 (by decide)
    pi_470 pi_39614 (by decide)

private theorem witness_470 : claim 470 :=
  checkedWitness 470 39612 91 4165 (by decide)
    pi_471 pi_39613 (by decide)

private theorem witness_471 : claim 471 :=
  checkedWitness 471 39611 91 4165 (by decide)
    pi_472 pi_39612 (by decide)

private theorem witness_472 : claim 472 :=
  checkedWitness 472 18 91 7 (by decide)
    pi_473 pi_19 (by decide)

private theorem witness_473 : claim 473 :=
  checkedWitness 473 17 91 7 (by decide)
    pi_474 pi_18 (by decide)

private theorem witness_474 : claim 474 :=
  checkedWitness 474 39608 91 4165 (by decide)
    pi_475 pi_39609 (by decide)

private theorem witness_475 : claim 475 :=
  checkedWitness 475 4012 91 553 (by decide)
    pi_476 pi_4013 (by decide)

private theorem witness_476 : claim 476 :=
  checkedWitness 476 4011 91 553 (by decide)
    pi_477 pi_4012 (by decide)

private theorem witness_477 : claim 477 :=
  checkedWitness 477 2608 91 378 (by decide)
    pi_478 pi_2609 (by decide)

private theorem witness_478 : claim 478 :=
  checkedWitness 478 2607 91 378 (by decide)
    pi_479 pi_2608 (by decide)

private theorem witness_479 : claim 479 :=
  checkedWitness 479 339 92 68 (by decide)
    pi_480 pi_340 (by decide)

private theorem witness_480 : claim 480 :=
  checkedWitness 480 338 92 68 (by decide)
    pi_481 pi_339 (by decide)

private theorem witness_481 : claim 481 :=
  checkedWitness 481 337 92 68 (by decide)
    pi_482 pi_338 (by decide)

private theorem witness_482 : claim 482 :=
  checkedWitness 482 72 92 20 (by decide)
    pi_483 pi_73 (by decide)

private theorem witness_483 : claim 483 :=
  checkedWitness 483 71 92 20 (by decide)
    pi_484 pi_72 (by decide)

private theorem witness_484 : claim 484 :=
  checkedWitness 484 16 92 6 (by decide)
    pi_485 pi_17 (by decide)

private theorem witness_485 : claim 485 :=
  checkedWitness 485 15 92 6 (by decide)
    pi_486 pi_16 (by decide)

private theorem witness_486 : claim 486 :=
  checkedWitness 486 14 92 6 (by decide)
    pi_487 pi_15 (by decide)

private theorem witness_487 : claim 487 :=
  checkedWitness 487 538 93 99 (by decide)
    pi_488 pi_539 (by decide)

private theorem witness_488 : claim 488 :=
  checkedWitness 488 537 93 99 (by decide)
    pi_489 pi_538 (by decide)

private theorem witness_489 : claim 489 :=
  checkedWitness 489 536 93 99 (by decide)
    pi_490 pi_537 (by decide)

private theorem witness_490 : claim 490 :=
  checkedWitness 490 535 93 99 (by decide)
    pi_491 pi_536 (by decide)

private theorem witness_491 : claim 491 :=
  checkedWitness 491 647 94 118 (by decide)
    pi_492 pi_648 (by decide)

private theorem witness_492 : claim 492 :=
  checkedWitness 492 90685 94 8777 (by decide)
    pi_493 pi_90686 (by decide)

private theorem witness_493 : claim 493 :=
  checkedWitness 493 432 94 83 (by decide)
    pi_494 pi_433 (by decide)

private theorem witness_494 : claim 494 :=
  checkedWitness 494 431 94 83 (by decide)
    pi_495 pi_432 (by decide)

private theorem witness_495 : claim 495 :=
  checkedWitness 495 90682 94 8777 (by decide)
    pi_496 pi_90683 (by decide)

private theorem witness_496 : claim 496 :=
  checkedWitness 496 90681 94 8777 (by decide)
    pi_497 pi_90682 (by decide)

private theorem witness_497 : claim 497 :=
  checkedWitness 497 90680 94 8777 (by decide)
    pi_498 pi_90681 (by decide)

private theorem witness_498 : claim 498 :=
  checkedWitness 498 90679 94 8777 (by decide)
    pi_499 pi_90680 (by decide)

private theorem witness_499 : claim 499 :=
  checkedWitness 499 1018 95 170 (by decide)
    pi_500 pi_1019 (by decide)

private theorem witness_500 : claim 500 :=
  checkedWitness 500 1017 95 170 (by decide)
    pi_501 pi_1018 (by decide)

private theorem block_0 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 10) :
    claim n := by
  interval_cases n
  · exact witness_1
  · exact witness_2
  · exact witness_3
  · exact witness_4
  · exact witness_5
  · exact witness_6
  · exact witness_7
  · exact witness_8
  · exact witness_9
  · exact witness_10

private theorem block_1 (n : ℕ) (hl : 11 ≤ n) (hu : n ≤ 20) :
    claim n := by
  interval_cases n
  · exact witness_11
  · exact witness_12
  · exact witness_13
  · exact witness_14
  · exact witness_15
  · exact witness_16
  · exact witness_17
  · exact witness_18
  · exact witness_19
  · exact witness_20

private theorem block_2 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 30) :
    claim n := by
  interval_cases n
  · exact witness_21
  · exact witness_22
  · exact witness_23
  · exact witness_24
  · exact witness_25
  · exact witness_26
  · exact witness_27
  · exact witness_28
  · exact witness_29
  · exact witness_30

private theorem block_3 (n : ℕ) (hl : 31 ≤ n) (hu : n ≤ 40) :
    claim n := by
  interval_cases n
  · exact witness_31
  · exact witness_32
  · exact witness_33
  · exact witness_34
  · exact witness_35
  · exact witness_36
  · exact witness_37
  · exact witness_38
  · exact witness_39
  · exact witness_40

private theorem block_4 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 50) :
    claim n := by
  interval_cases n
  · exact witness_41
  · exact witness_42
  · exact witness_43
  · exact witness_44
  · exact witness_45
  · exact witness_46
  · exact witness_47
  · exact witness_48
  · exact witness_49
  · exact witness_50

private theorem block_5 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 60) :
    claim n := by
  interval_cases n
  · exact witness_51
  · exact witness_52
  · exact witness_53
  · exact witness_54
  · exact witness_55
  · exact witness_56
  · exact witness_57
  · exact witness_58
  · exact witness_59
  · exact witness_60

private theorem block_6 (n : ℕ) (hl : 61 ≤ n) (hu : n ≤ 70) :
    claim n := by
  interval_cases n
  · exact witness_61
  · exact witness_62
  · exact witness_63
  · exact witness_64
  · exact witness_65
  · exact witness_66
  · exact witness_67
  · exact witness_68
  · exact witness_69
  · exact witness_70

private theorem block_7 (n : ℕ) (hl : 71 ≤ n) (hu : n ≤ 80) :
    claim n := by
  interval_cases n
  · exact witness_71
  · exact witness_72
  · exact witness_73
  · exact witness_74
  · exact witness_75
  · exact witness_76
  · exact witness_77
  · exact witness_78
  · exact witness_79
  · exact witness_80

private theorem block_8 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 90) :
    claim n := by
  interval_cases n
  · exact witness_81
  · exact witness_82
  · exact witness_83
  · exact witness_84
  · exact witness_85
  · exact witness_86
  · exact witness_87
  · exact witness_88
  · exact witness_89
  · exact witness_90

private theorem block_9 (n : ℕ) (hl : 91 ≤ n) (hu : n ≤ 100) :
    claim n := by
  interval_cases n
  · exact witness_91
  · exact witness_92
  · exact witness_93
  · exact witness_94
  · exact witness_95
  · exact witness_96
  · exact witness_97
  · exact witness_98
  · exact witness_99
  · exact witness_100

private theorem block_10 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 110) :
    claim n := by
  interval_cases n
  · exact witness_101
  · exact witness_102
  · exact witness_103
  · exact witness_104
  · exact witness_105
  · exact witness_106
  · exact witness_107
  · exact witness_108
  · exact witness_109
  · exact witness_110

private theorem block_11 (n : ℕ) (hl : 111 ≤ n) (hu : n ≤ 120) :
    claim n := by
  interval_cases n
  · exact witness_111
  · exact witness_112
  · exact witness_113
  · exact witness_114
  · exact witness_115
  · exact witness_116
  · exact witness_117
  · exact witness_118
  · exact witness_119
  · exact witness_120

private theorem block_12 (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 130) :
    claim n := by
  interval_cases n
  · exact witness_121
  · exact witness_122
  · exact witness_123
  · exact witness_124
  · exact witness_125
  · exact witness_126
  · exact witness_127
  · exact witness_128
  · exact witness_129
  · exact witness_130

private theorem block_13 (n : ℕ) (hl : 131 ≤ n) (hu : n ≤ 140) :
    claim n := by
  interval_cases n
  · exact witness_131
  · exact witness_132
  · exact witness_133
  · exact witness_134
  · exact witness_135
  · exact witness_136
  · exact witness_137
  · exact witness_138
  · exact witness_139
  · exact witness_140

private theorem block_14 (n : ℕ) (hl : 141 ≤ n) (hu : n ≤ 150) :
    claim n := by
  interval_cases n
  · exact witness_141
  · exact witness_142
  · exact witness_143
  · exact witness_144
  · exact witness_145
  · exact witness_146
  · exact witness_147
  · exact witness_148
  · exact witness_149
  · exact witness_150

private theorem block_15 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 160) :
    claim n := by
  interval_cases n
  · exact witness_151
  · exact witness_152
  · exact witness_153
  · exact witness_154
  · exact witness_155
  · exact witness_156
  · exact witness_157
  · exact witness_158
  · exact witness_159
  · exact witness_160

private theorem block_16 (n : ℕ) (hl : 161 ≤ n) (hu : n ≤ 170) :
    claim n := by
  interval_cases n
  · exact witness_161
  · exact witness_162
  · exact witness_163
  · exact witness_164
  · exact witness_165
  · exact witness_166
  · exact witness_167
  · exact witness_168
  · exact witness_169
  · exact witness_170

private theorem block_17 (n : ℕ) (hl : 171 ≤ n) (hu : n ≤ 180) :
    claim n := by
  interval_cases n
  · exact witness_171
  · exact witness_172
  · exact witness_173
  · exact witness_174
  · exact witness_175
  · exact witness_176
  · exact witness_177
  · exact witness_178
  · exact witness_179
  · exact witness_180

private theorem block_18 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 190) :
    claim n := by
  interval_cases n
  · exact witness_181
  · exact witness_182
  · exact witness_183
  · exact witness_184
  · exact witness_185
  · exact witness_186
  · exact witness_187
  · exact witness_188
  · exact witness_189
  · exact witness_190

private theorem block_19 (n : ℕ) (hl : 191 ≤ n) (hu : n ≤ 200) :
    claim n := by
  interval_cases n
  · exact witness_191
  · exact witness_192
  · exact witness_193
  · exact witness_194
  · exact witness_195
  · exact witness_196
  · exact witness_197
  · exact witness_198
  · exact witness_199
  · exact witness_200

private theorem block_20 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 210) :
    claim n := by
  interval_cases n
  · exact witness_201
  · exact witness_202
  · exact witness_203
  · exact witness_204
  · exact witness_205
  · exact witness_206
  · exact witness_207
  · exact witness_208
  · exact witness_209
  · exact witness_210

private theorem block_21 (n : ℕ) (hl : 211 ≤ n) (hu : n ≤ 220) :
    claim n := by
  interval_cases n
  · exact witness_211
  · exact witness_212
  · exact witness_213
  · exact witness_214
  · exact witness_215
  · exact witness_216
  · exact witness_217
  · exact witness_218
  · exact witness_219
  · exact witness_220

private theorem block_22 (n : ℕ) (hl : 221 ≤ n) (hu : n ≤ 230) :
    claim n := by
  interval_cases n
  · exact witness_221
  · exact witness_222
  · exact witness_223
  · exact witness_224
  · exact witness_225
  · exact witness_226
  · exact witness_227
  · exact witness_228
  · exact witness_229
  · exact witness_230

private theorem block_23 (n : ℕ) (hl : 231 ≤ n) (hu : n ≤ 240) :
    claim n := by
  interval_cases n
  · exact witness_231
  · exact witness_232
  · exact witness_233
  · exact witness_234
  · exact witness_235
  · exact witness_236
  · exact witness_237
  · exact witness_238
  · exact witness_239
  · exact witness_240

private theorem block_24 (n : ℕ) (hl : 241 ≤ n) (hu : n ≤ 250) :
    claim n := by
  interval_cases n
  · exact witness_241
  · exact witness_242
  · exact witness_243
  · exact witness_244
  · exact witness_245
  · exact witness_246
  · exact witness_247
  · exact witness_248
  · exact witness_249
  · exact witness_250

private theorem block_25 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 260) :
    claim n := by
  interval_cases n
  · exact witness_251
  · exact witness_252
  · exact witness_253
  · exact witness_254
  · exact witness_255
  · exact witness_256
  · exact witness_257
  · exact witness_258
  · exact witness_259
  · exact witness_260

private theorem block_26 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 270) :
    claim n := by
  interval_cases n
  · exact witness_261
  · exact witness_262
  · exact witness_263
  · exact witness_264
  · exact witness_265
  · exact witness_266
  · exact witness_267
  · exact witness_268
  · exact witness_269
  · exact witness_270

private theorem block_27 (n : ℕ) (hl : 271 ≤ n) (hu : n ≤ 280) :
    claim n := by
  interval_cases n
  · exact witness_271
  · exact witness_272
  · exact witness_273
  · exact witness_274
  · exact witness_275
  · exact witness_276
  · exact witness_277
  · exact witness_278
  · exact witness_279
  · exact witness_280

private theorem block_28 (n : ℕ) (hl : 281 ≤ n) (hu : n ≤ 290) :
    claim n := by
  interval_cases n
  · exact witness_281
  · exact witness_282
  · exact witness_283
  · exact witness_284
  · exact witness_285
  · exact witness_286
  · exact witness_287
  · exact witness_288
  · exact witness_289
  · exact witness_290

private theorem block_29 (n : ℕ) (hl : 291 ≤ n) (hu : n ≤ 300) :
    claim n := by
  interval_cases n
  · exact witness_291
  · exact witness_292
  · exact witness_293
  · exact witness_294
  · exact witness_295
  · exact witness_296
  · exact witness_297
  · exact witness_298
  · exact witness_299
  · exact witness_300

private theorem block_30 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 310) :
    claim n := by
  interval_cases n
  · exact witness_301
  · exact witness_302
  · exact witness_303
  · exact witness_304
  · exact witness_305
  · exact witness_306
  · exact witness_307
  · exact witness_308
  · exact witness_309
  · exact witness_310

private theorem block_31 (n : ℕ) (hl : 311 ≤ n) (hu : n ≤ 320) :
    claim n := by
  interval_cases n
  · exact witness_311
  · exact witness_312
  · exact witness_313
  · exact witness_314
  · exact witness_315
  · exact witness_316
  · exact witness_317
  · exact witness_318
  · exact witness_319
  · exact witness_320

private theorem block_32 (n : ℕ) (hl : 321 ≤ n) (hu : n ≤ 330) :
    claim n := by
  interval_cases n
  · exact witness_321
  · exact witness_322
  · exact witness_323
  · exact witness_324
  · exact witness_325
  · exact witness_326
  · exact witness_327
  · exact witness_328
  · exact witness_329
  · exact witness_330

private theorem block_33 (n : ℕ) (hl : 331 ≤ n) (hu : n ≤ 340) :
    claim n := by
  interval_cases n
  · exact witness_331
  · exact witness_332
  · exact witness_333
  · exact witness_334
  · exact witness_335
  · exact witness_336
  · exact witness_337
  · exact witness_338
  · exact witness_339
  · exact witness_340

private theorem block_34 (n : ℕ) (hl : 341 ≤ n) (hu : n ≤ 350) :
    claim n := by
  interval_cases n
  · exact witness_341
  · exact witness_342
  · exact witness_343
  · exact witness_344
  · exact witness_345
  · exact witness_346
  · exact witness_347
  · exact witness_348
  · exact witness_349
  · exact witness_350

private theorem block_35 (n : ℕ) (hl : 351 ≤ n) (hu : n ≤ 360) :
    claim n := by
  interval_cases n
  · exact witness_351
  · exact witness_352
  · exact witness_353
  · exact witness_354
  · exact witness_355
  · exact witness_356
  · exact witness_357
  · exact witness_358
  · exact witness_359
  · exact witness_360

private theorem block_36 (n : ℕ) (hl : 361 ≤ n) (hu : n ≤ 370) :
    claim n := by
  interval_cases n
  · exact witness_361
  · exact witness_362
  · exact witness_363
  · exact witness_364
  · exact witness_365
  · exact witness_366
  · exact witness_367
  · exact witness_368
  · exact witness_369
  · exact witness_370

private theorem block_37 (n : ℕ) (hl : 371 ≤ n) (hu : n ≤ 380) :
    claim n := by
  interval_cases n
  · exact witness_371
  · exact witness_372
  · exact witness_373
  · exact witness_374
  · exact witness_375
  · exact witness_376
  · exact witness_377
  · exact witness_378
  · exact witness_379
  · exact witness_380

private theorem block_38 (n : ℕ) (hl : 381 ≤ n) (hu : n ≤ 390) :
    claim n := by
  interval_cases n
  · exact witness_381
  · exact witness_382
  · exact witness_383
  · exact witness_384
  · exact witness_385
  · exact witness_386
  · exact witness_387
  · exact witness_388
  · exact witness_389
  · exact witness_390

private theorem block_39 (n : ℕ) (hl : 391 ≤ n) (hu : n ≤ 400) :
    claim n := by
  interval_cases n
  · exact witness_391
  · exact witness_392
  · exact witness_393
  · exact witness_394
  · exact witness_395
  · exact witness_396
  · exact witness_397
  · exact witness_398
  · exact witness_399
  · exact witness_400

private theorem block_40 (n : ℕ) (hl : 401 ≤ n) (hu : n ≤ 410) :
    claim n := by
  interval_cases n
  · exact witness_401
  · exact witness_402
  · exact witness_403
  · exact witness_404
  · exact witness_405
  · exact witness_406
  · exact witness_407
  · exact witness_408
  · exact witness_409
  · exact witness_410

private theorem block_41 (n : ℕ) (hl : 411 ≤ n) (hu : n ≤ 420) :
    claim n := by
  interval_cases n
  · exact witness_411
  · exact witness_412
  · exact witness_413
  · exact witness_414
  · exact witness_415
  · exact witness_416
  · exact witness_417
  · exact witness_418
  · exact witness_419
  · exact witness_420

private theorem block_42 (n : ℕ) (hl : 421 ≤ n) (hu : n ≤ 430) :
    claim n := by
  interval_cases n
  · exact witness_421
  · exact witness_422
  · exact witness_423
  · exact witness_424
  · exact witness_425
  · exact witness_426
  · exact witness_427
  · exact witness_428
  · exact witness_429
  · exact witness_430

private theorem block_43 (n : ℕ) (hl : 431 ≤ n) (hu : n ≤ 440) :
    claim n := by
  interval_cases n
  · exact witness_431
  · exact witness_432
  · exact witness_433
  · exact witness_434
  · exact witness_435
  · exact witness_436
  · exact witness_437
  · exact witness_438
  · exact witness_439
  · exact witness_440

private theorem block_44 (n : ℕ) (hl : 441 ≤ n) (hu : n ≤ 450) :
    claim n := by
  interval_cases n
  · exact witness_441
  · exact witness_442
  · exact witness_443
  · exact witness_444
  · exact witness_445
  · exact witness_446
  · exact witness_447
  · exact witness_448
  · exact witness_449
  · exact witness_450

private theorem block_45 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 460) :
    claim n := by
  interval_cases n
  · exact witness_451
  · exact witness_452
  · exact witness_453
  · exact witness_454
  · exact witness_455
  · exact witness_456
  · exact witness_457
  · exact witness_458
  · exact witness_459
  · exact witness_460

private theorem block_46 (n : ℕ) (hl : 461 ≤ n) (hu : n ≤ 470) :
    claim n := by
  interval_cases n
  · exact witness_461
  · exact witness_462
  · exact witness_463
  · exact witness_464
  · exact witness_465
  · exact witness_466
  · exact witness_467
  · exact witness_468
  · exact witness_469
  · exact witness_470

private theorem block_47 (n : ℕ) (hl : 471 ≤ n) (hu : n ≤ 480) :
    claim n := by
  interval_cases n
  · exact witness_471
  · exact witness_472
  · exact witness_473
  · exact witness_474
  · exact witness_475
  · exact witness_476
  · exact witness_477
  · exact witness_478
  · exact witness_479
  · exact witness_480

private theorem block_48 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 490) :
    claim n := by
  interval_cases n
  · exact witness_481
  · exact witness_482
  · exact witness_483
  · exact witness_484
  · exact witness_485
  · exact witness_486
  · exact witness_487
  · exact witness_488
  · exact witness_489
  · exact witness_490

private theorem block_49 (n : ℕ) (hl : 491 ≤ n) (hu : n ≤ 500) :
    claim n := by
  interval_cases n
  · exact witness_491
  · exact witness_492
  · exact witness_493
  · exact witness_494
  · exact witness_495
  · exact witness_496
  · exact witness_497
  · exact witness_498
  · exact witness_499
  · exact witness_500

theorem OMA.solution : OMA.R_oeis_a248044_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 10
  have hb : b < 50 := by dsimp [b]; omega
  have hl : 10 * b + 1 ≤ n := by dsimp [b]; omega
  have hu : n ≤ 10 * b + 10 := by dsimp [b]; omega
  change claim n
  clear_value b
  interval_cases b
  · exact block_0 n (by omega) (by omega)
  · exact block_1 n (by omega) (by omega)
  · exact block_2 n (by omega) (by omega)
  · exact block_3 n (by omega) (by omega)
  · exact block_4 n (by omega) (by omega)
  · exact block_5 n (by omega) (by omega)
  · exact block_6 n (by omega) (by omega)
  · exact block_7 n (by omega) (by omega)
  · exact block_8 n (by omega) (by omega)
  · exact block_9 n (by omega) (by omega)
  · exact block_10 n (by omega) (by omega)
  · exact block_11 n (by omega) (by omega)
  · exact block_12 n (by omega) (by omega)
  · exact block_13 n (by omega) (by omega)
  · exact block_14 n (by omega) (by omega)
  · exact block_15 n (by omega) (by omega)
  · exact block_16 n (by omega) (by omega)
  · exact block_17 n (by omega) (by omega)
  · exact block_18 n (by omega) (by omega)
  · exact block_19 n (by omega) (by omega)
  · exact block_20 n (by omega) (by omega)
  · exact block_21 n (by omega) (by omega)
  · exact block_22 n (by omega) (by omega)
  · exact block_23 n (by omega) (by omega)
  · exact block_24 n (by omega) (by omega)
  · exact block_25 n (by omega) (by omega)
  · exact block_26 n (by omega) (by omega)
  · exact block_27 n (by omega) (by omega)
  · exact block_28 n (by omega) (by omega)
  · exact block_29 n (by omega) (by omega)
  · exact block_30 n (by omega) (by omega)
  · exact block_31 n (by omega) (by omega)
  · exact block_32 n (by omega) (by omega)
  · exact block_33 n (by omega) (by omega)
  · exact block_34 n (by omega) (by omega)
  · exact block_35 n (by omega) (by omega)
  · exact block_36 n (by omega) (by omega)
  · exact block_37 n (by omega) (by omega)
  · exact block_38 n (by omega) (by omega)
  · exact block_39 n (by omega) (by omega)
  · exact block_40 n (by omega) (by omega)
  · exact block_41 n (by omega) (by omega)
  · exact block_42 n (by omega) (by omega)
  · exact block_43 n (by omega) (by omega)
  · exact block_44 n (by omega) (by omega)
  · exact block_45 n (by omega) (by omega)
  · exact block_46 n (by omega) (by omega)
  · exact block_47 n (by omega) (by omega)
  · exact block_48 n (by omega) (by omega)
  · exact block_49 n (by omega) (by omega)
