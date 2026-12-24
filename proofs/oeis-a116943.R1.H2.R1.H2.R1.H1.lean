import OMAReductions.R_oeis_a116943_R1_H2_R1_H2_R1

/-!
For each exponent in the interval, a qualifying digit already occurs among
the low 32 base-five digits. The checker updates the residue modulo 5^32
by doubling, with a fresh starting residue every 500 steps.
-/

namespace A116943Certificate

open OMA.S_oeis_a116943

private def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n => ((n % 5 == 3) || (n % 5 == 4)) || scan k (n / 5)

private theorem scan_sound {k n : ℕ} (h : scan k n = true) :
    3 ∈ Nat.digits 5 n ∨ 4 ∈ Nat.digits 5 n := by
  induction k generalizing n with
  | zero => simp [scan] at h
  | succ k ih =>
    simp only [scan, Bool.or_eq_true, beq_iff_eq] at h
    by_cases hz : n = 0
    · subst n
      simp at h
      simpa using ih h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hz]
    rcases h with (h | h) | h
    · exact Or.inl (List.mem_cons.mpr (Or.inl h.symm))
    · exact Or.inr (List.mem_cons.mpr (Or.inl h.symm))
    · exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem scan_shift (k r t : ℕ) : scan k (r + 5 ^ k * t) = scan k r := by
  induction k generalizing r t with
  | zero => rfl
  | succ k ih =>
    simp only [scan, pow_succ', mul_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 5), ih]

private def qualifies (n : ℕ) : Bool := (n % 5 == 4) || scan 31 (n / 5)

private theorem qualifies_shift (r t : ℕ) : qualifies (r + 5 ^ 32 * t) = qualifies r := by
  change qualifies (r + 5 ^ (31 + 1) * t) = qualifies r
  rw [show (5 : ℕ) ^ (31 + 1) * t = 5 * (5 ^ 31 * t) by rw [pow_succ', mul_assoc]]
  simp only [qualifies, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 5), scan_shift]

private theorem residue_sound {n : ℕ} (h : qualifies (2 ^ n % 5 ^ 32) = true) : 0 < a n := by
  have hit : qualifies (2 ^ n) = true := by
    rw [← Nat.mod_add_div (2 ^ n) (5 ^ 32), qualifies_shift]
    exact h
  simp only [qualifies, Bool.or_eq_true, beq_iff_eq] at hit
  have hn : (2 : ℕ) ^ n ≠ 0 := by positivity
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn
  rw [a, hd, List.tail_cons]
  rcases hit with hu | hs
  · have h4 : 4 ∈ (2 ^ n % 5) :: Nat.digits 5 (2 ^ n / 5) := by simp [hu]
    have := List.count_pos_iff.mpr h4
    omega
  · rcases scan_sound hs with h3 | h4
    · have := List.count_pos_iff.mpr h3
      omega
    · have := List.count_pos_iff.mpr (List.mem_cons_of_mem (2 ^ n % 5) h4)
      omega

private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, r => qualifies r && check k ((2 * r) % 5 ^ 32)

private theorem check_sound {k n m : ℕ} (h : check k (2 ^ n % 5 ^ 32) = true)
    (hl : n ≤ m) (hh : m < n + k) : 0 < a m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [check, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hl
    · exact residue_sound h.1
    · have next : check k (2 ^ (n + 1) % 5 ^ 32) = true := by
        simpa only [Nat.mul_mod_mod, ← pow_succ'] using h.2
      exact ih next (by omega) (by omega)

private def nextBlock (r : ℕ) : ℕ := ((2 ^ 500 % 5 ^ 32) * r) % 5 ^ 32

private theorem nextBlock_eq (n : ℕ) :
    nextBlock (2 ^ n % 5 ^ 32) = 2 ^ (n + 500) % 5 ^ 32 := by
  rw [nextBlock, Nat.mul_mod_mod, Nat.mod_mul_mod, pow_add, mul_comm]

private def checkBlocks (r : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => check 500 r && checkBlocks (nextBlock r) k

private theorem prependBlock {r k : ℕ} (h : check 500 r = true)
    (ht : checkBlocks (nextBlock r) k = true) : checkBlocks r (k + 1) = true := by
  simp only [checkBlocks, Bool.and_eq_true]
  exact ⟨h, ht⟩

private theorem checkBlocks_sound {k n m : ℕ} (h : checkBlocks (2 ^ n % 5 ^ 32) k = true)
    (hl : n ≤ m) (hh : m < n + 500 * k) : 0 < a m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [checkBlocks, Bool.and_eq_true, nextBlock_eq] at h
    rcases lt_or_ge m (n + 500) with hsmall | hlarge
    · exact check_sound h.1 hl hsmall
    · exact ih h.2 hlarge (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block0 : check 500 9655493970687498207627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block1 : check 500 4355887286264896980127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block2 : check 500 21557675127034443408877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block3 : check 500 21932218606805707806377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block4 : check 500 5301222898683914782002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block5 : check 500 6499711020470333867002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block6 : check 500 10084174316840013889502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block7 : check 500 19100729083182115005752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block8 : check 500 900692737474908700127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block9 : check 500 15067602081241588332002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block10 : check 500 13612443402089331635752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block11 : check 500 14313211170456126892627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block12 : check 500 20940243256132989727627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block13 : check 500 18714419570994676000127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block14 : check 500 816281198180590007002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block15 : check 500 5047191433354550107627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block16 : check 500 45273971350296536377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block17 : check 500 19252408240796735543252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block18 : check 500 9505987273838398378252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block19 : check 500 1999297402027775275752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block20 : check 500 2635032069344114282627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block21 : check 500 23251284130319641961377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block22 : check 500 23273558770419202062002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block23 : check 500 20290700858945528959502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block24 : check 500 22692957044681337497627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block25 : check 500 19587002039153483145127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block26 : check 500 7089050513147854573877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block27 : check 500 6814111666716697877627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block28 : check 500 9096379167533108759502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block29 : check 500 6306392806317057922627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block30 : check 500 2233835833413760210752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block31 : check 500 23203218132926975389502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block32 : check 500 16891309198488051115127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block33 : check 500 13759536547867739340752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block34 : check 500 17975054963546264675752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block35 : check 500 2733702196448675948252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block36 : check 500 12369026923861105970752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block37 : check 500 1102544906352158258877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block38 : check 500 16179082634776080859502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block39 : check 500 5996398931377502678877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block40 : check 500 671329988396169810752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block41 : check 500 15500841404352345927002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block42 : check 500 5665074124445982199502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block43 : check 500 14254956268407059097002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block44 : check 500 3781150598299541463252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block45 : check 500 2191261282742569923252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block46 : check 500 6985940979277404242627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block47 : check 500 22347113872087149890127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block48 : check 500 22114921167602226787627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block49 : check 500 3979025396715945482002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block50 : check 500 20853137487691001285752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block51 : check 500 5552437477676808261377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block52 : check 500 19800812519301296096377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block53 : check 500 21912587723261242134502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block54 : check 500 17006317147244390516377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block55 : check 500 10058211587524911163877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block56 : check 500 20293096983504415405127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block57 : check 500 19598703033892375896377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block58 : check 500 6895047104024241856377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block59 : check 500 11295519926850208597627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block60 : check 500 3160794523223303463877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block61 : check 500 18109580882532930752002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block62 : check 500 7426060521573279915127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block63 : check 500 22607860212723257203252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block64 : check 500 14663755345457716132002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block65 : check 500 18886412769975387170127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block66 : check 500 5709363586963282036377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block67 : check 500 5392065174574232762002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block68 : check 500 19972886570506969815752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block69 : check 500 4270975384847918978877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block70 : check 500 11453449496238193532627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block71 : check 500 16607747649255186055127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block72 : check 500 2779933878698457093252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block73 : check 500 9183304801765028131377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block74 : check 500 4263099376807926513252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block75 : check 500 5096655496658939348252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block76 : check 500 3134976265178906480127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block77 : check 500 1349728498081695096377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block78 : check 500 2188408681338740743877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block79 : check 500 18571055274340668422627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block80 : check 500 17180435687283767195127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block81 : check 500 5977473012279609327002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block82 : check 500 12212390279946847162002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block83 : check 500 23164951128661701403252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block84 : check 500 8413304504417580253877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block85 : check 500 2732554816922491526377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block86 : check 500 19176599689080243814502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block87 : check 500 4275000379353727743252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block88 : check 500 710521225734642531377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block89 : check 500 7634107863822109272627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block90 : check 500 6662777317765053748252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block91 : check 500 16246219562762206427002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block92 : check 500 13804845792426604418252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block93 : check 500 7420241566673775065752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block94 : check 500 3348502611892634385127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block95 : check 500 11439025256736502688877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block96 : check 500 20993744198388973727002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block97 : check 500 19300196486481151015127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block98 : check 500 8656468784901950568877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block99 : check 500 989149337130132153877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block100 : check 500 15731534791490646942002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block101 : check 500 13497084581190037902002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block102 : check 500 762952304016146830752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block103 : check 500 5267943142687235447002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block104 : check 500 17641340578413997110127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block105 : check 500 18062110015624898617002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block106 : check 500 20483472012709588405127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block107 : check 500 20391709082861181708877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block108 : check 500 11464842413741787903252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block109 : check 500 3666171200826016363252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block110 : check 500 21873796020051122948252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block111 : check 500 17581118934628533439502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block112 : check 500 22015407242449849399502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block113 : check 500 7548126251202814968877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block114 : check 500 18574771641499978975752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block115 : check 500 15454842439748567982627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block116 : check 500 15972749526451267536377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block117 : check 500 1193365067053390137002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block118 : check 500 7191557233317386956377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block119 : check 500 9227801794661959166377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block120 : check 500 19849214947446725907627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block121 : check 500 7488098961639704758252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block122 : check 500 10471216282074635952627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block123 : check 500 6445754932961480428252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block124 : check 500 5267458324404974513252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block125 : check 500 18489139771142422895127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block126 : check 500 966024976064206433252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block127 : check 500 23075816288789221612002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block128 : check 500 728797934088952806377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block129 : check 500 10007000078202169547627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block130 : check 500 1380324889320766367002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block131 : check 500 10187845556449626077002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block132 : check 500 4295082538338504537002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block133 : check 500 23237245064336522840752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block134 : check 500 5872950178123856769502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block135 : check 500 7424536076945135229502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block136 : check 500 16664967114203434392627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block137 : check 500 4278254121878490587002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block138 : check 500 18513060920689053812627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block139 : check 500 4550781693597526413252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block140 : check 500 1898077244507472842002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block141 : check 500 413060606173775911377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block142 : check 500 16142862557628173902627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block143 : check 500 16827732995944397284502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block144 : check 500 2135700703389047619502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block145 : check 500 8181333647104214751377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block146 : check 500 15429721236950494383252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block147 : check 500 18483572351782622843252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block148 : check 500 4023906905916762240752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block149 : check 500 2269977304513801247627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block150 : check 500 4795026290411630488877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block151 : check 500 7195774992678609339502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block152 : check 500 16018376410195108893252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block153 : check 500 22325020121278756103252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block154 : check 500 14134567106529892766377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block155 : check 500 6838336110525911460752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block156 : check 500 842969871832241873877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block157 : check 500 8522953204667389865127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block158 : check 500 13168582530915876918877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block159 : check 500 2011958845826482332002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block160 : check 500 5865996812250524463877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block161 : check 500 8062249582114028705127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block162 : check 500 4468507520782961852627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block163 : check 500 7422777336854491875127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block164 : check 500 19250891773776860960127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block165 : check 500 1035000019700459732627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block166 : check 500 1998575184284467880127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block167 : check 500 9513901691122391262002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block168 : check 500 11060580049928341206377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block169 : check 500 14405526780243089197627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block170 : check 500 5105590912288559063877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block171 : check 500 6698423413695121898877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block172 : check 500 13135141679247689812002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block173 : check 500 5386554163148899522002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block174 : check 500 8041002214041085013252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block175 : check 500 2013489980706961129502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block176 : check 500 21713189294882123573877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block177 : check 500 19958346745229658283877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block178 : check 500 15250194772005668775127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block179 : check 500 11562636534918162860127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block180 : check 500 18994791460612404210752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block181 : check 500 14689136703089613530127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block182 : check 500 9380880865783384568252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block183 : check 500 12415176487826773965752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block184 : check 500 14031678912460504378877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block185 : check 500 10583701693984868776377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block186 : check 500 5226961238110072236377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block187 : check 500 9745160832107599133877 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block188 : check 500 3330471125004304937627 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block189 : check 500 13684543406543597850752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block190 : check 500 20144404725898817717002 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block191 : check 500 7180321756571917661377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block192 : check 500 7668368640784333230752 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block193 : check 500 21906562777440849581377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block194 : check 500 1023269267777794838252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block195 : check 500 13577381636645999079502 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block196 : check 500 15657855485770071680127 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block197 : check 500 18490969293156360296377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block198 : check 500 4013695918830255553252 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block199 : check 500 9892529184883798466377 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : checkBlocks (2 ^ 101 % 5 ^ 32) 200 = true := by
  refine prependBlock block0 ?_
  refine prependBlock block1 ?_
  refine prependBlock block2 ?_
  refine prependBlock block3 ?_
  refine prependBlock block4 ?_
  refine prependBlock block5 ?_
  refine prependBlock block6 ?_
  refine prependBlock block7 ?_
  refine prependBlock block8 ?_
  refine prependBlock block9 ?_
  refine prependBlock block10 ?_
  refine prependBlock block11 ?_
  refine prependBlock block12 ?_
  refine prependBlock block13 ?_
  refine prependBlock block14 ?_
  refine prependBlock block15 ?_
  refine prependBlock block16 ?_
  refine prependBlock block17 ?_
  refine prependBlock block18 ?_
  refine prependBlock block19 ?_
  refine prependBlock block20 ?_
  refine prependBlock block21 ?_
  refine prependBlock block22 ?_
  refine prependBlock block23 ?_
  refine prependBlock block24 ?_
  refine prependBlock block25 ?_
  refine prependBlock block26 ?_
  refine prependBlock block27 ?_
  refine prependBlock block28 ?_
  refine prependBlock block29 ?_
  refine prependBlock block30 ?_
  refine prependBlock block31 ?_
  refine prependBlock block32 ?_
  refine prependBlock block33 ?_
  refine prependBlock block34 ?_
  refine prependBlock block35 ?_
  refine prependBlock block36 ?_
  refine prependBlock block37 ?_
  refine prependBlock block38 ?_
  refine prependBlock block39 ?_
  refine prependBlock block40 ?_
  refine prependBlock block41 ?_
  refine prependBlock block42 ?_
  refine prependBlock block43 ?_
  refine prependBlock block44 ?_
  refine prependBlock block45 ?_
  refine prependBlock block46 ?_
  refine prependBlock block47 ?_
  refine prependBlock block48 ?_
  refine prependBlock block49 ?_
  refine prependBlock block50 ?_
  refine prependBlock block51 ?_
  refine prependBlock block52 ?_
  refine prependBlock block53 ?_
  refine prependBlock block54 ?_
  refine prependBlock block55 ?_
  refine prependBlock block56 ?_
  refine prependBlock block57 ?_
  refine prependBlock block58 ?_
  refine prependBlock block59 ?_
  refine prependBlock block60 ?_
  refine prependBlock block61 ?_
  refine prependBlock block62 ?_
  refine prependBlock block63 ?_
  refine prependBlock block64 ?_
  refine prependBlock block65 ?_
  refine prependBlock block66 ?_
  refine prependBlock block67 ?_
  refine prependBlock block68 ?_
  refine prependBlock block69 ?_
  refine prependBlock block70 ?_
  refine prependBlock block71 ?_
  refine prependBlock block72 ?_
  refine prependBlock block73 ?_
  refine prependBlock block74 ?_
  refine prependBlock block75 ?_
  refine prependBlock block76 ?_
  refine prependBlock block77 ?_
  refine prependBlock block78 ?_
  refine prependBlock block79 ?_
  refine prependBlock block80 ?_
  refine prependBlock block81 ?_
  refine prependBlock block82 ?_
  refine prependBlock block83 ?_
  refine prependBlock block84 ?_
  refine prependBlock block85 ?_
  refine prependBlock block86 ?_
  refine prependBlock block87 ?_
  refine prependBlock block88 ?_
  refine prependBlock block89 ?_
  refine prependBlock block90 ?_
  refine prependBlock block91 ?_
  refine prependBlock block92 ?_
  refine prependBlock block93 ?_
  refine prependBlock block94 ?_
  refine prependBlock block95 ?_
  refine prependBlock block96 ?_
  refine prependBlock block97 ?_
  refine prependBlock block98 ?_
  refine prependBlock block99 ?_
  refine prependBlock block100 ?_
  refine prependBlock block101 ?_
  refine prependBlock block102 ?_
  refine prependBlock block103 ?_
  refine prependBlock block104 ?_
  refine prependBlock block105 ?_
  refine prependBlock block106 ?_
  refine prependBlock block107 ?_
  refine prependBlock block108 ?_
  refine prependBlock block109 ?_
  refine prependBlock block110 ?_
  refine prependBlock block111 ?_
  refine prependBlock block112 ?_
  refine prependBlock block113 ?_
  refine prependBlock block114 ?_
  refine prependBlock block115 ?_
  refine prependBlock block116 ?_
  refine prependBlock block117 ?_
  refine prependBlock block118 ?_
  refine prependBlock block119 ?_
  refine prependBlock block120 ?_
  refine prependBlock block121 ?_
  refine prependBlock block122 ?_
  refine prependBlock block123 ?_
  refine prependBlock block124 ?_
  refine prependBlock block125 ?_
  refine prependBlock block126 ?_
  refine prependBlock block127 ?_
  refine prependBlock block128 ?_
  refine prependBlock block129 ?_
  refine prependBlock block130 ?_
  refine prependBlock block131 ?_
  refine prependBlock block132 ?_
  refine prependBlock block133 ?_
  refine prependBlock block134 ?_
  refine prependBlock block135 ?_
  refine prependBlock block136 ?_
  refine prependBlock block137 ?_
  refine prependBlock block138 ?_
  refine prependBlock block139 ?_
  refine prependBlock block140 ?_
  refine prependBlock block141 ?_
  refine prependBlock block142 ?_
  refine prependBlock block143 ?_
  refine prependBlock block144 ?_
  refine prependBlock block145 ?_
  refine prependBlock block146 ?_
  refine prependBlock block147 ?_
  refine prependBlock block148 ?_
  refine prependBlock block149 ?_
  refine prependBlock block150 ?_
  refine prependBlock block151 ?_
  refine prependBlock block152 ?_
  refine prependBlock block153 ?_
  refine prependBlock block154 ?_
  refine prependBlock block155 ?_
  refine prependBlock block156 ?_
  refine prependBlock block157 ?_
  refine prependBlock block158 ?_
  refine prependBlock block159 ?_
  refine prependBlock block160 ?_
  refine prependBlock block161 ?_
  refine prependBlock block162 ?_
  refine prependBlock block163 ?_
  refine prependBlock block164 ?_
  refine prependBlock block165 ?_
  refine prependBlock block166 ?_
  refine prependBlock block167 ?_
  refine prependBlock block168 ?_
  refine prependBlock block169 ?_
  refine prependBlock block170 ?_
  refine prependBlock block171 ?_
  refine prependBlock block172 ?_
  refine prependBlock block173 ?_
  refine prependBlock block174 ?_
  refine prependBlock block175 ?_
  refine prependBlock block176 ?_
  refine prependBlock block177 ?_
  refine prependBlock block178 ?_
  refine prependBlock block179 ?_
  refine prependBlock block180 ?_
  refine prependBlock block181 ?_
  refine prependBlock block182 ?_
  refine prependBlock block183 ?_
  refine prependBlock block184 ?_
  refine prependBlock block185 ?_
  refine prependBlock block186 ?_
  refine prependBlock block187 ?_
  refine prependBlock block188 ?_
  refine prependBlock block189 ?_
  refine prependBlock block190 ?_
  refine prependBlock block191 ?_
  refine prependBlock block192 ?_
  refine prependBlock block193 ?_
  refine prependBlock block194 ?_
  refine prependBlock block195 ?_
  refine prependBlock block196 ?_
  refine prependBlock block197 ?_
  refine prependBlock block198 ?_
  refine prependBlock block199 ?_
  rfl

theorem finite : OMA.R_oeis_a116943_R1_H2_R1_H2_R1.H1 := by
  intro n hn hmax
  exact checkBlocks_sound checked hn (by omega)

end A116943Certificate

theorem OMA.solution : OMA.R_oeis_a116943_R1_H2_R1_H2_R1.H1 :=
  A116943Certificate.finite
