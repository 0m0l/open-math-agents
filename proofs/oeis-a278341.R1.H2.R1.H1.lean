import OMAReductions.R_oeis_a278341_R1_H2_R1

-- The witness is the smaller element of a pair with nearby ternary lengths.
open OMA.S_oeis_a278341
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, 2*p ≤ 2*i ∧ InS p ∧ InS (2*i-p) ∧ Close p (2*i-p)

private theorem ninth (p : ℕ) (lo : 9842 ≤ p) (hi : p ≤ 29524) : t p = 9 := by
  unfold t
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num <;> omega

private theorem cert (p : ℕ) (lo : 9842 ≤ p) (hi : p ≤ 29524)
    (hp : p.Prime) (hq : (39366 - p).Prime) : InS p := by
  refine ⟨hp, ?_⟩
  rw [ninth p lo hi]
  exact hq

private theorem pair (i p : ℕ) (h : p ≤ i) (h₀ : 9842 ≤ p)
    (h₁ : 2*i-p ≤ 29524) (hp : InS p) (hq : InS (2*i-p)) : Row i := by
  refine ⟨p, by omega, hp, hq, ?_⟩
  unfold Close
  rw [ninth p h₀ (by omega), ninth (2*i-p) (by omega) h₁]
  decide

private theorem unusual : Row 14219 := by
  have a : t 9479 = 8 := by unfold t; apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
  have b : t 18959 = 9 := ninth _ (by decide) (by decide)
  refine ⟨9479, by decide, ?_, ?_, ?_⟩
  · norm_num [InS, a]
  · change InS 18959
    norm_num [InS, b]
  · change Close 9479 18959
    norm_num [Close, a, b]

private theorem inS9883 : InS 9883 := cert 9883 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS9923 : InS 9923 := cert 9923 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS9929 : InS 9929 := cert 9929 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS9967 : InS 9967 := cert 9967 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10039 : InS 10039 := cert 10039 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10069 : InS 10069 := cert 10069 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10079 : InS 10079 := cert 10079 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10159 : InS 10159 := cert 10159 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10193 : InS 10193 := cert 10193 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10243 : InS 10243 := cert 10243 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10289 : InS 10289 := cert 10289 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10303 : InS 10303 := cert 10303 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10333 : InS 10333 := cert 10333 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10343 : InS 10343 := cert 10343 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10357 : InS 10357 := cert 10357 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10433 : InS 10433 := cert 10433 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10457 : InS 10457 := cert 10457 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10487 : InS 10487 := cert 10487 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10499 : InS 10499 := cert 10499 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10529 : InS 10529 := cert 10529 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10559 : InS 10559 := cert 10559 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10607 : InS 10607 := cert 10607 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10613 : InS 10613 := cert 10613 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10663 : InS 10663 := cert 10663 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10709 : InS 10709 := cert 10709 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10723 : InS 10723 := cert 10723 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10739 : InS 10739 := cert 10739 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10867 : InS 10867 := cert 10867 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10889 : InS 10889 := cert 10889 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10903 : InS 10903 := cert 10903 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10937 : InS 10937 := cert 10937 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10957 : InS 10957 := cert 10957 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS10979 : InS 10979 := cert 10979 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11047 : InS 11047 := cert 11047 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11057 : InS 11057 := cert 11057 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11059 : InS 11059 := cert 11059 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11069 : InS 11069 := cert 11069 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11087 : InS 11087 := cert 11087 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11257 : InS 11257 := cert 11257 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11279 : InS 11279 := cert 11279 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11369 : InS 11369 := cert 11369 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11383 : InS 11383 := cert 11383 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11399 : InS 11399 := cert 11399 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11519 : InS 11519 := cert 11519 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11587 : InS 11587 := cert 11587 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11677 : InS 11677 := cert 11677 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11719 : InS 11719 := cert 11719 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11783 : InS 11783 := cert 11783 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11839 : InS 11839 := cert 11839 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11909 : InS 11909 := cert 11909 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11959 : InS 11959 := cert 11959 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS11969 : InS 11969 := cert 11969 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12037 : InS 12037 := cert 12037 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12107 : InS 12107 := cert 12107 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12113 : InS 12113 := cert 12113 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12263 : InS 12263 := cert 12263 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12289 : InS 12289 := cert 12289 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12323 : InS 12323 := cert 12323 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12413 : InS 12413 := cert 12413 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12527 : InS 12527 := cert 12527 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12553 : InS 12553 := cert 12553 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12589 : InS 12589 := cert 12589 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12637 : InS 12637 := cert 12637 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12653 : InS 12653 := cert 12653 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12739 : InS 12739 := cert 12739 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12809 : InS 12809 := cert 12809 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12853 : InS 12853 := cert 12853 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12917 : InS 12917 := cert 12917 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS12979 : InS 12979 := cert 12979 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13099 : InS 13099 := cert 13099 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13183 : InS 13183 := cert 13183 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13337 : InS 13337 := cert 13337 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13477 : InS 13477 := cert 13477 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13499 : InS 13499 := cert 13499 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13619 : InS 13619 := cert 13619 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13687 : InS 13687 := cert 13687 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13709 : InS 13709 := cert 13709 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS13723 : InS 13723 := cert 13723 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS14177 : InS 14177 := cert 14177 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS14489 : InS 14489 := cert 14489 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS14519 : InS 14519 := cert 14519 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS14557 : InS 14557 := cert 14557 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15137 : InS 15137 := cert 15137 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15187 : InS 15187 := cert 15187 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15259 : InS 15259 := cert 15259 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15289 : InS 15289 := cert 15289 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15467 : InS 15467 := cert 15467 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15493 : InS 15493 := cert 15493 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15497 : InS 15497 := cert 15497 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15619 : InS 15619 := cert 15619 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15647 : InS 15647 := cert 15647 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15679 : InS 15679 := cert 15679 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15739 : InS 15739 := cert 15739 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15767 : InS 15767 := cert 15767 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15773 : InS 15773 := cert 15773 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15809 : InS 15809 := cert 15809 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15817 : InS 15817 := cert 15817 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15907 : InS 15907 := cert 15907 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS15919 : InS 15919 := cert 15919 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16033 : InS 16033 := cert 16033 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16087 : InS 16087 := cert 16087 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16097 : InS 16097 := cert 16097 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16223 : InS 16223 := cert 16223 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16249 : InS 16249 := cert 16249 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16267 : InS 16267 := cert 16267 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16339 : InS 16339 := cert 16339 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16349 : InS 16349 := cert 16349 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16747 : InS 16747 := cert 16747 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16823 : InS 16823 := cert 16823 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS16883 : InS 16883 := cert 16883 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17093 : InS 17093 := cert 17093 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17107 : InS 17107 := cert 17107 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17137 : InS 17137 := cert 17137 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17207 : InS 17207 := cert 17207 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17209 : InS 17209 := cert 17209 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17257 : InS 17257 := cert 17257 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17293 : InS 17293 := cert 17293 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17299 : InS 17299 := cert 17299 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17327 : InS 17327 := cert 17327 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17389 : InS 17389 := cert 17389 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17579 : InS 17579 := cert 17579 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17599 : InS 17599 := cert 17599 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17627 : InS 17627 := cert 17627 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17683 : InS 17683 := cert 17683 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17749 : InS 17749 := cert 17749 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17789 : InS 17789 := cert 17789 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17807 : InS 17807 := cert 17807 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17837 : InS 17837 := cert 17837 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17863 : InS 17863 := cert 17863 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17959 : InS 17959 := cert 17959 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17987 : InS 17987 := cert 17987 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS17989 : InS 17989 := cert 17989 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18043 : InS 18043 := cert 18043 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18047 : InS 18047 := cert 18047 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18049 : InS 18049 := cert 18049 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18089 : InS 18089 := cert 18089 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18097 : InS 18097 := cert 18097 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18119 : InS 18119 := cert 18119 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18217 : InS 18217 := cert 18217 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18307 : InS 18307 := cert 18307 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18427 : InS 18427 := cert 18427 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18493 : InS 18493 := cert 18493 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18517 : InS 18517 := cert 18517 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18617 : InS 18617 := cert 18617 (by decide) (by decide) (by norm_num) (by norm_num)
private theorem inS18959 : InS 18959 := cert 18959 (by decide) (by decide) (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases13983 (i : ℕ) (lo : 13983 ≤ i) (hi : i ≤ 13992) : Row i := by
  interval_cases i
  · exact pair 13983 9923 (by decide) (by decide) (by decide) inS9923 inS18043
  · exact pair 13984 11719 (by decide) (by decide) (by decide) inS11719 inS16249
  · exact pair 13985 9923 (by decide) (by decide) (by decide) inS9923 inS18047
  · exact pair 13986 9923 (by decide) (by decide) (by decide) inS9923 inS18049
  · exact pair 13987 10867 (by decide) (by decide) (by decide) inS10867 inS17107
  · exact pair 13988 9929 (by decide) (by decide) (by decide) inS9929 inS18047
  · exact pair 13989 9929 (by decide) (by decide) (by decide) inS9929 inS18049
  · exact pair 13990 9883 (by decide) (by decide) (by decide) inS9883 inS18097
  · exact pair 13991 10193 (by decide) (by decide) (by decide) inS10193 inS17789
  · exact pair 13992 10357 (by decide) (by decide) (by decide) inS10357 inS17627

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases13993 (i : ℕ) (lo : 13993 ≤ i) (hi : i ≤ 14002) : Row i := by
  interval_cases i
  · exact pair 13993 11719 (by decide) (by decide) (by decide) inS11719 inS16267
  · exact pair 13994 13499 (by decide) (by decide) (by decide) inS13499 inS14489
  · exact pair 13995 10663 (by decide) (by decide) (by decide) inS10663 inS17327
  · exact pair 13996 10243 (by decide) (by decide) (by decide) inS10243 inS17749
  · exact pair 13997 12527 (by decide) (by decide) (by decide) inS12527 inS15467
  · exact pair 13998 10889 (by decide) (by decide) (by decide) inS10889 inS17107
  · exact pair 13999 10039 (by decide) (by decide) (by decide) inS10039 inS17959
  · exact pair 14000 10193 (by decide) (by decide) (by decide) inS10193 inS17807
  · exact pair 14001 9883 (by decide) (by decide) (by decide) inS9883 inS18119
  · exact pair 14002 10867 (by decide) (by decide) (by decide) inS10867 inS17137

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14003 (i : ℕ) (lo : 14003 ≤ i) (hi : i ≤ 14012) : Row i := by
  interval_cases i
  · exact pair 14003 11783 (by decide) (by decide) (by decide) inS11783 inS16223
  · exact pair 14004 10709 (by decide) (by decide) (by decide) inS10709 inS17299
  · exact pair 14005 9967 (by decide) (by decide) (by decide) inS9967 inS18043
  · exact pair 14006 9923 (by decide) (by decide) (by decide) inS9923 inS18089
  · exact pair 14007 9967 (by decide) (by decide) (by decide) inS9967 inS18047
  · exact pair 14008 9967 (by decide) (by decide) (by decide) inS9967 inS18049
  · exact pair 14009 9929 (by decide) (by decide) (by decide) inS9929 inS18089
  · exact pair 14010 9923 (by decide) (by decide) (by decide) inS9923 inS18097
  · exact pair 14011 10723 (by decide) (by decide) (by decide) inS10723 inS17299
  · exact pair 14012 12527 (by decide) (by decide) (by decide) inS12527 inS15497

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14013 (i : ℕ) (lo : 14013 ≤ i) (hi : i ≤ 14022) : Row i := by
  interval_cases i
  · exact pair 14013 9929 (by decide) (by decide) (by decide) inS9929 inS18097
  · exact pair 14014 10039 (by decide) (by decide) (by decide) inS10039 inS17989
  · exact pair 14015 10193 (by decide) (by decide) (by decide) inS10193 inS17837
  · exact pair 14016 10243 (by decide) (by decide) (by decide) inS10243 inS17789
  · exact pair 14017 13477 (by decide) (by decide) (by decide) inS13477 inS14557
  · exact pair 14018 10709 (by decide) (by decide) (by decide) inS10709 inS17327
  · exact pair 14019 10079 (by decide) (by decide) (by decide) inS10079 inS17959
  · exact pair 14020 10357 (by decide) (by decide) (by decide) inS10357 inS17683
  · exact pair 14021 9923 (by decide) (by decide) (by decide) inS9923 inS18119
  · exact pair 14022 10937 (by decide) (by decide) (by decide) inS10937 inS17107

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14023 (i : ℕ) (lo : 14023 ≤ i) (hi : i ≤ 14032) : Row i := by
  interval_cases i
  · exact pair 14023 11959 (by decide) (by decide) (by decide) inS11959 inS16087
  · exact pair 14024 9929 (by decide) (by decide) (by decide) inS9929 inS18119
  · exact pair 14025 10243 (by decide) (by decide) (by decide) inS10243 inS17807
  · exact pair 14026 10303 (by decide) (by decide) (by decide) inS10303 inS17749
  · exact pair 14027 12917 (by decide) (by decide) (by decide) inS12917 inS15137
  · exact pair 14028 9967 (by decide) (by decide) (by decide) inS9967 inS18089
  · exact pair 14029 10069 (by decide) (by decide) (by decide) inS10069 inS17989
  · exact pair 14030 10433 (by decide) (by decide) (by decide) inS10433 inS17627
  · exact pair 14031 11839 (by decide) (by decide) (by decide) inS11839 inS16223
  · exact pair 14032 9967 (by decide) (by decide) (by decide) inS9967 inS18097

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14033 (i : ℕ) (lo : 14033 ≤ i) (hi : i ≤ 14042) : Row i := by
  interval_cases i
  · exact pair 14033 10079 (by decide) (by decide) (by decide) inS10079 inS17987
  · exact pair 14034 10079 (by decide) (by decide) (by decide) inS10079 inS17989
  · exact pair 14035 12037 (by decide) (by decide) (by decide) inS12037 inS16033
  · exact pair 14036 10979 (by decide) (by decide) (by decide) inS10979 inS17093
  · exact pair 14037 10937 (by decide) (by decide) (by decide) inS10937 inS17137
  · exact pair 14038 10867 (by decide) (by decide) (by decide) inS10867 inS17209
  · exact pair 14039 10289 (by decide) (by decide) (by decide) inS10289 inS17789
  · exact pair 14040 10243 (by decide) (by decide) (by decide) inS10243 inS17837
  · exact pair 14041 10039 (by decide) (by decide) (by decide) inS10039 inS18043
  · exact pair 14042 10457 (by decide) (by decide) (by decide) inS10457 inS17627

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14043 (i : ℕ) (lo : 14043 ≤ i) (hi : i ≤ 14052) : Row i := by
  interval_cases i
  · exact pair 14043 9967 (by decide) (by decide) (by decide) inS9967 inS18119
  · exact pair 14044 10039 (by decide) (by decide) (by decide) inS10039 inS18049
  · exact pair 14045 12323 (by decide) (by decide) (by decide) inS12323 inS15767
  · exact pair 14046 10303 (by decide) (by decide) (by decide) inS10303 inS17789
  · exact pair 14047 10957 (by decide) (by decide) (by decide) inS10957 inS17137
  · exact pair 14048 10289 (by decide) (by decide) (by decide) inS10289 inS17807
  · exact pair 14049 10889 (by decide) (by decide) (by decide) inS10889 inS17209
  · exact pair 14050 9883 (by decide) (by decide) (by decide) inS9883 inS18217
  · exact pair 14051 11279 (by decide) (by decide) (by decide) inS11279 inS16823
  · exact pair 14052 12637 (by decide) (by decide) (by decide) inS12637 inS15467

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14053 (i : ℕ) (lo : 14053 ≤ i) (hi : i ≤ 14062) : Row i := by
  interval_cases i
  · exact pair 14053 10357 (by decide) (by decide) (by decide) inS10357 inS17749
  · exact pair 14054 13619 (by decide) (by decide) (by decide) inS13619 inS14489
  · exact pair 14055 10303 (by decide) (by decide) (by decide) inS10303 inS17807
  · exact pair 14056 10069 (by decide) (by decide) (by decide) inS10069 inS18043
  · exact pair 14057 10487 (by decide) (by decide) (by decide) inS10487 inS17627
  · exact pair 14058 10069 (by decide) (by decide) (by decide) inS10069 inS18047
  · exact pair 14059 10069 (by decide) (by decide) (by decide) inS10069 inS18049
  · exact pair 14060 12653 (by decide) (by decide) (by decide) inS12653 inS15467
  · exact pair 14061 10079 (by decide) (by decide) (by decide) inS10079 inS18043
  · exact pair 14062 12037 (by decide) (by decide) (by decide) inS12037 inS16087

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14063 (i : ℕ) (lo : 14063 ≤ i) (hi : i ≤ 14072) : Row i := by
  interval_cases i
  · exact pair 14063 10079 (by decide) (by decide) (by decide) inS10079 inS18047
  · exact pair 14064 10039 (by decide) (by decide) (by decide) inS10039 inS18089
  · exact pair 14065 12637 (by decide) (by decide) (by decide) inS12637 inS15493
  · exact pair 14066 10343 (by decide) (by decide) (by decide) inS10343 inS17789
  · exact pair 14067 12637 (by decide) (by decide) (by decide) inS12637 inS15497
  · exact pair 14068 10039 (by decide) (by decide) (by decide) inS10039 inS18097
  · exact pair 14069 13619 (by decide) (by decide) (by decide) inS13619 inS14519
  · exact pair 14070 9923 (by decide) (by decide) (by decide) inS9923 inS18217
  · exact pair 14071 12853 (by decide) (by decide) (by decide) inS12853 inS15289
  · exact pair 14072 10937 (by decide) (by decide) (by decide) inS10937 inS17207

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14073 (i : ℕ) (lo : 14073 ≤ i) (hi : i ≤ 14082) : Row i := by
  interval_cases i
  · exact pair 14073 9929 (by decide) (by decide) (by decide) inS9929 inS18217
  · exact pair 14074 10159 (by decide) (by decide) (by decide) inS10159 inS17989
  · exact pair 14075 10343 (by decide) (by decide) (by decide) inS10343 inS17807
  · exact pair 14076 10193 (by decide) (by decide) (by decide) inS10193 inS17959
  · exact pair 14077 11047 (by decide) (by decide) (by decide) inS11047 inS17107
  · exact pair 14078 10529 (by decide) (by decide) (by decide) inS10529 inS17627
  · exact pair 14079 10039 (by decide) (by decide) (by decide) inS10039 inS18119
  · exact pair 14080 10867 (by decide) (by decide) (by decide) inS10867 inS17293
  · exact pair 14081 11069 (by decide) (by decide) (by decide) inS11069 inS17093
  · exact pair 14082 10357 (by decide) (by decide) (by decide) inS10357 inS17807

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14083 (i : ℕ) (lo : 14083 ≤ i) (hi : i ≤ 14092) : Row i := by
  interval_cases i
  · exact pair 14083 10069 (by decide) (by decide) (by decide) inS10069 inS18097
  · exact pair 14084 10079 (by decide) (by decide) (by decide) inS10079 inS18089
  · exact pair 14085 10487 (by decide) (by decide) (by decide) inS10487 inS17683
  · exact pair 14086 12553 (by decide) (by decide) (by decide) inS12553 inS15619
  · exact pair 14087 12527 (by decide) (by decide) (by decide) inS12527 inS15647
  · exact pair 14088 10079 (by decide) (by decide) (by decide) inS10079 inS18097
  · exact pair 14089 11839 (by decide) (by decide) (by decide) inS11839 inS16339
  · exact pair 14090 10193 (by decide) (by decide) (by decide) inS10193 inS17987
  · exact pair 14091 10193 (by decide) (by decide) (by decide) inS10193 inS17989
  · exact pair 14092 9967 (by decide) (by decide) (by decide) inS9967 inS18217

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14093 (i : ℕ) (lo : 14093 ≤ i) (hi : i ≤ 14102) : Row i := by
  interval_cases i
  · exact pair 14093 10979 (by decide) (by decide) (by decide) inS10979 inS17207
  · exact pair 14094 10069 (by decide) (by decide) (by decide) inS10069 inS18119
  · exact pair 14095 9883 (by decide) (by decide) (by decide) inS9883 inS18307
  · exact pair 14096 11369 (by decide) (by decide) (by decide) inS11369 inS16823
  · exact pair 14097 10357 (by decide) (by decide) (by decide) inS10357 inS17837
  · exact pair 14098 10903 (by decide) (by decide) (by decide) inS10903 inS17293
  · exact pair 14099 10079 (by decide) (by decide) (by decide) inS10079 inS18119
  · exact pair 14100 12553 (by decide) (by decide) (by decide) inS12553 inS15647
  · exact pair 14101 10159 (by decide) (by decide) (by decide) inS10159 inS18043
  · exact pair 14102 12107 (by decide) (by decide) (by decide) inS12107 inS16097

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14103 (i : ℕ) (lo : 14103 ≤ i) (hi : i ≤ 14112) : Row i := by
  interval_cases i
  · exact pair 14103 10159 (by decide) (by decide) (by decide) inS10159 inS18047
  · exact pair 14104 10159 (by decide) (by decide) (by decide) inS10159 inS18049
  · exact pair 14105 12113 (by decide) (by decide) (by decide) inS12113 inS16097
  · exact pair 14106 10529 (by decide) (by decide) (by decide) inS10529 inS17683
  · exact pair 14107 10957 (by decide) (by decide) (by decide) inS10957 inS17257
  · exact pair 14108 10889 (by decide) (by decide) (by decide) inS10889 inS17327
  · exact pair 14109 11969 (by decide) (by decide) (by decide) inS11969 inS16249
  · exact pair 14110 10357 (by decide) (by decide) (by decide) inS10357 inS17863
  · exact pair 14111 10433 (by decide) (by decide) (by decide) inS10433 inS17789
  · exact pair 14112 11087 (by decide) (by decide) (by decide) inS11087 inS17137

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14113 (i : ℕ) (lo : 14113 ≤ i) (hi : i ≤ 14122) : Row i := by
  interval_cases i
  · exact pair 14113 11959 (by decide) (by decide) (by decide) inS11959 inS16267
  · exact pair 14114 13709 (by decide) (by decide) (by decide) inS13709 inS14519
  · exact pair 14115 9923 (by decide) (by decide) (by decide) inS9923 inS18307
  · exact pair 14116 10243 (by decide) (by decide) (by decide) inS10243 inS17989
  · exact pair 14117 10607 (by decide) (by decide) (by decide) inS10607 inS17627
  · exact pair 14118 9929 (by decide) (by decide) (by decide) inS9929 inS18307
  · exact pair 14119 12979 (by decide) (by decide) (by decide) inS12979 inS15259
  · exact pair 14120 10193 (by decide) (by decide) (by decide) inS10193 inS18047
  · exact pair 14121 10193 (by decide) (by decide) (by decide) inS10193 inS18049
  · exact pair 14122 13687 (by decide) (by decide) (by decide) inS13687 inS14557

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14123 (i : ℕ) (lo : 14123 ≤ i) (hi : i ≤ 14132) : Row i := by
  interval_cases i
  · exact pair 14123 10457 (by decide) (by decide) (by decide) inS10457 inS17789
  · exact pair 14124 10159 (by decide) (by decide) (by decide) inS10159 inS18089
  · exact pair 14125 10957 (by decide) (by decide) (by decide) inS10957 inS17293
  · exact pair 14126 11369 (by decide) (by decide) (by decide) inS11369 inS16883
  · exact pair 14127 11047 (by decide) (by decide) (by decide) inS11047 inS17207
  · exact pair 14128 10039 (by decide) (by decide) (by decide) inS10039 inS18217
  · exact pair 14129 11909 (by decide) (by decide) (by decide) inS11909 inS16349
  · exact pair 14130 12037 (by decide) (by decide) (by decide) inS12037 inS16223
  · exact pair 14131 10303 (by decide) (by decide) (by decide) inS10303 inS17959
  · exact pair 14132 10457 (by decide) (by decide) (by decide) inS10457 inS17807

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14133 (i : ℕ) (lo : 14133 ≤ i) (hi : i ≤ 14142) : Row i := by
  interval_cases i
  · exact pair 14133 13709 (by decide) (by decide) (by decide) inS13709 inS14557
  · exact pair 14134 12979 (by decide) (by decide) (by decide) inS12979 inS15289
  · exact pair 14135 10433 (by decide) (by decide) (by decide) inS10433 inS17837
  · exact pair 14136 10979 (by decide) (by decide) (by decide) inS10979 inS17293
  · exact pair 14137 9967 (by decide) (by decide) (by decide) inS9967 inS18307
  · exact pair 14138 10289 (by decide) (by decide) (by decide) inS10289 inS17987
  · exact pair 14139 10159 (by decide) (by decide) (by decide) inS10159 inS18119
  · exact pair 14140 13723 (by decide) (by decide) (by decide) inS13723 inS14557
  · exact pair 14141 10193 (by decide) (by decide) (by decide) inS10193 inS18089
  · exact pair 14142 10957 (by decide) (by decide) (by decide) inS10957 inS17327

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14143 (i : ℕ) (lo : 14143 ≤ i) (hi : i ≤ 14152) : Row i := by
  interval_cases i
  · exact pair 14143 10069 (by decide) (by decide) (by decide) inS10069 inS18217
  · exact pair 14144 10499 (by decide) (by decide) (by decide) inS10499 inS17789
  · exact pair 14145 10193 (by decide) (by decide) (by decide) inS10193 inS18097
  · exact pair 14146 10243 (by decide) (by decide) (by decide) inS10243 inS18049
  · exact pair 14147 10457 (by decide) (by decide) (by decide) inS10457 inS17837
  · exact pair 14148 10079 (by decide) (by decide) (by decide) inS10079 inS18217
  · exact pair 14149 11959 (by decide) (by decide) (by decide) inS11959 inS16339
  · exact pair 14150 12653 (by decide) (by decide) (by decide) inS12653 inS15647
  · exact pair 14151 10343 (by decide) (by decide) (by decide) inS10343 inS17959
  · exact pair 14152 11047 (by decide) (by decide) (by decide) inS11047 inS17257

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14153 (i : ℕ) (lo : 14153 ≤ i) (hi : i ≤ 14162) : Row i := by
  interval_cases i
  · exact pair 14153 10499 (by decide) (by decide) (by decide) inS10499 inS17807
  · exact pair 14154 11959 (by decide) (by decide) (by decide) inS11959 inS16349
  · exact pair 14155 9883 (by decide) (by decide) (by decide) inS9883 inS18427
  · exact pair 14156 10193 (by decide) (by decide) (by decide) inS10193 inS18119
  · exact pair 14157 11057 (by decide) (by decide) (by decide) inS11057 inS17257
  · exact pair 14158 10357 (by decide) (by decide) (by decide) inS10357 inS17959
  · exact pair 14159 10529 (by decide) (by decide) (by decide) inS10529 inS17789
  · exact pair 14160 10457 (by decide) (by decide) (by decide) inS10457 inS17863
  · exact pair 14161 10333 (by decide) (by decide) (by decide) inS10333 inS17989
  · exact pair 14162 10487 (by decide) (by decide) (by decide) inS10487 inS17837

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14163 (i : ℕ) (lo : 14163 ≤ i) (hi : i ≤ 14172) : Row i := by
  interval_cases i
  · exact pair 14163 11069 (by decide) (by decide) (by decide) inS11069 inS17257
  · exact pair 14164 12589 (by decide) (by decide) (by decide) inS12589 inS15739
  · exact pair 14165 10343 (by decide) (by decide) (by decide) inS10343 inS17987
  · exact pair 14166 10243 (by decide) (by decide) (by decide) inS10243 inS18089
  · exact pair 14167 11587 (by decide) (by decide) (by decide) inS11587 inS16747
  · exact pair 14168 10289 (by decide) (by decide) (by decide) inS10289 inS18047
  · exact pair 14169 10289 (by decide) (by decide) (by decide) inS10289 inS18049
  · exact pair 14170 10243 (by decide) (by decide) (by decide) inS10243 inS18097
  · exact pair 14171 11519 (by decide) (by decide) (by decide) inS11519 inS16823
  · exact pair 14172 10357 (by decide) (by decide) (by decide) inS10357 inS17987

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14173 (i : ℕ) (lo : 14173 ≤ i) (hi : i ≤ 14182) : Row i := by
  interval_cases i
  · exact pair 14173 10039 (by decide) (by decide) (by decide) inS10039 inS18307
  · exact pair 14174 10559 (by decide) (by decide) (by decide) inS10559 inS17789
  · exact pair 14175 9923 (by decide) (by decide) (by decide) inS9923 inS18427
  · exact pair 14176 10303 (by decide) (by decide) (by decide) inS10303 inS18049
  · exact pair 14177 14177 (by decide) (by decide) (by decide) inS14177 inS14177
  · exact pair 14178 9929 (by decide) (by decide) (by decide) inS9929 inS18427
  · exact pair 14179 11059 (by decide) (by decide) (by decide) inS11059 inS17299
  · exact pair 14180 12263 (by decide) (by decide) (by decide) inS12263 inS16097
  · exact pair 14181 10243 (by decide) (by decide) (by decide) inS10243 inS18119
  · exact pair 14182 11257 (by decide) (by decide) (by decide) inS11257 inS17107

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14183 (i : ℕ) (lo : 14183 ≤ i) (hi : i ≤ 14192) : Row i := by
  interval_cases i
  · exact pair 14183 10529 (by decide) (by decide) (by decide) inS10529 inS17837
  · exact pair 14184 11069 (by decide) (by decide) (by decide) inS11069 inS17299
  · exact pair 14185 12553 (by decide) (by decide) (by decide) inS12553 inS15817
  · exact pair 14186 11279 (by decide) (by decide) (by decide) inS11279 inS17093
  · exact pair 14187 11047 (by decide) (by decide) (by decide) inS11047 inS17327
  · exact pair 14188 10069 (by decide) (by decide) (by decide) inS10069 inS18307
  · exact pair 14189 10289 (by decide) (by decide) (by decide) inS10289 inS18089
  · exact pair 14190 10333 (by decide) (by decide) (by decide) inS10333 inS18047
  · exact pair 14191 10333 (by decide) (by decide) (by decide) inS10333 inS18049
  · exact pair 14192 11057 (by decide) (by decide) (by decide) inS11057 inS17327

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14193 (i : ℕ) (lo : 14193 ≤ i) (hi : i ≤ 14202) : Row i := by
  interval_cases i
  · exact pair 14193 10079 (by decide) (by decide) (by decide) inS10079 inS18307
  · exact pair 14194 13099 (by decide) (by decide) (by decide) inS13099 inS15289
  · exact pair 14195 10343 (by decide) (by decide) (by decide) inS10343 inS18047
  · exact pair 14196 10303 (by decide) (by decide) (by decide) inS10303 inS18089
  · exact pair 14197 9967 (by decide) (by decide) (by decide) inS9967 inS18427
  · exact pair 14198 10559 (by decide) (by decide) (by decide) inS10559 inS17837
  · exact pair 14199 12589 (by decide) (by decide) (by decide) inS12589 inS15809
  · exact pair 14200 10303 (by decide) (by decide) (by decide) inS10303 inS18097
  · exact pair 14201 11519 (by decide) (by decide) (by decide) inS11519 inS16883
  · exact pair 14202 10357 (by decide) (by decide) (by decide) inS10357 inS18047

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14203 (i : ℕ) (lo : 14203 ≤ i) (hi : i ≤ 14212) : Row i := by
  interval_cases i
  · exact pair 14203 10357 (by decide) (by decide) (by decide) inS10357 inS18049
  · exact pair 14204 10289 (by decide) (by decide) (by decide) inS10289 inS18119
  · exact pair 14205 10193 (by decide) (by decide) (by decide) inS10193 inS18217
  · exact pair 14206 10663 (by decide) (by decide) (by decide) inS10663 inS17749
  · exact pair 14207 10607 (by decide) (by decide) (by decide) inS10607 inS17807
  · exact pair 14208 10457 (by decide) (by decide) (by decide) inS10457 inS17959
  · exact pair 14209 12739 (by decide) (by decide) (by decide) inS12739 inS15679
  · exact pair 14210 10433 (by decide) (by decide) (by decide) inS10433 inS17987
  · exact pair 14211 10303 (by decide) (by decide) (by decide) inS10303 inS18119
  · exact pair 14212 11677 (by decide) (by decide) (by decide) inS11677 inS16747

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14213 (i : ℕ) (lo : 14213 ≤ i) (hi : i ≤ 14222) : Row i := by
  interval_cases i
  · exact pair 14213 12653 (by decide) (by decide) (by decide) inS12653 inS15773
  · exact pair 14214 12809 (by decide) (by decide) (by decide) inS12809 inS15619
  · exact pair 14215 10333 (by decide) (by decide) (by decide) inS10333 inS18097
  · exact pair 14216 10343 (by decide) (by decide) (by decide) inS10343 inS18089
  · exact pair 14217 12527 (by decide) (by decide) (by decide) inS12527 inS15907
  · exact pair 14218 11047 (by decide) (by decide) (by decide) inS11047 inS17389
  · exact unusual
  · exact pair 14220 10343 (by decide) (by decide) (by decide) inS10343 inS18097
  · exact pair 14221 13183 (by decide) (by decide) (by decide) inS13183 inS15259
  · exact pair 14222 10457 (by decide) (by decide) (by decide) inS10457 inS17987

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14223 (i : ℕ) (lo : 14223 ≤ i) (hi : i ≤ 14232) : Row i := by
  interval_cases i
  · exact pair 14223 10357 (by decide) (by decide) (by decide) inS10357 inS18089
  · exact pair 14224 11059 (by decide) (by decide) (by decide) inS11059 inS17389
  · exact pair 14225 10613 (by decide) (by decide) (by decide) inS10613 inS17837
  · exact pair 14226 10333 (by decide) (by decide) (by decide) inS10333 inS18119
  · exact pair 14227 10357 (by decide) (by decide) (by decide) inS10357 inS18097
  · exact pair 14228 12107 (by decide) (by decide) (by decide) inS12107 inS16349
  · exact pair 14229 10499 (by decide) (by decide) (by decide) inS10499 inS17959
  · exact pair 14230 10243 (by decide) (by decide) (by decide) inS10243 inS18217
  · exact pair 14231 10343 (by decide) (by decide) (by decide) inS10343 inS18119
  · exact pair 14232 11257 (by decide) (by decide) (by decide) inS11257 inS17207

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14233 (i : ℕ) (lo : 14233 ≤ i) (hi : i ≤ 14242) : Row i := by
  interval_cases i
  · exact pair 14233 10039 (by decide) (by decide) (by decide) inS10039 inS18427
  · exact pair 14234 10889 (by decide) (by decide) (by decide) inS10889 inS17579
  · exact pair 14235 10607 (by decide) (by decide) (by decide) inS10607 inS17863
  · exact pair 14236 10723 (by decide) (by decide) (by decide) inS10723 inS17749
  · exact pair 14237 10487 (by decide) (by decide) (by decide) inS10487 inS17987
  · exact pair 14238 10357 (by decide) (by decide) (by decide) inS10357 inS18119
  · exact pair 14239 12739 (by decide) (by decide) (by decide) inS12739 inS15739
  · exact pair 14240 10433 (by decide) (by decide) (by decide) inS10433 inS18047
  · exact pair 14241 10433 (by decide) (by decide) (by decide) inS10433 inS18049
  · exact pair 14242 9967 (by decide) (by decide) (by decide) inS9967 inS18517

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14243 (i : ℕ) (lo : 14243 ≤ i) (hi : i ≤ 14252) : Row i := by
  interval_cases i
  · exact pair 14243 10499 (by decide) (by decide) (by decide) inS10499 inS17987
  · exact pair 14244 10499 (by decide) (by decide) (by decide) inS10499 inS17989
  · exact pair 14245 11383 (by decide) (by decide) (by decide) inS11383 inS17107
  · exact pair 14246 11399 (by decide) (by decide) (by decide) inS11399 inS17093
  · exact pair 14247 10867 (by decide) (by decide) (by decide) inS10867 inS17627
  · exact pair 14248 10069 (by decide) (by decide) (by decide) inS10069 inS18427
  · exact pair 14249 10709 (by decide) (by decide) (by decide) inS10709 inS17789
  · exact pair 14250 10193 (by decide) (by decide) (by decide) inS10193 inS18307
  · exact pair 14251 10903 (by decide) (by decide) (by decide) inS10903 inS17599
  · exact pair 14252 10457 (by decide) (by decide) (by decide) inS10457 inS18047

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14253 (i : ℕ) (lo : 14253 ≤ i) (hi : i ≤ 14262) : Row i := by
  interval_cases i
  · exact pair 14253 10079 (by decide) (by decide) (by decide) inS10079 inS18427
  · exact pair 14254 12589 (by decide) (by decide) (by decide) inS12589 inS15919
  · exact pair 14255 12413 (by decide) (by decide) (by decide) inS12413 inS16097
  · exact pair 14256 10723 (by decide) (by decide) (by decide) inS10723 inS17789
  · exact pair 14257 11257 (by decide) (by decide) (by decide) inS11257 inS17257
  · exact pair 14258 10529 (by decide) (by decide) (by decide) inS10529 inS17987
  · exact pair 14259 10529 (by decide) (by decide) (by decide) inS10529 inS17989
  · exact pair 14260 10303 (by decide) (by decide) (by decide) inS10303 inS18217
  · exact pair 14261 10433 (by decide) (by decide) (by decide) inS10433 inS18089
  · exact pair 14262 13337 (by decide) (by decide) (by decide) inS13337 inS15187

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14263 (i : ℕ) (lo : 14263 ≤ i) (hi : i ≤ 14272) : Row i := by
  interval_cases i
  · exact pair 14263 10663 (by decide) (by decide) (by decide) inS10663 inS17863
  · exact pair 14264 10739 (by decide) (by decide) (by decide) inS10739 inS17789
  · exact pair 14265 10433 (by decide) (by decide) (by decide) inS10433 inS18097
  · exact pair 14266 12853 (by decide) (by decide) (by decide) inS12853 inS15679
  · exact pair 14267 10487 (by decide) (by decide) (by decide) inS10487 inS18047
  · exact pair 14268 10487 (by decide) (by decide) (by decide) inS10487 inS18049
  · exact pair 14269 12289 (by decide) (by decide) (by decide) inS12289 inS16249
  · exact pair 14270 9923 (by decide) (by decide) (by decide) inS9923 inS18617
  · exact pair 14271 10499 (by decide) (by decide) (by decide) inS10499 inS18043
  · exact pair 14272 12637 (by decide) (by decide) (by decide) inS12637 inS15907

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14273 (i : ℕ) (lo : 14273 ≤ i) (hi : i ≤ 14282) : Row i := by
  interval_cases i
  · exact pair 14273 9929 (by decide) (by decide) (by decide) inS9929 inS18617
  · exact pair 14274 10499 (by decide) (by decide) (by decide) inS10499 inS18049
  · exact pair 14275 10243 (by decide) (by decide) (by decide) inS10243 inS18307
  · exact pair 14276 10433 (by decide) (by decide) (by decide) inS10433 inS18119
  · exact pair 14277 10457 (by decide) (by decide) (by decide) inS10457 inS18097
  · exact pair 14278 10039 (by decide) (by decide) (by decide) inS10039 inS18517
  · exact pair 14279 10979 (by decide) (by decide) (by decide) inS10979 inS17579
  · exact pair 14280 10343 (by decide) (by decide) (by decide) inS10343 inS18217
  · exact pair 14281 10069 (by decide) (by decide) (by decide) inS10069 inS18493
  · exact pair 14282 10937 (by decide) (by decide) (by decide) inS10937 inS17627

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 13983 ≤ i) (hi : i ≤ 14282) : Row i := by
  by_cases hb13983 : i ≤ 13992
  · exact cases13983 i (by omega) hb13983
  by_cases hb13993 : i ≤ 14002
  · exact cases13993 i (by omega) hb13993
  by_cases hb14003 : i ≤ 14012
  · exact cases14003 i (by omega) hb14003
  by_cases hb14013 : i ≤ 14022
  · exact cases14013 i (by omega) hb14013
  by_cases hb14023 : i ≤ 14032
  · exact cases14023 i (by omega) hb14023
  by_cases hb14033 : i ≤ 14042
  · exact cases14033 i (by omega) hb14033
  by_cases hb14043 : i ≤ 14052
  · exact cases14043 i (by omega) hb14043
  by_cases hb14053 : i ≤ 14062
  · exact cases14053 i (by omega) hb14053
  by_cases hb14063 : i ≤ 14072
  · exact cases14063 i (by omega) hb14063
  by_cases hb14073 : i ≤ 14082
  · exact cases14073 i (by omega) hb14073
  by_cases hb14083 : i ≤ 14092
  · exact cases14083 i (by omega) hb14083
  by_cases hb14093 : i ≤ 14102
  · exact cases14093 i (by omega) hb14093
  by_cases hb14103 : i ≤ 14112
  · exact cases14103 i (by omega) hb14103
  by_cases hb14113 : i ≤ 14122
  · exact cases14113 i (by omega) hb14113
  by_cases hb14123 : i ≤ 14132
  · exact cases14123 i (by omega) hb14123
  by_cases hb14133 : i ≤ 14142
  · exact cases14133 i (by omega) hb14133
  by_cases hb14143 : i ≤ 14152
  · exact cases14143 i (by omega) hb14143
  by_cases hb14153 : i ≤ 14162
  · exact cases14153 i (by omega) hb14153
  by_cases hb14163 : i ≤ 14172
  · exact cases14163 i (by omega) hb14163
  by_cases hb14173 : i ≤ 14182
  · exact cases14173 i (by omega) hb14173
  by_cases hb14183 : i ≤ 14192
  · exact cases14183 i (by omega) hb14183
  by_cases hb14193 : i ≤ 14202
  · exact cases14193 i (by omega) hb14193
  by_cases hb14203 : i ≤ 14212
  · exact cases14203 i (by omega) hb14203
  by_cases hb14213 : i ≤ 14222
  · exact cases14213 i (by omega) hb14213
  by_cases hb14223 : i ≤ 14232
  · exact cases14223 i (by omega) hb14223
  by_cases hb14233 : i ≤ 14242
  · exact cases14233 i (by omega) hb14233
  by_cases hb14243 : i ≤ 14252
  · exact cases14243 i (by omega) hb14243
  by_cases hb14253 : i ≤ 14262
  · exact cases14253 i (by omega) hb14253
  by_cases hb14263 : i ≤ 14272
  · exact cases14263 i (by omega) hb14263
  exact cases14273 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a278341_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
