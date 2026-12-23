import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1
import Mathlib

/-
  Every i with 12001 ≤ i ≤ 12150: some prime r has 2i + r prime.
  The leftover is every i > 12150.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1

private theorem exists_12001 : ∃ r : ℕ, r.Prime ∧ (2 * 12001 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12002 : ∃ r : ℕ, r.Prime ∧ (2 * 12002 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12003 : ∃ r : ℕ, r.Prime ∧ (2 * 12003 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12004 : ∃ r : ℕ, r.Prime ∧ (2 * 12004 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12005 : ∃ r : ℕ, r.Prime ∧ (2 * 12005 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12006 : ∃ r : ℕ, r.Prime ∧ (2 * 12006 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12007 : ∃ r : ℕ, r.Prime ∧ (2 * 12007 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12008 : ∃ r : ℕ, r.Prime ∧ (2 * 12008 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12009 : ∃ r : ℕ, r.Prime ∧ (2 * 12009 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12010 : ∃ r : ℕ, r.Prime ∧ (2 * 12010 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12011 : ∃ r : ℕ, r.Prime ∧ (2 * 12011 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12012 : ∃ r : ℕ, r.Prime ∧ (2 * 12012 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12013 : ∃ r : ℕ, r.Prime ∧ (2 * 12013 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12014 : ∃ r : ℕ, r.Prime ∧ (2 * 12014 + r).Prime :=
  ⟨43, by norm_num, by norm_num⟩
private theorem exists_12015 : ∃ r : ℕ, r.Prime ∧ (2 * 12015 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12016 : ∃ r : ℕ, r.Prime ∧ (2 * 12016 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12017 : ∃ r : ℕ, r.Prime ∧ (2 * 12017 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12018 : ∃ r : ℕ, r.Prime ∧ (2 * 12018 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12019 : ∃ r : ℕ, r.Prime ∧ (2 * 12019 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12020 : ∃ r : ℕ, r.Prime ∧ (2 * 12020 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12021 : ∃ r : ℕ, r.Prime ∧ (2 * 12021 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12022 : ∃ r : ℕ, r.Prime ∧ (2 * 12022 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12023 : ∃ r : ℕ, r.Prime ∧ (2 * 12023 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12024 : ∃ r : ℕ, r.Prime ∧ (2 * 12024 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12025 : ∃ r : ℕ, r.Prime ∧ (2 * 12025 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12026 : ∃ r : ℕ, r.Prime ∧ (2 * 12026 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12027 : ∃ r : ℕ, r.Prime ∧ (2 * 12027 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12028 : ∃ r : ℕ, r.Prime ∧ (2 * 12028 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12029 : ∃ r : ℕ, r.Prime ∧ (2 * 12029 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12030 : ∃ r : ℕ, r.Prime ∧ (2 * 12030 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12031 : ∃ r : ℕ, r.Prime ∧ (2 * 12031 + r).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_12032 : ∃ r : ℕ, r.Prime ∧ (2 * 12032 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12033 : ∃ r : ℕ, r.Prime ∧ (2 * 12033 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12034 : ∃ r : ℕ, r.Prime ∧ (2 * 12034 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12035 : ∃ r : ℕ, r.Prime ∧ (2 * 12035 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12036 : ∃ r : ℕ, r.Prime ∧ (2 * 12036 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12037 : ∃ r : ℕ, r.Prime ∧ (2 * 12037 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12038 : ∃ r : ℕ, r.Prime ∧ (2 * 12038 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12039 : ∃ r : ℕ, r.Prime ∧ (2 * 12039 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12040 : ∃ r : ℕ, r.Prime ∧ (2 * 12040 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12041 : ∃ r : ℕ, r.Prime ∧ (2 * 12041 + r).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_12042 : ∃ r : ℕ, r.Prime ∧ (2 * 12042 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12043 : ∃ r : ℕ, r.Prime ∧ (2 * 12043 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12044 : ∃ r : ℕ, r.Prime ∧ (2 * 12044 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12045 : ∃ r : ℕ, r.Prime ∧ (2 * 12045 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12046 : ∃ r : ℕ, r.Prime ∧ (2 * 12046 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12047 : ∃ r : ℕ, r.Prime ∧ (2 * 12047 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12048 : ∃ r : ℕ, r.Prime ∧ (2 * 12048 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12049 : ∃ r : ℕ, r.Prime ∧ (2 * 12049 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12050 : ∃ r : ℕ, r.Prime ∧ (2 * 12050 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12051 : ∃ r : ℕ, r.Prime ∧ (2 * 12051 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12052 : ∃ r : ℕ, r.Prime ∧ (2 * 12052 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12053 : ∃ r : ℕ, r.Prime ∧ (2 * 12053 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12054 : ∃ r : ℕ, r.Prime ∧ (2 * 12054 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12055 : ∃ r : ℕ, r.Prime ∧ (2 * 12055 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12056 : ∃ r : ℕ, r.Prime ∧ (2 * 12056 + r).Prime :=
  ⟨67, by norm_num, by norm_num⟩
private theorem exists_12057 : ∃ r : ℕ, r.Prime ∧ (2 * 12057 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12058 : ∃ r : ℕ, r.Prime ∧ (2 * 12058 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12059 : ∃ r : ℕ, r.Prime ∧ (2 * 12059 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12060 : ∃ r : ℕ, r.Prime ∧ (2 * 12060 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12061 : ∃ r : ℕ, r.Prime ∧ (2 * 12061 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12062 : ∃ r : ℕ, r.Prime ∧ (2 * 12062 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12063 : ∃ r : ℕ, r.Prime ∧ (2 * 12063 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12064 : ∃ r : ℕ, r.Prime ∧ (2 * 12064 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12065 : ∃ r : ℕ, r.Prime ∧ (2 * 12065 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12066 : ∃ r : ℕ, r.Prime ∧ (2 * 12066 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12067 : ∃ r : ℕ, r.Prime ∧ (2 * 12067 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12068 : ∃ r : ℕ, r.Prime ∧ (2 * 12068 + r).Prime :=
  ⟨43, by norm_num, by norm_num⟩
private theorem exists_12069 : ∃ r : ℕ, r.Prime ∧ (2 * 12069 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12070 : ∃ r : ℕ, r.Prime ∧ (2 * 12070 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12071 : ∃ r : ℕ, r.Prime ∧ (2 * 12071 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12072 : ∃ r : ℕ, r.Prime ∧ (2 * 12072 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12073 : ∃ r : ℕ, r.Prime ∧ (2 * 12073 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12074 : ∃ r : ℕ, r.Prime ∧ (2 * 12074 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12075 : ∃ r : ℕ, r.Prime ∧ (2 * 12075 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12076 : ∃ r : ℕ, r.Prime ∧ (2 * 12076 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_12077 : ∃ r : ℕ, r.Prime ∧ (2 * 12077 + r).Prime :=
  ⟨43, by norm_num, by norm_num⟩
private theorem exists_12078 : ∃ r : ℕ, r.Prime ∧ (2 * 12078 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12079 : ∃ r : ℕ, r.Prime ∧ (2 * 12079 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12080 : ∃ r : ℕ, r.Prime ∧ (2 * 12080 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12081 : ∃ r : ℕ, r.Prime ∧ (2 * 12081 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12082 : ∃ r : ℕ, r.Prime ∧ (2 * 12082 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12083 : ∃ r : ℕ, r.Prime ∧ (2 * 12083 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12084 : ∃ r : ℕ, r.Prime ∧ (2 * 12084 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12085 : ∃ r : ℕ, r.Prime ∧ (2 * 12085 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12086 : ∃ r : ℕ, r.Prime ∧ (2 * 12086 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12087 : ∃ r : ℕ, r.Prime ∧ (2 * 12087 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12088 : ∃ r : ℕ, r.Prime ∧ (2 * 12088 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12089 : ∃ r : ℕ, r.Prime ∧ (2 * 12089 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12090 : ∃ r : ℕ, r.Prime ∧ (2 * 12090 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_12091 : ∃ r : ℕ, r.Prime ∧ (2 * 12091 + r).Prime :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_12092 : ∃ r : ℕ, r.Prime ∧ (2 * 12092 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12093 : ∃ r : ℕ, r.Prime ∧ (2 * 12093 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12094 : ∃ r : ℕ, r.Prime ∧ (2 * 12094 + r).Prime :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_12095 : ∃ r : ℕ, r.Prime ∧ (2 * 12095 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12096 : ∃ r : ℕ, r.Prime ∧ (2 * 12096 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12097 : ∃ r : ℕ, r.Prime ∧ (2 * 12097 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12098 : ∃ r : ℕ, r.Prime ∧ (2 * 12098 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12099 : ∃ r : ℕ, r.Prime ∧ (2 * 12099 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12100 : ∃ r : ℕ, r.Prime ∧ (2 * 12100 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12101 : ∃ r : ℕ, r.Prime ∧ (2 * 12101 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12102 : ∃ r : ℕ, r.Prime ∧ (2 * 12102 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12103 : ∃ r : ℕ, r.Prime ∧ (2 * 12103 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_12104 : ∃ r : ℕ, r.Prime ∧ (2 * 12104 + r).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_12105 : ∃ r : ℕ, r.Prime ∧ (2 * 12105 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12106 : ∃ r : ℕ, r.Prime ∧ (2 * 12106 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12107 : ∃ r : ℕ, r.Prime ∧ (2 * 12107 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12108 : ∃ r : ℕ, r.Prime ∧ (2 * 12108 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12109 : ∃ r : ℕ, r.Prime ∧ (2 * 12109 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12110 : ∃ r : ℕ, r.Prime ∧ (2 * 12110 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12111 : ∃ r : ℕ, r.Prime ∧ (2 * 12111 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12112 : ∃ r : ℕ, r.Prime ∧ (2 * 12112 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12113 : ∃ r : ℕ, r.Prime ∧ (2 * 12113 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12114 : ∃ r : ℕ, r.Prime ∧ (2 * 12114 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12115 : ∃ r : ℕ, r.Prime ∧ (2 * 12115 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_12116 : ∃ r : ℕ, r.Prime ∧ (2 * 12116 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12117 : ∃ r : ℕ, r.Prime ∧ (2 * 12117 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12118 : ∃ r : ℕ, r.Prime ∧ (2 * 12118 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12119 : ∃ r : ℕ, r.Prime ∧ (2 * 12119 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12120 : ∃ r : ℕ, r.Prime ∧ (2 * 12120 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12121 : ∃ r : ℕ, r.Prime ∧ (2 * 12121 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12122 : ∃ r : ℕ, r.Prime ∧ (2 * 12122 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12123 : ∃ r : ℕ, r.Prime ∧ (2 * 12123 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12124 : ∃ r : ℕ, r.Prime ∧ (2 * 12124 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12125 : ∃ r : ℕ, r.Prime ∧ (2 * 12125 + r).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_12126 : ∃ r : ℕ, r.Prime ∧ (2 * 12126 + r).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_12127 : ∃ r : ℕ, r.Prime ∧ (2 * 12127 + r).Prime :=
  ⟨83, by norm_num, by norm_num⟩
private theorem exists_12128 : ∃ r : ℕ, r.Prime ∧ (2 * 12128 + r).Prime :=
  ⟨61, by norm_num, by norm_num⟩
private theorem exists_12129 : ∃ r : ℕ, r.Prime ∧ (2 * 12129 + r).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_12130 : ∃ r : ℕ, r.Prime ∧ (2 * 12130 + r).Prime :=
  ⟨113, by norm_num, by norm_num⟩
private theorem exists_12131 : ∃ r : ℕ, r.Prime ∧ (2 * 12131 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12132 : ∃ r : ℕ, r.Prime ∧ (2 * 12132 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_12133 : ∃ r : ℕ, r.Prime ∧ (2 * 12133 + r).Prime :=
  ⟨71, by norm_num, by norm_num⟩
private theorem exists_12134 : ∃ r : ℕ, r.Prime ∧ (2 * 12134 + r).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_12135 : ∃ r : ℕ, r.Prime ∧ (2 * 12135 + r).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_12136 : ∃ r : ℕ, r.Prime ∧ (2 * 12136 + r).Prime :=
  ⟨101, by norm_num, by norm_num⟩
private theorem exists_12137 : ∃ r : ℕ, r.Prime ∧ (2 * 12137 + r).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_12138 : ∃ r : ℕ, r.Prime ∧ (2 * 12138 + r).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_12139 : ∃ r : ℕ, r.Prime ∧ (2 * 12139 + r).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_12140 : ∃ r : ℕ, r.Prime ∧ (2 * 12140 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12141 : ∃ r : ℕ, r.Prime ∧ (2 * 12141 + r).Prime :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_12142 : ∃ r : ℕ, r.Prime ∧ (2 * 12142 + r).Prime :=
  ⟨53, by norm_num, by norm_num⟩
private theorem exists_12143 : ∃ r : ℕ, r.Prime ∧ (2 * 12143 + r).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_12144 : ∃ r : ℕ, r.Prime ∧ (2 * 12144 + r).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_12145 : ∃ r : ℕ, r.Prime ∧ (2 * 12145 + r).Prime :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_12146 : ∃ r : ℕ, r.Prime ∧ (2 * 12146 + r).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_12147 : ∃ r : ℕ, r.Prime ∧ (2 * 12147 + r).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_12148 : ∃ r : ℕ, r.Prime ∧ (2 * 12148 + r).Prime :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_12149 : ∃ r : ℕ, r.Prime ∧ (2 * 12149 + r).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_12150 : ∃ r : ℕ, r.Prime ∧ (2 * 12150 + r).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_block_12001_12020 (i : ℕ) (hlo : 12001 ≤ i) (hhi : i ≤ 12020) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12001
  · exact exists_12002
  · exact exists_12003
  · exact exists_12004
  · exact exists_12005
  · exact exists_12006
  · exact exists_12007
  · exact exists_12008
  · exact exists_12009
  · exact exists_12010
  · exact exists_12011
  · exact exists_12012
  · exact exists_12013
  · exact exists_12014
  · exact exists_12015
  · exact exists_12016
  · exact exists_12017
  · exact exists_12018
  · exact exists_12019
  · exact exists_12020
private theorem exists_block_12021_12040 (i : ℕ) (hlo : 12021 ≤ i) (hhi : i ≤ 12040) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12021
  · exact exists_12022
  · exact exists_12023
  · exact exists_12024
  · exact exists_12025
  · exact exists_12026
  · exact exists_12027
  · exact exists_12028
  · exact exists_12029
  · exact exists_12030
  · exact exists_12031
  · exact exists_12032
  · exact exists_12033
  · exact exists_12034
  · exact exists_12035
  · exact exists_12036
  · exact exists_12037
  · exact exists_12038
  · exact exists_12039
  · exact exists_12040
private theorem exists_block_12041_12060 (i : ℕ) (hlo : 12041 ≤ i) (hhi : i ≤ 12060) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12041
  · exact exists_12042
  · exact exists_12043
  · exact exists_12044
  · exact exists_12045
  · exact exists_12046
  · exact exists_12047
  · exact exists_12048
  · exact exists_12049
  · exact exists_12050
  · exact exists_12051
  · exact exists_12052
  · exact exists_12053
  · exact exists_12054
  · exact exists_12055
  · exact exists_12056
  · exact exists_12057
  · exact exists_12058
  · exact exists_12059
  · exact exists_12060
private theorem exists_block_12061_12080 (i : ℕ) (hlo : 12061 ≤ i) (hhi : i ≤ 12080) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12061
  · exact exists_12062
  · exact exists_12063
  · exact exists_12064
  · exact exists_12065
  · exact exists_12066
  · exact exists_12067
  · exact exists_12068
  · exact exists_12069
  · exact exists_12070
  · exact exists_12071
  · exact exists_12072
  · exact exists_12073
  · exact exists_12074
  · exact exists_12075
  · exact exists_12076
  · exact exists_12077
  · exact exists_12078
  · exact exists_12079
  · exact exists_12080
private theorem exists_block_12081_12100 (i : ℕ) (hlo : 12081 ≤ i) (hhi : i ≤ 12100) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12081
  · exact exists_12082
  · exact exists_12083
  · exact exists_12084
  · exact exists_12085
  · exact exists_12086
  · exact exists_12087
  · exact exists_12088
  · exact exists_12089
  · exact exists_12090
  · exact exists_12091
  · exact exists_12092
  · exact exists_12093
  · exact exists_12094
  · exact exists_12095
  · exact exists_12096
  · exact exists_12097
  · exact exists_12098
  · exact exists_12099
  · exact exists_12100
private theorem exists_block_12101_12120 (i : ℕ) (hlo : 12101 ≤ i) (hhi : i ≤ 12120) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12101
  · exact exists_12102
  · exact exists_12103
  · exact exists_12104
  · exact exists_12105
  · exact exists_12106
  · exact exists_12107
  · exact exists_12108
  · exact exists_12109
  · exact exists_12110
  · exact exists_12111
  · exact exists_12112
  · exact exists_12113
  · exact exists_12114
  · exact exists_12115
  · exact exists_12116
  · exact exists_12117
  · exact exists_12118
  · exact exists_12119
  · exact exists_12120
private theorem exists_block_12121_12140 (i : ℕ) (hlo : 12121 ≤ i) (hhi : i ≤ 12140) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12121
  · exact exists_12122
  · exact exists_12123
  · exact exists_12124
  · exact exists_12125
  · exact exists_12126
  · exact exists_12127
  · exact exists_12128
  · exact exists_12129
  · exact exists_12130
  · exact exists_12131
  · exact exists_12132
  · exact exists_12133
  · exact exists_12134
  · exact exists_12135
  · exact exists_12136
  · exact exists_12137
  · exact exists_12138
  · exact exists_12139
  · exact exists_12140
private theorem exists_block_12141_12150 (i : ℕ) (hlo : 12141 ≤ i) (hhi : i ≤ 12150) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact exists_12141
  · exact exists_12142
  · exact exists_12143
  · exact exists_12144
  · exact exists_12145
  · exact exists_12146
  · exact exists_12147
  · exact exists_12148
  · exact exists_12149
  · exact exists_12150

private theorem exists_of_range (i : ℕ) (hn : 12000 < i) (hN : i ≤ 12150) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  rcases Nat.lt_or_ge i 12021 with h12021 | h12021
  · exact exists_block_12001_12020 i (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h12021)
  rcases Nat.lt_or_ge i 12041 with h12041 | h12041
  · exact exists_block_12021_12040 i h12021 (Nat.lt_succ_iff.mp h12041)
  rcases Nat.lt_or_ge i 12061 with h12061 | h12061
  · exact exists_block_12041_12060 i h12041 (Nat.lt_succ_iff.mp h12061)
  rcases Nat.lt_or_ge i 12081 with h12081 | h12081
  · exact exists_block_12061_12080 i h12061 (Nat.lt_succ_iff.mp h12081)
  rcases Nat.lt_or_ge i 12101 with h12101 | h12101
  · exact exists_block_12081_12100 i h12081 (Nat.lt_succ_iff.mp h12101)
  rcases Nat.lt_or_ge i 12121 with h12121 | h12121
  · exact exists_block_12101_12120 i h12101 (Nat.lt_succ_iff.mp h12121)
  rcases Nat.lt_or_ge i 12141 with h12141 | h12141
  · exact exists_block_12121_12140 i h12121 (Nat.lt_succ_iff.mp h12141)
  exact exists_block_12141_12150 i h12141 hN

def H1 : Prop :=
  ∀ i : ℕ, 12000 < i → i ≤ 12150 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

def H2 : Prop :=
  ∀ i : ℕ, 12150 < i → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

theorem H1_holds : H1 := by
  intro i hn hN
  exact exists_of_range i hn hN

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 i hl
  rcases Nat.lt_or_ge 12150 i with h | h
  · exact h2 i h
  · exact h1 i hl h

end OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1
