import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Every prime `700 ≤ t < 1277` has a known proper factor of `2 ^ t - 1`, so the hypothesis
that `2 ^ t - 1` is prime fails in each case. -/

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro t ht hlt hto htp hqm _
  exfalso
  rcases (by omega : (700 ≤ t ∧ t < 850) ∨ (850 ≤ t ∧ t < 1000) ∨ (1000 ≤ t ∧ t < 1140) ∨ (1140 ≤ t ∧ t < 1277)) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 796337) (n := 2 ^ 701 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 216868921) (n := 2 ^ 709 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1439) (n := 2 ^ 719 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 17606291711815434037934881872331611670777491166445300472749449436575622328171096762265466521858927) (n := 2 ^ 727 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 694653525743) (n := 2 ^ 733 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 184603056517613273120809) (n := 2 ^ 739 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1487) (n := 2 ^ 743 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 227640245125324450927745881868402667694620457976381782672549806487) (n := 2 ^ 751 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 9815263) (n := 2 ^ 757 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4567) (n := 2 ^ 761 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1591805393) (n := 2 ^ 769 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 6864241) (n := 2 ^ 773 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 9951597611230279) (n := 2 ^ 787 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2006858753) (n := 2 ^ 797 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4148386731260605647525186547488842396461625774241327567978137) (n := 2 ^ 809 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 326023) (n := 2 ^ 811 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 419273207) (n := 2 ^ 821 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1460915248436556406607) (n := 2 ^ 823 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 66161) (n := 2 ^ 827 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 72953) (n := 2 ^ 829 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 26849) (n := 2 ^ 839 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2065711807) (n := 2 ^ 853 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 6857) (n := 2 ^ 857 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 7215601) (n := 2 ^ 859 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8258911) (n := 2 ^ 863 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 35081) (n := 2 ^ 877 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 26431) (n := 2 ^ 881 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8831) (n := 2 ^ 883 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 16173559) (n := 2 ^ 887 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1170031) (n := 2 ^ 907 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1823) (n := 2 ^ 911 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 33554520197234177) (n := 2 ^ 919 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 13007) (n := 2 ^ 929 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 28111) (n := 2 ^ 937 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 7529) (n := 2 ^ 941 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 295130657) (n := 2 ^ 947 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 343081) (n := 2 ^ 953 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 23209) (n := 2 ^ 967 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 23917104973173909566916321016011885041962486321502513) (n := 2 ^ 971 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 867577) (n := 2 ^ 977 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1808226257914551209964473260866417929207023) (n := 2 ^ 983 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8218291649) (n := 2 ^ 991 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 167560816514084819488737767976263150405095191554732902607) (n := 2 ^ 997 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3454817) (n := 2 ^ 1009 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 6079) (n := 2 ^ 1013 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2039) (n := 2 ^ 1019 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 40841) (n := 2 ^ 1021 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2063) (n := 2 ^ 1031 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 196271) (n := 2 ^ 1033 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 5080711) (n := 2 ^ 1039 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 33569) (n := 2 ^ 1049 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3575503) (n := 2 ^ 1051 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 46817226351072265620777670675006972301618979214252832875068976303839400413682313921168154465151768472420980044715745858522803980473207943564433) (n := 2 ^ 1061 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1485761479) (n := 2 ^ 1063 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 17481727674576239) (n := 2 ^ 1069 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10722169) (n := 2 ^ 1087 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 87281) (n := 2 ^ 1091 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 43721) (n := 2 ^ 1093 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 980719) (n := 2 ^ 1097 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2207) (n := 2 ^ 1103 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 30963501968569) (n := 2 ^ 1109 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 53617) (n := 2 ^ 1117 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 777288435261989969) (n := 2 ^ 1123 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 33871) (n := 2 ^ 1129 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 284278475807) (n := 2 ^ 1151 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 267497) (n := 2 ^ 1153 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 848181715001) (n := 2 ^ 1163 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 153606920351) (n := 2 ^ 1171 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4742897) (n := 2 ^ 1181 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 256393) (n := 2 ^ 1187 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 121687) (n := 2 ^ 1193 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 57649) (n := 2 ^ 1201 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 327511) (n := 2 ^ 1213 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1045741327) (n := 2 ^ 1217 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2447) (n := 2 ^ 1223 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 36871) (n := 2 ^ 1229 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 531793) (n := 2 ^ 1231 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2538207129840687799335203259492870476186248896616401346500027311795983) (n := 2 ^ 1237 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 97423) (n := 2 ^ 1249 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 875965965904153) (n := 2 ^ 1259 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
