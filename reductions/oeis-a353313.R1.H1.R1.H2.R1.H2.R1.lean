import OMAReductions.R_oeis_a353313_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H2.R1 at n = 1087 (cases in [938, 1087]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_938 (hr : 938 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 938 ∧ step^[p] (step^[t] 938) = step^[t] 938 :=
  absurd hr (by decide)
private theorem exists_939 (hr : 939 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 939 ∧ step^[p] (step^[t] 939) = step^[t] 939 :=
  absurd hr (by decide)
private theorem exists_940 (hr : 940 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 940 ∧ step^[p] (step^[t] 940) = step^[t] 940 :=
  absurd hr (by decide)
private theorem exists_941 (hr : 941 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 941 ∧ step^[p] (step^[t] 941) = step^[t] 941 :=
  absurd hr (by decide)
private theorem exists_942 (hr : 942 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 942 ∧ step^[p] (step^[t] 942) = step^[t] 942 :=
  absurd hr (by decide)
private theorem exists_943 (hr : 943 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 943 ∧ step^[p] (step^[t] 943) = step^[t] 943 :=
  absurd hr (by decide)
private theorem exists_944 (hr : 944 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 944 ∧ step^[p] (step^[t] 944) = step^[t] 944 :=
  absurd hr (by decide)
private theorem exists_945 (hr : 945 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 945 ∧ step^[p] (step^[t] 945) = step^[t] 945 :=
  absurd hr (by decide)
private theorem exists_946 (hr : 946 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 946 ∧ step^[p] (step^[t] 946) = step^[t] 946 :=
  absurd hr (by decide)
private theorem exists_947 (hr : 947 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 947 ∧ step^[p] (step^[t] 947) = step^[t] 947 :=
  absurd hr (by decide)
private theorem exists_948 (hr : 948 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 948 ∧ step^[p] (step^[t] 948) = step^[t] 948 :=
  absurd hr (by decide)
private theorem exists_949 (hr : 949 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 949 ∧ step^[p] (step^[t] 949) = step^[t] 949 :=
  absurd hr (by decide)
private theorem exists_950 (hr : 950 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 950 ∧ step^[p] (step^[t] 950) = step^[t] 950 :=
  absurd hr (by decide)
private theorem exists_951 (hr : 951 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 951 ∧ step^[p] (step^[t] 951) = step^[t] 951 :=
  absurd hr (by decide)
private theorem exists_952 (hr : 952 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 952 ∧ step^[p] (step^[t] 952) = step^[t] 952 :=
  absurd hr (by decide)
private theorem exists_953 (hr : 953 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 953 ∧ step^[p] (step^[t] 953) = step^[t] 953 :=
  absurd hr (by decide)
private theorem exists_954 (hr : 954 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 954 ∧ step^[p] (step^[t] 954) = step^[t] 954 :=
  absurd hr (by decide)
private theorem exists_955 (hr : 955 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 955 ∧ step^[p] (step^[t] 955) = step^[t] 955 :=
  absurd hr (by decide)
private theorem exists_956 (hr : 956 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 956 ∧ step^[p] (step^[t] 956) = step^[t] 956 :=
  absurd hr (by decide)
private theorem exists_957 (hr : 957 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 957 ∧ step^[p] (step^[t] 957) = step^[t] 957 :=
  absurd hr (by decide)
private theorem exists_958 (hr : 958 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 958 ∧ step^[p] (step^[t] 958) = step^[t] 958 :=
  absurd hr (by decide)
private theorem exists_959 (hr : 959 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 959 ∧ step^[p] (step^[t] 959) = step^[t] 959 :=
  absurd hr (by decide)
private theorem exists_960 (hr : 960 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 960 ∧ step^[p] (step^[t] 960) = step^[t] 960 :=
  absurd hr (by decide)
private theorem exists_961 (hr : 961 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 961 ∧ step^[p] (step^[t] 961) = step^[t] 961 :=
  absurd hr (by decide)
private theorem exists_962 (hr : 962 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 962 ∧ step^[p] (step^[t] 962) = step^[t] 962 :=
  absurd hr (by decide)
private theorem exists_963 (hr : 963 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 963 ∧ step^[p] (step^[t] 963) = step^[t] 963 :=
  absurd hr (by decide)
private theorem exists_964 (hr : 964 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 964 ∧ step^[p] (step^[t] 964) = step^[t] 964 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 964 = 3295) (by decide : step^[15] 3295 = 56185)) (step_trans (by decide : step^[15] 56185 = 4780450) (by decide : step^[15] 4780450 = 81337410))) (step_trans (step_trans (by decide : step^[15] 81337410 = 55356910) (by decide : step^[15] 55356910 = 4709373299)) (step_trans (by decide : step^[15] 4709373299 = 3205120349) (by decide : step^[15] 3205120349 = 2181351075)))) (step_trans (step_trans (step_trans (by decide : step^[15] 2181351075 = 1484590903) (by decide : step^[15] 1484590903 = 5051938150)) (step_trans (by decide : step^[15] 5051938150 = 687652845) (by decide : step^[15] 687652845 = 468004991))) (step_trans (step_trans (by decide : step^[15] 468004991 = 7962908409) (by decide : step^[15] 7962908409 = 5419421685)) (step_trans (by decide : step^[15] 5419421685 = 737673476) (by decide : step^[15] 737673476 = 12551204450))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12551204450 = 42710694285) (by decide : step^[15] 42710694285 = 145340904444)) (step_trans (by decide : step^[15] 145340904444 = 98916577450) (by decide : step^[15] 98916577450 = 336604802619))) (step_trans (step_trans (by decide : step^[15] 336604802619 = 9163502915) (by decide : step^[15] 9163502915 = 31182630590)) (step_trans (by decide : step^[15] 31182630590 = 169778999) (by decide : step^[15] 169778999 = 72217959919)))) (step_trans (step_trans (step_trans (by decide : step^[15] 72217959919 = 245751650284) (by decide : step^[15] 245751650284 = 4181361095960)) (step_trans (by decide : step^[15] 4181361095960 = 569152820535) (by decide : step^[15] 569152820535 = 15494233851))) (step_trans (step_trans (by decide : step^[15] 15494233851 = 52725576294) (by decide : step^[15] 52725576294 = 1435365660)) (step_trans (by decide : step^[15] 1435365660 = 4884428809) (by decide : step^[15] 4884428809 = 664852040)))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 664852040 = 18099494) (by decide : step^[15] 18099494 = 61591085)) (step_trans (by decide : step^[15] 61591085 = 41917875) (by decide : step^[15] 41917875 = 28528625))) (step_trans (step_trans (by decide : step^[15] 28528625 = 155330) (by decide : step^[15] 155330 = 528645)) (step_trans (by decide : step^[15] 528645 = 2880) (by decide : step^[15] 2880 = 409)))) (step_trans (step_trans (by decide : step^[15] 409 = 1560) (by decide : step^[15] 1560 = 5341)) (step_trans (by decide : step^[15] 5341 = 18228) (by decide : step^[14] 18228 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_965 (hr : 965 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 965 ∧ step^[p] (step^[t] 965) = step^[t] 965 :=
  absurd hr (by decide)
private theorem exists_966 (hr : 966 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 966 ∧ step^[p] (step^[t] 966) = step^[t] 966 :=
  absurd hr (by decide)
private theorem exists_967 (hr : 967 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 967 ∧ step^[p] (step^[t] 967) = step^[t] 967 :=
  absurd hr (by decide)
private theorem exists_968 (hr : 968 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 968 ∧ step^[p] (step^[t] 968) = step^[t] 968 :=
  absurd hr (by decide)
private theorem exists_969 (hr : 969 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 969 ∧ step^[p] (step^[t] 969) = step^[t] 969 :=
  absurd hr (by decide)
private theorem exists_970 (hr : 970 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 970 ∧ step^[p] (step^[t] 970) = step^[t] 970 :=
  absurd hr (by decide)
private theorem exists_971 (hr : 971 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 971 ∧ step^[p] (step^[t] 971) = step^[t] 971 :=
  absurd hr (by decide)
private theorem exists_972 (hr : 972 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 972 ∧ step^[p] (step^[t] 972) = step^[t] 972 :=
  absurd hr (by decide)
private theorem exists_973 (hr : 973 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 973 ∧ step^[p] (step^[t] 973) = step^[t] 973 :=
  absurd hr (by decide)
private theorem exists_974 (hr : 974 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 974 ∧ step^[p] (step^[t] 974) = step^[t] 974 :=
  absurd hr (by decide)
private theorem exists_975 (hr : 975 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 975 ∧ step^[p] (step^[t] 975) = step^[t] 975 :=
  absurd hr (by decide)
private theorem exists_976 (hr : 976 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 976 ∧ step^[p] (step^[t] 976) = step^[t] 976 :=
  absurd hr (by decide)
private theorem exists_977 (hr : 977 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 977 ∧ step^[p] (step^[t] 977) = step^[t] 977 :=
  absurd hr (by decide)
private theorem exists_978 (hr : 978 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 978 ∧ step^[p] (step^[t] 978) = step^[t] 978 :=
  absurd hr (by decide)
private theorem exists_979 (hr : 979 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 979 ∧ step^[p] (step^[t] 979) = step^[t] 979 :=
  absurd hr (by decide)
private theorem exists_980 (hr : 980 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 980 ∧ step^[p] (step^[t] 980) = step^[t] 980 :=
  absurd hr (by decide)
private theorem exists_981 (hr : 981 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 981 ∧ step^[p] (step^[t] 981) = step^[t] 981 :=
  absurd hr (by decide)
private theorem exists_982 (hr : 982 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 982 ∧ step^[p] (step^[t] 982) = step^[t] 982 :=
  absurd hr (by decide)
private theorem exists_983 (hr : 983 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 983 ∧ step^[p] (step^[t] 983) = step^[t] 983 :=
  absurd hr (by decide)
private theorem exists_984 (hr : 984 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 984 ∧ step^[p] (step^[t] 984) = step^[t] 984 :=
  absurd hr (by decide)
private theorem exists_985 (hr : 985 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 985 ∧ step^[p] (step^[t] 985) = step^[t] 985 :=
  absurd hr (by decide)
private theorem exists_986 (hr : 986 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 986 ∧ step^[p] (step^[t] 986) = step^[t] 986 :=
  absurd hr (by decide)
private theorem exists_987 (hr : 987 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 987 ∧ step^[p] (step^[t] 987) = step^[t] 987 :=
  absurd hr (by decide)
private theorem exists_988 (hr : 988 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 988 ∧ step^[p] (step^[t] 988) = step^[t] 988 :=
  absurd hr (by decide)
private theorem exists_989 (hr : 989 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 989 ∧ step^[p] (step^[t] 989) = step^[t] 989 :=
  absurd hr (by decide)
private theorem exists_990 (hr : 990 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 990 ∧ step^[p] (step^[t] 990) = step^[t] 990 :=
  absurd hr (by decide)
private theorem exists_991 (hr : 991 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 991 ∧ step^[p] (step^[t] 991) = step^[t] 991 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 991 = 16923) (by decide : step^[15] 16923 = 2310)) (step_trans (by decide : step^[15] 2310 = 319) (by decide : step^[15] 319 = 223))) (step_trans (step_trans (by decide : step^[15] 223 = 810) (by decide : step^[15] 810 = 3685)) (by decide : step^[1] 3685 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_992 (hr : 992 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 992 ∧ step^[p] (step^[t] 992) = step^[t] 992 :=
  absurd hr (by decide)
private theorem exists_993 (hr : 993 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 993 ∧ step^[p] (step^[t] 993) = step^[t] 993 :=
  absurd hr (by decide)
private theorem exists_994 (hr : 994 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 994 ∧ step^[p] (step^[t] 994) = step^[t] 994 :=
  absurd hr (by decide)
private theorem exists_995 (hr : 995 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 995 ∧ step^[p] (step^[t] 995) = step^[t] 995 :=
  absurd hr (by decide)
private theorem exists_996 (hr : 996 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 996 ∧ step^[p] (step^[t] 996) = step^[t] 996 :=
  absurd hr (by decide)
private theorem exists_997 (hr : 997 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 997 ∧ step^[p] (step^[t] 997) = step^[t] 997 :=
  absurd hr (by decide)
private theorem exists_998 (hr : 998 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 998 ∧ step^[p] (step^[t] 998) = step^[t] 998 :=
  absurd hr (by decide)
private theorem exists_999 (hr : 999 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 999 ∧ step^[p] (step^[t] 999) = step^[t] 999 :=
  absurd hr (by decide)
private theorem exists_1000 (hr : 1000 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1000 ∧ step^[p] (step^[t] 1000) = step^[t] 1000 :=
  absurd hr (by decide)
private theorem exists_1001 (hr : 1001 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1001 ∧ step^[p] (step^[t] 1001) = step^[t] 1001 :=
  absurd hr (by decide)
private theorem exists_1002 (hr : 1002 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1002 ∧ step^[p] (step^[t] 1002) = step^[t] 1002 :=
  absurd hr (by decide)
private theorem exists_1003 (hr : 1003 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1003 ∧ step^[p] (step^[t] 1003) = step^[t] 1003 :=
  absurd hr (by decide)
private theorem exists_1004 (hr : 1004 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1004 ∧ step^[p] (step^[t] 1004) = step^[t] 1004 :=
  absurd hr (by decide)
private theorem exists_1005 (hr : 1005 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1005 ∧ step^[p] (step^[t] 1005) = step^[t] 1005 :=
  absurd hr (by decide)
private theorem exists_1006 (hr : 1006 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1006 ∧ step^[p] (step^[t] 1006) = step^[t] 1006 :=
  absurd hr (by decide)
private theorem exists_1007 (hr : 1007 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1007 ∧ step^[p] (step^[t] 1007) = step^[t] 1007 :=
  absurd hr (by decide)
private theorem exists_1008 (hr : 1008 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1008 ∧ step^[p] (step^[t] 1008) = step^[t] 1008 :=
  absurd hr (by decide)
private theorem exists_1009 (hr : 1009 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1009 ∧ step^[p] (step^[t] 1009) = step^[t] 1009 :=
  absurd hr (by decide)
private theorem exists_1010 (hr : 1010 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1010 ∧ step^[p] (step^[t] 1010) = step^[t] 1010 :=
  absurd hr (by decide)
private theorem exists_1011 (hr : 1011 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1011 ∧ step^[p] (step^[t] 1011) = step^[t] 1011 :=
  absurd hr (by decide)
private theorem exists_1012 (hr : 1012 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1012 ∧ step^[p] (step^[t] 1012) = step^[t] 1012 :=
  absurd hr (by decide)
private theorem exists_1013 (hr : 1013 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1013 ∧ step^[p] (step^[t] 1013) = step^[t] 1013 :=
  absurd hr (by decide)
private theorem exists_1014 (hr : 1014 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1014 ∧ step^[p] (step^[t] 1014) = step^[t] 1014 :=
  absurd hr (by decide)
private theorem exists_1015 (hr : 1015 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1015 ∧ step^[p] (step^[t] 1015) = step^[t] 1015 :=
  absurd hr (by decide)
private theorem exists_1016 (hr : 1016 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1016 ∧ step^[p] (step^[t] 1016) = step^[t] 1016 :=
  absurd hr (by decide)
private theorem exists_1017 (hr : 1017 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1017 ∧ step^[p] (step^[t] 1017) = step^[t] 1017 :=
  absurd hr (by decide)
private theorem exists_1018 (hr : 1018 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1018 ∧ step^[p] (step^[t] 1018) = step^[t] 1018 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1018 = 30) (by decide : step^[13] 30 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1019 (hr : 1019 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1019 ∧ step^[p] (step^[t] 1019) = step^[t] 1019 :=
  absurd hr (by decide)
private theorem exists_1020 (hr : 1020 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1020 ∧ step^[p] (step^[t] 1020) = step^[t] 1020 :=
  absurd hr (by decide)
private theorem exists_1021 (hr : 1021 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1021 ∧ step^[p] (step^[t] 1021) = step^[t] 1021 :=
  absurd hr (by decide)
private theorem exists_1022 (hr : 1022 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1022 ∧ step^[p] (step^[t] 1022) = step^[t] 1022 :=
  absurd hr (by decide)
private theorem exists_1023 (hr : 1023 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1023 ∧ step^[p] (step^[t] 1023) = step^[t] 1023 :=
  absurd hr (by decide)
private theorem exists_1024 (hr : 1024 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1024 ∧ step^[p] (step^[t] 1024) = step^[t] 1024 :=
  absurd hr (by decide)
private theorem exists_1025 (hr : 1025 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1025 ∧ step^[p] (step^[t] 1025) = step^[t] 1025 :=
  absurd hr (by decide)
private theorem exists_1026 (hr : 1026 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1026 ∧ step^[p] (step^[t] 1026) = step^[t] 1026 :=
  absurd hr (by decide)
private theorem exists_1027 (hr : 1027 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1027 ∧ step^[p] (step^[t] 1027) = step^[t] 1027 :=
  absurd hr (by decide)
private theorem exists_1028 (hr : 1028 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1028 ∧ step^[p] (step^[t] 1028) = step^[t] 1028 :=
  absurd hr (by decide)
private theorem exists_1029 (hr : 1029 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1029 ∧ step^[p] (step^[t] 1029) = step^[t] 1029 :=
  absurd hr (by decide)
private theorem exists_1030 (hr : 1030 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1030 ∧ step^[p] (step^[t] 1030) = step^[t] 1030 :=
  absurd hr (by decide)
private theorem exists_1031 (hr : 1031 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1031 ∧ step^[p] (step^[t] 1031) = step^[t] 1031 :=
  absurd hr (by decide)
private theorem exists_1032 (hr : 1032 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1032 ∧ step^[p] (step^[t] 1032) = step^[t] 1032 :=
  absurd hr (by decide)
private theorem exists_1033 (hr : 1033 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1033 ∧ step^[p] (step^[t] 1033) = step^[t] 1033 :=
  absurd hr (by decide)
private theorem exists_1034 (hr : 1034 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1034 ∧ step^[p] (step^[t] 1034) = step^[t] 1034 :=
  absurd hr (by decide)
private theorem exists_1035 (hr : 1035 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1035 ∧ step^[p] (step^[t] 1035) = step^[t] 1035 :=
  absurd hr (by decide)
private theorem exists_1036 (hr : 1036 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1036 ∧ step^[p] (step^[t] 1036) = step^[t] 1036 :=
  absurd hr (by decide)
private theorem exists_1037 (hr : 1037 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1037 ∧ step^[p] (step^[t] 1037) = step^[t] 1037 :=
  absurd hr (by decide)
private theorem exists_1038 (hr : 1038 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1038 ∧ step^[p] (step^[t] 1038) = step^[t] 1038 :=
  absurd hr (by decide)
private theorem exists_1039 (hr : 1039 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1039 ∧ step^[p] (step^[t] 1039) = step^[t] 1039 :=
  absurd hr (by decide)
private theorem exists_1040 (hr : 1040 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1040 ∧ step^[p] (step^[t] 1040) = step^[t] 1040 :=
  absurd hr (by decide)
private theorem exists_1041 (hr : 1041 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1041 ∧ step^[p] (step^[t] 1041) = step^[t] 1041 :=
  absurd hr (by decide)
private theorem exists_1042 (hr : 1042 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1042 ∧ step^[p] (step^[t] 1042) = step^[t] 1042 :=
  absurd hr (by decide)
private theorem exists_1043 (hr : 1043 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1043 ∧ step^[p] (step^[t] 1043) = step^[t] 1043 :=
  absurd hr (by decide)
private theorem exists_1044 (hr : 1044 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1044 ∧ step^[p] (step^[t] 1044) = step^[t] 1044 :=
  absurd hr (by decide)
private theorem exists_1045 (hr : 1045 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1045 ∧ step^[p] (step^[t] 1045) = step^[t] 1045 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1045 = 719) (by decide : step^[15] 719 = 519)) (step_trans (by decide : step^[15] 519 = 475) (by decide : step^[5] 475 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1046 (hr : 1046 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1046 ∧ step^[p] (step^[t] 1046) = step^[t] 1046 :=
  absurd hr (by decide)
private theorem exists_1047 (hr : 1047 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1047 ∧ step^[p] (step^[t] 1047) = step^[t] 1047 :=
  absurd hr (by decide)
private theorem exists_1048 (hr : 1048 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1048 ∧ step^[p] (step^[t] 1048) = step^[t] 1048 :=
  absurd hr (by decide)
private theorem exists_1049 (hr : 1049 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1049 ∧ step^[p] (step^[t] 1049) = step^[t] 1049 :=
  absurd hr (by decide)
private theorem exists_1050 (hr : 1050 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1050 ∧ step^[p] (step^[t] 1050) = step^[t] 1050 :=
  absurd hr (by decide)
private theorem exists_1051 (hr : 1051 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1051 ∧ step^[p] (step^[t] 1051) = step^[t] 1051 :=
  absurd hr (by decide)
private theorem exists_1052 (hr : 1052 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1052 ∧ step^[p] (step^[t] 1052) = step^[t] 1052 :=
  absurd hr (by decide)
private theorem exists_1053 (hr : 1053 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1053 ∧ step^[p] (step^[t] 1053) = step^[t] 1053 :=
  absurd hr (by decide)
private theorem exists_1054 (hr : 1054 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1054 ∧ step^[p] (step^[t] 1054) = step^[t] 1054 :=
  absurd hr (by decide)
private theorem exists_1055 (hr : 1055 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1055 ∧ step^[p] (step^[t] 1055) = step^[t] 1055 :=
  absurd hr (by decide)
private theorem exists_1056 (hr : 1056 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1056 ∧ step^[p] (step^[t] 1056) = step^[t] 1056 :=
  absurd hr (by decide)
private theorem exists_1057 (hr : 1057 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1057 ∧ step^[p] (step^[t] 1057) = step^[t] 1057 :=
  absurd hr (by decide)
private theorem exists_1058 (hr : 1058 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1058 ∧ step^[p] (step^[t] 1058) = step^[t] 1058 :=
  absurd hr (by decide)
private theorem exists_1059 (hr : 1059 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1059 ∧ step^[p] (step^[t] 1059) = step^[t] 1059 :=
  absurd hr (by decide)
private theorem exists_1060 (hr : 1060 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1060 ∧ step^[p] (step^[t] 1060) = step^[t] 1060 :=
  absurd hr (by decide)
private theorem exists_1061 (hr : 1061 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1061 ∧ step^[p] (step^[t] 1061) = step^[t] 1061 :=
  absurd hr (by decide)
private theorem exists_1062 (hr : 1062 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1062 ∧ step^[p] (step^[t] 1062) = step^[t] 1062 :=
  absurd hr (by decide)
private theorem exists_1063 (hr : 1063 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1063 ∧ step^[p] (step^[t] 1063) = step^[t] 1063 :=
  absurd hr (by decide)
private theorem exists_1064 (hr : 1064 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1064 ∧ step^[p] (step^[t] 1064) = step^[t] 1064 :=
  absurd hr (by decide)
private theorem exists_1065 (hr : 1065 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1065 ∧ step^[p] (step^[t] 1065) = step^[t] 1065 :=
  absurd hr (by decide)
private theorem exists_1066 (hr : 1066 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1066 ∧ step^[p] (step^[t] 1066) = step^[t] 1066 :=
  absurd hr (by decide)
private theorem exists_1067 (hr : 1067 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1067 ∧ step^[p] (step^[t] 1067) = step^[t] 1067 :=
  absurd hr (by decide)
private theorem exists_1068 (hr : 1068 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1068 ∧ step^[p] (step^[t] 1068) = step^[t] 1068 :=
  absurd hr (by decide)
private theorem exists_1069 (hr : 1069 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1069 ∧ step^[p] (step^[t] 1069) = step^[t] 1069 :=
  absurd hr (by decide)
private theorem exists_1070 (hr : 1070 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1070 ∧ step^[p] (step^[t] 1070) = step^[t] 1070 :=
  absurd hr (by decide)
private theorem exists_1071 (hr : 1071 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1071 ∧ step^[p] (step^[t] 1071) = step^[t] 1071 :=
  absurd hr (by decide)
private theorem exists_1072 (hr : 1072 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1072 ∧ step^[p] (step^[t] 1072) = step^[t] 1072 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1072 = 457460) (by decide : step^[15] 457460 = 7783850)) (step_trans (by decide : step^[15] 7783850 = 1059519) (by decide : step^[15] 1059519 = 28853))) (step_trans (step_trans (by decide : step^[15] 28853 = 98210) (by decide : step^[15] 98210 = 1671050)) (step_trans (by decide : step^[15] 1671050 = 45492) (by decide : step^[15] 45492 = 50)))) (by decide : step^[2] 50 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1073 (hr : 1073 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1073 ∧ step^[p] (step^[t] 1073) = step^[t] 1073 :=
  absurd hr (by decide)
private theorem exists_1074 (hr : 1074 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1074 ∧ step^[p] (step^[t] 1074) = step^[t] 1074 :=
  absurd hr (by decide)
private theorem exists_1075 (hr : 1075 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1075 ∧ step^[p] (step^[t] 1075) = step^[t] 1075 :=
  absurd hr (by decide)
private theorem exists_1076 (hr : 1076 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1076 ∧ step^[p] (step^[t] 1076) = step^[t] 1076 :=
  absurd hr (by decide)
private theorem exists_1077 (hr : 1077 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1077 ∧ step^[p] (step^[t] 1077) = step^[t] 1077 :=
  absurd hr (by decide)
private theorem exists_1078 (hr : 1078 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1078 ∧ step^[p] (step^[t] 1078) = step^[t] 1078 :=
  absurd hr (by decide)
private theorem exists_1079 (hr : 1079 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1079 ∧ step^[p] (step^[t] 1079) = step^[t] 1079 :=
  absurd hr (by decide)
private theorem exists_1080 (hr : 1080 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1080 ∧ step^[p] (step^[t] 1080) = step^[t] 1080 :=
  absurd hr (by decide)
private theorem exists_1081 (hr : 1081 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1081 ∧ step^[p] (step^[t] 1081) = step^[t] 1081 :=
  absurd hr (by decide)
private theorem exists_1082 (hr : 1082 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1082 ∧ step^[p] (step^[t] 1082) = step^[t] 1082 :=
  absurd hr (by decide)
private theorem exists_1083 (hr : 1083 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1083 ∧ step^[p] (step^[t] 1083) = step^[t] 1083 :=
  absurd hr (by decide)
private theorem exists_1084 (hr : 1084 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1084 ∧ step^[p] (step^[t] 1084) = step^[t] 1084 :=
  absurd hr (by decide)
private theorem exists_1085 (hr : 1085 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1085 ∧ step^[p] (step^[t] 1085) = step^[t] 1085 :=
  absurd hr (by decide)
private theorem exists_1086 (hr : 1086 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1086 ∧ step^[p] (step^[t] 1086) = step^[t] 1086 :=
  absurd hr (by decide)
private theorem exists_1087 (hr : 1087 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1087 ∧ step^[p] (step^[t] 1087) = step^[t] 1087 :=
  absurd hr (by decide)

private theorem block_938_962 (n : ℕ) (hlo : 938 ≤ n) (hhi : n ≤ 962) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
private theorem block_963_987 (n : ℕ) (hlo : 963 ≤ n) (hhi : n ≤ 987) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
private theorem block_988_1012 (n : ℕ) (hlo : 988 ≤ n) (hhi : n ≤ 1012) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
private theorem block_1013_1037 (n : ℕ) (hlo : 1013 ≤ n) (hhi : n ≤ 1037) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
private theorem block_1038_1062 (n : ℕ) (hlo : 1038 ≤ n) (hhi : n ≤ 1062) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
private theorem block_1063_1087 (n : ℕ) (hlo : 1063 ≤ n) (hhi : n ≤ 1087) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0

private theorem of_range (n : ℕ) (hlo : 938 ≤ n) (hN : n ≤ 1087) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 963 with h963 | h963
  · exact block_938_962 n hlo (Nat.lt_succ_iff.mp h963) h0
  rcases Nat.lt_or_ge n 988 with h988 | h988
  · exact block_963_987 n h963 (Nat.lt_succ_iff.mp h988) h0
  rcases Nat.lt_or_ge n 1013 with h1013 | h1013
  · exact block_988_1012 n h988 (Nat.lt_succ_iff.mp h1013) h0
  rcases Nat.lt_or_ge n 1038 with h1038 | h1038
  · exact block_1013_1037 n h1013 (Nat.lt_succ_iff.mp h1038) h0
  rcases Nat.lt_or_ge n 1063 with h1063 | h1063
  · exact block_1038_1062 n h1038 (Nat.lt_succ_iff.mp h1063) h0
  exact block_1063_1087 n h1063 hN h0

def H1 : Prop := ∀ n : ℕ, 937 < n → n ≤ 1087 → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1087 < n → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 938 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1087
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1
