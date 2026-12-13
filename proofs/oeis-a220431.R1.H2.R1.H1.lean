import OMAReductions.R_oeis_a220431_R1_H2_R1
import Mathlib

-- Proof of step oeis-a220431.R1.H2.R1.H1: finite range 1004..1503 of oeis-a220431.R1.H2
-- Credit: @goldjoshua81-dev
-- Method (Math Forge family factory NPW, forge/factories/gen_npw.py): one explicit witness per n (interval_cases).
-- Every Nat.nth Nat.Prime value used is certified by the odd-only kernel sieve (pmo bitsets + chk2o_sound);
-- totients/sigmas by decide +kernel; primality and arithmetic by norm_num.
-- 500 cases, 0 prime-index facts (max prime -), 0 totient, 0 sigma facts.

namespace OMA.P_oeis_a220431_R1_H2_R1_H1


end OMA.P_oeis_a220431_R1_H2_R1_H1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a220431_R1_H2_R1.H1 := by
  intro n h0 h1 h2
  interval_cases n
  · refine ⟨2, 1002, ?_⟩
    norm_num
  · refine ⟨4, 1001, ?_⟩
    norm_num
  · refine ⟨4, 1002, ?_⟩
    norm_num
  · refine ⟨14, 993, ?_⟩
    norm_num
  · refine ⟨2, 1006, ?_⟩
    norm_num
  · refine ⟨4, 1005, ?_⟩
    norm_num
  · refine ⟨24, 986, ?_⟩
    norm_num
  · refine ⟨2, 1009, ?_⟩
    norm_num
  · refine ⟨60, 952, ?_⟩
    norm_num
  · refine ⟨36, 977, ?_⟩
    norm_num
  · refine ⟨6, 1008, ?_⟩
    norm_num
  · refine ⟨6, 1009, ?_⟩
    norm_num
  · refine ⟨2, 1014, ?_⟩
    norm_num
  · refine ⟨2, 1015, ?_⟩
    norm_num
  · refine ⟨10, 1008, ?_⟩
    norm_num
  · refine ⟨20, 999, ?_⟩
    norm_num
  · refine ⟨10, 1010, ?_⟩
    norm_num
  · refine ⟨6, 1015, ?_⟩
    norm_num
  · refine ⟨2, 1020, ?_⟩
    norm_num
  · refine ⟨6, 1017, ?_⟩
    norm_num
  · refine ⟨4, 1020, ?_⟩
    norm_num
  · refine ⟨6, 1019, ?_⟩
    norm_num
  · refine ⟨10, 1016, ?_⟩
    norm_num
  · refine ⟨4, 1023, ?_⟩
    norm_num
  · refine ⟨6, 1022, ?_⟩
    norm_num
  · refine ⟨2, 1027, ?_⟩
    norm_num
  · refine ⟨6, 1024, ?_⟩
    norm_num
  · refine ⟨20, 1011, ?_⟩
    norm_num
  · refine ⟨4, 1028, ?_⟩
    norm_num
  · refine ⟨60, 973, ?_⟩
    norm_num
  · refine ⟨2, 1032, ?_⟩
    norm_num
  · refine ⟨6, 1029, ?_⟩
    norm_num
  · refine ⟨4, 1032, ?_⟩
    norm_num
  · refine ⟨2, 1035, ?_⟩
    norm_num
  · refine ⟨20, 1018, ?_⟩
    norm_num
  · refine ⟨4, 1035, ?_⟩
    norm_num
  · refine ⟨6, 1034, ?_⟩
    norm_num
  · refine ⟨24, 1017, ?_⟩
    norm_num
  · refine ⟨64, 978, ?_⟩
    norm_num
  · refine ⟨2, 1041, ?_⟩
    norm_num
  · refine ⟨2, 1042, ?_⟩
    norm_num
  · refine ⟨46, 999, ?_⟩
    norm_num
  · refine ⟨2, 1044, ?_⟩
    norm_num
  · refine ⟨2, 1045, ?_⟩
    norm_num
  · refine ⟨46, 1002, ?_⟩
    norm_num
  · refine ⟨6, 1043, ?_⟩
    norm_num
  · refine ⟨6, 1044, ?_⟩
    norm_num
  · refine ⟨6, 1045, ?_⟩
    norm_num
  · refine ⟨2, 1050, ?_⟩
    norm_num
  · refine ⟨10, 1043, ?_⟩
    norm_num
  · refine ⟨6, 1048, ?_⟩
    norm_num
  · refine ⟨36, 1019, ?_⟩
    norm_num
  · refine ⟨6, 1050, ?_⟩
    norm_num
  · refine ⟨4, 1053, ?_⟩
    norm_num
  · refine ⟨2, 1056, ?_⟩
    norm_num
  · refine ⟨2, 1057, ?_⟩
    norm_num
  · refine ⟨6, 1054, ?_⟩
    norm_num
  · refine ⟨6, 1055, ?_⟩
    norm_num
  · refine ⟨4, 1058, ?_⟩
    norm_num
  · refine ⟨10, 1053, ?_⟩
    norm_num
  · refine ⟨14, 1050, ?_⟩
    norm_num
  · refine ⟨4, 1061, ?_⟩
    norm_num
  · refine ⟨6, 1060, ?_⟩
    norm_num
  · refine ⟨2, 1065, ?_⟩
    norm_num
  · refine ⟨2, 1066, ?_⟩
    norm_num
  · refine ⟨4, 1065, ?_⟩
    norm_num
  · refine ⟨14, 1056, ?_⟩
    norm_num
  · refine ⟨2, 1069, ?_⟩
    norm_num
  · refine ⟨4, 1068, ?_⟩
    norm_num
  · refine ⟨2, 1071, ?_⟩
    norm_num
  · refine ⟨2, 1072, ?_⟩
    norm_num
  · refine ⟨4, 1071, ?_⟩
    norm_num
  · refine ⟨14, 1062, ?_⟩
    norm_num
  · refine ⟨20, 1057, ?_⟩
    norm_num
  · refine ⟨36, 1042, ?_⟩
    norm_num
  · refine ⟨2, 1077, ?_⟩
    norm_num
  · refine ⟨14, 1066, ?_⟩
    norm_num
  · refine ⟨6, 1075, ?_⟩
    norm_num
  · refine ⟨14, 1068, ?_⟩
    norm_num
  · refine ⟨2, 1081, ?_⟩
    norm_num
  · refine ⟨10, 1074, ?_⟩
    norm_num
  · refine ⟨6, 1079, ?_⟩
    norm_num
  · refine ⟨4, 1082, ?_⟩
    norm_num
  · refine ⟨34, 1053, ?_⟩
    norm_num
  · refine ⟨6, 1082, ?_⟩
    norm_num
  · refine ⟨4, 1085, ?_⟩
    norm_num
  · refine ⟨10, 1080, ?_⟩
    norm_num
  · refine ⟨14, 1077, ?_⟩
    norm_num
  · refine ⟨2, 1090, ?_⟩
    norm_num
  · refine ⟨6, 1087, ?_⟩
    norm_num
  · refine ⟨24, 1070, ?_⟩
    norm_num
  · refine ⟨4, 1091, ?_⟩
    norm_num
  · refine ⟨10, 1086, ?_⟩
    norm_num
  · refine ⟨14, 1083, ?_⟩
    norm_num
  · refine ⟨6, 1092, ?_⟩
    norm_num
  · refine ⟨10, 1089, ?_⟩
    norm_num
  · refine ⟨6, 1094, ?_⟩
    norm_num
  · refine ⟨6, 1095, ?_⟩
    norm_num
  · refine ⟨4, 1098, ?_⟩
    norm_num
  · refine ⟨6, 1097, ?_⟩
    norm_num
  · refine ⟨2, 1102, ?_⟩
    norm_num
  · refine ⟨10, 1095, ?_⟩
    norm_num
  · refine ⟨2, 1104, ?_⟩
    norm_num
  · refine ⟨20, 1087, ?_⟩
    norm_num
  · refine ⟨10, 1098, ?_⟩
    norm_num
  · refine ⟨2, 1107, ?_⟩
    norm_num
  · refine ⟨4, 1106, ?_⟩
    norm_num
  · refine ⟨36, 1075, ?_⟩
    norm_num
  · refine ⟨20, 1092, ?_⟩
    norm_num
  · refine ⟨2, 1111, ?_⟩
    norm_num
  · refine ⟨76, 1038, ?_⟩
    norm_num
  · refine ⟨6, 1109, ?_⟩
    norm_num
  · refine ⟨4, 1112, ?_⟩
    norm_num
  · refine ⟨4, 1113, ?_⟩
    norm_num
  · refine ⟨66, 1052, ?_⟩
    norm_num
  · refine ⟨66, 1053, ?_⟩
    norm_num
  · refine ⟨4, 1116, ?_⟩
    norm_num
  · refine ⟨2, 1119, ?_⟩
    norm_num
  · refine ⟨2, 1120, ?_⟩
    norm_num
  · refine ⟨6, 1117, ?_⟩
    norm_num
  · refine ⟨2, 1122, ?_⟩
    norm_num
  · refine ⟨4, 1121, ?_⟩
    norm_num
  · refine ⟨6, 1120, ?_⟩
    norm_num
  · refine ⟨14, 1113, ?_⟩
    norm_num
  · refine ⟨2, 1126, ?_⟩
    norm_num
  · refine ⟨6, 1123, ?_⟩
    norm_num
  · refine ⟨36, 1094, ?_⟩
    norm_num
  · refine ⟨4, 1127, ?_⟩
    norm_num
  · refine ⟨24, 1108, ?_⟩
    norm_num
  · refine ⟨6, 1127, ?_⟩
    norm_num
  · refine ⟨4, 1130, ?_⟩
    norm_num
  · refine ⟨4, 1131, ?_⟩
    norm_num
  · refine ⟨2, 1134, ?_⟩
    norm_num
  · refine ⟨2, 1135, ?_⟩
    norm_num
  · refine ⟨6, 1132, ?_⟩
    norm_num
  · refine ⟨2, 1137, ?_⟩
    norm_num
  · refine ⟨6, 1134, ?_⟩
    norm_num
  · refine ⟨4, 1137, ?_⟩
    norm_num
  · refine ⟨14, 1128, ?_⟩
    norm_num
  · refine ⟨2, 1141, ?_⟩
    norm_num
  · refine ⟨6, 1138, ?_⟩
    norm_num
  · refine ⟨6, 1139, ?_⟩
    norm_num
  · refine ⟨2, 1144, ?_⟩
    norm_num
  · refine ⟨10, 1137, ?_⟩
    norm_num
  · refine ⟨36, 1112, ?_⟩
    norm_num
  · refine ⟨2, 1147, ?_⟩
    norm_num
  · refine ⟨4, 1146, ?_⟩
    norm_num
  · refine ⟨2, 1149, ?_⟩
    norm_num
  · refine ⟨4, 1148, ?_⟩
    norm_num
  · refine ⟨60, 1093, ?_⟩
    norm_num
  · refine ⟨14, 1140, ?_⟩
    norm_num
  · refine ⟨4, 1151, ?_⟩
    norm_num
  · refine ⟨6, 1150, ?_⟩
    norm_num
  · refine ⟨2, 1155, ?_⟩
    norm_num
  · refine ⟨2, 1156, ?_⟩
    norm_num
  · refine ⟨6, 1153, ?_⟩
    norm_num
  · refine ⟨80, 1080, ?_⟩
    norm_num
  · refine ⟨14, 1147, ?_⟩
    norm_num
  · refine ⟨10, 1152, ?_⟩
    norm_num
  · refine ⟨20, 1143, ?_⟩
    norm_num
  · refine ⟨4, 1160, ?_⟩
    norm_num
  · refine ⟨4, 1161, ?_⟩
    norm_num
  · refine ⟨6, 1160, ?_⟩
    norm_num
  · refine ⟨4, 1163, ?_⟩
    norm_num
  · refine ⟨6, 1162, ?_⟩
    norm_num
  · refine ⟨2, 1167, ?_⟩
    norm_num
  · refine ⟨4, 1166, ?_⟩
    norm_num
  · refine ⟨24, 1147, ?_⟩
    norm_num
  · refine ⟨2, 1170, ?_⟩
    norm_num
  · refine ⟨2, 1171, ?_⟩
    norm_num
  · refine ⟨4, 1170, ?_⟩
    norm_num
  · refine ⟨6, 1169, ?_⟩
    norm_num
  · refine ⟨2, 1174, ?_⟩
    norm_num
  · refine ⟨4, 1173, ?_⟩
    norm_num
  · refine ⟨2, 1176, ?_⟩
    norm_num
  · refine ⟨10, 1169, ?_⟩
    norm_num
  · refine ⟨4, 1176, ?_⟩
    norm_num
  · refine ⟨2, 1179, ?_⟩
    norm_num
  · refine ⟨10, 1172, ?_⟩
    norm_num
  · refine ⟨46, 1137, ?_⟩
    norm_num
  · refine ⟨20, 1164, ?_⟩
    norm_num
  · refine ⟨4, 1181, ?_⟩
    norm_num
  · refine ⟨6, 1180, ?_⟩
    norm_num
  · refine ⟨14, 1173, ?_⟩
    norm_num
  · refine ⟨2, 1186, ?_⟩
    norm_num
  · refine ⟨10, 1179, ?_⟩
    norm_num
  · refine ⟨6, 1184, ?_⟩
    norm_num
  · refine ⟨2, 1189, ?_⟩
    norm_num
  · refine ⟨4, 1188, ?_⟩
    norm_num
  · refine ⟨2, 1191, ?_⟩
    norm_num
  · refine ⟨2, 1192, ?_⟩
    norm_num
  · refine ⟨60, 1135, ?_⟩
    norm_num
  · refine ⟨14, 1182, ?_⟩
    norm_num
  · refine ⟨2, 1195, ?_⟩
    norm_num
  · refine ⟨6, 1192, ?_⟩
    norm_num
  · refine ⟨2, 1197, ?_⟩
    norm_num
  · refine ⟨4, 1196, ?_⟩
    norm_num
  · refine ⟨4, 1197, ?_⟩
    norm_num
  · refine ⟨2, 1200, ?_⟩
    norm_num
  · refine ⟨50, 1153, ?_⟩
    norm_num
  · refine ⟨4, 1200, ?_⟩
    norm_num
  · refine ⟨6, 1199, ?_⟩
    norm_num
  · refine ⟨10, 1196, ?_⟩
    norm_num
  · refine ⟨10, 1197, ?_⟩
    norm_num
  · refine ⟨2, 1206, ?_⟩
    norm_num
  · refine ⟨14, 1195, ?_⟩
    norm_num
  · refine ⟨24, 1186, ?_⟩
    norm_num
  · refine ⟨2, 1209, ?_⟩
    norm_num
  · refine ⟨4, 1208, ?_⟩
    norm_num
  · refine ⟨46, 1167, ?_⟩
    norm_num
  · refine ⟨2, 1212, ?_⟩
    norm_num
  · refine ⟨6, 1209, ?_⟩
    norm_num
  · refine ⟨24, 1192, ?_⟩
    norm_num
  · refine ⟨24, 1193, ?_⟩
    norm_num
  · refine ⟨66, 1152, ?_⟩
    norm_num
  · refine ⟨34, 1185, ?_⟩
    norm_num
  · refine ⟨6, 1214, ?_⟩
    norm_num
  · refine ⟨2, 1219, ?_⟩
    norm_num
  · refine ⟨4, 1218, ?_⟩
    norm_num
  · refine ⟨2, 1221, ?_⟩
    norm_num
  · refine ⟨6, 1218, ?_⟩
    norm_num
  · refine ⟨10, 1215, ?_⟩
    norm_num
  · refine ⟨2, 1224, ?_⟩
    norm_num
  · refine ⟨14, 1213, ?_⟩
    norm_num
  · refine ⟨6, 1222, ?_⟩
    norm_num
  · refine ⟨20, 1209, ?_⟩
    norm_num
  · refine ⟨4, 1226, ?_⟩
    norm_num
  · refine ⟨6, 1225, ?_⟩
    norm_num
  · refine ⟨2, 1230, ?_⟩
    norm_num
  · refine ⟨46, 1187, ?_⟩
    norm_num
  · refine ⟨4, 1230, ?_⟩
    norm_num
  · refine ⟨14, 1221, ?_⟩
    norm_num
  · refine ⟨2, 1234, ?_⟩
    norm_num
  · refine ⟨4, 1233, ?_⟩
    norm_num
  · refine ⟨20, 1218, ?_⟩
    norm_num
  · refine ⟨2, 1237, ?_⟩
    norm_num
  · refine ⟨4, 1236, ?_⟩
    norm_num
  · refine ⟨2, 1239, ?_⟩
    norm_num
  · refine ⟨4, 1238, ?_⟩
    norm_num
  · refine ⟨10, 1233, ?_⟩
    norm_num
  · refine ⟨36, 1208, ?_⟩
    norm_num
  · refine ⟨6, 1239, ?_⟩
    norm_num
  · refine ⟨4, 1242, ?_⟩
    norm_num
  · refine ⟨174, 1073, ?_⟩
    norm_num
  · refine ⟨6, 1242, ?_⟩
    norm_num
  · refine ⟨6, 1243, ?_⟩
    norm_num
  · refine ⟨24, 1226, ?_⟩
    norm_num
  · refine ⟨4, 1247, ?_⟩
    norm_num
  · refine ⟨34, 1218, ?_⟩
    norm_num
  · refine ⟨6, 1247, ?_⟩
    norm_num
  · refine ⟨2, 1252, ?_⟩
    norm_num
  · refine ⟨4, 1251, ?_⟩
    norm_num
  · refine ⟨6, 1250, ?_⟩
    norm_num
  · refine ⟨4, 1253, ?_⟩
    norm_num
  · refine ⟨10, 1248, ?_⟩
    norm_num
  · refine ⟨6, 1253, ?_⟩
    norm_num
  · refine ⟨4, 1256, ?_⟩
    norm_num
  · refine ⟨6, 1255, ?_⟩
    norm_num
  · refine ⟨14, 1248, ?_⟩
    norm_num
  · refine ⟨2, 1261, ?_⟩
    norm_num
  · refine ⟨4, 1260, ?_⟩
    norm_num
  · refine ⟨66, 1199, ?_⟩
    norm_num
  · refine ⟨6, 1260, ?_⟩
    norm_num
  · refine ⟨4, 1263, ?_⟩
    norm_num
  · refine ⟨2, 1266, ?_⟩
    norm_num
  · refine ⟨4, 1265, ?_⟩
    norm_num
  · refine ⟨6, 1264, ?_⟩
    norm_num
  · refine ⟨6, 1265, ?_⟩
    norm_num
  · refine ⟨2, 1270, ?_⟩
    norm_num
  · refine ⟨36, 1237, ?_⟩
    norm_num
  · refine ⟨2, 1272, ?_⟩
    norm_num
  · refine ⟨34, 1241, ?_⟩
    norm_num
  · refine ⟨4, 1272, ?_⟩
    norm_num
  · refine ⟨2, 1275, ?_⟩
    norm_num
  · refine ⟨2, 1276, ?_⟩
    norm_num
  · refine ⟨4, 1275, ?_⟩
    norm_num
  · refine ⟨6, 1274, ?_⟩
    norm_num
  · refine ⟨2, 1279, ?_⟩
    norm_num
  · refine ⟨64, 1218, ?_⟩
    norm_num
  · refine ⟨60, 1223, ?_⟩
    norm_num
  · refine ⟨4, 1280, ?_⟩
    norm_num
  · refine ⟨6, 1279, ?_⟩
    norm_num
  · refine ⟨14, 1272, ?_⟩
    norm_num
  · refine ⟨20, 1267, ?_⟩
    norm_num
  · refine ⟨6, 1282, ?_⟩
    norm_num
  · refine ⟨50, 1239, ?_⟩
    norm_num
  · refine ⟨6, 1284, ?_⟩
    norm_num
  · refine ⟨4, 1287, ?_⟩
    norm_num
  · refine ⟨2, 1290, ?_⟩
    norm_num
  · refine ⟨10, 1283, ?_⟩
    norm_num
  · refine ⟨6, 1288, ?_⟩
    norm_num
  · refine ⟨60, 1235, ?_⟩
    norm_num
  · refine ⟨4, 1292, ?_⟩
    norm_num
  · refine ⟨4, 1293, ?_⟩
    norm_num
  · refine ⟨2, 1296, ?_⟩
    norm_num
  · refine ⟨2, 1297, ?_⟩
    norm_num
  · refine ⟨10, 1290, ?_⟩
    norm_num
  · refine ⟨50, 1251, ?_⟩
    norm_num
  · refine ⟨10, 1292, ?_⟩
    norm_num
  · refine ⟨76, 1227, ?_⟩
    norm_num
  · refine ⟨14, 1290, ?_⟩
    norm_num
  · refine ⟨6, 1299, ?_⟩
    norm_num
  · refine ⟨10, 1296, ?_⟩
    norm_num
  · refine ⟨2, 1305, ?_⟩
    norm_num
  · refine ⟨10, 1298, ?_⟩
    norm_num
  · refine ⟨6, 1303, ?_⟩
    norm_num
  · refine ⟨6, 1304, ?_⟩
    norm_num
  · refine ⟨2, 1309, ?_⟩
    norm_num
  · refine ⟨4, 1308, ?_⟩
    norm_num
  · refine ⟨2, 1311, ?_⟩
    norm_num
  · refine ⟨14, 1300, ?_⟩
    norm_num
  · refine ⟨6, 1309, ?_⟩
    norm_num
  · refine ⟨20, 1296, ?_⟩
    norm_num
  · refine ⟨20, 1297, ?_⟩
    norm_num
  · refine ⟨46, 1272, ?_⟩
    norm_num
  · refine ⟨2, 1317, ?_⟩
    norm_num
  · refine ⟨6, 1314, ?_⟩
    norm_num
  · refine ⟨10, 1311, ?_⟩
    norm_num
  · refine ⟨14, 1308, ?_⟩
    norm_num
  · refine ⟨6, 1317, ?_⟩
    norm_num
  · refine ⟨4, 1320, ?_⟩
    norm_num
  · refine ⟨14, 1311, ?_⟩
    norm_num
  · refine ⟨2, 1324, ?_⟩
    norm_num
  · refine ⟨24, 1303, ?_⟩
    norm_num
  · refine ⟨36, 1292, ?_⟩
    norm_num
  · refine ⟨6, 1323, ?_⟩
    norm_num
  · refine ⟨4, 1326, ?_⟩
    norm_num
  · refine ⟨2, 1329, ?_⟩
    norm_num
  · refine ⟨2, 1330, ?_⟩
    norm_num
  · refine ⟨10, 1323, ?_⟩
    norm_num
  · refine ⟨2, 1332, ?_⟩
    norm_num
  · refine ⟨4, 1331, ?_⟩
    norm_num
  · refine ⟨10, 1326, ?_⟩
    norm_num
  · refine ⟨14, 1323, ?_⟩
    norm_num
  · refine ⟨2, 1336, ?_⟩
    norm_num
  · refine ⟨66, 1273, ?_⟩
    norm_num
  · refine ⟨20, 1320, ?_⟩
    norm_num
  · refine ⟨2, 1339, ?_⟩
    norm_num
  · refine ⟨4, 1338, ?_⟩
    norm_num
  · refine ⟨20, 1323, ?_⟩
    norm_num
  · refine ⟨2, 1342, ?_⟩
    norm_num
  · refine ⟨36, 1309, ?_⟩
    norm_num
  · refine ⟨2, 1344, ?_⟩
    norm_num
  · refine ⟨2, 1345, ?_⟩
    norm_num
  · refine ⟨60, 1288, ?_⟩
    norm_num
  · refine ⟨2, 1347, ?_⟩
    norm_num
  · refine ⟨10, 1340, ?_⟩
    norm_num
  · refine ⟨4, 1347, ?_⟩
    norm_num
  · refine ⟨2, 1350, ?_⟩
    norm_num
  · refine ⟨6, 1347, ?_⟩
    norm_num
  · refine ⟨4, 1350, ?_⟩
    norm_num
  · refine ⟨6, 1349, ?_⟩
    norm_num
  · refine ⟨2, 1354, ?_⟩
    norm_num
  · refine ⟨10, 1347, ?_⟩
    norm_num
  · refine ⟨2, 1356, ?_⟩
    norm_num
  · refine ⟨2, 1357, ?_⟩
    norm_num
  · refine ⟨6, 1354, ?_⟩
    norm_num
  · refine ⟨36, 1325, ?_⟩
    norm_num
  · refine ⟨2, 1360, ?_⟩
    norm_num
  · refine ⟨60, 1303, ?_⟩
    norm_num
  · refine ⟨6, 1358, ?_⟩
    norm_num
  · refine ⟨4, 1361, ?_⟩
    norm_num
  · refine ⟨46, 1320, ?_⟩
    norm_num
  · refine ⟨2, 1365, ?_⟩
    norm_num
  · refine ⟨2, 1366, ?_⟩
    norm_num
  · refine ⟨34, 1335, ?_⟩
    norm_num
  · refine ⟨24, 1346, ?_⟩
    norm_num
  · refine ⟨24, 1347, ?_⟩
    norm_num
  · refine ⟨4, 1368, ?_⟩
    norm_num
  · refine ⟨2, 1371, ?_⟩
    norm_num
  · refine ⟨4, 1370, ?_⟩
    norm_num
  · refine ⟨4, 1371, ?_⟩
    norm_num
  · refine ⟨6, 1370, ?_⟩
    norm_num
  · refine ⟨2, 1375, ?_⟩
    norm_num
  · refine ⟨6, 1372, ?_⟩
    norm_num
  · refine ⟨2, 1377, ?_⟩
    norm_num
  · refine ⟨4, 1376, ?_⟩
    norm_num
  · refine ⟨4, 1377, ?_⟩
    norm_num
  · refine ⟨20, 1362, ?_⟩
    norm_num
  · refine ⟨10, 1373, ?_⟩
    norm_num
  · refine ⟨4, 1380, ?_⟩
    norm_num
  · refine ⟨6, 1379, ?_⟩
    norm_num
  · refine ⟨2, 1384, ?_⟩
    norm_num
  · refine ⟨4, 1383, ?_⟩
    norm_num
  · refine ⟨6, 1382, ?_⟩
    norm_num
  · refine ⟨6, 1383, ?_⟩
    norm_num
  · refine ⟨10, 1380, ?_⟩
    norm_num
  · refine ⟨2, 1389, ?_⟩
    norm_num
  · refine ⟨24, 1368, ?_⟩
    norm_num
  · refine ⟨10, 1383, ?_⟩
    norm_num
  · refine ⟨14, 1380, ?_⟩
    norm_num
  · refine ⟨4, 1391, ?_⟩
    norm_num
  · refine ⟨10, 1386, ?_⟩
    norm_num
  · refine ⟨2, 1395, ?_⟩
    norm_num
  · refine ⟨2, 1396, ?_⟩
    norm_num
  · refine ⟨24, 1375, ?_⟩
    norm_num
  · refine ⟨6, 1394, ?_⟩
    norm_num
  · refine ⟨2, 1399, ?_⟩
    norm_num
  · refine ⟨4, 1398, ?_⟩
    norm_num
  · refine ⟨2, 1401, ?_⟩
    norm_num
  · refine ⟨2, 1402, ?_⟩
    norm_num
  · refine ⟨190, 1215, ?_⟩
    norm_num
  · refine ⟨140, 1266, ?_⟩
    norm_num
  · refine ⟨14, 1393, ?_⟩
    norm_num
  · refine ⟨36, 1372, ?_⟩
    norm_num
  · refine ⟨20, 1389, ?_⟩
    norm_num
  · refine ⟨4, 1406, ?_⟩
    norm_num
  · refine ⟨6, 1405, ?_⟩
    norm_num
  · refine ⟨2, 1410, ?_⟩
    norm_num
  · refine ⟨10, 1403, ?_⟩
    norm_num
  · refine ⟨4, 1410, ?_⟩
    norm_num
  · refine ⟨60, 1355, ?_⟩
    norm_num
  · refine ⟨4, 1412, ?_⟩
    norm_num
  · refine ⟨4, 1413, ?_⟩
    norm_num
  · refine ⟨50, 1368, ?_⟩
    norm_num
  · refine ⟨2, 1417, ?_⟩
    norm_num
  · refine ⟨24, 1396, ?_⟩
    norm_num
  · refine ⟨2, 1419, ?_⟩
    norm_num
  · refine ⟨140, 1282, ?_⟩
    norm_num
  · refine ⟨6, 1417, ?_⟩
    norm_num
  · refine ⟨2, 1422, ?_⟩
    norm_num
  · refine ⟨4, 1421, ?_⟩
    norm_num
  · refine ⟨10, 1416, ?_⟩
    norm_num
  · refine ⟨140, 1287, ?_⟩
    norm_num
  · refine ⟨2, 1426, ?_⟩
    norm_num
  · refine ⟨6, 1423, ?_⟩
    norm_num
  · refine ⟨6, 1424, ?_⟩
    norm_num
  · refine ⟨2, 1429, ?_⟩
    norm_num
  · refine ⟨4, 1428, ?_⟩
    norm_num
  · refine ⟨2, 1431, ?_⟩
    norm_num
  · refine ⟨20, 1414, ?_⟩
    norm_num
  · refine ⟨6, 1429, ?_⟩
    norm_num
  · refine ⟨20, 1416, ?_⟩
    norm_num
  · refine ⟨24, 1413, ?_⟩
    norm_num
  · refine ⟨76, 1362, ?_⟩
    norm_num
  · refine ⟨6, 1433, ?_⟩
    norm_num
  · refine ⟨4, 1436, ?_⟩
    norm_num
  · refine ⟨6, 1435, ?_⟩
    norm_num
  · refine ⟨2, 1440, ?_⟩
    norm_num
  · refine ⟨36, 1407, ?_⟩
    norm_num
  · refine ⟨6, 1438, ?_⟩
    norm_num
  · refine ⟨20, 1425, ?_⟩
    norm_num
  · refine ⟨2, 1444, ?_⟩
    norm_num
  · refine ⟨10, 1437, ?_⟩
    norm_num
  · refine ⟨20, 1428, ?_⟩
    norm_num
  · refine ⟨4, 1445, ?_⟩
    norm_num
  · refine ⟨4, 1446, ?_⟩
    norm_num
  · refine ⟨2, 1449, ?_⟩
    norm_num
  · refine ⟨4, 1448, ?_⟩
    norm_num
  · refine ⟨6, 1447, ?_⟩
    norm_num
  · refine ⟨2, 1452, ?_⟩
    norm_num
  · refine ⟨6, 1449, ?_⟩
    norm_num
  · refine ⟨4, 1452, ?_⟩
    norm_num
  · refine ⟨2, 1455, ?_⟩
    norm_num
  · refine ⟨10, 1448, ?_⟩
    norm_num
  · refine ⟨10, 1449, ?_⟩
    norm_num
  · refine ⟨36, 1424, ?_⟩
    norm_num
  · refine ⟨2, 1459, ?_⟩
    norm_num
  · refine ⟨10, 1452, ?_⟩
    norm_num
  · refine ⟨6, 1457, ?_⟩
    norm_num
  · refine ⟨4, 1460, ?_⟩
    norm_num
  · refine ⟨4, 1461, ?_⟩
    norm_num
  · refine ⟨2, 1464, ?_⟩
    norm_num
  · refine ⟨4, 1463, ?_⟩
    norm_num
  · refine ⟨36, 1432, ?_⟩
    norm_num
  · refine ⟨14, 1455, ?_⟩
    norm_num
  · refine ⟨6, 1464, ?_⟩
    norm_num
  · refine ⟨4, 1467, ?_⟩
    norm_num
  · refine ⟨2, 1470, ?_⟩
    norm_num
  · refine ⟨10, 1463, ?_⟩
    norm_num
  · refine ⟨4, 1470, ?_⟩
    norm_num
  · refine ⟨36, 1439, ?_⟩
    norm_num
  · refine ⟨6, 1470, ?_⟩
    norm_num
  · refine ⟨10, 1467, ?_⟩
    norm_num
  · refine ⟨6, 1472, ?_⟩
    norm_num
  · refine ⟨2, 1477, ?_⟩
    norm_num
  · refine ⟨4, 1476, ?_⟩
    norm_num
  · refine ⟨2, 1479, ?_⟩
    norm_num
  · refine ⟨14, 1468, ?_⟩
    norm_num
  · refine ⟨6, 1477, ?_⟩
    norm_num
  · refine ⟨2, 1482, ?_⟩
    norm_num
  · refine ⟨4, 1481, ?_⟩
    norm_num
  · refine ⟨4, 1482, ?_⟩
    norm_num
  · refine ⟨2, 1485, ?_⟩
    norm_num
  · refine ⟨2, 1486, ?_⟩
    norm_num
  · refine ⟨4, 1485, ?_⟩
    norm_num
  · refine ⟨14, 1476, ?_⟩
    norm_num
  · refine ⟨34, 1457, ?_⟩
    norm_num
  · refine ⟨154, 1338, ?_⟩
    norm_num
  · refine ⟨80, 1413, ?_⟩
    norm_num
  · refine ⟨14, 1480, ?_⟩
    norm_num
  · refine ⟨6, 1489, ?_⟩
    norm_num
  · refine ⟨14, 1482, ?_⟩
    norm_num
  · refine ⟨10, 1487, ?_⟩
    norm_num
  · refine ⟨6, 1492, ?_⟩
    norm_num
  · refine ⟨14, 1485, ?_⟩
    norm_num
  · refine ⟨6, 1494, ?_⟩
    norm_num
  · refine ⟨4, 1497, ?_⟩
    norm_num
  · refine ⟨2, 1500, ?_⟩
    norm_num
  · refine ⟨2, 1501, ?_⟩
    norm_num
