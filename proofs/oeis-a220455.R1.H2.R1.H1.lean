import OMAReductions.R_oeis_a220455_R1_H2_R1
import Mathlib

-- Proof of step oeis-a220455.R1.H2.R1.H1: finite range 1008..1507 of oeis-a220455.R1.H2
-- Credit: @goldjoshua81-dev
-- Method (Math Forge family factory NPW, forge/factories/gen_npw.py): one explicit witness per n (interval_cases).
-- Every Nat.nth Nat.Prime value used is certified by the odd-only kernel sieve (pmo bitsets + chk2o_sound);
-- totients/sigmas by decide +kernel; primality and arithmetic by norm_num.
-- 500 cases, 0 prime-index facts (max prime -), 0 totient, 0 sigma facts.

namespace OMA.P_oeis_a220455_R1_H2_R1_H1


end OMA.P_oeis_a220455_R1_H2_R1_H1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a220455_R1_H2_R1.H1 := by
  intro n h0 h1 h2
  interval_cases n
  · refine ⟨35, 973, ?_⟩
    norm_num
  · refine ⟨3, 1006, ?_⟩
    norm_num
  · refine ⟨3, 1007, ?_⟩
    norm_num
  · refine ⟨5, 1006, ?_⟩
    norm_num
  · refine ⟨7, 1005, ?_⟩
    norm_num
  · refine ⟨23, 990, ?_⟩
    norm_num
  · refine ⟨3, 1011, ?_⟩
    norm_num
  · refine ⟨3, 1012, ?_⟩
    norm_num
  · refine ⟨3, 1013, ?_⟩
    norm_num
  · refine ⟨75, 942, ?_⟩
    norm_num
  · refine ⟨3, 1015, ?_⟩
    norm_num
  · refine ⟨5, 1014, ?_⟩
    norm_num
  · refine ⟨5, 1015, ?_⟩
    norm_num
  · refine ⟨7, 1014, ?_⟩
    norm_num
  · refine ⟨15, 1007, ?_⟩
    norm_num
  · refine ⟨3, 1020, ?_⟩
    norm_num
  · refine ⟨15, 1009, ?_⟩
    norm_num
  · refine ⟨3, 1022, ?_⟩
    norm_num
  · refine ⟨5, 1021, ?_⟩
    norm_num
  · refine ⟨7, 1020, ?_⟩
    norm_num
  · refine ⟨3, 1025, ?_⟩
    norm_num
  · refine ⟨13, 1016, ?_⟩
    norm_num
  · refine ⟨3, 1027, ?_⟩
    norm_num
  · refine ⟨27, 1004, ?_⟩
    norm_num
  · refine ⟨5, 1027, ?_⟩
    norm_num
  · refine ⟨55, 978, ?_⟩
    norm_num
  · refine ⟨23, 1011, ?_⟩
    norm_num
  · refine ⟨5, 1030, ?_⟩
    norm_num
  · refine ⟨3, 1033, ?_⟩
    norm_num
  · refine ⟨5, 1032, ?_⟩
    norm_num
  · refine ⟨3, 1035, ?_⟩
    norm_num
  · refine ⟨3, 1036, ?_⟩
    norm_num
  · refine ⟨33, 1007, ?_⟩
    norm_num
  · refine ⟨3, 1038, ?_⟩
    norm_num
  · refine ⟨55, 987, ?_⟩
    norm_num
  · refine ⟨15, 1028, ?_⟩
    norm_num
  · refine ⟨3, 1041, ?_⟩
    norm_num
  · refine ⟨7, 1038, ?_⟩
    norm_num
  · refine ⟨15, 1031, ?_⟩
    norm_num
  · refine ⟨7, 1040, ?_⟩
    norm_num
  · refine ⟨3, 1045, ?_⟩
    norm_num
  · refine ⟨3, 1046, ?_⟩
    norm_num
  · refine ⟨15, 1035, ?_⟩
    norm_num
  · refine ⟨15, 1036, ?_⟩
    norm_num
  · refine ⟨27, 1025, ?_⟩
    norm_num
  · refine ⟨3, 1050, ?_⟩
    norm_num
  · refine ⟨13, 1041, ?_⟩
    norm_num
  · refine ⟨5, 1050, ?_⟩
    norm_num
  · refine ⟨15, 1041, ?_⟩
    norm_num
  · refine ⟨27, 1030, ?_⟩
    norm_num
  · refine ⟨5, 1053, ?_⟩
    norm_num
  · refine ⟨3, 1056, ?_⟩
    norm_num
  · refine ⟨3, 1057, ?_⟩
    norm_num
  · refine ⟨27, 1034, ?_⟩
    norm_num
  · refine ⟨7, 1055, ?_⟩
    norm_num
  · refine ⟨3, 1060, ?_⟩
    norm_num
  · refine ⟨3, 1061, ?_⟩
    norm_num
  · refine ⟨3, 1062, ?_⟩
    norm_num
  · refine ⟨3, 1063, ?_⟩
    norm_num
  · refine ⟨65, 1002, ?_⟩
    norm_num
  · refine ⟨5, 1063, ?_⟩
    norm_num
  · refine ⟨3, 1066, ?_⟩
    norm_num
  · refine ⟨5, 1065, ?_⟩
    norm_num
  · refine ⟨7, 1064, ?_⟩
    norm_num
  · refine ⟨27, 1045, ?_⟩
    norm_num
  · refine ⟨3, 1070, ?_⟩
    norm_num
  · refine ⟨3, 1071, ?_⟩
    norm_num
  · refine ⟨75, 1000, ?_⟩
    norm_num
  · refine ⟨5, 1071, ?_⟩
    norm_num
  · refine ⟨27, 1050, ?_⟩
    norm_num
  · refine ⟨3, 1075, ?_⟩
    norm_num
  · refine ⟨27, 1052, ?_⟩
    norm_num
  · refine ⟨13, 1067, ?_⟩
    norm_num
  · refine ⟨3, 1078, ?_⟩
    norm_num
  · refine ⟨5, 1077, ?_⟩
    norm_num
  · refine ⟨3, 1080, ?_⟩
    norm_num
  · refine ⟨13, 1071, ?_⟩
    norm_num
  · refine ⟨147, 938, ?_⟩
    norm_num
  · refine ⟨7, 1079, ?_⟩
    norm_num
  · refine ⟨7, 1080, ?_⟩
    norm_num
  · refine ⟨5, 1083, ?_⟩
    norm_num
  · refine ⟨7, 1082, ?_⟩
    norm_num
  · refine ⟨15, 1075, ?_⟩
    norm_num
  · refine ⟨3, 1088, ?_⟩
    norm_num
  · refine ⟨155, 937, ?_⟩
    norm_num
  · refine ⟨13, 1080, ?_⟩
    norm_num
  · refine ⟨3, 1091, ?_⟩
    norm_num
  · refine ⟨3, 1092, ?_⟩
    norm_num
  · refine ⟨27, 1069, ?_⟩
    norm_num
  · refine ⟨27, 1070, ?_⟩
    norm_num
  · refine ⟨3, 1095, ?_⟩
    norm_num
  · refine ⟨3, 1096, ?_⟩
    norm_num
  · refine ⟨27, 1073, ?_⟩
    norm_num
  · refine ⟨13, 1088, ?_⟩
    norm_num
  · refine ⟨7, 1095, ?_⟩
    norm_num
  · refine ⟨23, 1080, ?_⟩
    norm_num
  · refine ⟨3, 1101, ?_⟩
    norm_num
  · refine ⟨7, 1098, ?_⟩
    norm_num
  · refine ⟨3, 1103, ?_⟩
    norm_num
  · refine ⟨7, 1100, ?_⟩
    norm_num
  · refine ⟨33, 1075, ?_⟩
    norm_num
  · refine ⟨3, 1106, ?_⟩
    norm_num
  · refine ⟨7, 1103, ?_⟩
    norm_num
  · refine ⟨13, 1098, ?_⟩
    norm_num
  · refine ⟨5, 1107, ?_⟩
    norm_num
  · refine ⟨3, 1110, ?_⟩
    norm_num
  · refine ⟨13, 1101, ?_⟩
    norm_num
  · refine ⟨3, 1112, ?_⟩
    norm_num
  · refine ⟨3, 1113, ?_⟩
    norm_num
  · refine ⟨7, 1110, ?_⟩
    norm_num
  · refine ⟨3, 1115, ?_⟩
    norm_num
  · refine ⟨7, 1112, ?_⟩
    norm_num
  · refine ⟨3, 1117, ?_⟩
    norm_num
  · refine ⟨3, 1118, ?_⟩
    norm_num
  · refine ⟨5, 1117, ?_⟩
    norm_num
  · refine ⟨33, 1090, ?_⟩
    norm_num
  · refine ⟨23, 1101, ?_⟩
    norm_num
  · refine ⟨3, 1122, ?_⟩
    norm_num
  · refine ⟨7, 1119, ?_⟩
    norm_num
  · refine ⟨35, 1092, ?_⟩
    norm_num
  · refine ⟨15, 1113, ?_⟩
    norm_num
  · refine ⟨13, 1116, ?_⟩
    norm_num
  · refine ⟨3, 1127, ?_⟩
    norm_num
  · refine ⟨5, 1126, ?_⟩
    norm_num
  · refine ⟨27, 1105, ?_⟩
    norm_num
  · refine ⟨3, 1130, ?_⟩
    norm_num
  · refine ⟨13, 1121, ?_⟩
    norm_num
  · refine ⟨3, 1132, ?_⟩
    norm_num
  · refine ⟨5, 1131, ?_⟩
    norm_num
  · refine ⟨5, 1132, ?_⟩
    norm_num
  · refine ⟨13, 1125, ?_⟩
    norm_num
  · refine ⟨15, 1124, ?_⟩
    norm_num
  · refine ⟨3, 1137, ?_⟩
    norm_num
  · refine ⟨3, 1138, ?_⟩
    norm_num
  · refine ⟨15, 1127, ?_⟩
    norm_num
  · refine ⟨3, 1140, ?_⟩
    norm_num
  · refine ⟨7, 1137, ?_⟩
    norm_num
  · refine ⟨23, 1122, ?_⟩
    norm_num
  · refine ⟨5, 1141, ?_⟩
    norm_num
  · refine ⟨15, 1132, ?_⟩
    norm_num
  · refine ⟨3, 1145, ?_⟩
    norm_num
  · refine ⟨13, 1136, ?_⟩
    norm_num
  · refine ⟨3, 1147, ?_⟩
    norm_num
  · refine ⟨35, 1116, ?_⟩
    norm_num
  · refine ⟨5, 1147, ?_⟩
    norm_num
  · refine ⟨13, 1140, ?_⟩
    norm_num
  · refine ⟨3, 1151, ?_⟩
    norm_num
  · refine ⟨7, 1148, ?_⟩
    norm_num
  · refine ⟨7, 1149, ?_⟩
    norm_num
  · refine ⟨15, 1142, ?_⟩
    norm_num
  · refine ⟨43, 1115, ?_⟩
    norm_num
  · refine ⟨27, 1132, ?_⟩
    norm_num
  · refine ⟨5, 1155, ?_⟩
    norm_num
  · refine ⟨3, 1158, ?_⟩
    norm_num
  · refine ⟨27, 1135, ?_⟩
    norm_num
  · refine ⟨3, 1160, ?_⟩
    norm_num
  · refine ⟨3, 1161, ?_⟩
    norm_num
  · refine ⟨15, 1150, ?_⟩
    norm_num
  · refine ⟨23, 1143, ?_⟩
    norm_num
  · refine ⟨5, 1162, ?_⟩
    norm_num
  · refine ⟨3, 1165, ?_⟩
    norm_num
  · refine ⟨3, 1166, ?_⟩
    norm_num
  · refine ⟨15, 1155, ?_⟩
    norm_num
  · refine ⟨13, 1158, ?_⟩
    norm_num
  · refine ⟨77, 1095, ?_⟩
    norm_num
  · refine ⟨5, 1168, ?_⟩
    norm_num
  · refine ⟨3, 1171, ?_⟩
    norm_num
  · refine ⟨5, 1170, ?_⟩
    norm_num
  · refine ⟨3, 1173, ?_⟩
    norm_num
  · refine ⟨7, 1170, ?_⟩
    norm_num
  · refine ⟨5, 1173, ?_⟩
    norm_num
  · refine ⟨3, 1176, ?_⟩
    norm_num
  · refine ⟨33, 1147, ?_⟩
    norm_num
  · refine ⟨3, 1178, ?_⟩
    norm_num
  · refine ⟨7, 1175, ?_⟩
    norm_num
  · refine ⟨43, 1140, ?_⟩
    norm_num
  · refine ⟨23, 1161, ?_⟩
    norm_num
  · refine ⟨5, 1180, ?_⟩
    norm_num
  · refine ⟨33, 1153, ?_⟩
    norm_num
  · refine ⟨5, 1182, ?_⟩
    norm_num
  · refine ⟨5, 1183, ?_⟩
    norm_num
  · refine ⟨13, 1176, ?_⟩
    norm_num
  · refine ⟨15, 1175, ?_⟩
    norm_num
  · refine ⟨3, 1188, ?_⟩
    norm_num
  · refine ⟨15, 1177, ?_⟩
    norm_num
  · refine ⟨33, 1160, ?_⟩
    norm_num
  · refine ⟨7, 1187, ?_⟩
    norm_num
  · refine ⟨7, 1188, ?_⟩
    norm_num
  · refine ⟨3, 1193, ?_⟩
    norm_num
  · refine ⟨7, 1190, ?_⟩
    norm_num
  · refine ⟨15, 1183, ?_⟩
    norm_num
  · refine ⟨3, 1196, ?_⟩
    norm_num
  · refine ⟨7, 1193, ?_⟩
    norm_num
  · refine ⟨27, 1174, ?_⟩
    norm_num
  · refine ⟨5, 1197, ?_⟩
    norm_num
  · refine ⟨5, 1198, ?_⟩
    norm_num
  · refine ⟨3, 1201, ?_⟩
    norm_num
  · refine ⟨3, 1202, ?_⟩
    norm_num
  · refine ⟨3, 1203, ?_⟩
    norm_num
  · refine ⟨247, 960, ?_⟩
    norm_num
  · refine ⟨33, 1175, ?_⟩
    norm_num
  · refine ⟨3, 1206, ?_⟩
    norm_num
  · refine ⟨3, 1207, ?_⟩
    norm_num
  · refine ⟨77, 1134, ?_⟩
    norm_num
  · refine ⟨5, 1207, ?_⟩
    norm_num
  · refine ⟨43, 1170, ?_⟩
    norm_num
  · refine ⟨23, 1191, ?_⟩
    norm_num
  · refine ⟨5, 1210, ?_⟩
    norm_num
  · refine ⟨7, 1209, ?_⟩
    norm_num
  · refine ⟨15, 1202, ?_⟩
    norm_num
  · refine ⟨35, 1183, ?_⟩
    norm_num
  · refine ⟨3, 1216, ?_⟩
    norm_num
  · refine ⟨15, 1205, ?_⟩
    norm_num
  · refine ⟨3, 1218, ?_⟩
    norm_num
  · refine ⟨7, 1215, ?_⟩
    norm_num
  · refine ⟨3, 1220, ?_⟩
    norm_num
  · refine ⟨33, 1191, ?_⟩
    norm_num
  · refine ⟨3, 1222, ?_⟩
    norm_num
  · refine ⟨5, 1221, ?_⟩
    norm_num
  · refine ⟨75, 1152, ?_⟩
    norm_num
  · refine ⟨3, 1225, ?_⟩
    norm_num
  · refine ⟨5, 1224, ?_⟩
    norm_num
  · refine ⟨5, 1225, ?_⟩
    norm_num
  · refine ⟨3, 1228, ?_⟩
    norm_num
  · refine ⟨27, 1205, ?_⟩
    norm_num
  · refine ⟨5, 1228, ?_⟩
    norm_num
  · refine ⟨15, 1219, ?_⟩
    norm_num
  · refine ⟨3, 1232, ?_⟩
    norm_num
  · refine ⟨7, 1229, ?_⟩
    norm_num
  · refine ⟨37, 1200, ?_⟩
    norm_num
  · refine ⟨3, 1235, ?_⟩
    norm_num
  · refine ⟨3, 1236, ?_⟩
    norm_num
  · refine ⟨117, 1123, ?_⟩
    norm_num
  · refine ⟨15, 1226, ?_⟩
    norm_num
  · refine ⟨7, 1235, ?_⟩
    norm_num
  · refine ⟨13, 1230, ?_⟩
    norm_num
  · refine ⟨5, 1239, ?_⟩
    norm_num
  · refine ⟨5, 1240, ?_⟩
    norm_num
  · refine ⟨3, 1243, ?_⟩
    norm_num
  · refine ⟨5, 1242, ?_⟩
    norm_num
  · refine ⟨33, 1215, ?_⟩
    norm_num
  · refine ⟨3, 1246, ?_⟩
    norm_num
  · refine ⟨5, 1245, ?_⟩
    norm_num
  · refine ⟨3, 1248, ?_⟩
    norm_num
  · refine ⟨7, 1245, ?_⟩
    norm_num
  · refine ⟨155, 1098, ?_⟩
    norm_num
  · refine ⟨3, 1251, ?_⟩
    norm_num
  · refine ⟨15, 1240, ?_⟩
    norm_num
  · refine ⟨5, 1251, ?_⟩
    norm_num
  · refine ⟨37, 1220, ?_⟩
    norm_num
  · refine ⟨13, 1245, ?_⟩
    norm_num
  · refine ⟨3, 1256, ?_⟩
    norm_num
  · refine ⟨13, 1247, ?_⟩
    norm_num
  · refine ⟨3, 1258, ?_⟩
    norm_num
  · refine ⟨105, 1157, ?_⟩
    norm_num
  · refine ⟨3, 1260, ?_⟩
    norm_num
  · refine ⟨7, 1257, ?_⟩
    norm_num
  · refine ⟨3, 1262, ?_⟩
    norm_num
  · refine ⟨5, 1261, ?_⟩
    norm_num
  · refine ⟨15, 1252, ?_⟩
    norm_num
  · refine ⟨3, 1265, ?_⟩
    norm_num
  · refine ⟨5, 1264, ?_⟩
    norm_num
  · refine ⟨3, 1267, ?_⟩
    norm_num
  · refine ⟨65, 1206, ?_⟩
    norm_num
  · refine ⟨5, 1267, ?_⟩
    norm_num
  · refine ⟨3, 1270, ?_⟩
    norm_num
  · refine ⟨27, 1247, ?_⟩
    norm_num
  · refine ⟨23, 1252, ?_⟩
    norm_num
  · refine ⟨3, 1273, ?_⟩
    norm_num
  · refine ⟨5, 1272, ?_⟩
    norm_num
  · refine ⟨23, 1255, ?_⟩
    norm_num
  · refine ⟨13, 1266, ?_⟩
    norm_num
  · refine ⟨15, 1265, ?_⟩
    norm_num
  · refine ⟨3, 1278, ?_⟩
    norm_num
  · refine ⟨7, 1275, ?_⟩
    norm_num
  · refine ⟨3, 1280, ?_⟩
    norm_num
  · refine ⟨3, 1281, ?_⟩
    norm_num
  · refine ⟨13, 1272, ?_⟩
    norm_num
  · refine ⟨3, 1283, ?_⟩
    norm_num
  · refine ⟨5, 1282, ?_⟩
    norm_num
  · refine ⟨13, 1275, ?_⟩
    norm_num
  · refine ⟨3, 1286, ?_⟩
    norm_num
  · refine ⟨3, 1287, ?_⟩
    norm_num
  · refine ⟨7, 1284, ?_⟩
    norm_num
  · refine ⟨27, 1265, ?_⟩
    norm_num
  · refine ⟨3, 1290, ?_⟩
    norm_num
  · refine ⟨15, 1279, ?_⟩
    norm_num
  · refine ⟨3, 1292, ?_⟩
    norm_num
  · refine ⟨3, 1293, ?_⟩
    norm_num
  · refine ⟨7, 1290, ?_⟩
    norm_num
  · refine ⟨35, 1263, ?_⟩
    norm_num
  · refine ⟨5, 1294, ?_⟩
    norm_num
  · refine ⟨27, 1273, ?_⟩
    norm_num
  · refine ⟨3, 1298, ?_⟩
    norm_num
  · refine ⟨7, 1295, ?_⟩
    norm_num
  · refine ⟨93, 1210, ?_⟩
    norm_num
  · refine ⟨15, 1289, ?_⟩
    norm_num
  · refine ⟨5, 1300, ?_⟩
    norm_num
  · refine ⟨13, 1293, ?_⟩
    norm_num
  · refine ⟨35, 1272, ?_⟩
    norm_num
  · refine ⟨15, 1293, ?_⟩
    norm_num
  · refine ⟨7, 1302, ?_⟩
    norm_num
  · refine ⟨15, 1295, ?_⟩
    norm_num
  · refine ⟨7, 1304, ?_⟩
    norm_num
  · refine ⟨37, 1275, ?_⟩
    norm_num
  · refine ⟨23, 1290, ?_⟩
    norm_num
  · refine ⟨3, 1311, ?_⟩
    norm_num
  · refine ⟨3, 1312, ?_⟩
    norm_num
  · refine ⟨3, 1313, ?_⟩
    norm_num
  · refine ⟨5, 1312, ?_⟩
    norm_num
  · refine ⟨13, 1305, ?_⟩
    norm_num
  · refine ⟨23, 1296, ?_⟩
    norm_num
  · refine ⟨5, 1315, ?_⟩
    norm_num
  · refine ⟨7, 1314, ?_⟩
    norm_num
  · refine ⟨5, 1317, ?_⟩
    norm_num
  · refine ⟨13, 1310, ?_⟩
    norm_num
  · refine ⟨3, 1321, ?_⟩
    norm_num
  · refine ⟨3, 1322, ?_⟩
    norm_num
  · refine ⟨35, 1291, ?_⟩
    norm_num
  · refine ⟨7, 1320, ?_⟩
    norm_num
  · refine ⟨3, 1325, ?_⟩
    norm_num
  · refine ⟨5, 1324, ?_⟩
    norm_num
  · refine ⟨3, 1327, ?_⟩
    norm_num
  · refine ⟨23, 1308, ?_⟩
    norm_num
  · refine ⟨15, 1317, ?_⟩
    norm_num
  · refine ⟨15, 1318, ?_⟩
    norm_num
  · refine ⟨5, 1329, ?_⟩
    norm_num
  · refine ⟨3, 1332, ?_⟩
    norm_num
  · refine ⟨15, 1321, ?_⟩
    norm_num
  · refine ⟨35, 1302, ?_⟩
    norm_num
  · refine ⟨3, 1335, ?_⟩
    norm_num
  · refine ⟨3, 1336, ?_⟩
    norm_num
  · refine ⟨33, 1307, ?_⟩
    norm_num
  · refine ⟨27, 1314, ?_⟩
    norm_num
  · refine ⟨7, 1335, ?_⟩
    norm_num
  · refine ⟨5, 1338, ?_⟩
    norm_num
  · refine ⟨7, 1337, ?_⟩
    norm_num
  · refine ⟨3, 1342, ?_⟩
    norm_num
  · refine ⟨3, 1343, ?_⟩
    norm_num
  · refine ⟨5, 1342, ?_⟩
    norm_num
  · refine ⟨55, 1293, ?_⟩
    norm_num
  · refine ⟨5, 1344, ?_⟩
    norm_num
  · refine ⟨5, 1345, ?_⟩
    norm_num
  · refine ⟨3, 1348, ?_⟩
    norm_num
  · refine ⟨15, 1337, ?_⟩
    norm_num
  · refine ⟨3, 1350, ?_⟩
    norm_num
  · refine ⟨7, 1347, ?_⟩
    norm_num
  · refine ⟨27, 1328, ?_⟩
    norm_num
  · refine ⟨13, 1343, ?_⟩
    norm_num
  · refine ⟨27, 1330, ?_⟩
    norm_num
  · refine ⟨323, 1035, ?_⟩
    norm_num
  · refine ⟨33, 1326, ?_⟩
    norm_num
  · refine ⟨13, 1347, ?_⟩
    norm_num
  · refine ⟨33, 1328, ?_⟩
    norm_num
  · refine ⟨27, 1335, ?_⟩
    norm_num
  · refine ⟨3, 1360, ?_⟩
    norm_num
  · refine ⟨3, 1361, ?_⟩
    norm_num
  · refine ⟨7, 1358, ?_⟩
    norm_num
  · refine ⟨3, 1363, ?_⟩
    norm_num
  · refine ⟨35, 1332, ?_⟩
    norm_num
  · refine ⟨3, 1365, ?_⟩
    norm_num
  · refine ⟨7, 1362, ?_⟩
    norm_num
  · refine ⟨147, 1223, ?_⟩
    norm_num
  · refine ⟨3, 1368, ?_⟩
    norm_num
  · refine ⟨225, 1147, ?_⟩
    norm_num
  · refine ⟨3, 1370, ?_⟩
    norm_num
  · refine ⟨5, 1369, ?_⟩
    norm_num
  · refine ⟨3, 1372, ?_⟩
    norm_num
  · refine ⟨5, 1371, ?_⟩
    norm_num
  · refine ⟨5, 1372, ?_⟩
    norm_num
  · refine ⟨13, 1365, ?_⟩
    norm_num
  · refine ⟨27, 1352, ?_⟩
    norm_num
  · refine ⟨3, 1377, ?_⟩
    norm_num
  · refine ⟨3, 1378, ?_⟩
    norm_num
  · refine ⟨15, 1367, ?_⟩
    norm_num
  · refine ⟨5, 1378, ?_⟩
    norm_num
  · refine ⟨3, 1381, ?_⟩
    norm_num
  · refine ⟨3, 1382, ?_⟩
    norm_num
  · refine ⟨15, 1371, ?_⟩
    norm_num
  · refine ⟨15, 1372, ?_⟩
    norm_num
  · refine ⟨3, 1385, ?_⟩
    norm_num
  · refine ⟨3, 1386, ?_⟩
    norm_num
  · refine ⟨13, 1377, ?_⟩
    norm_num
  · refine ⟨3, 1388, ?_⟩
    norm_num
  · refine ⟨7, 1385, ?_⟩
    norm_num
  · refine ⟨15, 1378, ?_⟩
    norm_num
  · refine ⟨23, 1371, ?_⟩
    norm_num
  · refine ⟨3, 1392, ?_⟩
    norm_num
  · refine ⟨7, 1389, ?_⟩
    norm_num
  · refine ⟨5, 1392, ?_⟩
    norm_num
  · refine ⟨5, 1393, ?_⟩
    norm_num
  · refine ⟨3, 1396, ?_⟩
    norm_num
  · refine ⟨27, 1373, ?_⟩
    norm_num
  · refine ⟨3, 1398, ?_⟩
    norm_num
  · refine ⟨7, 1395, ?_⟩
    norm_num
  · refine ⟨15, 1388, ?_⟩
    norm_num
  · refine ⟨7, 1397, ?_⟩
    norm_num
  · refine ⟨27, 1378, ?_⟩
    norm_num
  · refine ⟨3, 1403, ?_⟩
    norm_num
  · refine ⟨15, 1392, ?_⟩
    norm_num
  · refine ⟨3, 1405, ?_⟩
    norm_num
  · refine ⟨35, 1374, ?_⟩
    norm_num
  · refine ⟨3, 1407, ?_⟩
    norm_num
  · refine ⟨55, 1356, ?_⟩
    norm_num
  · refine ⟨5, 1407, ?_⟩
    norm_num
  · refine ⟨3, 1410, ?_⟩
    norm_num
  · refine ⟨3, 1411, ?_⟩
    norm_num
  · refine ⟨23, 1392, ?_⟩
    norm_num
  · refine ⟨7, 1409, ?_⟩
    norm_num
  · refine ⟨15, 1402, ?_⟩
    norm_num
  · refine ⟨23, 1395, ?_⟩
    norm_num
  · refine ⟨23, 1396, ?_⟩
    norm_num
  · refine ⟨13, 1407, ?_⟩
    norm_num
  · refine ⟨15, 1406, ?_⟩
    norm_num
  · refine ⟨127, 1295, ?_⟩
    norm_num
  · refine ⟨3, 1420, ?_⟩
    norm_num
  · refine ⟨3, 1421, ?_⟩
    norm_num
  · refine ⟨7, 1418, ?_⟩
    norm_num
  · refine ⟨3, 1423, ?_⟩
    norm_num
  · refine ⟨5, 1422, ?_⟩
    norm_num
  · refine ⟨13, 1415, ?_⟩
    norm_num
  · refine ⟨27, 1402, ?_⟩
    norm_num
  · refine ⟨3, 1427, ?_⟩
    norm_num
  · refine ⟨7, 1424, ?_⟩
    norm_num
  · refine ⟨37, 1395, ?_⟩
    norm_num
  · refine ⟨3, 1430, ?_⟩
    norm_num
  · refine ⟨7, 1427, ?_⟩
    norm_num
  · refine ⟨7, 1428, ?_⟩
    norm_num
  · refine ⟨3, 1433, ?_⟩
    norm_num
  · refine ⟨5, 1432, ?_⟩
    norm_num
  · refine ⟨43, 1395, ?_⟩
    norm_num
  · refine ⟨5, 1434, ?_⟩
    norm_num
  · refine ⟨3, 1437, ?_⟩
    norm_num
  · refine ⟨3, 1438, ?_⟩
    norm_num
  · refine ⟨35, 1407, ?_⟩
    norm_num
  · refine ⟨3, 1440, ?_⟩
    norm_num
  · refine ⟨3, 1441, ?_⟩
    norm_num
  · refine ⟨5, 1440, ?_⟩
    norm_num
  · refine ⟨5, 1441, ?_⟩
    norm_num
  · refine ⟨7, 1440, ?_⟩
    norm_num
  · refine ⟨5, 1443, ?_⟩
    norm_num
  · refine ⟨3, 1446, ?_⟩
    norm_num
  · refine ⟨13, 1437, ?_⟩
    norm_num
  · refine ⟨3, 1448, ?_⟩
    norm_num
  · refine ⟨7, 1445, ?_⟩
    norm_num
  · refine ⟨13, 1440, ?_⟩
    norm_num
  · refine ⟨3, 1451, ?_⟩
    norm_num
  · refine ⟨3, 1452, ?_⟩
    norm_num
  · refine ⟨3, 1453, ?_⟩
    norm_num
  · refine ⟨15, 1442, ?_⟩
    norm_num
  · refine ⟨3, 1455, ?_⟩
    norm_num
  · refine ⟨3, 1456, ?_⟩
    norm_num
  · refine ⟨5, 1455, ?_⟩
    norm_num
  · refine ⟨5, 1456, ?_⟩
    norm_num
  · refine ⟨15, 1447, ?_⟩
    norm_num
  · refine ⟨3, 1460, ?_⟩
    norm_num
  · refine ⟨5, 1459, ?_⟩
    norm_num
  · refine ⟨33, 1432, ?_⟩
    norm_num
  · refine ⟨3, 1463, ?_⟩
    norm_num
  · refine ⟨5, 1462, ?_⟩
    norm_num
  · refine ⟨13, 1455, ?_⟩
    norm_num
  · refine ⟨33, 1436, ?_⟩
    norm_num
  · refine ⟨3, 1467, ?_⟩
    norm_num
  · refine ⟨27, 1444, ?_⟩
    norm_num
  · refine ⟨15, 1457, ?_⟩
    norm_num
  · refine ⟨3, 1470, ?_⟩
    norm_num
  · refine ⟨13, 1461, ?_⟩
    norm_num
  · refine ⟨15, 1460, ?_⟩
    norm_num
  · refine ⟨3, 1473, ?_⟩
    norm_num
  · refine ⟨27, 1450, ?_⟩
    norm_num
  · refine ⟨5, 1473, ?_⟩
    norm_num
  · refine ⟨5, 1474, ?_⟩
    norm_num
  · refine ⟨3, 1477, ?_⟩
    norm_num
  · refine ⟨27, 1454, ?_⟩
    norm_num
  · refine ⟨5, 1477, ?_⟩
    norm_num
  · refine ⟨15, 1468, ?_⟩
    norm_num
  · refine ⟨3, 1481, ?_⟩
    norm_num
  · refine ⟨3, 1482, ?_⟩
    norm_num
  · refine ⟨7, 1479, ?_⟩
    norm_num
  · refine ⟨5, 1482, ?_⟩
    norm_num
  · refine ⟨5, 1483, ?_⟩
    norm_num
  · refine ⟨7, 1482, ?_⟩
    norm_num
  · refine ⟨3, 1487, ?_⟩
    norm_num
  · refine ⟨3, 1488, ?_⟩
    norm_num
  · refine ⟨27, 1465, ?_⟩
    norm_num
  · refine ⟨3, 1490, ?_⟩
    norm_num
  · refine ⟨5, 1489, ?_⟩
    norm_num
  · refine ⟨27, 1468, ?_⟩
    norm_num
  · refine ⟨23, 1473, ?_⟩
    norm_num
  · refine ⟨37, 1460, ?_⟩
    norm_num
  · refine ⟨3, 1495, ?_⟩
    norm_num
  · refine ⟨33, 1466, ?_⟩
    norm_num
  · refine ⟨5, 1495, ?_⟩
    norm_num
  · refine ⟨75, 1426, ?_⟩
    norm_num
  · refine ⟨75, 1427, ?_⟩
    norm_num
  · refine ⟨3, 1500, ?_⟩
    norm_num
  · refine ⟨3, 1501, ?_⟩
    norm_num
  · refine ⟨3, 1502, ?_⟩
    norm_num
  · refine ⟨23, 1483, ?_⟩
    norm_num
  · refine ⟨7, 1500, ?_⟩
    norm_num
