import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 1101 ≤ m ≤ 1250: there is a prime p with m·m < p < m(m + 1).
  The leftover is every m > 1250.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

private theorem exists_1101 : ∃ p : ℕ, p.Prime ∧ 1101 * 1101 < p ∧ p < 1101 * (1101 + 1) :=
  ⟨1212221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, p.Prime ∧ 1102 * 1102 < p ∧ p < 1102 * (1102 + 1) :=
  ⟨1214407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, p.Prime ∧ 1103 * 1103 < p ∧ p < 1103 * (1103 + 1) :=
  ⟨1216619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, p.Prime ∧ 1104 * 1104 < p ∧ p < 1104 * (1104 + 1) :=
  ⟨1218821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, p.Prime ∧ 1105 * 1105 < p ∧ p < 1105 * (1105 + 1) :=
  ⟨1221029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, p.Prime ∧ 1106 * 1106 < p ∧ p < 1106 * (1106 + 1) :=
  ⟨1223237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, p.Prime ∧ 1107 * 1107 < p ∧ p < 1107 * (1107 + 1) :=
  ⟨1225459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, p.Prime ∧ 1108 * 1108 < p ∧ p < 1108 * (1108 + 1) :=
  ⟨1227683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, p.Prime ∧ 1109 * 1109 < p ∧ p < 1109 * (1109 + 1) :=
  ⟨1229897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, p.Prime ∧ 1110 * 1110 < p ∧ p < 1110 * (1110 + 1) :=
  ⟨1232171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, p.Prime ∧ 1111 * 1111 < p ∧ p < 1111 * (1111 + 1) :=
  ⟨1234333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, p.Prime ∧ 1112 * 1112 < p ∧ p < 1112 * (1112 + 1) :=
  ⟨1236553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, p.Prime ∧ 1113 * 1113 < p ∧ p < 1113 * (1113 + 1) :=
  ⟨1238771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, p.Prime ∧ 1114 * 1114 < p ∧ p < 1114 * (1114 + 1) :=
  ⟨1240999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, p.Prime ∧ 1115 * 1115 < p ∧ p < 1115 * (1115 + 1) :=
  ⟨1243271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, p.Prime ∧ 1116 * 1116 < p ∧ p < 1116 * (1116 + 1) :=
  ⟨1245479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, p.Prime ∧ 1117 * 1117 < p ∧ p < 1117 * (1117 + 1) :=
  ⟨1247693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, p.Prime ∧ 1118 * 1118 < p ∧ p < 1118 * (1118 + 1) :=
  ⟨1249939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, p.Prime ∧ 1119 * 1119 < p ∧ p < 1119 * (1119 + 1) :=
  ⟨1252177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, p.Prime ∧ 1120 * 1120 < p ∧ p < 1120 * (1120 + 1) :=
  ⟨1254427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, p.Prime ∧ 1121 * 1121 < p ∧ p < 1121 * (1121 + 1) :=
  ⟨1256659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, p.Prime ∧ 1122 * 1122 < p ∧ p < 1122 * (1122 + 1) :=
  ⟨1258889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, p.Prime ∧ 1123 * 1123 < p ∧ p < 1123 * (1123 + 1) :=
  ⟨1261133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, p.Prime ∧ 1124 * 1124 < p ∧ p < 1124 * (1124 + 1) :=
  ⟨1263377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, p.Prime ∧ 1125 * 1125 < p ∧ p < 1125 * (1125 + 1) :=
  ⟨1265639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, p.Prime ∧ 1126 * 1126 < p ∧ p < 1126 * (1126 + 1) :=
  ⟨1267883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, p.Prime ∧ 1127 * 1127 < p ∧ p < 1127 * (1127 + 1) :=
  ⟨1270141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, p.Prime ∧ 1128 * 1128 < p ∧ p < 1128 * (1128 + 1) :=
  ⟨1272409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, p.Prime ∧ 1129 * 1129 < p ∧ p < 1129 * (1129 + 1) :=
  ⟨1274671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, p.Prime ∧ 1130 * 1130 < p ∧ p < 1130 * (1130 + 1) :=
  ⟨1276903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, p.Prime ∧ 1131 * 1131 < p ∧ p < 1131 * (1131 + 1) :=
  ⟨1279163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, p.Prime ∧ 1132 * 1132 < p ∧ p < 1132 * (1132 + 1) :=
  ⟨1281431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, p.Prime ∧ 1133 * 1133 < p ∧ p < 1133 * (1133 + 1) :=
  ⟨1283701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, p.Prime ∧ 1134 * 1134 < p ∧ p < 1134 * (1134 + 1) :=
  ⟨1285969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, p.Prime ∧ 1135 * 1135 < p ∧ p < 1135 * (1135 + 1) :=
  ⟨1288247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, p.Prime ∧ 1136 * 1136 < p ∧ p < 1136 * (1136 + 1) :=
  ⟨1290503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, p.Prime ∧ 1137 * 1137 < p ∧ p < 1137 * (1137 + 1) :=
  ⟨1292783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, p.Prime ∧ 1138 * 1138 < p ∧ p < 1138 * (1138 + 1) :=
  ⟨1295051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, p.Prime ∧ 1139 * 1139 < p ∧ p < 1139 * (1139 + 1) :=
  ⟨1297333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, p.Prime ∧ 1140 * 1140 < p ∧ p < 1140 * (1140 + 1) :=
  ⟨1299601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, p.Prime ∧ 1141 * 1141 < p ∧ p < 1141 * (1141 + 1) :=
  ⟨1301887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, p.Prime ∧ 1142 * 1142 < p ∧ p < 1142 * (1142 + 1) :=
  ⟨1304167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, p.Prime ∧ 1143 * 1143 < p ∧ p < 1143 * (1143 + 1) :=
  ⟨1306451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, p.Prime ∧ 1144 * 1144 < p ∧ p < 1144 * (1144 + 1) :=
  ⟨1308737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, p.Prime ∧ 1145 * 1145 < p ∧ p < 1145 * (1145 + 1) :=
  ⟨1311029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, p.Prime ∧ 1146 * 1146 < p ∧ p < 1146 * (1146 + 1) :=
  ⟨1313317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, p.Prime ∧ 1147 * 1147 < p ∧ p < 1147 * (1147 + 1) :=
  ⟨1315621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, p.Prime ∧ 1148 * 1148 < p ∧ p < 1148 * (1148 + 1) :=
  ⟨1317917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, p.Prime ∧ 1149 * 1149 < p ∧ p < 1149 * (1149 + 1) :=
  ⟨1320211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, p.Prime ∧ 1150 * 1150 < p ∧ p < 1150 * (1150 + 1) :=
  ⟨1322501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, p.Prime ∧ 1151 * 1151 < p ∧ p < 1151 * (1151 + 1) :=
  ⟨1324819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, p.Prime ∧ 1152 * 1152 < p ∧ p < 1152 * (1152 + 1) :=
  ⟨1327111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, p.Prime ∧ 1153 * 1153 < p ∧ p < 1153 * (1153 + 1) :=
  ⟨1329437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, p.Prime ∧ 1154 * 1154 < p ∧ p < 1154 * (1154 + 1) :=
  ⟨1331719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, p.Prime ∧ 1155 * 1155 < p ∧ p < 1155 * (1155 + 1) :=
  ⟨1334057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p : ℕ, p.Prime ∧ 1156 * 1156 < p ∧ p < 1156 * (1156 + 1) :=
  ⟨1336337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p : ℕ, p.Prime ∧ 1157 * 1157 < p ∧ p < 1157 * (1157 + 1) :=
  ⟨1338653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p : ℕ, p.Prime ∧ 1158 * 1158 < p ∧ p < 1158 * (1158 + 1) :=
  ⟨1340981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p : ℕ, p.Prime ∧ 1159 * 1159 < p ∧ p < 1159 * (1159 + 1) :=
  ⟨1343299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p : ℕ, p.Prime ∧ 1160 * 1160 < p ∧ p < 1160 * (1160 + 1) :=
  ⟨1345621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p : ℕ, p.Prime ∧ 1161 * 1161 < p ∧ p < 1161 * (1161 + 1) :=
  ⟨1347937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p : ℕ, p.Prime ∧ 1162 * 1162 < p ∧ p < 1162 * (1162 + 1) :=
  ⟨1350247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p : ℕ, p.Prime ∧ 1163 * 1163 < p ∧ p < 1163 * (1163 + 1) :=
  ⟨1352597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p : ℕ, p.Prime ∧ 1164 * 1164 < p ∧ p < 1164 * (1164 + 1) :=
  ⟨1354901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p : ℕ, p.Prime ∧ 1165 * 1165 < p ∧ p < 1165 * (1165 + 1) :=
  ⟨1357333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p : ℕ, p.Prime ∧ 1166 * 1166 < p ∧ p < 1166 * (1166 + 1) :=
  ⟨1359563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p : ℕ, p.Prime ∧ 1167 * 1167 < p ∧ p < 1167 * (1167 + 1) :=
  ⟨1361903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p : ℕ, p.Prime ∧ 1168 * 1168 < p ∧ p < 1168 * (1168 + 1) :=
  ⟨1364239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p : ℕ, p.Prime ∧ 1169 * 1169 < p ∧ p < 1169 * (1169 + 1) :=
  ⟨1366577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p : ℕ, p.Prime ∧ 1170 * 1170 < p ∧ p < 1170 * (1170 + 1) :=
  ⟨1368907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p : ℕ, p.Prime ∧ 1171 * 1171 < p ∧ p < 1171 * (1171 + 1) :=
  ⟨1371259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p : ℕ, p.Prime ∧ 1172 * 1172 < p ∧ p < 1172 * (1172 + 1) :=
  ⟨1373591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p : ℕ, p.Prime ∧ 1173 * 1173 < p ∧ p < 1173 * (1173 + 1) :=
  ⟨1375937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p : ℕ, p.Prime ∧ 1174 * 1174 < p ∧ p < 1174 * (1174 + 1) :=
  ⟨1378277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p : ℕ, p.Prime ∧ 1175 * 1175 < p ∧ p < 1175 * (1175 + 1) :=
  ⟨1380629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p : ℕ, p.Prime ∧ 1176 * 1176 < p ∧ p < 1176 * (1176 + 1) :=
  ⟨1382977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p : ℕ, p.Prime ∧ 1177 * 1177 < p ∧ p < 1177 * (1177 + 1) :=
  ⟨1385333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p : ℕ, p.Prime ∧ 1178 * 1178 < p ∧ p < 1178 * (1178 + 1) :=
  ⟨1387691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p : ℕ, p.Prime ∧ 1179 * 1179 < p ∧ p < 1179 * (1179 + 1) :=
  ⟨1390043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p : ℕ, p.Prime ∧ 1180 * 1180 < p ∧ p < 1180 * (1180 + 1) :=
  ⟨1392407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p : ℕ, p.Prime ∧ 1181 * 1181 < p ∧ p < 1181 * (1181 + 1) :=
  ⟨1394777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p : ℕ, p.Prime ∧ 1182 * 1182 < p ∧ p < 1182 * (1182 + 1) :=
  ⟨1397131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p : ℕ, p.Prime ∧ 1183 * 1183 < p ∧ p < 1183 * (1183 + 1) :=
  ⟨1399493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p : ℕ, p.Prime ∧ 1184 * 1184 < p ∧ p < 1184 * (1184 + 1) :=
  ⟨1401857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p : ℕ, p.Prime ∧ 1185 * 1185 < p ∧ p < 1185 * (1185 + 1) :=
  ⟨1404229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p : ℕ, p.Prime ∧ 1186 * 1186 < p ∧ p < 1186 * (1186 + 1) :=
  ⟨1406609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p : ℕ, p.Prime ∧ 1187 * 1187 < p ∧ p < 1187 * (1187 + 1) :=
  ⟨1408987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p : ℕ, p.Prime ∧ 1188 * 1188 < p ∧ p < 1188 * (1188 + 1) :=
  ⟨1411369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p : ℕ, p.Prime ∧ 1189 * 1189 < p ∧ p < 1189 * (1189 + 1) :=
  ⟨1413749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p : ℕ, p.Prime ∧ 1190 * 1190 < p ∧ p < 1190 * (1190 + 1) :=
  ⟨1416109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p : ℕ, p.Prime ∧ 1191 * 1191 < p ∧ p < 1191 * (1191 + 1) :=
  ⟨1418491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p : ℕ, p.Prime ∧ 1192 * 1192 < p ∧ p < 1192 * (1192 + 1) :=
  ⟨1420879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p : ℕ, p.Prime ∧ 1193 * 1193 < p ∧ p < 1193 * (1193 + 1) :=
  ⟨1423259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p : ℕ, p.Prime ∧ 1194 * 1194 < p ∧ p < 1194 * (1194 + 1) :=
  ⟨1425649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p : ℕ, p.Prime ∧ 1195 * 1195 < p ∧ p < 1195 * (1195 + 1) :=
  ⟨1428029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p : ℕ, p.Prime ∧ 1196 * 1196 < p ∧ p < 1196 * (1196 + 1) :=
  ⟨1430419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p : ℕ, p.Prime ∧ 1197 * 1197 < p ∧ p < 1197 * (1197 + 1) :=
  ⟨1432813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p : ℕ, p.Prime ∧ 1198 * 1198 < p ∧ p < 1198 * (1198 + 1) :=
  ⟨1435219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p : ℕ, p.Prime ∧ 1199 * 1199 < p ∧ p < 1199 * (1199 + 1) :=
  ⟨1437607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p : ℕ, p.Prime ∧ 1200 * 1200 < p ∧ p < 1200 * (1200 + 1) :=
  ⟨1440011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p : ℕ, p.Prime ∧ 1201 * 1201 < p ∧ p < 1201 * (1201 + 1) :=
  ⟨1442411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p : ℕ, p.Prime ∧ 1202 * 1202 < p ∧ p < 1202 * (1202 + 1) :=
  ⟨1444811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p : ℕ, p.Prime ∧ 1203 * 1203 < p ∧ p < 1203 * (1203 + 1) :=
  ⟨1447213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p : ℕ, p.Prime ∧ 1204 * 1204 < p ∧ p < 1204 * (1204 + 1) :=
  ⟨1449619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p : ℕ, p.Prime ∧ 1205 * 1205 < p ∧ p < 1205 * (1205 + 1) :=
  ⟨1452047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p : ℕ, p.Prime ∧ 1206 * 1206 < p ∧ p < 1206 * (1206 + 1) :=
  ⟨1454441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p : ℕ, p.Prime ∧ 1207 * 1207 < p ∧ p < 1207 * (1207 + 1) :=
  ⟨1456867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p : ℕ, p.Prime ∧ 1208 * 1208 < p ∧ p < 1208 * (1208 + 1) :=
  ⟨1459277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p : ℕ, p.Prime ∧ 1209 * 1209 < p ∧ p < 1209 * (1209 + 1) :=
  ⟨1461683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p : ℕ, p.Prime ∧ 1210 * 1210 < p ∧ p < 1210 * (1210 + 1) :=
  ⟨1464101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p : ℕ, p.Prime ∧ 1211 * 1211 < p ∧ p < 1211 * (1211 + 1) :=
  ⟨1466533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p : ℕ, p.Prime ∧ 1212 * 1212 < p ∧ p < 1212 * (1212 + 1) :=
  ⟨1468949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p : ℕ, p.Prime ∧ 1213 * 1213 < p ∧ p < 1213 * (1213 + 1) :=
  ⟨1471397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p : ℕ, p.Prime ∧ 1214 * 1214 < p ∧ p < 1214 * (1214 + 1) :=
  ⟨1473803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p : ℕ, p.Prime ∧ 1215 * 1215 < p ∧ p < 1215 * (1215 + 1) :=
  ⟨1476227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p : ℕ, p.Prime ∧ 1216 * 1216 < p ∧ p < 1216 * (1216 + 1) :=
  ⟨1478663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p : ℕ, p.Prime ∧ 1217 * 1217 < p ∧ p < 1217 * (1217 + 1) :=
  ⟨1481099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p : ℕ, p.Prime ∧ 1218 * 1218 < p ∧ p < 1218 * (1218 + 1) :=
  ⟨1483529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p : ℕ, p.Prime ∧ 1219 * 1219 < p ∧ p < 1219 * (1219 + 1) :=
  ⟨1486003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p : ℕ, p.Prime ∧ 1220 * 1220 < p ∧ p < 1220 * (1220 + 1) :=
  ⟨1488413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p : ℕ, p.Prime ∧ 1221 * 1221 < p ∧ p < 1221 * (1221 + 1) :=
  ⟨1490843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p : ℕ, p.Prime ∧ 1222 * 1222 < p ∧ p < 1222 * (1222 + 1) :=
  ⟨1493291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p : ℕ, p.Prime ∧ 1223 * 1223 < p ∧ p < 1223 * (1223 + 1) :=
  ⟨1495751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p : ℕ, p.Prime ∧ 1224 * 1224 < p ∧ p < 1224 * (1224 + 1) :=
  ⟨1498213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p : ℕ, p.Prime ∧ 1225 * 1225 < p ∧ p < 1225 * (1225 + 1) :=
  ⟨1500643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p : ℕ, p.Prime ∧ 1226 * 1226 < p ∧ p < 1226 * (1226 + 1) :=
  ⟨1503091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p : ℕ, p.Prime ∧ 1227 * 1227 < p ∧ p < 1227 * (1227 + 1) :=
  ⟨1505563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p : ℕ, p.Prime ∧ 1228 * 1228 < p ∧ p < 1228 * (1228 + 1) :=
  ⟨1507993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p : ℕ, p.Prime ∧ 1229 * 1229 < p ∧ p < 1229 * (1229 + 1) :=
  ⟨1510469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p : ℕ, p.Prime ∧ 1230 * 1230 < p ∧ p < 1230 * (1230 + 1) :=
  ⟨1512923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p : ℕ, p.Prime ∧ 1231 * 1231 < p ∧ p < 1231 * (1231 + 1) :=
  ⟨1515377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p : ℕ, p.Prime ∧ 1232 * 1232 < p ∧ p < 1232 * (1232 + 1) :=
  ⟨1517837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p : ℕ, p.Prime ∧ 1233 * 1233 < p ∧ p < 1233 * (1233 + 1) :=
  ⟨1520291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p : ℕ, p.Prime ∧ 1234 * 1234 < p ∧ p < 1234 * (1234 + 1) :=
  ⟨1522769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p : ℕ, p.Prime ∧ 1235 * 1235 < p ∧ p < 1235 * (1235 + 1) :=
  ⟨1525229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p : ℕ, p.Prime ∧ 1236 * 1236 < p ∧ p < 1236 * (1236 + 1) :=
  ⟨1527703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p : ℕ, p.Prime ∧ 1237 * 1237 < p ∧ p < 1237 * (1237 + 1) :=
  ⟨1530173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p : ℕ, p.Prime ∧ 1238 * 1238 < p ∧ p < 1238 * (1238 + 1) :=
  ⟨1532647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p : ℕ, p.Prime ∧ 1239 * 1239 < p ∧ p < 1239 * (1239 + 1) :=
  ⟨1535123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p : ℕ, p.Prime ∧ 1240 * 1240 < p ∧ p < 1240 * (1240 + 1) :=
  ⟨1537607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p : ℕ, p.Prime ∧ 1241 * 1241 < p ∧ p < 1241 * (1241 + 1) :=
  ⟨1540087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p : ℕ, p.Prime ∧ 1242 * 1242 < p ∧ p < 1242 * (1242 + 1) :=
  ⟨1542571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p : ℕ, p.Prime ∧ 1243 * 1243 < p ∧ p < 1243 * (1243 + 1) :=
  ⟨1545059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p : ℕ, p.Prime ∧ 1244 * 1244 < p ∧ p < 1244 * (1244 + 1) :=
  ⟨1547537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p : ℕ, p.Prime ∧ 1245 * 1245 < p ∧ p < 1245 * (1245 + 1) :=
  ⟨1550027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p : ℕ, p.Prime ∧ 1246 * 1246 < p ∧ p < 1246 * (1246 + 1) :=
  ⟨1552517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p : ℕ, p.Prime ∧ 1247 * 1247 < p ∧ p < 1247 * (1247 + 1) :=
  ⟨1555013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p : ℕ, p.Prime ∧ 1248 * 1248 < p ∧ p < 1248 * (1248 + 1) :=
  ⟨1557509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p : ℕ, p.Prime ∧ 1249 * 1249 < p ∧ p < 1249 * (1249 + 1) :=
  ⟨1560007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p : ℕ, p.Prime ∧ 1250 * 1250 < p ∧ p < 1250 * (1250 + 1) :=
  ⟨1562513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1101_1120 (m : ℕ) (hlo : 1101 ≤ m) (hhi : m ≤ 1120) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
private theorem exists_block_1121_1140 (m : ℕ) (hlo : 1121 ≤ m) (hhi : m ≤ 1140) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
private theorem exists_block_1141_1160 (m : ℕ) (hlo : 1141 ≤ m) (hhi : m ≤ 1160) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
private theorem exists_block_1161_1180 (m : ℕ) (hlo : 1161 ≤ m) (hhi : m ≤ 1180) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
private theorem exists_block_1181_1200 (m : ℕ) (hlo : 1181 ≤ m) (hhi : m ≤ 1200) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
private theorem exists_block_1201_1220 (m : ℕ) (hlo : 1201 ≤ m) (hhi : m ≤ 1220) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
private theorem exists_block_1221_1240 (m : ℕ) (hlo : 1221 ≤ m) (hhi : m ≤ 1240) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
private theorem exists_block_1241_1250 (m : ℕ) (hlo : 1241 ≤ m) (hhi : m ≤ 1250) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250

private theorem exists_of_range (m : ℕ) (hn : 1100 < m) (hN : m ≤ 1250) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  rcases Nat.lt_or_ge m 1121 with h1121 | h1121
  · exact exists_block_1101_1120 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge m 1141 with h1141 | h1141
  · exact exists_block_1121_1140 m h1121 (Nat.lt_succ_iff.mp h1141)
  rcases Nat.lt_or_ge m 1161 with h1161 | h1161
  · exact exists_block_1141_1160 m h1141 (Nat.lt_succ_iff.mp h1161)
  rcases Nat.lt_or_ge m 1181 with h1181 | h1181
  · exact exists_block_1161_1180 m h1161 (Nat.lt_succ_iff.mp h1181)
  rcases Nat.lt_or_ge m 1201 with h1201 | h1201
  · exact exists_block_1181_1200 m h1181 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge m 1221 with h1221 | h1221
  · exact exists_block_1201_1220 m h1201 (Nat.lt_succ_iff.mp h1221)
  rcases Nat.lt_or_ge m 1241 with h1241 | h1241
  · exact exists_block_1221_1240 m h1221 (Nat.lt_succ_iff.mp h1241)
  exact exists_block_1241_1250 m h1241 hN

def H1 : Prop :=
  ∀ m : ℕ, 1100 < m → m ≤ 1250 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 1250 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 1250 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
