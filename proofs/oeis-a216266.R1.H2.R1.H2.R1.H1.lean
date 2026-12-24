import OMAReductions.R_oeis_a216266_R1_H2_R1_H2_R1

-- Take the first prime beyond each cube and verify the short upper bound.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ^ 3 ≤ p ∧ p ≤ i ^ 3 + i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1001 (i : ℕ) (lo : 1001 ≤ i) (hi : i ≤ 1010) : Row i := by
  interval_cases i
  · exact ⟨1003003003, by norm_num⟩
  · exact ⟨1006012037, by norm_num⟩
  · exact ⟨1009027039, by norm_num⟩
  · exact ⟨1012048067, by norm_num⟩
  · exact ⟨1015075141, by norm_num⟩
  · exact ⟨1018108229, by norm_num⟩
  · exact ⟨1021147357, by norm_num⟩
  · exact ⟨1024192567, by norm_num⟩
  · exact ⟨1027243769, by norm_num⟩
  · exact ⟨1030301021, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1011 (i : ℕ) (lo : 1011 ≤ i) (hi : i ≤ 1020) : Row i := by
  interval_cases i
  · exact ⟨1033364333, by norm_num⟩
  · exact ⟨1036433743, by norm_num⟩
  · exact ⟨1039509227, by norm_num⟩
  · exact ⟨1042590749, by norm_num⟩
  · exact ⟨1045678379, by norm_num⟩
  · exact ⟨1048772099, by norm_num⟩
  · exact ⟨1051871917, by norm_num⟩
  · exact ⟨1054977877, by norm_num⟩
  · exact ⟨1058089889, by norm_num⟩
  · exact ⟨1061208011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1021 (i : ℕ) (lo : 1021 ≤ i) (hi : i ≤ 1030) : Row i := by
  interval_cases i
  · exact ⟨1064332267, by norm_num⟩
  · exact ⟨1067462681, by norm_num⟩
  · exact ⟨1070599169, by norm_num⟩
  · exact ⟨1073741827, by norm_num⟩
  · exact ⟨1076890627, by norm_num⟩
  · exact ⟨1080045583, by norm_num⟩
  · exact ⟨1083206693, by norm_num⟩
  · exact ⟨1086373957, by norm_num⟩
  · exact ⟨1089547423, by norm_num⟩
  · exact ⟨1092727043, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1031 (i : ℕ) (lo : 1031 ≤ i) (hi : i ≤ 1040) : Row i := by
  interval_cases i
  · exact ⟨1095912793, by norm_num⟩
  · exact ⟨1099104829, by norm_num⟩
  · exact ⟨1102302953, by norm_num⟩
  · exact ⟨1105507327, by norm_num⟩
  · exact ⟨1108717877, by norm_num⟩
  · exact ⟨1111934687, by norm_num⟩
  · exact ⟨1115157679, by norm_num⟩
  · exact ⟨1118386879, by norm_num⟩
  · exact ⟨1121622323, by norm_num⟩
  · exact ⟨1124864003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1041 (i : ℕ) (lo : 1041 ≤ i) (hi : i ≤ 1050) : Row i := by
  interval_cases i
  · exact ⟨1128111949, by norm_num⟩
  · exact ⟨1131366091, by norm_num⟩
  · exact ⟨1134626527, by norm_num⟩
  · exact ⟨1137893201, by norm_num⟩
  · exact ⟨1141166167, by norm_num⟩
  · exact ⟨1144445353, by norm_num⟩
  · exact ⟨1147730863, by norm_num⟩
  · exact ⟨1151022599, by norm_num⟩
  · exact ⟨1154320667, by norm_num⟩
  · exact ⟨1157625019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1051 (i : ℕ) (lo : 1051 ≤ i) (hi : i ≤ 1060) : Row i := by
  interval_cases i
  · exact ⟨1160935667, by norm_num⟩
  · exact ⟨1164252629, by norm_num⟩
  · exact ⟨1167575879, by norm_num⟩
  · exact ⟨1170905507, by norm_num⟩
  · exact ⟨1174241417, by norm_num⟩
  · exact ⟨1177583621, by norm_num⟩
  · exact ⟨1180932209, by norm_num⟩
  · exact ⟨1184287187, by norm_num⟩
  · exact ⟨1187648383, by norm_num⟩
  · exact ⟨1191016133, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1061 (i : ℕ) (lo : 1061 ≤ i) (hi : i ≤ 1070) : Row i := by
  interval_cases i
  · exact ⟨1194389993, by norm_num⟩
  · exact ⟨1197770369, by norm_num⟩
  · exact ⟨1201157059, by norm_num⟩
  · exact ⟨1204550153, by norm_num⟩
  · exact ⟨1207949629, by norm_num⟩
  · exact ⟨1211355517, by norm_num⟩
  · exact ⟨1214767783, by norm_num⟩
  · exact ⟨1218186439, by norm_num⟩
  · exact ⟨1221611519, by norm_num⟩
  · exact ⟨1225043023, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1071 (i : ℕ) (lo : 1071 ≤ i) (hi : i ≤ 1080) : Row i := by
  interval_cases i
  · exact ⟨1228480931, by norm_num⟩
  · exact ⟨1231925257, by norm_num⟩
  · exact ⟨1235376031, by norm_num⟩
  · exact ⟨1238833243, by norm_num⟩
  · exact ⟨1242296897, by norm_num⟩
  · exact ⟨1245766981, by norm_num⟩
  · exact ⟨1249243561, by norm_num⟩
  · exact ⟨1252726577, by norm_num⟩
  · exact ⟨1256216041, by norm_num⟩
  · exact ⟨1259712029, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1081 (i : ℕ) (lo : 1081 ≤ i) (hi : i ≤ 1090) : Row i := by
  interval_cases i
  · exact ⟨1263214453, by norm_num⟩
  · exact ⟨1266723389, by norm_num⟩
  · exact ⟨1270238797, by norm_num⟩
  · exact ⟨1273760743, by norm_num⟩
  · exact ⟨1277289131, by norm_num⟩
  · exact ⟨1280824087, by norm_num⟩
  · exact ⟨1284365519, by norm_num⟩
  · exact ⟨1287913481, by norm_num⟩
  · exact ⟨1291468007, by norm_num⟩
  · exact ⟨1295029031, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1091 (i : ℕ) (lo : 1091 ≤ i) (hi : i ≤ 1100) : Row i := by
  interval_cases i
  · exact ⟨1298596573, by norm_num⟩
  · exact ⟨1302170693, by norm_num⟩
  · exact ⟨1305751367, by norm_num⟩
  · exact ⟨1309338637, by norm_num⟩
  · exact ⟨1312932403, by norm_num⟩
  · exact ⟨1316532761, by norm_num⟩
  · exact ⟨1320139679, by norm_num⟩
  · exact ⟨1323753203, by norm_num⟩
  · exact ⟨1327373303, by norm_num⟩
  · exact ⟨1331000017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1101 (i : ℕ) (lo : 1101 ≤ i) (hi : i ≤ 1110) : Row i := by
  interval_cases i
  · exact ⟨1334633323, by norm_num⟩
  · exact ⟨1338273229, by norm_num⟩
  · exact ⟨1341919729, by norm_num⟩
  · exact ⟨1345572869, by norm_num⟩
  · exact ⟨1349232649, by norm_num⟩
  · exact ⟨1352899019, by norm_num⟩
  · exact ⟨1356572057, by norm_num⟩
  · exact ⟨1360251751, by norm_num⟩
  · exact ⟨1363938053, by norm_num⟩
  · exact ⟨1367631017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1111 (i : ℕ) (lo : 1111 ≤ i) (hi : i ≤ 1120) : Row i := by
  interval_cases i
  · exact ⟨1371330637, by norm_num⟩
  · exact ⟨1375036931, by norm_num⟩
  · exact ⟨1378749901, by norm_num⟩
  · exact ⟨1382469551, by norm_num⟩
  · exact ⟨1386195887, by norm_num⟩
  · exact ⟨1389928901, by norm_num⟩
  · exact ⟨1393668629, by norm_num⟩
  · exact ⟨1397415043, by norm_num⟩
  · exact ⟨1401168179, by norm_num⟩
  · exact ⟨1404928033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1121 (i : ℕ) (lo : 1121 ≤ i) (hi : i ≤ 1130) : Row i := by
  interval_cases i
  · exact ⟨1408694563, by norm_num⟩
  · exact ⟨1412467873, by norm_num⟩
  · exact ⟨1416247891, by norm_num⟩
  · exact ⟨1420034657, by norm_num⟩
  · exact ⟨1423828129, by norm_num⟩
  · exact ⟨1427628379, by norm_num⟩
  · exact ⟨1431435409, by norm_num⟩
  · exact ⟨1435249171, by norm_num⟩
  · exact ⟨1439069699, by norm_num⟩
  · exact ⟨1442897023, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1131 (i : ℕ) (lo : 1131 ≤ i) (hi : i ≤ 1140) : Row i := by
  interval_cases i
  · exact ⟨1446731101, by norm_num⟩
  · exact ⟨1450572001, by norm_num⟩
  · exact ⟨1454419639, by norm_num⟩
  · exact ⟨1458274109, by norm_num⟩
  · exact ⟨1462135393, by norm_num⟩
  · exact ⟨1466003459, by norm_num⟩
  · exact ⟨1469878363, by norm_num⟩
  · exact ⟨1473760103, by norm_num⟩
  · exact ⟨1477648633, by norm_num⟩
  · exact ⟨1481544037, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1141 (i : ℕ) (lo : 1141 ≤ i) (hi : i ≤ 1150) : Row i := by
  interval_cases i
  · exact ⟨1485446227, by norm_num⟩
  · exact ⟨1489355323, by norm_num⟩
  · exact ⟨1493271223, by norm_num⟩
  · exact ⟨1497194009, by norm_num⟩
  · exact ⟨1501123627, by norm_num⟩
  · exact ⟨1505060143, by norm_num⟩
  · exact ⟨1509003539, by norm_num⟩
  · exact ⟨1512953801, by norm_num⟩
  · exact ⟨1516910959, by norm_num⟩
  · exact ⟨1520875039, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1151 (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1160) : Row i := by
  interval_cases i
  · exact ⟨1524845953, by norm_num⟩
  · exact ⟨1528823833, by norm_num⟩
  · exact ⟨1532808631, by norm_num⟩
  · exact ⟨1536800281, by norm_num⟩
  · exact ⟨1540798879, by norm_num⟩
  · exact ⟨1544804447, by norm_num⟩
  · exact ⟨1548816911, by norm_num⟩
  · exact ⟨1552836319, by norm_num⟩
  · exact ⟨1556862721, by norm_num⟩
  · exact ⟨1560896017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1161 (i : ℕ) (lo : 1161 ≤ i) (hi : i ≤ 1170) : Row i := by
  interval_cases i
  · exact ⟨1564936333, by norm_num⟩
  · exact ⟨1568983541, by norm_num⟩
  · exact ⟨1573037771, by norm_num⟩
  · exact ⟨1577098949, by norm_num⟩
  · exact ⟨1581167149, by norm_num⟩
  · exact ⟨1585242301, by norm_num⟩
  · exact ⟨1589324467, by norm_num⟩
  · exact ⟨1593413639, by norm_num⟩
  · exact ⟨1597509821, by norm_num⟩
  · exact ⟨1601613077, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1171 (i : ℕ) (lo : 1171 ≤ i) (hi : i ≤ 1180) : Row i := by
  interval_cases i
  · exact ⟨1605723233, by norm_num⟩
  · exact ⟨1609840451, by norm_num⟩
  · exact ⟨1613964721, by norm_num⟩
  · exact ⟨1618096033, by norm_num⟩
  · exact ⟨1622234387, by norm_num⟩
  · exact ⟨1626379819, by norm_num⟩
  · exact ⟨1630532249, by norm_num⟩
  · exact ⟨1634691757, by norm_num⟩
  · exact ⟨1638858343, by norm_num⟩
  · exact ⟨1643032003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1181 (i : ℕ) (lo : 1181 ≤ i) (hi : i ≤ 1190) : Row i := by
  interval_cases i
  · exact ⟨1647212767, by norm_num⟩
  · exact ⟨1651400579, by norm_num⟩
  · exact ⟨1655595493, by norm_num⟩
  · exact ⟨1659797537, by norm_num⟩
  · exact ⟨1664006627, by norm_num⟩
  · exact ⟨1668222863, by norm_num⟩
  · exact ⟨1672446221, by norm_num⟩
  · exact ⟨1676676713, by norm_num⟩
  · exact ⟨1680914293, by norm_num⟩
  · exact ⟨1685159011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1191 (i : ℕ) (lo : 1191 ≤ i) (hi : i ≤ 1200) : Row i := by
  interval_cases i
  · exact ⟨1689410917, by norm_num⟩
  · exact ⟨1693669921, by norm_num⟩
  · exact ⟨1697936059, by norm_num⟩
  · exact ⟨1702209389, by norm_num⟩
  · exact ⟨1706489881, by norm_num⟩
  · exact ⟨1710777539, by norm_num⟩
  · exact ⟨1715072399, by norm_num⟩
  · exact ⟨1719374399, by norm_num⟩
  · exact ⟨1723683613, by norm_num⟩
  · exact ⟨1728000013, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1201 (i : ℕ) (lo : 1201 ≤ i) (hi : i ≤ 1210) : Row i := by
  interval_cases i
  · exact ⟨1732323623, by norm_num⟩
  · exact ⟨1736654411, by norm_num⟩
  · exact ⟨1740992453, by norm_num⟩
  · exact ⟨1745337677, by norm_num⟩
  · exact ⟨1749690143, by norm_num⟩
  · exact ⟨1754049839, by norm_num⟩
  · exact ⟨1758416761, by norm_num⟩
  · exact ⟨1762790917, by norm_num⟩
  · exact ⟨1767172367, by norm_num⟩
  · exact ⟨1771561009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1211 (i : ℕ) (lo : 1211 ≤ i) (hi : i ≤ 1220) : Row i := by
  interval_cases i
  · exact ⟨1775956967, by norm_num⟩
  · exact ⟨1780360171, by norm_num⟩
  · exact ⟨1784770613, by norm_num⟩
  · exact ⟨1789188347, by norm_num⟩
  · exact ⟨1793613391, by norm_num⟩
  · exact ⟨1798045741, by norm_num⟩
  · exact ⟨1802485351, by norm_num⟩
  · exact ⟨1806932269, by norm_num⟩
  · exact ⟨1811386469, by norm_num⟩
  · exact ⟨1815848009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1221 (i : ℕ) (lo : 1221 ≤ i) (hi : i ≤ 1230) : Row i := by
  interval_cases i
  · exact ⟨1820316881, by norm_num⟩
  · exact ⟨1824793057, by norm_num⟩
  · exact ⟨1829276573, by norm_num⟩
  · exact ⟨1833767431, by norm_num⟩
  · exact ⟨1838265647, by norm_num⟩
  · exact ⟨1842771187, by norm_num⟩
  · exact ⟨1847284121, by norm_num⟩
  · exact ⟨1851804377, by norm_num⟩
  · exact ⟨1856332003, by norm_num⟩
  · exact ⟨1860867007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1231 (i : ℕ) (lo : 1231 ≤ i) (hi : i ≤ 1240) : Row i := by
  interval_cases i
  · exact ⟨1865409419, by norm_num⟩
  · exact ⟨1869959171, by norm_num⟩
  · exact ⟨1874516341, by norm_num⟩
  · exact ⟨1879080913, by norm_num⟩
  · exact ⟨1883652889, by norm_num⟩
  · exact ⟨1888232273, by norm_num⟩
  · exact ⟨1892819069, by norm_num⟩
  · exact ⟨1897413319, by norm_num⟩
  · exact ⟨1902014929, by norm_num⟩
  · exact ⟨1906624009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1241 (i : ℕ) (lo : 1241 ≤ i) (hi : i ≤ 1250) : Row i := by
  interval_cases i
  · exact ⟨1911240559, by norm_num⟩
  · exact ⟨1915864493, by norm_num⟩
  · exact ⟨1920495931, by norm_num⟩
  · exact ⟨1925134789, by norm_num⟩
  · exact ⟨1929781127, by norm_num⟩
  · exact ⟨1934434991, by norm_num⟩
  · exact ⟨1939096253, by norm_num⟩
  · exact ⟨1943764997, by norm_num⟩
  · exact ⟨1948441283, by norm_num⟩
  · exact ⟨1953125011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1251 (i : ℕ) (lo : 1251 ≤ i) (hi : i ≤ 1260) : Row i := by
  interval_cases i
  · exact ⟨1957816363, by norm_num⟩
  · exact ⟨1962515011, by norm_num⟩
  · exact ⟨1967221307, by norm_num⟩
  · exact ⟨1971935071, by norm_num⟩
  · exact ⟨1976656403, by norm_num⟩
  · exact ⟨1981385257, by norm_num⟩
  · exact ⟨1986121619, by norm_num⟩
  · exact ⟨1990865587, by norm_num⟩
  · exact ⟨1995616981, by norm_num⟩
  · exact ⟨2000376017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1261 (i : ℕ) (lo : 1261 ≤ i) (hi : i ≤ 1270) : Row i := by
  interval_cases i
  · exact ⟨2005142603, by norm_num⟩
  · exact ⟨2009916739, by norm_num⟩
  · exact ⟨2014698449, by norm_num⟩
  · exact ⟨2019487763, by norm_num⟩
  · exact ⟨2024284667, by norm_num⟩
  · exact ⟨2029089107, by norm_num⟩
  · exact ⟨2033901169, by norm_num⟩
  · exact ⟨2038720837, by norm_num⟩
  · exact ⟨2043548123, by norm_num⟩
  · exact ⟨2048383031, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1271 (i : ℕ) (lo : 1271 ≤ i) (hi : i ≤ 1280) : Row i := by
  interval_cases i
  · exact ⟨2053225529, by norm_num⟩
  · exact ⟨2058075659, by norm_num⟩
  · exact ⟨2062933427, by norm_num⟩
  · exact ⟨2067798841, by norm_num⟩
  · exact ⟨2072671891, by norm_num⟩
  · exact ⟨2077552591, by norm_num⟩
  · exact ⟨2082440939, by norm_num⟩
  · exact ⟨2087336957, by norm_num⟩
  · exact ⟨2092240669, by norm_num⟩
  · exact ⟨2097152003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1281 (i : ℕ) (lo : 1281 ≤ i) (hi : i ≤ 1290) : Row i := by
  interval_cases i
  · exact ⟨2102071043, by norm_num⟩
  · exact ⟨2106997771, by norm_num⟩
  · exact ⟨2111932189, by norm_num⟩
  · exact ⟨2116874327, by norm_num⟩
  · exact ⟨2121824141, by norm_num⟩
  · exact ⟨2126781661, by norm_num⟩
  · exact ⟨2131746917, by norm_num⟩
  · exact ⟨2136719891, by norm_num⟩
  · exact ⟨2141700593, by norm_num⟩
  · exact ⟨2146689037, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1291 (i : ℕ) (lo : 1291 ≤ i) (hi : i ≤ 1300) : Row i := by
  interval_cases i
  · exact ⟨2151685183, by norm_num⟩
  · exact ⟨2156689097, by norm_num⟩
  · exact ⟨2161700767, by norm_num⟩
  · exact ⟨2166720187, by norm_num⟩
  · exact ⟨2171747381, by norm_num⟩
  · exact ⟨2176782371, by norm_num⟩
  · exact ⟨2181825091, by norm_num⟩
  · exact ⟨2186875601, by norm_num⟩
  · exact ⟨2191933927, by norm_num⟩
  · exact ⟨2197000031, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1001 ≤ i) (hi : i ≤ 1300) : Row i := by
  by_cases hb1001 : i ≤ 1010
  · exact cases1001 i (by omega) hb1001
  by_cases hb1011 : i ≤ 1020
  · exact cases1011 i (by omega) hb1011
  by_cases hb1021 : i ≤ 1030
  · exact cases1021 i (by omega) hb1021
  by_cases hb1031 : i ≤ 1040
  · exact cases1031 i (by omega) hb1031
  by_cases hb1041 : i ≤ 1050
  · exact cases1041 i (by omega) hb1041
  by_cases hb1051 : i ≤ 1060
  · exact cases1051 i (by omega) hb1051
  by_cases hb1061 : i ≤ 1070
  · exact cases1061 i (by omega) hb1061
  by_cases hb1071 : i ≤ 1080
  · exact cases1071 i (by omega) hb1071
  by_cases hb1081 : i ≤ 1090
  · exact cases1081 i (by omega) hb1081
  by_cases hb1091 : i ≤ 1100
  · exact cases1091 i (by omega) hb1091
  by_cases hb1101 : i ≤ 1110
  · exact cases1101 i (by omega) hb1101
  by_cases hb1111 : i ≤ 1120
  · exact cases1111 i (by omega) hb1111
  by_cases hb1121 : i ≤ 1130
  · exact cases1121 i (by omega) hb1121
  by_cases hb1131 : i ≤ 1140
  · exact cases1131 i (by omega) hb1131
  by_cases hb1141 : i ≤ 1150
  · exact cases1141 i (by omega) hb1141
  by_cases hb1151 : i ≤ 1160
  · exact cases1151 i (by omega) hb1151
  by_cases hb1161 : i ≤ 1170
  · exact cases1161 i (by omega) hb1161
  by_cases hb1171 : i ≤ 1180
  · exact cases1171 i (by omega) hb1171
  by_cases hb1181 : i ≤ 1190
  · exact cases1181 i (by omega) hb1181
  by_cases hb1191 : i ≤ 1200
  · exact cases1191 i (by omega) hb1191
  by_cases hb1201 : i ≤ 1210
  · exact cases1201 i (by omega) hb1201
  by_cases hb1211 : i ≤ 1220
  · exact cases1211 i (by omega) hb1211
  by_cases hb1221 : i ≤ 1230
  · exact cases1221 i (by omega) hb1221
  by_cases hb1231 : i ≤ 1240
  · exact cases1231 i (by omega) hb1231
  by_cases hb1241 : i ≤ 1250
  · exact cases1241 i (by omega) hb1241
  by_cases hb1251 : i ≤ 1260
  · exact cases1251 i (by omega) hb1251
  by_cases hb1261 : i ≤ 1270
  · exact cases1261 i (by omega) hb1261
  by_cases hb1271 : i ≤ 1280
  · exact cases1271 i (by omega) hb1271
  by_cases hb1281 : i ≤ 1290
  · exact cases1281 i (by omega) hb1281
  exact cases1291 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a216266_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
