import OMAReductions.R_oeis_a064915_R1
import Mathlib

/-
  Every odd n with 1260 < n ≤ 1410 is p + 4q with p, q prime.
  The leftover is every odd n > 1410.
-/

namespace OMA.R_oeis_a064915_R1_H1_R1

private theorem exists_1261 (ho : 1261 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1261 = p + q * 2 ^ 2 :=
  ⟨1249, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (ho : 1262 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1262 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1263 (ho : 1263 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1263 = p + q * 2 ^ 2 :=
  ⟨1187, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (ho : 1264 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1264 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1265 (ho : 1265 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1265 = p + q * 2 ^ 2 :=
  ⟨1237, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (ho : 1266 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1266 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1267 (ho : 1267 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1267 = p + q * 2 ^ 2 :=
  ⟨1259, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (ho : 1268 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1268 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1269 (ho : 1269 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1269 = p + q * 2 ^ 2 :=
  ⟨1249, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (ho : 1270 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1270 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1271 (ho : 1271 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1271 = p + q * 2 ^ 2 :=
  ⟨1259, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (ho : 1272 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1272 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1273 (ho : 1273 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1273 = p + q * 2 ^ 2 :=
  ⟨1229, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (ho : 1274 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1274 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1275 (ho : 1275 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1275 = p + q * 2 ^ 2 :=
  ⟨1231, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (ho : 1276 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1276 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1277 (ho : 1277 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1277 = p + q * 2 ^ 2 :=
  ⟨1249, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (ho : 1278 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1278 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1279 (ho : 1279 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1279 = p + q * 2 ^ 2 :=
  ⟨1259, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (ho : 1280 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1280 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1281 (ho : 1281 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1281 = p + q * 2 ^ 2 :=
  ⟨1237, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (ho : 1282 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1282 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1283 (ho : 1283 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1283 = p + q * 2 ^ 2 :=
  ⟨1231, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (ho : 1284 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1284 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1285 (ho : 1285 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1285 = p + q * 2 ^ 2 :=
  ⟨1277, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (ho : 1286 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1286 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1287 (ho : 1287 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1287 = p + q * 2 ^ 2 :=
  ⟨1279, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (ho : 1288 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1288 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1289 (ho : 1289 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1289 = p + q * 2 ^ 2 :=
  ⟨1277, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (ho : 1290 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1290 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1291 (ho : 1291 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1291 = p + q * 2 ^ 2 :=
  ⟨1283, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (ho : 1292 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1292 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1293 (ho : 1293 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1293 = p + q * 2 ^ 2 :=
  ⟨1249, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (ho : 1294 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1294 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1295 (ho : 1295 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1295 = p + q * 2 ^ 2 :=
  ⟨1283, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (ho : 1296 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1296 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1297 (ho : 1297 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1297 = p + q * 2 ^ 2 :=
  ⟨1289, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (ho : 1298 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1298 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1299 (ho : 1299 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1299 = p + q * 2 ^ 2 :=
  ⟨1291, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (ho : 1300 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1300 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1301 (ho : 1301 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1301 = p + q * 2 ^ 2 :=
  ⟨1289, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (ho : 1302 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1302 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1303 (ho : 1303 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1303 = p + q * 2 ^ 2 :=
  ⟨1291, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (ho : 1304 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1304 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1305 (ho : 1305 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1305 = p + q * 2 ^ 2 :=
  ⟨1297, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (ho : 1306 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1306 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1307 (ho : 1307 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1307 = p + q * 2 ^ 2 :=
  ⟨1279, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (ho : 1308 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1308 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1309 (ho : 1309 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1309 = p + q * 2 ^ 2 :=
  ⟨1301, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (ho : 1310 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1310 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1311 (ho : 1311 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1311 = p + q * 2 ^ 2 :=
  ⟨1303, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (ho : 1312 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1312 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1313 (ho : 1313 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1313 = p + q * 2 ^ 2 :=
  ⟨1301, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (ho : 1314 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1314 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1315 (ho : 1315 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1315 = p + q * 2 ^ 2 :=
  ⟨1307, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (ho : 1316 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1316 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1317 (ho : 1317 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1317 = p + q * 2 ^ 2 :=
  ⟨1297, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (ho : 1318 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1318 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1319 (ho : 1319 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1319 = p + q * 2 ^ 2 :=
  ⟨1307, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (ho : 1320 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1320 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1321 (ho : 1321 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1321 = p + q * 2 ^ 2 :=
  ⟨1301, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (ho : 1322 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1322 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1323 (ho : 1323 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1323 = p + q * 2 ^ 2 :=
  ⟨1303, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (ho : 1324 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1324 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1325 (ho : 1325 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1325 = p + q * 2 ^ 2 :=
  ⟨1297, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (ho : 1326 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1326 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1327 (ho : 1327 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1327 = p + q * 2 ^ 2 :=
  ⟨1319, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (ho : 1328 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1328 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1329 (ho : 1329 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1329 = p + q * 2 ^ 2 :=
  ⟨1321, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (ho : 1330 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1330 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1331 (ho : 1331 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1331 = p + q * 2 ^ 2 :=
  ⟨1319, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (ho : 1332 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1332 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1333 (ho : 1333 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1333 = p + q * 2 ^ 2 :=
  ⟨1321, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (ho : 1334 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1334 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1335 (ho : 1335 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1335 = p + q * 2 ^ 2 :=
  ⟨1327, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (ho : 1336 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1336 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1337 (ho : 1337 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1337 = p + q * 2 ^ 2 :=
  ⟨1213, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (ho : 1338 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1338 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1339 (ho : 1339 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1339 = p + q * 2 ^ 2 :=
  ⟨1327, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (ho : 1340 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1340 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1341 (ho : 1341 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1341 = p + q * 2 ^ 2 :=
  ⟨1321, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (ho : 1342 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1342 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1343 (ho : 1343 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1343 = p + q * 2 ^ 2 :=
  ⟨1291, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (ho : 1344 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1344 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1345 (ho : 1345 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1345 = p + q * 2 ^ 2 :=
  ⟨1301, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (ho : 1346 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1346 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1347 (ho : 1347 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1347 = p + q * 2 ^ 2 :=
  ⟨1327, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (ho : 1348 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1348 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1349 (ho : 1349 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1349 = p + q * 2 ^ 2 :=
  ⟨1321, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (ho : 1350 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1350 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1351 (ho : 1351 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1351 = p + q * 2 ^ 2 :=
  ⟨1307, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (ho : 1352 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1352 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1353 (ho : 1353 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1353 = p + q * 2 ^ 2 :=
  ⟨1301, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (ho : 1354 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1354 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1355 (ho : 1355 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1355 = p + q * 2 ^ 2 :=
  ⟨1327, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (ho : 1356 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1356 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1357 (ho : 1357 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1357 = p + q * 2 ^ 2 :=
  ⟨1289, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (ho : 1358 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1358 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1359 (ho : 1359 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1359 = p + q * 2 ^ 2 :=
  ⟨1307, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (ho : 1360 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1360 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1361 (ho : 1361 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1361 = p + q * 2 ^ 2 :=
  ⟨1237, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (ho : 1362 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1362 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1363 (ho : 1363 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1363 = p + q * 2 ^ 2 :=
  ⟨1319, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (ho : 1364 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1364 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1365 (ho : 1365 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1365 = p + q * 2 ^ 2 :=
  ⟨1321, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (ho : 1366 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1366 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1367 (ho : 1367 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1367 = p + q * 2 ^ 2 :=
  ⟨1291, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (ho : 1368 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1368 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1369 (ho : 1369 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1369 = p + q * 2 ^ 2 :=
  ⟨1361, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (ho : 1370 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1370 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1371 (ho : 1371 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1371 = p + q * 2 ^ 2 :=
  ⟨1327, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (ho : 1372 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1372 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1373 (ho : 1373 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1373 = p + q * 2 ^ 2 :=
  ⟨1361, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (ho : 1374 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1374 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1375 (ho : 1375 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1375 = p + q * 2 ^ 2 :=
  ⟨1367, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (ho : 1376 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1376 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1377 (ho : 1377 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1377 = p + q * 2 ^ 2 :=
  ⟨1301, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (ho : 1378 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1378 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1379 (ho : 1379 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1379 = p + q * 2 ^ 2 :=
  ⟨1367, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (ho : 1380 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1380 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1381 (ho : 1381 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1381 = p + q * 2 ^ 2 :=
  ⟨1373, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (ho : 1382 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1382 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1383 (ho : 1383 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1383 = p + q * 2 ^ 2 :=
  ⟨1307, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (ho : 1384 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1384 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1385 (ho : 1385 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1385 = p + q * 2 ^ 2 :=
  ⟨1373, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (ho : 1386 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1386 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1387 (ho : 1387 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1387 = p + q * 2 ^ 2 :=
  ⟨1367, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (ho : 1388 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1388 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1389 (ho : 1389 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1389 = p + q * 2 ^ 2 :=
  ⟨1381, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (ho : 1390 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1390 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1391 (ho : 1391 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1391 = p + q * 2 ^ 2 :=
  ⟨1123, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (ho : 1392 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1392 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1393 (ho : 1393 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1393 = p + q * 2 ^ 2 :=
  ⟨1381, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (ho : 1394 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1394 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1395 (ho : 1395 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1395 = p + q * 2 ^ 2 :=
  ⟨1367, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (ho : 1396 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1396 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1397 (ho : 1397 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1397 = p + q * 2 ^ 2 :=
  ⟨1321, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (ho : 1398 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1398 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1399 (ho : 1399 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1399 = p + q * 2 ^ 2 :=
  ⟨1307, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (ho : 1400 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1400 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1401 (ho : 1401 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1401 = p + q * 2 ^ 2 :=
  ⟨1381, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (ho : 1402 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1402 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1403 (ho : 1403 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1403 = p + q * 2 ^ 2 :=
  ⟨1327, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (ho : 1404 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1404 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1405 (ho : 1405 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1405 = p + q * 2 ^ 2 :=
  ⟨1361, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (ho : 1406 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1406 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1407 (ho : 1407 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1407 = p + q * 2 ^ 2 :=
  ⟨1399, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (ho : 1408 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1408 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1409 (ho : 1409 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1409 = p + q * 2 ^ 2 :=
  ⟨1381, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (ho : 1410 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1410 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_block_1261_1280 (n : ℕ) (hlo : 1261 ≤ n) (hhi : n ≤ 1280) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1261 ho
  · exact exists_1262 ho
  · exact exists_1263 ho
  · exact exists_1264 ho
  · exact exists_1265 ho
  · exact exists_1266 ho
  · exact exists_1267 ho
  · exact exists_1268 ho
  · exact exists_1269 ho
  · exact exists_1270 ho
  · exact exists_1271 ho
  · exact exists_1272 ho
  · exact exists_1273 ho
  · exact exists_1274 ho
  · exact exists_1275 ho
  · exact exists_1276 ho
  · exact exists_1277 ho
  · exact exists_1278 ho
  · exact exists_1279 ho
  · exact exists_1280 ho
private theorem exists_block_1281_1300 (n : ℕ) (hlo : 1281 ≤ n) (hhi : n ≤ 1300) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1281 ho
  · exact exists_1282 ho
  · exact exists_1283 ho
  · exact exists_1284 ho
  · exact exists_1285 ho
  · exact exists_1286 ho
  · exact exists_1287 ho
  · exact exists_1288 ho
  · exact exists_1289 ho
  · exact exists_1290 ho
  · exact exists_1291 ho
  · exact exists_1292 ho
  · exact exists_1293 ho
  · exact exists_1294 ho
  · exact exists_1295 ho
  · exact exists_1296 ho
  · exact exists_1297 ho
  · exact exists_1298 ho
  · exact exists_1299 ho
  · exact exists_1300 ho
private theorem exists_block_1301_1320 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1320) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1301 ho
  · exact exists_1302 ho
  · exact exists_1303 ho
  · exact exists_1304 ho
  · exact exists_1305 ho
  · exact exists_1306 ho
  · exact exists_1307 ho
  · exact exists_1308 ho
  · exact exists_1309 ho
  · exact exists_1310 ho
  · exact exists_1311 ho
  · exact exists_1312 ho
  · exact exists_1313 ho
  · exact exists_1314 ho
  · exact exists_1315 ho
  · exact exists_1316 ho
  · exact exists_1317 ho
  · exact exists_1318 ho
  · exact exists_1319 ho
  · exact exists_1320 ho
private theorem exists_block_1321_1340 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1340) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1321 ho
  · exact exists_1322 ho
  · exact exists_1323 ho
  · exact exists_1324 ho
  · exact exists_1325 ho
  · exact exists_1326 ho
  · exact exists_1327 ho
  · exact exists_1328 ho
  · exact exists_1329 ho
  · exact exists_1330 ho
  · exact exists_1331 ho
  · exact exists_1332 ho
  · exact exists_1333 ho
  · exact exists_1334 ho
  · exact exists_1335 ho
  · exact exists_1336 ho
  · exact exists_1337 ho
  · exact exists_1338 ho
  · exact exists_1339 ho
  · exact exists_1340 ho
private theorem exists_block_1341_1360 (n : ℕ) (hlo : 1341 ≤ n) (hhi : n ≤ 1360) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1341 ho
  · exact exists_1342 ho
  · exact exists_1343 ho
  · exact exists_1344 ho
  · exact exists_1345 ho
  · exact exists_1346 ho
  · exact exists_1347 ho
  · exact exists_1348 ho
  · exact exists_1349 ho
  · exact exists_1350 ho
  · exact exists_1351 ho
  · exact exists_1352 ho
  · exact exists_1353 ho
  · exact exists_1354 ho
  · exact exists_1355 ho
  · exact exists_1356 ho
  · exact exists_1357 ho
  · exact exists_1358 ho
  · exact exists_1359 ho
  · exact exists_1360 ho
private theorem exists_block_1361_1380 (n : ℕ) (hlo : 1361 ≤ n) (hhi : n ≤ 1380) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1361 ho
  · exact exists_1362 ho
  · exact exists_1363 ho
  · exact exists_1364 ho
  · exact exists_1365 ho
  · exact exists_1366 ho
  · exact exists_1367 ho
  · exact exists_1368 ho
  · exact exists_1369 ho
  · exact exists_1370 ho
  · exact exists_1371 ho
  · exact exists_1372 ho
  · exact exists_1373 ho
  · exact exists_1374 ho
  · exact exists_1375 ho
  · exact exists_1376 ho
  · exact exists_1377 ho
  · exact exists_1378 ho
  · exact exists_1379 ho
  · exact exists_1380 ho
private theorem exists_block_1381_1400 (n : ℕ) (hlo : 1381 ≤ n) (hhi : n ≤ 1400) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1381 ho
  · exact exists_1382 ho
  · exact exists_1383 ho
  · exact exists_1384 ho
  · exact exists_1385 ho
  · exact exists_1386 ho
  · exact exists_1387 ho
  · exact exists_1388 ho
  · exact exists_1389 ho
  · exact exists_1390 ho
  · exact exists_1391 ho
  · exact exists_1392 ho
  · exact exists_1393 ho
  · exact exists_1394 ho
  · exact exists_1395 ho
  · exact exists_1396 ho
  · exact exists_1397 ho
  · exact exists_1398 ho
  · exact exists_1399 ho
  · exact exists_1400 ho
private theorem exists_block_1401_1410 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1410) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1401 ho
  · exact exists_1402 ho
  · exact exists_1403 ho
  · exact exists_1404 ho
  · exact exists_1405 ho
  · exact exists_1406 ho
  · exact exists_1407 ho
  · exact exists_1408 ho
  · exact exists_1409 ho
  · exact exists_1410 ho

private theorem exists_of_range (n : ℕ) (hn : 1260 < n) (hN : n ≤ 1410) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 1281 with h1281 | h1281
  · exact exists_block_1261_1280 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1281) ho
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact exists_block_1281_1300 n h1281 (Nat.lt_succ_iff.mp h1301) ho
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact exists_block_1301_1320 n h1301 (Nat.lt_succ_iff.mp h1321) ho
  rcases Nat.lt_or_ge n 1341 with h1341 | h1341
  · exact exists_block_1321_1340 n h1321 (Nat.lt_succ_iff.mp h1341) ho
  rcases Nat.lt_or_ge n 1361 with h1361 | h1361
  · exact exists_block_1341_1360 n h1341 (Nat.lt_succ_iff.mp h1361) ho
  rcases Nat.lt_or_ge n 1381 with h1381 | h1381
  · exact exists_block_1361_1380 n h1361 (Nat.lt_succ_iff.mp h1381) ho
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact exists_block_1381_1400 n h1381 (Nat.lt_succ_iff.mp h1401) ho
  exact exists_block_1401_1410 n h1401 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1260 < n → n ≤ 1410 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1410 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1.H1 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 1410 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a064915_R1_H1_R1
