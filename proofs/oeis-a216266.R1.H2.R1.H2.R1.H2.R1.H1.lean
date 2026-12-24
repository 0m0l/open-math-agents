import OMAReductions.R_oeis_a216266_R1_H2_R1_H2_R1_H2_R1

-- Take the first prime beyond each cube and verify the short upper bound.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ^ 3 ≤ p ∧ p ≤ i ^ 3 + i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1301 (i : ℕ) (lo : 1301 ≤ i) (hi : i ≤ 1306) : Row i := by
  interval_cases i
  · exact ⟨2202073943, by norm_num⟩
  · exact ⟨2207155627, by norm_num⟩
  · exact ⟨2212245163, by norm_num⟩
  · exact ⟨2217342469, by norm_num⟩
  · exact ⟨2222447627, by norm_num⟩
  · exact ⟨2227560659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1307 (i : ℕ) (lo : 1307 ≤ i) (hi : i ≤ 1312) : Row i := by
  interval_cases i
  · exact ⟨2232681497, by norm_num⟩
  · exact ⟨2237810153, by norm_num⟩
  · exact ⟨2242946639, by norm_num⟩
  · exact ⟨2248091017, by norm_num⟩
  · exact ⟨2253243253, by norm_num⟩
  · exact ⟨2258403337, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1313 (i : ℕ) (lo : 1313 ≤ i) (hi : i ≤ 1318) : Row i := by
  interval_cases i
  · exact ⟨2263571309, by norm_num⟩
  · exact ⟨2268747157, by norm_num⟩
  · exact ⟨2273930909, by norm_num⟩
  · exact ⟨2279122519, by norm_num⟩
  · exact ⟨2284322023, by norm_num⟩
  · exact ⟨2289529447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1319 (i : ℕ) (lo : 1319 ≤ i) (hi : i ≤ 1324) : Row i := by
  interval_cases i
  · exact ⟨2294744801, by norm_num⟩
  · exact ⟨2299968037, by norm_num⟩
  · exact ⟨2305199189, by norm_num⟩
  · exact ⟨2310438259, by norm_num⟩
  · exact ⟨2315685269, by norm_num⟩
  · exact ⟨2320940227, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1325 (i : ℕ) (lo : 1325 ≤ i) (hi : i ≤ 1330) : Row i := by
  interval_cases i
  · exact ⟨2326203151, by norm_num⟩
  · exact ⟨2331473987, by norm_num⟩
  · exact ⟨2336752801, by norm_num⟩
  · exact ⟨2342039587, by norm_num⟩
  · exact ⟨2347334303, by norm_num⟩
  · exact ⟨2352637009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1331 (i : ℕ) (lo : 1331 ≤ i) (hi : i ≤ 1336) : Row i := by
  interval_cases i
  · exact ⟨2357947693, by norm_num⟩
  · exact ⟨2363266391, by norm_num⟩
  · exact ⟨2368593043, by norm_num⟩
  · exact ⟨2373927713, by norm_num⟩
  · exact ⟨2379270379, by norm_num⟩
  · exact ⟨2384621069, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1337 (i : ℕ) (lo : 1337 ≤ i) (hi : i ≤ 1342) : Row i := by
  interval_cases i
  · exact ⟨2389979759, by norm_num⟩
  · exact ⟨2395346479, by norm_num⟩
  · exact ⟨2400721237, by norm_num⟩
  · exact ⟨2406104003, by norm_num⟩
  · exact ⟨2411494831, by norm_num⟩
  · exact ⟨2416893763, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1343 (i : ℕ) (lo : 1343 ≤ i) (hi : i ≤ 1348) : Row i := by
  interval_cases i
  · exact ⟨2422300609, by norm_num⟩
  · exact ⟨2427715597, by norm_num⟩
  · exact ⟨2433138637, by norm_num⟩
  · exact ⟨2438569739, by norm_num⟩
  · exact ⟨2444008933, by norm_num⟩
  · exact ⟨2449456199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1349 (i : ℕ) (lo : 1349 ≤ i) (hi : i ≤ 1354) : Row i := by
  interval_cases i
  · exact ⟨2454911597, by norm_num⟩
  · exact ⟨2460375011, by norm_num⟩
  · exact ⟨2465846569, by norm_num⟩
  · exact ⟨2471326217, by norm_num⟩
  · exact ⟨2476813993, by norm_num⟩
  · exact ⟨2482309901, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1355 (i : ℕ) (lo : 1355 ≤ i) (hi : i ≤ 1360) : Row i := by
  interval_cases i
  · exact ⟨2487813877, by norm_num⟩
  · exact ⟨2493326027, by norm_num⟩
  · exact ⟨2498846299, by norm_num⟩
  · exact ⟨2504374727, by norm_num⟩
  · exact ⟨2509911293, by norm_num⟩
  · exact ⟨2515456061, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1361 (i : ℕ) (lo : 1361 ≤ i) (hi : i ≤ 1366) : Row i := by
  interval_cases i
  · exact ⟨2521008887, by norm_num⟩
  · exact ⟨2526569939, by norm_num⟩
  · exact ⟨2532139163, by norm_num⟩
  · exact ⟨2537716547, by norm_num⟩
  · exact ⟨2543302199, by norm_num⟩
  · exact ⟨2548895917, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1367 (i : ℕ) (lo : 1367 ≤ i) (hi : i ≤ 1372) : Row i := by
  interval_cases i
  · exact ⟨2554497917, by norm_num⟩
  · exact ⟨2560108039, by norm_num⟩
  · exact ⟨2565726421, by norm_num⟩
  · exact ⟨2571353009, by norm_num⟩
  · exact ⟨2576987839, by norm_num⟩
  · exact ⟨2582630891, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1373 (i : ℕ) (lo : 1373 ≤ i) (hi : i ≤ 1378) : Row i := by
  interval_cases i
  · exact ⟨2588282119, by norm_num⟩
  · exact ⟨2593941671, by norm_num⟩
  · exact ⟨2599609379, by norm_num⟩
  · exact ⟨2605285379, by norm_num⟩
  · exact ⟨2610969677, by norm_num⟩
  · exact ⟨2616662173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1379 (i : ℕ) (lo : 1379 ≤ i) (hi : i ≤ 1384) : Row i := by
  interval_cases i
  · exact ⟨2622362969, by norm_num⟩
  · exact ⟨2628072019, by norm_num⟩
  · exact ⟨2633789351, by norm_num⟩
  · exact ⟨2639515001, by norm_num⟩
  · exact ⟨2645248939, by norm_num⟩
  · exact ⟨2650991117, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1385 (i : ℕ) (lo : 1385 ≤ i) (hi : i ≤ 1390) : Row i := by
  interval_cases i
  · exact ⟨2656741643, by norm_num⟩
  · exact ⟨2662500473, by norm_num⟩
  · exact ⟨2668267627, by norm_num⟩
  · exact ⟨2674043077, by norm_num⟩
  · exact ⟨2679826883, by norm_num⟩
  · exact ⟨2685619007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1391 (i : ℕ) (lo : 1391 ≤ i) (hi : i ≤ 1396) : Row i := by
  interval_cases i
  · exact ⟨2691419551, by norm_num⟩
  · exact ⟨2697228307, by norm_num⟩
  · exact ⟨2703045461, by norm_num⟩
  · exact ⟨2708871007, by norm_num⟩
  · exact ⟨2714704897, by norm_num⟩
  · exact ⟨2720547143, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1397 (i : ℕ) (lo : 1397 ≤ i) (hi : i ≤ 1402) : Row i := by
  interval_cases i
  · exact ⟨2726397823, by norm_num⟩
  · exact ⟨2732256797, by norm_num⟩
  · exact ⟨2738124203, by norm_num⟩
  · exact ⟨2744000009, by norm_num⟩
  · exact ⟨2749884211, by norm_num⟩
  · exact ⟨2755776847, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1403 (i : ℕ) (lo : 1403 ≤ i) (hi : i ≤ 1408) : Row i := by
  interval_cases i
  · exact ⟨2761677883, by norm_num⟩
  · exact ⟨2767587271, by norm_num⟩
  · exact ⟨2773505159, by norm_num⟩
  · exact ⟨2779431461, by norm_num⟩
  · exact ⟨2785366153, by norm_num⟩
  · exact ⟨2791309331, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1409 (i : ℕ) (lo : 1409 ≤ i) (hi : i ≤ 1414) : Row i := by
  interval_cases i
  · exact ⟨2797260941, by norm_num⟩
  · exact ⟨2803221007, by norm_num⟩
  · exact ⟨2809189543, by norm_num⟩
  · exact ⟨2815166569, by norm_num⟩
  · exact ⟨2821152007, by norm_num⟩
  · exact ⟨2827145953, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1415 (i : ℕ) (lo : 1415 ≤ i) (hi : i ≤ 1420) : Row i := by
  interval_cases i
  · exact ⟨2833148377, by norm_num⟩
  · exact ⟨2839159313, by norm_num⟩
  · exact ⟨2845178753, by norm_num⟩
  · exact ⟨2851206647, by norm_num⟩
  · exact ⟨2857243063, by norm_num⟩
  · exact ⟨2863288003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1421 (i : ℕ) (lo : 1421 ≤ i) (hi : i ≤ 1426) : Row i := by
  interval_cases i
  · exact ⟨2869341491, by norm_num⟩
  · exact ⟨2875403471, by norm_num⟩
  · exact ⟨2881474027, by norm_num⟩
  · exact ⟨2887553027, by norm_num⟩
  · exact ⟨2893640627, by norm_num⟩
  · exact ⟨2899736783, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1427 (i : ℕ) (lo : 1427 ≤ i) (hi : i ≤ 1432) : Row i := by
  interval_cases i
  · exact ⟨2905841489, by norm_num⟩
  · exact ⟨2911954781, by norm_num⟩
  · exact ⟨2918076607, by norm_num⟩
  · exact ⟨2924207003, by norm_num⟩
  · exact ⟨2930346011, by norm_num⟩
  · exact ⟨2936493611, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1433 (i : ℕ) (lo : 1433 ≤ i) (hi : i ≤ 1438) : Row i := by
  interval_cases i
  · exact ⟨2942649751, by norm_num⟩
  · exact ⟨2948814541, by norm_num⟩
  · exact ⟨2954987881, by norm_num⟩
  · exact ⟨2961169873, by norm_num⟩
  · exact ⟨2967360457, by norm_num⟩
  · exact ⟨2973559697, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1439 (i : ℕ) (lo : 1439 ≤ i) (hi : i ≤ 1444) : Row i := by
  interval_cases i
  · exact ⟨2979767533, by norm_num⟩
  · exact ⟨2985984011, by norm_num⟩
  · exact ⟨2992209139, by norm_num⟩
  · exact ⟨2998442891, by norm_num⟩
  · exact ⟨3004685347, by norm_num⟩
  · exact ⟨3010936387, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1445 (i : ℕ) (lo : 1445 ≤ i) (hi : i ≤ 1450) : Row i := by
  interval_cases i
  · exact ⟨3017196131, by norm_num⟩
  · exact ⟨3023464559, by norm_num⟩
  · exact ⟨3029741629, by norm_num⟩
  · exact ⟨3036027437, by norm_num⟩
  · exact ⟨3042321883, by norm_num⟩
  · exact ⟨3048625067, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1451 (i : ℕ) (lo : 1451 ≤ i) (hi : i ≤ 1456) : Row i := by
  interval_cases i
  · exact ⟨3054936853, by norm_num⟩
  · exact ⟨3061257413, by norm_num⟩
  · exact ⟨3067586681, by norm_num⟩
  · exact ⟨3073924669, by norm_num⟩
  · exact ⟨3080271409, by norm_num⟩
  · exact ⟨3086626891, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1457 (i : ℕ) (lo : 1457 ≤ i) (hi : i ≤ 1462) : Row i := by
  interval_cases i
  · exact ⟨3092991007, by norm_num⟩
  · exact ⟨3099363929, by norm_num⟩
  · exact ⟨3105745603, by norm_num⟩
  · exact ⟨3112136011, by norm_num⟩
  · exact ⟨3118535183, by norm_num⟩
  · exact ⟨3124943137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1463 (i : ℕ) (lo : 1463 ≤ i) (hi : i ≤ 1468) : Row i := by
  interval_cases i
  · exact ⟨3131359849, by norm_num⟩
  · exact ⟨3137785363, by norm_num⟩
  · exact ⟨3144219691, by norm_num⟩
  · exact ⟨3150662731, by norm_num⟩
  · exact ⟨3157114633, by norm_num⟩
  · exact ⟨3163575241, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1469 (i : ℕ) (lo : 1469 ≤ i) (hi : i ≤ 1474) : Row i := by
  interval_cases i
  · exact ⟨3170044741, by norm_num⟩
  · exact ⟨3176523061, by norm_num⟩
  · exact ⟨3183010139, by norm_num⟩
  · exact ⟨3189506059, by norm_num⟩
  · exact ⟨3196010833, by norm_num⟩
  · exact ⟨3202524443, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1475 (i : ℕ) (lo : 1475 ≤ i) (hi : i ≤ 1480) : Row i := by
  interval_cases i
  · exact ⟨3209046901, by norm_num⟩
  · exact ⟨3215578193, by norm_num⟩
  · exact ⟨3222118357, by norm_num⟩
  · exact ⟨3228667361, by norm_num⟩
  · exact ⟨3235225243, by norm_num⟩
  · exact ⟨3241792061, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1481 (i : ℕ) (lo : 1481 ≤ i) (hi : i ≤ 1486) : Row i := by
  interval_cases i
  · exact ⟨3248367653, by norm_num⟩
  · exact ⟨3254952191, by norm_num⟩
  · exact ⟨3261545603, by norm_num⟩
  · exact ⟨3268147913, by norm_num⟩
  · exact ⟨3274759129, by norm_num⟩
  · exact ⟨3281379263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1487 (i : ℕ) (lo : 1487 ≤ i) (hi : i ≤ 1492) : Row i := by
  interval_cases i
  · exact ⟨3288008327, by norm_num⟩
  · exact ⟨3294646301, by norm_num⟩
  · exact ⟨3301293173, by norm_num⟩
  · exact ⟨3307949009, by norm_num⟩
  · exact ⟨3314613773, by norm_num⟩
  · exact ⟨3321287507, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1493 (i : ℕ) (lo : 1493 ≤ i) (hi : i ≤ 1498) : Row i := by
  interval_cases i
  · exact ⟨3327970169, by norm_num⟩
  · exact ⟨3334661801, by norm_num⟩
  · exact ⟨3341362379, by norm_num⟩
  · exact ⟨3348071971, by norm_num⟩
  · exact ⟨3354790513, by norm_num⟩
  · exact ⟨3361518023, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1499 (i : ℕ) (lo : 1499 ≤ i) (hi : i ≤ 1504) : Row i := by
  interval_cases i
  · exact ⟨3368254537, by norm_num⟩
  · exact ⟨3375000007, by norm_num⟩
  · exact ⟨3381754513, by norm_num⟩
  · exact ⟨3388518019, by norm_num⟩
  · exact ⟨3395290543, by norm_num⟩
  · exact ⟨3402072109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1505 (i : ℕ) (lo : 1505 ≤ i) (hi : i ≤ 1510) : Row i := by
  interval_cases i
  · exact ⟨3408862643, by norm_num⟩
  · exact ⟨3415662223, by norm_num⟩
  · exact ⟨3422470913, by norm_num⟩
  · exact ⟨3429288529, by norm_num⟩
  · exact ⟨3436115231, by norm_num⟩
  · exact ⟨3442951013, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1511 (i : ℕ) (lo : 1511 ≤ i) (hi : i ≤ 1516) : Row i := by
  interval_cases i
  · exact ⟨3449795849, by norm_num⟩
  · exact ⟨3456649741, by norm_num⟩
  · exact ⟨3463512709, by norm_num⟩
  · exact ⟨3470384747, by norm_num⟩
  · exact ⟨3477265903, by norm_num⟩
  · exact ⟨3484156099, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1517 (i : ℕ) (lo : 1517 ≤ i) (hi : i ≤ 1522) : Row i := by
  interval_cases i
  · exact ⟨3491055431, by norm_num⟩
  · exact ⟨3497963837, by norm_num⟩
  · exact ⟨3504881363, by norm_num⟩
  · exact ⟨3511808009, by norm_num⟩
  · exact ⟨3518743763, by norm_num⟩
  · exact ⟨3525688657, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1523 (i : ℕ) (lo : 1523 ≤ i) (hi : i ≤ 1528) : Row i := by
  interval_cases i
  · exact ⟨3532642669, by norm_num⟩
  · exact ⟨3539605829, by norm_num⟩
  · exact ⟨3546578179, by norm_num⟩
  · exact ⟨3553559591, by norm_num⟩
  · exact ⟨3560550187, by norm_num⟩
  · exact ⟨3567550031, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1529 (i : ℕ) (lo : 1529 ≤ i) (hi : i ≤ 1534) : Row i := by
  interval_cases i
  · exact ⟨3574558909, by norm_num⟩
  · exact ⟨3581577011, by norm_num⟩
  · exact ⟨3588604303, by norm_num⟩
  · exact ⟨3595640809, by norm_num⟩
  · exact ⟨3602686457, by norm_num⟩
  · exact ⟨3609741319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1535 (i : ℕ) (lo : 1535 ≤ i) (hi : i ≤ 1540) : Row i := by
  interval_cases i
  · exact ⟨3616805417, by norm_num⟩
  · exact ⟨3623878669, by norm_num⟩
  · exact ⟨3630961157, by norm_num⟩
  · exact ⟨3638052881, by norm_num⟩
  · exact ⟨3645153823, by norm_num⟩
  · exact ⟨3652264009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1541 (i : ℕ) (lo : 1541 ≤ i) (hi : i ≤ 1546) : Row i := by
  interval_cases i
  · exact ⟨3659383471, by norm_num⟩
  · exact ⟨3666512117, by norm_num⟩
  · exact ⟨3673650011, by norm_num⟩
  · exact ⟨3680797193, by norm_num⟩
  · exact ⟨3687953641, by norm_num⟩
  · exact ⟨3695119343, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1547 (i : ℕ) (lo : 1547 ≤ i) (hi : i ≤ 1552) : Row i := by
  interval_cases i
  · exact ⟨3702294341, by norm_num⟩
  · exact ⟨3709478681, by norm_num⟩
  · exact ⟨3716672159, by norm_num⟩
  · exact ⟨3723875059, by norm_num⟩
  · exact ⟨3731087177, by norm_num⟩
  · exact ⟨3738308621, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1553 (i : ℕ) (lo : 1553 ≤ i) (hi : i ≤ 1558) : Row i := by
  interval_cases i
  · exact ⟨3745539403, by norm_num⟩
  · exact ⟨3752779469, by norm_num⟩
  · exact ⟨3760028893, by norm_num⟩
  · exact ⟨3767287639, by norm_num⟩
  · exact ⟨3774555779, by norm_num⟩
  · exact ⟨3781833119, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1559 (i : ℕ) (lo : 1559 ≤ i) (hi : i ≤ 1564) : Row i := by
  interval_cases i
  · exact ⟨3789119891, by norm_num⟩
  · exact ⟨3796416017, by norm_num⟩
  · exact ⟨3803721487, by norm_num⟩
  · exact ⟨3811036343, by norm_num⟩
  · exact ⟨3818360549, by norm_num⟩
  · exact ⟨3825694151, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1565 (i : ℕ) (lo : 1565 ≤ i) (hi : i ≤ 1570) : Row i := by
  interval_cases i
  · exact ⟨3833037167, by norm_num⟩
  · exact ⟨3840389521, by norm_num⟩
  · exact ⟨3847751359, by norm_num⟩
  · exact ⟨3855122441, by norm_num⟩
  · exact ⟨3862503019, by norm_num⟩
  · exact ⟨3869893007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1571 (i : ℕ) (lo : 1571 ≤ i) (hi : i ≤ 1576) : Row i := by
  interval_cases i
  · exact ⟨3877292423, by norm_num⟩
  · exact ⟨3884701279, by norm_num⟩
  · exact ⟨3892119523, by norm_num⟩
  · exact ⟨3899547229, by norm_num⟩
  · exact ⟨3906984409, by norm_num⟩
  · exact ⟨3914430983, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1577 (i : ℕ) (lo : 1577 ≤ i) (hi : i ≤ 1582) : Row i := by
  interval_cases i
  · exact ⟨3921887051, by norm_num⟩
  · exact ⟨3929352617, by norm_num⟩
  · exact ⟨3936827551, by norm_num⟩
  · exact ⟨3944312039, by norm_num⟩
  · exact ⟨3951805943, by norm_num⟩
  · exact ⟨3959309377, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1583 (i : ℕ) (lo : 1583 ≤ i) (hi : i ≤ 1588) : Row i := by
  interval_cases i
  · exact ⟨3966822289, by norm_num⟩
  · exact ⟨3974344733, by norm_num⟩
  · exact ⟨3981876653, by norm_num⟩
  · exact ⟨3989418061, by norm_num⟩
  · exact ⟨3996969017, by norm_num⟩
  · exact ⟨4004529511, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1589 (i : ℕ) (lo : 1589 ≤ i) (hi : i ≤ 1594) : Row i := by
  interval_cases i
  · exact ⟨4012099471, by norm_num⟩
  · exact ⟨4019679011, by norm_num⟩
  · exact ⟨4027268087, by norm_num⟩
  · exact ⟨4034866699, by norm_num⟩
  · exact ⟨4042474859, by norm_num⟩
  · exact ⟨4050092593, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1595 (i : ℕ) (lo : 1595 ≤ i) (hi : i ≤ 1600) : Row i := by
  interval_cases i
  · exact ⟨4057719889, by norm_num⟩
  · exact ⟨4065356753, by norm_num⟩
  · exact ⟨4073003197, by norm_num⟩
  · exact ⟨4080659201, by norm_num⟩
  · exact ⟨4088324837, by norm_num⟩
  · exact ⟨4096000019, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1301 ≤ i) (hi : i ≤ 1600) : Row i := by
  by_cases hb1301 : i ≤ 1306
  · exact cases1301 i (by omega) hb1301
  by_cases hb1307 : i ≤ 1312
  · exact cases1307 i (by omega) hb1307
  by_cases hb1313 : i ≤ 1318
  · exact cases1313 i (by omega) hb1313
  by_cases hb1319 : i ≤ 1324
  · exact cases1319 i (by omega) hb1319
  by_cases hb1325 : i ≤ 1330
  · exact cases1325 i (by omega) hb1325
  by_cases hb1331 : i ≤ 1336
  · exact cases1331 i (by omega) hb1331
  by_cases hb1337 : i ≤ 1342
  · exact cases1337 i (by omega) hb1337
  by_cases hb1343 : i ≤ 1348
  · exact cases1343 i (by omega) hb1343
  by_cases hb1349 : i ≤ 1354
  · exact cases1349 i (by omega) hb1349
  by_cases hb1355 : i ≤ 1360
  · exact cases1355 i (by omega) hb1355
  by_cases hb1361 : i ≤ 1366
  · exact cases1361 i (by omega) hb1361
  by_cases hb1367 : i ≤ 1372
  · exact cases1367 i (by omega) hb1367
  by_cases hb1373 : i ≤ 1378
  · exact cases1373 i (by omega) hb1373
  by_cases hb1379 : i ≤ 1384
  · exact cases1379 i (by omega) hb1379
  by_cases hb1385 : i ≤ 1390
  · exact cases1385 i (by omega) hb1385
  by_cases hb1391 : i ≤ 1396
  · exact cases1391 i (by omega) hb1391
  by_cases hb1397 : i ≤ 1402
  · exact cases1397 i (by omega) hb1397
  by_cases hb1403 : i ≤ 1408
  · exact cases1403 i (by omega) hb1403
  by_cases hb1409 : i ≤ 1414
  · exact cases1409 i (by omega) hb1409
  by_cases hb1415 : i ≤ 1420
  · exact cases1415 i (by omega) hb1415
  by_cases hb1421 : i ≤ 1426
  · exact cases1421 i (by omega) hb1421
  by_cases hb1427 : i ≤ 1432
  · exact cases1427 i (by omega) hb1427
  by_cases hb1433 : i ≤ 1438
  · exact cases1433 i (by omega) hb1433
  by_cases hb1439 : i ≤ 1444
  · exact cases1439 i (by omega) hb1439
  by_cases hb1445 : i ≤ 1450
  · exact cases1445 i (by omega) hb1445
  by_cases hb1451 : i ≤ 1456
  · exact cases1451 i (by omega) hb1451
  by_cases hb1457 : i ≤ 1462
  · exact cases1457 i (by omega) hb1457
  by_cases hb1463 : i ≤ 1468
  · exact cases1463 i (by omega) hb1463
  by_cases hb1469 : i ≤ 1474
  · exact cases1469 i (by omega) hb1469
  by_cases hb1475 : i ≤ 1480
  · exact cases1475 i (by omega) hb1475
  by_cases hb1481 : i ≤ 1486
  · exact cases1481 i (by omega) hb1481
  by_cases hb1487 : i ≤ 1492
  · exact cases1487 i (by omega) hb1487
  by_cases hb1493 : i ≤ 1498
  · exact cases1493 i (by omega) hb1493
  by_cases hb1499 : i ≤ 1504
  · exact cases1499 i (by omega) hb1499
  by_cases hb1505 : i ≤ 1510
  · exact cases1505 i (by omega) hb1505
  by_cases hb1511 : i ≤ 1516
  · exact cases1511 i (by omega) hb1511
  by_cases hb1517 : i ≤ 1522
  · exact cases1517 i (by omega) hb1517
  by_cases hb1523 : i ≤ 1528
  · exact cases1523 i (by omega) hb1523
  by_cases hb1529 : i ≤ 1534
  · exact cases1529 i (by omega) hb1529
  by_cases hb1535 : i ≤ 1540
  · exact cases1535 i (by omega) hb1535
  by_cases hb1541 : i ≤ 1546
  · exact cases1541 i (by omega) hb1541
  by_cases hb1547 : i ≤ 1552
  · exact cases1547 i (by omega) hb1547
  by_cases hb1553 : i ≤ 1558
  · exact cases1553 i (by omega) hb1553
  by_cases hb1559 : i ≤ 1564
  · exact cases1559 i (by omega) hb1559
  by_cases hb1565 : i ≤ 1570
  · exact cases1565 i (by omega) hb1565
  by_cases hb1571 : i ≤ 1576
  · exact cases1571 i (by omega) hb1571
  by_cases hb1577 : i ≤ 1582
  · exact cases1577 i (by omega) hb1577
  by_cases hb1583 : i ≤ 1588
  · exact cases1583 i (by omega) hb1583
  by_cases hb1589 : i ≤ 1594
  · exact cases1589 i (by omega) hb1589
  exact cases1595 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a216266_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
