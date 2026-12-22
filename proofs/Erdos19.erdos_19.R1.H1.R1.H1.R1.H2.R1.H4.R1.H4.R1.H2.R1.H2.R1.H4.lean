import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! The bounded palette check for the small high-degree graphs. -/

namespace E19SmallPalette
open Finset

private def digit (k : Nat) (i : Nat) : Fin 5 :=
  ⟨(k / 5^i) % 5, Nat.mod_lt _ (by decide)⟩

private def endpoints {n : Nat} (x : Fin n) (p : Fin n × Fin n) : Prop :=
  x = p.1 ∨ x = p.2

instance {n : Nat} (x : Fin n) (p : Fin n × Fin n) : Decidable (endpoints x p) :=
  inferInstanceAs (Decidable (x = p.1 ∨ x = p.2))

private def incident {n : Nat} (edges : List (Fin n × Fin n)) (x : Fin n) : Finset (Fin edges.length) :=
  univ.filter fun j => endpoints x (edges.get j)

private def mask {n : Nat} (base : Fin n → Fin 5) (edges : List (Fin n × Fin n))
    (k : Nat) (x : Fin n) : Finset (Fin 5) :=
  insert (base x) ((incident edges x).image fun j => digit k j.val)

private def Good {n : Nat} (base : Fin n → Fin 5)
    (edges : List (Fin n × Fin n)) (k : Nat) : Prop :=
  (∀ x, 2 ≤ (incident edges x).card) ∧
  (∀ x, (mask base edges k x).card = 1 + (incident edges x).card) ∧
  ∀ x y, x ≠ y → (incident edges x).card = 2 → (incident edges y).card = 2 →
    mask base edges k x ≠ mask base edges k y

instance {n : Nat} (base : Fin n → Fin 5) (edges : List (Fin n × Fin n)) (k : Nat) :
    Decidable (Good base edges k) := by
  unfold Good
  infer_instance

private def triangle : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]
private def complete : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def square : List (Fin 4 × Fin 4) := [(0,2),(0,3),(1,2),(1,3)]
private def diamond : List (Fin 4 × Fin 4) := [(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- Each entry stores the pair colors as base-five digits in edge-list order. -/
private def triangleTable (a b : Fin 5) : Array Nat :=
  if a.val * 5 + b.val = 0 then #[86,  86,  116,  111,  86]
  else if a.val * 5 + b.val = 1 then #[82,  17,  117,  107,  82]
  else if a.val * 5 + b.val = 2 then #[86,  116,  16,  111,  86]
  else if a.val * 5 + b.val = 3 then #[111,  111,  116,  11,  11]
  else if a.val * 5 + b.val = 4 then #[86,  86,  16,  11,  11]
  else if a.val * 5 + b.val = 5 then #[42,  77,  117,  102,  77]
  else if a.val * 5 + b.val = 6 then #[85,  85,  115,  110,  85]
  else if a.val * 5 + b.val = 7 then #[115,  85,  40,  110,  85]
  else if a.val * 5 + b.val = 8 then #[110,  110,  115,  35,  35]
  else if a.val * 5 + b.val = 9 then #[85,  85,  40,  35,  35]
  else if a.val * 5 + b.val = 10 then #[66,  116,  76,  101,  76]
  else if a.val * 5 + b.val = 11 then #[115,  65,  80,  105,  80]
  else if a.val * 5 + b.val = 12 then #[80,  115,  80,  105,  80]
  else if a.val * 5 + b.val = 13 then #[105,  115,  105,  55,  55]
  else if a.val * 5 + b.val = 14 then #[80,  65,  80,  55,  55]
  else if a.val * 5 + b.val = 15 then #[86,  111,  101,  51,  51]
  else if a.val * 5 + b.val = 16 then #[110,  85,  105,  55,  55]
  else if a.val * 5 + b.val = 17 then #[105,  110,  80,  105,  80]
  else if a.val * 5 + b.val = 18 then #[55,  110,  105,  55,  55]
  else if a.val * 5 + b.val = 19 then #[55,  85,  80,  55,  55]
  else if a.val * 5 + b.val = 20 then #[86,  86,  76,  51,  51]
  else if a.val * 5 + b.val = 21 then #[85,  85,  80,  55,  55]
  else if a.val * 5 + b.val = 22 then #[80,  85,  80,  105,  80]
  else if a.val * 5 + b.val = 23 then #[55,  110,  105,  55,  55]
  else if a.val * 5 + b.val = 24 then #[55,  85,  80,  55,  55]
  else #[]

private def completeTable (a b : Fin 5) : Array Nat :=
  if a.val * 5 + b.val = 0 then #[4836,  14211,  6086,  4861,  4836,  14211,  1711,  2961,  1736,  1711,  5566,  2441,  2491,  1866,  2441,  4961,  1836,  2486,  1861,  1836,  4836,  1711,  2961,  1736,  1711]
  else if a.val * 5 + b.val = 1 then #[9207,  6707,  12957,  6732,  6707,  8167,  8242,  14417,  8792,  8167,  14417,  12957,  12957,  3742,  2417,  8832,  8832,  2482,  6857,  6832,  8832,  8832,  2957,  6732,  6707]
  else if a.val * 5 + b.val = 2 then #[6086,  12961,  3586,  3611,  3586,  14441,  12961,  12961,  6866,  2441,  5066,  14441,  5116,  5691,  5066,  5711,  2486,  5711,  3736,  3711,  5711,  2961,  5711,  3611,  3586]
  else if a.val * 5 + b.val = 3 then #[4961,  9986,  3711,  3736,  3711,  13836,  13836,  9986,  1861,  1836,  5691,  1866,  3741,  5691,  3691,  4461,  13836,  5711,  4486,  4461,  4461,  10736,  5711,  4486,  4461]
  else if a.val * 5 + b.val = 4 then #[4836,  12961,  3586,  3611,  3586,  13836,  13836,  12961,  1736,  1711,  5066,  14441,  5116,  4491,  5066,  4461,  13836,  5111,  4486,  4461,  4461,  1711,  3586,  4486,  4461]
  else if a.val * 5 + b.val = 5 then #[8367,  8267,  14517,  8892,  8267,  7327,  9202,  13577,  7352,  7327,  13577,  14517,  13577,  1242,  5517,  8952,  8952,  5602,  7477,  7452,  8952,  8952,  6077,  7352,  7327]
  else if a.val * 5 + b.val = 6 then #[4835,  14210,  6085,  4860,  4835,  14210,  1710,  2960,  1735,  1710,  5565,  2440,  2490,  1865,  2440,  4960,  1835,  2485,  1860,  1835,  4835,  1710,  2960,  1735,  1710]
  else if a.val * 5 + b.val = 7 then #[13585,  14565,  13585,  7490,  5565,  13585,  2960,  1085,  1110,  1085,  14565,  2065,  2115,  2690,  2065,  5610,  2710,  2710,  1235,  1210,  6085,  2710,  2710,  1110,  1085]
  else if a.val * 5 + b.val = 8 then #[13960,  13960,  10610,  4985,  4960,  10610,  1835,  1210,  1235,  1210,  4990,  2690,  1240,  2690,  1190,  13960,  1460,  2710,  1485,  1460,  10860,  1460,  2710,  1485,  1460]
  else if a.val * 5 + b.val = 9 then #[13960,  13960,  13585,  4860,  4835,  13585,  1710,  1085,  1110,  1085,  14565,  2065,  2115,  1490,  2065,  13960,  1460,  2110,  1485,  1460,  4835,  1460,  1085,  1485,  1460]
  else if a.val * 5 + b.val = 10 then #[5366,  14641,  5266,  5891,  5266,  14201,  14201,  14641,  1866,  8641,  4826,  14201,  6076,  4851,  4826,  5951,  8726,  5951,  4976,  4951,  5951,  9201,  5951,  4851,  4826]
  else if a.val * 5 + b.val = 11 then #[14205,  14205,  14665,  4990,  8665,  14665,  2240,  2165,  2790,  2165,  14205,  1705,  2955,  1730,  1705,  8730,  2830,  2830,  1855,  1830,  9205,  2830,  2830,  1730,  1705]
  else if a.val * 5 + b.val = 12 then #[7330,  9205,  13580,  7355,  7330,  8665,  2490,  2415,  1240,  2415,  13580,  2955,  1080,  1105,  1080,  7455,  2480,  1205,  1230,  1205,  7330,  2955,  1080,  1105,  1080]
  else if a.val * 5 + b.val = 13 then #[13455,  11230,  13455,  7480,  7455,  7490,  1865,  2790,  2790,  1790,  10605,  1830,  1205,  1230,  1205,  13455,  2830,  955,  980,  955,  10355,  2830,  955,  980,  955]
  else if a.val * 5 + b.val = 14 then #[13455,  14205,  13455,  7355,  7330,  14665,  2240,  2165,  990,  2165,  13580,  1705,  1080,  1105,  1080,  13455,  2230,  955,  980,  955,  7330,  1705,  955,  980,  955]
  else if a.val * 5 + b.val = 15 then #[4861,  14136,  6011,  4761,  4761,  14676,  14676,  2486,  14136,  11136,  6051,  11226,  5601,  6051,  5551,  5301,  14676,  5351,  5926,  5301,  5301,  12176,  5351,  5926,  5301]
  else if a.val * 5 + b.val = 16 then #[14680,  14680,  5610,  14160,  11160,  14160,  1735,  2910,  1660,  1660,  11230,  2930,  2480,  2930,  2430,  14680,  2180,  2230,  2805,  2180,  12180,  2180,  2230,  2805,  2180]
  else if a.val * 5 + b.val = 17 then #[13555,  8730,  10605,  13555,  10555,  10610,  2485,  2910,  2910,  2410,  13555,  2930,  1105,  1055,  1055,  7480,  2430,  1230,  1180,  1180,  7355,  2930,  1105,  1055,  1055]
  else if a.val * 5 + b.val = 18 then #[10305,  12180,  10355,  13430,  10305,  11160,  1860,  1235,  1785,  1785,  10555,  1855,  1230,  1180,  1180,  13430,  2805,  980,  930,  930,  10305,  2805,  980,  930,  930]
  else if a.val * 5 + b.val = 19 then #[10305,  14680,  10355,  13430,  10305,  14160,  1735,  1110,  1660,  1660,  13555,  1730,  1105,  1055,  1055,  13430,  2180,  980,  930,  930,  10305,  2180,  980,  930,  930]
  else if a.val * 5 + b.val = 20 then #[4836,  14136,  6011,  4761,  4761,  14676,  14676,  2961,  14136,  11136,  6051,  14201,  6076,  6051,  5551,  5301,  14676,  5951,  5926,  5301,  5301,  12176,  5951,  5926,  5301]
  else if a.val * 5 + b.val = 21 then #[14680,  14680,  6085,  14160,  11160,  14160,  1710,  2910,  1660,  1660,  14205,  2930,  2955,  2930,  2430,  14680,  2180,  2830,  2805,  2180,  12180,  2180,  2830,  2805,  2180]
  else if a.val * 5 + b.val = 22 then #[13555,  9205,  13580,  13555,  10555,  13585,  2960,  2910,  2910,  2410,  13555,  2930,  1080,  1055,  1055,  7455,  2430,  1205,  1180,  1180,  7330,  2930,  1080,  1055,  1055]
  else if a.val * 5 + b.val = 23 then #[10305,  12180,  13455,  13430,  10305,  11160,  1835,  1210,  1785,  1785,  10555,  1830,  1205,  1180,  1180,  13430,  2805,  955,  930,  930,  10305,  2805,  955,  930,  930]
  else if a.val * 5 + b.val = 24 then #[10305,  14680,  13455,  13430,  10305,  14160,  1710,  1085,  1660,  1660,  13555,  1705,  1080,  1055,  1055,  13430,  2180,  955,  930,  930,  10305,  2180,  955,  930,  930]
  else #[]

private def squareTable (a b : Fin 5) : Array Nat :=
  if a.val * 5 + b.val = 0 then #[586,  586,  566,  586,  486,  582,  592,  582,  582,  332,  586,  586,  591,  586,  211,  486,  561,  566,  561,  436,  586,  436,  191,  561,  436]
  else if a.val * 5 + b.val = 1 then #[586,  586,  566,  586,  486,  582,  517,  582,  107,  82,  586,  586,  516,  86,  86,  511,  511,  66,  511,  111,  386,  386,  66,  86,  386]
  else if a.val * 5 + b.val = 2 then #[586,  586,  116,  111,  86,  582,  517,  582,  82,  82,  586,  586,  516,  111,  86,  486,  386,  116,  511,  386,  586,  386,  141,  511,  386]
  else if a.val * 5 + b.val = 3 then #[566,  566,  116,  111,  111,  242,  517,  142,  107,  107,  366,  266,  516,  111,  111,  511,  511,  116,  511,  61,  511,  511,  516,  136,  136]
  else if a.val * 5 + b.val = 4 then #[446,  446,  66,  86,  86,  142,  267,  142,  82,  82,  266,  266,  141,  86,  86,  386,  386,  66,  136,  136,  386,  386,  66,  61,  386]
  else if a.val * 5 + b.val = 5 then #[542,  577,  577,  227,  202,  585,  585,  565,  585,  485,  585,  585,  540,  210,  210,  535,  535,  190,  535,  235,  410,  410,  190,  210,  410]
  else if a.val * 5 + b.val = 6 then #[592,  577,  577,  577,  327,  585,  585,  565,  585,  485,  585,  585,  590,  585,  85,  560,  485,  565,  560,  435,  435,  585,  65,  560,  435]
  else if a.val * 5 + b.val = 7 then #[542,  577,  577,  202,  202,  585,  585,  115,  110,  85,  585,  585,  540,  235,  210,  410,  485,  115,  535,  410,  410,  585,  40,  535,  410]
  else if a.val * 5 + b.val = 8 then #[542,  117,  42,  227,  227,  565,  565,  115,  110,  110,  290,  365,  540,  110,  235,  535,  535,  240,  535,  185,  535,  535,  540,  35,  35]
  else if a.val * 5 + b.val = 9 then #[292,  42,  42,  202,  202,  445,  445,  65,  85,  85,  290,  290,  40,  210,  85,  410,  410,  190,  35,  35,  410,  410,  190,  185,  410]
  else if a.val * 5 + b.val = 10 then #[566,  576,  576,  351,  326,  580,  565,  580,  330,  330,  580,  540,  580,  580,  480,  555,  290,  530,  530,  355,  430,  290,  405,  330,  405]
  else if a.val * 5 + b.val = 11 then #[566,  576,  576,  326,  326,  580,  565,  580,  355,  330,  580,  115,  580,  105,  80,  430,  115,  480,  555,  430,  430,  65,  580,  555,  430]
  else if a.val * 5 + b.val = 12 then #[591,  576,  576,  576,  201,  580,  590,  580,  580,  80,  580,  540,  580,  580,  480,  530,  540,  480,  530,  405,  405,  40,  580,  530,  405]
  else if a.val * 5 + b.val = 13 then #[566,  66,  116,  226,  351,  190,  565,  240,  105,  355,  540,  115,  540,  105,  105,  530,  365,  530,  555,  280,  555,  565,  530,  55,  280]
  else if a.val * 5 + b.val = 14 then #[191,  66,  66,  326,  201,  190,  65,  190,  330,  80,  420,  40,  420,  80,  80,  430,  290,  405,  280,  55,  405,  290,  405,  280,  430]
  else if a.val * 5 + b.val = 15 then #[586,  551,  476,  551,  426,  555,  560,  430,  555,  430,  580,  410,  530,  530,  480,  555,  535,  555,  555,  355,  330,  410,  430,  280,  280]
  else if a.val * 5 + b.val = 16 then #[561,  551,  426,  551,  426,  555,  585,  480,  555,  430,  330,  110,  580,  355,  330,  555,  110,  105,  555,  55,  555,  85,  580,  555,  55]
  else if a.val * 5 + b.val = 17 then #[586,  86,  226,  111,  476,  210,  585,  105,  235,  480,  530,  485,  580,  530,  405,  535,  110,  105,  535,  105,  580,  585,  80,  530,  405]
  else if a.val * 5 + b.val = 18 then #[561,  551,  551,  551,  176,  555,  560,  555,  555,  55,  530,  535,  530,  355,  280,  555,  535,  555,  555,  355,  280,  35,  530,  555,  280]
  else if a.val * 5 + b.val = 19 then #[436,  86,  426,  61,  176,  210,  435,  430,  185,  55,  330,  410,  405,  280,  80,  295,  35,  55,  295,  55,  280,  410,  405,  280,  430]
  else if a.val * 5 + b.val = 20 then #[586,  426,  576,  551,  426,  430,  435,  430,  555,  430,  480,  410,  405,  580,  405,  355,  535,  555,  280,  280,  430,  410,  430,  330,  430]
  else if a.val * 5 + b.val = 21 then #[436,  426,  426,  551,  426,  430,  585,  580,  555,  430,  330,  85,  80,  355,  330,  430,  110,  480,  55,  430,  430,  85,  80,  55,  430]
  else if a.val * 5 + b.val = 22 then #[211,  86,  201,  576,  86,  210,  85,  80,  580,  210,  405,  585,  580,  530,  405,  480,  485,  105,  530,  405,  410,  85,  80,  80,  410]
  else if a.val * 5 + b.val = 23 then #[561,  111,  551,  176,  61,  235,  560,  555,  55,  185,  355,  535,  530,  105,  280,  280,  535,  530,  555,  280,  290,  35,  55,  55,  290]
  else if a.val * 5 + b.val = 24 then #[436,  426,  426,  176,  426,  430,  435,  430,  55,  430,  405,  410,  405,  280,  330,  280,  35,  405,  280,  430,  430,  410,  430,  330,  430]
  else #[]

private def diamondTable (a b : Fin 5) : Array Nat :=
  if a.val * 5 + b.val = 0 then #[2936,  2936,  2691,  2711,  2111,  2832,  592,  582,  332,  332,  2711,  586,  591,  211,  211,  2936,  436,  191,  561,  436,  2436,  436,  191,  561,  436]
  else if a.val * 5 + b.val = 1 then #[2936,  2936,  2566,  2586,  1986,  2882,  2767,  2882,  2582,  332,  2886,  2886,  591,  2586,  1986,  2886,  2886,  2566,  561,  436,  2386,  2386,  566,  561,  436]
  else if a.val * 5 + b.val = 2 then #[2711,  2586,  2591,  2586,  1986,  2882,  592,  2882,  2582,  1982,  2886,  2886,  2641,  2586,  211,  2886,  2886,  2641,  236,  236,  2386,  2386,  216,  211,  211]
  else if a.val * 5 + b.val = 3 then #[2061,  1936,  2566,  2561,  1936,  2132,  367,  2382,  2757,  2132,  2011,  2386,  241,  2636,  2011,  2636,  2561,  2566,  2636,  186,  2011,  2386,  191,  186,  2011]
  else if a.val * 5 + b.val = 4 then #[2061,  1936,  2566,  2561,  1936,  2132,  2767,  2882,  2757,  2132,  2011,  2886,  2641,  2636,  2011,  2636,  2886,  2641,  2636,  186,  2011,  1936,  191,  186,  2011]
  else if a.val * 5 + b.val = 5 then #[2792,  2902,  2902,  2702,  952,  2935,  2935,  2690,  2710,  2110,  2910,  2910,  1215,  2710,  2110,  2910,  2910,  2690,  1185,  1060,  2410,  2410,  1190,  1185,  1060]
  else if a.val * 5 + b.val = 6 then #[1217,  2827,  1202,  952,  952,  2935,  2935,  2565,  2585,  1985,  1210,  2585,  1215,  710,  710,  1060,  2935,  690,  1185,  1060,  1060,  2435,  690,  1185,  1060]
  else if a.val * 5 + b.val = 7 then #[1217,  2902,  2902,  2702,  2102,  2710,  2585,  2590,  2585,  1985,  2910,  2910,  2540,  710,  710,  2910,  2910,  2540,  735,  735,  2410,  2410,  715,  710,  710]
  else if a.val * 5 + b.val = 8 then #[992,  2152,  2402,  2777,  2152,  2060,  1935,  2565,  2560,  1935,  2410,  1910,  740,  2535,  1910,  2685,  2535,  690,  2535,  685,  2410,  1910,  690,  685,  1910]
  else if a.val * 5 + b.val = 9 then #[2792,  2152,  2902,  2777,  2152,  2060,  1935,  2565,  2560,  1935,  2910,  1910,  2540,  2535,  1910,  2910,  2535,  2540,  2535,  685,  2060,  1910,  690,  685,  1910]
  else if a.val * 5 + b.val = 10 then #[2691,  2926,  2926,  1451,  1451,  2930,  1840,  2930,  2830,  2230,  2905,  2790,  2905,  2830,  2230,  1655,  2790,  2905,  1780,  1655,  1655,  1790,  2405,  1780,  1655]
  else if a.val * 5 + b.val = 11 then #[1841,  2926,  2926,  2826,  2226,  2930,  2565,  2930,  1330,  1330,  2830,  2590,  2580,  2580,  1980,  2930,  2565,  2930,  1355,  1355,  2430,  1340,  2430,  1330,  1330]
  else if a.val * 5 + b.val = 12 then #[1841,  1826,  2701,  1451,  1451,  1830,  1840,  2580,  1330,  1330,  2905,  2540,  2905,  2580,  1980,  1655,  1290,  2905,  1780,  1655,  1655,  1290,  2405,  1780,  1655]
  else if a.val * 5 + b.val = 13 then #[1491,  2426,  2051,  2676,  2051,  2430,  1365,  1930,  2555,  1930,  2155,  2540,  1905,  2530,  1905,  2780,  1290,  2530,  1280,  1280,  2155,  1290,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 14 then #[2691,  2926,  2051,  2676,  2051,  2930,  2565,  1930,  2555,  1930,  2155,  2540,  1905,  2530,  1905,  2780,  1290,  2530,  1280,  1280,  2155,  1290,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 15 then #[2061,  2926,  2051,  2676,  2051,  2930,  2435,  2930,  2830,  2230,  2155,  2910,  2405,  2780,  2155,  2780,  2910,  2930,  2780,  1730,  2155,  2410,  2405,  1780,  2155]
  else if a.val * 5 + b.val = 16 then #[2436,  2926,  2926,  2826,  2226,  2930,  1935,  1930,  2555,  1930,  2830,  2585,  1980,  2830,  1980,  2930,  2560,  2555,  2555,  1355,  2430,  1935,  1930,  1830,  1930]
  else if a.val * 5 + b.val = 17 then #[2111,  1826,  2701,  1451,  1451,  1830,  1985,  2580,  1330,  1330,  2905,  1910,  1905,  2530,  1905,  1655,  2535,  2530,  1280,  1280,  1655,  1910,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 18 then #[2436,  2426,  2051,  2676,  2051,  2430,  2435,  1930,  2555,  1930,  2155,  1910,  2405,  2780,  2155,  2780,  2535,  2555,  2780,  1355,  2155,  1910,  2405,  1780,  2155]
  else if a.val * 5 + b.val = 19 then #[2061,  2926,  2051,  2676,  2051,  2930,  1935,  1930,  2555,  1930,  2155,  1910,  1905,  2530,  1905,  2780,  2535,  2530,  1280,  1280,  2155,  1910,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 20 then #[2061,  2926,  2051,  2676,  2051,  2930,  2935,  2930,  2830,  2230,  2155,  2910,  2905,  2780,  2155,  2780,  2910,  2905,  2780,  1655,  2155,  2410,  2430,  1830,  2155]
  else if a.val * 5 + b.val = 21 then #[2936,  2926,  2926,  2826,  2226,  2930,  1935,  1930,  2555,  1930,  2830,  2585,  2580,  2580,  2230,  2930,  2560,  2555,  2555,  1730,  2430,  1935,  1930,  1330,  1930]
  else if a.val * 5 + b.val = 22 then #[2711,  1826,  2701,  1451,  1451,  1830,  2585,  2580,  1330,  1330,  2905,  1910,  1905,  2530,  1905,  1655,  2535,  2530,  1280,  1280,  1655,  1910,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 23 then #[2061,  2426,  2051,  2676,  2051,  2430,  1935,  1930,  2555,  1930,  2155,  1910,  1905,  2530,  1905,  2780,  2535,  2530,  1280,  1280,  2155,  1910,  1905,  1280,  1280]
  else if a.val * 5 + b.val = 24 then #[2936,  2926,  2051,  2676,  2051,  2930,  2935,  1930,  2555,  1930,  2155,  1910,  2905,  2780,  2155,  2780,  2535,  2905,  2780,  1655,  2155,  1910,  1930,  1330,  2155]
  else #[]

private def vals3 (a b c : Fin 5) : Fin 3 → Fin 5 := ![a,b,c]
private def vals4 (a b c d : Fin 5) : Fin 4 → Fin 5 := ![a,b,c,d]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem triangle_good :
    ∀ a b c, Good (vals3 a b c) triangle ((triangleTable a b).getD c.val 0) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem complete_good :
    ∀ a b c d, Good (vals4 a b c d) complete ((completeTable a b).getD (c.val * 5 + d.val) 0) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem square_good :
    ∀ a b c d, Good (vals4 a b c d) square ((squareTable a b).getD (c.val * 5 + d.val) 0) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem diamond_good :
    ∀ a b c d, Good (vals4 a b c d) diamond ((diamondTable a b).getD (c.val * 5 + d.val) 0) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

end E19SmallPalette

/-! Extending a pair assignment for the small high-degree sets. -/

open Finset

namespace E19SmallHigh

section

open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Entry := Block × Fin 5
private abbrev Assignment := Finset Entry

private def degree (M : Finset Block) (x : Point) : ℕ :=
  (M.filter fun b => b.card = 2 ∧ x ∈ b).card

private def large (M : Finset Block) : Finset Block := M.filter fun b => 3 ≤ b.card

private def valid (M : Finset Block) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ M) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private lemma insert_valid {M : Finset Block} {C : Assignment} (hC : valid M C)
    (p : Entry) (hp : p.1 ∈ M)
    (hcompat : ∀ q ∈ C, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    valid M (insert p C) := by
  constructor
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hC.1 q hq
  · intro q hq r hr hqr
    rcases mem_insert.mp hq with he | hq
    · subst q
      rcases mem_insert.mp hr with he | hr
      · exact (hqr he.symm).elim
      · exact hcompat r hr
    · rcases mem_insert.mp hr with he | hr
      · subst r
        exact ⟨(hcompat q hq).1.symm, fun hc => ((hcompat q hq).2 hc.symm).symm⟩
      · exact hC.2 q hq r hr hqr

private def residual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private lemma residual_degree (L : Finset Block) (C : Assignment) (v : Fin 12) :
    (residual L C).filter (fun e => v ∈ e) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst := by
  ext e
  simp only [residual, mem_filter, mem_sdiff]
  tauto

private lemma same_block_color {M : Finset Block} {C : Assignment} (hC : valid M C)
    {p q : Entry} (hp : p ∈ C) (hq : q ∈ C) (he : p.1 = q.1) : p = q := by
  by_contra hn
  exact (hC.2 p hp q hq hn).1 he



private def used (C : Assignment) (v : Point) : Finset (Fin 5) :=
  (C.filter fun p => v ∈ p.1).image Prod.snd

private lemma tight_colors {L M : Finset Block} {C : Assignment}
    (hC : valid M C) (hML : M ⊆ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    (v : Point) (hv : ((residual M C).filter fun e => v ∈ e).card = 7) :
    (used C v).card ≤ if 8 < degree M v then 3 else 2 := by
  let E := M.filter fun e => e.card = 2 ∧ v ∈ e
  let A := C.filter fun p => p.1.card = 2 ∧ v ∈ p.1
  let T := C.filter fun p => 3 ≤ p.1.card ∧ v ∈ p.1
  have hinj : Set.InjOn Prod.fst (C : Set Entry) :=
    fun _ hp _ hq h => same_block_color hC hp hq h
  have ha : A.image Prod.fst = E ∩ C.image Prod.fst := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hp, h2, hvp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC.1 _ hp, h2, hvp⟩, mem_image_of_mem _ hp⟩
    · intro he
      obtain ⟨he, hmem⟩ := mem_inter.mp he
      obtain ⟨_, h2, hve⟩ := mem_filter.mp he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, h2, hve⟩)
  have hp := card_sdiff_add_card_inter E (C.image Prod.fst)
  rw [← ha, card_image_of_injOn (hinj.mono (filter_subset _ C))] at hp
  rw [residual_degree] at hv
  change (E \ C.image Prod.fst).card = 7 at hv
  rw [hv] at hp
  change 7 + A.card = degree M v at hp
  have hE : E.card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
    card_le_card (filter_subset_filter _ hML)
  have hT : T.card ≤ ((large L).filter fun e => v ∈ e).card := by
    rw [← card_image_of_injOn (f := Prod.fst) (s := T) (hinj.mono (filter_subset _ C))]
    apply card_le_card
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hp, hp3, hvp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hML (hC.1 _ hp), hp3⟩, hvp⟩
  have hel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov h3 v
  change _ + 2 * ((large L).filter fun e => v ∈ e).card = 11 at hel
  have hEl : E.card + 2 * T.card ≤ 11 :=
    (Nat.add_le_add hE (Nat.mul_le_mul_left 2 hT)).trans_eq hel
  obtain ⟨b, hb, hvb⟩ := E19H4R1Analytic.mem_support_of_full_support_12 L hfull v
  have hpos : 1 ≤ ((large L).filter fun e => v ∈ e).card :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨hb,hvb⟩⟩
  have hlim : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 :=
    Nat.le_of_add_le_add_right (calc
      _ + 2 ≤ _ + 2 * ((large L).filter fun e => v ∈ e).card :=
        Nat.add_le_add_left (by omega) _
      _ = 9 + 2 := hel)
  have h9 : E.card ≤ 9 := hE.trans hlim
  unfold used
  refine card_image_le.trans ?_
  have hu : C.filter (fun p => v ∈ p.1) = A ∪ T := by
    ext p
    simp only [A, T, mem_filter, mem_union]
    constructor
    · rintro ⟨hp, hvp⟩
      have hs := hsize _ (hML (hC.1 _ hp))
      by_cases h2 : p.1.card = 2
      · exact Or.inl ⟨hp, h2, hvp⟩
      · exact Or.inr ⟨hp, by omega, hvp⟩
    · rintro (⟨hp, _, hvp⟩ | ⟨hp, _, hvp⟩) <;> exact ⟨hp,hvp⟩
  rw [hu]
  have hle := card_union_le A T
  change 7 + A.card = E.card at hp
  change E.card ≤ _
    at hE
  have hEd : E.card = degree M v := rfl
  split_ifs <;> omega

private lemma residual_mono {M : Finset Block} {C D : Assignment} (h : C ⊆ D) :
    residual M D ⊆ residual M C :=
  fun _ he => mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
    fun heC => (mem_sdiff.mp he).2 (image_subset_image h heC)⟩

private lemma used_mono_tight {M : Finset Block} {C D : Assignment}
    (h : C ⊆ D) (hD : valid M D)
    (hc : large M ⊆ C.image Prod.fst)
    (hsize : ∀ e ∈ M, 2 ≤ e.card) (v : Point)
    (hv : ((residual M C).filter fun e => v ∈ e).card ≤ 7)
    (hw : ((residual M D).filter fun e => v ∈ e).card = 7) :
    used C v = used D v := by
  have he : (residual M D).filter (fun e => v ∈ e) =
      (residual M C).filter (fun e => v ∈ e) :=
    eq_of_subset_of_card_le (filter_subset_filter _ (residual_mono h)) (hw ▸ hv)
  unfold used
  apply congrArg (image Prod.snd)
  apply Subset.antisymm (filter_subset_filter _ h)
  intro p hp
  obtain ⟨hpD, hvp⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨?_, hvp⟩
  by_cases hb : 3 ≤ p.1.card
  · obtain ⟨q, hq, heq⟩ := mem_image.mp (hc (mem_filter.mpr ⟨hD.1 p hpD, hb⟩))
    exact (same_block_color hD hpD (h hq) heq.symm) ▸ hq
  · by_contra hpC
    have hpair : p.1.card = 2 := by have := hsize _ (hD.1 p hpD); omega
    have hx : p.1 ∈ (residual M C).filter (fun e => v ∈ e) := by
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hD.1 p hpD, hpair⟩, ?_⟩, hvp⟩
      intro hq
      obtain ⟨q, hq, heq⟩ := mem_image.mp hq
      exact hpC ((same_block_color hD hpD (h hq) heq.symm) ▸ hq)
    exact (mem_sdiff.mp (mem_filter.mp (he.symm ▸ hx)).1).2 (mem_image_of_mem _ hpD)

private lemma residual_degree_le (M : Finset Block) (C : Assignment) (x : Point) :
    ((residual M C).filter fun e => x ∈ e).card ≤ degree M x := by
  rw [residual_degree]
  exact card_le_card sdiff_subset

private def ready (M : Finset Block) (C : Assignment) : Prop :=
  ∀ v, ((residual M C).filter fun e => v ∈ e).card ≤ 7

private def high (M : Finset Block) : Block :=
  univ.filter fun v => 8 ≤ degree M v

private def hard (M : Finset Block) (C : Assignment) : Finset Block :=
  (residual M C).filter fun e => ∃ v ∈ e, v ∈ high M

private def forest (M : Finset Block) (C : Assignment) : Prop :=
  ∀ U ⊆ univ.filter (fun v => ((residual M C).filter fun e => v ∈ e).card = 7),
    U.Nonempty → ∃ x ∈ U, ((hard M C).filter fun e => x ∈ e ∧ e ⊆ U).card ≤ 1

-- At a tight low vertex, two used colors leave a unique complementary set of three colors.
set_option maxHeartbeats 1500000 in
private theorem finish {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    {C₀ : Assignment} (hC₀ : valid M C₀) (hcover : large M ⊆ C₀.image Prod.fst)
    (hr : ready M C₀)
    (hint : ∀ e ∈ residual M C₀, ¬ e ⊆ high M)
    (hinj : ∀ w x y, ({w,x} : Block) ∈ L → ({w,y} : Block) ∈ L →
      7 ≤ degree L w → x ∈ high M → y ∈ high M →
      ((residual M C₀).filter fun e => x ∈ e).card = 7 →
      ((residual M C₀).filter fun e => y ∈ e).card = 7 →
      3 ≤ (used C₀ x).card → used C₀ x = used C₀ y → x = y) :
    ∃ C : Assignment, valid M C ∧ C₀ ⊆ C ∧ ready M C ∧ forest M C := by
  classical
  let candidates := (M.product (univ : Finset (Fin 5))).powerset.filter
    fun C => valid M C ∧ C₀ ⊆ C
  have hmem (C : Assignment) : C ∈ candidates ↔ valid M C ∧ C₀ ⊆ C := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (fun p hp => mem_product.mpr ⟨h.1.1 p hp, mem_univ _⟩), h⟩
  obtain ⟨C, hCc, hmax⟩ := exists_max_image candidates Finset.card
    ⟨C₀, (hmem C₀).mpr ⟨hC₀, Subset.rfl⟩⟩
  obtain ⟨hC, hsub⟩ := (hmem C).mp hCc
  have hd (v : Point) : ((residual M C).filter fun e => v ∈ e).card ≤ 7 :=
    (card_le_card (filter_subset_filter _ (residual_mono hsub))).trans (hr v)
  refine ⟨C, hC, hsub, hd, ?_⟩
  intro U hU hne
  have ht (v : Point) (hv : v ∈ U) :
      ((residual M C).filter fun e => v ∈ e).card = 7 := (mem_filter.mp (hU hv)).2
  have hcompat (u v : Point) (he : ({u,v} : Block) ∈ residual M C) :
      used C u ∪ used C v = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨heM, hno⟩ := mem_sdiff.mp he
    let p : Entry := ({u,v}, i)
    have hpcompat (q : Entry) (hq : q ∈ C) :
        p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
      refine ⟨fun h => hno (mem_image.mpr ⟨q, hq, h.symm⟩), fun h => ?_⟩
      rw [disjoint_left]
      intro w hw hwq
      have hwc : i ∈ used C w := mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hwq⟩, h.symm⟩
      simp only [p, mem_insert, mem_singleton] at hw
      exact hi (hw.elim (fun he => mem_union_left _ (he ▸ hwc))
        (fun he => mem_union_right _ (he ▸ hwc)))
    have hnot : p ∉ C := fun hp => (hpcompat p hp).1 rfl
    have hbest := hmax _ ((hmem _).mpr
      ⟨insert_valid hC p (mem_filter.mp heM).1 hpcompat, hsub.trans (subset_insert _ _)⟩)
    rw [card_insert_of_notMem hnot] at hbest
    omega
  have hu0 (x : Point) (hx : x ∈ U) :
      ((residual M C₀).filter fun e => x ∈ e).card = 7 := by
    have hle := card_le_card (filter_subset_filter (fun e : Block => x ∈ e)
      (residual_mono (M := M) hsub))
    have := hr x
    have := ht x hx
    omega
  have hused (x : Point) (hx : x ∈ U) : used C₀ x = used C x :=
    used_mono_tight hsub hC hcover (fun a ha => hsize _ (hML ha)) x (hr x) (ht x hx)
  by_cases hLow : ∃ x ∈ U, x ∉ high M
  · obtain ⟨x, hx, hxV⟩ := hLow
    refine ⟨x, hx, ?_⟩
    apply card_le_one.mpr
    intro a ha b hb
    have edge (e : Block) (he : e ∈ (hard M C).filter fun e => x ∈ e ∧ e ⊆ U) :
        ∃ y ∈ U, y ∈ high M ∧ e = {x,y} ∧
          3 ≤ (used C y).card ∧ used C y = univ \ used C x ∧ ({x,y} : Block) ∈ L := by
      obtain ⟨heH, hxe, heU⟩ := mem_filter.mp he
      obtain ⟨heR, y, hye, hyV⟩ := mem_filter.mp heH
      have hxy : x ≠ y := fun h => hxV (h.symm ▸ hyV)
      have heq : e = {x,y} := by
        symm
        apply eq_of_subset_of_card_le
        · exact insert_subset hxe (singleton_subset_iff.mpr hye)
        · rw [card_pair hxy, (mem_filter.mp (mem_sdiff.mp heR).1).2]
      have hy := heU hye
      have hxc := tight_colors hC hML hsize hlin hcov h3 hfull x (ht x hx)
      have hyc := tight_colors hC hML hsize hlin hcov h3 hfull y (ht y hy)
      have hxl : degree M x ≤ 7 := by
        by_contra! h
        exact hxV (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hxc' : (used C x).card ≤ 2 := by split_ifs at hxc <;> omega
      have hyc' : (used C y).card ≤ 3 := by split_ifs at hyc <;> omega
      have hall := hcompat x y (heq ▸ heR)
      have hs : univ \ used C x ⊆ used C y := by
        intro i hi
        have hm : i ∈ used C x ∪ used C y := hall.symm ▸ mem_univ i
        exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
      have hsCard := card_sdiff_of_subset (subset_univ (used C x))
      rw [card_univ, Fintype.card_fin] at hsCard
      have := card_le_card hs
      exact ⟨y, hy, hyV, heq, by omega,
        (eq_of_subset_of_card_le hs (by omega)).symm,
        hML ((mem_filter.mp (mem_sdiff.mp (heq ▸ heR)).1).1)⟩
    obtain ⟨y, hy, hyV, rfl, hy3, hyE, hxa⟩ := edge a ha
    obtain ⟨z, hz, hzV, rfl, _, hzE, hxb⟩ := edge b hb
    have hδ : 7 ≤ degree L x :=
      calc 7 = ((residual M C).filter fun e => x ∈ e).card := (ht x hx).symm
        _ ≤ degree M x := residual_degree_le M C x
        _ ≤ degree L x := card_le_card (filter_subset_filter _ hML)
    have hyz : y = z := hinj x y z hxa hxb hδ hyV hzV (hu0 y hy) (hu0 z hz)
      (hused y hy ▸ hy3) ((hused y hy).trans (hyE.trans (hzE.symm.trans (hused z hz).symm)))
    rw [hyz]
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have hzero : ((hard M C).filter fun e => x ∈ e ∧ e ⊆ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hint e (residual_mono hsub (mem_filter.mp (mem_filter.mp he).1).1)
        (fun y hy => by_contra (fun hyV => hLow ⟨y, (mem_filter.mp he).2.2 hy, hyV⟩))
    simp [hzero]

private def twoHits (C : Assignment) (v : Point) : Prop :=
  ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ p.1.card = 2 ∧ q.1.card = 2 ∧ v ∈ p.1 ∧ v ∈ q.1

private lemma degree_drop {L : Finset Block} {C : Assignment} (hC : valid L C)
    {v : Point} (hh : twoHits C v) (hv : degree L v = 9) :
    ((residual L C).filter fun e => v ∈ e).card ≤ 7 := by
  obtain ⟨p, hp, q, hq, hpq, hp2, hq2, hvp, hvq⟩ := hh
  have hpq' := (hC.2 p hp q hq hpq).1
  let R := L.filter (fun e => e.card = 2 ∧ v ∈ e)
  have hle : ({p.1,q.1} : Finset Block) ⊆ R ∩ C.image Prod.fst := by
    apply insert_subset
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC.1 p hp, hp2, hvp⟩, mem_image_of_mem _ hp⟩
    · exact singleton_subset_iff.mpr (mem_inter.mpr
        ⟨mem_filter.mpr ⟨hC.1 q hq, hq2, hvq⟩, mem_image_of_mem _ hq⟩)
  have hc := card_le_card hle
  rw [card_pair hpq'] at hc
  have hsum := card_sdiff_add_card_inter R (C.image Prod.fst)
  change R.card = 9 at hv
  rw [hv] at hsum
  rw [residual_degree]
  change (R \ C.image Prod.fst).card ≤ 7
  omega

private lemma restricted_residual {M L : Finset Block} (hML : M ⊆ L) (C : Assignment) :
    residual M (C.filter fun p => p.1 ∈ M) ⊆ residual L C := by
  intro e he
  obtain ⟨hem, hno⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp hem).1, (mem_filter.mp hem).2⟩, ?_⟩
  intro hh
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
  exact hno (mem_image_of_mem _ (mem_filter.mpr ⟨hp, (mem_filter.mp hem).1⟩))

private lemma used_restricted {L M : Finset Block} (hML : M ⊆ L)
    (C : Assignment) (v : Point) :
    used (C.filter fun p => p.1 ∈ M) v ⊆ used C v :=
  image_subset_image (filter_subset_filter _ (filter_subset _ _))

private lemma valid_restrict {M L : Finset Block} {C : Assignment} (hC : valid L C) :
    valid M (C.filter fun p => p.1 ∈ M) :=
  ⟨fun _ hp => (mem_filter.mp hp).2,
    fun p hp q hq => hC.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1⟩

private structure SmallSeed (L M : Finset Block) where
  table : Assignment
  isValid : valid L table
  covers : large L ⊆ table.image Prod.fst
  hits : ∀ x ∈ high M, twoHits table x
  inside : ∀ e ∈ L, e.card = 2 → e ⊆ high M → e ∈ table.image Prod.fst
  different : ∀ w x y, ({w,x} : Block) ∈ L → ({w,y} : Block) ∈ L →
    7 ≤ degree L w → x ∈ high M → y ∈ high M →
    ((residual L table).filter fun e => x ∈ e).card = 7 →
    ((residual L table).filter fun e => y ∈ e).card = 7 →
    used table x = used table y → x = y

set_option maxHeartbeats 1500000 in
private theorem finish_small {L M : Finset Block} (hML : M ⊆ L)
    (hLM : large L ⊆ M)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    (h9 : ∀ x ∈ high M, degree L x = 9)
    (seed : SmallSeed L M) :
    ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst ∧ ready M C ∧ forest M C := by
  let C₀ := seed.table.filter fun p => p.1 ∈ M
  have hv := valid_restrict (M := M) seed.isValid
  have hc : large M ⊆ C₀.image Prod.fst := by
    intro a ha
    obtain ⟨p, hp, hpv⟩ := mem_image.mp (seed.covers ((filter_subset_filter _ hML) ha))
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpv.symm ▸ (mem_filter.mp ha).1⟩, hpv⟩
  have hr (v : Point) : ((residual M C₀).filter fun e => v ∈ e).card ≤ 7 := by
    by_cases hh : v ∈ high M
    · exact (card_le_card (filter_subset_filter _ (restricted_residual hML _))).trans
        (degree_drop seed.isValid (seed.hits v hh) (h9 v hh))
    · apply (residual_degree_le M C₀ v).trans
      by_contra! h
      exact hh (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hint (e : Block) (he : e ∈ residual M C₀) (heV : e ⊆ high M) : False := by
    have hem := mem_filter.mp (mem_sdiff.mp he).1
    exact (mem_sdiff.mp (restricted_residual hML seed.table he)).2
      (seed.inside e (hML hem.1) hem.2 heV)
  have hx (x : Point) (hxV : x ∈ high M)
      (hx7 : ((residual M C₀).filter fun e => x ∈ e).card = 7)
      (hx3 : 3 ≤ (used C₀ x).card) :
      ((residual L seed.table).filter fun e => x ∈ e).card = 7 ∧
        used C₀ x = used seed.table x := by
    have hle := card_le_card (filter_subset_filter (fun e : Block => x ∈ e)
      (restricted_residual hML seed.table))
    change ((residual M C₀).filter fun e => x ∈ e).card ≤ _ at hle
    have hhi := degree_drop seed.isValid (seed.hits x hxV) (h9 x hxV)
    have hL7 : ((residual L seed.table).filter fun e => x ∈ e).card = 7 := by omega
    have hL3 : (used seed.table x).card ≤ 3 := by
      have := tight_colors seed.isValid (Subset.rfl : L ⊆ L) hsize hlin hcov h3 hfull x hL7
      split_ifs at this <;> omega
    exact ⟨hL7, eq_of_subset_of_card_le (used_restricted hML seed.table x) (by omega)⟩
  have hi (w x y : Point) (hwx : ({w,x} : Block) ∈ L) (hwy : ({w,y} : Block) ∈ L)
      (hw : 7 ≤ degree L w) (hxV : x ∈ high M) (hyV : y ∈ high M)
      (hx7 : ((residual M C₀).filter fun e => x ∈ e).card = 7)
      (hy7 : ((residual M C₀).filter fun e => y ∈ e).card = 7)
      (hx3 : 3 ≤ (used C₀ x).card) (heq : used C₀ x = used C₀ y) : x = y := by
    have hy3 : 3 ≤ (used C₀ y).card := heq ▸ hx3
    obtain ⟨hx7', hxe⟩ := hx x hxV hx7 hx3
    obtain ⟨hy7', hye⟩ := hx y hyV hy7 hy3
    exact seed.different w x y hwx hwy hw hxV hyV hx7' hy7' (hxe.symm.trans (heq.trans hye))
  obtain ⟨C, hC, hs, hd, hf⟩ := finish hML hsize hlin hcov h3 hfull hv hc hr hint hi
  exact ⟨C, hC, hc.trans (image_subset_image hs), hd, hf⟩

private structure Frame (L M : Finset Block) : Prop where
  subset : M ⊆ L
  lower : ∀ e ∈ L, 2 ≤ e.card
  upper : ∀ e ∈ L, e.card ≤ 3
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  covers : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e
  support : ((large L).biUnion id).card = 12

private lemma high_facts {L M : Finset Block} (F : Frame L M)
    {x : Point} (hx : x ∈ high M) :
    degree L x = 9 ∧ ∃ A : ↑(large L), x ∈ A.val ∧
      ∀ B : ↑(large L), x ∈ B.val → B = A := by
  have hd : 8 ≤ degree M x := (mem_filter.mp hx).2
  have hle : degree M x ≤ degree L x := card_le_card (filter_subset_filter _ F.subset)
  have he := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L F.lower F.linear F.covers F.upper x
  change degree L x + 2 * ((large L).filter fun e => x ∈ e).card = 11 at he
  obtain ⟨a, ha, hxa⟩ := E19H4R1Analytic.mem_support_of_full_support_12 L F.support x
  have haa : a ∈ (large L).filter (fun e => x ∈ e) := mem_filter.mpr ⟨ha, hxa⟩
  have hn : 1 ≤ ((large L).filter fun e => x ∈ e).card := card_pos.mpr ⟨a, haa⟩
  refine ⟨by omega, ⟨a,ha⟩, hxa, ?_⟩
  have hh : (large L).filter (fun e => x ∈ e) = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr haa) (by rw [card_singleton]; omega)).symm
  intro B hB
  apply Subtype.ext
  have hB' : B.val ∈ (large L).filter (fun e => x ∈ e) := mem_filter.mpr ⟨B.property, hB⟩
  exact mem_singleton.mp (hh ▸ hB')

private lemma pair_from_high {L M : Finset Block} (F : Frame L M) {x y : Point}
    (hxy : x ≠ y) {A : ↑(large L)} (hA : ∀ B : ↑(large L), x ∈ B.val → B = A)
    (hyA : y ∉ A.val) : ({x,y} : Block) ∈ L := by
  obtain ⟨e, he, hx, hy⟩ := F.covers x y hxy
  have he2 : e.card = 2 := by
    by_contra hh
    have h3 : 3 ≤ e.card := by have := F.lower _ he; omega
    let B : ↑(large L) := ⟨e, mem_filter.mpr ⟨he, h3⟩⟩
    exact hyA (hA B hx ▸ hy)
  have heq : ({x,y} : Block) = e := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [card_pair hxy, he2])
  exact heq.symm ▸ he

private lemma pair_not_in_triple {L M : Finset Block} (F : Frame L M)
    {x y : Point} (hxy : x ≠ y) {A : ↑(large L)}
    (hx : x ∈ A.val) (hy : y ∈ A.val) (hp : ({x,y} : Block) ∈ L) : False := by
  have ha := mem_filter.mp A.property
  have h2 := card_pair hxy
  have hne : ({x,y} : Block) ≠ A.val := by
    intro e
    rw [e] at h2
    omega
  have hs : ({x,y} : Block) ⊆ {x,y} ∩ A.val :=
    subset_inter Subset.rfl (insert_subset hx (singleton_subset_iff.mpr hy))
  have hl := card_le_card hs
  have := F.linear _ hp _ ha.1 hne
  omega

private def proper (L : Finset Block) (c : ↑(large L) → Fin 5) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private lemma used_start {L : Finset Block} {c : ↑(large L) → Fin 5}
    {C : Assignment} (hC : C = (large L).attach.image (fun A => (A.val,c A)))
    {x : Point} {A : ↑(large L)} (hx : x ∈ A.val)
    (hA : ∀ B : ↑(large L), x ∈ B.val → B = A) : used C x = {c A} := by
  ext i
  rw [hC]
  simp only [used, mem_image, mem_filter, mem_attach, true_and, mem_singleton]
  constructor
  · rintro ⟨p, ⟨⟨B, rfl⟩, hxB⟩, rfl⟩
    exact congrArg c (hA B hxB)
  · rintro rfl
    exact ⟨(A.val,c A), ⟨⟨A,rfl⟩, hx⟩, rfl⟩

private lemma used_union (C D : Assignment) (v : Point) :
    used (C ∪ D) v = used C v ∪ used D v := by
  simp only [used, filter_union, image_union]

private def pairEntry (x y : Point) (i : Fin 5) : Entry := ({x,y},i)

private lemma used_insert_pair (C : Assignment) (x y v : Point) (i : Fin 5) :
    used (insert (pairEntry x y i) C) v =
      if v = x ∨ v = y then insert i (used C v) else used C v := by
  classical
  by_cases h : v = x ∨ v = y
  · simp [used, pairEntry, filter_insert, h]
  · simp [used, pairEntry, filter_insert, h]

private lemma insert_pair_valid {L : Finset Block} {C : Assignment}
    (hv : valid L C) {x y : Point} {i : Fin 5}
    (hp : ({x,y} : Block) ∈ L)
    (hn : ({x,y} : Block) ∉ C.image Prod.fst)
    (hx : i ∉ used C x) (hy : i ∉ used C y) :
    valid L (insert (pairEntry x y i) C) := by
  apply insert_valid hv _ hp
  intro q hq
  constructor
  · intro h
    exact hn (mem_image.mpr ⟨q, hq, h.symm⟩)
  · intro h
    rw [disjoint_left]
    intro v hv hvq
    simp only [pairEntry, mem_insert, mem_singleton] at hv
    have hm : i ∈ used C v := mem_image.mpr ⟨q, mem_filter.mpr ⟨hq,hvq⟩, h.symm⟩
    exact hv.elim (fun e => hx (e ▸ hm)) (fun e => hy (e ▸ hm))

private def nPts (N : Block) (p : Entry) : ℕ := (p.1 ∩ N).card

private def pairMass (N : Block) (S : Finset Entry) : ℕ :=
  ∑ p ∈ S, (nPts N p).choose 2

private def big (C : Assignment) (i : Fin 5) : Finset Entry :=
  C.filter fun p => p.2 = i ∧ 3 ≤ p.1.card

private lemma same_color_disjoint {M : Finset Block} {C : Assignment} (hC : valid M C)
    {i : Fin 5} {S : Finset Entry} (hS : ∀ p ∈ S, p ∈ C ∧ p.2 = i) :
    (S : Set Entry).PairwiseDisjoint Prod.fst := by
  intro p hp q hq hne
  exact (hC.2 p (hS p hp).1 q (hS q hq).1 hne).2
    ((hS p hp).2.trans (hS q hq).2.symm)

private lemma card_biUnion_inter {S : Finset Entry} {N : Block}
    (hS : (S : Set Entry).PairwiseDisjoint Prod.fst) :
    (S.biUnion (fun p => p.1 ∩ N)).card = ∑ p ∈ S, nPts N p := by
  apply card_biUnion
  intro p hp q hq hne
  exact (hS hp hq hne).mono inter_subset_left inter_subset_left

private lemma pair_mass_bound {L M : Finset Block} {C : Assignment} (hML : M ⊆ L)
    (hC : valid M C) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (N : Block) (S : Finset Entry) (hS : S ⊆ C) :
    pairMass N S ≤ N.card.choose 2 := by
  let P (p : Entry) := (p.1 ∩ N).powersetCard 2
  have hdis : (S : Set Entry).PairwiseDisjoint P := by
    intro p hp q hq hne
    change Disjoint (P p) (P q)
    rw [disjoint_left]
    intro e hep heq
    obtain ⟨hsubp, he2⟩ := mem_powersetCard.mp hep
    obtain ⟨hsubq, _⟩ := mem_powersetCard.mp heq
    have hle := card_le_card
      (subset_inter (hsubp.trans inter_subset_left) (hsubq.trans inter_subset_left))
    have hb := hlin _ (hML (hC.1 _ (hS hp))) _ (hML (hC.1 _ (hS hq)))
      (hC.2 p (hS hp) q (hS hq) hne).1
    omega
  have hsub : S.biUnion P ⊆ N.powersetCard 2 := by
    intro e he
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right, hc⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdis, card_powersetCard] at hle
  simpa only [P, card_powersetCard, pairMass, nPts] using hle

private def selectedBig (C : Assignment) (I : Finset (Fin 5)) : Finset Entry :=
  C.filter fun p => p.2 ∈ I ∧ 3 ≤ p.1.card

private lemma sum_big (C : Assignment) (I : Finset (Fin 5)) (f : Entry → ℕ) :
    (∑ i ∈ I, ∑ p ∈ big C i, f p) = ∑ p ∈ selectedBig C I, f p := by
  rw [← sum_fiberwise_of_maps_to (s := selectedBig C I) (g := Prod.snd) (t := I)
    (fun p hp => (mem_filter.mp hp).2.1)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext p
  simp only [big, selectedBig, mem_filter]
  constructor
  · rintro ⟨hp, hpi, h3⟩
    exact ⟨⟨hp, hpi.symm ▸ hi, h3⟩, hpi⟩
  · rintro ⟨⟨hp, _, h3⟩, hpi⟩
    exact ⟨hp, hpi, h3⟩

private lemma sum_add_entries {C : Assignment} {I : Finset (Fin 5)} {T : Finset Entry}
    (hT : T ⊆ C) (hd : ∀ p ∈ T, p.2 ∉ I) (f : Entry → ℕ) :
    (∑ i ∈ I, ∑ p ∈ big C i, f p) + (∑ p ∈ T, f p) ≤ ∑ p ∈ C, f p := by
  rw [sum_big]
  have hdis : Disjoint (selectedBig C I) T := by
    rw [disjoint_left]
    intro p hp ht
    exact hd p ht (mem_filter.mp hp).2.1
  rw [← sum_union hdis]
  exact sum_le_sum_of_subset (union_subset (filter_subset _ _) hT)

private def supported (C : Assignment) (i : Fin 5) : Block :=
  (big C i).biUnion Prod.fst

private def spare (C : Assignment) (Y : Block) (i : Fin 5) : Block :=
  Y \ supported C i

private lemma color_mass {L : Finset Block} {C : Assignment}
    (hC : valid L C) (h3 : ∀ a ∈ L, a.card ≤ 3)
    {Y : Block} {i : Fin 5} {x : Point} (hx : x ∉ supported C i) :
    2 * (Y ∩ supported C i).card ≤ pairMass Y (big C i) + 9 := by
  have hS (p : Entry) (hp : p ∈ big C i) : p ∈ C ∧ p.2 = i :=
    ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hdis := same_color_disjoint hC hS
  have hc3 (p : Entry) (hp : p ∈ big C i) : p.1.card = 3 := by
    have := h3 _ (hC.1 p (hS p hp).1)
    have := (mem_filter.mp hp).2.2
    omega
  have hu : (supported C i).card = 3 * (big C i).card := by
    unfold supported
    rw [card_biUnion hdis, sum_congr rfl hc3, sum_const, smul_eq_mul, Nat.mul_comm]
  have hb : (supported C i).card ≤ 11 := by
    have hs : supported C i ⊆ univ.erase x :=
      fun y hy => mem_erase.mpr ⟨fun he => hx (he ▸ hy), mem_univ _⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hh
    exact hh
  have he : ((big C i).biUnion (fun p => p.1 ∩ Y)) = Y ∩ supported C i := by
    ext v
    simp only [supported, mem_biUnion, mem_inter]
    tauto
  rw [← he, card_biUnion_inter hdis, mul_sum]
  have hsum : ∑ p ∈ big C i, 2 * nPts Y p ≤
      ∑ p ∈ big C i, ((nPts Y p).choose 2 + 3) := by
    apply sum_le_sum
    intro p hp
    have hm : nPts Y p ≤ 3 := by
      exact (card_le_card inter_subset_left).trans (hc3 p hp).le
    interval_cases nPts Y p <;> decide
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  change _ ≤ pairMass Y (big C i) + (big C i).card * 3 at hsum
  omega

private lemma full_part {L : Finset Block} {C : Assignment}
    (hC : valid L C) (h3 : ∀ a ∈ L, a.card ≤ 3)
    {Y : Block} {i : Fin 5} {x : Point} (hx : x ∉ supported C i)
    (hY : 7 ≤ (Y ∩ supported C i).card) :
    ∃ p ∈ big C i, p.1 ⊆ Y := by
  have hS (p : Entry) (hp : p ∈ big C i) : p ∈ C ∧ p.2 = i :=
    ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hd := same_color_disjoint hC hS
  have h3eq (p : Entry) (hp : p ∈ big C i) : p.1.card = 3 := by
    have := h3 _ (hC.1 p (hS p hp).1)
    have := (mem_filter.mp hp).2.2
    omega
  have huc : (supported C i).card = 3 * (big C i).card := by
    unfold supported
    rw [card_biUnion hd, sum_congr rfl h3eq, sum_const, smul_eq_mul, Nat.mul_comm]
  have hb := card_le_card (s := supported C i) (t := univ.erase x)
    (fun y hy => mem_erase.mpr ⟨fun he => hx (he ▸ hy), mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hb
  by_contra! hn
  have hh (p : Entry) (hp : p ∈ big C i) : nPts Y p ≤ 2 := by
    by_contra! he
    have heq : p.1 ∩ Y = p.1 := eq_of_subset_of_card_le inter_subset_left (by
      change p.1.card ≤ nPts Y p
      rw [h3eq p hp]
      omega)
    exact hn p hp (heq ▸ inter_subset_right)
  have hs := sum_le_sum (g := fun _ => 2) hh
  rw [sum_const, smul_eq_mul] at hs
  have he : ((big C i).biUnion (fun p => p.1 ∩ Y)) = Y ∩ supported C i := by
    ext v
    simp only [supported, mem_biUnion, mem_inter]
    tauto
  rw [← he, card_biUnion_inter hd] at hY
  omega

private def shade (a : Fin 5) : Finset (Fin 5) := univ.erase a

private def slots (C : Assignment) (Y : Block) (a : Fin 5) :
    Finset (Fin 5 × Point) :=
  (shade a).biUnion fun i => (spare C Y i).image fun x => (i,x)

private lemma mem_slots {C : Assignment} {Y : Block} {a : Fin 5} {i : Fin 5}
    {x : Point} :
    (i,x) ∈ slots C Y a ↔ i ≠ a ∧ x ∈ Y ∧ x ∉ supported C i := by
  simp only [slots, shade, spare, mem_biUnion, mem_erase, mem_univ, and_true,
    mem_image, mem_sdiff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, _, hx, rfl, rfl⟩
    exact ⟨h,hx⟩
  · rintro ⟨h,hx⟩
    exact ⟨i,h,x,hx,rfl,rfl⟩

private lemma slots_card (C : Assignment) (Y : Block) (a : Fin 5) :
    (slots C Y a).card = ∑ i ∈ shade a, (spare C Y i).card := by
  unfold slots
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  · intro i _ j _ hij
    change Disjoint _ _
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, hq⟩ := mem_image.mp hq
    exact hij (congrArg Prod.fst hq).symm

private lemma no_other_support {C : Assignment} {x : Point} {a : Fin 5}
    (hx : used C x = {a}) {i : Fin 5} (hi : i ≠ a) :
    x ∉ supported C i := by
  intro h
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h
  obtain ⟨hpC, hpi, _⟩ := mem_filter.mp hp
  have hm : i ∈ used C x := mem_image.mpr ⟨p, mem_filter.mpr ⟨hpC,hxp⟩, hpi⟩
  exact hi (mem_singleton.mp (hx ▸ hm))

private lemma spare_and_cover (C : Assignment) (Y : Block) (i : Fin 5) :
    (spare C Y i).card + (Y ∩ supported C i).card = Y.card :=
  card_sdiff_add_card_inter _ _

private lemma scarce_cover {C : Assignment} {Y : Block} {a i : Fin 5}
    (hY : Y.card = 8) (hi : i ≠ a) (hs : (slots C Y a).card ≤ 1) :
    7 ≤ (Y ∩ supported C i).card := by
  have hl : (spare C Y i).card ≤ (slots C Y a).card := by
    rw [slots_card]
    exact single_le_sum (f := fun j => (spare C Y j).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have := spare_and_cover C Y i
  omega

/-- Each covered point gives a lower bound on the number of pairs inside its color class. -/
private lemma scarce_mass {L : Finset Block} {C : Assignment}
    (hC : valid L C) (h3 : ∀ a ∈ L, a.card ≤ 3)
    {Y : Block} (hY : Y.card = 8) {x : Point} {a : Fin 5}
    (hx : used C x = {a}) (hs : (slots C Y a).card ≤ 1) :
    28 ≤ (∑ i ∈ shade a, pairMass Y (big C i)) + 2 * (slots C Y a).card := by
  have he (i : Fin 5) (hi : i ∈ shade a) :
      7 ≤ pairMass Y (big C i) + 2 * (spare C Y i).card := by
    have := color_mass hC h3 (Y := Y) (no_other_support hx (mem_erase.mp hi).1)
    have := spare_and_cover C Y i
    omega
  have hh := sum_le_sum he
  have hs' := slots_card C Y a
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← hs'] at hh
  have hsize : (shade a).card = 4 := by simp [shade]
  rw [hsize] at hh
  omega

/-- A scarce degree-nine vertex can move a triple into its own color to release new pairs. -/
private lemma scarce_move {L : Finset Block} {C : Assignment}
    (hC : valid L C) (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A : Block} {a b : Fin 5} {x w : Point} (hxA : x ∈ A) (hwA : w ∉ A)
    (ha : (A,a) ∈ C) (hA : A.card = 3)
    (hx : used C x = {a}) (hw : used C w = {b}) (hab : a ≠ b)
    {Y : Block} (hYdef : Y = univ \ insert w A) (hY : Y.card = 8)
    (hs : (slots C Y a).card ≤ 1) :
    (∀ p ∈ big C a, p = (A,a)) ∧
      ∃ p ∈ C, p.1.card = 3 ∧ p.1 ⊆ Y ∧ p.2 ≠ a ∧ p.2 ≠ b := by
  have hmass := scarce_mass hC h3 hY hx hs
  have hbound := pair_mass_bound (Subset.rfl : L ⊆ L) hC hlin Y C Subset.rfl
  rw [hY] at hbound
  change pairMass Y C ≤ 28 at hbound
  have haonly (p : Entry) (hp : p ∈ big C a) : p = (A,a) := by
    by_contra hne
    obtain ⟨hpC, hpa, hp3⟩ := mem_filter.mp hp
    have hdis := (hC.2 p hpC (A,a) ha hne).2 hpa
    have hpY : p.1 ⊆ Y := by
      intro u hu
      rw [hYdef]
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | huA
      · have hh : a ∈ used C u := mem_image.mpr ⟨p, mem_filter.mpr ⟨hpC,hu⟩, hpa⟩
        exact hab (mem_singleton.mp (hw ▸ hh))
      · exact disjoint_left.mp hdis hu huA
    let I := shade a
    have hsum := sum_add_entries (C := C) (I := I) (T := {p})
      (by simpa using hpC) (by simp [I, shade, hpa]) (fun q => (nPts Y q).choose 2)
    rw [sum_singleton] at hsum
    have hl : (∑ i ∈ shade a, pairMass Y (big C i)) + (nPts Y p).choose 2 ≤ 28 :=
      hsum.trans hbound
    have hp3' : p.1.card = 3 := by have := h3 _ (hC.1 p hpC); omega
    have hn : nPts Y p = 3 := by simp [nPts, inter_eq_left.mpr hpY, hp3']
    rw [hn] at hl
    change _ + 3 ≤ 28 at hl
    omega
  refine ⟨haonly, ?_⟩
  have hsmall : ({a,b} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card := by
    rw [card_pair hab, card_univ, Fintype.card_fin]
    decide
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hsmall
  simp only [mem_insert, mem_singleton, not_or] at hi
  obtain ⟨p, hp, hpY⟩ := full_part hC h3 (no_other_support hx hi.1)
    (scarce_cover hY hi.1 hs)
  obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp
  exact ⟨p, hpC, by have := h3 _ (hC.1 p hpC); omega, hpY,
    fun h => hi.1 (hpi.symm.trans h), fun h => hi.2 (hpi.symm.trans h)⟩

private def Pairs (M : Finset Block) : Finset Block := M.filter fun e => e.card = 2

private def deg (E : Finset Block) (x : Point) : ℕ := (E.filter (x ∈ ·)).card

private lemma deg_pairs (M : Finset Block) (x : Point) : deg (Pairs M) x = degree M x := by
  unfold deg Pairs degree
  rw [filter_filter]

set_option maxHeartbeats 1500000 in
private theorem output {L M : Finset Block} (F : Frame L M) (hLM : large L ⊆ M)
    (seed : SmallSeed L M) :
    ∃ (f : ↑(large M) → Fin 5) (N : Fin 5 → Finset Block),
      let E := Pairs M \ univ.biUnion N
      (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
      (∀ i, N i ⊆ Pairs M) ∧
      (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
      (∀ (A : ↑(large M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
      (∀ v, deg E v ≤ 7) ∧
      ∀ U ⊆ univ.filter (fun v => deg E v = 7), U.Nonempty →
        ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < deg (Pairs M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1 := by
  classical
  obtain ⟨C, hC, hcover, hdeg, hforest⟩ := finish_small F.subset hLM F.lower F.linear
    F.covers F.upper F.support (fun _ hx => (high_facts F hx).1) seed
  have hex (a : ↑(large M)) : ∃ i : Fin 5, (a.val, i) ∈ C := by
    obtain ⟨⟨e,i⟩, he, hei⟩ := mem_image.mp (hcover a.property)
    change e = a.val at hei
    subst e
    exact ⟨i, he⟩
  choose c hcolor using hex
  let N (i : Fin 5) : Finset Block :=
    (C.filter fun q => q.1.card = 2 ∧ q.2 = i).image Prod.fst
  have hn (i : Fin 5) (e : Block) : e ∈ N i ↔ (e,i) ∈ C ∧ e.card = 2 := by
    simp only [N, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a,j⟩, ⟨h, h2, rfl⟩, rfl⟩
      exact ⟨h, h2⟩
    · rintro ⟨h,h2⟩
      exact ⟨(e,i), ⟨h,h2,rfl⟩, rfl⟩
  have hres : Pairs M \ univ.biUnion N = residual M C := by
    ext e
    simp only [Pairs, residual, mem_sdiff, mem_filter, mem_biUnion, mem_univ, true_and, hn, mem_image]
    constructor
    · rintro ⟨⟨he, h2⟩, hno⟩
      refine ⟨⟨he,h2⟩, ?_⟩
      rintro ⟨⟨a,i⟩, ha, rfl⟩
      exact hno ⟨i,ha,h2⟩
    · rintro ⟨⟨he,h2⟩, hno⟩
      exact ⟨⟨he,h2⟩, fun ⟨i,hi,_⟩ => hno ⟨(e,i),hi,rfl⟩⟩
  refine ⟨c, N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne ⟨v, hv⟩ hcol
    have hab : (a.val,c a) ≠ (b.val,c b) :=
      fun he => hne (Subtype.ext (congrArg Prod.fst he))
    exact disjoint_left.mp ((hC.2 _ (hcolor a) _ (hcolor b) hab).2 hcol)
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · intro i e he
    obtain ⟨heC, h2⟩ := (hn i e).mp he
    exact mem_filter.mpr ⟨hC.1 _ heC,h2⟩
  · intro i a ha b hb hab
    exact (hC.2 _ ((hn i a).mp ha).1 _ ((hn i b).mp hb).1
      (fun he => hab (congrArg Prod.fst he))).2 rfl
  · intro a e he
    obtain ⟨heC, h2⟩ := (hn (c a) e).mp he
    have ha3 := (mem_filter.mp a.property).2
    have hne : (a.val,c a) ≠ (e,c a) := by
      intro he
      have hh := congrArg (fun p : Entry => p.1.card) he
      change a.val.card = e.card at hh
      omega
    exact (hC.2 _ (hcolor a) _ heC hne).2 rfl
  · rw [hres]
    exact hdeg
  · rw [hres]
    intro U hU hne
    obtain ⟨x, hx, hh⟩ := hforest U hU hne
    refine ⟨x,hx,?_⟩
    convert hh using 2
    ext e
    simp only [hard, filter_filter, mem_filter, high, mem_univ, true_and, deg_pairs]
    rfl

private lemma combine {L : Finset Block} {C D : Assignment}
    (hC : valid L C) (hD : valid L D)
    (h₃ : ∀ p ∈ C, 3 ≤ p.1.card) (h₂ : ∀ q ∈ D, q.1.card = 2)
    (hfree : ∀ q ∈ D, ∀ x ∈ q.1, q.2 ∉ used C x) : valid L (C ∪ D) := by
  have mixed (p) (hp : p ∈ C) (q) (hq : q ∈ D) :
      p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    constructor
    · intro he
      have ha := h₃ p hp
      rw [he, h₂ q hq] at ha
      omega
    · intro he
      rw [disjoint_left]
      intro x hx hxq
      exact hfree q hq x hxq (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,hx⟩, he⟩)
  refine ⟨fun p hp => (mem_union.mp hp).elim (hC.1 p) (hD.1 p), ?_⟩
  intro p hp q hq hne
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
  · exact hC.2 p hp q hq hne
  · exact mixed p hp q hq
  · exact ⟨(mixed q hq p hp).1.symm, fun he => ((mixed q hq p hp).2 he.symm).symm⟩
  · exact hD.2 p hp q hq hne

private def triplesTable (L : Finset Block) (c : ↑(large L) → Fin 5) : Assignment :=
  (large L).attach.image fun A => (A.val,c A)

private lemma triplesTable_valid {L : Finset Block} {c : ↑(large L) → Fin 5}
    (hc : proper L c) : valid L (triplesTable L c) ∧
      large L ⊆ (triplesTable L c).image Prod.fst := by
  constructor
  · constructor
    · intro p hp
      obtain ⟨A, _, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp A.property).1
    · intro p hp q hq hpq
      obtain ⟨A, _, rfl⟩ := mem_image.mp hp
      obtain ⟨B, _, rfl⟩ := mem_image.mp hq
      have hne : A ≠ B := fun h => hpq (by rw [h])
      refine ⟨fun h => hne (Subtype.ext h), fun h => ?_⟩
      rw [disjoint_left]
      exact fun v hva hvb => hc A B hne ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ h
  · intro b hb
    exact mem_image.mpr ⟨(b, c ⟨b,hb⟩),
      mem_image_of_mem _ (mem_attach _ (⟨b,hb⟩ : ↑(large L))), rfl⟩

private structure HighIndex (L M : Finset Block) (n : Nat) where
  point : Fin n → Point
  inj : Function.Injective point
  mem : ∀ i, point i ∈ high M
  onto : ∀ x ∈ high M, ∃ i, point i = x
  own : Fin n → ↑(large L)
  owns : ∀ i, point i ∈ (own i).val
  unique : ∀ i (A : ↑(large L)), point i ∈ A.val → A = own i

private lemma HighIndex.of_enum {L M : Finset Block} (F : Frame L M)
    {n : Nat} (v : Fin n → Point) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ high M) (honto : ∀ x ∈ high M, ∃ i, v i = x) :
    ∃ I : HighIndex L M n, I.point = v := by
  have he (i : Fin n) := (high_facts F (hmem i)).2
  choose A ha using he
  exact ⟨⟨v, hinj, hmem, honto, A, fun i => (ha i).1, fun i => (ha i).2⟩, rfl⟩

private lemma HighIndex.pair {L M : Finset Block} (F : Frame L M)
    {n : Nat} (I : HighIndex L M n) {i j} (h : I.own i ≠ I.own j) :
    ({I.point i,I.point j} : Block) ∈ L := by
  have hij : i ≠ j := fun e => h (congrArg I.own e)
  exact pair_from_high F (fun e => hij (I.inj e)) (I.unique i)
    (fun hmem => h ((I.unique j (I.own i) hmem)))

private lemma HighIndex.base_used {L M : Finset Block}
    {n : Nat} (I : HighIndex L M n) (c : ↑(large L) → Fin 5) (i : Fin n) :
    used (triplesTable L c) (I.point i) = {c (I.own i)} :=
  used_start rfl (I.owns i) (I.unique i)

private structure PureTriples (L : Finset Block) (C : Assignment) : Prop where
  valid : valid L C
  covers : large L ⊆ C.image Prod.fst
  triple : ∀ p ∈ C, p.1.card = 3

private lemma pure_start {L : Finset Block} {c : ↑(large L) → Fin 5}
    (h3 : ∀ e ∈ L, e.card ≤ 3) (hc : proper L c) :
    PureTriples L (triplesTable L c) := by
  have ⟨hv, hcover⟩ := triplesTable_valid hc
  refine ⟨hv, hcover, ?_⟩
  intro p hp
  obtain ⟨A, _, rfl⟩ := mem_image.mp hp
  have hm := mem_filter.mp A.property
  have hle := h3 _ hm.1
  exact le_antisymm hle hm.2

private lemma pure_used_iff {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C) (i : Fin 5) (x : Point) :
    i ∈ used C x ↔ x ∈ supported C i := by
  constructor
  · intro hi
    obtain ⟨p, hp, hpi⟩ := mem_image.mp hi
    obtain ⟨hpC,hxp⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpC,hpi,(hC.triple _ hpC).ge⟩, hxp⟩
  · intro hi
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hi
    obtain ⟨hpC,hpi,_⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hpC,hxp⟩,hpi⟩

private lemma recolor {L : Finset Block} {C : Assignment} {p : Entry} {i : Fin 5}
    (hC : PureTriples L C) (hp : p ∈ C)
    (hdis : ∀ q ∈ C, q.2 = i → Disjoint p.1 q.1) :
    ∃ D : Assignment, PureTriples L D ∧
      (∀ x ∉ p.1, used D x = used C x) ∧
      (∀ j ≠ i, supported D j ⊆ supported C j) ∧
      supported D i = supported C i ∪ p.1 ∧
      p.1 ⊆ spare D p.1 p.2 := by
  let q : Entry := (p.1,i)
  let D := insert q (C.erase p)
  have hv : valid L (C.erase p) :=
    ⟨fun e he => hC.valid.1 e (erase_subset _ _ he),
      fun e he f hf => hC.valid.2 e (erase_subset _ _ he) f (erase_subset _ _ hf)⟩
  have hD : valid L D := insert_valid hv q (hC.valid.1 p hp) (by
    intro r hr
    obtain ⟨hrp,hrC⟩ := mem_erase.mp hr
    exact ⟨fun he => hrp (same_block_color hC.valid hrC hp he.symm),
      fun he => hdis r hrC he.symm⟩)
  have hm (r : Entry) : r ∈ D ↔ r = q ∨ r ≠ p ∧ r ∈ C := by
    simp only [D, mem_insert, mem_erase]
  have hc' : PureTriples L D := by
    refine ⟨hD, ?_, ?_⟩
    · intro e he
      obtain ⟨r, hr, hrv⟩ := mem_image.mp (hC.covers he)
      by_cases hrs : r = p
      · subst r
        exact mem_image.mpr ⟨q,(hm _).mpr (Or.inl rfl),hrv⟩
      · exact mem_image.mpr ⟨r,(hm _).mpr (Or.inr ⟨hrs,hr⟩),hrv⟩
    · intro r hr
      rcases (hm _).mp hr with rfl | ⟨_, hr⟩
      · exact hC.triple p hp
      · exact hC.triple r hr
  have hpi : p.2 ≠ i := by
    intro he
    have hd := hdis p hp he
    rw [disjoint_self] at hd
    have := hC.triple p hp
    rw [hd] at this
    simp at this
  have hmem {v : Point} {j : Fin 5} :
      j ∈ used D v ↔ (j = i ∧ v ∈ p.1) ∨
        ∃ r ∈ C, r ≠ p ∧ v ∈ r.1 ∧ r.2 = j := by
    constructor
    · intro hh
      obtain ⟨r, hr, hrj⟩ := mem_image.mp hh
      obtain ⟨hr, hvr⟩ := mem_filter.mp hr
      rcases (hm r).mp hr with rfl | ⟨hrp,hr⟩
      · exact Or.inl ⟨hrj.symm,hvr⟩
      · exact Or.inr ⟨r,hr,hrp,hvr,hrj⟩
    · rintro (⟨rfl,hv⟩ | ⟨r,hr,hrp,hv,hrj⟩)
      · exact mem_image.mpr ⟨q,mem_filter.mpr ⟨(hm _).mpr (Or.inl rfl),hv⟩,rfl⟩
      · exact mem_image.mpr ⟨r,mem_filter.mpr ⟨(hm _).mpr (Or.inr ⟨hrp,hr⟩),hv⟩,hrj⟩
  refine ⟨D, hc', ?_, ?_, ?_, ?_⟩
  · intro v hv
    ext j
    rw [hmem]
    constructor
    · rintro (⟨_, hh⟩ | ⟨r,hr,_,hvr,hrj⟩)
      · exact (hv hh).elim
      · exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hvr⟩,hrj⟩
    · intro hj
      obtain ⟨r,hr,hrj⟩ := mem_image.mp hj
      obtain ⟨hr,hvr⟩ := mem_filter.mp hr
      exact Or.inr ⟨r,hr,fun he => hv (he ▸ hvr),hvr,hrj⟩
  · intro j hji v hv
    rw [← pure_used_iff hc', hmem] at hv
    obtain ⟨r,hr,_,hvr,hrj⟩ := hv.resolve_left (fun he => hji he.1)
    exact (pure_used_iff hC j v).mp (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hvr⟩,hrj⟩)
  · ext v
    rw [← pure_used_iff hc', hmem, mem_union, ← pure_used_iff hC]
    constructor
    · rintro (⟨_,h⟩ | ⟨r,hr,_,hvr,hri⟩)
      · exact Or.inr h
      · exact Or.inl (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hvr⟩,hri⟩)
    · rintro (hh | hv)
      · obtain ⟨r,hr,hri⟩ := mem_image.mp hh
        obtain ⟨hr,hvr⟩ := mem_filter.mp hr
        exact Or.inr ⟨r,hr,fun he => hpi (he ▸ hri),hvr,hri⟩
      · exact Or.inl ⟨rfl,hv⟩
  · intro v hv
    refine mem_sdiff.mpr ⟨hv, ?_⟩
    intro hb
    rw [← pure_used_iff hc', hmem] at hb
    obtain ⟨r,hr,hrp,hvr,hrj⟩ := hb.resolve_left (fun he => hpi he.1)
    exact disjoint_left.mp ((hC.valid.2 r hr p hp hrp).2 hrj) hvr hv

private lemma supported_card {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C) (i : Fin 5) :
    (supported C i).card = 3 * (big C i).card := by
  have hd := same_color_disjoint hC.valid (S := big C i) (fun p hp =>
    ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩)
  unfold supported
  rw [card_biUnion hd]
  have hp (p : Entry) (hp : p ∈ big C i) : p.1.card = 3 :=
    hC.triple p (mem_filter.mp hp).1
  rw [sum_congr rfl hp, sum_const, smul_eq_mul, Nat.mul_comm]

private lemma slots_monotone_except {C D : Assignment} {a b : Fin 5}
    {Y : Block} (hY : Y.card = 8) (hsubset : ∀ j ≠ a, supported D j ⊆ supported C j)
    (ha : (supported D a).card ≤ 6) (hbefore : 2 ≤ (slots C Y b).card) :
    2 ≤ (slots D Y b).card := by
  by_cases h : a = b
  · have hle : slots C Y b ⊆ slots D Y b := by
      intro p hp
      obtain ⟨i,y⟩ := p
      obtain ⟨hi, hy, hnot⟩ := mem_slots.mp hp
      exact mem_slots.mpr ⟨hi,hy,fun he => hnot (hsubset i (h.symm ▸ hi) he)⟩
    exact hbefore.trans (card_le_card hle)
  · have hdiff := spare_and_cover D Y a
    have hi := card_le_card (inter_subset_right (s₁ := Y) (s₂ := supported D a))
    have hc : 2 ≤ (spare D Y a).card := by omega
    rw [slots_card]
    exact hc.trans (single_le_sum (f := fun j => (spare D Y j).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨h,mem_univ _⟩))

private lemma slot_repair {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A : Block} {a b : Fin 5} {x w : Point} (hxA : x ∈ A) (hwA : w ∉ A)
    (ha : (A,a) ∈ C) (hA : A.card = 3)
    (hx : used C x = {a}) (hw : used C w = {b}) (hab : a ≠ b)
    {Y : Block} (hYdef : Y = univ \ insert w A) (hY : Y.card = 8)
    (hs : (slots C Y a).card ≤ 1) :
    ∃ D : Assignment, PureTriples L D ∧
      (∀ v ∉ Y, used D v = used C v) ∧
      (∀ Z : Block, Z.card = 8 → ∀ j, 2 ≤ (slots C Z j).card → 2 ≤ (slots D Z j).card) ∧
      2 ≤ (slots D Y a).card := by
  obtain ⟨honly,p,hp,hp3,hpY,hpa,hpb⟩ :=
    scarce_move hC.valid h3 hlin hxA hwA ha hA hx hw hab hYdef hY hs
  have ho : supported C a = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨q,hq,hvq⟩ := mem_biUnion.mp hv
      obtain rfl := honly q hq
      exact hvq
    · intro hv
      exact mem_biUnion.mpr ⟨(A,a),mem_filter.mpr ⟨ha,rfl,hA.ge⟩,hv⟩
  obtain ⟨D, hD, hEq, hSub, hSup, hNew⟩ := recolor hC hp (i := a) (by
    intro q hq hqa
    have he : q = (A,a) := honly q
      (mem_filter.mpr ⟨hq,hqa,(hC.triple _ hq).ge⟩)
    subst q
    rw [disjoint_left]
    intro v hv hvA
    have hy := hpY hv
    rw [hYdef] at hy
    exact (mem_sdiff.mp hy).2 (mem_insert_of_mem hvA))
  have haD : (supported D a).card ≤ 6 := by
    rw [hSup, ho]
    exact (card_union_le _ _).trans (by omega)
  refine ⟨D, hD, fun v hv => hEq v (fun h => hv (hpY h)),
    fun Z hZ j hbefore => slots_monotone_except hZ hSub haD hbefore, ?_⟩
  have hSub' : p.1 ⊆ spare D Y p.2 :=
    fun v hv => mem_sdiff.mpr ⟨hpY hv,(mem_sdiff.mp (hNew hv)).2⟩
  rw [slots_card]
  have hle := card_le_card hSub'
  rw [hp3] at hle
  exact (show 2 ≤ 3 by decide).trans (hle.trans
    (single_le_sum (f := fun j => (spare D Y j).card) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hpa,mem_univ _⟩)))

private lemma no_zero_same {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A B Y : Block} {a : Fin 5} {x w : Point} (hx : used C x = {a})
    (hw : w ∈ B) (ha : (A,a) ∈ C) (hb : (B,a) ∈ C) (hne : A ≠ B)
    (hYdef : Y = univ \ insert w A) (hY : Y.card = 8) :
    (slots C Y a).Nonempty := by
  by_contra hn
  have h0 : (slots C Y a).card = 0 := card_eq_zero.mpr (not_not.mp (nonempty_iff_ne_empty.not.mp hn))
  have hmass := scarce_mass hC.valid h3 hY hx (by omega)
  have hbound := pair_mass_bound (Subset.rfl : L ⊆ L) hC.valid hlin Y C Subset.rfl
  rw [hY] at hbound
  change pairMass Y C ≤ 28 at hbound
  have hd : Disjoint B A :=
    (hC.valid.2 _ hb _ ha (fun h => hne (congrArg Prod.fst h).symm)).2 rfl
  have hs : B.erase w ⊆ B ∩ Y := by
    intro v hv
    obtain ⟨hvw,hvB⟩ := mem_erase.mp hv
    refine mem_inter.mpr ⟨hvB, ?_⟩
    rw [hYdef]
    exact mem_sdiff.mpr ⟨mem_univ _, fun he =>
      (mem_insert.mp he).elim hvw (disjoint_left.mp hd hvB)⟩
  have hmc := card_le_card hs
  rw [card_erase_of_mem hw] at hmc
  have hb3 := hC.triple _ hb
  change B.card = 3 at hb3
  rw [hb3] at hmc
  have hn2 : 2 ≤ nPts Y (B,a) := hmc
  have hn3 : 1 ≤ (nPts Y (B,a)).choose 2 := Nat.choose_le_choose 2 hn2
  let I := shade a
  have hsum := sum_add_entries (C := C) (I := I) (T := {(B,a)})
    (by simpa using hb) (by simp [I, shade]) (fun q => (nPts Y q).choose 2)
  rw [sum_singleton] at hsum
  have htot : (∑ i ∈ shade a, pairMass Y (big C i)) + (nPts Y (B,a)).choose 2 ≤ 28 :=
    hsum.trans hbound
  omega

private lemma shared_slots_same {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C) (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A B Y : Block} {a : Fin 5} {x y w : Point}
    (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hx : used C x = {a}) (hy : used C y = {a}) (hw : used C w = {a})
    (hwA : w ∉ A) (hwB : w ∈ B)
    (ha : (A,a) ∈ C) (hb : (B,a) ∈ C)
    (hYdef : Y = univ \ insert w A) (hY : Y.card = 8) :
    2 ≤ (slots C Y a).card := by
  by_contra! hbad
  have hs : (slots C Y a).card ≤ 1 := by omega
  obtain ⟨⟨i,z⟩, hp⟩ := no_zero_same hC h3 hlin hx hwB ha hb (fun he => hwA (he.symm ▸ hwB)) hYdef hY
  obtain ⟨hi, hzY, hz⟩ := mem_slots.mp hp
  have hl := scarce_cover hY hi hs
  have hsub : supported C i \ Y ⊆ (A.erase x).erase y := by
    intro v hv
    obtain ⟨hvi,hvn⟩ := mem_sdiff.mp hv
    have hv' : v ∈ insert w A := by
      by_contra he
      exact hvn (hYdef.symm ▸ mem_sdiff.mpr ⟨mem_univ _, he⟩)
    have hvw : v ≠ w := fun he => no_other_support hw hi (he ▸ hvi)
    have hvx : v ≠ x := fun he => no_other_support hx hi (he ▸ hvi)
    have hvy : v ≠ y := fun he => no_other_support hy hi (he ▸ hvi)
    exact mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx,(mem_insert.mp hv').resolve_left hvw⟩⟩
  have hd := card_le_card hsub
  have hA := hC.triple _ ha
  change A.card = 3 at hA
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hyA⟩), card_erase_of_mem hxA, hA] at hd
  have hsum := card_sdiff_add_card_inter (supported C i) Y
  rw [inter_comm] at hsum
  have hsum' := spare_and_cover C Y i
  have hmultiple := supported_card hC i
  have hp' : 1 ≤ (spare C Y i).card := card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hzY,hz⟩⟩
  omega

private def outside (A : Block) (w : Point) : Block := univ \ insert w A

private lemma outside_card {A : Block} {w : Point} (hA : A.card = 3) (hw : w ∉ A) :
    (outside A w).card = 8 := by
  unfold outside
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem hw,hA]

private lemma outside_pair {L M : Finset Block} (F : Frame L M)
    {x w z : Point} {A : ↑(large L)} (hxA : x ∈ A.val)
    (hx : ∀ B : ↑(large L), x ∈ B.val → B = A) (hz : z ∈ outside A.val w) :
    ({x,z} : Block) ∈ L := by
  have hzA : z ∉ A.val := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
  exact pair_from_high F (fun he => hzA (he ▸ hxA)) hx hzA


open E19SmallPalette in
set_option maxHeartbeats 2000000 in
private theorem tableSeed {L M : Finset Block} (F : Frame L M)
    {n : Nat} (I : HighIndex L M n) (c : ↑(large L) → Fin 5) (hc : proper L c)
    (edges : List (Fin n × Fin n)) (k : Nat)
    (hgood : Good (fun x => c (I.own x)) edges k)
    (horder : ∀ t : Fin edges.length, (edges.get t).1 < (edges.get t).2)
    (hnodup : edges.Nodup)
    (hcross : ∀ t : Fin edges.length, I.own (edges.get t).1 ≠ I.own (edges.get t).2)
    (hfull : ∀ i j, i < j → I.own i ≠ I.own j → (i,j) ∈ edges) :
    Nonempty (SmallSeed L M) := by
  classical
  let T := triplesTable L c
  let entry (t : Fin edges.length) : Entry :=
    pairEntry (I.point (edges.get t).1) (I.point (edges.get t).2) (digit k t.val)
  let D : Assignment := univ.image entry
  obtain ⟨hT, hcover⟩ := triplesTable_valid hc
  have hT3 (p : Entry) (hp : p ∈ T) : 3 ≤ p.1.card := by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp A.property).2
  have hentry₂ (t : Fin edges.length) : (entry t).1.card = 2 :=
    card_pair (fun he => (ne_of_lt (horder t)) (I.inj he))
  have hD₂ (p : Entry) (hp : p ∈ D) : p.1.card = 2 := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    exact hentry₂ t
  have hmem (t : Fin edges.length) (i : Fin n) :
      I.point i ∈ (entry t).1 ↔ t ∈ incident edges i := by
    change I.point i ∈ ({I.point (edges.get t).1,I.point (edges.get t).2} : Block) ↔
      t ∈ (univ : Finset (Fin edges.length)).filter (fun j => endpoints i (edges.get j))
    rw [Finset.mem_filter]
    simp only [mem_insert, mem_singleton, Finset.mem_univ, true_and, endpoints]
    constructor
    · exact fun h => h.imp (fun e => I.inj e) (fun e => I.inj e)
    · exact fun h => h.imp (congrArg I.point) (congrArg I.point)
  have hinj (i : Fin n) :
      Set.InjOn (fun t : Fin edges.length => digit k t.val) (incident edges i) ∧
        c (I.own i) ∉ (incident edges i).image (fun t => digit k t.val) := by
    have h := hgood.2.1 i
    unfold mask at h
    have hc := card_image_le (s := incident edges i) (f := fun t => digit k t.val)
    by_cases hi : c (I.own i) ∈ (incident edges i).image (fun t => digit k t.val)
    · rw [insert_eq_of_mem hi] at h
      omega
    · rw [card_insert_of_notMem hi] at h
      exact ⟨injOn_of_card_image_eq (by omega), hi⟩
  have hf {i : Fin n} {t : Fin edges.length} (ht : t ∈ incident edges i) :
      digit k t.val ≠ c (I.own i) :=
    fun he => (hinj i).2 (mem_image.mpr ⟨t, ht, he⟩)
  have hdistinct {s t : Fin edges.length} (hne : s ≠ t) : (entry s).1 ≠ (entry t).1 := by
    have horders := horder s
    have hordert := horder t
    intro he
    have h₁ : I.point (edges.get s).1 ∈ (entry t).1 :=
      he ▸ (mem_insert_self _ _)
    have h₂ : I.point (edges.get s).2 ∈ (entry t).1 :=
      he ▸ (mem_insert_of_mem (mem_singleton_self _))
    simp only [entry, pairEntry, mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (ne_of_lt horders) (I.inj (h₁.trans h₂.symm))
    · exact hne ((List.nodup_iff_injective_get.mp hnodup) (Prod.ext (I.inj h₁) (I.inj h₂)))
    · exact lt_asymm horders ((I.inj h₁).symm ▸ (I.inj h₂).symm ▸ hordert)
    · exact (ne_of_lt horders) (I.inj (h₁.trans h₂.symm))
  have hD : valid L D := by
    constructor
    · intro p hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hp
      exact I.pair F (hcross t)
    · intro p hp q hq hpq
      obtain ⟨s, _, rfl⟩ := mem_image.mp hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hq
      have hst : s ≠ t := fun he => hpq (congrArg entry he)
      refine ⟨hdistinct hst, fun he => ?_⟩
      rw [disjoint_left]
      intro x hxp hxq
      have hx : x ∈ high M := by
        change x ∈ ({I.point (edges.get s).1,I.point (edges.get s).2} : Block) at hxp
        simp only [mem_insert, mem_singleton] at hxp
        exact hxp.elim (fun eq => eq.symm ▸ I.mem _) (fun eq => eq.symm ▸ I.mem _)
      obtain ⟨i,rfl⟩ := I.onto x hx
      exact hst ((hinj i).1 ((hmem s i).mp hxp) ((hmem t i).mp hxq) he)
  have hv : valid L (T ∪ D) := by
    apply combine hT hD hT3 hD₂
    intro p hp x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    have hm : x ∈ high M := by
      simp only [entry, pairEntry, mem_insert, mem_singleton] at hx
      exact hx.elim (fun eq => eq.symm ▸ I.mem _) (fun eq => eq.symm ▸ I.mem _)
    obtain ⟨i,rfl⟩ := I.onto x hm
    rw [I.base_used c i, mem_singleton]
    exact hf ((hmem t i).mp hx)
  have hmask (i : Fin n) :
      used (T ∪ D) (I.point i) = mask (fun x => c (I.own x)) edges k i := by
    rw [used_union]
    change used (triplesTable L c) (I.point i) ∪ _ = _
    rw [I.base_used]
    ext a
    simp only [mask, mem_insert, mem_image, mem_union, mem_singleton, used]
    apply or_congr_right
    constructor
    · rintro ⟨p, hp, hpa⟩
      obtain ⟨hpD, hpx⟩ := mem_filter.mp hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hpD
      exact ⟨t,(hmem _ _).mp hpx,hpa⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨entry t, mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ _), (hmem _ _).mpr ht⟩, rfl⟩
  refine ⟨⟨T ∪ D, hv, hcover.trans (image_subset_image subset_union_left), ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := I.onto x hx
    have hl := hgood.1 i
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (incident edges i).card by omega)
    have hh : ((incident edges i).erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem hs]
      omega
    obtain ⟨t, ht⟩ := hh
    obtain ⟨hts, ht⟩ := mem_erase.mp ht
    refine ⟨entry s, mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
      entry t, mem_union_right _ (mem_image_of_mem _ (mem_univ _)), ?_,
      hentry₂ s, hentry₂ t, (hmem _ _).mpr hs, (hmem _ _).mpr ht⟩
    exact fun he => hdistinct hts.symm (congrArg Prod.fst he)
  · intro e he he₂ heV
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he₂
    obtain ⟨i,rfl⟩ := I.onto x (heV (mem_insert_self _ _))
    obtain ⟨j,rfl⟩ := I.onto y (heV (mem_insert_of_mem (mem_singleton_self _)))
    have hne : I.own i ≠ I.own j := fun eq =>
      pair_not_in_triple F hxy (I.owns i) (eq.symm ▸ I.owns j) he
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne (fun h => hxy (congrArg I.point h))
    rcases hlt with hlt | hlt
    · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (hfull i j hlt hne)
      exact mem_image.mpr ⟨entry t, mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
        by
          change ({I.point (edges.get t).1,I.point (edges.get t).2} : Block) = _
          rw [ht]⟩
    · obtain ⟨t, ht⟩ := List.mem_iff_get.mp (hfull j i hlt hne.symm)
      exact mem_image.mpr ⟨entry t, mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
        by
          change ({I.point (edges.get t).1,I.point (edges.get t).2} : Block) = _
          rw [ht, Finset.pair_comm]⟩
  · intro w x y _ _ _ hx hy hx7 hy7 heq
    obtain ⟨i,rfl⟩ := I.onto x hx
    obtain ⟨j,rfl⟩ := I.onto y hy
    have ht (t : Fin n)
        (ht7 : ((residual L (T ∪ D)).filter fun e => I.point t ∈ e).card = 7) :
        (incident edges t).card = 2 := by
      have h := tight_colors hv (Subset.rfl : L ⊆ L) F.lower F.linear F.covers
        F.upper F.support (I.point t) ht7
      rw [hmask, hgood.2.1] at h
      have hmin := hgood.1 t
      split_ifs at h <;> omega
    by_contra hn
    have hne : i ≠ j := fun e => hn (congrArg I.point e)
    rw [hmask, hmask] at heq
    exact hgood.2.2 i j hne (ht i hx7) (ht j hy7) heq

private lemma pair_unused {L : Finset Block} {C : Assignment} {x y : Point}
    (hC : PureTriples L C) (hxy : x ≠ y) : ({x,y} : Block) ∉ C.image Prod.fst := by
  intro he
  obtain ⟨p, hp, hpv⟩ := mem_image.mp he
  have h := hC.triple p hp
  rw [hpv, card_pair hxy] at h
  omega

private lemma pair_ne_by_left {x y z w : Point} (h₁ : x ≠ z) (h₂ : x ≠ w) :
    ({x,y} : Block) ≠ {z,w} := by
  intro h
  have hm : x ∈ ({z,w} : Block) := h ▸ mem_insert_self _ _
  simpa [h₁,h₂] using hm

private lemma pair_ne_by_right {x y z w : Point} (h₁ : y ≠ z) (h₂ : y ≠ w) :
    ({x,y} : Block) ≠ {z,w} := by
  rw [pair_comm x y]
  exact pair_ne_by_left h₁ h₂


set_option maxHeartbeats 1000000 in
private theorem two_pack {L M : Finset Block} {C : Assignment} (hC : PureTriples L C)
    {x w y z : Point} {a b i j k : Fin 5}
    (hV : high M = {x,w})
    (hxw : x ≠ w) (hxy : x ≠ y) (hxz : x ≠ z) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxU : used C x = {a}) (hwU : used C w = {b})
    (hxwL : ({x,w} : Block) ∈ L)
    (hxyL : ({x,y} : Block) ∈ L) (hwzL : ({w,z} : Block) ∈ L)
    (hka : k ≠ a) (hkb : k ≠ b)
    (hia : i ≠ a) (hik : i ≠ k) (hjb : j ≠ b) (hjk : j ≠ k)
    (hi : i ∉ used C y) (hj : j ∉ used C z) (hij : i ≠ j ∨ y ≠ z)
    (hmask : ({i,k,a} : Finset (Fin 5)) ≠ {j,k,b} ∨
      ∀ t, ({t,x} : Block) ∈ L → ({t,w} : Block) ∈ L → 7 ≤ degree L t → False) :
    Nonempty (SmallSeed L M) := by
  classical
  let e0 := pairEntry x w k
  let e1 := pairEntry x y i
  let e2 := pairEntry w z j
  let C1 := insert e0 C
  let C2 := insert e1 C1
  let C3 := insert e2 C2
  have h0 := hC.valid
  have h1 : valid L C1 := by
    apply insert_pair_valid h0 (hxwL)
    · exact pair_unused hC hxw
    · simp only [used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have h2 : valid L C2 := by
    apply insert_pair_valid h1 (hxyL)
    · simp only [C1, e0, image_insert, pairEntry, mem_insert, not_or]
      refine ⟨pair_ne_by_right hxy.symm hwy.symm, ?_⟩
      exact pair_unused hC hxy
    · simp only [C1, e0, used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [C1, e0, used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have h3 : valid L C3 := by
    apply insert_pair_valid h2 (hwzL)
    · simp only [C1, C2, e0, e1, image_insert, pairEntry, mem_insert, not_or]
      refine ⟨pair_ne_by_left hxw.symm hwy, ?_⟩
      refine ⟨pair_ne_by_right hxz.symm hwz.symm, ?_⟩
      exact pair_unused hC hwz
    · simp only [C1, C2, e0, e1, used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [C1, C2, e0, e1, used_insert_pair, hxU, hwU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have hCov : large L ⊆ C3.image Prod.fst := by
    apply hC.covers.trans
    apply image_subset_image
    exact (subset_insert e0 C).trans ((subset_insert e1 C1).trans ((subset_insert e2 C2)))
  refine ⟨⟨C3, h3, hCov, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [hV] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨e0, (by simp [C1, C2, C3]), e1, (by simp [C1, C2, C3]),
        fun he => (pair_ne_by_right hxw.symm hwy) (congrArg Prod.fst he),
        card_pair hxw, card_pair hxy, by simp [e0, e1, e2, pairEntry], by simp [e0, e1, e2, pairEntry]⟩
    · exact ⟨e0, (by simp [C1, C2, C3]), e2, (by simp [C1, C2, C3]),
        fun he => (pair_ne_by_left hxw hxz) (congrArg Prod.fst he),
        card_pair hxw, card_pair hwz, by simp [e0, e1, e2, pairEntry], by simp [e0, e1, e2, pairEntry]⟩
  · intro e he he₂ heV
    obtain ⟨r,s,hrs,rfl⟩ := card_eq_two.mp he₂
    have hr := heV (mem_insert_self r ({s} : Block))
    have hs := heV (mem_insert_of_mem (mem_singleton_self s))
    rw [hV] at hr hs
    simp only [mem_insert, mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact (hrs rfl).elim
    · exact mem_image.mpr ⟨e0, (by simp [C1, C2, C3]), by simp [e0, e1, e2, pairEntry, pair_comm]⟩
    · exact mem_image.mpr ⟨e0, (by simp [C1, C2, C3]), by simp [e0, e1, e2, pairEntry, pair_comm]⟩
    · exact (hrs rfl).elim
  · intro t r s htr hts ht hr hs _ _ he
    rw [hV] at hr hs
    simp only [mem_insert, mem_singleton] at hr hs
    have hmaskx : used C3 x = {i,k,a} := by
      simp [C1, C2, C3, e0, e1, e2, used_insert_pair, hxU, hwU, hxw, hxw.symm, hxy, hxy.symm, hxz, hxz.symm, hwy, hwy.symm, hwz, hwz.symm]
    have hmaskw : used C3 w = {j,k,b} := by
      simp [C1, C2, C3, e0, e1, e2, used_insert_pair, hxU, hwU, hxw, hxw.symm, hxy, hxy.symm, hxz, hxz.symm, hwy, hwy.symm, hwz, hwz.symm]
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · rfl
    · rw [hmaskx, hmaskw] at he
      exact (hmask.elim (fun h => h he) (fun h => h t htr hts ht)).elim
    · rw [hmaskw, hmaskx] at he
      exact (hmask.elim (fun h => h he.symm) (fun h => h t hts htr ht)).elim
    · rfl


set_option maxHeartbeats 1000000 in
private theorem three_pack {L M : Finset Block} {C : Assignment} (hC : PureTriples L C)
    {x u w y z : Point} {a b i j k m : Fin 5}
    (hV : high M = {x,u,w})
    (hxw : x ≠ w) (hxy : x ≠ y) (hxz : x ≠ z) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxu : x ≠ u) (huw : u ≠ w) (huy : u ≠ y) (huz : u ≠ z)
    (hxU : used C x = {a}) (huU : used C u = {a}) (hwU : used C w = {b})
    (hxwL : ({x,w} : Block) ∈ L) (huwL : ({u,w} : Block) ∈ L)
    (hxyL : ({x,y} : Block) ∈ L) (huzL : ({u,z} : Block) ∈ L)
    (hxuL : ({x,u} : Block) ∉ L)
    (hka : k ≠ a) (hkb : k ≠ b) (hma : m ≠ a) (hmb : m ≠ b) (hmk : m ≠ k)
    (hia : i ≠ a) (hik : i ≠ k) (hjb : j ≠ a) (hjk : j ≠ m)
    (hi : i ∉ used C y) (hj : j ∉ used C z) (hij : i ≠ j ∨ y ≠ z)
    (hmask₁ : ({i,k,a} : Finset (Fin 5)) ≠ {j,m,a})
    (hmask₂ : ({i,k,a} : Finset (Fin 5)) ≠ {m,k,b})
    (hmask₃ : ({j,m,a} : Finset (Fin 5)) ≠ {m,k,b}) :
    Nonempty (SmallSeed L M) := by
  classical
  let e0 := pairEntry x w k
  let e1 := pairEntry u w m
  let e2 := pairEntry x y i
  let e3 := pairEntry u z j
  let C1 := insert e0 C
  let C2 := insert e1 C1
  let C3 := insert e2 C2
  let C4 := insert e3 C3
  have h0 := hC.valid
  have h1 : valid L C1 := by
    apply insert_pair_valid h0 (hxwL)
    · exact pair_unused hC hxw
    · simp only [used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have h2 : valid L C2 := by
    apply insert_pair_valid h1 (huwL)
    · simp only [C1, e0, image_insert, pairEntry, mem_insert, not_or]
      refine ⟨pair_ne_by_left hxu.symm huw, ?_⟩
      exact pair_unused hC huw
    · simp only [C1, e0, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [C1, e0, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have h3 : valid L C3 := by
    apply insert_pair_valid h2 (hxyL)
    · simp only [C1, C2, e0, e1, image_insert, pairEntry, mem_insert, not_or]
      refine ⟨pair_ne_by_left hxu hxw, ?_⟩
      refine ⟨pair_ne_by_right hxy.symm hwy.symm, ?_⟩
      exact pair_unused hC hxy
    · simp only [C1, C2, e0, e1, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [C1, C2, e0, e1, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have h4 : valid L C4 := by
    apply insert_pair_valid h3 (huzL)
    · simp only [C1, C2, C3, e0, e1, e2, image_insert, pairEntry, mem_insert, not_or]
      refine ⟨pair_ne_by_left hxu.symm huy, ?_⟩
      refine ⟨pair_ne_by_right huz.symm hwz.symm, ?_⟩
      refine ⟨pair_ne_by_left hxu.symm huw, ?_⟩
      exact pair_unused hC huz
    · simp only [C1, C2, C3, e0, e1, e2, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
    · simp only [C1, C2, C3, e0, e1, e2, used_insert_pair, hxU, hwU, huU]
      simp_all only [true_or, or_true, false_or, or_false, if_true, if_false, if_pos, if_neg, mem_insert, mem_singleton, not_or, ne_eq] <;> aesop
  have hCov : large L ⊆ C4.image Prod.fst := by
    apply hC.covers.trans
    apply image_subset_image
    exact (subset_insert e0 C).trans ((subset_insert e1 C1).trans ((subset_insert e2 C2).trans ((subset_insert e3 C3))))
  refine ⟨⟨C4, h4, hCov, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [hV] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨e0, (by simp [C1, C2, C3, C4]), e2, (by simp [C1, C2, C3, C4]),
        fun he => (pair_ne_by_right hxw.symm hwy) (congrArg Prod.fst he),
        card_pair hxw, card_pair hxy, by simp [e0, e1, e2, e3, pairEntry], by simp [e0, e1, e2, e3, pairEntry]⟩
    · exact ⟨e1, (by simp [C1, C2, C3, C4]), e3, (by simp [C1, C2, C3, C4]),
        fun he => (pair_ne_by_right huw.symm hwz) (congrArg Prod.fst he),
        card_pair huw, card_pair huz, by simp [e0, e1, e2, e3, pairEntry], by simp [e0, e1, e2, e3, pairEntry]⟩
    · exact ⟨e0, (by simp [C1, C2, C3, C4]), e1, (by simp [C1, C2, C3, C4]),
        fun he => (pair_ne_by_left hxu hxw) (congrArg Prod.fst he),
        card_pair hxw, card_pair huw, by simp [e0, e1, e2, e3, pairEntry], by simp [e0, e1, e2, e3, pairEntry]⟩
  · intro e he he₂ heV
    obtain ⟨r,s,hrs,rfl⟩ := card_eq_two.mp he₂
    have hr := heV (mem_insert_self r ({s} : Block))
    have hs := heV (mem_insert_of_mem (mem_singleton_self s))
    rw [hV] at hr hs
    simp only [mem_insert, mem_singleton] at hr hs
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
    · exact (hrs rfl).elim
    · exact (hxuL he).elim
    · exact mem_image.mpr ⟨e0, (by simp [C1, C2, C3, C4]), by simp [e0, e1, e2, e3, pairEntry, pair_comm]⟩
    · exact (hxuL (by rwa [pair_comm])).elim
    · exact (hrs rfl).elim
    · exact mem_image.mpr ⟨e1, (by simp [C1, C2, C3, C4]), by simp [e0, e1, e2, e3, pairEntry, pair_comm]⟩
    · exact mem_image.mpr ⟨e0, (by simp [C1, C2, C3, C4]), by simp [e0, e1, e2, e3, pairEntry, pair_comm]⟩
    · exact mem_image.mpr ⟨e1, (by simp [C1, C2, C3, C4]), by simp [e0, e1, e2, e3, pairEntry, pair_comm]⟩
    · exact (hrs rfl).elim
  · intro t r s htr hts ht hr hs _ _ he
    rw [hV] at hr hs
    simp only [mem_insert, mem_singleton] at hr hs
    have hmaskx : used C4 x = {i,k,a} := by
      simp [C1, C2, C3, C4, e0, e1, e2, e3, used_insert_pair, hxU, hwU, hxw, hxw.symm, hxy, hxy.symm, hxz, hxz.symm, hwy, hwy.symm, hwz, hwz.symm, huU, hxu, hxu.symm, huw, huw.symm, huy, huy.symm, huz, huz.symm]
    have hmasku : used C4 u = {j,m,a} := by
      simp [C1, C2, C3, C4, e0, e1, e2, e3, used_insert_pair, hxU, hwU, hxw, hxw.symm, hxy, hxy.symm, hxz, hxz.symm, hwy, hwy.symm, hwz, hwz.symm, huU, hxu, hxu.symm, huw, huw.symm, huy, huy.symm, huz, huz.symm]
    have hmaskw : used C4 w = {m,k,b} := by
      simp [C1, C2, C3, C4, e0, e1, e2, e3, used_insert_pair, hxU, hwU, hxw, hxw.symm, hxy, hxy.symm, hxz, hxz.symm, hwy, hwy.symm, hwz, hwz.symm, huU, hxu, hxu.symm, huw, huw.symm, huy, huy.symm, huz, huz.symm]
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
    · rfl
    · rw [hmaskx, hmasku] at he
      exact (hmask₁ he).elim
    · rw [hmaskx, hmaskw] at he
      exact (hmask₂ he).elim
    · rw [hmasku, hmaskx] at he
      exact (hmask₁ he.symm).elim
    · rfl
    · rw [hmasku, hmaskw] at he
      exact (hmask₃ he).elim
    · rw [hmaskw, hmaskx] at he
      exact (hmask₂ he.symm).elim
    · rw [hmaskw, hmasku] at he
      exact (hmask₃ he.symm).elim
    · rfl
private lemma fresh4 (a b c d : Fin 5) :
    ∃ i : Fin 5, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  let S : Finset (Fin 5) := {a,b,c,d}
  have hs : S.card ≤ 4 := by
    have h₁ := card_insert_le a ({b,c,d} : Finset (Fin 5))
    have h₂ := card_insert_le b ({c,d} : Finset (Fin 5))
    have h₃ := card_insert_le c ({d} : Finset (Fin 5))
    simp only [card_singleton] at h₃
    change ({a,b,c,d} : Finset (Fin 5)).card ≤ 4
    omega
  have hlt : S.card < (univ : Finset (Fin 5)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨i,by simpa only [S,mem_insert,mem_singleton,not_or] using hi⟩

private lemma pick_star (a b i j : Fin 5) (hia : i ≠ a) (hja : j ≠ a) :
    ∃ k m : Fin 5, k ≠ a ∧ k ≠ b ∧ m ≠ a ∧ m ≠ b ∧ m ≠ k ∧ i ≠ k ∧ j ≠ m ∧
      ({i,k,a} : Finset (Fin 5)) ≠ {j,m,a} ∧
      ({i,k,a} : Finset (Fin 5)) ≠ {m,k,b} ∧
      ({j,m,a} : Finset (Fin 5)) ≠ {m,k,b} := by
  obtain ⟨k,hka,hkb,hki,hkj⟩ := fresh4 a b i j
  by_cases hab : a = b
  · obtain ⟨m,hma,hmk,hmi,hmj⟩ := fresh4 a k i j
    refine ⟨k,m,hka,hkb,hma,hab ▸ hma,hmk,hki.symm,hmj.symm,?_,?_,?_⟩
    · intro he
      have hk : k ∈ ({j,m,a} : Finset (Fin 5)) := he ▸ mem_insert_of_mem (mem_insert_self _ _)
      simpa [hkj,hmk.symm,hka] using hk
    · intro he
      have hi : i ∈ ({m,k,b} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
      simpa [hmi.symm,hki.symm,← hab,hia] using hi
    · intro he
      have hj : j ∈ ({m,k,b} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
      simpa [hmj.symm,hkj.symm,← hab,hja] using hj
  · obtain ⟨m,hma,hmb,hmk,hmj⟩ := fresh4 a b k j
    refine ⟨k,m,hka,hkb,hma,hmb,hmk,hki.symm,hmj.symm,?_,?_,?_⟩
    · intro he
      have hk : k ∈ ({j,m,a} : Finset (Fin 5)) := he ▸ mem_insert_of_mem (mem_insert_self _ _)
      simpa [hkj,hmk.symm,hka] using hk
    · intro he
      have ha : a ∈ ({m,k,b} : Finset (Fin 5)) :=
        he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simpa [hma.symm,hka.symm,hab] using ha
    · intro he
      have ha : a ∈ ({m,k,b} : Finset (Fin 5)) :=
        he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simpa [hma.symm,hka.symm,hab] using ha
private lemma set_avoid {u w z : Point} {A : Block} (hu : u ∈ A)
    (hz : z ∈ outside A w) : u ≠ z ∧ w ≠ z := by
  have h := (mem_sdiff.mp hz).2
  exact ⟨fun he => h (mem_insert_of_mem (he ▸ hu)),
    fun he => h (he ▸ mem_insert_self _ _)⟩

private lemma two_from_card {α : Type*} [DecidableEq α] {S : Finset α}
    (h : 2 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    omega
  obtain ⟨y,hy⟩ := he
  exact ⟨x,hx,y,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩

set_option maxHeartbeats 1500000 in
private theorem star_seed {L M : Finset Block} (F : Frame L M)
    (c : ↑(large L) → Fin 5) (hc : proper L c)
    {x u w : Point} (hV : high M = {x,u,w}) (hxu : x ≠ u)
    (hxw : x ≠ w) (huw : u ≠ w)
    {A B : ↑(large L)} (hxA : x ∈ A.val) (huA : u ∈ A.val) (hwB : w ∈ B.val)
    (hAx : ∀ T : ↑(large L), x ∈ T.val → T = A)
    (hAu : ∀ T : ↑(large L), u ∈ T.val → T = A)
    (hBw : ∀ T : ↑(large L), w ∈ T.val → T = B)
    (hAB : A ≠ B) :
    Nonempty (SmallSeed L M) := by
  classical
  let C := triplesTable L c
  have hC := pure_start F.upper hc
  let a := c A
  let b := c B
  have hx : used C x = {a} := used_start rfl hxA hAx
  have hu : used C u = {a} := used_start rfl huA hAu
  have hw : used C w = {b} := used_start rfl hwB hBw
  have hA3 : A.val.card = 3 := le_antisymm (F.upper _ (mem_filter.mp A.property).1)
    (mem_filter.mp A.property).2
  have hwA : w ∉ A.val := fun he => hAB (hBw A he)
  let Y := outside A.val w
  have hY : Y.card = 8 := outside_card hA3 hwA
  have ha : (A.val,a) ∈ C := mem_image_of_mem _ (mem_attach _ A)
  have hb : (B.val,b) ∈ C := mem_image_of_mem _ (mem_attach _ B)
  have hB3 : B.val.card = 3 := hC.triple _ hb
  obtain ⟨D,hD,hxd,hud,hwd,hslots⟩ :
      ∃ D : Assignment, PureTriples L D ∧ used D x = {a} ∧ used D u = {a} ∧
        used D w = {b} ∧ 2 ≤ (slots D Y a).card := by
    by_cases hg : 2 ≤ (slots C Y a).card
    · exact ⟨C,hC,hx,hu,hw,hg⟩
    by_cases he : a = b
    · have hxx := shared_slots_same hC F.upper F.linear hxu hxA huA hx hu
        (he.symm ▸ hw) hwA hwB ha (he.symm ▸ hb) rfl hY
      exact (hg hxx).elim
    have hbad : (slots C Y a).card ≤ 1 := by omega
    obtain ⟨D,hD,hused,_,hs⟩ := slot_repair hC F.upper F.linear hxA hwA ha hA3 hx hw he
      (C := C) (Y := Y) rfl hY hbad
    have hxY : x ∉ Y := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hxA)
    have huY : u ∉ Y := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem huA)
    have hwY : w ∉ Y := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    exact ⟨D,hD,(hused _ hxY).trans hx,(hused _ huY).trans hu,(hused _ hwY).trans hw,hs⟩
  obtain ⟨⟨i,y⟩,hs,⟨j,z⟩,ht,hne⟩ := two_from_card hslots
  obtain ⟨hia,hy,hi⟩ := mem_slots.mp hs
  obtain ⟨hja,hz,hj⟩ := mem_slots.mp ht
  have hij : i ≠ j ∨ y ≠ z := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  obtain ⟨k,m,hka,hkb,hma,hmb,hmk,hik,hjm,hm₁,hm₂,hm₃⟩ := pick_star a b i j hia hja
  have hxwL := pair_from_high F hxw hAx hwA
  have huwL := pair_from_high F huw hAu hwA
  have hxyL := outside_pair F hxA hAx hy
  have huzL := outside_pair F huA hAu hz
  have hxuL : ({x,u} : Block) ∉ L := pair_not_in_triple F hxu hxA huA
  exact three_pack hD hV hxw (set_avoid hxA hy).1 (set_avoid hxA hz).1
    (set_avoid hxA hy).2 (set_avoid hxA hz).2 hxu huw (set_avoid huA hy).1 (set_avoid huA hz).1
    hxd hud hwd hxwL huwL hxyL huzL hxuL hka hkb hma hmb hmk hia hik hja hjm
    (fun hh => hi ((pure_used_iff hD i y).mp hh)) (fun hh => hj ((pure_used_iff hD j z).mp hh))
    hij hm₁ hm₂ hm₃
private lemma used_triple_bound {L : Finset Block} {C : Assignment}
    (hC : PureTriples L C) (v : Point) :
    (used C v).card ≤ ((large L).filter fun e => v ∈ e).card := by
  apply card_image_le.trans
  have hi : Set.InjOn Prod.fst ((C.filter fun p => v ∈ p.1) : Set Entry) :=
    fun p hp q hq => same_block_color hC.valid (filter_subset _ _ hp) (filter_subset _ _ hq)
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hp,hvp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hC.valid.1 _ hp,(hC.triple _ hp).ge⟩,hvp⟩

private lemma outside_of_pair {L M : Finset Block} (F : Frame L M)
    {x w t : Point} {A : ↑(large L)} (hxA : x ∈ A.val)
    (htx : ({t,x} : Block) ∈ L) (htw : ({t,w} : Block) ∈ L) :
    t ∈ outside A.val w := by
  have ht : ∀ s, ({t,s} : Block) ∈ L → t ≠ s := by
    rintro _ h rfl
    have hh := F.lower _ h
    simp at hh
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro he
  rcases mem_insert.mp he with he | he
  · exact ht w htw he
  · exact pair_not_in_triple F (ht x htx) he hxA htx

private lemma no_tight_common {L M : Finset Block} (F : Frame L M)
    {C : Assignment} (hC : PureTriples L C)
    {x w : Point} {A : ↑(large L)} (hxA : x ∈ A.val)
    {a b : Fin 5} (hab : a ≠ b)
    (hno : ∀ i t, (i,t) ∈ slots C (outside A.val w) a → i = b) :
    ∀ t, ({t,x} : Block) ∈ L → ({t,w} : Block) ∈ L → 7 ≤ degree L t → False := by
  intro t htx htw ht
  have htY := outside_of_pair F hxA htx htw
  have hsub : univ \ ({a,b} : Finset (Fin 5)) ⊆ used C t := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    simp only [mem_insert, mem_singleton, not_or] at hn
    apply (pure_used_iff hC i t).mpr
    by_contra h
    exact hn.2 (hno i t (mem_slots.mpr ⟨hn.1,htY,h⟩))
  have he : (univ \ ({a,b} : Finset (Fin 5))).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair hab]
  have hu := (card_le_card hsub).trans (used_triple_bound hC t)
  rw [he] at hu
  have hr := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L F.lower F.linear F.covers F.upper t
  change degree L t + 2 * ((large L).filter fun e => t ∈ e).card = 11 at hr
  omega

private lemma two_choose {S T : Finset (Fin 5 × Point)} {p : Fin 5 × Point}
    (hp : p ∈ S) (hT : 2 ≤ T.card) :
    ∃ q ∈ T, p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
  obtain ⟨q,hq⟩ : (T.erase p).Nonempty := by
    rw [← card_pos]
    have hh := card_le_card (s := T) (t := insert p (T.erase p)) (by
      intro z hz
      by_cases he : z = p
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hz⟩))
    have hle := card_insert_le p (T.erase p)
    omega
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact ⟨q,hq,by by_contra! he; exact hne (Prod.ext he.1.symm he.2.symm)⟩

private lemma repair_center {L M : Finset Block} (F : Frame L M)
    {C : Assignment} (hC : PureTriples L C)
    {x w : Point} {A : ↑(large L)} (hxA : x ∈ A.val) (hwA : w ∉ A.val)
    {a b : Fin 5} (hx : used C x = {a}) (hw : used C w = {b}) (hab : a ≠ b) :
    ∃ D : Assignment, PureTriples L D ∧ used D x = {a} ∧ used D w = {b} ∧
      2 ≤ (slots D (outside A.val w) a).card ∧
      (∀ Z : Block, Z.card = 8 → ∀ j, 2 ≤ (slots C Z j).card → 2 ≤ (slots D Z j).card) := by
  by_cases hh : 2 ≤ (slots C (outside A.val w) a).card
  · exact ⟨C,hC,hx,hw,hh,fun _ _ _ hs => hs⟩
  obtain ⟨p,hp,hpA⟩ := mem_image.mp (hC.covers A.property)
  have hpa : p.2 = a := by
    have hxp : x ∈ p.1 := hpA.symm ▸ hxA
    have hm : p.2 ∈ used C x := mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hxp⟩,rfl⟩
    exact mem_singleton.mp (hx ▸ hm)
  have ha : (A.val,a) ∈ C := by
    have hp' : p = (A.val,a) := Prod.ext hpA hpa
    exact hp' ▸ hp
  have hA3 : A.val.card = 3 := hC.triple _ ha
  obtain ⟨D,hD,heq,hkeep,hslots⟩ := slot_repair hC F.upper F.linear hxA hwA ha hA3 hx hw hab
    (Y := outside A.val w) rfl (outside_card hA3 hwA) (by omega)
  have hxY : x ∉ outside A.val w := fun he => (mem_sdiff.mp he).2 (mem_insert_of_mem hxA)
  have hwY : w ∉ outside A.val w := fun he => (mem_sdiff.mp he).2 (mem_insert_self _ _)
  exact ⟨D,hD,(heq _ hxY).trans hx,(heq _ hwY).trans hw,hslots,hkeep⟩

set_option maxHeartbeats 1500000 in
private theorem two_seed {L M : Finset Block} (F : Frame L M)
    (c : ↑(large L) → Fin 5) (hc : proper L c)
    {x w : Point} (hV : high M = {x,w}) (hxw : x ≠ w)
    {A B : ↑(large L)} (hxA : x ∈ A.val) (hwB : w ∈ B.val)
    (hAx : ∀ T : ↑(large L), x ∈ T.val → T = A)
    (hBw : ∀ T : ↑(large L), w ∈ T.val → T = B)
    (hAB : A ≠ B) :
    Nonempty (SmallSeed L M) := by
  classical
  let C := triplesTable L c
  have hC := pure_start F.upper hc
  let a := c A
  let b := c B
  have hx : used C x = {a} := used_start rfl hxA hAx
  have hw : used C w = {b} := used_start rfl hwB hBw
  have hwA : w ∉ A.val := fun h => hAB (hBw A h)
  have hxB : x ∉ B.val := fun h => hAB ((hAx B h).symm)
  let X := outside A.val w
  let W := outside B.val x
  have ha : (A.val,a) ∈ C := mem_image_of_mem _ (mem_attach _ A)
  have hb : (B.val,b) ∈ C := mem_image_of_mem _ (mem_attach _ B)
  have hA3 : A.val.card = 3 := hC.triple _ ha
  have hB3 : B.val.card = 3 := hC.triple _ hb
  have hX : X.card = 8 := outside_card hA3 hwA
  have hW : W.card = 8 := outside_card hB3 hxB
  have pack {D} (hD : PureTriples L D) (hxD : used D x = {a}) (hwD : used D w = {b})
      {i j y z} (hi : (i,y) ∈ slots D X a) (hj : (j,z) ∈ slots D W b)
      (hne : i ≠ j ∨ y ≠ z)
      (hm : ∀ k : Fin 5, k ≠ a → k ≠ b → k ≠ i → k ≠ j →
        ({i,k,a} : Finset (Fin 5)) ≠ {j,k,b} ∨
        ∀ t, ({t,x} : Block) ∈ L → ({t,w} : Block) ∈ L → 7 ≤ degree L t → False) :
      Nonempty (SmallSeed L M) := by
    obtain ⟨k,hka,hkb,hki,hkj⟩ := fresh4 a b i j
    obtain ⟨hia,hy,hiy⟩ := mem_slots.mp hi
    obtain ⟨hjb,hz,hjz⟩ := mem_slots.mp hj
    exact two_pack hD hV hxw (set_avoid hxA hy).1 (set_avoid hwB hz).2
      (set_avoid hxA hy).2 (set_avoid hwB hz).1 hxD hwD
      (pair_from_high F hxw hAx hwA) (outside_pair F hxA hAx hy)
      (outside_pair F hwB hBw hz) hka hkb hia hki.symm hjb hkj.symm
      (fun h => hiy ((pure_used_iff hD _ _).mp h)) (fun h => hjz ((pure_used_iff hD _ _).mp h))
      hne (hm k hka hkb hki hkj)
  by_cases he : a = b
  · have hb' : (B.val,a) ∈ C := he.symm ▸ hb
    have hXne := no_zero_same hC F.upper F.linear hx hwB ha hb'
      (fun e => hAB (Subtype.ext e)) (Y := X) rfl hX
    have hWne := no_zero_same hC F.upper F.linear (he.symm ▸ hw) hxA hb' ha
      (fun e => hAB (Subtype.ext e.symm)) (Y := W) rfl hW
    have hdis : Disjoint A.val B.val := (hC.valid.2 _ ha _ hb'
      (fun h => hAB (Subtype.ext (congrArg Prod.fst h)))).2 rfl
    obtain ⟨⟨i,y⟩, hi⟩ := hXne
    obtain ⟨⟨j,z⟩, hj⟩ := hWne
    have choose_ne : ∃ i y j z, (i,y) ∈ slots C X a ∧ (j,z) ∈ slots C W b ∧ i ≠ j := by
      by_contra! hn
      have hj' : (j,z) ∈ slots C W b := he ▸ hj
      have hij := hn i y j z hi hj'
      obtain ⟨k,hka,_,hki,_⟩ := fresh4 a a i i
      have hXcov : X ⊆ supported C k := by
        intro v hv
        by_contra h
        exact hki ((hn k v j z (mem_slots.mpr ⟨hka,hv,h⟩) hj').trans hij.symm)
      have hWcov : W ⊆ supported C k := by
        intro v hv
        by_contra h
        exact hki (hn i y k v hi (mem_slots.mpr ⟨he ▸ hka,hv,h⟩)).symm
      have hcover : (univ \ ({x,w} : Block)) ⊆ supported C k := by
        intro v hv
        have hn' := (mem_sdiff.mp hv).2
        simp only [mem_insert, mem_singleton, not_or] at hn'
        by_cases hvA : v ∈ A.val
        · exact hWcov (mem_sdiff.mpr ⟨mem_univ _,fun hh =>
            (mem_insert.mp hh).elim hn'.1 (disjoint_left.mp hdis hvA)⟩)
        · exact hXcov (mem_sdiff.mpr ⟨mem_univ _,fun hh =>
            (mem_insert.mp hh).elim hn'.2 hvA⟩)
      have hle := card_le_card hcover
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair hxw] at hle
      have hxk := no_other_support hx hka
      have hu := card_le_card (s := supported C k) (t := univ.erase x)
        (fun v hv => mem_erase.mpr ⟨fun eq => hxk (eq ▸ hv),mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hu
      have hcs := supported_card (C := C) hC k
      omega
    obtain ⟨i,y,j,z,hi,hj,hij⟩ := choose_ne
    exact pack hC hx hw hi hj (Or.inl hij) (by
      intro k hka _ hki _
      left
      intro heq
      have him : i ∈ ({j,k,b} : Finset (Fin 5)) := heq ▸ mem_insert_self _ _
      have hia := (mem_slots.mp hi).1
      simpa [hij,hki.symm,← he,hia] using him)
  · obtain ⟨D,hD,hxD,hwD,hDx,hDkeep⟩ := repair_center F hC hxA hwA hx hw he
    obtain ⟨E,hE,hwE,hxE,hEw,hEkeep⟩ := repair_center F hD hwB hxB hwD hxD (Ne.symm he)
    have hEx := hEkeep X hX a hDx
    have hdiff₁ {i j k : Fin 5} (hib : i ≠ b) (hkb : k ≠ b) :
        ({i,k,a} : Finset (Fin 5)) ≠ {j,k,b} := by
      intro hm
      have hbmem : b ∈ ({i,k,a} : Finset (Fin 5)) := hm.symm ▸
        mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hbm : b = i ∨ b = k ∨ b = a := by simpa using hbmem
      rcases hbm with hh | hh | hh
      · exact hib hh.symm
      · exact hkb hh.symm
      · exact he hh.symm
    by_cases hcx : ∃ i y, (i,y) ∈ slots E X a ∧ i ≠ b
    · obtain ⟨i,y,hi,hib⟩ := hcx
      obtain ⟨⟨j,z⟩,hj,haz⟩ := two_choose hi hEw
      exact pack hE hxE hwE hi hj haz (fun k hka hkb _ _ =>
        Or.inl (hdiff₁ hib hkb))
    by_cases hcw : ∃ j z, (j,z) ∈ slots E W b ∧ j ≠ a
    · obtain ⟨j,z,hj,hja⟩ := hcw
      obtain ⟨⟨i,y⟩,hi,hza⟩ := two_choose hj hEx
      exact pack hE hxE hwE hi hj (hza.imp Ne.symm Ne.symm) (by
        intro k hka _ _ _
        left
        intro heq
        have hh : a ∈ ({j,k,b} : Finset (Fin 5)) := heq ▸
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        simpa [hja.symm,hka.symm,he] using hh)
    obtain ⟨⟨i,y⟩,hi⟩ := card_pos.mp (show 0 < (slots E X a).card by omega)
    obtain ⟨⟨j,z⟩,hj,haz⟩ := two_choose hi hEw
    have hn : ∀ k v, (k,v) ∈ slots E X a → k = b := by
      intro k v h
      by_contra hne
      exact hcx ⟨k,v,h,hne⟩
    exact pack hE hxE hwE hi hj haz (fun _ _ _ _ _ =>
      Or.inr (no_tight_common F hE hxA he hn))

private lemma enum3 {L M : Finset Block} (F : Frame L M)
    {x y z : Point} (hv : high M = {x,y,z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ I : HighIndex L M 3, I.point 0 = x ∧ I.point 1 = y ∧ I.point 2 = z := by
  let v : Fin 3 → Point := ![x,y,z]
  obtain ⟨I,hI⟩ := HighIndex.of_enum F v (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]) (by
    intro i
    fin_cases i <;> simp [v,hv]) (by
    intro u hu
    rw [hv] at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    )
  exact ⟨I, congrFun hI 0, congrFun hI 1, congrFun hI 2⟩


private lemma enum4 {L M : Finset Block} (F : Frame L M)
    {x y z w : Point} (hv : high M = {x,y,z,w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ I : HighIndex L M 4, I.point 0 = x ∧ I.point 1 = y ∧ I.point 2 = z ∧ I.point 3 = w := by
  let v : Fin 4 → Point := ![x,y,z,w]
  obtain ⟨I,hI⟩ := HighIndex.of_enum F v (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]) (by
    intro i
    fin_cases i <;> simp [v,hv]) (by
    intro u hu
    rw [hv] at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    )
  exact ⟨I, congrFun hI 0, congrFun hI 1, congrFun hI 2, congrFun hI 3⟩


open E19SmallPalette in
set_option maxHeartbeats 2000000 in
private theorem use_triangle {L M : Finset Block} (F : Frame L M)
    (I : HighIndex L M 3) (c : ↑(large L) → Fin 5) (hc : proper L c)
    (h01 : I.own 0 ≠ I.own 1) (h02 : I.own 0 ≠ I.own 2) (h12 : I.own 1 ≠ I.own 2) :
    Nonempty (SmallSeed L M) := by
  have h := triangle_good (c (I.own 0)) (c (I.own 1)) (c (I.own 2))
  have hfun : (fun i => c (I.own i)) = vals3 (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun] at h
  apply tableSeed F I c hc _ _ h
  · decide
  · decide
  · intro t
    fin_cases t <;> first | exact h02 | exact h03 | exact h01 | exact h12 | exact h13 | exact h23
  · intro i j hij hne
    fin_cases i <;> fin_cases j <;> first | contradiction | decide | omega


open E19SmallPalette in
set_option maxHeartbeats 2000000 in
private theorem use_complete {L M : Finset Block} (F : Frame L M)
    (I : HighIndex L M 4) (c : ↑(large L) → Fin 5) (hc : proper L c)
    (h01 : I.own 0 ≠ I.own 1) (h02 : I.own 0 ≠ I.own 2) (h03 : I.own 0 ≠ I.own 3) (h12 : I.own 1 ≠ I.own 2) (h13 : I.own 1 ≠ I.own 3) (h23 : I.own 2 ≠ I.own 3) :
    Nonempty (SmallSeed L M) := by
  have h := complete_good (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3))
  have hfun : (fun i => c (I.own i)) = vals4 (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3)) := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun] at h
  apply tableSeed F I c hc _ _ h
  · decide
  · decide
  · intro t
    fin_cases t <;> first | exact h02 | exact h03 | exact h01 | exact h12 | exact h13 | exact h23
  · intro i j hij hne
    fin_cases i <;> fin_cases j <;> first | contradiction | decide | omega


open E19SmallPalette in
set_option maxHeartbeats 2000000 in
private theorem use_square {L M : Finset Block} (F : Frame L M)
    (I : HighIndex L M 4) (c : ↑(large L) → Fin 5) (hc : proper L c)
    (h01 : I.own 0 = I.own 1) (h02 : I.own 0 ≠ I.own 2) (h03 : I.own 0 ≠ I.own 3) (h12 : I.own 1 ≠ I.own 2) (h13 : I.own 1 ≠ I.own 3) (h23 : I.own 2 = I.own 3) :
    Nonempty (SmallSeed L M) := by
  have h := square_good (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3))
  have hfun : (fun i => c (I.own i)) = vals4 (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3)) := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun] at h
  apply tableSeed F I c hc _ _ h
  · decide
  · decide
  · intro t
    fin_cases t <;> first | exact h02 | exact h03 | exact h01 | exact h12 | exact h13 | exact h23
  · intro i j hij hne
    fin_cases i <;> fin_cases j <;> first | contradiction | decide | omega


open E19SmallPalette in
set_option maxHeartbeats 2000000 in
private theorem use_diamond {L M : Finset Block} (F : Frame L M)
    (I : HighIndex L M 4) (c : ↑(large L) → Fin 5) (hc : proper L c)
    (h01 : I.own 0 = I.own 1) (h02 : I.own 0 ≠ I.own 2) (h03 : I.own 0 ≠ I.own 3) (h12 : I.own 1 ≠ I.own 2) (h13 : I.own 1 ≠ I.own 3) (h23 : I.own 2 ≠ I.own 3) :
    Nonempty (SmallSeed L M) := by
  have h := diamond_good (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3))
  have hfun : (fun i => c (I.own i)) = vals4 (c (I.own 0)) (c (I.own 1)) (c (I.own 2)) (c (I.own 3)) := by
    funext i
    fin_cases i <;> rfl
  rw [← hfun] at h
  apply tableSeed F I c hc _ _ h
  · decide
  · decide
  · intro t
    fin_cases t <;> first | exact h02 | exact h03 | exact h01 | exact h12 | exact h13 | exact h23
  · intro i j hij hne
    fin_cases i <;> fin_cases j <;> first | contradiction | decide | omega
private lemma triple_card {L M : Finset Block} (F : Frame L M) (A : ↑(large L)) :
    A.val.card = 3 :=
  le_antisymm (F.upper _ (mem_filter.mp A.property).1) (mem_filter.mp A.property).2

private lemma no_third {L M : Finset Block} (F : Frame L M)
    (hn : ∀ A : ↑(large L), ¬ A.val ⊆ high M)
    {x y z} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ high M) (hy : y ∈ high M) (hz : z ∈ high M)
    {A : ↑(large L)} (hxa : x ∈ A.val) (hya : y ∈ A.val) : z ∉ A.val := by
  intro hza
  have hsub : ({x,y,z} : Block) ⊆ A.val :=
    insert_subset hxa (insert_subset hya (singleton_subset_iff.mpr hza))
  have hc : ({x,y,z} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz]), card_pair hyz]
  have he := eq_of_subset_of_card_le hsub (by rw [triple_card F A, hc])
  exact hn A (he ▸ insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))

private lemma cover_small_card {L M : Finset Block} (F : Frame L M)
    (hVn : (high M).Nonempty) (hn : ¬ ∃ A : ↑(large L), high M ⊆ A.val) :
    2 ≤ (high M).card := by
  by_contra! hh
  have hs : (high M).card = 1 := by have := card_pos.mpr hVn; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hs
  obtain ⟨A,hA,_⟩ := (high_facts F (hx.symm ▸ mem_singleton_self x)).2
  exact hn ⟨A, hx.symm ▸ singleton_subset_iff.mpr hA⟩

private lemma set_recover {x y : Point} {S R : Block} (hx : x ∈ S) (hy : y ∈ S)
    (h : S \ {x,y} = R) : S = insert x (insert y R) := by
  ext p
  constructor
  · intro hp
    by_cases hpx : p = x
    · exact mem_insert.mpr (Or.inl hpx)
    by_cases hpy : p = y
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hpy))
    exact mem_insert_of_mem (mem_insert_of_mem (h ▸
      mem_sdiff.mpr ⟨hp, by simp [hpx,hpy]⟩))
  · intro hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hx
    rcases mem_insert.mp hp with rfl | hp
    · exact hy
    exact (mem_sdiff.mp (h.symm ▸ hp)).1

set_option maxHeartbeats 3000000 in
private theorem small_seed {L M : Finset Block} (F : Frame L M)
    (c : ↑(large L) → Fin 5) (hc : proper L c)
    (hVn : (high M).Nonempty) (hn : ¬ ∃ A : ↑(large L), high M ⊆ A.val)
    (hV4 : (high M).card ≤ 4) (hn' : ∀ A : ↑(large L), ¬ A.val ⊆ high M) :
    Nonempty (SmallSeed L M) := by
  classical
  have hmin := cover_small_card F hVn hn
  let V := high M
  change 2 ≤ V.card at hmin
  change V.card ≤ 4 at hV4
  by_cases h2 : V.card = 2
  · obtain ⟨x,w,hxw,hV⟩ := card_eq_two.mp h2
    change high M = {x,w} at hV
    have hx : x ∈ high M := hV.symm ▸ mem_insert_self _ _
    have hw : w ∈ high M := hV.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨A,hxA,hAx⟩ := (high_facts F hx).2
    obtain ⟨B,hwB,hBw⟩ := (high_facts F hw).2
    have hAB : A ≠ B := by
      intro he
      exact hn ⟨A, hV.symm ▸ insert_subset hxA (singleton_subset_iff.mpr (he.symm ▸ hwB))⟩
    exact two_seed F c hc hV hxw hxA hwB hAx hBw hAB
  let pairGroup := ∃ A : ↑(large L), ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x ∈ A.val ∧ y ∈ A.val
  by_cases hd : pairGroup
  · obtain ⟨A,x,hx,y,hy,hxy,hxA,hyA⟩ := hd
    let R := V \ ({x,y} : Block)
    have hR : R.card = V.card - 2 := by
      unfold R
      rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)),card_pair hxy]
    obtain ⟨_,_,hAx⟩ := (high_facts F hx).2
    obtain ⟨_,_,hAy⟩ := (high_facts F hy).2
    have hAx' (T : ↑(large L)) (h : x ∈ T.val) : T = A := (hAx T h).trans (hAx A hxA).symm
    have hAy' (T : ↑(large L)) (h : y ∈ T.val) : T = A := (hAy T h).trans (hAy A hyA).symm
    by_cases h3 : V.card = 3
    · obtain ⟨w,hw⟩ := card_eq_one.mp (show R.card = 1 by omega)
      have hwV : w ∈ V := (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w)).1
      have hwne := (mem_sdiff.mp (show w ∈ R from hw.symm ▸ mem_singleton_self w)).2
      simp only [mem_insert,mem_singleton,not_or] at hwne
      have hV : high M = {x,y,w} := set_recover hx hy hw
      obtain ⟨B,hwB,hBw⟩ := (high_facts F hwV).2
      have hAB : A ≠ B := by
        intro he
        exact hn ⟨A, hV.symm ▸ insert_subset hxA
          (insert_subset hyA (singleton_subset_iff.mpr (he.symm ▸ hwB)))⟩
      exact star_seed F c hc hV hxy (Ne.symm hwne.1) (Ne.symm hwne.2) hxA hyA hwB hAx' hAy' hBw hAB
    · obtain ⟨z,w,hzw,hRdef⟩ := card_eq_two.mp (show R.card = 2 by omega)
      have hzR : z ∈ R := hRdef.symm ▸ mem_insert_self _ _
      have hwR : w ∈ R := hRdef.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨hzV,hzne⟩ := mem_sdiff.mp hzR
      obtain ⟨hwV,hwne⟩ := mem_sdiff.mp hwR
      simp only [mem_insert,mem_singleton,not_or] at hzne hwne
      have hV : high M = {x,y,z,w} := set_recover hx hy hRdef
      obtain ⟨I,hi,hj,hk,hl⟩ := enum4 F hV hxy (Ne.symm hzne.1) (Ne.symm hwne.1)
        (Ne.symm hzne.2) (Ne.symm hwne.2) hzw
      have h0 : I.own 0 = A := I.unique 0 A (hi.symm ▸ hxA) |>.symm
      have h1 : I.own 1 = A := I.unique 1 A (hj.symm ▸ hyA) |>.symm
      have h2 : A ≠ I.own 2 := by
        intro he
        exact no_third F hn' hxy (Ne.symm hzne.1) (Ne.symm hzne.2) hx hy hzV hxA hyA
          (he.symm ▸ (hk ▸ I.owns 2))
      have h3 : A ≠ I.own 3 := by
        intro he
        exact no_third F hn' hxy (Ne.symm hwne.1) (Ne.symm hwne.2) hx hy hwV hxA hyA
          (he.symm ▸ (hl ▸ I.owns 3))
      by_cases he : I.own 2 = I.own 3
      · exact use_square F I c hc (h0.trans h1.symm) (h0.symm ▸ h2)
          (h0.symm ▸ h3) (h1.symm ▸ h2) (h1.symm ▸ h3) he
      · exact use_diamond F I c hc (h0.trans h1.symm) (h0.symm ▸ h2)
          (h0.symm ▸ h3) (h1.symm ▸ h2) (h1.symm ▸ h3) he
  · have hdistinct {n : Nat} (I : HighIndex L M n) : Function.Injective I.own := by
      intro i j he
      by_contra h
      exact hd ⟨I.own i,I.point i,I.mem i,I.point j,I.mem j,
        fun hh => h (I.inj hh),I.owns i,he.symm ▸ I.owns j⟩
    have hix {n : Nat} (I : HighIndex L M n) {i j : Fin n} (he : i ≠ j) :
        I.own i ≠ I.own j := fun hh => he (hdistinct I hh)
    by_cases h3 : V.card = 3
    · obtain ⟨x,y,z,hxy,hxz,hyz,hV⟩ := card_eq_three.mp h3
      obtain ⟨I,_,_,_⟩ := enum3 F hV hxy hxz hyz
      exact use_triangle F I c hc (hix I (by decide)) (hix I (by decide)) (hix I (by decide))
    · obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hV⟩ := card_eq_four.mp (show V.card = 4 by omega)
      obtain ⟨I,_,_,_,_⟩ := enum4 F hV hxy hxz hxw hyz hyw hzw
      exact use_complete F I c hc (hix I (by decide)) (hix I (by decide)) (hix I (by decide))
        (hix I (by decide)) (hix I (by decide)) (hix I (by decide))

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 in
private theorem run : H4 := by
  classical
  intro L M T P d V c S hsz hlin hcov hcards _ hML hLM hc h9 hNo hV4 hn _
  have F : Frame L M := ⟨hML, fun a ha => (hsz a ha).1, fun a ha => (hsz a ha).2,
    hlin,hcov,hcards.2.2.2⟩
  have hEq : V = high M := by
    unfold V high
    change univ.filter (fun v => 8 ≤ deg (Pairs M) v) = _
    simp only [deg_pairs]
  have hVn : (high M).Nonempty := by
    obtain ⟨x,hx⟩ := h9
    change deg (Pairs M) x = 9 at hx
    rw [deg_pairs] at hx
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have hNo' : ¬ ∃ A : ↑(large L), high M ⊆ A.val := hEq ▸ hNo
  have hV4' : (high M).card ≤ 4 := hEq ▸ hV4
  have hn' : ∀ A : ↑(large L), ¬ A.val ⊆ high M := hEq ▸ hn
  obtain ⟨seed⟩ := small_seed F c hc hVn hNo' hV4' hn'
  exact output F hLM seed
end
end E19SmallHigh

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 :=
  E19SmallHigh.run
