import OMAReductions.R_oeis_a282947_R1

/-!
Finite bounded verification of `OMA.R_oeis_a282947_R1.H1` for `109 ≤ n ≤ 1000`.
Every integer `109 ≤ n ≤ 1000` is represented as `m ^ k + p * q` with `1 ≤ m`,
`2 ≤ k`, `p < q ≤ 500` prime, certified via trial-division `isPrimeFast` and
9 packed witness chunks verified purely by kernel `rfl`.
-/

private def isPrimeFast (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range 23).all (fun d => Nat.ble d 1 || Nat.ble n d || (n % d != 0))

private lemma isPrimeFast_sound {n : ℕ} (hle : n ≤ 500) (h : isPrimeFast n = true) : n.Prime := by
  by_contra hnp
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  have h1 : n ≠ 1 := by omega
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime h1).two_le
  have hmin_lt : n.minFac < 23 := by nlinarith
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hlt_n : n.minFac < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hdvd) with hlt | heq
    · exact hlt
    · exfalso; exact hnp (heq ▸ Nat.minFac_prime h1)
  rcases h.2 n.minFac hmin_lt with (hbad | hbad) | hmod
  · omega
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def rowOk (n w : ℕ) : Bool :=
  let m := w % 32
  let k := (w / 32) % 16
  let p := (w / 512) % 16
  let q := w / 8192
  Nat.ble 1 m && Nat.ble 2 k && Nat.ble (p + 1) q && Nat.ble q 500 &&
    isPrimeFast p && isPrimeFast q && Nat.beq (m ^ k + p * q) n

private lemma rowOk_sound {n w : ℕ} (h : rowOk n w = true) :
    ∃ x y : ℕ, x + y = n ∧ OMA.S_oeis_a282947.IsPerfectPower x ∧
      OMA.S_oeis_a282947.IsSquarefreeSemiprime y := by
  dsimp only [rowOk] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm, hk⟩, hpq⟩, hqle⟩, hpp⟩, hqp⟩, heq⟩
  refine ⟨(w % 32) ^ ((w / 32) % 16), ((w / 512) % 16) * (w / 8192), heq, ?_, ?_⟩
  · exact ⟨w % 32, (w / 32) % 16, hm, hk, rfl⟩
  · exact ⟨(w / 512) % 16, w / 8192, isPrimeFast_sound (by omega) hpp,
      isPrimeFast_sound hqle hqp, by omega, rfl⟩

private def chunkOk (s : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => rowOk s w && chunkOk (s + 1) ws

private lemma chunkOk_sound (s : ℕ) (L : List ℕ) (h : chunkOk s L = true) :
    ∀ n : ℕ, s ≤ n → n < s + L.length →
      ∃ x y : ℕ, x + y = n ∧ OMA.S_oeis_a282947.IsPerfectPower x ∧
        OMA.S_oeis_a282947.IsSquarefreeSemiprime y := by
  induction L generalizing s with
  | nil =>
    intro n _ hlt
    simp at hlt
    omega
  | cons w ws ih =>
    intro n hs hlt
    dsimp only [chunkOk] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hs with rfl | hgt
    · exact rowOk_sound h.1
    · exact ih (s + 1) h.2 n hgt (by simp only [List.length_cons] at hlt; omega)

private def checkChunksFrom (s : ℕ) : List (List ℕ) → Bool
  | [] => true
  | L :: Ls => chunkOk s L && checkChunksFrom (s + L.length) Ls

private lemma checkChunksFrom_sound (s : ℕ) (Ls : List (List ℕ))
    (h : checkChunksFrom s Ls = true) :
    ∀ n : ℕ, s ≤ n → n < s + (Ls.map List.length).sum →
      ∃ x y : ℕ, x + y = n ∧ OMA.S_oeis_a282947.IsPerfectPower x ∧
        OMA.S_oeis_a282947.IsSquarefreeSemiprime y := by
  induction Ls generalizing s with
  | nil =>
    intro n _ hlt
    simp at hlt
    omega
  | cons L Ls ih =>
    intro n hs hlt
    dsimp only [checkChunksFrom] at h
    rw [Bool.and_eq_true] at h
    by_cases hL : n < s + L.length
    · exact chunkOk_sound s L h.1 n hs hL
    · have hlt' : n < s + L.length + (Ls.map List.length).sum := by
        simp only [List.map_cons, List.sum_cons] at hlt
        omega
      exact ih (s + L.length) h.2 n (by omega) hlt'

private lemma checkChunksFrom_cons {s : ℕ} {L : List ℕ} {Ls : List (List ℕ)}
    (hL : chunkOk s L = true) (hlen : L.length = 100)
    (hLs : checkChunksFrom (s + 100) Ls = true) :
    checkChunksFrom s (L :: Ls) = true := by
  dsimp only [checkChunksFrom]
  rw [hL, hlen, Bool.true_and]
  exact hLs

private def c0 : List ℕ := [
  336995, 435266, 353349, 304705, 353379, 435298, 435267, 191041, 141986, 353442, 484417, 304707,
  386147, 484418, 500801, 337473, 255650, 500802, 484419, 142915, 255558, 500834, 500803, 337475,
  435299, 484482, 549953, 304709, 353890, 549954, 238723, 42597, 159330, 549986, 582721, 158279,
  484451, 582722, 599105, 337477, 500835, 599106, 582723, 112195, 240226, 599138, 599107, 353891,
  386690, 582786, 648257, 435777, 549987, 648258, 337027, 108133, 353862, 648290, 681025, 435779,
  582755, 681026, 599109, 337479, 599139, 681058, 681027, 140901, 386630, 599202, 730177, 256581,
  484930, 730178, 648261, 501313, 648291, 730210, 730179, 192099, 305730, 648354, 681029, 501315,
  681059, 730242, 795713, 191107, 190178, 795714, 484483, 142979, 157260, 795746, 828481, 484963,
  730211, 828482, 844865, 501317
]
private lemma ok0 : chunkOk 109 c0 = true := rfl
private lemma len0 : c0.length = 100 := rfl

private def c1 : List ℕ := [
  550498, 844866, 828483, 239205, 484934, 844898, 877633, 354881, 583234, 877634, 894017, 599617,
  795747, 894018, 877635, 354883, 257634, 894050, 926785, 599619, 828515, 926786, 844869, 501319,
  844899, 926818, 926787, 304741, 550470, 844962, 877637, 583267, 877667, 926850, 894021, 599621,
  894051, 877730, 681091, 337509, 25763, 894114, 926789, 241223, 926819, 894022, 1041473, 239181,
  58531, 1041474, 730243, 387653, 109134, 1041506, 1074241, 648803, 91299, 1074242, 894023, 730689,
  107683, 1074274, 1074243, 162373, 648774, 599266, 1123393, 730691, 140451, 1123394, 1139777, 435787,
  1041507, 1139778, 1123395, 435813, 681542, 1139810, 1139779, 339521, 1074275, 1123458, 681061, 796225,
  93798, 1139842, 877699, 485953, 436898, 1074246, 1221697, 796227, 1123427, 1221698, 1238081, 828993,
  1139811, 1238082, 1221699, 501349
]
private lemma ok1 : chunkOk 209 c1 = true := rfl
private lemma len1 : c1.length = 100 := rfl

private def c2 : List ℕ := [
  255590, 1238114, 1238083, 828995, 845378, 1221762, 1287233, 796229, 304291, 1287234, 795749, 485957,
  484940, 1287266, 1287235, 256589, 1221731, 1074370, 1336385, 894529, 1238115, 1336386, 844901, 502371,
  338658, 1336418, 1369153, 894531, 386211, 1369154, 1287237, 927297, 1287267, 1369186, 1369155, 599653,
  845382, 1287330, 1418305, 927299, 435363, 1418306, 1336389, 894533, 1336419, 1418338, 1418307, 584257,
  58471, 1336482, 1467457, 551493, 1369187, 1467458, 1483841, 927301, 500899, 1483842, 1467459, 339587,
  107623, 1483874, 1483843, 796291, 1418339, 1467522, 1336391, 894535, 550051, 1483906, 1221763, 584261,
  156775, 1418310, 1565761, 829059, 1467491, 1565762, 1582145, 927303, 1483875, 1582146, 1565763, 730725,
  681548, 1582178, 1614913, 649793, 1074754, 1614914, 1631297, 304721, 648355, 1631298, 1614915, 649795,
  255079, 1631330, 1631299, 1042019
]
private lemma ok2 : chunkOk 309 c2 = true := rfl
private lemma len2 : c2.length = 100 := rfl

private def c3 : List ℕ := [
  1565795, 1614978, 1582149, 1123905, 1582179, 1631362, 1369219, 796261, 304231, 1582242, 1614917, 1123907,
  1614947, 1582150, 1729601, 829003, 1631331, 1729602, 1418371, 829029, 353383, 1729634, 1729603, 308805,
  1140354, 1631302, 1582151, 1123909, 795811, 1729666, 1467523, 682565, 305922, 1287394, 1614919, 1140323,
  828579, 1565890, 1827905, 1222209, 1729635, 1827906, 1336421, 894565, 1140294, 1827938, 1860673, 1222211,
  877731, 1860674, 1877057, 1123911, 894115, 1877058, 1860675, 927333, 500839, 1877090, 1909825, 195149,
  926883, 1909826, 1827909, 1287745, 1827939, 1909858, 1909827, 649859, 549991, 1828002, 1958977, 1287747,
  1860707, 1958978, 1975361, 386663, 1877091, 1975362, 1958979, 240231, 599143, 1975394, 1975363, 1123971,
  1909859, 1959042, 1827911, 1287749, 1041571, 1975426, 1123407, 357987, 648295, 1909830, 2057281, 551501,
  1959011, 2057282, 1975365, 927309
]
private lemma ok3 : chunkOk 409 c3 = true := rfl
private lemma len3 : c3.length = 100 := rfl

private def c4 : List ℕ := [
  1975395, 2057314, 2057283, 797283, 830050, 1975458, 2106433, 1336931, 1123491, 2106434, 1631307, 1418817,
  1139875, 2106466, 2106435, 846403, 1336902, 1631458, 2155585, 1418819, 2057315, 2155586, 1975367, 1123915,
  1369762, 2155618, 2155587, 1123941, 795751, 2057286, 2204737, 846405, 2106467, 2204738, 2221121, 1484353,
  1238179, 2221122, 2204739, 502435, 844903, 2221154, 2221123, 1484355, 2155619, 2204802, 2270273, 730705,
  1287331, 2270274, 1959043, 879173, 894055, 2270306, 2303041, 1468003, 2204771, 2303042, 2319425, 1484357,
  2221155, 2319426, 2303043, 1222245, 1467974, 2319458, 2319427, 354899, 1369251, 2303106, 2270277, 1582657,
  2270307, 2319490, 2057347, 879175, 797258, 2270370, 2401345, 1582659, 2303075, 2401346, 2319429, 1615425,
  2319459, 2401378, 2401347, 1287781, 1041511, 2319522, 1958987, 1615427, 1467555, 2401410, 2270279, 1582661,
  1483939, 2221250, 2155651, 600739
]
private lemma ok4 : chunkOk 509 c4 = true := rfl
private lemma len4 : c4.length = 100 := rfl

private def c5 : List ℕ := [
  1566278, 1975522, 2401349, 391745, 2401379, 2106442, 2516033, 1615429, 1123431, 2516034, 2204803, 649807,
  1139815, 2516066, 2548801, 1631843, 1565859, 2548802, 2565185, 1582663, 1582243, 2565186, 2548803, 732739,
  1631814, 2565218, 2597953, 1123919, 1615011, 2597954, 2516037, 1615431, 2516067, 2597986, 2597955, 1418853,
  1238119, 2516130, 2548805, 502375, 2548835, 2598018, 2565189, 845415, 2565219, 2548898, 877653, 1075777,
  1287271, 2565282, 2597957, 1730147, 2597987, 2565190, 2712641, 1484363, 1729699, 2712642, 2401411, 1484389,
  1336423, 2712674, 2712643, 1615491, 1828418, 1958990, 2761793, 140933, 1369191, 2761794, 2270309, 1075781,
  1467980, 2761826, 2761795, 1043015, 1861186, 2548930, 2712645, 1877569, 2712675, 2761858, 2319461, 391811,
  1124962, 2712738, 2843713, 1877571, 1860771, 2843714, 2860097, 1910337, 2761827, 2860098, 2843715, 1582693,
  1483879, 2860130, 2892865, 1910339
]
private lemma ok5 : chunkOk 609 c5 = true := rfl
private lemma len5 : c5.length = 100 := rfl

private def c6 : List ℕ := [
  1909923, 2892866, 2712647, 1877573, 1861282, 2892898, 2892867, 1615461, 1861190, 2057318, 2942017, 1141317,
  2843747, 2942018, 2860101, 1975873, 2860131, 2942050, 2942019, 797347, 1582183, 2860194, 2892869, 1975875,
  2892899, 2942082, 3007553, 1877575, 1614951, 3007554, 2516069, 846415, 1631335, 3007586, 3007555, 1959523,
  2942051, 1729618, 3056705, 1975877, 1959586, 3056706, 2565221, 505475, 1959494, 3056738, 3056707, 1239617,
  2106531, 2843842, 3105857, 1615437, 3007587, 3105858, 2204751, 1239619, 1729639, 3105890, 3138625, 1877635,
  2155683, 3138626, 3056709, 2106945, 3056739, 3138658, 3138627, 1141379, 1730124, 3056802, 3187777, 2106947,
  2204835, 3187778, 3105861, 435845, 3105891, 3187810, 3187779, 895651, 1827943, 3105954, 3138629, 929345,
  3138659, 3187842, 3253313, 2106949, 2270371, 3253314, 2942083, 929347, 1877095, 3253346, 3286081, 1975939,
  3187811, 3286082, 3105863, 2205249
]
private lemma ok6 : chunkOk 709 c6 = true := rfl
private lemma len6 : c6.length = 100 := rfl

private def c7 : List ℕ := [
  2319523, 3286114, 3286083, 1877605, 1828428, 3187782, 3138631, 2205251, 2221634, 3286146, 3351617, 2106951,
  3253347, 3351618, 2860133, 1910373, 1975399, 3351650, 3351619, 797287, 3286115, 3253318, 2892901, 2270785,
  878370, 3351682, 1614933, 1370689, 683778, 3286086, 3433537, 2270787, 157276, 3433538, 3449921, 2303553,
  3351651, 3449922, 3433539, 1975909, 2221638, 3449954, 3449923, 2303555, 2319938, 3433602, 3007563, 2270789,
  2516131, 3449986, 3187843, 1370693, 1959500, 3007714, 3531841, 1337927, 3433571, 3531842, 3548225, 2303557,
  3449955, 3548226, 3531843, 929411, 1419874, 3548258, 3548227, 2319971, 2598051, 3531906, 3597377, 2401857,
  2204775, 3597378, 3286147, 1370695, 2221159, 3597410, 3630145, 2401859, 3531875, 3630146, 3548229, 2303559,
  3548259, 3630178, 3630147, 2106981, 2270311, 3548322, 3679297, 437847, 1369684, 3679298, 3597381, 2401861,
  3597411, 3679330, 3679299, 928359
]
private lemma ok7 : chunkOk 809 c7 = true := rfl
private lemma len7 : c7.length = 100 := rfl

private def c8 : List ℕ := [
  2319463, 3597474, 3630149, 2270851, 3630179, 3679362, 3744833, 1566311, 2761891, 3744834, 3433603, 1468997,
  1631826, 3744866, 3777601, 2303619, 3679331, 3777602, 3793985, 2401863, 2401383, 3793986, 3777603, 2205285,
  2156108, 3794018, 3826753, 1337931, 2843811, 3826754, 3744837, 2565697, 3744867, 3826786, 3826755, 1468999,
  895572, 3744930, 3777605, 2565699, 3777635, 3826818, 3793989, 2598465, 3794019, 3777698, 2106453, 2270821,
  2516071, 3794082, 3925057, 2598467, 3826787, 3925058, 3744839, 2565701, 2548839, 3925090, 3925059, 2303589,
  2565223, 3826758, 3777607, 603725, 1959682, 3925122, 3990593, 2598469, 3007651, 3990594, 3679363, 1567301,
  1583746, 3990626, 4023361, 1484373, 3925091, 4023362, 3548235, 2565703, 3056803, 4023394, 4023363, 1583715,
  2319948, 3925062, 3744899, 2106959, 2713154, 4023426, 4088897, 2598471
]
private lemma ok8 : chunkOk 909 c8 = true := rfl
private lemma len8 : c8.length = 92 := rfl

private def allChunks : List (List ℕ) := [c0, c1, c2, c3, c4, c5, c6, c7, c8]

private lemma allChunks_ok : checkChunksFrom 109 allChunks = true := by
  dsimp only [allChunks]
  refine checkChunksFrom_cons ok0 len0 ?_
  refine checkChunksFrom_cons ok1 len1 ?_
  refine checkChunksFrom_cons ok2 len2 ?_
  refine checkChunksFrom_cons ok3 len3 ?_
  refine checkChunksFrom_cons ok4 len4 ?_
  refine checkChunksFrom_cons ok5 len5 ?_
  refine checkChunksFrom_cons ok6 len6 ?_
  refine checkChunksFrom_cons ok7 len7 ?_
  dsimp only [checkChunksFrom]
  rw [ok8, Bool.true_and]

private lemma allChunks_len : (allChunks.map List.length).sum = 892 := by
  simp only [allChunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [len0, len1, len2, len3, len4, len5, len6, len7, len8]
  rfl

/-- Every integer `n` with `108 < n ≤ 1000` has `0 < a n`. -/
theorem OMA.solution : OMA.R_oeis_a282947_R1.H1 := by
  intro n hgt hle
  have hcov := checkChunksFrom_sound 109 allChunks allChunks_ok n (by omega)
  rw [allChunks_len] at hcov
  obtain ⟨x, y, hsum, hx, hy⟩ := hcov (by omega)
  have hne : {p : ℕ × ℕ | p.1 + p.2 = n ∧ OMA.S_oeis_a282947.IsPerfectPower p.1 ∧
      OMA.S_oeis_a282947.IsSquarefreeSemiprime p.2}.Nonempty := ⟨(x, y), hsum, hx, hy⟩
  have hfin : {p : ℕ × ℕ | p.1 + p.2 = n ∧ OMA.S_oeis_a282947.IsPerfectPower p.1 ∧
      OMA.S_oeis_a282947.IsSquarefreeSemiprime p.2}.Finite := by
    refine ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet).subset ?_
    intro p hp
    have hps : p.1 + p.2 = n := hp.1
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, by omega⟩
  exact (Set.ncard_pos hfin).mpr hne
