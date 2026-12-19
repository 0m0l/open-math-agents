import OMAReductions.R_oeis_a079321_R1

/-!
A proper divisor certifies compositeness without constructing the full hyperfactorial.
The table records one divisor for each index covered by the sieve. A zero entry
marks a remaining index. The lower and upper parts of the residual set have very
different operand sizes for factorization and compositeness testing.
-/

namespace OMA.R_oeis_a079321_R1_H1_R1

private def hyper (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k

private theorem hyper_succ (n : ℕ) : hyper (n+1) = hyper n * (n+1)^(n+1) :=
  Finset.prod_Icc_succ_top (by omega) _

private theorem hyper_mono : Monotone hyper := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hyper_succ]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < n+1))

private def residue (d : ℕ) : ℕ → ℕ
  | 0 => 1 % d
  | n+1 => (residue d n * ((n+1)^(n+1) % d)) % d

private theorem residue_spec (d n : ℕ) : residue d n = hyper n % d := by
  induction n with
  | zero => simp [residue, hyper]
  | succ n ih => rw [residue, ih, hyper_succ, ← Nat.mul_mod]

private def factorTable : Array ℕ := #[
  0, 983, 53, 0, 31, 31, 792907, 337, 2803, 167, 2903, 0, 0, 6367, 47, 499,
  43, 43, 0, 0, 53, 71, 0, 223, 89, 1619, 0, 503, 2179, 5101, 1474411, 0,
  16453, 73, 349, 2749, 1427, 3659, 73277, 30469, 67, 67, 2459, 126311, 71, 71, 9901, 0,
  83, 563, 59441, 0, 4967, 0, 953, 1651183, 2913401, 154001, 2777, 127, 0, 45691, 2909, 0,
  0, 181, 63541, 30097, 443, 181, 167, 38639, 0, 0, 28591, 0, 0, 421, 0, 1061,
  11093, 227, 0, 0, 0, 0, 613, 0, 547, 0, 829, 467, 3488209, 2239, 0, 0,
  4373, 240479, 0, 479, 137, 64621, 0, 2657, 131, 131, 0, 283, 3547, 359, 2139661, 1667,
  44543, 1877, 941, 6060479, 480587, 157, 401, 231809, 5843, 2263139, 0, 0, 151, 151, 173, 1823,
  90931, 7499, 641, 23003, 0, 269953, 2393, 269, 163, 163, 211, 0, 167, 167, 0, 82003,
  318161, 227, 701, 233, 331, 30403, 389941, 8537, 179, 179, 0, 491, 15923, 229, 19213, 0,
  6299, 1059169, 269, 0, 337, 211, 2778353, 3947, 0, 257, 1949, 0, 661, 0, 0, 1171579,
  283, 0, 449, 27191, 65357, 1259, 0, 55997, 229, 0, 9319, 146249, 0, 3449, 141731, 28933,
  3019, 0, 383, 6733, 223, 223, 0, 0, 227, 227, 691, 6339323, 257, 14519, 409, 0,
  0, 5749, 346547, 0, 239, 239, 135029, 443, 0, 251, 937, 0, 0, 0, 281, 0,
  115429, 0, 42797, 0, 2713, 419, 1069, 54581, 0, 6089, 0, 0, 0, 0, 1879, 231019,
  267049, 2957, 109159, 2153, 271, 271, 397, 311, 7176691, 317, 47911, 0, 313, 34939, 0, 218681,
  8081, 28649, 11071, 24373, 0, 10501, 1021, 207709, 6073, 8963, 1051, 653, 797, 419, 65171, 0,
  54851, 41411, 1361, 2089, 743, 383291, 1453, 0, 0, 0, 28493, 0, 311, 311, 587, 0,
  2903, 7963, 24097, 0, 0, 0, 0, 1009, 839, 8558119, 0, 0, 431, 0, 863, 409,
  1667, 3761, 0, 8269, 0, 0, 1549, 0, 353, 383, 0, 0, 0, 1610429, 29569, 16547,
  347, 347, 0, 1877, 53881, 4621327, 2962247, 150517, 2029, 415643, 0, 0, 359, 359, 20807, 227251,
  748301, 41507, 36383, 647, 0, 733, 2113, 8087, 0, 2909, 769, 0, 463, 0, 19081, 1913,
  27611, 0, 0, 4390613, 0, 403043, 0, 89977, 0, 0, 4049, 259823, 563, 487, 8707, 1567,
  0, 1423, 1697, 140423, 1201, 1619, 0, 0, 13487, 577, 0, 60127, 1607, 25759, 0, 33589,
  858043, 1399, 17609, 2011, 1329161, 0, 15473, 0, 419, 419, 0, 0, 68633, 6311, 1061, 18257,
  285433, 322433, 607, 487, 0, 3586171, 23027, 13763, 7879, 8681, 0, 0, 439, 439, 863, 22013,
  443, 443, 0, 580339, 43151, 1051, 1259, 104473, 151517, 1999, 8431, 417649, 642149, 1106477, 10289, 371237,
  5737, 1949, 10733, 0, 463, 463, 60373, 1543, 0, 5813, 100343, 6449761, 1777, 1811, 0, 0,
  607, 12613, 577, 0, 0, 0, 0, 0, 569, 3739, 0, 0, 487, 487, 0, 587,
  491, 491, 0, 4691957, 1877, 0, 0, 0, 0, 1307, 0, 0, 0, 14057, 0, 529327,
  31249, 727, 0, 0, 719, 571, 911, 787519, 65203, 0, 35753, 228251, 857, 617, 30029, 2239709,
  523, 523, 20441, 8929, 557, 0, 709, 1907, 0, 683, 739, 0, 7879, 201911, 0, 1949,
  41467, 6091, 3491, 689219, 0, 352229, 115727, 1423, 9013, 821, 0, 0, 5501, 49069, 922081, 211333,
  0, 135671, 649141, 0, 2311, 5204821, 2370689, 0, 563, 563, 42397, 0, 0, 7219, 0, 0,
  571, 571, 3833, 4643, 1949, 0, 599, 0, 198769, 751, 0, 109279, 0, 0, 1311991, 1667,
  2791, 0, 3847, 0, 907, 8753, 599, 1006589, 49211, 8089, 3877, 2731, 7741, 9241, 29567, 13331,
  0, 7367809, 2393, 302189, 8461, 0, 0, 0, 0, 0, 3083, 0, 0, 733, 659, 0,
  619, 619, 287099, 89083, 7247, 45497, 252037, 5051309, 751, 0, 743, 0, 1154311, 2083, 0, 1153,
  66347, 1283, 15959, 0, 41351, 0, 0, 1831, 0, 1926893, 0, 0, 647, 647, 0, 0,
  9697, 0, 907, 1871, 607921, 1862297, 4271, 2357, 2017, 0, 0, 118373, 0, 5273, 14759, 0,
  1163, 0, 1867, 683, 809, 398311, 3299, 757, 3527, 0, 818887, 0, 0, 9341, 0, 719,
  683, 683, 0, 660029, 564973, 1523, 24077, 2550073, 691, 691, 6701, 5783, 947, 805381, 2069, 9931,
  3769, 0, 1321, 4289, 20359, 0, 1447, 0, 0, 2243, 0, 11681, 6247, 7573, 0, 857,
  28751, 0, 0, 4648289, 719, 719, 0, 1637, 1307, 6977489, 2713, 2681167, 0, 0, 0, 3373,
  88997, 15727, 0, 0, 853, 1217, 444967, 0, 739, 739, 6793, 1607, 0, 0, 89819, 1091,
  6131, 0, 527729, 1061, 751, 751, 2531, 0, 383051, 0, 145931, 17257, 124133, 0, 3361357, 231631,
  0, 72719, 3623, 4931, 19501, 0, 0, 3373, 1637, 15107, 0, 0, 7235939, 0, 0, 1931,
  0, 1231, 6323, 248569, 0, 0, 2089, 4657, 787, 787, 0, 0, 0, 619967, 0, 0,
  115279, 14009, 0, 1801, 0, 0, 1447, 0, 0, 8906353, 21859, 0, 0, 3187, 164209, 0,
  0, 44587, 0, 0, 107467, 0, 0, 42169, 0, 0, 3727, 0, 12763, 0, 0, 0,
  0, 0, 10303, 0, 0, 306809, 0, 16067, 54679, 0, 0, 1759, 4013, 0, 35407, 12841,
  0, 0, 17599, 7691, 1224077, 1093, 2677, 10369, 1277, 0, 967, 0, 0, 31981, 2083, 2129,
  0, 181943, 0, 2441, 0, 4297, 15443, 4637, 7993, 5281, 1973, 0, 0, 0, 6421, 4229,
  0, 0, 2393, 0, 0, 49171, 1289, 0, 18049, 0, 0, 0, 0, 57107, 0, 0,
  0, 0, 543299, 9830357, 84649, 0, 0, 1193, 0, 2069, 0, 0, 0, 35617, 0, 2239,
  23279, 6991, 7687, 34519, 911, 911, 0, 2833, 0, 0, 0, 0, 919, 919, 0, 0,
  0, 997, 0, 14029, 0, 0, 383083, 0, 6967, 967, 13339, 0, 0, 0, 0, 10711,
  0, 3101831, 0, 491279, 1568977, 1667, 0, 1669, 947, 947, 2309, 0, 0, 201413, 0, 0,
  16619, 0, 1151, 41579, 3739, 1327, 0, 0, 0, 0, 36451, 0, 967, 967, 0, 0,
  220859, 444863, 0, 55849, 1171, 0, 0, 447053, 205151, 631843, 65167, 0, 983, 983, 1669, 77339,
  57143, 1021, 67901, 6132871, 7607, 17231, 0, 930101, 0, 0, 3217, 38393, 0, 39581, 0, 8627]

private def verified (k : ℕ) : Prop :=
  let d := factorTable[k]?.getD 0
  d = 0 ∨ (2 ≤ d ∧ d ≤ 10000000 ∧ (residue d (k+25) + 1) % d = 0)

private instance (k : ℕ) : Decidable (verified k) := by
  unfold verified
  infer_instance

private def block (start size : ℕ) : Prop :=
  ∀ i : Fin size, verified (start + i.val)

private theorem joinBlocks {start a b : ℕ} (hl : block start a) (hr : block (start+a) b) :
    block start (a+b) := by
  intro i
  by_cases hi : i.val < a
  · exact hl ⟨i, hi⟩
  · have right := hr ⟨i.val-a, by omega⟩
    simpa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using right

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block0 : block 0 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block8 : block 8 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block16 : block 16 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block24 : block 24 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block32 : block 32 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block40 : block 40 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block48 : block 48 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block56 : block 56 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block64 : block 64 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block72 : block 72 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block80 : block 80 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block88 : block 88 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block96 : block 96 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block104 : block 104 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block112 : block 112 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block120 : block 120 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block128 : block 128 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block136 : block 136 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block144 : block 144 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block152 : block 152 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block160 : block 160 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block168 : block 168 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block176 : block 176 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block184 : block 184 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block192 : block 192 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block200 : block 200 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block208 : block 208 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block216 : block 216 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block224 : block 224 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block232 : block 232 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block240 : block 240 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block248 : block 248 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block256 : block 256 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block264 : block 264 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block272 : block 272 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block280 : block 280 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block288 : block 288 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block296 : block 296 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block304 : block 304 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block312 : block 312 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block320 : block 320 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block328 : block 328 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block336 : block 336 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block344 : block 344 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block352 : block 352 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block360 : block 360 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block368 : block 368 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block376 : block 376 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block384 : block 384 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block392 : block 392 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block400 : block 400 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block408 : block 408 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block416 : block 416 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block424 : block 424 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block432 : block 432 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block440 : block 440 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block448 : block 448 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block456 : block 456 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block464 : block 464 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block472 : block 472 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block480 : block 480 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block488 : block 488 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block496 : block 496 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block504 : block 504 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block512 : block 512 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block520 : block 520 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block528 : block 528 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block536 : block 536 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block544 : block 544 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block552 : block 552 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block560 : block 560 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block568 : block 568 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block576 : block 576 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block584 : block 584 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block592 : block 592 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block600 : block 600 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block608 : block 608 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block616 : block 616 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block624 : block 624 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block632 : block 632 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block640 : block 640 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block648 : block 648 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block656 : block 656 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block664 : block 664 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block672 : block 672 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block680 : block 680 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block688 : block 688 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block696 : block 696 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block704 : block 704 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block712 : block 712 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block720 : block 720 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block728 : block 728 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block736 : block 736 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block744 : block 744 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block752 : block 752 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block760 : block 760 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block768 : block 768 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block776 : block 776 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block784 : block 784 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block792 : block 792 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block800 : block 800 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block808 : block 808 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block816 : block 816 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block824 : block 824 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block832 : block 832 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block840 : block 840 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block848 : block 848 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block856 : block 856 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block864 : block 864 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block872 : block 872 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block880 : block 880 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block888 : block 888 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block896 : block 896 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block904 : block 904 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block912 : block 912 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block920 : block 920 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block928 : block 928 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block936 : block 936 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block944 : block 944 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block952 : block 952 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block960 : block 960 8 := by unfold block; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block968 : block 968 8 := by unfold block; decide +kernel

private theorem interval0len16 : block 0 16 := joinBlocks block0 block8
private theorem interval16len16 : block 16 16 := joinBlocks block16 block24
private theorem interval32len16 : block 32 16 := joinBlocks block32 block40
private theorem interval48len16 : block 48 16 := joinBlocks block48 block56
private theorem interval64len16 : block 64 16 := joinBlocks block64 block72
private theorem interval80len16 : block 80 16 := joinBlocks block80 block88
private theorem interval96len16 : block 96 16 := joinBlocks block96 block104
private theorem interval112len16 : block 112 16 := joinBlocks block112 block120
private theorem interval128len16 : block 128 16 := joinBlocks block128 block136
private theorem interval144len16 : block 144 16 := joinBlocks block144 block152
private theorem interval160len16 : block 160 16 := joinBlocks block160 block168
private theorem interval176len16 : block 176 16 := joinBlocks block176 block184
private theorem interval192len16 : block 192 16 := joinBlocks block192 block200
private theorem interval208len16 : block 208 16 := joinBlocks block208 block216
private theorem interval224len16 : block 224 16 := joinBlocks block224 block232
private theorem interval240len16 : block 240 16 := joinBlocks block240 block248
private theorem interval256len16 : block 256 16 := joinBlocks block256 block264
private theorem interval272len16 : block 272 16 := joinBlocks block272 block280
private theorem interval288len16 : block 288 16 := joinBlocks block288 block296
private theorem interval304len16 : block 304 16 := joinBlocks block304 block312
private theorem interval320len16 : block 320 16 := joinBlocks block320 block328
private theorem interval336len16 : block 336 16 := joinBlocks block336 block344
private theorem interval352len16 : block 352 16 := joinBlocks block352 block360
private theorem interval368len16 : block 368 16 := joinBlocks block368 block376
private theorem interval384len16 : block 384 16 := joinBlocks block384 block392
private theorem interval400len16 : block 400 16 := joinBlocks block400 block408
private theorem interval416len16 : block 416 16 := joinBlocks block416 block424
private theorem interval432len16 : block 432 16 := joinBlocks block432 block440
private theorem interval448len16 : block 448 16 := joinBlocks block448 block456
private theorem interval464len16 : block 464 16 := joinBlocks block464 block472
private theorem interval480len16 : block 480 16 := joinBlocks block480 block488
private theorem interval496len16 : block 496 16 := joinBlocks block496 block504
private theorem interval512len16 : block 512 16 := joinBlocks block512 block520
private theorem interval528len16 : block 528 16 := joinBlocks block528 block536
private theorem interval544len16 : block 544 16 := joinBlocks block544 block552
private theorem interval560len16 : block 560 16 := joinBlocks block560 block568
private theorem interval576len16 : block 576 16 := joinBlocks block576 block584
private theorem interval592len16 : block 592 16 := joinBlocks block592 block600
private theorem interval608len16 : block 608 16 := joinBlocks block608 block616
private theorem interval624len16 : block 624 16 := joinBlocks block624 block632
private theorem interval640len16 : block 640 16 := joinBlocks block640 block648
private theorem interval656len16 : block 656 16 := joinBlocks block656 block664
private theorem interval672len16 : block 672 16 := joinBlocks block672 block680
private theorem interval688len16 : block 688 16 := joinBlocks block688 block696
private theorem interval704len16 : block 704 16 := joinBlocks block704 block712
private theorem interval720len16 : block 720 16 := joinBlocks block720 block728
private theorem interval736len16 : block 736 16 := joinBlocks block736 block744
private theorem interval752len16 : block 752 16 := joinBlocks block752 block760
private theorem interval768len16 : block 768 16 := joinBlocks block768 block776
private theorem interval784len16 : block 784 16 := joinBlocks block784 block792
private theorem interval800len16 : block 800 16 := joinBlocks block800 block808
private theorem interval816len16 : block 816 16 := joinBlocks block816 block824
private theorem interval832len16 : block 832 16 := joinBlocks block832 block840
private theorem interval848len16 : block 848 16 := joinBlocks block848 block856
private theorem interval864len16 : block 864 16 := joinBlocks block864 block872
private theorem interval880len16 : block 880 16 := joinBlocks block880 block888
private theorem interval896len16 : block 896 16 := joinBlocks block896 block904
private theorem interval912len16 : block 912 16 := joinBlocks block912 block920
private theorem interval928len16 : block 928 16 := joinBlocks block928 block936
private theorem interval944len16 : block 944 16 := joinBlocks block944 block952
private theorem interval960len16 : block 960 16 := joinBlocks block960 block968
private theorem interval0len32 : block 0 32 := joinBlocks interval0len16 interval16len16
private theorem interval32len32 : block 32 32 := joinBlocks interval32len16 interval48len16
private theorem interval64len32 : block 64 32 := joinBlocks interval64len16 interval80len16
private theorem interval96len32 : block 96 32 := joinBlocks interval96len16 interval112len16
private theorem interval128len32 : block 128 32 := joinBlocks interval128len16 interval144len16
private theorem interval160len32 : block 160 32 := joinBlocks interval160len16 interval176len16
private theorem interval192len32 : block 192 32 := joinBlocks interval192len16 interval208len16
private theorem interval224len32 : block 224 32 := joinBlocks interval224len16 interval240len16
private theorem interval256len32 : block 256 32 := joinBlocks interval256len16 interval272len16
private theorem interval288len32 : block 288 32 := joinBlocks interval288len16 interval304len16
private theorem interval320len32 : block 320 32 := joinBlocks interval320len16 interval336len16
private theorem interval352len32 : block 352 32 := joinBlocks interval352len16 interval368len16
private theorem interval384len32 : block 384 32 := joinBlocks interval384len16 interval400len16
private theorem interval416len32 : block 416 32 := joinBlocks interval416len16 interval432len16
private theorem interval448len32 : block 448 32 := joinBlocks interval448len16 interval464len16
private theorem interval480len32 : block 480 32 := joinBlocks interval480len16 interval496len16
private theorem interval512len32 : block 512 32 := joinBlocks interval512len16 interval528len16
private theorem interval544len32 : block 544 32 := joinBlocks interval544len16 interval560len16
private theorem interval576len32 : block 576 32 := joinBlocks interval576len16 interval592len16
private theorem interval608len32 : block 608 32 := joinBlocks interval608len16 interval624len16
private theorem interval640len32 : block 640 32 := joinBlocks interval640len16 interval656len16
private theorem interval672len32 : block 672 32 := joinBlocks interval672len16 interval688len16
private theorem interval704len32 : block 704 32 := joinBlocks interval704len16 interval720len16
private theorem interval736len32 : block 736 32 := joinBlocks interval736len16 interval752len16
private theorem interval768len32 : block 768 32 := joinBlocks interval768len16 interval784len16
private theorem interval800len32 : block 800 32 := joinBlocks interval800len16 interval816len16
private theorem interval832len32 : block 832 32 := joinBlocks interval832len16 interval848len16
private theorem interval864len32 : block 864 32 := joinBlocks interval864len16 interval880len16
private theorem interval896len32 : block 896 32 := joinBlocks interval896len16 interval912len16
private theorem interval928len32 : block 928 32 := joinBlocks interval928len16 interval944len16
private theorem interval0len64 : block 0 64 := joinBlocks interval0len32 interval32len32
private theorem interval64len64 : block 64 64 := joinBlocks interval64len32 interval96len32
private theorem interval128len64 : block 128 64 := joinBlocks interval128len32 interval160len32
private theorem interval192len64 : block 192 64 := joinBlocks interval192len32 interval224len32
private theorem interval256len64 : block 256 64 := joinBlocks interval256len32 interval288len32
private theorem interval320len64 : block 320 64 := joinBlocks interval320len32 interval352len32
private theorem interval384len64 : block 384 64 := joinBlocks interval384len32 interval416len32
private theorem interval448len64 : block 448 64 := joinBlocks interval448len32 interval480len32
private theorem interval512len64 : block 512 64 := joinBlocks interval512len32 interval544len32
private theorem interval576len64 : block 576 64 := joinBlocks interval576len32 interval608len32
private theorem interval640len64 : block 640 64 := joinBlocks interval640len32 interval672len32
private theorem interval704len64 : block 704 64 := joinBlocks interval704len32 interval736len32
private theorem interval768len64 : block 768 64 := joinBlocks interval768len32 interval800len32
private theorem interval832len64 : block 832 64 := joinBlocks interval832len32 interval864len32
private theorem interval896len64 : block 896 64 := joinBlocks interval896len32 interval928len32
private theorem interval0len128 : block 0 128 := joinBlocks interval0len64 interval64len64
private theorem interval128len128 : block 128 128 := joinBlocks interval128len64 interval192len64
private theorem interval256len128 : block 256 128 := joinBlocks interval256len64 interval320len64
private theorem interval384len128 : block 384 128 := joinBlocks interval384len64 interval448len64
private theorem interval512len128 : block 512 128 := joinBlocks interval512len64 interval576len64
private theorem interval640len128 : block 640 128 := joinBlocks interval640len64 interval704len64
private theorem interval768len128 : block 768 128 := joinBlocks interval768len64 interval832len64
private theorem interval896len80 : block 896 80 := joinBlocks interval896len64 interval960len16
private theorem interval0len256 : block 0 256 := joinBlocks interval0len128 interval128len128
private theorem interval256len256 : block 256 256 := joinBlocks interval256len128 interval384len128
private theorem interval512len256 : block 512 256 := joinBlocks interval512len128 interval640len128
private theorem interval768len208 : block 768 208 := joinBlocks interval768len128 interval896len80
private theorem interval0len512 : block 0 512 := joinBlocks interval0len256 interval256len256
private theorem interval512len464 : block 512 464 := joinBlocks interval512len256 interval768len208
private theorem interval0len976 : block 0 976 := joinBlocks interval0len512 interval512len464

private theorem factors_spec (i : Fin 976) : verified i.val := by simpa using interval0len976 i

/-- Indices with no listed divisor. -/
private def residual (n : ℕ) : Prop := (factorTable[n-25]?.getD 0) = 0

/-- The remaining hyperfactorials with index at most 200. -/
def H1 : Prop := ∀ n : ℕ, 25 ≤ n → n ≤ 200 → residual n →
  ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

/-- The remaining larger hyperfactorials. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → n ≤ 1000 → residual n →
  ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a079321_R1.H1 := by
  intro small large n hlo hhi
  obtain h | h := factors_spec ⟨n-25, by omega⟩
  · by_cases hlow : n ≤ 200
    · exact small n hlo hlow h
    · exact large n (by omega) hhi h
  · let d := factorTable[n-25]?.getD 0
    change 2 ≤ d ∧ d ≤ 10000000 ∧ (residue d (n-25+25) + 1) % d = 0 at h
    rcases h with ⟨hd, upper, test⟩
    rw [show n-25+25 = n by omega, residue_spec] at test
    have enough : 10000000 ≤ hyper n := by
      exact (show 10000000 ≤ hyper 8 by decide +kernel).trans (hyper_mono (by omega))
    apply OMA.R_oeis_a079321_R1.notp_of (p := d) hd
    · change d < hyper n + 1
      omega
    · change (hyper n + 1) % d = 0
      rwa [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]

end OMA.R_oeis_a079321_R1_H1_R1
