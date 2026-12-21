import OMAReductions.R_oeis_a397903_R1_H2_R1

open OMA.S_oeis_a397903 ParallelA397903

private def Good (q : ℕ) : Prop :=
  (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

private instance (q : ℕ) : Decidable (Good q) := by
  unfold Good
  infer_instance

private theorem good_recursive {q : ℕ} (h : Good q) : RecursivePrime q :=
  (decomposition_facts.1 q).mpr h.1

private def storedPrimes : ℕ :=
  0x20008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a00a00a8

private def goodPrimes : List {q : ℕ // Good q} :=
  [
    ⟨3, by norm_num [Good]⟩, ⟨5, by norm_num [Good]⟩, ⟨7, by norm_num [Good]⟩, ⟨17, by norm_num [Good]⟩, ⟨19, by norm_num [Good]⟩, ⟨29, by norm_num [Good]⟩,
    ⟨31, by norm_num [Good]⟩, ⟨37, by norm_num [Good]⟩, ⟨41, by norm_num [Good]⟩, ⟨43, by norm_num [Good]⟩, ⟨47, by norm_num [Good]⟩, ⟨53, by norm_num [Good]⟩,
    ⟨59, by norm_num [Good]⟩, ⟨61, by norm_num [Good]⟩, ⟨67, by norm_num [Good]⟩, ⟨71, by norm_num [Good]⟩, ⟨73, by norm_num [Good]⟩, ⟨79, by norm_num [Good]⟩,
    ⟨83, by norm_num [Good]⟩, ⟨89, by norm_num [Good]⟩, ⟨97, by norm_num [Good]⟩, ⟨101, by norm_num [Good]⟩, ⟨103, by norm_num [Good]⟩, ⟨107, by norm_num [Good]⟩,
    ⟨109, by norm_num [Good]⟩, ⟨113, by norm_num [Good]⟩, ⟨127, by norm_num [Good]⟩, ⟨131, by norm_num [Good]⟩, ⟨137, by norm_num [Good]⟩, ⟨139, by norm_num [Good]⟩,
    ⟨149, by norm_num [Good]⟩, ⟨151, by norm_num [Good]⟩, ⟨157, by norm_num [Good]⟩, ⟨163, by norm_num [Good]⟩, ⟨167, by norm_num [Good]⟩, ⟨173, by norm_num [Good]⟩,
    ⟨179, by norm_num [Good]⟩, ⟨181, by norm_num [Good]⟩, ⟨191, by norm_num [Good]⟩, ⟨193, by norm_num [Good]⟩, ⟨197, by norm_num [Good]⟩, ⟨199, by norm_num [Good]⟩,
    ⟨211, by norm_num [Good]⟩, ⟨223, by norm_num [Good]⟩, ⟨227, by norm_num [Good]⟩, ⟨229, by norm_num [Good]⟩, ⟨233, by norm_num [Good]⟩, ⟨239, by norm_num [Good]⟩,
    ⟨241, by norm_num [Good]⟩, ⟨251, by norm_num [Good]⟩, ⟨257, by norm_num [Good]⟩, ⟨263, by norm_num [Good]⟩, ⟨269, by norm_num [Good]⟩, ⟨271, by norm_num [Good]⟩,
    ⟨277, by norm_num [Good]⟩, ⟨281, by norm_num [Good]⟩, ⟨283, by norm_num [Good]⟩, ⟨293, by norm_num [Good]⟩, ⟨307, by norm_num [Good]⟩, ⟨311, by norm_num [Good]⟩,
    ⟨313, by norm_num [Good]⟩, ⟨317, by norm_num [Good]⟩, ⟨331, by norm_num [Good]⟩, ⟨337, by norm_num [Good]⟩, ⟨347, by norm_num [Good]⟩, ⟨349, by norm_num [Good]⟩,
    ⟨353, by norm_num [Good]⟩, ⟨359, by norm_num [Good]⟩, ⟨367, by norm_num [Good]⟩, ⟨373, by norm_num [Good]⟩, ⟨379, by norm_num [Good]⟩, ⟨383, by norm_num [Good]⟩,
    ⟨389, by norm_num [Good]⟩, ⟨397, by norm_num [Good]⟩, ⟨401, by norm_num [Good]⟩, ⟨409, by norm_num [Good]⟩, ⟨419, by norm_num [Good]⟩, ⟨421, by norm_num [Good]⟩,
    ⟨431, by norm_num [Good]⟩, ⟨433, by norm_num [Good]⟩, ⟨439, by norm_num [Good]⟩, ⟨443, by norm_num [Good]⟩, ⟨449, by norm_num [Good]⟩, ⟨457, by norm_num [Good]⟩,
    ⟨461, by norm_num [Good]⟩, ⟨463, by norm_num [Good]⟩, ⟨467, by norm_num [Good]⟩, ⟨479, by norm_num [Good]⟩, ⟨487, by norm_num [Good]⟩, ⟨491, by norm_num [Good]⟩,
    ⟨499, by norm_num [Good]⟩, ⟨503, by norm_num [Good]⟩, ⟨509, by norm_num [Good]⟩, ⟨521, by norm_num [Good]⟩, ⟨523, by norm_num [Good]⟩, ⟨541, by norm_num [Good]⟩,
    ⟨547, by norm_num [Good]⟩, ⟨557, by norm_num [Good]⟩, ⟨563, by norm_num [Good]⟩, ⟨569, by norm_num [Good]⟩, ⟨571, by norm_num [Good]⟩, ⟨577, by norm_num [Good]⟩,
    ⟨587, by norm_num [Good]⟩, ⟨593, by norm_num [Good]⟩, ⟨599, by norm_num [Good]⟩, ⟨601, by norm_num [Good]⟩, ⟨607, by norm_num [Good]⟩, ⟨613, by norm_num [Good]⟩,
    ⟨617, by norm_num [Good]⟩, ⟨619, by norm_num [Good]⟩, ⟨631, by norm_num [Good]⟩, ⟨641, by norm_num [Good]⟩, ⟨643, by norm_num [Good]⟩, ⟨647, by norm_num [Good]⟩,
    ⟨653, by norm_num [Good]⟩, ⟨659, by norm_num [Good]⟩, ⟨661, by norm_num [Good]⟩, ⟨673, by norm_num [Good]⟩, ⟨677, by norm_num [Good]⟩, ⟨683, by norm_num [Good]⟩,
    ⟨691, by norm_num [Good]⟩, ⟨701, by norm_num [Good]⟩, ⟨709, by norm_num [Good]⟩, ⟨719, by norm_num [Good]⟩, ⟨727, by norm_num [Good]⟩, ⟨733, by norm_num [Good]⟩,
    ⟨739, by norm_num [Good]⟩, ⟨743, by norm_num [Good]⟩, ⟨751, by norm_num [Good]⟩, ⟨757, by norm_num [Good]⟩, ⟨761, by norm_num [Good]⟩, ⟨769, by norm_num [Good]⟩,
    ⟨773, by norm_num [Good]⟩, ⟨787, by norm_num [Good]⟩, ⟨797, by norm_num [Good]⟩, ⟨809, by norm_num [Good]⟩, ⟨811, by norm_num [Good]⟩, ⟨821, by norm_num [Good]⟩,
    ⟨823, by norm_num [Good]⟩, ⟨827, by norm_num [Good]⟩, ⟨829, by norm_num [Good]⟩, ⟨839, by norm_num [Good]⟩, ⟨853, by norm_num [Good]⟩, ⟨857, by norm_num [Good]⟩,
    ⟨859, by norm_num [Good]⟩, ⟨863, by norm_num [Good]⟩, ⟨877, by norm_num [Good]⟩, ⟨881, by norm_num [Good]⟩, ⟨883, by norm_num [Good]⟩, ⟨887, by norm_num [Good]⟩,
    ⟨907, by norm_num [Good]⟩, ⟨911, by norm_num [Good]⟩, ⟨919, by norm_num [Good]⟩, ⟨929, by norm_num [Good]⟩, ⟨937, by norm_num [Good]⟩, ⟨941, by norm_num [Good]⟩,
    ⟨947, by norm_num [Good]⟩, ⟨953, by norm_num [Good]⟩, ⟨967, by norm_num [Good]⟩, ⟨971, by norm_num [Good]⟩, ⟨977, by norm_num [Good]⟩, ⟨983, by norm_num [Good]⟩,
    ⟨991, by norm_num [Good]⟩, ⟨997, by norm_num [Good]⟩, ⟨1009, by norm_num [Good]⟩, ⟨1013, by norm_num [Good]⟩, ⟨1019, by norm_num [Good]⟩, ⟨1021, by norm_num [Good]⟩,
    ⟨1031, by norm_num [Good]⟩, ⟨1033, by norm_num [Good]⟩, ⟨1039, by norm_num [Good]⟩, ⟨1049, by norm_num [Good]⟩, ⟨1051, by norm_num [Good]⟩, ⟨1061, by norm_num [Good]⟩,
    ⟨1063, by norm_num [Good]⟩, ⟨1069, by norm_num [Good]⟩, ⟨1087, by norm_num [Good]⟩, ⟨1091, by norm_num [Good]⟩, ⟨1093, by norm_num [Good]⟩, ⟨1097, by norm_num [Good]⟩,
    ⟨1103, by norm_num [Good]⟩, ⟨1109, by norm_num [Good]⟩, ⟨1117, by norm_num [Good]⟩, ⟨1123, by norm_num [Good]⟩, ⟨1129, by norm_num [Good]⟩, ⟨1151, by norm_num [Good]⟩,
    ⟨1153, by norm_num [Good]⟩, ⟨1163, by norm_num [Good]⟩, ⟨1171, by norm_num [Good]⟩, ⟨1181, by norm_num [Good]⟩, ⟨1187, by norm_num [Good]⟩, ⟨1193, by norm_num [Good]⟩,
    ⟨1201, by norm_num [Good]⟩, ⟨1213, by norm_num [Good]⟩, ⟨1217, by norm_num [Good]⟩, ⟨1223, by norm_num [Good]⟩, ⟨1229, by norm_num [Good]⟩, ⟨1231, by norm_num [Good]⟩,
    ⟨1237, by norm_num [Good]⟩, ⟨1249, by norm_num [Good]⟩, ⟨1259, by norm_num [Good]⟩, ⟨1277, by norm_num [Good]⟩, ⟨1279, by norm_num [Good]⟩, ⟨1283, by norm_num [Good]⟩,
    ⟨1289, by norm_num [Good]⟩, ⟨1291, by norm_num [Good]⟩, ⟨1297, by norm_num [Good]⟩, ⟨1301, by norm_num [Good]⟩, ⟨1303, by norm_num [Good]⟩, ⟨1307, by norm_num [Good]⟩,
    ⟨1319, by norm_num [Good]⟩, ⟨1321, by norm_num [Good]⟩, ⟨1327, by norm_num [Good]⟩, ⟨1361, by norm_num [Good]⟩, ⟨1367, by norm_num [Good]⟩, ⟨1373, by norm_num [Good]⟩,
    ⟨1381, by norm_num [Good]⟩, ⟨1399, by norm_num [Good]⟩, ⟨1409, by norm_num [Good]⟩, ⟨1423, by norm_num [Good]⟩, ⟨1427, by norm_num [Good]⟩, ⟨1429, by norm_num [Good]⟩,
    ⟨1433, by norm_num [Good]⟩, ⟨1439, by norm_num [Good]⟩, ⟨1447, by norm_num [Good]⟩, ⟨1451, by norm_num [Good]⟩, ⟨1453, by norm_num [Good]⟩, ⟨1459, by norm_num [Good]⟩,
    ⟨1471, by norm_num [Good]⟩, ⟨1481, by norm_num [Good]⟩, ⟨1483, by norm_num [Good]⟩, ⟨1487, by norm_num [Good]⟩, ⟨1489, by norm_num [Good]⟩, ⟨1493, by norm_num [Good]⟩,
    ⟨1499, by norm_num [Good]⟩, ⟨1511, by norm_num [Good]⟩, ⟨1523, by norm_num [Good]⟩, ⟨1531, by norm_num [Good]⟩, ⟨1543, by norm_num [Good]⟩, ⟨1549, by norm_num [Good]⟩,
    ⟨1553, by norm_num [Good]⟩, ⟨1559, by norm_num [Good]⟩, ⟨1567, by norm_num [Good]⟩, ⟨1571, by norm_num [Good]⟩, ⟨1579, by norm_num [Good]⟩, ⟨1583, by norm_num [Good]⟩,
    ⟨1597, by norm_num [Good]⟩
  ]

private def packed (l : List ℕ) : ℕ := l.foldr (fun q r => 2 ^ q ||| r) 0

private theorem packed_iff (l : List ℕ) (q : ℕ) :
    (packed l).testBit q = true ↔ q ∈ l := by
  induction l with
  | nil => simp [packed]
  | cons h t ih =>
    change (2 ^ h ||| packed t).testBit q = true ↔ q ∈ h :: t
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    tauto

private theorem packed_pool : packed (goodPrimes.map Subtype.val) = storedPrimes := by
  decide +kernel

private theorem stored_good {q : ℕ} (hit : storedPrimes.testBit q = true) : Good q := by
  rw [← packed_pool] at hit
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ((packed_iff _ _).mp hit)
  exact p.property

private def evenWitness : ℕ → Array ℕ
  | 0 => #[
      3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3,
      3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5,
      7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 19, 17, 17,
      19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 17, 19, 3, 3, 5, 7
    ]
  | 1 => #[
      3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 17,
      19, 3, 3, 5, 3, 3, 5, 7, 17, 17, 19, 3, 5, 7, 29, 29,
      31, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 17, 19, 3,
      5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3
    ]
  | 2 => #[
      5, 7, 29, 17, 3, 5, 7, 19, 41, 29, 31, 3, 5, 3, 3, 5,
      3, 5, 7, 19, 17, 17, 19, 3, 5, 7, 3, 5, 7, 29, 17, 3,
      3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3,
      5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 31, 3, 5
    ]
  | 3 => #[
      7, 17, 19, 3, 3, 5, 7, 29, 31, 3, 3, 5, 7, 3, 5, 3,
      5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 19, 17,
      17, 3, 5, 7, 31, 3, 5, 3, 5, 7, 37, 3, 5, 3, 5, 7,
      3, 5, 7, 19, 17, 19, 3, 3, 5, 7, 29, 31, 37, 17, 17, 19
    ]
  | 4 => #[
      3, 5, 7, 3, 5, 7, 47, 17, 3, 5, 7, 3, 5, 7, 3, 3,
      5, 7, 3, 5, 7, 17, 17, 3, 5, 7, 3, 5, 7, 3, 3, 5,
      7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 29, 17, 19, 3, 5, 7,
      41, 29, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 17
    ]
  | 5 => #[
      19, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 19,
      3, 5, 7, 19, 3, 5, 7, 17, 19, 3, 5, 7, 19, 3, 5, 7,
      3, 5, 7, 3, 5, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5,
      7, 19, 3, 5, 3, 5, 7, 31, 41, 17, 19, 3, 5, 7, 53, 29
    ]
  | 6 => #[
      3, 5, 7, 19, 47, 37, 3, 3, 5, 7, 47, 53, 3, 3, 5, 3,
      3, 5, 7, 17, 17, 3, 5, 7, 19, 29, 29, 31, 3, 5, 3, 3,
      5, 3, 5, 7, 19, 17, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7,
      19, 17, 17, 19, 17, 19, 31, 3, 5, 3, 5, 7, 37, 3, 5, 7
    ]
  | 7 => #[
      17, 19, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5,
      7, 43, 17, 19, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7,
      73, 3, 5, 7, 3, 5, 7, 29, 17, 19, 3, 5, 3, 5, 7, 3,
      3, 5, 7, 17, 19, 3, 3, 5, 7, 3, 5, 7, 17, 17, 3, 3
    ]
  | 8 => #[
      5, 7, 29, 29, 3, 3, 5, 7, 3, 5, 7, 17, 17, 19, 53, 17,
      19, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31,
      3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 17, 19, 41, 17, 19, 41,
      29, 3, 3, 5, 7, 53, 41, 3, 5, 7, 19, 3, 5, 7, 17, 19
    ]
  | 9 => #[
      3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 19, 43,
      3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17,
      17, 19, 3, 5, 7, 29, 29, 3, 5, 7, 19, 41, 41, 37, 17, 19,
      3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3
    ]
  | 10 => #[
      5, 7, 19, 17, 17, 3, 3, 5, 7, 3, 5, 7, 17, 17, 19, 41,
      17, 19, 29, 29, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7,
      3, 5, 7, 61, 3, 5, 7, 17, 19, 67, 29, 17, 19, 3, 5, 7,
      41, 29, 3, 5, 7, 19, 47, 41, 43, 3, 5, 3, 3, 5, 3, 5
    ]
  | 11 => #[
      7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 17,
      19, 3, 5, 7, 29, 29, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3,
      5, 7, 19, 17, 19, 3, 5, 7, 31, 29, 31, 3, 5, 7, 43, 3,
      5, 7, 17, 19, 61, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7
    ]
  | _ => #[]

private def oddWitness : Array (ℕ × ℕ × ℕ) :=
  #[
      (0, 0, 0), (0, 0, 0), (3, 7, 19), (5, 7, 19), (0, 0, 0), (0, 0, 0), (3, 5, 29), (0, 0, 0), (3, 7, 31), (5, 7, 31), (0, 0, 0), (3, 7, 37), (0, 0, 0), (0, 0, 0),
      (3, 7, 43), (0, 0, 0), (0, 0, 0), (3, 19, 37), (3, 5, 53), (0, 0, 0), (0, 0, 0), (3, 5, 59), (0, 0, 0), (3, 7, 61), (3, 17, 53), (0, 0, 0), (0, 0, 0), (3, 5, 71),
      (0, 0, 0), (3, 7, 73), (0, 0, 0), (0, 0, 0), (3, 7, 79), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 5, 89), (0, 0, 0), (3, 19, 79), (3, 17, 83), (0, 0, 0), (3, 7, 97),
      (3, 5, 101), (0, 0, 0), (3, 7, 103), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 17, 107), (0, 0, 0), (3, 19, 109)
  ]

private def ValidEven (j i : ℕ) : Prop :=
  let a := (evenWitness j)[i]?.getD 0
  let e := 32 + 2 * (64 * j + i)
  let b := e - a
  storedPrimes.testBit a = true ∧ storedPrimes.testBit b = true ∧ a < b ∧ a + b = e

private instance (j i : ℕ) : Decidable (ValidEven j i) := by
  unfold ValidEven
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_0 : ∀ i : Fin 64, ValidEven 0 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_1 : ∀ i : Fin 64, ValidEven 1 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_2 : ∀ i : Fin 64, ValidEven 2 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_3 : ∀ i : Fin 64, ValidEven 3 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_4 : ∀ i : Fin 64, ValidEven 4 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_5 : ∀ i : Fin 64, ValidEven 5 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_6 : ∀ i : Fin 64, ValidEven 6 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_7 : ∀ i : Fin 64, ValidEven 7 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_8 : ∀ i : Fin 64, ValidEven 8 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_9 : ∀ i : Fin 64, ValidEven 9 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_10 : ∀ i : Fin 64, ValidEven 10 i.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem even_correct_11 : ∀ i : Fin 64, ValidEven 11 i.val := by
  decide +kernel
private theorem even_correct (j : Fin 12) (i : Fin 64) : ValidEven j.val i.val := by
  revert i
  fin_cases j
  · exact even_correct_0
  · exact even_correct_1
  · exact even_correct_2
  · exact even_correct_3
  · exact even_correct_4
  · exact even_correct_5
  · exact even_correct_6
  · exact even_correct_7
  · exact even_correct_8
  · exact even_correct_9
  · exact even_correct_10
  · exact even_correct_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem odd_correct : ∀ i : Fin 54,
    let p := 25 + 2 * i.val
    let (a, b, c) := oddWitness[i.val]?.getD (0, 0, 0)
    p.Prime → Good a ∧ Good b ∧ Good c ∧ a < b ∧ b < c ∧ a + b + c = p := by
  decide +kernel

private def checkLadder (last stop : ℕ) : List {x : ℕ // x.Prime} → Bool
  | [] => decide (stop ≤ last + 34)
  | a :: as => decide (a.val ≤ last + 35) && checkLadder a.val stop as

private theorem ladder_coverage (stop : ℕ) (as : List {x : ℕ // x.Prime}) (last x : ℕ)
    (test : checkLadder last stop as = true) (prime : last.Prime) (lower : last ≤ x) (upper : x ≤ stop) :
    ∃ q : ℕ, q.Prime ∧ q ≤ x ∧ x - q ≤ 34 := by
  induction as generalizing last with
  | nil =>
    have h : stop ≤ last + 34 := of_decide_eq_true test
    exact ⟨last, prime, lower, by omega⟩
  | cons a as ih =>
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at test
    by_cases next : a.val ≤ x
    · exact ih a.val test.2 a.property next
    · exact ⟨last, prime, lower, by have := test.1; omega⟩

private def smallLadder : List {x : ℕ // x.Prime} :=
  [
    ⟨131, by norm_num⟩, ⟨163, by norm_num⟩, ⟨197, by norm_num⟩, ⟨229, by norm_num⟩, ⟨263, by norm_num⟩, ⟨293, by norm_num⟩, ⟨317, by norm_num⟩,
    ⟨349, by norm_num⟩, ⟨383, by norm_num⟩, ⟨409, by norm_num⟩, ⟨443, by norm_num⟩, ⟨467, by norm_num⟩, ⟨499, by norm_num⟩, ⟨523, by norm_num⟩,
    ⟨557, by norm_num⟩, ⟨587, by norm_num⟩, ⟨619, by norm_num⟩, ⟨653, by norm_num⟩, ⟨683, by norm_num⟩, ⟨709, by norm_num⟩, ⟨743, by norm_num⟩,
    ⟨773, by norm_num⟩, ⟨797, by norm_num⟩, ⟨829, by norm_num⟩, ⟨863, by norm_num⟩, ⟨887, by norm_num⟩, ⟨919, by norm_num⟩, ⟨953, by norm_num⟩,
    ⟨983, by norm_num⟩, ⟨1013, by norm_num⟩, ⟨1039, by norm_num⟩, ⟨1069, by norm_num⟩, ⟨1103, by norm_num⟩, ⟨1129, by norm_num⟩, ⟨1163, by norm_num⟩,
    ⟨1193, by norm_num⟩, ⟨1223, by norm_num⟩, ⟨1249, by norm_num⟩, ⟨1283, by norm_num⟩, ⟨1307, by norm_num⟩, ⟨1327, by norm_num⟩, ⟨1361, by norm_num⟩,
    ⟨1381, by norm_num⟩, ⟨1409, by norm_num⟩, ⟨1439, by norm_num⟩, ⟨1471, by norm_num⟩, ⟨1499, by norm_num⟩, ⟨1531, by norm_num⟩, ⟨1559, by norm_num⟩,
    ⟨1583, by norm_num⟩, ⟨1613, by norm_num⟩, ⟨1637, by norm_num⟩, ⟨1669, by norm_num⟩, ⟨1699, by norm_num⟩, ⟨1733, by norm_num⟩, ⟨1759, by norm_num⟩,
    ⟨1789, by norm_num⟩, ⟨1823, by norm_num⟩, ⟨1847, by norm_num⟩, ⟨1879, by norm_num⟩, ⟨1913, by norm_num⟩, ⟨1933, by norm_num⟩, ⟨1951, by norm_num⟩,
    ⟨1979, by norm_num⟩, ⟨2011, by norm_num⟩, ⟨2039, by norm_num⟩, ⟨2069, by norm_num⟩, ⟨2099, by norm_num⟩, ⟨2131, by norm_num⟩, ⟨2161, by norm_num⟩,
    ⟨2179, by norm_num⟩, ⟨2213, by norm_num⟩, ⟨2243, by norm_num⟩, ⟨2273, by norm_num⟩, ⟨2297, by norm_num⟩, ⟨2311, by norm_num⟩, ⟨2341, by norm_num⟩,
    ⟨2371, by norm_num⟩, ⟨2399, by norm_num⟩, ⟨2423, by norm_num⟩, ⟨2447, by norm_num⟩, ⟨2477, by norm_num⟩, ⟨2503, by norm_num⟩, ⟨2531, by norm_num⟩,
    ⟨2557, by norm_num⟩, ⟨2591, by norm_num⟩, ⟨2621, by norm_num⟩, ⟨2647, by norm_num⟩, ⟨2677, by norm_num⟩, ⟨2711, by norm_num⟩, ⟨2741, by norm_num⟩,
    ⟨2767, by norm_num⟩, ⟨2801, by norm_num⟩, ⟨2833, by norm_num⟩, ⟨2861, by norm_num⟩, ⟨2887, by norm_num⟩, ⟨2917, by norm_num⟩, ⟨2939, by norm_num⟩,
    ⟨2971, by norm_num⟩
  ]

private theorem small_gap {x : ℕ} (hl : 101 ≤ x) (hu : x ≤ 2984) :
    ∃ q : ℕ, q.Prime ∧ q ≤ x ∧ x - q ≤ 34 :=
  ladder_coverage 2984 smallLadder 101 x (by decide +kernel) (by decide) hl hu

private theorem even_pair (e : ℕ) (hlo : 32 ≤ e) (hhi : e ≤ 1508) (he : e % 2 = 0) :
    ∃ a b : ℕ, Good a ∧ Good b ∧ a < b ∧ a + b = e := by
  let z := (e - 32) / 2
  let j : Fin 12 := ⟨z / 64, by dsimp [z]; omega⟩
  let i : Fin 64 := ⟨z % 64, by omega⟩
  have ide : 32 + 2 * (64 * j.val + i.val) = e := by dsimp [i,j,z]; omega
  let a := (evenWitness j.val)[i.val]?.getD 0
  have proof := even_correct j i
  change storedPrimes.testBit a = true ∧
      storedPrimes.testBit (32 + 2 * (64 * j.val + i.val) - a) = true ∧
      a < 32 + 2 * (64 * j.val + i.val) - a ∧
      a + (32 + 2 * (64 * j.val + i.val) - a) = 32 + 2 * (64 * j.val + i.val) at proof
  rw [ide] at proof
  obtain ⟨ha, hb, ab, total⟩ := proof
  exact ⟨a, e-a, stored_good ha, stored_good hb, ab, total⟩

private theorem combine (n a b c : ℕ) (ha : Good a) (hb : Good b) (hc : Good c)
    (ab : a < b) (bc : b < c) (total : a + b + c = n) :
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = n ∧ ∀ q ∈ s, RecursivePrime q ∧ 2 < q := by
  have ac := ab.trans bc
  let s : Finset ℕ := {a, b, c}
  refine ⟨s, ?_, ?_, ?_⟩
  · simp [s, ab.ne, ac.ne, bc.ne]
  · rw [show s = insert a (insert b {c}) from rfl, Finset.sum_insert, Finset.sum_insert]
    · simpa only [Finset.sum_singleton, id_eq, ← add_assoc] using total
    · simp [bc.ne]
    · simp [ab.ne, ac.ne]
  · intro q hq
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨good_recursive ha, ha.2⟩
    · exact ⟨good_recursive hb, hb.2⟩
    · exact ⟨good_recursive hc, hc.2⟩

theorem OMA.solution : OMA.R_oeis_a397903_R1_H2_R1.H1 := by
  constructor
  · intro p hp hg ht
    have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    by_cases small : p < 133
    · let i : Fin 54 := ⟨(p - 25) / 2, by omega⟩
      have idp : 25 + 2 * i.val = p := by dsimp [i]; omega
      rcases hw : oddWitness[i.val]?.getD (0, 0, 0) with ⟨a, b, c⟩
      have h := odd_correct i
      simp only [idp, hw] at h
      obtain ⟨ha, hb, hc, ab, bc, total⟩ := h hp
      exact combine p a b c ha hb hc ab bc total
    · obtain ⟨q, hq, order, close⟩ := small_gap (x := p - 32) (by omega) (by omega)
      have qbig : 66 < q := by omega
      have qodd : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
      obtain ⟨a, b, ha, hb, ab, total⟩ := even_pair (p - q) (by omega) (by omega) (by omega)
      have accepted : Good q := ⟨⟨hq, by omega, by omega, by omega⟩, by omega⟩
      exact combine p a b q ha hb accepted ab (by omega) (by omega)
  · intro e hlo hhi he
    obtain ⟨a, b, ha, hb, ab, total⟩ := even_pair e hlo hhi he
    exact ⟨a, b, ha.2, ab, total, good_recursive ha, good_recursive hb⟩
