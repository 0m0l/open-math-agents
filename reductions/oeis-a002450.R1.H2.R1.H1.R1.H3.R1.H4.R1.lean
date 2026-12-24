import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H1.R1.H3.R1.H4`.

Lifting the 110 residue classes modulo `262144 = 2^18` by 6 additional 2-adic bits to
`16777216 = 2^24` eliminates 2,991 of the 7,040 lifted classes (`42.49%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 4,049
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H4_R1

open OMA.S_oeis_a002450 (collatz)

private def stepAffine (c d : ℕ) : ℕ × ℕ :=
  if d % 2 = 0 then (c / 2, d / 2) else (3 * c, 3 * d + 1)

private lemma collatz_stepAffine {c d q : ℕ} (hc : c % 2 = 0) :
    collatz (c * q + d) = (stepAffine c d).1 * q + (stepAffine c d).2 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = 2 * u := ⟨c / 2, by omega⟩
  have heq : 2 * u * q + d = 2 * (u * q) + d := by ring
  have hmod : (2 * u * q + d) % 2 = d % 2 := by rw [heq]; omega
  dsimp [collatz, stepAffine]
  rw [hmod]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd, if_pos hd]
    have h1 : 2 * u / 2 = u := by omega
    have h2 : (2 * u * q + d) / 2 = u * q + d / 2 := by rw [heq]; omega
    rw [h1, h2]
  · rw [if_neg hd, if_neg hd]
    ring

private def canDescendAux (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 then
      let p := stepAffine c d
      if p.1 < 16777216 && p.2 < r then true
      else canDescendAux r fuel p.1 p.2
    else false

private lemma canDescendAux_sound (r : ℕ) :
    ∀ (fuel c d q : ℕ),
    canDescendAux r fuel c d = true →
    ∃ s : ℕ, collatz^[s] (c * q + d) < 16777216 * q + r
  | 0, _, _, _, h => by simp [canDescendAux] at h
  | fuel + 1, c, d, q, h => by
    dsimp [canDescendAux] at h
    split_ifs at h with hc hcond
    · rw [Bool.and_eq_true] at hcond
      rcases hcond with ⟨h1, h2⟩
      have h1' : (stepAffine c d).1 < 16777216 := of_decide_eq_true h1
      have h2' : (stepAffine c d).2 < r := of_decide_eq_true h2
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, collatz_stepAffine hc]
      nlinarith
    · obtain ⟨s, hlt⟩ := canDescendAux_sound r fuel (stepAffine c d).1 (stepAffine c d).2 q h
      refine ⟨s + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatz_stepAffine hc]
      exact hlt

private def checkRowAux (idx r mask : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q0 =>
    (mask.testBit (idx * 64 + q0) || canDescendAux (r + 262144 * q0) 40 16777216 (r + 262144 * q0)) &&
    checkRowAux idx r mask n (q0 + 1)

private lemma checkRowAux_sound (idx r mask : ℕ) :
    ∀ (n q0 q : ℕ), q < n →
    checkRowAux idx r mask n q0 = true →
    mask.testBit (idx * 64 + (q0 + q)) = true ∨
      canDescendAux (r + 262144 * (q0 + q)) 40 16777216 (r + 262144 * (q0 + q)) = true
  | 0, _, q, hq, _ => by omega
  | n + 1, q0, q, hq, hok => by
    dsimp [checkRowAux] at hok
    rw [Bool.and_eq_true] at hok
    cases q with
    | zero =>
      rw [Nat.add_zero]
      exact Bool.or_eq_true _ _ |>.mp hok.1
    | succ q' =>
      have hrec := checkRowAux_sound idx r mask n (q0 + 1) q' (by omega) hok.2
      rwa [show q0 + 1 + q' = q0 + (q' + 1) by omega] at hrec

private def checkRow (idx r mask : ℕ) : Bool := checkRowAux idx r mask 64 0

private def checkBlk (orig : List ℕ) (mask : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => checkRow (orig.idxOf r) r mask && checkBlk orig mask rs

private lemma checkBlk_sound (orig : List ℕ) (mask : ℕ) :
    ∀ (rs : List ℕ) (r : ℕ), r ∈ rs →
    checkBlk orig mask rs = true →
    ∀ q < 64, mask.testBit (orig.idxOf r * 64 + q) = true ∨
      canDescendAux (r + 262144 * q) 40 16777216 (r + 262144 * q) = true
  | [], _, h, _, _, _ => by simp at h
  | x :: xs, r, h, hok, q, hq => by
    dsimp [checkBlk] at hok
    rw [Bool.and_eq_true] at hok
    rcases List.mem_cons.mp h with rfl | hxs
    · have hr := checkRowAux_sound (orig.idxOf r) r mask 64 0 q hq hok.1
      rwa [Nat.zero_add] at hr
    · exact checkBlk_sound orig mask xs r hxs hok.2 q hq

private def blk1 : List ℕ := [205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0xd7cdd5cf94df4dc79101958114118505019581141185059161416440656045048c282c880cac08a0228230a0b22032b041644065604504616df7ff7f7fff7fff71f5f37573e537d3ffdfffdb7dffdfdf37573e537d371f5f81141185059101956440656045046141e537d371f5f37573fbfffbfffb6fbffbedbeffefefffefffbe6eae7ca6fa6e3e61416440656045040450461416440656ff6df7ff7f7fff7fdfffdb7dffdfdffffa6e3ebe6eae7ca69b8faf9bab9f29be9be9b8faf9bab9f2ffedbeffefefffef95811411850591010a0b22032b0228230b22032b0228230a blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0xdfffdb7dffdfdfff46141644065604504df4dc7d7cdd5cf9ab9f29be9b8faf9b230a0b22032b0228d5cf94df4dc7d7cdffffdfffffffffffc08a08c282c880cac880cac08a08c282e9b8faf9bab9f29bfefefffefffedbef46141644065604501141185059101958df7ff7f7fff7fff60656045046141644cac08a08c282c88037573e537d371f5fffffffdffffffffffffffffffffffbffa6e3ebe6eae7ca6feffefefffefffedbffdb7dffdfdfffdf880cac08a08c282c7dffdfdfffdfffdbaf9bab9f29be9b8f9bab9f29be9b8faf0228230a0b22032bc7d7cdd5cf94df4d blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0xfffffffdffffffffb6fbffbfbfffbfff1850591019581141a08c282c880cac08045046141644065646141644065604501185059101958114fbfffb6fbffbfbfffdfffdfffdb7dffd7f7fff7fff6df7ff80cac08a08c282c8faf9bab9f29be9b8fffffffffffffffd30a0b22032b02282dc7d7cdd5cf94df4fb6fbffbfbfffbffffffffffffffffffca6fa6e3ebe6eae77cdd5cf94df4dc7dff7f7fff7fff6df7c880cac08a08c282fbffbfbfffbfffb6371f5f37573e537dae7ca6fa6e3ebe6ef4dc7d7cdd5cf94d59101958114118501416440656045046 blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0x282c880cac08a08c2b0228230a0b22032c880cac08a08c28f7f7fff7fff6df7f0228230a0b22032bfbfffb6fbffbfbff8a08c282c880cac0371f5f37573e537dffffefffffffffffcac08a08c282c8806440656045046141644065604504614194df4dc7d7cdd5cf0cac08a08c282c881850591019581141ab9f29be9b8faf9b73e537d371f5f375282c880cac08a08cfffffffeffffffff4dc7d7cdd5cf94df71f5f37573e537d37d371f5f37573e533ebe6eae7ca6fa6effffffefffffffff29be9b8faf9bab9f10195811411850596440656045046141 blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l4_split : ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211, 221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887, 237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511, 254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ) =
    (([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211] ++ [221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887]) ++ [237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511]) ++ [254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [205083..221211]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211] : List ℕ) →
  Nat.testBit 0xd7cdd5cf94df4dc79101958114118505019581141185059161416440656045048c282c880cac08a0228230a0b22032b041644065604504616df7ff7f7fff7fff71f5f37573e537d3ffdfffdb7dffdfdf37573e537d371f5f81141185059101956440656045046141e537d371f5f37573fbfffbfffb6fbffbedbeffefefffefffbe6eae7ca6fa6e3e61416440656045040450461416440656ff6df7ff7f7fff7fdfffdb7dffdfdffffa6e3ebe6eae7ca69b8faf9bab9f29be9be9b8faf9bab9f2ffedbeffefefffef95811411850591010a0b22032b0228230b22032b0228230a (([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [221215..237887]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887] : List ℕ) →
  Nat.testBit 0xdfffdb7dffdfdfff46141644065604504df4dc7d7cdd5cf9ab9f29be9b8faf9b230a0b22032b0228d5cf94df4dc7d7cdffffdfffffffffffc08a08c282c880cac880cac08a08c282e9b8faf9bab9f29bfefefffefffedbef46141644065604501141185059101958df7ff7f7fff7fff60656045046141644cac08a08c282c88037573e537d371f5fffffffdffffffffffffffffffffffbffa6e3ebe6eae7ca6feffefefffefffedbffdb7dffdfdfffdf880cac08a08c282c7dffdfdfffdfffdbaf9bab9f29be9b8f9bab9f29be9b8faf0228230a0b22032bc7d7cdd5cf94df4d (([221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [237895..254511]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511] : List ℕ) →
  Nat.testBit 0xfffffffdffffffffb6fbffbfbfffbfff1850591019581141a08c282c880cac08045046141644065646141644065604501185059101958114fbfffb6fbffbfbfffdfffdfffdb7dffd7f7fff7fff6df7ff80cac08a08c282c8faf9bab9f29be9b8fffffffffffffffd30a0b22032b02282dc7d7cdd5cf94df4fb6fbffbfbfffbffffffffffffffffffca6fa6e3ebe6eae77cdd5cf94df4dc7dff7f7fff7fff6df7c880cac08a08c282fbffbfbfffbfffb6371f5f37573e537dae7ca6fa6e3ebe6ef4dc7d7cdd5cf94d59101958114118501416440656045046 (([237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [254747..258075]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ) →
  Nat.testBit 0x282c880cac08a08c2b0228230a0b22032c880cac08a08c28f7f7fff7fff6df7f0228230a0b22032bfbfffb6fbffbfbff8a08c282c880cac0371f5f37573e537dffffefffffffffffcac08a08c282c8806440656045046141644065604504614194df4dc7d7cdd5cf0cac08a08c282c881850591019581141ab9f29be9b8faf9b73e537d371f5f375282c880cac08a08cfffffffeffffffff4dc7d7cdd5cf94df71f5f37573e537d37d371f5f37573e533ebe6eae7ca6fa6effffffefffffffff29be9b8faf9bab9f10195811411850596440656045046141 (([254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n hn hodd hr
  let r := n % 262144
  let q := n / 262144 % 64
  let t := n / 16777216
  have hq : q < 64 := Nat.mod_lt _ (by decide)
  have hnr : 16777216 * t + (r + 262144 * q) = n := by
    dsimp [r, q, t]
    have ha := Nat.div_add_mod n 262144
    have hb := Nat.div_add_mod (n / 262144) 64
    omega
  by_cases hb1 : r ∈ [205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211]
  · rcases checkBlk_sound blk1 0xd7cdd5cf94df4dc79101958114118505019581141185059161416440656045048c282c880cac08a0228230a0b22032b041644065604504616df7ff7f7fff7fff71f5f37573e537d3ffdfffdb7dffdfdf37573e537d371f5f81141185059101956440656045046141e537d371f5f37573fbfffbfffb6fbffbedbeffefefffefffbe6eae7ca6fa6e3e61416440656045040450461416440656ff6df7ff7f7fff7fdfffdb7dffdfdffffa6e3ebe6eae7ca69b8faf9bab9f29be9be9b8faf9bab9f2ffedbeffefefffef95811411850591010a0b22032b0228230b22032b0228230a blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887]
    · rcases checkBlk_sound blk2 0xdfffdb7dffdfdfff46141644065604504df4dc7d7cdd5cf9ab9f29be9b8faf9b230a0b22032b0228d5cf94df4dc7d7cdffffdfffffffffffc08a08c282c880cac880cac08a08c282e9b8faf9bab9f29bfefefffefffedbef46141644065604501141185059101958df7ff7f7fff7fff60656045046141644cac08a08c282c88037573e537d371f5fffffffdffffffffffffffffffffffbffa6e3ebe6eae7ca6feffefefffefffedbffdb7dffdfdfffdf880cac08a08c282c7dffdfdfffdfffdbaf9bab9f29be9b8f9bab9f29be9b8faf0228230a0b22032bc7d7cdd5cf94df4d blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511]
      · rcases checkBlk_sound blk3 0xfffffffdffffffffb6fbffbfbfffbfff1850591019581141a08c282c880cac08045046141644065646141644065604501185059101958114fbfffb6fbffbfbfffdfffdfffdb7dffd7f7fff7fff6df7ff80cac08a08c282c8faf9bab9f29be9b8fffffffffffffffd30a0b22032b02282dc7d7cdd5cf94df4fb6fbffbfbfffbffffffffffffffffffca6fa6e3ebe6eae77cdd5cf94df4dc7dff7f7fff7fff6df7c880cac08a08c282fbffbfbfffbfffb6371f5f37573e537dae7ca6fa6e3ebe6ef4dc7d7cdd5cf94d59101958114118501416440656045046 blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] := by
          have hmem : r ∈ ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211, 221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887, 237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511, 254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ) := hr
          rw [l4_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0x282c880cac08a08c2b0228230a0b22032c880cac08a08c28f7f7fff7fff6df7f0228230a0b22032bfbfffb6fbffbfbff8a08c282c880cac0371f5f37573e537dffffefffffffffffcac08a08c282c8806440656045046141644065604504614194df4dc7d7cdd5cf0cac08a08c282c881850591019581141ab9f29be9b8faf9b73e537d371f5f375282c880cac08a08cfffffffeffffffff4dc7d7cdd5cf94df71f5f37573e537d37d371f5f37573e533ebe6eae7ca6fa6effffffefffffffff29be9b8faf9bab9f10195811411850596440656045046141 blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H4_R1
