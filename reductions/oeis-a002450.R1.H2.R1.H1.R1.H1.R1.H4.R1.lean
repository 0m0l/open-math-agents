import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H4`.

Lifting the 106 residue classes modulo `262144 = 2^18` by 6 additional 2-adic bits to
`16777216 = 2^24` eliminates 2,846 of the 6,784 lifted classes (`41.95%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 3,938
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H4_R1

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

private def blk1 : List ℕ := [196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0x71f5f37573e537d3cf94df4dc7d7cdd508c282c880cac08ae7ca6fa6e3ebe6ea7573e537d371f5f36440656045046141c08a08c282c880cafbffffffffffffff40656045046141640cac08a08c282c88fa6e3ebe6eae7ca619581141185059102032b0228230a0b259101958114118509f29be9b8faf9babfffdb7dffdfdfffd0591019581141185f5f37573e537d371be6eae7ca6fa6e3efffffffffffffffffffbfffffffffffffeffffffffffffffedbeffefefffefff50591019581141188c282c880cac08a08faf9bab9f29be9bebe6eae7ca6fa6e3 blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0x6fa6e3ebe6eae7ca82c880cac08a08c2fffdb7dffdfdfffd65604504614164401141185059101958e7ca6fa6e3ebe6eaff6df7ff7f7fff7f60450461416440657cdd5cf94df4dc7ddd5cf94df4dc7d7c06560450461416448c282c880cac08a0be6eae7ca6fa6e3e45046141644065609581141185059101a6e3ebe6eae7ca6fffffffefffffffffc282c880cac08a08bab9f29be9b8faf9ffdfdfffdfffdb7d7cdd5cf94df4dc7dab9f29be9b8faf9b3ebe6eae7ca6fa6e8faf9bab9f29be9b37573e537d371f5ffa6e3ebe6eae7ca64614164406560450 blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x1f5f37573e537d379b8faf9bab9f29be16440656045046140195811411850591f7ff7f7fff7fff6db7dffdfdfffdfffd6045046141644065fedbeffefefffeff3ebe6eae7ca6fa6e5cf94df4dc7d7cddfdfffdfffdb7dffd461416440656045094df4dc7d7cdd5cf7fff6df7ff7f7fff9101958114118505ffffffffffffbfffdf4dc7d7cdd5cf94fffedbeffefefffeff7fff6df7ff7f7f0cac08a08c282c88d7cdd5cf94df4dc7ffffffffffff7fff537d371f5f37573e0b22032b0228230a46141644065604507573e537d371f5f3 blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0xcac08a08c282c880a0b22032b02282306560450461416440b22032b0228230ae537d371f5f37573c880cac08a08c28237d371f5f37573e5dffdfdfffdfffdb7185059101958114132b0228230a0b2200461416440656045dc7d7cdd5cf94df4ffefefffefffedbe71f5f37573e537d3ffffffffffffffffa6e3ebe6eae7ca6f8faf9bab9f29be9bb7dffdfdfffdfffd573e537d371f5f37fedbeffefefffeff7ca6fa6e3ebe6eaefefefffefffedbef371f5f37573e537d1958114118505910e3ebe6eae7ca6fa60656045046141644 blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l4_split : ([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055, 213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859, 216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791, 245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] : List ℕ) =
    (([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055] ++ [213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859]) ++ [216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791]) ++ [245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [196927..213055]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055] : List ℕ) →
  Nat.testBit 0x71f5f37573e537d3cf94df4dc7d7cdd508c282c880cac08ae7ca6fa6e3ebe6ea7573e537d371f5f36440656045046141c08a08c282c880cafbffffffffffffff40656045046141640cac08a08c282c88fa6e3ebe6eae7ca619581141185059102032b0228230a0b259101958114118509f29be9b8faf9babfffdb7dffdfdfffd0591019581141185f5f37573e537d371be6eae7ca6fa6e3efffffffffffffffffffbfffffffffffffeffffffffffffffedbeffefefffefff50591019581141188c282c880cac08a08faf9bab9f29be9bebe6eae7ca6fa6e3 (([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [213275..216859]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859] : List ℕ) →
  Nat.testBit 0x6fa6e3ebe6eae7ca82c880cac08a08c2fffdb7dffdfdfffd65604504614164401141185059101958e7ca6fa6e3ebe6eaff6df7ff7f7fff7f60450461416440657cdd5cf94df4dc7ddd5cf94df4dc7d7c06560450461416448c282c880cac08a0be6eae7ca6fa6e3e45046141644065609581141185059101a6e3ebe6eae7ca6fffffffefffffffffc282c880cac08a08bab9f29be9b8faf9ffdfdfffdfffdb7d7cdd5cf94df4dc7dab9f29be9b8faf9b3ebe6eae7ca6fa6e8faf9bab9f29be9b37573e537d371f5ffa6e3ebe6eae7ca64614164406560450 (([213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [216863..245791]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791] : List ℕ) →
  Nat.testBit 0x1f5f37573e537d379b8faf9bab9f29be16440656045046140195811411850591f7ff7f7fff7fff6db7dffdfdfffdfffd6045046141644065fedbeffefefffeff3ebe6eae7ca6fa6e5cf94df4dc7d7cddfdfffdfffdb7dffd461416440656045094df4dc7d7cdd5cf7fff6df7ff7f7fff9101958114118505ffffffffffffbfffdf4dc7d7cdd5cf94fffedbeffefefffeff7fff6df7ff7f7f0cac08a08c282c88d7cdd5cf94df4dc7ffffffffffff7fff537d371f5f37573e0b22032b0228230a46141644065604507573e537d371f5f3 (([216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 262144 ∈ [245807..249887]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] : List ℕ) →
  Nat.testBit 0xcac08a08c282c880a0b22032b02282306560450461416440b22032b0228230ae537d371f5f37573c880cac08a08c28237d371f5f37573e5dffdfdfffdfffdb7185059101958114132b0228230a0b2200461416440656045dc7d7cdd5cf94df4ffefefffefffedbe71f5f37573e537d3ffffffffffffffffa6e3ebe6eae7ca6f8faf9bab9f29be9bb7dffdfdfffdfffd573e537d371f5f37fedbeffefefffeff7ca6fa6e3ebe6eaefefefffefffedbef371f5f37573e537d1958114118505910e3ebe6eae7ca6fa60656045046141644 (([245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, OMA.S_oeis_a002450.collatz^[k] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  by_cases hb1 : r ∈ [196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055]
  · rcases checkBlk_sound blk1 0x71f5f37573e537d3cf94df4dc7d7cdd508c282c880cac08ae7ca6fa6e3ebe6ea7573e537d371f5f36440656045046141c08a08c282c880cafbffffffffffffff40656045046141640cac08a08c282c88fa6e3ebe6eae7ca619581141185059102032b0228230a0b259101958114118509f29be9b8faf9babfffdb7dffdfdfffd0591019581141185f5f37573e537d371be6eae7ca6fa6e3efffffffffffffffffffbfffffffffffffeffffffffffffffedbeffefefffefff50591019581141188c282c880cac08a08faf9bab9f29be9bebe6eae7ca6fa6e3 blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859]
    · rcases checkBlk_sound blk2 0x6fa6e3ebe6eae7ca82c880cac08a08c2fffdb7dffdfdfffd65604504614164401141185059101958e7ca6fa6e3ebe6eaff6df7ff7f7fff7f60450461416440657cdd5cf94df4dc7ddd5cf94df4dc7d7c06560450461416448c282c880cac08a0be6eae7ca6fa6e3e45046141644065609581141185059101a6e3ebe6eae7ca6fffffffefffffffffc282c880cac08a08bab9f29be9b8faf9ffdfdfffdfffdb7d7cdd5cf94df4dc7dab9f29be9b8faf9b3ebe6eae7ca6fa6e8faf9bab9f29be9b37573e537d371f5ffa6e3ebe6eae7ca64614164406560450 blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791]
      · rcases checkBlk_sound blk3 0x1f5f37573e537d379b8faf9bab9f29be16440656045046140195811411850591f7ff7f7fff7fff6db7dffdfdfffdfffd6045046141644065fedbeffefefffeff3ebe6eae7ca6fa6e5cf94df4dc7d7cddfdfffdfffdb7dffd461416440656045094df4dc7d7cdd5cf7fff6df7ff7f7fff9101958114118505ffffffffffffbfffdf4dc7d7cdd5cf94fffedbeffefefffeff7fff6df7ff7f7f0cac08a08c282c88d7cdd5cf94df4dc7ffffffffffff7fff537d371f5f37573e0b22032b0228230a46141644065604507573e537d371f5f3 blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] := by
          have hmem : r ∈ ([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055, 213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859, 216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427, 230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475, 232479, 232731, 232775, 233007, 233503, 245787, 245791, 245807, 245831, 246043, 246079, 246087, 246319, 246555, 246599, 246811, 246815, 247067, 247579, 247623, 247871, 248135, 248603, 248607, 248647, 248859, 248863, 249135, 249151, 249375, 249627, 249631, 249887] : List ℕ) := hr
          rw [l4_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0xcac08a08c282c880a0b22032b02282306560450461416440b22032b0228230ae537d371f5f37573c880cac08a08c28237d371f5f37573e5dffdfdfffdfffdb7185059101958114132b0228230a0b2200461416440656045dc7d7cdd5cf94df4ffefefffefffedbe71f5f37573e537d3ffffffffffffffffa6e3ebe6eae7ca6f8faf9bab9f29be9bb7dffdfdfffdfffd573e537d371f5f37fedbeffefefffeff7ca6fa6e3ebe6eaefefefffefffedbef371f5f37573e537d1958114118505910e3ebe6eae7ca6fa60656045046141644 blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 262144 * q) 40 16777216 (r + 262144 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H4_R1
