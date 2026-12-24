import OMAReductions.R_oeis_a393024_R1_H3_R1
import Mathlib.Data.List.GetD

-- Credit: @chaselario

private def seed : List ℕ := List.replicate 16 1

private def addBase (b : ℕ) (prev : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    addBase b prev j |||
      (if 3 ≤ j+1 ∧ b^(j+1) < 55530 then
        ((prev.getD j 0) <<< b^(j+1)) % 2^55530
      else 0)

private def cell (b : ℕ) (prev : List ℕ) (e : ℕ) : ℕ :=
  prev.getD e 0 ||| addBase b prev e

private def rows : ℕ → ℕ → List ℕ
  | 0, _ => seed
  | t+1, b => (List.range 16).map (cell b (rows t (b+1)))

private theorem addBase_sound (b e x : ℕ) (prev : List ℕ)
    (h : (addBase b prev e).testBit x = true) :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ e ∧ b^j ≤ x ∧
      (prev.getD (j-1) 0).testBit (x-b^j) = true := by
  induction e with
  | zero => simp [addBase] at h
  | succ e ih =>
    simp only [addBase, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · obtain ⟨j,hj,hje,hjx,hbit⟩ := ih h
      exact ⟨j,hj,by omega,hjx,hbit⟩
    · split at h
      next hj =>
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
          Bool.and_eq_true_iff, decide_eq_true_eq] at h
        exact ⟨e+1,hj.1,le_rfl,h.2.1,by simpa using h.2.2⟩
      next _ => simp at h

private theorem rows_get (t b e : ℕ) (he : e < 16) :
    (rows (t+1) b).getD e 0 = cell b (rows t (b+1)) e := by
  simp [rows, List.getD_eq_getElem?_getD, List.getElem?_range he]

private def Pack (b e x : ℕ) : Prop :=
  ∃ l : List (ℕ × ℕ), (∀ p ∈ l, b ≤ p.1 ∧ 3 ≤ p.2 ∧ p.2 ≤ e) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    (l.map (fun p => p.1 ^ p.2)).sum = x

private theorem rows_sound (t b e x : ℕ) (he : e < 16)
    (h : ((rows t b).getD e 0).testBit x = true) : Pack b e x := by
  induction t generalizing b e x with
  | zero =>
    simp only [rows, seed, List.getD_replicate 1 he,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst x
    exact ⟨[], by simp, by simp, by simp⟩
  | succ t ih =>
    rw [rows_get t b e he] at h
    simp only [cell, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with hk | hk
    · obtain ⟨l, hl, hp, hs⟩ := ih (b+1) e x he hk
      refine ⟨l, ?_, hp, hs⟩
      intro p hpl
      have hm := hl p hpl
      exact ⟨by omega, hm.2⟩
    · obtain ⟨j,hj,hje,hjx,hv⟩ := addBase_sound b e x (rows t (b+1)) hk
      obtain ⟨l,hl,hp,hs⟩ := ih (b+1) (j-1) (x-b^j) (by omega) hv
      refine ⟨(b,j)::l, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨le_rfl, hj, hje⟩
        · have hm := hl p hp'
          exact ⟨by omega, hm.2.1, by omega⟩
      · intro p hpl
        have hm := hl p hpl
        exact ⟨by omega, by omega⟩
      · simp only [List.map_cons, List.sum_cons, hs]
        omega

private def baseMask : ℕ := (rows 31 2).getD 15 0

private def computedMask : ℕ := (baseMask ||| (baseMask <<< 1)) % 2^55530

private def literalMask : ℕ := 0x3fffffffffffffffff7ffffffffffffffffe7ffbfffffffffefffff7fffffff7fbfff7fffffffbfffffffffffffffffdfffbf7fffffbffffcffffffdffff9ffffff3fffff1ffdffffffdfffdfffffffffffffffffffbfbfffeffffffffffedffffffffffffffe7fffffffffffffdfcfffffffffffff1fffff7ffffffffffbfffeffffffffffffffffffffffffffffffff7feffffffdbf7fff7fff3fff7ffedfffffffeffffdfefffffffffffffffffffffffffffffffffffffdffffdf7fffffffffffffffffffdffffbffffffffffffffff7ffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffeffffbfffffff3fffffff07fbfffffffffffffffffffffff7ffe7bfffff9fffffffffffffffffbfffbfeffeff7fffffff7fffffffdffffeffbffffeffffbfffffffefbbfffffffffffe7ffffff7fffdff7ffffffffffffffffeffffffff7fffffbdffffffffffffffffee3fffffff7ffffffffffffeffff3fffffffff7fffffffffdffffffeffffffdf7fffffffffbffffffffffffdffff37fffffcffff3fff7ffeffffffffffffffffffffbfffffffffffffefefdfffffbeffffefffffffffffffffffffffffff3ffffffffffeffbfff7fffffffffff7fbfffffffff7fdffffffffffffffffffffffffffffffdffffffffffffffbfffff7ffffffffffffe7fffffffffffffffdfffffff9fffffffb7ffffffffffffbffffffff7ff7c3fc7ffffffffffffffffffffffefbf7ffffffffffffffff37f3f7e3fffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffbff7bf7fffdfff3fffffffffffffffbdffffbfff7fffffffffffffffffbffffff7ffbfefffdfffdfffffffffffff3fffffdfffff7fffffdfffffffffffffffffffb7ffdfffffbfbfcfdffffe7feffffffdff3fff7ffffffffffcffffffffdffffcfe7ffffffffeffffffffffffffffffffffffffffffffff7fefffffffffffffffffdffffffff7ffffffffffbfffffffef7fffffffffff1fff6fffff9fff9ffffffffff7ff9fffffffffffffdfdfffffff3ffff7ffffffff3fffffffffffffbfff3ffffffefffffffffffeffffffffffffffbfbfffbffefdbf9fff7fffffffffcffe7fffffbfefdfbfefffdffffffffffffffffe6fffffffffff9e3ffffffffe7fff9fffffdfffffffffffffffffffffffffffdff7ffffdeffffffbfffbffffffffffffff7ffffffbfffffffffffff7f7f9ffff7fdffffff3ffdffffffffffffffffffdff7ffffffffdfffffffef7fff7fefffffffff3f6fffff7f7fdfffcfffffffbfffffdbffffbfffffbfffbdffffffffffffffffffffffbf7fffffffffffffffbfeffefffc7fffffffffffff7fffffffffff7ffffffbfffe7fffdfffffffffffffefbf7fff7fbfffffefffef7ffffff7ffffefffffffffffffffefffffffffffffffffffff7ff7ffffffdfffefff7fdfffffffffff7ffffffffffffffffffffe7ffffeffffffffffffc7fffeffffffbfff7fffffff3ffffffffffffffffffffffffffffff77ffffffffeffffffffffbffff7ffffffffdfffffffdffffffff73fffff3ffffffe3fdfffffdffeff7fffffffff7ffeffff8ffdffffffffffffffffffffffbfff0fffdfffffdffeffff7fbfffffffffff7ffffeffffffffdffffffffffffffffffdfedffbe7fffffeffffffffffffff7ffffffe7fbffffffffffffff7e7ffffffffffffeffffff7fbffffffffffdfffffdfff7fffbffffbffffff9ff67fff7fffffbfbfffbfffffffffffffffff7fffffffefff7ffffffffe3effffffffffffffdfffffffeffffefeff7fdfffffffffffffffefffffffffff7fbf7ffffffe7fffffffbfffdfffffffffffbfffffffff7fffffff9fffffdfffdf7fff9fffffdfbfff7fffbfff3ff67fffffffffffe7bffffe7fffff3fbfffffffffff3ffffffffffe3fdfff9fdff3fefffffffffffbffffffffbf7ffffbffffdf7fffffdeffffff9fbffffffffffeffff3fffffffffffff6efcffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffbfffffff7f7ffffbffffbfffffffefffffffdfffffffffb7f77ffffff7fffffff7ffffff7fffffbfffffffffffffffff7fffdf3fffffffbffffe7fffffffffffffff87ff7ffffff7ff3fffffffffffffffffffffffffdffff77fffffdfff7fffbffffdfffffffff9fffffffffe7ffffeffffffffffffc39fffffffffdfffffffff7fffffb7ef7ffbffffff3fffffdfffdffffdfffffffcf7ffffbfffbfffffdfffffffffffff7ffffffffffffffffffffff7fe7f1fbfffdffffffff9ffffff7fffffffbfffff7fffff7efffbfffffffe3fffffbfffffff3fffffcfffdffffff7ffff7fefffff3fffffffffffffffffffffdfff9fbffbffbfffffff7fffffffdfffffffffffffffffffffffffffffffffffffffff3ffffffff77fffffffffffdffffffffffefff7dffeff3fffffffffffffffffbf7e67ffffc7bfff7ffffffffffbffdfff7fff7ffffefffeffffbfbfffbfffffffffffdfffefdfff7fdfffffffffffffffffdf9ffffffff7ffffffbfffffffffffbffffff7ffffffffbfffffffbfffcfffffff7ffbfff7ffe7ff9fbeffdffeffffffffffffff7ffffffffffffffffffffffff7ffbffffffeffff7ffffffffffe7fffdffffffffdfffeffffffffffffffff7fe77ffffffffcffffffbfffcfff9fffffffffffffffeffffffffffffffffdffffffff3fffffdeffffbffffffffff9df3fffffff3ffdffffffff1fffffffdeffbf7f77ffffffffffffffdfffffffffffffefffff377fbfbfffffffffffffffff1fffffffbfff1ffffffe6fffffffffffffffffffffb7ffffdfffffffffff8fffb3ffffff7ffffffffbdffff7dffe7fffffffefffffffffffffdfbfefffffffffffffffbfff7ffffffe3effffffffffdffffffdffff71fffffffffffdffffffffffff7fff7fffff6ffedf7fffffffffffffffddffff7ffff9bffffffffffffe7fffdf7fffdfffffb7ff7fffffffffff7fdfffffffffbffffcf7ffff3fffdfffff7ffffffffffffffffedf3fffefffffefdfffff7fffffffbffffff7ffff7f7ffffffeffffff7ffffffefedfffffffffefffffffffbfbfff7ffffedfbfb7dfcf7fffffffffffffffffffdfdfffffffffffffbf9fffb77fdfffffefffffffffffff1fffffbfffffdfffffffefffffffffffffffffff3fbdfffeffffffdfff7ff7fffffe7fffeffffffffd9f3ffffffffffffffefffffffeffffffeff7fffffffffffffeffffffffffffffbff7fffeffff8fffffffffbff7fb7ffffffc7fbfdfcfffffff7fff3ffffffffb9ffffffff7ff3ffffffcffbf7fdfffffffdfffbffffffffffffffff7fffdffff7ffffffeffff7fffffffffffffffffff7ffffdffffffffffffffffffbffcfffffedfffffffbfdbfdfffffdfffffffbffeffeffffffffffffffffffffffdffffffefffcffffdf3fffffffffbfffffffffffdf7bb7ffefffbfeff7ffffffffff7fbfdefffffefbfbffffffffbffffffefffffffffffffffffffffffffffffffffffefffeff7fdffe7fefffffffbfffffffffffffffffbfffefff7ffffffff9efffbfffff87f9fff7ffffffff9fffffffffff3fffff7c7fffffffffffffffffffff7efffeffffffffffffffffffffffffdfffffff7fffffffeffffffbfeffffefeefffffffffffffbfeffbfffbffffffdffff7ffffffffffffdff6ffffffffffbfffeefffffffcfffffffffffffffff7cffffffff7edbffef7ffffffffffffffffe7f1fffffffffffffffffffbfffffffbffff7ffff7f3ffffcffffffffffffeffffefffeffffff8fffffffffbffcff7dffffffffe73fffffee7feffffffffffff73fbfffffffffffff7fbfffbfffff9ffffffffff7df1fff6fff8fee3fffffdfffffefffefffdffffffffffffffffb7f7fffffdf3f7ffffffdfe7fff6fffffffff9ffffffff7ffffffffffffbffeffff9fcef7ffffffffcfffffffff3fffffffffffffffffffffbfffefdfffbfffff7fbffffe6fbf9ffffffe7f9dff7ffffeffffbfbf77ffffbf7fffffffff877effbfffffffffffdf7eff7fdfbfff3fffffdfffffff7fffffdf3effefcfffefff3b7fffffffff7fffbfffedff7fffffffffdffffffef6fffffffbcffffffffffe1ffffffffbfbffff7ffffc7fffffffffffffffbffffe7fff9f3fffff9ffe3ffffffffffeffff87ffdfffef6fbbffffffffdfffbffefe7fbe7fffdfffffffbfdf3ffefffffff7ffff7fff7ffffffeffffffffffffffdfff7ffff8f7fff7fff7cc3ffff7feffff7f7ffdffffffffffffffffffffbfffffbffffffbffffffdfb7ffffffbffffffff7fffffffffffffff7ffffdf3fbffffefeffffffffffeffffeff7fffbfffffefdf3fbfffe7fffef7ffffff9feffffff7ddff3fffdffeffdfbeff3fffbfffffffffff0fffffff6fffffffff9fffffedffffffde37dffffffffffeff7ffffff7fffefbffffffffffffffffff9fff07dfffbfffcffffffffffffefffffffffef7fffffffffff77fb77fe7dfffefffdfffff7fbfcfefffffdfffffff7f7ffffffffff7ffcfffffed9ffffffffffffff63fbfffffff7fdf67ffffb7ffffbffffff7ffffffff1f7ffffffffd9fffffffdfffff7f7fffff9ffcfffffffefb7fffffffff7b3ffffffc7e7ffffeffffffff9fffff3ff7ffff9ffffffffefefffffffffffeffffff0fff87efffffffff7fbfc7ffffffffffffffffdfffffff1fffffffffff3f1fdffffe7e7fdf7effffdffffffff6ffffffffcffdfffffffefffffffffff7ffff7e7f7f7f7fbffbffffeffffeffff7fffff99fffffffff1ff3fffffffdfffffe7fffffffe7fffffffffffffbfffffcfdf9fbbfffffffffff79fbfffeffeffcfff7f7fff3ffe3fffff1ffffff6feffffff9f3fffffdfb7ffff3ffff67fefffffbfcfffff6c7ef7fe7fffffffffffffffffffffef9ffffffe7f3ffff3ffffffffff7fff6ffffe37feffffffffdffffeffff9f79ffeff7fefffdbbfeffffffff7ff3ffffffffffdfff7fffff3fffffdfffffbfffffefffdf9e7bf7ff9fe7ffdff7fffffffffff73fffff7f9f7fdefcfeffffbfffbf9fc3f7feffbffffffffeffe7fffffffcfc7e3fffffffffffffcfffdfffffffcfffffdf7f7fffff8fffffffffffff7ffdff7fff7ffeefffffffefffdffdbf1b9fdfffffff7ffffbf7fffffffff7ff3ffe7ffffffffffffb7fff1fdffffffffffefeff7ffef7ffffbffff7fffffcdf07fe7ef73dffffb7fb7fdfdfffdffeffe7ff9bffffdffe7f7fffffffefffffffeffffc7ff9feffffffffff8fbffffffffcdfffffefc71efffdffffffdfffffffff7fffb7bffffbfff7ffffeffffeff3f9ffb9bffffe7bfffe3ffffbfffffffdfbffffefffefffffee7ffdf9ffefffff9f8ffbfe7efbffeffffbffffffeffffffff7f7eff9fffffffffbfdf8f7ffeee3fffffbfdfffdfffff7fffffdfcf7fffdfffbb6e7ff87effdf8fdb9f9fffdfff3ffeffffffdfffffde3ffffffffffdff7e7ffd9fffbfffe3fc3ffffe7f7ffffffffeff7fcffffdf30ffbf77fffff7fe7ffbff3bfffffffefbffbfb9ffffffffe1bbfff7fffeffdfe1fbfffefffffffef7e7f7f9ff73fefff1fbfffde7ffeffff9f3fffefcfff87ff3fffffbfffffffff6fffb3ef7cfeffffbffff71eff3fbffffffeffdfefff1fbfdfbffffffffefffe7e7fb7dff63f9efffffffffffffeffff9f3eff1ff7fff7b7bfffe7ffffbe7fffc7ffb77fff9fefffffe7beffbfdfffffffffffffffff1e3f3fffbfff7f0eee7e7effb7dfff3defff7f77ffff8dfffff7bfdf7fcfcffffeff3fff7f9fffc1effffeefbffdfcdfffefffbfbffeef7ffbffffffcfffffffff1fedbfbfff7ffefffffe7fffdfffffffffffc3ffffdffffffffc1fff7ff3fff77c3fff1e3fffbfefe3fe7f37efffdffffffffb7ffe1ffffffffffffef63fff9e37f7ffbffff3feffcc6f7f3ffeffff7fbff7f87ed9d9fffffffbff7dfff7ffdefcffffffffe7fdb7fbf6fffffe3efdfefeffff3fffffbfbffffe7ccfffbfff1f1ff7ffbffdf7ffffdf7fff7fffb7bffff3fffbffdfdfff1ffeff9f7fbef77ffffdb7fbffbfff9fffffff9fbffe7ffeffff3fb73fb79fffdfffffffffffffefc3feff99ff7ff7ceefefffffffefffdf1ff7ffb67f98db777ff3bfb7fff7c6f77ffeffff7fffcf0c3ffbfefff9ff9fffffffff9fdb1edfffdff7ff7f79fdbfdf9fffc67e3fffffffffef7e7fff8ff7ffbfeffcfdfffe1f77fffff737ffff37ffffff8efffeffffdfffefffffbfbffffffedfcdbf33b7dffffdff9f3f3f7fffffceff07bfff7ff3fcffeffeff7feff73f6fff3fbfff1cdfff7ffb9bbf7c6fcfffefdffeffffffffffffbf77fff7fc7fdfee1fffbf3739dfffdf7f7b7f77fe7fff1fbff71fffffbffeff7f7fff8fffff3e1ffffffffffedfffdf7f9b87f79f7ffe679fbfffe7bfbfcfeffff7ffb7fffffeffcfff8f873fbff79bf0ff677fffffff7efb3fff9fff7e1cce7f7eff87ffbf3c7fdb7fffbe1f8ff8feff9bffffffbffffedffeff1f9ffffffffff6eff6ff7e03feffffcfbefecf87dfffff1fc7ff3fff7fdfffcffffb7fdfffffefdfff8fb7fefffffff3bcffffffffffcfb7fe3fbfffffec7ffd9fbf77efffc3f67f77bf3ffeffceff639fb67fe7fffbffe3eef7ffffdefbf7fffef777f8ce7f7ffb6f1fb7bf1f83ffe63ec6dffe1dbffbf37fffbbffdfffff7f3ffffffdbf03f7ff77ff9effffffffee3ffe03be3feffffeef7f7f6f1ffeffcfbefe71be3f8fefff7fdfb7fe1fffffffffdefbff1fceffff7fbf77fe7ffc7e7f77bfffbf3fcfffff3fbe7ffedffefd8e0fbfe7fefbffffff6ffe7fcfdffefc1fec7fe666ffef6fbf7f9e06cf1ff3ff8fbdd9dfe71fe7dfbf3fe3dbf79fffdcff31bfef0e3f63fefff7fc7fffffffdf1e03dedb33fff0de1efe763fc7df7fde1e70fffe3fffbfce7f7fbfc73fdffffffffffe1e7fffc7ff77bfff3737ef6f0e7e76ffbf0fffcf6ffe31bf7ff7fedfdd9fffffb7f6fdff9f3b1fff3fdfdfdf1c7ffc7f7e30ffeffeff777fb6377ffffe7efc719e671fbb9ffb3e7fc7b7ffff1fff7c3ffff9ff0f3ffff7fc7fcefe3fdfffdbf7c3f6cfb3187fc767b6f77e3eff7ff0ff783eff7f6fff07bfff3edffffffeef3f9ffec7f6df87ff8f3fffffce1dffe7bfffc7678ff3df8fff7f367fcfffe79bf7f7c6dff7ffffdfffffdf9edffe7f80fffe1eefff77ff8fff7f3fdbcf7ffe3dd99878dfff1ddfdf7ff1c3f8ff9bff1fffff7fff33fcffefff7e0feeffffff1cf6c786dff70f0fc7fe3ffffecff703b3ff7bdfefff6f1f03cfb63fd8ffefffff3e7fffdbfecf9f9fff7f9bfeff3c7ffffff77fffcfb06f7ef33ffe1ffffc639bb67ff61fffffe1cefe7fffdefbf77ffcfffe7efeff07ef6f67bbffdf1b7bfffd879fff39bfdfefff619ffffcff3fffffcfbffbbe1bc6fcffedbfff1e3fff7f9ff6073eff37dbeecf361fef3ccff779bfdf7e3fe7ffcf070fd9b7bfbf6ff3ffff867efe3bb7dfffcf9fe7ff3dfcfe7f77d9b6077bfdc7ff3c3e3fff1ffcf9fe3fbfbffe7fffdfffef3f9fffdfdffe1f7dfffe6effefefff6f0786ff1bff7bffff801fff3fc7df8f0fffdfff98fbd8df7dcfff8fbc1bdeffb37c7fff1effdf7fc3f6df37dfffde0e7fbe3fcfc0e3c0787ce3fe3ff7ffce6671bf363f9fffd9fffff7fe7fdfffff63fdfe06ffc6ef36ff76ffe787ffcfe7ee7f3e3cf6dfdf3ffff3ffbfb7cfff9f1ffeffc0ffdffb061efc6f7fbbc6fffffbff7e37f31fffdffeff6c1e3fcfff9fe7cfe6def780fb9fff7fcf6781ff339feff3fc7ecccf3fdfffcff7f7b6ff731f06e787b7fe0e3bc3dff6e37e3fe7bdeffec7dfbfbe1ff3d9feff3ff73edff79f18e18787ffe7fffdff7e3ffe07f363ffff8f7ffcc6360fffff18fff3bec7ef7ff8dffff0df9edbe01f1cfffe3fe7ff7fff9e667f301ff7dbbf3dfe663fdfdf0cff0366f8f18efbbffb0efff7c7ffb7cfffffef7f36c6fffff7cffee1bff7f30f06f7f631ff1ec3f31fe0fffeffe7ff8f1b0cc7b3b61ef0fdfbff3e607fdfdfbf78cce67f3f9ffb7e7f3edff7b7ff6fff3ffcf83f0e1f3ffc67f8fe77b6f67f1f03feff7f7f1ffbfb7ffeffffbefe7c370f6ff9bfb01f3bfbf3ffb67fb73e1f0e1f67e6dff606fe7f7bfeffffb3fe3bc6ff7fffbfb0c6fcff77f3f666363e3f1f1e3eff83ef01feef7bbefffe3ff66e0f330cdfb38f9f77fff0ffbfe37f3e3f3f78ff3bffff31fefe633e3f86077f7fe33b3f1c1c3f1bfdffe3ff9e3737787fdf07ff39deff7bdedf876df9fe0fff6effff7f8cfff01bf71f83fb9f98ff1ef6f7ff3f30def700fbdf1b3767ffbffe3bfcd83fbc7c33c6f0df0fff7fbe7f1f7f3e667f3f9f8f07f8061ffe63fefef78e7e7873d8360f8f73dee0ff3dbe7e1fee7f7bfe79e63e31ff9f07fe7fffb3ff6f7bc0ff0c0e00dbff9f7fff7c3f3600ff3807fe7fc6361bfb1b1eec67b9bfff0c3feff71cff0ecf373fc7ff3c183f3ef71bdfc60dc63ef0361f7f37ff3187ff3b1fc33ffdfe3cdf33dfff1f3c370e36731f06ff07b7be1e3e0cdf8e3f38ffcf833ffbc3d83fbf8c77cfe6fe3e337e1fe71b1edf79e73e1f9f8e7f1e3ffe33b773ffe33f9df7c03f61df671c79b33e07ff38feff3f87e61e1e1b7f9c1f9bffe7c33fff1ddc77c006f7f31f3c3e003f1fe70d9c0feee1b60ec03f7f861f60ffc7ffffdb3fee77b31f73cf6fff3f06cef3f71c19e7f661c01e00cc1ffcffe0fff7c33f1f00f8778d9ef1ff6ffc3c607f1fc7303fc07e633e199bbe7f001fe63fff3bff0ffffe37301f01ff7f18061e3ffe7e1b0fe63ec376defe3f7fbe6f833fe6183f0f0efc37f38677f76cf30e1e7f383e19fc0eeee73607c61e7f8cef8e0f363bc7c33efe37bdb770d80fff0606663f3e1b1be6ff63f987be1e79bcf9867f70f6cf0f30d87fed83f71f60f80d87633e7efffbe03be77e03be1e631c1fe60f703bffcffb1c00f0373fdb1cdf181e0f7bfe1f8fec3ec0f6603f1b1f3c63801f781bffdf360cc7ff8077038fc31e1e7f1f3ef9c36018c03e0cc0fedf3fefe6cc333fe7c0730c063d8770001fff7d9e6e3f763b1b707fc7bfb639861b7c7fe6fc36067f1b37001e6f9e77367bc30ffe773e667f33031fe63e01b9ee1b8ffffe1830637fd83700dfcc3f77381f1f7e183e07f03f006e7ec7be0eff0c183fe31e3c00033fdb371bdf3e07373f0f03de183606631fc660c0c1be0ef33edf03de0efe060737c373181fcc37301b1f031c01be07f01b1860071fbe07b60c1b601f18fc0663331b03181fce3f601f07007e033607e33f36631f00fe3fc73e03031f06d833e733db031e07c03fe0fb07187f007e01e63818600607800ec63f1f761f07fc1807371b001807331ec03f37001e00f60c073630000601f00fc73e07601f0cce0607001b001e03831f033807781e01ce060001bb661f01f01fde0c1b761f00cc1803003b001803301f803f30181f033001830c30601f0f301fdb3e183e1f0f001f033303781e03001fc0fb007e07000000060003761f033007c63f03361f0f001e0033030718033007c03f0000060f3006000e03601f0e3007c61e0300180e0306001803061f06000786dc000007030001860c03619f000003861c03001807031b031803631b03000380db00601b070061860003619b07800386c603001806031b06c0036318c3000306c003600600007806600360060003180700031800180318030303

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask_eq : computedMask = literalMask := by
  decide +kernel

private theorem literal_sound (x : ℕ) (h : literalMask.testBit x = true) :
    ∃ (u : Fin 2) (l : List (ℕ × ℕ)), (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = x := by
  rw [← mask_eq] at h
  simp only [computedMask, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_shiftLeft, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
    decide_eq_true_eq] at h
  rcases h.2 with h | h
  · obtain ⟨l,hl,hp,hs⟩ := rows_sound 31 2 15 x (by decide) h
    exact ⟨0,l,fun p hp' => ⟨(hl p hp').1,(hl p hp').2.1⟩,hp,by simpa using hs⟩
  · obtain ⟨l,hl,hp,hs⟩ := rows_sound 31 2 15 (x-1) (by decide) h.2
    refine ⟨1,l,fun p hp' => ⟨(hl p hp').1,(hl p hp').2.1⟩,hp,?_⟩
    change 1 + (l.map (fun p => p.1 ^ p.2)).sum = x
    omega

private def unionBits : List ℕ → ℕ
  | [] => 0
  | a::l => a ||| unionBits l

private theorem unionBits_sound (l : List ℕ) (r : ℕ)
    (h : (unionBits l).testBit r = true) :
    ∃ a ∈ l, a.testBit r = true := by
  induction l with
  | nil => simp [unionBits] at h
  | cons a l ih =>
    simp only [unionBits, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨v,hv,hb⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem a hv, hb⟩

private def rowMask (q : ℕ) : ℕ :=
  unionBits ((List.range 22).map (fun h => literalMask >>> (h*(2*q-h))))

private def checked (q : ℕ) : Prop :=
  q < 3683 → rowMask q % 2^(2*q+1) = 2^(2*q+1)-1

private instance (q : ℕ) : Decidable (checked q) := by
  unfold checked
  infer_instance

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch0 : ∀ j : Fin 32, checked (64+32*0+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch1 : ∀ j : Fin 32, checked (64+32*1+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch2 : ∀ j : Fin 32, checked (64+32*2+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch3 : ∀ j : Fin 32, checked (64+32*3+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch4 : ∀ j : Fin 32, checked (64+32*4+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch5 : ∀ j : Fin 32, checked (64+32*5+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch6 : ∀ j : Fin 32, checked (64+32*6+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch7 : ∀ j : Fin 32, checked (64+32*7+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch8 : ∀ j : Fin 32, checked (64+32*8+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch9 : ∀ j : Fin 32, checked (64+32*9+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch10 : ∀ j : Fin 32, checked (64+32*10+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch11 : ∀ j : Fin 32, checked (64+32*11+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch12 : ∀ j : Fin 32, checked (64+32*12+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch13 : ∀ j : Fin 32, checked (64+32*13+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch14 : ∀ j : Fin 32, checked (64+32*14+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch15 : ∀ j : Fin 32, checked (64+32*15+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch16 : ∀ j : Fin 32, checked (64+32*16+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch17 : ∀ j : Fin 32, checked (64+32*17+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch18 : ∀ j : Fin 32, checked (64+32*18+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch19 : ∀ j : Fin 32, checked (64+32*19+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch20 : ∀ j : Fin 32, checked (64+32*20+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch21 : ∀ j : Fin 32, checked (64+32*21+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch22 : ∀ j : Fin 32, checked (64+32*22+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch23 : ∀ j : Fin 32, checked (64+32*23+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch24 : ∀ j : Fin 32, checked (64+32*24+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch25 : ∀ j : Fin 32, checked (64+32*25+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch26 : ∀ j : Fin 32, checked (64+32*26+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch27 : ∀ j : Fin 32, checked (64+32*27+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch28 : ∀ j : Fin 32, checked (64+32*28+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch29 : ∀ j : Fin 32, checked (64+32*29+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch30 : ∀ j : Fin 32, checked (64+32*30+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch31 : ∀ j : Fin 32, checked (64+32*31+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch32 : ∀ j : Fin 32, checked (64+32*32+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch33 : ∀ j : Fin 32, checked (64+32*33+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch34 : ∀ j : Fin 32, checked (64+32*34+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch35 : ∀ j : Fin 32, checked (64+32*35+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch36 : ∀ j : Fin 32, checked (64+32*36+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch37 : ∀ j : Fin 32, checked (64+32*37+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch38 : ∀ j : Fin 32, checked (64+32*38+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch39 : ∀ j : Fin 32, checked (64+32*39+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch40 : ∀ j : Fin 32, checked (64+32*40+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch41 : ∀ j : Fin 32, checked (64+32*41+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch42 : ∀ j : Fin 32, checked (64+32*42+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch43 : ∀ j : Fin 32, checked (64+32*43+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch44 : ∀ j : Fin 32, checked (64+32*44+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch45 : ∀ j : Fin 32, checked (64+32*45+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch46 : ∀ j : Fin 32, checked (64+32*46+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch47 : ∀ j : Fin 32, checked (64+32*47+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch48 : ∀ j : Fin 32, checked (64+32*48+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch49 : ∀ j : Fin 32, checked (64+32*49+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch50 : ∀ j : Fin 32, checked (64+32*50+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch51 : ∀ j : Fin 32, checked (64+32*51+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch52 : ∀ j : Fin 32, checked (64+32*52+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch53 : ∀ j : Fin 32, checked (64+32*53+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch54 : ∀ j : Fin 32, checked (64+32*54+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch55 : ∀ j : Fin 32, checked (64+32*55+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch56 : ∀ j : Fin 32, checked (64+32*56+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch57 : ∀ j : Fin 32, checked (64+32*57+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch58 : ∀ j : Fin 32, checked (64+32*58+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch59 : ∀ j : Fin 32, checked (64+32*59+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch60 : ∀ j : Fin 32, checked (64+32*60+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch61 : ∀ j : Fin 32, checked (64+32*61+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch62 : ∀ j : Fin 32, checked (64+32*62+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch63 : ∀ j : Fin 32, checked (64+32*63+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch64 : ∀ j : Fin 32, checked (64+32*64+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch65 : ∀ j : Fin 32, checked (64+32*65+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch66 : ∀ j : Fin 32, checked (64+32*66+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch67 : ∀ j : Fin 32, checked (64+32*67+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch68 : ∀ j : Fin 32, checked (64+32*68+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch69 : ∀ j : Fin 32, checked (64+32*69+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch70 : ∀ j : Fin 32, checked (64+32*70+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch71 : ∀ j : Fin 32, checked (64+32*71+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch72 : ∀ j : Fin 32, checked (64+32*72+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch73 : ∀ j : Fin 32, checked (64+32*73+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch74 : ∀ j : Fin 32, checked (64+32*74+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch75 : ∀ j : Fin 32, checked (64+32*75+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch76 : ∀ j : Fin 32, checked (64+32*76+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch77 : ∀ j : Fin 32, checked (64+32*77+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch78 : ∀ j : Fin 32, checked (64+32*78+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch79 : ∀ j : Fin 32, checked (64+32*79+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch80 : ∀ j : Fin 32, checked (64+32*80+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch81 : ∀ j : Fin 32, checked (64+32*81+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch82 : ∀ j : Fin 32, checked (64+32*82+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch83 : ∀ j : Fin 32, checked (64+32*83+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch84 : ∀ j : Fin 32, checked (64+32*84+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch85 : ∀ j : Fin 32, checked (64+32*85+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch86 : ∀ j : Fin 32, checked (64+32*86+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch87 : ∀ j : Fin 32, checked (64+32*87+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch88 : ∀ j : Fin 32, checked (64+32*88+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch89 : ∀ j : Fin 32, checked (64+32*89+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch90 : ∀ j : Fin 32, checked (64+32*90+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch91 : ∀ j : Fin 32, checked (64+32*91+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch92 : ∀ j : Fin 32, checked (64+32*92+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch93 : ∀ j : Fin 32, checked (64+32*93+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch94 : ∀ j : Fin 32, checked (64+32*94+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch95 : ∀ j : Fin 32, checked (64+32*95+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch96 : ∀ j : Fin 32, checked (64+32*96+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch97 : ∀ j : Fin 32, checked (64+32*97+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch98 : ∀ j : Fin 32, checked (64+32*98+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch99 : ∀ j : Fin 32, checked (64+32*99+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch100 : ∀ j : Fin 32, checked (64+32*100+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch101 : ∀ j : Fin 32, checked (64+32*101+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch102 : ∀ j : Fin 32, checked (64+32*102+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch103 : ∀ j : Fin 32, checked (64+32*103+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch104 : ∀ j : Fin 32, checked (64+32*104+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch105 : ∀ j : Fin 32, checked (64+32*105+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch106 : ∀ j : Fin 32, checked (64+32*106+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch107 : ∀ j : Fin 32, checked (64+32*107+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch108 : ∀ j : Fin 32, checked (64+32*108+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch109 : ∀ j : Fin 32, checked (64+32*109+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch110 : ∀ j : Fin 32, checked (64+32*110+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch111 : ∀ j : Fin 32, checked (64+32*111+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch112 : ∀ j : Fin 32, checked (64+32*112+j.val) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem batch113 : ∀ j : Fin 32, checked (64+32*113+j.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem all_checked (i : ℕ) (hi : i ≤ 113) (j : Fin 32) :
    checked (64+32*i+j.val) := by
  interval_cases i
  · exact batch0 j
  · exact batch1 j
  · exact batch2 j
  · exact batch3 j
  · exact batch4 j
  · exact batch5 j
  · exact batch6 j
  · exact batch7 j
  · exact batch8 j
  · exact batch9 j
  · exact batch10 j
  · exact batch11 j
  · exact batch12 j
  · exact batch13 j
  · exact batch14 j
  · exact batch15 j
  · exact batch16 j
  · exact batch17 j
  · exact batch18 j
  · exact batch19 j
  · exact batch20 j
  · exact batch21 j
  · exact batch22 j
  · exact batch23 j
  · exact batch24 j
  · exact batch25 j
  · exact batch26 j
  · exact batch27 j
  · exact batch28 j
  · exact batch29 j
  · exact batch30 j
  · exact batch31 j
  · exact batch32 j
  · exact batch33 j
  · exact batch34 j
  · exact batch35 j
  · exact batch36 j
  · exact batch37 j
  · exact batch38 j
  · exact batch39 j
  · exact batch40 j
  · exact batch41 j
  · exact batch42 j
  · exact batch43 j
  · exact batch44 j
  · exact batch45 j
  · exact batch46 j
  · exact batch47 j
  · exact batch48 j
  · exact batch49 j
  · exact batch50 j
  · exact batch51 j
  · exact batch52 j
  · exact batch53 j
  · exact batch54 j
  · exact batch55 j
  · exact batch56 j
  · exact batch57 j
  · exact batch58 j
  · exact batch59 j
  · exact batch60 j
  · exact batch61 j
  · exact batch62 j
  · exact batch63 j
  · exact batch64 j
  · exact batch65 j
  · exact batch66 j
  · exact batch67 j
  · exact batch68 j
  · exact batch69 j
  · exact batch70 j
  · exact batch71 j
  · exact batch72 j
  · exact batch73 j
  · exact batch74 j
  · exact batch75 j
  · exact batch76 j
  · exact batch77 j
  · exact batch78 j
  · exact batch79 j
  · exact batch80 j
  · exact batch81 j
  · exact batch82 j
  · exact batch83 j
  · exact batch84 j
  · exact batch85 j
  · exact batch86 j
  · exact batch87 j
  · exact batch88 j
  · exact batch89 j
  · exact batch90 j
  · exact batch91 j
  · exact batch92 j
  · exact batch93 j
  · exact batch94 j
  · exact batch95 j
  · exact batch96 j
  · exact batch97 j
  · exact batch98 j
  · exact batch99 j
  · exact batch100 j
  · exact batch101 j
  · exact batch102 j
  · exact batch103 j
  · exact batch104 j
  · exact batch105 j
  · exact batch106 j
  · exact batch107 j
  · exact batch108 j
  · exact batch109 j
  · exact batch110 j
  · exact batch111 j
  · exact batch112 j
  · exact batch113 j

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1.H1 := by
  intro q r hq hq' hr
  let j : Fin 32 := ⟨(q-64)%32, Nat.mod_lt _ (by decide)⟩
  have he : 64 + 32*((q-64)/32) + j.val = q := by
    dsimp [j]
    have hh := Nat.mod_add_div (q-64) 32
    omega
  have hc := all_checked ((q-64)/32) (by omega) j
  rw [he] at hc
  have hv := congrArg (fun n : ℕ => n.testBit r) (hc hq')
  have hr' : r < 2*q+1 := by omega
  have hbit : (rowMask q).testBit r = true := by
    simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hr'] using hv
  change (unionBits ((List.range 22).map (fun h =>
      literalMask >>> (h*(2*q-h))))).testBit r = true at hbit
  obtain ⟨a,ha,ha'⟩ := unionBits_sound _ r hbit
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ha
  have hh' := List.mem_range.mp hh
  have ht : literalMask.testBit (r + h*(2*q-h)) = true := by
    simpa only [Nat.testBit_shiftRight, Nat.add_comm] using ha'
  exact ⟨h, by omega, literal_sound _ ht⟩
