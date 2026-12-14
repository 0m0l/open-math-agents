import OMAReductions.R_oeis_a282226_R1

-- Step oeis-a282226.R1.H1: hypothesis H1 of reduction oeis-a282226.R1
-- Credit: @ACabrejas
-- H1 := ∀ n : ℕ, n ≤ 100 → 0 < n → ∃ m : ℕ, r m = n

private def sqrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then
      if hi * hi ≤ n then hi else lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then sqrtAux n fuel mid hi
      else sqrtAux n fuel lo mid

private def fastSqrt (n : ℕ) : ℕ := sqrtAux n (n + 1) 0 n

private def loopZW (R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, z, w, acc =>
    if w < z then acc
    else
      let s := z * z + w * w
      if s == R then
        if w == 0 then acc + 1
        else loopZW R fuel (z + 1) (w - 1) (acc + 1)
      else if s < R then
        loopZW R fuel (z + 1) w acc
      else
        if w == 0 then acc
        else loopZW R fuel z (w - 1) acc

private def countZW (R : ℕ) : ℕ :=
  let w0 := fastSqrt R
  loopZW R (w0 + 2) 0 w0 0

private def loopB (m x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, b, acc =>
    let y24 := b * b - x
    if y24 % 24 != 0 then
      loopB m x fuel (b + 1) acc
    else
      let y := y24 / 24
      let xy := x * x + y * y
      if m < xy then acc
      else loopB m x fuel (b + 1) (acc + countZW (m - xy))

private def loopA (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, a, acc =>
    let x := a * a
    if m < x * x then acc
    else
      loopA m fuel (a + 1) (acc + loopB m x (x + 24 * m + 2) a 0)

private def rEval (m : ℕ) : ℕ := loopA m (m + 2) 0 0

private lemma sqrtAux_spec (n fuel lo hi : ℕ)
    (hle : lo ≤ hi) (hhi : n < (hi + 1) * (hi + 1)) (hfuel : hi - lo ≤ fuel) :
    n < (sqrtAux n fuel lo hi + 1) * (sqrtAux n fuel lo hi + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have : lo = hi := by omega
    subst this
    simpa [sqrtAux] using hhi
  | succ fuel ih =>
    simp only [sqrtAux]
    split_ifs with h1 h2 h3
    · exact hhi
    · have : hi = lo ∨ hi = lo + 1 := by omega
      rcases this with rfl | rfl
      · exact hhi
      · omega
    · exact ih ((lo + hi) / 2) hi (by omega) hhi (by omega)
    · have hlt : n < ((lo + hi) / 2) * ((lo + hi) / 2) := Nat.lt_of_not_ge h3
      have hle' : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ ((lo + hi) / 2 + 1) * ((lo + hi) / 2 + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      exact ih lo ((lo + hi) / 2) (by omega) (by omega) (by omega)

private lemma fastSqrt_spec (n : ℕ) : n < (fastSqrt n + 1) * (fastSqrt n + 1) :=
  sqrtAux_spec n (n + 1) 0 n (Nat.zero_le n) (by nlinarith) (by omega)

private def S_zw (R z w : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc z w ×ˢ Finset.Icc z w).filter (fun p => p.1 ≤ p.2 ∧ p.1 * p.1 + p.2 * p.2 = R)

private lemma S_zw_empty_of_lt {R z w : ℕ} (h : w < z) : S_zw R z w = ∅ := by
  simp [S_zw, Finset.Icc_eq_empty_of_lt h]

private lemma S_zw_eq_sum_step {R z w : ℕ} (hzw : z ≤ w) (heq : z * z + w * w = R) (hw : 0 < w) :
    S_zw R z w = insert (z, w) (S_zw R (z + 1) (w - 1)) ∧ (z, w) ∉ S_zw R (z + 1) (w - 1) := by
  constructor
  · ext ⟨z', w'⟩
    simp only [S_zw, Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩
      by_cases hzz : z' = z ∧ w' = w
      · exact Or.inl hzz
      · right
        have hz_ne : z' ≠ z := by
          intro h; apply hzz; refine ⟨h, ?_⟩
          have : w' * w' = w * w := by subst h; omega
          nlinarith
        have hw_ne : w' ≠ w := by
          intro h; apply hzz; refine ⟨?_, h⟩
          have : z' * z' = z * z := by subst h; omega
          nlinarith
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hle, hsq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩)
      · exact ⟨⟨⟨le_rfl, hzw⟩, ⟨hzw, le_rfl⟩⟩, hzw, heq⟩
      · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hle, hsq⟩
  · simp only [S_zw, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

private lemma S_zw_zero_zero (R : ℕ) (hR : 0 = R) : (S_zw R 0 0).card = 1 := by
  subst hR
  have : S_zw 0 0 0 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp [S_zw]
    omega
  rw [this, Finset.card_singleton]

private lemma S_zw_lt_step {R z w : ℕ} (hlt : z * z + w * w < R) :
    S_zw R z w = S_zw R (z + 1) w := by
  ext ⟨z', w'⟩
  simp only [S_zw, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩
    have hz_ne : z' ≠ z := by
      intro h; subst h
      have : w * w < w' * w' := by omega
      nlinarith
    exact ⟨⟨⟨by omega, hz2⟩, ⟨by omega, hw2⟩⟩, hle, hsq⟩
  · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩
    exact ⟨⟨⟨by omega, hz2⟩, ⟨by omega, hw2⟩⟩, hle, hsq⟩

private lemma S_zw_gt_step {R z w : ℕ} (hgt : R < z * z + w * w) (hw : 0 < w) :
    S_zw R z w = S_zw R z (w - 1) := by
  ext ⟨z', w'⟩
  simp only [S_zw, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩
    have hw_ne : w' ≠ w := by
      intro h; subst h
      have : z' * z' < z * z := by omega
      nlinarith
    exact ⟨⟨⟨hz1, by omega⟩, ⟨hw1, by omega⟩⟩, hle, hsq⟩
  · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hsq⟩
    exact ⟨⟨⟨hz1, by omega⟩, ⟨hw1, by omega⟩⟩, hle, hsq⟩

private lemma loopZW_spec (R fuel z w acc : ℕ) (hfuel : w + 1 - z ≤ fuel) :
    loopZW R fuel z w acc = acc + (S_zw R z w).card := by
  induction fuel generalizing z w acc with
  | zero =>
    have hlt : w < z := by omega
    simp [loopZW, S_zw_empty_of_lt hlt]
  | succ fuel ih =>
    simp only [loopZW]
    split_ifs with hlt heq hw0 hlt2 hw0'
    · simp [S_zw_empty_of_lt hlt]
    · have hzw : z ≤ w := Nat.le_of_not_lt hlt
      have hw : w = 0 := beq_iff_eq.mp hw0
      subst hw
      have hz : z = 0 := by omega
      subst hz
      have hR : 0 = R := by simpa using beq_iff_eq.mp heq
      rw [S_zw_zero_zero R hR]
    · have hzw : z ≤ w := Nat.le_of_not_lt hlt
      have hw : 0 < w := Nat.pos_of_ne_zero (fun h => by subst h; simp at hw0)
      have hR : z * z + w * w = R := beq_iff_eq.mp heq
      obtain ⟨hset, hnot⟩ := S_zw_eq_sum_step hzw hR hw
      rw [hset, Finset.card_insert_of_notMem hnot, ih (z + 1) (w - 1) (acc + 1) (by omega)]
      omega
    · rw [S_zw_lt_step hlt2, ih (z + 1) w acc (by omega)]
    · have hzw : z ≤ w := Nat.le_of_not_lt hlt
      have hw : w = 0 := beq_iff_eq.mp hw0'
      subst hw
      have hz : z = 0 := by omega
      subst hz
      have h1 : 0 * 0 + 0 * 0 ≠ R := by simpa using heq
      have h2 : ¬ (0 * 0 + 0 * 0 < R) := hlt2
      omega
    · have hzw : z ≤ w := Nat.le_of_not_lt hlt
      have hw : 0 < w := Nat.pos_of_ne_zero (fun h => by subst h; simp at hw0')
      have h1 : z * z + w * w ≠ R := by simpa using heq
      have hgt : R < z * z + w * w := by omega
      rw [S_zw_gt_step hgt hw, ih z (w - 1) acc (by omega)]

private lemma nat_le_sq (n : ℕ) : n ≤ n * n := by
  cases n <;> simp [Nat.succ_mul]

private lemma countZW_spec (R : ℕ) :
    countZW R = ((Finset.Icc 0 R ×ˢ Finset.Icc 0 R).filter
      (fun p => p.1 ≤ p.2 ∧ p.1 * p.1 + p.2 * p.2 = R)).card := by
  unfold countZW
  rw [loopZW_spec R (fastSqrt R + 2) 0 (fastSqrt R) 0 (by omega), Nat.zero_add]
  congr 1
  ext ⟨z, w⟩
  simp only [S_zw, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hsq : R < (fastSqrt R + 1) * (fastSqrt R + 1) := fastSqrt_spec R
  constructor
  · rintro ⟨⟨⟨hz1, hz2⟩, ⟨hw1, hw2⟩⟩, hle, hR⟩
    have hzR : z ≤ R := by have := nat_le_sq z; nlinarith
    have hwR : w ≤ R := by have := nat_le_sq w; nlinarith
    exact ⟨⟨⟨hz1, hzR⟩, ⟨hw1, hwR⟩⟩, hle, hR⟩
  · rintro ⟨⟨⟨hz1, _⟩, ⟨hw1, _⟩⟩, hle, hR⟩
    have hw_lt : w < fastSqrt R + 1 := by
      by_contra h
      push Not at h
      have : (fastSqrt R + 1) * (fastSqrt R + 1) ≤ w * w := Nat.mul_self_le_mul_self h
      omega
    exact ⟨⟨⟨hz1, by omega⟩, ⟨hw1, by omega⟩⟩, hle, hR⟩

private lemma sum_Icc_succ_left (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, f i = f a + ∑ i ∈ Finset.Icc (a + 1) b, f i := by
  have : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp)]

private def fB (m x b : ℕ) : ℕ :=
  if (b * b - x) % 24 = 0 ∧ x * x + ((b * b - x) / 24) * ((b * b - x) / 24) ≤ m then
    countZW (m - (x * x + ((b * b - x) / 24) * ((b * b - x) / 24)))
  else 0

private lemma loopB_spec (m a fuel b acc : ℕ)
    (hab : a ≤ b) (_hm : (a * a) * (a * a) ≤ m) (hfuel : a * a + 24 * m + 1 - b ≤ fuel) :
    loopB m (a * a) fuel b acc =
      acc + ∑ b' ∈ Finset.Icc b (a * a + 24 * m), fB m (a * a) b' := by
  induction fuel generalizing b acc with
  | zero =>
    have hlt : a * a + 24 * m < b := by omega
    simp [loopB, Finset.Icc_eq_empty_of_lt hlt]
  | succ fuel ih =>
    simp only [loopB]
    split_ifs with hmod hmxy
    · have hmod' : (b * b - a * a) % 24 ≠ 0 := by simpa using hmod
      have hfB : fB m (a * a) b = 0 := by simp [fB, hmod']
      rw [ih (b + 1) acc (by omega) (by omega)]
      by_cases hb : b ≤ a * a + 24 * m
      · rw [sum_Icc_succ_left _ hb, hfB, Nat.zero_add]
      · simp [Finset.Icc_eq_empty_of_lt (by omega : a * a + 24 * m < b),
          Finset.Icc_eq_empty_of_lt (by omega : a * a + 24 * m < b + 1)]
    · have hzero : ∑ b' ∈ Finset.Icc b (a * a + 24 * m), fB m (a * a) b' = 0 := by
        apply Finset.sum_eq_zero
        intro b' hb'
        simp only [Finset.mem_Icc] at hb'
        have hbb' : b * b ≤ b' * b' := Nat.mul_le_mul hb'.1 hb'.1
        have hsub : b * b - a * a ≤ b' * b' - a * a := Nat.sub_le_sub_right hbb' (a * a)
        have hdiv : (b * b - a * a) / 24 ≤ (b' * b' - a * a) / 24 := Nat.div_le_div_right hsub
        have hsq : ((b * b - a * a) / 24) * ((b * b - a * a) / 24) ≤
            ((b' * b' - a * a) / 24) * ((b' * b' - a * a) / 24) := Nat.mul_le_mul hdiv hdiv
        simp only [fB]
        split_ifs with hc
        · omega
        · rfl
      rw [hzero, Nat.add_zero]
    · have hmod' : (b * b - a * a) % 24 = 0 := by simpa using hmod
      have hle : a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24) ≤ m :=
        Nat.le_of_not_lt hmxy
      have hfB : fB m (a * a) b =
          countZW (m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24))) := by
        simp [fB, hmod', hle]
      have hb_le : b ≤ a * a + 24 * m := by
        have hy_le : (b * b - a * a) / 24 ≤ m := by
          have h1 : ((b * b - a * a) / 24) * ((b * b - a * a) / 24) ≤ m := by omega
          have h2 := nat_le_sq ((b * b - a * a) / 24)
          omega
        have hmul : b * b - a * a = 24 * ((b * b - a * a) / 24) := by
          have := Nat.div_add_mod (b * b - a * a) 24
          omega
        have haa : a * a ≤ b * b := Nat.mul_le_mul hab hab
        have hbb : b * b ≤ a * a + 24 * m := by omega
        have hb2 := nat_le_sq b
        omega
      rw [ih (b + 1) _ (by omega) (by omega), sum_Icc_succ_left _ hb_le, hfB]
      omega

private def fA (m a : ℕ) : ℕ :=
  if (a * a) * (a * a) ≤ m then
    ∑ b ∈ Finset.Icc a (a * a + 24 * m), fB m (a * a) b
  else 0

private lemma loopA_spec (m fuel a acc : ℕ) (hfuel : m + 1 - a ≤ fuel) :
    loopA m fuel a acc = acc + ∑ a' ∈ Finset.Icc a m, fA m a' := by
  induction fuel generalizing a acc with
  | zero =>
    have hlt : m < a := by omega
    simp [loopA, Finset.Icc_eq_empty_of_lt hlt]
  | succ fuel ih =>
    simp only [loopA]
    split_ifs with hm
    · have hzero : ∑ a' ∈ Finset.Icc a m, fA m a' = 0 := by
        apply Finset.sum_eq_zero
        intro a' ha'
        simp only [Finset.mem_Icc] at ha'
        have h1 : a * a ≤ a' * a' := Nat.mul_le_mul ha'.1 ha'.1
        have h2 : (a * a) * (a * a) ≤ (a' * a') * (a' * a') := Nat.mul_le_mul h1 h1
        simp only [fA]
        split_ifs with hc
        · omega
        · rfl
      rw [hzero, Nat.add_zero]
    · have hle : (a * a) * (a * a) ≤ m := Nat.le_of_not_lt hm
      have ha_le : a ≤ m := by
        have h1 := nat_le_sq a
        have h2 := nat_le_sq (a * a)
        omega
      have hfA : fA m a = ∑ b ∈ Finset.Icc a (a * a + 24 * m), fB m (a * a) b := by
        simp [fA, hle]
      rw [ih (a + 1) _ (by omega), loopB_spec m a (a * a + 24 * m + 2) a 0 le_rfl hle (by omega),
        Nat.zero_add, sum_Icc_succ_left _ ha_le, hfA]
      omega

private lemma rEval_eq_r (m : ℕ) : rEval m = OMA.S_oeis_a282226.r m := by
  unfold rEval OMA.S_oeis_a282226.r
  rw [loopA_spec m (m + 2) 0 0 (by omega), Nat.zero_add]
  let F : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 0 m ×ˢ Finset.Icc 0 (m + 24 * m) ×ˢ Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
      (fun t => t.1 ≤ t.2.1 ∧ (t.2.1 * t.2.1 - t.1 * t.1) % 24 = 0 ∧
        (t.1 * t.1) ^ 2 + ((t.2.1 * t.2.1 - t.1 * t.1) / 24) ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
        t.2.2.1 ≤ t.2.2.2)
  have hncard : Set.ncard {t : ℕ × ℕ × ℕ × ℕ |
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)} = F.card := by
    rw [← Set.ncard_coe_finset F]
    symm
    apply Set.ncard_congr (fun t _ => (t.1 * t.1, (t.2.1 * t.2.1 - t.1 * t.1) / 24, t.2.2.1, t.2.2.2))
    · intro ⟨a, b, z, w⟩ ht
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨_, hab, hmod, hsum, hzw⟩
      have hdiv : 24 * ((b * b - a * a) / 24) = b * b - a * a := by omega
      have hbb : a * a ≤ b * b := Nat.mul_le_mul hab hab
      refine ⟨hsum, hzw, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
      dsimp only
      omega
    · intro ⟨a₁, b₁, z₁, w₁⟩ ⟨a₂, b₂, z₂, w₂⟩ ht₁ ht₂ heq
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht₁ ht₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨ha, hb, rfl, rfl⟩
      have ha' : a₁ = a₂ := by nlinarith
      subst ha'
      have hb₁ : a₁ * a₁ ≤ b₁ * b₁ := Nat.mul_le_mul ht₁.2.1 ht₁.2.1
      have hb₂ : a₁ * a₁ ≤ b₂ * b₂ := Nat.mul_le_mul ht₂.2.1 ht₂.2.1
      have hmod₁ := ht₁.2.2.1
      have hmod₂ := ht₂.2.2.1
      have hsq : b₁ * b₁ = b₂ * b₂ := by omega
      have hb' : b₁ = b₂ := by nlinarith
      subst hb'
      rfl
    · intro ⟨x, y, z, w⟩ ⟨hsum, hzw, ⟨a, hax⟩, ⟨b, hby⟩⟩
      dsimp only at hsum hzw hax hby
      have hx : x = a * a := hax
      subst hx
      have hby' : a * a + 24 * y = b * b := hby
      have hab : a ≤ b := by
        by_contra h
        push Not at h
        have : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt h h
        omega
      have hsub : b * b - a * a = 24 * y := by omega
      have ha_m : a ≤ m := by
        have h1 := nat_le_sq a
        have h2 := nat_le_sq (a * a)
        have h3 : (a * a) ^ 2 = (a * a) * (a * a) := sq (a * a)
        omega
      have hy_m : y ≤ m := by
        have h1 := nat_le_sq y
        have h2 : y ^ 2 = y * y := sq y
        omega
      have hb_m : b ≤ m + 24 * m := by
        have h1 := nat_le_sq b
        have h2 := nat_le_sq (a * a)
        have h3 : (a * a) ^ 2 = (a * a) * (a * a) := sq (a * a)
        omega
      have hz_m : z ≤ m := by
        have h1 := nat_le_sq z
        have h2 : z ^ 2 = z * z := sq z
        omega
      have hw_m : w ≤ m := by
        have h1 := nat_le_sq w
        have h2 : w ^ 2 = w * w := sq w
        omega
      refine ⟨(a, b, z, w), ?_, ?_⟩
      · simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨Nat.zero_le _, ha_m⟩, ⟨Nat.zero_le _, hb_m⟩, ⟨Nat.zero_le _, hz_m⟩, ⟨Nat.zero_le _, hw_m⟩⟩,
          hab, ?_, ?_, hzw⟩
        · omega
        · rw [hsub, Nat.mul_div_cancel_left y (by norm_num : 0 < 24)]
          exact hsum
      · simp only [hsub, Nat.mul_div_cancel_left y (by norm_num : 0 < 24)]
  rw [hncard]
  have hF_sum : F.card = ∑ a ∈ Finset.Icc 0 m, fA m a := by
    let F_a (a : ℕ) : Finset (ℕ × ℕ × ℕ) :=
      (Finset.Icc a (a * a + 24 * m) ×ˢ Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
        (fun u => (u.1 * u.1 - a * a) % 24 = 0 ∧
          (a * a) ^ 2 + ((u.1 * u.1 - a * a) / 24) ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = m ∧ u.2.1 ≤ u.2.2)
    have hF_eq : F = (Finset.Icc 0 m).biUnion (fun a => (F_a a).image (fun u => (a, u))) := by
      ext ⟨a, b, z, w⟩
      simp only [F, F_a, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha0, ham⟩, ⟨hb0, hbm⟩, ⟨hz0, hzm⟩, ⟨hw0, hwm⟩⟩, hab, hmod, hsum, hzw⟩
        have hy_m : (b * b - a * a) / 24 ≤ m := by
          have h1 := nat_le_sq ((b * b - a * a) / 24)
          have h2 : ((b * b - a * a) / 24) ^ 2 = ((b * b - a * a) / 24) * ((b * b - a * a) / 24) := sq _
          omega
        have hb_le : b ≤ a * a + 24 * m := by
          have h1 := nat_le_sq b
          have h2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
          omega
        exact ⟨a, ⟨ha0, ham⟩, b, z, w, ⟨⟨⟨hab, hb_le⟩, ⟨hz0, hzm⟩, ⟨hw0, hwm⟩⟩, hmod, hsum, hzw⟩,
          rfl, rfl, rfl, rfl⟩
      · rintro ⟨a', ⟨ha0, ham⟩, b', z', w', ⟨⟨⟨hab, hb_le⟩, ⟨hz0, hzm⟩, ⟨hw0, hwm⟩⟩, hmod, hsum, hzw⟩,
          rfl, rfl, rfl, rfl⟩
        have haa : a' * a' ≤ m := by
          have h1 := nat_le_sq (a' * a')
          have h2 : (a' * a') ^ 2 = (a' * a') * (a' * a') := sq (a' * a')
          omega
        refine ⟨⟨⟨ha0, ham⟩, ⟨by omega, by omega⟩, ⟨hz0, hzm⟩, ⟨hw0, hwm⟩⟩, hab, hmod, hsum, hzw⟩
    have h1 : F.card = ∑ a ∈ Finset.Icc 0 m, (F_a a).card := by
      rw [hF_eq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro a _
        exact Finset.card_image_of_injective _ (fun u₁ u₂ h => by cases h; rfl)
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨u₁, _, rfl⟩
        rcases hx₂ with ⟨u₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_Icc] at ha
    by_cases hm4 : (a * a) * (a * a) ≤ m
    · simp only [fA, hm4, ↓reduceIte]
      let F_b (b : ℕ) : Finset (ℕ × ℕ) :=
        if (b * b - a * a) % 24 = 0 ∧
            a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24) ≤ m then
          (Finset.Icc 0 (m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24))) ×ˢ
            Finset.Icc 0 (m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24)))).filter
            (fun p => p.1 ≤ p.2 ∧
              p.1 * p.1 + p.2 * p.2 = m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24)))
        else ∅
      have hFa_eq : F_a a = (Finset.Icc a (a * a + 24 * m)).biUnion (fun b => (F_b b).image (fun p => (b, p))) := by
        ext ⟨b, z, w⟩
        simp only [F_a, F_b, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hab, hb_le⟩, ⟨hz0, hzm⟩, ⟨hw0, hwm⟩⟩, hmod, hsum, hzw⟩
          have ha4 : (a * a) ^ 2 = a * a * (a * a) := sq (a * a)
          have hy2 : ((b * b - a * a) / 24) ^ 2 = ((b * b - a * a) / 24) * ((b * b - a * a) / 24) := sq _
          have hz2 : z ^ 2 = z * z := sq z
          have hw2 : w ^ 2 = w * w := sq w
          have hsq : a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24) ≤ m := by omega
          refine ⟨b, ⟨hab, hb_le⟩, z, w, ?_, rfl, rfl, rfl⟩
          simp only [hmod, hsq, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hzR : z ≤ m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24)) := by
            have := nat_le_sq z; omega
          have hwR : w ≤ m - (a * a * (a * a) + ((b * b - a * a) / 24) * ((b * b - a * a) / 24)) := by
            have := nat_le_sq w; omega
          exact ⟨⟨⟨hz0, hzR⟩, ⟨hw0, hwR⟩⟩, hzw, by omega⟩
        · rintro ⟨b', ⟨hab, hb_le⟩, z', w', hp, rfl, rfl, rfl⟩
          split_ifs at hp with hc
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            rcases hp with ⟨⟨⟨hz0, hzR⟩, ⟨hw0, hwR⟩⟩, hzw, hzwR⟩
            have ha4 : (a * a) ^ 2 = a * a * (a * a) := sq (a * a)
            have hy2 : ((b' * b' - a * a) / 24) ^ 2 = ((b' * b' - a * a) / 24) * ((b' * b' - a * a) / 24) := sq _
            have hz2 : z' ^ 2 = z' * z' := sq z'
            have hw2 : w' ^ 2 = w' * w' := sq w'
            have hle_m := hc.2
            refine ⟨⟨⟨hab, hb_le⟩, ⟨hz0, by omega⟩, ⟨hw0, by omega⟩⟩, hc.1, by omega, hzw⟩
          · simp at hp
      have h2 : (F_a a).card = ∑ b ∈ Finset.Icc a (a * a + 24 * m), (F_b b).card := by
        rw [hFa_eq, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro b _
          exact Finset.card_image_of_injective _ (fun p₁ p₂ h => by cases h; rfl)
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_image] at hx₁ hx₂
          rcases hx₁ with ⟨p₁, _, rfl⟩
          rcases hx₂ with ⟨p₂, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
      rw [h2]
      apply Finset.sum_congr rfl
      intro b _
      simp only [fB, F_b]
      split_ifs with hc
      · rw [countZW_spec]
      · simp
    · simp only [fA, hm4, ↓reduceIte, Finset.card_eq_zero]
      ext ⟨b, z, w⟩
      simp only [F_a, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hsum _
      have : (a * a) * (a * a) = (a * a) ^ 2 := (sq (a * a)).symm
      omega
  exact hF_sum.symm

private def pairs0 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (10, 4)]
set_option maxRecDepth 4096 in
private theorem h_p0 : pairs0.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs1 : List (ℕ × ℕ) := [(18, 5), (34, 6), (41, 7), (52, 8)]
set_option maxRecDepth 4096 in
private theorem h_p1 : pairs1.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs2 : List (ℕ × ℕ) := [(66, 9), (100, 10), (90, 11), (130, 12)]
set_option maxRecDepth 4096 in
private theorem h_p2 : pairs2.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs3 : List (ℕ × ℕ) := [(261, 13), (306, 14), (226, 15), (370, 16)]
set_option maxRecDepth 4096 in
private theorem h_p3 : pairs3.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs4 : List (ℕ × ℕ) := [(426, 17), (405, 18), (612, 19), (585, 20)]
set_option maxRecDepth 4096 in
private theorem h_p4 : pairs4.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs5 : List (ℕ × ℕ) := [(661, 21), (626, 22), (770, 23), (666, 24)]
set_option maxRecDepth 4096 in
private theorem h_p5 : pairs5.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs6 : List (ℕ × ℕ) := [(756, 25), (706, 26), (810, 27), (981, 28)]
set_option maxRecDepth 4096 in
private theorem h_p6 : pairs6.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs7 : List (ℕ × ℕ) := [(882, 29), (1026, 30), (1266, 31), (1170, 32)]
set_option maxRecDepth 4096 in
private theorem h_p7 : pairs7.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs8 : List (ℕ × ℕ) := [(1330, 33), (1530, 34), (1476, 35), (1426, 36)]
set_option maxRecDepth 4096 in
private theorem h_p8 : pairs8.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs9 : List (ℕ × ℕ) := [(1881, 37), (1701, 38), (2650, 39), (2410, 40)]
set_option maxRecDepth 4096 in
private theorem h_p9 : pairs9.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs10 : List (ℕ × ℕ) := [(2506, 41), (1666, 42), (1386, 43), (2226, 44)]
set_option maxRecDepth 4096 in
private theorem h_p10 : pairs10.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs11 : List (ℕ × ℕ) := [(3861, 45), (2626, 46), (3366, 47), (3006, 48)]
set_option maxRecDepth 4096 in
private theorem h_p11 : pairs11.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs12 : List (ℕ × ℕ) := [(2106, 49), (2610, 50), (3346, 51), (3186, 52)]
set_option maxRecDepth 4096 in
private theorem h_p12 : pairs12.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs13 : List (ℕ × ℕ) := [(3226, 53), (4410, 54), (3786, 55), (3850, 56)]
set_option maxRecDepth 4096 in
private theorem h_p13 : pairs13.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs14 : List (ℕ × ℕ) := [(2826, 57), (3762, 58), (4026, 59), (4500, 60)]
set_option maxRecDepth 4096 in
private theorem h_p14 : pairs14.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs15 : List (ℕ × ℕ) := [(4581, 61), (5046, 62), (7930, 63), (4851, 64)]
set_option maxRecDepth 4096 in
private theorem h_p15 : pairs15.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs16 : List (ℕ × ℕ) := [(5346, 65), (5746, 66), (6006, 67), (4266, 68)]
set_option maxRecDepth 4096 in
private theorem h_p16 : pairs16.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs17 : List (ℕ × ℕ) := [(3906, 69), (7090, 70), (5526, 71), (4626, 72)]
set_option maxRecDepth 4096 in
private theorem h_p17 : pairs17.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs18 : List (ℕ × ℕ) := [(7686, 73), (6570, 74), (8820, 75), (9426, 76)]
set_option maxRecDepth 4096 in
private theorem h_p18 : pairs18.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs19 : List (ℕ × ℕ) := [(6426, 77), (7426, 78), (9330, 79), (8026, 80)]
set_option maxRecDepth 4096 in
private theorem h_p19 : pairs19.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs20 : List (ℕ × ℕ) := [(7026, 81), (8226, 82), (7546, 83), (6786, 84)]
set_option maxRecDepth 4096 in
private theorem h_p20 : pairs20.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs21 : List (ℕ × ℕ) := [(10986, 85), (7986, 86), (10170, 87), (12546, 88)]
set_option maxRecDepth 4096 in
private theorem h_p21 : pairs21.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs22 : List (ℕ × ℕ) := [(7866, 89), (11106, 90), (10066, 91), (9226, 92)]
set_option maxRecDepth 4096 in
private theorem h_p22 : pairs22.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs23 : List (ℕ × ℕ) := [(10450, 93), (10906, 94), (10926, 95), (14250, 96)]
set_option maxRecDepth 4096 in
private theorem h_p23 : pairs23.all (fun p => rEval p.1 == p.2) = true := by decide
private def pairs24 : List (ℕ × ℕ) := [(12906, 97), (10386, 98), (12276, 99), (13266, 100)]
set_option maxRecDepth 4096 in
private theorem h_p24 : pairs24.all (fun p => rEval p.1 == p.2) = true := by decide

private def allChunks : List (List (ℕ × ℕ)) :=
  [pairs0, pairs1, pairs2, pairs3, pairs4, pairs5, pairs6, pairs7, pairs8, pairs9,
   pairs10, pairs11, pairs12, pairs13, pairs14, pairs15, pairs16, pairs17, pairs18, pairs19,
   pairs20, pairs21, pairs22, pairs23, pairs24]

private lemma allChunks_ok : ∀ c ∈ allChunks, ∀ p ∈ c, rEval p.1 = p.2 := by
  intro c hc p hp
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p0 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p1 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p2 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p3 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p4 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p5 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p6 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p7 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p8 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p9 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p10 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p11 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p12 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p13 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p14 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p15 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p16 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p17 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p18 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p19 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p20 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p21 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p22 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p23 p hp)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h_p24 p hp)

private lemma allChunks_cov :
    ((List.range 101).filter (0 < ·)).all
      (fun n => allChunks.any (fun c => c.any (fun p => p.2 == n))) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a282226_R1.H1 := by
  intro n hn hpos
  have hmem : n ∈ (List.range 101).filter (0 < ·) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hpos⟩
  have hany := List.all_eq_true.mp allChunks_cov n hmem
  obtain ⟨c, hc_mem, hc_any⟩ := List.any_eq_true.mp hany
  obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hc_any
  refine ⟨p.1, ?_⟩
  rw [← rEval_eq_r, allChunks_ok c hc_mem p hp_mem, beq_iff_eq.mp hp_eq]

