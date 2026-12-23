import OMAStatements.S_oeis_a093682

namespace OMA.Loop4.StanleyResidues

private def evenZero (h : Fin 3) : Bool := h == 0 || h == 1
private def evenPositive (h : Fin 3) : Bool := h == 1 || h == 2
private def oddZero (h : Fin 9) : Bool := h == 0 || h == 2 || h == 3 || h == 5
private def oddPositive (h : Fin 9) : Bool := h == 2 || h == 3 || h == 5 || h == 6

private def bandStable {w : ℕ} (seed : ℕ) (band : Fin w → Bool) : Prop :=
  (∀ x y z, band x = true → band y = true → band z = true →
    x + z = y + y → x = y ∧ y = z) ∧
  (∀ r, band r = false → ∃ x y, band x = true ∧ band y = true ∧ x < y ∧
    x + r = y + y) ∧
  (∀ r, seed ≤ r.val → band r = false → ∃ x y, band x = true ∧ band y = true ∧
    x < y ∧ x.val + r.val = 2 * y.val)

private def bandsCover {w : ℕ} (seed : ℕ) (first second : Fin w → Bool) : Prop :=
  (∀ r : Fin w, ∃ x y, first x = true ∧ second y = true ∧ x ≤ y ∧ x + r = y + y) ∧
  (∀ r : Fin w, seed ≤ r.val → ∃ x y, first x = true ∧ second y = true ∧ x ≤ y ∧
    x.val + r.val = 2 * y.val)

theorem evenTable : bandStable 1 evenZero ∧ bandStable 1 evenPositive ∧
    bandsCover 1 evenZero evenPositive ∧ bandsCover 1 evenPositive evenPositive := by
  unfold bandStable bandsCover
  and_intros <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem oddTable : bandStable 2 oddZero ∧ bandStable 2 oddPositive ∧
    bandsCover 2 oddZero oddPositive ∧ bandsCover 2 oddPositive oddPositive := by
  unfold bandStable bandsCover
  and_intros <;> decide +kernel

/-- The padded ternary digits all lie in `{0, 1}`. -/
def smallDigits : ℕ → ℕ → Prop
  | 0, n => n = 0
  | q + 1, n => n % 3 < 2 ∧ smallDigits q (n / 3)

private theorem appendSmallDigit {q a d : ℕ} (ha : smallDigits q a) (hd : d < 2) :
    smallDigits (q + 1) (3 * a + d) := by
  change (3 * a + d) % 3 < 2 ∧ smallDigits q ((3 * a + d) / 3)
  have hquo : (3 * a + d) / 3 = a := by omega
  rw [hquo]
  exact ⟨by omega, ha⟩

theorem digitCover (q r : ℕ) (hr : r < 3 ^ q) :
    ∃ a b, smallDigits q a ∧ smallDigits q b ∧ a ≤ b ∧
      a + r = 2 * b ∧ (a = b ↔ smallDigits q r) := by
  induction q generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst r
    exact ⟨0, 0, rfl, rfl, le_rfl, rfl, Iff.rfl⟩
  | succ q ih =>
    have hdiv : r / 3 < 3 ^ q := by
      rw [pow_succ] at hr
      omega
    obtain ⟨a, b, ha, hb, hab, hsum, heq⟩ := ih (r / 3) hdiv
    rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨3 * a, 3 * b, ?_, ?_, by omega, by omega, ?_⟩
      · simpa using appendSmallDigit (d := 0) ha (by decide)
      · simpa using appendSmallDigit (d := 0) hb (by decide)
      · simp only [smallDigits, h0, Nat.reduceLT, true_and, ← heq]
        omega
    · refine ⟨3 * a + 1, 3 * b + 1, appendSmallDigit ha (by decide),
        appendSmallDigit hb (by decide), by omega, by omega, ?_⟩
      simp only [smallDigits, h1, Nat.reduceLT, true_and, ← heq]
      omega
    · refine ⟨3 * a, 3 * b + 1, ?_, appendSmallDigit hb (by decide), by omega, by omega, ?_⟩
      · simpa using appendSmallDigit (d := 0) ha (by decide)
      · constructor
        · intro h
          omega
        · intro h
          change r % 3 < 2 ∧ _ at h
          omega

theorem digitBound {q n : ℕ} (h : smallDigits q n) : n < 3 ^ q := by
  induction q generalizing n with
  | zero =>
    change n = 0 at h
    simp [h]
  | succ q ih =>
    change n % 3 < 2 ∧ smallDigits q (n / 3) at h
    have hdiv := ih h.2
    rw [pow_succ]
    omega

private theorem lowThreeFree : ∀ a b c : Fin 3, a.val < 2 → b.val < 2 → c.val < 2 →
    (a.val + c.val) % 3 = (2 * b.val) % 3 → a = b ∧ b = c := by
  decide +kernel

theorem digitsThreeFreeMod {q x y z : ℕ} (hx : smallDigits q x) (hy : smallDigits q y)
    (hz : smallDigits q z) (h : x + z ≡ 2 * y [MOD 3 ^ q]) : x = y ∧ y = z := by
  induction q generalizing x y z with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    change z = 0 at hz
    exact ⟨hx.trans hy.symm, hy.trans hz.symm⟩
  | succ q ih =>
    change x % 3 < 2 ∧ smallDigits q (x / 3) at hx
    change y % 3 < 2 ∧ smallDigits q (y / 3) at hy
    change z % 3 < 2 ∧ smallDigits q (z / 3) at hz
    have hdvd : 3 ∣ 3 ^ (q + 1) := by rw [pow_succ]; exact dvd_mul_left 3 _
    have hres := Nat.ModEq.of_dvd hdvd h
    change (x + z) % 3 = (2 * y) % 3 at hres
    rw [Nat.add_mod x z, Nat.mul_mod 2 y] at hres
    obtain ⟨hxy, hyz⟩ := lowThreeFree ⟨x % 3, Nat.mod_lt _ (by decide)⟩
      ⟨y % 3, Nat.mod_lt _ (by decide)⟩ ⟨z % 3, Nat.mod_lt _ (by decide)⟩
      hx.1 hy.1 hz.1 hres
    have hlow : x % 3 = y % 3 ∧ y % 3 = z % 3 :=
      ⟨congrArg Fin.val hxy, congrArg Fin.val hyz⟩
    have hscaled : 3 * (x / 3 + z / 3) + 2 * (y % 3) ≡
        3 * (2 * (y / 3)) + 2 * (y % 3) [MOD 3 * 3 ^ q] := by
      rw [show 3 * (x / 3 + z / 3) + 2 * (y % 3) = x + z by omega,
        show 3 * (2 * (y / 3)) + 2 * (y % 3) = 2 * y by omega,
        Nat.mul_comm 3, ← pow_succ]
      exact h
    have hdiv := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hscaled)
    obtain ⟨hxy, hyz⟩ := ih hx.2 hy.2 hz.2 hdiv
    omega

private def lowBand {w : ℕ} (zero positive : Fin w → Bool) (r : ℕ) : Fin w → Bool :=
  if r = 0 then zero else positive

def inBlock (q : ℕ) {w : ℕ} (zero positive : Fin w → Bool) (n : ℕ) : Prop :=
  ∃ (h : Fin w) (r : ℕ), smallDigits q r ∧ lowBand zero positive r h = true ∧
    n = 3 ^ q * h.val + r

theorem blockBound {q w n : ℕ} {zero positive : Fin w → Bool}
    (h : inBlock q zero positive n) : n < 3 ^ q * w := by
  obtain ⟨a, r, hr, _, rfl⟩ := h
  calc
    _ < 3 ^ q * (a.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left (digitBound hr) _
    _ ≤ 3 ^ q * w := Nat.mul_le_mul_left _ a.isLt

theorem blockThreeFreeMod {q w seed x y z : ℕ} {zero positive : Fin w → Bool}
    (zeroStable : bandStable seed zero) (positiveStable : bandStable seed positive)
    (hx : inBlock q zero positive x) (hy : inBlock q zero positive y)
    (hz : inBlock q zero positive z) (h : x + z ≡ 2 * y [MOD 3 ^ q * w]) :
    x = y ∧ y = z := by
  obtain ⟨a, ra, hda, hba, rfl⟩ := hx
  obtain ⟨b, rb, hdb, hbb, rfl⟩ := hy
  obtain ⟨c, rc, hdc, hbc, rfl⟩ := hz
  have hnorm (t : Fin w) (r : ℕ) : 3 ^ q * t.val + r ≡ r [MOD 3 ^ q] :=
    Nat.ModEq.modulus_mul_add
  have hsmall := Nat.ModEq.of_dvd (dvd_mul_right (3 ^ q) w) h
  have htrim := ((hnorm a ra).add (hnorm c rc)).symm.trans
    (hsmall.trans ((hnorm b rb).mul_left 2))
  obtain ⟨rfl, rfl⟩ := digitsThreeFreeMod hda hdb hdc htrim
  have hscaled : 3 ^ q * (a.val + c.val) + 2 * ra ≡
      3 ^ q * (b.val + b.val) + 2 * ra [MOD 3 ^ q * w] := by
    convert h using 1 <;> ring
  have hhigh := Nat.ModEq.mul_left_cancel' (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
    (Nat.ModEq.add_right_cancel' _ hscaled)
  have habc : a + c = b + b := Fin.ext hhigh
  have hstable : bandStable seed (lowBand zero positive ra) := by
    by_cases hr : ra = 0
    · simpa [lowBand, hr] using zeroStable
    · simpa [lowBand, hr] using positiveStable
  obtain ⟨rfl, rfl⟩ := hstable.1 a b c hba hbb hbc habc
  exact ⟨rfl, rfl⟩

private theorem liftedOrder {q w a b : ℕ} {x y : Fin w}
    (ha : smallDigits q a) (h : x < y ∨ x = y ∧ a < b) :
    3 ^ q * x.val + a < 3 ^ q * y.val + b := by
  rcases h with h | ⟨rfl, h⟩
  · calc
      _ < 3 ^ q * (x.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left (digitBound ha) _
      _ ≤ 3 ^ q * y.val := Nat.mul_le_mul_left _ h
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left h _

private theorem chooseLowAndHigh {q w r : ℕ} {zero positive : Fin w → Bool}
    {t : Fin w} {E : Fin w → Fin w → Prop} (hr : r < 3 ^ q)
    (hnot : ¬ inBlock q zero positive (3 ^ q * t.val + r))
    (strict : lowBand zero positive r t = false → ∃ x y,
      lowBand zero positive r x = true ∧ lowBand zero positive r y = true ∧ x < y ∧ E x y)
    (mixed : ∃ x y, zero x = true ∧ positive y = true ∧ x ≤ y ∧ E x y)
    (both : ∃ x y, positive x = true ∧ positive y = true ∧ x ≤ y ∧ E x y) :
    ∃ a b x y, smallDigits q a ∧ smallDigits q b ∧ lowBand zero positive a x = true ∧
      lowBand zero positive b y = true ∧ (x < y ∨ x = y ∧ a < b) ∧ a + r = 2 * b ∧ E x y := by
  by_cases hsmall : smallDigits q r
  · have hf : lowBand zero positive r t = false := by
      cases h : lowBand zero positive r t with
      | false => rfl
      | true => exact (hnot ⟨t, r, hsmall, h, rfl⟩).elim
    obtain ⟨x, y, hx, hy, hxy, he⟩ := strict hf
    exact ⟨r, r, x, y, hsmall, hsmall, hx, hy, Or.inl hxy, by omega, he⟩
  · obtain ⟨a, b, ha, hb, hab, heq, hsame⟩ := digitCover q r hr
    have hlt : a < b := lt_of_le_of_ne hab (fun h => hsmall (hsame.mp h))
    have hb0 : b ≠ 0 := by omega
    have horder {x y : Fin w} (hxy : x ≤ y) : x < y ∨ x = y ∧ a < b := by
      rcases lt_or_eq_of_le hxy with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩
    by_cases ha0 : a = 0
    · obtain ⟨x, y, hx, hy, hxy, he⟩ := mixed
      exact ⟨a, b, x, y, ha, hb, by simpa [lowBand, ha0] using hx,
        by simpa [lowBand, hb0] using hy, horder hxy, heq, he⟩
    · obtain ⟨x, y, hx, hy, hxy, he⟩ := both
      exact ⟨a, b, x, y, ha, hb, by simpa [lowBand, ha0] using hx,
        by simpa [lowBand, hb0] using hy, horder hxy, heq, he⟩

private theorem stableLowBand {w seed r : ℕ} {zero positive : Fin w → Bool}
    (hz : bandStable seed zero) (hp : bandStable seed positive) :
    bandStable seed (lowBand zero positive r) := by
  by_cases h : r = 0
  · simpa [lowBand, h] using hz
  · simpa [lowBand, h] using hp

theorem blockCoverageMod {q w seed r : ℕ} {zero positive : Fin w → Bool} {t : Fin w}
    (hz : bandStable seed zero) (hp : bandStable seed positive)
    (hm : bandsCover seed zero positive) (hb : bandsCover seed positive positive)
    (hr : r < 3 ^ q) (hnot : ¬ inBlock q zero positive (3 ^ q * t.val + r)) :
    ∃ x y, inBlock q zero positive x ∧ inBlock q zero positive y ∧ x < y ∧
      x + (3 ^ q * t.val + r) ≡ 2 * y [MOD 3 ^ q * w] := by
  have hs := stableLowBand (r := r) hz hp
  obtain ⟨a, b, x, y, ha, hbe, hxa, hyb, hord, heq, hhigh⟩ :=
    chooseLowAndHigh hr hnot (hs.2.1 t) (hm.1 t) (hb.1 t)
  refine ⟨_, _, ⟨x, a, ha, hxa, rfl⟩, ⟨y, b, hbe, hyb, rfl⟩, liftedOrder ha hord, ?_⟩
  have hmHigh : x.val + t.val ≡ y.val + y.val [MOD w] := congrArg Fin.val hhigh
  calc
    _ = 3 ^ q * (x.val + t.val) + (a + r) := by ring
    _ ≡ 3 ^ q * (y.val + y.val) + (a + r) [MOD 3 ^ q * w] :=
      (hmHigh.mul_left' _).add_right _
    _ = _ := by rw [heq]; ring

theorem blockCoverageExact {q w seed r : ℕ} {zero positive : Fin w → Bool} {t : Fin w}
    (hz : bandStable seed zero) (hp : bandStable seed positive)
    (hm : bandsCover seed zero positive) (hb : bandsCover seed positive positive)
    (hr : r < 3 ^ q) (ht : seed ≤ t.val)
    (hnot : ¬ inBlock q zero positive (3 ^ q * t.val + r)) :
    ∃ x y, inBlock q zero positive x ∧ inBlock q zero positive y ∧ x < y ∧
      x + (3 ^ q * t.val + r) = 2 * y := by
  have hs := stableLowBand (r := r) hz hp
  obtain ⟨a, b, x, y, ha, hbe, hxa, hyb, hord, heq, hhigh⟩ :=
    chooseLowAndHigh hr hnot (hs.2.2 t ht) (hm.2 t ht) (hb.2 t ht)
  refine ⟨_, _, ⟨x, a, ha, hxa, rfl⟩, ⟨y, b, hbe, hyb, rfl⟩, liftedOrder ha hord, ?_⟩
  calc
    _ = 3 ^ q * (x.val + t.val) + (a + r) := by ring
    _ = _ := by rw [hhigh, heq]; ring

def ternarySmall (n : ℕ) : Prop := ∃ q, smallDigits q n

private theorem padSmallDigits {q n : ℕ} (h : smallDigits q n) : smallDigits (q + 1) n := by
  induction q generalizing n with
  | zero =>
    change n = 0 at h
    subst n
    exact ⟨by decide, rfl⟩
  | succ q ih =>
    exact ⟨h.1, ih h.2⟩

private theorem smallDigitsAt {q q' n : ℕ} (hle : q ≤ q') (h : smallDigits q n) :
    smallDigits q' n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact padSmallDigits ih

theorem ternarySmallThreeFree {x y z : ℕ} (hx : ternarySmall x) (hy : ternarySmall y)
    (hz : ternarySmall z) (h : x + z = 2 * y) : x = y ∧ y = z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  let q := a + b + c
  have hmod : x + z ≡ 2 * y [MOD 3 ^ q] := h ▸ Nat.ModEq.refl _
  exact digitsThreeFreeMod (smallDigitsAt (by dsimp [q]; omega) ha)
    (smallDigitsAt (by dsimp [q]; omega) hb) (smallDigitsAt (by dsimp [q]; omega) hc) hmod

theorem ternarySmallCover (n : ℕ) : ∃ a b, ternarySmall a ∧ ternarySmall b ∧
    a ≤ b ∧ a + n = 2 * b ∧ (a = b → ternarySmall n) := by
  obtain ⟨a, b, ha, hb, hab, heq, hsmall⟩ := digitCover n n (Nat.lt_pow_self (by decide))
  exact ⟨a, b, ⟨n, ha⟩, ⟨n, hb⟩, hab, heq, fun e => ⟨n, hsmall.mp e⟩⟩

theorem modularCarry {m a b r : ℕ} (ha : a < m) (hb : b < m) (hr : r < m)
    (hab : a < b) (h : a + r ≡ 2 * b [MOD m]) : a + r = 2 * b ∨ a + r + m = 2 * b := by
  have hm : 0 < m := by omega
  have hqa : (a + r) / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hqb : (2 * b) / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hda := Nat.mod_add_div (a + r) m
  have hdb := Nat.mod_add_div (2 * b) m
  change (a + r) % m = (2 * b) % m at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hqa) with hx | hx <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hqb) with hy | hy <;>
    simp only [hx, Nat.mul_zero, Nat.mul_one, add_zero] at hda <;>
    simp only [hy, Nat.mul_zero, Nat.mul_one, add_zero] at hdb <;> omega

def inExpansion (m : ℕ) (block : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ high low, ternarySmall high ∧ block low ∧ n = m * high + low

theorem expansionThreeFree {m x y z : ℕ} {block : ℕ → Prop} (hm : 0 < m)
    (hblock : ∀ a b c, block a → block b → block c →
      a + c ≡ 2 * b [MOD m] → a = b ∧ b = c)
    (hx : inExpansion m block x) (hy : inExpansion m block y)
    (hz : inExpansion m block z) (h : x + z = 2 * y) : x = y ∧ y = z := by
  obtain ⟨a, r, ha, hr, rfl⟩ := hx
  obtain ⟨b, s, hb, hs, rfl⟩ := hy
  obtain ⟨c, t, hc, ht, rfl⟩ := hz
  have norm (j u : ℕ) : m * j + u ≡ u [MOD m] := Nat.ModEq.modulus_mul_add
  have hcong : m * a + r + (m * c + t) ≡ 2 * (m * b + s) [MOD m] :=
    h ▸ Nat.ModEq.refl _
  have hlow := ((norm a r).add (norm c t)).symm.trans (hcong.trans ((norm b s).mul_left 2))
  obtain ⟨rfl, rfl⟩ := hblock r s t hr hs ht hlow
  have hscaled : m * (a + c) + 2 * r = m * (2 * b) + 2 * r := by
    convert h using 1 <;> ring
  have hhigh := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hscaled)
  obtain ⟨rfl, rfl⟩ := ternarySmallThreeFree ha hb hc hhigh
  exact ⟨rfl, rfl⟩

private theorem highThenLow {m a b x y : ℕ} (hx : x < m)
    (h : a < b ∨ a = b ∧ x < y) : m * a + x < m * b + y := by
  rcases h with h | ⟨rfl, h⟩
  · calc
      _ < m * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hx _
      _ ≤ m * b := Nat.mul_le_mul_left m h
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left h _

theorem expansionCoverage {m seed n : ℕ} {block : ℕ → Prop} (hm : 0 < m)
    (bound : ∀ x, block x → x < m)
    (modCover : ∀ r, r < m → ¬ block r → ∃ x y, block x ∧ block y ∧ x < y ∧
      x + r ≡ 2 * y [MOD m])
    (exactCover : ∀ r, seed < r → r < m → ¬ block r → ∃ x y, block x ∧ block y ∧ x < y ∧
      x + r = 2 * y)
    (hn : seed < n) (hnot : ¬ inExpansion m block n) :
    ∃ x y, inExpansion m block x ∧ inExpansion m block y ∧ x < y ∧ x + n = 2 * y := by
  let d := n / m
  let r := n % m
  have hsplit : n = m * d + r := (Nat.mod_add_div n m).symm.trans (Nat.add_comm _ _)
  have hr : r < m := Nat.mod_lt n hm
  by_cases hbr : block r
  · obtain ⟨a, b, ha, hb, hab, heq, hs⟩ := ternarySmallCover d
    have hlt : a < b := lt_of_le_of_ne hab fun e => hnot ⟨d, r, hs e, hbr, hsplit⟩
    refine ⟨_, _, ⟨a, r, ha, hbr, rfl⟩, ⟨b, r, hb, hbr, rfl⟩,
      highThenLow hr (Or.inl hlt), ?_⟩
    rw [hsplit]
    calc
      _ = m * (a + d) + 2 * r := by ring
      _ = _ := by rw [heq]; ring
  · by_cases hd : d = 0
    · have hnr : n = r := by simpa [hd] using hsplit
      obtain ⟨x, y, hx, hy, hxy, heq⟩ := exactCover r (hnr ▸ hn) hr hbr
      have h0 : ternarySmall 0 := ⟨0, rfl⟩
      refine ⟨x, y, ⟨0, x, h0, hx, by simp⟩, ⟨0, y, h0, hy, by simp⟩, hxy, ?_⟩
      simpa [hnr] using heq
    · obtain ⟨x, y, hx, hy, hxy, hmod⟩ := modCover r hr hbr
      have horder {a b : ℕ} (hab : a ≤ b) : m * a + x < m * b + y := by
        rcases lt_or_eq_of_le hab with h | h
        · exact highThenLow (bound x hx) (Or.inl h)
        · exact highThenLow (bound x hx) (Or.inr ⟨h, hxy⟩)
      rcases modularCarry (bound x hx) (bound y hy) hr hxy hmod with he | he
      · obtain ⟨a, b, ha, hb, hab, hsum, _⟩ := ternarySmallCover d
        refine ⟨_, _, ⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, rfl⟩, horder hab, ?_⟩
        rw [hsplit]
        calc
          _ = m * (a + d) + (x + r) := by ring
          _ = _ := by rw [hsum, he]; ring
      · obtain ⟨a, b, ha, hb, hab, hsum, _⟩ := ternarySmallCover (d - 1)
        have hsum' : a + d = 2 * b + 1 := by
          calc
            a + d = (a + (d - 1)) + 1 := by
              rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
            _ = 2 * b + 1 := by rw [hsum]
        refine ⟨_, _, ⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, rfl⟩, horder hab, ?_⟩
        rw [hsplit]
        calc
          _ = m * (a + d) + (x + r) := by ring
          _ = m * (2 * b) + (x + r + m) := by rw [hsum']; ring
          _ = _ := by rw [he]; ring

end OMA.Loop4.StanleyResidues

namespace OMA.Loop4.StanleyIndex

open OMA.S_oeis_a093682 (S T)
open OMA.Loop4.StanleyResidues

def theta (n : ℕ) : ℕ := S (n + 1)

theorem thetaZero : theta 0 = 0 := by decide +kernel

theorem thetaSucc (n : ℕ) : theta (n + 1) = theta n +
    (3 ^ padicValNat 2 (n + 1) + 1) / 2 := by
  unfold theta S
  simp only [Nat.add_sub_cancel]
  have hinterval : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hinterval, Finset.sum_insert (by simp), Nat.add_comm]

theorem thetaStrictMono : StrictMono theta := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [thetaSucc]
  have hpow : 0 < 3 ^ padicValNat 2 (n + 1) := pow_pos (by decide) _
  omega

private theorem thetaOddStep (n : ℕ) : theta (2 * n + 1) = theta (2 * n) + 1 := by
  have h : padicValNat 2 (2 * n + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  rw [thetaSucc, h]
  norm_num

theorem thetaDouble (n : ℕ) : theta (2 * n) = 3 * theta n := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction n with
  | zero => simp [thetaZero]
  | succ n ih =>
    have hv : padicValNat 2 (2 * (n + 1)) = padicValNat 2 (n + 1) + 1 := by
      rw [padicValNat.mul (by decide) (by omega), padicValNat_self, Nat.add_comm]
    have hodd : Odd (3 ^ padicValNat 2 (n + 1) : ℕ) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
    obtain ⟨k, hk⟩ := hodd
    change theta (2 * (n + 1)) = 3 * theta (n + 1)
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, thetaSucc (2 * n + 1),
      thetaOddStep, ih, thetaSucc n, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
      hv, pow_succ, hk]
    omega

theorem thetaDoubleDigit (n bit : ℕ) (h : bit < 2) : theta (2 * n + bit) = 3 * theta n + bit := by
  rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl
  · simpa using thetaDouble n
  · rw [thetaOddStep, thetaDouble]

theorem thetaScale (q a r : ℕ) (hr : r < 2 ^ q) :
    theta (2 ^ q * a + r) = 3 ^ q * theta a + theta r := by
  induction q generalizing a r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst r
    simp [thetaZero]
  | succ q ih =>
    have hquot : r / 2 < 2 ^ q := by rw [pow_succ] at hr; omega
    have hbit : r % 2 < 2 := Nat.mod_lt _ (by decide)
    have hsplit : 2 ^ (q + 1) * a + r = 2 * (2 ^ q * a + r / 2) + r % 2 := by
      calc
        _ = (2 ^ q * 2) * a + (2 * (r / 2) + r % 2) := by rw [pow_succ]; congr 1; omega
        _ = _ := by ring
    have hrθ : theta r = 3 * theta (r / 2) + r % 2 := by
      calc
        _ = theta (2 * (r / 2) + r % 2) := congrArg theta (by omega)
        _ = _ := thetaDoubleDigit _ _ hbit
    rw [hsplit, thetaDoubleDigit _ _ hbit, ih _ _ hquot, hrθ, pow_succ]
    ring

theorem thetaSmallDigits (q n : ℕ) (h : n < 2 ^ q) : smallDigits q (theta n) := by
  induction q generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    rw [thetaZero]
    rfl
  | succ q ih =>
    have hdiv : n / 2 < 2 ^ q := by rw [pow_succ] at h; omega
    have hn : theta n = 3 * theta (n / 2) + n % 2 := by
      calc
        _ = theta (2 * (n / 2) + n % 2) := congrArg theta (by omega)
        _ = _ := thetaDoubleDigit _ _ (Nat.mod_lt _ (by decide))
    rw [hn]
    exact appendSmallDigit (ih _ hdiv) (Nat.mod_lt _ (by decide))

theorem smallDigitsTheta (q n : ℕ) (h : smallDigits q n) :
    ∃ j, j < 2 ^ q ∧ theta j = n := by
  induction q generalizing n with
  | zero =>
    change n = 0 at h
    subst n
    exact ⟨0, by decide, thetaZero⟩
  | succ q ih =>
    change n % 3 < 2 ∧ smallDigits q (n / 3) at h
    obtain ⟨j, hj, hθ⟩ := ih (n / 3) h.2
    refine ⟨2 * j + n % 3, ?_, ?_⟩
    · rw [pow_succ]
      have hd := h.1
      omega
    · rw [thetaDoubleDigit _ _ h.1, hθ]
      omega

theorem ternarySmallRange (n : ℕ) : ternarySmall n ↔ n ∈ Set.range theta := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨j, _, hj⟩ := smallDigitsTheta q n h
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, thetaSmallDigits j j (Nat.lt_pow_self (by decide))⟩

noncomputable def smallDigitsEquiv (q : ℕ) : Fin (2 ^ q) ≃ {n : ℕ // smallDigits q n} := by
  refine Equiv.ofBijective (fun a => ⟨theta a.val, thetaSmallDigits q a.val a.isLt⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Fin.ext (thetaStrictMono.injective (congrArg Subtype.val h))
  · rintro ⟨n, h⟩
    obtain ⟨j, hj, he⟩ := smallDigitsTheta q n h
    exact ⟨⟨j, hj⟩, Subtype.ext he⟩

def indexedExpansion (d : ℕ) (block : ℕ → ℕ) (j : ℕ) : ℕ :=
  3 ^ d * theta (j / (2 ^ d)) + block (j % (2 ^ d))

theorem periodicFromIndexed {m : ℕ} (block : ℕ → ℕ)
    (hrow : ∀ n, 1 ≤ n → T m n = 1 + indexedExpansion ((m + 3) / 2) block (n - 1)) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ ((m + 3) / 2) ∧
      ∃ f : ℕ → ℤ, (∀ n, f (n + P) = f n) ∧
      ∀ n : ℕ, 1 ≤ n → (T m n : ℤ) = (S n : ℤ) + f n := by
  let d := (m + 3) / 2
  let p := 2 ^ d
  have hp : 1 ≤ p := pow_pos (by decide : (0 : ℕ) < 2) _
  let f (n : ℕ) : ℤ := 1 + (block ((n + p - 1) % p) : ℤ) - (theta ((n + p - 1) % p) : ℤ)
  refine ⟨p, hp, le_rfl, f, ?_, ?_⟩
  · intro n
    have he : n + p + p - 1 = (n + p - 1) + p := by omega
    simp [f, he]
  · intro n hn
    have hmod : (n + p - 1) % p = (n - 1) % p := by
      rw [show n + p - 1 = (n - 1) + p by omega]
      simp
    have htheta : S n = 3 ^ d * theta ((n - 1) / p) + theta ((n - 1) % p) := by
      have hsplit : n - 1 = p * ((n - 1) / p) + (n - 1) % p :=
        (Nat.mod_add_div (n - 1) p).symm.trans (Nat.add_comm _ _)
      calc
        _ = theta (n - 1) := by unfold theta; rw [show n - 1 + 1 = n by omega]
        _ = theta (p * ((n - 1) / p) + (n - 1) % p) := congrArg theta hsplit
        _ = _ := thetaScale d _ _ (Nat.mod_lt _ hp)
    rw [hrow n hn, htheta]
    simp only [indexedExpansion, f, hmod, Nat.cast_add, Nat.cast_one]
    dsimp only [p, d]
    ring

end OMA.Loop4.StanleyIndex

namespace OMA.Loop4.StanleyRow

open OMA.Loop4.StanleyResidues OMA.Loop4.StanleyIndex
open OMA.S_oeis_a093682 (second next tab T S)

private theorem radixRem {p a r : ℕ} (hr : r < p) : (p * a + r) % p = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem radixQuot {p a r : ℕ} (hp : 0 < p) (hr : r < p) : (p * a + r) / p = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]

private theorem radixSplit (p n : ℕ) : n = p * (n / p) + n % p := by
  rw [Nat.add_comm, Nat.mod_add_div]

noncomputable def blockFinset (q : ℕ) {w : ℕ} (zero positive : Fin w → Bool) : Finset ℕ := by
  classical
  exact (Finset.range (3 ^ q * w)).filter (inBlock q zero positive)

private theorem blockMem {q w n : ℕ} {zero positive : Fin w → Bool} :
    n ∈ blockFinset q zero positive ↔ inBlock q zero positive n := by
  classical
  simp only [blockFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨blockBound h, h⟩⟩

private abbrev BlockCoordinates (q : ℕ) {w : ℕ} (zero positive : Fin w → Bool) :=
  Σ i : Fin (2 ^ q), {h : Fin w // lowBand zero positive (theta i.val) h = true}

private noncomputable def placeBlock (q : ℕ) {w : ℕ} (zero positive : Fin w → Bool)
    (x : BlockCoordinates q zero positive) : ↥(blockFinset q zero positive) :=
  ⟨3 ^ q * x.2.val.val + theta x.1.val,
    blockMem.mpr ⟨x.2.val, theta x.1.val, thetaSmallDigits q x.1.val x.1.isLt, x.2.property, rfl⟩⟩

private noncomputable def blockEquiv (q : ℕ) {w : ℕ} (zero positive : Fin w → Bool) :
    BlockCoordinates q zero positive ≃ ↥(blockFinset q zero positive) := by
  apply Equiv.ofBijective (placeBlock q zero positive)
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : 3 ^ q * a.val.val + theta i.val = 3 ^ q * b.val.val + theta j.val :=
      congrArg Subtype.val h
    have hi := digitBound (thetaSmallDigits q i.val i.isLt)
    have hj := digitBound (thetaSmallDigits q j.val j.isLt)
    have htheta : theta i.val = theta j.val := by
      have hm := congrArg (· % (3 ^ q)) he
      simp only [radixRem hi, radixRem hj] at hm
      exact hm
    have hij : i = j := Fin.ext (thetaStrictMono.injective htheta)
    subst j
    have hab : a = b := Subtype.ext (Fin.ext (by
      have hq := congrArg (· / (3 ^ q)) he
      simp only [radixQuot (pow_pos (by decide) _) hi] at hq
      exact hq))
    subst b
    rfl
  · rintro ⟨n, hn⟩
    obtain ⟨h, r, hr, hb, he⟩ := blockMem.mp hn
    obtain ⟨j, hj, hθ⟩ := smallDigitsTheta q r hr
    refine ⟨⟨⟨j, hj⟩, ⟨h, ?_⟩⟩, Subtype.ext ?_⟩
    · simpa only [hθ] using hb
    · change 3 ^ q * h.val + theta j = n
      rw [hθ, ← he]

private theorem blockCard (q : ℕ) {w k : ℕ} (zero positive : Fin w → Bool)
    (hz : Fintype.card {h : Fin w // zero h = true} = k)
    (hu : Fintype.card {h : Fin w // positive h = true} = k) :
    (blockFinset q zero positive).card = 2 ^ q * k := by
  classical
  have hh (i : Fin (2 ^ q)) :
      Fintype.card {h : Fin w // lowBand zero positive (theta i.val) h = true} = k := by
    by_cases he : theta i.val = 0
    · simpa only [lowBand, if_pos he] using hz
    · simpa only [lowBand, if_neg he] using hu
  rw [← Fintype.card_coe, ← Fintype.card_congr (blockEquiv q zero positive)]
  change Fintype.card (Σ i : Fin (2 ^ q), {h : Fin w // lowBand zero positive (theta i.val) h = true}) = _
  simp [Fintype.card_sigma, hh, Nat.mul_comm]

private theorem evenHighCard :
    Fintype.card {h : Fin 3 // evenZero h = true} = 2 ∧
      Fintype.card {h : Fin 3 // evenPositive h = true} = 2 := by decide +kernel

private theorem oddHighCard :
    Fintype.card {h : Fin 9 // oddZero h = true} = 4 ∧
      Fintype.card {h : Fin 9 // oddPositive h = true} = 4 := by decide +kernel

private noncomputable def blockMap {p : ℕ} {s : Finset ℕ} (e : Fin p ≃o s) (j : ℕ) : ℕ :=
  if h : j < p then (e ⟨j, h⟩).val else 0

private theorem blockMapMem {p j : ℕ} {s : Finset ℕ} (e : Fin p ≃o s) (h : j < p) :
    blockMap e j ∈ s := by
  simpa only [blockMap, dif_pos h] using (e ⟨j, h⟩).property

private theorem blockMapMono {p i j : ℕ} {s : Finset ℕ} (e : Fin p ≃o s)
    (hi : i < p) (hj : j < p) (h : i < j) : blockMap e i < blockMap e j := by
  rw [blockMap, dif_pos hi, blockMap, dif_pos hj]
  exact e.strictMono (show (⟨i, hi⟩ : Fin p) < ⟨j, hj⟩ from h)

private theorem firstBlockValues {p seed : ℕ} {s : Finset ℕ} (e : Fin p ≃o s)
    (hp : 1 < p) (hs : 0 < seed) (hzero : 0 ∈ s) (hseed : seed ∈ s)
    (hmin : ∀ x ∈ s, 0 < x → seed ≤ x) : blockMap e 0 = 0 ∧ blockMap e 1 = seed := by
  have hp0 : 0 < p := by omega
  have hzero' : blockMap e 0 = 0 := by
    let i := e.symm ⟨0, hzero⟩
    have hle := e.monotone (show (⟨0, hp0⟩ : Fin p) ≤ i from Nat.zero_le _)
    have hz : (e i).val = 0 := by simp [i]
    have hval : (e ⟨0, hp0⟩).val ≤ (e i).val := hle
    simpa [blockMap, hp0, hz] using hval
  refine ⟨hzero', le_antisymm ?_ (hmin _ (blockMapMem e hp) ?_)⟩
  · let i := e.symm ⟨seed, hseed⟩
    have hv : (e i).val = seed := by simp [i]
    have hi : 1 ≤ i.val := by
      by_contra! h
      have hi0 : i = ⟨0, hp0⟩ := Fin.ext (show i.val = 0 by omega)
      rw [hi0] at hv
      have he0 : (e ⟨0, hp0⟩).val = 0 := by simpa [blockMap, hp0] using hzero'
      rw [he0] at hv
      exact (Nat.ne_of_gt hs) hv.symm
    have hle := e.monotone (show (⟨1, hp⟩ : Fin p) ≤ i from hi)
    have hval : (e ⟨1, hp⟩).val ≤ (e i).val := hle
    simpa only [blockMap, dif_pos hp, hv] using hval
  · have hlt := blockMapMono e hp0 hp (by decide)
    simpa only [hzero'] using hlt

private theorem indexedStrict {d : ℕ} {s : Finset ℕ} (e : Fin (2 ^ d) ≃o s)
    (hbound : ∀ x ∈ s, x < 3 ^ d) : StrictMono (indexedExpansion d (blockMap e)) := by
  intro i j hij
  let p := 2 ^ d
  have hp : 0 < p := pow_pos (by decide : (0 : ℕ) < 2) _
  have hi : i % p < p := Nat.mod_lt _ hp
  have hj : j % p < p := Nat.mod_lt _ hp
  have hquot : i / p ≤ j / p := Nat.div_le_div_right hij.le
  apply highThenLow (hbound _ (blockMapMem e hi))
  rcases lt_or_eq_of_le hquot with hlt | he
  · exact Or.inl (thetaStrictMono hlt)
  · refine Or.inr ⟨congrArg theta he, blockMapMono e hi hj ?_⟩
    have hlt := hij
    rw [radixSplit p i, radixSplit p j, he] at hlt
    exact Nat.lt_of_add_lt_add_left hlt

private theorem indexedRange {d n : ℕ} {s : Finset ℕ} (e : Fin (2 ^ d) ≃o s) :
    inExpansion (3 ^ d) (fun x => x ∈ s) n ↔ ∃ j, indexedExpansion d (blockMap e) j = n := by
  let p := 2 ^ d
  have hp : 0 < p := pow_pos (by decide : (0 : ℕ) < 2) _
  constructor
  · rintro ⟨h, x, hh, hx, rfl⟩
    obtain ⟨j, rfl⟩ := (ternarySmallRange h).mp hh
    let i := e.symm ⟨x, hx⟩
    refine ⟨p * j + i.val, ?_⟩
    change 3 ^ d * theta ((p * j + i.val) / p) + blockMap e ((p * j + i.val) % p) = _
    rw [radixQuot hp i.isLt, radixRem i.isLt]
    simp [blockMap, i.isLt, i]
  · rintro ⟨j, rfl⟩
    exact ⟨theta (j / p), blockMap e (j % p), (ternarySmallRange _).mpr ⟨_, rfl⟩,
      blockMapMem e (Nat.mod_lt _ hp), rfl⟩

private def rowPrefix (g : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => 1 + g i.val

private theorem prefixSucc (g : ℕ → ℕ) (n : ℕ) :
    rowPrefix g (n + 1) = rowPrefix g n ++ [1 + g n] := by
  simp only [rowPrefix, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

private theorem prefixMem {g : ℕ → ℕ} {n i : ℕ} (hi : i < n) : 1 + g i ∈ rowPrefix g n := by
  exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩

private theorem nextOfPrefix {g : ℕ → ℕ} (hmono : StrictMono g)
    (hfree : ∀ a b c : ℕ, g a + g c = 2 * g b → g a = g b ∧ g b = g c)
    (hcover : ∀ z, g 1 < z → z ∉ Set.range g →
      ∃ a b : ℕ, g a < g b ∧ g a + z = 2 * g b) (j : ℕ) :
    next (rowPrefix g (j + 2)) = 1 + g (j + 2) := by
  have hlast : (rowPrefix g (j + 2)).getLastD 0 = 1 + g (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, prefixSucc]
    simp
  unfold next
  have hstep : g (j + 1) < g (j + 2) := hmono (by omega)
  have hvalid : 1 + g (j + 2) ∈
      {k | (rowPrefix g (j + 2)).getLastD 0 < k ∧
        ∀ x ∈ rowPrefix g (j + 2), ∀ y ∈ rowPrefix g (j + 2), x + k ≠ 2 * y} := by
    refine ⟨by rw [hlast]; omega, ?_⟩
    intro x hx y hy he
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
    have hbad := (hfree a.val b.val (j + 2) (by omega)).2
    exact (ne_of_lt (hmono b.isLt)) hbad
  refine le_antisymm (Nat.sInf_le hvalid) ?_
  · apply le_csInf ⟨_, hvalid⟩
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := hk
    rw [hlast] at hk₁
    by_contra! hk₃
    let z := k - 1
    have hz₁ : g (j + 1) < z := by omega
    have hz₂ : z < g (j + 2) := by omega
    have hzSeed : g 1 < z := lt_of_le_of_lt (hmono.monotone (by omega)) hz₁
    have hnot : z ∉ Set.range g := by
      rintro ⟨a, ha⟩
      have ha₂ : a < j + 2 := hmono.lt_iff_lt.mp (ha ▸ hz₂)
      have hale := hmono.monotone (show a ≤ j + 1 by omega)
      omega
    obtain ⟨a, b, hab, hsum⟩ := hcover z hzSeed hnot
    have hb : g b < z := by omega
    have ha : g a < z := hab.trans hb
    have hai : a < j + 2 := hmono.lt_iff_lt.mp (ha.trans hz₂)
    have hbi : b < j + 2 := hmono.lt_iff_lt.mp (hb.trans hz₂)
    exact hk₂ _ (prefixMem hai) _ (prefixMem hbi) (by omega)

private theorem greedyRow {m : ℕ} {g : ℕ → ℕ} (hzero : g 0 = 0)
    (hseed : 1 + g 1 = second m) (hmono : StrictMono g)
    (hfree : ∀ a b c : ℕ, g a + g c = 2 * g b → g a = g b ∧ g b = g c)
    (hcover : ∀ z, g 1 < z → z ∉ Set.range g → ∃ a b : ℕ, g a < g b ∧ g a + z = 2 * g b) :
    ∀ n, 1 ≤ n → T m n = 1 + g (n - 1) := by
  have ht : ∀ j, tab m j = rowPrefix g (j + 2) := by
    intro j
    induction j with
    | zero =>
      change [1, second m] = rowPrefix g 2
      simp [rowPrefix, List.ofFn_succ, hzero, hseed]
    | succ j ih =>
      rw [tab, ih, nextOfPrefix hmono hfree hcover]
      change _ = rowPrefix g ((j + 2) + 1)
      conv_rhs => rw [prefixSucc]
  intro n _
  unfold T
  rw [ht]
  have hi : n - 1 < (rowPrefix g (n - 1 + 2)).length := by simp [rowPrefix]
  rw [List.getD_eq_getElem (rowPrefix g (n - 1 + 2)) 0 hi]
  simp only [rowPrefix, List.getElem_ofFn]

private def bandStarts {w : ℕ} (seed : ℕ) (zero positive : Fin w → Bool) : Prop :=
  (∃ h : Fin w, h.val = 0 ∧ zero h = true) ∧
  (∃ h : Fin w, h.val = seed ∧ zero h = true) ∧
  (∀ h : Fin w, zero h = true → h.val = 0 ∨ seed ≤ h.val) ∧
  (∀ h : Fin w, positive h = true → seed ≤ h.val)

private theorem evenStart : bandStarts 1 evenZero evenPositive := by
  unfold bandStarts
  and_intros <;> decide +kernel

private theorem oddStart : bandStarts 2 oddZero oddPositive := by
  unfold bandStarts
  and_intros <;> decide +kernel

private theorem blockStarts {q w seed : ℕ} {zero positive : Fin w → Bool}
    (h : bandStarts seed zero positive) :
    0 ∈ blockFinset q zero positive ∧ 3 ^ q * seed ∈ blockFinset q zero positive ∧
      ∀ x ∈ blockFinset q zero positive, 0 < x → 3 ^ q * seed ≤ x := by
  have h0 : smallDigits q 0 := by
    simpa only [thetaZero] using thetaSmallDigits q 0 (pow_pos (by decide) _)
  obtain ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩, hz, hu⟩ := h
  refine ⟨blockMem.mpr ⟨a, 0, h0, ?_, ?_⟩, blockMem.mpr ⟨b, 0, h0, ?_, ?_⟩, ?_⟩
  · simp [lowBand, hza]
  · simp [ha]
  · simp [lowBand, hzb]
  · simp [hb]
  · intro x hx hpos
    obtain ⟨t, r, _, ht, rfl⟩ := blockMem.mp hx
    have hle : seed ≤ t.val := by
      by_cases hr : r = 0
      · have hz' : zero t = true := by simpa [lowBand, hr] using ht
        rcases hz t hz' with hbad | hgood
        · simp [hr, hbad] at hpos
        · exact hgood
      · exact hu t (by simpa [lowBand, hr] using ht)
    exact (Nat.mul_le_mul_left _ hle).trans (Nat.le_add_right _ _)

private theorem radixCoordinates {q w n : ℕ} (hn : n < 3 ^ q * w) :
    ∃ (t : Fin w) (r : ℕ), r < 3 ^ q ∧ n = 3 ^ q * t.val + r := by
  have hp : 0 < 3 ^ q := pow_pos (by decide) _
  have ht : n / 3 ^ q < w := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hn)
  exact ⟨⟨n / 3 ^ q, ht⟩, n % 3 ^ q, Nat.mod_lt _ hp, radixSplit _ _⟩

private theorem rowFromBands (m q : ℕ) {w k seed : ℕ} (zero positive : Fin w → Bool)
    (stableZero : bandStable seed zero) (stablePositive : bandStable seed positive)
    (coverMixed : bandsCover seed zero positive) (coverBoth : bandsCover seed positive positive)
    (starts : bandStarts seed zero positive)
    (cardZero : Fintype.card {h : Fin w // zero h = true} = k)
    (cardPositive : Fintype.card {h : Fin w // positive h = true} = k)
    (hseed : 0 < seed) (hsecond : 1 + 3 ^ q * seed = second m)
    (hM : 3 ^ q * w = 3 ^ ((m + 3) / 2)) (hP : 2 ^ q * k = 2 ^ ((m + 3) / 2)) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ ((m + 3) / 2) ∧
      ∃ f : ℕ → ℤ, (∀ n, f (n + P) = f n) ∧
      ∀ n : ℕ, 1 ≤ n → (T m n : ℤ) = (S n : ℤ) + f n := by
  let d := (m + 3) / 2
  let s := blockFinset q zero positive
  have hs : s.card = 2 ^ d := (blockCard q zero positive cardZero cardPositive).trans hP
  let e := s.orderIsoOfFin hs
  let g := indexedExpansion d (blockMap e)
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hp : 1 < 2 ^ d := Nat.one_lt_pow hd (by decide)
  have hm : 0 < 3 ^ d := pow_pos (by decide) _
  have hbound (x : ℕ) (hx : x ∈ s) : x < 3 ^ d := by
    rw [← hM]
    exact blockBound (blockMem.mp hx)
  obtain ⟨hs0, hsSeed, hsMin⟩ := blockStarts (q := q) starts
  obtain ⟨hb0, hb1⟩ := firstBlockValues e hp (Nat.mul_pos (pow_pos (by decide) _) hseed)
    hs0 hsSeed hsMin
  have hg0 : g 0 = 0 := by simp [g, indexedExpansion, thetaZero, hb0]
  have hg1 : g 1 = 3 ^ q * seed := by
    simp [g, indexedExpansion, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, thetaZero, hb1]
  have hmem (n : ℕ) : inExpansion (3 ^ d) (fun x => x ∈ s) (g n) :=
    (indexedRange e).mpr ⟨n, rfl⟩
  have hthree (a b c : ℕ) (h : g a + g c = 2 * g b) : g a = g b ∧ g b = g c := by
    refine expansionThreeFree hm ?_ (hmem a) (hmem b) (hmem c) h
    intro x y z hx hy hz hc
    rw [← hM] at hc
    exact blockThreeFreeMod stableZero stablePositive (blockMem.mp hx) (blockMem.mp hy)
      (blockMem.mp hz) hc
  have hcoverMod (n : ℕ) (hn : n < 3 ^ d) (hnot : n ∉ s) :
      ∃ x y, x ∈ s ∧ y ∈ s ∧ x < y ∧ x + n ≡ 2 * y [MOD 3 ^ d] := by
    rw [← hM] at hn
    obtain ⟨t, r, hr, he⟩ := radixCoordinates hn
    have hnt : ¬ inBlock q zero positive (3 ^ q * t.val + r) := by
      rw [← he]
      exact fun h => hnot (blockMem.mpr h)
    obtain ⟨a, b, ha, hb, hab, hc⟩ := blockCoverageMod stableZero stablePositive coverMixed coverBoth hr hnt
    exact ⟨a, b, blockMem.mpr ha, blockMem.mpr hb, hab, by simpa only [← he, hM] using hc⟩
  have hcoverExact (n : ℕ) (hsn : 3 ^ q * seed < n) (hn : n < 3 ^ d) (hnot : n ∉ s) :
      ∃ x y, x ∈ s ∧ y ∈ s ∧ x < y ∧ x + n = 2 * y := by
    rw [← hM] at hn
    obtain ⟨t, r, hr, he⟩ := radixCoordinates hn
    have hnt : ¬ inBlock q zero positive (3 ^ q * t.val + r) := by
      rw [← he]
      exact fun h => hnot (blockMem.mpr h)
    have ht : seed ≤ t.val := by
      have hdvd : seed ≤ n / 3 ^ q := (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr
        (by simpa [Nat.mul_comm] using hsn.le)
      rw [he, radixQuot (pow_pos (by decide) _) hr] at hdvd
      exact hdvd
    obtain ⟨a, b, ha, hb, hab, hc⟩ := blockCoverageExact stableZero stablePositive coverMixed coverBoth hr ht hnt
    exact ⟨a, b, blockMem.mpr ha, blockMem.mpr hb, hab, by simpa only [← he] using hc⟩
  have hgap (z : ℕ) (hz : g 1 < z) (hnot : z ∉ Set.range g) :
      ∃ a b : ℕ, g a < g b ∧ g a + z = 2 * g b := by
    rw [hg1] at hz
    have hnexp : ¬ inExpansion (3 ^ d) (fun x => x ∈ s) z := fun h =>
      hnot ((indexedRange e).mp h)
    obtain ⟨x, y, hx, hy, hxy, hsum⟩ := expansionCoverage hm hbound hcoverMod hcoverExact hz hnexp
    obtain ⟨a, ha⟩ := (indexedRange e).mp hx
    obtain ⟨b, hb⟩ := (indexedRange e).mp hy
    have ha' : g a = x := ha
    have hb' : g b = y := hb
    exact ⟨a, b, by rwa [ha', hb'], by rwa [ha', hb']⟩
  have hgSecond : 1 + g 1 = second m := by rw [hg1, hsecond]
  exact periodicFromIndexed (blockMap e) (greedyRow hg0 hgSecond
    (indexedStrict e hbound) hthree hgap)

theorem wholeRow (m : ℕ) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ ((m + 3) / 2) ∧
      ∃ f : ℕ → ℤ, (∀ n, f (n + P) = f n) ∧
      ∀ n : ℕ, 1 ≤ n → (T m n : ℤ) = (S n : ℤ) + f n := by
  by_cases h : m % 2 = 0
  · have hd : (m + 3) / 2 = m / 2 + 1 := by omega
    exact rowFromBands m (m / 2) evenZero evenPositive evenTable.1 evenTable.2.1
      evenTable.2.2.1 evenTable.2.2.2 evenStart evenHighCard.1 evenHighCard.2
      (by decide) (by simp [second, h]) (by simp [hd, pow_succ]) (by simp [hd, pow_succ])
  · have hm : m % 2 = 1 := by omega
    have hd : (m + 3) / 2 = m / 2 + 2 := by omega
    exact rowFromBands m (m / 2) oddZero oddPositive oddTable.1 oddTable.2.1
      oddTable.2.2.1 oddTable.2.2.2 oddStart oddHighCard.1 oddHighCard.2
      (by decide) (by simp [second, hm, Nat.mul_comm]) (by simp [hd, pow_add]) (by simp [hd, pow_add])

end OMA.Loop4.StanleyRow

theorem OMA.solution : type_of% @OMA.S_oeis_a093682.main :=
  OMA.Loop4.StanleyRow.wholeRow
