import OMAReductions.R_oeis_a230563_R1

-- Credit: @Wineondili

namespace OMA.R_oeis_a230563_R1_H1_R1

private theorem filter_nonneg (f : ℕ → ℤ) (r : ℤ) (hr : 0 ≤ r)
    (h0 : 0 ≤ f 0) (step : ∀ n, 0 ≤ f (n + 1) - r * f n) : ∀ n, 0 ≤ f n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => linarith only [step n, mul_nonneg hr ih]

/-- For positive ordered triples of equal sum, a decrease in the second elementary
symmetric function and an increase in the centered product force strict order of
all power sums of degree at least three. Either comparison can be an equality. -/
theorem power_sum_comparison (a b c u v w : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hs : a + b + c = u + v + w)
    (hpair : a * b + a * c + b * c ≤ u * v + u * w + v * w)
    (hcenter : (a + b + c) * (a * b + a * c + b * c) + 3 * (u * v * w) ≤
      (a + b + c) * (u * v + u * w + v * w) + 3 * (a * b * c))
    (hne : a * b + a * c + b * c < u * v + u * w + v * w ∨ u * v * w < a * b * c)
    (k : ℕ) (hk : 3 ≤ k) : u ^ k + v ^ k + w ^ k < a ^ k + b ^ k + c ^ k := by
  let q := u * v + u * w + v * w - (a * b + a * c + b * c)
  let d := a * b * c - u * v * w
  let s := a + b + c
  let D (n : ℕ) := a ^ n + b ^ n + c ^ n - (u ^ n + v ^ n + w ^ n)
  let G (n : ℕ) := D (n + 1) - w * D n
  let H (n : ℕ) := G (n + 1) - v * G n
  have hq : 0 ≤ q := sub_nonneg.mpr hpair
  have hcenter' : 0 ≤ s * q + 3 * d := by
    dsimp [s, q, d]
    linarith only [hcenter]
  have hb : 0 ≤ b := by omega
  have hc : 0 ≤ c := by omega
  have weighted (n : ℕ) : 0 ≤ 3 * (a ^ (n + 1) + b ^ (n + 1) + c ^ (n + 1)) - s * (a ^ n + b ^ n + c ^ n) := by
    have pair (i j : ℤ) (hi : 0 ≤ i) (hij : i ≤ j) :=
      mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr (pow_le_pow_left₀ hi hij n))
    dsimp [s]
    simp only [pow_succ]
    linarith only [pair a b ha.le hab, pair a c ha.le (hab.trans hbc), pair b c hb hbc]
  have factor (t : ℤ) (h : (t - a) * (t - b) * (t - c) = 0) :
      (t - u) * (t - v) * (t - w) = q * t + d := by
    dsimp [q,d]
    linear_combination h + t ^ 2 * hs
  have filtered (n : ℕ) : H (n + 1) - u * H n =
      q * (a ^ (n + 1) + b ^ (n + 1) + c ^ (n + 1)) + d * (a ^ n + b ^ n + c ^ n) := by
    calc
      _ = (a - u) * (a - v) * (a - w) * a ^ n + (b - u) * (b - v) * (b - w) * b ^ n +
            (c - u) * (c - v) * (c - w) * c ^ n := by
        dsimp [H,G,D]
        simp only [pow_succ]
        ring
      _ = _ := by
        rw [factor a (by simp), factor b (by simp), factor c (by simp)]
        simp only [pow_succ]
        ring
  have hstep (n : ℕ) : 0 ≤ H (n + 1) - u * H n := by
    rw [filtered]
    have hsum : 0 ≤ a ^ n + b ^ n + c ^ n :=
      add_nonneg (add_nonneg (pow_nonneg ha.le _) (pow_nonneg hb _)) (pow_nonneg hc _)
    linarith only [mul_nonneg hq (weighted n), mul_nonneg hcenter' hsum]
  have d0 : D 0 = 0 := by simp [D]
  have d1 : D 1 = 0 := by simp [D, hs]
  have d2 : D 2 = 2 * q := by
    dsimp [D,q]
    linear_combination (a + b + c + u + v + w) * hs
  have d3 : D 3 = 3 * (s * q + d) := by
    have cubic (i j l : ℤ) : i ^ 3 + j ^ 3 + l ^ 3 =
        (i + j + l) ^ 3 - 3 * (i + j + l) * (i * j + i * l + j * l) + 3 * (i * j * l) := by ring
    dsimp [D,s,q,d]
    rw [cubic a b c, cubic u v w, ← hs]
    ring
  have g0 : G 0 = 0 := by simp [G, d0, d1]
  have h0 : H 0 = 2 * q := by
    change G 1 - v * G 0 = _
    rw [g0]
    change D 2 - w * D 1 - v * 0 = _
    simp [d1,d2]
  have hH := filter_nonneg H u hu.le (by rw [h0]; omega) hstep
  have hG := filter_nonneg G v (by omega) g0.ge hH
  have hD := filter_nonneg D w (by omega) d0.ge hG
  have mono : Monotone D := monotone_nat_of_le_succ fun n => by
    have hg := hG n
    change 0 ≤ D (n + 1) - w * D n at hg
    linarith only [hg, mul_nonneg (show 0 ≤ w - 1 by omega) (hD n)]
  have strict3 : 0 < D 3 := by
    rw [d3]
    rcases hne with h | h
    · have qpos : 0 < q := sub_pos.mpr h
      have spos : 0 < s := by dsimp [s]; omega
      linarith only [mul_pos spos qpos, hcenter']
    · have dpos : 0 < d := sub_pos.mpr h
      have spos : 0 ≤ s := by dsimp [s]; omega
      linarith only [mul_nonneg spos hq, dpos]
  exact sub_pos.mp (strict3.trans_le (mono hk))

private theorem ordered_roots (a b c u v w : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (huv : u ≤ v) (hvw : v ≤ w) (hs : a + b + c = u + v + w)
    (hq : a * b + a * c + b * c = u * v + u * w + v * w) (hd : a * b * c = u * v * w) :
    a = u ∧ b = v ∧ c = w := by
  have roots (t : ℤ) : (t = a ∨ t = b ∨ t = c) ↔ (t = u ∨ t = v ∨ t = w) := by
    have poly : (t - a) * (t - b) * (t - c) = (t - u) * (t - v) * (t - w) := by
      linear_combination - t ^ 2 * hs + t * hq - hd
    simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using
      (show (t - a) * (t - b) * (t - c) = 0 ↔ (t - u) * (t - v) * (t - w) = 0 by rw [poly])
  have ha := (roots a).mp (Or.inl rfl)
  have hu := (roots u).mpr (Or.inl rfl)
  have hc := (roots c).mp (Or.inr (Or.inr rfl))
  have hw := (roots w).mpr (Or.inr (Or.inr rfl))
  omega

/-- The largest base, the sum of the largest two, and the full sum cannot
all increase in a nontrivial collision. The divided differences of the power
function are positive and increase along the pair of ordered triples. -/
theorem tail_rigidity (a b c u v w : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (k : ℕ) (hk : 2 ≤ k)
    (he : a ^ k + b ^ k + c ^ k = u ^ k + v ^ k + w ^ k)
    (hs : a + b + c ≤ u + v + w) (ht : b + c ≤ v + w) (hl : c ≤ w) :
    a = u ∧ b = v ∧ c = w := by
  let F (x y : ℤ) := ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)
  have fpos : 0 < F a u := Finset.sum_pos
    (fun i _ => mul_pos (pow_pos ha _) (pow_pos hu _)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have compare (x y X Y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxX : x ≤ X) (hyY : y ≤ Y) :
      F x y ≤ F X Y ∧ (F x y = F X Y → x = X ∧ y = Y) := by
    have term (i : ℕ) (_ : i ∈ Finset.range k) : x ^ i * y ^ (k - 1 - i) ≤ X ^ i * Y ^ (k - 1 - i) :=
      mul_le_mul (pow_le_pow_left₀ hx hxX _) (pow_le_pow_left₀ hy hyY _)
        (pow_nonneg hy _) (pow_nonneg (hx.trans hxX) _)
    refine ⟨Finset.sum_le_sum term, ?_⟩
    intro same
    have each := (Finset.sum_eq_sum_iff_of_le term).mp same
    have last := each (k - 1) (Finset.mem_range.mpr (by omega))
    have first := each 0 (Finset.mem_range.mpr (by omega))
    exact ⟨(pow_left_inj₀ hx (hx.trans hxX) (by omega : k - 1 ≠ 0)).mp (by simpa using last),
      (pow_left_inj₀ hy (hy.trans hyY) (by omega : k - 1 ≠ 0)).mp (by simpa using first)⟩
  obtain ⟨h12,e12⟩ := compare a u b v ha.le hu.le hab huv
  obtain ⟨h23,e23⟩ := compare b v c w (ha.le.trans hab) (hu.le.trans huv) hbc hvw
  have term (x y : ℤ) : F x y * (x - y) = x ^ k - y ^ k := geom_sum₂_mul x y k
  have vanish : (u + v + w - (a + b + c)) * F a u + (v + w - (b + c)) * (F b v - F a u)
        + (w - c) * (F c w - F b v) = 0 := by
    linear_combination - he - term a u - term b v - term c w
  have z1 := mul_nonneg (sub_nonneg.mpr hs) fpos.le
  have z2 := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h12)
  have z3 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h23)
  have eqs : u + v + w - (a + b + c) = 0 := (mul_eq_zero.mp (by linarith only [vanish,z1,z2,z3] :
    (u + v + w - (a + b + c)) * F a u = 0)).resolve_right fpos.ne'
  have eqt := mul_eq_zero.mp (by linarith only [vanish,z1,z2,z3] :
    (v + w - (b + c)) * (F b v - F a u) = 0)
  have eql := mul_eq_zero.mp (by linarith only [vanish,z1,z2,z3] : (w - c) * (F c w - F b v) = 0)
  rcases eqt with ht0 | h12'
  · rcases eql with hl0 | h23'
    · omega
    · obtain ⟨_,_⟩ := e23 (sub_eq_zero.mp h23').symm
      omega
  · obtain ⟨_,_⟩ := e12 (sub_eq_zero.mp h12').symm
    rcases eql with hl0 | h23'
    · omega
    · obtain ⟨_,_⟩ := e23 (sub_eq_zero.mp h23').symm
      omega

/-- Under the two strict moment conditions, equal higher power sums force the
pattern a < u ≤ v < b ≤ c < w. This also eliminates every shared-base case. -/
theorem interlacing (a b c u v w : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hs : a + b + c = u + v + w)
    (hpair : a * b + a * c + b * c < u * v + u * w + v * w)
    (hcenter : (a + b + c) * (u * v + u * w + v * w) + 3 * (a * b * c) < (a + b + c) * (a * b + a * c + b * c) + 3 * (u * v * w))
    (k : ℕ) (hk : 2 ≤ k) (he : a ^ k + b ^ k + c ^ k = u ^ k + v ^ k + w ^ k) :
    a < u ∧ v < b ∧ c < w := by
  let q := u * v + u * w + v * w - (a * b + a * c + b * c)
  let t := u * v * w - a * b * c
  have hq : 0 < q := sub_pos.mpr hpair
  have centered : (a + b + c) * q < 3 * t := by dsimp [q,t]; linarith only [hcenter]
  have left : u * q < t := by
    linarith only [centered, mul_nonneg (show 0 ≤ a + b + c - 3 * u by omega) hq.le]
  have root : (u - a) * (u - b) * (u - c) = t - u * q := by
    dsimp [q,t]
    linear_combination - u ^ 2 * hs
  have hau : a < u := by
    by_contra! hh
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr (hh.trans hab)))
      (sub_nonpos.mpr (hh.trans (hab.trans hbc)))
    linarith only [root, hneg, left]
  have hcw : c < w := by
    by_contra! hwc
    have := tail_rigidity u v w a b c hu huv hvw ha hab hbc k hk he.symm hs.ge (by omega) hwc
    omega
  exact ⟨hau, by omega, hcw⟩

/-- Once the input differences of a positive-initial sequence stay strictly
negative after first becoming nonpositive, its values obey the same rule. -/
private theorem descend_filter (X : ℕ → ℤ) (r : ℤ) (hr : 0 < r) (h0 : 0 < X 0)
    (step : ∀ n, X (n + 1) - r * X n ≤ 0 → X (n + 2) - r * X (n + 1) < 0) :
    ∀ n, X n ≤ 0 → X (n + 1) < 0 := by
  have aux (n : ℕ) : X n ≤ 0 → X (n + 1) - r * X n < 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      apply step n
      by_cases prev : X n ≤ 0
      · exact (ih prev).le
      · linarith only [hn, mul_pos hr (lt_of_not_ge prev)]
  intro n hn
  linarith only [aux n hn, mul_nonpos_of_nonneg_of_nonpos hr.le hn]

/-- In the interlacing, equal-sum case with the indicated orientation,
the first nonpositive power difference after degree one is followed only by
strictly negative values. Thus at most one integer degree at least two can tie. -/
theorem single_crossing (a b c u v w : ℤ) (ha : 0 < a) (hau : a < u) (huv : u ≤ v)
    (hvb : v < b) (hbc : b ≤ c) (hcw : c < w) (hs : a + b + c = u + v + w)
    (hpair : a * b + a * c + b * c < u * v + u * w + v * w) (k : ℕ) (hk : 2 ≤ k)
    (he : a ^ k + b ^ k + c ^ k ≤ u ^ k + v ^ k + w ^ k) :
    ∀ j : ℕ, k < j → a ^ j + b ^ j + c ^ j < u ^ j + v ^ j + w ^ j := by
  let D (n : ℕ) := a ^ n + b ^ n + c ^ n - (u ^ n + v ^ n + w ^ n)
  let G (n : ℕ) := D (n + 1) - a * D n
  let H (n : ℕ) := G (n + 1) - v * G n
  have allneg (n : ℕ) : H (n + 1) - c * H n < 0 := by
    have formula : H (n + 1) - c * H n =
        (b - a) * (b - v) * (b - c) * b ^ n - (u - a) * (u - v) * (u - c) * u ^ n -
          (w - a) * (w - v) * (w - c) * w ^ n := by
      dsimp [H,G,D]
      simp only [pow_succ]
      ring
    rw [formula]
    have hb : 0 ≤ b := by omega
    have hu : 0 ≤ u := by omega
    have hw : 0 < w := by omega
    have bb := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by omega : 0 ≤ b - a) (by omega : 0 ≤ b - v))
        (by omega : b - c ≤ 0)) (pow_nonneg hb n)
    have uu := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ u - a) (by omega : u - v ≤ 0))
      (by omega : u - c ≤ 0)) (pow_nonneg hu n)
    have ww := mul_pos (mul_pos (mul_pos (by omega : 0 < w - a) (by omega : 0 < w - v))
      (by omega : 0 < w - c)) (pow_pos hw n)
    linarith only [bb,uu,ww]
  have d1 : D 1 = 0 := by simp [D,hs]
  have d2 : 0 < D 2 := by
    have id : D 2 = 2 * ((u * v + u * w + v * w) - (a * b + a * c + b * c)) := by
      dsimp [D]
      linear_combination (a + b + c + u + v + w) * hs
    rw [id]
    omega
  have g1 : 0 < G 1 := by simpa [G,d1] using d2
  have hdown (n : ℕ) (hn : H n ≤ 0) : H (n + 1) < 0 := by
    linarith only [allneg n, mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ c) hn]
  have gdown : ∀ n, G (n + 1) ≤ 0 → G (n + 2) < 0 :=
    descend_filter (fun n => G (n + 1)) v (by omega) g1 (fun n => hdown (n + 1))
  have ddown : ∀ n, D (n + 2) ≤ 0 → D (n + 3) < 0 :=
    descend_filter (fun n => D (n + 2)) a ha d2 (fun n => gdown (n + 1))
  have persist (n : ℕ) (hn : 2 ≤ n) (hd : D n ≤ 0) : D (n + 1) < 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [Nat.add_comm 2 t, Nat.add_assoc] using ddown t (by simpa [Nat.add_comm] using hd)
  intro j hj
  have start := persist k hk (sub_nonpos.mpr he)
  have rest (n : ℕ) : D ((k + 1) + n) < 0 := by
    induction n with
    | zero => simpa using start
    | succ n ih => exact persist ((k + 1) + n) (by omega) ih.le
  have hidx : (k + 1) + (j - (k + 1)) = j := by omega
  have hj' := rest (j - (k + 1))
  rw [hidx] at hj'
  exact sub_neg.mp hj'

/-- An explicit upper endpoint for locating the change of sign. -/
theorem crossing_bound (a b c u v w : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (hc : 0 < c) (hcw : c < w) :
    a ^ (2 * c) + b ^ (2 * c) + c ^ (2 * c) < u ^ (2 * c) + v ^ (2 * c) + w ^ (2 * c) := by
  have bin (n : ℕ) : (c + n) * c ^ n ≤ c * (c + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lift := Nat.mul_le_mul_right (c + 1) ih
      rw [pow_succ, pow_succ]
      nlinarith only [lift, Nat.zero_le (n * c ^ n)]
  have endpoint := bin (2 * c)
  have three : 3 * c ^ (2 * c) ≤ (c + 1) ^ (2 * c) := by
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [endpoint] :
      c * (3 * c ^ (2 * c)) ≤ c * (c + 1) ^ (2 * c)) hc
  have aa := Nat.pow_le_pow_left (hab.trans hbc) (2 * c)
  have bb := Nat.pow_le_pow_left hbc (2 * c)
  have far := Nat.pow_le_pow_left (show c + 1 ≤ w by omega) (2 * c)
  have positive := pow_pos hu (2 * c)
  omega

theorem collision_modulus {p a b c u v w : ℕ} (hp : 0 < p)
    (he : a ^ p + b ^ p + c ^ p = u ^ p + v ^ p + w ^ p) (q : ℕ) (hq : q.Prime) (hqp : q - 1 ∣ p - 1) :
    q ∣ (u + v + w) - (a + b + c) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,hm⟩ := hqp
  have frob (t : ZMod q) : t ^ p = t := by
    by_cases hz : t = 0
    · simp [hz, hp.ne']
    calc
      t ^ p = t ^ ((q - 1) * m + 1) := by congr 1; omega
      _ = t := by rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
  have eqmod := congrArg (fun n : ℕ => (n : ZMod q)) he
  push_cast at eqmod
  simp only [frob] at eqmod
  apply Nat.ModEq.dvd'
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact eqmod)

private theorem same_sum_cases (a b c u v w : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hs : a + b + c = u + v + w)
    (k : ℕ) (hk : 3 ≤ k) (he : a ^ k + b ^ k + c ^ k = u ^ k + v ^ k + w ^ k) :
    (a = u ∧ b = v ∧ c = w) ∨
      (a * b + a * c + b * c < u * v + u * w + v * w ∧
        (a + b + c) * (u * v + u * w + v * w) + 3 * (a * b * c) < (a + b + c) * (a * b + a * c + b * c) + 3 * (u * v * w)) ∨
      (u * v + u * w + v * w < a * b + a * c + b * c ∧
        (u + v + w) * (a * b + a * c + b * c) + 3 * (u * v * w) < (u + v + w) * (u * v + u * w + v * w) + 3 * (a * b * c)) := by
  let A := a * b + a * c + b * c
  let B := u * v + u * w + v * w
  let U := a * b * c
  let V := u * v * w
  let s := a + b + c
  change (_ ∧ _ ∧ _) ∨ (A < B ∧ s * B + 3 * U < s * A + 3 * V) ∨
    (B < A ∧ (u + v + w) * A + 3 * V < (u + v + w) * B + 3 * U)
  rw [← hs]
  have ab (h : A ≤ B) (hc : s * A + 3 * V ≤ s * B + 3 * U) (hd : A < B ∨ V < U) : False :=
    (power_sum_comparison a b c u v w ha hab hbc hu huv hvw hs h hc hd k hk).ne he.symm
  have ba (h : B ≤ A) (hc : s * B + 3 * U ≤ s * A + 3 * V) (hd : B < A ∨ U < V) : False :=
    (power_sum_comparison u v w a b c hu huv hvw ha hab hbc hs.symm h
      (by change (u + v + w) * B + 3 * U ≤ (u + v + w) * A + 3 * V; rw [← hs]; exact hc) hd k hk).ne he
  rcases lt_trichotomy A B with h | h | h
  · exact Or.inr (Or.inl ⟨h, lt_of_not_ge fun hc => ab h.le hc (Or.inl h)⟩)
  · rcases lt_trichotomy U V with h' | h' | h'
    · exact (ba h.ge (by rw [h]; omega) (Or.inr h')).elim
    · exact Or.inl (ordered_roots a b c u v w hab hbc huv hvw hs h h')
    · exact (ab h.le (by rw [h]; omega) (Or.inr h')).elim
  · exact Or.inr (Or.inr ⟨h, lt_of_not_ge fun hc => ba h.le hc (Or.inl h)⟩)

/-- The first, second and kth power sums determine a sorted positive triple
for every k at least three. -/
theorem three_moment_rigidity (a b c u v w : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hs : a + b + c = u + v + w)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = u ^ 2 + v ^ 2 + w ^ 2)
    (k : ℕ) (hk : 3 ≤ k) (he : a ^ k + b ^ k + c ^ k = u ^ k + v ^ k + w ^ k) :
    a = u ∧ b = v ∧ c = w := by
  have hp : 2 * (a * b + a * c + b * c) = 2 * (u * v + u * w + v * w) := by
    linear_combination (a + b + c + u + v + w) * hs - hsq
  rcases same_sum_cases a b c u v w ha hab hbc hu huv hvw hs k hk he with h | ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · omega
  · omega

private theorem different_sums {p a b c u v w : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hk : 2 ≤ p)
    (hs : a + b + c < u + v + w) (he : a ^ p + b ^ p + c ^ p = u ^ p + v ^ p + w ^ p) : w < c ∨ v + w < b + c := by
  by_contra! h
  have h' := tail_rigidity (a : ℤ) b c u v w (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hu)
    (by exact_mod_cast huv) (by exact_mod_cast hvw) p hk (by exact_mod_cast he)
    (by exact_mod_cast hs.le) (by exact_mod_cast h.2) (by exact_mod_cast h.1)
  omega

/-- Different sums of bases can survive only if their positive difference is
divisible by every prime q for which q-1 divides p-1. At least one of the
two upper tail sums must decrease as the total increases. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ a b c u v w : ℕ,
  0 < a → a ≤ b → b ≤ c → 0 < u → u ≤ v → v ≤ w →
  a + b + c < u + v + w → (w < c ∨ v + w < b + c) →
  (∀ q : ℕ, q.Prime → q - 1 ∣ p - 1 → q ∣ (u + v + w) - (a + b + c)) →
  a ^ p + b ^ p + c ^ p ≠ u ^ p + v ^ p + w ^ p

/-- For equal sums of bases orient by increasing second elementary symmetric
function. At the unique change of sign, rule out an exact tie when its
index is a prime at least seven. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ a b c u v w : ℕ,
  0 < a → a < u → u ≤ v → v < b → b ≤ c → c < w →
  a + b + c = u + v + w → a * b + a * c + b * c < u * v + u * w + v * w →
  (a + b + c) * (u * v + u * w + v * w) + 3 * (a * b * c) < (a + b + c) * (a * b + a * c + b * c) + 3 * (u * v * w) →
  p < 2 * c →
  u ^ (p - 1) + v ^ (p - 1) + w ^ (p - 1) < a ^ (p - 1) + b ^ (p - 1) + c ^ (p - 1) →
  a ^ p + b ^ p + c ^ p ≤ u ^ p + v ^ p + w ^ p → a ^ p + b ^ p + c ^ p < u ^ p + v ^ p + w ^ p

theorem main : H1 → H2 → OMA.R_oeis_a230563_R1.H1 := by
  intro unequal equal p hprime h7 a b c u v w ha hab hbc hu huv hvw he
  have crossed {i j l r t m : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjl : j ≤ l)
      (hr : 0 < r) (hrt : r ≤ t) (htm : t ≤ m) (hs : i + j + l = r + t + m)
      (hq : i * j + i * l + j * l < r * t + r * m + t * m)
      (hd : (i + j + l) * (r * t + r * m + t * m) + 3 * (i * j * l) < (i + j + l) * (i * j + i * l + j * l) + 3 * (r * t * m))
      (hp : i ^ p + j ^ p + l ^ p = r ^ p + t ^ p + m ^ p) : False := by
    have pat := interlacing (i : ℤ) j l r t m (by exact_mod_cast hi)
      (by exact_mod_cast hij) (by exact_mod_cast hjl) (by exact_mod_cast hr)
      (by exact_mod_cast hrt) (by exact_mod_cast htm) (by exact_mod_cast hs)
      (by exact_mod_cast hq) (by exact_mod_cast hd) p (by omega) (by exact_mod_cast hp)
    obtain ⟨hir,htj,hlm⟩ : i < r ∧ t < j ∧ l < m := by exact_mod_cast pat
    have later (n z : ℕ) (hn : 2 ≤ n) (hnz : n < z)
        (hh : i ^ n + j ^ n + l ^ n ≤ r ^ n + t ^ n + m ^ n) : i ^ z + j ^ z + l ^ z < r ^ z + t ^ z + m ^ z := by
      exact_mod_cast single_crossing (i : ℤ) j l r t m (by exact_mod_cast hi)
        (by exact_mod_cast hir) (by exact_mod_cast hrt) (by exact_mod_cast htj)
        (by exact_mod_cast hjl) (by exact_mod_cast hlm) (by exact_mod_cast hs)
        (by exact_mod_cast hq) n hn (by exact_mod_cast hh) z hnz
    have bound := crossing_bound i j l r t m hij hjl hr (by omega) hlm
    have below : p < 2 * l := by
      by_contra! hp'
      rcases hp'.eq_or_lt with eq | lt
      · rw [eq] at bound
        exact bound.ne hp
      · exact (later (2 * l) p (by omega) lt bound.le).ne hp
    have prev : r ^ (p - 1) + t ^ (p - 1) + m ^ (p - 1) < i ^ (p - 1) + j ^ (p - 1) + l ^ (p - 1) := by
      by_contra! hn
      exact (later (p - 1) p (by omega) (by omega) hn).ne hp
    exact (equal p hprime h7 i j l r t m hi hir hrt htj hjl hlm hs hq hd below prev hp.le).ne hp
  rcases lt_trichotomy (a + b + c) (u + v + w) with hs | hs | hs
  · exact (unequal p hprime h7 a b c u v w ha hab hbc hu huv hvw hs
      (different_sums ha hab hbc hu huv hvw (by omega) hs he)
      (collision_modulus (by omega) he) he).elim
  · have cases := same_sum_cases (a : ℤ) b c u v w (by exact_mod_cast ha)
        (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hu)
        (by exact_mod_cast huv) (by exact_mod_cast hvw) (by exact_mod_cast hs)
        p (by omega) (by exact_mod_cast he)
    rcases cases with ident | ⟨hpair,hcenter⟩ | ⟨hpair,hcenter⟩
    · simpa only [Prod.mk.injEq] using (show a = u ∧ b = v ∧ c = w by exact_mod_cast ident)
    · exact (crossed ha hab hbc hu huv hvw hs
        (by exact_mod_cast hpair) (by exact_mod_cast hcenter) he).elim
    · exact (crossed hu huv hvw ha hab hbc hs.symm
        (by exact_mod_cast hpair) (by exact_mod_cast hcenter) he.symm).elim
  · exact (unequal p hprime h7 u v w a b c hu huv hvw ha hab hbc hs
      (different_sums hu huv hvw ha hab hbc (by omega) hs he.symm)
      (collision_modulus (by omega) he.symm) he.symm).elim

end OMA.R_oeis_a230563_R1_H1_R1
