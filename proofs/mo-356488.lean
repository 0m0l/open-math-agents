import OMAStatements.S_mo_356488

/-!
The divisor-sum parity observation is due to Servaes and mathlove, in
Mathematics Stack Exchange answers 3590706 and 3595917. The two square
thresholds lead to partial sums on the same blocks of the silver ratio.
-/

namespace RemainderSigns
open Finset OMA.S_mo_356488

private noncomputable def α : ℝ := Real.sqrt 2 - 1
private noncomputable def f (n : ℕ) : ℕ := ⌊α * n⌋₊
private noncomputable def B (n : ℕ) : ℕ := 2 * n + f n
private def sign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1
private def W (m : ℕ) : ℤ := if m % 8 = 1 ∨ m % 8 = 7 then -1 else if m % 8 = 3 ∨ m % 8 = 5 then 1 else 0
private def wexp (n : ℕ) : ℕ := if n % 8 = 1 ∨ n % 8 = 4 ∨ n % 8 = 6 ∨ n % 8 = 7 then 1 else 0
private noncomputable def F : ℕ → ℤ | 0 => 0 | n + 1 => F n + sign (f (n + 1))

private lemma alpha_b : 0 < α ∧ α < 1 / 2 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); have := Real.sqrt_nonneg 2; dsimp [α]; constructor <;> nlinarith

private lemma recip : (2 + α) * α = 1 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); dsimp [α]; nlinarith

private lemma fl_b (n : ℕ) : (f n : ℝ) ≤ α * n ∧ α * n < f n + 1 :=
  ⟨Nat.floor_le (mul_nonneg alpha_b.1.le (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩

private lemma fl_lt {n : ℕ} (hn : 0 < n) : (f n : ℝ) < α * n :=
  (fl_b n).1.lt_of_ne ((((by simpa [α] using irrational_sqrt_two.sub_natCast 1 : Irrational α).mul_natCast hn.ne').ne_nat (f n)).symm)

private lemma fsmall {n : ℕ} (hn : 0 < n) : f n < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := mul_lt_mul_of_pos_right (show α < 1 by linarith [alpha_b.2]) hn'
  exact_mod_cast (by linarith [(fl_b n).1] : (f n : ℝ) < n)

private lemma fstep (n : ℕ) : f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
  have a := fl_b n; have b := fl_b (n + 1); push_cast at b
  have : f n < f (n + 1) + 1 := by exact_mod_cast (by linarith [alpha_b.1] : (f n : ℝ) < f (n + 1) + 1)
  have : f (n + 1) < f n + 2 := by exact_mod_cast (by linarith [alpha_b.2] : (f (n + 1) : ℝ) < f n + 2)
  omega

private lemma Binv {k n : ℕ} (hk : 0 < k) : k ≤ f n ↔ B k < n := by
  rcases eq_or_ne n 0 with rfl | hz
  · simp [f, Nat.not_le_of_gt hk]
  have bk : (B k : ℝ) ≤ (2 + α) * k ∧ (2 + α) * k < B k + 1 := by
    dsimp only [B]; push_cast; constructor <;> linarith [fl_b k]
  have pos : 0 < 2 + α := by linarith [alpha_b.1]
  have cancel (x : ℝ) : (2 + α) * (α * x) = x := by rw [← mul_assoc, recip, one_mul]
  constructor
  · intro h
    have z := mul_lt_mul_of_pos_left (lt_of_le_of_lt (by exact_mod_cast h : (k : ℝ) ≤ f n) (fl_lt (Nat.pos_of_ne_zero hz))) pos
    rw [cancel] at z; exact_mod_cast lt_of_le_of_lt bk.1 z
  · intro h
    have h' : (B k : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact Nat.le_floor ((mul_lt_mul_iff_right₀ pos).mp (by rw [cancel]; linarith [bk.2])).le

private lemma in_blk {n t : ℕ} (lo : B t < n) (hi : n ≤ B (t + 1)) : f n = t := by
  have upper := mt (Binv (k := t + 1) (n := n) (by omega)).mp (Nat.not_lt.mpr hi)
  by_cases h : 0 < t; · have := (Binv h).mpr lo; omega
  · omega

private lemma cur_blk {n : ℕ} (hn : 0 < n) : B (f n) < n ∧ n ≤ B (f n + 1) :=
  ⟨if h : f n = 0 then by rw [h]; simpa [B, f] using hn else (Binv (Nat.pos_of_ne_zero h)).mp le_rfl,
   Nat.le_of_not_gt (mt (Binv (k := f n + 1) (n := n) (by omega)).mpr (by omega))⟩

private lemma blk_part (t d : ℕ) (hd : B t + d ≤ B (t + 1)) : F (B t + d) = F (B t) + d * sign t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show B t + (d + 1) = B t + d + 1 by omega, F, ih (by omega),
      in_blk (show B t < B t + d + 1 by omega) (by simpa [Nat.add_assoc] using hd)]
    push_cast; ring

private lemma sign_s (n : ℕ) : sign (n + 1) = -sign n := by unfold sign; split_ifs <;> omega

private lemma blk_cl (m : ℕ) : F (B m) = 1 - sign m + F (f m) := by
  induction m with
  | zero => simp [B, f, F, sign]
  | succ m ih =>
    rcases fstep m with same | inc
    · rw [show B (m + 1) = B m + 2 by unfold B; omega, blk_part m 2 (by unfold B; omega), ih, same, sign_s]; ring
    · have hpos : 0 < f (m + 1) := by omega
      have hcr : B (f (m + 1)) = m := by
        have := (Binv (n := m + 1) hpos).mp le_rfl
        have := mt (Binv (n := m) hpos).mpr (by omega)
        omega
      have eqn : sign m = sign (f (f (m + 1))) := by
        have : m = 2 * f (m + 1) + f (f (m + 1)) := hcr.symm
        unfold sign; split_ifs <;> omega
      rw [show B (m + 1) = B m + 3 by unfold B; omega, blk_part m 3 (by unfold B; omega), ih, sign_s, inc, F]
      rw [inc] at eqn; rw [← eqn]; push_cast; ring

private lemma F_even {n : ℕ} (hn : 0 < n) (he : f n % 2 = 0) : F n = F (f (f n)) + (n - B (f n) : ℕ) := by
  obtain ⟨lo, hi⟩ := cur_blk hn
  have e := blk_part (f n) (n - B (f n)) (by omega)
  rw [show B (f n) + (n - B (f n)) = n by omega, blk_cl] at e; simpa [sign, he] using e

private lemma F_odd {n : ℕ} (hn : 0 < n) (ho : f n % 2 ≠ 0) : F n = F (f (f n + 1)) + (B (f n + 1) - n : ℕ) := by
  let t := f n; obtain ⟨lo, hi⟩ : B t < n ∧ n ≤ B (t + 1) := cur_blk hn
  have a := blk_part t (n - B t) (by omega)
  have b := blk_part t (B (t + 1) - B t) (by omega)
  rw [show B t + (n - B t) = n by omega] at a
  rw [show B t + (B (t + 1) - B t) = B (t + 1) by omega, blk_cl (t + 1), sign_s] at b
  have hs : sign t = -1 := if_neg ho; rw [hs] at a b
  rw [show B (t + 1) - B t = (n - B t) + (B (t + 1) - n) by omega, Nat.cast_add] at b
  change F n = F (f (t + 1)) + _; linarith only [a, b]

private lemma F_nn (n : ℕ) : 0 ≤ F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · simp [F]
    have pos := Nat.pos_of_ne_zero hn; have sm := fsmall pos
    by_cases he : f n % 2 = 0
    · rw [F_even pos he]
      exact add_nonneg (ih _ (lt_of_le_of_lt (if h : f n = 0 then by rw [h]; simp [f] else (fsmall (Nat.pos_of_ne_zero h)).le) sm)) (Int.natCast_nonneg _)
    · rw [F_odd pos he]
      exact add_nonneg (ih _ (lt_of_lt_of_le (fsmall (Nat.succ_pos _)) (by omega))) (Int.natCast_nonneg _)

private lemma F_ev_pos {n : ℕ} (hn : 0 < n) (he : f n % 2 = 0) : 0 < F n := by
  rw [F_even hn he]; have := (cur_blk hn).1
  exact add_pos_of_nonneg_of_pos (F_nn _) (by exact_mod_cast (show 0 < n - B (f n) by omega))

private lemma zero_blk {n : ℕ} (hn : 0 < n) (h0 : F n = 0) :
    ∃ u : ℕ, 0 < u ∧ n = B (2 * u) ∧ F (f (2 * u)) = 0 ∧ f (2 * u) < n := by
  have odd : f n % 2 ≠ 0 := fun e => (F_ev_pos hn e).ne' h0
  have e := F_odd hn odd; have := F_nn (f (f n + 1)); have hi := (cur_blk hn).2
  have hu : 2 * ((f n + 1) / 2) = f n + 1 := by omega
  refine ⟨(f n + 1) / 2, by omega, by rw [hu]; omega, by rw [hu]; omega, ?_⟩
  rw [hu]; exact lt_of_lt_of_le (fsmall (Nat.succ_pos _)) (by have := fsmall hn; omega)

private lemma zero_four (n : ℕ) (h : F n = 0) : n % 4 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hz; · rfl
    obtain ⟨u, _, eqn, z, lt⟩ := zero_blk (Nat.pos_of_ne_zero hz) h
    have := ih _ lt z; unfold B at eqn; omega

private lemma pos_pair {A D : ℕ} (pos : 0 < A) (lo : (1 + α) * A < D + 1) (hi : (D : ℝ) < (1 + α) * (A + 1)) :
    0 < F A + F D := by
  have := F_nn A; have := F_nn D; by_contra! fail
  have za : F A = 0 := by omega
  have zd : F D = 0 := by omega
  obtain ⟨u, hu, eqn, zh, _⟩ := zero_blk pos za
  let h := f (2 * u); let e : ℝ := α * (2 * u) - h
  have he : 0 < e := sub_pos.mpr (by simpa using fl_lt (show 0 < 2 * u by omega))
  have he' : e < 1 := by have g := (fl_b (2 * u)).2; push_cast at g; dsimp [e, h]; linarith
  have eprod : α * e < 1 := by linarith [mul_lt_mul_of_pos_left he' alpha_b.1, alpha_b.2]
  have epos := mul_pos alpha_b.1 he
  have ca : (A : ℝ) = (2 + α) * (2 * u) - e := by rw [eqn]; unfold B; dsimp only [e, h]; push_cast; ring
  have ca' : α * A = 2 * u - α * e := by rw [ca]; linear_combination (2 * (u : ℝ)) * recip
  have a1 : A + 2 * u < D + 2 := by exact_mod_cast (by linarith only [lo, ca', eprod] : (A : ℝ) + 2 * u < D + 2)
  have a2 : D < A + 2 * u + 2 := by exact_mod_cast (by linarith [hi, ca', epos, alpha_b.2] : (D : ℝ) < A + 2 * u + 2)
  have := zero_four A za; have := zero_four D zd; have : h % 4 = 0 := zero_four h zh
  have mid : D = A + 2 * u := by omega
  have mix : α * D = (2 * u + h) + (1 - α) * e := by rw [mid]; push_cast; dsimp [e] at *; linarith only [ca']
  have digit : f D = 2 * u + h := (Nat.floor_eq_iff (mul_nonneg alpha_b.1.le (Nat.cast_nonneg _))).mpr
    (by push_cast; constructor <;> nlinarith [mix, alpha_b.2, he, he', epos])
  exact (F_ev_pos (by omega) (by rw [digit]; omega)).ne' zd

private lemma sqrt_dbl (k : ℕ) : (2 * k ^ 2).sqrt = k + f k := by
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]; push_cast
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg k),
    show Real.sqrt 2 * k = α * k + k by dsimp [α]; ring,
    Nat.floor_add_natCast (mul_nonneg alpha_b.1.le (Nat.cast_nonneg _)), Nat.add_comm]; rfl

private lemma root_step (m d : ℕ) (hd : 0 < d) :
    ((m + 1) / d).sqrt = (m / d).sqrt ∨ (((m + 1) / d).sqrt = (m / d).sqrt + 1 ∧ m + 1 = d * ((m / d).sqrt + 1) ^ 2) := by
  let r := (m / d).sqrt; let u := ((m + 1) / d).sqrt
  have mon : r ≤ u := Nat.sqrt_le_sqrt (Nat.div_le_div_right (by omega))
  by_cases same : u = r; · exact Or.inl same
  have hi : d * (r + 1) ^ 2 ≤ m + 1 := by
    rw [← mul_comm, ← Nat.le_div_iff_mul_le hd, ← Nat.le_sqrt']; dsimp only [r, u] at *; omega
  have low : ¬ d * (r + 1) ^ 2 ≤ m := mt (fun h => by rwa [Nat.le_sqrt', Nat.le_div_iff_mul_le hd, mul_comm]) (show ¬ r + 1 ≤ r by omega)
  have eqn : m + 1 = d * (r + 1) ^ 2 := by omega
  exact Or.inr ⟨by rw [eqn, Nat.mul_div_cancel_left _ hd, Nat.sqrt_eq'], eqn⟩

private lemma sq_gain (m : ℕ) :
    2 * (F ((m + 1).sqrt / 2) - F (m.sqrt / 2) + (F (((m + 1) / 2).sqrt) - F ((m / 2).sqrt))) =
      (sign (m.sqrt + (m / 2).sqrt) - sign ((m + 1).sqrt + ((m + 1) / 2).sqrt)) * W m := by
  rcases (by simpa using root_step m 1 one_pos : (m + 1).sqrt = m.sqrt ∨
      ((m + 1).sqrt = m.sqrt + 1 ∧ m + 1 = (m.sqrt + 1) ^ 2)) with fixed | ⟨rise, sq⟩
  · rcases root_step m 2 two_pos with same | ⟨up, twice⟩
    · simp [fixed, same]
    · let k := (m / 2).sqrt + 1
      have rk : m.sqrt = k + f k := by rw [← fixed, twice, sqrt_dbl]
      have hW : W m = -1 := by
        have hm1 : m + 1 = 2 * k ^ 2 := twice
        have : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
          rw [Nat.pow_mod]; have := Nat.mod_lt k (by decide : 0 < 4); interval_cases e : k % 4 <;> norm_num
        unfold W; split_ifs <;> omega
      have e : sign (m.sqrt + (m / 2).sqrt) = -sign (f k) := by dsimp only [k] at rk ⊢; unfold sign; split_ifs <;> omega
      rw [up, fixed, sub_self, zero_add, F, hW, ← Nat.add_assoc, sign_s, e]; ring
  · have same : ((m + 1) / 2).sqrt = (m / 2).sqrt := (root_step m 2 two_pos).elim id fun ⟨_, twice⟩ => False.elim <| by
      have eq' : ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 = 2 * (((m / 2).sqrt + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast sq.symm.trans twice
      have h2 : (Real.sqrt 2 * (((m / 2).sqrt + 1 : ℕ) : ℝ)) ^ 2 = 2 * (((m / 2).sqrt + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have pos : 0 ≤ Real.sqrt 2 * (((m / 2).sqrt + 1 : ℕ) : ℝ) := by positivity
      exact (irrational_sqrt_two.mul_natCast (Nat.succ_ne_zero _)).ne_nat (m.sqrt + 1)
        (le_antisymm ((sq_le_sq₀ pos (Nat.cast_nonneg _)).mp (by linarith))
          ((sq_le_sq₀ (Nat.cast_nonneg _) pos).mp (by linarith)))
    rcases Nat.mod_two_eq_zero_or_one (m.sqrt + 1) with even | odd
    · let k := (m.sqrt + 1) / 2
      have ev : m + 1 = (2 * k) ^ 2 := by rwa [show 2 * k = m.sqrt + 1 by dsimp [k]; omega]
      have dk : (m / 2).sqrt = k + f k := by
        rw [← same, ev, show (2 * k) ^ 2 / 2 = 2 * k ^ 2 by rw [show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring, Nat.mul_div_cancel_left _ two_pos], sqrt_dbl]
      have hW : W m = -sign k := by
        have h : m + 1 = 4 * (k * k) := by rw [ev]; ring
        have : (k * k) % 2 = k % 2 := by rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one k with e | e <;> norm_num [e]
        unfold W sign; split_ifs <;> omega
      have bef : sign (m.sqrt + (m / 2).sqrt) * W m = sign (f k) := by rw [hW]; unfold sign; split_ifs <;> omega
      rw [rise, same, show m.sqrt + 1 + (m / 2).sqrt = (m.sqrt + (m / 2).sqrt) + 1 by omega, sign_s,
        sub_self, add_zero, show (m.sqrt + 1) / 2 = m.sqrt / 2 + 1 by omega, F, show m.sqrt / 2 + 1 = k by omega]
      linarith only [bef]
    · let k := m.sqrt / 2
      have ev : m + 1 = (2 * k + 1) ^ 2 := by rwa [show 2 * k + 1 = m.sqrt + 1 by dsimp [k]; omega]
      have hW : W m = 0 := by
        have : (m + 1) % 8 = 1 := by
          rw [ev, Nat.pow_mod]
          rcases (by omega : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨ (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7) with a | a | a | a <;> norm_num [a]
        simp [W, show m % 8 = 0 by omega]
      rw [hW, rise, same, show (m.sqrt + 1) / 2 = m.sqrt / 2 by omega]; ring

private def oddPairs (n : ℕ) : Finset (ℕ × ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1 % 2 = 1 ∧ p.1 * p.2 ≤ n

private lemma mem_op {n x y : ℕ} : (x, y) ∈ oddPairs n ↔ 0 < x ∧ 0 < y ∧ x % 2 = 1 ∧ x * y ≤ n := by
  simp only [oddPairs, mem_filter, mem_product, mem_Icc]
  exact ⟨fun ⟨⟨⟨hx, _⟩, hy, _⟩, h1, h2⟩ => ⟨hx, hy, h1, h2⟩,
    fun ⟨hx, hy, h1, h2⟩ => ⟨⟨⟨hx, (Nat.le_mul_of_pos_right _ hy).trans h2⟩, hy, (Nat.le_mul_of_pos_left _ hx).trans h2⟩, h1, h2⟩⟩

private lemma pairs_par (n : ℕ) : (oddPairs n).card % 2 = (n.sqrt + (n / 2).sqrt) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · decide
    let bo := (oddPairs n).filter fun p => p.2 % 2 = 1
    let se := (oddPairs n).filter fun p => ¬ p.2 % 2 = 1
    have part : bo.card + se.card = (oddPairs n).card := card_filter_add_card_filter_not ..
    have hev : se.card = (oddPairs (n / 2)).card :=
      card_nbij' (fun p => (p.1, p.2 / 2)) (fun p => (p.1, 2 * p.2))
        (fun p h => by
          rcases p with ⟨x, y⟩; simp only [se, mem_coe, mem_filter, mem_op] at h ⊢
          have : 2 * (x * (y / 2)) ≤ n := by nlinarith [show y = 2 * (y / 2) by omega]
          exact ⟨h.1.1, by omega, h.1.2.2.1, by omega⟩)
        (fun p h => by
          rcases p with ⟨x, y⟩; simp only [se, mem_coe, mem_filter, mem_op, Nat.mul_mod_right, Nat.zero_ne_one, not_false_eq_true, and_true] at h ⊢
          exact ⟨h.1, by omega, h.2.2.1, by nlinarith [show 2 * (x * y) ≤ n by omega]⟩)
        (fun p h => by rcases p with ⟨x, y⟩; simp only [se, mem_coe, mem_filter, mem_op] at h; exact Prod.ext rfl (by dsimp only; omega))
        (fun p _ => by rcases p with ⟨x, y⟩; simp)
    have hbo : bo.card % 2 = ((n.sqrt + 1) / 2) % 2 := by
      let off := bo.filter fun p => p.1 ≠ p.2; let diag := bo.filter fun p => ¬ p.1 ≠ p.2
      let bel := off.filter fun p => p.1 < p.2; let abv := off.filter fun p => ¬ p.1 < p.2
      have h1 : off.card + diag.card = bo.card := card_filter_add_card_filter_not ..
      have h2 : bel.card + abv.card = off.card := card_filter_add_card_filter_not ..
      have hflip : bel.card = abv.card := card_nbij' Prod.swap Prod.swap
        (fun p h => by
          rcases p with ⟨x, y⟩
          simp only [bel, abv, off, bo, mem_coe, mem_filter, mem_op, Prod.swap_prod_mk] at h ⊢
          exact ⟨⟨⟨⟨h.1.1.1.2.1, h.1.1.1.1, h.1.1.2, by rw [Nat.mul_comm]; exact h.1.1.1.2.2.2⟩, h.1.1.1.2.2.1⟩, h.1.2.symm⟩, by omega⟩)
        (fun p h => by
          rcases p with ⟨x, y⟩
          simp only [bel, abv, off, bo, mem_coe, mem_filter, mem_op, Prod.swap_prod_mk] at h ⊢
          exact ⟨⟨⟨⟨h.1.1.1.2.1, h.1.1.1.1, h.1.1.2, by rw [Nat.mul_comm]; exact h.1.1.1.2.2.2⟩, h.1.1.1.2.2.1⟩, h.1.2.symm⟩, by omega⟩)
        (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
      have hdiag : diag.card = (range ((n.sqrt + 1) / 2)).card :=
        card_nbij' (fun p => p.1 / 2) (fun k => (2 * k + 1, 2 * k + 1))
          (fun p h => by rcases p with ⟨x, y⟩; simp only [diag, bo, mem_coe, mem_filter, mem_op, mem_range, not_not] at h ⊢; have := Nat.le_sqrt.mpr (by simpa [← h.2] using h.1.1.2.2.2); omega)
          (fun k hk => by simp only [diag, bo, mem_coe, mem_filter, mem_op, mem_range, not_not] at hk ⊢; exact ⟨⟨⟨by omega, by omega, by omega, Nat.le_sqrt.mp (by omega)⟩, by omega⟩, trivial⟩)
          (fun p h => by rcases p with ⟨x, y⟩; simp only [diag, bo, mem_coe, mem_filter, mem_op, not_not] at h; dsimp only; exact Prod.ext (by omega) (by omega))
          (fun k _ => by dsimp only; omega)
      rw [card_range] at hdiag; omega
    have hsq : (n / 2 / 2).sqrt = n.sqrt / 2 := Nat.le_antisymm
      (by have := Nat.sqrt_le (n / 2 / 2); have := Nat.le_sqrt.mpr (by nlinarith [show 4 * ((n / 2 / 2).sqrt * (n / 2 / 2).sqrt) ≤ n by omega] : (2 * (n / 2 / 2).sqrt) * (2 * (n / 2 / 2).sqrt) ≤ n); omega)
      (Nat.le_sqrt.mpr (by
        have := Nat.sqrt_le n
        have := Nat.mul_le_mul (show 2 * (n.sqrt / 2) ≤ n.sqrt by omega) (show 2 * (n.sqrt / 2) ≤ n.sqrt by omega)
        have : 4 * (n.sqrt / 2 * (n.sqrt / 2)) ≤ n := by nlinarith
        omega))
    have sm := ih (n / 2) (by omega); rw [hsq] at sm; omega

private lemma rem_sign (n : ℕ) : (-1 : ℤ) ^ remainderSum n = sign (n.sqrt + (n / 2).sqrt) * sign (wexp n) := by
  have hps : (oddPairs n).card = ∑ i ∈ Icc 1 n, if i % 2 = 1 then n / i else 0 := by
    unfold oddPairs; rw [card_eq_sum_ones, sum_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_; rw [sum_boole]
    by_cases h : i % 2 = 1
    · rw [if_pos h]
      have hpos := (mem_Icc.mp hi).1
      have hset : (Icc 1 n).filter (fun j => i % 2 = 1 ∧ i * j ≤ n) = Icc 1 (n / i) := by
        ext j; simp only [mem_filter, mem_Icc, h, true_and]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using b)⟩,
          fun ⟨a, b⟩ => ⟨⟨a, b.trans (Nat.div_le_self ..)⟩, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hpos).mp b⟩⟩
      simp [hset, Nat.card_Icc]
    · simp [h]
  have hqp : (∑ k ∈ Icc 1 n, k * (n / k)) % 2 = (n.sqrt + (n / 2).sqrt) % 2 := by
    have eqn : (∑ k ∈ Icc 1 n, k * (n / k)) ≡ ∑ k ∈ Icc 1 n, (if k % 2 = 1 then n / k else 0) [MOD 2] :=
      Nat.ModEq.sum fun k _ => by
        change _ % 2 = _ % 2
        by_cases h : k % 2 = 1
        · simp [Nat.mul_mod, h]
        · simp [Nat.mul_mod, show k % 2 = 0 by omega]
    exact (show (∑ k ∈ Icc 1 n, k * (n / k)) % 2 = (oddPairs n).card % 2 by rw [hps]; exact eqn).trans (pairs_par n)
  let tail (m : ℕ) := ∑ k ∈ range (m - m / 2), k
  have htot : remainderSum n + tail n + ∑ k ∈ Icc 1 n, k * (n / k) = n * n := by
    have hhalf : remainderSum n = ∑ k ∈ Icc 1 (n / 2), n % k :=
      sum_subset (fun k h => by simp only [mem_Icc] at h ⊢; omega)
        (fun k h hn => by simp only [mem_Icc, not_and] at h hn; simp [show n = 2 * k by omega])
    have htail : ∑ k ∈ Icc (n / 2 + 1) n, n % k = tail n :=
      sum_nbij' (fun k => n - k) (fun k => n - k)
        (fun k h => by simp only [mem_Icc, mem_range] at h ⊢; omega)
        (fun k h => by simp only [mem_Icc, mem_range] at h ⊢; omega)
        (fun k h => by simp only [mem_Icc] at h; omega) (fun k h => by simp only [mem_range] at h; omega)
        (fun k h => by simp only [mem_Icc] at h; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
    rw [hhalf, ← htail, ← sum_union (disjoint_left.mpr fun k a b => by simp only [mem_Icc] at a b; omega),
      show Icc 1 (n / 2) ∪ Icc (n / 2 + 1) n = Icc 1 n by ext k; simp only [mem_union, mem_Icc]; omega, ← sum_add_distrib]
    calc _ = ∑ _k ∈ Icc 1 n, n := sum_congr rfl fun k _ => Nat.mod_add_div n k
      _ = n * n := by simp [Nat.card_Icc]
  have htp : ∀ m, (m * m) % 2 = (tail m + wexp m) % 2 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 8; · interval_cases m <;> decide
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
      have ht8 : tail (k + 8) = tail k + 4 * (k - k / 2) + 6 := by
        dsimp [tail]; rw [show k + 8 - (k + 8) / 2 = (k - k / 2) + 4 by omega]; simp only [sum_range_succ]; omega
      have := ih k (by omega)
      rw [ht8, show wexp (k + 8) = wexp k by simp [wexp], show (k + 8) * (k + 8) = k * k + 16 * k + 64 by ring]; omega
  have hpar : remainderSum n % 2 = (n.sqrt + (n / 2).sqrt + wexp n) % 2 := by have := htp n; omega
  rw [neg_one_pow_eq_pow_mod_two, hpar]
  rcases Nat.mod_two_eq_zero_or_one (n.sqrt + (n / 2).sqrt) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (wexp n) with h2 | h2 <;>
    simp [sign, h1, h2, Nat.add_mod]

private lemma signed_form (m : ℕ) :
    signedSum m = sign (m.sqrt + (m / 2).sqrt) * W m + 2 * (F (m.sqrt / 2) + F ((m / 2).sqrt)) := by
  induction m with
  | zero => simp [signedSum, F, sign, W]
  | succ m ih =>
    have hW : W (m + 1) = W m + sign (wexp (m + 1)) := by
      have := Nat.mod_lt m (by decide : 0 < 8)
      interval_cases e : m % 8 <;> norm_num [W, sign, wexp, Nat.add_mod, e]
    rw [show signedSum (m + 1) = signedSum m + (-1 : ℤ) ^ remainderSum (m + 1) by simp only [signedSum, sum_range_succ],
      ih, rem_sign, hW]
    linarith only [sq_gain m]

private lemma phase_lo (n : ℕ) : -1 ≤ sign (n.sqrt + (n / 2).sqrt) * W n := by
  unfold sign W; split_ifs <;> omega

lemma sol : type_of% @OMA.S_mo_356488.main := by
  refine ⟨fun n hn => ?_, fun c => ?_⟩
  · by_cases small : n < 4; · interval_cases n <;> first | omega | decide
    let A := n.sqrt / 2; let D := (n / 2).sqrt
    have apos : 0 < A := by have := Nat.le_sqrt'.mpr (show 2 ^ 2 ≤ n by omega); dsimp [A]; omega
    have hlo := Nat.sqrt_le' n; have hhi := Nat.lt_succ_sqrt' n
    have al : 4 * A ^ 2 ≤ n := by have := Nat.mul_le_mul (show 2 * A ≤ n.sqrt by omega) (show 2 * A ≤ n.sqrt by omega); nlinarith
    have ah : n < 4 * (A + 1) ^ 2 := by have := Nat.mul_le_mul (show n.sqrt + 1 ≤ 2 * (A + 1) by omega) (show n.sqrt + 1 ≤ 2 * (A + 1) by omega); nlinarith
    have dl : 2 * D ^ 2 ≤ n := by have := Nat.le_sqrt'.mp (le_refl D); rw [Nat.le_div_iff_mul_le two_pos, mul_comm] at this; exact this
    have dh : n < 2 * (D + 1) ^ 2 := Nat.lt_of_not_ge fun h =>
      (show ¬ D + 1 ≤ D by omega) (Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le two_pos).mpr (by linarith)))
    have sq2 : (1 + α) ^ 2 = 2 := by nlinarith only [recip]
    have pos : 0 ≤ 1 + α := by linarith [alpha_b.1]
    have lo : (1 + α) * A < D + 1 := (sq_lt_sq₀ (mul_nonneg pos (Nat.cast_nonneg _)) (by positivity)).mp
      (by rw [mul_pow, sq2]; exact_mod_cast (by omega : 2 * A ^ 2 < (D + 1) ^ 2))
    have hi : (D : ℝ) < (1 + α) * (A + 1) := (sq_lt_sq₀ (Nat.cast_nonneg _) (mul_nonneg pos (by positivity))).mp
      (by rw [mul_pow, sq2]; exact_mod_cast (by omega : D ^ 2 < 2 * (A + 1) ^ 2))
    rw [signed_form]; have h1 := pos_pair apos lo hi; have h2 := phase_lo n; dsimp only [A, D] at h1; omega
  · have hF : ∀ j : ℕ, ∃ n : ℕ, (j : ℤ) ≤ F n := fun j => by
      induction j with
      | zero => exact ⟨0, by simp [F]⟩
      | succ j ih =>
        obtain ⟨k, hk⟩ := ih
        have hstep : B k + 2 ≤ B (k + 1) := by have := fstep k; unfold B; omega
        obtain ⟨t, lo, hi, odd⟩ : ∃ t, B k < t ∧ t ≤ B (k + 1) ∧ t % 2 ≠ 0 :=
          if h : (B k + 1) % 2 = 0 then ⟨B k + 2, by omega, hstep, by omega⟩ else ⟨B k + 1, by omega, by omega, h⟩
        exact ⟨B t, by rw [blk_cl, in_blk lo hi, show sign t = -1 from if_neg odd]; push_cast; omega⟩
    obtain ⟨n, h⟩ := hF (c.toNat + 2)
    refine ⟨4 * n ^ 2, ?_⟩
    have h4 : (4 * n ^ 2).sqrt / 2 = n := by rw [show 4 * n ^ 2 = (2 * n) ^ 2 by ring, Nat.sqrt_eq']; omega
    rw [signed_form, h4]
    have := F_nn ((4 * n ^ 2 / 2).sqrt); have := phase_lo (4 * n ^ 2); omega

end RemainderSigns

theorem OMA.solution : type_of% @OMA.S_mo_356488.main := RemainderSigns.sol
