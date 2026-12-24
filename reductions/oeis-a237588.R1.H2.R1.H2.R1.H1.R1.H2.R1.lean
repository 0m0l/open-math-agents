import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1

/-!
# The one-doubling equation with four odd prime bases

Write b as a product of four powers p^e. The equation becomes
3 ∏ F(p,e) + ∏ G(p,e) = 4. The factors F decrease in p and increase
in e, while the factors G decrease in both variables. Consequently
interval bounds can exclude whole boxes of possible prime powers at once.
The recursive test below separates the two sides, including all unbounded
tails. Its split heuristic affects only speed.
-/

open ArithmeticFunction
namespace OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H2_R1

/- Rational intervals are computed by cross-multiplication on natural numbers. -/
private structure Fr where
  num : ℕ
  den : ℕ
  pos : 0 < den

private def fract (n d : ℕ) : Fr := ⟨n, max 1 d, by omega⟩

private def Fr.times (a b : Fr) : Fr := ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.pos b.pos⟩


private def Fr.one : Fr := ⟨1,1,by decide⟩

/-- F(p,e) = σ(p^(2e)) / p^(2e) and G(p,e) = 1/p^(2e). -/
private def f (p e : ℕ) : Fr := fract (p^(2*e+1)-1) (p^(2*e)*(p-1))
private def g (p e : ℕ) : Fr := fract 1 (p^(2*e))

/-- Zero upper endpoint denotes infinity. Exponents are either fixed
or range from the specified value to infinity. -/
private structure Box where
  lo : ℕ
  hi : ℕ
  e : ℕ := 1
  fixed : Bool := false

private def Box.fl (b : Box) := if b.hi = 0 then Fr.one else f b.hi b.e
private def Box.fu (b : Box) := if b.fixed then f b.lo b.e else fract b.lo (b.lo-1)
private def Box.gu (b : Box) := g b.lo b.e

private def mult (a b c d : Fr) := ((a.times b).times c).times d

private def Box.empty (b : Box) := decide (0 < b.hi ∧ b.hi < b.lo)

private def done (a b c d : Box) :=
  let u := mult a.fu b.fu c.fu d.fu
  let h := mult a.gu b.gu c.gu d.gu
  let l := mult a.fl b.fl c.fl d.fl
  decide (3 * u.num * h.den + u.den * h.num < 4 * u.den * h.den ∨
          4 * l.den ≤ 3 * l.num)

private def jump (n : ℕ) :=
  if 5 < n ∧ (n % 3 = 0 ∨ n % 5 = 0) then n+2 else n
private def nxt (m : ℕ) := jump (jump (((max 1 m+1)/2)*2+1))

private def Box.pin (b : Box) := { b with fixed := true }
private def Box.succ (b : Box) := { b with e := b.e+1 }
private def Box.right (b : Box) (k : ℕ) := { b with lo := nxt k }

/- Split the first unresolved prime or an exponent. The heuristic
compares reciprocals of the widths 1/lo - 1/hi and 1/lo^(2e+1). -/
private def large := 10^26
private def Box.base (b : Box) :=
  if b.hi = 0 then b.lo else if b.hi = b.lo then large else b.lo*b.hi/(b.hi-b.lo)
private def Box.expo (b : Box) :=
  if b.fixed then large else b.lo^(2*b.e+1)
private def Box.mid (b : Box) :=
  if b.lo < 50 then b.lo else if b.hi = 0 then 2*b.lo else (b.lo+b.hi)/2

private inductive Cut where
  | e1 | e2 | e3 | e4
  | q (k : ℕ) | r (k : ℕ) | s (k : ℕ)

private def choose (a b c d : Box) : Cut :=
  let v := if b.hi ≠ b.lo then b.base else if c.hi ≠ c.lo then c.base else d.base
  let m := min (min a.expo b.expo) (min c.expo d.expo)
  if m < v then
    if m = a.expo then .e1 else if m = b.expo then .e2 else if m = c.expo then .e3 else .e4
  else if b.hi ≠ b.lo then .q b.mid else if c.hi ≠ c.lo then .r c.mid else .s d.mid

private def verify : ℕ → Box → Box → Box → Box → Bool
  | 0, _, _, _, _ => false
  | n+1, a, b, c, d =>
    if b.empty || c.empty || d.empty then true else
    if done a b c d then true else
    match choose a b c d with
    | .e1 => verify n a.pin b c d && verify n a.succ b c d
    | .e2 => verify n a b.pin c d && verify n a b.succ c d
    | .e3 => verify n a b c.pin d && verify n a b c.succ d
    | .e4 => verify n a b c d.pin && verify n a b c d.succ
    | .q k => verify n a { b with hi := k } c d &&
        verify n a (b.right k) (c.right (nxt k)) (d.right (nxt (nxt k)))
    | .r k => verify n a b { c with hi := k } d &&
        verify n a b (c.right k) (d.right (nxt k))
    | .s k => verify n a b c { d with hi := k } && verify n a b c (d.right k)

private def start (p hi : ℕ) :=
  verify 64 {lo:=p,hi:=hi} {lo:=nxt p,hi:=0} {lo:=nxt (nxt p),hi:=0}
    {lo:=nxt (nxt (nxt p)),hi:=0}

private def Fr.val (a : Fr) : ℚ := a.num / (a.den : ℚ)

private lemma Fr.nonneg (a : Fr) : 0 ≤ a.val := by unfold val; positivity

private lemma Fr.val_times (a b : Fr) : (a.times b).val = a.val * b.val := by
  simp only [times, val, Nat.cast_mul, div_mul_div_comm]

private lemma val_fract (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (fract n d).val = (n : ℚ) / d := by simp [Fr.val, fract, max_eq_right hd]

private lemma f_sum {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (f p e).val = (∑ i ∈ Finset.range (2*e+1), (p : ℚ)^i) / (p : ℚ)^(2*e) := by
  have hd : 1 ≤ p^(2*e)*(p-1) := by
    have : 0 < p-1 := by omega
    exact Nat.mul_pos (pow_pos (by omega) _) this
  have hm := geom_sum_mul_of_one_le (R := ℕ) (x := p) (by omega) (2*e+1)
  have hp' : (0 : ℚ) < ↑(p-1) := by exact_mod_cast (by omega : 0 < p-1)
  rw [f, val_fract _ hd, ← hm]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  rw [mul_div_mul_right _ _ hp'.ne']

private lemma f_series {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (f p e).val = ∑ i ∈ Finset.range (2*e+1), ((p : ℚ)⁻¹)^i := by
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [f_sum hp, ← Finset.sum_range_reflect, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [inv_pow, div_eq_iff (pow_ne_zero _ h0)]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h0),
    ← pow_add, show i+(2*e+1-1-i)=2*e by omega]

private lemma f_mono {p q e k : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hek : e ≤ k) :
    (f q e).val ≤ (f p k).val := by
  rw [f_series (hp.trans hpq), f_series hp]
  calc
    _ ≤ ∑ i ∈ Finset.range (2*e+1), ((p : ℚ)⁻¹)^i := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (by positivity)
        (by gcongr) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (by intros; positivity)

private lemma f_ge_one {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : Fr.one.val ≤ (f p e).val := by
  have h := f_mono hp (le_refl p) (Nat.zero_le e)
  rw [f_sum hp] at h
  simpa [show Fr.one.val = 1 by simp [Fr.one, Fr.val]] using h

private lemma f_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (f p e).val ≤ (fract p (p-1)).val := by
  have hd : 1 ≤ p^(2*e)*(p-1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have h1 : (0 : ℚ) < ↑(p-1) := by exact_mod_cast (by omega : 0 < p-1)
  rw [f, val_fract _ hd, val_fract p (by omega)]
  apply (div_le_div_iff₀ (by exact_mod_cast hd) h1).2
  exact_mod_cast (show (p^(2*e+1)-1)*(p-1) ≤ p*(p^(2*e)*(p-1)) from by
    rw [← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private lemma g_eq {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : (g p e).val = 1 / (p:ℚ)^(2*e) := by
  have h1 : 1 ≤ p^(2*e) := pow_pos (by omega : 0 < p) (2*e)
  rw [g, val_fract _ h1, Nat.cast_one, Nat.cast_pow]

private lemma g_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < (g p e).val := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [g_eq hp]
  positivity

private lemma g_mono {p q e k : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hek : e ≤ k) :
    (g q k).val ≤ (g p e).val := by
  rw [g_eq hp, g_eq (hp.trans hpq)]
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℚ) < p := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ hp' (show 2*e ≤ 2*k by omega)).trans
    (pow_le_pow_left₀ hp0.le (by exact_mod_cast hpq) _)

private structure Has (b : Box) (p e : ℕ) : Prop where
  two : 2 ≤ b.lo
  lo : b.lo ≤ p
  hi : b.hi = 0 ∨ p ≤ b.hi
  le : b.e ≤ e
  eq : b.fixed = true → e = b.e

private lemma Has.not_empty {b : Box} {p e : ℕ} (h : Has b p e) : b.empty = false := by
  have := h.hi
  have := h.lo
  simp only [Box.empty, decide_eq_false_iff_not]
  omega

private lemma Has.bounds {b : Box} {p e : ℕ} (h : Has b p e) :
    (b.fl.val ≤ (f p e).val ∧ (f p e).val ≤ b.fu.val) ∧
    (0 < (g p e).val ∧ (g p e).val ≤ b.gu.val) := by
  have hp := h.two.trans h.lo
  refine ⟨⟨?_, ?_⟩, g_pos hp e, g_mono h.two h.lo h.le⟩
  · unfold Box.fl
    split
    · exact f_ge_one hp e
    · exact f_mono hp (h.hi.resolve_left (by assumption)) h.le
  · unfold Box.fu
    split
    · rw [h.eq (by assumption)]
      exact f_mono h.two h.lo le_rfl
    · exact (f_mono h.two h.lo le_rfl).trans (f_ceiling h.two _)

private lemma mult_mono {a b c d x y z w : Fr}
    (ha : a.val ≤ x.val) (hb : b.val ≤ y.val) (hc : c.val ≤ z.val) (hd : d.val ≤ w.val) :
    (mult a b c d).val ≤ (mult x y z w).val := by
  have ht {p q r s : Fr} (h : p.val ≤ r.val) (k : q.val ≤ s.val) :
      (p.times q).val ≤ (r.times s).val := by
    rw [Fr.val_times, Fr.val_times]
    exact mul_le_mul h k q.nonneg r.nonneg
  exact ht (ht (ht ha hb) hc) hd

private lemma upper {u h : Fr}
    (lt : 3 * u.num * h.den + u.den * h.num < 4 * u.den * h.den) :
    3 * u.val + h.val < 4 := by
  have hu : 0 < (u.den : ℚ) := by exact_mod_cast u.pos
  have hh : 0 < (h.den : ℚ) := by exact_mod_cast h.pos
  unfold Fr.val
  rw [← mul_div_assoc, div_add_div _ _ hu.ne' hh.ne', div_lt_iff₀ (mul_pos hu hh)]
  rw [← mul_assoc (4 : ℚ)]
  exact_mod_cast lt

private lemma lower {l : Fr} (le : 4 * l.den ≤ 3 * l.num) : 4 ≤ 3 * l.val := by
  have hl : 0 < (l.den : ℚ) := by exact_mod_cast l.pos
  unfold Fr.val
  rw [← mul_div_assoc, le_div_iff₀ hl]
  exact_mod_cast le

private lemma done_sound {a b c d : Box} {p q r s i j k l : ℕ}
    (ha : Has a p i) (hb : Has b q j) (hc : Has c r k) (hd : Has d s l)
    (h : done a b c d) :
    3 * (mult (f p i) (f q j) (f r k) (f s l)).val +
      (mult (g p i) (g q j) (g r k) (g s l)).val ≠ 4 := by
  obtain ⟨⟨al, au⟩, ag, ah⟩ := ha.bounds
  obtain ⟨⟨bl, bu⟩, bg, bh⟩ := hb.bounds
  obtain ⟨⟨cl, cu⟩, cg, ch⟩ := hc.bounds
  obtain ⟨⟨dl, du⟩, dg, dh⟩ := hd.bounds
  simp only [done, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ne_of_lt ((add_le_add (mul_le_mul_of_nonneg_left
      (mult_mono au bu cu du) (by norm_num : (0:ℚ) ≤ 3)) (mult_mono ah bh ch dh)).trans_lt
      (upper h))
  · have hp : 0 < (mult (g p i) (g q j) (g r k) (g s l)).val := by
      simp only [mult, Fr.val_times]
      exact mul_pos (mul_pos (mul_pos ag bg) cg) dg
    exact ne_of_gt (((lower h).trans (mul_le_mul_of_nonneg_left
      (mult_mono al bl cl dl) (by norm_num : (0:ℚ) ≤ 3))).trans_lt (lt_add_of_pos_right _ hp))

private lemma jump_ok {p n : ℕ} (hp : Nat.Prime p) (ho : p % 2 = 1)
    (hn : n % 2 = 1) (h : n ≤ p) : jump n ≤ p ∧ jump n % 2 = 1 := by
  unfold jump
  split
  next hdiv =>
    have hne : n ≠ p := by
      rintro rfl
      rcases hdiv with ⟨_, h | h⟩
      · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
        omega
      · have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
        omega
    omega
  next => exact ⟨h, hn⟩

private lemma nxt_le {p n : ℕ} (hp : Nat.Prime p) (ho : p % 2 = 1) (h : n < p) :
    nxt n ≤ p := by
  have := hp.two_le
  have hx := jump_ok (n := (max 1 n+1)/2*2+1) hp ho (by omega) (by omega)
  exact (jump_ok hp ho hx.2 hx.1).1

private lemma nxt_two (n : ℕ) : 2 ≤ nxt n := by
  have hn (x : ℕ) : x ≤ jump x := by unfold jump; split <;> omega
  exact le_trans (by omega : 2 ≤ (max 1 n+1)/2*2+1) ((hn _).trans (hn _))

private lemma Has.left {b : Box} {p e n : ℕ} (h : Has b p e) (hn : p ≤ n) :
    Has {b with hi := n} p e := ⟨h.two, h.lo, Or.inr hn, h.le, h.eq⟩

private lemma Has.right {b : Box} {p e n : ℕ} (h : Has b p e) (hn : nxt n ≤ p) :
    Has (b.right n) p e := ⟨nxt_two _, hn, h.hi, h.le, h.eq⟩

private lemma Has.split {b : Box} {p e : ℕ} (h : Has b p e) :
    Has b.pin p e ∨ Has b.succ p e := by
  rcases h.le.eq_or_lt with he | he
  · exact Or.inl ⟨h.two, h.lo, h.hi, h.le, fun _ => he.symm⟩
  · exact Or.inr ⟨h.two, h.lo, h.hi, he, fun hf => False.elim (he.ne' (h.eq hf))⟩

private theorem verify_sound {p q r s i j k l : ℕ}
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (oq : q % 2 = 1) (orr : r % 2 = 1) (os : s % 2 = 1)
    (hqr : q < r) (hrs : r < s)
    {n : ℕ} {a b c d : Box} (ha : Has a p i) (hb : Has b q j) (hc : Has c r k)
    (hd : Has d s l) (hv : verify n a b c d) :
    3 * (mult (f p i) (f q j) (f r k) (f s l)).val +
      (mult (g p i) (g q j) (g r k) (g s l)).val ≠ 4 := by
  induction n generalizing a b c d with
  | zero => simp [verify] at hv
  | succ n ih =>
    rw [verify] at hv
    simp only [hb.not_empty, hc.not_empty, hd.not_empty, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hh : done a b c d = true
    · exact done_sound ha hb hc hd hh
    rw [if_neg hh] at hv
    cases ht : choose a b c d with
    | e1 =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases ha.split with h | h
      · exact ih h hb hc hd hv.1
      · exact ih h hb hc hd hv.2
    | e2 =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases hb.split with h | h
      · exact ih ha h hc hd hv.1
      · exact ih ha h hc hd hv.2
    | e3 =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases hc.split with h | h
      · exact ih ha hb h hd hv.1
      · exact ih ha hb h hd hv.2
    | e4 =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases hd.split with h | h
      · exact ih ha hb hc h hv.1
      · exact ih ha hb hc h hv.2
    | q t =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases le_or_gt q t with h | h
      · exact ih ha (hb.left h) hc hd hv.1
      have hq' := nxt_le hq oq h
      have hr' := nxt_le hr orr (hq'.trans_lt hqr)
      have hs' := nxt_le hs os (hr'.trans_lt hrs)
      exact ih ha (hb.right hq') (hc.right hr') (hd.right hs') hv.2
    | r t =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases le_or_gt r t with h | h
      · exact ih ha hb (hc.left h) hd hv.1
      have hr' := nxt_le hr orr h
      have hs' := nxt_le hs os (hr'.trans_lt hrs)
      exact ih ha hb (hc.right hr') (hd.right hs') hv.2
    | s t =>
      simp only [ht, Bool.and_eq_true] at hv
      rcases le_or_gt s t with h | h
      · exact ih ha hb hc (hd.left h) hv.1
      · exact ih ha hb hc (hd.right (nxt_le hs os h)) hv.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem ok5 : start 5 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem ok7 : start 7 7 = true := by decide +kernel

private lemma normalized {m : ℕ} (hm : m ≠ 0)
    (heq : 3 * sigma 1 (m^2) + 1 = 4*(m^2)) :
    3 * (∏ p ∈ m.primeFactors, (f p (m.factorization p)).val) +
      (∏ p ∈ m.primeFactors, (g p (m.factorization p)).val) = 4 := by
  have hn := pow_ne_zero 2 hm
  have hσ : (∏ p ∈ m.primeFactors, (f p (m.factorization p)).val) =
      (sigma 1 (m^2) : ℚ) / (↑(m^2 : ℕ) : ℚ) := by
    calc
      _ = ∏ p ∈ (m^2).primeFactors, (∑ i ∈ Finset.range ((m^2).factorization p + 1),
            (p : ℚ)^i) / (p : ℚ)^((m^2).factorization p) := by
        rw [Nat.primeFactors_pow m (by decide)]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [f_sum (Nat.prime_of_mem_primeFactors hp).two_le]
        simp [Nat.factorization_pow]
      _ = _ := by
        have hp := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_pow_factorization hn)
        simp only [Nat.cast_prod, Nat.cast_pow] at hp
        rw [Finset.prod_div_distrib,
          sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
        simp only [Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, mul_one, hp]
  have hg : (∏ p ∈ m.primeFactors, (g p (m.factorization p)).val) =
      1 / (↑(m^2 : ℕ) : ℚ) := by
    have hp := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_pow_factorization hn)
    rw [Nat.primeFactors_pow m (by decide)] at hp
    simp only [Nat.cast_prod, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Nat.cast_pow] at hp
    calc
      _ = ∏ p ∈ m.primeFactors, 1 / (p:ℚ)^(2*m.factorization p) :=
          Finset.prod_congr rfl fun p hp => g_eq (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_pow, hp]
  have hn' : (↑(m^2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [hσ, hg, ← mul_div_assoc, ← add_div, div_eq_iff hn']
  exact_mod_cast heq

private theorem solve (m : ℕ) (ho : Odd m) (hc : m.primeFactors.card = 4)
    (hmin : 3 < (m*m).minFac) :
    3 * sigma 1 (m^2) + 1 ≠ 4*(m^2) := by
  intro heq
  have hm : m ≠ 0 := by rintro rfl; simp at ho
  have len : (m.primeFactors.sort (· ≤ ·)).length = 4 := by simpa using hc
  obtain ⟨p,q,r,s,hsort⟩ := List.length_eq_four.mp len
  have pair := m.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at pair
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at pair
  obtain ⟨⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs, _⟩ := pair
  have hset : m.primeFactors = {p,q,r,s} := by
    ext x
    rw [← Finset.mem_sort (· ≤ ·), hsort]
    simp
  have info (x : ℕ) (hx : x ∈ m.primeFactors) :
      Nat.Prime x ∧ x % 2 = 1 ∧ 1 ≤ m.factorization x := by
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hx
    refine ⟨h, h.eq_two_or_odd.resolve_left ?_, h.factorization_pos_of_dvd hm hd⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  obtain ⟨pp,op,ep⟩ := info p (by simp [hset])
  obtain ⟨pq,oq,eq⟩ := info q (by simp [hset])
  obtain ⟨pr,orr,er⟩ := info r (by simp [hset])
  obtain ⟨ps,os,es⟩ := info s (by simp [hset])
  have hp5 : 5 ≤ p := by
    have hd : p ∣ m := (Nat.mem_primeFactors.mp (by simp [hset] : p ∈ m.primeFactors)).2.1
    have := Nat.minFac_le_of_dvd pp.two_le (dvd_mul_of_dvd_left hd m)
    omega
  have hv : ∃ a b : ℕ, 2 ≤ a ∧ a ≤ p ∧ (b = 0 ∨ p ≤ b) ∧ start a b := by
    have hn : p ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ pp)
    have hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ 13 ≤ p := by omega
    rcases hp with rfl | rfl | rfl | hp
    · exact ⟨5,5,by decide,le_rfl,Or.inr le_rfl,ok5⟩
    · exact ⟨7,7,by decide,le_rfl,Or.inr le_rfl,ok7⟩
    · exact ⟨11,11,by decide,le_rfl,Or.inr le_rfl,by decide +kernel⟩
    · exact ⟨13,0,by decide,hp,Or.inl rfl,by decide +kernel⟩
  obtain ⟨a,b,h2,ha,hb,hv⟩ := hv
  have hq := nxt_le pq oq (ha.trans_lt hpq)
  have hr := nxt_le pr orr (hq.trans_lt hqr)
  have hs := nxt_le ps os (hr.trans_lt hrs)
  apply verify_sound (p := p) (i := m.factorization p) (j := m.factorization q)
    (k := m.factorization r) (l := m.factorization s)
    pq pr ps oq orr os hqr hrs (hv := hv)
    ⟨h2,ha,hb,ep,by simp⟩
    ⟨nxt_two _, hq, Or.inl rfl, eq, by simp⟩
    ⟨nxt_two _, hr, Or.inl rfl, er, by simp⟩
    ⟨nxt_two _, hs, Or.inl rfl, es, by simp⟩
  have hn := normalized hm heq
  simp only [hset, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    hpq.ne, hpr.ne, hps.ne, hqr.ne, hqs.ne, hrs.ne, or_self, not_false_eq_true,
    Finset.prod_singleton, mult, Fr.val_times, mul_assoc] at hn ⊢
  exact hn


/-- The first remaining case has exactly five distinct odd prime factors. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 5 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

/-- The remaining cases have at least six distinct odd prime factors. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → 3 < (b*b).minFac → 6 ≤ (b*b).primeFactors.card →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h h6 b ho hb hm hc hi
  rcases hc.eq_or_lt with h4 | h5
  · rw [← pow_two, Nat.primeFactors_pow b (by decide)] at h4
    simpa only [pow_two] using solve b ho h4.symm hm
  · rcases (show 5 ≤ (b*b).primeFactors.card from h5).eq_or_lt with he | he
    · exact h b ho hb hm he.symm hi
    · exact h6 b ho hb hm he hi

end OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H2_R1
