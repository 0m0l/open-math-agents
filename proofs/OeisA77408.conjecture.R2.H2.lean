import OMAReductions.R_OeisA77408_conjecture_R2

/-! Carry propagation for a width-increasing ternary reverse-and-add step. -/

private abbrev ternaryValue (ds : List ℕ) : ℕ := Nat.ofDigits 3 ds

private def columnSum (l r : List ℕ) (i : ℕ) : ℕ :=
  l.getD i 0 + r.getD i 0

private def carryInto (l r : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (columnSum l r i + carryInto l r i) / 3

private lemma value_drop (ds : List ℕ) (i : ℕ) :
    ternaryValue (ds.drop i) = ds.getD i 0 + 3 * ternaryValue (ds.drop (i + 1)) := by
  induction i generalizing ds with
  | zero => cases ds <;> simp [ternaryValue, Nat.ofDigits_cons]
  | succ i ih =>
    cases ds with
    | nil => simp [ternaryValue]
    | cons d ds => simpa using ih ds

private lemma sum_div_pow (l r : List ℕ) (i : ℕ) :
    (ternaryValue l + ternaryValue r) / 3 ^ i =
      ternaryValue (l.drop i) + ternaryValue (r.drop i) + carryInto l r i := by
  induction i with
  | zero => simp [carryInto]
  | succ i ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, value_drop l i, value_drop r i]
    simp only [carryInto, columnSum]
    omega

private lemma column_equation (l r : List ℕ) (i : ℕ) :
    columnSum l r i + carryInto l r i =
      (Nat.digits 3 (ternaryValue l + ternaryValue r)).getD i 0 + 3 * carryInto l r (i + 1) := by
  rw [Nat.getD_digits _ _ (by decide), sum_div_pow, value_drop l i, value_drop r i]
  simp only [carryInto, columnSum]
  omega

private lemma getD_lt_three {ds : List ℕ} (hd : ∀ d ∈ ds, d < 3) (i : ℕ) :
    ds.getD i 0 < 3 := by
  by_cases hi : i < ds.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hd _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

private lemma carry_le_one {l r : List ℕ}
    (hl : ∀ d ∈ l, d < 3) (hr : ∀ d ∈ r, d < 3) (i : ℕ) : carryInto l r i ≤ 1 := by
  induction i with
  | zero => simp [carryInto]
  | succ i ih =>
    have hd₁ := getD_lt_three hl i
    have hd₂ := getD_lt_three hr i
    simp only [carryInto, columnSum]
    omega

-- Here s, c and p are the raw column sums, carries and output digits.
private lemma raw_eq_four_mul_carry {n : ℕ} (hn : 0 < n) (s c p : ℕ → ℕ)
    (hcol : ∀ i < n, s i + c i = p i + 3 * c (i + 1))
    (hsym : ∀ i < n, s (n - 1 - i) = s i)
    (hpal : ∀ i ≤ n, p i = p (n - i))
    (hc : ∀ i, c i ≤ 1) (hp : ∀ i, p i < 3)
    (hc0 : c 0 = 0) (hcn : c n = 1) (hpn : p n = 1) :
    ∀ i < n, s i = 4 * c (i + 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    -- The first output digit is 1, and the mirrored last column must carry.
    have hfirst := hcol 0 hn
    simp only [Nat.zero_add] at hfirst ⊢
    have hlast := hcol (n - 1) (by omega)
    have hend : n - 1 + 1 = n := by omega
    have hs : s (n - 1) = s 0 := by simpa using hsym 0 hn
    have hp0 : p 0 = 1 := by simpa [hpn] using hpal 0 (Nat.zero_le n)
    rw [hend, hcn, hs] at hlast
    have hlastCarryBound := hc (n - 1)
    have hfirstCarryBound := hc 1
    omega
  | succ i ih =>
    intro hi
    -- Column j mirrors raw column i and output digit i + 1.
    let j := n - 1 - i
    have hprev : s i = 4 * c (i + 1) := ih (by omega)
    have hprevRev : s j = s i := hsym i (by omega)
    have hnextRev : s (j - 1) = s (i + 1) := by
      have he : n - 1 - (i + 1) = j - 1 := by
        dsimp [j]
        omega
      simpa only [he] using hsym (i + 1) hi
    have hpd : p (i + 1) = p j := by
      have he : n - (i + 1) = j := by
        dsimp [j]
        omega
      simpa only [he] using hpal (i + 1) hi.le
    have hj : j < n := by dsimp [j]; omega
    have hjpos : 0 < j := by dsimp [j]; omega
    have hprevCol := hcol j hj
    have hcarry := hc j
    have hprevDigit := hp j
    have hprevCarryBound := hc (i + 1)
    have hprevCarry : c (j + 1) = c (i + 1) := by omega
    have hnextCol := hcol (i + 1) hi
    have he : j - 1 + 1 = j := by omega
    have hnextRevCol := hcol (j - 1) (by omega)
    rw [he, hnextRev] at hnextRevCol
    have hnextRevDigit := hp (j - 1)
    have hnextRevCarry := hc (j - 1)
    -- The two copies of the next raw sum force the same outgoing carry.
    have hnextCarry : c (i + 1 + 1) = c j := by omega
    omega

open OeisA77408

-- Step H2 of reduction OeisA77408.conjecture.R2 (reductions/OeisA77408.conjecture.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H2 := by
  intro m hm hpal hgrow
  let d := Nat.digits 3 m
  let x := m + revBase 3 m
  let n := d.length
  let t := Nat.digits 3 x
  have hx : x = ternaryValue d + ternaryValue d.reverse := by
    simp only [x, d, revBase, ternaryValue, Nat.ofDigits_digits]
  have hn : 0 < n := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  have hd : ∀ a ∈ d, a < 3 := fun _ ha => Nat.digits_lt_base (by decide) ha
  have hdr : ∀ a ∈ d.reverse, a < 3 := fun a ha => hd a (List.mem_reverse.mp ha)
  have ht : ∀ a ∈ t, a < 3 := fun _ ha => Nat.digits_lt_base (by decide) ha
  have hquot : x / 3 ^ n = carryInto d d.reverse n := by
    rw [hx, sum_div_pow]
    have hl : d.drop n = [] := List.drop_eq_nil_of_le le_rfl
    have hr : d.reverse.drop n = [] := List.drop_eq_nil_of_le (by simp [n])
    simp [hl, hr, ternaryValue]
  have hcn : carryInto d d.reverse n = 1 := by
    have hlo : 1 ≤ x / 3 ^ n := (Nat.le_div_iff_mul_le (by positivity)).2 (by
      simpa using (Nat.lt_digits_length_iff (by decide) x).1 hgrow)
    have hhi := carry_le_one hd hdr n
    omega
  have hwidth : t.length = n + 1 := by
    have hupper : x < 3 ^ (n + 1) := by
      rw [pow_succ, mul_comm (3 ^ n) 3]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [hquot, hcn]; decide)
    have hle : t.length ≤ n + 1 := (Nat.digits_length_le_iff (by decide) x).2 hupper
    change n < t.length at hgrow
    omega
  have htn : t.getD n 0 = 1 := by
    change (Nat.digits 3 x).getD n 0 = 1
    rw [Nat.getD_digits _ _ (by decide), hquot, hcn]
  have htPal : t = t.reverse := by
    apply Nat.ofDigits_inj_of_len_eq (by decide) List.length_reverse.symm ht
      (fun a ha => ht a (List.mem_reverse.mp ha))
    rw [show Nat.ofDigits 3 t = x from Nat.ofDigits_digits 3 x]
    exact hpal
  have hmirror (i : ℕ) (hi : i ≤ n) : t.getD i 0 = t.getD (n - i) 0 := by
    have hi' : i < t.length := by omega
    calc
      t.getD i 0 = t.reverse.getD i 0 := congrArg (fun l : List ℕ => l.getD i 0) htPal
      _ = t.getD (t.length - 1 - i) 0 := congrFun (List.getD_reverse i hi') 0
      _ = t.getD (n - i) 0 := by rw [hwidth]; simp
  have hsym (i : ℕ) (hi : i < n) : columnSum d d.reverse (n - 1 - i) = columnSum d d.reverse i := by
    have hj : n - 1 - i < n := by omega
    unfold columnSum
    rw [List.getD_reverse (n - 1 - i) hj, List.getD_reverse i hi]
    have he : d.length - 1 - (n - 1 - i) = i := by
      change n - 1 - (n - 1 - i) = i
      omega
    rw [he]
    exact Nat.add_comm _ _
  have hcol (i : ℕ) : columnSum d d.reverse i + carryInto d d.reverse i =
      t.getD i 0 + 3 * carryInto d d.reverse (i + 1) := by
    change _ = (Nat.digits 3 x).getD i 0 + _
    rw [hx]
    exact column_equation d d.reverse i
  have hraw := raw_eq_four_mul_carry hn (columnSum d d.reverse) (carryInto d d.reverse)
    (fun i => t.getD i 0) (fun i _ => hcol i) hsym hmirror
    (carry_le_one hd hdr) (getD_lt_three ht) rfl hcn htn
  have heq : d = d.reverse := by
    apply List.ext_getElem List.length_reverse.symm
    intro i hi hir
    rw [← List.getD_eq_getElem d 0 hi, ← List.getD_eq_getElem d.reverse 0 hir]
    have hsum := hraw i hi
    have hdi := getD_lt_three hd i
    have hdri := getD_lt_three hdr i
    unfold columnSum at hsum
    omega
  change m = ternaryValue d.reverse
  rw [← heq]
  exact (Nat.ofDigits_digits 3 m).symm
