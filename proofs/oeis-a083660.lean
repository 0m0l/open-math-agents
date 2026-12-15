import OMAStatements.S_oeis_a083660

/- Farideh Firoozbakht, OEIS A083660. Statement by Sudharsan Rajendiran.
The first disproof, PR #75946, found n = 10000000010 and established the
concatenation and digit-shift recurrences used below. We classify every n
for which 11 divides the concatenation for every choice of separator. -/
namespace OMA.S_oeis_a083660
private def sh (x : ℕ) := 10 ^ (dig x).length
private theorem valdig (x : ℕ) : Nat.ofDigits 10 (dig x) = x := by
  by_cases h : x = 0
  · simp [h, dig]
  · simp [dig,h,Nat.ofDigits_digits]
private theorem catv (x y : ℕ) : cat x y = y + sh y * x := by
  simp [cat, Nat.ofDigits_append, valdig, sh]
private theorem catpos (x y : ℕ) (hx : 0 < x) : 0 < cat x y := by
  rw [catv]; unfold sh; positivity
private theorem shcat (x y : ℕ) (hx : 0 < x) : sh (cat x y) = sh y * sh x := by
  have hc := catpos x y hx
  by_cases hy : y = 0
  · subst y
    have hv : cat x 0 = 0 + 10 ^ 1 * x := by simp [catv,sh,dig]
    have hd := Nat.digits_append_zeroes_append_digits (b := 10) (k := 1) (m := x) (n := 0) (by decide) hx
    simp at hd
    simp only [sh,dig,if_neg (Nat.ne_of_gt hc),if_neg (Nat.ne_of_gt hx)]
    rw [hv]
    have e := congrArg List.length hd.symm
    simp at e
    simp only [↓reduceIte, List.length_singleton, pow_one, zero_add, Nat.mul_comm 10 x] at *
    rw [e, pow_succ]; omega
  · have hd := Nat.digits_append_digits (b := 10) (m := x) (n := y) (by decide)
    have hv : cat x y = y + 10 ^ (Nat.digits 10 y).length * x := by simp [catv,sh,dig,hy]
    simp only [sh, dig, if_neg (Nat.ne_of_gt hc), if_neg hy, if_neg (Nat.ne_of_gt hx)]
    simp only [hv, ← hd, List.length_append, pow_add]
private theorem cpos (k m : ℕ) : 0 < C (k+1) m := by
  cases k with
  | zero => exact Nat.zero_lt_one
  | succ k => exact catpos _ _ (catpos _ _ (by omega))

private abbrev T := Nat × Nat × Nat
private def step (h q k : Nat) (t : T) : T :=
  ((t.1 + t.2.2 * q * k)%11, (t.2.1 + t.2.2)%11, (t.2.2*q*h)%11)
private def Good (n m : Nat) (t : T) :=
  (C n m : ZMod 11) = t.1 + t.2.1 * (m : ZMod 11) ∧ (sh (C n m) : ZMod 11) = t.2.2
private theorem nextGood {n m d q : ℕ} (hn : 1 ≤ n) (hs : (sh (n+1) : ZMod 11) = d)
    (hq : (sh m : ZMod 11) = q) {t : T} (ht : Good n m t) :
    Good (n+1) m (step d q ((n+1)%11) t) := by
  obtain ⟨a,b⟩ := ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold Good step
  simp only [C, shcat _ _ (catpos _ _ (by omega : 0 < k+1+1)), shcat _ _ (by omega : 0 < k+1+1)]
  simp only [catv]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at *
  rw [a,b,hq,hs]; constructor <;> ring

private theorem width {n d : ℕ} (l : 10^d ≤ n) (u : n < 10^(d+1)) : sh n = 10^(d+1) := by
  have hn : n ≠ 0 := by
    have : 0 < 10^d := by positivity
    omega
  have h1 := (Nat.lt_digits_length_iff (b:=10) (k:=d) (by decide) n).2 l
  have h2 := (Nat.digits_length_le_iff (b:=10) (k:=d+1) (by decide) n).2 u
  simp [sh,dig,hn,show (Nat.digits 10 n).length = d+1 by omega]
private theorem blockCert {m q h d start : ℕ} (tab : Nat → T)
    (hstart : 1 ≤ start) (hl : 10^d ≤ start+1) (hd : ((10^(d+1):Nat) : ZMod 11) = h)
    (hq : (sh m : ZMod 11) = q) (initial : Good start m (tab 0))
    (hc : ∀ i : Fin 22, step h q ((start+i.val+1)%11) (tab i.val) = tab ((i.val+1)%22))
    (j : ℕ) (hu : start+j < 10^(d+1)) : Good (start+j) m (tab (j%22)) := by
  induction j with
  | zero => exact initial
  | succ j ih =>
    have eq := hc ⟨j%22, Nat.mod_lt _ (by decide)⟩
    change step h q ((start+j%22+1)%11) (tab (j%22)) = tab ((j%22+1)%22) at eq
    rw [show (start+j%22+1)%11 = (start+j+1)%11 by omega, show (j%22+1)%22 = (j+1)%22 by omega] at eq
    rw [←eq]
    apply nextGood (by omega) _ hq (ih (by omega))
    rw [width (d:=d) (by omega) (by omega)]; exact hd

private def sep (b : Bool) : ℕ := if b then 10 else 1
private def lastPos (r : ℕ) : ℕ := if r % 2 = 0 then 11 else 9
private def shift (r : ℕ) : ℕ := if r % 2 = 0 then 10 else 1

/-- State just after the last r-digit integer, indexed by r modulo 22. -/
private def edge (r : ℕ) (b : Bool) : T :=
  if b then (r % 2, (r + 1 + r % 2) % 11, 10)
  else (6 - r % 2, (22 - r + r % 2) % 11, 10)

private def walk (h q s : ℕ) (v : T) : ℕ → T
  | 0 => v
  | j+1 => step h q ((s+j+1)%11) (walk h q s v j)
private def row (r : ℕ) (b : Bool) := walk (shift r) (sep b) (lastPos r) (edge r b)

set_option maxRecDepth 4096 in
private theorem cycle (r i : Fin 22) (b : Bool) :
    step (shift r) (sep b) ((lastPos r+i.val+1)%11) (row r b i) =
      row r b ((i.val+1)%22) := by
  revert r i b
  decide +kernel

private theorem nextEdge (r : Fin 22) (b : Bool) :
    row r b (if r.val % 2 = 0 then 20 else 2) = edge ((r.val+1)%22) b := by
  revert r b
  decide +kernel

private theorem pow22 (k : ℕ) : 10^(k+1) % 22 = if k % 2 = 0 then 10 else 12 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private theorem boundary {k : ℕ} (hk : 1 ≤ k) :
    (10^k-1)%22 = lastPos (k%22) ∧ (9*10^k)%22 = (if k%22%2 = 0 then 20 else 2) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := pow22 v
  have pos : 0 < 10^(v+1) := by positivity
  rw [Nat.mul_mod]; unfold lastPos
  split_ifs at * <;> omega

private theorem shiftCast (k : ℕ) : (10 : ZMod 11)^(k+1) = (shift (k%22) : ℕ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ih]; unfold shift
    split_ifs <;> first | decide | omega

private theorem firstEdge (m : ℕ) (b : Bool) (hq : (sh m : ZMod 11) = sep b) :
    Good 9 m (edge 1 b) := by
  let tab := walk 10 (sep b) 1 (1,0,10)
  have h0 : Good 1 m (tab 0) := by simp [tab,walk,Good,C,sh,dig]
  have hc : ∀ i : Fin 22, step 10 (sep b) ((1+i.val+1)%11) (tab i.val) = tab ((i.val+1)%22) := by
    cases b <;> decide +kernel
  have h := blockCert (start:=1) (d:=0) tab (by decide) (by decide) (by decide) hq h0 hc 8 (by decide)
  have e : tab (8%22) = edge 1 b := by cases b <;> decide +kernel
  exact e ▸ h

private theorem band {k m : ℕ} (hk : 1 ≤ k) (b : Bool) (hq : (sh m : ZMod 11) = sep b)
    (base : Good (10^k-1) m (edge (k%22) b)) (j : ℕ) (hu : 10^k-1+j < 10^(k+1)) :
    Good (10^k-1+j) m (row (k%22) b (j%22)) := by
  have big : 10 ≤ 10^k := le_trans (by decide : 10 ≤ 10^1) (Nat.pow_le_pow_right (by decide) hk)
  refine blockCert (start:=10^k-1) (d:=k) _ (by omega) (by omega) (by simpa using shiftCast k) hq base ?_ j hu
  intro i
  have hc := cycle ⟨k%22, Nat.mod_lt _ (by decide)⟩ i b
  change step _ _ ((lastPos (k%22)+i.val+1)%11) _ = _ at hc
  have h := (boundary hk).1
  rwa [show (10^k-1+i.val+1)%11 = (lastPos (k%22)+i.val+1)%11 by omega]

private theorem edges (k m : ℕ) (b : Bool) (hq : (sh m : ZMod 11) = sep b) :
    Good (10^(k+1)-1) m (edge ((k+1)%22) b) := by
  induction k with
  | zero => exact firstEdge m b hq
  | succ k ih =>
    have pos : 0 < 10^(k+1) := by positivity
    have eqn : 10^(k+1)-1+9*10^(k+1) = 10^(k+1+1)-1 := by rw [pow_succ 10 (k+1)]; omega
    have endPos : 0 < 10^(k+1+1) := by positivity
    have h := band (k:=k+1) (by omega) b hq ih (9*10^(k+1)) (by omega)
    rw [eqn,(boundary (by omega : 1 ≤ k+1)).2] at h
    have e := nextEdge ⟨(k+1)%22,Nat.mod_lt _ (by decide)⟩ b
    change row ((k+1)%22) b _ = edge (((k+1)%22+1)%22) b at e
    rw [show ((k+1)%22+1)%22 = (k+1+1)%22 by omega] at e
    exact e ▸ h

private def affine (v : T) (m : ℕ) : ZMod 11 := (v.1 : ZMod 11) + v.2.1 * (m : ZMod 11)

/-- The two one-digit separators and the two two-digit separators detect both
coefficients of each affine function. The two coefficients then vanish for
both parities of separator width. -/
private theorem classify (r i : Fin 22) :
    ((affine (row r true i) 0 = 0 ∧ affine (row r true i) 1 = 0 ∧
      affine (row r false i) 10 = 0 ∧ affine (row r false i) 11 = 0) ↔
      r.val = 10 ∧ (lastPos r + i.val)%22 = 0) ∧
    (r.val = 10 → (lastPos r + i.val)%22 = 0 → ∀ b, (row r b i).1 = 0 ∧ (row r b i).2.1 = 0) := by
  revert r i
  decide +kernel

private theorem separator (m : ℕ) : ∃ b, (sh m : ZMod 11) = sep b := by
  suffices ∀ k : ℕ, ∃ b, (10 : ZMod 11)^k = sep b by simpa [sh] using this (dig m).length
  intro k
  induction k with
  | zero => exact ⟨false,by decide⟩
  | succ k ih => obtain ⟨b,h⟩ := ih; exact ⟨!b,by rw [pow_succ,h]; cases b <;> decide⟩

theorem universal_eleven {n : ℕ} (hn : 0 < n) :
    (∀ m, 11 ∣ C n m) ↔ (Nat.digits 10 n).length % 22 = 11 ∧ n % 22 = 0 := by
  let k := Nat.log 10 n
  have lo : 10^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hi : n < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have dl := (Nat.lt_digits_length_iff (b:=10) (k:=k) (by decide) n).2 lo
  have du := (Nat.digits_length_le_iff (b:=10) (k:=k+1) (by decide) n).2 hi
  by_cases zero : k = 0
  · rw [zero] at hi dl du
    have lt : n < 10 := by simpa using hi
    have bad : ¬ 11 ∣ C n 0 := by interval_cases n <;> decide +kernel
    exact ⟨fun h => (bad (h 0)).elim, by omega⟩
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero zero
  let r : Fin 22 := ⟨k%22, Nat.mod_lt _ (by decide)⟩
  let j := n-(10^k-1)
  let i : Fin 22 := ⟨j%22,Nat.mod_lt _ (by decide)⟩
  have pos : 0 < 10^k := by positivity
  have hj : 10^k-1+j=n := by dsimp [j]; omega
  have idx : (lastPos r+i.val)%22 = n%22 := by
    have h := (boundary (by omega : 1 ≤ k)).1
    change (lastPos (k%22)+j%22)%22 = n%22
    omega
  have evalAt (b : Bool) (m : ℕ) (hm : (sh m : ZMod 11) = sep b) :
      (11 ∣ C n m) ↔ affine (row r b i) m = 0 := by
    have base : Good (10^k-1) m (edge (k%22) b) := hv ▸ edges v m b hm
    have h := band (k:=k) (by omega) b hm base j (hj ▸ hi)
    rw [hj] at h
    rw [← ZMod.natCast_eq_zero_iff]
    exact h.1.congr_left
  have c := classify r i
  constructor
  · intro divides
    have h := c.1.mp ⟨(evalAt true 0 (by decide)).mp (divides 0),
      (evalAt true 1 (by decide)).mp (divides 1), (evalAt false 10 (by decide)).mp (divides 10),
      (evalAt false 11 (by decide)).mp (divides 11)⟩
    change k%22 = 10 ∧ _ at h
    omega
  · rintro ⟨hd,h22⟩ m
    obtain ⟨b,hb⟩ := separator m
    have co := c.2 (show k%22 = 10 by omega) (idx.trans h22) b
    apply (evalAt b m hb).mpr
    simp [affine, co.1, co.2]

private theorem left_le_cat (x y : ℕ) : x ≤ cat x y := by
  rw [catv]; have h : 1 ≤ sh y := Nat.one_le_pow _ _ (by decide)
  nlinarith

/-- An unbounded family of starts with no prime concatenation. -/
theorem composite_family (t m : ℕ) : ¬ (C (10^(22*t+10)+10) m).Prime := by
  let k := 22*t+10
  let n := 10^k+10
  have hk : 10 ≤ k := by dsimp [k]; omega
  have p : 100 ≤ 10^k := le_trans (by decide : 100 ≤ 10^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have large : 11 < n := by dsimp [n]; omega
  have du := (Nat.digits_length_le_iff (b:=10) (k:=k+1) (by decide) n).2
    (by change 10^k+10 < 10^(k+1); rw [pow_succ 10 k]; omega)
  have dl := (Nat.lt_digits_length_iff (b:=10) (k:=k) (by decide) n).2 (by dsimp [n]; omega)
  have hc := pow22 (k-1)
  rw [show k-1+1 = k by omega] at hc
  have d : 11 ∣ C n m := (universal_eleven (by omega : 0 < n)).2 (by dsimp [n,k] at *; split_ifs at hc <;> omega) m
  intro prime
  change (C n m).Prime at prime
  have hd := (Nat.dvd_prime prime).mp d
  have bound : n ≤ C n m := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
    rw [hs, Nat.add_comm 2 s]
    exact (left_le_cat _ m).trans (left_le_cat _ _)
  omega
end OMA.S_oeis_a083660

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083660.main) := by
  intro h
  obtain ⟨m, _, hm⟩ := h (10^(22*0+10)+10) (by decide)
  exact OMA.S_oeis_a083660.composite_family 0 m hm
