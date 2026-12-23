import OMAReductions.R_oeis_a272322_R1
import Mathlib

/-!
# How far from the right must one look to see all ten digits of n^n?

After deleting trailing zeros, 158 places suffice from 41 to 1048575
apart from the powers of ten. The unique worst case is 736113 (digit 6).
`upper_tail` gives the exact distribution above 135 places. All positions
are genuine decimal places; in particular, no padding can supply a zero.

Credit: @jmillertasirio
-/

open OMA.S_oeis_a272322

namespace DecimalWindow

/-- The decimal digit at position i, counting units as position 0. -/
def digit (x i : ℕ) := x / 10^i % 10

def Hit (x d : ℕ) := ∃ i : ℕ, 10^i ≤ x ∧ digit x i = d

def Covers (x w : ℕ) := ∀ d : ℕ, d < 10 → ∃ i < w, 10^i ≤ x ∧ digit x i = d

lemma hit_iff {x d : ℕ} : Hit x d ↔ d ∈ Nat.digits 10 x := by
  have read (i : ℕ) (hi : i < (Nat.digits 10 x).length) :
      (Nat.digits 10 x)[i] = digit x i := by
    have h := Nat.getD_digits x i (b := 10) (by decide)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
    exact h
  constructor
  · rintro ⟨i,hi,e⟩
    exact List.mem_of_getElem ((read i ((Nat.lt_digits_length_iff (by decide) x).mpr hi)).trans e)
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,(Nat.lt_digits_length_iff (by decide) x).mp hi,(read i hi).symm.trans e⟩

lemma shift {x d k : ℕ} (h : Hit (x / 10^k) d) : Hit x d := by
  obtain ⟨i,hi,e⟩ := h
  refine ⟨k+i,?_,?_⟩
  · rw [pow_add, mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hi
  · unfold digit at *
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact e

lemma read_mod (x : ℕ) {i w : ℕ} (hi : i < w) :
    digit (x % 10^w) i = digit x i := by
  have e : w = i + ((w-i-1)+1) := by omega
  unfold digit
  rw [e, pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mul_left_mod]

lemma of_mod {x w : ℕ} (h : ∀ d < 10, Hit (x % 10^w) d) : Covers x w := by
  intro d hd
  obtain ⟨i,hi,e⟩ := h d hd
  have lt : i < w := by
    by_contra! hn
    exact (Nat.mod_lt x (by positivity : 0 < 10^w)).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 10) hn).trans hi)
  rw [read_mod x lt] at e
  exact ⟨i,lt,hi.trans (Nat.mod_le ..),e⟩

/- A ten-bit entry for each triple, including leading zeros *within* the
   triple. The kernel checks all 1000 entries against the radix formula. -/
def table : ℕ := 0x80300a0240882108220480a01c0300e0340c8310c2304c0b01a0380a02c0a8290a2284a0a8190340b0240982509224490a4188320a8260882308a22488a2184310a42508c2108621484a1182308a22488a2188220c82a0981304a1244892148320481a0580b02a0a4288a1282a0680a0380701a0641886118260580e01c0300e0340c8310c2304c0b01c010060140481104210440901e0180601c0681906218460981d014070140581505214450941c812068160481304a12448921c4110641504c1104611444911c2108621484a1184210c42909c110461144491144310441905c090260942489124290640903c050160541485114250540d01a0380a02c0a8290a2284a0a81e0180601c0681906218460981a0180200c0280902208420881b01c0300c0380d0320c4308c1a81a0280e0280b02a0a4288a1a4190240d02c0902609424891a2188220c82a0982208c22889a1184210c4290942308421885a0982208c2288922288620883a0581204c1284912248520c8190340b0240982509224490a41d014070140581505214450941b01c0300c0380d0320c4308c190140300401805012044108419816038060180701a0641886194150340501c050160541485192148320481a0581204c12849911443104419054130441184590942308421885212846108439054130441184511244510c4188320a8260882308a22488a21c812068160481304a12448921a81a0280e0280b02a0a4288a19816038060180701a064188618812028060080300a024088218c1302c0700c0300e0340c8318a1282a0680a0380a02c0a8298912429064090340b024098258892228862088320a826088238852128461084310a42508c2184310a42508c2108621484a11c4110641504c1104611444911a4190240d02c090260942489194150340501c05016054148518c1302c0700c0300e0340c83184110240500c010060140481186118260580e0180601c0681985114250540d014070140581584912248520c812068160481384511244510c4110641504c1182308a22488a2188220c82a09c2108621484a1184210c42909a2188220c82a0982208c2288992148320481a0581204c128498a1282a0680a0380a02c0a82986118260580e0180601c0681982108220480a0180200c028098310c2304c0b01c0300c0380d8290a2284a0a81a0280e0280b82509224490a4190240d02c0981304a1244892148320481a05c110461144491144310441905a1184210c429094230842188591144310441905413044118458912429064090340b0240982585114250540d01407014058158310c2304c0b01c0300c0380d811042104409014030040180581906218460981603806018078150521445094150340501c0580b02a0a4288a1282a0680a03c090260942489124290640903a0982208c228892228862088390942308421885212846108438892228862088320a8260882384912248520c81206816048138290a2284a0a81a0280e0280b8190621846098160380601807809022084208812028060080380d0320c4308c1302c0700c0380701a0641886118260580e01c050160541485114250540d01a0581204c1284912248520c819054130441184511244510c418852128461084310a42508c2184511244510c4110641504c1182509224490a4190240d02c098150521445094150340501c0580d0320c4308c1302c0700c038050120441084110240500c01

def mask (x : ℕ) := Nat.mod (Nat.shiftRight table (Nat.mul (Nat.mod x 1000) 10)) 1024

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma table_ok : ∀ j : Fin 1000, mask j.val =
    2^(j.val%10) ||| 2^(j.val/10%10) ||| 2^(j.val/100%10) := by decide +kernel

lemma three {x d : ℕ} (hx : 100 ≤ x) (h : (mask x).testBit d = true) : Hit x d := by
  have e : mask x = mask (x%1000) := by
    change (table >>> (x%1000*10)) % 1024 = (table >>> (x%1000%1000*10)) % 1024
    rw [Nat.mod_mod]
  rw [e, table_ok ⟨x%1000, Nat.mod_lt _ (by decide)⟩] at h
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
  rcases h with (h|h)|h
  · exact ⟨0,by omega,by unfold digit; omega⟩
  · exact ⟨1,by omega,by unfold digit; omega⟩
  · exact ⟨2,hx,by unfold digit; omega⟩

def fifteen (x : ℕ) :=
  Nat.lor (mask x) (Nat.lor (mask (Nat.div x 1000)) (Nat.lor (mask (Nat.div x 1000000))
    (Nat.lor (mask (Nat.div x 1000000000)) (mask (Nat.div x 1000000000000)))))

lemma fifteen_ok {x d : ℕ} (hx : 10^14 ≤ x) (h : (fifteen x).testBit d = true) : Hit x d := by
  change (mask x ||| (mask (x / 1000) ||| (mask (x / 1000000) |||
    (mask (x / 1000000000) ||| mask (x / 1000000000000))))).testBit d = true at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h|h|h|h|h
  · exact three (by omega) h
  · exact shift (k := 3) (three (by omega) h)
  · exact shift (k := 6) (three (by omega) h)
  · exact shift (k := 9) (three (by omega) h)
  · exact shift (k := 12) (three (by omega) h)

/-- Test up to k groups, stopping only at a complete group of fifteen
    actual digits. `seen` is the union of the masks below this group. -/
def scan (x seen : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 =>
    let m := Nat.lor seen (fifteen x)
    (Nat.beq m 1023 && Nat.ble 100000000000000 x) || scan (Nat.div x 1000000000000000) m k

lemma scanned {k x seen : ℕ} (h : scan x seen k = true) : 10^14 ≤ x ∧
    ∀ d < 10, seen.testBit d = true ∨ Hit x d := by
  induction k generalizing x seen with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      obtain ⟨hm,hx⟩ := h
      have he : seen ||| fifteen x = 2^10-1 := Nat.eq_of_beq_eq_true hm
      have le : 10^14 ≤ x := by rw [Nat.ble_eq] at hx; exact hx
      refine ⟨le,fun d hd => ?_⟩
      have b : (seen ||| fifteen x).testBit d = true := by
        rw [he, Nat.testBit_two_pow_sub_one, decide_eq_true hd]
      rw [Nat.testBit_or, Bool.or_eq_true] at b
      exact b.imp_right (fifteen_ok le)
    · obtain ⟨hx,hb⟩ := ih h
      change 10^14 ≤ x / 10^15 at hx
      have le : 10^14 ≤ x := hx.trans (Nat.div_le_self ..)
      refine ⟨le, fun d hd => ?_⟩
      have b : (seen ||| fifteen x).testBit d = true ∨ Hit (x / 10^15) d := hb d hd
      rw [Nat.testBit_or, Bool.or_eq_true] at b
      rcases b with (a|a)|a
      · exact Or.inl a
      · exact Or.inr (fifteen_ok le a)
      · exact Or.inr (shift a)

/-- Peel at most k powers of ten from the base before exponentiating. -/
def strip (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => if Nat.beq (Nat.mod b 10) 0 then strip (Nat.div b 10) k else b

lemma stripped {n k : ℕ} (hn : 0 < n) (lt : n < 10^(k+1)) :
    (∃ j : ℕ, n = 10^j * strip n k) ∧ ¬ 10 ∣ strip n k := by
  induction k generalizing n with
  | zero =>
    rw [strip]
    exact ⟨⟨0,by simp⟩,fun h => (Nat.le_of_dvd hn h).not_gt lt⟩
  | succ k ih =>
    rw [strip]
    by_cases h : n % 10 = 0
    · have e : Nat.beq (Nat.mod n 10) 0 = true := by
        rw [show Nat.mod n 10 = 0 from h]
        rfl
      rw [if_pos e, show Nat.div n 10 = n / 10 from rfl]
      rw [pow_succ] at lt
      obtain ⟨⟨j,hj⟩,nd⟩ := ih (n := n/10) (by omega) (by omega)
      refine ⟨⟨j+1,?_⟩,nd⟩
      rw [pow_succ', mul_assoc, ← hj]
      omega
    · have e : Nat.beq (Nat.mod n 10) 0 ≠ true := by
        intro he; exact h (Nat.eq_of_beq_eq_true he)
      rw [if_neg e]
      exact ⟨⟨0,by simp⟩,mt Nat.mod_eq_zero_of_dvd h⟩

/-- Removing the zeros from n^n really leaves (strip n 6)^n. -/
theorem significant {n : ℕ} (hn : 0 < n) (lt : n < 1048576) :
    ∃ z : ℕ, n^n = 10^z * (strip n 6)^n ∧ ¬ 10 ∣ (strip n 6)^n := by
  obtain ⟨⟨j,hj⟩,nd⟩ := stripped (k := 6) hn (by omega)
  refine ⟨j*n,?_,?_⟩
  · conv => lhs; lhs; rw [hj]
    rw [mul_pow, pow_mul]
  · intro h
    have a := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) h)
    have b := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) h)
    exact nd (by omega)

/- Four radix-16 extension steps. We do not reduce the exponent, so this
   works also for bases divisible by either 2 or 5. -/
def extend (m b x n : ℕ) := Nat.mod (Nat.mul (Nat.pow x 16) (Nat.pow b (Nat.mod n 16))) m

def residue (m b n : ℕ) :=
  let step := extend m b
  step (step (step (step (Nat.pow b (Nat.div n 65536)) (Nat.div n 4096))
    (Nat.div n 256)) (Nat.div n 16)) n

lemma extend_ok {m x b n : ℕ} (h : x ≡ b^(n/16) [MOD m]) : extend m b x n = b^n % m := by
  calc
    extend m b x n = ((b^(n/16))^16 * b^(n%16)) % m :=
      (h.pow 16).mul_right _
    _ = _ := by rw [← pow_mul, ← pow_add, mul_comm (n / 16), add_comm, Nat.mod_add_div]

lemma residue_ok (m b n : ℕ) : residue m b n = b^n % m := by
  have h (a : ℕ) : extend m b (b^(a/16)) a ≡ b^a [MOD m] := by
    rw [extend_ok (Nat.ModEq.refl _)]
    exact Nat.mod_modEq _ _
  have e {a x : ℕ} (ha : x ≡ b^(a/16) [MOD m]) : extend m b x a ≡ b^a [MOD m] := by
    rw [extend_ok ha]
    exact Nat.mod_modEq _ _
  apply extend_ok
  apply e (a := n/16)
  rw [Nat.div_div_eq_div_mul]
  apply e (a := n/256)
  rw [Nat.div_div_eq_div_mul]
  have hh := h (n/4096)
  rw [Nat.div_div_eq_div_mul] at hh
  exact hh

/-- Above the 135-digit bulk cutoff, this is the exact answer. -/
def width (n : ℕ) : ℕ :=
  if n = 221360 then 136 else if n = 281690 then 137 else
  if n = 401905 then 138 else if n = 204747 then 139 else
  if n = 264834 then 140 else if n = 1047167 then 142 else
  if n = 355205 then 150 else if n = 736113 then 158 else 135

def complete (x : ℕ) : Bool := (List.range 10).all fun d => (Nat.digits 10 x).contains d

/-- Only use the list-based test for the few inputs that do not pass the
    short scan (including 43, for which 43^43 has only 71 digits). -/
def check (n : ℕ) : Bool :=
  let b := strip n 6
  Nat.beq b 1 || scan (residue (10^135) b n) 0 9 || complete (residue (10^width n) b n)

/-- A balanced conjunction over [a, a + 2^k). -/
def block (a : ℕ) : ℕ → Bool
  | 0 => check a
  | k+1 => block a k && block (Nat.add a (Nat.pow 2 k)) k

lemma covers_mono {x v w : ℕ} (h : Covers x v) (le : v ≤ w) : Covers x w := by
  intro d hd
  obtain ⟨i,hv,hi,e⟩ := h d hd
  exact ⟨i,hv.trans_le le,hi,e⟩

lemma checked {n : ℕ} (h : check n = true) :
    strip n 6 = 1 ∨ Covers ((strip n 6)^n) (width n) := by
  unfold check at h
  dsimp only at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact Or.inl (Nat.eq_of_beq_eq_true h)
  · right
    rw [residue_ok] at h
    have le : 135 ≤ width n := by unfold width; split_ifs <;> decide
    apply covers_mono _ le
    apply of_mod
    intro d hd
    exact ((scanned h).2 d hd).resolve_left (by simp)
  · right
    apply of_mod
    rw [residue_ok, complete, List.all_eq_true] at h
    intro d hd
    exact hit_iff.mpr (List.contains_iff_mem.mp (h d (List.mem_range.mpr hd)))

lemma block_iff (a k : ℕ) : block a k = true ↔
    ∀ n, a ≤ n → n < a + 2^k → check n = true := by
  induction k generalizing a with
  | zero =>
    rw [block, pow_zero]
    exact ⟨fun h n ha hb => (show n = a by omega).symm ▸ h, fun h => h a le_rfl (by omega)⟩
  | succ k ih =>
    rw [block, Bool.and_eq_true, ih, ih, pow_succ]
    change (_ ∧ ∀ n, a + 2^k ≤ n → n < a + 2^k + 2^k → check n = true) ↔ _
    constructor
    · rintro ⟨h₁,h₂⟩ n ha hb
      rcases lt_or_ge n (a+2^k) with hn | hn
      · exact h₁ n ha hn
      · exact h₂ n hn (by omega)
    · intro h
      exact ⟨fun n ha hb => h n ha (by omega), fun n ha hb => h n (by omega) (by omega)⟩

/- Use separate declarations for the blocks, releasing the kernel's
   evaluation cache at each boundary. -/
def Prefix (a : ℕ) := ∀ n, 40 < n → n < a → check n = true

lemma more {a : ℕ} (prev : Prefix a) (h : block a 14 = true) : Prefix (a + 16384) := by
  intro n hn ha
  rcases lt_or_ge n a with lt|le
  · exact prev n hn lt
  · exact (block_iff a 14).mp h n le ha

lemma start : Prefix 41 := by intro n hn ha; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
section

lemma below16425 : Prefix 16425 := more start (by decide +kernel)

lemma below32809 : Prefix 32809 := more below16425 (by decide +kernel)

lemma below49193 : Prefix 49193 := more below32809 (by decide +kernel)

lemma below65577 : Prefix 65577 := more below49193 (by decide +kernel)

lemma below81961 : Prefix 81961 := more below65577 (by decide +kernel)

lemma below98345 : Prefix 98345 := more below81961 (by decide +kernel)

lemma below114729 : Prefix 114729 := more below98345 (by decide +kernel)

lemma below131113 : Prefix 131113 := more below114729 (by decide +kernel)

lemma below147497 : Prefix 147497 := more below131113 (by decide +kernel)

lemma below163881 : Prefix 163881 := more below147497 (by decide +kernel)

lemma below180265 : Prefix 180265 := more below163881 (by decide +kernel)

lemma below196649 : Prefix 196649 := more below180265 (by decide +kernel)

lemma below213033 : Prefix 213033 := more below196649 (by decide +kernel)

lemma below229417 : Prefix 229417 := more below213033 (by decide +kernel)

lemma below245801 : Prefix 245801 := more below229417 (by decide +kernel)

lemma below262185 : Prefix 262185 := more below245801 (by decide +kernel)

lemma below278569 : Prefix 278569 := more below262185 (by decide +kernel)

lemma below294953 : Prefix 294953 := more below278569 (by decide +kernel)

lemma below311337 : Prefix 311337 := more below294953 (by decide +kernel)

lemma below327721 : Prefix 327721 := more below311337 (by decide +kernel)

lemma below344105 : Prefix 344105 := more below327721 (by decide +kernel)

lemma below360489 : Prefix 360489 := more below344105 (by decide +kernel)

lemma below376873 : Prefix 376873 := more below360489 (by decide +kernel)

lemma below393257 : Prefix 393257 := more below376873 (by decide +kernel)

lemma below409641 : Prefix 409641 := more below393257 (by decide +kernel)

lemma below426025 : Prefix 426025 := more below409641 (by decide +kernel)

lemma below442409 : Prefix 442409 := more below426025 (by decide +kernel)

lemma below458793 : Prefix 458793 := more below442409 (by decide +kernel)

lemma below475177 : Prefix 475177 := more below458793 (by decide +kernel)

lemma below491561 : Prefix 491561 := more below475177 (by decide +kernel)

lemma below507945 : Prefix 507945 := more below491561 (by decide +kernel)

lemma below524329 : Prefix 524329 := more below507945 (by decide +kernel)

lemma below540713 : Prefix 540713 := more below524329 (by decide +kernel)

lemma below557097 : Prefix 557097 := more below540713 (by decide +kernel)

lemma below573481 : Prefix 573481 := more below557097 (by decide +kernel)

lemma below589865 : Prefix 589865 := more below573481 (by decide +kernel)

lemma below606249 : Prefix 606249 := more below589865 (by decide +kernel)

lemma below622633 : Prefix 622633 := more below606249 (by decide +kernel)

lemma below639017 : Prefix 639017 := more below622633 (by decide +kernel)

lemma below655401 : Prefix 655401 := more below639017 (by decide +kernel)

lemma below671785 : Prefix 671785 := more below655401 (by decide +kernel)

lemma below688169 : Prefix 688169 := more below671785 (by decide +kernel)

lemma below704553 : Prefix 704553 := more below688169 (by decide +kernel)

lemma below720937 : Prefix 720937 := more below704553 (by decide +kernel)

lemma below737321 : Prefix 737321 := more below720937 (by decide +kernel)

lemma below753705 : Prefix 753705 := more below737321 (by decide +kernel)

lemma below770089 : Prefix 770089 := more below753705 (by decide +kernel)

lemma below786473 : Prefix 786473 := more below770089 (by decide +kernel)

lemma below802857 : Prefix 802857 := more below786473 (by decide +kernel)

lemma below819241 : Prefix 819241 := more below802857 (by decide +kernel)

lemma below835625 : Prefix 835625 := more below819241 (by decide +kernel)

lemma below852009 : Prefix 852009 := more below835625 (by decide +kernel)

lemma below868393 : Prefix 868393 := more below852009 (by decide +kernel)

lemma below884777 : Prefix 884777 := more below868393 (by decide +kernel)

lemma below901161 : Prefix 901161 := more below884777 (by decide +kernel)

lemma below917545 : Prefix 917545 := more below901161 (by decide +kernel)

lemma below933929 : Prefix 933929 := more below917545 (by decide +kernel)

lemma below950313 : Prefix 950313 := more below933929 (by decide +kernel)

lemma below966697 : Prefix 966697 := more below950313 (by decide +kernel)

lemma below983081 : Prefix 983081 := more below966697 (by decide +kernel)

lemma below999465 : Prefix 999465 := more below983081 (by decide +kernel)

lemma below1015849 : Prefix 1015849 := more below999465 (by decide +kernel)

lemma below1032233 : Prefix 1032233 := more below1015849 (by decide +kernel)

lemma below1048617 : Prefix 1048617 := more below1032233 (by decide +kernel)

end

lemma census : Prefix 1048576 := fun n lo hi => below1048617 n lo (by omega)

/-- A nonzero missing digit cannot be explained by the absence of
    leading zeros in the decimal representation of the residue. -/
lemma absent {n w d : ℕ} (hd : d < 10) (hn : d ≠ 0)
    (missing : d ∉ Nat.digits 10 (residue (10^w) (strip n 6) n)) :
    ¬ Covers ((strip n 6)^n) w := by
  intro h
  obtain ⟨i,hi,_,e⟩ := h d hd
  rw [residue_ok] at missing
  apply missing
  have he := (read_mod ((strip n 6)^n) hi).trans e
  refine hit_iff.mp ⟨i,?_,he⟩
  by_contra! lt
  rw [digit, Nat.div_eq_of_lt lt, Nat.zero_mod] at he
  exact hn he.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma necessary {n : ℕ} (h : 135 < width n) :
    ¬ Covers ((strip n 6)^n) (width n - 1) := by
  unfold width at h ⊢
  split_ifs at h ⊢ <;> try omega
  · subst n; exact absent (d := 8) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 6) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 7) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 2) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 2) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 6) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 9) (by decide) (by decide) (by decide +kernel)
  · subst n; exact absent (d := 6) (by decide) (by decide) (by decide +kernel)

/-- All thresholds w ≥ 135 are characterized exactly. -/
theorem upper_tail {n w : ℕ} (lo : 40 < n) (hi : n < 1048576)
    (hp : ¬ ∃ j : ℕ, n = 10^j) (hw : 135 ≤ w) :
    Covers ((strip n 6)^n) w ↔ width n ≤ w := by
  constructor
  · intro h
    by_contra! lt
    exact necessary (hw.trans_lt lt) (covers_mono h (by omega))
  · intro le
    rcases checked (census n lo hi) with e|h
    · obtain ⟨j,hj⟩ := (stripped (k := 6) (n := n) (by omega) (by omega)).1
      exact (hp ⟨j,by simpa only [e, mul_one] using hj⟩).elim
    · exact covers_mono h le

/-- 158 suffices, and only 736113 needs that many places. -/
theorem sharp {n : ℕ} (lo : 40 < n) (hi : n < 1048576) (hp : ¬ ∃ j : ℕ, n = 10^j) :
    Covers ((strip n 6)^n) 158 ∧ (¬ Covers ((strip n 6)^n) 157 ↔ n = 736113) := by
  rw [upper_tail lo hi hp (by decide), upper_tail lo hi hp (by decide)]
  unfold width
  split_ifs <;> omega

theorem finite_range {n : ℕ} (lo : 40 < n) (hi : n < 1048576) (bad : IsTerm n) :
    ∃ j : ℕ, n = 10^j := by
  by_contra hp
  obtain ⟨d,hd,miss⟩ := bad
  obtain ⟨i,_,hi',e⟩ := (sharp lo hi hp).1 d hd
  obtain ⟨z,hz,_⟩ := significant (n := n) (by omega) hi
  have pos : 0 < (strip n 6)^n := lt_of_lt_of_le (by positivity) hi'
  rw [hz, Nat.digits_base_pow_mul (by decide) pos] at miss
  exact miss (List.mem_append_right _ (hit_iff.mp ⟨i,hi',e⟩))

end DecimalWindow

theorem OMA.solution : OMA.R_oeis_a272322_R1.H1 := by
  intro n lo hi bad
  exact DecimalWindow.finite_range lo (by omega) bad
