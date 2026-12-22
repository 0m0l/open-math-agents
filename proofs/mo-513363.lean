import OMAStatements.S_mo_513363
/- References:
Philip Weiss, When is Conway's nim-multiplication table singular, 2026, https://mathoverflow.net/questions/513363
John H. Conway, On Numbers and Games, 2nd ed., 2001, https://openlibrary.org/isbn/9781568811277
OMA contributors, oeis-a335159, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a335159.lean
-/

open OMA.S_mo_513363

namespace OMA.NimTable

-- The encoding sends bitwise XOR to field addition.
structure Encoding (F : Type) [Add F] (w : Nat) where
  read : Nat → F
  write : F → Nat
  write_lt (x : F) : write x < 2 ^ w
  read_write (x : F) : read (write x) = x
  write_read {n : Nat} : n < 2 ^ w → write (read n) = n
  read_xor (x y : Nat) : read (x ^^^ y) = read x + read y

def model1 : Encoding (ZMod 2) 1 where
  read n := n
  write := ZMod.val
  write_lt := ZMod.val_lt
  read_write := ZMod.natCast_zmod_val
  write_read h := (ZMod.val_natCast 2 _).trans (Nat.mod_eq_of_lt h)
  read_xor a b := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.xor_mod_two_eq, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast]
    omega

def extend {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F) :
    Encoding (QuadraticAlgebra F c 1) (w + w) where
  read n := ⟨E.read (n % 2 ^ w), E.read (n / 2 ^ w)⟩
  write x := 2 ^ w * E.write x.im + E.write x.re
  write_lt x := by
    rw [pow_add]
    have h₂ := E.write_lt x.im
    have h₁ := E.write_lt x.re
    calc
      2 ^ w * E.write x.im + E.write x.re < 2 ^ w * E.write x.im + 2 ^ w := by omega
      _ = 2 ^ w * (E.write x.im + 1) := by rw [Nat.mul_succ]
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ (by omega)
  read_write x := by
    have h₁ := E.write_lt x.re
    have hp : 0 < 2 ^ w := by positivity
    apply QuadraticAlgebra.ext
    · change E.read ((2 ^ w * E.write x.im + E.write x.re) % 2 ^ w) = x.re
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁, E.read_write]
    · change E.read ((2 ^ w * E.write x.im + E.write x.re) / 2 ^ w) = x.im
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h₁, zero_add, E.read_write]
  write_read {n} hn := by
    have hp : 0 < 2 ^ w := by positivity
    have hn' : n / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_add] using hn)
    change 2 ^ w * E.write (E.read (n / 2 ^ w)) + E.write (E.read (n % 2 ^ w)) = n
    rw [E.write_read hn', E.write_read (Nat.mod_lt _ hp), Nat.div_add_mod]
  read_xor x y := by
    apply QuadraticAlgebra.ext
    · change E.read ((x ^^^ y) % 2 ^ w) = E.read (x % 2 ^ w) + E.read (y % 2 ^ w)
      rw [Nat.xor_mod_two_pow, E.read_xor]
    · change E.read ((x ^^^ y) / 2 ^ w) = E.read (x / 2 ^ w) + E.read (y / 2 ^ w)
      rw [Nat.xor_div_two_pow, E.read_xor]

abbrev Q2 := QuadraticAlgebra (ZMod 2) (model1.read 1) 1

def model2 : Encoding Q2 2 := extend model1 (model1.read 1)

abbrev Q4 := QuadraticAlgebra Q2 (model2.read 2) 1

def model4 : Encoding Q4 4 := extend model2 (model2.read 2)

abbrev Q8 := QuadraticAlgebra Q4 (model4.read 8) 1

def model8 : Encoding Q8 8 := extend model4 (model4.read 8)

abbrev Q16 := QuadraticAlgebra Q8 (model8.read 128) 1

def model16 : Encoding Q16 16 := extend model8 (model8.read 128)

def mulN {F : Type} [Mul F] [Add F] {w : Nat} (E : Encoding F w) (a b : Nat) : Nat :=
  E.write (E.read a * E.read b)

def mul16 : Nat → Nat → Nat := mulN model16


lemma read_zero {F : Type} [Ring F] {w : Nat} (E : Encoding F w) : E.read 0 = 0 := by
  have h := E.read_xor 0 0
  change E.read 0 = E.read 0 + E.read 0 at h
  exact add_left_cancel (show E.read 0 + E.read 0 = E.read 0 + 0 by rw [add_zero, ← h])

lemma write_zero {F : Type} [Ring F] {w : Nat} (E : Encoding F w) : E.write 0 = 0 := by
  rw [← read_zero E, E.write_read (by positivity)]

lemma write_add {F : Type} [Ring F] {w : Nat} (E : Encoding F w) (a b : F) :
    E.write (a + b) = E.write a ^^^ E.write b := by
  rw [← E.write_read (Nat.xor_lt_two_pow (E.write_lt a) (E.write_lt b)),
    E.read_xor, E.read_write, E.read_write]

lemma mulN_comm {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (a b : Nat) :
    mulN E a b = mulN E b a := by simp [mulN, mul_comm]

lemma mulN_xor {F : Type} [Ring F] {w : Nat} (E : Encoding F w) (a b c : Nat) :
    mulN E (a ^^^ b) c = mulN E a c ^^^ mulN E b c := by
  simp only [mulN, E.read_xor, add_mul, write_add]

lemma mulN_xor_right {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (x y z : Nat) :
    mulN E x (y ^^^ z) = mulN E x y ^^^ mulN E x z := by
  simp only [mulN, E.read_xor, mul_add, write_add]

lemma mulN_options {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (a b x y : Nat) :
    mulN E (x ^^^ a) (y ^^^ b) =
      (mulN E x b ^^^ mulN E a y ^^^ mulN E x y) ^^^ mulN E a b := by
  rw [mulN_xor E x a, mulN_xor_right E x, mulN_xor_right E a]
  simp only [Nat.xor_assoc, Nat.xor_comm]

lemma mulN_zero_left {F : Type} [Ring F] {w : Nat} (E : Encoding F w) (a : Nat) :
    mulN E 0 a = 0 := by simp [mulN, read_zero, write_zero]

def leads (k n : Nat) : Prop := 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)

lemma leads_ne_zero {k n : Nat} (h : leads k n) : n ≠ 0 :=
  Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h.1)

lemma leads_log2 {n : Nat} (hn : n ≠ 0) : leads n.log2 n := by
  constructor
  · by_contra! h
    exact (Nat.lt_irrefl _) ((Nat.log2_lt hn).2 h)
  · exact (Nat.log2_lt hn).1 (Nat.lt_succ_self _)

lemma leads_testBit {k n : Nat} (h : leads k n) : n.testBit k = true := by
  have hn := leads_ne_zero h
  have hl : n.log2 = k := by
    have h₁ : ¬ n.log2 < k := by
      rw [Nat.log2_lt hn]
      exact not_lt_of_ge h.1
    have h₂ := (Nat.log2_lt hn).2 h.2
    omega
  simpa only [hl] using Nat.testBit_log2 hn

lemma leads_two_pow (i : Nat) : leads i (2 ^ i) := by
  refine ⟨le_rfl, ?_⟩
  rw [pow_succ]
  have hp : 0 < (2 : Nat) ^ i := by positivity
  omega

lemma bit_eq_above {x y k : Nat} (h : leads k (x ^^^ y)) {j : Nat} (hj : k < j) :
    x.testBit j = y.testBit j := by
  have he := Nat.testBit_lt_two_pow (h.2.trans_le (Nat.pow_le_pow_right (by decide) hj) :
    (x ^^^ y) < 2 ^ j)
  rw [Nat.testBit_xor] at he
  simpa using he

lemma lt_of_leads_xor {x y k : Nat} (h : leads k (x ^^^ y)) (hy : y.testBit k = true) : x < y := by
  have hx := leads_testBit h
  rw [Nat.testBit_xor, hy] at hx
  have hx' : x.testBit k = false := by simpa using hx
  exact Nat.lt_of_testBit k hx' hy (fun _ => bit_eq_above h)

lemma bit_of_lt_of_leads_xor {x y k : Nat} (h : leads k (x ^^^ y)) (hlt : x < y) :
    y.testBit k = true := by
  cases hy : y.testBit k with
  | true => rfl
  | false =>
    have hx := leads_testBit h
    rw [Nat.testBit_xor, hy, Bool.xor_false] at hx
    rw [Nat.xor_comm] at h
    exact ((not_lt_of_ge hlt.le) (lt_of_leads_xor h hx)).elim

lemma xor_cancel_suffix (a u : Nat) : (a ^^^ u) ^^^ a = u := by
  rw [Nat.xor_comm a, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma xor_lt_of_leads {a u i : Nat} (hu : leads i u) (hb : a.testBit i = true) :
    a ^^^ u < a := by
  apply lt_of_leads_xor ?_ hb
  rwa [xor_cancel_suffix]

lemma product_has_basis_left {F : Type} [CommRing F] {w : Nat} (E : Encoding F w)
    (b k : Nat) : ∀ a, (mulN E a b).testBit k = true →
      ∃ i, a.testBit i = true ∧ (mulN E (2 ^ i) b).testBit k = true := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro h
    by_cases hz : a = 0
    · subst a
      simp [mulN_zero_left] at h
    let i := a.log2
    let x := a ^^^ 2 ^ i
    have ha : a.testBit i = true := Nat.testBit_log2 hz
    have hx : x < a := xor_lt_of_leads (leads_two_pow i) ha
    by_cases hp : (mulN E (2 ^ i) b).testBit k = true
    · exact ⟨i, ha, hp⟩
    have hp' : (mulN E (2 ^ i) b).testBit k = false := Bool.eq_false_of_not_eq_true hp
    have hxbit : (mulN E x b).testBit k = true := by
      simpa only [x, mulN_xor, Nat.testBit_xor, hp', Bool.xor_false] using h
    obtain ⟨j, hj, hmul⟩ := ih x hx hxbit
    have hji : j ≠ i := by
      intro he
      subst j
      simp [x, Nat.testBit_xor, ha] at hj
    refine ⟨j, ?_, hmul⟩
    simpa [x, Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm hji] using hj

-- To hit a mex option, it suffices to cover the leading bits of products of binary basis vectors.
def Covers (product : Nat → Nat → Nat) (n : Nat) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k, (product (2 ^ i) (2 ^ j)).testBit k = true →
    ∀ d, leads k d → ∃ u v, leads i u ∧ leads j v ∧ product u v = d

lemma eq_nimMul_of_covers {F : Type} [Field F] {w n : Nat} (E : Encoding F w)
    (hn : n ≤ w) (covered : Covers (mulN E) n) :
    ∀ a b, a < 2 ^ n → b < 2 ^ n → nimMul a b = mulN E a b := by
  have avoids {a b x y : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hx : x < a) (hy : y < b) :
      mulN E a b ≠ mulN E x b ^^^ mulN E a y ^^^ mulN E x y := by
    intro h
    have aux : mulN E (x ^^^ a) (y ^^^ b) = 0 := by
      rw [mulN_options, ← h, Nat.xor_self]
    have hr := congrArg E.read aux
    rw [mulN, E.read_write, read_zero] at hr
    rcases mul_eq_zero.mp hr with hr | hr
    · have hu : x ^^^ a < 2 ^ w := Nat.xor_lt_two_pow
        (hx.trans (ha.trans_le (Nat.pow_le_pow_right (by decide) hn)))
        (ha.trans_le (Nat.pow_le_pow_right (by decide) hn))
      have he := E.write_read hu
      rw [hr, write_zero] at he
      exact (Nat.ne_of_lt hx) (Nat.xor_eq_zero_iff.mp he.symm)
    · have hu : y ^^^ b < 2 ^ w := Nat.xor_lt_two_pow
        (hy.trans (hb.trans_le (Nat.pow_le_pow_right (by decide) hn)))
        (hb.trans_le (Nat.pow_le_pow_right (by decide) hn))
      have he := E.write_read hu
      rw [hr, write_zero] at he
      exact (Nat.ne_of_lt hy) (Nat.xor_eq_zero_iff.mp he.symm)
  have hits {a b m : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hm : m < mulN E a b) :
      ∃ x < a, ∃ y < b, m = mulN E x b ^^^ mulN E a y ^^^ mulN E x y := by
    let d := m ^^^ mulN E a b
    let k := d.log2
    have hnz : d ≠ 0 := by simpa [d, Nat.xor_eq_zero_iff] using hm.ne
    have hd : leads k d := leads_log2 hnz
    have hp := bit_of_lt_of_leads_xor hd hm
    obtain ⟨i, hi, hi'⟩ := product_has_basis_left E b k a hp
    rw [mulN_comm] at hi'
    obtain ⟨j, hj, hj'⟩ := product_has_basis_left E (2 ^ i) k b hi'
    rw [mulN_comm] at hj'
    have hin : i < n := by
      by_contra! h
      have := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [hi] at this
    have hjn : j < n := by
      by_contra! h
      have := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [hj] at this
    obtain ⟨u, v, hu, hv, huvm⟩ := covered i hin j hjn k hj' d hd
    let x := a ^^^ u
    let y := b ^^^ v
    have hx : x < a := xor_lt_of_leads hu hi
    have hy : y < b := xor_lt_of_leads hv hj
    refine ⟨x, hx, y, hy, ?_⟩
    have e : d = mulN E (x ^^^ a) (y ^^^ b) := by
      simpa only [x, y, xor_cancel_suffix] using huvm.symm
    calc
      m = d ^^^ mulN E a b := by simp [d]
      _ = _ := by rw [e, mulN_options, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  intro a b
  generalize he : a + b = s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    intro ha hb
    rw [nimMul]
    let S : Set Nat :=
      {m | ∀ x < a, ∀ y < b, (nimMul x b ^^^ nimMul a y ^^^ nimMul x y) ≠ m}
    have substitute {x y : Nat} (hx : x < a) (hy : y < b) :
        nimMul x b ^^^ nimMul a y ^^^ nimMul x y =
          mulN E x b ^^^ mulN E a y ^^^ mulN E x y := by
      rw [ih (x + b) (by omega) x b rfl (hx.trans ha) hb,
        ih (a + y) (by omega) a y rfl ha (hy.trans hb),
        ih (x + y) (by omega) x y rfl (hx.trans ha) (hy.trans hb)]
    have hmem : mulN E a b ∈ S := by
      intro x hx y hy
      rw [substitute hx hy]
      exact (avoids ha hb hx hy).symm
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := hits ha hb h
    exact (Nat.sInf_mem (show S.Nonempty from ⟨_, hmem⟩) x hx y hy)
      ((substitute hx hy).trans hxy.symm)


lemma quadratic_no_root {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : Nat)
    (hc : c < 2 ^ w) (cert : ∀ x : Fin (2 ^ w), mulN E x x ≠ c ^^^ x) :
    ∀ x : F, x ^ 2 ≠ E.read c + 1 * x := by
  intro x h
  apply cert ⟨E.write x, E.write_lt x⟩
  change mulN E (E.write x) (E.write x) = c ^^^ E.write x
  rw [mulN, E.read_write, ← pow_two, h, one_mul, write_add, E.write_read hc]

instance fact2 : Fact (∀ x : ZMod 2, x ^ 2 ≠ model1.read 1 + 1 * x) :=
  ⟨quadratic_no_root model1 1 (by decide) (by decide)⟩

instance fact4 : Fact (∀ x : Q2, x ^ 2 ≠ model2.read 2 + 1 * x) :=
  ⟨quadratic_no_root model2 2 (by decide) (by decide)⟩

instance fact8 : Fact (∀ x : Q4, x ^ 2 ≠ model4.read 8 + 1 * x) :=
  ⟨quadratic_no_root model4 8 (by decide) (by decide)⟩

set_option maxRecDepth 4096 in
lemma cert8 : ∀ x : Fin (2 ^ 8), mulN model8 x x ≠ 128 ^^^ x := by
  decide

instance fact16 : Fact (∀ x : Q8, x ^ 2 ≠ model8.read 128 + 1 * x) :=
  ⟨quadratic_no_root model8 128 (by decide) cert8⟩

lemma add_self_zero {F : Type} [Ring F] {w : Nat} (E : Encoding F w) (x : F) :
    x + x = 0 := by
  conv_lhs => rw [← E.read_write x]
  rw [← E.read_xor, Nat.xor_self, read_zero]

def codeEquiv {F : Type} [Add F] {w : Nat} (E : Encoding F w) : F ≃ Fin (2 ^ w) where
  toFun x := ⟨E.write x, E.write_lt x⟩
  invFun n := E.read n
  left_inv := E.read_write
  right_inv n := Fin.ext (E.write_read n.isLt)

lemma square_surj {F : Type} [Field F] {w : Nat} (E : Encoding F w) :
    Function.Surjective (fun x : F => x * x) := by
  let : Finite F := Finite.of_injective (codeEquiv E) (codeEquiv E).injective
  apply Finite.surjective_of_injective
  intro x y h
  have hxy : (x + y) * (x + y) = 0 := by
    change x * x = y * y at h
    rw [mul_add, add_mul, add_mul, h, mul_comm y x]
    have e : y * y + x * y + (x * y + y * y) = (y * y + y * y) + (x * y + x * y) := by
      abel
    rw [e, add_self_zero E, add_self_zero E, zero_add]
  have hz : x + y = 0 := (mul_eq_zero.mp hxy).elim id id
  calc
    x = (x + y) + y := by rw [add_assoc, add_self_zero E, add_zero]
    _ = y := by rw [hz, zero_add]


def pack (w high low : Nat) : Nat := 2 ^ w * high + low

lemma pack_div {w h l : Nat} (hl : l < 2 ^ w) : pack w h l / 2 ^ w = h := by
  unfold pack
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]

lemma pack_mod {w h l : Nat} (hl : l < 2 ^ w) : pack w h l % 2 ^ w = l := by
  unfold pack
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

lemma pack_leads {w k h l : Nat} (hh : leads k h) (hl : l < 2 ^ w) :
    leads (w + k) (pack w h l) := by
  refine ⟨?_, ?_⟩
  · rw [pow_add]
    exact (Nat.mul_le_mul_left _ hh.1).trans (Nat.le_add_right _ _)
  · rw [Nat.add_assoc, pow_add]
    exact (Nat.div_lt_iff_lt_mul (show 0 < (2 : Nat) ^ w by positivity)).1
      (by rw [pack_div hl]; exact hh.2) |>.trans_le (by rw [Nat.mul_comm])

lemma pack_bit_hi {w h l k : Nat} (hl : l < 2 ^ w) :
    (pack w h l).testBit (w + k) = h.testBit k := by
  rw [← Nat.add_comm, ← Nat.testBit_div_two_pow, pack_div hl]

lemma pack_bit_lo {w h l k : Nat} (hk : k < w) (hl : l < 2 ^ w) :
    (pack w h l).testBit k = l.testBit k := by
  have h := Nat.testBit_mod_two_pow (pack w h l) w k
  simpa only [pack_mod hl, decide_eq_true_eq.mpr hk, Bool.true_and] using h.symm

lemma div_leads {w k d : Nat} (h : leads (w + k) d) : leads k (d / 2 ^ w) := by
  constructor
  · exact (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa [pow_add, Nat.mul_comm] using h.1)
  · exact (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [Nat.add_assoc, pow_add, Nat.mul_comm, Nat.mul_left_comm] using h.2)

lemma nonzero_read {F : Type} [Ring F] {w : Nat} (E : Encoding F w) {x : Nat}
    (hx : x < 2 ^ w) (hnz : x ≠ 0) : E.read x ≠ 0 := by
  intro h
  exact hnz (by rw [← E.write_read hx, h, write_zero])

lemma read_pack {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    (h l : Nat) (hl : l < 2 ^ w) :
    (extend E c).read (pack w h l) = ⟨E.read l, E.read h⟩ := by
  change (⟨E.read (pack w h l % 2 ^ w), E.read (pack w h l / 2 ^ w)⟩ :
    QuadraticAlgebra F c 1) = _
  rw [pack_div hl, pack_mod hl]

lemma read_small {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    {l : Nat} (hl : l < 2 ^ w) : (extend E c).read l = ⟨E.read l, 0⟩ := by
  have e : pack w 0 l = l := by simp [pack]
  conv_lhs => rw [← e, read_pack E c 0 l hl, read_zero]

lemma read_high_power {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    (i : Nat) : (extend E c).read (2 ^ (w + i)) = ⟨0, E.read (2 ^ i)⟩ := by
  have e : pack w (2 ^ i) 0 = 2 ^ (w + i) := by simp [pack, pow_add]
  rw [← e, read_pack E c _ _ (by positivity), read_zero]

lemma mul_low_low {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    mulN (extend E c) a b = mulN E a b := by
  rw [mulN, read_small E c ha, read_small E c hb]
  simp [extend, write_zero, mulN]

lemma mul_low_high {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    {a : Nat} (ha : a < 2 ^ w) (j : Nat) :
    mulN (extend E c) a (2 ^ (w + j)) = pack w (mulN E a (2 ^ j)) 0 := by
  rw [mulN, read_small E c ha, read_high_power]
  simp [extend, write_zero, mulN, pack]

lemma mul_high_high {F : Type} [CommRing F] {w : Nat} (E : Encoding F w) (c : F)
    (i j : Nat) :
    mulN (extend E c) (2 ^ (w + i)) (2 ^ (w + j)) =
      pack w (mulN E (2 ^ i) (2 ^ j)) (E.write (c * (E.read (2 ^ i) * E.read (2 ^ j)))) := by
  rw [mulN, read_high_power, read_high_power]
  simp [extend, mul_assoc, mulN, pack]

lemma bit_index_lt {x k w : Nat} (hx : x < 2 ^ w) (h : x.testBit k = true) : k < w := by
  by_contra! he
  have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) he))
  simp [h] at this

def LowCovered (product : Nat → Nat → Nat) (w n : Nat) : Prop :=
  ∀ i < n - w, ∀ j < n - w, i ≤ j → ∀ d < 2 ^ w, d ≠ 0 →
    (product (2 ^ (w + i)) (2 ^ (w + j))).testBit d.log2 = true →
    ∃ u v, leads (w + i) u ∧ leads (w + j) v ∧ product u v = d

lemma covers_one : Covers (mulN model1) 1 := by
  intro i hi j hj k hk d hd
  have e₁ : i = 0 := by omega
  have e₂ : j = 0 := by omega
  subst i j
  have he : mulN model1 (2 ^ 0) (2 ^ 0) = 1 := by decide
  have hkl : k < 1 := bit_index_lt (by rw [he]; decide) hk
  have e₃ : k = 0 := by omega
  subst k
  obtain ⟨a, b⟩ := hd
  norm_num at a b
  have e₄ : d = 1 := by omega
  exact ⟨1, 1, leads_two_pow 0, leads_two_pow 0, he.trans e₄.symm⟩

lemma covers_extend {F : Type} [Field F] {w n : Nat} (E : Encoding F w) (c : F)
    (hn : n ≤ w + w) (hc : Covers (mulN E) w)
    (hlow : LowCovered (mulN (extend E c)) w n) :
    Covers (mulN (extend E c)) n := by
  let L := extend E c
  have bound : ∀ {k a : Nat}, k < w → leads k a → a < 2 ^ w :=
    fun hk ha => ha.2.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have ordered : ∀ i < n, ∀ j < n, i ≤ j → ∀ k,
      (mulN L (2 ^ i) (2 ^ j)).testBit k = true → ∀ d, leads k d →
      ∃ u v, leads i u ∧ leads j v ∧ mulN L u v = d := by
    intro i hi j hj hij k hk d hd
    by_cases hjw : j < w
    · have hiw : i < w := lt_of_le_of_lt hij hjw
      have e := mul_low_low E c (Nat.pow_lt_pow_right (by decide) hiw)
        (Nat.pow_lt_pow_right (by decide) hjw)
      change (mulN (extend E c) _ _).testBit k = true at hk
      rw [e] at hk
      obtain ⟨u, v, hu, hv, he⟩ := hc i hiw j hjw k hk d hd
      exact ⟨u, v, hu, hv, (mul_low_low E c (bound hiw hu) (bound hjw hv)).trans he⟩
    have hj' : w + (j - w) = j := by omega
    have hjw' : j - w < w := by omega
    by_cases hiw : i < w
    · rw [← hj'] at hk
      change (mulN (extend E c) _ _).testBit k = true at hk
      rw [mul_low_high E c (Nat.pow_lt_pow_right (by decide) hiw)] at hk
      have hkw : w ≤ k := by
        by_contra! h
        rw [pack_bit_lo h (by positivity)] at hk
        simp at hk
      have hk' : w + (k - w) = k := by omega
      rw [← hk', pack_bit_hi (by positivity : 0 < (2 : Nat) ^ w)] at hk
      have hd' : leads (w + (k - w)) d := by rwa [hk']
      obtain ⟨u, v, hu, hv, he⟩ := hc i hiw (j - w) hjw' (k - w) hk _ (div_leads hd')
      have hub := bound hiw hu
      have hnu := nonzero_read E hub (leads_ne_zero hu)
      let b := E.read (d % 2 ^ w) / E.read u
      refine ⟨u, pack w v (E.write b), hu, hj' ▸ pack_leads hv (E.write_lt b), ?_⟩
      have hp : E.read u * E.read v = E.read (d / 2 ^ w) := by
        simpa only [mulN, E.read_write] using congrArg E.read he
      have hpmod : d % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
      change mulN (extend E c) _ _ = _
      rw [mulN, read_small E c hub, read_pack E c _ _ (E.write_lt b), E.read_write]
      change pack w _ _ = d
      rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
      change pack w
        (E.write (E.read u * E.read v + 0 * b + 1 * 0 * E.read v))
        (E.write (E.read u * b + c * 0 * E.read v)) = d
      simp only [zero_mul, mul_zero, add_zero, hp, b, mul_div_cancel₀ _ hnu,
        E.write_read hpmod]
      rw [E.write_read (show d / 2 ^ w < 2 ^ w from by
        rw [← he]; exact E.write_lt _)]
      exact Nat.div_add_mod d (2 ^ w)
    have hi' : w + (i - w) = i := by omega
    have hiw' : i - w < w := by omega
    by_cases hkw : k < w
    · have hdl := bound hkw hd
      have hlog : d.log2 = k := by
        have hnz := leads_ne_zero hd
        have h₁ := (Nat.log2_lt hnz).2 hd.2
        have h₂ : ¬ d.log2 < k := fun h => (not_lt_of_ge hd.1) ((Nat.log2_lt hnz).1 h)
        omega
      rw [← hi', ← hj', ← hlog] at hk
      obtain ⟨u, v, hu, hv, he⟩ := hlow (i - w) (by omega) (j - w) (by omega)
        (by omega) d hdl (leads_ne_zero hd) hk
      exact ⟨u, v, hi' ▸ hu, hj' ▸ hv, he⟩
    have hk' : w + (k - w) = k := by omega
    rw [← hi', ← hj', ← hk'] at hk
    change (mulN (extend E c) _ _).testBit _ = true at hk
    rw [mul_high_high, pack_bit_hi (E.write_lt _)] at hk
    have hd' : leads (w + (k - w)) d := by rwa [hk']
    obtain ⟨u, v, hu, hv, he⟩ := hc (i - w) hiw' (j - w) hjw' (k - w) hk _ (div_leads hd')
    have hub := bound hiw' hu
    have hvb := bound hjw' hv
    let A := E.read u
    let B := E.read v
    let D := E.read (d % 2 ^ w)
    have hAB : A * B ≠ 0 := mul_ne_zero (nonzero_read E hub (leads_ne_zero hu))
      (nonzero_read E hvb (leads_ne_zero hv))
    obtain ⟨z, hz⟩ := square_surj E (D / (A * B) + c)
    change z * z = D / (A * B) + c at hz
    let a := z * A
    let b := z * B
    refine ⟨pack w u (E.write a), pack w v (E.write b), hi' ▸ pack_leads hu (E.write_lt a),
      hj' ▸ pack_leads hv (E.write_lt b), ?_⟩
    have hip : a * B + A * b + 1 * (A * B) = A * B := by
      have e : a * B = A * b := by dsimp [a, b]; ring
      rw [e, add_self_zero E, zero_add, one_mul]
    have lop : a * b + c * (A * B) = D := by
      calc
        a * b + c * (A * B) = (z * z + c) * (A * B) := by dsimp [a, b]; ring
        _ = D := by
          rw [hz, add_assoc, add_self_zero E, add_zero, div_mul_cancel₀ _ hAB]
    change mulN (extend E c) _ _ = _
    rw [mulN, read_pack E c _ _ (E.write_lt a), read_pack E c _ _ (E.write_lt b),
      E.read_write, E.read_write]
    change pack w _ _ = d
    rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
    change pack w (E.write (a * B + A * b + 1 * A * B))
      (E.write (a * b + c * A * B)) = d
    rw [mul_assoc 1 A B, mul_assoc c A B, hip, lop]
    change pack w (mulN E u v) (E.write D) = d
    rw [he, E.write_read (Nat.mod_lt _ (by positivity))]
    exact Nat.div_add_mod d (2 ^ w)
  intro i hi j hj k hk d hd
  by_cases h : i ≤ j
  · exact ordered i hi j hj h k hk d hd
  rw [mulN_comm] at hk
  obtain ⟨v, u, hv, hu, he⟩ := ordered j hj i hi (by omega) k hk d hd
  exact ⟨u, v, hu, hv, (mulN_comm _ _ _).trans he⟩

-- For the remaining low-digit cases, these tables supply explicit mex witnesses.
def normRoot (w d : Nat) : Option Nat :=
  match w with
  | 1 => match d with
    | 1 => some 0
    | _ => none
  | 2 => match d with
    | 2 => some 0
    | 3 => some 2
    | _ => none
  | 4 => match d with
    | 8 => some 0
    | 9 => some 2
    | 10 => some 4
    | 11 => some 6
    | 12 => some 10
    | 13 => some 8
    | 14 => some 14
    | 15 => some 12
    | _ => none
  | 8 => match d with
    | 128 => some 0
    | 129 => some 2
    | 130 => some 4
    | 131 => some 6
    | 132 => some 10
    | 133 => some 8
    | 134 => some 14
    | 135 => some 12
    | 136 => some 16
    | 137 => some 18
    | 138 => some 20
    | 139 => some 22
    | 140 => some 26
    | 141 => some 24
    | 142 => some 30
    | 143 => some 28
    | 144 => some 42
    | 145 => some 40
    | 146 => some 46
    | 147 => some 44
    | 148 => some 32
    | 149 => some 34
    | 150 => some 36
    | 151 => some 38
    | 152 => some 58
    | 153 => some 56
    | 154 => some 62
    | 155 => some 60
    | 156 => some 48
    | 157 => some 50
    | 158 => some 52
    | 159 => some 54
    | 160 => some 76
    | 161 => some 78
    | 162 => some 72
    | 163 => some 74
    | 164 => some 70
    | 165 => some 68
    | 166 => some 66
    | 167 => some 64
    | 168 => some 92
    | 169 => some 94
    | 170 => some 88
    | 171 => some 90
    | 172 => some 86
    | 173 => some 84
    | 174 => some 82
    | 175 => some 80
    | 176 => some 102
    | 177 => some 100
    | 178 => some 98
    | 179 => some 96
    | 180 => some 108
    | 181 => some 110
    | 182 => some 104
    | 183 => some 106
    | 184 => some 118
    | 185 => some 116
    | 186 => some 114
    | 187 => some 112
    | 188 => some 124
    | 189 => some 126
    | 190 => some 120
    | 191 => some 122
    | 192 => some 180
    | 193 => some 182
    | 194 => some 176
    | 195 => some 178
    | 196 => some 190
    | 197 => some 188
    | 198 => some 186
    | 199 => some 184
    | 200 => some 164
    | 201 => some 166
    | 202 => some 160
    | 203 => some 162
    | 204 => some 174
    | 205 => some 172
    | 206 => some 170
    | 207 => some 168
    | 208 => some 158
    | 209 => some 156
    | 210 => some 154
    | 211 => some 152
    | 212 => some 148
    | 213 => some 150
    | 214 => some 144
    | 215 => some 146
    | 216 => some 142
    | 217 => some 140
    | 218 => some 138
    | 219 => some 136
    | 220 => some 132
    | 221 => some 134
    | 222 => some 128
    | 223 => some 130
    | 224 => some 248
    | 225 => some 250
    | 226 => some 252
    | 227 => some 254
    | 228 => some 242
    | 229 => some 240
    | 230 => some 246
    | 231 => some 244
    | 232 => some 232
    | 233 => some 234
    | 234 => some 236
    | 235 => some 238
    | 236 => some 226
    | 237 => some 224
    | 238 => some 230
    | 239 => some 228
    | 240 => some 210
    | 241 => some 208
    | 242 => some 214
    | 243 => some 212
    | 244 => some 216
    | 245 => some 218
    | 246 => some 220
    | 247 => some 222
    | 248 => some 194
    | 249 => some 192
    | 250 => some 198
    | 251 => some 196
    | 252 => some 200
    | 253 => some 202
    | 254 => some 204
    | 255 => some 206
    | _ => none
  | _ => none

def highProducts (w i j : Nat) : List (Nat × Nat × Nat) :=
  match w, i, j with
  | 1, 0, 0 => [(1, 1, 1)]
  | 2, 0, 0 => [(1, 1, 1)]
  | 2, 0, 1 => [(1, 2, 3), (1, 3, 2)]
  | 2, 1, 1 => [(2, 2, 2)]
  | 4, 0, 0 => [(1, 1, 1)]
  | 4, 0, 1 => [(1, 2, 3), (1, 3, 2)]
  | 4, 0, 2 => [(1, 4, 15), (1, 6, 9), (1, 5, 12), (1, 7, 11)]
  | 4, 0, 3 => [(1, 8, 10), (1, 10, 8), (1, 9, 6), (1, 11, 7)]
  | 4, 1, 1 => [(2, 2, 2)]
  | 4, 1, 2 => [(2, 4, 10), (2, 5, 8), (2, 6, 7), (2, 7, 6)]
  | 4, 1, 3 => [(2, 8, 5), (3, 13, 7)]
  | 4, 2, 2 => [(4, 4, 9), (5, 4, 3), (6, 4, 13)]
  | 4, 2, 3 => [(7, 11, 1), (6, 8, 11)]
  | 4, 3, 3 => [(14, 13, 1), (15, 15, 6), (15, 8, 3)]
  | 8, 0, 0 => [(1, 1, 1)]
  | 8, 0, 1 => [(1, 2, 3), (1, 3, 2)]
  | 8, 0, 2 => [(1, 4, 15), (1, 6, 9), (1, 5, 12), (1, 7, 11)]
  | 8, 0, 3 => [(1, 8, 10), (1, 10, 8), (1, 9, 6), (1, 11, 7)]
  | 8, 1, 1 => [(2, 2, 2)]
  | 8, 1, 2 => [(2, 4, 10), (2, 5, 8), (2, 6, 7), (2, 7, 6)]
  | 8, 1, 3 => [(2, 8, 5), (3, 13, 7)]
  | 8, 2, 2 => [(4, 4, 9), (5, 4, 3), (6, 4, 13)]
  | 8, 2, 3 => [(7, 11, 1), (6, 8, 11)]
  | 8, 3, 3 => [(14, 13, 1), (15, 15, 6), (15, 8, 3)]
  | _, _, _ => []

def lowWitness (lower : Nat → Nat → Nat) (w i j d : Nat) : Nat × Nat :=
  ((highProducts w i j).findSome? fun (u, v, inverse) =>
    (normRoot w (lower d inverse)).map fun x =>
      (pack w u (lower u x), pack w v (lower v (x ^^^ 1)))).getD (0, 0)

def checkLow (lower upper : Nat → Nat → Nat) (w i j d : Nat) : Bool :=
  if d ≠ 0 ∧ (upper (2 ^ (w + i)) (2 ^ (w + j))).testBit d.log2 = true then
    let (u, v) := lowWitness lower w i j d
    decide (2 ^ (w + i) ≤ u ∧ u < 2 ^ (w + i + 1) ∧
      2 ^ (w + j) ≤ v ∧ v < 2 ^ (w + j + 1) ∧ upper u v = d)
  else true

lemma checkLow_sound {lower upper : Nat → Nat → Nat} {w i j d : Nat}
    (h : checkLow lower upper w i j d = true) (hd : d ≠ 0)
    (hbit : (upper (2 ^ (w + i)) (2 ^ (w + j))).testBit d.log2 = true) :
    ∃ u v, leads (w + i) u ∧ leads (w + j) v ∧ upper u v = d := by
  unfold checkLow at h
  rw [if_pos ⟨hd, hbit⟩] at h
  cases e : lowWitness lower w i j d with
  | mk u v =>
    rw [e] at h
    obtain ⟨hu, hu', hv, hv', he⟩ := of_decide_eq_true h
    exact ⟨u, v, ⟨hu, hu'⟩, ⟨hv, hv'⟩, he⟩

lemma low1_0_0 : ∀ d : Fin 2, checkLow (mulN model1) (mulN model2) 1 0 0 d = true := by
  decide

lemma lowCovered1 : LowCovered (mulN model2) 1 2 := by
  intro i hi j hj hij d hd hd0 hbit
  apply checkLow_sound (lower := mulN model1) ?_ hd0 hbit
  let x : Fin 2 := ⟨d, hd⟩
  interval_cases i
  interval_cases j
  exact low1_0_0 x

lemma covers2 : Covers (mulN model2) 2 :=
  covers_extend model1 (model1.read 1) (by decide)
    covers_one lowCovered1

lemma low2_0_0 : ∀ d : Fin 4, checkLow (mulN model2) (mulN model4) 2 0 0 d = true := by
  decide

lemma low2_0_1 : ∀ d : Fin 4, checkLow (mulN model2) (mulN model4) 2 0 1 d = true := by
  decide

lemma low2_1_1 : ∀ d : Fin 4, checkLow (mulN model2) (mulN model4) 2 1 1 d = true := by
  decide

lemma lowCovered2 : LowCovered (mulN model4) 2 4 := by
  intro i hi j hj hij d hd hd0 hbit
  apply checkLow_sound (lower := mulN model2) ?_ hd0 hbit
  let x : Fin 4 := ⟨d, hd⟩
  interval_cases i <;> interval_cases j
  · exact low2_0_0 x
  · exact low2_0_1 x
  · exact low2_1_1 x

lemma covers4 : Covers (mulN model4) 4 :=
  covers_extend model2 (model2.read 2) (by decide)
    covers2 lowCovered2

lemma low4_0_0 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 0 0 d = true := by
  decide

lemma low4_0_1 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 0 1 d = true := by
  decide

lemma low4_0_2 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 0 2 d = true := by
  decide

lemma low4_0_3 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 0 3 d = true := by
  decide

lemma low4_1_1 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 1 1 d = true := by
  decide

lemma low4_1_2 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 1 2 d = true := by
  decide

lemma low4_1_3 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 1 3 d = true := by
  decide

lemma low4_2_2 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 2 2 d = true := by
  decide

lemma low4_2_3 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 2 3 d = true := by
  decide

lemma low4_3_3 : ∀ d : Fin 16, checkLow (mulN model4) (mulN model8) 4 3 3 d = true := by
  decide

lemma lowCovered4 : LowCovered (mulN model8) 4 8 := by
  intro i hi j hj hij d hd hd0 hbit
  apply checkLow_sound (lower := mulN model4) ?_ hd0 hbit
  let x : Fin 16 := ⟨d, hd⟩
  interval_cases i <;> interval_cases j
  · exact low4_0_0 x
  · exact low4_0_1 x
  · exact low4_0_2 x
  · exact low4_0_3 x
  · exact low4_1_1 x
  · exact low4_1_2 x
  · exact low4_1_3 x
  · exact low4_2_2 x
  · exact low4_2_3 x
  · exact low4_3_3 x

lemma covers8 : Covers (mulN model8) 8 :=
  covers_extend model4 (model4.read 8) (by decide)
    covers4 lowCovered4

set_option maxRecDepth 4096 in
lemma low8_0_0 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 0 0
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_0_1 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 0 1
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_0_2 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 0 2
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_0_3 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 0 3
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_1_1 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 1 1
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_1_2 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 1 2
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_1_3 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 1 3
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_2_2 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 2 2
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_2_3 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 2 3
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8_3_3 : ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 3 3
    (16 * a.val + b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma low8Checks (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≤ j) :
    ∀ a b : Fin 16, checkLow (mulN model8) (mulN model16) 8 i j
      (16 * a.val + b.val) = true := by
  interval_cases i <;> interval_cases j
  · exact low8_0_0
  · exact low8_0_1
  · exact low8_0_2
  · exact low8_0_3
  · exact low8_1_1
  · exact low8_1_2
  · exact low8_1_3
  · exact low8_2_2
  · exact low8_2_3
  · exact low8_3_3

set_option maxRecDepth 4096 in
lemma lowCovered8 : LowCovered (mulN model16) 8 12 := by
  intro i hi j hj hij d hd hd0 hbit
  let a : Fin 16 := ⟨d / 16, by omega⟩
  let b : Fin 16 := ⟨d % 16, by omega⟩
  have hb : 16 * a.val + b.val = d := Nat.div_add_mod d 16
  have hav := low8Checks i j (by omega) (by omega) hij a b
  rw [hb] at hav
  exact checkLow_sound hav hd0 hbit

lemma covers16 : Covers (mulN model16) 12 :=
  covers_extend model8 (model8.read 128) (by decide)
    covers8 lowCovered8

lemma nimMul_eq_mul16 : ∀ a b, a < 4096 → b < 4096 → nimMul a b = mul16 a b :=
  eq_nimMul_of_covers model16 (by decide) covers16


-- Binary characters let us check a sparse transform of the integer kernel vector.
def sign (b : Bool) : Int := if b then -1 else 1

lemma sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> decide

def character : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, a, b => sign (a.testBit n && b.testBit n) * character n a b

lemma character_comm (n a b : Nat) : character n a b = character n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [character, Bool.and_comm, ih]

lemma character_zero (n b : Nat) : character n 0 b = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [character, sign, ih]

lemma character_xor (n a b c : Nat) :
    character n (a ^^^ b) c = character n a c * character n b c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [character, Nat.testBit_xor, ih]
    have he : ((a.testBit n ^^ b.testBit n) && c.testBit n) =
        ((a.testBit n && c.testBit n) ^^ (b.testBit n && c.testBit n)) := by
      cases a.testBit n <;> cases b.testBit n <;> cases c.testBit n <;> rfl
    rw [he, sign_xor]
    ring

lemma character_xor_right (n a b c : Nat) :
    character n a (b ^^^ c) = character n a b * character n a c := by
  rw [character_comm n a, character_xor, character_comm n b, character_comm n c]

lemma character_pow (n a k : Nat) :
    character n a (2 ^ k) = if k < n then sign (a.testBit k) else 1 := by
  induction n with
  | zero => simp [character]
  | succ n ih =>
    by_cases e : k = n
    · subst k
      simp [character, ih]
    · simp [character, e, sign, ih,
        show k < n + 1 ↔ k < n by omega]

def bitCode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => pack n (if f n then 1 else 0) (bitCode n f)

lemma bitCode_lt (n : Nat) (f : Nat → Bool) : bitCode n f < 2 ^ n := by
  induction n with
  | zero => simp [bitCode]
  | succ n ih =>
    rw [bitCode, Nat.two_pow_succ]
    change 2 ^ n * (if f n then 1 else 0) + bitCode n f < 2 ^ n + 2 ^ n
    cases f n <;> simp <;> omega

lemma bitCode_bit {n : Nat} (f : Nat → Bool) {k : Nat} (hk : k < n) :
    (bitCode n f).testBit k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bitCode]
    by_cases h : k = n
    · subst k
      have he := pack_bit_hi (k := 0) (bitCode_lt n f) (h := if f n then 1 else 0)
      simp only [Nat.add_zero] at he
      rw [he]
      cases f n <;> rfl
    · have hlt : k < n := by omega
      rw [pack_bit_lo hlt (bitCode_lt n f), ih hlt]

lemma bitCode_eq {n x : Nat} (hx : x < 2 ^ n) : bitCode n x.testBit = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact bitCode_bit _ hk
  have hh : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((bitCode_lt _ _).trans_le hh),
    Nat.testBit_lt_two_pow (hx.trans_le hh)]

def frequency (n : Nat) (a j : Nat) : Nat :=
  bitCode n fun k => (mul16 a (2 ^ k)).testBit j

lemma frequency_lt (n a j : Nat) : frequency n a j < 2 ^ n := bitCode_lt _ _

lemma character_frequency {n a j y : Nat} (hy : y < 2 ^ n) :
    character n (frequency n a j) y = sign ((mul16 a y).testBit j) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hz : y = 0
    · subst y
      rw [character_comm, character_zero]
      simp [mul16, mulN_comm model16 a 0, mulN_zero_left, sign]
    let k := y.log2
    let v := y ^^^ 2 ^ k
    have hk : k < n := (Nat.log2_lt hz).2 hy
    have hv : v < y := xor_lt_of_leads (leads_two_pow k) (Nat.testBit_log2 hz)
    have hsplit : v ^^^ 2 ^ k = y := by simp [v]
    calc
      character n (frequency n a j) y = character n (frequency n a j) (v ^^^ 2 ^ k) := by rw [hsplit]
      _ = sign ((mul16 a v).testBit j) * sign ((mul16 a (2 ^ k)).testBit j) := by
        rw [character_xor_right, character_pow, if_pos hk, ih v hv (hv.trans hy), frequency, bitCode_bit _ hk]
      _ = sign ((mul16 a y).testBit j) := by
        rw [← sign_xor, ← Nat.testBit_xor]
        change sign ((mulN model16 a v ^^^ mulN model16 a (2 ^ k)).testBit j) = _
        rw [← mulN_xor_right, hsplit]
        rfl

lemma signed_sum (n : Nat) (b : Nat → Bool) :
    (∑ j ∈ Finset.range n, (2 : Int) ^ j * (1 - sign (b j))) = 2 * (bitCode n b : Int) := by
  induction n with
  | zero => simp [bitCode]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bitCode, pack]
    push_cast
    cases b n
    · simp [sign]
    · simp [sign]
      ring

lemma mul_signed_sum (a y : Nat) :
    2 * (mul16 a y : Int) =
      ∑ j ∈ Finset.range 16, (2 : Int) ^ j * (1 - sign ((mul16 a y).testBit j)) := by
  rw [signed_sum, bitCode_eq (show mul16 a y < 2 ^ 16 from model16.write_lt _)]

def xorPermutation {n : Nat} (u : Fin (2 ^ n)) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun x := ⟨x.val ^^^ u.val, Nat.xor_lt_two_pow x.isLt u.isLt⟩
  invFun x := ⟨x.val ^^^ u.val, Nat.xor_lt_two_pow x.isLt u.isLt⟩
  left_inv x := Fin.ext (by simp)
  right_inv x := Fin.ext (by simp)

lemma character_sum {n a : Nat} (ha : a < 2 ^ n) :
    (∑ x : Fin (2 ^ n), character n a x) = if a = 0 then (2 ^ n : Nat) else 0 := by
  by_cases hz : a = 0
  · subst a
    simp [character_zero]
  · let k := a.log2
    have hk : k < n := (Nat.log2_lt hz).2 ha
    let u : Fin (2 ^ n) := ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) hk⟩
    have hu : character n a u = -1 := by
      change character n a (2 ^ k) = -1
      rw [character_pow, if_pos hk, Nat.testBit_log2 hz]
      rfl
    have h := Fintype.sum_equiv (xorPermutation u) (fun x : Fin (2 ^ n) =>
      character n a x * (-1)) (fun x : Fin (2 ^ n) => character n a x) (by
        intro x
        change character n a x * (-1) = character n a (x.val ^^^ u.val)
        rw [character_xor_right, hu])
    simp only [mul_neg, mul_one, Finset.sum_neg_distrib, if_neg hz] at h ⊢
    omega

lemma character_orthogonal {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (∑ x : Fin (2 ^ n), character n a x * character n b x) =
      if a = b then (2 ^ n : Nat) else 0 := by
  simp only [← character_xor, character_sum (Nat.xor_lt_two_pow ha hb), Nat.xor_eq_zero_iff]


lemma bitCode_xor (n : Nat) (f g : Nat → Bool) :
    bitCode n (fun i => f i ^^ g i) = bitCode n f ^^^ bitCode n g := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [Nat.testBit_xor, bitCode_bit _ hk, bitCode_bit _ hk, bitCode_bit _ hk]
  have hh : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((bitCode_lt _ _).trans_le hh),
    Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (bitCode_lt n f) (bitCode_lt n g)).trans_le hh)]

lemma frequency_xor (n a b j : Nat) :
    frequency n (a ^^^ b) j = frequency n a j ^^^ frequency n b j := by
  unfold frequency
  rw [← bitCode_xor]
  congr 1
  funext k
  simp [mul16, mulN_xor, Nat.testBit_xor]

lemma xor_pack {w h l : Nat} (hl : l < 2 ^ w) :
    l ^^^ pack w h 0 = pack w h l := by
  let t := l ^^^ pack w h 0
  have hp : 0 < (2 : Nat) ^ w := by positivity
  have hd : t / 2 ^ w = h := by
    simp only [t, Nat.xor_div_two_pow, Nat.div_eq_of_lt hl, pack_div hp, Nat.zero_xor]
  have hm : t % 2 ^ w = l := by
    simp only [t, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hl, pack_mod hp, Nat.xor_zero]
  have e := Nat.div_add_mod t (2 ^ w)
  rw [hd, hm] at e
  exact e.symm

lemma xor_digits (x : Nat) : (x % 16 ^^^ 16 * ((x / 16) % 16)) ^^^ 256 * (x / 256) = x := by
  rw [show 16 * ((x / 16) % 16) = pack 4 ((x / 16) % 16) 0 by simp [pack]]
  rw [xor_pack (show x % 16 < 2 ^ 4 by omega)]
  rw [show 256 * (x / 256) = pack 8 (x / 256) 0 by simp [pack]]
  rw [xor_pack (show pack 4 ((x / 16) % 16) (x % 16) < 2 ^ 8 by norm_num [pack]; omega)]
  norm_num [pack]
  omega


def packedFreq (part digit : Nat) : Nat :=
  match part, digit with
  | 0, 1 => 11151733894906779683522195341810241573494785
  | 0, 2 => 16728281407104152607163161326845828016386050
  | 0, 3 => 5579269771173305251160439241557449067466755
  | 0, 4 => 13939668157999503366521367763727885680033800
  | 0, 5 => 2787934595440287448435517784700797772161033
  | 0, 6 => 8367204366573027880388653676403153082314762
  | 0, 7 => 19516215670237441109369637098618565880238091
  | 0, 8 => 20910351779842061084327957696176984111988748
  | 0, 9 => 9761340476218212674554277623816665071378445
  | 0, 10 => 4182070871279536534922966088433433472692238
  | 0, 11 => 15333804433879317272216119417315615137878031
  | 0, 12 => 6974087774739762888112970367494799149268996
  | 0, 13 => 18123099410711175063322995802638271855501317
  | 0, 14 => 12546552064707866432003854173921809124077574
  | 0, 15 => 1394818169841651567688962181966661307895815
  | 1, 1 => 3138934038352318239492201520405399519889543417494566600896
  | 1, 2 => 4708592619473940090731008993748609800981629249768674295872
  | 1, 3 => 1570424828903472777209634325905252365681342425337451774080
  | 1, 4 => 3923667770127182361365556384255417694098313741976912330992
  | 1, 5 => 784733825322386892592789307934313755884887784815952199728
  | 1, 6 => 2355158654214441688260775954791099833810624678910986354864
  | 1, 7 => 5493326351260222194146011536647094262946005105489142677616
  | 1, 8 => 5885740780242667075060199390480716448936194838040058396752
  | 1, 9 => 2747573083208304550716611487673188307556419916309598175376
  | 1, 10 => 1177148301095720131179165902382783164346544531193494372368
  | 1, 11 => 4316082245911933581493580657752353390315576010802926584016
  | 1, 12 => 1963031193972945050942264033260585676561992581426185175200
  | 1, 13 => 5101198984554830346005286380152409399617884945889475887200
  | 1, 14 => 3531540450212678870897019968375580053241660587409926455520
  | 1, 15 => 392606411871778612946466127018646821107722727548204023840
  | 2, 1 => 196183377397031085263618028856267334825597375316456636416
  | 2, 2 => 294287038717138049296944412783292739369908865819855552512
  | 2, 3 => 98151551806472649639395862368250767218287747618496839680
  | 2, 4 => 245229235632962891705334015756053908147957861132672172032
  | 2, 5 => 49045864082651979612014285491124866249465922342447218688
  | 2, 6 => 147197415888411005405057127195561286744602482277764562944
  | 2, 7 => 343332896953783479585013420346874316602306705252455284736
  | 2, 8 => 367858798765187684224103944033596905948078694595760750592
  | 2, 9 => 171723317700528833890500671427226964822458401813740650496
  | 2, 10 => 73571768818486706605783489409773478928313031628190384128
  | 2, 11 => 269755140369511242545456240298912457699380906338220507136
  | 2, 12 => 122689449623316067014196611946942339264493942538135142400
  | 2, 13 => 318824936534695090518098183065383725176727666119252377600
  | 2, 14 => 220721278138305024993097458666884930204878690178532638720
  | 2, 15 => 24537900741987563575832450593283857280385925968969072640
  | _, _ => 0

def readFreq (part digit j : Nat) : Nat := packedFreq part digit / (4096 ^ j) % 4096

set_option maxRecDepth 4096 in
lemma readFreq0 : ∀ a j : Fin 16, readFreq 0 a j = frequency 12 (1 * a.val) j := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma readFreq1 : ∀ a j : Fin 16, readFreq 1 a j = frequency 12 (16 * a.val) j := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma readFreq2 : ∀ a j : Fin 16, readFreq 2 a j = frequency 12 (256 * a.val) j := by
  decide +kernel

def fastFrequency (x j : Nat) : Nat :=
  readFreq 0 (x % 16) j ^^^ readFreq 1 ((x / 16) % 16) j ^^^ readFreq 2 (x / 256) j

lemma fastFrequency_eq {x j : Nat} (hx : x < 4096) (hj : j < 16) :
    fastFrequency x j = frequency 12 x j := by
  let i : Fin 16 := ⟨j, hj⟩
  let a : Fin 16 := ⟨x % 16, by omega⟩
  let b : Fin 16 := ⟨(x / 16) % 16, by omega⟩
  let c : Fin 16 := ⟨x / 256, by omega⟩
  change readFreq 0 a i ^^^ readFreq 1 b i ^^^ readFreq 2 c i = _
  rw [readFreq0 a i, readFreq1 b i, readFreq2 c i, one_mul, ← frequency_xor, ← frequency_xor]
  exact congrArg (fun x => frequency 12 x j) (xor_digits x)


inductive Spectrum where
  | empty
  | point (coefficient : Int)
  | split (lower upper : Spectrum)

def Spectrum.coeff : Spectrum → Nat → Nat → Int
  | .empty, _, _ => 0
  | .point c, _, i => if i = 0 then c else 0
  | .split _ _, 0, _ => 0
  | .split lo hi, depth + 1, i =>
      if i < 2 ^ depth then lo.coeff depth i else hi.coeff depth (i - 2 ^ depth)

def Spectrum.synthesize : Spectrum → Nat → Nat → Nat → Nat → Int
  | .empty, _, _, _, _ => 0
  | .point c, w, _, start, y => c * character w start y
  | .split _ _, _, 0, _, _ => 0
  | .split lo hi, w, depth + 1, start, y =>
      lo.synthesize w depth start y + hi.synthesize w depth (start + 2 ^ depth) y

lemma Spectrum.coeff_outside (s : Spectrum) {d i : Nat} (hi : 2 ^ d ≤ i) :
    s.coeff d i = 0 := by
  induction s generalizing d i with
  | empty => rfl
  | point c =>
    have hii : i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hi)
    simp [Spectrum.coeff, hii]
  | split lo up ihl ihu =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [Nat.two_pow_succ] at hi
      rw [Spectrum.coeff, if_neg (by omega)]
      exact ihu (by omega)

lemma Spectrum.sum_character (s : Spectrum) {w d start a : Nat}
    (hrange : start + 2 ^ d ≤ 2 ^ w) (ha : a < 2 ^ w) :
    (∑ y : Fin (2 ^ w), s.synthesize w d start y * character w a y) =
      (2 : Int) ^ w * (if start ≤ a then s.coeff d (a - start) else 0) := by
  induction s generalizing d start with
  | empty => simp [Spectrum.synthesize, Spectrum.coeff]
  | point c =>
    have hstart : start < 2 ^ w :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) hrange
    simp_rw [Spectrum.synthesize, mul_assoc]
    rw [← Finset.mul_sum, character_orthogonal hstart ha]
    by_cases he : start = a
    · subst a
      simp [Spectrum.coeff, mul_comm]
    · by_cases hl : start ≤ a
      · have eh : a - start ≠ 0 := by omega
        simp [Spectrum.coeff, he, hl, eh]
      · simp [he, hl]
  | split lo up ihl ihu =>
    cases d with
    | zero => simp [Spectrum.synthesize, Spectrum.coeff]
    | succ d =>
      rw [Nat.two_pow_succ, ← Nat.add_assoc] at hrange
      have hp : 0 < (2 : Nat) ^ d := by positivity
      have hleft : start + 2 ^ d ≤ 2 ^ w := by omega
      simp_rw [Spectrum.synthesize, add_mul]
      rw [Finset.sum_add_distrib, ihl hleft, ihu hrange, ← mul_add]
      congr 1
      by_cases hl : start ≤ a
      · by_cases hm : a - start < 2 ^ d
        · have hh : ¬ start + 2 ^ d ≤ a := by omega
          simp [Spectrum.coeff, hl, hm, hh]
        · have hh : start + 2 ^ d ≤ a := by omega
          have eq : a - (start + 2 ^ d) = a - start - 2 ^ d := by omega
          simp [Spectrum.coeff, hl, hm, hh, lo.coeff_outside (Nat.le_of_not_gt hm), eq]
      · have hh : ¬ start + 2 ^ d ≤ a := by omega
        simp [hl, hh]

def Spectrum.rowValue (s : Spectrum) (w x : Nat) : Int :=
  ∑ j ∈ Finset.range 16, (2 : Int) ^ j * (s.coeff w 0 - s.coeff w (frequency w x j))

lemma Spectrum.sum_product (s : Spectrum) (w x : Nat) :
    2 * (∑ y : Fin (2 ^ w), s.synthesize w w 0 y * (mul16 x y : Int)) =
      (2 : Int) ^ w * s.rowValue w x := by
  let f (y : Fin (2 ^ w)) := s.synthesize w w 0 y
  let c (j : Nat) (y : Fin (2 ^ w)) := sign ((mul16 x y).testBit j)
  have hrange : 0 + 2 ^ w ≤ 2 ^ w := by simp
  have h0 := s.sum_character hrange (a := 0) (by positivity)
  simp only [Nat.zero_le, if_true, Nat.sub_zero, character_zero, mul_one] at h0
  have hzero : ∑ y, f y = (2 : Int) ^ w * s.coeff w 0 := h0
  have hsum (j : Nat) : (∑ y, f y * c j y) =
      (2 : Int) ^ w * s.coeff w (frequency w x j) := by
    have hf := s.sum_character hrange (frequency_lt w x j)
    simp only [Nat.zero_le, if_true, Nat.sub_zero] at hf
    refine Eq.trans (Finset.sum_congr rfl ?_) hf
    intro y hy
    rw [character_frequency y.isLt]
  change 2 * (∑ y, f y * (mul16 x y : Int)) = _
  calc
    _ = ∑ y, f y * ∑ j ∈ Finset.range 16, (2 : Int) ^ j * (1 - c j y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      dsimp [c]
      rw [← mul_signed_sum]
      ring
    _ = ∑ j ∈ Finset.range 16, ∑ y, f y * ((2 : Int) ^ j * (1 - c j y)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Spectrum.rowValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = (2 : Int) ^ j * ((∑ y, f y) - ∑ y, f y * c j y) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = _ := by rw [hzero, hsum]; ring


-- The Fourier coefficients below are an explicit certificate.
def kernelSpectrum : Spectrum :=
  .split
    (
      .split
        (
          .split
            (
              .split
                (
                  .empty
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 267386368)) (.point 267386368))))
                            )
                            (
                              .split (.empty) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 267386368)) (.point 267386368))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-802159104))) (.point 267386368))))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-802159104))) (.point 267386368))))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-802159104))) (.point 267386368))))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-802159104))) (.point 267386368))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.empty) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 267386368)) (.point 267386368))))
                            )
                            (
                              .split (.empty) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 267386368)) (.point 267386368))))
                            )
                        )
                    )
                )
            )
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.empty) (.split (.empty) (.split (.point 1074266368) (.point 1074266368)))) (.empty))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point 1074266368) (.point 1074266368)))) (.empty)) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.empty) (.split (.empty) (.split (.point 1074266368) (.point 1074266368)))) (.empty))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point 1074266368) (.point 1074266368)))) (.empty)) (.empty)
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.split (.point (-3222799104)) (.point 1074266368)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point (-3222799104)) (.point 1074266368)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.split (.point (-3222799104)) (.point 1074266368)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point (-3222799104)) (.point 1074266368)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .empty
                            )
                            (
                              .split (.split (.empty) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point (-537132032)))) (.empty))) (.split (.empty) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point (-537132032)))) (.empty)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point 1611396096))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point 1611396096))) (.empty)))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .empty
                            )
                            (
                              .split (.split (.empty) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point (-537132032)))) (.empty))) (.split (.empty) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point (-537132032)))) (.empty)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point 1611396096))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.split (.empty) (.point (-537132032))) (.split (.empty) (.point 1611396096))) (.empty)))
                            )
                        )
                    )
                )
            )
        )
        (
          .split
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 412517400576))))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 412517400576))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 550023200768))))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 550023200768))))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 412517400576))))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 412517400576))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 550023200768))))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.empty) (.split (.empty) (.split (.split (.empty) (.point 550023200768)) (.point 550023200768))))
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 51338182656))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 51338182656))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 51338182656))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                        )
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 51338182656))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                        )
                    )
                )
            )
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point 34376450048)) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point 25782337536))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048)) (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point 25782337536)) (.empty)
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512))) (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512))) (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point 25782337536)) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048)) (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512)))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point 34376450048)) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point 25782337536))
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512)))
                            )
                            (
                              .split (.empty) (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-6445584384))) (.empty))) (.split (.split (.point (-8594112512)) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-6445584384))) (.empty))) (.split (.split (.point (-8594112512)) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512))) (.empty)
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point (-8594112512))) (.empty))) (.point (-8594112512))) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point (-6445584384))) (.empty))) (.split (.split (.point (-8594112512)) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.split (.empty) (.point 2148528128)) (.empty))) (.split (.split (.empty) (.split (.empty) (.point 2148528128))) (.empty))) (.split (.split (.empty) (.split (.split (.empty) (.point (-6445584384))) (.empty))) (.split (.split (.point (-8594112512)) (.split (.empty) (.point 2148528128))) (.empty)))
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .split
        (
          .split
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.point (-273803640832)) (.point (-205352730624))))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.point (-273803640832)) (.point (-205352730624))))) (.empty)) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty)) (.split (.split (.empty) (.split (.empty) (.split (.point (-273803640832)) (.point (-273803640832))))) (.empty))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point (-273803640832)) (.point (-273803640832))))) (.empty)) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty)) (.split (.split (.empty) (.split (.empty) (.split (.point (-273803640832)) (.point (-273803640832))))) (.empty))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.split (.point (-273803640832)) (.point (-273803640832))))) (.empty)) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.empty) (.point 68450910208)))) (.empty))
                            )
                        )
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.point (-273803640832)) (.point (-205352730624))))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point 68450910208))) (.split (.empty) (.split (.point (-273803640832)) (.point (-205352730624))))) (.empty)) (.empty)
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888)))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888))) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point 3208636416)) (.split (.split (.point 4278181888) (.point (-1069545472))) (.empty))))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 3208636416)) (.split (.split (.point 4278181888) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty))))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 3208636416)) (.split (.split (.point 4278181888) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty))))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point (-1069545472))) (.split (.split (.empty) (.point (-1069545472))) (.empty)))) (.split (.empty) (.split (.split (.empty) (.point 3208636416)) (.split (.split (.point 4278181888) (.point (-1069545472))) (.empty))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888))) (.empty)
                            )
                            (
                              .split (.empty) (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888)))
                            )
                        )
                    )
                )
            )
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 206259142656)) (.empty)) (.point (-68753047552))) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty))
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 206259142656)) (.empty)) (.point (-68753047552))) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 206259142656)) (.empty)) (.point (-68753047552))) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty)) (.empty)
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 206259142656)) (.empty)) (.point (-68753047552))) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty)) (.empty)
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888)))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.split (.empty) (.point 4278181888)) (.point (-12834545664)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.split (.empty) (.point 4278181888)) (.point (-12834545664))))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888))) (.empty)
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.split (.empty) (.point 4278181888)) (.point (-12834545664)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552))))
                            )
                            (
                              .split (.empty) (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.empty) (.split (.split (.empty) (.point 4278181888)) (.point 4278181888))) (.empty)
                            )
                            (
                              .split (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.empty) (.point (-17112727552)))) (.split (.split (.split (.empty) (.split (.empty) (.point (-17112727552)))) (.empty)) (.split (.split (.empty) (.point 4278181888)) (.point (-12834545664))))
                            )
                        )
                    )
                )
            )
        )
        (
          .split
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .empty
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point (-825036570624))) (.split (.empty) (.point (-1100048760832)))) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point (-825036570624))) (.split (.empty) (.point (-1100048760832)))) (.empty)))
                            )
                        )
                        (
                          .split
                            (
                              .empty
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point (-825036570624))) (.split (.empty) (.point (-1100048760832)))) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point (-825036570624))) (.split (.empty) (.point (-1100048760832)))) (.empty)))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.split (.empty) (.point (-1100048760832))) (.split (.empty) (.point (-1100048760832)))) (.empty))) (.split (.empty) (.split (.split (.split (.empty) (.point (-1100048760832))) (.split (.empty) (.point (-1100048760832)))) (.empty)))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty))) (.split (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)) (.split (.split (.split (.empty) (.point 275012190208)) (.empty)) (.empty)))
                            )
                            (
                              .split (.split (.empty) (.split (.split (.split (.empty) (.point (-1100048760832))) (.split (.empty) (.point (-1100048760832)))) (.empty))) (.split (.empty) (.split (.split (.split (.empty) (.point (-1100048760832))) (.split (.empty) (.point (-1100048760832)))) (.empty)))
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty))
                            )
                            (
                              .split (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-51564785664))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-51564785664))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                            (
                              .split (.empty) (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty)) (.empty)
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-51564785664))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-51564785664))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                            (
                              .split (.split (.split (.split (.split (.empty) (.point (-68753047552))) (.empty)) (.point (-68753047552))) (.empty)) (.empty)
                            )
                        )
                    )
                )
            )
            (
              .split
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .empty
                            )
                            (
                              .split (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888))))) (.split (.split (.empty) (.point 17188261888)) (.split (.empty) (.split (.empty) (.split (.empty) (.point 17188261888)))))
                            )
                            (
                              .empty
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.point 17188261888) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 12891196416))))) (.split (.split (.empty) (.split (.point 17188261888) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 12891196416)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.empty) (.split (.point 17188261888) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 12891196416))))) (.split (.split (.empty) (.split (.point 17188261888) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point 12891196416)))))
                            )
                            (
                              .split (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472)))))) (.split (.split (.empty) (.split (.empty) (.point (-4297065472)))) (.split (.empty) (.split (.empty) (.split (.empty) (.point (-4297065472))))))
                            )
                        )
                    )
                )
                (
                  .split
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-103129350144))) (.empty)) (.split (.point 34376450048) (.split (.empty) (.point (-137505800192)))))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048)) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point (-103129350144))) (.empty)) (.split (.point 34376450048) (.split (.empty) (.point (-137505800192))))) (.empty)
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048))
                            )
                        )
                    )
                    (
                      .split
                        (
                          .split
                            (
                              .split (.empty) (.split (.split (.split (.empty) (.point (-103129350144))) (.empty)) (.split (.point 34376450048) (.split (.empty) (.point (-137505800192)))))
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048)) (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192)))))
                            )
                        )
                        (
                          .split
                            (
                              .split (.split (.split (.split (.empty) (.point (-103129350144))) (.empty)) (.split (.point 34376450048) (.split (.empty) (.point (-137505800192))))) (.empty)
                            )
                            (
                              .split (.split (.split (.split (.empty) (.point (-137505800192))) (.empty)) (.split (.empty) (.split (.empty) (.point (-137505800192))))) (.split (.split (.split (.empty) (.point 34376450048)) (.empty)) (.point 34376450048))
                            )
                        )
                    )
                )
            )
        )
    )


def evaluateSynthesis (i : Nat) : Int :=
  kernelSpectrum.synthesize 12 12 0 i

def evaluateRow (x : Nat) : Int :=
  ∑ j ∈ Finset.range 16, (2 : Int) ^ j *
    (kernelSpectrum.coeff 12 0 - kernelSpectrum.coeff 12 (fastFrequency x j))

lemma evaluateRow_eq {x : Nat} (hx : x < 4096) : evaluateRow x = kernelSpectrum.rowValue 12 x := by
  unfold evaluateRow Spectrum.rowValue
  apply Finset.sum_congr rfl
  intro j hj
  rw [fastFrequency_eq hx (Finset.mem_range.mp hj)]



def checkRow (i : Nat) : Int := if i ≤ 4007 then evaluateRow i else 0

def checkTail (i : Nat) : Int := if i < 4096 then evaluateSynthesis i else 0

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in
lemma rowBlock56 : ∀ b : Fin 64, checkRow (3584 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock57 : ∀ b : Fin 64, checkRow (3648 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock58 : ∀ b : Fin 64, checkRow (3712 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock59 : ∀ b : Fin 64, checkRow (3776 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock60 : ∀ b : Fin 64, checkRow (3840 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock61 : ∀ b : Fin 64, checkRow (3904 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rowBlock62 : ∀ b : Fin 64, checkRow (3968 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock0 : ∀ b : Fin 16, checkTail (4008 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock1 : ∀ b : Fin 16, checkTail (4024 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock2 : ∀ b : Fin 16, checkTail (4040 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock3 : ∀ b : Fin 16, checkTail (4056 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock4 : ∀ b : Fin 16, checkTail (4072 + b.val) = 0 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tailBlock5 : ∀ b : Fin 16, checkTail (4088 + b.val) = 0 := by decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup0 (a : Nat) (ha : 0 ≤ a) (hb : a < 8) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup1 (a : Nat) (ha : 8 ≤ a) (hb : a < 16) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup2 (a : Nat) (ha : 16 ≤ a) (hb : a < 24) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup3 (a : Nat) (ha : 24 ≤ a) (hb : a < 32) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup4 (a : Nat) (ha : 32 ≤ a) (hb : a < 40) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup5 (a : Nat) (ha : 40 ≤ a) (hb : a < 48) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 400000000 in
lemma rowGroup6 (a : Nat) (ha : 48 ≤ a) (hb : a < 56) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a <;> decide +kernel

lemma rowGroup7 (a : Nat) (ha : 56 ≤ a) (hb : a < 63) :
    ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  interval_cases a
  · exact rowBlock56
  · exact rowBlock57
  · exact rowBlock58
  · exact rowBlock59
  · exact rowBlock60
  · exact rowBlock61
  · exact rowBlock62

lemma row_block (a : Nat) (ha : a < 63) : ∀ b : Fin 64, checkRow (64 * a + b.val) = 0 := by
  by_cases h0 : a < 8
  · exact rowGroup0 a (by omega) h0
  by_cases h1 : a < 16
  · exact rowGroup1 a (by omega) h1
  by_cases h2 : a < 24
  · exact rowGroup2 a (by omega) h2
  by_cases h3 : a < 32
  · exact rowGroup3 a (by omega) h3
  by_cases h4 : a < 40
  · exact rowGroup4 a (by omega) h4
  by_cases h5 : a < 48
  · exact rowGroup5 a (by omega) h5
  by_cases h6 : a < 56
  · exact rowGroup6 a (by omega) h6
  exact rowGroup7 a (by omega) ha

lemma verifiedRows (x : Nat) (hx : x ≤ 4007) : evaluateRow x = 0 := by
  let b : Fin 64 := ⟨x % 64, by omega⟩
  have h := row_block (x / 64) (by omega) b
  have he : 64 * (x / 64) + b.val = x := Nat.div_add_mod x 64
  rw [he, checkRow, if_pos hx] at h
  exact h

lemma tail_block (a : Nat) (ha : a < 6) :
    ∀ b : Fin 16, checkTail (4008 + 16 * a + b.val) = 0 := by
  interval_cases a
  · exact tailBlock0
  · exact tailBlock1
  · exact tailBlock2
  · exact tailBlock3
  · exact tailBlock4
  · exact tailBlock5

lemma verifiedTail (y : Nat) (hy : 4007 < y) (hmax : y < 4096) :
    evaluateSynthesis y = 0 := by
  let x := y - 4008
  have hx : x < 96 := by dsimp [x]; omega
  let b : Fin 16 := ⟨x % 16, by omega⟩
  have h := tail_block (x / 16) (by omega) b
  have hdiv : 16 * (x / 16) + b.val = x := Nat.div_add_mod x 16
  have he : 4008 + 16 * (x / 16) + b.val = y := by dsimp [x] at hdiv ⊢; omega
  rw [he, checkTail, if_pos hmax] at h
  exact h

set_option maxRecDepth 4096 in
lemma verifiedNonzero : evaluateSynthesis 4007 ≠ 0 := by decide +kernel


lemma det4007
    (mul_agrees : ∀ a b, a < 4096 → b < 4096 → nimMul a b = mul16 a b)
    (verified_rows : ∀ x ≤ 4007, evaluateRow x = 0)
    (verified_tail : ∀ y, 4007 < y → y < 4096 → evaluateSynthesis y = 0)
    (verified_nonzero : evaluateSynthesis 4007 ≠ 0) :
    (M 4007).det = 0 := by
  let v (j : Fin 4007) : ℚ := evaluateSynthesis (j.val + 1)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · intro h
    have e := congrFun h (⟨4006, by decide⟩ : Fin 4007)
    change (evaluateSynthesis 4007 : ℚ) = 0 at e
    exact verified_nonzero (by exact_mod_cast e)
  ext i
  let x := i.val + 1
  have hx : x < 4096 := by have := i.isLt; omega
  have hxl : x ≤ 4007 := by have := i.isLt; omega
  let f (y : Fin 4096) := evaluateSynthesis y * (mul16 x y : Int)
  have hfull : ∑ y, f y = 0 := by
    have h := kernelSpectrum.sum_product 12 x
    rw [← evaluateRow_eq hx, verified_rows x hxl, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  let cut : Finset (Fin 4096) :=
    Finset.univ.filter (fun y => 0 < y.val ∧ y.val ≤ 4007)
  have hcut : ∑ y ∈ cut, f y = 0 := by
    rw [← hfull]
    apply Finset.sum_subset (Finset.subset_univ cut)
    intro y hy hycut
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at hycut
    by_cases hz : y.val = 0
    · have hmul0 : mul16 x 0 = 0 := by
        rw [mul16, mulN_comm, mulN_zero_left]
      change evaluateSynthesis y * (mul16 x y.val : Int) = 0
      rw [hz, hmul0]
      simp
    · have hyhigh : 4007 < y.val := by omega
      change evaluateSynthesis y.val * (mul16 x y.val : Int) = 0
      rw [verified_tail y.val hyhigh y.isLt, zero_mul]
  have hsum : ∑ j : Fin 4007, evaluateSynthesis (j.val + 1) * (mul16 x (j.val + 1) : Int) = 0 := by
    rw [← hcut]
    let liftIndex (j : Fin 4007) : Fin 4096 := ⟨j.val + 1, by have := j.isLt; omega⟩
    apply Finset.sum_nbij liftIndex
    · intro j hj
      change liftIndex j ∈ Finset.univ.filter _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftIndex]
      have := j.isLt
      omega
    · intro j hj k hk h
      have e := congrArg Fin.val h
      change j.val + 1 = k.val + 1 at e
      exact Fin.ext (by omega)
    · intro y hy
      change y ∈ Finset.univ.filter (fun y : Fin 4096 => 0 < y.val ∧ y.val ≤ 4007) at hy
      have hy' := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change y.val - 1 + 1 = y.val
      omega
    · intro j hj
      rfl
  change (∑ j : Fin 4007,
    (nimMul x (j.val + 1) : ℚ) * (evaluateSynthesis (j.val + 1) : ℚ)) = 0
  calc
    _ = ∑ j : Fin 4007, (evaluateSynthesis (j.val + 1) : ℚ) * (mul16 x (j.val + 1) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_agrees x (j.val + 1) hx (by have := j.isLt; omega), mul_comm]
    _ = 0 := by exact_mod_cast hsum


end OMA.NimTable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513363.main) := by
  intro h
  exact h.1.1 4007 (by decide) (by decide)
    (OMA.NimTable.det4007 OMA.NimTable.nimMul_eq_mul16 OMA.NimTable.verifiedRows
      OMA.NimTable.verifiedTail OMA.NimTable.verifiedNonzero)
