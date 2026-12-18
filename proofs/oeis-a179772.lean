import OMAStatements.S_oeis_a179772
import Mathlib

namespace A179772

open OMA.S_oeis_a179772

/-! Model: Polish-form expressions over bit pairs -/

/-- Polish-form expressions over the bit pairs `00` (`z`), `01`, `10` (unary), `11` (binary). -/
inductive E where
  | z : E
  | u01 : E → E
  | u10 : E → E
  | b : E → E → E
  deriving DecidableEq

/-- Replace the final terminal of `e` by `k`. -/
def app : E → E → E
  | .z, k => k
  | .u01 e, k => .u01 (app e k)
  | .u10 e, k => .u10 (app e k)
  | .b e1 e2, k => .b e1 (app e2 k)

mutual
/-- One step of the map `n ↦ A079946 (tbA082358 n)` on expressions. -/
def next : E → E
  | .z => .u10 .z
  | .u10 e => .u10 (next e)
  | .u01 e => .b (nodd e) .z
  | .b e1 e2 => .b (nodd e2) (next e1)
/-- Companion of `next` (re-pairing at odd offset). -/
def nodd : E → E
  | .z => .z
  | .u01 e => next e
  | .u10 e => .u01 (nodd e)
  | .b e1 e2 => app (next e2) (.u01 (nodd e1))
end

/-- Number of pairs, not counting the final terminal. -/
def len : E → ℕ
  | .z => 0
  | .u01 e => len e + 1
  | .u10 e => len e + 1
  | .b e1 e2 => len e1 + len e2 + 2

/-- Base-4 value of the pair sequence, not counting the final terminal. -/
def pc : E → ℕ
  | .z => 0
  | .u01 e => 4 ^ len e + pc e
  | .u10 e => 2 * 4 ^ len e + pc e
  | .b e1 e2 => 3 * 4 ^ (len e1 + 1 + len e2) + pc e1 * 4 ^ (1 + len e2) + pc e2

/-- The A014486-code represented by an expression. -/
def enc (e : E) : ℕ := 2 * 4 ^ len e + 2 * pc e

/-- Bit size of the binary tree code built by the stack machines. -/
def sz : E → ℕ
  | .z => 3
  | .u01 e => sz e + 2
  | .u10 e => sz e + 2
  | .b e1 e2 => 1 + sz e1 + sz e2

/-- Binary tree code built by the A082356 machine. -/
def c1 : E → ℕ
  | .z => 4
  | .u01 e => 2 ^ (1 + sz e) + c1 e
  | .u10 e => 2 ^ (sz e + 1) + c1 e * 2
  | .b e1 e2 => 2 ^ (sz e1 + sz e2) + c1 e1 * 2 ^ sz e2 + c1 e2

/-- Code of the reflected binary tree. -/
def c2 : E → ℕ
  | .z => 4
  | .u01 e => 2 ^ (1 + sz e) + c2 e * 2
  | .u10 e => 2 ^ (sz e + 1) + c2 e
  | .b e1 e2 => 2 ^ (sz e1 + sz e2) + c2 e2 * 2 ^ sz e1 + c2 e1

/-- Binary digits (least significant first) of `c1 e`. -/
def rb : E → List ℕ
  | .z => [0, 0] ++ [1]
  | .u01 e => (rb e ++ [0]) ++ [1]
  | .u10 e => (0 :: rb e) ++ [1]
  | .b e1 e2 => (rb e2 ++ rb e1) ++ [1]

theorem sz_eq (e : E) : sz e = 2 * len e + 3 := by
  induction e <;> simp [sz, len, *] <;> omega

theorem two_pow_sz (e : E) : 2 ^ sz e = 8 * 4 ^ len e := by
  rw [sz_eq, pow_add, pow_mul]; norm_num; ring

theorem len_app (e k : E) : len (app e k) = len e + len k := by
  induction e <;> simp [app, len, *] <;> omega

theorem pc_app (e k : E) : pc (app e k) = pc e * 4 ^ len k + pc k := by
  induction e with
  | z => simp [app, pc]
  | u01 e ih => simp only [app, pc, len_app, ih, pow_add]; ring
  | u10 e ih => simp only [app, pc, len_app, ih, pow_add]; ring
  | b e1 e2 ih1 ih2 => simp only [app, pc, len_app, ih2, pow_add]; ring

theorem pc_lt (e : E) : pc e < 4 ^ len e := by
  induction e with
  | z => simp [pc, len]
  | u01 e ih => simp only [pc, len, pow_succ]; omega
  | u10 e ih => simp only [pc, len, pow_succ]; omega
  | b e1 e2 ih1 ih2 =>
    simp only [pc, len, pow_add, pow_succ, pow_zero]
    have h1 : pc e1 + 1 ≤ 4 ^ len e1 := ih1
    have h3 := Nat.mul_le_mul_right (4 * 4 ^ len e2) h1
    have h4 : 0 < 4 ^ len e2 := by positivity
    nlinarith

/-! The A082356 stack machine -/

theorem aux0 (x : ℕ) (st : List (ℕ × ℕ)) (hx : 1 ≤ x) :
    tbA082356Aux (4 * x) st = tbA082356Aux x ((4, 3) :: st) := by
  rw [tbA082356Aux.eq_def (4 * x) st]
  have h1 : ¬ (4 * x ≤ 2) := by omega
  have h2 : (4 * x) % 4 = 0 := by omega
  have h3 : (4 * x) / 4 = x := by omega
  simp [h1, h2, h3]

theorem aux1 (x rt rs : ℕ) (st : List (ℕ × ℕ)) (hx : 1 ≤ x) :
    tbA082356Aux (4 * x + 1) ((rt, rs) :: st) =
      tbA082356Aux x ((2 ^ (1 + rs) + rt, rs + 2) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * x + 1 ≤ 2) := by omega
  have h2 : (4 * x + 1) % 4 = 1 := by omega
  have h3 : (4 * x + 1) / 4 = x := by omega
  simp [h1, h2, h3]

theorem aux2 (x lt ls : ℕ) (st : List (ℕ × ℕ)) (hx : 1 ≤ x) :
    tbA082356Aux (4 * x + 2) ((lt, ls) :: st) =
      tbA082356Aux x ((2 ^ (ls + 1) + lt * 2, ls + 2) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * x + 2 ≤ 2) := by omega
  have h2 : (4 * x + 2) % 4 = 2 := by omega
  have h3 : (4 * x + 2) / 4 = x := by omega
  simp [h1, h2, h3]

theorem aux3 (x lt ls rt rs : ℕ) (st : List (ℕ × ℕ)) :
    tbA082356Aux (4 * x + 3) ((lt, ls) :: (rt, rs) :: st) =
      tbA082356Aux x ((2 ^ (ls + rs) + lt * 2 ^ rs + rt, 1 + ls + rs) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * x + 3 ≤ 2) := by omega
  have h2 : (4 * x + 3) % 4 = 3 := by omega
  have h3 : (4 * x + 3) / 4 = x := by omega
  simp [h1, h2, h3]

theorem aux_run (e : E) : ∀ (x : ℕ) (st : List (ℕ × ℕ)), 1 ≤ x →
    tbA082356Aux (x * 4 ^ (len e + 1) + 4 * pc e) st = tbA082356Aux x ((c1 e, sz e) :: st) := by
  induction e with
  | z =>
    intro x st hx
    have h : x * 4 ^ (len E.z + 1) + 4 * pc E.z = 4 * x := by simp [len, pc]; omega
    rw [h, aux0 _ _ hx]; rfl
  | u01 e ih =>
    intro x st hx
    have h : x * 4 ^ (len (E.u01 e) + 1) + 4 * pc (E.u01 e)
        = (4 * x + 1) * 4 ^ (len e + 1) + 4 * pc e := by simp only [len, pc]; ring
    rw [h, ih _ _ (by omega), aux1 _ _ _ _ hx]; rfl
  | u10 e ih =>
    intro x st hx
    have h : x * 4 ^ (len (E.u10 e) + 1) + 4 * pc (E.u10 e)
        = (4 * x + 2) * 4 ^ (len e + 1) + 4 * pc e := by simp only [len, pc]; ring
    rw [h, ih _ _ (by omega), aux2 _ _ _ _ hx]; rfl
  | b e1 e2 ih1 ih2 =>
    intro x st hx
    have h : x * 4 ^ (len (E.b e1 e2) + 1) + 4 * pc (E.b e1 e2)
        = ((4 * x + 3) * 4 ^ (len e1 + 1) + 4 * pc e1) * 4 ^ (len e2 + 1) + 4 * pc e2 := by
      simp only [len, pc]; ring
    have hpos : 1 ≤ (4 * x + 3) * 4 ^ (len e1 + 1) + 4 * pc e1 := Nat.succ_le_of_lt (by positivity)
    rw [h, ih2 _ _ hpos, ih1 _ _ (by omega), aux3]; rfl

theorem tb82356_enc (e : E) : tbA082356 (enc e) = c1 e / 2 := by
  have hpos : 0 < 4 ^ len e := by positivity
  have h0 : enc e ≠ 0 := by unfold enc; omega
  have h1 : enc e / 2 = 4 ^ len e + pc e := by unfold enc; omega
  have h2 : 4 * (4 ^ len e + pc e) = 1 * 4 ^ (len e + 1) + 4 * pc e := by ring
  rw [tbA082356, if_neg h0, h1, ← aux0 _ _ (by omega), h2, aux_run e 1 [] le_rfl, tbA082356Aux]
  simp

/-! The A057163 stack machine -/

theorem rb_fold (e : E) : ∀ st : List (ℕ × ℕ),
    (rb e).foldl tbA057163Step st = (c2 e, sz e) :: st := by
  induction e with
  | z => intro st; simp [rb, tbA057163Step, c2, sz]
  | u01 e ih =>
    intro st
    simp [rb, List.foldl_append, ih, tbA057163Step, c2, sz]
    omega
  | u10 e ih =>
    intro st
    simp [rb, List.foldl_append, ih, tbA057163Step, c2, sz]
    omega
  | b e1 e2 ih1 ih2 =>
    intro st
    simp [rb, List.foldl_append, ih1, ih2, tbA057163Step, c2, sz]

theorem rb_length (e : E) : (rb e).length = sz e := by
  induction e <;> (simp [rb, sz, *]; try omega)

theorem rb_ofDigits (e : E) : Nat.ofDigits 2 (rb e) = c1 e := by
  induction e with
  | z => simp [rb, c1, Nat.ofDigits_cons]
  | u01 e ih =>
    simp [rb, c1, Nat.ofDigits_append, Nat.ofDigits_cons, ih, rb_length, pow_add]
    ring
  | u10 e ih =>
    simp [rb, c1, Nat.ofDigits_append, Nat.ofDigits_cons, ih, rb_length, pow_add]
    ring
  | b e1 e2 ih1 ih2 =>
    simp [rb, c1, Nat.ofDigits_append, Nat.ofDigits_cons, ih1, ih2, rb_length, pow_add]
    ring

theorem rb_lt (e : E) : ∀ d ∈ rb e, d < 2 := by
  induction e with
  | z => simp [rb]
  | u01 e ih => simpa [rb, or_imp, forall_and] using ih
  | u10 e ih => simpa [rb, or_imp, forall_and] using ih
  | b e1 e2 ih1 ih2 =>
    intro d hd
    simp only [rb, List.mem_append, List.mem_singleton] at hd
    rcases hd with (h | h) | h
    · exact ih2 d h
    · exact ih1 d h
    · omega

theorem rb_last (e : E) : ∀ h : rb e ≠ [], (rb e).getLast h ≠ 0 := by
  cases e <;> simp [rb]

theorem rb_digits (e : E) : Nat.digits 2 (c1 e) = rb e := by
  rw [← rb_ofDigits]
  exact Nat.digits_ofDigits 2 (by norm_num) _ (rb_lt e) (rb_last e)

theorem sz_ne_zero (e : E) : sz e ≠ 0 := by rw [sz_eq]; omega

theorem c1_even (e : E) : Even (c1 e) := by
  induction e with
  | z => exact ⟨2, rfl⟩
  | u01 e ih => simp [c1, Nat.even_add, Nat.even_pow, ih]
  | u10 e ih => simp [c1, Nat.even_add, Nat.even_pow]
  | b e1 e2 ih1 ih2 => simp [c1, Nat.even_add, Nat.even_pow, ih2, sz_ne_zero]

theorem c1_pos (e : E) : 0 < c1 e := by
  cases e <;> simp only [c1] <;> positivity

theorem tb57163_c1 (e : E) : tbA057163 (c1 e / 2) = c2 e / 2 := by
  have hd := rb_digits e
  rw [Nat.digits_def' (by norm_num) (c1_pos e)] at hd
  have hev : c1 e % 2 = 0 := Nat.even_iff.mp (c1_even e)
  rw [hev] at hd
  have hf := rb_fold e []
  rw [← hd] at hf
  simp only [List.foldl_cons, tbA057163Step, if_true] at hf
  simp only [tbA057163, hf]

/-! Re-pairing -/

theorem repair (e : E) : c2 e = 2 * pc (next e) ∧ c2 e = 4 ^ (len e + 1) + 4 * pc (nodd e) ∧
    len (next e) = len e + 1 ∧ len (nodd e) = len e := by
  induction e with
  | z => simp [c2, next, nodd, pc, len]
  | u01 e ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [c2, next, pc, len, pow_add, pow_one, pow_zero, two_pow_sz, ih4]
      rw [ih2]; ring
    · simp only [c2, nodd, len, pow_add, pow_one, two_pow_sz]
      rw [ih1]; ring
    · simp only [next, len, ih4]
    · simp only [nodd, len, ih3]
  | u10 e ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [c2, next, pc, pow_add, pow_one, two_pow_sz, ih3]
      rw [ih1]; ring
    · simp only [c2, nodd, pc, len, pow_add, pow_one, two_pow_sz, ih4]
      rw [ih2]; ring
    · simp only [next, len, ih3]
    · simp only [nodd, len, ih4]
  | b e1 e2 ih1 ih2 =>
    obtain ⟨a1, a2, a3, a4⟩ := ih1
    obtain ⟨b1, b2, b3, b4⟩ := ih2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [c2, next, pc, pow_add, pow_one, two_pow_sz, a3, b4]
      rw [b2, a1]; ring
    · simp only [c2, nodd, pc, len, pc_app, pow_add, pow_one, two_pow_sz, a4]
      rw [b1, a2]; ring
    · simp only [next, len, a3, b4]; omega
    · simp only [nodd, len, len_app, a4, b3]; omega

theorem step_enc (e : E) : A079946 (tbA082358 (enc e)) = enc (next e) := by
  obtain ⟨h1, h2, h3, h4⟩ := repair e
  have hlt := pc_lt (nodd e)
  rw [h4] at hlt
  have hp : 4 ^ (len e + 1) = 4 * 4 ^ len e := by ring
  have hlo : 2 ^ (2 * len e + 1) ≤ pc (next e) := by
    have : (2 : ℕ) ^ (2 * len e + 1) = 2 * 4 ^ len e := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  have hpw : (2 : ℕ) ^ (2 * len e + 1 + 1) = 4 ^ (len e + 1) := by
    rw [show 2 * len e + 1 + 1 = 2 * (len e + 1) by ring, pow_mul]; norm_num
  have hhi : pc (next e) < 2 ^ (2 * len e + 1 + 1) := by omega
  have hlog : Nat.log 2 (pc (next e)) = 2 * len e + 1 := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  have hne : pc (next e) ≠ 0 := by
    have : 0 < (2 : ℕ) ^ (2 * len e + 1) := by positivity
    omega
  rw [tbA082358, tb82356_enc, tb57163_c1, h1, Nat.mul_div_cancel_left _ (by norm_num), A079946,
    if_neg hne, hlog, hpw, enc, h3]
  ring

/-! The orbit -/

/-- The expression of `A122242 1`. -/
def e1 : E := .u01 (.u01 .z)

/-- The orbit of `e1` under `next`. -/
def orb : ℕ → E
  | 0 => e1
  | n + 1 => next (orb n)

theorem A122242_succ_succ (n : ℕ) :
    A122242 (n + 2) = A079946 (tbA082358 (A122242 (n + 1))) := by
  rw [A122242]
  simp

theorem orb_enc (n : ℕ) : A122242 (n + 1) = enc (orb n) := by
  induction n with
  | zero => decide
  | succ n ih => rw [A122242_succ_succ, ih, step_enc]; rfl

theorem orb_len (n : ℕ) : len (orb n) = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orb, (repair _).2.2.1, ih]

/-! The invariant shell -/

/-- The invariant shape with two arbitrary holes. -/
def shell (hz hy : E) : E :=
  .b (.u01 (.u10 (.u01 (.b hz (.u10 (.u01 .z)))))) (.u10 (.b (.b .z (.b .z hy)) .z))

theorem shell4 (hz hy : E) : next (next (next (next (shell hz hy)))) =
    shell (next (nodd (nodd (next hz)))) (.u01 (nodd (nodd (next (nodd hy))))) := rfl

/-- Membership in the invariant class. -/
def InShell (e : E) : Prop := ∃ hz hy, e = shell hz hy ∧ len hz = len hy + 1

theorem inShell_step (e : E) (h : InShell e) : InShell (next (next (next (next e)))) := by
  obtain ⟨hz, hy, rfl, hl⟩ := h
  refine ⟨_, _, shell4 hz hy, ?_⟩
  simp only [len, (repair _).2.2.1, (repair _).2.2.2, hl]

theorem shell_bit (hz hy : E) (h : len hz = len hy + 1) :
    enc (shell hz hy) / 2 ^ len (shell hz hy) % 2 = 1 := by
  have hpy := pc_lt hy
  have h1 : len (shell hz hy) = 2 * len hy + 17 := by simp only [shell, len, h]; omega
  have h2 : enc (shell hz hy) = (24160 * 4 ^ len hy + 8 * pc hy) +
      (2 * (242560 * 4 ^ len hy + 32 * pc hz + 4) + 1) * (131072 * 4 ^ len hy) := by
    simp only [enc, shell, pc, len, h]; ring
  have h3 : (2 : ℕ) ^ (2 * len hy + 17) = 131072 * 4 ^ len hy := by
    rw [pow_add, pow_mul]; norm_num; ring
  have hK : 0 < 131072 * 4 ^ len hy := by positivity
  rw [h1, h3, h2, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega)]
  omega

/-- Extract the first hole. -/
def getZ : E → E
  | .b (.u01 (.u10 (.u01 (.b hz _)))) _ => hz
  | _ => .z

/-- Extract the second hole. -/
def getY : E → E
  | .b _ (.u10 (.b (.b .z (.b .z hy)) .z)) => hy
  | _ => .z

/-- Boolean membership test for the invariant class. -/
def chk (e : E) : Bool :=
  decide (e = shell (getZ e) (getY e)) && (len (getZ e) == len (getY e) + 1)

theorem chk_sound (e : E) (h : chk e = true) : InShell e := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, _, h.1, h.2⟩

set_option maxRecDepth 100000 in
theorem chk_671 : chk (orb 671) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bit_668 : enc (orb 667) / 2 ^ (667 + 1 + 1) % 2 = 1 := by decide +kernel

theorem inShell_orb (k : ℕ) : InShell (orb (671 + 4 * k)) := by
  induction k with
  | zero => exact chk_sound _ chk_671
  | succ k ih => exact inShell_step _ ih

theorem bit_of_inShell (m : ℕ) (h : InShell (orb m)) :
    A122242 (m + 1) / 2 ^ (m + 1 + 1) % 2 = 1 := by
  obtain ⟨hz, hy, he, hl⟩ := h
  rw [orb_enc, show m + 1 + 1 = len (orb m) from (orb_len m).symm, he]
  exact shell_bit hz hy hl

theorem A179771_eq (n : ℕ) : A179771 n = A122242 (4 * n) / 2 ^ (4 * n + 1) % 2 := rfl

end A179772

open OMA.S_oeis_a179772 A179772 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179772.main := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    rw [A179771_eq, show 4 * 167 = 667 + 1 from rfl, orb_enc]
    exact bit_668
  · obtain ⟨k, rfl⟩ : ∃ k, n = 168 + k := ⟨n - 168, by omega⟩
    have h1 := bit_of_inShell (671 + 4 * k) (inShell_orb k)
    have h2 : 4 * (168 + k) = 671 + 4 * k + 1 := by omega
    rw [A179771_eq, h2]
    exact h1
