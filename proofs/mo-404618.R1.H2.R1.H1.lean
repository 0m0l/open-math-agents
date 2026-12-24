import OMAReductions.R_mo_404618_R1_H2_R1
import Mathlib

-- Step mo-404618.R1.H2.R1.H1: hypothesis H1 of reduction mo-404618.R1.H2.R1
-- Credit: @mjkang-estrella

/-
Two ants at equal height, odd horizontal distance `d > 0` (first ant on the left; the other order
follows by exchanging the ants).
* `d` odd, `d ≤ 75`, not in `{39, 43, 61, 63, 71}`: at some moment the ants are back to back. That
  state is fixed by time reversal composed with the exchange of the ants, so after twice that time
  the claimed configuration appears.
* `d ∈ {39, 43, 61, 63, 71}`: one ant enters a highway (a half strip that it never leaves), the other
  stays in a disjoint region; the board is non-empty before that, so there is no return.
* `d ≥ 77`: the two ants never meet each other's cells and no return happens.
The finite runs are evaluated by the kernel on boards packed into natural numbers.
-/

open Function OMA.S_mo_404618

namespace OMA.Aux_mo_404618_equal_height

def turn (B : Finset Cell) (c d : Cell) : Cell := if c ∈ B then (-d.2, d.1) else (d.2, -d.1)

lemma moveAnt_eq (B : Finset Cell) (a : Ant) :
    moveAnt B a = ⟨a.position + turn B a.position a.direction, turn B a.position a.direction⟩ := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  by_cases h : ((x, y) : Cell) ∈ B <;> simp [moveAnt, turn, h]

lemma mem_toggle (B : Finset Cell) (p c : Cell) :
    c ∈ toggle B p ↔ (if c = p then c ∉ B else c ∈ B) := by
  unfold toggle
  by_cases hp : p ∈ B <;> by_cases hc : c = p <;> simp_all

lemma toggle_toggle (B : Finset Cell) (p : Cell) : toggle (toggle B p) p = B := by
  ext c; simp only [mem_toggle]; split_ifs <;> simp_all

/-- time reversal composed with the exchange of the two ants -/
def G (s : Configuration) : Configuration :=
  ⟨s.black, ⟨s.second.position - s.second.direction, -s.second.direction⟩,
    ⟨s.first.position - s.first.direction, -s.first.direction⟩⟩

/-- phase invariant: at even times both headings are vertical, at odd times horizontal; the
coordinates move accordingly -/
def OddSep (s : Configuration) : Prop :=
  (s.first.position.1 + s.first.position.2 + s.second.position.1 + s.second.position.2) % 2 = 1

def Unit4 (d : Cell) : Prop := d = (0,1) ∨ d = (0,-1) ∨ d = (1,0) ∨ d = (-1,0)

def Valid (s : Configuration) : Prop :=
  OddSep s ∧ Unit4 s.first.direction ∧ Unit4 s.second.direction

lemma unit4_turn {d : Cell} (B : Finset Cell) (c : Cell) (h : Unit4 d) : Unit4 (turn B c d) := by
  unfold turn; rcases h with h | h | h | h <;> subst h <;> split_ifs <;> simp [Unit4]

lemma step_eq (s : Configuration) : step s =
    ⟨toggle (toggle s.black s.first.position) s.second.position,
     ⟨s.first.position + turn s.black s.first.position s.first.direction,
       turn s.black s.first.position s.first.direction⟩,
     ⟨s.second.position + turn s.black s.second.position s.second.direction,
       turn s.black s.second.position s.second.direction⟩⟩ := by
  simp [step, moveAnt_eq]

lemma unit4_sum {d : Cell} (h : Unit4 d) : (d.1 + d.2) % 2 = 1 := by
  rcases h with h | h | h | h <;> subst h <;> decide

lemma valid_step {s : Configuration} (h : Valid s) : Valid (step s) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [step_eq]
  refine ⟨?_, unit4_turn _ _ h1, unit4_turn _ _ h2⟩
  have e1 := unit4_sum (unit4_turn s.black s.first.position h1)
  have e2 := unit4_sum (unit4_turn s.black s.second.position h2)
  simp only [OddSep, Prod.fst_add, Prod.snd_add] at *
  omega

lemma ne_of_oddSep {s : Configuration} (h : OddSep s) :
    s.first.position ≠ s.second.position := by
  intro e; simp only [OddSep, e] at h; omega

lemma turn_back (B B' : Finset Cell) (c d : Cell) (h : c ∈ B' ↔ c ∉ B) :
    turn B' c (-(turn B c d)) = -d := by
  unfold turn; by_cases hc : c ∈ B <;> simp [h, hc, Prod.ext_iff]

lemma step_G_step {s : Configuration} (h : Valid s) : step (G (step s)) = G s := by
  have hne := ne_of_oddSep h.1
  obtain ⟨B, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ := s
  simp only at hne
  have hB : toggle (toggle (toggle (toggle B c1) c2) c2) c1 = B := by
    rw [toggle_toggle, toggle_toggle]
  have h1 : c1 ∈ toggle (toggle B c1) c2 ↔ c1 ∉ B := by simp [mem_toggle, hne]
  have h2 : c2 ∈ toggle (toggle B c1) c2 ↔ c2 ∉ B := by simp [mem_toggle, hne.symm]
  simp only [step_eq, G, add_sub_cancel_right, turn_back _ _ _ _ h1, turn_back _ _ _ _ h2, hB,
    ← sub_eq_add_neg]

lemma valid_iter {s : Configuration} (h : Valid s) (n : ℕ) : Valid (step^[n] s) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iterate_succ_apply']; exact valid_step ih

lemma iter_G_iter {s : Configuration} (h : Valid s) (n : ℕ) :
    step^[n] (G (step^[n] s)) = G s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply' step n s, step_G_step (valid_iter h n), ih]

/-- the ants stand back to back on a common edge -/
def Meet (s : Configuration) : Prop :=
  s.first.direction = -s.second.direction ∧
    s.first.position = s.second.position - s.second.direction

lemma G_of_meet {s : Configuration} (h : Meet s) : G s = s := by
  obtain ⟨B, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  simp [G]

variable {p q : Cell}

lemma valid_initial (hx : Odd (p.1 - q.1).natAbs) (hy : Even (p.2 - q.2).natAbs) :
    Valid (initial p q) := by
  refine ⟨?_, Or.inl rfl, Or.inl rfl⟩
  rw [Int.natAbs_odd, Int.odd_iff] at hx
  rw [Int.natAbs_even, Int.even_iff] at hy
  simp only [OddSep, initial]; omega


/-! ### packed simulator (kernel-friendly, window height 256) -/

/-- force a natural number to a literal; `z` is returned at `0` -/
def frc {α : Type} (n : ℕ) (z : α) (k : ℕ → α) : α := Nat.rec z (fun m _ => k (Nat.succ m)) n

def tb : ℕ := 2048 + 1029 * 2^20 + 2 * 2^40 + 1023 * 2^60

def ent (d : ℕ) : ℕ := Nat.mod (Nat.shiftRight tb (Nat.mul 20 d)) 1048576

def nxt (b a i : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 4 i)
    (ent (Nat.mod (Nat.add (Nat.add a 1) (Nat.mul 2 (Nat.mod (Nat.shiftRight b i) 2))) 4))) 1024

def flip2 (b i j : ℕ) : ℕ :=
  Nat.xor b (Nat.xor (Nat.mod (Nat.add i (Nat.mul 1048576 j)) 18446744073709551616)
    (Nat.xor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 j)))

def flip1 (b i : ℕ) : ℕ :=
  Nat.xor b (Nat.xor (Nat.mod i 18446744073709551616) (Nat.shiftLeft 1 i))

def chk (i : ℕ) (k : Bool) : Bool :=
  frc (Nat.mod (Nat.mod i 256) 255) false fun _ => frc (Nat.div i 256) false fun _ => k

/-- two ants; the board is non-empty before every step -/
def run (fin : ℕ → ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun a b B => fin a b B)
    (fun _ ih a b B => frc (Nat.shiftRight B 256) false fun _ =>
      frc (Nat.div a 4) false fun i => frc (Nat.div b 4) false fun j =>
        chk i (chk j (ih (nxt B a i) (nxt B b j) (flip2 B i j)))) n

/-- two ants from the empty board, headings north; `n + 1` steps -/
def runS (fin : ℕ → ℕ → ℕ → Bool) (n i j : ℕ) : Bool :=
  chk i (chk j (run fin n (nxt 0 (4*i) i) (nxt 0 (4*j) j) (flip2 0 i j)))

/-- one ant; `ok` is checked after every step -/
def run1 (ok : ℕ → ℕ → Bool) (fin : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun a B => fin a B)
    (fun _ ih a B => frc (Nat.div a 4) false fun i => chk i (frc (nxt B a i) false fun a' =>
        (ok a' (flip1 B i)) && (ih a' (flip1 B i)))) n

lemma frc_true {n : ℕ} {k : ℕ → Bool} (h : frc n false k = true) : n ≠ 0 ∧ k n = true := by
  cases n with
  | zero => simp [frc] at h
  | succ n => exact ⟨by omega, h⟩

lemma chk_true {i : ℕ} {k : Bool} (h : chk i k = true) :
    1 ≤ i % 256 ∧ i % 256 ≤ 254 ∧ 256 ≤ i ∧ k = true := by
  obtain ⟨h1, h2⟩ := frc_true h
  obtain ⟨h3, h4⟩ := frc_true h2
  change i % 256 % 255 ≠ 0 at h1
  change i / 256 ≠ 0 at h3
  exact ⟨by omega, by omega, by omega, h4⟩

/-! ### meaning of packed states -/

def cell (o : Cell) (i : ℕ) : Cell := (o.1 + (i % 256 : ℕ), o.2 + (i / 256 : ℕ))

def dir (d : ℕ) : Cell := if d = 0 then (0,1) else if d = 1 then (1,0) else if d = 2 then (0,-1) else (-1,0)

def pk (o : Cell) (a : ℕ) : Ant := ⟨cell o (a / 4), dir (a % 4)⟩

def Rep (o : Cell) (B : ℕ) (f : Finset Cell) : Prop :=
  (∀ i, 256 ≤ i → (cell o i ∈ f ↔ B.testBit i = true)) ∧ ∀ c ∈ f, ∃ i, 256 ≤ i ∧ c = cell o i

lemma cell_inj (o : Cell) {i j : ℕ} : cell o i = cell o j ↔ i = j := by
  constructor
  · intro h; simp only [cell, Prod.mk.injEq] at h; omega
  · rintro rfl; rfl

lemma ent_eq {d : ℕ} (h : d < 4) :
    ent d = if d = 0 then 2048 else if d = 1 then 1029 else if d = 2 then 2 else 1023 := by
  interval_cases d <;> decide +kernel

lemma move_ent (o : Cell) {i d : ℕ} (hd : d < 4) (h1 : 1 ≤ i % 256) (h2 : i % 256 ≤ 254)
    (h3 : 256 ≤ i) : pk o (4 * i + ent d - 1024) = ⟨cell o i + dir d, dir d⟩ := by
  rw [ent_eq hd]
  have key : ∀ a j : ℕ, a / 4 = j → a % 4 = d → cell o j = cell o i + dir d →
      pk o a = ⟨cell o i + dir d, dir d⟩ := by
    rintro a j h1 h2 h3; simp only [pk, h1, h2, h3]
  interval_cases d
  · refine key _ (i + 256) (by simp only [if_true]; omega) (by simp only [if_true]; omega) ?_
    change cell o (i + 256) = cell o i + ((0 : ℤ), (1 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i + 1) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i + 1) = cell o i + ((1 : ℤ), (0 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i - 256) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i - 256) = cell o i + ((0 : ℤ), (-1 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
  · refine key _ (i - 1) (by norm_num; omega) (by norm_num; omega) ?_
    change cell o (i - 1) = cell o i + ((-1 : ℤ), (0 : ℤ))
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega

lemma bit_mod (b i : ℕ) : (b >>> i) % 2 = if b.testBit i = true then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases b.testBit i <;> rfl

lemma turn_dir (f : Finset Cell) (c : Cell) (d g : ℕ) (hd : d < 4)
    (hg : g = if c ∈ f then 1 else 0) : turn f c (dir d) = dir ((d + 1 + 2 * g) % 4) := by
  subst hg
  unfold turn
  by_cases h : c ∈ f <;> simp only [h, if_true, if_false] <;> interval_cases d <;> simp [dir]

lemma nxt_pk {o : Cell} {B a : ℕ} {f : Finset Cell} (hr : Rep o B f)
    (h1 : 1 ≤ a / 4 % 256) (h2 : a / 4 % 256 ≤ 254) (h3 : 256 ≤ a / 4) :
    pk o (nxt B a (a / 4)) = moveAnt f (pk o a) := by
  have e : nxt B a (a / 4) =
      4 * (a / 4) + ent ((a + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4) - 1024 := rfl
  rw [e, move_ent o (Nat.mod_lt _ (by norm_num)) h1 h2 h3, moveAnt_eq]
  have t := turn_dir f (cell o (a / 4)) (a % 4) ((B >>> (a / 4)) % 2) (Nat.mod_lt _ (by norm_num))
    (by rw [bit_mod]; simp only [hr.1 _ h3])
  have m : (a % 4 + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4 = (a + 1 + 2 * ((B >>> (a / 4)) % 2)) % 4 := by
    omega
  rw [m] at t
  simp only [pk, t]

lemma low_bit (x : ℕ) {k : ℕ} (hk : 256 ≤ k) : (x % 18446744073709551616).testBit k = false := by
  rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, Nat.testBit_mod_two_pow]
  simp; omega

lemma one_bit (i k : ℕ) : (1 <<< i).testBit k = decide (i = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

lemma flip1_rep {o : Cell} {B i : ℕ} {f : Finset Cell} (hr : Rep o B f) (hi : 256 ≤ i) :
    Rep o (flip1 B i) (toggle f (cell o i)) := by
  refine ⟨fun k hk => ?_, fun c hc => ?_⟩
  · have e : flip1 B i = B ^^^ ((i % 18446744073709551616) ^^^ (1 <<< i)) := rfl
    rw [e, Nat.testBit_xor, Nat.testBit_xor, low_bit _ hk, one_bit, mem_toggle]
    by_cases h : k = i
    · subst h; simp [hr.1 k hk]
    · have h' : cell o k ≠ cell o i := fun e => h ((cell_inj o).1 e)
      simp [h', Ne.symm h, hr.1 k hk]
  · rw [mem_toggle] at hc
    split_ifs at hc with h
    · exact ⟨i, hi, h⟩
    · exact hr.2 c hc

lemma flip2_rep {o : Cell} {B i j : ℕ} {f : Finset Cell} (hr : Rep o B f) (hi : 256 ≤ i)
    (hj : 256 ≤ j) : Rep o (flip2 B i j) (toggle (toggle f (cell o i)) (cell o j)) := by
  have r := flip1_rep (flip1_rep hr hi) hj
  refine ⟨fun k hk => ?_, r.2⟩
  rw [r.1 k hk]
  have e : flip2 B i j = B ^^^ (((i + 1048576 * j) % 18446744073709551616) ^^^
    ((1 <<< i) ^^^ (1 <<< j))) := rfl
  have e1 : flip1 (flip1 B i) j = (B ^^^ ((i % 18446744073709551616) ^^^ (1 <<< i))) ^^^
    ((j % 18446744073709551616) ^^^ (1 <<< j)) := rfl
  rw [e, e1]
  simp only [Nat.testBit_xor, low_bit _ hk, Bool.false_xor, Bool.xor_assoc]

def Rep2 (o : Cell) (a b B : ℕ) (s : Configuration) : Prop :=
  Rep o B s.black ∧ s.first = pk o a ∧ s.second = pk o b

lemma step_rep {o : Cell} {a b B : ℕ} {s : Configuration} (h : Rep2 o a b B s)
    (a1 : 1 ≤ a / 4 % 256) (a2 : a / 4 % 256 ≤ 254) (a3 : 256 ≤ a / 4)
    (b1 : 1 ≤ b / 4 % 256) (b2 : b / 4 % 256 ≤ 254) (b3 : 256 ≤ b / 4) :
    Rep2 o (nxt B a (a / 4)) (nxt B b (b / 4)) (flip2 B (a / 4) (b / 4)) (step s) := by
  obtain ⟨hB, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := flip2_rep hB a3 b3
    simpa [step, h1, h2, pk] using this
  · simp only [step, h1]; exact (nxt_pk hB a1 a2 a3).symm
  · simp only [step, h2]; exact (nxt_pk hB b1 b2 b3).symm

lemma run_sound {o : Cell} {fin : ℕ → ℕ → ℕ → Bool} (n : ℕ) :
    ∀ {a b B : ℕ} {s : Configuration}, Rep2 o a b B s → run fin n a b B = true →
      (∃ a' b' B', fin a' b' B' = true ∧ Rep2 o a' b' B' (step^[n] s)) ∧
        ∀ k < n, (step^[k] s).black ≠ ∅ := by
  induction n with
  | zero => intro a b B s h hr; exact ⟨⟨a, b, B, hr, h⟩, by simp⟩
  | succ n ih =>
    intro a b B s h hr
    have hr' : (frc (Nat.shiftRight B 256) false fun _ =>
      frc (Nat.div a 4) false fun i => frc (Nat.div b 4) false fun j =>
        chk i (chk j (run fin n (nxt B a i) (nxt B b j) (flip2 B i j)))) = true := hr
    obtain ⟨hne, h2⟩ := frc_true hr'
    obtain ⟨-, h3⟩ := frc_true h2
    obtain ⟨-, h4⟩ := frc_true h3
    obtain ⟨a1, a2, a3, h5⟩ := chk_true h4
    obtain ⟨b1, b2, b3, h6⟩ := chk_true h5
    obtain ⟨H1, H2⟩ := ih (step_rep h a1 a2 a3 b1 b2 b3) h6
    refine ⟨by simpa only [iterate_succ_apply] using H1, ?_⟩
    intro k hk
    cases k with
    | succ k => rw [iterate_succ_apply]; exact H2 k (by omega)
    | zero =>
      intro he
      change B >>> 256 ≠ 0 at hne
      obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero hne
      rw [Nat.testBit_shiftRight] at hm
      have := (h.1.1 (256 + m) (by omega)).2 hm
      simp only [iterate_zero, id] at he
      rw [he] at this; simp at this

lemma rep_empty (o : Cell) : Rep o 0 ∅ := ⟨by simp, by simp⟩

lemma runS_sound {o p q : Cell} {fin : ℕ → ℕ → ℕ → Bool} {n i j : ℕ} (hp : p = cell o i)
    (hq : q = cell o j) (h : runS fin n i j = true) :
    (∃ a' b' B', fin a' b' B' = true ∧ Rep2 o a' b' B' (step^[n+1] (initial p q))) ∧
      ∀ k, 0 < k → k < n + 1 → (step^[k] (initial p q)).black ≠ ∅ := by
  obtain ⟨a1, a2, a3, h5⟩ := chk_true h
  obtain ⟨b1, b2, b3, h6⟩ := chk_true h5
  have r0 : Rep2 o (4*i) (4*j) 0 (initial p q) := by
    refine ⟨rep_empty o, ?_, ?_⟩ <;> simp [initial, pk, hp, hq, dir]
  have ei : 4 * i / 4 = i := by omega
  have ej : 4 * j / 4 = j := by omega
  have r1 := step_rep r0 (by rwa [ei]) (by rwa [ei]) (by rwa [ei]) (by rwa [ej]) (by rwa [ej])
    (by rwa [ej])
  rw [ei, ej] at r1
  obtain ⟨H1, H2⟩ := run_sound n r1 h6
  refine ⟨by simpa only [iterate_succ_apply] using H1, fun k hk hk' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [iterate_succ_apply]; exact H2 k (by omega)

/-! ### a single ant -/

def sstep (s : Finset Cell × Ant) : Finset Cell × Ant :=
  (toggle s.1 s.2.position, moveAnt s.1 s.2)

def Rep1 (o : Cell) (a B : ℕ) (s : Finset Cell × Ant) : Prop := Rep o B s.1 ∧ s.2 = pk o a

lemma run1_sound {o : Cell} {ok : ℕ → ℕ → Bool} {fin : ℕ → ℕ → Bool} (n : ℕ) :
    ∀ {a B : ℕ} {s : Finset Cell × Ant}, Rep1 o a B s → run1 ok fin n a B = true →
      (∃ a' B', fin a' B' = true ∧ Rep1 o a' B' (sstep^[n] s)) ∧
        ∀ k, 0 < k → k ≤ n → ∃ a' B', ok a' B' = true ∧ Rep1 o a' B' (sstep^[k] s) := by
  induction n with
  | zero => intro a B s h hr; exact ⟨⟨a, B, hr, h⟩, by intro k h1 h2; omega⟩
  | succ n ih =>
    intro a B s h hr
    have hr' : (frc (Nat.div a 4) false fun i => chk i (frc (nxt B a i) false fun a' =>
        (ok a' (flip1 B i)) && (run1 ok fin n a' (flip1 B i)))) =
        true := hr
    obtain ⟨-, h1⟩ := frc_true hr'
    obtain ⟨a1, a2, a3, h2⟩ := chk_true h1
    obtain ⟨-, h4⟩ := frc_true h2
    simp only [Bool.and_eq_true] at h4
    obtain ⟨h5, h6⟩ := h4
    have r : Rep1 o (nxt B a (a / 4)) (flip1 B (a / 4)) (sstep s) := by
      refine ⟨?_, ?_⟩
      · have := flip1_rep h.1 a3
        simp only [sstep, h.2]; exact this
      · simp only [sstep, h.2]; exact (nxt_pk h.1 a1 a2 a3).symm
    obtain ⟨H1, H2⟩ := ih r h6
    refine ⟨by simpa only [iterate_succ_apply] using H1, ?_⟩
    intro k h0 hk
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [iterate_succ_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨_, _, h5, r⟩
    · exact H2 k hk0 (by omega)

lemma moveAnt_congr {f g : Finset Cell} {a : Ant} (h : a.position ∈ f ↔ a.position ∈ g) :
    moveAnt f a = moveAnt g a := by
  simp only [moveAnt_eq, turn, h]

/-- two ants that stay in disjoint regions do not interact -/
lemma no_interaction {X Y : Cell → Prop} (hd : ∀ c, X c → Y c → False) (s : Configuration)
    (hA : ∀ k, X (sstep^[k] (s.black, s.first)).2.position)
    (hB : ∀ k, Y (sstep^[k] (s.black, s.second)).2.position) (k : ℕ) :
    (step^[k] s).first = (sstep^[k] (s.black, s.first)).2 ∧
    (step^[k] s).second = (sstep^[k] (s.black, s.second)).2 ∧
    (∀ c, X c → (c ∈ (step^[k] s).black ↔ c ∈ (sstep^[k] (s.black, s.first)).1)) ∧
    (∀ c, Y c → (c ∈ (step^[k] s).black ↔ c ∈ (sstep^[k] (s.black, s.second)).1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have x := hA k
    have y := hB k
    simp only [iterate_succ_apply']
    generalize step^[k] s = u at *
    generalize sstep^[k] (s.black, s.first) = v at *
    generalize sstep^[k] (s.black, s.second) = w at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [step, sstep, h1]; exact moveAnt_congr (h3 _ x)
    · simp only [step, sstep, h2]; exact moveAnt_congr (h4 _ y)
    · intro c hc
      have ne : c ≠ w.2.position := fun e => hd c hc (e ▸ y)
      simp only [step, sstep, mem_toggle, h1, h2, ne, if_false, h3 c hc]
    · intro c hc
      have ne : c ≠ v.2.position := fun e => hd c (e ▸ x) hc
      simp only [step, sstep, mem_toggle, h1, h2, ne, if_false, h4 c hc]

/-! ### highways -/

/-- half strip in the direction `(sx, sy)` -/
def inZ (sx sy lo hi m : ℤ) (c : Cell) : Prop :=
  lo ≤ sx * c.1 - sy * c.2 ∧ sx * c.1 - sy * c.2 ≤ hi ∧ -(sx * c.1 + sy * c.2) ≤ m

instance (sx sy lo hi m : ℤ) (c : Cell) : Decidable (inZ sx sy lo hi m c) := by
  unfold inZ; infer_instance

def bz (B : ℕ) (x y : ℤ) : Bool :=
  decide (1 ≤ y) && (decide (0 ≤ x) && (decide (x < 256) &&
    Nat.beq (Nat.mod (Nat.shiftRight B (y * 256 + x).toNat) 2) 1))

def allB (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i ih => (p i) && ih) n

lemma allB_true {n : ℕ} {p : ℕ → Bool} (h : allB n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : (p n && allB n p) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact ih h'.2 i h1
    · exact h'.1

lemma bz_iff {o : Cell} {B : ℕ} {f : Finset Cell} (hr : Rep o B f) (x y : ℤ) :
    bz B x y = true ↔ (o.1 + x, o.2 + y) ∈ f := by
  have key : ∀ i : ℕ, Nat.beq (Nat.mod (Nat.shiftRight B i) 2) 1 = B.testBit i := by
    intro i
    change Nat.beq ((B >>> i) % 2) 1 = _
    rw [bit_mod]; cases B.testBit i <;> rfl
  constructor
  · intro h
    simp only [bz, key, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := (hr.1 _ (by omega)).2 h4
    have e : cell o (y * 256 + x).toNat = (o.1 + x, o.2 + y) := by
      simp only [cell, Prod.mk.injEq]; omega
    rwa [e] at this
  · intro h
    obtain ⟨i, hi, e⟩ := hr.2 _ h
    have h4 := (hr.1 i hi).1 (e ▸ h)
    simp only [cell, Prod.mk.injEq] at e
    have ei : (y * 256 + x).toNat = i := by omega
    simp only [bz, key, Bool.and_eq_true, decide_eq_true_eq, ei]
    refine ⟨by omega, by omega, by omega, h4⟩

/-- pattern check for one highway period: `B` the old board, `B'` the board 104 steps later -/
def cmpB (sx sy lo hi m : ℤ) (N : ℕ) (B B' : ℕ) : Bool :=
  Nat.beq (Nat.shiftRight B (N * 256)) 0 && (Nat.beq (Nat.shiftRight B' (N * 256)) 0 &&
  allB N fun y => allB (hi - lo + 1).toNat fun k =>
    let x : ℤ := sx * (sy * (y : ℤ) + lo + (k : ℤ))
    (!(decide (-(sx * x + sy * (y : ℤ)) ≤ m) && bz B x y) || bz B' (x + 2 * sx) (y + 2 * sy)) &&
    (!(decide (-(sx * x + sy * (y : ℤ)) + 4 ≤ m) && bz B' x y) || bz B (x - 2 * sx) (y - 2 * sy)))

def okZ (sx sy lo hi m : ℤ) (a : ℕ) : Bool := decide (inZ sx sy lo hi m (cell (0,0) (a / 4)))

def hwB (sx sy lo hi m : ℤ) (N : ℕ) (a B : ℕ) : Bool :=
  okZ sx sy lo hi m a && run1 (fun a _ => okZ sx sy lo hi m a)
    (fun a' B' => decide (pk (0,0) a' = ⟨cell (0,0) (a / 4) + (2 * sx, 2 * sy), dir (a % 4)⟩) && cmpB sx sy lo hi m N B B') 104 a B

lemma bz_lt {B N : ℕ} {x y : ℤ} (hB : Nat.beq (Nat.shiftRight B (N * 256)) 0 = true)
    (h : bz B x y = true) : 1 ≤ y ∧ y < N ∧ 0 ≤ x ∧ x < 256 := by
  simp only [bz, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, h2, h3⟩
  by_contra hx
  have e0 : B >>> (N * 256) = 0 := Nat.eq_of_beq_eq_true hB
  have : (B >>> (y * 256 + x).toNat) = 0 := by
    obtain ⟨l, hl⟩ : ∃ l, (y * 256 + x).toNat = N * 256 + l :=
      ⟨(y * 256 + x).toNat - N * 256, by omega⟩
    rw [hl, Nat.shiftRight_add, e0, Nat.zero_shiftRight]
  have h5 : (B >>> (y * 256 + x).toNat) % 2 = 1 := Nat.eq_of_beq_eq_true h4
  rw [this] at h5; simp at h5

lemma cmp_sound {sx sy lo hi m : ℤ} {N B B' : ℕ} (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1)
    (h : cmpB sx sy lo hi m N B B' = true) (c : Cell) (hc : inZ sx sy lo hi m c) :
    bz B' (c.1 + 2 * sx) (c.2 + 2 * sy) = bz B c.1 c.2 := by
  obtain ⟨x, y⟩ := c
  simp only [cmpB, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨z1, z2, z3⟩ := hc
  simp only at z1 z2 z3 ⊢
  have main : ∀ x' y' : ℤ, 1 ≤ y' → y' < N → lo ≤ sx * x' - sy * y' → sx * x' - sy * y' ≤ hi →
      (-(sx * x' + sy * y') ≤ m → bz B x' y' = true → bz B' (x' + 2 * sx) (y' + 2 * sy) = true) ∧
      (-(sx * x' + sy * y') + 4 ≤ m → bz B' x' y' = true →
        bz B (x' - 2 * sx) (y' - 2 * sy) = true) := by
    intro x' y' a1 a2 a3 a4
    have g := allB_true (allB_true h3 y'.toNat (by omega)) (sx * x' - sy * y' - lo).toNat (by omega)
    have ex : ((y'.toNat : ℕ) : ℤ) = y' := by omega
    have ek : (((sx * x' - sy * y' - lo).toNat : ℕ) : ℤ) = sx * x' - sy * y' - lo := by omega
    have ey : sx * (sy * y' + lo + (sx * x' - sy * y' - lo)) = x' := by
      rcases hx with rfl | rfl <;> ring
    simp only [ex, ek, ey, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at g
    refine ⟨fun b1 b2 => ?_, fun b1 b2 => ?_⟩
    · rcases g.1 with (g | g) | g
      · exact absurd b1 g
      · rw [b2] at g; simp at g
      · exact g
    · rcases g.2 with (g | g) | g
      · exact absurd b1 g
      · rw [b2] at g; simp at g
      · exact g
  rw [Bool.eq_iff_iff]
  constructor
  · intro hb
    obtain ⟨u1, u2, u3, u4⟩ := bz_lt h2 hb
    have := (main _ _ u1 u2 (by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega)
      (by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega)).2
      (by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega) hb
    simpa using this
  · intro hb
    obtain ⟨u1, u2, u3, u4⟩ := bz_lt h1 hb
    exact (main _ _ u1 u2 z1 z2).1 z3 hb

/-- the boards agree on `Z` up to the shift `w` -/
def Agree (Z : Cell → Prop) (w : Cell) (s t : Finset Cell × Ant) : Prop :=
  s.2 = ⟨t.2.position + w, t.2.direction⟩ ∧ ∀ c, Z c → (c + w ∈ s.1 ↔ c ∈ t.1)

lemma agree_step {Z : Cell → Prop} {w : Cell} {s t : Finset Cell × Ant} (h : Agree Z w s t)
    (ht : Z t.2.position) : Agree Z w (sstep s) (sstep t) := by
  obtain ⟨h1, h2⟩ := h
  have e : turn s.1 (t.2.position + w) t.2.direction = turn t.1 t.2.position t.2.direction := by
    simp only [turn, h2 _ ht]
  refine ⟨?_, fun c hc => ?_⟩
  · simp only [sstep, moveAnt_eq, h1, e, Ant.mk.injEq, and_true]; abel
  · simp only [sstep, mem_toggle, h1, h2 c hc, add_left_inj]

lemma agree_iter {Z : Cell → Prop} {w : Cell} {s t : Finset Cell × Ant} (h : Agree Z w s t)
    (n : ℕ) (ht : ∀ k < n, Z (sstep^[k] t).2.position) : Agree Z w (sstep^[n] s) (sstep^[n] t) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact agree_step (ih fun k hk => ht k (by omega)) (ht n (by omega))

/-- a pattern that reproduces itself, shifted by `v`, after `P` steps gives a highway -/
lemma highway {Z : Cell → Prop} {v : Cell} (hZ : ∀ c, Z c → Z (c + v)) {P : ℕ} (hP : 0 < P)
    {t : Finset Cell × Ant} (ht : ∀ k ≤ P, Z (sstep^[k] t).2.position)
    (hper : Agree Z v (sstep^[P] t) t) (k : ℕ) : Z (sstep^[k] t).2.position := by
  have hn : ∀ n : ℕ, Agree Z (n • v) (sstep^[P * n] t) t := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simp⟩
    | succ n ih =>
      have a := agree_iter ih P fun k hk => ht k (by omega)
      rw [← iterate_add_apply, show P + P * n = P * (n + 1) by ring] at a
      refine ⟨?_, fun c hc => ?_⟩
      · rw [a.1, hper.1, succ_nsmul]
        simp only [Ant.mk.injEq, and_true]; abel
      · rw [← hper.2 c hc, ← a.2 _ (hZ c hc), succ_nsmul,
          show c + (n • v + v) = c + v + n • v by abel]
  have hZn : ∀ (n : ℕ) c, Z c → Z (c + n • v) := by
    intro n
    induction n with
    | zero => intro c hc; simpa
    | succ n ih =>
      intro c hc
      rw [succ_nsmul, ← add_assoc]
      exact hZ _ (ih c hc)
  have hlt := Nat.mod_lt k hP
  have a := agree_iter (hn (k / P)) (k % P) fun j hj => ht j (by omega)
  rw [← iterate_add_apply, Nat.mod_add_div] at a
  rw [a.1]
  exact hZn _ _ (ht _ hlt.le)

lemma cell_shift (o : Cell) (i : ℕ) : cell o i = o + cell (0,0) i := by
  simp [cell, Prod.ext_iff]

lemma hw_sound {o : Cell} {sx sy lo hi m : ℤ} {N a B : ℕ} (hx : sx = 1 ∨ sx = -1)
    (hy : sy = 1 ∨ sy = -1) {s : Finset Cell × Ant} (hs : Rep1 o a B s)
    (h : hwB sx sy lo hi m N a B = true) (k : ℕ) :
    inZ sx sy lo hi m ((sstep^[k] s).2.position - o) := by
  simp only [hwB, Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨⟨a', B', h2, h3⟩, h4⟩ := run1_sound 104 hs h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨h5, h6⟩ := h2
  have hpos : ∀ a, okZ sx sy lo hi m a = true → inZ sx sy lo hi m ((pk o a).position - o) := by
    intro a ha
    simp only [okZ, decide_eq_true_eq] at ha
    have : (pk o a).position - o = cell (0,0) (a / 4) := by
      simp only [pk]; rw [cell_shift]; abel
    rwa [this]
  refine highway (Z := fun c => inZ sx sy lo hi m (c - o)) (v := (2 * sx, 2 * sy)) (P := 104)
    ?_ (by norm_num) ?_ ?_ k
  · intro c hc
    simp only [inZ, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hc ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [iterate_zero, id, hs.2]; exact hpos a h0
    · obtain ⟨b, _, hb, e⟩ := h4 j hj0 hj
      rw [e.2]; exact hpos b hb
  · refine ⟨?_, ?_⟩
    · rw [h3.2, hs.2]
      simp only [pk, Ant.mk.injEq] at h5 ⊢
      rw [cell_shift o, cell_shift o (a / 4), h5.1, h5.2]
      exact ⟨by abel, rfl⟩
    · intro c hc
      have := cmp_sound hx hy h6 (c - o) hc
      rw [Bool.eq_iff_iff, bz_iff h3.1, bz_iff hs.1] at this
      have e1 : (o.1 + ((c - o).1 + 2 * sx), o.2 + ((c - o).2 + 2 * sy)) = c + (2 * sx, 2 * sy) := by
        simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
        constructor <;> ring
      have e2 : (o.1 + (c - o).1, o.2 + (c - o).2) = c := by
        simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]; constructor <;> ring
      rwa [e1, e2] at this

/-! ### the two outcomes -/

/-- the half-turned start, i.e. the configuration in the registered claim -/
def Claim (p q : Cell) : Prop := ∃ m : ℕ, step^[m] (initial p q) =
  ⟨∅, ⟨(q.1, q.2 - 1), (0, -1)⟩, ⟨(p.1, p.2 - 1), (0, -1)⟩⟩

def meetB (a b _B : ℕ) : Bool :=
  chk (a / 4) (Nat.beq ((a % 4 + 2) % 4) (b % 4) &&
    Nat.beq ((4 * (a / 4) + ent (b % 4) - 1024) / 4) (b / 4))

lemma meet_case {o p q : Cell} {n i j : ℕ} (hp : p = cell o i) (hq : q = cell o j)
    (hx : Odd (p.1 - q.1).natAbs) (hy : p.2 = q.2) (h : runS meetB n i j = true) : Claim p q := by
  obtain ⟨⟨a, b, B, h1, h2⟩, -⟩ := runS_sound hp hq h
  obtain ⟨a1, a2, a3, h3⟩ := chk_true h1
  rw [Bool.and_eq_true] at h3
  have h4 : (a % 4 + 2) % 4 = b % 4 := Nat.eq_of_beq_eq_true h3.1
  have h5 : (4 * (a / 4) + ent (b % 4) - 1024) / 4 = b / 4 := Nat.eq_of_beq_eq_true h3.2
  have hd : dir (a % 4) = -dir (b % 4) := by
    rw [← h4]
    have : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases a % 4 <;> simp [dir]
  have e := congrArg Ant.position (move_ent o (Nat.mod_lt b (by norm_num : 0 < 4)) a1 a2 a3)
  simp only [pk, h5] at e
  have hm : Meet (step^[n+1] (initial p q)) := by
    refine ⟨?_, ?_⟩
    · rw [h2.2.1, h2.2.2]; exact hd
    · rw [h2.2.1, h2.2.2]; simp only [pk, e]; abel
  have hv := valid_initial hx (by simp [hy])
  refine ⟨2 * (n + 1), ?_⟩
  rw [two_mul, iterate_add_apply]
  conv_lhs => rw [← G_of_meet hm]
  rw [iter_G_iter hv]
  simp [G, initial, Prod.ext_iff]

lemma returns_first {p q : Cell} {T : ℕ} (h : Returns p q T) :
    (step^[T] (initial p q)).black = ∅ ∧
    ((step^[T] (initial p q)).first = ⟨p, (0,1)⟩ ∧ (step^[T] (initial p q)).second = ⟨q, (0,1)⟩ ∨
     (step^[T] (initial p q)).first = ⟨q, (0,1)⟩ ∧ (step^[T] (initial p q)).second = ⟨p, (0,1)⟩) := h

/-- half strip data -/
structure HZ where
  sx : ℤ
  sy : ℤ
  lo : ℤ
  hi : ℤ
  m : ℤ

def HZ.good (z : HZ) : Prop := (z.sx = 1 ∨ z.sx = -1) ∧ (z.sy = 1 ∨ z.sy = -1)
def HZ.mem (z : HZ) (c : Cell) : Prop := inZ z.sx z.sy z.lo z.hi z.m c
def HZ.hw (z : HZ) (N a B : ℕ) : Bool := hwB z.sx z.sy z.lo z.hi z.m N a B

def inBox (x0 x1 y0 y1 : ℕ) (a : ℕ) : Bool :=
  Nat.ble x0 (a / 4 % 256) && (Nat.ble (a / 4 % 256) x1 && (Nat.ble y0 (a / 1024) && Nat.ble (a / 1024) y1))

lemma solo_stays {o : Cell} {ok : ℕ → ℕ → Bool} {z : HZ} (hz : z.good) {N n a B : ℕ}
    {s : Finset Cell × Ant} (hs : Rep1 o a B s) (h0 : ok a B = true)
    (h : run1 ok (z.hw N) n a B = true) (k : ℕ) :
    (∃ a' B', ok a' B' = true ∧ Rep1 o a' B' (sstep^[k] s)) ∨ z.mem ((sstep^[k] s).2.position - o) := by
  obtain ⟨⟨a', B', h1, h2⟩, h3⟩ := run1_sound n hs h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl ⟨a, B, h0, hs⟩
  · rcases le_or_gt k n with hn | hn
    · exact Or.inl (h3 k hk hn)
    · right
      have := hw_sound hz.1 hz.2 h2 h1 (k - n)
      rwa [← iterate_add_apply, show k - n + n = k by omega] at this

def ibz (z : HZ) (x0 x1 y0 y1 : ℕ) (a : ℕ) : Bool :=
  inBox x0 x1 y0 y1 a && !(okZ z.sx z.sy z.lo z.hi z.m a)

/-- final test in the interacting escape cases: one ant (`w = false`: the first) is on a highway,
the other wanders in a box and then enters a highway too -/
def escB (w : Bool) (z z' : HZ) (x0 x1 y0 y1 N n : ℕ) (a b B : ℕ) : Bool :=
  let u := if w then b else a
  let v := if w then a else b
  z.hw N u B && (ibz z x0 x1 y0 y1 v && run1 (fun a _ => ibz z x0 x1 y0 y1 a) (z'.hw N) n v B)

def Reg (z : HZ) (x0 x1 y0 y1 : ℕ) (z' : HZ) (c : Cell) : Prop :=
  ((x0 : ℤ) ≤ c.1 ∧ c.1 ≤ x1 ∧ (y0 : ℤ) ≤ c.2 ∧ c.2 ≤ y1 ∧ ¬ z.mem c) ∨ z'.mem c

lemma esc_case {o p q : Cell} {n i j : ℕ} {w : Bool} {z z' : HZ} {x0 x1 y0 y1 N n' : ℕ}
    (hz : z.good) (hz' : z'.good)
    (hp : p = cell o i) (hq : q = cell o j)
    (h : runS (escB w z z' x0 x1 y0 y1 N n') n i j = true)
    (hd : ∀ c, z.mem c → Reg z x0 x1 y0 y1 z' c → False)
    (np : ¬ z.mem (cell (0,0) i)) (nq : ¬ z.mem (cell (0,0) j))
    {T : ℕ} (hT : 0 < T) (hR : Returns p q T) : False := by
  obtain ⟨⟨a, b, B, h1, h2⟩, h3⟩ := runS_sound hp hq h
  obtain ⟨r1, r2⟩ := returns_first hR
  rcases lt_or_ge T (n + 1) with hlt | hge
  · exact h3 T hT hlt r1
  obtain ⟨k, rfl⟩ : ∃ k, T = k + (n + 1) := ⟨T - (n + 1), by omega⟩
  rw [iterate_add_apply] at r2
  generalize step^[n + 1] (initial p q) = s at *
  have np' : ¬ z.mem (p - o) := by rw [hp, cell_shift]; simpa using np
  have nq' : ¬ z.mem (q - o) := by rw [hq, cell_shift]; simpa using nq
  have box : ∀ a', ibz z x0 x1 y0 y1 a' = true → Reg z x0 x1 y0 y1 z' ((pk o a').position - o) := by
    intro a' ha
    simp only [ibz, inBox, okZ, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ha
    left
    have : (pk o a').position - o = cell (0,0) (a' / 4) := by
      simp only [pk]; rw [cell_shift]; abel
    rw [this]
    refine ⟨?_, ?_, ?_, ?_, ha.2⟩ <;> simp only [cell] <;> omega
  have stay : ∀ (v : ℕ) (t : Finset Cell × Ant), Rep1 o v B t →
      (ibz z x0 x1 y0 y1 v && run1 (fun a _ => ibz z x0 x1 y0 y1 a) (z'.hw N) n' v B) = true →
      ∀ k, Reg z x0 x1 y0 y1 z' ((sstep^[k] t).2.position - o) := by
    intro v t ht hb k
    rw [Bool.and_eq_true] at hb
    rcases solo_stays hz' ht hb.1 hb.2 k with ⟨a', _, h4, h5⟩ | h4
    · rw [h5.2]; exact box _ h4
    · exact Or.inr h4
  cases w with
  | false =>
    have h1' : (z.hw N a B && (ibz z x0 x1 y0 y1 b && run1 (fun a _ => ibz z x0 x1 y0 y1 a) (z'.hw N) n' b B)) =
      true := h1
    rw [Bool.and_eq_true] at h1'
    have hA := hw_sound hz.1 hz.2 (s := (s.black, s.first)) ⟨h2.1, h2.2.1⟩ h1'.1
    have hB := stay b (s.black, s.second) ⟨h2.1, h2.2.2⟩ h1'.2
    have I := no_interaction (X := fun c => z.mem (c - o)) (Y := fun c => Reg z x0 x1 y0 y1 z' (c - o))
      (fun c => hd (c - o)) s hA hB k
    have hk := hA k
    rw [← I.1] at hk
    rcases r2 with r | r
    · rw [r.1] at hk; exact np' hk
    · rw [r.1] at hk; exact nq' hk
  | true =>
    have h1' : (z.hw N b B && (ibz z x0 x1 y0 y1 a && run1 (fun a _ => ibz z x0 x1 y0 y1 a) (z'.hw N) n' a B)) =
      true := h1
    rw [Bool.and_eq_true] at h1'
    have hB := hw_sound hz.1 hz.2 (s := (s.black, s.second)) ⟨h2.1, h2.2.2⟩ h1'.1
    have hA := stay a (s.black, s.first) ⟨h2.1, h2.2.1⟩ h1'.2
    have I := no_interaction (X := fun c => Reg z x0 x1 y0 y1 z' (c - o)) (Y := fun c => z.mem (c - o))
      (fun c h h' => hd (c - o) h' h) s hA hB k
    have hk := hB k
    rw [← I.2.1] at hk
    rcases r2 with r | r
    · rw [r.2] at hk; exact nq' hk
    · rw [r.2] at hk; exact np' hk

/-- region of a lone ant started at `(45, 30)`: a box with one corner cut; the board is not empty -/
def okS (a B : ℕ) : Bool :=
  !(Nat.beq (Nat.shiftRight B 256) 0) && (inBox 6 74 8 52 a && Nat.ble (a / 4 % 256) (a / 1024 + 63))

lemma sstep_visited (a : Ant) (k : ℕ) : ∀ c ∈ (sstep^[k] (∅, a)).1,
    ∃ j, (sstep^[j] (∅, a)).2.position = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro c hc
    rw [iterate_succ_apply'] at hc
    simp only [sstep, mem_toggle] at hc
    split_ifs at hc with h
    · exact ⟨k, h.symm⟩
    · exact ih c hc

def RS (c : Cell) : Prop := (6 ≤ c.1 ∧ c.1 ≤ 74 ∧ 8 ≤ c.2 ∧ c.2 ≤ 52 ∧ c.1 ≤ c.2 + 63) ∨
  (3 ≤ -c.1 + c.2 ∧ -c.1 + c.2 ≤ 13 ∧ c.1 + c.2 ≤ 65)

def zS : HZ := ⟨-1, -1, 3, 13, 65⟩

set_option maxRecDepth 100000 in
lemma solo_check : run1 okS (zS.hw 56) 10104 30900 0 = true := by decide +kernel

lemma far_solo (p : Cell) (k : ℕ) :
    RS ((sstep^[k] (∅, ⟨p, (0,1)⟩)).2.position - (p - (45, 30))) ∧
      (0 < k → (sstep^[k] (∅, ⟨p, (0,1)⟩)).2 = ⟨p, (0,1)⟩ → (sstep^[k] (∅, ⟨p, (0,1)⟩)).1 ≠ ∅) := by
  have hs : Rep1 (p - (45, 30)) 30900 0 (∅, ⟨p, (0,1)⟩) := by
    refine ⟨rep_empty _, ?_⟩
    simp [pk, cell, dir]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Or.inl ?_, by simp⟩
    simp
  obtain ⟨⟨a', B', h1, h2⟩, h3⟩ := run1_sound 10104 hs solo_check
  rcases le_or_gt k 10104 with hn | hn
  · obtain ⟨a, B, h4, h5⟩ := h3 k hk hn
    simp only [okS, inBox, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h4
    obtain ⟨h6, ⟨h7, h8, h9, h10⟩, h11⟩ := h4
    constructor
    · left
      rw [h5.2]
      have : (pk (p - (45, 30)) a).position - (p - (45, 30)) = cell (0,0) (a / 4) := by
        simp only [pk]; rw [cell_shift]; abel
      rw [this]; simp only [cell]; omega
    · intro _ _ he
      have hne : B >>> 256 ≠ 0 := fun e => by
        have : Nat.beq (B >>> 256) 0 = true := by rw [e]; rfl
        exact absurd (h6.symm.trans this) (by decide)
      obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero hne
      rw [Nat.testBit_shiftRight] at hm
      have := (h5.1.1 (256 + m) (by omega)).2 hm
      rw [he] at this; simp at this
  · have := hw_sound (o := p - (45, 30)) (Or.inr rfl) (Or.inr rfl) h2 h1 (k - 10104)
    rw [← iterate_add_apply, show k - 10104 + 10104 = k by omega] at this
    simp only [inZ, zS] at this
    constructor
    · right; omega
    · intro _ e
      rw [e] at this
      simp at this

lemma far_case {p q : Cell} (hx : p.1 + 77 ≤ q.1) (hy : p.2 = q.2) {T : ℕ} (hT : 0 < T)
    (hR : Returns p q T) : False := by
  obtain ⟨r1, r2⟩ := returns_first hR
  have I := no_interaction (X := fun c => RS (c - (p - (45, 30)))) (Y := fun c => RS (c - (q - (45, 30))))
    (by
      rintro ⟨x, y⟩ h1 h2
      simp only [RS, Prod.fst_sub, Prod.snd_sub] at h1 h2
      omega) (initial p q) (fun k => (far_solo p k).1) (fun k => (far_solo q k).1) T
  rcases r2 with r | r
  · refine (far_solo p T).2 hT (I.1.symm.trans r.1) (Finset.eq_empty_of_forall_notMem fun c hc => ?_)
    obtain ⟨j, hj⟩ := sstep_visited _ _ c hc
    have := (I.2.2.1 c (hj ▸ (far_solo p j).1)).2 hc
    rw [r1] at this; simp at this
  · have h1 := (far_solo p T).1
    have e : (sstep^[T] (∅, ⟨p, (0,1)⟩)).2 = ⟨q, (0,1)⟩ := I.1.symm.trans r.1
    rw [e] at h1
    simp only [RS, Prod.fst_sub, Prod.snd_sub] at h1
    omega

set_option maxRecDepth 100000 in
lemma ck1 : runS meetB 6 770 771 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck3 : runS meetB 14 1028 1031 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck5 : runS meetB 986 4366 4371 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck7 : runS meetB 202 1799 1806 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck9 : runS meetB 448 3079 3088 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck11 : runS meetB 290 2055 2066 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck13 : runS meetB 1354 2061 2074 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck15 : runS meetB 1014 2058 2073 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck17 : runS meetB 1038 2058 2075 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck19 : runS meetB 4070 2314 2333 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck21 : runS meetB 1336 2058 2079 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck23 : runS meetB 2444 2314 2337 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck25 : runS meetB 9442 5397 5422 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck27 : runS meetB 6536 5393 5420 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck29 : runS meetB 14304 11568 11597 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck31 : runS meetB 5744 4874 4905 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck33 : runS meetB 6384 4878 4911 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck35 : runS meetB 11772 9787 9822 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck37 : runS meetB 40200 33811 33848 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck41 : runS meetB 11684 6180 6221 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck45 : runS meetB 11220 6187 6232 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck47 : runS meetB 11324 6189 6236 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck49 : runS meetB 11428 6703 6752 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck51 : runS meetB 11532 7217 7268 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck53 : runS meetB 11690 7733 7786 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck55 : runS meetB 11740 8245 8300 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck57 : runS meetB 12452 10304 10361 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck59 : runS meetB 16244 30347 30406 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck65 : runS meetB 12760 13385 13450 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck67 : runS meetB 15276 25721 25788 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck69 : runS meetB 17022 32920 32989 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck73 : runS meetB 13292 15955 16028 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ck75 : runS meetB 13216 15442 15517 = true := by decide +kernel

def z39 : HZ := ⟨-1, 1, -112, -102, 12⟩
def z39' : HZ := ⟨-1, -1, 20, 30, 48⟩
set_option maxRecDepth 100000 in
lemma ck39 : runS (escB true z39 z39' 8 61 8 52 56 7216) 17207 7708 7747 = true := by decide +kernel

def z43 : HZ := ⟨-1, -1, 24, 34, 52⟩
def z43' : HZ := ⟨-1, -1, -19, -9, 41⟩
set_option maxRecDepth 100000 in
lemma ck43 : runS (escB false z43 z43' 12 57 8 56 60 4176) 10103 8732 8775 = true := by decide +kernel

def z61 : HZ := ⟨1, -1, 54, 64, -28⟩
def z61' : HZ := ⟨-1, 1, -187, -177, -30⟩
set_option maxRecDepth 100000 in
lemma ck61 : runS (escB true z61 z61' 33 156 21 109 113 19248) 31023 17755 17816 = true := by decide +kernel

def z63 : HZ := ⟨1, -1, 153, 163, -43⟩
def z63' : HZ := ⟨1, -1, 54, 64, -28⟩
set_option maxRecDepth 100000 in
lemma ck63 : runS (escB false z63 z63' 8 48 8 42 106 6416) 15231 19811 19874 = true := by decide +kernel

def z71 : HZ := ⟨-1, -1, 24, 34, 52⟩
def z71' : HZ := ⟨1, -1, 70, 80, -53⟩
set_option maxRecDepth 100000 in
lemma ck71 : runS (escB false z71 z71' 49 83 8 42 60 1888) 10103 8732 8803 = true := by decide +kernel

lemma off (p : Cell) (x y i : ℕ) (hi : i = y * 256 + x) (hy : x < 256) :
    p = cell (p - ((x : ℤ), (y : ℤ))) i := by
  subst hi; simp only [cell, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]; omega

lemma offq {p q : Cell} {d : ℤ} (e : q.1 = p.1 + d) (h : p.2 = q.2) (x y j : ℕ)
    (hj : j = y * 256 + (x + d.toNat)) (hy : x + d.toNat < 256) (hd : 0 ≤ d := by norm_num) :
    q = cell (p - ((x : ℤ), (y : ℤ))) j := by
  subst hj; simp only [cell, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]; omega

/-- the equal-height case, first ant on the left -/
lemma right_case {p q : Cell} (ho : Odd (p.1 - q.1).natAbs) (hy : p.2 = q.2) (hlt : p.1 < q.1) :
    Claim p q ∨ ∀ T : ℕ, 0 < T → Returns p q T → False := by
  by_cases hf : p.1 + 77 ≤ q.1
  · exact Or.inr fun T hT hR => far_case hf hy hT hR
  have ho' : (p.1 - q.1) % 2 = 1 := by rwa [Int.natAbs_odd, Int.odd_iff] at ho
  obtain ⟨d, e⟩ : ∃ d : ℤ, q.1 = p.1 + d := ⟨q.1 - p.1, by ring⟩
  have d1 : 0 < d := by omega
  have d2 : d < 77 := by omega
  have d3 : d % 2 = 1 := by omega
  interval_cases d
  · exact Or.inl (meet_case (o := p - (2, 3)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck1)
  · omega
  · exact Or.inl (meet_case (o := p - (4, 4)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck3)
  · omega
  · exact Or.inl (meet_case (o := p - (14, 17)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck5)
  · omega
  · exact Or.inl (meet_case (o := p - (7, 7)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck7)
  · omega
  · exact Or.inl (meet_case (o := p - (7, 12)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck9)
  · omega
  · exact Or.inl (meet_case (o := p - (7, 8)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck11)
  · omega
  · exact Or.inl (meet_case (o := p - (13, 8)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck13)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 8)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck15)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 8)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck17)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 9)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck19)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 8)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck21)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 9)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck23)
  · omega
  · exact Or.inl (meet_case (o := p - (21, 21)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck25)
  · omega
  · exact Or.inl (meet_case (o := p - (17, 21)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck27)
  · omega
  · exact Or.inl (meet_case (o := p - (48, 45)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck29)
  · omega
  · exact Or.inl (meet_case (o := p - (10, 19)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck31)
  · omega
  · exact Or.inl (meet_case (o := p - (14, 19)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck33)
  · omega
  · exact Or.inl (meet_case (o := p - (59, 38)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck35)
  · omega
  · exact Or.inl (meet_case (o := p - (19, 132)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck37)
  · omega
  · exact Or.inr fun T hT hR => esc_case (o := p - (28, 30)) (by simp [HZ.good, z39]) (by simp [HZ.good, z39'])
      (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ck39
      (by
        rintro ⟨x, y⟩ h1 (⟨-, -, -, -, h2⟩ | h2)
        · exact h2 h1
        · simp only [HZ.mem, inZ, z39, z39'] at h1 h2; omega)
      (by simp [HZ.mem, inZ, z39, cell]) (by simp [HZ.mem, inZ, z39, cell]) hT hR
  · omega
  · exact Or.inl (meet_case (o := p - (36, 24)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck41)
  · omega
  · exact Or.inr fun T hT hR => esc_case (o := p - (28, 34)) (by simp [HZ.good, z43]) (by simp [HZ.good, z43'])
      (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ck43
      (by
        rintro ⟨x, y⟩ h1 (⟨-, -, -, -, h2⟩ | h2)
        · exact h2 h1
        · simp only [HZ.mem, inZ, z43, z43'] at h1 h2; omega)
      (by simp [HZ.mem, inZ, z43, cell]) (by simp [HZ.mem, inZ, z43, cell]) hT hR
  · omega
  · exact Or.inl (meet_case (o := p - (43, 24)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck45)
  · omega
  · exact Or.inl (meet_case (o := p - (45, 24)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck47)
  · omega
  · exact Or.inl (meet_case (o := p - (47, 26)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck49)
  · omega
  · exact Or.inl (meet_case (o := p - (49, 28)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck51)
  · omega
  · exact Or.inl (meet_case (o := p - (53, 30)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck53)
  · omega
  · exact Or.inl (meet_case (o := p - (53, 32)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck55)
  · omega
  · exact Or.inl (meet_case (o := p - (64, 40)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck57)
  · omega
  · exact Or.inl (meet_case (o := p - (139, 118)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck59)
  · omega
  · exact Or.inr fun T hT hR => esc_case (o := p - (91, 69)) (by simp [HZ.good, z61]) (by simp [HZ.good, z61'])
      (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ck61
      (by
        rintro ⟨x, y⟩ h1 (⟨-, -, -, -, h2⟩ | h2)
        · exact h2 h1
        · simp only [HZ.mem, inZ, z61, z61'] at h1 h2; omega)
      (by simp [HZ.mem, inZ, z61, cell]) (by simp [HZ.mem, inZ, z61, cell]) hT hR
  · omega
  · exact Or.inr fun T hT hR => esc_case (o := p - (99, 77)) (by simp [HZ.good, z63]) (by simp [HZ.good, z63'])
      (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ck63
      (by
        rintro ⟨x, y⟩ h1 (⟨-, -, -, -, h2⟩ | h2)
        · exact h2 h1
        · simp only [HZ.mem, inZ, z63, z63'] at h1 h2; omega)
      (by simp [HZ.mem, inZ, z63, cell]) (by simp [HZ.mem, inZ, z63, cell]) hT hR
  · omega
  · exact Or.inl (meet_case (o := p - (73, 52)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck65)
  · omega
  · exact Or.inl (meet_case (o := p - (121, 100)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck67)
  · omega
  · exact Or.inl (meet_case (o := p - (152, 128)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck69)
  · omega
  · exact Or.inr fun T hT hR => esc_case (o := p - (28, 34)) (by simp [HZ.good, z71]) (by simp [HZ.good, z71'])
      (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ck71
      (by
        rintro ⟨x, y⟩ h1 (⟨-, -, -, -, h2⟩ | h2)
        · exact h2 h1
        · simp only [HZ.mem, inZ, z71, z71'] at h1 h2; omega)
      (by simp [HZ.mem, inZ, z71, cell]) (by simp [HZ.mem, inZ, z71, cell]) hT hR
  · omega
  · exact Or.inl (meet_case (o := p - (83, 62)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck73)
  · omega
  · exact Or.inl (meet_case (o := p - (82, 60)) (off _ _ _ _ rfl (by norm_num)) (offq e hy _ _ _ rfl (by decide)) ho hy ck75)
  · omega

def sw (s : Configuration) : Configuration := ⟨s.black, s.second, s.first⟩

lemma toggle_comm (B : Finset Cell) (a b : Cell) :
    toggle (toggle B a) b = toggle (toggle B b) a := by
  ext c; simp only [mem_toggle]; split_ifs <;> simp_all

lemma step_sw (s : Configuration) : step (sw s) = sw (step s) := by
  simp only [step, sw, toggle_comm s.black s.second.position]

lemma iter_sw (s : Configuration) (n : ℕ) : step^[n] (sw s) = sw (step^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, step_sw]

theorem equal_height (p q : Cell) (ho : Odd (p.1 - q.1).natAbs) (hy : p.2 = q.2)
    (hT : ∃ T : ℕ, 0 < T ∧ Returns p q T) : Claim p q := by
  obtain ⟨T, hT, hR⟩ := hT
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact (right_case ho hy h).resolve_right fun g => g T hT hR
  · rw [h] at ho; simp at ho
  · have ho' : Odd (q.1 - p.1).natAbs := by rwa [← Int.natAbs_neg, neg_sub]
    have hR' : Returns q p T := by
      obtain ⟨r1, r2⟩ := returns_first hR
      have e : step^[T] (initial q p) = sw (step^[T] (initial p q)) := iter_sw (initial p q) T
      change (step^[T] (initial q p)).black = ∅ ∧
        ((step^[T] (initial q p)).first = ⟨q, (0,1)⟩ ∧ (step^[T] (initial q p)).second = ⟨p, (0,1)⟩ ∨
         (step^[T] (initial q p)).first = ⟨p, (0,1)⟩ ∧ (step^[T] (initial q p)).second = ⟨q, (0,1)⟩)
      rw [e]
      refine ⟨r1, ?_⟩
      rcases r2 with r | r
      · exact Or.inl ⟨r.2, r.1⟩
      · exact Or.inr ⟨r.2, r.1⟩
    obtain ⟨m, hm⟩ := (right_case ho' hy.symm h).resolve_right fun g => g T hT hR'
    refine ⟨m, ?_⟩
    have e : step^[m] (initial p q) = sw (step^[m] (initial q p)) := iter_sw (initial q p) m
    rw [e, hm]; rfl

end OMA.Aux_mo_404618_equal_height

theorem OMA.solution : OMA.R_mo_404618_R1_H2_R1.H1 := by
  intro p q ho hy hT
  exact OMA.Aux_mo_404618_equal_height.equal_height p q ho hy hT
