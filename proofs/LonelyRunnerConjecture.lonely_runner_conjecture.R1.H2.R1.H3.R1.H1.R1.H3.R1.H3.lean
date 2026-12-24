import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# Eight lonely runners: prime sieve for p = 163, a1 in {13, 14, 15}

Step H3 of reduction
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H3.R1`:
for `p = 163` and every sorted residue tuple `a : Fin 7 → ℕ` with `a 0 = 1`, `13 ≤ a 1 ≤ 15`,
`a 6 ≤ 81`, and every lift `y : Fin 7 → ℕ` with `y i % 163 = a i`, one to five even entries,
and an entry divisible by `8`, there exists `s : ℕ` with `163 ≤ s * y i % (8 * 163) ≤ 7 * 163`
for all `i`.

Proof.
1. Level-163 hitting-set sieve (`checkLoop` / `loopLeaf`, checked by `decide +kernel`):
   For `t ∈ [21, 81]`, `1` is always lonely at `t / 163`, and each residue `a ∈ [13, 81]` has a
   61-bit mask `row (a - 13)` of good times. To verify all 5-multisets `{a2, ..., a6} ⊆ [a1, 81]`,
   a witness-guided hitting-set recursion branches on a time `t` good for the chosen residues:
   either all remaining residues are good at `t` (giving lonely time `8 * t`), or one lies in
   the bad set `badPackInc t` (at most 19 elements), which is added to the chosen set and removed
   from the domain for subsequent siblings. At depth 2, vectorized `zeroBits` checks the final
   residue in a single bignum operation. Out of all 42,031,787 tuples, only 12 fail at level 163.
2. Level-8*163 lifts for the 12 exceptional tuples (`allBeta4_ok`, `em41_ok`):
   With `s = 8 * α + 163 * β`, runner `y_i ≡ a_i (mod 163)`, `y_i ≡ c_i (mod 8)` is lonely when
   `(⌊8 (α a_i % 163) / 163⌋ + β c_i) % 8 ∈ [1, 6]` (`key_mod`). For 11 of the 12 tuples, every
   valid parity pattern is covered by 6 values of `α` with `β = 4`. For `[1, 13, 14, 27, 41, 54, 68]`,
   118 of the 119 parity patterns are covered by 10 values of `α` with `β = 4`, and the single
   remaining parity pattern (`em = 41`) is covered by 13 pairs `(α, β)` after normalizing `y 1 % 8 = 1`.
-/

namespace LR8_163

/- ## Kernel helpers and slot sums -/

/-- `force x f = f x`, forcing kernel reduction of `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- `slots B f n = ∑_{a < n} f a * 2^(B * a)`. -/
def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

theorem slotAt_eq_gen (B W n : ℕ) (hWB : W ≤ B) (rows : ℕ → ℕ) (hrow : ∀ a < n, rows a < 2 ^ W)
    (a : ℕ) (ha : a < n) :
    (slots B rows n >>> (B * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ B := fun a' ha' =>
    lt_of_lt_of_le (hrow a' ha') (Nat.pow_le_pow_right (by norm_num) hWB)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a ha)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _; have := hand a'; omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

/- ## Target property `Q`, permutation invariance, and sorting -/

def good (a t : ℕ) : Bool :=
  Nat.ble 163 (8 * (t * a % 163)) && Nat.ble (8 * (t * a % 163)) 1141

theorem good_iff {a t : ℕ} :
    good a t = true ↔ 163 ≤ 8 * (t * a % 163) ∧ 8 * (t * a % 163) ≤ 7 * 163 := by
  simp [good, Nat.ble_eq]

def Q (l : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % 163 = l.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 →
    (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, 163 ≤ s * y i % (8 * 163) ∧ s * y i % (8 * 163) ≤ 7 * 163

theorem Q_of_good {l : List ℕ} (hl : l.length = 7) (t : ℕ) (ht : ∀ x ∈ l, good x t = true) :
    Q l := by
  intro y hy _ _ _
  refine ⟨8 * t, fun i => ?_⟩
  have h1 : 8 * t * y i % (8 * 163) = 8 * (t * y i % 163) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : t * y i % 163 = t * l.getD i 0 % 163 := by
    rw [← hy i, Nat.mul_mod_mod]
  have hlt : (i : ℕ) < l.length := by rw [hl]; exact i.isLt
  have hget : l.getD i 0 = l[i.val]'hlt := List.getD_eq_getElem l 0 hlt
  have hmem : l.getD i 0 ∈ l := by rw [hget]; exact List.getElem_mem hlt
  obtain ⟨g1, g2⟩ := good_iff.mp (ht _ hmem)
  rw [h1, h2]
  exact ⟨g1, g2⟩

def swap01 (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun := Fin.cases 1 (Fin.cases 0 (fun k => k.succ.succ))
  invFun := Fin.cases 1 (Fin.cases 0 (fun k => k.succ.succ))
  left_inv i := by refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i <;> rfl
  right_inv i := by refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i <;> rfl

theorem perm_equiv : ∀ {l1 l2 : List ℕ}, l1.Perm l2 →
    ∃ e : Fin l1.length ≃ Fin l2.length, ∀ i : Fin l1.length, l1[i.val]'i.isLt = l2[(e i).val]'(e i).isLt := by
  intro l1 l2 hp
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (l1.length + 1) ≃ Fin (l2.length + 1) := {
      toFun := Fin.cases 0 (fun j => (e j).succ)
      invFun := Fin.cases 0 (fun j => (e.symm j).succ)
      left_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
    }
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [e'] using he j
  | swap x y l =>
    refine ⟨swap01 l.length, fun i => ?_⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i <;> rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, he1⟩ := ih1
    obtain ⟨e2, he2⟩ := ih2
    exact ⟨e1.trans e2, fun i => (he1 i).trans (he2 (e1 i))⟩

theorem Q_perm {l1 l2 : List ℕ} (hp : l1.Perm l2) (h1 : l1.length = 7) (hq : Q l2) : Q l1 := by
  have h2 : l2.length = 7 := hp.length_eq.symm.trans h1
  obtain ⟨e, he⟩ := perm_equiv hp
  let c1 : Fin 7 ≃ Fin l1.length := finCongr h1.symm
  let c2 : Fin l2.length ≃ Fin 7 := finCongr h2
  let e7 : Fin 7 ≃ Fin 7 := (c1.trans e).trans c2
  have he7 : ∀ i : Fin 7, l1.getD i 0 = l2.getD (e7 i) 0 := by
    intro i
    have hi1 : (i : ℕ) < l1.length := by rw [h1]; exact i.isLt
    have hi2 : ((e7 i : Fin 7) : ℕ) < l2.length := by rw [h2]; exact (e7 i).isLt
    rw [List.getD_eq_getElem l1 0 hi1, List.getD_eq_getElem l2 0 hi2]
    have hval1 : (c1 i).val = i.val := rfl
    have hval2 : (e7 i).val = (e (c1 i)).val := rfl
    simpa only [hval1, hval2] using he (c1 i)
  intro y hy hlo hhi h8
  let y' : Fin 7 → ℕ := fun j => y (e7.symm j)
  have hy' : ∀ j : Fin 7, y' j % 163 = l2.getD j 0 := by
    intro j
    simpa [y', Equiv.apply_symm_apply] using (hy (e7.symm j)).trans (he7 (e7.symm j))
  have hcard : (Finset.univ.filter (fun j : Fin 7 => 2 ∣ y' j)).card =
      (Finset.univ.filter (fun i : Fin 7 => 2 ∣ y i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e7.symm (fun _ => Iff.rfl))
  have h8' : ∃ j : Fin 7, 8 ∣ y' j := by
    obtain ⟨i, hi⟩ := h8
    exact ⟨e7 i, by simpa [y'] using hi⟩
  obtain ⟨s, hs⟩ := hq y' hy' (by omega) (by omega) h8'
  exact ⟨s, fun i => by simpa [y'] using hs (e7 i)⟩

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble x y then x :: y :: ys else y :: insertNat x ys

def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortList xs)

theorem insertNat_perm (x : ℕ) (l : List ℕ) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertNat
    cases Nat.ble x y
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem sortList_perm (l : List ℕ) : (sortList l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertNat_perm x _).trans (List.Perm.cons x ih)

def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listEq xs ys
  | _, _ => false

theorem listEq_eq : ∀ {l1 l2 : List ℕ}, listEq l1 l2 = true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp [listEq] at h ⊢
  | cons x xs ih =>
    intro l2 h
    cases l2 with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

/- ## Level `8 * 163` lifts for the 12 exceptional tuples -/

def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 6

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 6 := by
  simp [okv, Nat.ble_eq]

theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 8 = c % 8)
    (h : okv ((8 * (α * t % p) / p + β * c) % 8) = true) :
    p ≤ (8 * α + p * β) * y % (8 * p) ∧ (8 * α + p * β) * y % (8 * p) ≤ 7 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 8 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 8 * ρ % p := ⟨_, rfl⟩
  have h8ρ : 8 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 8 := ⟨_, rfl⟩
  have hβ : β * y % 8 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 8 = (j + m) % 8 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 8 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 8 := ⟨_, rfl⟩
  have hjmq : j + m = 8 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 8 * (β * y / 8) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (8 * α + p * β) * y = 8 * p * (α * y / p + β * y / 8 + q) + (p * r + f) := by
    calc (8 * α + p * β) * y = 8 * (α * y) + p * (β * y) := by ring
      _ = 8 * (p * (α * y / p) + ρ) + p * (8 * (β * y / 8) + m) := by rw [← hA, ← hB]
      _ = 8 * p * (α * y / p) + 8 * ρ + 8 * p * (β * y / 8) + p * m := by ring
      _ = 8 * p * (α * y / p) + (p * j + f) + 8 * p * (β * y / 8) + p * m := by rw [h8ρ]
      _ = 8 * p * (α * y / p) + 8 * p * (β * y / 8) + p * (j + m) + f := by ring
      _ = 8 * p * (α * y / p) + 8 * p * (β * y / 8) + p * (8 * q + r) + f := by rw [hjmq]
      _ = 8 * p * (α * y / p + β * y / 8 + q) + (p * r + f) := by ring
  have hr6 : p * r ≤ p * 6 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 8 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

def jv (t : List ℕ) (α i : ℕ) : ℕ :=
  8 * (α * t.getD i 0 % 163) / 163

def pop7 (em : ℕ) : ℕ :=
  (bif em.testBit 0 then 1 else 0) + (bif em.testBit 1 then 1 else 0) +
  (bif em.testBit 2 then 1 else 0) + (bif em.testBit 3 then 1 else 0) +
  (bif em.testBit 4 then 1 else 0) + (bif em.testBit 5 then 1 else 0) +
  (bif em.testBit 6 then 1 else 0)

theorem pop7_eq_card : ∀ em < 128,
    pop7 em = (Finset.univ.filter (fun i : Fin 7 => em.testBit i = true)).card := by
  decide +kernel

def checkBeta4 (t : List ℕ) (alphas : List ℕ) (skipEm : ℕ) : Bool :=
  (List.range 128).all fun em =>
    bif Nat.beq em skipEm || !(Nat.ble 1 (pop7 em) && Nat.ble (pop7 em) 5) then true
    else alphas.any fun α =>
      [0, 1, 2, 3, 4, 5, 6].all fun i =>
        okv ((jv t α i + (bif em.testBit i then 0 else 4)) % 8)

theorem beta4_sound {t alphas : List ℕ} {skipEm : ℕ}
    (hc : checkBeta4 t alphas skipEm = true)
    (y : Fin 7 → ℕ) (hy : ∀ i : Fin 7, y i % 163 = t.getD i 0)
    (hlo : 1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card)
    (hhi : (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5)
    (hne : slots 1 (fun i => if h : i < 7 then (if 2 ∣ y ⟨i, h⟩ then 1 else 0) else 0) 7 ≠ skipEm) :
    ∃ s : ℕ, ∀ i, 163 ≤ s * y i % (8 * 163) ∧ s * y i % (8 * 163) ≤ 7 * 163 := by
  let ef : ℕ → ℕ := fun i => if h : i < 7 then (if 2 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hef : ∀ a < 7, ef a < 2 ^ 1 := by
    intro a ha; simp only [ef, ha, dite_true]; split <;> norm_num
  set em := slots 1 ef 7 with hem
  have hem128 : em < 128 := by simpa using slots_lt hef
  have hbit : ∀ i : Fin 7, em.testBit i = decide (2 ∣ y i) := by
    intro i
    have := testBit_slots hef (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hem, this]
    simp only [ef, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 7 => em.testBit i = true)).card =
      (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hpop : pop7 em = (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
    rw [pop7_eq_card em hem128, hcard]
  rw [checkBeta4, List.all_eq_true] at hc
  have hem_ok := hc em (List.mem_range.mpr hem128)
  have hskip : Nat.beq em skipEm = false := by
    cases h : Nat.beq em skipEm
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne
  have hrange : (Nat.ble 1 (pop7 em) && Nat.ble (pop7 em) 5) = true := by
    simp [Nat.ble_eq]; omega
  rw [hskip, hrange] at hem_ok
  simp only [Bool.not_true, Bool.false_or, cond_false, List.any_eq_true] at hem_ok
  obtain ⟨α, _, hall⟩ := hem_ok
  rw [List.all_eq_true] at hall
  refine ⟨8 * α + 163 * 4, fun i => ?_⟩
  have hi_mem : (i : ℕ) ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ) := by
    fin_cases i <;> simp
  have hok := hall i hi_mem
  have h4 : (jv t α i + 4 * (y i % 8)) % 8 =
      (jv t α i + (bif em.testBit i then 0 else 4)) % 8 := by
    rw [hbit i]
    by_cases h2 : 2 ∣ y i
    · simp only [h2, decide_true, cond_true]
      obtain ⟨k, hk⟩ := h2
      omega
    · simp only [h2, decide_false, cond_false]
      have : y i % 2 = 1 := by omega
      omega
  apply key_mod 163 α 4 (y i) (t.getD i 0) (y i % 8) (by norm_num)
  · rw [← hy i, Nat.mod_mod]
  · rw [Nat.mod_mod]
  · rw [jv] at h4 hok
    rw [h4]
    exact hok

theorem Q_of_beta4_all {t alphas : List ℕ} (hc : checkBeta4 t alphas 128 = true) : Q t := by
  intro y hy hlo hhi _
  refine beta4_sound hc y hy hlo hhi ?_
  have hef : ∀ a < 7, (if h : a < 7 then (if 2 ∣ y ⟨a, h⟩ then 1 else 0) else 0) < 2 ^ 1 := by
    intro a ha; simp only [ha, dite_true]; split <;> norm_num
  have hlt : slots 1 (fun a => if h : a < 7 then (if 2 ∣ y ⟨a, h⟩ then 1 else 0) else 0) 7 < 128 := by
    simpa using slots_lt hef
  omega

def t1 : List ℕ := [1, 13, 14, 27, 41, 54, 68]

def pairs1 : List (ℕ × ℕ) := [
  (22, 6), (64, 6), (63, 3), (26, 6), (62, 7), (24, 2),
  (1, 3), (70, 5), (25, 2), (38, 3), (1, 1), (4, 3), (1, 6)
]

def jTable1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  pairs1.map fun (α, β) =>
    (β, jv t1 α 0, jv t1 α 1, jv t1 α 2, jv t1 α 3, jv t1 α 4, jv t1 α 5, jv t1 α 6)

def checkEm41 : Bool :=
  let tbl := jTable1
  (List.range 4).all fun d0 =>
  (List.range 4).all fun d2 =>
  (List.range 4).all fun d3 =>
  (List.range 4).all fun d4 =>
  (List.range 4).all fun d5 =>
  (List.range 4).all fun d6 =>
    bif !(Nat.beq d0 0 || Nat.beq d3 0 || Nat.beq d5 0) then true
    else
      tbl.any fun (β, j0, j1, j2, j3, j4, j5, j6) =>
        okv ((j0 + β * (2 * d0)) % 8) &&
        okv ((j1 + β * 1) % 8) &&
        okv ((j2 + β * (2 * d2 + 1)) % 8) &&
        okv ((j3 + β * (2 * d3)) % 8) &&
        okv ((j4 + β * (2 * d4 + 1)) % 8) &&
        okv ((j5 + β * (2 * d5)) % 8) &&
        okv ((j6 + β * (2 * d6 + 1)) % 8)

theorem em41_ok : checkEm41 = true := by decide +kernel

theorem Q_t1 (hc : checkBeta4 t1 [2, 4, 67, 21, 61, 22, 28, 23, 26, 31] 41 = true) : Q t1 := by
  intro y hy hlo hhi h8
  let ef : ℕ → ℕ := fun i => if h : i < 7 then (if 2 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  by_cases hem : slots 1 ef 7 = 41
  · have hef : ∀ a < 7, ef a < 2 ^ 1 := by
      intro a ha; simp only [ef, ha, dite_true]; split <;> norm_num
    have hbit : ∀ i : Fin 7, (41 : ℕ).testBit i = decide (2 ∣ y i) := by
      intro i
      have := testBit_slots hef (a := i) (r := 0) i.isLt Nat.zero_lt_one
      rw [Nat.one_mul, Nat.add_zero, hem] at this
      rw [this]; simp only [ef, i.isLt, dite_true, Fin.eta]; split <;> simp [*]
    have he0 : 2 ∣ y 0 := of_decide_eq_true ((hbit 0).symm.trans (by decide))
    have ho1 : ¬ 2 ∣ y 1 := of_decide_eq_false ((hbit 1).symm.trans (by decide))
    have ho2 : ¬ 2 ∣ y 2 := of_decide_eq_false ((hbit 2).symm.trans (by decide))
    have he3 : 2 ∣ y 3 := of_decide_eq_true ((hbit 3).symm.trans (by decide))
    have ho4 : ¬ 2 ∣ y 4 := of_decide_eq_false ((hbit 4).symm.trans (by decide))
    have he5 : 2 ∣ y 5 := of_decide_eq_true ((hbit 5).symm.trans (by decide))
    have ho6 : ¬ 2 ∣ y 6 := of_decide_eq_false ((hbit 6).symm.trans (by decide))
    set u := y 1 % 8
    have hu_odd : u % 2 = 1 := by omega
    have hu_sq : u * u % 8 = 1 := by
      have : u < 8 := Nat.mod_lt _ (by norm_num)
      interval_cases u <;> omega
    let c' : Fin 7 → ℕ := fun i => u * (y i % 8) % 8
    have hc'1 : c' 1 = 1 := hu_sq
    have hc'_mod2 : ∀ i : Fin 7, c' i % 2 = y i % 2 := by
      intro i
      simp only [c']
      rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 8 by norm_num), Nat.mul_mod, hu_odd, Nat.one_mul,
        Nat.mod_mod, Nat.mod_mod_of_dvd _ (show 2 ∣ 8 by norm_num)]
    have hc'_even : ∀ i : Fin 7, 2 ∣ y i → c' i % 2 = 0 := by
      intro i hi; rw [hc'_mod2 i]; exact Nat.mod_eq_zero_of_dvd hi
    have hc'_odd : ∀ i : Fin 7, ¬ 2 ∣ y i → c' i % 2 = 1 := by
      intro i hi; rw [hc'_mod2 i]; omega
    have hc'_lt : ∀ i : Fin 7, c' i < 8 := fun i => Nat.mod_lt _ (by norm_num)
    set d0 := c' 0 / 2
    set d2 := c' 2 / 2
    set d3 := c' 3 / 2
    set d4 := c' 4 / 2
    set d5 := c' 5 / 2
    set d6 := c' 6 / 2
    have hd0 : d0 < 4 := by have := hc'_lt 0; omega
    have hd2 : d2 < 4 := by have := hc'_lt 2; omega
    have hd3 : d3 < 4 := by have := hc'_lt 3; omega
    have hd4 : d4 < 4 := by have := hc'_lt 4; omega
    have hd5 : d5 < 4 := by have := hc'_lt 5; omega
    have hd6 : d6 < 4 := by have := hc'_lt 6; omega
    have hzero : d0 = 0 ∨ d3 = 0 ∨ d5 = 0 := by
      obtain ⟨i, hi⟩ := h8
      fin_cases i
      · dsimp only at hi; left; show c' 0 / 2 = 0
        have h0 : y 0 % 8 = 0 := Nat.mod_eq_zero_of_dvd hi; simp only [c', h0, Nat.mul_zero, Nat.zero_mod]
      · dsimp only at hi; exfalso; exact ho1 (dvd_trans (by norm_num : 2 ∣ 8) hi)
      · dsimp only at hi; exfalso; exact ho2 (dvd_trans (by norm_num : 2 ∣ 8) hi)
      · dsimp only at hi; right; left; show c' 3 / 2 = 0
        have h3 : y 3 % 8 = 0 := Nat.mod_eq_zero_of_dvd hi; simp only [c', h3, Nat.mul_zero, Nat.zero_mod]
      · dsimp only at hi; exfalso; exact ho4 (dvd_trans (by norm_num : 2 ∣ 8) hi)
      · dsimp only at hi; right; right; show c' 5 / 2 = 0
        have h5 : y 5 % 8 = 0 := Nat.mod_eq_zero_of_dvd hi; simp only [c', h5, Nat.mul_zero, Nat.zero_mod]
      · dsimp only at hi; exfalso; exact ho6 (dvd_trans (by norm_num : 2 ∣ 8) hi)
    have hcheck := em41_ok
    simp only [checkEm41, List.all_eq_true, List.mem_range] at hcheck
    have hinst := hcheck d0 hd0 d2 hd2 d3 hd3 d4 hd4 d5 hd5 d6 hd6
    have hz_bool : (Nat.beq d0 0 || Nat.beq d3 0 || Nat.beq d5 0) = true := by
      rcases hzero with h | h | h <;> simp [h]
    rw [hz_bool] at hinst
    simp only [Bool.not_true, cond_false, List.any_eq_true] at hinst
    obtain ⟨entry, hmem, hok⟩ := hinst
    rw [jTable1, List.mem_map] at hmem
    obtain ⟨⟨α, β⟩, _, rfl⟩ := hmem
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    refine ⟨8 * α + 163 * (β * u % 8), fun i => ?_⟩
    have hcong : (jv t1 α i + (β * u % 8) * (y i % 8)) % 8 = (jv t1 α i + β * c' i) % 8 := by
      have e1 : (β * u % 8) * (y i % 8) ≡ β * u * (y i % 8) [MOD 8] :=
        Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
      have e2 : β * c' i ≡ β * (u * (y i % 8)) [MOD 8] :=
        Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      have e3 : (β * u % 8) * (y i % 8) ≡ β * c' i [MOD 8] := by
        refine e1.trans ?_; rw [Nat.mul_assoc]; exact e2.symm
      exact Nat.ModEq.add_left _ e3
    apply key_mod 163 α (β * u % 8) (y i) (t1.getD i 0) (y i % 8) (by norm_num)
    · rw [← hy i, Nat.mod_mod]
    · rw [Nat.mod_mod]
    · change okv ((jv t1 α i + (β * u % 8) * (y i % 8)) % 8) = true
      rw [hcong]
      fin_cases i
      · change okv ((jv t1 α 0 + β * c' 0) % 8) = true
        have := hc'_even 0 he0; rwa [show c' 0 = 2 * d0 by omega]
      · change okv ((jv t1 α 1 + β * c' 1) % 8) = true
        rwa [hc'1]
      · change okv ((jv t1 α 2 + β * c' 2) % 8) = true
        have := hc'_odd 2 ho2; rwa [show c' 2 = 2 * d2 + 1 by omega]
      · change okv ((jv t1 α 3 + β * c' 3) % 8) = true
        have := hc'_even 3 he3; rwa [show c' 3 = 2 * d3 by omega]
      · change okv ((jv t1 α 4 + β * c' 4) % 8) = true
        have := hc'_odd 4 ho4; rwa [show c' 4 = 2 * d4 + 1 by omega]
      · change okv ((jv t1 α 5 + β * c' 5) % 8) = true
        have := hc'_even 5 he5; rwa [show c' 5 = 2 * d5 by omega]
      · change okv ((jv t1 α 6 + β * c' 6) % 8) = true
        have := hc'_odd 6 ho6; rwa [show c' 6 = 2 * d6 + 1 by omega]
  · exact beta4_sound hc y hy hlo hhi hem

def bad12 : List (List ℕ) := [
  [1, 13, 14, 15, 16, 29, 67],
  [1, 13, 14, 27, 41, 54, 68],
  [1, 13, 24, 25, 49, 73, 74],
  [1, 13, 27, 40, 53, 66, 70],
  [1, 14, 15, 29, 43, 44, 79],
  [1, 14, 31, 51, 59, 73, 76],
  [1, 15, 17, 32, 34, 65, 66],
  [1, 15, 23, 34, 38, 53, 72],
  [1, 15, 24, 25, 26, 27, 51],
  [1, 15, 24, 46, 47, 50, 70],
  [1, 15, 34, 63, 64, 65, 66],
  [1, 15, 38, 39, 40, 41, 42]
]

def bad12Beta4 : List (List ℕ × List ℕ × ℕ) := [
  ([1, 13, 14, 15, 16, 29, 67], [2, 58, 29, 33, 28, 37], 128),
  ([1, 13, 14, 27, 41, 54, 68], [2, 4, 67, 21, 61, 22, 28, 23, 26, 31], 41),
  ([1, 13, 24, 25, 49, 73, 74], [60, 15, 22, 25, 32, 29], 128),
  ([1, 13, 27, 40, 53, 66, 70], [40, 23, 29, 2, 22, 26], 128),
  ([1, 14, 15, 29, 43, 44, 79], [45, 14, 31, 69, 41, 42], 128),
  ([1, 14, 31, 51, 59, 73, 76], [23, 25, 4, 41, 42, 29], 128),
  ([1, 15, 17, 32, 34, 65, 66], [35, 51, 3, 54, 27, 28], 128),
  ([1, 15, 23, 34, 38, 53, 72], [30, 40, 20, 23, 27, 29], 128),
  ([1, 15, 24, 25, 26, 27, 51], [2, 25, 34, 35, 24, 33], 128),
  ([1, 15, 24, 46, 47, 50, 70], [25, 45, 9, 40, 30, 22], 128),
  ([1, 15, 34, 63, 64, 65, 66], [3, 51, 42, 63, 24, 21], 128),
  ([1, 15, 38, 39, 40, 41, 42], [3, 57, 35, 25, 40, 22], 128)
]

theorem allBeta4_ok : bad12Beta4.all (fun x => checkBeta4 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

theorem Q_of_mem_bad12 : ∀ b ∈ bad12, Q b := by
  have hall := allBeta4_ok
  simp only [bad12Beta4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hall
  intro b hb
  simp only [bad12, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q_of_beta4_all h0
  · exact Q_t1 h1
  · exact Q_of_beta4_all h2
  · exact Q_of_beta4_all h3
  · exact Q_of_beta4_all h4
  · exact Q_of_beta4_all h5
  · exact Q_of_beta4_all h6
  · exact Q_of_beta4_all h7
  · exact Q_of_beta4_all h8
  · exact Q_of_beta4_all h9
  · exact Q_of_beta4_all h10
  · exact Q_of_beta4_all h11

def isBad12 (l : List ℕ) : Bool := bad12.any (fun b => listEq (sortList l) b)

theorem Q_of_isBad12 {l : List ℕ} (hl : l.length = 7) (h : isBad12 l = true) : Q l := by
  rw [isBad12, List.any_eq_true] at h
  obtain ⟨b, hb, heq⟩ := h
  have hsb : sortList l = b := listEq_eq heq
  have hp : l.Perm b := by rw [← hsb]; exact (sortList_perm l).symm
  exact Q_perm hp hl (Q_of_mem_bad12 b hb)

/- ## Level-163 hitting-set sieve -/

def row (ai : ℕ) : ℕ :=
  slots 1 (fun ti => bif good (ai + 13) (ti + 21) then 1 else 0) 61

theorem row_lt (ai : ℕ) : row ai < 2 ^ 61 := by
  have := slots_lt (B := 1) (f := fun ti => bif good (ai + 13) (ti + 21) then 1 else 0) (n := 61)
    (fun ti _ => by cases good (ai + 13) (ti + 21) <;> simp)
  simpa [row] using this

theorem testBit_row {ai ti : ℕ} (hti : ti < 61) :
    (row ai).testBit ti = good (ai + 13) (ti + 21) := by
  have := testBit_slots (B := 1) (f := fun ti => bif good (ai + 13) (ti + 21) then 1 else 0)
    (n := 61) (fun ti _ => by cases good (ai + 13) (ti + 21) <;> simp) hti Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good (ai + 13) (ti + 21) <;> simp

def TB : ℕ := slots 62 row 69
def RR : ℕ := slots 62 (fun _ => 1) 69
def OO : ℕ := slots 62 (fun _ => 2 ^ 61 - 1) 69
def GG : ℕ := slots 62 (fun _ => 2 ^ 61) 69

theorem rowAt_eq (ai : ℕ) (hai : ai < 69) : (TB >>> (62 * ai)) &&& (2 ^ 61 - 1) = row ai :=
  slotAt_eq_gen 62 61 69 (by omega) row (fun a _ => row_lt a) ai hai

theorem testBit_zeroBits (m ai : ℕ) (hm : m < 2 ^ 61) (hai : ai < 69) :
    (zeroBits TB RR OO GG m).testBit (62 * ai + 61) = decide (m &&& row ai = 0) :=
  testBit_zeroBits_gen 61 69 m row row_lt hm ai hai

def badPackAux (ti : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, ai, acc =>
    bif good (ai + 13) (ti + 21) then badPackAux ti n (ai - 1) acc
    else badPackAux ti n (ai - 1) (acc * 128 + (ai + 1))

def badPackInc (ti : ℕ) : ℕ := badPackAux ti 69 68 0

def BL : ℕ := slots 140 badPackInc 61

def memBadPack : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, l, ai =>
    bif Nat.beq l 0 then false
    else bif Nat.beq ((l % 128) - 1) ai then true
    else memBadPack fuel (l / 128) ai

def validBadPack : ℕ → ℕ → Bool
  | 0, l => Nat.beq l 0
  | fuel + 1, l =>
    bif Nat.beq l 0 then true
    else Nat.ble 1 (l % 128) && Nat.ble (l % 128) 69 && validBadPack fuel (l / 128)

def checkBadPackAll : Bool :=
  (List.range 61).all fun ti =>
    force (badPackInc ti) fun bp =>
      Nat.ble bp (2 ^ 140 - 1) && validBadPack 19 bp &&
      (List.range 69).all fun ai =>
        bif good (ai + 13) (ti + 21) then true else memBadPack 19 bp ai

theorem badPackAll_ok : checkBadPackAll = true := by decide +kernel

theorem badPack_lt : ∀ ti < 61, badPackInc ti < 2 ^ 140 := by
  intro ti hti
  have h := badPackAll_ok
  simp only [checkBadPackAll, List.all_eq_true, List.mem_range, force_eq, Bool.and_eq_true,
    Nat.ble_eq] at h
  exact Nat.lt_of_le_pred (Nat.two_pow_pos 140) (h ti hti).1.1

theorem badPack_valid : ∀ ti < 61, validBadPack 19 (badPackInc ti) = true := by
  intro ti hti
  have h := badPackAll_ok
  simp only [checkBadPackAll, List.all_eq_true, List.mem_range, force_eq, Bool.and_eq_true] at h
  exact (h ti hti).1.2

theorem badPack_complete : ∀ ti < 61, ∀ ai < 69,
    good (ai + 13) (ti + 21) = false → memBadPack 19 (badPackInc ti) ai = true := by
  intro ti hti ai hai hg
  have h := badPackAll_ok
  simp only [checkBadPackAll, List.all_eq_true, List.mem_range, force_eq, Bool.and_eq_true] at h
  have h1 := (h ti hti).2 ai hai
  rwa [hg, cond_false] at h1

theorem good_one : ∀ ti < 61, good 1 (ti + 21) = true := by decide +kernel

theorem badAt_eq (ti : ℕ) (hti : ti < 61) :
    (BL >>> (140 * ti)) &&& (2 ^ 140 - 1) = badPackInc ti :=
  slotAt_eq_gen 140 140 61 (le_refl _) badPackInc badPack_lt ti hti

structure WState where
  cur : ℕ
  rest : List ℕ

def popWit (st : WState) : Option (ℕ × WState) :=
  bif Nat.ble st.cur 1 then
    match st.rest with
    | [] => none
    | w :: ws =>
      force (w % 64) fun t =>
      force (w / 64) fun c =>
      some (t, ⟨c, ws⟩)
  else
    force (st.cur % 64) fun t =>
    force (st.cur / 64) fun c =>
    some (t, ⟨c, st.rest⟩)

def checkBadK (K : ℕ) (chosen6 : List ℕ) : Bool :=
  (List.range 69).all fun ai =>
    bif K.testBit (62 * ai + 61) then isBad12 ((ai + 13) :: chosen6)
    else true

theorem checkBadK_sound {K : ℕ} {chosen6 : List ℕ} (hl : chosen6.length = 6)
    (hc : checkBadK K chosen6 = true) {ai : ℕ} (hai : ai < 69)
    (hb : K.testBit (62 * ai + 61) = true) : Q ((ai + 13) :: chosen6) := by
  rw [checkBadK, List.all_eq_true] at hc
  have h1 := hc ai (List.mem_range.mpr hai)
  rw [hb, cond_true] at h1
  exact Q_of_isBad12 (by simp [hl]) h1

def loopLeaf (T R O G M61 m D69 Dg : ℕ) (chosen5 : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, l =>
    bif Nat.beq l 0 then true
    else
      force ((l % 128) - 1) fun b =>
      force (l / 128) fun l' =>
      bif D69.testBit b then
        force (m &&& ((T >>> (62 * b)) &&& M61)) fun m' =>
        force (zeroBits T R O G m' &&& Dg) fun K =>
        bif Nat.beq K 0 then loopLeaf T R O G M61 m D69 Dg chosen5 fuel l'
        else bif checkBadK K ((b + 13) :: chosen5) then
          loopLeaf T R O G M61 m D69 Dg chosen5 fuel l'
        else false
      else
        loopLeaf T R O G M61 m D69 Dg chosen5 fuel l'

def loopBad (step : ℕ → ℕ → ℕ → WState → Option WState) :
    ℕ → ℕ → ℕ → ℕ → WState → Option WState
  | 0, _, _, _, s => some s
  | fuel + 1, l, curD69, curDg, s =>
    bif Nat.beq l 0 then some s
    else
      force ((l % 128) - 1) fun b =>
      force (l / 128) fun l' =>
      bif curD69.testBit b then
        match step b curD69 curDg s with
        | none => none
        | some s' =>
          force (curD69 ^^^ (2 ^ b)) fun curD69' =>
          force (curDg ^^^ (2 ^ (62 * b + 61))) fun curDg' =>
          loopBad step fuel l' curD69' curDg' s'
      else
        loopBad step fuel l' curD69 curDg s

def checkLoop (T R O G Btbl M61 MBL : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → WState → Option WState
  | 0, chosen, m, D69, Dg, st =>
    match popWit st with
    | none => none
    | some (t, st1) =>
      bif Nat.ble t 60 && m.testBit t then
        force ((Btbl >>> (140 * t)) &&& MBL) fun lst =>
        bif loopLeaf T R O G M61 m D69 Dg chosen 19 lst then some st1 else none
      else none
  | k + 1, chosen, m, D69, Dg, st =>
    match popWit st with
    | none => none
    | some (t, st1) =>
      bif Nat.ble t 60 && m.testBit t then
        force ((Btbl >>> (140 * t)) &&& MBL) fun lst =>
        loopBad (fun b curD69 curDg s =>
          force (m &&& ((T >>> (62 * b)) &&& M61)) fun m' =>
          checkLoop T R O G Btbl M61 MBL k ((b + 13) :: chosen) m' curD69 curDg s)
          19 lst D69 Dg st1
      else none

def D69Init (a1 : ℕ) : ℕ := slots 1 (fun ai => bif Nat.ble (a1 - 13) ai then 1 else 0) 69
def DgInit (a1 : ℕ) : ℕ := slots 62 (fun ai => bif Nat.ble (a1 - 13) ai then 2 ^ 61 else 0) 69

def runCheck (a1 : ℕ) (ws : List ℕ) : Bool :=
  force TB fun T =>
  force RR fun R =>
  force OO fun O =>
  force GG fun G =>
  force BL fun Btbl =>
  force (2 ^ 61 - 1) fun M61 =>
  force (2 ^ 140 - 1) fun MBL =>
  force ((T >>> (62 * (a1 - 13))) &&& M61) fun m0 =>
  force (D69Init a1) fun D69 =>
  force (DgInit a1) fun Dg =>
  (checkLoop T R O G Btbl M61 MBL 3 [1, a1] m0 D69 Dg ⟨0, ws⟩).isSome

/- ## Soundness of the hitting-set checker -/

def AllGood (chosen : List ℕ) (k : ℕ) (D69 : ℕ) : Prop :=
  ∀ extra : List ℕ, extra.length = k →
    (∀ x ∈ extra, 13 ≤ x ∧ x ≤ 81 ∧ D69.testBit (x - 13) = true) →
    Q (chosen ++ extra)

def DomSync (D69 Dg : ℕ) : Prop :=
  ∀ ai < 69, Dg.testBit (62 * ai + 61) = D69.testBit ai

def MaskOK (chosen : List ℕ) (m : ℕ) : Prop :=
  m < 2 ^ 61 ∧ ∀ ti < 61, m.testBit ti = true → ∀ c ∈ chosen, good c (ti + 21) = true

theorem DomSync_xor {D69 Dg b : ℕ} (hs : DomSync D69 Dg) :
    DomSync (D69 ^^^ (2 ^ b)) (Dg ^^^ (2 ^ (62 * b + 61))) := by
  intro ai hai
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow, hs ai hai]
  simp

theorem MaskOK_and {chosen : List ℕ} {m b : ℕ} (hm : MaskOK chosen m) :
    MaskOK ((b + 13) :: chosen) (m &&& row b) := by
  refine ⟨Nat.and_lt_two_pow _ (row_lt b), fun ti hti hbit c hc => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_row hti] at hbit
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hbit.2
  · exact hm.2 ti hti hbit.1 c hc

theorem Q_of_and_ne_zero {chosen : List ℕ} {m b1 b2 : ℕ} (hl : chosen.length = 5)
    (hm : MaskOK chosen m) (hne : (m &&& row b1) &&& row b2 ≠ 0) :
    Q ((b2 + 13) :: (b1 + 13) :: chosen) := by
  obtain ⟨ti, hti⟩ := Nat.exists_testBit_of_ne_zero hne
  have hlt : ti < 61 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt b2)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hti
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hlt] at hti
  refine Q_of_good (by simp [hl]) (ti + 21) (fun c hc => ?_)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hti.2
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hti.1.2
    · exact hm.2 ti hlt hti.1.1 c hc

theorem loopLeaf_sound {chosen5 : List ℕ} {m D69 Dg : ℕ} (hl : chosen5.length = 5)
    (hm : MaskOK chosen5 m) (hs : DomSync D69 Dg) :
    ∀ fuel l, loopLeaf TB RR OO GG (2 ^ 61 - 1) m D69 Dg chosen5 fuel l = true →
      validBadPack fuel l = true →
      ∀ b y, b < 69 → y < 69 → D69.testBit b = true → D69.testBit y = true →
        memBadPack fuel l b = true → Q ((y + 13) :: (b + 13) :: chosen5) := by
  intro fuel
  induction fuel with
  | zero => intro l _ _ b y _ _ _ _ hmem; simp [memBadPack] at hmem
  | succ fuel ih =>
    intro l hloop hval b y hb hy hDb hDy hmem
    unfold loopLeaf at hloop
    unfold validBadPack at hval
    unfold memBadPack at hmem
    cases hl0 : Nat.beq l 0
    · rw [hl0, cond_false] at hloop hval hmem
      simp only [force_eq] at hloop
      simp only [Bool.and_eq_true, Nat.ble_eq] at hval
      set b0 := l % 128 - 1
      have hb0 : b0 < 69 := by omega
      cases hbeq : Nat.beq b0 b
      · rw [hbeq, cond_false] at hmem
        cases hDb0 : D69.testBit b0
        · rw [hDb0, cond_false] at hloop
          exact ih (l / 128) hloop hval.2 b y hb hy hDb hDy hmem
        · rw [hDb0, cond_true] at hloop
          cases hK0 : Nat.beq (zeroBits TB RR OO GG (m &&& ((TB >>> (62 * b0)) &&& (2 ^ 61 - 1))) &&& Dg) 0
          · rw [hK0, cond_false] at hloop
            cases hcb : checkBadK (zeroBits TB RR OO GG (m &&& ((TB >>> (62 * b0)) &&& (2 ^ 61 - 1))) &&& Dg) ((b0 + 13) :: chosen5)
            · rw [hcb, cond_false] at hloop; simp at hloop
            · rw [hcb, cond_true] at hloop
              exact ih (l / 128) hloop hval.2 b y hb hy hDb hDy hmem
          · rw [hK0, cond_true] at hloop
            exact ih (l / 128) hloop hval.2 b y hb hy hDb hDy hmem
      · have hbb0 : b0 = b := Nat.eq_of_beq_eq_true hbeq
        subst hbb0
        rw [hDb, cond_true, rowAt_eq b0 hb0] at hloop
        set m' := m &&& row b0
        have hm' : m' < 2 ^ 61 := Nat.and_lt_two_pow _ (row_lt b0)
        set K := zeroBits TB RR OO GG m' &&& Dg
        have hKbit : K.testBit (62 * y + 61) = decide (m' &&& row y = 0) := by
          rw [Nat.testBit_and, testBit_zeroBits m' y hm' hy, hs y hy, hDy, Bool.and_true]
        cases hK0 : Nat.beq K 0
        · rw [hK0, cond_false] at hloop
          cases hcb : checkBadK K ((b0 + 13) :: chosen5)
          · rw [hcb, cond_false] at hloop; simp at hloop
          · cases hbit : K.testBit (62 * y + 61)
            · rw [hKbit] at hbit
              exact Q_of_and_ne_zero hl hm (of_decide_eq_false hbit)
            · exact checkBadK_sound (by simp [hl]) hcb hy hbit
        · have hKz : K = 0 := Nat.eq_of_beq_eq_true hK0
          have hbit : K.testBit (62 * y + 61) = false := by rw [hKz]; simp
          rw [hKbit] at hbit
          exact Q_of_and_ne_zero hl hm (of_decide_eq_false hbit)
    · rw [hl0, cond_true] at hmem; simp at hmem

theorem loopBad_sound {step : ℕ → ℕ → ℕ → WState → Option WState} {P : ℕ → ℕ → Prop}
    (hstep : ∀ b D69 Dg s s', b < 69 → D69.testBit b = true → DomSync D69 Dg →
      step b D69 Dg s = some s' → P b D69) :
    ∀ fuel l D69 Dg s s', loopBad step fuel l D69 Dg s = some s' →
      validBadPack fuel l = true → DomSync D69 Dg →
      ∀ extra : List ℕ, (∀ x ∈ extra, 13 ≤ x ∧ x ≤ 81 ∧ D69.testBit (x - 13) = true) →
        (∃ x ∈ extra, memBadPack fuel l (x - 13) = true) →
        ∃ b D69', b < 69 ∧ b + 13 ∈ extra ∧
          (∀ x ∈ extra, D69'.testBit (x - 13) = true) ∧ P b D69' := by
  intro fuel
  induction fuel with
  | zero => intro l _ _ _ _ _ _ _ _ _ ⟨_, _, h⟩; simp [memBadPack] at h
  | succ fuel ih =>
    intro l D69 Dg s s' hloop hval hsync extra hex ⟨x0, hx0, hmem⟩
    unfold loopBad at hloop
    unfold validBadPack at hval
    unfold memBadPack at hmem
    cases hl0 : Nat.beq l 0
    · rw [hl0, cond_false] at hloop hval hmem
      simp only [force_eq] at hloop
      simp only [Bool.and_eq_true, Nat.ble_eq] at hval
      set b0 := l % 128 - 1
      have hb0 : b0 < 69 := by omega
      by_cases hbin : b0 + 13 ∈ extra
      · have hDb0 : D69.testBit b0 = true := by
          have := (hex (b0 + 13) hbin).2.2
          simpa using this
        rw [hDb0, cond_true] at hloop
        rcases hs1 : step b0 D69 Dg s with _ | s1
        · rw [hs1] at hloop; simp at hloop
        · exact ⟨b0, D69, hb0, hbin, fun x hx => (hex x hx).2.2,
            hstep b0 D69 Dg s s1 hb0 hDb0 hsync hs1⟩
      · have hne : ∀ x ∈ extra, x - 13 ≠ b0 := by
          intro x hx heq
          have hx13 := (hex x hx).1
          exact hbin (by rwa [show b0 + 13 = x by omega])
        have hx0ne : Nat.beq b0 (x0 - 13) = false := by
          cases h : Nat.beq b0 (x0 - 13)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h).symm (hne x0 hx0)
        rw [hx0ne, cond_false] at hmem
        cases hDb0 : D69.testBit b0
        · rw [hDb0, cond_false] at hloop
          exact ih (l / 128) D69 Dg s s' hloop hval.2 hsync extra hex ⟨x0, hx0, hmem⟩
        · rw [hDb0, cond_true] at hloop
          rcases hs1 : step b0 D69 Dg s with _ | s1
          · rw [hs1] at hloop; simp at hloop
          · rw [hs1] at hloop
            refine ih (l / 128) (D69 ^^^ 2 ^ b0) (Dg ^^^ 2 ^ (62 * b0 + 61)) s1 s' hloop hval.2
              (DomSync_xor hsync) extra (fun x hx => ?_) ⟨x0, hx0, hmem⟩
            refine ⟨(hex x hx).1, (hex x hx).2.1, ?_⟩
            rw [Nat.testBit_xor, Nat.testBit_two_pow, (hex x hx).2.2]
            have : b0 ≠ x - 13 := Ne.symm (hne x hx)
            simp [this]
    · rw [hl0, cond_true] at hmem; simp at hmem

theorem checkLoop_sound : ∀ k chosen m D69 Dg st st',
    chosen.length + (k + 2) = 7 → MaskOK chosen m → DomSync D69 Dg →
    checkLoop TB RR OO GG BL (2 ^ 61 - 1) (2 ^ 140 - 1) k chosen m D69 Dg st = some st' →
    AllGood chosen (k + 2) D69 := by
  intro k
  induction k with
  | zero =>
    intro chosen m D69 Dg st st' hlen hm hsync hchk
    unfold checkLoop at hchk
    rcases hpop : popWit st with _ | ⟨t, st1⟩
    · rw [hpop] at hchk; dsimp only at hchk; cases hchk
    · rw [hpop] at hchk; dsimp only at hchk
      cases hcond : (Nat.ble t 60 && m.testBit t)
      · rw [hcond, cond_false] at hchk; cases hchk
      · rw [hcond, cond_true] at hchk
        simp only [force_eq] at hchk
        rw [Bool.and_eq_true, Nat.ble_eq] at hcond
        have ht61 : t < 61 := by omega
        rw [badAt_eq t ht61] at hchk
        cases hleaf : loopLeaf TB RR OO GG (2 ^ 61 - 1) m D69 Dg chosen 19 (badPackInc t)
        · rw [hleaf, cond_false] at hchk; simp at hchk
        · intro extra hexlen hex
          rcases extra with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hexlen
          obtain ⟨hx13, hx81, hxD⟩ := hex x (by simp)
          obtain ⟨hy13, hy81, hyD⟩ := hex y (by simp)
          by_cases hgx : good x (t + 21) = true
          · by_cases hgy : good y (t + 21) = true
            · refine Q_of_good (by simp; omega) (t + 21) (fun c hc => ?_)
              rcases List.mem_append.mp hc with hc | hc
              · exact hm.2 t ht61 hcond.2 c hc
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;> assumption
            · have hgyf : good ((y - 13) + 13) (t + 21) = false := by
                rw [show y - 13 + 13 = y by omega]; exact Bool.eq_false_iff.mpr hgy
              have hq := loopLeaf_sound (by omega) hm hsync 19 (badPackInc t) hleaf
                (badPack_valid t ht61) (y - 13) (x - 13) (by omega) (by omega) hyD hxD
                (badPack_complete t ht61 (y - 13) (by omega) hgyf)
              rw [show x - 13 + 13 = x by omega, show y - 13 + 13 = y by omega] at hq
              have hperm : (chosen ++ [x, y]).Perm (x :: y :: chosen) := by
                have h1 : (chosen ++ [x, y]).Perm ([x, y] ++ chosen) := List.perm_append_comm
                simpa using h1
              exact Q_perm hperm (by simp; omega) hq
          · have hgxf : good ((x - 13) + 13) (t + 21) = false := by
              rw [show x - 13 + 13 = x by omega]; exact Bool.eq_false_iff.mpr hgx
            have hq := loopLeaf_sound (by omega) hm hsync 19 (badPackInc t) hleaf
              (badPack_valid t ht61) (x - 13) (y - 13) (by omega) (by omega) hxD hyD
              (badPack_complete t ht61 (x - 13) (by omega) hgxf)
            rw [show x - 13 + 13 = x by omega, show y - 13 + 13 = y by omega] at hq
            have hperm : (chosen ++ [x, y]).Perm (y :: x :: chosen) := by
              have h1 : (chosen ++ [x, y]).Perm ([x, y] ++ chosen) := List.perm_append_comm
              have h2 : ([x, y] ++ chosen).Perm (y :: x :: chosen) := by
                simpa using List.Perm.swap y x chosen
              exact h1.trans h2
            exact Q_perm hperm (by simp; omega) hq
  | succ k ih =>
    intro chosen m D69 Dg st st' hlen hm hsync hchk
    unfold checkLoop at hchk
    rcases hpop : popWit st with _ | ⟨t, st1⟩
    · rw [hpop] at hchk; dsimp only at hchk; cases hchk
    · rw [hpop] at hchk; dsimp only at hchk
      cases hcond : (Nat.ble t 60 && m.testBit t)
      · rw [hcond, cond_false] at hchk; cases hchk
      · rw [hcond, cond_true] at hchk
        simp only [force_eq] at hchk
        rw [Bool.and_eq_true, Nat.ble_eq] at hcond
        have ht61 : t < 61 := by omega
        rw [badAt_eq t ht61] at hchk
        intro extra hexlen hex
        by_cases hallgood : ∀ x ∈ extra, good x (t + 21) = true
        · refine Q_of_good (by simp [hexlen]; omega) (t + 21) (fun c hc => ?_)
          rcases List.mem_append.mp hc with hc | hc
          · exact hm.2 t ht61 hcond.2 c hc
          · exact hallgood c hc
        · push Not at hallgood
          obtain ⟨x0, hx0, hx0f⟩ := hallgood
          have hx0b : good ((x0 - 13) + 13) (t + 21) = false := by
            have := (hex x0 hx0).1
            rw [show x0 - 13 + 13 = x0 by omega]
            exact Bool.eq_false_iff.mpr hx0f
          have hmem0 : memBadPack 19 (badPackInc t) (x0 - 13) = true :=
            badPack_complete t ht61 (x0 - 13) (by have := (hex x0 hx0).2.1; omega) hx0b
          have hstep_ok : ∀ b D1 D2 s1 s2, b < 69 → D1.testBit b = true → DomSync D1 D2 →
              checkLoop TB RR OO GG BL (2 ^ 61 - 1) (2 ^ 140 - 1) k ((b + 13) :: chosen)
                (m &&& ((TB >>> (62 * b)) &&& (2 ^ 61 - 1))) D1 D2 s1 = some s2 →
              AllGood ((b + 13) :: chosen) (k + 2) D1 := by
            intro b D1 D2 s1 s2 hb _ hsy hs
            rw [rowAt_eq b hb] at hs
            exact ih ((b + 13) :: chosen) (m &&& row b) D1 D2 s1 s2 (by simp; omega)
              (MaskOK_and hm) hsy hs
          obtain ⟨b, D69', hb, hbin, hD', hall⟩ :=
            loopBad_sound hstep_ok 19 (badPackInc t) D69 Dg st1 st' hchk
              (badPack_valid t ht61) hsync extra hex ⟨x0, hx0, hmem0⟩
          let extra' := extra.erase (b + 13)
          have hperm_ex : extra.Perm ((b + 13) :: extra') := List.perm_cons_erase hbin
          have hex'_len : extra'.length = k + 2 := by
            have : extra'.length = extra.length - 1 := List.length_erase_of_mem hbin
            omega
          have hq := hall extra' hex'_len (fun x hx =>
            have hxm : x ∈ extra := List.mem_of_mem_erase hx
            ⟨(hex x hxm).1, (hex x hxm).2.1, hD' x hxm⟩)
          have hperm : (chosen ++ extra).Perm (((b + 13) :: chosen) ++ extra') := by
            have h1 : (chosen ++ extra).Perm (chosen ++ (b + 13) :: extra') :=
              List.Perm.append_left chosen hperm_ex
            have h2 : (chosen ++ (b + 13) :: extra').Perm ((b + 13) :: (chosen ++ extra')) :=
              List.perm_middle
            exact h1.trans h2
          exact Q_perm hperm (by simp [hexlen]; omega) hq

theorem runCheck_sound {a1 : ℕ} {ws : List ℕ} (ha1_lo : 13 ≤ a1) (ha1_hi : a1 ≤ 15)
    (h : runCheck a1 ws = true) :
    ∀ a : Fin 7 → ℕ, a 0 = 1 → a 1 = a1 → Monotone a → a 6 ≤ 81 →
      Q [a 0, a 1, a 2, a 3, a 4, a 5, a 6] := by
  simp only [runCheck, force_eq, Option.isSome_iff_exists] at h
  obtain ⟨st', hst'⟩ := h
  rw [rowAt_eq (a1 - 13) (by omega)] at hst'
  have hm0 : MaskOK [1, a1] (row (a1 - 13)) := by
    refine ⟨row_lt _, fun ti hti hbit c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hca1
    · exact good_one ti hti
    · rw [hca1]
      rw [testBit_row hti] at hbit
      rwa [show a1 - 13 + 13 = a1 by omega] at hbit
  have hsync0 : DomSync (D69Init a1) (DgInit a1) := by
    intro ai hai
    have h1 := testBit_slots (B := 1) (f := fun j => bif Nat.ble (a1 - 13) j then 1 else 0)
      (n := 69) (fun j _ => by cases Nat.ble (a1 - 13) j <;> simp) hai Nat.zero_lt_one
    have h2 := testBit_slots (B := 62) (f := fun j => bif Nat.ble (a1 - 13) j then 2 ^ 61 else 0)
      (n := 69) (fun j _ => by cases Nat.ble (a1 - 13) j <;> norm_num) (a := ai) (r := 61) hai (by norm_num)
    simp only [Nat.one_mul, Nat.add_zero] at h1
    rw [D69Init, DgInit, h1, h2]
    cases Nat.ble (a1 - 13) ai
    · simp
    · simp only [cond_true, Nat.testBit_two_pow_self, Nat.testBit_one_zero]
  have hall := checkLoop_sound 3 [1, a1] (row (a1 - 13)) (D69Init a1) (DgInit a1) ⟨0, ws⟩ st'
    (by simp) hm0 hsync0 hst'
  intro a ha0 ha1 hmono h6
  have hmemD : ∀ x ∈ [a 2, a 3, a 4, a 5, a 6],
      13 ≤ x ∧ x ≤ 81 ∧ (D69Init a1).testBit (x - 13) = true := by
    intro x hx
    have hbounds : a1 ≤ x ∧ x ≤ 81 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [← ha1]; exact hmono (by decide), le_trans (hmono (by decide)) h6⟩
      · exact ⟨by rw [← ha1]; exact hmono (by decide), le_trans (hmono (by decide)) h6⟩
      · exact ⟨by rw [← ha1]; exact hmono (by decide), le_trans (hmono (by decide)) h6⟩
      · exact ⟨by rw [← ha1]; exact hmono (by decide), le_trans (hmono (by decide)) h6⟩
      · exact ⟨by rw [← ha1]; exact hmono (by decide), h6⟩
    refine ⟨by omega, hbounds.2, ?_⟩
    have h1 := testBit_slots (B := 1) (f := fun j => bif Nat.ble (a1 - 13) j then 1 else 0)
      (n := 69) (fun j _ => by cases Nat.ble (a1 - 13) j <;> simp)
      (a := x - 13) (r := 0) (by omega) Nat.zero_lt_one
    simp only [Nat.one_mul, Nat.add_zero] at h1
    rw [D69Init, h1]
    have hle : Nat.ble (a1 - 13) (x - 13) = true := Nat.ble_eq.mpr (by omega)
    rw [hle]
    simp
  have hq := hall [a 2, a 3, a 4, a 5, a 6] rfl hmemD
  simpa [ha0, ha1] using hq

/- ## Witness data and kernel checks for a1 = 13, 14, 15 -/

def wits13 : List ℕ := [
  0x123a221861ba0f3b, 0x134a288200208208, 0x1c21c308618a19a0, 0x1ba6289596856596, 0x19a698d34d3669a8, 0x18a800a809840000,
  0x15228a28a28a28a2, 0x1a21874861661874, 0x162db98261a21a21, 0x1574d269b4d26d34, 0x1861258849861534, 0x1280261268868868,
  0x18a28a28a28a2889, 0x1a09a09609248522, 0x1881046849a08a09, 0x15228a28a28a28a2, 0x1861868861261862, 0x1a0a2892a0222868,
  0x122185428a208965, 0x1261868861868861, 0x12628a28a28a2000, 0x11c72875c74e3f0d, 0x16cfe87587b87007, 0x18618638638c71db,
  0x151b6e38d3861861, 0x16db6db6e76db6db, 0x18618e18e31c784f, 0x16db1d33e1861861, 0x151451b861853854, 0x19e72238e39e39cf,
  0x16c71db4c82279c1, 0x14d86186db8476db, 0x16db8475d75c71db, 0x16db6c71d44ca298, 0x11d74ca2986db1c7, 0x18618618575d75e1,
  0x15d78613cf3d3521, 0x15d38874db5d75d7, 0x13cf522bae8d7bae, 0x13d75d75d75db6db, 0x16db86186385b8db, 0x15efbd75e383c6db,
  0x134a2892975cb2d7, 0x1bef6dbbefbdb81b, 0x19e734d26f5a31ef, 0x16e79e38e78e39e8, 0x15638ef555bc91e7, 0x190d6e356334dbd5,
  0x1924924a249071c7, 0x18e39d59e75c91e0, 0x11c96e75679e38e7, 0x1bae249bae247b87, 0x192e924b871c96c9, 0x1a0925b509bae924,
  0x15c9a09a09a09a09, 0x18a26db6db82289b, 0x11a82681895220a2, 0x126425b5e85d75d7, 0x1509bae24926e264, 0x1a175d75db6db81b,
  0x119b6cd6cd6cd257, 0x18e13603f39db9e7, 0x18618618618e18e1, 0x1bc934dbd42494e1, 0x13cf4fcbc934d34d, 0x1f0f3d33d34d34cf,
  0x14d34d34d3953353, 0x185984986184f2d4, 0x19e74c9861861861, 0x14e79e38e74e39d3, 0x185b6db25b861f27, 0x13cf3cf3cf87c861,
  0x16db21b861f0f3e1, 0x1f3c87c84f854854, 0x130c861f3cf3cf3c, 0x16fc80f8618534d3, 0x16e187cf3cf3cf3c, 0x1f203db51b6db6e5,
  0x1bcf1f3f3cf3cf1b, 0x1befbe38e3bcf3e1, 0x1a1fa1f7ca563be3, 0x11fceba7c07c07e8, 0x13db3e11c71cf3cf, 0x17df1c76071c7f0f,
  0x185556154f7d47d4, 0x11d5555555555566, 0x17c01df7fa1df1df, 0x16db6d86e187ceba, 0x13cf3cf3d5f21861, 0x16e655557c3cf84f,
  0x1f15f153df52151b, 0x156657cf3cf3cf3c, 0x1f213df8619a69a6, 0x1555f3cf3cf3cf1b, 0x154f6d46db6db99b, 0x11e04fcf3cf3c57c,
  0x11f0c0c31632f087, 0x12492471c9cf0c30, 0x1d09ccf54f54f54f, 0x130f30fd0fd09d0c, 0x1267cf3cf3273f0f, 0x11c71c7bc7f33cc9,
  0x11c7347f33cc71c7, 0x1249f09cc92471c7, 0x1f09cc9257249273, 0x1cc71c71c71c7bc7, 0x1f3cf3cbeff07349, 0x1f3ccc7f0736ff3c,
  0x1beff2f37cf3cf3c, 0x1f2f36ff3cf3cf3c, 0x12afd34f3cf3cbef, 0x18e38f0f3cc3cd34, 0x12b4d342a728abe3, 0x1249f3c248ce0d34,
  0x10613fc3fc3fcf3c, 0x1cf3cf3273cc6cf3, 0x127ccfccfc2213c6, 0x12f42e1f06f3cf3c, 0x10862cb2cbc0bd0b, 0x1873873cf320823c,
  0x18659410616e1840, 0x1208f21bae861865, 0x1f216db6db21bcc8, 0x16cb6db21b208208, 0x16dbcf3cf0c08f0b, 0x1064c30c00f0b041,
  0x1f2ecf320b001900, 0x16f022e940baecee, 0x122e940bae6ee6db, 0x1041bae06e05b6f0, 0x13fcf1bf3c008cee, 0x18612212211d32cb,
  0x12b361be8d361861, 0x13e13e13e11e11c7, 0x13f43346342b33c7, 0x16db87c3cc3cc3f4, 0x11fc8616e185b6db, 0x1cf31c71c71c71db,
  0x13618471c71cd1fc, 0x10471c71db1fc361, 0x1f2187c84d6d86c1, 0x185b84df3cf3cf3c, 0x184d6db6db6fcf1b, 0x16db6db6fcf1b39b,
  0x16db6fcf1b39b60d, 0x1861f2186160a618, 0x1f2186160a6db861, 0x11c9be06db861861, 0x11b41c61c71c76c8, 0x11c71c76c91c9be8,
  0x1cc9047f281b41c6, 0x1bc9cc92621c7273, 0x1d071871c77df1df, 0x1f3c1fc208f2fa06, 0x16df6cabe81b4f3c, 0x123c0460471871c7,
  0x128a6db6c86f3208, 0x12db6c86c000823c, 0x11c11c7c301fc2c0, 0x1b87b872882c0047, 0x16dbc08ba502eb87, 0x120aba502eb87b87,
  0x12b0f3cf3cf3023c, 0x1000f3cf3c2f3cc8, 0x1e3859686186f813, 0x19e77e0278e08e07, 0x12678679e17df9e1, 0x19df7df9ca9e77e0,
  0x12618616e1f27567, 0x11c71fcbe1849861, 0x1f213741b49fcf3c, 0x136ff3cf3cf3cbef, 0x1f3cf3cf3cbeff21, 0x16dbf3c6e16e136f,
  0x135b34d6c9bdb6db, 0x1d0d35b26f346861, 0x129860a24d86184d, 0x16cabe36e39db8fc, 0x126f821861d3429b, 0x1d0734d1c71e89c7,
  0x18a21c7e07be1368, 0x1f38f388628a28a2, 0x1be18a28a28a2887, 0x18a28a28a2befc2f, 0x18a28aff38f2f862, 0x1bef2afbe18a28a2,
  0x123ce228a28a28a2, 0x1e2fbfcf3cbf0bef, 0x1bfcf3cbc8bef23c, 0x1f3c5fc07cf07c2f, 0x128a20820ae1af3c, 0x1f02f3c2302aff3c,
  0x1c0820ae1af3cf21, 0x1c2f20ae30c3028a, 0x18208d64efc3028a, 0x1e21861878861820, 0x15a18615a11a1273, 0x13165892c9273816,
  0x16e1f3c6f381658c, 0x11c7ceff3cf3cf3c, 0x184da06d271a8cc7, 0x1be8f3cf3cf2fbfc, 0x16db6fcf1b85b84d, 0x184d6cd35b26f6db,
  0x137434d6c9bcd1a1, 0x1f2d6186c9361861, 0x16dbcef8db8e76e3, 0x13563f3861873cdb, 0x11968615a15961e1, 0x1823823c23596286,
  0x15bcf213e08e0823, 0x1f1f1865a187cf16, 0x19bcf3cf3c83c986, 0x18619a18e18613e6, 0x17cc55f82e5861a1, 0x1e165bc85f7cc31f,
  0x15bc84f5965bcf3c, 0x10bcf215965bcf3c, 0x1f163ccf3cf3cf02, 0x1e21b965965bcf16, 0x18203f8861878878, 0x184e58f4d65bcf16,
  0x15965a1856856587, 0x13e13e1249609273, 0x13c92496092733c9, 0x16e1f3c2733ec3c9, 0x1f3c6f33fc3fcf3c, 0x18493fc3fcf3c6e2,
  0x19e19e7f3cf2187c, 0x19e76fcf1b6fc6c9, 0x16fcf2d6186c99db, 0x1c3086124a9db9e7, 0x1c218732b0c30c21, 0x1830c30000
]

def wits14 : List ℕ := [
  0x1862b88bae81c17b, 0x113aea1848220861, 0x129d86171c29c715, 0x171c484769a5d74a, 0x175d4a176185c714, 0x1715495560e9d492,
  0x154457555855c55c, 0x1752d5dd61d75435, 0x171c28a2ba75249d, 0x12ba54455854455c, 0x155e54455e79278a, 0x11092497892ba544,
  0x1e492ba275d49249, 0x1575549549549249, 0x154956e249b892ba, 0x125425427556e549, 0x143a484249492249, 0x1d55255575d49555,
  0x1555b924ae550e95, 0x128a2ad28056e552, 0x1b4a00954a54ab95, 0x1d55d552aa54a28a, 0x154aa9528a2ad280, 0x17df9e74c58f5575,
  0x17ca5fa7df7faeba, 0x1bae4d38482051df, 0x12ea5f5d7ad52d6e, 0x1da1db68758612f6, 0x17504dd75d1e2ab6, 0x111dd75eb575d76e,
  0x1004a931211134ca, 0x1b9d41075d1ea12a, 0x179e1f5d4a28a75d, 0x100028a00001279e, 0x17df7fa79e787140, 0x179e7b515f7faeba,
  0x11df7c04107df7de, 0x1035000035145145, 0x17df29f104a45d75, 0x1baed477df02941f, 0x1175d75035035d7a, 0x14d34924d3d13bb4,
  0x11c71c71c71c7792, 0x15d75d35faeba780, 0x116baebad78e0700, 0x11efaeb24aaebaeb, 0x11c61c7a071c7a05, 0x1d35a28151be8187,
  0x18c7d46d35d75514, 0x1d6fbe38e38efaeb, 0x18e3bebad51e3d63, 0x14478f58f556f555, 0x14558915628a2891, 0x11d68a2587ae3563,
  0x1afa5cb2ee2ee887, 0x18edb6d46d249aeb, 0x146024982083a5ed, 0x116725756d8e8b6d, 0x11faea79e79faea7, 0x1d55d75d628a2ad5,
  0x1eba1d557abe3d55, 0x114546fa06d35d7a, 0x15e81b4d75145152, 0x1276db6249d89eba, 0x1476249449eba5e2, 0x1208bef81ccd1451,
  0x1217861208861848, 0x171c25cbef51c253, 0x1be17214dc72f71c, 0x171c85c71c721721, 0x1d6f76baef52bad3, 0x14ebac986faebbf5,
  0x12621a28a28a28a2, 0x179e9c515e4de9d3, 0x18932e02619de9e7, 0x131c8621a28a28a2, 0x13068a28a28a24cb, 0x119c71c2e0820721,
  0x18a280c31c84b18b, 0x12cc4e130c8a28a2, 0x180c18b18c30b2d3, 0x12cc32b22186186e, 0x15e1208bae85caeb, 0x18a28938085e1208,
  0x11f7ccb2d32cb722, 0x14515d1711ad11e1, 0x1a1c71e7a9548462, 0x1547eba7c0700728, 0x1bd5bd5555bd5577, 0x18efaebdd81e3563,
  0x18558f58efbef8e3, 0x17c01df7fa1df1df, 0x17fa1df1dfa55eba, 0x12d8621eba7c01df, 0x15584518a28a2887, 0x16188617df7dc7e1,
  0x18471df1df855eba, 0x17c77e157ae981c7, 0x1855eba1071e11c7, 0x11c41c78471df1df, 0x18a28a2a69ae9847, 0x11dc1df1d58a28a2,
  0x11de895eba1c787a, 0x1813eba0077ba1dc, 0x1df7df7df7df71c7, 0x12491c7273dccdc7, 0x1273815815555549, 0x130c334d34274334,
  0x130624918627380c, 0x1befa4780c30c314, 0x18d58ef56fcd556f, 0x175d77555dbef247, 0x17607492698f58f5, 0x1be970949549d75d,
  0x17071e91c71c71c7, 0x11e71c71c71c7bf5, 0x11c71c71c7d75707, 0x11c71c7bf57071d6, 0x1d471f4bc71e79c7, 0x128a734d34d74d34,
  0x1d5c1e79f4d071c7, 0x146fbefcefbefbef, 0x1aeb32baebae1ce0, 0x1817808debae9ceb, 0x184822b22baeb820, 0x1aebaebcebaeb808,
  0x1760b9dcc8a581ab, 0x1863de04954a0833, 0x1de12cb8612cb861, 0x12cb5cb2cb8202e9, 0x1df7df7df7dc8869, 0x183382082984b1b7,
  0x1baeb8b22a1b3cf3, 0x1848dee820aa0820, 0x1848dc8220221861, 0x1329848220221861, 0x1848317aebacc30c, 0x1dee30c30cbaebae,
  0x18474c8220208848, 0x146baeb71c71c451, 0x18478471cacd0411, 0x14737221d6861861, 0x1548208451451548, 0x1861851548461708,
  0x1cf345e1e1861848, 0x1847555551573555, 0x175575d76b861851, 0x11c71c71c728a71d, 0x18611c78617071c8, 0x11c7861721861847,
  0x1861721861847861, 0x16218618478611c7, 0x1874d21d21ae185d, 0x18748611c728a734, 0x1ce186baca29c861, 0x11d144726f821861,
  0x126f786d071871c7, 0x1d071871c71d1447, 0x11c72471f7deb786, 0x11c7befae2dc71c7, 0x1beb2cb00b000009, 0x12c02c00002071ef,
  0x1dd129129f7eba4b, 0x145cbdca482ca28a, 0x1a48adc71571c71c, 0x1acb2f420821c708, 0x12f41c71c71c7451, 0x1bae72e1ee1ca20b,
  0x172e1eede922e440, 0x11c728aaeedc0bae, 0x1cf3ccaaf4208207, 0x1861be04cb2f3233, 0x1aeb238aebe165a1, 0x185e7e78679d0809,
  0x17279d07099de9e7, 0x18759dc9e771e727, 0x1409249261249409, 0x1d271871c71c7a6f, 0x124986fbc9875786, 0x1261bef25cd47247,
  0x179e71c7351e91c9, 0x1d5c735bc7787410, 0x11f5d6f786861d75, 0x124971e861874d35, 0x1d6f2618748611c7, 0x1be071c735d7571c,
  0x11c71c71c7a111f5, 0x18871f81ef868a34, 0x1df7de18a28a28a2, 0x18628a28a28a21c7, 0x18a28a28afbd042f, 0x18a2befe10be18a2,
  0x1a69be98628a28a2, 0x13388a28a28a28a9, 0x1bef16fbefdefbc8, 0x131084c70820ce35, 0x18475edb4c1f540c, 0x12882082b840c310,
  0x11d0dd020abca28a, 0x120ae37dd0dd1707, 0x1dcae0a28a28a208, 0x18d64ef28a28a46f, 0x186186b861aeb820, 0x18615a1ae1273e21,
  0x1589aeb2738165a1, 0x1d61d7381658c316, 0x1cef8218618615a1, 0x17867a719ecc71c7, 0x178724979ebc9875, 0x11d041e7a07a1d47,
  0x1875d75135d6f1de, 0x1d34d44d75bde1a1, 0x19ed6187497a1861, 0x17b5d6f8e18e78e3, 0x181c5b379e875d75, 0x186186171c72bae0,
  0x144a45128a596a78, 0x1a29a6ba618ca28a, 0x11697d6596706596, 0x116b15015079079e, 0x12cb19c1a8aeb721, 0x1aeb72b7e0a5600b,
  0x15b8596ba17dfaeb, 0x1a695a98565962d6, 0x1a4ca6131658c596, 0x182958ca6931ca69, 0x17168618617e1820, 0x1838861878738e21,
  0x14f82dc71659659c, 0x185c71caeb820716, 0x1249609273e21861, 0x16092738095a1861, 0x1d7371c59c709249, 0x189c8618618a1d61,
  0x128accacf32a2ce9, 0x12497492497752ca, 0x18611c7a69707247, 0x1773761d69249869, 0x1b8728a73513575d, 0x1bb5d75709869861,
  0x73873861
]

def wits15 : List ℕ := [
  0x1c3a9a698d705efc, 0x10e69a634d9a69b0, 0x16e56db6cf6e36cf, 0x16cd6cd0db3db8cf, 0x191b71c6dc6db6dc, 0x171c8dc72334d3db,
  0x1c0f3c371c6dc71b, 0x13db70f6dc6db3cf, 0x171c3cf3f03cf0db, 0x145b3c390f3c63cf, 0x121b1886c86db3db, 0x134d34f3d144d1db,
  0x145bbc36db34d34f, 0x16c86dc71c6db71b, 0x134d6db71bd75343, 0x1befc303cd6e46cd, 0x1343bd8c30befc2f, 0x121b34d6dbc1bc1b,
  0x171b6cf3f03cf0db, 0x13cfc0f3c36cf6dc, 0x1245edb3db71c6db, 0x19a698928a55598d, 0x16d34e30f228a34d, 0x151ba546d46db6d3,
  0x16db6dc6ca6c90db, 0x17094db51b2496d4, 0x134d34d71b34d6db, 0x16db555a5554371c, 0x10c94db51ba696d4, 0x170d34d35ca4d0c3,
  0x1a1b6c96d16c90dc, 0x16dc2936c86c925b, 0x10db6cd34d35b35b, 0x124971b6c9269249, 0x134dbf50c94db21b, 0x19e7d4d26f6cd34d,
  0x14e77279f5d759e8, 0x1bdb34d34d0c30c9, 0x171c6db71ba5ba43, 0x16f50c30c94db91b, 0x155598d245edc71b, 0x128a34d66698928a,
  0x17a38e38c71e73f2, 0x156f24720876715d, 0x18cd36f5558e3bd5, 0x114f2493c53f38d5, 0x154f1cfccfb8f74f, 0x13f33d53e63d53d8,
  0x154f98f54f2493c7, 0x13d13d824f60fccf, 0x16073c71f33d53e6, 0x11c7ccf1cf1cf1cf, 0x13e63e63e63c9249, 0x136fbefbc622f247,
  0x12491c724f8cd8cd, 0x1986cca249249268, 0x13f39a69a6986249, 0x1ccf98f98fba93df, 0x13c93e63c924f60f, 0x1a34a1964d35c53b,
  0x14cf0f4a19a34a2a, 0x16e93db51b6db3cf, 0x16db6dc6c76c36cf, 0x14cfcdb51b1946d4, 0x13db3d33db3db6cf, 0x154f0cf0c33c70f3,
  0x11e91c7cf34cf0cf, 0x13d10f371c34d34d, 0x14cf0cfd0f0cf0c3, 0x16cd34d3471c76f3, 0x13f3cf33f3a730db, 0x134d1c30d36f36c6,
  0x171c1cd3ef6cd34d, 0x1cd371c55c715728, 0x10f3bdb34d34dcf3, 0x14cf0cf70f0c33e9, 0x127b71c6dbcf3cf3, 0x179c71c71e71e710,
  0x13cf28f0dc71cd1c, 0x19cf3d83cfd3420f, 0x155c71c24924a243, 0x124f78fcd5249249, 0x10f33dc3dc3dc3c9, 0x10cf98f0cf0c33d8,
  0x13c33c30c97c3ccf, 0x10c32580f33c33e6, 0x160fccf0cf98f0cf, 0x13dc3d83d83d870f, 0x1249cf3cc9269243, 0x12092494090f3cf3,
  0x13e74094279c9250, 0x1ce73e79cf3d03cf, 0x10c30e60c30c9983, 0x10cf98f0c33df0f3, 0x13e63c30c9603ccf, 0x16db34d1d44f53c3,
  0x16d4efbefb34d1db, 0x1a34a030f4d0f0c3, 0x16db6cd3494f4a03, 0x11c94fbefbecd35b, 0x1efbec71c7ebaeba, 0x11c7ebaeba1da4fb,
  0x11546d327befbec7, 0x1274186186555a28, 0x19c6567a289d46d4, 0x14d371c4d31e71a7, 0x17092476dbe934d3, 0x14db6fa6dbbefbdc,
  0x1efbedb9cd34d37b, 0x14d34d33594d31fb, 0x1ebaeba3594db4d3, 0x1e996591fbefbefa, 0x11db4f5eba6df7db, 0x1efb34d1db6db34d,
  0x1a28a1ba07290efb, 0x128dc13a95abbabb, 0x1efbefb34d29b6db, 0x134d4c9268c304d0, 0x1c294f0c132aa26a, 0x1c094134e9a691f0,
  0x176a26a34d4c9268, 0x1aba12a8e38e3a84, 0x134d4dd1c71d0a84, 0x18e375c2491ea36a, 0x13534d08dd8ca29d, 0x17134c7a89a8d353,
  0x19938dd8ca4e38dd, 0x1efbefb8e98e3ea3, 0x1d54aaa7471c71d0, 0x140741a41a413403, 0x140a404283d504c7, 0x17753d0659409404,
  0x16f3cfbcdbcd36c9, 0x13e83cfa0f28f0f3, 0x1249a89d733cfecf, 0x10d065964924a749, 0x1d49d75175a28d43, 0x1ab5ab52aad6a0d0,
  0x1ab5a28a2aa10a89, 0x1d2a0ea0d0a9aab5, 0x1250428a89a85ab4, 0x12900d079e25e250, 0x1a1bcdb25bcdbb89, 0x10c378f7830c3103,
  0x125b24fccf249289, 0x16db71b7114c3d5b, 0x168341b9dbee76d1, 0x156a6aa9c30c3683, 0x135c6db6dc35c4ea, 0x10dc71343befbecd,
  0x14daa8da8d353703, 0x1c1dc25c0795271c, 0x134d4dc0c369a430, 0x19d249b6dd6aa36a, 0x171c1d0c30770770, 0x169d1ea36a34d4dc,
  0x175d71d75d71c71c, 0x1a86a863530d34d0, 0x14d34d34dc7134c7, 0x1a67a7ae8d69375d, 0x17430c71d0efbefb, 0x140a404284d54aaa,
  0x17753d0659409404, 0x19e79fb9e74d38c9, 0x19dc71371c6183e7, 0x1249a89d5c72771c, 0x1a1065964924a749, 0x1d49d75175a28d74,
  0x1ab5ab52aad6a110, 0x1ab5a28a2aa10a89, 0x1d2a16a190a9aab5, 0x1250428a89a85aa7, 0x128940679e25e250, 0x1a35675d6ad4a9f5,
  0x118678f7863cf106, 0x1249249267435d49, 0x1b9c71cb88d5b0c9, 0x117544a26eba326e, 0x1469a69a75d69a75, 0x18c9bae24a29125b,
  0x1908208468709bae, 0x17089db224908224, 0x129b26eb9c71c71c, 0x12aeb9129145c711, 0x1451ed1ecd4302a8, 0x144a45c7119db451,
  0x134d36772724abae, 0x125e25eee74279dc, 0x17279db4e84d3249, 0x1a649e72a9a6eb89, 0x12a729b4e9a53ee9, 0x16dd75b3d428ab8a,
  0x10f36f3cfbcdbcdb, 0x13c63cfa0f3dc208, 0x13dc71cb88d5bccf, 0x16d04100cfbae60f, 0x14100db3db18f6d0, 0x10dbcdb18f6f36d0,
  0x1cdb98f6e86e8410, 0x118f6f36d04100db, 0x1668668a2845bcdb, 0x145b451203a28a28, 0x10c3443a1b45b451, 0x13d14460c3451443,
  0x11233496c66cf3d1, 0x111e4d34de78479e, 0x1ef36f36db79b3ef, 0x14d36dd6cfcdbcf3, 0x19f335b6db6c46db, 0x136f11e4d34de7a7,
  0x18ded75d5e79b6db, 0x14d34ef7539b336f, 0x19e79cd9e76ef753, 0x1ecfd75d5b9e79d3, 0x16f5d5b1a38e38cd, 0x11861869cd34dd75,
  0x18e31861a7d75d46, 0x16db6f56db1a3d75, 0x18e38c61869db34d, 0x5b
]

set_option maxHeartbeats 20000000 in
theorem check13 : runCheck 13 wits13 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem check14 : runCheck 14 wits14 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem check15 : runCheck 15 wits15 = true := by decide +kernel

end LR8_163

theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro p a ⟨hp, hlo, hhi⟩ ha0 hmono h6 y hy he1 he2 h8
  subst hp
  have h6' : a 6 ≤ 81 := by norm_num at h6; exact h6
  have hy' : ∀ i : Fin 7, y i % 163 = [a 0, a 1, a 2, a 3, a 4, a 5, a 6].getD i 0 := by
    intro i; fin_cases i <;> simpa using hy _
  have hq : LR8_163.Q [a 0, a 1, a 2, a 3, a 4, a 5, a 6] := by
    have hcases : a 1 = 13 ∨ a 1 = 14 ∨ a 1 = 15 := by omega
    rcases hcases with h1 | h1 | h1
    · exact LR8_163.runCheck_sound (by norm_num) (by norm_num) LR8_163.check13 a ha0 h1 hmono h6'
    · exact LR8_163.runCheck_sound (by norm_num) (by norm_num) LR8_163.check14 a ha0 h1 hmono h6'
    · exact LR8_163.runCheck_sound (by norm_num) (by norm_num) LR8_163.check15 a ha0 h1 hmono h6'
  exact hq y hy' he1 he2 h8
