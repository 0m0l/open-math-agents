import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3
import Mathlib

/-
Degree obstruction for a triangle-free graph on 22 vertices.

Enlarge a hypothetical counterexample to a maximal triangle-free graph.
Take the neighborhoods P and Q of the endpoints of a suitable edge and
write X for the remaining k vertices. Each side is independent. Between
the sides, two vertices are adjacent exactly when their sets of neighbors
in X are disjoint. Both sides include an empty row.

The two-neighborhood representation is due to @git-xuan, reduction
Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2, which also credits
@qu1r0ra for the neighborhood cut identity. The split for small X by
@danwahl motivated our first cases. Some graph and cut-transfer arguments
adapt those reductions and our order-23 degree-eleven proof.
Source repository (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/tree/4a4c2ef9bf787c178c05fcade1dacd4effcd9c47/reductions

For six columns, six23 chooses the edge so that deleting one endpoint
and its neighbors leaves at least 23 edges. We classify X by adding one
vertex at a time, then sort the P rows by size and mask. Interchangeable
columns are sorted at the same time. During this enumeration the byte at
position y tracks a possible Q row. Packed counters implement degree and
common-neighbor tests for all y. A subset union transform checks coverage
in the reverse direction.

For each remaining P, the certificate gives a positive combination of
inequalities. A cut fixes the colors on P and X and optimizes each Q
vertex independently. Its cost must be at least 17. Such inequalities,
degree bounds and the edge count yield a lower bound for a sum over Q.
For every eligible individual row its contribution is strictly less
than the required average. No enumeration of the Q multisets is needed.

All tables and finite tests are verified in the kernel. The interval
endpoints partition the first three P row masks for memory control.
-/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace E22

def pop (m a : ℕ) : ℕ := ((Finset.range m).filter (fun i => a.testBit i)).card
def key (k a : ℕ) := pop k a * 64 + a
def clean (k : ℕ) (H : List ℕ) (a : ℕ) : Prop :=
  a < 2 ^ k ∧ ∀ i < k, a.testBit i = true → (a &&& H.getD i 0) = 0
def meet (a : ℕ) (Q : List ℕ) : ℕ := (Q.filter (fun b => (a &&& b) != 0)).length
def cov (k : ℕ) (H P Q : List ℕ) : Prop :=
  ∀ a ∈ P, ∀ i < k, a.testBit i = false → (a &&& H.getD i 0) = 0 →
    ∃ b ∈ Q, a &&& b = 0 ∧ b.testBit i = true
def col (A : List ℕ) (i : ℕ) : ℕ := (A.filter (fun a => a.testBit i)).length
def mass (k : ℕ) (P : List ℕ) := (P.map (pop k)).sum
def lexBits (i j : ℕ) : List ℕ → Bool
  | [] => true
  | a :: L => if a.testBit i = a.testBit j then lexBits i j L else a.testBit j
def twinRows (H : List ℕ) (j i : ℕ) : Bool :=
  let a := H.getD j 0
  let b := H.getD i 0
  a == b || (a ^^^ b) == (2^j ||| 2^i)
def ties (k : ℕ) (H P : List ℕ) : Prop :=
  ∀ i < k, ∀ j < i, twinRows H j i = true → lexBits j i P = true

def rel (k m : ℕ) (H P Q : List ℕ) (i j : ℕ) : Bool :=
  if i < k then
    if j < k then (H.getD i 0).testBit j
    else if j < k+m then (P.getD (j-k) 0).testBit i
    else (Q.getD (j-k-m) 0).testBit i
  else if i < k+m then
    if j < k then (P.getD (i-k) 0).testBit j
    else if j < k+m then false
    else (P.getD (i-k) 0 &&& Q.getD (j-k-m) 0) == 0
  else if j < k then (Q.getD (i-k-m) 0).testBit j
    else if j < k+m then (P.getD (j-k) 0 &&& Q.getD (i-k-m) 0) == 0
    else false
def deg (k : ℕ) (a : ℕ) (Q : List ℕ) := pop k a + (Q.length - meet a Q)
def colDeg (k : ℕ) (H P Q : List ℕ) (i : ℕ) :=
  pop k (H.getD i 0) + col P i + col Q i
def cost (k m : ℕ) (H P Q : List ℕ) (w : ℕ) :=
  ∑ i ∈ range 22, ∑ j ∈ range 22,
    if rel k m H P Q i j = true ∧ w.testBit i = w.testBit j then (1:ℕ) else 0
def lo (A : List ℕ) := (A.filter (fun a => a ≤ 7)).length

structure Bad (k m n : ℕ) (H P Q : List ℕ) : Prop where
  lenH : H.length = k
  lenP : P.length = m
  lenQ : Q.length = n
  zP : 0 ∈ P
  zQ : 0 ∈ Q
  rowP : ∀ a ∈ P, clean k H a
  rowQ : ∀ a ∈ Q, clean k H a
  covP : cov k H P Q
  covQ : cov k H Q P
  dP : ∀ a ∈ P, 7 ≤ deg k a Q ∧ deg k a Q ≤ (if k = 6 then 8 else 12)
  dQ : ∀ b ∈ Q, 7 ≤ deg k b P ∧ deg k b P ≤ (if 5 ≤ k then 8 else 12)
  dX : ∀ i < k, 7 ≤ colDeg k H P Q i ∧ colDeg k H P Q i ≤ (if 5 ≤ k then 9 else 12)
  few : lo (P.map (fun a => deg k a Q)) + lo (Q.map (fun b => deg k b P)) +
    lo ((List.range k).map (colDeg k H P Q)) ≤ 9
  massP : (if k = 6 then 23 else 17) ≤ mass k P + mass k H / 2
  massQ : 17 ≤ mass k Q + mass k H / 2
  sortedP : P.Pairwise (fun a b => key k b ≤ key k a)
  sortedQ : Q.Pairwise (fun a b => key k b ≤ key k a)
  tie : ties k H P
  bad : ∀ w, 34 ≤ cost k m H P Q w
  xCov : ∀ i < k, ∀ j < i, (H.getD i 0).testBit j = false → (H.getD i 0 &&& H.getD j 0) = 0 →
    ∃ a ∈ P ++ Q, a.testBit i = true ∧ a.testBit j = true
def digit (x i : ℕ) : ℕ := (x >>> (8*i)) % 256

def pack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i z => f i + (z <<< 8)) 0

def ones (n : ℕ) : ℕ := ((1 <<< (8*n))-1)/255

theorem digit_bound (x i : ℕ) : digit x i < 256 := Nat.mod_lt _ (by decide)

private lemma digit_zero (x : ℕ) : digit x 0 = x % 256 := by simp [digit]

private lemma digit_next (x i : ℕ) : digit x (i+1) = digit (x/256) i := by
  unfold digit
  rw [Nat.mul_succ,Nat.add_comm (8*i) 8,Nat.shiftRight_add]
  rw [Nat.shiftRight_eq_div_pow x 8]

private lemma digit_pack_next (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + pack n (fun i => f (i+1)) * 256 := by
  unfold pack
  rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,Nat.shiftLeft_eq]

theorem digit_pack {n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 256) (hi : i < n) :
    digit (pack n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h₀ := hf 0 (Nat.succ_pos n)
    rw [digit_pack_next]
    cases i with
    | zero => rw [digit_zero]; omega
    | succ i =>
      rw [digit_next,show (f 0 + pack n (fun i => f (i+1)) * 256)/256 =
        pack n (fun i => f (i+1)) by omega]
      exact ih (fun j hj => hf (j+1) (by omega)) (by omega)

private lemma digit_size_next (n : ℕ) : (2:ℕ)^(8*(n+1)) = 2^(8*n)*256 := by
  rw [Nat.mul_succ,pow_add]
  rfl

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 256) :
    pack n f < 2^(8*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h₀ := hf 0 (Nat.succ_pos n)
    have h₁ : pack n (fun i => f (i+1)) < 2^(8*n) :=
      ih (fun j hj => hf (j+1) (by omega))
    rw [digit_pack_next,digit_size_next]
    omega

private lemma digit_ones_value (n : ℕ) : 255 * ones n + 1 = 2^(8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones,Nat.shiftLeft_eq,one_mul,digit_size_next]
    omega

private lemma digit_ones_pack (c n : ℕ) : ones n * c = pack n (fun _ => c) := by
  induction n with
  | zero => simp [ones,pack]
  | succ n ih =>
    have he : ones (n+1) = 1 + ones n * 256 := by
      have h := digit_ones_value (n+1)
      rw [digit_size_next,← digit_ones_value n] at h
      omega
    rw [he,digit_pack_next,← ih]
    ring

theorem digit_ones {c : ℕ} (n i : ℕ) (hc : c < 256) (hi : i < n) :
    digit (ones n * c) i = c := by
  rw [digit_ones_pack]
  exact digit_pack (fun _ _ => hc) hi

theorem ones_mul_lt {c : ℕ} (n : ℕ) (hc : c < 256) : ones n * c < 2^(8*n) := by
  rw [digit_ones_pack]
  exact pack_lt (fun _ _ => hc)

theorem digit_add {x y i : ℕ} (h : ∀ j ≤ i, digit x j + digit y j < 256) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have h₀ := h 0 le_rfl
    simp only [digit_zero] at h₀ ⊢
    omega
  | succ i ih =>
    have h₀ := h 0 (Nat.zero_le _)
    simp only [digit_zero] at h₀
    rw [digit_next,digit_next,digit_next,show (x+y)/256 = x/256 + y/256 by omega]
    apply ih
    intro j hj
    rw [← digit_next,← digit_next]
    exact h (j+1) (by omega)

theorem digit_sub {x y i : ℕ} (hle : y ≤ x) (h : ∀ j ≤ i, digit y j ≤ digit x j) :
    digit (x-y) i = digit x i - digit y i := by
  induction i generalizing x y with
  | zero =>
    have h₀ := h 0 le_rfl
    simp only [digit_zero] at h₀ ⊢
    omega
  | succ i ih =>
    have h₀ := h 0 (Nat.zero_le _)
    simp only [digit_zero] at h₀
    rw [digit_next,digit_next,digit_next,show (x-y)/256 = x/256 - y/256 by omega]
    apply ih (by omega)
    intro j hj
    rw [← digit_next,← digit_next]
    exact h (j+1) (by omega)

theorem digit_mul {x c i : ℕ} (h : ∀ j ≤ i, digit x j * c < 256) :
    digit (x*c) i = digit x i * c := by
  induction c generalizing i with
  | zero => simp [digit]
  | succ c ih =>
    have hc (j : ℕ) (hj : j ≤ i) : digit x j * c < 256 := by
      have hh := h j hj
      rw [Nat.mul_succ] at hh
      omega
    rw [Nat.mul_succ,Nat.mul_succ,digit_add,ih hc]
    intro j hj
    rw [ih (fun l hl => hc l (le_trans hl hj)), ← Nat.mul_succ]
    exact h j hj

theorem le_of_digit_le {n x y : ℕ} (hx : x < 2^(8*n)) (h : ∀ i < n, digit x i ≤ digit y i) :
    x ≤ y := by
  induction n generalizing x y with
  | zero => simp at hx; omega
  | succ n ih =>
    have h₀ := h 0 (Nat.succ_pos _)
    simp only [digit_zero] at h₀
    rw [digit_size_next] at hx
    have h₁ : x/256 ≤ y/256 := by
      apply ih (by omega)
      intro i hi
      rw [← digit_next, ← digit_next]
      exact h (i+1) (by omega)
    omega

theorem digit_ext {n x y : ℕ} (hx : x < 2^(8*n)) (hy : y < 2^(8*n))
    (h : ∀ i < n, digit x i = digit y i) : x = y := by
  exact Nat.le_antisymm (le_of_digit_le hx fun i hi => (h i hi).le)
    (le_of_digit_le hy fun i hi => (h i hi).ge)

theorem sum_digit {n x : ℕ} (hx : x < 2^(8*n)) (h : (∑ i ∈ range n, digit x i) < 255) :
    x % 255 = ∑ i ∈ range n, digit x i := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx]
  | succ n ih =>
    rw [digit_size_next] at hx
    rw [sum_range_succ'] at h ⊢
    simp only [digit_zero,digit_next] at h ⊢
    have ht : x/256 % 255 = ∑ i ∈ range n, digit (x/256) i := ih (by omega) (by omega)
    omega

private lemma digit_bit (x i j : ℕ) :
    (digit x i).testBit j = (decide (j < 8) && x.testBit (8*i+j)) := by
  change (((x >>> (8*i)) % 2^8).testBit j) = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_testBit (x i : ℕ) {j : ℕ} (hj : j < 8) :
    (digit x i).testBit j = x.testBit (8*i+j) := by
  rw [digit_bit,decide_eq_true hj,Bool.true_and]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit,Nat.testBit_and]
  cases decide (j < 8) <;> simp

theorem digit_or (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit,Nat.testBit_or]
  cases decide (j < 8) <;> simp

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit,Nat.testBit_xor]
  cases decide (j < 8) <;> simp
def spreadStep (t keep b : ℕ) : ℕ := t ||| ((t &&& keep) <<< b)
def spread (t : ℕ) : ℕ :=
  let t := spreadStep t 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff 8
  let t := spreadStep t 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff 16
  let t := spreadStep t 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff 32
  let t := spreadStep t 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff 64
  let t := spreadStep t 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff 128
  let t := spreadStep t 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 256
  t
def indexWord : ℕ := 0x3f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
def scatter (v : ℕ) := ((v >>> 3) * 63) &&& indexWord

private theorem spreadSingle : ∀ y a : Fin 64, y.val &&& a.val = 0 →
    digit (spread (y.val <<< (8*y.val))) (63-a.val) = y.val := by
  decide +kernel

private theorem indexWordAnd : ∀ j : Fin 64, 63 &&& digit indexWord j = j := by
  decide +kernel

private theorem digitPast {n v : ℕ} (h : v < 2^(8*n)) : digit v n = 0 := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h]

private theorem scatterShift {v j : ℕ} (hv : v < 2^(8*64))
    (hs : ∀ i < 64, digit v i = 0 ∨ digit v i = 8) (hj : j < 64) :
    digit (v >>> 3) j = digit v j / 8 := by
  have hn : digit v (j+1) % 8 = 0 := by
    by_cases hj' : j+1 < 64
    · rcases hs _ hj' with h|h <;> rw [h]
    · rw [show j+1 = 64 by omega, digitPast (n:=64) hv]
  unfold digit at *
  rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 8] at hn
  rw [← Nat.shiftRight_add, Nat.add_comm 3, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 3]
  norm_num only [show (2:ℕ)^3 = 8 from rfl,show (2:ℕ)^8 = 256 from rfl] at hn ⊢
  omega

theorem scatter_hit {v y : ℕ} (hv : v < 2^(8*64))
    (hs : ∀ i < 64, digit v i = 0 ∨ digit v i = 8) (hy : y < 64)
    (h : digit v y = 8) : digit (scatter v) y = y := by
  have hmul (j : ℕ) (hj : j ≤ y) : digit (v >>> 3) j * 63 < 256 := by
    rw [scatterShift hv hs (by omega)]
    rcases hs j (by omega) with hz|hz <;> rw [hz] <;> decide
  rw [scatter,digit_and,digit_mul hmul,scatterShift hv hs hy,h]
  exact indexWordAnd ⟨y,hy⟩

private def spreadLe (x y : ℕ) : Prop := ∀ j, x.testBit j = true → y.testBit j = true

private theorem spreadStep_le {x y : ℕ} (keep b : ℕ) (h : spreadLe x y) :
    spreadLe (spreadStep x keep b) (spreadStep y keep b) := by
  intro i hi
  simp only [spreadStep,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true] at hi ⊢
  rcases hi with hi|⟨hs,hx,hk⟩
  · exact .inl (h i hi)
  · exact .inr ⟨hs,h _ hx,hk⟩

private theorem spread_le {x y : ℕ} (h : spreadLe x y) :
    spreadLe (spread x) (spread y) := by
  unfold spread
  dsimp only
  iterate 6 apply spreadStep_le
  exact h

theorem spread_ok {v y a i : ℕ} (hv : v < 2^(8*64))
    (hs : ∀ j < 64, digit v j = 0 ∨ digit v j = 8) (hy : y < 64) (ha : a < 64)
    (hd : a &&& y = 0) (hi : i < 6) (hb : y.testBit i = true) (h : digit v y = 8) :
    (spread (scatter v)).testBit (8*(63-a)+i) = true := by
  have hsub : spreadLe (y <<< (8*y)) (scatter v) := by
    intro j hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨hle,hyj⟩ := hj
    have hj8 : j-8*y < 8 := by
      by_contra! hge
      have hy8 : y < 2^8 := by omega
      have hz := Nat.testBit_lt_two_pow (hy8.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      exact Bool.false_ne_true (hz.symm.trans hyj)
    have hc := digit_testBit (scatter v) y hj8
    rw [Nat.add_sub_of_le hle,scatter_hit hv hs hy h] at hc
    exact hc.symm.trans hyj
  apply spread_le hsub
  have he := spreadSingle ⟨y,hy⟩ ⟨a,ha⟩ ((Nat.and_comm y a).trans hd)
  rw [← digit_testBit _ _ (by omega : i < 8),he]
  exact hb
def reach (k : ℕ) (H : List ℕ) (y : ℕ) : ℕ :=
  (List.range k).foldr (fun i z =>
    if y.testBit i || (y &&& H.getD i 0) != 0 then z ||| (1 <<< i) else z) 0

def allo (k : ℕ) (H : List ℕ) (y : ℕ) : Bool :=
  y < 2 ^ k && (List.range k).all (fun i => !y.testBit i || (y &&& H.getD i 0) == 0)

def hit0 (k m : ℕ) := pack 64 (fun y => m+1+pop k y)
def yes0 (k : ℕ) (H : List ℕ) := pack 64 (fun y => if allo k H y then 8 else 0)
def cov0 (k : ℕ) (H : List ℕ) := pack 64 (fun y => reach k H y ||| (64-2^k))
def hitDec (a : ℕ) := pack 64 (fun y => if a &&& y = 0 then 0 else 1)
def covInc (a : ℕ) := pack 64 (fun y => if a &&& y = 0 then a else 0)
def demand (k : ℕ) (H : List ℕ) (a : ℕ) :=
  ((2^k-1) ^^^ reach k H a) <<< (8*(63-a))

def eligible (k e yes cnt cover : ℕ) : ℕ :=
  let filled := ((cover + ones 64) &&& (ones 64 * 64)) >>> 6
  let upper := ones 64 * ((if 5 ≤ k then 40 else 44) + e) + filled - cnt
  let f := yes &&& cnt &&& (upper >>> 2)
  if e == 0 then f &&& (filled <<< 3) else f

theorem allo_iff {k y : ℕ} {H : List ℕ} : allo k H y = true ↔ clean k H y := by
  simp only [allo,clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases y.testBit i <;> simp

private lemma reach_fold_bit (g : ℕ → Bool) (L : List ℕ) (i : ℕ) :
    (L.foldr (fun j z : ℕ => if g j then z ||| (1 <<< j) else z) 0).testBit i = true ↔
      i ∈ L ∧ g i = true := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons,List.mem_cons]
    split
    · rename_i h
      rw [Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq]
      by_cases he : j = i
      · subst j
        simp [h]
      · simp [he, Ne.symm he]
    · rename_i h
      rw [ih]
      by_cases he : j = i
      · subst j
        simp [h]
      · simp [Ne.symm he]

theorem reach_bit (k : ℕ) (H : List ℕ) (y i : ℕ) :
    (reach k H y).testBit i = true ↔
      i < k ∧ (y.testBit i = true ∨ y &&& H.getD i 0 ≠ 0) := by
  rw [reach,reach_fold_bit (fun j => y.testBit j || (y &&& H.getD j 0) != 0)]
  simp only [List.mem_range,Bool.or_eq_true,bne_iff_ne]

theorem reach_lt (k : ℕ) (H : List ℕ) (y : ℕ) : reach k H y < 2^k := by
  by_contra! h
  have hp : reach k H y ≠ 0 :=
    (lt_of_lt_of_le (by positivity : 0 < 2^k) h).ne'
  have hb := ((reach_bit k H y _).mp (Nat.testBit_log2 hp)).1
  exact not_lt_of_ge h ((Nat.log2_lt hp).mp hb)

theorem yes0_digit (k : ℕ) (H : List ℕ) {y : ℕ} (hy : y < 64) :
    digit (yes0 k H) y = if allo k H y then 8 else 0 := by
  rw [yes0,digit_pack _ hy]
  intro j _
  split <;> decide

theorem yes0_lt (k : ℕ) (H : List ℕ) : yes0 k H < 2^(8*64) := by
  apply pack_lt
  intro j _
  split <;> decide

theorem digit_extract {n p i : ℕ} (x : ℕ) (hp : p < 8) (hi : i < n) :
    digit ((x &&& (ones n * 2^p)) >>> p) i =
      if (digit x i).testBit p then 1 else 0 := by
  have hmp : (ones n * 2^p) >>> p = ones n := by
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel]
    positivity
  have hb : (digit (x >>> p) i).testBit 0 = (digit x i).testBit p := by
    rw [digit_testBit _ _ (by decide : 0 < 8),digit_testBit _ _ hp,
        Nat.testBit_shiftRight,add_zero,add_comm]
  rw [Nat.shiftRight_and_distrib,hmp,digit_and,show digit (ones n) i = 1 by
    simpa using digit_ones n i (by decide : 1 < 256) hi,Nat.and_one_is_mod,← hb]
  split
  · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (by assumption)
  · exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr (by simp_all)

def admissible (k m : ℕ) (H L : List ℕ) (cnt cover : ℕ) : Prop :=
  cnt < 2^(8*64) ∧ ∀ y < 64, digit cnt y = m + 1 + pop k y - meet y L ∧ digit cover y < 64 ∧
    ∀ i < 6, (k ≤ i ∨ y.testBit i = true ∨ y &&& H.getD i 0 ≠ 0 ∨
      ∃ a ∈ L, y &&& a = 0 ∧ a.testBit i = true) → (digit cover y).testBit i = true

private lemma admissible_pop (k y : ℕ) : pop k y ≤ k := by
  unfold pop
  exact (card_filter_le _ _).trans (card_range k).le

private lemma padding_true {k i : ℕ} (hi : i < 6) (hki : k ≤ i) :
    (64 - 2^k : ℕ).testBit i = true := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have hh : (2:ℕ)^k ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  change ((2:ℕ)^6 - 2^k).testBit i = true
  rw [show (2:ℕ)^k = 2^k - 1 + 1 by omega,
    Nat.testBit_two_pow_sub_succ (by omega : (2:ℕ)^k-1 < 2^6), Nat.testBit_two_pow_sub_one]
  simp [hi,not_lt.mpr hki]

theorem admissible_init {k m : ℕ} (H : List ℕ) (hk : k ≤ 6) (hkm : k+m ≤ 14) :
    admissible k m H [] (hit0 k m) (cov0 k H) := by
  have hc : ∀ y < 64, m+1+pop k y < 256 := by
    intro y _
    have := admissible_pop k y
    omega
  have hv (y : ℕ) : reach k H y ||| (64-2^k) < 64 := by
    apply Nat.or_lt_two_pow (n := 6)
    · exact (reach_lt k H y).trans_le (Nat.pow_le_pow_right (by decide) hk)
    · have hp : 0 < (2:ℕ)^k := by positivity
      omega
  refine ⟨pack_lt hc,?_⟩
  intro y hy
  rw [hit0,cov0,digit_pack hc hy,digit_pack _ hy]
  · refine ⟨by simp [meet],hv y,?_⟩
    intro i hi hu
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : k ≤ i
    · exact Or.inr (padding_true hi h)
    · left
      apply (reach_bit ..).mpr
      exact ⟨by omega,by simpa [h] using hu⟩
  · exact fun j _ => (hv j).trans (by decide)

theorem admissible_step {k m cnt cover a : ℕ} {H L : List ℕ}
    (hk : k ≤ 6) (_hkm : k+m ≤ 14) (ha : a < 2^k) (hl : L.length < m)
    (had : admissible k m H L cnt cover) :
    admissible k m H (L++[a]) (cnt - hitDec a) (cover ||| covInc a) := by
  have ha64 : a < 64 := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have ho : ∀ j < 64, (if a &&& j = 0 then 0 else 1 : ℕ) < 256 := by
    intro j _
    split <;> decide
  have hi : ∀ j < 64, (if a &&& j = 0 then a else 0 : ℕ) < 64 := by
    intro j _
    split <;> omega
  have hd (j : ℕ) (hj : j < 64) : digit (hitDec a) j ≤ digit cnt j := by
    rw [hitDec,digit_pack ho hj,(had.2 j hj).1]
    have hm : meet j L ≤ L.length := List.length_filter_le _ _
    split <;> omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) had.1,?_⟩
  intro y hy
  have hsub : hitDec a ≤ cnt := le_of_digit_le (pack_lt ho) hd
  rw [digit_sub hsub
    (fun j hj => hd j (lt_of_le_of_lt hj hy)),digit_or,hitDec,covInc,
    digit_pack ho hy,digit_pack (fun j hj => (hi j hj).trans (by decide : 64 < 256)) hy]
  obtain ⟨hc,hv,hb⟩ := had.2 y hy
  refine ⟨?_,Nat.or_lt_two_pow (n := 6) hv (hi y hy),?_⟩
  · rw [hc]
    unfold meet
    rw [List.filter_append,List.length_append,Nat.and_comm a y]
    by_cases h : y &&& a = 0 <;> simp [h]; omega
  · intro i hi' hu
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases hu with h|h|h|⟨b,hb',he,ht⟩
    · exact Or.inl (hb i hi' (Or.inl h))
    · exact Or.inl (hb i hi' (Or.inr (Or.inl h)))
    · exact Or.inl (hb i hi' (Or.inr (Or.inr (Or.inl h))))
    · rcases List.mem_append.mp hb' with h|h
      · exact Or.inl (hb i hi' (Or.inr (Or.inr (Or.inr ⟨b,h,he,ht⟩))))
      · have : b = a := List.mem_singleton.mp h
        subst b
        right
        rwa [Nat.and_comm a y,if_pos he]

/- An active byte has value 8. Bit 3 of the count tests whether the eventual
   degree can reach seven. Bit 5 in the upper-bound calculation
   tests whether the remaining rows can lower the degree enough. When
   coverage is incomplete at least one future nonzero row must be disjoint
   from this mask. That costs one of the remaining possible intersections. -/

private lemma mask8_and (a b : ℕ) (ha : a = 0 ∨ a = 8) :
    a &&& b = 0 ∨ a &&& b = 8 := by
  rcases ha with rfl|rfl
  · simp
  have he : 8 &&& b = if b.testBit 3 then 8 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    change (((2^3:ℕ) &&& b).testBit i = _)
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : 3 = i
    · subst i
      cases hb : b.testBit 3 <;> decide
    · split
      · change _ = (2^3:ℕ).testBit i
        rw [Nat.testBit_two_pow]; simp [h]
      · simp [h]
  rw [he]
  split <;> simp

theorem eligible_mask (k e cnt cover : ℕ) (H : List ℕ) :
    eligible k e (yes0 k H) cnt cover < 2^(8*64) ∧
      ∀ j < 64, digit (eligible k e (yes0 k H) cnt cover) j = 0 ∨
        digit (eligible k e (yes0 k H) cnt cover) j = 8 := by
  unfold eligible
  dsimp only
  constructor
  · split
    · exact lt_of_le_of_lt (Nat.and_le_left.trans
        (Nat.and_le_left.trans Nat.and_le_left)) (yes0_lt k H)
    · exact lt_of_le_of_lt (Nat.and_le_left.trans Nat.and_le_left) (yes0_lt k H)
  · intro j hj
    have hh : digit (yes0 k H) j = 0 ∨ digit (yes0 k H) j = 8 := by
      rw [yes0_digit _ _ hj]
      split <;> simp
    split <;> simp only [digit_and]
    · exact mask8_and _ _ (mask8_and _ _ (mask8_and _ _ hh))
    · exact mask8_and _ _ (mask8_and _ _ hh)

private def eFilled (cover : ℕ) : ℕ :=
  ((cover + ones 64) &&& (ones 64 * 64)) >>> 6

private def eUpper (k e cnt cover : ℕ) : ℕ :=
  ones 64 * ((if 5 ≤ k then 40 else 44) + e) + eFilled cover - cnt

private lemma eFilled_digit {k m cnt cover b : ℕ} {H L : List ℕ}
    (had : admissible k m H L cnt cover) (hb : b < 64) :
    digit (eFilled cover) b = if digit cover b = 63 then 1 else 0 := by
  have h1 (j : ℕ) (hj : j < 64) : digit (ones 64) j = 1 := by
    simpa using digit_ones 64 j (by decide : 1 < 256) hj
  have h64 := (had.2 b hb).2.1
  unfold eFilled
  erw [digit_extract (cover + ones 64) (by decide : 6 < 8) hb]
  rw [digit_add,h1 b hb,Nat.testBit_eq_decide_div_mod_eq]
  · norm_num
    split_ifs <;> omega
  · intro j hj
    have hj' := lt_of_le_of_lt hj hb
    rw [h1 j hj']
    have := (had.2 j hj').2.1
    omega

private lemma eUpper_digit {k m e cnt cover b : ℕ} {H L : List ℕ}
    (hkm : k+m ≤ 14) (he : e ≤ 14) (had : admissible k m H L cnt cover) (hb : b < 64) :
    digit (eUpper k e cnt cover) b =
      (if 5 ≤ k then 40 else 44) + e +
      (if digit cover b = 63 then 1 else 0) - digit cnt b := by
  let c := (if 5 ≤ k then 40 else 44) + e
  have hc : 40 ≤ c ∧ c ≤ 58 := by unfold c; split <;> omega
  have hsum (j : ℕ) (hj : j < 64) :
      digit (ones 64 * c + eFilled cover) j =
        c + (if digit cover j = 63 then 1 else 0) := by
    rw [digit_add,digit_ones _ _ (by omega : c < 256) hj,eFilled_digit had hj]
    intro i hi
    have hi' := lt_of_le_of_lt hi hj
    rw [digit_ones _ _ (by omega : c < 256) hi',eFilled_digit had hi']
    split <;> omega
  have hle (j : ℕ) (hj : j < 64) :
      digit cnt j ≤ digit (ones 64 * c + eFilled cover) j := by
    rw [(had.2 j hj).1,hsum j hj]
    have := admissible_pop k j
    omega
  unfold eUpper
  rw [digit_sub (le_of_digit_le had.1 hle) (fun j hj => hle j (lt_of_le_of_lt hj hb)),hsum b hb]

private lemma meet_count (b : ℕ) (S : List ℕ) :
    meet b S + (S.filter (fun a => (b &&& a) == 0)).length = S.length := by
  unfold meet
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases h : b &&& a = 0 <;> simp [h] <;> omega

private lemma meet_full {k m n e cnt cover b : ℕ} {H P Q L S : List ℕ}
    (h : Bad k m n H P Q) (he : S.length=e+1) (hz : 0 ∈ S)
    (hP : P=L++S) (had : admissible k m H L cnt cover)
    (hb : b ∈ Q) (hb' : b < 64) :
    meet b S ≤ e ∧ (meet b S = e → digit cover b = 63) := by
  let D := S.filter (fun a => (b &&& a) == 0)
  have hc : meet b S + D.length = S.length := meet_count b S
  have hz' : 0 ∈ D := by simp [D,hz]
  have hpos : 0 < D.length := List.length_pos_of_mem hz'
  refine ⟨by omega,?_⟩
  intro hm
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show D.length = 1 by omega)
  rw [ha,List.mem_singleton] at hz'
  subst a
  obtain ⟨_,hbound,hbit⟩ := had.2 b hb'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have h63 : (63:ℕ).testBit i = true := by
      change ((2:ℕ)^6-1).testBit i = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]
    rw [h63]
    apply hbit i hi
    by_cases hik : k ≤ i
    · exact Or.inl hik
    right
    by_cases hbi : b.testBit i = true
    · exact Or.inl hbi
    right
    by_cases hp : b &&& H.getD i 0 = 0
    · right
      obtain ⟨a,haP,hba,hai⟩ := h.covQ b hb i (by omega) (by simpa using hbi) hp
      rw [hP,List.mem_append] at haP
      rcases haP with haL|haS
      · exact ⟨a,haL,hba,hai⟩
      · have ham : a ∈ D := List.mem_filter.mpr ⟨haS,by simp [hba]⟩
        rw [ha,List.mem_singleton] at ham
        simp [ham] at hai
    · exact Or.inl hp
  · have hp : (64:ℕ) ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)
    rw [Nat.testBit_lt_two_pow (hbound.trans_le hp),Nat.testBit_lt_two_pow
      ((by decide : 63 < 64).trans_le hp)]

private lemma eligible8 (k e cnt cover b : ℕ) (H : List ℕ)
    (hb : b < 64) (hy : digit (yes0 k H) b = 8)
    (hc : 8 ≤ digit cnt b ∧ digit cnt b < 16)
    (hu : 32 ≤ digit (eUpper k e cnt cover) b ∧ digit (eUpper k e cnt cover) b < 64)
    (hf : e = 0 → digit (eFilled cover) b = 1) :
    digit (eligible k e (yes0 k H) cnt cover) b = 8 := by
  have hb₁ : (yes0 k H).testBit (8*b+3) = true := by
    rw [← digit_testBit _ _ (by decide : 3 < 8),hy]
    rfl
  have hb₂ : cnt.testBit (8*b+3) = true := by
    rw [← digit_testBit _ _ (by decide : 3 < 8)]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hc.1 hc.2
  have hb₃ : (eUpper k e cnt cover >>> 2).testBit (8*b+3) = true := by
    rw [Nat.testBit_shiftRight,show 2 + (8*b+3) = 8*b+5 by omega,
      ← digit_testBit _ _ (by decide : 5 < 8)]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hu.1 hu.2
  have hb₄ (he : e = 0) : (eFilled cover <<< 3).testBit (8*b+3) = true := by
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 8*b+3 ≥ 3),Bool.true_and,
      Nat.add_sub_cancel]
    have h : (eFilled cover).testBit (8*b+0) = true := by
      rw [← digit_testBit _ _ (by decide : 0 < 8),hf he]
      rfl
    exact h
  have ht : (digit (eligible k e (yes0 k H) cnt cover) b).testBit 3 = true := by
    rw [digit_testBit _ _ (by decide : 3 < 8)]
    let f := yes0 k H &&& cnt &&& (eUpper k e cnt cover >>> 2)
    have hfb : f.testBit (8*b+3) = true := by
      simp only [f,Nat.testBit_and,hb₁,hb₂,hb₃,Bool.and_self]
    change (if e == 0 then f &&& (eFilled cover <<< 3) else f).testBit (8*b+3) = true
    split
    · rename_i he
      rw [Nat.testBit_and,hfb,hb₄ (beq_iff_eq.mp he)]
      rfl
    · exact hfb
  rcases (eligible_mask k e cnt cover H).2 b hb with he|he
  · simp [he] at ht
  · exact he

theorem eligible_hit {k m n e cnt cover : ℕ} {H P Q L S : List ℕ}
    (h : Bad k m n H P Q) (hk : k ≤ 6) (hkm : k+m ≤ 14) (he : S.length=e+1)
    (hz : 0 ∈ S) (hP : P=L++S) (had : admissible k m H L cnt cover) :
    ∀ b ∈ Q, digit (eligible k e (yes0 k H) cnt cover) b = 8 := by
  intro b hb
  have hb' : b < 64 := (h.rowQ b hb).1.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hy : digit (yes0 k H) b = 8 := by
    rw [yes0_digit _ _ hb',if_pos (allo_iff.mpr (h.rowQ b hb))]
  have hl := h.lenP
  rw [hP,List.length_append] at hl
  have hcnt := (had.2 b hb').1
  have hpop := admissible_pop k b
  have hdeg := h.dQ b hb
  obtain ⟨hmeet,hfull⟩ := meet_full h he hz hP had hb hb'
  have heq : digit cnt b = deg k b P + 1 + meet b S := by
    have mp : meet b P ≤ P.length := List.length_filter_le _ _
    have ms : meet b P = meet b L + meet b S := by
      simp only [hP, meet, List.filter_append, List.length_append]
    unfold deg
    have := h.lenP
    omega
  apply eligible8 _ _ _ _ _ H hb' hy
  · omega
  · rw [eUpper_digit hkm (by omega : e ≤ 14) had hb']
    split_ifs at * <;> omega
  · intro h0
    rw [eFilled_digit had hb',if_pos (hfull (by omega))]

def demands (k : ℕ) (H L : List ℕ) :=
  L.foldl (fun w a => w ||| demand k H a) (demand k H 0)

theorem yes0_mask (k : ℕ) (H : List ℕ) :
    yes0 k H < 2^(8*64) ∧ ∀ j < 64, digit (yes0 k H) j = 0 ∨ digit (yes0 k H) j = 8 := by
  refine ⟨yes0_lt k H, ?_⟩
  intro j hj
  rw [yes0_digit _ _ hj]
  split <;> simp

theorem yes0_hit {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q) (hk : k ≤ 6) :
    ∀ b ∈ Q, digit (yes0 k H) b = 8 := by
  intro b hb
  have hc := h.rowQ b hb
  have h64 : b < 64 := hc.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [yes0_digit _ _ h64, if_pos (allo_iff.mpr hc)]

theorem demand_ok {k m n v a : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q)
    (hk : k ≤ 6) (ha : a ∈ P)
    (hv : v < 2^(8*64) ∧ ∀ j < 64, digit v j = 0 ∨ digit v j = 8)
    (ho : ∀ b ∈ Q, digit v b = 8) :
    spread (scatter v) &&& demand k H a = demand k H a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hd : (demand k H a).testBit j = true
  · rw [demand, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
    let i := j - 8*(63-a)
    have bit : ((2^k-1) ^^^ reach k H a).testBit i = true := hd.2
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at bit
    have hi : i < k := by
      by_contra! hge
      have hf := Nat.testBit_eq_false_of_lt
        ((reach_lt k H a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      simp [hf,not_lt.mpr hge] at bit
    have miss : ¬ (reach k H a).testBit i = true := by
      intro hx
      simp [hi,hx] at bit
    rw [reach_bit, and_iff_right hi, not_or] at miss
    obtain ⟨b,hb,ab,bi⟩ := h.covP a ha i hi (by simpa using miss.1) (not_not.mp miss.2)
    have a64 : a < 64 := (h.rowP a ha).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have b64 : b < 64 := (h.rowQ b hb).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hit := spread_ok hv.1 hv.2 b64 a64 ab (hi.trans_le hk) bi (ho b hb)
    rw [show 8*(63-a) + i = j from Nat.add_sub_of_le hd.1] at hit
    rw [hit, Bool.true_and]
  · simp [hd]

theorem demands_ok {k m n v : ℕ} {H P Q L : List ℕ} (h : Bad k m n H P Q)
    (hk : k ≤ 6) (hl : ∀ a ∈ L, a ∈ P)
    (hv : v < 2^(8*64) ∧ ∀ j < 64, digit v j = 0 ∨ digit v j = 8)
    (ho : ∀ b ∈ Q, digit v b = 8) :
    spread (scatter v) &&& demands k H L = demands k H L := by
  unfold demands
  suffices hh : ∀ w, spread (scatter v) &&& w = w →
      spread (scatter v) &&& L.foldl (fun w a => w ||| demand k H a) w =
        L.foldl (fun w a => w ||| demand k H a) w from
    hh _ (demand_ok h hk h.zP hv ho)
  induction L with
  | nil => exact fun _ e => e
  | cons a L ih =>
    intro w hw
    rw [List.foldl_cons]
    apply ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rw [Nat.and_or_distrib_left, hw, demand_ok h hk (hl a (by simp)) hv ho]

/-- The bytes of zeroBits i are 1 at the indices whose i-th bit is clear. -/
private def zeroBits (i : ℕ) := ones 64 / ((1 <<< (8 * 2^i)) + 1)

private def avoidBits (a : ℕ) : ℕ → ℕ
  | 0 => ones 64
  | i+1 => if a.testBit i then avoidBits a i &&& zeroBits i else avoidBits a i

private def missBits (a : ℕ) := avoidBits (a%64) 6

def decFast (a : ℕ) : ℕ := ones 64 ^^^ missBits a
def incFast (a : ℕ) : ℕ := missBits a * a

private def popWord : ℕ → ℕ
  | 0 => 0
  | i+1 => popWord i + (ones 64 ^^^ zeroBits i)

def hitFast (k m : ℕ) := ones 64 * (m+1) + popWord k

def covFast (k : ℕ) (H : List ℕ) :=
  (List.range k).foldr (fun i z =>
    z ||| ((ones 64 ^^^ (zeroBits i &&& missBits (H.getD i 0))) * (2^i)))
    (ones 64 * (64-2^k))

def yesFast (k : ℕ) (H : List ℕ) :=
  ((List.range k).foldr (fun i z =>
    z &&& (zeroBits i ||| missBits (H.getD i 0))) (ones (2^k))) * 8

private theorem initDecCheck : ∀ a : Fin 64,
    decFast a = hitDec a ∧ incFast a = covInc a ∧
    missBits a = pack 64 (fun y => if y &&& a.val = 0 then 1 else 0) := by
  decide +kernel

theorem decFast_eq {a : ℕ} (ha : a < 64) : decFast a = hitDec a :=
  (initDecCheck ⟨a,ha⟩).1

theorem incFast_eq {a : ℕ} (ha : a < 64) : incFast a = covInc a :=
  (initDecCheck ⟨a,ha⟩).2.1

private theorem initPackPlus (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  unfold pack
  generalize List.range n = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_cons,ih]
    simp only [Nat.shiftLeft_eq]
    ring

private theorem initPackConst (c : ℕ) : ones 64 * c = pack 64 (fun _ => c) := by
  have hw : ones 64 = pack 64 (fun _ => 1) := by decide +kernel
  rw [hw]
  unfold pack
  generalize List.range 64 = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.foldr_cons,List.foldr_cons,← ih]
    simp only [Nat.shiftLeft_eq]
    ring

private theorem initPopCheck : ∀ k : Fin 7, popWord k = pack 64 (pop k) := by
  decide +kernel

theorem hitFast_eq {k : ℕ} (m : ℕ) (hk : k ≤ 6) : hitFast k m = hit0 k m := by
  rw [hitFast,hit0,initPackPlus,← initPackConst]
  exact congrArg (fun x => ones 64 * (m+1) + x) (initPopCheck ⟨k,by omega⟩)

private theorem initExt {x y : ℕ} (h : ∀ j, digit x j = digit y j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h8 : i%8 < 8 := Nat.mod_lt _ (by decide)
  have he := digit_testBit x (i/8) h8
  rw [h,digit_testBit _ _ h8,Nat.div_add_mod] at he
  exact he.symm

private theorem initSmall {n x i : ℕ} (hx : x < 2^(8*n)) (hi : n ≤ i) :
    digit x i = 0 := by
  have hlt : x < 2^(8*i) :=
    hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 8 hi))
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hlt]

private theorem initPackDigit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) (j : ℕ) :
    digit (pack n f) j = if j < n then f j else 0 := by
  split
  · exact digit_pack hf (by assumption)
  · exact initSmall (pack_lt hf) (by omega)

private theorem initOnes (n j : ℕ) : digit (ones n) j = if j < n then 1 else 0 := by
  have he : ones n = ones n * 1 := (Nat.mul_one _).symm
  rw [he]
  split
  · exact digit_ones n j (by decide) (by assumption)
  · exact initSmall (ones_mul_lt n (by decide)) (by omega)

private theorem initZero : ∀ i : Fin 6, zeroBits i =
    pack 64 (fun y => if y.testBit i then 0 else 1) := by decide +kernel

private theorem initZeroDigit {i : ℕ} (hi : i < 6) (j : ℕ) :
    digit (zeroBits i) j = if j < 64 then (if j.testBit i then 0 else 1) else 0 := by
  rw [initZero ⟨i,hi⟩]
  exact initPackDigit (f := fun y => if y.testBit i then 0 else 1)
    (fun _ _ => by split <;> decide) j

private theorem initMissDigit (a j : ℕ) :
    digit (missBits a) j = if j < 64 then (if j &&& a = 0 then 1 else 0) else 0 := by
  have hb : a%64 < 64 := Nat.mod_lt _ (by decide)
  have he : missBits a = pack 64 (fun y => if y &&& (a%64) = 0 then 1 else 0) := by
    have hh := (initDecCheck ⟨a%64,hb⟩).2.2
    simpa only [missBits,Nat.mod_mod] using hh
  rw [he,initPackDigit (f := fun y => if y &&& (a%64) = 0 then 1 else 0)
    (fun _ _ => by split <;> decide)]
  split
  · rename_i hj
    have hlt : (j &&& a) < 64 := Nat.and_le_left.trans_lt hj
    have ht : j &&& (a%64) = j &&& a := by
      simpa only [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hlt] using
        (Nat.and_mod_two_pow (a:=j) (b:=a) (n:=6)).symm
    rw [ht]
  · rfl

private theorem initYesAux (H : List ℕ) {k : ℕ} (hk : k ≤ 6) (L : List ℕ)
    (hl : ∀ i ∈ L, i < k) (j : ℕ) :
    digit (L.foldr (fun i z =>
      z &&& (zeroBits i ||| missBits (H.getD i 0))) (ones (2^k))) j =
    if j < 2 ^ k && L.all (fun i => !j.testBit i || (j &&& H.getD i 0) == 0) then 1 else 0 := by
  induction L with
  | nil => simp [initOnes]
  | cons i L ih =>
    have hi := hl i (by simp)
    rw [List.foldr_cons,digit_and,digit_or,
      ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx)),initZeroDigit (by omega),initMissDigit,
      List.all_cons]
    by_cases hj : j < 2^k
    · have h64 : j < 64 := hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      generalize L.all (fun x => !j.testBit x || (j &&& H.getD x 0) == 0) = w
      generalize j &&& H.getD i 0 = x
      cases j.testBit i <;> cases w <;> by_cases hx : x = 0 <;> simp [hj,h64,hx]
    · simp [hj]

theorem yesFast_eq {k : ℕ} (H : List ℕ) (hk : k ≤ 6) : yesFast k H = yes0 k H := by
  apply initExt
  intro j
  have he (i : ℕ) := initYesAux H hk (List.range k) (fun _ => List.mem_range.mp) i
  rw [yesFast,yes0,digit_mul,he,initPackDigit (f := fun y => if allo k H y then 8 else 0)
    (fun _ _ => by split <;> decide)]
  · unfold allo
    by_cases h64 : j < 64
    · simp only [if_pos h64]
      split <;> decide
    · have h' : ¬ j < 2^k := fun h =>
        h64 (h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
      simp [h64,h']
  · intro l _
    rw [he]
    split <;> decide

private theorem initHitDigit (a j : ℕ) {i : ℕ} (hi : i < 6) :
    digit (ones 64 ^^^ (zeroBits i &&& missBits a)) j =
    if j < 64 then (if j.testBit i || (j &&& a) != 0 then 1 else 0) else 0 := by
  rw [digit_xor,digit_and,initOnes,initZeroDigit hi,initMissDigit]
  by_cases hj : j < 64
  · generalize j &&& a = x
    cases j.testBit i <;> by_cases hx : x = 0 <;> simp [hj,hx]
  · simp [hj]

private theorem initCovDigit (a j : ℕ) {i : ℕ} (hi : i < 6) :
    digit ((ones 64 ^^^ (zeroBits i &&& missBits a)) * (2^i)) j =
    if j < 64 then (if j.testBit i || (j &&& a) != 0 then 1 <<< i else 0) else 0 := by
  rw [digit_mul,initHitDigit _ _ hi]
  · simp only [Nat.shiftLeft_eq,ite_mul,zero_mul]
  · intro l _
    rw [initHitDigit _ _ hi]
    have hi' : (2:ℕ)^i < 256 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i < 8)
    simp only [ite_mul,one_mul,zero_mul]
    split <;> try split <;> omega
    omega

private theorem initCovAux (H : List ℕ) {k : ℕ} (hk : k ≤ 6) (L : List ℕ)
    (hl : ∀ i ∈ L, i < k) (j : ℕ) :
    digit (L.foldr (fun i z =>
      z ||| ((ones 64 ^^^ (zeroBits i &&& missBits (H.getD i 0))) * (2^i)))
      (ones 64 * (64-2^k))) j =
    if j < 64 then
      (L.foldr (fun i z =>
        if j.testBit i || (j &&& H.getD i 0) != 0 then z ||| (1 <<< i) else z) 0)
      ||| (64-2^k)
    else 0 := by
  induction L with
  | nil =>
    simp only [List.foldr_nil,Nat.zero_or]
    rw [initPackConst,initPackDigit (f := fun _ => 64-2^k) (fun _ _ => (Nat.sub_le _ _).trans_lt (by decide))]
  | cons i L ih =>
    have hi := hl i (by simp)
    rw [List.foldr_cons,List.foldr_cons,digit_or,
      ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx)),initCovDigit _ _ (by omega)]
    by_cases hj : j < 64
    · simp only [if_pos hj]
      split
      · rw [Nat.or_assoc,Nat.or_assoc,Nat.or_comm (64 - 2^k)]
      · rw [Nat.or_zero]
    · simp [hj]

private theorem initReachSmall {k : ℕ} (H : List ℕ) (hk : k ≤ 6) (j : ℕ) :
    reach k H j < 2^8 := by
  unfold reach
  have hh : ∀ i ∈ List.range k, i < 8 := fun i h => by
    have := List.mem_range.mp h
    omega
  generalize List.range k = L at *
  induction L with
  | nil => exact (by decide : 0 < (2:ℕ)^8)
  | cons i L ih =>
    have hi := hh i (by simp)
    have ht := ih (fun x hx => hh _ (List.mem_cons_of_mem _ hx))
    rw [List.foldr_cons]
    split
    · rw [Nat.shiftLeft_eq,one_mul]
      exact Nat.or_lt_two_pow ht (Nat.pow_lt_pow_right (by decide) hi)
    · exact ht

theorem covFast_eq {k : ℕ} (H : List ℕ) (hk : k ≤ 6) : covFast k H = cov0 k H := by
  apply initExt
  intro j
  rw [covFast,cov0,initCovAux H hk _ (fun _ => List.mem_range.mp),initPackDigit
    (f := fun y => reach k H y ||| (64-2^k))]
  · rfl
  · intro i _
    exact Nat.or_lt_two_pow (initReachSmall H hk i) ((Nat.sub_le _ _).trans_lt (by decide))
private def optionOrder : List ℕ :=
  [63, 62, 61, 59, 55, 47, 31, 60, 58, 57, 54, 53, 51, 46, 45, 43,
   39, 30, 29, 27, 23, 15, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35,
   28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 48, 40, 36, 34, 33, 24,
   20, 18, 17, 12, 10, 9, 6, 5, 3, 32, 16, 8, 4, 2, 1, 0]

def options (k : ℕ) (H : List ℕ) : List ℕ :=
  (optionOrder.filter (fun a => a < 2^k)).filter (fun a =>
    (List.range k).all (fun i => !(a.testBit i) || ((a &&& H.getD i 0) == 0)))

private theorem optionSort : ∀ k : Fin 7, (optionOrder.filter (fun a => a < 2^k.val)).Pairwise
    (fun a b => key k.val b < key k.val a) := by decide +kernel

theorem options_sorted {k : ℕ} (H : List ℕ) (hk : k ≤ 6) :
    (options k H).Pairwise (fun a b => key k b < key k a) := by
  exact List.Pairwise.filter _ (optionSort ⟨k,by omega⟩)

theorem options_mem {k a : ℕ} {H : List ℕ} (hk : k ≤ 6) (ha : clean k H a) :
    a ∈ options k H := by
  have hh : ∀ i : Fin 64, i.val ∈ optionOrder := by decide +kernel
  obtain ⟨hb,hm⟩ := ha
  have ha64 : a < 64 := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  simp only [options,List.mem_filter,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨hh ⟨a,ha64⟩,hb⟩,?_⟩
  intro i hi
  cases hbit : a.testBit i with
  | false => rfl
  | true => simp only [hm i (List.mem_range.mp hi) hbit]; rfl

theorem options_lt {k a : ℕ} {H : List ℕ} (ha : a ∈ options k H) :
    a < 64 := by
  have hh : optionOrder.all (fun a => a < 64) = true := by decide +kernel
  have hm := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp hh a hm

/-- At position i*(i-1)/2+j with j<i, record whether a row contains both columns. -/
def pairRow (a : ℕ) : ℕ :=
  (0xffffeed3bb57320ddb3aa433246200bb8f6612aa15100998322022204000787ee0d1a1530205832a0412042000380e6010a01100018022000200000007fe0ed01b5032005b20a401240200038e06100a10100018202000200000007e00d00150020003200400040000000e00100010000000200000000000 >>> (15*a)) % 32768

def pairRows : List ℕ → ℕ
  | [] => 0
  | a :: L => pairRow a ||| pairRows L

private def pairInner (H : List ℕ) (i a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pairInner H i a j |||
      (if a.testBit j = false ∧ a &&& H.getD j 0 = 0 then 2^(i*(i-1)/2+j) else 0)

def pairNeed (H : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pairNeed H i ||| pairInner H i (H.getD i 0) i

def pairOK (k : ℕ) (H P opts : List ℕ) : Bool :=
  if k ≤ 6 then
    let need := pairNeed H k
    (need &&& (pairRows P ||| pairRows opts)) == need
  else true

private theorem pairRow_hit : ∀ a : Fin 64, ∀ i j : Fin 6, j < i →
    a.val.testBit i = true → a.val.testBit j = true →
    (pairRow a).testBit (i.val*(i.val-1)/2+j.val) = true := by
  decide +kernel

private theorem pairRows_hit {a : ℕ} {L : List ℕ} (ha : a ∈ L)
    {t : ℕ} (ht : (pairRow a).testBit t = true) : (pairRows L).testBit t = true := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [pairRows, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .inl ht
    · exact .inr (ih ha)

private theorem pairInner_need {H : List ℕ} {i a n t : ℕ}
    (h : (pairInner H i a n).testBit t = true) :
    ∃ j < n, t = i*(i-1)/2+j ∧ a.testBit j = false ∧ a &&& H.getD j 0 = 0 := by
  induction n with
  | zero => simp [pairInner] at h
  | succ n ih =>
    rw [pairInner,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j,Nat.lt_succ_of_lt hj,hj'⟩
    · split at h
      · rename_i h'
        exact ⟨n,Nat.lt_succ_self _,by simpa [Nat.testBit_two_pow,eq_comm] using h,h'⟩
      · simp at h

private theorem pairNeed_spec {H : List ℕ} {k t : ℕ} (h : (pairNeed H k).testBit t = true) :
    ∃ i < k, ∃ j < i, t = i*(i-1)/2+j ∧ (H.getD i 0).testBit j = false ∧
      H.getD i 0 &&& H.getD j 0 = 0 := by
  induction k with
  | zero => simp [pairNeed] at h
  | succ k ih =>
    rw [pairNeed,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,hi'⟩
    · exact ⟨k,Nat.lt_succ_self _,pairInner_need h⟩

theorem pair_ok {k m n : ℕ} {H P Q opts : List ℕ}
    (h : Bad k m n H P Q) (ho : ∀ b ∈ Q, b ∈ opts) : pairOK k H P opts = true := by
  unfold pairOK
  split
  · rename_i hk
    simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    cases ht : (pairNeed H k).testBit t with
    | false => rfl
    | true =>
      rw [Bool.true_and,Nat.testBit_or,Bool.or_eq_true]
      obtain ⟨i,hi,j,hj,rfl,hn,hs⟩ := pairNeed_spec ht
      obtain ⟨a,ha,h₁,h₂⟩ := h.xCov i hi j hj hn hs
      have ha' : a < 2^k := by
        rcases List.mem_append.mp ha with hp|hq
        · exact (h.rowP a hp).1
        · exact (h.rowQ a hq).1
      have hb : a < 64 := ha'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hr := pairRow_hit ⟨a,hb⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ hj h₁ h₂
      rcases List.mem_append.mp ha with hp|hq
      · exact .inl (pairRows_hit hp hr)
      · exact .inr (pairRows_hit (ho a hq) hr)
  · rfl

private theorem col_positive {k : ℕ} {H P Q : List ℕ}
    (h : cov k H Q P) (hz : 0 ∈ Q) : ∀ i < k, 1 ≤ col P i := by
  intro i hi
  obtain ⟨a, ha, _, hb⟩ := h 0 hz i hi (by simp) (by simp)
  exact List.length_pos_iff_exists_mem.mpr ⟨a,List.mem_filter.mpr ⟨ha,hb⟩⟩

theorem bad_col_P {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q) :
    ∀ i < k, 1 ≤ col P i := col_positive h.covQ h.zQ

theorem bad_col_Q {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q) :
    ∀ i < k, 1 ≤ col Q i := col_positive h.covP h.zP

theorem bad_col_upper {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q) (hk : 5 ≤ k) :
    ∀ i < k, pop k (H.getD i 0) + col P i ≤ 8 := by
  intro i hi
  have hq := bad_col_Q h i hi
  have hx := (h.dX i hi).2
  rw [colDeg, if_pos hk] at hx
  omega

theorem col_le_meet {a i : ℕ} (Q : List ℕ) (ha : a.testBit i = true) :
    col Q i ≤ meet a Q := by
  have hit (b : ℕ) (hb : b.testBit i = true) : (a &&& b != 0) = true := by
    refine bne_iff_ne.mpr ?_
    intro he
    have hh := congrArg (fun w : ℕ => w.testBit i) he
    simp [Nat.testBit_and,ha,hb] at hh
  have he : (Q.filter (fun b => (a &&& b) != 0)).filter (fun b => b.testBit i) =
      Q.filter (fun b => b.testBit i) := by
    rw [List.filter_filter]
    congr 1
    funext b
    cases hb : b.testBit i with
    | false => simp
    | true => simp [hit b hb]
  unfold col meet
  rw [← he]
  exact List.length_filter_le _ _

theorem bad_col_lower {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q) :
    ∀ i < k, ∀ a ∈ P, a.testBit i = true →
      7 ≤ pop k (H.getD i 0) + col P i + (n-7+pop k a) := by
  intro i hi a ha hb
  have hx := (h.dX i hi).1
  have hp := (h.dP a ha).1
  have hq := col_le_meet Q hb
  have hm : meet a Q ≤ Q.length := List.length_filter_le _ _
  rw [colDeg] at hx
  rw [deg] at hp
  rw [h.lenQ] at hm hp
  omega

def ccInit : ℕ := ones 6 * 8

def ccBase (k : ℕ) (H : List ℕ) : ℕ := pack k fun i => pop k (H.getD i 0)

def ccHits (k a : ℕ) : ℕ := pack k fun i => if a.testBit i then 1 else 0

def ccSet (k a : ℕ) : ℕ := ccHits k a * 255

def ccNew (k n a : ℕ) : ℕ := ccHits k a * (n - 7 + pop k a)

def ccTest (k d b e : ℕ) : Bool :=
  ((d + ones k * 119) &&& (ones k * 128)) == 0 &&
    ((d + b + ones k * (121 + e)) &&& (ones k * 128)) == (ones k * 128)

/-- The state stores the current column degree and an upper bound on
the contribution of the opposite part. Each quantity occupies one byte. -/
structure ccOK (k n : ℕ) (H P Q L S : List ℕ) (d b : ℕ) : Prop where
  concat : P = L ++ S
  qlen : Q.length = n
  trunc : d < 2^(8*k)
  count : ∀ i < k, digit d i = pop k (H.getD i 0) + col L i
  small : ∀ i < k, digit d i ≤ 8
  caps : ∀ i < k, col Q i ≤ digit b i ∧ digit b i ≤ 20

private theorem ccPop_le (k a : ℕ) : pop k a ≤ k :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range _)

private theorem ccCol_append (L S : List ℕ) (i : ℕ) :
    col (L ++ S) i = col L i + col S i := by
  simp [col]

private theorem ccCol_one (a i : ℕ) :
    col [a] i = if a.testBit i then 1 else 0 := by
  cases h : a.testBit i <;> simp [col,h]

private theorem ccHits_digit {k i : ℕ} (a : ℕ) (hi : i < k) :
    digit (ccHits k a) i = if a.testBit i then 1 else 0 := by
  apply digit_pack _ hi
  intro j _
  split <;> decide

private theorem ccSet_digit {k i : ℕ} (a : ℕ) (hi : i < k) :
    digit (ccSet k a) i = if a.testBit i then 255 else 0 := by
  unfold ccSet
  rw [digit_mul,ccHits_digit a hi]
  · split <;> rfl
  · intro j hj
    rw [ccHits_digit a (hj.trans_lt hi)]
    split <;> decide

private theorem ccNew_digit {k n i : ℕ} (a : ℕ) (hi : i < k) (hk' : k ≤ 6) (hn : n ≤ 12) :
    digit (ccNew k n a) i = if a.testBit i then n-7+pop k a else 0 := by
  unfold ccNew
  rw [digit_mul,ccHits_digit a hi]
  · split <;> simp
  · intro j hj
    rw [ccHits_digit a (hj.trans_lt hi)]
    have hb := ccPop_le k a
    split <;> simp only [one_mul,zero_mul] <;> omega

private theorem ccFull_digit (i : ℕ) (hi : i < 6) :
    digit 0xffffffffffff i = 255 := by
  interval_cases i <;> decide +kernel

theorem ccBase_ok {k m n : ℕ} {H P Q : List ℕ}
    (h : Bad k m n H P Q) (hk : 5 ≤ k) (hk' : k ≤ 6) :
    ccOK k n H P Q [] P (ccBase k H) ccInit := by
  have hb (i : ℕ) (_ : i < k) : pop k (H.getD i 0) < 256 :=
    lt_of_le_of_lt (ccPop_le _ _) (by omega)
  refine ⟨rfl,h.lenQ,pack_lt hb,?_,?_,?_⟩
  · intro i hi
    rw [ccBase,digit_pack hb hi]
    simp [col]
  · intro i hi
    rw [ccBase,digit_pack hb hi]
    exact (ccPop_le _ _).trans (by omega)
  · intro i hi
    rw [ccInit,digit_ones _ _ (by decide) (hi.trans_le hk')]
    have hx := (h.dX i hi).2
    rw [colDeg,if_pos hk] at hx
    have hp := bad_col_P h i hi
    omega

theorem ccStep_ok {k m n d b a : ℕ} {H P Q L S : List ℕ}
    (h : Bad k m n H P Q) (hk : 5 ≤ k) (hk' : k ≤ 6) (hn : n ≤ 12)
    (ho : ccOK k n H P Q L (a::S) d b) :
    ccOK k n H P Q (L++[a]) S (d+ccHits k a)
      ((b &&& (0xffffffffffff ^^^ ccSet k a)) ||| ccNew k n a) := by
  have hp : P = (L++[a]) ++ S := by simpa using ho.concat
  have count (i : ℕ) (hi : i < k) :
      digit (d+ccHits k a) i = pop k (H.getD i 0) + col (L++[a]) i := by
    rw [digit_add, ho.count i hi, ccHits_digit a hi, ccCol_append, ccCol_one, add_assoc]
    intro j hj
    rw [ccHits_digit a (hj.trans_lt hi)]
    have hs := ho.small j (hj.trans_lt hi)
    split <;> omega
  refine ⟨hp,ho.qlen,?_,count,?_,?_⟩
  · have hb : d ≤ ones k * 8 := by
      refine le_of_digit_le ho.trunc ?_
      intro i hi
      rw [digit_ones _ _ (by decide) hi]
      exact ho.small i hi
    have hh : ccHits k a ≤ ones k * 1 := by
      apply le_of_digit_le (n := k)
      · unfold ccHits
        apply pack_lt
        intro j _
        split <;> decide
      intro i hi
      rw [ccHits_digit a hi, digit_ones _ _ (by decide) hi]
      split <;> decide
    refine lt_of_le_of_lt (Nat.add_le_add hb hh) ?_
    rw [← Nat.mul_add]
    exact ones_mul_lt _ (by decide)
  · intro i hi
    rw [count i hi]
    have hu := bad_col_upper h hk i hi
    rw [hp, ccCol_append] at hu
    omega
  · intro i hi
    rw [digit_or, digit_and, digit_xor, ccFull_digit i (hi.trans_le hk'),
      ccSet_digit a hi, ccNew_digit a hi hk' hn]
    cases hit : a.testBit i with
    | false =>
      have he : digit b i &&& 255 = digit b i :=
        (Nat.and_two_pow_sub_one_eq_mod (digit b i) 8).trans
          (Nat.mod_eq_of_lt (digit_bound b i))
      simpa [he] using ho.caps i hi
    | true =>
      have hma : a ∈ P := by rw [ho.concat]; simp
      have hh := col_le_meet Q hit
      have hm : meet a Q ≤ Q.length := List.length_filter_le _ _
      have hdeg := (h.dP a hma).1
      rw [deg, ho.qlen] at hdeg
      rw [ho.qlen] at hm
      have hpop := ccPop_le k a
      simp
      omega

private theorem ccHigh {u : ℕ} (hu : u < 256) :
    u &&& 128 = if u < 128 then 0 else 128 := by
  have hh : ∀ x : Fin 256, x.val &&& 128 = if x.val < 128 then 0 else 128 := by
    decide +kernel
  exact hh ⟨u,hu⟩

private theorem ccCol_skipzero {S : List ℕ} {e : ℕ}
    (i : ℕ) (he : S.length = e+1) (hz : 0 ∈ S) : col S i ≤ e := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hz
  have h1 : col A i ≤ A.length := List.length_filter_le _ _
  have h2 : col B i ≤ B.length := List.length_filter_le _ _
  rw [ccCol_append, show col (0::B) i = col B i by simp [col]]
  simp at he
  omega

theorem ccTest_ok {k m n d b e : ℕ} {H P Q L S : List ℕ}
    (h : Bad k m n H P Q) (he : S.length = e+1) (hz : 0 ∈ S)
    (hm : m ≤ 12) (ho : ccOK k n H P Q L S d b) :
    ccTest k d b e = true := by
  have hlen := h.lenP
  rw [ho.concat, List.length_append, he] at hlen
  have hb : ones k * 128 < 2^(8*k) := ones_mul_lt _ (by decide)
  rw [ccTest, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · refine digit_ext (Nat.and_lt_two_pow _ hb) (by positivity) ?_
    intro i hi
    have hu := ho.small i hi
    have hadd : digit (d + ones k*119) i = digit d i + 119 := by
      rw [digit_add, digit_ones _ _ (by decide) hi]
      intro j hj
      rw [digit_ones _ _ (by decide) (hj.trans_lt hi)]
      have hs := ho.small j (hj.trans_lt hi)
      omega
    rw [digit_and,hadd,digit_ones _ _ (by decide) hi,ccHigh (by omega),if_pos (by omega)]
    simp [digit]
  · refine digit_ext (Nat.and_lt_two_pow _ hb) hb ?_
    intro i hi
    have hu := ho.small i hi
    obtain ⟨hl,hb'⟩ := ho.caps i hi
    have hadd (j : ℕ) (hj : j < k) : digit (d+b) j = digit d j + digit b j := by
      apply digit_add
      intro r hr
      have hs := ho.small r (hr.trans_lt hj)
      have hc := (ho.caps r (hr.trans_lt hj)).2
      omega
    have hadd' : digit (d+b+ones k*(121+e)) i = digit d i + digit b i + (121+e) := by
      rw [digit_add, hadd i hi, digit_ones _ _ (by omega) hi]
      intro j hj
      rw [hadd j (hj.trans_lt hi), digit_ones _ _ (by omega) (hj.trans_lt hi)]
      have hs := ho.small j (hj.trans_lt hi)
      have hc := (ho.caps j (hj.trans_lt hi)).2
      omega
    have hx := (h.dX i hi).1
    rw [colDeg,ho.concat,ccCol_append] at hx
    have he' := ccCol_skipzero i he hz
    have hcount := ho.count i hi
    rw [digit_and,hadd',digit_ones _ _ (by decide) hi,ccHigh (by omega),if_neg (by omega)]

def uncutRows (k w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: L =>
    let same := pop k (w &&& a)
    (if w.testBit i then same else pop k a - same) + uncutRows k w (i+1) L

def internal (k : ℕ) (H P : List ℕ) (w : ℕ) : ℕ :=
  uncutRows k w 0 H / 2 + uncutRows k w k P

def pOn (b w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: L =>
    (if w.testBit i && ((a &&& b) == 0) then 1 else 0) + pOn b w (i+1) L

def onSide (k : ℕ) (P : List ℕ) (w b : ℕ) : ℕ := pop k (w &&& b) + pOn b w k P

def penalty (k : ℕ) (P : List ℕ) (w b : ℕ) : ℕ :=
  let v := onSide k P w b
  min v (deg k b P - v)

/- Count each monochromatic edge across two blocks once, and each inside X
   in both orientations. Once the colors of X and P are fixed, every vertex
   in the independent set Q can choose the side with fewer neighbors of its
   own color. Encode that extension as a natural to apply Bad.bad. -/

private lemma score_bits (n : ℕ) (f : ℕ → Bool) :
    ∃ z : ℕ, ∀ i < n, z.testBit i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun i => f (i+1))
    refine ⟨2*z + (f 0).toNat, ?_⟩
    rintro (_|i) hi
    · rw [Nat.testBit_zero]
      cases f 0 <;> simp
    · rw [Nat.testBit_succ, show (2*z + (f 0).toNat)/2 = z by cases f 0 <;> simp; omega]
      exact hz i (by omega)

private lemma score_pair (c : ℕ → ℕ → ℕ) (a b : ℕ)
    (hs : ∀ i < a, ∀ j < b, c i (a+j) = c (a+j) i)
    (hz : ∀ i < b, ∀ j < b, c (a+i) (a+j) = 0) :
    (∑ i ∈ range (a+b), ∑ j ∈ range (a+b), c i j) =
    (∑ i ∈ range a, ∑ j ∈ range a, c i j) + 2*(∑ i ∈ range b, ∑ j ∈ range a, c (a+i) j) := by
  have hc : (∑ i ∈ range a, ∑ j ∈ range b, c i (a+j)) =
      (∑ i ∈ range b, ∑ j ∈ range a, c (a+i) j) := by
    rw [sum_comm]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      hs i (mem_range.mp hi) j (mem_range.mp hj)
  have he : (∑ i ∈ range b, ∑ j ∈ range b, c (a+i) (a+j)) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => hz i (mem_range.mp hi) j (mem_range.mp hj)
  simp only [sum_range_add,sum_add_distrib,hc,he,two_mul,add_zero,add_assoc]

private def scoreX (k w a : ℕ) (side : Bool) : ℕ :=
  if side then pop k (w &&& a) else pop k a - pop k (w &&& a)

private lemma scoreX_eq (k w a : ℕ) (side : Bool) :
    (∑ j ∈ range k, if a.testBit j = true ∧ side = w.testBit j then (1:ℕ) else 0) =
      scoreX k w a side := by
  cases side with
  | true =>
    simp only [scoreX, if_true, pop, card_filter, Nat.testBit_and]
    apply sum_congr rfl
    intro j _
    cases a.testBit j <;> cases w.testBit j <;> simp
  | false =>
    unfold scoreX
    rw [if_neg (by decide)]
    apply Nat.eq_sub_of_add_eq
    simp only [pop,card_filter,← sum_add_distrib,Nat.testBit_and]
    apply sum_congr rfl
    intro j _
    cases a.testBit j <;> cases w.testBit j <;> simp

private lemma uncutRows_eq (k w i : ℕ) (L : List ℕ) :
    uncutRows k w i L =
      ∑ j ∈ range L.length, scoreX k w (L.getD j 0) (w.testBit (i+j)) := by
  induction L generalizing i with
  | nil => simp [uncutRows]
  | cons a L ih =>
    rw [uncutRows,ih,List.length_cons,sum_range_succ',add_comm]
    simp [scoreX,List.getD,Nat.add_assoc,Nat.add_comm 1]

private def scoreP (b w i : ℕ) (P : List ℕ) (side : Bool) : ℕ :=
  ∑ j ∈ range P.length,
    if P.getD j 0 &&& b = 0 ∧ side = w.testBit (i+j) then (1:ℕ) else 0

private lemma scoreP_cons (b w i a : ℕ) (P : List ℕ) (side : Bool) :
    scoreP b w i (a::P) side =
      (if a &&& b = 0 ∧ side = w.testBit i then 1 else 0) + scoreP b w (i+1) P side := by
  unfold scoreP
  rw [List.length_cons,sum_range_succ',add_comm]
  simp only [List.getD_cons_succ,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
  rfl

private lemma scoreP_count (b w i : ℕ) (P : List ℕ) :
    scoreP b w i P true = pOn b w i P ∧
    scoreP b w i P false + pOn b w i P + meet b P = P.length := by
  induction P generalizing i with
  | nil => simp [scoreP,pOn,meet]
  | cons a P ih =>
    obtain ⟨h₁,h₂⟩ := ih (i+1)
    rw [scoreP_cons,scoreP_cons,h₁,pOn,List.length_cons]
    unfold meet at h₂ ⊢
    rw [List.filter_cons]
    cases hw : w.testBit i <;> by_cases he : a &&& b = 0 <;>
      simp [show b &&& a = a &&& b from Nat.and_comm b a,he] <;> omega

private def chosen (k : ℕ) (P : List ℕ) (w b : ℕ) : Bool :=
  decide (onSide k P w b ≤ deg k b P - onSide k P w b)

private lemma chosen_score (k : ℕ) (P : List ℕ) (w b : ℕ) :
    scoreX k w b (chosen k P w b) + scoreP b w k P (chosen k P w b) = penalty k P w b := by
  obtain ⟨hon,hoff⟩ := scoreP_count b w k P
  have hb : pop k (w &&& b) ≤ pop k b := by
    refine card_le_card ?_
    intro j hj
    simp only [mem_filter,Nat.testBit_and,Bool.and_eq_true] at hj ⊢
    exact ⟨hj.1,hj.2.2⟩
  unfold chosen penalty
  by_cases hc : onSide k P w b ≤ deg k b P - onSide k P w b
  · rw [decide_eq_true hc,min_eq_left hc,hon]
    rfl
  · rw [decide_eq_false hc,min_eq_right (le_of_not_ge hc)]
    simp only [scoreX, Bool.false_eq_true, if_false, deg, onSide]
    omega

private lemma score_map (Q : List ℕ) (f : ℕ → ℕ) :
    (Q.map f).sum = ∑ j ∈ range Q.length, f (Q.getD j 0) := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,sum_range_succ',add_comm]
    simp [List.getD]

private def scoreAt (k m : ℕ) (H P Q : List ℕ) (z i j : ℕ) : ℕ :=
  if rel k m H P Q i j = true ∧ z.testBit i = z.testBit j then 1 else 0

private lemma split_cost (k m n : ℕ) (H P Q : List ℕ) (z : ℕ) (hs : k + m + n = 22) :
    cost k m H P Q z =
      (∑ i ∈ range k, ∑ j ∈ range k, scoreAt k m H P Q z i j) +
      2 * (∑ i ∈ range m, ∑ j ∈ range k, scoreAt k m H P Q z (k+i) j) +
      2 * (∑ i ∈ range n, ∑ j ∈ range (k+m), scoreAt k m H P Q z (k+m+i) j) := by
  let c := scoreAt k m H P Q z
  have hp := score_pair c k m (by
    intro i hi j hj
    simp [c,scoreAt,rel,hi,show k+j < k+m by omega,eq_comm (a := z.testBit i)]) (by
    intro i hi j hj
    simp [c,scoreAt,rel,show k+i < k+m by omega,show k+j < k+m by omega])
  have hq := score_pair c (k+m) n (by
    intro i hi j hj
    by_cases h : i < k <;>
      simp [c,scoreAt,rel,h,hi,show ¬k+m+j < k by omega,eq_comm (a := z.testBit i)]) (by
    intro i hi j hj
    simp [c,scoreAt,rel,show ¬k+m+i < k by omega,show ¬k+m+j < k by omega])
  change (∑ i ∈ range 22, ∑ j ∈ range 22, c i j) = _
  rw [← hs,hq,hp]

private lemma block_score {k m z w : ℕ} {H P Q : List ℕ}
    (hz : ∀ i < k+m, z.testBit i = w.testBit i)
    (s r : ℕ) (L : List ℕ) (hl : L.length = r) (ho : s+r ≤ k+m)
    (hr : ∀ i < r, ∀ j < k, rel k m H P Q (s+i) j = (L.getD i 0).testBit j) :
    (∑ i ∈ range r, ∑ j ∈ range k, scoreAt k m H P Q z (s+i) j) =
      uncutRows k w s L := by
  rw [uncutRows_eq,hl]
  apply sum_congr rfl
  intro i hi
  rw [← scoreX_eq]
  apply sum_congr rfl
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [scoreAt, hr i hi' j hj', hz (s+i) (by omega), hz j (by omega)]

private lemma last_score {k m n z w : ℕ} {H P Q : List ℕ}
    (hp : P.length = m) (hq : Q.length = n)
    (hz : ∀ i < k+m, z.testBit i = w.testBit i)
    (hz' : ∀ i < n, z.testBit (k+m+i) = chosen k P w (Q.getD i 0)) :
    (∑ i ∈ range n, ∑ j ∈ range (k+m), scoreAt k m H P Q z (k+m+i) j) =
      (Q.map (penalty k P w)).sum := by
  rw [score_map,hq]
  apply sum_congr rfl
  intro i hi
  have he : k+m+i-k-m = i := by omega
  have h : ¬k+m+i < k := by omega
  rw [sum_range_add,← chosen_score,scoreP,hp,← scoreX_eq]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp [scoreAt,rel,h,this,he,hz' i (mem_range.mp hi),hz j (by omega)]
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp [scoreAt,rel,h,he,show k+j < k+m by omega,hz' i (mem_range.mp hi),
      hz (k+j) (by omega)]
theorem bad_score {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q)
    (hs : k + m + n = 22) (w : ℕ) :
    17 ≤ internal k H P w + (Q.map (penalty k P w)).sum := by
  obtain ⟨z,hbit⟩ := score_bits 22 (fun i => if i < k+m then w.testBit i
    else chosen k P w (Q.getD (i-(k+m)) 0))
  have hz (i : ℕ) (hi : i < k+m) : z.testBit i = w.testBit i := by
    rw [hbit i (by omega),if_pos hi]
  have hz' (i : ℕ) (hi : i < n) :
      z.testBit (k+m+i) = chosen k P w (Q.getD i 0) := by
    rw [hbit (k+m+i) (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  have hx : (∑ i ∈ range k, ∑ j ∈ range k, scoreAt k m H P Q z i j) =
      uncutRows k w 0 H := by
    simpa only [zero_add] using
      block_score (H := H) (P := P) (Q := Q) hz 0 k H h.lenH (by omega)
        (fun i hi j hj => by simp [rel,hi,hj])
  have hp := block_score (H := H) (P := P) (Q := Q) hz k m P h.lenP (le_refl _)
    (fun i hi j hj => by simp [rel,show k+i < k+m by omega,hj])
  have hq := last_score (H := H) h.lenP h.lenQ hz hz'
  have hc := h.bad z
  rw [split_cost k m n H P Q z hs,hx,hp,hq] at hc
  unfold internal
  omega

def fastPop (k a : ℕ) : ℕ :=
  (45832594422234749298105850410103375650784739062395034443511311641156132086032 >>>
    (4*(a % (2^k)))) % 16

def fastUncutRows (k w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: L =>
    let same := fastPop k (w &&& a)
    (if w.testBit i then same else fastPop k a - same) + fastUncutRows k w (i+1) L

def fastInternal (k : ℕ) (H P : List ℕ) (w : ℕ) : ℕ :=
  fastUncutRows k w 0 H / 2 + fastUncutRows k w k P

def disjointCount (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: L => (if (a &&& b) == 0 then 1 else 0) + disjointCount a L

def fastDeg (k a : ℕ) (P : List ℕ) : ℕ := fastPop k a + disjointCount a P

def fastPenalty (k : ℕ) (P : List ℕ) (w b : ℕ) : ℕ :=
  let v := fastPop k (w &&& b) + pOn b w k P
  min v (fastDeg k b P - v)

theorem fastPop_eq {k : ℕ} (a : ℕ) (hk : k ≤ 6) : fastPop k a = pop k a := by
  let f (x : ℕ) :=
    (45832594422234749298105850410103375650784739062395034443511311641156132086032 >>>
      (4*x)) % 16
  have check : ∀ i : Fin 64, f i.val = pop 6 i.val := by
    unfold f
    decide +kernel
  have hb : a % 2^k < 64 := (Nat.mod_lt _ (by positivity : 0 < 2^k)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have he : f (a % 2^k) = pop 6 (a % 2^k) := check ⟨_,hb⟩
  apply he.trans
  unfold pop
  congr 1
  ext i
  simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hk,h⟩⟩

private lemma fastUncutRows_eq {k : ℕ} (w i : ℕ) (L : List ℕ) (hk : k ≤ 6) :
    fastUncutRows k w i L = uncutRows k w i L := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih => simp only [fastUncutRows,uncutRows,ih,fastPop_eq _ hk]

theorem fastInternal_eq {k : ℕ} (H P : List ℕ) (w : ℕ) (hk : k ≤ 6) :
    fastInternal k H P w = internal k H P w := by
  simp only [fastInternal,internal,fastUncutRows_eq _ _ _ hk]

theorem disjointCount_eq (a : ℕ) (P : List ℕ) :
    disjointCount a P = P.length - meet a P := by
  apply Nat.eq_sub_of_add_eq
  unfold meet
  induction P with
  | nil => rfl
  | cons b P ih =>
    rw [disjointCount,List.filter_cons,List.length_cons]
    by_cases h : a &&& b = 0 <;> simp [h] <;> omega

theorem fastDeg_eq {k : ℕ} (a : ℕ) (P : List ℕ) (hk : k ≤ 6) :
    fastDeg k a P = deg k a P := by
  rw [fastDeg,fastPop_eq _ hk,disjointCount_eq,deg]

theorem fastPenalty_eq {k : ℕ} (P : List ℕ) (w b : ℕ) (hk : k ≤ 6) :
    fastPenalty k P w b = penalty k P w b := by
  simp only [fastPenalty,penalty,onSide,fastPop_eq _ hk,fastDeg_eq _ _ hk]

private theorem comboAt (s : List ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range s.length, f (s.getD i 0)) = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih,List.map_cons,List.sum_cons]
    omega

private theorem comboFilter (s : List ℕ) (p : ℕ → Bool) :
    (∑ i ∈ range s.length, if p (s.getD i 0) then (1:ℕ) else 0) = (s.filter p).length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases h : p a = true <;> simp [h]

private theorem comboCols (s : List ℕ) (n : ℕ) :
    (∑ j ∈ range n, (s.filter (fun a => a.testBit j)).length) = (s.map (pop n)).sum := by
  simp_rw [←comboFilter]
  rw [sum_comm]
  simp only [←card_filter]
  exact comboAt s (pop n)

private theorem comboRows (k : ℕ) (P Q : List ℕ) :
    (P.map (fun a => deg k a Q)).sum + (P.map (fun a => meet a Q)).sum =
      mass k P + P.length*Q.length := by
  induction P with
  | nil => simp [mass]
  | cons a P ih =>
    have ha : meet a Q ≤ Q.length := List.length_filter_le _ _
    have hm : mass k (a::P) = pop k a + mass k P := rfl
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,hm]
    rw [show deg k a Q = pop k a + (Q.length - meet a Q) from rfl]
    omega

private theorem comboMeet (P Q : List ℕ) :
    (P.map (fun a => meet a Q)).sum = (Q.map (fun b => meet b P)).sum := by
  rw [← comboAt, ← comboAt]
  unfold meet
  simp_rw [← comboFilter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Nat.and_comm]

private theorem comboX (k : ℕ) (H P Q : List ℕ) (hl : H.length = k) :
    ((List.range k).map (colDeg k H P Q)).sum = mass k H + mass k P + mass k Q := by
  have hh : (∑ i ∈ range k, pop k (H.getD i 0)) = mass k H := by
    simpa only [hl,mass] using comboAt H (pop k)
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  unfold colDeg col
  rw [sum_add_distrib, sum_add_distrib, hh, comboCols, comboCols]
  rfl

private theorem comboMin (S : List ℕ) (h : ∀ a ∈ S, 7 ≤ a) :
    8*S.length ≤ S.sum + lo S := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    unfold lo at *
    by_cases h' : a ≤ 7 <;> simp only [List.filter_cons,decide_eq_true_eq,h',if_true,
      if_false,List.length_cons,List.sum_cons] <;> omega

/-- Summing the degree lower bounds gives 167 ordered incidences. Round the
    internal contribution upward so no parity premise is needed for H. -/
theorem combo_edges {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q)
    (hs : k + m + n = 22) :
    84 ≤ mass k P + (mass k H + 1) / 2 + (Q.map (fun b => deg k b P)).sum := by
  have hp := comboMin (P.map (fun a => deg k a Q)) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (h.dP _ ha).1)
  have hq := comboMin (Q.map (fun b => deg k b P)) (by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact (h.dQ _ hb).1)
  have hx := comboMin ((List.range k).map (colDeg k H P Q)) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (h.dX _ (List.mem_range.mp hi)).1)
  rw [List.length_map,h.lenP] at hp
  rw [List.length_map,h.lenQ] at hq
  rw [List.length_map,List.length_range,comboX k H P Q h.lenH] at hx
  have hr := comboRows k P Q
  have hr' := comboRows k Q P
  rw [comboMeet, Nat.mul_comm] at hr
  have hf := h.few
  omega

namespace Cert22

/-- Count neighbors on the selected side. Once the remaining mask is empty
no further rows need inspecting. -/
def sideCount (b w : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L =>
    if w == 0 then 0 else
    (if w.testBit 0 && ((a &&& b) == 0) then 1 else 0) + sideCount b (w >>> 1) L

def quickPay (k : ℕ) (P : List ℕ) (w b : ℕ) : ℕ :=
  let v := fastPop k (w &&& b) + sideCount b (w >>> k) P
  min v (fastDeg k b P - v)

private theorem side_zero (b : ℕ) (P : List ℕ) : sideCount b 0 P = 0 := by
  cases P <;> simp [sideCount]

private theorem side_eq (P : List ℕ) (w b i : ℕ) :
    sideCount b (w >>> i) P = pOn b w i P := by
  induction P generalizing i with
  | nil => rfl
  | cons a P ih =>
    have h : (w >>> i).testBit 0 = w.testBit i := by simp
    rw [pOn, ← h, ← ih, Nat.shiftRight_add, sideCount]
    by_cases hz : w >>> i = 0
    · simp [hz, side_zero]
    · simp [hz]

private theorem quickPay_eq {k : ℕ} (P : List ℕ) (w b : ℕ) (hk : k ≤ 6) :
    quickPay k P w b = penalty k P w b := by
  simp only [quickPay, penalty, onSide, fastPop_eq _ hk, fastDeg_eq _ _ hk, side_eq]

/- An inequality says that the sum of its contributions over the Q rows
is at least its bound. Our certificate adds such inequalities with natural
weights. Every admissible individual Q row must then pay less than the
average demanded by the certificate. -/

structure Bound where
  pay : ℕ → ℕ
  bound : ℕ

def Valid (Q : List ℕ) (u : Bound) := u.bound ≤ (Q.map u.pay).sum

def add (u v : Bound) : Bound :=
  ⟨fun b => u.pay b + v.pay b, u.bound + v.bound⟩

def scale (s : ℕ) (u : Bound) : Bound :=
  ⟨fun b => s * u.pay b, s * u.bound⟩

def degreeBound (n base upper : ℕ) (top : Bool) (bit : ℕ → Bool) : Bound :=
  if top then
    ⟨fun b => if bit b then 0 else 1, n + base - upper⟩
  else
    ⟨fun b => if bit b then 1 else 0, 7 - base⟩

def atom (k n : ℕ) (H P : List ℕ) (i : ℕ) : Bound :=
  if i < 8192 then
    ⟨quickPay k P i, 17 - fastInternal k H P i⟩
  else if i < 12288 then
    let w := i - 8192
    ⟨fun b => (quickPay k P w b + 3) / 4, (17 - fastInternal k H P w + 3) / 4⟩
  else if i < 12320 then
    let a := P.getD (i % 16) 0
    degreeBound n (fastPop k a) (if k = 6 then 8 else 12)
      (decide (12304 ≤ i)) (fun b => (a &&& b) == 0)
  else if i < 12352 then
    let z := i % 16
    if z < k then
      degreeBound n (fastPop k (H.getD z 0) + col P z) (if 5 ≤ k then 9 else 12)
        (decide (12336 ≤ i)) (fun b => b.testBit z)
    else ⟨fun _ => 0, 0⟩
  else
    ⟨fun b => fastDeg k b P,
      84 - ((P.map (fastPop k)).sum + ((H.map (fastPop k)).sum + 1) / 2)⟩

def collect (g : ℕ → Bound) : ℕ → ℕ → Bound
  | 0, _ => ⟨fun _ => 0, 0⟩
  | t+1, w => add (scale ((w >>> 14) % 1024) (g (w % 16384))) (collect g t (w >>> 24))

def readBound (g : ℕ → Bound) (word : ℕ) : Bound :=
  if word % 16 = 0 then add (g ((word >>> 4) % 16384)) (g ((word >>> 18) % 16384))
  else collect g (word % 16) (word >>> 4)

end Cert22

def combo (k n : ℕ) (H P opts : List ℕ) (cert : ℕ) : Bool :=
  let u := Cert22.readBound (Cert22.atom k n H P) cert
  opts.all fun b => decide (n * u.pay b < u.bound)

namespace Cert22

private theorem valid_add {Q : List ℕ} {u v : Bound} (hu : Valid Q u) (hv : Valid Q v) :
    Valid Q (add u v) := by
  have eq : (Q.map (add u v).pay).sum = (Q.map u.pay).sum + (Q.map v.pay).sum := by
    clear hu hv
    induction Q with
    | nil => simp
    | cons b Q ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [add, List.map_cons, List.sum_cons]
      omega
  unfold Valid
  rw [eq]
  exact Nat.add_le_add hu hv

private theorem valid_scale {Q : List ℕ} {u : Bound} (hu : Valid Q u) (s : ℕ) :
    Valid Q (scale s u) := by
  have eq : (Q.map (scale s u).pay).sum = s * (Q.map u.pay).sum := by
    clear hu
    induction Q with
    | nil => simp
    | cons b Q ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [scale, List.map_cons, List.sum_cons, Nat.mul_add]
  unfold Valid
  rw [eq]
  exact Nat.mul_le_mul_left s hu

private theorem valid_degree (Q : List ℕ) (n base upper : ℕ) (top : Bool)
    (bit : ℕ → Bool) (hn : Q.length = n)
    (h : 7 ≤ base + (Q.filter bit).length ∧ base + (Q.filter bit).length ≤ upper) :
    Valid Q (degreeBound n base upper top bit) := by
  cases top
  · have eq : (Q.map (fun b => if bit b then 1 else 0)).sum = (Q.filter bit).length := by
      clear hn h
      induction Q with
      | nil => rfl
      | cons b Q ih =>
        rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
        cases bit b <;> simp
        omega
    simp only [Valid, degreeBound, Bool.false_eq_true, if_false, eq]
    omega
  · have eq : (Q.map (fun b => if bit b then 0 else 1)).sum + (Q.filter bit).length =
        Q.length := by
      clear hn h
      induction Q with
      | nil => rfl
      | cons b Q ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        cases bit b <;> simp <;> omega
    simp only [Valid, degreeBound, if_true]
    omega

private theorem get_mem (P : List ℕ) (a i : ℕ) :
    P.getD i a ∈ P ∨ P.getD i a = a := by
  induction P generalizing i with
  | nil => simp
  | cons b P ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ]
      exact (ih i).imp_left (List.mem_cons_of_mem _)

private theorem disjointLength (Q : List ℕ) (a : ℕ) :
    (Q.filter (fun b => (a &&& b) == 0)).length = Q.length - meet a Q := by
  rw [← disjointCount_eq]
  induction Q with
  | nil => rfl
  | cons b Q ih =>
    rw [List.filter_cons, disjointCount]
    cases (a &&& b) == 0 <;> simp [ih]
    omega

private theorem round_le (Q : List ℕ) (f : ℕ → ℕ) :
    (Q.map f).sum ≤ 4 * (Q.map (fun b => (f b + 3) / 4)).sum := by
  induction Q with
  | nil => simp
  | cons b Q ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem valid_atom {k m n : ℕ} {H P Q : List ℕ} (h : Bad k m n H P Q)
    (hs : k + m + n = 22) (hk : k ≤ 6) (i : ℕ) : Valid Q (atom k n H P i) := by
  unfold atom
  split
  · have hcut := bad_score h hs i
    have ep : quickPay k P i = penalty k P i := funext fun b => quickPay_eq P i b hk
    simp only [Valid, ep, fastInternal_eq _ _ _ hk]
    omega
  split
  · have hcut := bad_score h hs (i - 8192)
    have hround := round_le Q (penalty k P (i - 8192))
    simp only [Valid, quickPay_eq _ _ _ hk, fastInternal_eq _ _ _ hk]
    omega
  split
  · let a := P.getD (i % 16) 0
    have ha : a ∈ P := (get_mem P 0 (i % 16)).elim id (fun e => by dsimp [a]; rw [e]; exact h.zP)
    apply valid_degree _ _ _ _ _ _ h.lenQ
    rw [fastPop_eq _ hk, disjointLength]
    exact h.dP a ha
  split
  · dsimp only
    split
    · rename_i hz
      apply valid_degree _ _ _ _ _ _ h.lenQ
      rw [fastPop_eq _ hk]
      exact h.dX _ hz
    · exact Nat.zero_le _
  · have he := combo_edges h hs
    have ep : fastPop k = pop k := funext fun a => fastPop_eq a hk
    have ed : (fun b => fastDeg k b P) = (fun b => deg k b P) :=
      funext fun b => fastDeg_eq b P hk
    simp only [Valid, ep, ed]
    unfold mass at he
    omega

private theorem valid_read {Q : List ℕ} {g : ℕ → Bound} (v : ∀ i, Valid Q (g i)) (w : ℕ) :
    Valid Q (readBound g w) := by
  have aux (t w : ℕ) : Valid Q (collect g t w) := by
    induction t generalizing w with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [collect]
      exact valid_add (valid_scale (v _) _) (ih _)
  unfold readBound
  split
  · exact valid_add (v _) (v _)
  · exact aux _ _

private theorem sum_pay (u : Bound) (n : ℕ) (Q : List ℕ)
    (h : ∀ b ∈ Q, n * u.pay b < u.bound) :
    n * (Q.map u.pay).sum + Q.length ≤ Q.length * u.bound := by
  induction Q with
  | nil => simp
  | cons b Q ih =>
    have h₁ := h b (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

end Cert22

theorem combo_bad {k m n : ℕ} {H P Q opts : List ℕ} {cert : ℕ}
    (h : Bad k m n H P Q) (hs : k + m + n = 22) (hk : k ≤ 6)
    (ho : ∀ b ∈ Q, b ∈ opts) (hc : combo k n H P opts cert = true) : False := by
  let u := Cert22.readBound (Cert22.atom k n H P) cert
  have v : u.bound ≤ (Q.map u.pay).sum := Cert22.valid_read (Cert22.valid_atom h hs hk) cert
  have h₁ := Nat.mul_le_mul_left n v
  have h₂ := Cert22.sum_pay u n Q fun b hb => of_decide_eq_true (List.all_eq_true.mp hc b (ho b hb))
  have hz : Q.length ≠ 0 := by
    intro he
    have h0 := h.zQ
    rw [List.length_eq_zero_iff.mp he] at h0
    simp at h0
  rw [h.lenQ] at h₂ hz
  omega

/-- Bit 8*i+j tracks a pair j < i of interchangeable vertices.
The first unequal row must have bit j clear and bit i set. -/
private def twinRow (H : List ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => twinRow H i j ||| (if twinRows H j i then 2^(8*i+j) else 0)

private def twinAux (H : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => twinAux H i ||| twinRow H i i

def twinBase (k : ℕ) (H : List ℕ) : ℕ := twinAux H (min k 6)

/-- Byte i is 255 when column i is hit, and zero otherwise. -/
private def twinBytes (a : ℕ) : ℕ :=
  (((a % 64) * 0x0810204081) &&& 0x010101010101) * 255

def twinDrop (_k a : ℕ) : ℕ :=
  0xffffffffffff ^^^ (((a % 64) * 0x010101010101) ^^^ twinBytes a)

def twinBan (_k a : ℕ) : ℕ :=
  ((a % 64) * 0x010101010101) &&& (0xffffffffffff ^^^ twinBytes a)

def twinState (k : ℕ) (H L : List ℕ) : ℕ :=
  L.foldl (fun t a => t &&& twinDrop k a) (twinBase k H)

private theorem twinRow_spec {H : List ℕ} {i n r : ℕ}
    (h : (twinRow H i n).testBit r = true) :
    ∃ j < n, r = 8*i+j ∧ twinRows H j i = true := by
  induction n with
  | zero => simp [twinRow] at h
  | succ n ih =>
    rw [twinRow, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hh|hh
    · obtain ⟨j,hj,hj'⟩ := ih hh
      exact ⟨j,hj.trans (Nat.lt_succ_self _),hj'⟩
    · split at hh
      · rename_i he
        exact ⟨n,Nat.lt_succ_self _,by simpa [Nat.testBit_two_pow,eq_comm] using hh,he⟩
      · simp at hh

private theorem twinAux_spec {H : List ℕ} {n r : ℕ}
    (h : (twinAux H n).testBit r = true) :
    ∃ i < n, ∃ j < i, r = 8*i+j ∧ twinRows H j i = true := by
  induction n with
  | zero => simp [twinAux] at h
  | succ n ih =>
    rw [twinAux, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hh|hh
    · obtain ⟨i,hi,hi'⟩ := ih hh
      exact ⟨i,hi.trans (Nat.lt_succ_self _),hi'⟩
    · exact ⟨n,Nat.lt_succ_self _,twinRow_spec hh⟩

set_option maxHeartbeats 800000 in
private theorem twin_bits {k a i j : ℕ} (hi : i < 6) (hj : j < 6) :
    (twinBan k a).testBit (8*i+j) = (a.testBit j && !(a.testBit i)) ∧
    (twinDrop k a).testBit (8*i+j) = (a.testBit j == a.testBit i) := by
  have hh : ∀ a : Fin 64, ∀ i j : Fin 6,
      (twinBan 0 a).testBit (8*i.val+j.val) = (a.val.testBit j && !(a.val.testBit i)) ∧
      (twinDrop 0 a).testBit (8*i.val+j.val) = (a.val.testBit j == a.val.testBit i) := by
    decide +kernel
  have hx := hh ⟨a % 2^6,Nat.mod_lt _ (by decide)⟩ ⟨i,hi⟩ ⟨j,hj⟩
  have hy : a % 2^6 % 64 = a % 64 := Nat.mod_mod _ _
  simpa only [twinDrop,twinBan,twinBytes,hy,Nat.testBit_mod_two_pow,decide_eq_true hi,
    decide_eq_true hj,Bool.true_and] using hx

private def twinGood (t : ℕ) (L : List ℕ) : Prop :=
  ∀ r, t.testBit r = true → ∃ i < 6, ∃ j < i, r = 8*i+j ∧ lexBits j i L = true

private theorem twinAdvance {k t a : ℕ} {R : List ℕ} (h : twinGood t (a::R)) :
    t &&& twinBan k a = 0 ∧ twinGood (t &&& twinDrop k a) R := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hm : t.testBit r with
    | false => rfl
    | true =>
      obtain ⟨i,hi,j,hj,rfl,hb⟩ := h r hm
      rw [(twin_bits hi (hj.trans hi)).1]
      cases he : a.testBit i <;> cases hf : a.testBit j <;> simp [lexBits,he,hf] at hb ⊢
  · intro r hr
    rw [Nat.testBit_and, Bool.and_eq_true] at hr
    obtain ⟨i,hi,j,hj,rfl,hb⟩ := h r hr.1
    refine ⟨i,hi,j,hj,rfl,?_⟩
    rw [(twin_bits hi (hj.trans hi)).2,beq_iff_eq] at hr
    rwa [lexBits,if_pos hr.2] at hb

private theorem twinAfter {k t : ℕ} {L R : List ℕ} (h : twinGood t (L ++ R)) :
    twinGood (L.foldl (fun b a => b &&& twinDrop k a) t) R := by
  induction L generalizing t with
  | nil => exact h
  | cons a L ih => exact ih (twinAdvance h).2

theorem twin_ok {k a : ℕ} {H L R : List ℕ} (ht : ties k H (L ++ a :: R)) :
    twinState k H L &&& twinBan k a = 0 := by
  have hh : twinGood (twinBase k H) (L ++ a :: R) := by
    intro r hr
    obtain ⟨i,hi,j,hj,rfl,he⟩ := twinAux_spec hr
    exact ⟨i,by omega,j,hj,rfl,ht i (by omega) j hj he⟩
  exact (twinAdvance (twinAfter hh)).1
def byteTag (x : ℕ) := (0x1802122e02402a01f44a037e400007ad000003033500000028fba680f530380073c06c0070000ecb035000fd29f2b36a6000000000000034c02b0003bc000740000025016000540000031d2f1800020098d700012214001c000026000019000010000 >>> (6*(x % 131))) % 64
def selector : ℕ := 0x8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808
def peel (v : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    if v == 0 then []
    else
      let u := v &&& (v-1)
      byteTag (v ^^^ u) :: peel u n

def optList (v : ℕ) := peel (v &&& selector) 64

private theorem erase_low {v i : ℕ} (hit : v.testBit i = true)
    (low : ∀ j < i, v.testBit j ≠ true) :
    (v ^^^ (v &&& (v-1))) = 2^i ∧
      ∀ j, (v &&& (v-1)).testBit j = true ↔ v.testBit j = true ∧ i < j := by
  let q := v / 2^(i+1)
  have rem : v % 2^(i+1) = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j i with lt|eq|gt
    · simp [Ne.symm lt.ne, Bool.eq_false_iff.mpr (low j lt)]
    · subst j; simp [hit]
    · simp [Nat.not_lt.mpr gt, gt.ne]
  have hv : v = 2^(i+1) * q + 2^i := by
    have hh := Nat.mod_add_div v (2^(i+1))
    rw [rem, add_comm] at hh
    exact hh.symm
  have hp : 2^i < (2:ℕ)^(i+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos i
    omega
  have hm : v - 1 = 2^(i+1) * q + (2^i - 1) := by
    have := Nat.two_pow_pos i
    omega
  have spec (j : ℕ) :
      (v &&& (v-1)).testBit j = true ↔ v.testBit j = true ∧ i < j := by
    rw [Nat.testBit_and, hm, hv, Nat.testBit_two_pow_mul_add _ hp,
        Nat.testBit_two_pow_mul_add _ (show 2^i-1 < (2:ℕ)^(i+1) by omega)]
    by_cases hj : j < i+1
    · rw [if_pos hj, if_pos hj, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp [hj, show i < j by omega]
  refine ⟨?_, spec⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy j i with lt|eq|gt
  · have hh : (v &&& (v-1)).testBit j = false :=
      Bool.eq_false_iff.mpr (fun h => low j lt ((spec j).mp h).1)
    simp [hh, Bool.eq_false_iff.mpr (low j lt), Ne.symm lt.ne]
  · subst j
    have hh : (v &&& (v-1)).testBit i = false := Bool.eq_false_iff.mpr (fun x => lt_irrefl i ((spec i).mp x).2)
    simp [hh, hit]
  · have hh : (v &&& (v-1)).testBit j = v.testBit j := by
      apply Bool.eq_iff_iff.mpr
      exact (spec j).trans (and_iff_left gt)
    simp [hh, gt.ne]

private theorem index_ok (j : ℕ) (hj : j < 64) : byteTag (2^(8*j+3)) = j := by
  have all : ∀ t : Fin 64, byteTag (2^(8*t.val+3)) = t.val := by decide +kernel
  exact all ⟨j,hj⟩

private theorem selector_bit (j : ℕ) (hj : j < 512) :
    selector.testBit j = decide (j % 8 = 3) := by
  have all : ∀ t : Fin 512, selector.testBit t.val = decide (t.val % 8 = 3) := by
    decide +kernel
  exact all ⟨j,hj⟩

private theorem peel_mem {b : ℕ} (hb : b < 64) (n v : ℕ)
    (hit : v.testBit (8*b+3) = true)
    (shape : ∀ j, v.testBit j = true → j % 8 = 3 ∧ 64 ≤ j / 8 + n) :
    b ∈ peel v n := by
  induction n generalizing v with
  | zero =>
    have := shape _ hit
    omega
  | succ n ih =>
    have nz : v ≠ 0 := by intro e; simp [e] at hit
    have ex : ∃ t, v.testBit t = true := ⟨_,hit⟩
    let i := Nat.find ex
    have le : i ≤ 8*b+3 := Nat.find_min' ex hit
    have hi : v.testBit i = true := Nat.find_spec ex
    obtain ⟨modi, sizei⟩ := shape _ hi
    obtain ⟨lo, spec⟩ := erase_low hi (fun _ hl => Nat.find_min ex hl)
    have tag : byteTag (2^i) = i/8 := by
      have hh := index_ok (i/8) (by omega)
      rwa [show 8*(i/8)+3 = i by omega] at hh
    rw [peel, if_neg (by simp [nz])]
    dsimp only
    rw [lo, tag]
    by_cases he : b = i / 8
    · exact List.mem_cons.mpr (Or.inl he)
    · apply List.mem_cons_of_mem
      refine ih _ ((spec _).mpr ⟨hit, by omega⟩) ?_
      intro j hj
      obtain ⟨h,lt⟩ := (spec j).mp hj
      have := shape _ h
      omega

private theorem below_word {n v j : ℕ} (hv : v < 2^n) (hit : v.testBit j = true) :
    j < n := by
  by_contra! hge
  exact Nat.not_le_of_lt hv (Nat.le_trans (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hge)
    (Nat.ge_two_pow_of_testBit hit))

theorem optList_mem {v b : ℕ} (hv : v < 2^(8*64)) (hb : b < 64)
    (h : digit v b = 8) : b ∈ optList v := by
  apply peel_mem hb
  · have hbit := congrArg (fun x : ℕ => x.testBit 3) h
    change (digit v b).testBit 3 = true at hbit
    unfold digit at hbit
    change ((v >>> (8*b)) % (2^8)).testBit 3 = true at hbit
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hbit
    rw [Nat.testBit_and, selector_bit _ (by omega), Bool.and_eq_true, decide_eq_true_eq]
    rw [Bool.and_eq_true] at hbit
    exact ⟨hbit.2, by omega⟩
  · intro j hj
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    have hs := below_word hv hj.1
    have hh := hj.2
    rw [selector_bit _ hs] at hh
    exact ⟨of_decide_eq_true hh, Nat.le_add_left _ _⟩
def tag (P : List ℕ) : ℕ := (P.getD 0 0 *64 + P.getD 1 0)*64+P.getD 2 0

def finish (k n : ℕ) (H P : List ℕ) (v code : ℕ) :=
  if !v.testBit 3 then code else
  let ys := optList v
  if !pairOK k H P ys then code else
  if combo k n H P ys code then
    code >>> (if code % 16 == 0 then 32 else 4+24*(code%16))
  else 0

def appRows (g : ℕ → List ℕ → ℕ → ℕ) (k t left goal : ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | a :: xs, c =>
    if (left+1)*fastPop k a < goal then c
    else
      let c' := if t &&& twinBan k a == 0 then g a (a::xs) c else c
      appRows g k t left goal xs c'

def explore (k n lo hi : ℕ) (H : List ℕ) (ys : ℕ)
    : ℕ → List ℕ → List ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, L, _, _, _, _, _, _, _, v, code => finish k n H (L++[0]) v code
  | r+1, rows, L, goal, t, d, b, cnt, cover, need, v, code =>
      let S := spread (scatter v)
      appRows (fun a next c =>
        if r == 4 && (tag (L++[a]) < lo || tag (L++[a]) >= hi) then c else
        let rq := demand k H a
        if S &&& rq != rq then c else
        let d' := d + ccHits k a
        let b' := (b &&& (0xffffffffffff ^^^ ccSet k a)) ||| ccNew k n a
        if k >= 5 && !ccTest k d' b' r then c else
        let cnt' := cnt - decFast a
        let cov' := cover ||| incFast a
        let v' := eligible k r ys cnt' cov'
        let need' := need ||| rq
        if spread (scatter v') &&& need' != need' then c else
        explore k n lo hi H ys r next (L++[a]) (goal-fastPop k a) (t &&& twinDrop k a)
          d' b' cnt' cov' need' v' c
      ) k t r goal rows code

def allP (k m n : ℕ) (H : List ℕ) (lo hi code : ℕ) : ℕ :=
  let v := yesFast k H
  explore k n lo hi H v (m-1) (options k H) [] ((if k=6 then 23 else 17)-mass k H/2)
     (twinBase k H) (ccBase k H) ccInit (hitFast k m) (covFast k H) (demand k H 0) v code

private theorem key_mono {k a b : ℕ} (ha : a < 64) (hab : key k b ≤ key k a) :
    pop k b ≤ pop k a := by
  unfold key at hab
  omega

private theorem mass_cons (k a : ℕ) (L : List ℕ) :
    mass k (a::L) = pop k a + mass k L := by simp [mass]

private theorem mass_limit {k a : ℕ} {S : List ℕ} (ha : a < 64)
    (hz : 0 ∈ S) (h : ∀ b ∈ S, key k b ≤ key k a) :
    mass k S ≤ (S.length-1)*pop k a := by
  have bnd (T : List ℕ) (ht : ∀ b ∈ T, key k b ≤ key k a) :
      mass k T ≤ T.length * pop k a := by
    induction T with
    | nil => simp [mass]
    | cons b T ih =>
      rw [mass_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun c hc => ht c (List.mem_cons_of_mem _ hc)))
        (key_mono ha (ht b (by simp)))
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hz
  have hA := bnd A (fun x hx => h x (by simp [hx]))
  have hB := bnd B (fun x hx => h x (by simp [hx]))
  have pz : pop k 0 = 0 := by simp [pop]
  simp only [mass, List.map_append, List.map_cons, pz, List.sum_append,
    List.sum_cons, zero_add, List.length_append, List.length_cons,
    ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul]
  exact Nat.add_le_add hA hB
private theorem appRows_zero {g : ℕ → List ℕ → ℕ → ℕ} (gz : ∀ a xs, g a xs 0 = 0)
    (k t left goal : ℕ) (rows : List ℕ) : appRows g k t left goal rows 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons a xs ih => simp [appRows,gz,ih]

private theorem appRows_ok {g : ℕ → List ℕ → ℕ → ℕ} (gz : ∀ a xs, g a xs 0 = 0)
    {k t left goal a c : ℕ} {rows : List ℕ} (hk : k ≤ 6)
    (ord : rows.Pairwise (fun i j => key k j < key k i)) (small : ∀ x ∈ rows, x < 64)
    (ha : a ∈ rows) (hb : t &&& twinBan k a = 0) (hg : goal ≤ (left+1)*pop k a)
    (res : appRows g k t left goal rows c ≠ 0) :
    ∃ ys d, g a ys d ≠ 0 ∧ ys.Pairwise (fun i j => key k j < key k i) ∧
        (∀ x ∈ ys, x < 64) ∧ ∀ x ∈ rows, key k x ≤ key k a → x ∈ ys := by
  induction rows generalizing c with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hb1,ho⟩ := List.pairwise_cons.mp ord
    have le : key k a ≤ key k b := by
      rcases List.mem_cons.mp ha with rfl|hs
      · exact le_rfl
      · exact (hb1 _ hs).le
    have lim := Nat.mul_le_mul_left (left+1) (key_mono (small b (by simp)) le)
    rw [appRows, fastPop_eq _ hk, if_neg (not_lt.mpr (hg.trans lim))] at res
    rcases List.mem_cons.mp ha with rfl|hs
    · simp only [hb, beq_self_eq_true, if_true] at res
      refine ⟨_, c, ?_, ord, small, fun _ h _ => h⟩
      intro bad
      rw [bad, appRows_zero gz] at res
      exact res rfl
    · obtain ⟨ys,d,hg',ho',hs',hh⟩ :=
        ih ho (fun x hx => small x (List.mem_cons_of_mem _ hx)) hs res
      refine ⟨ys,d,hg',ho',hs',?_⟩
      intro x hx hx'
      rcases List.mem_cons.mp hx with rfl|h
      · exact False.elim ((not_lt.mpr hx') (hb1 _ hs))
      · exact hh _ h hx'
private theorem tag_prefix (L R : List ℕ) (hl : 3 ≤ L.length) :
    tag (L ++ R) = tag L := by
  obtain _|⟨a,_|⟨b,_|⟨c,L⟩⟩⟩ := L <;> first | rfl | simp at hl

private theorem explore_zero (k n lo hi : ℕ) (H : List ℕ) (ys r : ℕ) (rows L : List ℕ)
    (goal t d b cnt cover need v : ℕ) :
    explore k n lo hi H ys r rows L goal t d b cnt cover need v 0 = 0 := by
  induction r generalizing rows L goal t d b cnt cover need v with
  | zero =>
    rw [explore]
    simp [finish]
  | succ r ih =>
    rw [explore]
    apply appRows_zero
    intro a next
    dsimp only
    simp only [ih, ite_self]

private theorem finish_bad {k m n v code : ℕ} {H P Q : List ℕ}
    (h : Bad k m n H P Q) (hs : k + m + n = 22) (hk : k ≤ 6)
    (hv : v < 2^(8*64)) (ho : ∀ b ∈ Q, digit v b = 8)
    (hc : finish k n H P v code ≠ 0) : False := by
  have hh (b) (hb : b ∈ Q) : b ∈ optList v :=
    optList_mem hv ((h.rowQ b hb).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
      (ho b hb)
  have hz : v.testBit 3 = true := by
    change v.testBit (8*0+3) = true
    rw [← digit_testBit _ _ (by decide : 3 < 8), ho 0 h.zQ]
    rfl
  by_cases ok : combo k n H P (optList v) code = true
  · exact combo_bad h hs hk hh ok
  · exact hc (by simp [finish,hz,pair_ok h hh,ok])
set_option maxHeartbeats 2800000 in
private theorem explore_bad {k m n lo hi : ℕ} {H P Q : List ℕ}
    (h : Bad k m n H P Q) (hs : k + m + n = 22) (hk : k ≤ 6)
    (hm : 8 ≤ m) (hmn : m ≤ n) (hlo : lo ≤ tag P) (hhi : tag P < hi)
    (r : ℕ) (rows L S : List ℕ) (goal d b cnt cover v code : ℕ)
    (he : S.length = r+1) (hz : 0 ∈ S) (hP : P = L ++ S)
    (ord : rows.Pairwise (fun i j => key k j < key k i)) (small : ∀ a ∈ rows, a < 64)
    (live : ∀ a ∈ S, a ∈ rows) (sortS : S.Pairwise (fun i j => key k j ≤ key k i))
    (hg : goal ≤ mass k S)
    (hcc : 5 ≤ k → ccOK k n H P Q L S d b) (had : admissible k m H L cnt cover)
    (hv : v < 2^(8*64) ∧ ∀ j < 64, digit v j = 0 ∨ digit v j = 8)
    (ho : ∀ y ∈ Q, digit v y = 8)
    (hc : explore k n lo hi H (yes0 k H) r rows L goal (twinState k H L)
      d b cnt cover (demands k H L) v code ≠ 0) : False := by
  induction r generalizing rows L S goal d b cnt cover v code with
  | zero =>
    obtain _|⟨a,_|⟨a',S⟩⟩ := S <;> simp only [List.length_cons, List.length_nil] at he
    · omega
    · simp only [List.mem_singleton] at hz
      subst a
      rw [explore, ← hP] at hc
      exact finish_bad h hs hk hv.1 ho hc
    · omega
  | succ r ih =>
    cases S with
    | nil => simp at he
    | cons a S =>
      rw [List.length_cons, Nat.succ.injEq] at he
      obtain ⟨le, os⟩ := List.pairwise_cons.mp sortS
      have ha := live a (by simp)
      have ha64 := small a ha
      have hz' : 0 ∈ S := by
        rcases List.mem_cons.mp hz with h0|hz'
        · subst a
          obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < S.length)
          have b0 := le x hx
          have pz : pop k 0 = 0 := by simp [pop]
          simp only [key,pz] at b0
          rwa [show x = 0 by omega] at hx
        · exact hz'
      have cap : goal ≤ (r+1)*pop k a := by
        have hcap := mass_limit ha64 hz' le
        rw [mass_cons] at hg
        rw [he,Nat.add_sub_cancel] at hcap
        rw [Nat.succ_mul]
        omega
      have ht := h.tie
      rw [hP] at ht
      rw [explore] at hc
      obtain ⟨ys,c,win,ord',small',sub⟩ :=
        appRows_ok (a := a) (by
          intro v' as'
          dsimp only
          simp only [explore_zero,ite_self]) hk ord small ha (twin_ok ht) cap hc
      dsimp only at win
      have len := h.lenP
      rw [hP, List.length_append, List.length_cons, he] at len
      have eqp : P = (L++[a])++S := by simp [hP]
      have part : (r == 4 && (tag (L++[a]) < lo || tag (L++[a]) >= hi)) = false := by
        by_cases rr : r = 4
        · have eqa : tag (L++[a]) = tag P := by
            conv => rhs; rw [eqp]
            exact (tag_prefix _ _ (by simp; omega)).symm
          simp [eqa, not_lt.mpr hlo, not_le.mpr hhi]
        · simp [rr]
      have haP : a ∈ P := by simp [hP]
      have cc (big : 5 ≤ k) := ccStep_ok h big hk (by omega) (hcc big)
      have good : (k >= 5 && !ccTest k (d + ccHits k a)
          ((b &&& (0xffffffffffff ^^^ ccSet k a)) ||| ccNew k n a) r) = false := by
        by_cases big : 5 ≤ k
        · simp [ccTest_ok h he hz' (by omega) (cc big)]
        · simp [big]
      have had' := admissible_step hk (by omega) (h.rowP a haP).1 (by omega) had
      have hv' := eligible_mask k r (cnt-hitDec a) (cover ||| covInc a) H
      have ho' := eligible_hit h hk (by omega) he hz' eqp had'
      have lmem : ∀ i ∈ L++[a], i ∈ P :=
        fun i hi' => eqp.symm ▸ (List.mem_append_left S hi')
      have req := demands_ok h hk lmem hv' ho'
      have nextReq : demands k H (L++[a]) = demands k H L ||| demand k H a := by
        simp [demands]
      have nextT : twinState k H (L++[a]) = twinState k H L &&& twinDrop k a := by
        simp [twinState]
      simp only [part, good, demand_ok h hk haP hv ho, decFast_eq ha64, incFast_eq ha64,
        req, bne_self_eq_false, Bool.false_eq_true, if_false, fastPop_eq _ hk,
        ← nextT, ← nextReq] at win
      rw [mass_cons] at hg
      exact ih ys (L++[a]) S _ _ _ _ _ _ c he hz' eqp ord' small'
        (fun x hx => sub x (live _ (List.mem_cons_of_mem _ hx)) (le x hx)) os
        (Nat.sub_le_iff_le_add'.mpr hg) cc had' hv' ho' win

theorem allP_bad {k m n : ℕ} {H P Q : List ℕ}
    (h : Bad k m n H P Q) (hs : k + m + n = 22) (hk : k ≤ 6) (hm : 8 ≤ m)
    (hmn : m ≤ n) (lo hi code : ℕ) (hlo : lo ≤ tag P) (hhi : tag P < hi)
    (hc : allP k m n H lo hi code ≠ 0) : False := by
  unfold allP at hc
  rw [yesFast_eq H hk,hitFast_eq m hk,covFast_eq H hk] at hc
  exact explore_bad h hs hk hm hmn hlo hhi (m-1) (options k H) [] P _ _ _ _ _ _ code
    (by rw [h.lenP]; omega) h.zP rfl (options_sorted H hk) (fun _ hx => options_lt hx)
    (fun a ha => options_mem hk (h.rowP a ha)) h.sortedP (Nat.sub_le_iff_le_add.mpr h.massP)
    (fun h5 => ccBase_ok h h5 hk) (admissible_init H hk (by omega)) (yes0_mask k H)
    (yes0_hit h hk) hc
def reps : ℕ → List (List ℕ)
  | 2 => [
    [0, 0],
    [2, 1]]
  | 3 => [
    [0, 0, 0],
    [2, 1, 0],
    [6, 1, 1]]
  | 4 => [
    [0, 0, 0, 0],
    [2, 1, 0, 0],
    [6, 1, 1, 0],
    [14, 1, 1, 1],
    [8, 4, 2, 1],
    [10, 5, 2, 1],
    [12, 12, 3, 3]]
  | 5 => [
    [0, 0, 0, 0, 0],
    [2, 1, 0, 0, 0],
    [6, 1, 1, 0, 0],
    [14, 1, 1, 1, 0],
    [30, 1, 1, 1, 1],
    [8, 4, 2, 1, 0],
    [10, 5, 2, 1, 0],
    [24, 4, 2, 1, 1],
    [26, 5, 2, 1, 1],
    [12, 12, 3, 3, 0],
    [20, 12, 3, 2, 1],
    [28, 12, 3, 3, 1],
    [28, 28, 3, 3, 3],
    [24, 20, 10, 5, 3]]
  | 6 => [
    [0, 0, 0, 0, 0, 0],
    [2, 1, 0, 0, 0, 0],
    [6, 1, 1, 0, 0, 0],
    [14, 1, 1, 1, 0, 0],
    [30, 1, 1, 1, 1, 0],
    [62, 1, 1, 1, 1, 1],
    [8, 4, 2, 1, 0, 0],
    [10, 5, 2, 1, 0, 0],
    [24, 4, 2, 1, 1, 0],
    [26, 5, 2, 1, 1, 0],
    [56, 4, 2, 1, 1, 1],
    [58, 5, 2, 1, 1, 1],
    [12, 12, 3, 3, 0, 0],
    [20, 12, 3, 2, 1, 0],
    [28, 12, 3, 3, 1, 0],
    [48, 12, 2, 2, 1, 1],
    [50, 13, 2, 2, 1, 1],
    [52, 12, 3, 2, 1, 1],
    [60, 12, 3, 3, 1, 1],
    [28, 28, 3, 3, 3, 0],
    [44, 28, 3, 3, 2, 1],
    [60, 28, 3, 3, 3, 1],
    [60, 60, 3, 3, 3, 3],
    [32, 16, 8, 4, 2, 1],
    [34, 17, 8, 4, 2, 1],
    [38, 17, 9, 4, 2, 1],
    [24, 20, 10, 5, 3, 0],
    [40, 20, 10, 5, 2, 1],
    [42, 21, 10, 5, 2, 1],
    [56, 20, 10, 5, 3, 1],
    [48, 48, 8, 4, 3, 3],
    [52, 48, 9, 4, 3, 3],
    [52, 52, 11, 4, 3, 3],
    [56, 52, 10, 5, 3, 3],
    [48, 40, 24, 6, 5, 3],
    [56, 40, 24, 7, 5, 3],
    [56, 56, 24, 7, 7, 3],
    [56, 56, 56, 7, 7, 7]]
  | _ => []

/- Up to six vertices, classify a triangle-free graph by deleting its last
vertex. Add that vertex back to an old representative with an independent
neighbourhood. One 24-bit record per old representative and neighbourhood
gives the new representative index in six bits, then the image of each
new label in three bits. Each record actually used is checked for range,
injectivity and exact agreement of all ordered adjacency entries. -/

private def repTable : ℕ := 0xa118e1000000000000000000a588a1000000000000000000a4351d000000000000000000000000000000aa0661000000a842dd000000000000ae1421acc09db1a221b1305db1a21db1a21a0000000000000000008d522500000000000000000051d2240000000000000000007152240000000000000000006ac2200000000000000000008d52240000000000000000008ab2200000000000000000008ea220b1a216b1a055b1a215b1a2130000000000000000008d1a2400000000000000000051d2230000000000000000007152230000006a52210000006ac21f000000000000000000a606a000000000000000000095161c00000000000000000095941c95a21595a214b1a212b1a20e0000000000000000008d116300000000000000000051d222000000000000000000a1989f0000006ac05d00000075085b000000000000000000a6069f0000000000008ab21d95161b000000000000000000b190998ea214ae2051b1a211b1a20d0000000000000000002256a00000000000000000002254df00000000000000000022569f6a52206a505f6a521f6ac21e0000000000000000009486930000000000000000009484ce00000000000000000094868e95a21395a04e95a20eb1a20c0000000000000000008caa210000008d1a200000008d1a1f00000000000000000070aa1d0000006a521c0000006ac2190000000000000000008caa1d00000089d21c0000008ab2190000000000008e94128e94110000008ea210b1a20bb1a2090000000000000000008ca15f0000008d115f0000008d1a1e00000000000000000066541b0000006a521b00000075181800000000000000000085d41b00000089d21b0000009516180000000000008cd4118e940f8d52118ea20fb1a20ab1a2080000000000000000008d115d00000089835c00000089835b00000000000070aa1c70aa1b0000004e50596a52196ac2180000000000000000008caa1a0000008a864e0000008a864d0000000000008e940e8e940d00000095304995a209b1a2070000000000000000008435590000008833590000008117580000000000008ca1598585588d1159518a58711a186ac21700000000000000000084568d00000088564d0000009422c80000000000008cd40d94b0888d520d95304895a208b1a2060000008d1a1600000031aa15000000519a15000000463a12000000711a15000000662a120000006a1a1200000068d80b0000008d1a1500000085aa12000000899a1200000088d60b0000008d1a120000008cd40b0000008d520bb1a205b1a2040000008d115500000031aa14000000519a14000000463a11000000711a14000000662a110000006a1a1168ca0b68d80a0000008d1a1300000085aa0e000000899a0e00000088d6090000008d1a0e0000008cd4090000008d520995a204b1a2030000008d11520000008ca1510000008d1151463a10463a0f00000071114e000000662a0d0000006a1a0d68ca0968d8080000008d114e00000085aa0d000000899a0d88ba0988d6080000008d1a0c0000008cd4070000008d52078ea203b1a2020000008d034b8d114b8d114a0000005183495191495191480000007103497111497111480000006a034768ca0768d8060000008d03498d11498d114800000089834788ba0788d6060000008d03478caa078cd4060000008d50428d5202b1a2018d114511a34431a1442235435191444233434631434447427111446223436621436445426a114368434268c142688b018d114481a34385a14384354289914388334288b142888ac18d11438c23428ca1428c8a818d11428d0a418d1a01b1a20000000000000000000010868c0000000000000000001084cb00000000000000000010868b11a20c11a04b11a20b11a2090000000000000000000ca80d0000000a064b0000000a064a0000000000000e140b0e140a00000011304811a20811a20600000000000000000004468a00000008464a0000001022c70000000000000cc40a10b0870d420a11304711a20711a2050000000d180c00000005a80b00000009980b00000008c6080000000d180b0000000cc4080000000d420811a20411a2030000000d110b00000005a80a00000009980a08b80808c6070000000d18090000000cc4060000000d42060e220311a2020000000d03080d11080d110700000009830608b80608c6050000000d03060ca8060cc4050000000d40420d420211a2010d110401a30305a10304350209910308330208b1020888c10d11030c23020ca1020c88810d11020d08410d180111a20000000001160600000000b40500000001320501a20301a2020000000102c500a60500b40400000001304201320201a2010110c30022c200a0c20086810110c201064101160101a200000000002042002202002201001082000441001401002200

private def repEntry (n j m : ℕ) : ℕ :=
  let off := if n = 2 then 0 else if n = 3 then 8 else if n = 4 then 32 else 144
  (repTable >>> (24 * (off + j * 2^n + m))) % 16777216

private def repImage (w i : ℕ) : ℕ := (w >>> (6+3*i)) % 8

private def repEdge (n : ℕ) (H : List ℕ) (m i j : ℕ) : Bool :=
  if i < n then
    if j < n then (H.getD i 0).testBit j else m.testBit i
  else if j < n then m.testBit j else false

private abbrev repCheck (n : ℕ) : Prop :=
  ∀ j : Fin (reps n).length, ∀ m : Fin (2^n),
    let H := (reps n).getD j.val []
    let w := repEntry n j m
    let K := (reps (n+1)).getD (w%64) []
    (∀ x y : Fin n, m.val.testBit x.val = true → m.val.testBit y.val = true →
      (H.getD x.val 0).testBit y.val ≠ true) →
    w%64 < (reps (n+1)).length ∧
    ∀ x : Fin (n+1), repImage w x < n+1 ∧
      ∀ y : Fin (n+1), (repImage w x = repImage w y → x = y) ∧
        repEdge n H m (repImage w x) (repImage w y) = (K.getD x.val 0).testBit y.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem repChecked (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 5) : repCheck n := by
  interval_cases n <;> decide +kernel

private theorem repPack (n : ℕ) (P : ℕ → Prop) :
    ∃ a < 2 ^ n, ∀ i < n, a.testBit i = true ↔ P i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := ih
    have hpow : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    by_cases h : P n
    · refine ⟨2^n ||| a,Nat.or_lt_two_pow hpow (ha.trans hpow),?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
          hi.ne',false_or,hs i hi]
      · simp [Nat.testBit_or,h]
    · refine ⟨a,ha.trans hpow,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hs i hi
      · simp [h,Nat.testBit_lt_two_pow ha]

private def repLift {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun x => (e x).castSucc) i

private theorem repLift_inj {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Function.Injective (repLift e) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [repLift]
  exact fun h => ((Fin.castSucc_ne_last _) h.symm).elim

private theorem repStep {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 5)
    (G : SimpleGraph (Fin (n+1)))
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k)
    (H : List ℕ) (hH : H ∈ reps n) (e : Equiv.Perm (Fin n))
    (hOld : ∀ i j : Fin n,
      G.Adj (e i).castSucc (e j).castSucc ↔ (H.getD i.val 0).testBit j.val = true) :
    ∃ K ∈ reps (n+1), ∃ f : Equiv.Perm (Fin (n+1)), ∀ i j : Fin (n+1),
      G.Adj (f i) (f j) ↔ (K.getD i.val 0).testBit j.val = true := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hH
  have heq : (reps n).getD j.val [] = H := (List.getD_eq_getElem _ [] j.isLt).trans hj
  let P (x : ℕ) := ∃ i : Fin n, i.val = x ∧ G.Adj (Fin.last n) (e i).castSucc
  obtain ⟨m,hm,hbit⟩ := repPack n P
  have hm' (i : Fin n) : G.Adj (Fin.last n) (e i).castSucc ↔ m.testBit i.val = true := by
    rw [hbit i i.isLt]
    exact ⟨fun h => ⟨i,rfl,h⟩, fun ⟨x,hx,h⟩ => Fin.ext hx ▸ h⟩
  have hEdge (i k : Fin (n+1)) :
      G.Adj (repLift e i) (repLift e k) ↔ repEdge n H m i.val k.val = true := by
    cases i using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => simp [repLift,repEdge]
      | cast k => simpa [repLift,repEdge,k.isLt] using hm' k
    | cast i =>
      cases k using Fin.lastCases with
      | last =>
        rw [G.adj_comm]
        simpa [repLift,repEdge,i.isLt] using hm' i
      | cast k => simpa [repLift,repEdge,i.isLt,k.isLt] using hOld i k
  have hok := repChecked n hn hn' j ⟨m,hm⟩
  rw [heq] at hok
  have hi (x y : Fin n) (hx : m.testBit x.val = true) (hy : m.testBit y.val = true) :
      (H.getD x.val 0).testBit y.val ≠ true :=
    fun h => tri _ _ _ ((hm' x).mpr hx) ((hm' y).mpr hy) ((hOld x y).mpr h)
  obtain ⟨hr,hp⟩ := hok hi
  let w := repEntry n j m
  let K := (reps (n+1)).getD (w%64) []
  let p (x : Fin (n+1)) : Fin (n+1) := ⟨repImage w x,(hp x).1⟩
  have hinj : Function.Injective p := fun x y h => ((hp x).2 y).1 (congrArg Fin.val h)
  let f := Equiv.ofBijective (repLift e ∘ p)
    (Finite.injective_iff_bijective.mp ((repLift_inj e).comp hinj))
  have hK : K ∈ reps (n+1) := List.mem_of_getElem (List.getD_eq_getElem _ [] hr).symm
  refine ⟨K,hK,f,?_⟩
  intro i k
  change G.Adj (repLift e (p i)) (repLift e (p k)) ↔ _
  rw [hEdge]
  exact Iff.of_eq (congrArg (fun b : Bool => b = true) (((hp i).2 k).2))

private theorem repPair (G : SimpleGraph (Fin 2)) :
    ∃ H ∈ reps 2, ∃ e : Equiv.Perm (Fin 2), ∀ i j : Fin 2,
      G.Adj (e i) (e j) ↔ (H.getD i.val 0).testBit j.val = true := by
  by_cases h : G.Adj 0 1
  · have h' := h.symm
    refine ⟨[2,1],by decide,Equiv.refl _,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h',Nat.testBit]
  · have h' : ¬G.Adj 1 0 := fun h' => h h'.symm
    refine ⟨[0,0],by decide,Equiv.refl _,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h',Nat.testBit]

theorem classRep {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 6)
    (G : SimpleGraph (Fin k)) (tri : G.CliqueFree 3) :
    ∃ H ∈ reps k, ∃ e : Equiv.Perm (Fin k), ∀ i j : Fin k,
      G.Adj (e i) (e j) ↔ (H.getD i.val 0).testBit j.val = true := by
  have ht (i j k : Fin k) (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)
  clear tri
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨H,hH,e,he⟩ := ih hn (by omega) (G.comap Fin.castSucc)
        (fun i j k => ht _ _ _)
      exact repStep hn (by omega) G ht H hH e he
    · have h : n = 1 := by omega
      subst n
      exact repPair G

-- Adapted from our degree-eleven proof for the order-23 case.
/-- At a maximum of a weighted sum, an allowed transposition cannot
    reverse the strict order of the two weights. -/
private theorem swap_order {X : Type} [Fintype X] [DecidableEq X]
    (w a : X → ℕ) {i j : X} (hw : w i < w j)
    (hx : (∑ k, w k * a (Equiv.swap i j k)) ≤ ∑ k, w k * a k) : a i ≤ a j := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hw
  let R : Finset X := {i,j}
  have same : (∑ k ∈ Rᶜ, w k * a (Equiv.swap i j k)) = ∑ k ∈ Rᶜ, w k * a k := by
    refine sum_congr rfl fun k hk => ?_
    have h : k ≠ i ∧ k ≠ j := by simpa [R] using hk
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  rw [← Finset.sum_add_sum_compl R, ← Finset.sum_add_sum_compl R (fun k => w k * a k),
    same, Nat.add_le_add_iff_right] at hx
  simp only [R,sum_insert (by simpa using ne : i ∉ ({j} : Finset X)),sum_singleton,
    Equiv.swap_apply_left,Equiv.swap_apply_right] at hx
  by_contra! h
  zify at hw h hx
  nlinarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr h)]

private theorem twinOff {m : ℕ} (H : List ℕ)
    {i j : Fin m} (eq : twinRows H i.val j.val = true)
    (u : Fin m) (hi : u ≠ i) (hj : u ≠ j) :
    (H.getD i.val 0).testBit u.val = (H.getD j.val 0).testBit u.val := by
  simp only [twinRows,Bool.or_eq_true,beq_iff_eq] at eq
  rcases eq with eq|eq
  · rw [eq]
  have hb := congrArg (fun w : ℕ => w.testBit u.val) eq
  have h1 : i.val ≠ u.val := fun h => hi (Fin.ext h.symm)
  have h2 : j.val ≠ u.val := fun h => hj (Fin.ext h.symm)
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false h1,
    decide_eq_false h2] at hb
  simpa using hb

private theorem twinDiag {m : ℕ} (H : List ℕ)
    (hs : ∀ i j : Fin m, (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val)
    {i j : Fin m} (eq : twinRows H i.val j.val = true) :
    (H.getD i.val 0).testBit i.val = (H.getD j.val 0).testBit j.val := by
  simp only [twinRows,Bool.or_eq_true,beq_iff_eq] at eq
  rcases eq with eq|eq
  · rw [eq,hs j i,eq]
  have h1 := congrArg (fun w : ℕ => w.testBit i.val) eq
  have h2 := congrArg (fun w : ℕ => w.testBit j.val) eq
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,decide_true,
    Bool.true_or,Bool.or_true,hs j i] at h1 h2
  cases hx : (H.getD i.val 0).testBit i.val <;>
    cases hy : (H.getD j.val 0).testBit j.val <;>
    cases hz : (H.getD i.val 0).testBit j.val <;> first | rfl | (rw [hx,hz] at h1; rw [hy,hz] at h2; contradiction)

private theorem swap_preserves {m : ℕ} (H : List ℕ)
    (hs : ∀ i j : Fin m, (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val)
    {i j : Fin m} (eq : twinRows H i.val j.val = true) :
    ∀ x y : Fin m, (H.getD x.val 0).testBit y.val =
      (H.getD (Equiv.swap i j x).val 0).testBit (Equiv.swap i j y).val := by
  intro x y
  by_cases xi : x = i
  · subst x
    rw [Equiv.swap_apply_left]
    by_cases yi : y = i
    · subst y; rw [Equiv.swap_apply_left]; exact twinDiag H hs eq
    by_cases yj : y = j
    · subst y; rw [Equiv.swap_apply_right]; exact hs i j
    rw [Equiv.swap_apply_of_ne_of_ne yi yj]
    exact twinOff H eq y yi yj
  by_cases xj : x = j
  · subst x
    rw [Equiv.swap_apply_right]
    by_cases yi : y = i
    · subst y; rw [Equiv.swap_apply_left]; exact hs j i
    by_cases yj : y = j
    · subst y; rw [Equiv.swap_apply_right]; exact (twinDiag H hs eq).symm
    rw [Equiv.swap_apply_of_ne_of_ne yi yj]
    exact (twinOff H eq y yi yj).symm
  rw [Equiv.swap_apply_of_ne_of_ne xi xj,hs x y, hs x _]
  by_cases yi : y = i
  · subst y; rw [Equiv.swap_apply_left]; exact twinOff H eq x xi xj
  by_cases yj : y = j
  · subst y; rw [Equiv.swap_apply_right]; exact (twinOff H eq x xi xj).symm
  rw [Equiv.swap_apply_of_ne_of_ne yi yj]

/-- Optimizing one score orders the rows by key and orders the columns
which are interchangeable. For rows the positional factor
is descending, while the column factor is ascending. -/
private theorem double_sort (d n : ℕ) (H : List ℕ) (G : Fin d → Fin n → Prop)
    (hs : ∀ i j : Fin n, (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val) :
    ∃ (p : Equiv.Perm (Fin d)) (q : Equiv.Perm (Fin n)),
      (∀ i j : Fin n, (H.getD i.val 0).testBit j.val =
        (H.getD (q i).val 0).testBit (q j).val) ∧
      (∀ i j : Fin d, i < j →
        (∑ k : Fin n, if G (p j) (q k) then 64+2^k.val else 0) ≤
        (∑ k : Fin n, if G (p i) (q k) then 64+2^k.val else (0:ℕ))) ∧
      (∀ i j : Fin n, i < j → twinRows H i.val j.val = true →
        (∑ k : Fin d, if G (p k) (q i) then 2^(d-1-k.val) else 0) ≤
        (∑ k : Fin d, if G (p k) (q j) then 2^(d-1-k.val) else (0:ℕ))) := by
  let r (i : Fin d) : ℕ := 2^(d-1-i.val)
  let c (j : Fin n) : ℕ := 64+2^j.val
  let row (q : Equiv.Perm (Fin n)) (i : Fin d) :=
    ∑ j : Fin n, if G i (q j) then c j else 0
  let col (p : Equiv.Perm (Fin d)) (j : Fin n) :=
    ∑ i : Fin d, if G (p i) j then r i else 0
  let keep (q : Equiv.Perm (Fin n)) := ∀ i j : Fin n,
    (H.getD i.val 0).testBit j.val = (H.getD (q i).val 0).testBit (q j).val
  let X := Equiv.Perm (Fin d) × Equiv.Perm (Fin n)
  let S : Finset X := univ.filter fun u => keep u.2
  have nonempty : S.Nonempty :=
    ⟨(Equiv.refl _,Equiv.refl _),mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  let score (u : X) := ∑ i : Fin d, r i * row u.2 (u.1 i)
  have bycol (p : Equiv.Perm (Fin d)) (q : Equiv.Perm (Fin n)) :
      score (p,q) = ∑ j : Fin n, c j * col p (q j) := by
    dsimp only [score,row,col]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases h : G (p i) (q j) <;> simp [h,mul_comm]
  obtain ⟨⟨p,q⟩,hpq,opt⟩ := exists_max_image S score nonempty
  have hq : keep q := (mem_filter.mp hpq).2
  refine ⟨p,q,hq,?_,?_⟩
  · intro i j ij
    have rji : r j < r i := Nat.pow_lt_pow_right (by decide)
      (by have := i.isLt; have := j.isLt; omega)
    apply swap_order r (fun k => row q (p k)) rji
    exact opt ((Equiv.swap j i).trans p,q) (mem_filter.mpr ⟨mem_univ _,hq⟩)
  · intro i j ij eq
    have cij : c i < c j := Nat.add_lt_add_left
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show i.val < j.val from ij)) _
    apply swap_order c (fun k => col p (q k)) cij
    let q' := (Equiv.swap i j).trans q
    have kq : keep q' := fun x y =>
      (swap_preserves H hs eq x y).trans (hq _ _)
    have h := opt (p,q') (mem_filter.mpr ⟨mem_univ _,kq⟩)
    rw [bycol,bycol] at h
    exact h

private theorem encodeRow (n : ℕ) (P : ℕ → Prop) :
    ∃ a < 2 ^ n, ∀ i < n, a.testBit i = true ↔ P i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := ih
    have hpow : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    by_cases h : P n
    · refine ⟨2^n ||| a,Nat.or_lt_two_pow hpow (ha.trans hpow),?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
          hi.ne',false_or,hs i hi]
      · simp [Nat.testBit_or,h]
    · refine ⟨a,ha.trans hpow,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hs i hi
      · simp [h,Nat.testBit_lt_two_pow ha]

private theorem digits_sum22 (m a : ℕ) (ha : a < 2 ^ m) :
    (∑ i ∈ range m, if a.testBit i then 2 ^ i else (0 : ℕ)) = a := by
  induction m generalizing a with
  | zero => simp at ha; simp [ha]
  | succ m ih =>
    have hp : 0 < (2 : ℕ)^m := by positivity
    have hu : a / 2^m < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ,mul_comm] using ha)
    have hh := ih (a % 2^m) (Nat.mod_lt _ hp)
    have hsum : (∑ i ∈ range m, if a.testBit i then 2^i else (0:ℕ)) = a % 2^m := by
      refine Eq.trans ?_ hh
      apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow,mem_range.mp hi]
    rw [sum_range_succ,hsum,Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt hu]
    conv_rhs => rw [← Nat.mod_add_div a (2^m)]
    have h : a / 2^m = 0 ∨ a / 2^m = 1 := (show ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 by omega) _ hu
    rcases h with h | h <;> simp [h]

private theorem code_key22 (d a : ℕ) (ha : a < 2 ^ d) :
    key d a = ∑ i : Fin d, if a.testBit i.val then 64+2^i.val else (0:ℕ) := by
  rw [key,pop,card_filter,sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if a.testBit i then 64+2^i else (0:ℕ))]
  conv_lhs => rhs; rw [← digits_sum22 _ a ha]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : a.testBit i <;> simp

private def colNumber (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => (if a.testBit i then 2^L.length else 0) + colNumber i L

private theorem colNumber_lt (i : ℕ) (L : List ℕ) : colNumber i L < 2 ^ L.length := by
  induction L with
  | nil => simp [colNumber]
  | cons a L ih =>
    rw [colNumber, List.length_cons, pow_succ]
    split <;> omega

private theorem colNumber_index (i : ℕ) (L : List ℕ) (d : ℕ) (hl : L.length = d) :
    colNumber i L =
    ∑ k : Fin d, if (L.getD k.val 0).testBit i then 2^(d-1-k.val) else 0 := by
  subst d
  induction L with
  | nil => simp [colNumber]
  | cons a L ih =>
    rw [colNumber, List.length_cons, Fin.sum_univ_succ, ih]
    simp [List.getD, Nat.sub_sub, Nat.add_comm]

private theorem lexBits_of_le (i j : ℕ) (L : List ℕ)
    (h : colNumber i L ≤ colNumber j L) : lexBits i j L = true := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [colNumber, colNumber] at h
    rw [lexBits]
    split
    · rename_i he
      rw [he] at h
      exact ih (Nat.le_of_add_le_add_left h)
    · rename_i he
      have hh := colNumber_lt j L
      cases ei : a.testBit i <;> cases ej : a.testBit j <;> simp [ei,ej] at he h ⊢
      omega

private theorem build_rows {k m : ℕ} (G : Fin m → Fin k → Prop)
    (hs : ∀ i j : Fin m, i < j →
      (∑ l : Fin k, if G j l then 64+2^l.val else (0:ℕ)) ≤
      (∑ l : Fin k, if G i l then 64+2^l.val else (0:ℕ))) :
    ∃ L : List ℕ, L.length = m ∧ (∀ a ∈ L, a < 2 ^ k) ∧
      (∀ i : Fin m, ∀ j : Fin k, (L.getD i.val 0).testBit j.val = true ↔ G i j) ∧
      L.Pairwise (fun a b => key k b ≤ key k a) := by
  choose row bound bits using fun i : Fin m =>
    encodeRow k (fun t => ∃ j : Fin k, j.val = t ∧ G i j)
  have hg (i : Fin m) (j : Fin k) : (row i).testBit j.val = true ↔ G i j := by
    rw [bits _ _ j.isLt]
    exact ⟨fun ⟨l,he,h⟩ => (show l = j from Fin.ext he) ▸ h, fun h => ⟨j,rfl,h⟩⟩
  refine ⟨List.ofFn row,List.length_ofFn,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact bound _
  · intro i j
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    exact hg i j
  · apply List.pairwise_ofFn.mpr
    intro i j ij
    simp only [code_key22 _ _ (bound i), code_key22 _ _ (bound j), hg]
    exact hs i j ij
theorem sort_graph {k m n : ℕ} (H : List ℕ) (A : Fin m → Fin k → Prop) (B : Fin n → Fin k → Prop)
    (hs : ∀ i j : Fin k, (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val) :
    ∃ (x : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (P Q : List ℕ),
      (∀ i j : Fin k, (H.getD i.val 0).testBit j.val =
        (H.getD (x i).val 0).testBit (x j).val) ∧
      P.length = m ∧ Q.length = n ∧
      (∀ a ∈ P, a < 2^k) ∧ (∀ a ∈ Q, a < 2^k) ∧
      (∀ i : Fin m, ∀ j : Fin k, (P.getD i.val 0).testBit j.val = true ↔ A (p i) (x j)) ∧
      (∀ i : Fin n, ∀ j : Fin k, (Q.getD i.val 0).testBit j.val = true ↔ B (q i) (x j)) ∧
      P.Pairwise (fun a b => key k b ≤ key k a) ∧
      Q.Pairwise (fun a b => key k b ≤ key k a) ∧ ties k H P := by
  obtain ⟨p,x,hx,h₁,h₂⟩ := double_sort m k H A hs
  obtain ⟨P,hP,hPlt,hPb,hPs⟩ := build_rows (fun i j => A (p i) (x j)) h₁
  let score (i : Fin n) := OrderDual.toDual
    (∑ j : Fin k, if B i (x j) then 64+2^j.val else (0:ℕ))
  let q := Tuple.sort score
  obtain ⟨Q,hQ,hQlt,hQb,hQs⟩ := build_rows (fun i j => B (q i) (x j))
    (fun _ _ hij => Tuple.monotone_sort score hij.le)
  refine ⟨x,p,q,P,Q,hx,hP,hQ,hPlt,hQlt,hPb,hQb,hPs,hQs,?_⟩
  have hc (j : Fin k) : colNumber j.val P =
      ∑ i : Fin m, if A (p i) (x j) then 2^(m-1-i.val) else 0 := by
    rw [colNumber_index _ _ m hP]
    simp only [hPb]
  intro i hi j hj he
  apply lexBits_of_le
  have ht := h₂ ⟨j,hj.trans hi⟩ ⟨i,hi⟩ hj he
  rw [← hc, ← hc] at ht
  exact ht

namespace Encoding
/- The two-neighborhood signature and saturation arguments follow @git-xuan's
   merged reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2. -/
variable {k m n : ℕ} {K : SimpleGraph (Fin 22)}
  {X U V : Finset (Fin 22)} {H P Q : List ℕ}
  {x : Fin k ≃ X} {p : Fin m ≃ U} {q : Fin n ≃ V}

structure Parts (K : SimpleGraph (Fin 22)) (X U V : Finset (Fin 22)) : Prop where
  sat : Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K
  rest : X = (U ∪ V)ᶜ
  sep : Disjoint U V
  left : ∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j
  right : ∀ i ∈ V, ∀ j ∈ V, ¬ K.Adj i j

theorem Parts.symm (D : Parts K X U V) : Parts K X V U :=
  ⟨D.sat, D.rest.trans (by rw [union_comm]), D.sep.symm, D.right, D.left⟩

theorem Parts.xu (D : Parts K X U V) {i : Fin 22} (h : i ∈ X) : i ∉ U := by
  rw [D.rest, mem_compl] at h
  exact fun hi => h (mem_union_left V hi)

theorem Parts.all (D : Parts K X U V) (i : Fin 22) : i ∈ X ∨ i ∈ U ∨ i ∈ V := by
  simp only [D.rest, mem_compl, mem_union]
  tauto

theorem Parts.tri (D : Parts K X U V) {i j l : Fin 22}
    (ij : K.Adj i j) (il : K.Adj i l) (jl : K.Adj j l) : False :=
  D.sat.1 _ (is3Clique_triple_iff.mpr ⟨ij,il,jl⟩)

theorem Parts.common (D : Parts K X U V) {i j : Fin 22} (ne : i ≠ j) (hn : ¬ K.Adj i j) :
    ∃ l, K.Adj i l ∧ K.Adj j l := by
  obtain ⟨s, hi, hj, a, b⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) D.sat ne hn
  have cs := a.card_eq
  rw [card_insert_of_notMem hi] at cs
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < s.card by omega)
  exact ⟨l, a.1 (mem_insert_self ..) (mem_insert_of_mem hl) (fun e => hi (e ▸ hl)),
    b.1 (mem_insert_self ..) (mem_insert_of_mem hl) (fun e => hj (e ▸ hl))⟩

theorem Parts.sum (D : Parts K X U V) (f : Fin 22 → ℕ) :
    (∑ i, f i) = (∑ i ∈ X, f i) + (∑ i ∈ U, f i) + ∑ i ∈ V, f i := by
  rw [add_assoc, ← sum_union D.sep, D.rest, sum_compl_add_sum]

theorem sumIdx (e : Fin m ≃ U) (f : Fin 22 → ℕ) :
    (∑ i ∈ U, f i) = ∑ i, f (e i) :=
  ((e.sum_comp fun j : U => f j).trans (sum_coe_sort U f)).symm

structure Rows (K : SimpleGraph (Fin 22)) (x : Fin k ≃ X) (p : Fin m ≃ U) (P : List ℕ) : Prop where
  len : P.length = m
  bd : ∀ a ∈ P, a < 2 ^ k
  bit : ∀ i : Fin m, ∀ j : Fin k,
    (P.getD i.val 0).testBit j.val = true ↔ K.Adj (p i) (x j)

theorem sumTable (L : List ℕ) (hl : L.length = m) (f : ℕ → ℕ) :
    (L.map f).sum = ∑ i : Fin m, f (L.getD i.val 0) := by
  subst m
  have h := List.ofFn_get L
  calc
    _ = ((List.ofFn L.get).map f).sum := by rw [h]
    _ = _ := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [List.getD_eq_get, Function.comp_apply]

theorem countTable (L : List ℕ) (hl : L.length = m) (f : ℕ → Bool) :
    (L.filter f).length = ∑ i : Fin m, if f (L.getD i.val 0) then (1:ℕ) else 0 := by
  rw [← sumTable L hl (fun j => if f j then 1 else 0)]
  clear hl
  induction L with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih, add_comm]

theorem bitZero {a : ℕ} (bd : a < 2 ^ k) (h : ∀ i : Fin k, a.testBit i.val ≠ true) :
    a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have := h ⟨i,hi⟩
    simpa using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le bd (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))]
    simp

theorem andZero {a b : ℕ} (bd : a < 2 ^ k) :
    a &&& b = 0 ↔ ∀ i : Fin k, a.testBit i.val = true → b.testBit i.val = true → False := by
  constructor
  · intro h i hi hj
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simp [Nat.testBit_and, hi, hj] at e
  · intro h
    apply bitZero ((show a &&& b ≤ a from Nat.and_le_left).trans_lt bd)
    intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact h i hi.1 hi.2

theorem Rows.member (R : Rows K x p P) (i : Fin m) : P.getD i.val 0 ∈ P := by
  rw [List.getD_eq_getElem _ _ (by rw [R.len]; exact i.isLt)]
  exact List.getElem_mem ..

theorem Rows.atIdx (R : Rows K x p P) {a} (h : a ∈ P) :
    ∃ i : Fin m, P.getD i.val 0 = a := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, by rw [← R.len]; exact hi⟩,(List.getD_eq_getElem _ _ hi).trans e⟩

theorem Rows.empty (R : Rows K x p P) (h : ∃ i ∈ U, ∀ j ∈ X, ¬ K.Adj i j) : 0 ∈ P := by
  obtain ⟨i, hi, no⟩ := h
  obtain ⟨r, hr⟩ := p.surjective ⟨i,hi⟩
  have he : P.getD r.val 0 = 0 := by
    refine bitZero (R.bd _ (R.member r)) (fun j b => ?_)
    have e := (R.bit r j).mp b
    rw [hr] at e
    exact no _ (x j).property e
  exact he ▸ R.member r

theorem Rows.disj (R : Rows K x p P) (S : Rows K x q Q) (i : Fin m) (j : Fin n) :
    P.getD i.val 0 &&& Q.getD j.val 0 = 0 ↔
      ∀ l ∈ X, K.Adj (p i) l → K.Adj (q j) l → False := by
  rw [andZero (R.bd _ (R.member i))]
  simp only [R.bit, S.bit]
  constructor
  · intro h l hl
    obtain ⟨t, ht⟩ := x.surjective ⟨l,hl⟩
    simpa only [ht] using h t
  · exact fun h t => h _ (x t).property

theorem Parts.cross (D : Parts K X U V) (R : Rows K x p P) (S : Rows K x q Q)
    (i : Fin m) (j : Fin n) :
    P.getD i.val 0 &&& Q.getD j.val 0 = 0 ↔ K.Adj (p i) (q j) := by
  rw [R.disj S]
  refine ⟨fun h => ?_, fun e l _ => D.tri e⟩
  have hi := (p i).property
  have hj := (q j).property
  by_contra hn
  have ne : (p i).val ≠ (q j).val := fun e => disjoint_left.mp D.sep hi (e.symm ▸ hj)
  obtain ⟨l, il, jl⟩ := D.common ne hn
  rcases D.all l with hx|hu|hv
  · exact h l hx il jl
  · exact D.left _ hi _ hu il
  · exact D.right _ hj _ hv jl

theorem Parts.rowClean (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P) :
    ∀ a ∈ P, clean k H a := by
  intro a ha
  refine ⟨R.bd a ha, ?_⟩
  obtain ⟨i, rfl⟩ := R.atIdx ha
  intro j hj b
  rw [R.disj T i ⟨j,hj⟩]
  exact fun l _ => D.tri ((R.bit i ⟨j,hj⟩).mp b)

theorem Parts.maskCov (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) : cov k H P Q := by
  intro a ha j hj b e
  obtain ⟨i, rfl⟩ := R.atIdx ha
  let t : Fin k := ⟨j,hj⟩
  have ne : (p i).val ≠ (x t).val :=
    fun h => D.xu (x t).property (h ▸ (p i).property)
  have no : ¬ K.Adj (p i) (x t) := fun h =>
    Bool.false_ne_true (b.symm.trans ((R.bit i t).mpr h))
  obtain ⟨l, il, jl⟩ := D.common ne no
  rcases D.all l with hx|hu|hv
  · exact ((R.disj T i t).mp e l hx il jl).elim
  · exact (D.left _ (p i).property _ hu il).elim
  · obtain ⟨r, hr⟩ := q.surjective ⟨l,hv⟩
    refine ⟨_, S.member r, (D.cross R S i r).mpr ?_, (S.bit r t).mpr ?_⟩
    · rw [hr]
      exact il
    · rw [hr]
      exact jl.symm

theorem Rows.shared (R : Rows K x p P) (i j : Fin k) (l : Fin 22) (hl : l ∈ U)
    (il : K.Adj (x i) l) (jl : K.Adj (x j) l) :
    ∃ a ∈ P, a.testBit i.val = true ∧ a.testBit j.val = true := by
  obtain ⟨r, hr⟩ := p.surjective ⟨l,hl⟩
  refine ⟨_, R.member r, (R.bit r i).mpr ?_, (R.bit r j).mpr ?_⟩
  · rw [hr]
    exact il.symm
  · rw [hr]
    exact jl.symm

theorem Parts.xCov (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) :
    ∀ i < k, ∀ j < i, (H.getD i 0).testBit j = false → (H.getD i 0 &&& H.getD j 0) = 0 →
      ∃ a ∈ P ++ Q, a.testBit i = true ∧ a.testBit j = true := by
  intro i hi j hj b e
  let s : Fin k := ⟨i,hi⟩
  let t : Fin k := ⟨j,lt_trans hj hi⟩
  have ne : (x s).val ≠ (x t).val :=
    fun h => (Nat.ne_of_lt hj) (congrArg Fin.val (x.injective (Subtype.ext h))).symm
  have no : ¬ K.Adj (x s) (x t) := fun h =>
    Bool.false_ne_true (b.symm.trans ((T.bit s t).mpr h))
  obtain ⟨l, il, jl⟩ := D.common ne no
  rcases D.all l with hx|hu|hv
  · exact ((T.disj T s t).mp e l hx il jl).elim
  · obtain ⟨a, ha, e⟩ := R.shared s t l hu il jl
    exact ⟨a,List.mem_append_left _ ha,e⟩
  · obtain ⟨a, ha, e⟩ := S.shared s t l hv il jl
    exact ⟨a,List.mem_append_right _ ha,e⟩

def edge (K : SimpleGraph (Fin 22)) (i j : Fin 22) : ℕ := if K.Adj i j then 1 else 0

theorem edge_symm (K : SimpleGraph (Fin 22)) (i j : Fin 22) : edge K i j = edge K j i := by
  simp only [edge, K.adj_comm i j]

theorem edge_sum (K : SimpleGraph (Fin 22)) (i : Fin 22) : (∑ j, edge K i j) = K.degree i := by
  rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter]
  rfl

theorem Rows.popSum (R : Rows K x p P) (i : Fin m) :
    pop k (P.getD i.val 0) = ∑ j ∈ X, edge K (p i) j := by
  unfold pop
  rw [card_filter, ← Fin.sum_univ_eq_sum_range, sumIdx x]
  simp only [R.bit, edge]

theorem Rows.colSum (R : Rows K x p P) (i : Fin k) :
    col P i.val = ∑ j ∈ U, edge K (x i) j := by
  unfold col
  rw [countTable _ R.len, sumIdx p]
  exact sum_congr rfl fun j _ => by rw [edge_symm]; simp only [edge, R.bit]

theorem Rows.massSum (R : Rows K x p P) :
    mass k P = ∑ i ∈ U, ∑ j ∈ X, edge K i j := by
  unfold mass
  rw [sumTable _ R.len, sumIdx p]
  simp only [R.popSum]

theorem Parts.crossSum (D : Parts K X U V) (R : Rows K x p P) (S : Rows K x q Q)
    (i : Fin m) :
    Q.length - meet (P.getD i.val 0) Q = ∑ j ∈ V, edge K (p i) j := by
  suffices h : (∑ j ∈ V, edge K (p i) j) + meet (P.getD i.val 0) Q = Q.length by omega
  unfold meet
  rw [countTable _ S.len, sumIdx q, ← sum_add_distrib, S.len]
  have hs : (∑ _ : Fin n, (1:ℕ)) = n := by simp
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun j _ => ?_
  by_cases h : K.Adj (p i) (q j) <;> simp [edge, D.cross R S, h, -List.getD_eq_getElem?_getD]

theorem Parts.degP (D : Parts K X U V) (R : Rows K x p P) (S : Rows K x q Q)
    (i : Fin m) : deg k (P.getD i.val 0) Q = K.degree (p i) := by
  have zz : (∑ j ∈ U, edge K (p i) j) = 0 :=
    sum_eq_zero fun j hj => if_neg (D.left _ (p i).property _ hj)
  unfold deg
  rw [R.popSum, D.crossSum R S, ← edge_sum, D.sum, zz, add_zero]

theorem Parts.degX (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) (i : Fin k) :
    colDeg k H P Q i.val = K.degree (x i) := by
  unfold colDeg
  rw [T.popSum, R.colSum, S.colSum, ← edge_sum, D.sum]

theorem countLo (L : List ℕ) (hl : L.length = m) (f : ℕ → ℕ) :
    lo (L.map f) = ∑ i : Fin m, if f (L.getD i.val 0) ≤ 7 then (1:ℕ) else 0 := by
  rw [← sumTable L hl (fun j => if f j ≤ 7 then 1 else 0)]
  clear hl
  unfold lo
  induction L with
  | nil => rfl
  | cons a l ih => by_cases h : f a ≤ 7 <;> simp [h, ih, add_comm]

theorem Parts.few (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9) :
    lo (P.map (fun a => deg k a Q)) + lo (Q.map (fun b => deg k b P)) +
    lo ((List.range k).map (colDeg k H P Q)) ≤ 9 := by
  rw [card_filter, D.sum, sumIdx x, sumIdx p, sumIdx q] at few
  rw [countLo _ R.len, countLo _ S.len, countLo _ (List.length_range (n:=k))]
  have rg (i : Fin k) : (List.range k).getD i.val 0 = i.val := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  simp only [D.degP R S, D.symm.degP S R, rg, D.degX T R S]
  omega

theorem Parts.massIdentity (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) :
    17 ≤ mass k P + mass k H / 2 ∧
    K.edgeFinset.card = (∑ i ∈ V, K.degree i) + (mass k P + mass k H / 2) := by
  let c (i : Fin 22) := decide (i ∈ V)
  let f (i j : Fin 22) := if K.Adj i j ∧ c i = c j then (1:ℕ) else 0
  have frm (i j : Fin 22) : f i j + (if i ∈ V then edge K i j else 0) +
      (if j ∈ V then edge K i j else 0) = edge K i j := by
    by_cases a : i ∈ V <;> by_cases b : j ∈ V
    · simp [f, edge, D.right i a j b]
    all_goals simp [f, c, a, b, edge]
  have first : (∑ i, ∑ j, if i ∈ V then edge K i j else 0) =
      ∑ i ∈ V, K.degree i := by
    simp_rw [← ite_sum_zero, edge_sum]
    rw [← sum_filter]
    simp
  have second : (∑ i, ∑ j, if j ∈ V then edge K i j else 0) =
      ∑ i ∈ V, K.degree i := by
    rw [sum_comm, ← first]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [edge_symm]
  have total := sum_congr (s₁ := univ) rfl
    (fun i _ => sum_congr (s₁ := univ) rfl (fun j _ => frm i j))
  simp only [sum_add_distrib, first, second, edge_sum, K.sum_degrees_eq_twice_card_edges] at total
  have row (i) (hi : i ∉ V) : (∑ j, f i j) =
      (∑ j ∈ X, edge K i j) + ∑ j ∈ U, edge K i j := by
    rw [D.sum]
    have ff (j) (hj : j ∉ V) : f i j = edge K i j := by simp [f,c,hi,hj,edge]
    have z : (∑ j ∈ V, f i j) = 0 := sum_eq_zero fun j hj => by simp [f,c,hi,hj]
    rw [z, add_zero]
    exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => ff j (D.symm.xu hj))
      (sum_congr rfl fun j hj => ff j (disjoint_left.mp D.sep hj))
  have mz : (∑ i ∈ V, ∑ j, f i j) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ V
    · simp [f, D.right _ hi _ hj]
    · simp [f,c,hi,hj]
  have mx : (∑ i ∈ X, ∑ j, f i j) = mass k H + mass k P := by
    rw [T.massSum, R.massSum, sum_comm (s := U)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [row i (D.symm.xu hi)]
    exact congrArg _ (sum_congr rfl fun j _ => edge_symm K i j)
  have mp : (∑ i ∈ U, ∑ j, f i j) = mass k P := by
    rw [R.massSum]
    apply sum_congr rfl
    intro i hi
    rw [row i (disjoint_left.mp D.sep hi)]
    have z : (∑ j ∈ U, edge K i j) = 0 :=
      sum_eq_zero fun j hj => if_neg (D.left _ hi _ hj)
    rw [z, add_zero]
  have hm : (∑ i, ∑ j, f i j) = mass k H + mass k P + mass k P := by
    rw [D.sum, mx, mp, mz, add_zero]
  have h : 34 ≤ ∑ i, ∑ j, f i j := floor c
  omega

private def Parts.idx (D : Parts K X U V) (x : Fin k ≃ X) (p : Fin m ≃ U) (q : Fin n ≃ V)
    (i : Fin 22) : ℕ :=
  if hx : i ∈ X then (x.symm ⟨i,hx⟩).val
  else if hu : i ∈ U then k + (p.symm ⟨i,hu⟩).val
  else k + m + (q.symm ⟨i,((D.all i).resolve_left hx).resolve_left hu⟩).val

private theorem Parts.idxX (D : Parts K X U V) (i : Fin k) :
    D.idx x p q (x i) = i.val := by
  simp [Parts.idx]

private theorem Parts.idxP (D : Parts K X U V) (i : Fin m) :
    D.idx x p q (p i) = k + i.val := by
  have hx : (p i).val ∉ X := fun h => D.xu h (p i).property
  simp [Parts.idx,hx]

private theorem Parts.idxQ (D : Parts K X U V) (i : Fin n) :
    D.idx x p q (q i) = k + m + i.val := by
  have hx : (q i).val ∉ X := fun h => D.symm.xu h (q i).property
  have hu : (q i).val ∉ U := fun h => disjoint_left.mp D.sep h (q i).property
  simp [Parts.idx,hx,hu]

private theorem Parts.idx_cases (D : Parts K X U V)
    (x : Fin k ≃ X) (p : Fin m ≃ U) (q : Fin n ≃ V) (i : Fin 22) :
    (∃ a, (x a).val = i) ∨ (∃ b, (p b).val = i) ∨ ∃ c, (q c).val = i := by
  rcases D.all i with h|h|h
  · exact Or.inl ⟨x.symm ⟨i,h⟩,by simp⟩
  · exact Or.inr (Or.inl ⟨p.symm ⟨i,h⟩,by simp⟩)
  · exact Or.inr (Or.inr ⟨q.symm ⟨i,h⟩,by simp⟩)

private theorem Parts.sum_idx (D : Parts K X U V)
    (x : Fin k ≃ X) (p : Fin m ≃ U) (q : Fin n ≃ V) (size : k + m + n = 22) (f : ℕ → ℕ) :
    (∑ i, f (D.idx x p q i)) = ∑ z ∈ range 22, f z := by
  rw [D.sum, sumIdx x, sumIdx p, sumIdx q]
  simp only [D.idxX, D.idxP, D.idxQ]
  rw [show range 22 = range (k + m + n) from congrArg range size.symm,
    sum_range_add, sum_range_add, Fin.sum_univ_eq_sum_range f,
    Fin.sum_univ_eq_sum_range (fun i => f (k+i)),
    Fin.sum_univ_eq_sum_range (fun i => f (k+m+i))]

private theorem Parts.adj_idx (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) (i j : Fin 22) :
    rel k m H P Q (D.idx x p q i) (D.idx x p q j) = true ↔ K.Adj i j := by
  rcases D.idx_cases x p q i with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases D.idx_cases x p q j with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩ <;>
      simp only [D.idxX,D.idxP,D.idxQ,rel] <;> split_ifs <;> try omega
  · exact T.bit a b
  · simpa only [Nat.add_sub_cancel_left] using (R.bit b a).trans (K.adj_comm _ _)
  · simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using (S.bit b a).trans (K.adj_comm _ _)
  · simpa only [Nat.add_sub_cancel_left] using R.bit a b
  · simp [D.left _ (p a).property _ (p b).property]
  · simpa only [Nat.add_assoc, Nat.add_sub_cancel_left, beq_iff_eq] using D.cross R S a b
  · simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using S.bit a b
  · simpa only [Nat.add_assoc, Nat.add_sub_cancel_left, beq_iff_eq] using
      (D.cross R S b a).trans (K.adj_comm _ _)
  · simp [D.right _ (q a).property _ (q b).property]

theorem Parts.bad (D : Parts K X U V) (T : Rows K x x H) (R : Rows K x p P)
    (S : Rows K x q Q) (size : k + m + n = 22)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) :
    ∀ w, 34 ≤ cost k m H P Q w := by
  intro w
  let f (z t : ℕ) := if rel k m H P Q z t = true ∧ w.testBit z = w.testBit t then (1:ℕ) else 0
  have hc : 34 ≤ ∑ i, ∑ j, f (D.idx x p q i) (D.idx x p q j) := by
    simp only [f,D.adj_idx T R S]
    exact floor (fun i => w.testBit (D.idx x p q i))
  refine hc.trans_eq ?_
  calc
    _ = ∑ i, ∑ t ∈ range 22, f (D.idx x p q i) t :=
      sum_congr rfl fun i _ => D.sum_idx x p q size (f (D.idx x p q i))
    _ = cost k m H P Q w :=
      D.sum_idx x p q size (fun z => ∑ t ∈ range 22, f z t)

theorem validRep {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 6) :
    ∀ H ∈ reps k, H.length = k ∧ ∀ a ∈ H, a < 2 ^ k := by
  interval_cases k <;> decide +kernel

theorem Parts.encode (D : Parts K X U V) (x₀ : Fin k ≃ X)
    (p₀ : Fin m ≃ U) (q₀ : Fin n ≃ V) (hk : 2 ≤ k) (hk' : k ≤ 6) :
    ∃ H ∈ reps k, ∃ (P Q : List ℕ) (x : Fin k ≃ X) (p : Fin m ≃ U) (q : Fin n ≃ V),
      Rows K x x H ∧ Rows K x p P ∧ Rows K x q Q ∧
      P.Pairwise (fun a b => key k b ≤ key k a) ∧
      Q.Pairwise (fun a b => key k b ≤ key k a) ∧ ties k H P := by
  let f : Fin k ↪ Fin 22 := ⟨fun i => (x₀ i).val, Subtype.val_injective.comp x₀.injective⟩
  have htri : (K.comap f).CliqueFree 3 :=
    D.sat.1.comap (SimpleGraph.Embedding.comap f K).isContained
  obtain ⟨H, mem, e, he⟩ := classRep hk hk' _ htri
  let z := e.trans x₀
  change ∀ i j : Fin k, K.Adj (z i) (z j) ↔ (H.getD i.val 0).testBit j.val = true at he
  have hs (i j : Fin k) : (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val := by
    exact Bool.eq_iff_iff.mpr ((he i j).symm.trans ((K.adj_comm _ _).trans (he j i)))
  obtain ⟨xx,pp,qq,P,Q,hh,hp,hq,bp,bq,rp,rq,sp,sq,tie⟩ := sort_graph H
    (fun i j => K.Adj (p₀ i) (z j)) (fun i j => K.Adj (q₀ i) (z j)) hs
  obtain ⟨lh,bh⟩ := validRep hk hk' H mem
  refine ⟨H,mem,P,Q,xx.trans z,pp.trans p₀,qq.trans q₀,
    ⟨lh,bh,?_⟩,⟨hp,bp,rp⟩,⟨hq,bq,rq⟩,sp,sq,tie⟩
  intro i j
  rw [hh]
  exact (he (xx i) (xx j)).symm

end Encoding
open Encoding
theorem graph_bad {k m n : ℕ} (K : SimpleGraph (Fin 22))
    (sat : Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K)
    {u v : Fin 22} (uv : K.Adj u v) (du : K.degree u = m) (dv : K.degree v = n)
    (size : k + m + n = 22) (hk : 2 ≤ k) (hk' : k ≤ 6)
    (bounds : ∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 12)
    (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9)
    (nine : 5 ≤ k → ∀ i, K.degree i ≤ 9)
    (capQ : 5 ≤ k → ∀ i, K.Adj v i → K.degree i ≤ 8)
    (capP : k = 6 → ∀ i, K.Adj u i → K.degree i ≤ 8)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    (extra : k = 6 → 23 + (∑ j ∈ K.neighborFinset v, K.degree j) ≤ K.edgeFinset.card) :
    ∃ H ∈ reps k, ∃ P Q, Bad k m n H P Q := by
  let U := K.neighborFinset u
  let V := K.neighborFinset v
  let X := (U ∪ V)ᶜ
  have tri {i j l : Fin 22} (ij : K.Adj i j) (il : K.Adj i l) (jl : K.Adj j l) : False :=
    sat.1 _ (is3Clique_triple_iff.mpr ⟨ij,il,jl⟩)
  have D : Parts K X U V := by
    refine ⟨sat,rfl,disjoint_left.mpr ?_,?_,?_⟩
    · exact fun i hi hi' => tri uv ((K.mem_neighborFinset u i).mp hi) ((K.mem_neighborFinset v i).mp hi')
    · exact fun i hi j hj => tri ((K.mem_neighborFinset u i).mp hi) ((K.mem_neighborFinset u j).mp hj)
    · exact fun i hi j hj => tri ((K.mem_neighborFinset v i).mp hi) ((K.mem_neighborFinset v j).mp hj)
  have cu : U.card = m := (K.card_neighborFinset_eq_degree u).trans du
  have cv : V.card = n := (K.card_neighborFinset_eq_degree v).trans dv
  have cx : X.card = k := by
    rw [D.rest, card_compl, card_union_of_disjoint D.sep, cu, cv, Fintype.card_fin]
    omega
  obtain ⟨H, mem, P, Q, x, p, q, T, R, S, sp, sq, tie⟩ := D.encode
    (equivFinOfCardEq cx).symm (equivFinOfCardEq cu).symm (equivFinOfCardEq cv).symm hk hk'
  refine ⟨H,mem,P,Q,T.len,R.len,S.len,?_,?_,D.rowClean T R,D.symm.rowClean T S,
    D.maskCov T R S,D.symm.maskCov T S R,?_,?_,?_,D.few T R S few,?_,
    (D.symm.massIdentity T S floor).1,sp,sq,tie,D.bad T R S size floor,D.xCov T R S⟩
  · exact R.empty ⟨v,(K.mem_neighborFinset u v).mpr uv,
      fun i hi h => D.symm.xu hi ((K.mem_neighborFinset v i).mpr h)⟩
  · exact S.empty ⟨u,(K.mem_neighborFinset v u).mpr uv.symm,
      fun i hi h => D.xu hi ((K.mem_neighborFinset u i).mpr h)⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := R.atIdx ha
    rw [D.degP R S]
    split
    · exact ⟨(bounds _).1,capP ‹k = 6› _ ((K.mem_neighborFinset u _).mp (p i).property)⟩
    · exact bounds _
  · intro a ha
    obtain ⟨i,rfl⟩ := S.atIdx ha
    rw [D.symm.degP S R]
    split
    · exact ⟨(bounds _).1,capQ ‹5 ≤ k› _ ((K.mem_neighborFinset v _).mp (q i).property)⟩
    · exact bounds _
  · intro i hi
    rw [D.degX T R S ⟨i,hi⟩]
    split
    · exact ⟨(bounds _).1,nine ‹5 ≤ k› _⟩
    · exact bounds _
  · obtain ⟨low, h⟩ := D.massIdentity T R floor
    split
    · have h' := extra ‹k = 6›
      change 23 + (∑ j ∈ V, K.degree j) ≤ K.edgeFinset.card at h'
      omega
    · exact low
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
theorem noBad {k m n : ℕ} (h : k + m + n = 22) (hk : 2 ≤ k) (hm : 8 ≤ m)
    (hmn : m ≤ n) {H P Q : List ℕ} (mem : H ∈ reps k)
    (bad : Bad k m n H P Q) : False := by
  have up : k ≤ 6 := by omega
  have top : tag P < 262144 := by
    have row (i : ℕ) (hi : i < 3) : P.getD i 0 < 64 := by
      have g : i < P.length := by rw [bad.lenP]; omega
      rw [List.getD_eq_getElem P 0 g]
      exact (bad.rowP P[i] (List.mem_of_getElem rfl)).1.trans_le
        (show 2 ^ k ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide) up)
    unfold tag
    have := row 0 (by decide)
    have := row 1 (by decide)
    have := row 2 (by decide)
    omega
  have s (a b w : ℕ) (hc : allP k m n H a b w ≠ 0) (hb : tag P < b) : tag P < a :=
    Nat.lt_of_not_ge (fun ha => allP_bad bad h up hm hmn a b w ha hb hc)
  have z := Nat.not_lt_zero (tag P)
  have shape : (k = 2 ∧ m = 8 ∧ n = 12) ∨
      (k = 2 ∧ m = 9 ∧ n = 11) ∨
      (k = 2 ∧ m = 10 ∧ n = 10) ∨
      (k = 3 ∧ m = 8 ∧ n = 11) ∨
      (k = 3 ∧ m = 9 ∧ n = 10) ∨
      (k = 4 ∧ m = 8 ∧ n = 10) ∨
      (k = 4 ∧ m = 9 ∧ n = 9) ∨
      (k = 5 ∧ m = 8 ∧ n = 9) ∨
      (k = 6 ∧ m = 8 ∧ n = 8) := by interval_cases k <;> simp <;> omega
  rcases shape with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z (s 0 262144 0x100381f0000203f00003c1f00 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1000430e0 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact z (s 0 262144 0x1c0080040c000004000303f00c0080040c004004000303f0000303f0000223f00c0040040c0830050c0000030c0040080c00040f0c00800400030030000303f00003c0700c008008000307f00000a1f00c083005000223f00c00040f0003c0700c00c0040c00c0040003c0700c0100080003c070000121f00003c070000383f0000a1f0004006200383f0000383f0000221f00c0100080003c070000b00400400c200343f0000343f0087c200f0002c3f00003c3f00 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c0100040c0170210c0000030c0000060c0100040c00c0050c0170200c0100030 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c004001000040040c0100080c0100090 (by decide +kernel) top)
    · exact z (s 0 262144 0x100040020000400400004002000040020000400400004004000040040000400200004002000040020000400400004008000040040c00c004000343f1000040020c010001000040080c0100080c0100080c08060e0c08060e000460e0080012 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x100040020 (by decide +kernel) top)
    · exact z (s 0 262144 0x10004004000040040000400800008004000080040c0080010c01c004000040080c00c002000080040c00c00100004004000080080c00c0010c01c0080c0140020c01c00100008004000080040c01c001000080040c0000040c01c002000b0040040032 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have top := s 128988 262144 0x100200100c0140080c1000100007c0e00c0140040c00c0100c0080100007c0e00007c0e0000400200007c070000500600007c0e0000600600007c0e0000600600c0cc00800040020001c081f000400200c014008000683e00007c0e00c014010000783e0000500600c014008000703e00007c0e00007c0e00c0140100007c0e00c014010000703e00007c0e0000703e00c00001f0c01000800060060000600600c00c010000703e000040020000780e00c010010000780e00007c0e00007c0e00007c0e00007c0e00007c0e00007c0e00007c0e0000703e00007c0e0000703e00007c0e00007c0e0000783e00007c0e0000703e00c00001f000583e00007c0e0000481f0080302007c0e0000783e0000783e00c00041f000783e00c00001f0c00c010000740e00c0100080c00c0100c0c0018000703e0000643e00007c0e00007c0e00c0100100007c0e00007c0e00007c0e00007c0e00007c0e00007c0e00007c0e0000703e00007c0e0000481f0080302007c0e00007c0e0000743e00007c0e0000743e00c0c001f0c0907e00c08c7e0000b0240047e02c08c7e00006c3e00006c3e00007c3e00007c3e00c0c001f0 (by decide +kernel) top
      exact z (s 0 128988 0x1c1000100c10001f0c1000100c10001f0c1000100c1000080c1000100c10001f0c1000100c1000100c0cc0080c0080080c0080080c100010000607e00c0080080c100010000607e00c100010000607e00c0100080c0cc0080c0c80040c0c80100c00001f0c1000100007c0e00c1000100c0140040c1000100007c0e00007c0e00c1000100007c0e00007c0e00c0cc0080c0100100c1000100007c0e00007c0e00c0cc0080007c0e00c0140100c00001f0c1000100c1000100006081f0007c160000703e00c0cc0080c1000100c0140040c1000100007c0e00007c0e00c1000100007c0e00007c0e00c0cc0080c0100100c1000100007c0e00007c0e00c0cc0080007c0e00c0140100c00001f000703e00c014008000703e00007c0e00c014010000703e0000703e0000703e00c00001f000683e0000683e00c00001f0c10000a0c1000100c0040080c100010000607e00c1000100c0100080c0cc0080c1000100c100010000400200c0140100c1000100c0100080c0cc008000200200c0140100c0cc008000c02000401f2c0100100c0800200c1000100c0140040c1000100c008010000600600c1000100c1000100c1000100c0140040c008010000600600c100010000600600c100010000200200007c0e00c0cc0080c0100100c100010000200200007c0e0000e07e00c0100100c008010000400200007c0e0000600600007c0e00c0cc0080007c0e00c0140100c00001f00020010000740e0000600600c100010000400200007c0e0000200200007c0e00007c0e00007c0e0000400200c010010000703e00007c0e00007c0e0000703e00007c0e0000703e00c00001f000200100c00c0100c00c0080c00c0100007c0e000040020000780e000060060000780e0000780e00007c0e0000400200c010010000683e00007c0e00007c0e0000b033004018200400200c010010000780e00007c0e00007c0e0000707e00007c0e0000707e00c00001f0c0800200007c0e00c0100100007c0e0000687e0000687e00c00041f000587e00c00001f0c0140100c1000100c0140080c00c0100c0140040c014004000c06000801e2c0140040c008010000703e00c10000c0 (by decide +kernel) top)
    · have top := s 124765 262144 0x1c00c0020c0840210c0840210c00c0010c0100020c00c0100c0840210c0800420c00c0100c00c0100c1000110c00c0100c00c0080c0840210c0100100c0840210c0840210c0800420c0100100c080042000703e00c0800420c010010000703e0000f03200401c2c0840210c0840210c0100100c0840210c0840210c0840210c1000030c0140020c00c0080c0100100c0100020c10000a0c084021000683e00c0100100c0100100c0100080c10000a0c0840210c00000a0c1000030c0100100c0801020c010008000683e00c0802020c0100100c010008000703e00c00c0020c0100020c00c0100c0840210c0800820c00c0100c1000120c0800820c0800820c00c0100c00c0020c00c0100c00c0080c0840210c0100100c084021000703e00c0840210c0800820c0100100c0800820c0800820c010010000703e0000f03200401c200c1e000801c01b02001b0214c0840210c0800820c0807e00c0100100c0840210c080082000703e0000743e0000683e00c00c0100c1000120c010010000683e0000683e1000683e00c0801020c0801020c0100100c0801020c080102000783e00c0802020 (by decide +kernel) top
      exact z (s 0 124765 0x1c0140020c00c0080c084021000683e00c0100020c0140020c0140020c00000a0c0100080c0cc0080c00000a000583e00c0880200c0802020c0cc0080c0cc0080c1000030c0140020c1000030c0080020c1000030c0840210c0840210c0840210c0840210c0100100c0840210c0140020c0800420c0100020c0100100c0100100c0100080c0840210c0800420c0800420c0100100c0800420c0800420c0800420c0100080c0100080c0100100c0100100c0870200 (by decide +kernel) top)
    · have top := s 124828 262144 0x1c1000050c00c0090c00c0050c00c0050c00c0090c1000090c1000090c00c0090c00c0090c00c0090c0100090c010009000780e0000583e10c10000900080e000c01e01b02001b0034c00c0090c0801020c00c0090c00c0090c00c0090c0801020c00c0090c00c0090c00c0090c00c009000783e1000783e00 (by decide +kernel) top
      exact z (s 0 124828 0x1c0000030c1000030c0000110c100011000040100c0140010c1000050c0100080c1000090c0080050c0100080c1000090c0100090c100009000040020c1000030c1000030c0000030c0140010c1000030c1000030c0140010c0c40020c100011000040020c1000030c10000a0c0140010c0140010c0040030c0140010c0140010c0040030c1000030c1000030c0040110c0040110c0040110c1000030c1000030c1000050c10000a0c1000030c1000050c1000110c010004000040220c10000c0006c1c60c1000050c1000090c0080050c1000050c1000090c0140010c1000090c00c0090c1000090c1000090c1000050c1000050c00c0050c1000050c00c0090c1000090c1000090c0100090c0100090c0140010c1000030c0140010c0140100c1000030c1000120c010002000583e10c0100110c0100110c0140010c0080030c0080030c1000030c0140010c0140010c1000050c0080050c0080050c0140010c100009000780e10c1000090c0080090c0080090c0080050c0080110c0800820c0080110c1000050c100009000406100401e0070023c0080090 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000030c1000030c1000040c0140010c0c80040c0c80040c1000030c1000050c0100100c1000090c1000030c0840010c1000030c1000030c100005000040040c1000050c0080010c1000050c0140010c10000800030021000040080c10000500030be100034c1e0c00c0010c1000090c00c0080c0100010c0100010c0c40080c010008000781d10c00041e0c00041e0c014001000040040c1000030c100005000040080c014001000303e10c0100040c00c00100004010000040100c0100110c1000090c1000050c00c0010c00c0010c0100110c1000110c0100110c1000090c0100110c1000110c0140010c0140010c014001000303e1000040080c008001000780610c014001000040080c100003000040080c00c0010c00c0010c0100110c0140010c0080080c1000090c0140010c1000080018421e000383e1000383e1000780610018421e000383e1000f03100400e200383e10c00c0110c00c0110c1000090c00c0110c1000110c1000110c0100110c1000110c0100110c0100110c00c0110c00c0110c0100080c00c0110c00c0110c00c0110c00c0110c0100110c0100110c0100110c0100110 (by decide +kernel) top)
    · exact z (s 0 262144 0x1000c0080c1000010c1000010c1000010c1000010c1000010c1000010c1000010c10000100004008000040080c1000010c1000010c1000010c100001000040100c1000090c100001000040080c1000090c0cc0080c0cc0080c1000010c100001000040100c1000090c1000010c1000010c100001000040100c1000090c100001000040080c1000090c0cc0080c0cc00800004008000649e10c0100100c0100100c0cc008000643e10c00c0100c1000110c1000010c1000010c1000010c1000010c1000010c0140010c1000030c1000010c100001000040100c1000050c0100040c1000010c1000010c1000010c1000010c1000010c1000010c1000010c100001000040100c1000090c100001000040100c1000050c0100010c0100040c100005000040080c100009000600210c0cc0080c100001000040080c1000090000401000004010000040080018421e000643e10c100011000643e1000780e10c010001000040080c1000050000401000004010000040100018421e0018441e0c10001100004008000700e10018441e0c0100100c0cc008000780e10018421e0c0100010c010010000780e10c00041e0c00041e0c1000010c1000010c100001000040080c1000010c010001000040100c100005000040080c10000900004010000040100018421e0018421e000040100018421e000780610c100011000040080c01000100078061000780e1000780610c100011000643e1000780e100004010000700e10c00c010000780e1000780610c1000110018421e0018421e000703e1000780e1000703e1000780e10018421e00049e1008005200703e1000780e1000703e1000703e10c0100010c010001000683e1000780e10c00c010000780e10018421e00049e1008009200683e1000780e1000683e1000780e10c08061e000b02000461e200583e1000b020004c1e200783e0000783e10 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c0100020c0140010c0100010c1000030c0080020c1000030c1000030c1000030c0140010 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c0080080c0080080c0140040c0140020c10000a0c10000c0 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c100001000040020c10000300004002000040020c1000030c1000030c014002000040020c100003000040020c0080020c1000030c0100020c0140020c1000090c100003000040080c0080080c1000090c00c0010c0100040c00c0010c0140040c00000c0c0140020c10000c000040020c1000030c1000060c1000030c00c0080c0140010c10000c0c00000c0c0100010c0100010c00000c0c00000c0c00000c0c00000c0c1000030c1000030c0100020c0100020c0100020c0100020c0180010c0140010c0140010c00c0010c1000030c1000050c0880030c0140010c1000050c00c0080c0100010c0880030c10000c0c00c0020c0100020c0100020c0100020c1000050c1000050c0100020c1000050c0840050c1000050c00c00a0c00c00a0c08000a0 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000050c1000090c1000010c1000020000c9930c1000010c1000050c1000060c100005000080040c1000050c0140010c0080020c0140100c1000050c1000140c0080020c1000060c014004000040080c0140100c1000050c100011000080080c1000090c00c0010c1000050c0100100c0100010c0000140c0140020c0000140c00c0020c00c0020c00c0020c10000a0c0000140c1000110c1000140c0c00010c1000140c0100080c0000140c0000140c0000140c0080040c0140020c0c80040c00c0020c0100100c0080110c0140080c008011000080040c00c0040c1000110c1000140c0140010c1000060c00c0080c10000a0c0080110c1000110c1000140c0080110c0000140c1000040c0c80040c1000110c1000060c00c0110c00c0110c00c0110 (by decide +kernel) top)
    · exact z (s 0 262144 0x100040040000800400004004000080040 (by decide +kernel) top)
    · exact z (s 0 262144 0x10004002000040040c0000020c0180010c0000020c018001000040020c0000020000c0040c1000050c1000030c1000050c1000010c0140040c1000090c1000010c1000010c1000010c0140020c00c001000040040c1000050c01000200004004000040040c0140020c0c80040c0c80040c0c8004000080080c0040020c0100020c100005000040040c0040020c1000050c1000030c0140010c1000030c1000010c01400400008008000080100c0100020c1000050c1000060c1000110c01000200004008000080080c1000090c1000010c1000010c100001000040040c1000050c0c80040c0c80040c0100020c0100020c00c0010c008002000040100c0080020c00c0010c0140080c014010000040040c1000030c0080020c1000050c0140010c1000030c0080080c1000090c10000a0c1000120c0100010c0100010c1000120000c0040c00c0120c00c0120c1000120c00c0120 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000010c1000020c1000020c1000020c1000020c08c0010c0880010c1000050c0c00010c1000050c100009000040100c100002000700e30c1000050c1000020c1000050c1000020c08c0020c0140080c100006000040100c1000060000c0140c0c00010c0c00010c1000020c0140040c1000050c0100040c1000020c1000090c1000020c0880020c0140040c100006000040100c10000a0000c0180c0c00010c0c00010c0100020c018001000080100c0180010c1000060c0000100c0180020004ce1c0c010004000140080c0040010c1000020c100002000040080c0c00010c1000050c0140080c0100100c0080020c100002000040080c1000020c1000100c1000020c1000020c0080010c0140040c100006000040080c01400800004010000080100000c39c0c0c00010018c09c0018c09c0c014010000040020c0100020c0180010000c0140c100002000080100c0140020c10000600004010000700e30c0040100c014010000700e30004c71c000040020c0100020c0180010c010002000080080c00c0010c00c0020c0100040c0140020c100006000080080c0140020c10000a000040080c00c002000700e3000700e30c0040100c0140100c0c0001000b03000400320048e30080192c0100020c0cc0080c0cc0080c0cc0080c0cc0080c0cc0080c0cc0080004e1c00800b200b030004003200040020c0140010c0180010c0100020c0100020c0080010c008002000080080c0140020c100006000080100c01400200008010000040100c0080020c0140080018c09c000702630c0100100c0c00010018c09c0018c09c0c00c0020000c0180c00c0020c0100020c1000090c10000a000080080c010002000700630c0080100c0100100c010010000700e3000700e30c014010000700e3000700e30006c71c0c0cc0080c0cc0080c0cc0080c0cc008000700e30018c21c000700e30006ce1c0006ce1c0c0100010c0100010c00c0020c0880030c0c80100c00c0100c00c0100c010002000700e30c0100020c010010000700e30018c11c000700e3000700e3000700e3000700e3000700e3000b0300040032c08061c0c08461c000b02100461c2c08061c000b02100461c2c08061c0c08061c000b02000461c218700030 (by decide +kernel) top)
    · exact z (s 0 262144 0x100040020000c0100c0000020c1000030c1000030c0180010c018001000080040c1000030c1000030001400800004004000080040c1000050c0180010c0180010c0180010c0180010c1000030c0140010c0900030c1000030c0000040c0180010c01800100008004000080040c1000050c014001000080040c1000030c0180020c018002000040080c1000030c1000030c1000030c1000030c0180040c018004000140080c1000030c1000050c1000050c1000050c1000050c1000050c0140010c0140040c0180040c0180040c0180020c0180020c0140020c0140040c0140020c0180020c1000030c0900030c1000030c0140040c0140040c08c0050c1000050c1000050c0140020c0140040c0140020c0140040c018002000040080c1000050c014002000040080c1000030 (by decide +kernel) top)
  · simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have top := s 262142 262144 0x1c103010000f81c0000f81c00c103010000fc1c0000f81c0000f81c0000e87c0000f81c0000f81c0000f81c0000f81c0000fc0e00c103010000f81c0000fc1c0000f81c0000fc1c0000f81c00c1030100c103010000f81c0000fc1c0000f81c0000fc1c0000fc1c0000e0fc0000e17c0000fc1c0000fc1c0000b0fc00c103010000f07c0000f81c0000fc1c0000e07c0000fc1c0000f81c0000e87c0000f81c0000f81c0000f81c00c103010000f81c0000fc1c0000f81c0000fc1c0000f81e0000e87c0000fc1c0000fc1c0000fc1c00c103010000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc0f0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc1e0000b00000403e200d0fc00c103010003c1fc0000d3c000803e200fc1c0000d0fc00c103010000f07c0000f07c0000fc1c0000fc1c0000fc1c0000d0fc0000fc1c0000f07c0000f07c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1e0000fc1f0000f87c0000f07c0000f87c0000fc1c0000f07c0000fc1e0000f87c0000f07c0000f07c0000403f100403f100403f100b0100040c02c103010000c7c000803e200d3c000803e200fc1c000107c000c036200fc1c0000d87c0000d87c0000fc1c0000fc1c0000fc1e0000c3c001003e200e87c0000d87c00009fc000c070200fc1c0000e87c0000fc1e0000f87c0000e87c0000f87c0000f87c0000f87c0000f87c0000fc7c0000d87c0000b87c0000f87c0000f87c0000f87c0000403f100403f100403f10101c000c03f20107c000c03c20107c000c03c2c103010000fc1c0000f81c0000f41c00c103010000e0fc0000e0fc0000fc1c0000e0fc0000ec1c0000ec1c0000e47c0000f81c0000f41c0000f41c0000ec1c0000f41c00c103010000ec1c0000fc1c0000ec1e0000fc1c0000f41c00c103010000fc1c0000ec1c0000fc1c0000ec1e0000fc1c0000e0fc0000fc1c0000b0100040c0200b0100040c0200f81c0000fc1c0000fc1c000107c000c03c2c103010000f07c0000fc1c0000fc1c0000e0fc0000fc1c0000e47c0000e47c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000e0fc0000fc1c0000e47c0000f0100041c02c103010000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1d0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1c0000fc1d0000fc1c0000fc1e0000b03000403b20087c000403f2c103010000c7c000803d200d3c000803d200fc1c000107c000c03c200fc1c0000f07c0000f07c0000fc1c0000fc1c0000fc1c0000c7c000803d200fc1c0000f07c00009fc000c070200fc1c0000fc1c0000fc1c0000fc1c0000fc1e0000fc1f0000f47c0000f47c0000f47c0000fc1c0000f07c0000fc1e0000f47c0000f07c0000f47c0000403f100403f100403f1004fc0100fc1c00c0c30100c0517c0000fc1c00004fc01c0517c00c0517c00c0c30100004fc01004fc01c0c30100004fc01c0517c00c0c30100c0c3010000fc7c0000ec7c00c0c3010000ec7c0000ec7c0000ec7c0000ec7c0000ec7c00c0c3010000fc7c0000fc7c0000fc7c0000fc7c0000fc7c0000fc7c0000403f100403f100403f1 (by decide +kernel) top
      have top := s 262077 262142 0x1c1030100c103010000fc1c0000f41c00c1030100c103010000fc1c0000f41c0000fc1c00c103010000f07c0000f41c0000fc1c0000f41c0000e07c0000f41c0000f41c00c103010000f41c0000fc1c0000f41c0000fc1c0000f41e0000f07c0000fc1c00c103010000fc1c0000fc1c00c103010000fc0f0000fc1c0000fc0f0000fc1c0000fc1c00c103010000fc1c0000fc0f0000fc0f0000fc1c0000fc1e00c00403e0c103010000d0fc0000d17c0000fc1c0000d07c00c103010000f07c0000f07c0000fc1c0000fc1c00c103010000d0fc00c103010000f07c0000f07c0000fc1c00c103010000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000f07c00c00403e000fc1c0000f07c0000fc1e0000d0fc0000f07c0000f07c0000403f100403f1c00403e0c1030110c103011000fc1c0000f81c00c1030110c103011000fc1c0000f81c0000f81c00c103011000b0fc0000f81c0000fc1c0000f81c0000e0fc0000f81c0000f81c0000f81c00c103011000f81c0000fc1c0000f81c0000fc1c0000f81c0000f81d0000fc1c0000fc1c0000fc1c00c103011000fc1c0000f81c0000fc0f0000fc0f0000fc1c0000fc0f0000fc1c0000f81c0000f81c0000fc1c0000f81c0000fc0f0000fc0f0000fc1c0000fc1e00c00003e0c103010000e0fc0000e17c0000fc1c0000e07c00c103010000e87c0000e87c0000fc1c00c103010000e0fc00c103010000e87c0000e87c0000fc1c00c103010000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000e87c00c00403e0c103011000d0fc0000d17c0000fc1c0000d0fc00c103011000f81c0000d0fc0000f81c0000f81c0000fc1c0000f81c0000fc1c0000f81e0003c1fc0000fc1c0000fc1c0000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000e0fc00c00003e000fc1c0000d1fc0000fc1e0000d0fc0000f0fc0000f0fc0000403f100403f1c00003e000c8fc00c10301100130110043c020130110043c0200fc1c0000c8fc0000fc1c0000f03100403e20130110043c0200fc1c0000fc1c0000fc1e0000c8fc0000e1fc0000f03100403e200f03100403e200fc1c0000e1fc0000fc1e0000e0fc0000e8fc0000e8fc0000e0fc0000e8fc00c00003e0c00083f0c00083f0c00083f000f8fc0000d8fc0000d8fc0000403f100403f1c00003e000f0bc0000f41e00c103010000f0bc0000f41e00004fc01c103010000b47c0000b87c00008fc000403e200fc0e00c103010000f41e0000f41e0000f41e0000f41e0000f07c0000d47c0000d87c0000e87c0000f07c00c103010000d87c0000fc0d00c1030100c103010000fc070000d07c0000fc0e0000fc0e0000fc0d0000fc070000fc0700c103010000fc0e0000f41e0000fc0e00004fc01004fc0100e87c00008fc000403e200fc0e00c1030100008fc000403e2c103010000fc070000f07c0000fc0e0000fc0e0000fc0d0000fc070000fc070003c103f000fc0f00c10003d0c103010000f0bc00c1030120c103012000fc0e0000f41c00c103012000fc1c0000fc0e0000f41c0000fc0e0000d47c00c103010000e87c0000f81c0000d87c0000f81c0000fc0e00c103010000f81c0000f81e0000d87c0000fc0e0000fc0e00c103012000f07c0000f41c0000fc0e0000f41c0000e07c0000f41c0000fc0e0000fc0e0000fc0e0000fc0e0000f41c0000fc1c0000f41e0000f07c0000fc0e0000fc0e0000fc0e0000fc0e0000fc0e00c103010000fc0e0000fc1c00c103010000fc0f0000fc0e0000fc0f0000fc0e0000fc1c0000fc0f0000fc0f0000fc0e0000fc0f0000fc0e0000fc1c0000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc0e8000b00000403d203c083f003c043f0038103f000d47c0000d47c0003c103f000d47c0003c1fc00c103010003c083f003c043f000fc1c0000e07c00c103010000e87c0000e87c0000fc1c00c103010000e0fc00c103010000e87c0000e87c0000fc1c00c103010000fc1c0000fc1c0000fc0f0000fc0f0000f87c0000e87c00c00803d0c103012003c083f003c043f000fc1c0000d07c0000fc1c0000f07c0000f07c0000fc1c0000fc1c0000fc1c000107c000c03c200fc1c0000f07c0000f07c0000fc1c0000fc1c0000fc1c00c103010000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc0f0000fc1c0000fc1c0000fc0f0000fc0f000087c000c03d200f07c0000e1fc0000fc1c0000f07c0000fc1e000107c000c03c200f07c0000f07c0000403f100403f100403f1 (by decide +kernel) top
      have top := s 261944 262077 0x1c1030210c1030110c1000370c1030100c1030110c1030210c10003b000f81d0000f81d00c103011000fc070000f81d00c103012000fc0700c103011000fc070000fc1c0000fc070000fc1c0000fc0680c00403d000e87c0000e87c0000f07c0000f07c0000f81e0001c1fc00c1030100c103010000e07c0000e0fc00c103010000fc1c0000fc1c00c1030100c103010000e07c00c1030100c00403d0c1030120c103012000f81e0001c1fc00c103011000fc1c0000fc1c0000fc070000fc0700c103012000fc1c0000fc1c0000fc070000fc070000f033004038200e1fc00c00403d0c1030100c1030110c103021000fc070000e0fc0000fc0700c10003b001c103f001c1fc0000fc2c00c103010000fc2c0000fc2c00c1030100c103010000fc2c00c103010000fc2e00008fc000c0302c103010000b0340040302c1030110c103011000f81e0001c1fc00c103011000fc2c0000fc2c0000fc070000fc0700c103011000fc2c0000fc2c0000fc070000fc070000f033004038200e1fc00c00403d000fc2c0000e0fc0000fc2e0000e0fc0000e0fc0000e0fc0000403f100403f1c00403d000b04000503f2c103010000d0fc0000d0fc00c10003e0c103011000f81d00c1030110c103011000fc0e0000fc0e0000fc070000fc0e00c103011000f8fc00c103011000fc0e0000fc0e0000fc070001c103f000fc0700c10003d0c103011003a1fc0000fc0e00c103010000f41e0000f07c0000fc0e0000fc1c0000ec1e0000b034004030200fc0e00c103010000fc0e0000fc1c00c1030100c103010000fc070000fc0e0000fc1c0000fc070000fc070000fc1c0000fc0e80c00403e000e87c0000e87c0001c0fc0000e87c0000e87c00c103012000fc0e00c103011000f81c0000f81d0000fc0e00c103012000fc0e0000fc1c0000f81c0000f81d0000fc0e00c103011000fc0e0000f81c00c103011000fc0700c103012000fc0e0000f81c0000fc070000fc070000fc070000fc0e0000f81c0000fc1c0000f81c0000fc070000fc070000fc1c0000fc0e80c00003e000d87c0000d87c0001c0fc0000d87c0000d87c00c103010000e07c0000e07c0000fc1c00c103010000e07c00c103010000f07c0000f07c0000fc1c00c103010000fc1c0000fc1c00c103010000fc0f0000e0fc0000f07c00c00403e0c103011000f81c0003c083f000f81c00c103011000f81c00c103011000f81e0000e0fc0000fc1c00c103011000fc1c0000fc1c0000fc0f0000fc0f0000e0fc0000e0fc00c00003e0c103012000f81c0003c083f000f81c0000f81c0000fc1c0000f81c0000fc1c0000f81e0001c1fc0000fc1c00c103011000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc0f0000fc1c0000fc1c0000fc0f0000fc0f0000f033004038200e1fc00c00003e000fc1c0000d1fc0000fc1e0000c3c001003e200d1fc0000d1fc0000403f100403f1c00003e0 (by decide +kernel) top
      have top := s 257917 261944 0x1c103011000f41c00c103011000fc1c0000fc1c0000f41c0000f41d00c103011000fc1c0000f41c00c103011000fc0f0000fc0f0000fc1c0000f41c00c103011000f41c0000fc0f0000fc0f0000fc1c0000fc1e00c00403d0c103010000e07c0000e07c0000fc1c00c103010000e07c00c103010000f07c0000f07c0000fc1c00c103010000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000f07c00c00003d0c103011000f41c0000d0fc0000f41c0000f41c00c103011000f41c00c103011000f41e0000d0fc0000fc1c00c103011000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000f0f800c00003d000fc1c0000d0fc0000fc1e0000d0fc0000f0f80000f0fc0000403f100403f1c00003d000f07c0000f07c00c1030120c103012000e07c0001c1fc0000fc1c00c103010000fc1c0000fc1c00c103010000fc0f00c103012000fc1c0000fc1c00c103020000fc0f0000e07c0000e1fc00c00803b000fc2c00c103010000fc2e0000e07c0000f07c0000f07c0000403f100403f1c00003d0c103010000f81c00c103010000fc1c0000fc1c0000f81c0000f81d00c103010000fc1c0000f81c00c103010000fc0f0000fc0f0000fc1c0000f81c00c103010000fc1c0000fc0f0000fc0f0000fc1c0000fc1e00c00003d0c103010000e07c0000e07c0000fc1c00c103010000e07c00c103010000f07c0000f07c0000fc1c00c103010000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000f07c00c00003d0c103010000f81c0000d0fc0000f81c0000f81c00c103010000f81c00c103010000f81e0000d0fc0000fc1c00c103010000fc1c0000fc1c0000fc1e0000fc1f0000e0fc0000f0ec00c00003d000fc1c0000d0fc0000fc1e0000d0fc0000f0ec0000f0fc0000403f100403f1c00003d0c103010000d0fc0000d17c0000fc1c0000d07c00c103010000f07c0000f07c0000fc1c0000fc1c0000fc1e0000d0fc0000f07c0000f07c0000f07c0000fc1c0000f07c0000fc1e0000e0fc0000f07c0000f07c0000e0fc0000f07c00c00003d000fc7c0000f07c0000f07c0000d0fc0000f07c0000f07c0000403f100403f1c00003d000e07c0000e87c0000e87c0000e0fc0000e87c0000e87c0000403f100403f1c00003e0c1030230c1000370c00003d0c1030100c1030210c10003e0c00003d0c1030100c1030110005fc00080702005fc00080702c1030100c103010001c103f001c1fc0000fc1c00c103010000fc1c0000fc1c00c1030100c1030100 (by decide +kernel) top
      have top := s 257657 257917 0x1c1030220c1030100c1030110c103020000c1fc00c1030100c1030100c103010000fc2e00008fc000c0302c103010000e87c0000c1fc00c1030100c103010000c1fc0000c1fc0000c1fc00c1030110c1030200c1030120c103020000f0330040382c1030200c00803b0c103010000fc2e0000e07c00c103010000e0fc0000403f100403f1c00003b0c103010000fc2e00008fc000c0302c103010000d87c00c103011000fc2e0000e0fc00c103020000e0fc0000403f100403f1c10003d000c003f000c003f000fc0700c10003d003a1fc0000b040004030200f41d0000f41d00c1030110c103011000fc070000fc070000fc1c0000fc0e80c00403b000f07c0000f07c0000f81d0000f81d00c1030100c103010000fc070000fc070000fc1c0000fc0e80c00003b000f07c0000f07c00c1030100c103010000e07c0000e0fc00c103010000fc1c0000fc1c00c103010000fc0f0000e07c0000e0fc00c00003b000f41d00c103012000fc0700c103012000fc070000fc070000fc1c0000fc0e80c00003d003c103f001c1fc00c1030110c103011000f41e0000e0fc00c103011000fc1c0000fc1c00c103011000fc0f0000e0fc0000e0fc00c00403d0c1030100c103010000f81e0000e0fc00c103010000fc1c0000fc1c00c103010000fc0f0000e0fc0000e0fc00c00003d0c1030120c103012000f41e0000c7c001003c2c103012000fc1c0000fc1c0000fc0f0000fc0f0000f033004038200e1fc00c00003d000fc1c0000d1fc0000fc1e0000903f00403c200d1fc0000d1fc0000403f100403f1c00003d000fc1c0000fc1c0000fc1c0000ec1e0000e0fc0000fc0f0000fc1c0000fc1c0000fc0f0000fc0f0000fc1c0000fc1e00c00003b0 (by decide +kernel) top
      exact z (s 0 257657 0x1c1030100c1030100c1030200c1030100c1030120c1030100c1030100c1030200c103012000b034004030200403f1c1030220c1000370c1030100c103020000403f100403f1c00003b0c1030100c1030100c103010000b034004030200403f1c1030200c100037000403f100403f1c00c037000b04000402f2c103011000c1fc00 (by decide +kernel) top)
    · have top := s 257981 262144 0x1c1030100c1030100c1030100c1030100c1030100c1000220c1030100c1030100c103010000fc0c10c103010000f41c10c1030100c1030100c103010000f81c20c1030100c1030100c103020000fc0c1000fc0c10c1030100c1030100c103010000fc0c1000fc1c00c1030100c103010000f41c10c103010000f41c10c103010000f41c10c1030100c1030100c0801020c080102000f81c00c0801020c1030100c0801020c1030100c103010000fc1c00c1030100c1030100c1030100c103010000fc1c10c0801020c0801020c1030100c080102000d87c0000f81c20c1030100c1030100c1030100c1030100c083021000e47c00c103010000e47c00c103010000f41c10c1030100c103010000fc1c0000fc1c10c103010000f41c1000fc1c1000fc1c00c1030100c10003f000c7c000803d200fc1c1000e47c0000fc1c10c00003f0c1000220c0801020c1030100c0801020c1030100c0801020c1030100c1030100c0801020c0801020c103010000fc1c2000c8fc0000c7c100803a200fc1c2004a8fc0000e8fc00c00803f0c1030100c103010000fc1c00c103010000f07c00c0830210c0830210c0830210c103010000c3c000803e01302101b02040107c000c02d200b47c00c103010000b47c0000f41c103f0103f000f41c1000c7c000803e200b87c00c103010000b87c003f0103f000f83420c084fc0000f8342000fc1c00c103010000f07c000107c000c035200fc1c1000d47c0000fc1c1000f47c0000c7c000803e200fc342000d87c0000fc342000f87c000107c000c03c200f07c00c00003f0c04b0320c04b0320c04b0320c04b032000fc7c00c04b032000f41c10c103010000fc1c0000f41c10c1030100c1030100c103010000c8fc00c1030200c1030100c1030100c103010000f41c10c10301000089c10041c100403f00c03d400b04000403d200f41c1000fc1c1000d87c0000e87c00c103010000f41c10c1030100c10301000107c000c03a2c103010000f41c1000e87c0000fc1c100083c000c03f2c1030100c10003f00107c000c03a200e87c0000fc1c10c10003f0c00003f0c0802020c10301000130100043c0200f03200403e200f41c1000f41c1000fc1c10c0802020c0802020c10301000898fc0000fc2c2000f82c2000fc2c00c103010008c8fc000107c000c036200d87c0000fc1c1000d87c0000fc1c100083c000c03f200fc2c2008c8fc0000d8fc0000d8fc00c043032000787c0000b87c0000fc7c00c0430320c0c803f000f47c10c0430320c0430320c0430320c0430320c0430320c0430320 (by decide +kernel) top
      have top := s 257969 257981 0x1c1030100c103010000fc0c10c1030100c1000120c103020000f41c1000fc1c10c1030100c1030100c1030200c1030100c1030100c1030200c1030100c1030100c1030100c1030120c1030120c103010000fc0c10c103010000f41c10c1030100c1030100c1030100c1030100c1030100c1030100c1030100c0801020c103010000f81c20c1030100c1030120c1030100c1030100c0830210c103010000f41c10c103010000fc0c10c1030100c103010000fc1c10c1030100c1030120c103010000f41c10c1030100c1030100c103010000f83420c1030100c103012000fc0c10c1030100c1030100c103010000fc0c10c103012000f41c1000fc1c1000fc1c20c1030100c1030100c103010000e87c00c1030120c1030100c00003f000e07c0000fc1c1000e47c0000fc1c1000e47c00c00003f0c1030100c1030100c1030100c1030100c103010000fc1c10c1030100c1030200c103010000f41c1000fc1c10c1030100c1030100c1030100c103010000f41c10c1030100c1030100c0802020c1030100c1030100c1030100c103010000fc1c10c0802020c1030100c103010000e8dc00c1030100c10003f000e07c0000fc6420c103010000fc1c1000e87c00c10003f0c04f033000e87c0000687c1000fc4c20c103010000e8bc00c04b0330c04b0330c1030200c1030100c1030100c1030100c1030100c1030100c083021000e07c00c1030100c10003f000f07c00 (by decide +kernel) top
      have top := s 257913 257969 0x1c1030100c1030100c1030100c1030110c1030120c1030120c0840410c0840410c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000fc1c20c103010000fc1c20c1030100c00003f0c1030110c0840410c1030110c0840410c1030110c103011000c4fc00c1030100c1030120c0840410c103010000f83820c1030100c1030120c0840410c1030110c1030110c1030100c0840410c1030120c084041000c4fc20c1030100c1030100c103010000fc3820c0840410c084041000a4fc2000a4fc20c00003f0c1030100c1030100c1030100c1030100c103010000f41c10c103010000f41c10c1030100c1030100c1030120c1030100c1030100c1030100c1030100c1030120c0800820c1030100c0800820c1030100c0830210c1030100c1030100c0800820c1030100c0800820c1030100c103010000c8fc00c1030100c103010000f41c10c1030100c1030100c103010000f82c20c103010000fc1c10c1030100c103010000fc1c1000fc1c20c1030100c103010000fc2c20c1030100c10003f000e07c0000fc1c10c103010000fc1c1000fc6820c04f0330c103010000f43410c1030100c1030120c0800820c1030120c1030100c0800820c1030100c1030100c1030100c1030100c103010000fc3410c0800820c1030120c080082000c8fc1000e07c0000fc4c20c103010000fc341000fc4c20c00003f0c0800820c080082000a8fc1000a8fc10c04b0330c00403f0c1030100c1030110c1030100c10003f0c1030110c1030110c10003f0c1030100c1030100c0830210c1030120c1030110c1030110c1030100c1030100c087020000b0fc00c00003f0c1030100c1030100c1030100c1030100c1030100c1030100c1000210c1030110c0840410c0840410c103010000f81c20c103010000f41c00c0840410c0840410c1030110c1030110c1030100c0840410c0840410c1030110c084041000f41c10c1030100c103010000f41c10c1030100c1030100c103010000fc1820c103010000f81c20c1030100c1030100c103021000fc1820c103010000fc1820c1030100c103010000fc1c00c1030100c1030100c1030100c103010000d47c0000fc182000fc1c00c1030100c1030100c103010000f81c2000fc1c2000f81c20c1030110c1030100c1030100c1030110c10003f0c1000210c0840410c1030110c0840410c1030110c0840410c1030110c1030110c0840410c0840410c103011000f41c1000c4fc0000c7c2008039200fc1c1001a4fc0000e4fc00c00003f000e87c00c103010000e87c00c103010000f81c20c1030100c103010000fc1c0000fc1c20c103010000f81c2000fc1c2000fc1c00c1030100c10003f000c7c000803e200fc1c2000e87c0000fc1c20c00403f0c1030110c103011000fc1c00c103010000f07c00c0870200c05503f0c00003f0c0840410c10301100130110043c0200f03200403d2c0840410c0840410c10301100194fc0000f41c1000f41c1000fc1c2000f8382000fc382000fc1c00c103011001c4fc000083c000c03f200fc1c1001c4fc0000d4fc0000d4fc000107c000c035200d47c0000fc382000d47c0000fc3820c0470320c0470320c0470320c0470320c0470320 (by decide +kernel) top
      have top := s 257721 257913 0x100f41c10c1030110c1030110c0801020c00003f0c1030100c1030100c1030100c1030100c103012000fc1c10c1030110c103011000fc3420c1030110c00003f000fc1c10c103012000fc1c1000e0fc00c04b0330c103011000f41c10c10003d0c1030110c1030110c1030100c1030100c1030100c1030100c1030100c1030100c1030110c1030110c103011000fc1c10c103011000c8fc10c00003f000fc6420c103011000fc1c1000fc6420c10003f0c04f0330c103010000c8fc00c0804020c103011000a8fc10c01003f0c0470330c00003f0c1030100c00003f0c1030100c1030100c1030100c1030100c10003f0c1030100c1030110c1030110c10003f0c1030110c10003f000d0fc00c1030110c1030100c0840410c1030100c103010000f41c10c1030100c1030100c1030100c080082000cc7c00c103010000fc8c20c00003f0 (by decide +kernel) top
      have top := s 257654 257721 0x100f41c10c1030100c1030100c0800820c1030100c1030100c1030100c1030100c1030100c1030100c1030110c1030110c103011000fc1c20c1030100c1030110c1030110c1030110c0840410c0840410c1030110c0840410c10003f0c1030100c1030100c1030100c1030100c1030100c1030100c1030110c0840410c1030100c1030110c103011000c4fc00c100012000f41c10c1030100c1030100c0801020c1030100c1030100c1030100c1030100c103010000f41c10c1030100c1030100c1030100c1030100 (by decide +kernel) top
      have top := s 249009 257654 0x1c1030100c1030100c1030220c1030100c1030220c10003f0c1030110c1030110c0840410c1030100c103010000f81c20c1030110c1030120c0840410 (by decide +kernel) top
      have top := s 241202 249009 0x1c1030120c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030120c1030110c1030220c1030100c1030100c1030220c1030120c1030100c1030100c1030100c1030100c1030100c1030100c1030120c1030230c10003f0c1030100c1030100c1030100c1030100c1030100c1030230c1030100c1030100c1030230c1030100c1030100c1030220c1030100c1030220c1030100c1030100c1030100c1030100c1030220c10003f0c10003f0 (by decide +kernel) top
      exact z (s 0 241202 0x1c1030100c1030110 (by decide +kernel) top)
    · have top := s 257980 262144 0x1c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1000210c1030100c1030100c1030100c1030100c1030100c1030100c103010000c7c00041c100c03e0040390070405c103010000f81c1000c3c001003e2c103010000f81c10c08003e002c7c00040c10101c100803d03403e00f040600f07c0000f81c10c08003e000d07c1000c5c001003e200f03300403c200f07c1000f07c00c04b0330c04b0320c1030100c1030100c100024000b81c10c10301000081c100c026200f81c00c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f81c0000f81c00c103010000c7c00041c100c03e0040390070405c103010000c7c00181c101403e00c0364c1030100004fc00041c1008036007040400f81c00c103010000f81c0000f81c000130100043c02c1030100c10301000083c000c03e01b01401b020013003500f81c0000f82c40c10301000838fc0000c7c000c1c10040390370100070405c1030100c103010000e4bc10c10103f000f81c00c1030100c103010000f81c1000b87c1000f81c00c103010000f81c1000e87c100107c100c02e200b87c1000b87c1000b87c10c00c03e00083c10347c002c03e01003900403100f040600f81c1000f81c1000c3c001003e200e87c1000f81c10c08003e00107c00041c100403901003e0070405c043033000f81c1000f87c00c08003e00107c100c0362c0430330c0430330c0430200c0430330c0430310c0430310c0430200 (by decide +kernel) top
      have top := s 257850 257980 0x1c1030100c1030100c1030100c1030100c1030100c1030100c08003e000c7c00041c100c03e0040390070405c1030100c10003e0c1030110c1030110c1030110c1030110c1030100c1030100c1030100c103011000f81c10c103011000f81c10c08302100047c000803e00f0003c08903f000f81c10c10003e0c0870200c0870200c0830210c08083e0c01003e0c0830210c1030100c1000220c1030100c1030100c1030100c103010000f81c20c1030100c1030100c1030100c00003e0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c100014001cfc00248390200c100c03600f0215c103010000d870e0c1030100c1030100c1030100c103010000f80d10c00003e0c1030100c1030100c1030100c1030100c103010000f82c20c1030100c1030100c103010000f80d10c1030100c1030100c1030100c10003e0c1030100c1030100c1030100c1030100c1030100c10003e000987c1000587c10c1030100c103010000d87c1000d87c10c04b0310c1030100c1030100c1030100c103010000f81c20c1030100c1030100c103010000f80e10c1030100c103010000f81c4000f80e1000f81c20c1030100c1030100c00803e0c1030100c1030100c1030100c1000110c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c10003e0c10003e0c1030100c1030100c103012000f80d10c1030100c103012000f82c1000f80e10c103010000f82c10c08003e000f81c40c103010000f81c20c1030100c1030100c1030100c1030100c103010000987c10c1030100c103010000d87c10c00803e000c7c1008036200d87c1000d87c1000d87c10c04f031000b0210040c12004fc00040c100403f007040400f83440c1030100c10301000c1903f00c1903e0c1030100c1030100c1030100c1030100c103012000e4dc100084c10347c000c0c100803903c03e0170406c1030100c103010000f87c00c00803e000e47c000147c000c3c000c03e018039400f84c1000cfc000c83900803e00b02101b0405c08003e000e47c0000f0120047c02 (by decide +kernel) top
      have top := s 257464 257850 0x1c10003e0c1030100c1030100c1000210c00403e0c1030100c1030100c1030100c1030100c1000110c00003e0c1030110c1030100c1030100c1030100c1030100c103012000f81c20c1030100c1030100c00403e0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c08003e0c103010000f81c20c1030100c1030100c1030100c1030100c00403e000f81c20c1030100c1030100c1030120c1030100c1030120c1030100c1030100c1030120c10301200098fc10c00403e0c1030100c1030100c1030100c1030100c1030100c1030100c103010000f00100403e20058fc10c00483e00058fc1000d87c00c04b0340c04b0310c1030100c1030100c1030100c1030100c1030100c1030100c103010000f81c20c1030100c1030100c1030100c00403e0c10003e0c1030100c1030100c1030110c10003e0c1030100c1030100c1030100c103010000f87c6000f81c20c1030100c1030100c1030110c1030100c1030100c1030100c10003e0c1030100c1030100c1030100c10003e000864103c7c003403e00803900c0310170406c1030100c103010000d87c00c10003e0c04f0340004fc0004c3900438600403e4c1030100c1030100c1030110c1030110c1030100c1030100c10003e0c087033000ec7c20c00003e0c1030100c1030100c1030100c1030100c1030110c1030110c10003e0c10003e0c1030120c1030120c0830210c1030100c1030100c1030100c1030100c10003e0c1030110c1030120c1030100c1030100c1030100c1030120c08003e0c0840410 (by decide +kernel) top
      have top := s 249657 257464 0x1c1030100c1030100c1030100c0830210c1030100c1030100c10003e0c10003e0c1030100c1030100c0830210c1030100c10003e0c103010000e47c10c08003e0c10003e0c10003e0c1000210c1030240c100022000d87ce0c1000140c1030100c00003e0c1030110c1030110c1030110c1000360c1030110c1000110c00003e0c1030100c1030100c1030100c1030100c1030100c1030110c1030100c1030110c00c03e0c1030110c1000110c1030110c103011000d0fc00c08003e0c1030110c1030110c10301100058fc1000f040004036200c8fc1000f0310040362c0470310 (by decide +kernel) top
      have top := s 237177 249657 0x1c10301000081c600c03e0130403c1000210c1030100c1030100c1030100c10003e0c1030100c10003e0c10003e0c103010000f04000403b2c00c03e0c10003e0c00c03e0c1000210c1030100c0830210c1030100c1030100c1030230c08003e0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c10003e0c1030100c1030100c10003e0c10003e0c10003e0c0830210c08003e0c1030110c1030110c0830220c1030110c10003e0c1030100c1030100c1030230 (by decide +kernel) top
      have top := s 224694 237177 0x1c00003e0c1030100c1030100c1030110c1030120c10003e0c1030110c1030100c1030110c1030110c1030110c10003e0c1030110c10301100098fc00c00003e0c10003e000f83890c10003e0c00003e0c1030100c1030100c00003e0c1030230c1030100c1030100c1030100c1030100c1030100c10003e0c1030230c1030100c1030100c1030100c1030100c10003e0c1030100c1030100c1030100c1030100c1030120c10003e0c1030100c1030100c1030100c1030100c1030100c1030120c1030230c1030230c10003e0c10003e0c1030100c1030100c10003e000483e0047c10040310070404c1030120c1030230c1030120c103023000d87c00c1030230c10003e0c10003e0c10003e0c10003e0c04b0340c04b0340 (by decide +kernel) top
      exact z (s 0 224694 0x1c1030100c1030240c1030100c1030230 (by decide +kernel) top)
    · have top := s 257976 262144 0x1c1030100c1030100c1030100c1000210c1000210c100021000f80e1000f80e10c1000110c1000110c100011000f80d1000f80d10c1030100c1000110c100011000f80d10c103010000f81c10c1030100c1030100c1030100c103010000f81c1000f81c10c100011000f81c1000f84c1000f81c1000f80e1000f80e1000f80e1000f80d1000f81c1000f81c10c08003e0c08003e0c1030100c1000110c1030100c1030100c1000110c103010000f01c10c1030100c1000110c100021000f81c10c1030100c1030100c103010000f81c10c1030100c1000110c100021000f81c10c1030100c1030100c1030100c1030100c1030100c103010000f81c1000f81c10c1030100c103010000f80e1000f80e1000f80e1000f80d1000f81c1000f81c10c103010000f80e1000f81c10c103010000e07c1000f81c10c103010000f81c10c103010000f81c1000f81c1000f07c1000f81c1000f81c10c08003e0c08003e000f81c1000c7c100803c200f81c1000f07c1000f81c1000f07c1000f81c1000f81c1000f07c1000f07c1000f07c10c04b0320c04b0320c1030100c1030100c1030100c1000110c1000210c1000310c1030100c103010000f81c1000c7c100802e2c103010000b87c0000e47c10c1030100c10301000081c100c03e01b01401302001b003500e47c1000cc7c10c1030100c103010000f81c0000f81c100130100041c1200cc7c1000f81c0000f81c10c103010000f81c1000787c1000f81c10c0100210c103010000f81c10c010021000f81c0000f81c10c103010000f81c10c103010000f81c1000f81c1000e87c1000f81c1000f81c0000f81c10c103010000f81c1000f80e1000f81c1000f81c1000ccdc1000f81c1000c1c101003e200787c10c00c03e000f81c1000f81c1000f81c1000f81c1000f81c100107c100c03a200f81c1000e87c1000f81c1000e87c1000f81c1000f81c1000e87c1000f81c1000f81c10c08003e0c08003e0c0430310c0430310c043031000f87c1000f87c00c0430310c0430310c0430310c0430310c0430310c0430310c0430310c0430310 (by decide +kernel) top
      have top := s 257585 257976 0x1c1030240c1030100c1030100c1030100c1000110c1000110c1030100c1000110c1000110c10003e0c10003e0c1030100c0140210c1030100c1030100c1030110c1030110c1030100c1030110c1030110c1030110c00803e0c00803e0c1030100c1000110c1000110c1000210c1000110c1000110c1030100c1030100c1030100c1030100c1030100c1030110c1030110c103011000f81c1000f81c10c1000110c1000110c100011000f80d1000f81c1000f81c10c08003e0c08003e0c1030100c1030100c1030100c1030100c1030100c1030100c10003e0c1030100c1030100c1030100c1030100c1030100c1030100c1000110c100011000f80d1000f81c10c1030100c100011000f81c10c103010000f81c10c1030100c1030100c1030100c1030100c1030100c103010000f81c1000f81c10c08003e0c10003e0c1030100c1030110c103011000f81c10c1030110c1030110c1030110c103011000f81c10c1030110c1000110c100011000f80d1000f81c10c1030100c1030100c1030110c100011000f81c10c103010000f81c10c1030100c1030100c1030100c103010000f81c1000f81c10c103011000f81c10c103011000f81c10c103011000f81c1000f81c1000c4fc1000f81c1000f81c10c08003e0c10003e000f81c1000f02000403e200f81c10c08083e000f81c1000d0fc1000f81c1000f81c1000d0fc1000d4fc1000d4fc10c0470320c0470320c1000240c1030100c103010000387c1000b81c10c1030100c103010000387c1000b87e10c1030100c1030100c1030100c014021000f80e1000f81c10c1000210c1030100c1000210c103010000f81c10c1030100030483e000f81c10c1030100c1030100c1030100c00803e0c00803e0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f82c10c1030100c1030100c1030100c1030100c1030100c10003e0c10003e0c1030100c1000210c1000110c1030100004c3100803e0130403c1030100c1030100c0140210c103010000b87c00c1030100c0100210c103010000b87c00c1030100c1030100c1030100c1030100c103010000c1c101003e2c1030100c00c03e000987c10c1030100038443e000b87c0000c1c101003e200b87c1000f04000403e2c04b0310c04b0310 (by decide +kernel) top
      have top := s 249530 257585 0x1c1030110c1000110c1000110c1030100c1030100c103010000f81c1000f81c10c1030110c1030110c1030110c103011000f81c1000f81c10c10003e0c10003e0c1030100c1030100c1030100c1030100c1030210c1030210c1030100c10003e0c1030100c1030100c00c03e0c1030100c1030240c1030100c1030100c10003e0c1030100c1000110c1000110c1030100c1030100c103010000f81c1000f81c10c1030100c1030100c1030100c103010000f81c1000f81c10c10003e0c10003e0c103010000f81c10c103010000f81c10c103010000f81c1000f81c1000e0bc1000e47c1000e47c10c08003e0c10003e0c1030100c10003e0c10003e0c10003e000b83a10c1000280c1000240c1000210c1030100c1030100c103010000418e00403e00f0403c103010000f8e310c1030240c10003c0c1030100c103010000cc3100803e0130403c103010000dc38e0c1030110c103011000f03100400e2c00083e0c1030110c1030110c1000210c0140210c0140210c1030100c1030100c1030100c1030100c1030100c1030100c00c03e0c1030110c1030110c1000210c00083e0c1030110c1000210c1000210c1030110c014021000b0fc1000b0fc10c1030100c1030240c1030100c1030100c1030100c1030100c0100210c103011000b81c10c0100210c0100210c010021000a8fc1000a8fc1000f83910c0470310c00083e0 (by decide +kernel) top
      exact z (s 0 249530 0x1c1030100c1030240c1030100c1030100c1030100c01003e0c100021000f81d10c10003e0c1030100c1030210c1030100c103010000f89910c1030100c1030100c1030100c1030110c1030110c1030100c1030100c1000110c1000110c08003e0c00003e0c1000110c1000110 (by decide +kernel) top)
    · have top := s 257982 262144 0x1c00c0210c1030100c10301000130100041c1200d81c10c00c0210c00c021000f03100403e2030423e000e47c10c103010000f81c1000e4dc1000f81c10c0430030c00c0210c1000310c0100210c0100210c103010000f81c1000ccbc1000f81c10c0100210c0100210c010021000f80e1000f81c1000f80e1000f81c100130100041c1200e47c1000e4bc1000f81c1000e4bc1000e4bc1000f0100041c1200e87c1000f81c1000e87c1000f81c10c0430310c0430310c043031000f81c10c0430310c05143e0c0c70100c043031000d87c10c043031000f87c00 (by decide +kernel) top
      have top := s 255928 257982 0x1c1030100c1030100c1000210c1000110c1030100c1030100c1030100c1000210c1000110c0140210c1000210c100009000f80c9000f80c90c1030100c103010000f80d10006503e0030483e0015503e0c00003e0c1030100c1000110c1000210c1000210c1000090c1030110c1000210c1000110c1000210c1000210c1030100c1000210c1000210c1030100c1030100c1030110c1000210c1000210c1030110c1000210c1000110c1000210c1000210c1030110c1000210c0140210c1000210c0140210c0140210c1030100c103010000f80d1000707c10c103010000707c1000707c10c103010000707c1000707c1000707c10c00003e0c1030100c1030100c1030100c1000110c1030100c1000110c1000210c1000210c1030100c1030100c0140210c1000210c0100210c1030100c1030100c0100210c1000210c1000210c1030100c014021000e07c1000f81c10c1030110c103011000f01c10c1000110c1030110c1000110c1000210c1000210c1030110c1000210c0140210c1000210c0100210c1030100c1030100c0100210c1000210c1000210c1030100c0140210c0100210c1030110c0100210c0100210c1000210c1000210c0140210c014021000e0fc1000f81c10c0100210c010021000d0fc1000f81c10c0100210c0100210c010021000d0fc1000f81c10c08083e0c00083e0c103010000f80c10c1000110c1000290c1030100c1000110c1030100c1000210c1000210c103010000f80c1000f80c1000f80c1000f80c90c103010000687c1000f80c10c103010000687c1000f80c1000707c1000f80c10c103010000f80c1000f80d1000707c1000707c1000707c10c00003e0c1030100c100011000f80c1000f81c10c1000110c1030100c1000210c1000210c1000210c1000110c1000210c1000210c1030100c1030100c0140210c1000210c0140210c1000210c0100210c0100210c1000210c1000210c0100210c1030100c1030100c0100210c1000210c1000210c1030100c0140210c0100210c0100210c0100210c0100210c0100210c0100210c1030100c0140210c0140210c014021000f80e1000f81c10c103010000f80c1000687c1000f80c1000f80c10c103010000f80c10c103010000f80d1000687c1000707c10c103010000707c1000707c1000787c0000707c1000707c1000787c00c00003e000587c1000687c1000587c1000687c1000787c0000787c1000f87c1000787c00c00003e0c1030100c1000110c1000210c00c0210c00c0210c1030100c1030100c103010000f81c10c1000210c00c0210c0100210c1030100c1030100c0100210c0100210c0100210c1000210c1000210c1030100c0140210c0140210c0140210c0100210c0100210c103010000f81c10c0100210c0100210c010021000f80e1000f81c1000e07c1000f81c1000c7c100803c200b47c1000d4bc1000f81c1000b4bc1000b4bc10004fc1004c3e0083c100803e018021500f07c1000f81c1000f07c1000f07c10 (by decide +kernel) top
      exact z (s 0 255928 0x1c1030100c1030100c1030100c1030210c1030100c1030100c1030110c1030100c1000110c0140210c10002100060fc10c1000110c1030110c1030110c1000110c1030100c1000210c1000210c1030100c1000210c1030110c1000210c1000210c1030110c1000210c0140210c0140210c1030210c1030100c1030250c1030100c1030210c1030100c10002100060fc10c1030100c1030250c1030100c103025000f03200401c2c1030250c00003e0c103010000707c1000707c10c103025000707c1000f87c1000707c10c10003e0c1030100c1030100c1000110c1030100c1000210c1000210c1030100c1000210c1030100c1000210c1000210c1030100c1000210c0140210c0140210c0100210c1030100c0100210c0100210c1000210c1000210c0140210c014021000e07c1000e07c10c0140210c01402100064fe100064fe100164fc100064fc10c10003e00154fc1000f80c90030483e0c10301100064fc10030483e0c1030110030483e000f80d100164fe10030483e000f03200401c2015503e0c00003e0030483e0030483e0c10301100164fc10c103011000f80d100064fc10030483e0c10301100154fc10030483e0016583e00070fc100070fc1000f03200401c200f03200401c20070fc10c00003e0030483e000d83e00805100404100401e40068fc10034503e00097c100401e20083c100c03e20068fc100068fc1000483e1c0470310c00083e0c00003e0 (by decide +kernel) top)
    · have top := s 257980 262144 0x100d07c10c103010000d07c1000d0bc1000e07c1000e07c1000d07c1000d07c10c103010000f80c1000d07c1000f80c1000f81c1000f80c1000f81c1000f80e1000f80c1000f81c1000e07c1000f80e1001c4fc1000e07c1000e07c1000e07c1000e07c1000e07c1000f81c1000e07c1000f07c1000e07c1000f81c1000e07c10c00003e000b07c1000b47c1000d0fc1000f03200403c200d07c1000f81c1000f07c1000f07c1000f87c10c00083e000f07c10c00003e000c87c1000cc7c10c10301000130100041c120130100041c1200e07c1000e47c1000c87c1000cc7c1000e0fc1000f03100403e20130100041c1200f87c1000f81c1000e07c1000f81c1000e87c1000c87c1000f81c1000e0fc10008fc100c0312008fc100c031200e07c1000e47c1000e0fc10038503e000e07c1000f81c1000e87c1000e87c1000e07c1000f81c1000e87c10c0c403e020f93c1000583e1004fc11004fc1100f87c1000f81c1000d87c1000d87c1000f87c0000f87c0000f87c00c0c403e0 (by decide +kernel) top
      exact z (s 0 257980 0x1c1030230c10003e0c1030210c10003e000f82c10c1030100c103021000f82c10c1030100c10003e000f82c10c103010000f82c10c1030210c10003e000f80d1000f80d1000f81c10c103010000c4fc1000f80d1000f81c10c103011000c4fc1000f81c10c103010000c4fc1000f81c1000f80e1000c503e0030483e000f81c1000a503e0c00003e000f81c1000f80e1000c4fc1000f81c10c103011000f81c10c103011000f80e1000c4fc1000c47c10c103010000e07c1000c47c1000f81c1000e07c1000e07c10030483e0c103011000a4fc10030483e000f81c1000c4fc1000c4fc1000f033004038200f81c1000e0fc10c00403e000f81c1000f81c10c103010000f81c10c103021000c503e000c47c1000f82c1000e07c10c10003e000f81c10c103010000f81c10c103010000f80e1000c4fc1000c47c10c103010000e07c1000c47c1000f81c1000e07c1000e07c10050483e0c103010000a4fc10050483e000f81c1000c4fc1000c4fc1000f033004038200f81c1000e0fc10c00003e000e07c1000e07c1000e07c1000e07c1000e07c1000f81c1000e07c1000e07c1000f87c1000f81c1000e07c10c00003e000d07c1000f82c1000d07c10c10003e000f81c1000f81c10c103010000f80d1000f81c10c1030100c103010000f81c1000f80e1000f81c1000f80e1001c4fc3000f80e1000f82c1000f82c10c103010000f87c1000f82c10c103010000f82c1000f80e1000f82c1000f80e1001c4fc3000c57c1000f82c1000c4fc10c10003e0c103010001a4fc10c103011000f80c1000f80c1000f80c10c103010000f80c1000f80c1000f80d1000d07c1000d07c1000f80c1000f80c1000f80c10c103011000f80c1000f80c1000f80c1000f80c1000f80c1000f80d1000b07c1000b07c1000c47c10c103010000e07c1000f80c1000f81c10c103010000e07c10030483e0c103011000c4fc1000f80c1000f81c1000f80e1000c4fc10030483e000f80c10018503e000f80c1000f81c1000f80e1000f80c1000f81c1000f80e1000c503e0030483e000f81c1001a503e0c00003e000e07c1000c47c10c103010000f80c1000e07c1000f80c1000f81c10c103010000f80c1000f81c10c103010000f80e1000e07c1000e07c1000e07c10c103010000e07c1000e07c1000f81c1000e07c1000e07c1000e07c1000f81c1000e07c10c00003e0030483e001c4fc10c103011000f80c1000c4fc1000f80c1000f81c1000f80c1000f81c1000f80e1000f80c1000f81c1000e0fc1000f80e1000c4fc1000d07c1000d07c10c103010000d07c1000d07c1000f81c1000d07c1001c4fc10030483e0030483e000e0fc1001a4fc10030483e000f81c1000e0fc1000e0fc1000f033004038200f81c1000e0fc10c00003e020f80c1000d83e01006100403e300d0fc1000f03200403c200c1c101003e200f81c1000d0fc1000d0fc1000483e1c00083e0c00083e0c00003e000f80c1000f80c10c103010000f80c1000f80c1000f80c1000f80c1000f80c10c103010000f80c1000f80c1000f80c1000f80c10c1030100c103010000f80c1000f80c1000f80c1000f80c1000ac7c1000d07c1000b07c10c103010000b07c1000f80c1000f80c1000e07c1000c47c1000f80c1000f80c1000e07c1000f80c1000f80c1000f80c1000f80c1000f80c1000f80c10c103010000f80c1000f80c1000f80c1000f80c1000f80c1000f80c1000f80c1000f80d1000a87c1000ac7c10030503e000d07c1000d07c10c103010000d07c1000f80c1000f81c1000f80e1000f07c1000e07c1000e07c1000f80c1000e07c1000f80c1000f81c1000f80c1000f81c1000f80e1000f80c1000f81c1000f80e1000e07c1000e07c1000f81c1000e07c10c00003e0 (by decide +kernel) top)
    · have top := s 249660 262144 0x1 (by decide +kernel) top
      have top := s 249525 249660 0x1 (by decide +kernel) top
      have top := s 249125 249525 0x1 (by decide +kernel) top
      exact z (s 0 249125 0x1c1030100c1030100 (by decide +kernel) top)
    · have top := s 249653 262144 0x1c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100 (by decide +kernel) top
      have top := s 249205 249653 0x1c1030100c1030100c1030100c1030100c1030100c1030240c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f470a0c103012000f470a0c1030100c1030100c1030100c103010000f85850c1030100c103011000f83850 (by decide +kernel) top
      have top := s 241322 249205 0x1c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103012000f0400040372c1030100c1030100c1030100c1030100c1030100c1030100c103010000f04000403d2c103010000cc7c50c1030100c1030100c1030100c1030240 (by decide +kernel) top
      have top := s 220728 241322 0x1c1030110c1030110c1030110c1030110c1030100c1030110c1030110c1030100c1030110c103010000cc7ca0 (by decide +kernel) top
      exact z (s 0 220728 0x1 (by decide +kernel) top)
    · have top := s 249658 262144 0x1c1030100 (by decide +kernel) top
      exact z (s 0 249658 0x1 (by decide +kernel) top)
    · have top := s 249658 262144 0x1c103010000687c10c1030100c1030100c103010000b47c10c1030100c10083a0c1030100c103010000b47c30 (by decide +kernel) top
      have top := s 248154 249658 0x1c1030100c1030100c1030100c1030100c088042000787c50c1030100c1030100c1030100c1030100c1030100c09431a0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f03850c1030110c103011000f04000403a200e83850c1030100c1030100c1030100c1030100c1030100c1030100c103025000687c1000687c50c1030250c103025000787c50c1030100c1030100c1030100 (by decide +kernel) top
      exact z (s 0 248154 0x1c1030100c1000030c1030100c1030100c1030220c1030100c1000230c1030100 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030110c1030100c1030110c1030100c08b021000e8343000f03850c1030100c1030100c08483c0c1000030c1030100c1030100c08883a0c1030100c1030100c084fc1000e07c1000e07c10c1000050 (by decide +kernel) top)
    · have top := s 249530 262144 0x1c1000030c1030100c1030100c100021000f0385000e81c5000e81c50c1030110c100003000f83850c1030100c1030100c1030100c1000050c103010000f0385000e81c50c1030100c103011000f83850c1000030c1030110c103011000e81c1000c87c5000c87c50c1030100c1000050c1030100c103010000f81c10c103010000f81c1000f07c5000f07c1000d47c10c103011000f0385000f0385000f07c50c08083e00087c100c03a200f83850004c3e004c3a01004300f0224c088042000e81c10c103011000e81c1000f0385000f8385000e8385000a87c5000a87c5000f07c50c0470330c0470330c0470310c1000050c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1000210c1030100c1000110c1030100c100015000c87c1000c87c1000c87c10c1000150c1030100c1030100c1030100c1030100c103010000d07c10c103010000d47c30c1030100c1030100c103010000e07c10c1000050c1030100c1030100c1030100c1030100c1000210c1030100c1000250c1030100c1030100c1030100c1000050c1030100c1030100c103010000e81c10c1030100c103010000f81c10c103010000f81c1000e87c0000c87c10c1000050c1030100c1000050c103010000f81c1000d07c3000d47c30c1030100c1030100c103010000f81c10c08083e000b01500483e2c08883a000c3c100803a01302101b01401b022500687c1000f03300403a2c103010000f81c1000843a0043c100f020320f83050c08543e0c088fc100c1443a000e87c0000e87c1000b47c1000b47c1000e07c1000e07c1000f07c50c04b0330c04b0330c04b0330c1030100c1000210c1030100c1030100c0140050c1030100c103010000d47c10c103010000d47c3000d07c1000d47c100043c100820500403c00f0214091483e0091483e0c103010000f82c10c0100050c010005000b47c1000b47c1000b47c3000b47c3000f07c10c0430330c0430330c0430330 (by decide +kernel) top
      exact z (s 0 249530 0x1c1030100c1030100c1000050c1030220c1000050c1000120c1030100c1030220c1030100c1030100c1030100c1030100c1030100c1000050c1030220c1030100c103010000c87c1000d07c1000d07c1000d47c10c103010000e07c1000c87c1000c87c10c1030100c1000030c1000110c1000030c1030100c1000030c1000210c1030100c1000050c00083a0c1000050c1000110c1000140c1000150c1030100c1000050c1030100c1000050c1030100c103010000f83850c1030100c1030100c1030100c1000110c1000030c1000110c1030100c103010000f83850c103010000f83850c103011000d8385000e8385000e83850c1030110c1000030c1030100c0880420014d83a000f83850c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000c87c1000c87c10c1030100c1030100c1030100c1000050c103010000d07c10031483c0031483e0c1030100c103010000f03850c1030110c1030100c103010000f0385000f03850c1030110c1030100c08b0210c08b021000f83850 (by decide +kernel) top)
    · have top := s 249656 262144 0x1c1030100c1030100c103010000b03200400c2c1030100c1030100c103010000f01c30c10301001870833000f01c30c1030100c103010000d81c30c103010000f01c30c103010000f01c3000cd3c3000f01c3000f01c3000787c30c10083c0c103010000f01c3000d87c3000f01c3000f01c3000f41c30c103010000f01c3000f01c30c1030100c103010000d87c3000f01c3000f04000403c200f01c3000f41c30c103010000f07c00c0430320c0430320c0430320c0430320 (by decide +kernel) top
      have top := s 248620 249656 0x1c1030100c1030100c1030100c10003c0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000cc39c0c1000280008c7cc0c1030240009c7cc0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f03530c1030100c100022000b07c30c103024000b47c30c1030100c1030100c1030100c1030100c1030100c10003c0c1030100c1030100c1030100c1030100c10003c0c1030100c100018000cc38c000ec38c000f0fcc0c1030110c1030110c1030100c1030100c1030100c1030100c1030100c1000330c1030100c1030100c1030110c1030110c1030110c1000330c1030110c1030110c100012000f0343000f8343000ccfc30c1030100c103010000f04000403f2c1030100c1030100c103010000dc38c0c1030100c1030100c1030100c10003c0c1030110c1030110008c7cc0008c7cc0c1030100c1030100c1030100c1030100c1030100184c83c0c1030100c103010000d838c000cc38c000cc38c0c1030100c1030110c103011000ec38c000dc38c0c103010000cc38c000e87cc000cc38c000ec38c000f07cc0c1030100c1030110c1030100c103011000ec58c0c1030100c1000330c1030110c1000330c1030110c1030110006c7cc0c103011000e438c000cc38c0c103011000cc38c0c100433000f13cc000cc38c000cc38c0c103011000cc38c000e47cc000cc38c000cc38c000dc38c0c1030100c103011000cc38c000cc38c0c103011000e47cc000cc38c000cc7c00c0470300c0470300c0470300c0470300c1030100c1030100c1030100c1030100c1030100c1030100c1030240c1030100c1030100c100028002483301c71c00c0c302002c00f0005c103024000b471c0c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010000f04000403f2c1030100c1030100c103010000f42c30c1030100c1030120c1030120c1000330c1030100c1030100c1030100c1030120c103010018708330c1030100c103010000b07c3000b07c30c1030100c1030120c1030100c1030100c10003c0c1030100c10003c0c1030100c103010000e42c3000f02c3000f02c30c1030100c1030100c103010000f02c3000f42c30c103010000f02c30c103010000f02c3000e87c3000f02c3000f82c3000cc7c30c1030100c1030120c1030100c103010000f04000403f2c1030120c1030100c1000330c10003c0c1030120c1030100c103012000ec70c000dc70c0c103010000f04c3000f44c3000f040004033200cc70c000dc70c0 (by decide +kernel) top
      exact z (s 0 248620 0x1c1030100c1030100c1030100c1000330c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1030240c1030100c1030100c1030100c100022002483c01c71300c0cc02002300f0005c1030240009c7130c1030100c1030100c1030100c1030100c1030100c1030100c103010000b0300040032c1030100c1030100c103010000cc1cc0c1030100184c83c000cc1cc0c1030100 (by decide +kernel) top)
    · have top := s 249644 262144 0x1c103010000f01c30 (by decide +kernel) top
      exact z (s 0 249644 0x1 (by decide +kernel) top)
    · have top := s 249628 262144 0x1c1030100c1030100c1030100c1030100c1030100c1030100c1030100c1000250c1030100c1030100c103010000b07c3000707c10c1030100c1000120c1030100c1030100c1030100c103010000e81c30c1030100c103010000b47c30c1030100c103010000d81c30c103010000f01c30c103010000f01c3000d87c3000f01c30 (by decide +kernel) top
      exact z (s 0 249628 0x1c1030100c1030250c1000050c1000240c1030100c1030100c100009000b5c230c1000050c1000090c1000050018c83c000b41c30c1030100c1030100c1030100c103010000cc39c0c1030100c1030100c1030100c1030100c100012000307c30 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030100c1030100c1000050c1000120c1030100c103010000f01c30 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c10003c0c10003c0c1000030c1000240c1000030c100024000b43a20c1030100c1030100c1000050c1000220c1030100c1030100c1030100c1030100c1030100c1030100c1030100c103010002b43320c1030100c1030100c1030100c1030100c10003c0c1000030c10002400234332000b4732002b4332000b47320023433200074732002b4332000f0f720c1030100c1030100c1030100c1000050c1000030c1000180c1030100c1030100c1030100c1030100c1030100c1030100063423a0c1030100c1030100c10003c0c1030100c1030100c1030100c103010000d818d00634236006342360c10301000634232000d898d0063423a000f098d00074e3200074e32000f0e32000f0e320c103010006344360c1030100c1000030c100018000e83890c1000030c100018000c838d000e838d000e838d000e838d000f13cd000d838d0063443a000f0bcd000d838d000d838d000f038d000f038d000f038d0c1030100c1030100c103010000e838d0c1030100c1030100c1030100c1030100c10000b0c1000120c1000090c1030100c1000050c1030100c1030100c1030100c1030100c1030100c1000070c1030100c1030100c103010000b07c30c1030100c1030100c1030100c1030100c1030100c1030100c10003c0c1030100c103010000b47c30c1030100c1030100c1000120c1030100c1030100c10003c000f130d0c1030100c1030100c1030100c1030100c1030100c1000130c1030100c1030100c103010000e87c3000e07c30c1030100c1000090c1030100c1030100c1030100c1030100c1000220c1030100c1030100c1030100c103010000b00300400d2c1030100c1030100c10000b000787c30c1030100c103010000f01c3000d87c3000b00300400d200b0030040322c1030100c1030100c1030100c103010000f01c3000747c30c100023000d47c30c103010000747c3000d87c3000f07c1000b003004032200e87c3000b47c30c0430320c0430340 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030230c1030100c1000220c1000120c1000120c1000120c1000120c100012000d81c30c1000070c1000120c0870230c08483c0c08483c0c00083c000d81c30c1030100c1030100c1000050c1030100c1000120c1000120c1030100c1030100c1030100c103010000d87c1000c87c3000d07c1000d87c10c1030100c103010000f01c30 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030240c1000050c1000220c1030240c1000210c1030240c1030240c0140030c0180030c1000240c1000030c088c320c1030240c1030240c1030240c1030240c103024000f83430c1000030c1000180c1000110c1000120c1000110c100012000d81c30c1000030c1000120c1000090c1000210c1000090c1000120c1000110c100012000e81c30c1000030c1000120c100011000c87c3000f01c3000c87c3000f81c300043c300800d2c1000090c0100220030c83c0c1000050c1000090c1030100c1000210c1030100c1030100c103010000f03430c1030100c1030100c1030100c103010000f83430c1030100c1030100c1030100c1030100c103010000b8343000f0343000f03430c1000050c1030100c1030100c1030100c1030100c00483c0c00483c000b07c1000b07c3000b07c3000f83430c1030100c1030100c1030100c1030100c1030100c1000230c1000030c1030100c10003c0c1030100c1030100c1000090c1000210c1000090c100022000e82c30c1000120c1000120c1000110c100012000e82c30c1030100c1030100c1000030c1000120c1030100c103010000d81c3000d81c30c1030100c1030100c1030100c103010000f01c3000c87c3000f81c30c1030100c100013000c87c30c1000090c1000120c1000210c100012000e81c3000e81c3000e81c30c1030100c1000030c1000120c1000110014c83c000f01c30030c83c000e81c30c1000120c1000130030c83c0c08483c0c08483c0c08483c000f01c30c00083c000f81c3000741c3000353c3000347c30c1030100c1030100c1030100c1000090c1030100c1000120c1000210c1030100c103010000d82c3000f01c30c1000050c103010000f01c3000707c3000f02c30c1030100c1030100c1030100c1030100c103010000e82c3000f01c3000f01c30c1030100c1030100c1030100c103010000f01c3000e87c1000f02c30c1030100c1030100c1000210c100012000d82c3000f01c3000f01c30c1030100c1000030c1000120c100011000c87c3000f01c3000c87c3000f02c30c1030100c1030100c103010000f01c3000b07c3000b07c30c1030100c1000030c1030100c1000120c103010000f01c30c1000120c100013000c87c30c1030100c1030100c1030100c1030100030c43c0030c43c0c103010000f01c30030c43c0c103010000f01c30030c43c000e81c3000e81c3000e81c30c1030100c100013000e87c30c103010000f02c3000c87c3000f01c3000e87c1000f01c3000e07c10c100013000e87c3000e07c3000e07c3000e87c3000f01c3000e87c1000f81c30c1030100c100013000d87c300081c300c03c01302101b0034c103010000f01c10c103010000f01c1001043c00c0c32030c43c0030c43c00070bc3000f01c3000e8bc3000d0bc3000f01c30030c43c000d81c3000f01c3000f01c3000707c3000707c3000f04000403c2c100023000d87c3000d07c3000d07c3000d07c3000f01c3000cc7c3000f01c3000f03200403c200f01c3000d87c30c0430320c0430320c0430320c0430320c0430320c0430320 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030250c1030250c1000210c1000210c1000210c1000110c1000210c1000210c1000110c1000210c100021000f01c30c100012000f01c30c1000210c1030250c1000210c1030250c1030250c1000110c1000210c100021000f01c30c100012000f01c30c1000210c1000210c100012000f01c3000f01c3000cc7c30c1030250c1030100c1030100c1030100c103010000f01a3000f01a30c1000280c10000a0c1030100c1000210c1000210c103010000e069c0c103010000e069c000f0323000f0323000f0323000f03230c103010002f0323002f03230c1030250c103025000b04000401b2c1030100c100012000f0c630c1030250c1030100c103025000ac19c006702230c1030100c1000120018c19c000e859c000e859c0c1030100c103025000cc19c00670223000466300c62300883c00403c400f0623000f0623000f06630c09419c0c09419c000f06630018c19c0c1000110018c19c0008c39c0018c19c000f0c63000f0c630008c39c000e439c0008c39c0008c39c000e439c000e439c0009c39c000cc39c000bc39c0c1030100c1030250c103025000f02c30c1030100c1000210c1000210c1000110c1000210c103010000f02c30c100021000f02c30c100012000f02c30c1030100c1030100c1030100c1000110c1000280c1000210c1000210c103010000f0c630c1030100c100021000d41c3000f01c3000f01c30c1000210c1030100c1030100c103010000f01c3000f01c30c100021000f01c30c1030100c1000120c100021000e41c3000e41c3000e41c30c1000210c1030100c1030100c103010000f01c3000f01c30c1000210c100012000f01c3000e81c3000f01c30c100021000e41c30018c83c000f01c30018cc3c000f01c3000f01c3000ad83c0c1030100c103010000701c3000607c3000647c30c103010000701c30c103010000701c30c103025000600c30c103025000707c3000f03200401c200500c30c103025000701c3000713c30c094c1c000707c3000707c2000707c30c1030100c1000110c103010000e42c30030c13c0c1030100c1030100c1030100030c13c000f02c30c1000120c1030100c1030100c1000120c100021000d42c30030c13c0030c13c000f02c30c1000210c1030100c1030100c1030100030c13c000f02c30c1000210c100012000f02c30030c13c000f02c30c1030100c1030100c103010000f00c30c08493c000b01500493c2c05493c0c09491c0c1000120c1000210c1000310c103010000f0c630c100021000f04c300144c300c31c00c0c301803c400f0c63000f0c630c1030100c1030100c1000030c1000210c1030100c1030100c1000210c100022000e81c30c103010000e81c3000f01c3000e81c3000e41c3000f01c3000f01c30c1000210c100022000e81c30c103010000f01c30030c23c000f01c3000f01c3000f01c3000f01c3000e81c3000f01c3000e07c3000f01c3000e87c3000f01c3000f01c3000ec7c30c103010000701c30c1000210c1000220c100023000f01c3000701c3000701c3000f01c3000701c300041c300403c00802300f0034c103010000f01c30030c23c0018ca3c000f01c30018ca3c000701c3000b81c3000f01c3000f01c3000f01c3000f01c30018cc3c000f01c3000f01c30c010022000f01c30018ca3c000f01c3000d87c3000f01c3000d87c3000f01c3000f01c3000f01c3000f01c3000f01c3000f01c3000f01c30c043032000f01c30c043032000f01c30c0cb0100c0cb0100 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030250c1030240c1000050c1000110c1000090c1000090c1000110c1000090c1000110c1000110c1030100c0100110c0100110c1000110c0100110c0100110c1000060c1000220c10000a0c10000a0c1000220c1030100c1000220c10000a0c1000220c0100220c0100220c0100220c1000220c0100220c1030100c1030100c1030100c1030100c1000090c1030100c1030100c10000a0c1030100c1000110c1000110c1030100c1000110c0100110c0100110c1030100c1000220c1000220c1030100c1000220c0100220c0100220c1030100c1030100c1030100c1030100c100013000f01c30 (by decide +kernel) top)
    · exact z (s 0 262144 0x100f01e20c1000300c1000280c1000210c1000210c1000210c1000110c1000210c1000110c1000210c1000210c1000220c1000220c1000110c1000120c1000220c1000110c1000210c1030250050c43c0c103025000647c30c1000090c1000110c1000210c1000210c1000220c1000220c1000110c1000120c1000220c1000110c1000220c0100220c0100220c1000220c0100220014c83c0c10000a0c1030100c1000110c1030100c1000210c100021000701c3000701c3000701c3000701c3000701c30012c83c0012c83c000b0330040182c103010000701c3000701c3000701c30030c43c000701c30014c43c0014c43c000701c3000701c3000701c3000657c30006d7c30006583c0c1000030c1030100c103010000f03200401c2010cc3c0030c43c0010cc3c000701c30005543c0005d43c000701c3000741c30005cc3c0c094c1c0c00083c0c00083c0c00083c0012c83c0c1030100c1000110c1000090c10000a000e82c30c1030100c1000210c1000220c1000110c1000210c1030100c1030100c1000220c1000210c1000220c1000220c1000110c1000120c1000220030c43c0c103010000647c30c1030100c1030100c1030100c1000210c1000220c00c0220c00c0220c1000220c1000030c1000220c1030100c1030100c1030100c0100220c1000220c0100220c1000110c1000120c1000210c1000220c00c0220c00c0220c1000220c1000030c1000220c1030100c1030100c1030100c0100220c1000220c0100220c1000110c1000220c0100220c0100220c1000220c0100220c010022000ad83c0c0100220c010022000f01c30c010022000f01c30030c43c0c1030100030c43c0c1030100014c43c000647c30c1030100c1000110c1000220c1030100c1030100c008022000f00c30c1030100c1030100c103010000f00c3000f00c3000f02c30c1000120c1030100c1030100c1000110c1000120c1000210c1000220c00c0220c00c0220c00c0220c1000220c1000030c1000220c1030100c1030100c1030100c0100220c1000220c0100220c1000110c1000220c0100220c0100220c1000220c0100220010ca3c0c10301000054dc30010cc3c0030c43c00064bc3000647c30c103010000f03200401c2030c43c00070bc30c080c3c00083c300c03c200707c30c1000030c1030100c1030100c1000210c1000220c00c0220c00c0220c103010000f00c30c00c0220c00c0220c00c0220c1000220c00c022000e81c30c00c0220c1000220c00c0220c1000220c103010000f00c30c0100220c010022000f01c30c010022000f01c3000e07c3000e07c3000e07c3000e07c3000f01c3000e07c3000f01c30004e3c004c3c01002300f0034c00c022000c1c300803c2c103010000f00c3000f00c30c00c022000f00c30c00c0220c00c0220018cc3c0c00c022000d0bc3000f01c3000d8bc30c00c022000f01c30c00c022000b81c3000f01c3000f01c30c00c0220c1000230c00c022000d07c3000d07c3000d07c3000d07c3000f01c3000d87c3000f01c30c0430320c043032000b87c3000b87c3000f01c3000b87c30c0cb0100 (by decide +kernel) top)
    · exact z (s 0 262144 0x1000dc3c0000dc3c000f02c30000dc3c0000dc3c000b0400040032005c3c008023200f02c3000f02c3000f02c30000ce3c000d41c3000d41c30030c43c0030c43c000e41c3000e41c30030c43c0030c43c0030c43c000f01c30030c43c000d41c30030c43c0030c43c000d81c3000f01c30030c43c000e81c3000f01c30030c43c000d81c3000f01c30030c43c0014c83c000f01c3000b81c3000f01c30008ce3c000d01c3000d01c3000d01c3000d41c30030c43c0030c43c0018c43c0008cc3c0030c43c000f01c30030c43c000d01c30030c43c0018c43c000d01c3000d81c3000f01c30030c43c000c4fc3000ccfc3000f01c3000cd3c30004dc3c0008d3c3000f01c3000f01c30008dc3c0008c7c3000f02c3000d81c3000e01c3000e01c3000e41c30050c43c0050c43c0018c43c0008cc3c0050c43c000f01c30050c43c000e01c30050c43c0018c43c000e01c3000e81c3000f01c30050c43c000c8fc3000ccfc3000f01c3000ccbc3000cc7c3000c47c3000c93c30050c43c0050c43c000c8bc3000cd3c30050c43c000f01c3000cdc3c000c47c3000c87c3000f01c3000ac7c3000ac7c3000f02c30000ce3c0000ce3c0010c43c0c1030100001dc3c000e41c3000e41c3000e41c30010c43c0010cc3c0010c43c0010cc3c000e81c30010cc3c0010c43c0c1030100010cc3c000e81c3000f01c3000f01c3000b0300040032010c43c0c1030100004dc3c0c103010000f02c3000e81c3000f02c3000f02c3000b0300040032010c83c000f02c3000e48c3000d81c3000b81c30c103010000f01c30010c63c0008ce3c0010c43c0010c43c0010c43c0030c43c0030c43c000e01c3000e01c3000e01c3000e01c3000e01c3000e41c3000e41c30010c43c0010c43c0010c43c0030c43c0030c43c0010c43c0010c43c0c1030100010c43c0030c43c000f01c30030c43c000e01c30010c43c0010c43c000e01c3000e81c3000f01c30030c43c000e01c30010c43c0010c43c0010c43c000e01c3000e81c3000f01c3000f01c30030c43c0014c83c0014c83c000f01c3000d01c30010ca3c0c1030100008cdc3000d01c3000d81c3000f01c3000f01c30010c63c000ccbc3000cc7c30c1030100010c43c0030c43c0030c43c0018c43c0010cc3c0030c43c000f01c30030c43c000c47c3000c87c3000f01c3000e01c30010ca3c000c923c0008d23c000e01c3000e01c3000e01c3000e01c3000e41c30010cc3c0010d43c0c1030100010c43c0030c43c0030c43c0018c43c0010cc3c0030c43c000f01c30030c43c0010cc3c0010d43c0018c83c0010c43c000e01c30030c43c0018c43c000e01c3000e81c3000f01c30030c43c000ccfc3000cd7c3000f01c30010cc3c000f033004038200f033004038200ad83c0010cc3c0030c43c0030c43c000ad43c0010cc3c0030c43c000f01c30005c3c0043c300803800c0034c00083c0c00083c0c00083c000d84c30c103010000ccb3c000cc73c0004c73c000e01c30010ca3c000d01c3000ccdc30c103010000c8dc30008cdc3000e01c3000e81c3000d01c3000d81c3000f01c3000f01c3000f01c30010c63c0008ce3c0010cc3c0010d43c0010c43c0030c43c0030c43c0010cc3c0030c43c0030c43c0010cc3c0010d43c0c1030100010c43c0030c43c0030c43c0018c43c0010cc3c0030c43c000f01c30030c43c000ccbc3000cc7c30c103010000c87c30010c43c0030c43c0030c43c000e0bc30018c43c000cd3c30030c43c000f01c3000f01c30030c43c000c87c3000c87c3000f01c30010cc3c0010d43c0c103010000ac7c30010ca3c000e01c30010ca3c000ccdc3000acdc3000e01c3000e81c3000f01c3000f01c3000ace3c0010cc3c000cdc3c000cdc3c000cc7c30010cc3c0030c43c0030c43c000ccbc30010cc3c0030c43c000f01c30030c43c000cc7c3000e07c3000f01c3000f033004038200f033004038200f033004038200e07c3000f0330040382030c43c0030c43c000e0bc3000c43c0081c32030c43c000f01c30009c3c00c00b200e07c3000e07c3000e07c30010cc3c000dc3c00403c008023004003400dc3c00403c008023004003400d07c30018d83c0010ca3c0009a3c00c023200da3c00423c010023300d0dc30018d23c0010c63c000963c00c023200f01c3000f01c30008e3c00c02320093c300403c200c43c0081c3200d03c0081c3200d07c3001043c00c0c32030c43c0030c43c000d0bc300101c300c03c2030c43c000f01c30009c3c00c013200d07c3000d07c3000f01c30004c3c1c0430320c043032000b07c30004c3c1c05143c0c0cb010010f0bc30004c3c1c0cb010000f01c30c0cb010000f07c1000f07c1000f07c30 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x100b83590 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030240c1030240c1000180c1030240c1030250c1030250c1000240c1000240c1000180c1000180c100018000e83150c1000050c1030250c10000a0 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000030c1000030 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c103022000f01cb0c1030220c1030220c103023000f01c70c1030230c1030220 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030230c1000110c1000180c1000180c1000110c1000180022c3340c1000180c1000110c100018000f018b0c1000060c1000180c1000090c1000180c1000030 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1030230c1030230012c1b40c1030230032c1340001d0cb0c1000180c1000090c1000050c1000060c1000280c1000060c1000090c1000090c1030230c1000280c1000220c1000060c1000050c1000210c1000060c1000220c1000060c100028000ac1b4000ac1b40c1000280c1000220c1000220c100028000ac1b40c1000050c1000280c1000210002c3b40002c3b4000f0c0b000f0c4b000ac1b40009c0b00c02c2002c3b4000f0c0b0002c3b4000ac1b40002c3b40c1000280c1000280c1000090c1000090c1000180c1000180c1030230c1030230c1000280c1000280c1000060c1000220c103023004d028b0c1000280c1000060c100028000f028b000f028b0c1000090c1030230c1030230c1000180c1000180c1000180c1000180c103023004d028b0c1000180c1000120c100018000f028b000f028b0c1000050c1000060c1000280c1000180c1000220c1000060c1000280c1000220c1000280022c3340022c334000ac334000ac334000ac334000ac3340022c3340c1000280032c1340c1000180c1000220c1000180022c3340022c334000ac3340c1000180006c3340006c3340006c3340022c3340002c7340002c734000f088b0022c3340022c334000f08cb0022c3340022c3340022c334000ac7340022c3340022c3340022c334000e588b0c1000180c1000180c1000180c1000180c1000180c1000180c100018000f018b000f018b0c1030230c1030230c1030230062c2340062c234000d01cb0c1000060c1000180c1000280c1000220c100018000f018b000f018b000f018b000f018b000f018b000f018b0c10000a0c1000180c1030230c100012000d01cb0062c2340062c2340006ca340062c2340062c2340022ca34000f018b000f018b000d01cb000d01cb0062c234000f01cb000f01cb000d01cb0062c234000f01cb000f018b000f018b000f018b000f01cb0006c6340062c234000f01cb000f01cb000f018b000f01cb000f01cb0006ce34000e13cb000e53cb000e93cb000e13cb000f018b000f018b000e13cb000d038b000e8bcb000d038b000d038b000edc34000e13cb000f038b0062c434000e93cb000f01cb0062c43c000f038b000f038b000f01cb000f038b000f038b0c1030230c1000090c1000210c10000a0c1000090c1000090c1030230c1000090c1000090c10000a0c1000290c1000090c1000280c100014000f01c30c1030230c10000a0c1030230009c3c00c0232c10000a0042cc3c0c1030230c103023000b04000401b2c10000a0c1000090042cc3c0c10000a0c1000180c1000180c1000180006c6340c1030230c1030230c1030230009c3c00c0132009c3c00c0132c10000d0c1000180c1000180c10001a0042cc34000f034b0c10000a0c100014000adc380c100014000f02c30c10000a0c100014000f02c30082cc3c0082cc3c0082cc3c0 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000030c1000030c0180050c1000060c1000050c1000050c10000a0c1000050c1000180c10000a0c1000120c1000030c1000060c1000220c1000050c0140050c0140050c018003000f01ca0c1000050c10000a0c10001a0c08d4340c1000050c1000050c1000050c1000050c1000050c10000a0c1000050c10000a0c1000050c1000030c1000050c10000a0c1000110c1000050c10000a0c1000050c1000050c1000050c10000a0c1000030c1000050c100005000d41c30c1000050c10000a0009c3c00c0232c1000050c100012000d41c30c1000180c10000a0c10001a0c1000050c1000050c1000120011cc34000d41c30011cc3c0009c3400c0072c1000050c100018000e9c340c10001a0c10001a0c1000030c1000050c1000050c10000a0c1000030c1000090c1000050c1000090c1000140c1000050c1000110c10000a0c10000a0c1000050c1000050c1000030c1000050c10000a0009c3c00c0232c10000a0c10000a000e81c30c1000110c10000a000e81c30c1000050c1000140c1000150c100005000f01c30c10000a000f01c30009c3c00c0132009c3c00c0132009c3c00c0132c10000e0c10000d0c1000030c1000090c1000210c1000090c10000a0c00c00a0c018003000f01c50c1000050c10000a0c1000150c1000110c10000a0c10000a0082cc380082cc3c000e81c30009c3800c00b2c10000a0c1000140c100015000d5c380c1000150c0894380 (by decide +kernel) top)
    · exact z (s 0 262144 0x1 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000090c10000a0c1000090c10000c0c1000110c1000210c1000090c1000110c1000090c10000a0c1000120c1000090c1000210c1000090c10000c0c1000240c1000090c1000110c1000090c10000a0c1000120c1000090c1000210c1000090c10000c0c1000240c1000120 (by decide +kernel) top)
    · exact z (s 0 262144 0x1c1000050c1000280c10000c0c1000110c1000140c100012000b0400040032c1000210c1000240c1000220005c78008013201e02870c1000210c1000240c1000220c1000140c10002c0c1000240c1000120c1000120c100014001e05070c1000240c1000240c1000220c1000220c1000240c1000240c1000220c1000240c1000240c0100240c0100240001c1f8001e0a070001c1f80c0140240c0140240c0140240c1000240c0180240c018024000e80c7000b04000401820041c700801a2c10000a0c10000c0c10000c0c1000050c1000280c1000050c1000220c1000240c1000240c1000120c1000140c100014000e4147000e8147002e01470011c4b8000e8147002e01470003c8b8002e01470003c8b80003c8b8002e01470c1000110c1000140c1000120c10000a002e02470011c0b80c10000a0c10000c000f0247000f0247000e4147000e4147000e8147002e01470011c4b80011c0b80c1000110c1000210c1000240c1000140c1000240c1000240c1000120c1000220c100022002e01470c1000240c1000220c1000240c1000240c1000240c100012002e01470c1000240c1000120c1000140c1000240c1000240002cfb8000e82470001c1b8002e02470006cfb80001c1b80001c1b80001c1b80001c1b80011c1b80005c1b80011c1b80003c1b8002e02470c1000240c1000120c1000240c1000120c1000140c00c0240011c1b80001c1b80011c1b80011c1b80011c1b80c1000140c1000240c1000240c1000120c1000140c1000220c1000240c0100240c0100240c0100240c1000240c1000240c0140240c0140240c1000240c0140240c0140240c0140240c1000240c0140240c0100240011c1b8000d58470c0100240001c3b80011c1b80011c1b80c0140240011c1b80011c1b80c0140240011c1b80011c1b80c1000120c1000220c1000140c1000240c1000140c1000240c1000060c1000250c1000240c100012000e01c70c1000240c1000240c1000140c1000240c100024000e00c7000e00c7000e00c7000e40c7000e00c70011c5380005c538000e00c7000e80c70031c1380011c53800064ec70006cec70031c1380c1000120c100022000e00c70031c1380031c1380c1000240c1000120c1000140c1000240c1000220c1000240c00c0240c00c0240c1000240c00c0240c00c0240c1000240c1000060c1000240c1000240c1000120c1000240c0100240031c1380031c1380c0100240c0100240c0100240c1000240c0100240c0100240c0100240c0100240c0100240031c1380c0100240c0100240c0100240c0100240c010024000f00c70c0100240c0100240c0140240031c1380c0140240031c138000f00c70031c1380031c1380009c7380c00c0240c00c024000e01c70011cc38000e01c70c00c0240c00c0240c00c0240c1000240c00c0240c00c0240c010024000e01c7000b9a380c010024000e01c7000e01c7000e01c70c010024000e01c70031c2380c010024000e01c70031c238000e01c7000e01c7000e01c7000f01c7000f01c70 (by decide +kernel) top)
    · exact z (s 0 262144 0x100f00c7000f00c7000f00c7000e01c70009cc380009cc38000e8187000e8187000e8187000f0187000e0387000f01870001cc78000f0187001e0187001e0187000e0387000f0187001e0187001e0187000b031004006200f0187001e0287001e0287000e0387000f0187001e0287001e0287000b031004006200e03870001c878001e0287001e0287000f0307000f03070001c0f8000f03070001c0f80001c0f8001e03070003930700059307000993070001c0f80001c0f80001c0f80001c0f8000787070001c0f80001c0f80001c0f80001c0f80001c0f80001c0f80001c0f80001c0f8000987070001c4f80001c0f80001c0f80001c0f80001c0f80001c0f80001c0f80001c0f80001c0f8000987070001c0f80009c0f8000f030004007200e0e07000b4e07000e0e07000d4e070001c0f8000e0e0700094e070001c0f80001c0f8001e06070001c0f80001c1f80001c0f8000b4e070001c1f80009c0f80001c1f80001c0f8000d4e070001c1f80009c0f80001c1f80c090c070c08cc070c0c30100001c1f80c090c070c08d407000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000f00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000f00c70005cc380005cc380005cc38000e01c7000b034004030200b034004030200e8847000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e0147000e8147000e8147000e0147000e01470001c4b8000e03470001c4b8000e0147000f0147002e0147000e0147000e0347000f0147002e01470011c4b8000e0147000e01470001c4b8000e03470001c4b8000e03470001c4b8000e0147000f0147002e0147002e0147000e0147000e0347000f0147002e0147002e01470011c4b80005c8b8000e03470005c8b8002e0147002e0147000f04470001c1b8000e0c47000e1447000d8fb8000e0247000e0647000e0247000d06470001c1b80001c1b8000e0647000e0247000f0247000e0247000f02470001c1b80001c1b8002e02470001c5b8000992470001c1b80001c1b80001c1b80001c1b80001c1b80011c1b80009c1b80011c1b80001c1b80001c1b80001c1b80001c1b80001c1b80001c1b80011c1b8002e02470009c1b80011c1b80005c1b8002e0247000e0c47000d4c470001c1b8000f030004007200f0300040072001c3b80001c3b8000e0c47000d4c470001c3b8002e0447002e04470001c3b80011c1b80001c3b8000e0c470011c1b80001c3b8002e04470009c470080380040300080074c0408470001c3b80c0408470c0410470c040847000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c70011c6380009c6380009c6380009c638000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e01c7000e00c7000e00c7000e00c7000e00c7000f00c7000d53c7000d93c7000d13c7000e01c70005dc380005dc38000e00c7000e00c70001cb380001c3380001c338000e04c70001d338000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e00c7000e80c7000e00c70001cd380001d5380009c938000e02c70001c538000e00c7000e00c70011c538000e02c70009c538000e00c7000f00c70031c138000e00c7000e02c7000f00c70031c1380011c538000d8ec7000e02c7000d96c70031c1380031c138000e04c7000e00c7000e04c70001c338000e04c7000e00c7000f00c70031c1380031c1380001c7380001c3380011c3380011c3380009c338000e04c70011c3380031c1380011c338000e04c70031c1380001c7380001c7380031c1380031c1380001c7380011c3380031c1380005c7380c0400c70c0400c7000f0330040382001ce380001ce38000e00c70001ce38000e00c7000e00c70011c638000b5638000b9638000b1638000e00c7000e01c7000e00c7000e01c7000f00c7000b4e38000e01c7000e00c7000e01c7000f00c7000b8e38000e01c70001ce38000e00c7000f033004038200f033004038200b9a38000e01c70001ce38000e01c70011c6380011c638000e01c7000b9638000e01c7000e01c7000e01c70001ce38000e01c70011c6380031c2380005e380041c700803800c006400e01c7000e01c7000e01c7000e01c7000e01c7000e01c7000e01c7000e81c7000e01c7000f01c70009ce380c0400c70c084c380c080c380c0cf010000e01c70c084c380c0814380c051438000e01c70c0cf0100c0514380c0cf0100c0cf0100c0cf0100c0cf0100 (by decide +kernel) top)
end E22
end
namespace E22
open Finset SimpleGraph
open scoped Classical

/- In the six-column case choose an edge that favors the larger trace sum.
   If no such choice works, the high vertices form a bipartite graph by
   Andrásfai–Erdős–Sós. One of the low neighborhoods then gives a cheaper cut. -/

private noncomputable def sd6 (K : SimpleGraph (Fin 22)) (S : Finset (Fin 22))
    (i : Fin 22) : ℕ := ∑ j ∈ S, if K.Adj i j then (1:ℕ) else 0

private lemma sd6_all (K : SimpleGraph (Fin 22)) (i : Fin 22) :
    sd6 K univ i = K.degree i := by
  rw [sd6, ← K.card_neighborFinset_eq_degree i, K.neighborFinset_eq_filter, card_filter]

private lemma sd6_pair (K : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) (i : Fin 22) :
    sd6 K S i + sd6 K Sᶜ i = K.degree i := by
  unfold sd6
  rw [sum_add_sum_compl]
  exact sd6_all K i

private lemma sd6_sym (K : SimpleGraph (Fin 22)) (S T : Finset (Fin 22)) :
    ∑ i ∈ S, sd6 K T i = ∑ i ∈ T, sd6 K S i := by
  unfold sd6
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [K.adj_comm i j]

private lemma sd6_sep (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (S : Finset (Fin 22)) {i j : Fin 22} (h : K.Adj i j) :
    sd6 K S i + sd6 K S j ≤ S.card := by
  unfold sd6
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ S, (1:ℕ) := by
      refine sum_le_sum fun k _ => ?_
      by_cases a : K.Adj i k
      · have b : ¬K.Adj j k := fun b => tri _ (is3Clique_triple_iff.mpr ⟨h,a,b⟩)
        simp [a,b]
      · simp [a]; split <;> simp
    _ = _ := by simp

/- If a high vertex had no high neighbor, its independent low neighborhood
   would send at least 48 edges to the high vertices. The ends of a high edge
   already account for twelve distinct active vertices, giving at most 42. -/
private lemma sd6_active (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (L : Finset (Fin 22)) (few : L.card ≤ 9)
    (lo : ∀ i ∈ L, K.degree i = 7) (hi : ∀ i ∈ Lᶜ, 8 ≤ K.degree i)
    (small : ∀ i ∈ Lᶜ, ∀ j ∈ Lᶜ, K.Adj i j → K.degree i = 8 ∧
      K.edgeFinset.card + sd6 K L i ≤ 86)
    (m : 84 ≤ K.edgeFinset.card) :
    ∀ i ∈ Lᶜ, K.degree i = 8 ∧ K.edgeFinset.card + sd6 K L i ≤ 86 := by
  have nh : Lᶜ.card + L.card = 22 := by simp
  have ehi := sum_le_sum hi
  have elo : ∑ i ∈ L, K.degree i = 7 * L.card := by
    rw [sum_congr rfl lo, sum_const, smul_eq_mul, mul_comm]
  have bal : (∑ i ∈ Lᶜ, sd6 K L i) + ∑ i ∈ L, sd6 K L i = 7 * L.card := by
    rw [sd6_sym, ← sum_add_distrib]
    simp_rw [Nat.add_comm (sd6 K Lᶜ _), sd6_pair]
    exact elo
  simp only [sum_const, smul_eq_mul] at ehi
  obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ Lᶜ, ∃ v ∈ Lᶜ, K.Adj u v := by
    by_contra! h
    have hu : ∀ i ∈ Lᶜ, K.degree i = sd6 K L i := by
      intro i hi
      have z : sd6 K Lᶜ i = 0 := sum_eq_zero fun j hj => if_neg (h i hi j hj)
      have := sd6_pair K L i
      omega
    rw [sum_congr rfl hu] at ehi
    change Lᶜ.card * 8 ≤ ∑ i ∈ Lᶜ, sd6 K L i at ehi
    omega
  have many {a b : Fin 22} (ha : a ∈ Lᶜ) (hb : b ∈ Lᶜ) (ab : K.Adj a b) :
      6 ≤ sd6 K Lᶜ a := by
    obtain ⟨e,f⟩ := small a ha b hb ab
    have := sd6_pair K L a
    omega
  have u6 := many hu hv uv
  have v6 := many hv hu uv.symm
  intro i hi'
  by_contra h
  have z : sd6 K Lᶜ i = 0 := by
    refine sum_eq_zero fun j hj => if_neg fun ij => h (small i hi' j hj ij)
  have g : 8 ≤ sd6 K L i := by
    have := sd6_pair K L i
    have := hi i hi'
    omega
  have gl : sd6 K L i ≤ L.card := by
    rw [sd6, ← card_filter]
    exact card_filter_le ..
  have lb : 6 * sd6 K L i ≤ ∑ j ∈ Lᶜ, sd6 K L j := by
    rw [sd6_sym, sd6, mul_sum]
    refine sum_le_sum fun j hj => ?_
    split
    · rename_i ij
      have := sd6_sep K tri L ij
      have := sd6_pair K L j
      have := lo j hj
      omega
    · simp
  have ub : (∑ j ∈ Lᶜ, sd6 K L j) + 7 * sd6 K Lᶜ u + 7 * sd6 K Lᶜ v ≤
      ∑ _ ∈ Lᶜ, (9:ℕ) := by
    unfold sd6
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    change sd6 K L j + 7 * (if K.Adj u j then 1 else 0) + 7 * (if K.Adj v j then 1 else 0) ≤ 9
    by_cases a : K.Adj u j
    · have b : ¬K.Adj v j := fun b => tri _ (is3Clique_triple_iff.mpr ⟨uv,a,b⟩)
      simp only [a,b,if_true,if_false]
      have := (small j hj u hu a.symm).2
      omega
    · by_cases b : K.Adj v j
      · simp only [a,b,if_true,if_false]
        have := (small j hj v hv b.symm).2
        omega
      · simp only [a,b,if_false,mul_zero,add_zero]
        rw [sd6, ← card_filter]
        exact (card_filter_le ..).trans few
  simp only [sum_const, smul_eq_mul] at ub
  omega

private lemma sd6_paint (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (L : Finset (Fin 22)) (few : L.card ≤ 9)
    (active : ∀ i ∈ Lᶜ, K.degree i = 8 ∧ K.edgeFinset.card + sd6 K L i ≤ 86)
    (hcard : Lᶜ.card + 154 ≤ 2 * K.edgeFinset.card) :
    ∃ c : Fin 22 → Bool, ∀ i ∈ Lᶜ, ∀ j ∈ Lᶜ, K.Adj i j → c i ≠ c j := by
  let W := (Lᶜ : Finset (Fin 22))
  let G := K.induce (W : Set (Fin 22))
  have nh : Lᶜ.card + L.card = 22 := by simp
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by unfold W; omega)
  let : Nonempty ↥(W : Set (Fin 22)) := ⟨⟨i,hi⟩⟩
  have cf : G.CliqueFree 3 := tri.comap (SimpleGraph.Embedding.induce (W : Set (Fin 22))).isContained
  have bd : (3 * 2 - 4) * Fintype.card ↥(W : Set (Fin 22)) / (3 * 2 - 1) < G.minDegree := by
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    have d : G.degree v = sd6 K Lᶜ v.val := by
      rw [← G.card_neighborFinset_eq_degree v, G.neighborFinset_eq_filter, card_filter, sd6]
      exact (sum_subtype W (p := fun j => j ∈ (W : Set (Fin 22))) (fun _ => Iff.rfl)
        (fun j => if K.Adj v.val j then (1:ℕ) else 0)).symm
    rw [hv, d, show Fintype.card ↥(W : Set (Fin 22)) = W.card by simp]
    unfold W
    obtain ⟨e,f⟩ := active v.val v.property
    have := sd6_pair K L v.val
    omega
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := G) (r := 2) cf bd
  let b : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  refine ⟨fun i => if h : i ∈ W then b (paint ⟨i,h⟩) else false, ?_⟩
  intro i hi j hj ij
  dsimp only
  rw [dif_pos (show i ∈ W from hi), dif_pos (show j ∈ W from hj)]
  exact fun h => paint.valid (show G.Adj ⟨i,hi⟩ ⟨j,hj⟩ from ij) (b.injective h)

/- Try both orientations of the high coloring against the neighborhood cut
   at a low vertex v. The two costs sum to 14 times the low vertex count
   minus four times the low degree sum on the low neighbors of v. -/
private lemma sd6_low_cut (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    (L : Finset (Fin 22)) (l8 : L.card ≤ 8) (lo : ∀ i ∈ L, K.degree i = 7)
    (paint : Fin 22 → Bool) (hc : ∀ i ∈ Lᶜ, ∀ j ∈ Lᶜ, K.Adj i j → paint i ≠ paint j)
    (v : Fin 22) :
    (∑ i ∈ L, (if K.Adj v i then 1 else 0) * sd6 K L i) ≤ 11 := by
  let c (i : Fin 22) := if i ∈ L then decide (K.Adj v i) else paint i
  let d (i : Fin 22) := if i ∈ L then decide (K.Adj v i) else !(paint i)
  let a (i j : Fin 22) := if i ∈ L then (if K.Adj i j then (1:ℕ) else 0) else 0
  let b (i j : Fin 22) :=
    if i ∈ L then (if K.Adj v i then 1 else 0) *
      (if j ∈ L then (if K.Adj i j then (1:ℕ) else 0) else 0) else 0
  have row (i j : Fin 22) :
      (if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      (if K.Adj i j ∧ d i = d j then (1:ℕ) else 0) +
      2 * b i j + 2 * b j i = a i j + a j i := by
    by_cases ij : K.Adj i j
    · have ji := ij.symm
      by_cases x : i ∈ L
      · by_cases y : j ∈ L
        · have ex : ¬ (K.Adj v i ∧ K.Adj v j) := fun h =>
            tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,ij⟩)
          by_cases vi : K.Adj v i
          · have vj : ¬K.Adj v j := fun z => ex ⟨vi,z⟩
            simp [a,b,c,d,ij,ji,x,y,vi,vj]
          · by_cases vj : K.Adj v j <;> simp [a,b,c,d,ij,ji,x,y,vi,vj]
        · cases hv : decide (K.Adj v i) <;> cases hj : paint j <;>
            simp [a,b,c,d,ij,x,y,hv,hj]
      · by_cases y : j ∈ L
        · cases hv : decide (K.Adj v j) <;> cases hi : paint i <;>
            simp [a,b,c,d,ij,ji,x,y,hv,hi]
        · have ne := hc i (mem_compl.mpr x) j (mem_compl.mpr y) ij
          simp [a,b,c,d,ij,x,y,ne]
    · have ji : ¬ K.Adj j i := fun h => ij h.symm
      simp [ij,ji,a,b]
  have ta : (∑ i, ∑ j, a i j) = 7 * L.card := by
    have eq (i : Fin 22) : (∑ j, a i j) = if i ∈ L then 7 else 0 := by
      by_cases h : i ∈ L
      · simp only [a,h,if_true]
        exact (sd6_all K i).trans (lo i h)
      · simp [a,h]
    simp_rw [eq]
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
  have tb : (∑ i, ∑ j, b i j) =
       ∑ i ∈ L, (if K.Adj v i then 1 else 0) * sd6 K L i := by
    have eq (i : Fin 22) : (∑ j, b i j) =
        if i ∈ L then (if K.Adj v i then 1 else 0) * sd6 K L i else 0 := by
      by_cases h : i ∈ L
      · simp only [b,h,if_true,← mul_sum,sum_ite_mem,univ_inter,sd6]
      · simp [b,h]
    simp_rw [eq]
    rw [sum_ite_mem, univ_inter]
  have ta' : (∑ i, ∑ j, a j i) = 7 * L.card := by rw [sum_comm, ta]
  have tb' : (∑ i, ∑ j, b j i) =
       ∑ i ∈ L, (if K.Adj v i then 1 else 0) * sd6 K L i := by rw [sum_comm, tb]
  have total := sum_congr (s₁ := univ) rfl
    (fun i _ => sum_congr (s₁ := univ) rfl (fun j _ => row i j))
  simp only [sum_add_distrib, ← mul_sum, ta, ta', tb, tb'] at total
  have := floor c
  have := floor d
  omega

private lemma sd6_low_avg (K : SimpleGraph (Fin 22)) (L : Finset (Fin 22))
    (bounds : ∀ v, (∑ i ∈ L, (if K.Adj v i then 1 else 0) * sd6 K L i) ≤ 11) :
    6 * (∑ i ∈ L, sd6 K L i) ≤ 20 * L.card := by
  have b := sum_le_sum (s := L) fun v _ => bounds v
  have c (i : Fin 22) : (∑ v ∈ L, (if K.Adj v i then 1 else 0) * sd6 K L i) =
      sd6 K L i * sd6 K L i := by
    rw [← sum_mul]
    congr 1
    unfold sd6
    exact sum_congr rfl fun v _ => by rw [K.adj_comm i v]
  rw [sum_comm, sum_const, smul_eq_mul] at b
  simp_rw [c] at b
  have sq : ∀ d : ℕ, 6*d ≤ d*d + 9 := fun d => by nlinarith [sq_nonneg ((d : ℤ)-3)]
  have t := sum_le_sum (s := L) fun i _ => sq (sd6 K L i)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at t
  omega

theorem six23 (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (minK : ∀ i, 7 ≤ K.degree i)
    (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    (cap : ∀ i j, K.Adj i j → 8 ≤ K.degree i → 8 ≤ K.degree j →
      K.degree i + K.degree j ≤ 16) :
    ∃ u v, K.Adj u v ∧ 8 ≤ K.degree u ∧ 8 ≤ K.degree v ∧
      23 + (∑ j ∈ K.neighborFinset v, K.degree j) ≤ K.edgeFinset.card := by
  by_contra no
  let L := univ.filter (fun i => K.degree i ≤ 7)
  change L.card ≤ 9 at few
  have nh : Lᶜ.card + L.card = 22 := by simp
  have lo (i) (hi : i ∈ L) : K.degree i = 7 :=
    le_antisymm (mem_filter.mp hi).2 (minK i)
  have hi (i) (h : i ∈ Lᶜ) : 8 ≤ K.degree i := by
    simpa [L, Nat.succ_le_iff] using h
  have elo : ∑ i ∈ L, K.degree i = 7 * L.card := by
    rw [sum_congr rfl lo, sum_const, smul_eq_mul, mul_comm]
  have bal := sum_add_sum_compl L (fun i => K.degree i)
  rw [elo, K.sum_degrees_eq_twice_card_edges] at bal
  have ehi := sum_le_sum hi
  simp only [sum_const, smul_eq_mul] at ehi
  have m : 84 ≤ K.edgeFinset.card := by omega
  have small : ∀ i ∈ Lᶜ, ∀ j ∈ Lᶜ, K.Adj i j → K.degree i = 8 ∧
      K.edgeFinset.card + sd6 K L i ≤ 86 := by
    intro i hi' j hj ij
    have xi := hi i hi'
    have xj := hi j hj
    have up := cap i j ij xi xj
    have eq : K.degree i = 8 := by omega
    have cnt : (∑ k ∈ K.neighborFinset i, K.degree k) + sd6 K L i = 64 := by
      have z : sd6 K L i = ∑ k ∈ K.neighborFinset i, if k ∈ L then 1 else 0 := by
        rw [sd6, ← card_filter, ← card_filter]
        congr 1
        ext k
        simp [and_comm]
      rw [z, ← sum_add_distrib]
      calc
        _ = ∑ _ ∈ K.neighborFinset i, (8:ℕ) := by
          refine sum_congr rfl fun k hk => ?_
          by_cases h : k ∈ L
          · simp [lo k h, h]
          · have xk := hi k (mem_compl.mpr h)
            have := cap i k ((K.mem_neighborFinset i k).mp hk) xi xk
            rw [if_neg h]
            omega
        _ = 64 := by simp [eq]
    have deny : ¬ 23 + (∑ k ∈ K.neighborFinset i, K.degree k) ≤ K.edgeFinset.card :=
      fun h => no ⟨j,i,ij.symm,xj,xi,h⟩
    exact ⟨eq, by omega⟩
  have active := sd6_active K tri L few lo hi small m
  have total : ∑ i ∈ Lᶜ, K.degree i = Lᶜ.card * 8 := by
    rw [sum_congr rfl (fun i hi => (active i hi).1),sum_const,smul_eq_mul]
  have l8 : L.card ≤ 8 := by omega
  obtain ⟨paint,hc⟩ := sd6_paint K tri L few active (by omega)
  have low := sd6_low_avg K L (sd6_low_cut K tri floor L l8 lo paint hc)
  have ll : (∑ i ∈ Lᶜ, sd6 K L i) + ∑ i ∈ L, sd6 K L i = 7 * L.card := by
    rw [sd6_sym, ← sum_add_distrib]
    simp_rw [Nat.add_comm (sd6 K Lᶜ _), sd6_pair]
    exact elo
  have ub : ∑ i ∈ Lᶜ, sd6 K L i ≤ (86 - K.edgeFinset.card) * Lᶜ.card := by
    have b := sum_le_sum (s := Lᶜ) (fun i hi =>
      show sd6 K L i ≤ 86 - K.edgeFinset.card by have := (active i hi).2; omega)
    rw [sum_const,smul_eq_mul,mul_comm] at b
    exact b
  have upper : K.edgeFinset.card ≤ 86 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Lᶜ.card by omega)
    have := (active i hi).2
    omega
  interval_cases K.edgeFinset.card <;> omega
end E22
namespace E22
open Finset SimpleGraph
open scoped Classical

/- The maximal extension and transport of the cut bound follow @git-xuan's
   reduction R2 of the high minimum-degree case. The neighborhood cut was
   also used by @qu1r0ra. Here the two degree-eight ends are chosen by six23. -/

private lemma sum20 (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    {u v : Fin 22} (uv : K.Adj u v) (hv : 8 ≤ K.degree v) :
    K.degree u + K.degree v ≤ 20 := by
  let P := K.neighborFinset u
  let Q := K.neighborFinset v
  let X := (P ∪ Q)ᶜ
  have pq : Disjoint P Q := disjoint_left.mpr fun k a b =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv,(K.mem_neighborFinset u k).mp a,
      (K.mem_neighborFinset v k).mp b⟩)
  have size : X.card + (K.degree u + K.degree v) = 22 := by
    have e : (P ∪ Q).card = K.degree u + K.degree v := by
      rw [card_union_of_disjoint pq]
      simp [P,Q]
    rw [← e]
    exact (card_compl_add_card (P ∪ Q)).trans (Fintype.card_fin 22)
  let c (i : Fin 22) := decide (i ∈ Q)
  let a (i j : Fin 22) : ℕ :=
    (if i ∈ X then 1 else 0) * (if j ∈ Qᶜ then 1 else 0)
  have small (i j : Fin 22) :
      (if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ a i j + a j i := by
    split
    · rename_i h
      obtain ⟨ij,hc⟩ := h
      have eq : i ∈ Q ↔ j ∈ Q := by simpa [c] using hc
      have ni : i ∉ Q := fun hi =>
        tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset v i).mp hi,
          (K.mem_neighborFinset v j).mp (eq.mp hi),ij⟩)
      have nj := mt eq.mpr ni
      by_cases pi : i ∈ P
      · have pj : j ∉ P := fun h =>
          tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset u i).mp pi,
            (K.mem_neighborFinset u j).mp h,ij⟩)
        simp [a,X,pi,pj,ni,nj]
      · simp [a,X,pi,ni,nj]
    · omega
  have left : (∑ i, ∑ j, a i j) = X.card * Qᶜ.card := by
    simp only [a, ← mul_sum, ← sum_mul]
    rw [← card_filter, ← card_filter]
    congr 1 <;> congr 1 <;> ext <;> simp
  have right : (∑ i, ∑ j, a j i) = X.card * Qᶜ.card := by
    rw [sum_comm, left]
  have total := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => small i j))
  simp only [sum_add_distrib, left, right] at total
  have ub : Qᶜ.card ≤ 14 := by
    rw [card_compl, Fintype.card_fin, show Q.card = K.degree v from K.card_neighborFinset_eq_degree v]
    omega
  have := floor c
  have := Nat.mul_le_mul_left X.card ub
  omega

private lemma choose22 (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (minK : ∀ i, 7 ≤ K.degree i)
    (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9)
    (floor : ∀ c : Fin 22 → Bool,
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) :
    ∃ u v, K.Adj u v ∧ 8 ≤ K.degree u ∧ K.degree u ≤ K.degree v ∧
      (∀ i j, K.Adj i j → 8 ≤ K.degree i → 8 ≤ K.degree j →
        K.degree i + K.degree j ≤ K.degree u + K.degree v) ∧
      (K.degree u + K.degree v = 16 →
        23 + (∑ j ∈ K.neighborFinset v, K.degree j) ≤ K.edgeFinset.card) := by
  by_cases cap : ∀ i j, K.Adj i j → 8 ≤ K.degree i → 8 ≤ K.degree j →
      K.degree i + K.degree j ≤ 16
  · obtain ⟨u,v,uv,hu,hv,score⟩ := six23 K tri minK few floor cap
    have := cap u v uv hu hv
    refine ⟨u,v,uv,hu,by omega,?_,fun _ => score⟩
    exact fun i j ij hi hj => (cap i j ij hi hj).trans (by omega)
  push Not at cap
  obtain ⟨a,b,ab,ha,hb,gt⟩ := cap
  let E := univ.filter (fun t : Fin 22 × Fin 22 =>
    K.Adj t.1 t.2 ∧ 8 ≤ K.degree t.1 ∧ 8 ≤ K.degree t.2)
  have ex : E.Nonempty := ⟨(a,b), mem_filter.mpr ⟨mem_univ _,ab,ha,hb⟩⟩
  obtain ⟨⟨u,v⟩,hq,hm⟩ := exists_max_image E (fun t => K.degree t.1 + K.degree t.2) ex
  obtain ⟨uv,hu,hv⟩ := (mem_filter.mp hq).2
  have bound (i j) (ij : K.Adj i j) (hi : 8 ≤ K.degree i) (hj : 8 ≤ K.degree j) :
      K.degree i + K.degree j ≤ K.degree u + K.degree v :=
    hm (i,j) (mem_filter.mpr ⟨mem_univ _,ij,hi,hj⟩)
  have := bound a b ab ha hb
  rcases le_total (K.degree u) (K.degree v) with e | e
  · exact ⟨u,v,uv,hu,e,bound,fun h => by omega⟩
  · refine ⟨v,u,uv.symm,hv,e,?_,fun h => by omega⟩
    exact fun i j ij hi hj => (bound i j ij hi hj).trans (by omega)

end E22

open E22 Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3.H2 := by
  intro G tri least
  by_contra! h
  obtain ⟨minG, fewG⟩ := h
  obtain ⟨K, sub, sat⟩ := Finite.exists_le_maximal
    (p := fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) tri
  have de (i : Fin 22) : G.degree i ≤ K.degree i := G.degree_le_of_le sub
  have low (i : Fin 22) : 7 ≤ K.degree i := by
    have := minG i
    have := de i
    omega
  have few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 :=
    (card_le_card (fun i hi => mem_filter.mpr
      ⟨mem_univ _, (de i).trans (mem_filter.mp hi).2⟩)).trans (by omega)
  have floor (c : Fin 22 → Bool) :
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0 := by
    have h := least.2 (Set.mem_range_self c)
    refine h.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_)))
    by_cases same : G.Adj i j ∧ c i = c j
    · simp [same, show K.Adj i j ∧ c i=c j from ⟨sub same.1, same.2⟩]
    · simp [same]
  obtain ⟨u,v,uv,hu,huv,best,extra⟩ := choose22 K sat.1 low few floor
  have hv := hu.trans huv
  have up := sum20 K sat.1 floor uv hv
  let k := 22 - (K.degree u + K.degree v)
  have size : k + K.degree u + K.degree v = 22 := by unfold k; omega
  have hk : 2 ≤ k := by omega
  have hk' : k ≤ 6 := by omega
  have control (i : Fin 22) : K.degree i ≤ 9 ∨
      K.degree i + 8 ≤ K.degree u + K.degree v := by
    by_cases good : ∃ j, K.Adj i j ∧ 8 ≤ K.degree j
    · obtain ⟨j,ij,hj⟩ := good
      by_cases hi : 8 ≤ K.degree i
      · have := best i j ij hi hj
        omega
      · omega
    · left
      rw [← K.card_neighborFinset_eq_degree i]
      apply le_trans _ few
      apply card_le_card
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! high
      exact good ⟨j,(K.mem_neighborFinset i j).mp hj,high⟩
  have bounds (i) : 7 ≤ K.degree i ∧ K.degree i ≤ 12 := by
    have := control i
    have := low i
    omega
  have nine (h : 5 ≤ k) (i) : K.degree i ≤ 9 := by
    have := control i
    omega
  have capQ (h : 5 ≤ k) (i) (vi : K.Adj v i) : K.degree i ≤ 8 := by
    by_cases hi : 8 ≤ K.degree i
    · have := best v i vi hv hi
      omega
    · omega
  have capP (h : k = 6) (i) (ui : K.Adj u i) : K.degree i ≤ 8 := by
    by_cases hi : 8 ≤ K.degree i
    · have := best u i ui hu hi
      omega
    · omega
  obtain ⟨H,mem,P,Q,bad⟩ := graph_bad K sat uv rfl rfl size hk hk' bounds few nine capQ
    capP floor (fun _ => extra (by omega))
  exact noBad size hk hu huv mem bad
