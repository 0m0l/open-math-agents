import OMAStatements.S_opg_turans_problem_for_hypergraphs
import Mathlib

/-
Disproof of the second conjunct (Turán's K_5^(3) conjecture) of `main`.

Construction: the integer version of the Ma–Zhao lower-bound construction
(J. Ma, Y. Zhao, arXiv 2612.29241, which shows that the Turán density of K_5^(3) exceeds 3/4).
The vertex set Fin N with N = 2n = 36024632000 is split into 13 consecutive intervals (classes);
each pair of vertices is coloured red or blue by a fixed table on classes, except on six
class pairs where a circulant rule is used. The hypergraph FF consists of all triples that
are not monochromatic, together with all triples meeting each of the classes 0, 1, 2.
* `K5free`: no 5 vertices span all their triples (checked at the level of class patterns
  with `decide +kernel`).
* Goodman: 2 * #(non-monochromatic triples) = sum over vertices of red degree * blue degree;
  the degrees are computed exactly from the class sizes.
* Counting gives |FF| = n^2 (n - 1) + 8987924001 > n^2 (n - 1) for n = 18012316000.
-/

namespace TuranK5

def mask (c : ℕ) : ℕ :=
  [4623, 4599, 3703, 9, 8166, 8118, 8150, 4466, 4850, 3445, 2676, 5748, 2547].getD c 0

/-- fixed colour of a pair of classes (true = red) -/
def fr (c d : ℕ) : Bool := Nat.testBit (mask c) d

def isFree (c d : ℕ) : Bool :=
  (c == 3 && d == 5) || (c == 5 && d == 3) || (c == 7 && d == 9) || (c == 9 && d == 7) ||
  (c == 10 && d == 12) || (c == 12 && d == 10)

def x3 (c d e : ℕ) : Bool :=
  (c == 0 || d == 0 || e == 0) && (c == 1 || d == 1 || e == 1) && (c == 2 || d == 2 || e == 2)

def E (c d e : ℕ) (b1 b2 b3 : Bool) : Bool := (!(b1 == b2 && b2 == b3)) || x3 c d e

def ok (c d : ℕ) (b : Bool) : Bool := isFree c d || (b == fr c d)


def M9 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 b14 b24 : Bool) : Prop :=
  ∀ b34 : Bool, ok c3 c4 b34 = true → E c0 c3 c4 b03 b04 b34 = true → E c1 c3 c4 b13 b14 b34 = true → E c2 c3 c4 b23 b24 b34 = true → False
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 b14 b24 : Bool) : Decidable (M9 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04 b14 b24) := by unfold M9; infer_instance

def M8 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 b14 : Bool) : Prop :=
  ∀ b24 : Bool, ok c2 c4 b24 = true → E c0 c2 c4 b02 b04 b24 = true → E c1 c2 c4 b12 b14 b24 = true → M9 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04 b14 b24
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 b14 : Bool) : Decidable (M8 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04 b14) := by unfold M8; infer_instance

def M7 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 : Bool) : Prop :=
  ∀ b14 : Bool, ok c1 c4 b14 = true → E c0 c1 c4 b01 b04 b14 = true → M8 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04 b14
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 b04 : Bool) : Decidable (M7 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04) := by unfold M7; infer_instance

def M6 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 : Bool) : Prop :=
  ∀ b04 : Bool, ok c0 c4 b04 = true → M7 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23 b04
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 b23 : Bool) : Decidable (M6 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23) := by unfold M6; infer_instance

def M5 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 : Bool) : Prop :=
  ∀ b23 : Bool, ok c2 c3 b23 = true → E c0 c2 c3 b02 b03 b23 = true → E c1 c2 c3 b12 b13 b23 = true → M6 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13 b23
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 b13 : Bool) : Decidable (M5 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13) := by unfold M5; infer_instance

def M4 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 : Bool) : Prop :=
  ∀ b13 : Bool, ok c1 c3 b13 = true → E c0 c1 c3 b01 b03 b13 = true → M5 c0 c1 c2 c3 c4 b01 b02 b12 b03 b13
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 b03 : Bool) : Decidable (M4 c0 c1 c2 c3 c4 b01 b02 b12 b03) := by unfold M4; infer_instance

def M3 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 : Bool) : Prop :=
  ∀ b03 : Bool, ok c0 c3 b03 = true → M4 c0 c1 c2 c3 c4 b01 b02 b12 b03
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 b12 : Bool) : Decidable (M3 c0 c1 c2 c3 c4 b01 b02 b12) := by unfold M3; infer_instance

def M2 (c0 c1 c2 c3 c4 : ℕ) (b01 b02 : Bool) : Prop :=
  ∀ b12 : Bool, ok c1 c2 b12 = true → E c0 c1 c2 b01 b02 b12 = true → M3 c0 c1 c2 c3 c4 b01 b02 b12
instance (c0 c1 c2 c3 c4 : ℕ) (b01 b02 : Bool) : Decidable (M2 c0 c1 c2 c3 c4 b01 b02) := by unfold M2; infer_instance

def M1 (c0 c1 c2 c3 c4 : ℕ) (b01 : Bool) : Prop :=
  ∀ b02 : Bool, ok c0 c2 b02 = true → M2 c0 c1 c2 c3 c4 b01 b02
instance (c0 c1 c2 c3 c4 : ℕ) (b01 : Bool) : Decidable (M1 c0 c1 c2 c3 c4 b01) := by unfold M1; infer_instance

def M0 (c0 c1 c2 c3 c4 : ℕ) : Prop :=
  ∀ b01 : Bool, ok c0 c1 b01 = true → M1 c0 c1 c2 c3 c4 b01
instance (c0 c1 c2 c3 c4 : ℕ) : Decidable (M0 c0 c1 c2 c3 c4 ) := by unfold M0; infer_instance

def N4 (c0 c1 c2 c3 : ℕ) : Prop := ∀ c4 < 13, c3 ≤ c4 → M0 c0 c1 c2 c3 c4
instance (c0 c1 c2 c3 : ℕ) : Decidable (N4 c0 c1 c2 c3) := by unfold N4; infer_instance
def N3 (c0 c1 c2 : ℕ) : Prop := ∀ c3 < 13, c2 ≤ c3 → N4 c0 c1 c2 c3
instance (c0 c1 c2 : ℕ) : Decidable (N3 c0 c1 c2) := by unfold N3; infer_instance
def N2 (c0 c1 : ℕ) : Prop := ∀ c2 < 13, c1 ≤ c2 → N3 c0 c1 c2
instance (c0 c1 : ℕ) : Decidable (N2 c0 c1) := by unfold N2; infer_instance

set_option maxRecDepth 100000 in
theorem classK5 : ∀ c0 < 13, ∀ c1 < 13, c0 ≤ c1 → N2 c0 c1 := by
  decide +kernel


/-! ## The construction -/

def cls (v : ℕ) : ℕ :=
  if v < 3000 then 0 else if v < 6000 then 1 else if v < 9000 then 2 else
  if v < 18012246000 then 3 else if v < 18012322000 then 4 else if v < 18012398001 then 5 else
  if v < 36024474000 then 6 else if v < 36024489000 then 7 else if v < 36024518000 then 8 else
  if v < 36024553000 then 9 else if v < 36024568000 then 10 else if v < 36024597000 then 11 else 12

def st : ℕ → ℕ
  | 0 => 0
  | 1 => 3000
  | 2 => 6000
  | 3 => 9000
  | 4 => 18012246000
  | 5 => 18012322000
  | 6 => 18012398001
  | 7 => 36024474000
  | 8 => 36024489000
  | 9 => 36024518000
  | 10 => 36024553000
  | 11 => 36024568000
  | 12 => 36024597000
  | 13 => 36024632000
  | _ => 36024632000

def loc (v : ℕ) : ℕ := v - st (cls v)

def red (u v : ℕ) : Bool :=
  if isFree (cls u) (cls v) then
    (if cls u = 3 ∨ cls u = 5 then decide ((loc u + loc v) % 76001 < 76000)
      else decide ((loc u + loc v) % 5000 < 3000))
  else fr (cls u) (cls v)

set_option maxHeartbeats 4000000 in
theorem cls_lt (v : ℕ) : cls v < 13 := by
  unfold cls; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem cls_spec (v : ℕ) : st (cls v) ≤ v ∧ (v < 36024632000 → v < st (cls v + 1)) := by
  unfold cls; split_ifs <;> simp only [st] <;> omega

theorem st_mono : ∀ a < 14, ∀ b < 14, a ≤ b → st a ≤ st b := by decide

theorem cls_mono {v w : ℕ} (h : v ≤ w) (hw : w < 36024632000) : cls v ≤ cls w := by
  by_contra hc
  rw [not_le] at hc
  have h1 := (cls_spec w).2 hw
  have h2 := (cls_spec v).1
  have h3 := st_mono (cls w + 1) (by have := cls_lt w; omega) (cls v) (by have := cls_lt v; omega) hc
  omega

theorem cls_of {v c : ℕ} (hc : c < 13) (h1 : st c ≤ v) (h2 : v < st (c + 1)) : cls v = c := by
  have hN : st (c + 1) ≤ 36024632000 := by
    have := st_mono (c+1) (by omega) 13 (by omega) (by omega); simpa [st] using this
  have hv : v < 36024632000 := by omega
  rcases lt_trichotomy (cls v) c with hlt | heq | hgt
  · have := (cls_spec v).2 hv
    have := st_mono (cls v + 1) (by omega) c (by omega) hlt; omega
  · exact heq
  · have := (cls_spec v).1
    have := st_mono (c + 1) (by omega) (cls v) (by have := cls_lt v; omega) hgt; omega

theorem red_fixed {u v : ℕ} (h : isFree (cls u) (cls v) = false) : red u v = fr (cls u) (cls v) := by
  simp [red, h]

theorem fr_symm : ∀ c < 13, ∀ d < 13, fr c d = fr d c := by decide

theorem isFree_symm : ∀ c < 13, ∀ d < 13, isFree c d = isFree d c := by decide

theorem free_cases : ∀ c < 13, ∀ d < 13, isFree c d = true →
    ((c = 3 ∨ c = 5) ↔ (d = 3 ∨ d = 5)) := by decide

theorem red_symm (u v : ℕ) : red u v = red v u := by
  have hu := cls_lt u; have hv := cls_lt v
  unfold red
  rw [isFree_symm _ hu _ hv, fr_symm _ hu _ hv]
  split_ifs with h1 h2 h3 h3 <;> first
    | (exfalso; have := (free_cases _ hv _ hu h1); tauto)
    | (rw [Nat.add_comm])
    | rfl

abbrev NN : ℕ := 36024632000

def nonmono (T : Finset (Fin NN)) : Prop :=
  (∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ red a b = true) ∧ (∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ red a b = false)

def x123 (T : Finset (Fin NN)) : Prop :=
  (∃ a ∈ T, cls a = 0) ∧ (∃ a ∈ T, cls a = 1) ∧ (∃ a ∈ T, cls a = 2)

instance : DecidablePred nonmono := fun T => by unfold nonmono; infer_instance
instance : DecidablePred x123 := fun T => by unfold x123; infer_instance

def FF : Finset (Finset (Fin NN)) :=
  ((Finset.univ : Finset (Fin NN)).powersetCard 3).filter (fun T => nonmono T ∨ x123 T)

theorem edge_E {a b c : Fin NN} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : nonmono {a, b, c} ∨ x123 {a, b, c}) :
    E (cls a) (cls b) (cls c) (red a b) (red a c) (red b c) = true := by
  have sab := red_symm a b; have sac := red_symm a c; have sbc := red_symm b c
  rcases h with ⟨⟨p, hp, q, hq, hpq, hr⟩, ⟨p', hp', q', hq', hpq', hb⟩⟩ | ⟨⟨p, hp, h0⟩, ⟨q, hq, h1⟩, ⟨r, hr, h2⟩⟩
  · unfold E
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hp' hq'
    cases hrab : red a b <;> cases hrac : red a c <;> cases hrbc : red b c <;> simp <;>
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;>
      simp_all
  · unfold E x3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> simp_all

theorem K5free (K : Finset (Fin NN)) (hK : K.card = 5) (hsub : K.powersetCard 3 ⊆ FF) : False := by
  set f := K.orderEmbOfFin hK with hf
  have mem : ∀ i, f i ∈ K := fun i => K.orderEmbOfFin_mem hK i
  have lt : ∀ i j : Fin 5, i < j → f i < f j := fun i j h => f.strictMono h
  have ne : ∀ i j : Fin 5, i < j → f i ≠ f j := fun i j h => (lt i j h).ne
  have trip : ∀ i j k : Fin 5, i < j → j < k →
      E (cls (f i)) (cls (f j)) (cls (f k)) (red (f i) (f j)) (red (f i) (f k)) (red (f j) (f k)) = true := by
    intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have hT : ({f i, f j, f k} : Finset (Fin NN)) ∈ K.powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem _
      · rw [Finset.card_insert_of_notMem, Finset.card_pair (ne j k hjk)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne i j hij, ne i k hik⟩
    have := hsub hT
    simp only [FF, Finset.mem_filter] at this
    exact edge_E (ne i j hij) (ne i k hik) (ne j k hjk) this.2
  have mono : ∀ i j : Fin 5, i < j → cls (f i) ≤ cls (f j) := fun i j h =>
    cls_mono (Fin.le_iff_val_le_val.mp (lt i j h).le) (f j).isLt
  have okk : ∀ i j : Fin 5, ok (cls (f i)) (cls (f j)) (red (f i) (f j)) = true := by
    intro i j
    unfold ok
    cases hfr : isFree (cls (f i)) (cls (f j))
    · simp [red_fixed hfr]
    · simp
  have H := classK5 _ (cls_lt (f 0)) _ (cls_lt (f 1)) (mono 0 1 (by decide)) _ (cls_lt (f 2))
    (mono 1 2 (by decide)) _ (cls_lt (f 3)) (mono 2 3 (by decide)) _ (cls_lt (f 4))
    (mono 3 4 (by decide))
  exact H _ (okk 0 1) _ (okk 0 2) _ (okk 1 2) (trip 0 1 2 (by decide) (by decide))
    _ (okk 0 3) _ (okk 1 3) (trip 0 1 3 (by decide) (by decide))
    _ (okk 2 3) (trip 0 2 3 (by decide) (by decide)) (trip 1 2 3 (by decide) (by decide))
    _ (okk 0 4) _ (okk 1 4) (trip 0 1 4 (by decide) (by decide))
    _ (okk 2 4) (trip 0 2 4 (by decide) (by decide)) (trip 1 2 4 (by decide) (by decide))
    _ (okk 3 4) (trip 0 3 4 (by decide) (by decide)) (trip 1 3 4 (by decide) (by decide))
    (trip 2 3 4 (by decide) (by decide))

end TuranK5


namespace TuranK5

open Finset

theorem circ_base (M H i : ℕ) (hM : 0 < M) (hH : H ≤ M) :
    ∑ j ∈ range M, (if (i + j) % M < H then 1 else 0) = H := by
  induction i with
  | zero =>
    have : ∀ j ∈ range M, (if (0 + j) % M < H then 1 else 0) = if j < H then 1 else 0 := by
      intro j hj; rw [mem_range] at hj; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [sum_congr rfl this, ← card_filter]
    have : (range M).filter (· < H) = range H := by ext j; simp; omega
    rw [this, card_range]
  | succ i ih =>
    have e := Finset.sum_range_succ' (fun j => if (i + j) % M < H then 1 else 0) M
    have e2 := Finset.sum_range_succ (fun j => if (i + j) % M < H then 1 else 0) M
    have hm : (i + M) % M = i % M := by simp
    have h3 : ∑ j ∈ range M, (if (i + 1 + j) % M < H then 1 else 0)
        = ∑ j ∈ range M, (if (i + (j+1)) % M < H then 1 else 0) := by
      apply sum_congr rfl; intro j _; rw [show i + 1 + j = i + (j + 1) by ring]
    rw [h3]
    simp only [add_zero, hm] at e e2
    omega

theorem circ (M m H i : ℕ) (hM : 0 < M) (hH : H ≤ M) :
    ∑ j ∈ range (m * M), (if (i + j) % M < H then 1 else 0) = m * H := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∀ x ∈ range M, (if (i + (m * M + x)) % M < H then 1 else 0)
        = (if (i + x) % M < H then 1 else 0) := by
      intro x _
      have : (i + (m * M + x)) % M = (i + x) % M := by
        rw [show i + (m * M + x) = (i + x) + m * M by ring, Nat.add_mul_mod_self_right]
      rw [this]
    rw [Finset.sum_congr rfl this, circ_base M H i hM hH, Nat.succ_mul]

theorem st_succ_mono : ∀ c < 13, st c ≤ st (c+1) := by decide

theorem sum_blocks (f : ℕ → ℕ) : ∀ k ≤ 13, ∑ u ∈ Ico 0 (st k), f u
    = ∑ c ∈ range k, ∑ u ∈ Ico (st c) (st (c+1)), f u := by
  intro k hk
  induction k with
  | zero => simp [st]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega),
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (st_succ_mono k (by omega))]

theorem block_fixed (v d : ℕ) (hd : d < 13) (hf : isFree (cls v) d = false) :
    ∑ u ∈ Ico (st d) (st (d+1)), (if red v u = true then 1 else 0)
      = if fr (cls v) d = true then st (d+1) - st d else 0 := by
  have : ∀ u ∈ Ico (st d) (st (d+1)), (if red v u = true then 1 else 0)
      = (if fr (cls v) d = true then 1 else 0) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hcu : cls u = d := cls_of hd hu.1 hu.2
    rw [red_fixed (by rw [hcu]; exact hf), hcu]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  split_ifs <;> simp

theorem block_free (v d M m H : ℕ) (hd : d < 13) (hlen : st (d+1) - st d = m * M) (hM : 0 < M)
    (hH : H ≤ M) (hred : ∀ j < m * M, red v (st d + j) = decide ((loc v + j) % M < H)) :
    ∑ u ∈ Ico (st d) (st (d+1)), (if red v u = true then 1 else 0) = m * H := by
  rw [Finset.sum_Ico_eq_sum_range, hlen]
  have : ∀ j ∈ range (m * M), (if red v (st d + j) = true then 1 else 0)
      = (if (loc v + j) % M < H then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hred j hj]
    simp
  rw [Finset.sum_congr rfl this, circ M m H (loc v) hM hH]

theorem cls_block {d j : ℕ} (hd : d < 13) (hj : j < st (d+1) - st d) :
    cls (st d + j) = d ∧ loc (st d + j) = j := by
  have h := st_succ_mono d hd
  have hc : cls (st d + j) = d := cls_of hd (by omega) (by omega)
  refine ⟨hc, ?_⟩
  simp [loc, hc]

def blockVal (c d : ℕ) : ℕ :=
  if c = 3 ∧ d = 5 then 76000 else if c = 5 ∧ d = 3 then 237000 * 76000
  else if (c = 7 ∧ d = 9) ∨ (c = 10 ∧ d = 12) then 21000
  else if (c = 9 ∧ d = 7) ∨ (c = 12 ∧ d = 10) then 9000
  else if fr c d = true then st (d+1) - st d else 0

theorem free_list : ∀ c < 13, ∀ d < 13, isFree c d = true →
    (c = 3 ∧ d = 5) ∨ (c = 5 ∧ d = 3) ∨ (c = 7 ∧ d = 9) ∨ (c = 9 ∧ d = 7) ∨
    (c = 10 ∧ d = 12) ∨ (c = 12 ∧ d = 10) := by
  intro c _ d _ h
  simp only [isFree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  tauto

theorem blockSum_eq (v d : ℕ) (hd : d < 13) :
    ∑ u ∈ Ico (st d) (st (d+1)), (if red v u = true then 1 else 0) = blockVal (cls v) d := by
  have hcv := cls_lt v
  cases hf : isFree (cls v) d with
  | false =>
    rw [block_fixed v d hd hf]
    have h1 : ¬ (cls v = 3 ∧ d = 5) := by
      rintro ⟨e1, e2⟩; rw [e1, e2] at hf; simp [isFree] at hf
    have h2 : ¬ (cls v = 5 ∧ d = 3) := by
      rintro ⟨e1, e2⟩; rw [e1, e2] at hf; simp [isFree] at hf
    have h3 : ¬ ((cls v = 7 ∧ d = 9) ∨ (cls v = 10 ∧ d = 12)) := by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;> rw [e1, e2] at hf <;> simp [isFree] at hf
    have h4 : ¬ ((cls v = 9 ∧ d = 7) ∨ (cls v = 12 ∧ d = 10)) := by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩) <;> rw [e1, e2] at hf <;> simp [isFree] at hf
    simp only [blockVal, h1, h2, h3, h4, if_false]
  | true =>
    rcases free_list _ hcv _ hd hf with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [block_free v 5 76001 1 76000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 5) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]
    · rw [block_free v 3 76001 237000 76000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 3) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]
    · rw [block_free v 9 5000 7 3000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 9) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]
    · rw [block_free v 7 5000 3 3000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 7) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]
    · rw [block_free v 12 5000 7 3000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 12) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]
    · rw [block_free v 10 5000 3 3000 (by norm_num) (by simp [st]) (by norm_num) (by norm_num)]
      · simp [blockVal, h1]
      · intro j hj
        obtain ⟨hc, hl⟩ := cls_block (d := 10) (by norm_num) (by simpa [st] using hj)
        simp [red, h1, hc, hl, isFree]


/-! ## Degrees -/

def degT (c : ℕ) : ℕ := (∑ d ∈ range 13, blockVal c d) - (if fr c c = true then 1 else 0)

theorem sum_red (v : ℕ) :
    ∑ u ∈ range NN, (if red v u = true then 1 else 0) = ∑ d ∈ range 13, blockVal (cls v) d := by
  rw [Finset.range_eq_Ico, show (NN : ℕ) = st 13 from rfl, sum_blocks _ 13 le_rfl]
  exact sum_congr rfl (fun d hd => blockSum_eq v d (mem_range.mp hd))

theorem isFree_self : ∀ c < 13, isFree c c = false := by decide

theorem red_self (v : ℕ) : red v v = fr (cls v) (cls v) :=
  red_fixed (isFree_self _ (cls_lt v))

def rdeg (v : Fin NN) : ℕ := (univ.filter (fun u : Fin NN => u ≠ v ∧ red v u = true)).card
def bdeg (v : Fin NN) : ℕ := (univ.filter (fun u : Fin NN => u ≠ v ∧ red v u = false)).card

theorem rdeg_add (v : Fin NN) :
    rdeg v + (if fr (cls v) (cls v) = true then 1 else 0) = ∑ d ∈ range 13, blockVal (cls v) d := by
  rw [← sum_red]
  unfold rdeg
  rw [card_filter]
  set g : ℕ → ℕ := fun x => if x ≠ v.val ∧ red v x = true then 1 else 0 with hg
  have h1 : ∀ u : Fin NN, (if u ≠ v ∧ red v u = true then 1 else 0) = g u.val := by
    intro u; simp [hg, Fin.ext_iff]
  rw [sum_congr rfl (fun u _ => h1 u), Fin.sum_univ_eq_sum_range g NN]
  have hpt : ∀ u ∈ range NN, (if red v u = true then 1 else 0)
      = g u + (if v.val = u then (if red v v = true then 1 else 0) else 0) := by
    intro u _
    by_cases h : u = v.val
    · subst h; simp [hg]
    · have h' : v.val ≠ u := fun e => h e.symm
      simp [hg, h, h']
  rw [sum_congr rfl hpt, sum_add_distrib, sum_ite_eq (range NN) v.val, if_pos (mem_range.mpr v.isLt),
    red_self]

theorem rdeg_eq (v : Fin NN) : rdeg v = degT (cls v) := by
  have := rdeg_add v
  unfold degT; omega

theorem rb (v : Fin NN) : rdeg v + bdeg v = NN - 1 := by
  unfold rdeg bdeg
  have h1 := Finset.card_filter_add_card_filter_not (s := univ.filter (fun u : Fin NN => u ≠ v))
    (fun u => red v u = true)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (univ.filter (fun u : Fin NN => u ≠ v)).card = NN - 1 := by
    rw [Finset.filter_ne' univ v, Finset.card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [h2] at h1
  have e : ∀ u : Fin NN, (u ≠ v ∧ ¬ red v u = true) ↔ (u ≠ v ∧ red v u = false) := by
    intro u; simp
  rw [Finset.filter_congr (fun u _ => e u)] at h1
  exact h1

/-! ## Goodman's identity -/

abbrev P3 : Finset (Finset (Fin NN)) := (univ : Finset (Fin NN)).powersetCard 3

section Gen
variable {α : Type} [Fintype α] [DecidableEq α]

def bcG (r : α → α → Bool) (v : α) (T : Finset α) : Prop :=
  v ∈ T ∧ ∃ a ∈ T, ∃ b ∈ T, a ≠ v ∧ b ≠ v ∧ r v a = true ∧ r v b = false

instance (r : α → α → Bool) (v : α) : DecidablePred (bcG r v) := fun T => by unfold bcG; infer_instance
instance (r : α → α → Bool) (T : Finset α) : DecidablePred (fun v => bcG r v T) :=
  fun v => by unfold bcG; infer_instance

theorem G1a (r : α → α → Bool) (v : α) : ∀ p ∈ (univ.filter (fun u => u ≠ v ∧ r v u = true)) ×ˢ
    (univ.filter (fun u => u ≠ v ∧ r v u = false)),
    ({v, p.1, p.2} : Finset α) ∈ ((univ : Finset α).powersetCard 3).filter (bcG r v) := by
  rintro ⟨a, b⟩ hp
  simp only [mem_product, mem_filter, mem_univ, true_and] at hp
  obtain ⟨⟨hav, hra⟩, hbv, hrb⟩ := hp
  have hab : a ≠ b := by rintro rfl; rw [hra] at hrb; exact absurd hrb (by decide)
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem, card_pair hab]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hav e.symm, fun e => hbv e.symm⟩
  · refine ⟨by simp, a, by simp, b, by simp, hav, hbv, hra, hrb⟩

theorem G1b (r : α → α → Bool) (v : α) : ∀ p ∈ (univ.filter (fun u => u ≠ v ∧ r v u = true)) ×ˢ
    (univ.filter (fun u => u ≠ v ∧ r v u = false)), ∀ q ∈ (univ.filter (fun u => u ≠ v ∧ r v u = true)) ×ˢ
    (univ.filter (fun u => u ≠ v ∧ r v u = false)),
    ({v, p.1, p.2} : Finset α) = {v, q.1, q.2} → p = q := by
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
  simp only [mem_product, mem_filter, mem_univ, true_and] at hp hp'
  obtain ⟨⟨hav, hra⟩, hbv, hrb⟩ := hp
  obtain ⟨⟨hav', hra'⟩, hbv', hrb'⟩ := hp'
  have ha : a ∈ ({v, a', b'} : Finset α) := by rw [← heq]; simp
  have hb : b ∈ ({v, a', b'} : Finset α) := by rw [← heq]; simp
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl
  · exact absurd rfl hav
  · rcases hb with rfl | rfl | rfl
    · exact absurd rfl hbv
    · rw [hra] at hrb; exact absurd hrb (by decide)
    · rfl
  · rw [hra] at hrb'; exact absurd hrb' (by decide)

theorem G1c (r : α → α → Bool) (v : α) : ∀ T ∈ ((univ : Finset α).powersetCard 3).filter (bcG r v),
    ∃ p ∈ (univ.filter (fun u => u ≠ v ∧ r v u = true)) ×ˢ (univ.filter (fun u => u ≠ v ∧ r v u = false)),
    ({v, p.1, p.2} : Finset α) = T := by
  intro T hT
  simp only [bcG, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  obtain ⟨hcard, hvT, a, haT, b, hbT, hav, hbv, hra, hrb⟩ := hT
  refine ⟨(a, b), ?_, ?_⟩
  · simp [hav, hbv, hra, hrb]
  · have hab : a ≠ b := by rintro rfl; rw [hra] at hrb; exact absurd hrb (by decide)
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard, card_insert_of_notMem, card_pair hab]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hav e.symm, fun e => hbv e.symm⟩

theorem G1gen (r : α → α → Bool) (v : α) :
    (((univ : Finset α).powersetCard 3).filter (bcG r v)).card =
      (univ.filter (fun u => u ≠ v ∧ r v u = true)).card * (univ.filter (fun u => u ≠ v ∧ r v u = false)).card := by
  rw [← card_product]
  symm
  exact Finset.card_bij (fun (p : α × α) _ => ({v, p.1, p.2} : Finset α))
    (G1a r v) (fun p hp q hq h => G1b r v p hp q hq h)
    (fun T hT => by obtain ⟨p, hp, e⟩ := G1c r v T hT; exact ⟨p, hp, e⟩)

end Gen

abbrev bc (v : Fin NN) (T : Finset (Fin NN)) : Prop := bcG (fun x y : Fin NN => red x y) v T

theorem G1 (v : Fin NN) : (P3.filter (bc v)).card = rdeg v * bdeg v :=
  G1gen (fun x y : Fin NN => red x y) v

theorem bc_iff {x y z : Fin NN} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    bc x {x, y, z} ↔ red x y ≠ red x z := by
  constructor
  · rintro ⟨_, a, ha, b, hb, hax, hbx, hra, hrb⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · intro h
    refine ⟨by simp, ?_⟩
    cases hy : red x y <;> cases hz : red x z <;> rw [hy, hz] at h <;> simp at h
    · exact ⟨z, by simp, y, by simp, fun e => hxz e.symm, fun e => hxy e.symm, hz, hy⟩
    · exact ⟨y, by simp, z, by simp, fun e => hxy e.symm, fun e => hxz e.symm, hy, hz⟩

theorem nonmono_iff {x y z : Fin NN} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    nonmono {x, y, z} ↔ ¬ (red x y = red x z ∧ red x z = red y z) := by
  have syx := red_symm y x; have szx := red_symm z x; have szy := red_symm z y
  unfold nonmono
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, hr⟩, ⟨p', hp', q', hq', hpq', hb⟩⟩ ⟨e1, e2⟩
    simp only [mem_insert, mem_singleton] at hp hq hp' hq'
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> simp_all
  · intro h
    cases h1 : red x y <;> cases h2 : red x z <;> cases h3 : red y z <;> simp [h1, h2, h3] at h
    all_goals first
      | exact ⟨⟨x, by simp, z, by simp, hxz, h2⟩, ⟨x, by simp, y, by simp, hxy, h1⟩⟩
      | exact ⟨⟨x, by simp, y, by simp, hxy, h1⟩, ⟨x, by simp, z, by simp, hxz, h2⟩⟩
      | exact ⟨⟨y, by simp, z, by simp, hyz, h3⟩, ⟨x, by simp, y, by simp, hxy, h1⟩⟩
      | exact ⟨⟨x, by simp, y, by simp, hxy, h1⟩, ⟨y, by simp, z, by simp, hyz, h3⟩⟩

theorem G3 (T : Finset (Fin NN)) (hT : T.card = 3) :
    (univ.filter (fun v => bc v T)).card = if nonmono T then 2 else 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
  have hsub : univ.filter (fun v => bc v {x, y, z}) = ({x, y, z} : Finset (Fin NN)).filter (fun v => bc v {x, y, z}) := by
    ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  rw [hsub, card_filter, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
  have ey : ({x, y, z} : Finset (Fin NN)) = {y, x, z} := Finset.insert_comm _ _ _
  have ez : ({x, y, z} : Finset (Fin NN)) = {z, x, y} := by
    rw [Finset.pair_comm y z, Finset.insert_comm x z]
  have bx := bc_iff hxy hxz hyz
  have by' : bc y {x, y, z} ↔ red y x ≠ red y z := by rw [ey]; exact bc_iff (Ne.symm hxy) hyz hxz
  have bz : bc z {x, y, z} ↔ red z x ≠ red z y := by
    rw [ez]; exact bc_iff (Ne.symm hxz) (Ne.symm hyz) hxy
  rw [red_symm y x, red_symm z x, red_symm z y] at *
  simp only [bx, by', bz, nonmono_iff hxy hxz hyz]
  cases red x y <;> cases red x z <;> cases red y z <;> simp

theorem Gh2 : ∑ v : Fin NN, (P3.filter (bc v)).card = ∑ T ∈ P3, (univ.filter (fun v => bc v T)).card := by
  simp only [card_filter]
  exact Finset.sum_comm

theorem sum_ite_two {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ T ∈ s, (if p T then 2 else 0) = 2 * (s.filter p).card := by
  rw [← Finset.sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_comm _ _

theorem Gh4 : ∑ T ∈ P3, (if nonmono T then 2 else 0) = 2 * (P3.filter nonmono).card :=
  sum_ite_two P3 nonmono

theorem goodman : 2 * (P3.filter nonmono).card = ∑ v : Fin NN, rdeg v * bdeg v := by
  have h1 : ∑ v : Fin NN, rdeg v * bdeg v = ∑ v : Fin NN, (P3.filter (bc v)).card :=
    sum_congr rfl (fun v _ => (G1 v).symm)
  have h3 : ∑ T ∈ P3, (univ.filter (fun v => bc v T)).card = ∑ T ∈ P3, (if nonmono T then 2 else 0) :=
    sum_congr rfl (fun T hT => G3 T (mem_powersetCard.mp hT).2)
  rw [h1, Gh2, h3, Gh4]


/-! ## Final count -/

def dl : ℕ → ℕ
  | 0 => 18012315999
  | 1 => 18012315999
  | 2 => 18012315999
  | 3 => 18012315999
  | 4 => 18012316000
  | 5 => 18012316000
  | 6 => 18012315998
  | 7 => 18012316000
  | 8 => 18012316000
  | 9 => 18012316000
  | 10 => 18012316000
  | 11 => 18012316000
  | 12 => 18012316000
  | _ => 0

theorem degT_val : ∀ c < 13, degT c = dl c := by decide

theorem block_const (h : ℕ → ℕ) (c : ℕ) (hc : c < 13) :
    ∑ u ∈ Ico (st c) (st (c+1)), h (cls u) = (st (c+1) - st c) * h c := by
  have : ∀ u ∈ Ico (st c) (st (c+1)), h (cls u) = h c := by
    intro u hu; rw [mem_Ico] at hu; rw [cls_of hc hu.1 hu.2]
  rw [sum_congr rfl this, sum_const, Nat.card_Ico, smul_eq_mul]

theorem vertex_sum : ∑ v : Fin NN, rdeg v * bdeg v = 11687958688943837685588263848002 := by
  have h1 : ∀ v : Fin NN, rdeg v * bdeg v = degT (cls v) * (NN - 1 - degT (cls v)) := by
    intro v
    have e1 := rb v
    have e2 := rdeg_eq v
    have e3 : bdeg v = NN - 1 - rdeg v := by omega
    rw [e3, e2]
  rw [sum_congr rfl (fun v _ => h1 v),
    Fin.sum_univ_eq_sum_range (fun x => degT (cls x) * (NN - 1 - degT (cls x))) NN,
    Finset.range_eq_Ico, show (NN : ℕ) = st 13 from rfl,
    sum_blocks (fun x => degT (cls x) * (st 13 - 1 - degT (cls x))) 13 le_rfl]
  rw [sum_congr rfl (fun c hc => block_const (fun d => degT d * (st 13 - 1 - degT d)) c (mem_range.mp hc))]
  rw [sum_congr rfl (fun c hc => by rw [degT_val c (mem_range.mp hc)])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, st, dl]

theorem redX (p q : ℕ) (hp : cls p < 3) (hq : cls q < 3) : red p q = true := by
  have k1 : ∀ c < 3, ∀ d < 3, isFree c d = false := by decide
  have k2 : ∀ c < 3, ∀ d < 3, fr c d = true := by decide
  rw [red_fixed (k1 _ hp _ hq), k2 _ hp _ hq]

theorem disj (T : Finset (Fin NN)) (hT : T ∈ P3) (hx : x123 T) (hn : nonmono T) : False := by
  obtain ⟨⟨a, ha, h0⟩, ⟨b, hb, h1⟩, ⟨c, hc, h2⟩⟩ := hx
  have hab : a ≠ b := by rintro rfl; omega
  have hac : a ≠ c := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hT3 := (mem_powersetCard.mp hT).2
  have hEq : T = {a, b, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hT3, card_insert_of_notMem, card_pair hbc]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hab, hac⟩
  have hcls : ∀ x ∈ T, cls x < 3 := by
    intro x hx
    rw [hEq] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  obtain ⟨_, ⟨p, hp, q, hq, _, hpq⟩⟩ := hn
  rw [redX p q (hcls p hp) (hcls q hq)] at hpq
  exact absurd hpq (by decide)

def emb (k : ℕ) (h : k < 9000) : Fin NN := ⟨k, by show k < 36024632000; omega⟩

def phi (t : Fin 3000 × Fin 3000 × Fin 3000) : Finset (Fin NN) :=
  {emb t.1.val (by have := t.1.isLt; omega), emb (3000 + t.2.1.val) (by have := t.2.1.isLt; omega),
    emb (6000 + t.2.2.val) (by have := t.2.2.isLt; omega)}

theorem x123_card : 3000 ^ 3 ≤ (P3.filter x123).card := by
  have hu : (univ : Finset (Fin 3000 × Fin 3000 × Fin 3000)).card = 3000 ^ 3 := by
    simp [card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← hu]
  apply Finset.card_le_card_of_injOn phi
  · intro t _
    have l1 := t.1.isLt; have l2 := t.2.1.isLt; have l3 := t.2.2.isLt
    simp only [coe_filter, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · unfold phi
      rw [card_insert_of_notMem, card_pair]
      · simp [emb, Fin.ext_iff] <;> omega
      · simp [emb, Fin.ext_iff] <;> omega
    · refine ⟨⟨emb t.1.val (by omega), by simp [phi], ?_⟩, ⟨emb (3000 + t.2.1.val) (by omega), by simp [phi], ?_⟩,
        ⟨emb (6000 + t.2.2.val) (by omega), by simp [phi], ?_⟩⟩
      · exact cls_of (c := 0) (by norm_num) (by simp [st]) (by simp [st, emb] <;> omega)
      · exact cls_of (c := 1) (by norm_num) (by simp [st, emb]) (by simp [st, emb] <;> omega)
      · exact cls_of (c := 2) (by norm_num) (by simp [st, emb]) (by simp [st, emb] <;> omega)
  · intro s _ t _ hst
    have l1 := t.1.isLt; have l2 := t.2.1.isLt; have l3 := t.2.2.isLt
    have m1 := s.1.isLt; have m2 := s.2.1.isLt; have m3 := s.2.2.isLt
    have e1 : emb s.1.val (by omega) ∈ phi t := by rw [← hst]; simp [phi]
    have e2 : emb (3000 + s.2.1.val) (by omega) ∈ phi t := by rw [← hst]; simp [phi]
    have e3 : emb (6000 + s.2.2.val) (by omega) ∈ phi t := by rw [← hst]; simp [phi]
    simp only [phi, emb, mem_insert, mem_singleton, Fin.ext_iff] at e1 e2 e3
    have f1 : s.1.val = t.1.val := by omega
    have f2 : s.2.1.val = t.2.1.val := by omega
    have f3 : s.2.2.val = t.2.2.val := by omega
    exact Prod.ext (Fin.ext f1) (Prod.ext (Fin.ext f2) (Fin.ext f3))

end TuranK5


namespace TuranK5
open Finset

theorem FF_eq : FF = P3.filter nonmono ∪ P3.filter x123 := by
  ext T
  rw [mem_union, mem_filter, mem_filter]
  unfold FF
  rw [mem_filter]
  exact and_or_left

theorem FF_card : (FF).card = (P3.filter nonmono).card + (P3.filter x123).card := by
  rw [FF_eq]
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro T h1 h2
  exact disj T (mem_filter.mp h2).1 (mem_filter.mp h2).2 (mem_filter.mp h1).2

theorem FF_big : 18012316000 ^ 2 * (18012316000 - 1) < (FF).card := by
  have h1 := goodman
  rw [vertex_sum] at h1
  have h2 := x123_card
  rw [FF_card]
  omega

end TuranK5

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_turans_problem_for_hypergraphs.main) := by
  intro h
  have h2 := h.2 18012316000 TuranK5.FF
    (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2)
    (fun K hK hsub => TuranK5.K5free K hK hsub)
  have h3 := TuranK5.FF_big
  omega

