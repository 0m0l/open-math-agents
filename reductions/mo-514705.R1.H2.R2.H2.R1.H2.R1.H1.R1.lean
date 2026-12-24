import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step mo-514705.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
# Codimension six in degree two: five patterns of least sets

Let `D` be the family of complements of the members of `F`. It is a family of subsets of eight points, closed
under intersection, contains the empty set, and has no member with more than five points. Let `V k` be the
least member of `D` through the point `k`.

* Averaging. If positive weights on the points make the weighted sum of the excesses nonnegative at each
  six-point set `Q`, then some point is good, for arbitrary nonnegative coefficients (`average`).
* Local rule, proved here. The weight of a point depends on the number of points strictly below it in the
  preorder of the least sets, and on whether it is alone in its class. A kernel search over all systems of six
  least sets shows that this rule works at `Q`, except when the least sets of the six points of `Q`
  form one of five patterns (`cert_main`).
* The hypotheses `H1` to `H4` ask for weights in these five patterns. The points are sorted, and the least
  sets of the first six points are explicit. In the second pattern the case of seven atoms is separate.

Each hypothesis is a finite statement on eight points without the coefficients and without the family `F`.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset

/-- The first and the fifth pattern of the six least sets: all least sets of two points share one point. -/
def H1 : Prop :=
  ∀ (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 5) →
    (∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) →
    (V 6).card ≤ (V 7).card →
    (∀ i j : Fin 8, i ≤ j → j < 6 →
      100 * (V i).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card +
          ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0) ≤
        100 * (V j).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ j ∈ V l).card +
          ((if j ∈ V 6 then 1 else 0) + if j ∈ V 7 then 2 else 0)) →
    ((V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {2} ∧ V 3 = {2, 3} ∧ V 4 = {2, 4} ∧ V 5 = {2, 5}) ∨
      (V 0 = {0} ∧ V 1 = {0, 1} ∧ V 2 = {0, 2} ∧ V 3 = {0, 3} ∧ V 4 = {0, 4} ∧ V 5 = {0, 5})) →
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 →
      ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

/-- Second pattern: four atoms and one atom inside a pair, except when the other two points are atoms too. -/
def H2 : Prop :=
  ∀ (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 5) →
    (∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) →
    (V 6).card ≤ (V 7).card →
    (∀ i j : Fin 8, i ≤ j → j < 6 →
      100 * (V i).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card +
          ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0) ≤
        100 * (V j).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ j ∈ V l).card +
          ((if j ∈ V 6 then 1 else 0) + if j ∈ V 7 then 2 else 0)) →
    ((V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {2} ∧ V 3 = {3} ∧ V 4 = {4} ∧ V 5 = {4, 5}) ∧
      ¬(V 6 = {6} ∧ V 7 = {7})) →
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 →
      ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

/-- Third and fourth pattern of the six least sets. -/
def H3 : Prop :=
  ∀ (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 5) →
    (∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) →
    (V 6).card ≤ (V 7).card →
    (∀ i j : Fin 8, i ≤ j → j < 6 →
      100 * (V i).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card +
          ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0) ≤
        100 * (V j).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ j ∈ V l).card +
          ((if j ∈ V 6 then 1 else 0) + if j ∈ V 7 then 2 else 0)) →
    ((V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {2} ∧ V 3 = {3} ∧ V 4 = {3, 4} ∧ V 5 = {3, 5}) ∨
      (V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {1, 2} ∧ V 3 = {1, 3} ∧ V 4 = {1, 4} ∧ V 5 = {1, 5})) →
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 →
      ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

/-- Second pattern when the other two points are atoms: seven of the eight points are atoms. -/
def H4 : Prop :=
  ∀ (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 5) →
    (∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) →
    (V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {2} ∧ V 3 = {3} ∧ V 4 = {4} ∧ V 5 = {4, 5} ∧ V 6 = {6} ∧ V 7 = {7}) →
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 →
      ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

open Finset


private def enc0 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc0 f n + f n * 2 ^ (32 * n)
private theorem enc_ex : ∃ e : (ℕ → ℕ) → ℕ → ℕ, e = enc0 := ⟨_, rfl⟩
/-- `enc0` behind an existential, so that no tactic unfolds it. -/
private noncomputable def enc : (ℕ → ℕ) → ℕ → ℕ := enc_ex.choose
private theorem enc_eq : enc = enc0 := enc_ex.choose_spec
private theorem enc_zero (f : ℕ → ℕ) : enc f 0 = 0 := by rw [enc_eq]; rfl
private theorem enc_succ (f : ℕ → ℕ) (n : ℕ) : enc f (n + 1) = enc f n + f n * 2 ^ (32 * n) := by
  rw [enc_eq]; rfl

private theorem enc_lt {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) (n : ℕ) : enc f n < 2 ^ (32 * n) := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih =>
    have h1 : f n * 2 ^ (32 * n) + 2 ^ (32 * n) ≤ 2 ^ 32 * 2 ^ (32 * n) := by
      have := Nat.mul_le_mul_right (2 ^ (32 * n)) (hf n)
      rwa [Nat.succ_mul] at this
    have h2 : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by rw [← pow_add]; congr 1; ring
    rw [enc_succ, h2]; omega

private theorem enc_testBit {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) (n i : ℕ) :
    (enc f n).testBit i = (decide (i < 32 * n) && (f (i / 32)).testBit (i % 32)) := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih =>
    rw [enc_succ, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (enc_lt hf n)]
    split_ifs with h
    · rw [ih]; have : i < 32 * (n + 1) := by omega
      simp [h, this]
    · by_cases h2 : i < 32 * (n + 1)
      · have e1 : i / 32 = n := by omega
        have e2 : i % 32 = i - 32 * n := by omega
        simp [h2, e1, e2]
      · have : f n < 2 ^ (i - 32 * n) := lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [h2, Nat.testBit_lt_two_pow this]

private def fu (g : ℕ → Bool) (s : ℕ) : ℕ := if g s then 2 ^ 32 - 1 else 0
private theorem fu_lt (g : ℕ → Bool) (s : ℕ) : fu g s < 2 ^ 32 := by unfold fu; split_ifs <;> norm_num
private theorem fl_ex : ∃ e : (ℕ → Bool) → ℕ, ∀ g, e g = enc (fu g) 256 := ⟨_, fun _ => rfl⟩
private noncomputable def fl : (ℕ → Bool) → ℕ := fl_ex.choose
private theorem fl_def (g : ℕ → Bool) : fl g = enc (fu g) 256 := fl_ex.choose_spec g

private theorem fl_testBit (g : ℕ → Bool) (i : ℕ) : (fl g).testBit i = (decide (i < 8192) && g (i / 32)) := by
  rw [fl_def, enc_testBit (fu_lt g)]
  have : i % 32 < 32 := Nat.mod_lt _ (by norm_num)
  unfold fu
  split_ifs with h
  · rw [Nat.testBit_two_pow_sub_one]; simp [h, this]
  · simp [h]

private theorem fl_or (g h : ℕ → Bool) : fl g ||| fl h = fl fun s => g s || h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, fl_testBit]; cases decide (i < 8192) <;> simp
private theorem fl_and (g h : ℕ → Bool) : fl g &&& fl h = fl fun s => g s && h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, fl_testBit]; cases decide (i < 8192) <;> simp
private theorem fl_xor (g h : ℕ → Bool) : fl g ^^^ fl h = fl fun s => g s ^^ h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, fl_testBit]; cases decide (i < 8192) <;> simp
private theorem fl_shift (g : ℕ → Bool) (k : ℕ) :
    fl g >>> (32 * k) = fl fun s => decide (s + k < 256) && g (s + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight, fl_testBit]
  have e : (32 * k + i) / 32 = i / 32 + k := by omega
  rw [e]
  by_cases h : i / 32 + k < 256
  · have h1 : 32 * k + i < 8192 := by omega
    have h2 : i < 8192 := by omega
    simp [h, h1, h2]
  · have h1 : ¬ 32 * k + i < 8192 := by omega
    simp [h, h1]
private theorem fl_enc (g : ℕ → Bool) {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) :
    fl g &&& enc f 256 = enc (fun s => if g s then f s else 0) 256 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, fl_testBit, enc_testBit hf, enc_testBit (by intro s; split_ifs; exacts [hf s, by norm_num])]
  by_cases h : i < 8192 <;> by_cases h' : g (i / 32) <;> simp [h, h']
private theorem fl_zero {g : ℕ → Bool} (h : ∀ s < 256, g s = false) : fl g = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [fl_testBit, Nat.zero_testBit]
  by_cases h1 : i < 8192
  · rw [h _ (by omega)]; simp
  · simp [h1]
/-- The field of one set. -/
private def F (T : ℕ) : ℕ := 4294967295 <<< (32 * T)
private theorem F_eq {T : ℕ} (hT : T < 256) : F T = fl fun s => s == T := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [fl_testBit, F, Nat.testBit_shiftLeft, show 4294967295 = 2 ^ 32 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem enc_mod (f : ℕ → ℕ) (n : ℕ) : enc f n % 4294967295 = (∑ s ∈ range n, f s) % 4294967295 := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih =>
    rw [enc_succ, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, pow_mul, Nat.pow_mod]
    simp [Nat.add_mod]

private def on : ℕ → ℕ
  | 0 => 1
  | k + 1 => on k + (on k <<< (32 * 2 ^ k))
private def aw (w : ℕ → ℕ) (k s : ℕ) : ℕ := ∑ i ∈ range k, if s.testBit i then 2 * w i else 0
private def tb (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => tb w k + ((tb w k + 2 * w k * on k) <<< (32 * 2 ^ k))

private theorem enc_add (f : ℕ → ℕ) (n m : ℕ) : enc f (n + m) = enc f n + enc (fun s => f (n + s)) m * 2 ^ (32 * n) := by
  induction m with
  | zero => simp [enc_zero]
  | succ m ih => rw [← add_assoc, enc_succ, ih, enc_succ, mul_add, pow_add]; ring
private theorem enc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ s < n, f s = g s) : enc f n = enc g n := by
  induction n with
  | zero => rw [enc_zero, enc_zero]
  | succ n ih => rw [enc_succ, enc_succ, ih fun s hs => h s (by omega), h n (by omega)]
private theorem enc_lin (f : ℕ → ℕ) (c n : ℕ) : enc (fun s => f s + c) n = enc f n + c * enc (fun _ => 1) n := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih => simp only [enc_succ, ih]; ring
private theorem on_eq (k : ℕ) : on k = enc (fun _ => 1) (2 ^ k) := by
  induction k with
  | zero => rw [pow_zero, show (1:ℕ) = 0 + 1 from rfl, enc_succ, enc_zero]; simp [on]
  | succ k ih => rw [on, pow_succ, mul_two, enc_add, ih, Nat.shiftLeft_eq]
private theorem tb_eq (w : ℕ → ℕ) (k : ℕ) : tb w k = enc (aw w k) (2 ^ k) := by
  induction k with
  | zero => rw [pow_zero, show (1:ℕ) = 0 + 1 from rfl, enc_succ, enc_zero]; simp [tb, aw]
  | succ k ih =>
    rw [tb, pow_succ, mul_two, enc_add, Nat.shiftLeft_eq, on_eq, ih, ← enc_lin]
    congr 1
    · refine enc_congr fun s hs => ?_
      rw [aw, aw, sum_range_succ, Nat.testBit_lt_two_pow hs]; simp
    · congr 1
      refine enc_congr fun s hs => ?_
      rw [aw, aw, sum_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hs]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]

/-- Force the evaluation of a number before it is used. -/
private def fo (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
private theorem fo_eq (n : ℕ) (f : ℕ → Bool) : fo n f = f n := by cases n <;> rfl

/-- Closed form of the mask of the sets without `j`. -/
private def nf (j : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 8192) 1) (Nat.succ (Nat.pow 2 (Nat.mul 32 (Nat.pow 2 j))))
set_option maxRecDepth 100000 in
private theorem nf_eq0 : ∀ j < 8, nf j = enc0 (fu fun s => !s.testBit j) 256 := by decide +kernel
private theorem nf_eq (j : ℕ) (hj : j < 8) : nf j = fl fun s => !s.testBit j := by rw [fl_def, enc_eq, nf_eq0 j hj]
private def st (X : ℕ) (p : ℕ × ℕ) : ℕ := (X ||| X >>> p.1) &&& p.2
private def sp (j : ℕ) : ℕ × ℕ := (32 * 2 ^ j, nf j)
private def mt (l : List (ℕ × ℕ)) (X : ℕ) : ℕ := l.foldl st X

private theorem bit_add : ∀ s < 256, ∀ j < 8, s.testBit j = false → ∀ i < 8,
    (s + 2 ^ j).testBit i = (s.testBit i || i == j) := by decide +kernel

private theorem mt_sound (l : List ℕ) (hl : ∀ j ∈ l, j < 8) (g : ℕ → Bool) :
    ∃ h : ℕ → Bool, mt (l.map sp) (fl g) = fl h ∧ ∀ s < 256, h s = true → ∃ t < 256, g t = true ∧
      ∀ i < 8, s.testBit i = (t.testBit i && !l.contains i) := by
  induction l generalizing g with
  | nil =>
    refine ⟨g, by rw [List.map_nil, mt, List.foldl_nil], fun s hs h => ⟨s, hs, h, fun i _ => ?_⟩⟩
    rw [List.contains_nil, Bool.not_false, Bool.and_true]
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    have e : st (fl g) (sp j) = fl fun s => (g s || (decide (s + 2 ^ j < 256) && g (s + 2 ^ j))) && !s.testBit j := by
      unfold st sp
      dsimp only
      rw [nf_eq j hj, fl_shift, fl_or, fl_and]
    obtain ⟨h, h1, h2⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      fun s => (g s || (decide (s + 2 ^ j < 256) && g (s + 2 ^ j))) && !s.testBit j
    refine ⟨h, ?_, fun s hs hh => ?_⟩
    · rw [List.map_cons, mt, List.foldl_cons, e]; exact h1
    obtain ⟨t, ht, hgt, hb⟩ := h2 s hs hh
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hgt
    obtain ⟨hgt | ⟨hlt, hgt⟩, hbit⟩ := hgt
    · refine ⟨t, ht, hgt, fun i hi => ?_⟩
      rw [hb i hi, List.contains_cons]
      by_cases hij : i = j
      · subst hij; simp [hbit]
      · have hij' : (i == j) = false := by simpa using hij
        simp [hij']
    · refine ⟨t + 2 ^ j, hlt, hgt, fun i hi => ?_⟩
      rw [hb i hi, bit_add t ht j hj hbit i hi, List.contains_cons]
      by_cases hij : i = j
      · subst hij; simp [hbit]
      · have hij' : (i == j) = false := by simpa using hij
        simp [hij']

private abbrev En := ℕ × List (ℕ × ℕ)
private def mk (T : ℕ) : En := (T, ((List.range 8).filter fun j => !T.testBit j).map sp)

private theorem mk_sound {T : ℕ} (hT : T < 256) (g : ℕ → Bool) :
    ∃ h : ℕ → Bool, mt (mk T).2 (fl g) = fl h ∧ ∀ s < 256, h s = true → ∃ t < 256, g t = true ∧ s = t &&& T := by
  obtain ⟨h, h1, h2⟩ := mt_sound ((List.range 8).filter fun j => !T.testBit j)
    (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1) g
  refine ⟨h, h1, fun s hs hh => ?_⟩
  obtain ⟨t, ht, hg, hb⟩ := h2 s hs hh
  refine ⟨t, ht, hg, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Nat.testBit_and]
  by_cases hi : i < 8
  · rw [hb i hi]
    congr 1
    have : (List.filter (fun j => !T.testBit j) (List.range 8)).contains i = !T.testBit i := by
      rw [Bool.eq_iff_iff]; simp [hi]
    rw [this]; simp
  · have p : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs p), Nat.testBit_lt_two_pow (lt_of_lt_of_le ht p)]; simp

/-- The bound at a node: `G` holds the known sets and the possible heavy sets. -/
private def bd (A O1 W G : ℕ) : Bool :=
  Nat.ble ((G &&& A) % 4294967295) (W * ((G &&& O1) % 4294967295))

private def bb (A O1 W : ℕ) : List En → ℕ → ℕ → ℕ → Bool
  | [], _, _, G => bd A O1 W G
  | e :: l, I, O, G =>
    bd A O1 W G ||
    bif Nat.beq ((I ||| O) &&& F e.1) 0 then
      (fo (I ||| (F e.1 ||| mt e.2 I)) fun I' =>
        (!(Nat.beq (I' &&& O) 0)) || fo (G ||| I') fun G' => bb A O1 W l I' O G') &&
      (fo (O ||| F e.1) fun O' => fo ((G ||| F e.1) ^^^ F e.1) fun G' => bb A O1 W l I O' G')
    else bb A O1 W l I O G

private def Ine (b q : ℕ → Bool) (a : ℕ → ℕ) (W : ℕ) : Prop :=
  ∑ s ∈ range 256, (if b s && q s then a s else 0) ≤ ∑ s ∈ range 256, if b s && q s then W else 0

private structure Inv (b q : ℕ → Bool) (a : ℕ → ℕ) (W : ℕ) (i o g : ℕ → Bool) : Prop where
  hi : ∀ s < 256, i s = true → b s = true ∧ q s = true
  ho : ∀ s < 256, o s = true → b s = false
  h1 : ∀ s < 256, b s = true → q s = true → W < a s → g s = true
  h2 : ∀ s < 256, g s = true → q s = true ∧ (b s = true ∨ W < a s)

private theorem bd_sound {b q : ℕ → Bool} {a : ℕ → ℕ} {W : ℕ} {i o g : ℕ → Bool} (h : Inv b q a W i o g)
    (ha : ∀ s, a s < 2 ^ 32) (hs : ∑ s ∈ range 256, a s < 4294967295)
    (hb : bd (enc a 256) (enc (fun _ => 1) 256) W (fl g) = true) : Ine b q a W := by
  rw [bd, Nat.ble_eq, fl_enc _ ha, fl_enc _ (fun _ => by norm_num), enc_mod, enc_mod] at hb
  have h3 : ∑ s ∈ range 256, (if g s then a s else 0) ≤ ∑ s ∈ range 256, a s :=
    sum_le_sum fun s _ => by split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt h3 hs)] at hb
  have h4 := hb.trans (Nat.mul_le_mul_left W (Nat.mod_le _ _))
  rw [mul_sum] at h4
  have h5 : ∑ s ∈ range 256, ((if b s && q s then a s else 0) + W * (if g s then 1 else 0)) ≤
      ∑ s ∈ range 256, ((if b s && q s then W else 0) + (if g s then a s else 0)) := by
    refine sum_le_sum fun s hs => ?_
    have hs := mem_range.mp hs
    have e1 := h.h1 s hs
    have e2 := h.h2 s hs
    cases hbs : b s <;> cases hq : q s <;> cases hg : g s <;> simp_all <;> omega
  rw [sum_add_distrib, sum_add_distrib] at h5
  unfold Ine
  omega

private theorem bb_sound {b q : ℕ → Bool} {a : ℕ → ℕ} {W : ℕ}
    (hcl : ∀ s < 256, ∀ t < 256, b s = true → b t = true → b (s &&& t) = true)
    (hq : ∀ s < 256, ∀ t < 256, q s = true → q (s &&& t) = true)
    (ha : ∀ s, a s < 2 ^ 32) (hs : ∑ s ∈ range 256, a s < 4294967295) (l : List ℕ)
    (hl : ∀ T ∈ l, T < 256 ∧ q T = true) (i o g : ℕ → Bool) (h : Inv b q a W i o g)
    (hb : bb (enc a 256) (enc (fun _ => 1) 256) W (l.map mk) (fl i) (fl o) (fl g) = true) : Ine b q a W := by
  induction l generalizing i o g with
  | nil => exact bd_sound h ha hs hb
  | cons T l ih =>
    have ih := ih fun T hT => hl T (List.mem_cons_of_mem _ hT)
    obtain ⟨hT, hqT⟩ := hl T List.mem_cons_self
    rw [List.map_cons, bb, Bool.or_eq_true] at hb
    obtain hb | hb := hb
    · exact bd_sound h ha hs hb
    rw [cond_eq_ite] at hb
    split_ifs at hb
    · simp only [fo_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨hin, hout⟩ := hb
      rw [show (mk T).1 = T from rfl, F_eq hT] at hin hout
      cases hbT : b T
      · rw [fl_or, fl_or, fl_xor] at hout
        refine ih _ _ _ ⟨h.hi, fun s hs hh => ?_, fun s hs h1 h2 h3 => ?_, fun s hs hh => ?_⟩ hout
        · simp only [Bool.or_eq_true, beq_iff_eq] at hh
          rcases hh with hh | rfl
          exacts [h.ho s hs hh, hbT]
        · have : (s == T) = false := by
            rw [beq_eq_false_iff_ne]; rintro rfl; simp [hbT] at h1
          simp [this, h.h1 s hs h1 h2 h3]
        · refine h.h2 s hs ?_
          cases h1 : g s <;> cases h2 : s == T <;> simp_all
      · obtain ⟨m, hm, hm2⟩ := mk_sound hT i
        rw [hm, fl_or, fl_or, fl_and, fl_or] at hin
        have hi' : ∀ s < 256, (i s || (s == T || m s)) = true → b s = true ∧ q s = true := by
          intro s hs hh
          simp only [Bool.or_eq_true, beq_iff_eq] at hh
          rcases hh with hh | rfl | hh
          · exact h.hi s hs hh
          · exact ⟨hbT, hqT⟩
          · obtain ⟨t, ht, hit, rfl⟩ := hm2 s hs hh
            have := h.hi t ht hit
            exact ⟨hcl t ht T hT this.1 hbT, hq t ht T hT this.2⟩
        rcases hin with hin | hin
        · exfalso
          rw [fl_zero] at hin
          · exact absurd hin (by decide)
          · intro s hs
            cases h1 : (i s || (s == T || m s))
            · simp
            · cases h2 : o s
              · simp
              · have := (hi' s hs h1).1; rw [h.ho s hs h2] at this; cases this
        · refine ih _ _ _ ⟨hi', h.ho, fun s hs h1 h2 h3 => ?_, fun s hs hh => ?_⟩ hin
          · simp [h.h1 s hs h1 h2 h3]
          · rw [Bool.or_eq_true] at hh
            rcases hh with hh | hh
            · exact h.h2 s hs hh
            · exact ⟨(hi' s hs hh).2, Or.inl (hi' s hs hh).1⟩
    · exact ih _ _ _ h hb

/-- The nonempty codes with at most five bits, large sets first. -/
private def order : List ℕ := [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248, 15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240, 7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 1, 2, 4, 8, 16, 32, 64, 128]
private def pop (s : ℕ) : ℕ := ((List.range 8).filter fun k => s.testBit k).length
set_option maxRecDepth 100000 in
private theorem order_mem : ∀ s < 256, pop s ≤ 5 → s = 0 ∨ s ∈ order := by decide +kernel
set_option maxRecDepth 100000 in
private theorem order_lt : ∀ s ∈ order, s < 256 := by decide +kernel

private structure Hy (b : ℕ → Bool) (v : List ℕ) : Prop where
  h0 : b 0 = true
  hcl : ∀ s < 256, ∀ t < 256, b s = true → b t = true → b (s &&& t) = true
  h5 : ∀ s < 256, b s = true → pop s ≤ 5
  hv : ∀ x ∈ v, x < 256 ∧ b x = true
  hm : ∀ s < 256, b s = true → ∀ k x, v[k]? = some x → s.testBit k = true → x &&& s = x

private def isd (s : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, k => (bif s.testBit k then Nat.beq (x &&& s) x else true) && isd s l (k + 1)
private theorem isd_sound (s : ℕ) (l : List ℕ) (k : ℕ)
    (h : ∀ i x, l[i]? = some x → s.testBit (k + i) = true → x &&& s = x) : isd s l k = true := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    rw [isd, Bool.and_eq_true]
    refine ⟨?_, ih (k + 1) fun i y hi hs => h (i + 1) y (by simpa using hi) (by rwa [show k + (i + 1) = k + 1 + i by ring])⟩
    cases hs : s.testBit k
    · rfl
    · simpa using h 0 x (by simp) (by simpa using hs)

private def sel (p : ℕ → Bool) : List ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], acc, k => k acc
  | T :: l, acc, k => bif p T then sel p l (T :: acc) k else sel p l acc k
private theorem sel_eq (p : ℕ → Bool) (l acc : List ℕ) (k : List ℕ → Bool) :
    sel p l acc k = k ((l.filter p).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => simp [sel]
  | cons T l ih => rw [sel, ih, ih]; cases h : p T <;> simp [h]

private def cl : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], I, k => fo I k
  | T :: l, I, k => fo (I ||| (F T ||| mt (mk T).2 I)) fun I' => cl l I' k
private theorem cl_sound {b : ℕ → Bool}
    (hcl : ∀ s < 256, ∀ t < 256, b s = true → b t = true → b (s &&& t) = true)
    (l : List ℕ) (hl : ∀ T ∈ l, T < 256 ∧ b T = true) (i : ℕ → Bool)
    (hi : ∀ s < 256, i s = true → b s = true) (k : ℕ → Bool) (h : cl l (fl i) k = true) :
    ∃ i' : ℕ → Bool, (∀ s < 256, i' s = true → b s = true) ∧ k (fl i') = true := by
  induction l generalizing i with
  | nil => rw [cl, fo_eq] at h; exact ⟨i, hi, h⟩
  | cons T l ih =>
    obtain ⟨hT, hbT⟩ := hl T List.mem_cons_self
    obtain ⟨m, hm, hm2⟩ := mk_sound hT i
    rw [cl, fo_eq, hm, F_eq hT, fl_or, fl_or] at h
    refine ih (fun T hT => hl T (List.mem_cons_of_mem _ hT)) _ (fun s hs hh => ?_) h
    simp only [Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with hh | rfl | hh
    · exact hi s hs hh
    · exact hbT
    · obtain ⟨t, ht, hit, rfl⟩ := hm2 s hs hh
      exact hcl t ht T hT (hi t ht hit) hbT

private def qq (x y s : ℕ) : Bool := !s.testBit x && !s.testBit y
private def adH (H : List ℕ) (I : ℕ) : ℕ := H.foldl (fun h T => h ||| F T) I
private theorem adH_eq (H : List ℕ) (hH : ∀ T ∈ H, T < 256) (i : ℕ → Bool) :
    ∃ g : ℕ → Bool, adH H (fl i) = fl g ∧ ∀ s, g s = true ↔ i s = true ∨ s ∈ H := by
  induction H generalizing i with
  | nil => exact ⟨i, by rw [adH, List.foldl_nil], by simp⟩
  | cons T H ih =>
    obtain ⟨g, h1, h2⟩ := ih (fun T hT => hH T (List.mem_cons_of_mem _ hT)) fun s => i s || s == T
    refine ⟨g, ?_, fun s => ?_⟩
    · rw [adH, List.foldl_cons, F_eq (hH T List.mem_cons_self), fl_or]; exact h1
    · rw [h2]; simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]; tauto

private def okQ (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : Bool :=
  sel (fun T => qq x y T && Nat.blt W ((A >>> (32 * T)) % 4294967296)) Dl [] fun H =>
    fo (I &&& (nf x &&& nf y)) fun J => fo (adH H J) fun G => bb A O1 W (H.map mk) J O G

private theorem fld (f : ℕ → ℕ) (hf : ∀ s, f s < 2 ^ 32) {T : ℕ} (hT : T < 256) :
    (enc f 256 >>> (32 * T)) % 4294967296 = f T := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show 4294967296 = 2 ^ 32 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, enc_testBit hf]
  by_cases h : i < 32
  · have e1 : (32 * T + i) / 32 = T := by omega
    have e2 : (32 * T + i) % 32 = i := by omega
    have e3 : 32 * T + i < 32 * 256 := by omega
    simp [h, e1, e2, e3]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf T) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [h]

private theorem okQ_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) {a : ℕ → ℕ} {W : ℕ} (ha0 : a 0 = 0)
    (ha : ∀ s, a s < 2 ^ 32) (hs : ∑ s ∈ range 256, a s < 4294967295) (i o : ℕ → Bool)
    (hi : ∀ s < 256, i s = true → b s = true) (ho : ∀ s < 256, o s = true → b s = false)
    (Dl : List ℕ) (hD : ∀ s < 256, b s = true → s = 0 ∨ s ∈ Dl) (hD2 : ∀ s ∈ Dl, s < 256) (x y : ℕ) (hx : x < 8) (hy : y < 8)
    (hc : okQ (enc a 256) (enc (fun _ => 1) 256) W (fl i) (fl o) Dl x y = true) :
    Ine b (qq x y) a W := by
  rw [okQ, sel_eq, fo_eq, fo_eq, nf_eq x hx, nf_eq y hy, fl_and, fl_and, List.append_nil] at hc
  generalize hH : (Dl.filter fun T => qq x y T && Nat.blt W ((enc a 256 >>> (32 * T)) % 4294967296)).reverse = H at hc
  have mH (s : ℕ) : s ∈ H ↔ s ∈ Dl ∧ qq x y s = true ∧ W < a s := by
    rw [← hH, List.mem_reverse, List.mem_filter, Bool.and_eq_true]
    refine and_congr_right fun hs => and_congr_right fun _ => ?_
    rw [fld a ha (hD2 s hs), Nat.blt_eq]
  obtain ⟨g, hg, hg2⟩ := adH_eq H (fun T hT => hD2 T ((mH T).mp hT).1)
    fun s => i s && (!s.testBit x && !s.testBit y)
  rw [hg] at hc
  refine bb_sound h.hcl (fun s _ t _ hq => ?_) ha hs H
    (fun T hT => ⟨hD2 T ((mH T).mp hT).1, ((mH T).mp hT).2.1⟩) _ _ _ ⟨?_, ho, ?_, ?_⟩ hc
  · simp only [qq, Nat.testBit_and, Bool.and_eq_true, Bool.not_eq_true'] at hq ⊢
    simp [hq.1, hq.2]
  · intro s hs hh
    rw [Bool.and_eq_true] at hh
    exact ⟨hi s hs hh.1, hh.2⟩
  · intro s hs h1 h2 h3
    refine (hg2 s).mpr (Or.inr ((mH s).mpr ⟨(hD s hs h1).resolve_left ?_, h2, h3⟩))
    rintro rfl; omega
  · intro s hs hh
    rcases (hg2 s).mp hh with hh | hh
    · rw [Bool.and_eq_true] at hh
      exact ⟨hh.2, Or.inl (hi s hs hh.1)⟩
    · exact ⟨((mH s).mp hh).2.1, Or.inr ((mH s).mp hh).2.2⟩

private def tot (w : ℕ → ℕ) : ℕ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7
private def prs : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
  (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
private theorem prs_mem (x : ℕ) (hx : x < 8) (y : ℕ) (hy : y < 8) (h : x < y) : (x, y) ∈ prs := by
  interval_cases y <;> interval_cases x <;> simp_all [prs]
private def Goal (b : ℕ → Bool) (w : ℕ → ℕ) : Prop := (∀ k < 8, 0 < w k) ∧
  ∀ x < 8, ∀ y < 8, x < y → Ine b (qq x y) (aw w 8) (tot w - (w x + w y))
private def lf (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : Bool :=
  ((List.range 8).all fun k => Nat.blt 0 (w k)) && (Nat.blt (512 * tot w) 4294967295 &&
    fo (tb w 8) fun A => fo (on 8) fun O1 => fo (tot w) fun t =>
      prs.all fun p => okQ A O1 (t - (w p.1 + w p.2)) I O Dl p.1 p.2)
private theorem aw_le (w : ℕ → ℕ) (s : ℕ) : aw w 8 s ≤ 2 * tot w := by
  have : aw w 8 s ≤ ∑ i ∈ range 8, 2 * w i := sum_le_sum fun i _ => by split_ifs <;> omega
  refine this.trans (le_of_eq ?_)
  rw [← mul_sum]; simp only [tot, sum_range_succ, sum_range_zero, zero_add]
private theorem lf_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (w : ℕ → ℕ) (i o : ℕ → Bool)
    (hi : ∀ s < 256, i s = true → b s = true) (ho : ∀ s < 256, o s = true → b s = false)
    (Dl : List ℕ) (hD : ∀ s < 256, b s = true → s = 0 ∨ s ∈ Dl) (hD2 : ∀ s ∈ Dl, s < 256)
    (hc : lf w (fl i) (fl o) Dl = true) : Goal b w := by
  rw [lf, Bool.and_eq_true, Bool.and_eq_true, fo_eq, fo_eq, fo_eq, Nat.blt_eq, tb_eq, on_eq,
    List.all_eq_true, List.all_eq_true] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun k hk => by simpa using h1 k (List.mem_range.mpr hk), fun x hx y hy hxy => ?_⟩
  have hb (s : ℕ) := aw_le w s
  refine okQ_sound h (a := aw w 8) ?_ (fun s => ?_) ?_ i o hi ho Dl hD hD2 x y hx hy (h3 (x, y) (prs_mem x hx y hy hxy))
  · simp [aw]
  · have := hb s; have : 2 ^ 32 = 4294967296 := by norm_num
    omega
  · have : ∑ s ∈ range 256, aw w 8 s ≤ ∑ s ∈ range 256, 2 * tot w := sum_le_sum fun s _ => hb s
    rw [sum_const, card_range, smul_eq_mul] at this
    omega

private inductive Cert
  | w (l : List ℕ)
  | s (T : ℕ) (a c : Cert)
private def gd (l : List ℕ) (k : ℕ) : ℕ := l.getD k 0
private def run (v : List ℕ) : Cert → ℕ → ℕ → Bool
  | .w l, I, O => sel (fun T => isd T v 0 && Nat.beq (O &&& F T) 0) order [] fun Dl => lf (gd l) I O Dl
  | .s T a c, I, O => Nat.blt T 256 && (cl [T] I (fun I' => run v a I' O) && fo (O ||| F T) fun O' => run v c I O')
private theorem run_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (c : Cert) (i o : ℕ → Bool)
    (hi : ∀ s < 256, i s = true → b s = true) (ho : ∀ s < 256, o s = true → b s = false)
    (hc : run v c (fl i) (fl o) = true) : ∃ w, Goal b w := by
  induction c generalizing i o with
  | w l =>
    rw [run, sel_eq, List.append_nil] at hc
    refine ⟨_, lf_sound h _ i o hi ho _ (fun s hs hb => ?_) (fun s hs => ?_) hc⟩
    · rcases order_mem s hs (h.h5 s hs hb) with h1 | h1
      · exact Or.inl h1
      · refine Or.inr (List.mem_reverse.mpr (List.mem_filter.mpr ⟨h1, ?_⟩))
        rw [Bool.and_eq_true, isd_sound s v 0 fun k x hk ht => h.hm s hs hb k x hk (by simpa using ht)]
        refine ⟨rfl, ?_⟩
        rw [F_eq hs, fl_and, fl_zero]
        · rfl
        · intro t ht
          by_cases hts : t = s
          · subst hts
            cases h2 : o t
            · rfl
            · rw [ho t ht h2] at hb; cases hb
          · simp [hts]
    · exact order_lt s (List.mem_filter.mp (List.mem_reverse.mp hs)).1
  | s T a c iha ihc =>
    rw [run, Bool.and_eq_true, Bool.and_eq_true, fo_eq, Nat.blt_eq] at hc
    obtain ⟨hT, h1, h2⟩ := hc
    cases hbT : b T
    · rw [F_eq hT, fl_or] at h2
      refine ihc _ _ hi (fun s hs hh => ?_) h2
      rw [Bool.or_eq_true, beq_iff_eq] at hh
      rcases hh with hh | rfl
      exacts [ho s hs hh, hbT]
    · obtain ⟨i', hi', hk⟩ := cl_sound h.hcl [T] (by simp [hT, hbT]) i hi _ h1
      exact iha _ _ hi' ho hk
private def chk (v : List ℕ) (c : Cert) : Bool := cl v (F 0) fun I => run v c I 0
private theorem chk_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (c : Cert) (hc : chk v c = true) :
    ∃ w, Goal b w := by
  rw [chk, F_eq (by norm_num)] at hc
  obtain ⟨i, hi, hk⟩ := cl_sound h.hcl v h.hv _ (fun s hs hh => by
    rw [beq_iff_eq] at hh; rw [hh]; exact h.h0) _ hc
  refine run_sound h c i (fun _ => false) hi (by simp) ?_
  have e : fl (fun _ => false) = 0 := fl_zero fun _ _ => rfl
  rwa [e]

private noncomputable def fog (m : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.shiftRight (Nat.succ k) 64)) m
private theorem fog_eq (m : ℕ) (f : ℕ → Bool) : fog m f = f (m >>> 64) := by
  cases m with
  | zero => rw [Nat.zero_shiftRight]; rfl
  | succ m => rfl
private theorem dig (n p q r : ℕ) (hp : 0 < p) (hr : r < p) (hq : q = p) : (n * q + r) / p = n := by
  subst hq; rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
/-- Force a number, with a digest in the low bits. The kernel hashes a literal by its low 64 bits. -/
private noncomputable def fof (n : ℕ) (f : ℕ → Bool) : Bool :=
  fog (Nat.add (Nat.mul n 18446744073709551616) (Nat.mod n 2305843009213693951)) f
private theorem fof_eq (n : ℕ) (f : ℕ → Bool) : fof n f = fo n f := by
  unfold fof
  rw [fog_eq, fo_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq, Nat.mul_eq, show Nat.mod n 2305843009213693951 = n % 2305843009213693951 from rfl,
    dig n _ _ _ (by norm_num) (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)) (by norm_num)]
private noncomputable def Ff (T : ℕ) : ℕ := Nat.shiftLeft 4294967295 (Nat.mul 32 T)
private noncomputable def selF (p : ℕ → Bool) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun acc k => k acc)
    (fun T _ r acc k => cond (p T) (r (T :: acc) k) (r acc k)) l
private theorem selF_eq (p : ℕ → Bool) (l acc : List ℕ) (k : List ℕ → Bool) : selF p l acc k = sel p l acc k := by
  induction l generalizing acc with
  | nil => rfl
  | cons T l ih => rw [sel, ← ih, ← ih]; rfl
private noncomputable def mtF (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun X => X)
    (fun p _ r X => r (Nat.land (Nat.lor X (Nat.shiftRight X p.1)) p.2)) l
private theorem mtF_eq (l : List (ℕ × ℕ)) (X : ℕ) : mtF l X = mt l X := by
  induction l generalizing X with
  | nil => rfl
  | cons p l ih => rw [mt, List.foldl_cons]; exact ih _
private noncomputable def bdF (A O1 W G : ℕ) : Bool :=
  Nat.ble (Nat.mod (Nat.land G A) 4294967295) (Nat.mul W (Nat.mod (Nat.land G O1) 4294967295))
private noncomputable def bbF (A O1 W : ℕ) (l : List En) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ G => bdF A O1 W G)
    (fun e _ r I O G => cond (bdF A O1 W G) true
      (cond (Nat.beq (Nat.land (Nat.lor I O) (Ff e.1)) 0)
        (cond (fof (Nat.lor I (Nat.lor (Ff e.1) (mtF e.2 I))) fun I' =>
            cond (Nat.beq (Nat.land I' O) 0) (fof (Nat.lor G I') fun G' => r I' O G') true)
          (fof (Nat.lor O (Ff e.1)) fun O' => fof (Nat.xor (Nat.lor G (Ff e.1)) (Ff e.1)) fun G' => r I O' G')
          false)
        (r I O G))) l
private theorem bbF_eq (A O1 W : ℕ) (l : List En) (I O G : ℕ) : bbF A O1 W l I O G = bb A O1 W l I O G := by
  induction l generalizing I O G with
  | nil => rfl
  | cons e l ih =>
    have h : bbF A O1 W (e :: l) I O G = cond (bdF A O1 W G) true
      (cond (Nat.beq (Nat.land (Nat.lor I O) (Ff e.1)) 0)
        (cond (fof (Nat.lor I (Nat.lor (Ff e.1) (mtF e.2 I))) fun I' =>
            cond (Nat.beq (Nat.land I' O) 0) (fof (Nat.lor G I') fun G' => bbF A O1 W l I' O G') true)
          (fof (Nat.lor O (Ff e.1)) fun O' => fof (Nat.xor (Nat.lor G (Ff e.1)) (Ff e.1)) fun G' => bbF A O1 W l I O' G')
          false)
        (bbF A O1 W l I O G)) := rfl
    rw [h, bb]
    simp only [fof_eq, fo_eq, mtF_eq, ih]
    change (cond (bd A O1 W G) true (cond (Nat.beq ((I ||| O) &&& F e.1) 0) (cond (cond (Nat.beq ((I ||| (F e.1 ||| mt e.2 I)) &&& O) 0) (bb A O1 W l (I ||| (F e.1 ||| mt e.2 I)) O (G ||| (I ||| (F e.1 ||| mt e.2 I)))) true) (bb A O1 W l I (O ||| F e.1) ((G ||| F e.1) ^^^ F e.1)) false) (bb A O1 W l I O G))) = _
    cases bd A O1 W G <;> cases Nat.beq ((I ||| O) &&& F e.1) 0 <;>
      cases Nat.beq ((I ||| (F e.1 ||| mt e.2 I)) &&& O) 0 <;> simp
private noncomputable def adHF (H : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun X => X) (fun T _ r X => r (Nat.lor X (Ff T))) H
private theorem adHF_eq (H : List ℕ) (X : ℕ) : adHF H X = adH H X := by
  induction H generalizing X with
  | nil => rfl
  | cons T H ih => rw [adH, List.foldl_cons]; exact ih _
private noncomputable def mapF (H : List ℕ) : List En := List.rec (motive := fun _ => List En) [] (fun T _ r => mk T :: r) H
private theorem mapF_eq (H : List ℕ) : mapF H = H.map mk := by
  induction H with
  | nil => rfl
  | cons T H ih => rw [List.map_cons, ← ih]; rfl
private noncomputable def tbt (T k : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight T k)) 0
private theorem tbt_eq (T k : ℕ) : tbt T k = !T.testBit k := by
  rw [Nat.testBit]; change Nat.beq (1 &&& (T >>> k)) 0 = !(1 &&& (T >>> k) != 0)
  cases h : 1 &&& (T >>> k) <;> rfl
private noncomputable def okF (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : Bool :=
  selF (fun T => cond (cond (tbt T x) (tbt T y) false)
      (Nat.ble (Nat.succ W) (Nat.mod (Nat.shiftRight A (Nat.mul 32 T)) 4294967296)) false) Dl [] fun H =>
    fof (Nat.land I (Nat.land (nf x) (nf y))) fun J => fof (adHF H J) fun G => bbF A O1 W (mapF H) J O G
private theorem okF_eq (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : okF A O1 W I O Dl x y = okQ A O1 W I O Dl x y := by
  rw [okF, okQ, selF_eq]
  simp only [fof_eq, adHF_eq, bbF_eq, mapF_eq, tbt_eq]
  congr 1
  funext T
  rw [qq]
  cases T.testBit x <;> cases T.testBit y <;> rfl

private noncomputable def isF (s : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ r k => cond (tbt s k) (r (Nat.succ k)) (cond (Nat.beq (Nat.land x s) x) (r (Nat.succ k)) false)) l
private theorem isF_eq (s : ℕ) (l : List ℕ) (k : ℕ) : isF s l k = isd s l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    have h : isF s (x :: l) k = cond (tbt s k) (isF s l (Nat.succ k))
      (cond (Nat.beq (Nat.land x s) x) (isF s l (Nat.succ k)) false) := rfl
    rw [h, isd, ih, tbt_eq]
    change cond _ _ (cond (Nat.beq (x &&& s) x) _ _) = _
    cases s.testBit k <;> cases Nat.beq (x &&& s) x <;> simp
private noncomputable def lfF (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : Bool :=
  ((List.range 8).all fun k => Nat.blt 0 (w k)) && (Nat.blt (512 * tot w) 4294967295 &&
    fof (tb w 8) fun A => fof (on 8) fun O1 => fof (tot w) fun t =>
      prs.all fun p => okF A O1 (t - (w p.1 + w p.2)) I O Dl p.1 p.2)
private theorem lfF_eq (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : lfF w I O Dl = lf w I O Dl := by
  simp only [lfF, lf, fof_eq, okF_eq]
private noncomputable def clF : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], I, k => fof I k
  | T :: l, I, k => fof (I ||| (F T ||| mtF (mk T).2 I)) fun I' => clF l I' k
private theorem clF_eq (l : List ℕ) (I : ℕ) (k : ℕ → Bool) : clF l I k = cl l I k := by
  induction l generalizing I with
  | nil => rw [clF, cl, fof_eq]
  | cons T l ih => rw [clF, cl, fof_eq, fo_eq, fo_eq, ih, mtF_eq]
private noncomputable def runF (v : List ℕ) : Cert → ℕ → ℕ → Bool
  | .w l, I, O => selF (fun T => isF T v 0 && Nat.beq (O &&& F T) 0) order [] fun Dl => lfF (gd l) I O Dl
  | .s T a c, I, O => Nat.blt T 256 && (clF [T] I (fun I' => runF v a I' O) && fof (O ||| F T) fun O' => runF v c I O')
private theorem runF_eq (v : List ℕ) (c : Cert) (I O : ℕ) : runF v c I O = run v c I O := by
  induction c generalizing I O with
  | w l => rw [runF, run]; simp only [lfF_eq, selF_eq, isF_eq]
  | s T a c iha ihc => rw [runF, run]; simp only [clF_eq, fof_eq, iha, ihc]
/-- One leaf, with sets known to be in the family and sets known to be out of it. -/
private noncomputable def chkL (v ins outs : List ℕ) (c : Cert) : Bool :=
  clF (v ++ ins) (F 0) fun I => fof (adH outs 0) fun O => runF v c I O
private theorem fl_false : fl (fun _ => false) = 0 := fl_zero fun _ _ => rfl
private theorem chkL_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (ins outs : List ℕ)
    (hin : ∀ T ∈ ins, T < 256 ∧ b T = true) (hout : ∀ T ∈ outs, T < 256 ∧ b T = false) (c : Cert)
    (hc : chkL v ins outs c = true) : ∃ w, Goal b w := by
  rw [chkL, clF_eq, F_eq (by norm_num)] at hc
  obtain ⟨i, hi, hk⟩ := cl_sound h.hcl (v ++ ins) (fun T hT => (List.mem_append.mp hT).elim (h.hv T) (hin T)) _
    (fun s hs hh => by rw [beq_iff_eq] at hh; rw [hh]; exact h.h0) _ hc
  rw [fof_eq, fo_eq, runF_eq, ← fl_false] at hk
  obtain ⟨o, ho, ho2⟩ := adH_eq outs (fun T hT => (hout T hT).1) fun _ => false
  rw [ho] at hk
  refine run_sound h c i o hi (fun s _ hh => ?_) hk
  rcases (ho2 s).mp hh with h1 | h1
  · cases h1
  · exact (hout s h1).2
private abbrev Ent := ℕ × ℕ × Cert
private noncomputable def okT (p : List ℕ) (l : List Ent) : Bool := l.all fun e => chkL (p ++ [e.1, e.2.1]) [] [] e.2.2

private def ky (v : List ℕ) (k : ℕ) : ℕ := pop (gd v k) * 100 + 10 * ((List.range 6).filter fun j => (gd v j).testBit k).length +
  ((bif (gd v 6).testBit k then 1 else 0) + (bif (gd v 7).testBit k then 2 else 0))
private def pre (p : List ℕ) (a : ℕ) : Bool := a.testBit 6 && (Nat.ble (pop a) 5 && isd a p 0)
private def vl (p : List ℕ) (a c : ℕ) : Bool := c.testBit 7 && (Nat.ble (pop c) 5 && (isd c (p ++ [a, c]) 0 &&
  (isd a (p ++ [a, c]) 0 && (Nat.ble (pop a) (pop c) &&
    (List.range 5).all fun k => Nat.ble (ky (p ++ [a, c]) k) (ky (p ++ [a, c]) (k + 1))))))
private def ord6 : List ℕ := [31, 47, 55, 59, 61, 62, 15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 1, 2, 4, 8, 16, 32]
set_option maxRecDepth 100000 in
private theorem ord6_mem : ∀ s < 256, qq 6 7 s = true → pop s ≤ 5 → s = 0 ∨ s ∈ ord6 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem ord6_lt : ∀ s ∈ ord6, s < 256 := by decide +kernel
/-! The local rule. The number 255 marks a point whose least set is not inside the six points. -/
private def tab (n : ℕ) : ℕ := gd [1, 2, 4, 4, 3] n
private def wA (u : List ℕ) : List ℕ := u.map fun x => bif Nat.beq x 255 then 1 else
  tab (pop x - u.count x) * (bif Nat.beq (u.count x) 1 then 2 else 1)
private noncomputable def locChk (u w : List ℕ) : Bool := Nat.blt (512 * tot (gd w)) 4294967295 &&
  clF (u.filter fun x => !(Nat.beq x 255)) (F 0) fun I => selF (fun T => isF T u 0) ord6 [] fun Dl =>
    fof (tb (gd w) 8) fun A => fof (on 8) fun O1 => okF A O1 (tot (gd w)) I 0 Dl 6 7
private theorem locChk_sound {b : ℕ → Bool} (h0 : b 0 = true)
    (hcl : ∀ s < 256, ∀ t < 256, b s = true → b t = true → b (s &&& t) = true)
    (h5 : ∀ s < 256, b s = true → pop s ≤ 5) (u w : List ℕ)
    (hu : ∀ x ∈ u, x ≠ 255 → x < 256 ∧ b x = true)
    (hq : ∀ s < 256, b s = true → qq 6 7 s = true)
    (hm : ∀ s < 256, b s = true → ∀ k x, u[k]? = some x → s.testBit k = true → x &&& s = x)
    (hc : locChk u w = true) : Ine b (qq 6 7) (aw (gd w) 8) (tot (gd w)) := by
  rw [locChk, Bool.and_eq_true, Nat.blt_eq, clF_eq, F_eq (by norm_num)] at hc
  obtain ⟨ht, hc⟩ := hc
  obtain ⟨i, hi, hk⟩ := cl_sound hcl _ (fun T hT => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hT
    refine hu T h1 ?_
    rintro rfl; simp at h2) _ (fun s hs hh => by rw [beq_iff_eq] at hh; rw [hh]; exact h0) _ hc
  simp only [selF_eq, isF_eq] at hk
  rw [sel_eq, List.append_nil, fof_eq, fo_eq, fof_eq, fo_eq, okF_eq, tb_eq, on_eq] at hk
  have hb (s : ℕ) := aw_le (gd w) s
  have h : Hy b [] := ⟨h0, hcl, h5, by simp, by simp⟩
  refine okQ_sound h (a := aw (gd w) 8) ?_ (fun s => ?_) ?_ i (fun _ => false) hi (by simp) _
    (fun s hs hbs => ?_) (fun s hs => ?_) 6 7 (by norm_num) (by norm_num) (by rw [fl_false]; exact hk)
  · simp [aw]
  · have := hb s; have : 2 ^ 32 = 4294967296 := by norm_num
    omega
  · have : ∑ s ∈ range 256, aw (gd w) 8 s ≤ ∑ s ∈ range 256, 2 * tot (gd w) := sum_le_sum fun s _ => hb s
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  · rcases ord6_mem s hs (hq s hs hbs) (h5 s hs hbs) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_reverse.mpr (List.mem_filter.mpr ⟨h1,
        isd_sound s u 0 fun k x hk ht => hm s hs hbs k x hk (by simpa using ht)⟩))
  · exact ord6_lt s (List.mem_filter.mp (List.mem_reverse.mp hs)).1

private def pats : List (List ℕ) := [[1,2,4,12,20,36],[1,2,4,8,16,48],[1,2,4,8,24,40],[1,2,6,10,18,34],[1,3,5,9,17,33]]
private def k6 (u : List ℕ) (k : ℕ) : ℕ := (bif Nat.beq (gd u k) 255 then 9 else pop (gd u k)) * 10 +
  ((List.range 6).filter fun j => !(Nat.beq (gd u j) 255) && (gd u j).testBit k).length
private noncomputable def fin (u : List ℕ) : Bool := !((List.range 5).all fun k => Nat.ble (k6 u k) (k6 u (k + 1))) ||
  (pats.contains u || locChk u (wA u))
private def lv (x : ℕ) : Bool := !(Nat.beq x 255)
private def cmp (i k x m : ℕ) : Bool :=
  (!(lv x && x.testBit k) || (lv m && Nat.beq (m &&& x) m)) &&
  ((!(lv m && m.testBit i) || (lv x && Nat.beq (x &&& m) x)) &&
  ((lv x || !(lv m)) && (!(lv m) || Nat.ble (pop x) (pop m))))
private def exl (k m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, i => cmp i k x m && exl k m l (i + 1)
private theorem exl_true (k m : ℕ) (l : List ℕ) (i : ℕ) (h : ∀ j x, l[j]? = some x → cmp (i + j) k x m = true) :
    exl k m l i = true := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [exl, Bool.and_eq_true]
    exact ⟨h 0 x (by simp), ih (i + 1) fun j y hy => by
      have := h (j + 1) y (by simpa using hy); rwa [show i + (j + 1) = i + 1 + j by ring] at this⟩
private def cnd (k : ℕ) : List ℕ := 255 :: (List.range 64).filter fun m => m.testBit k && Nat.ble (pop m) 5
private noncomputable def dfs : ℕ → ℕ → List ℕ → Bool
  | 0, _, p => fin p
  | n + 1, k, p => (cnd k).all fun m => !(exl k m p 0) || dfs n (k + 1) (p ++ [m])
private theorem dfs_sound (u : ℕ → ℕ) (h1 : ∀ k < 6, u k ∈ cnd k)
    (h2 : ∀ k < 6, ∀ i < k, cmp i k (u i) (u k) = true) (n k : ℕ) (hk : k + n = 6)
    (h : dfs n k ((List.range k).map u) = true) : fin ((List.range 6).map u) = true := by
  induction n generalizing k with
  | zero => obtain rfl : k = 6 := by omega
            exact h
  | succ n ih =>
    have h3 := List.all_eq_true.mp h (u k) (h1 k (by omega))
    rw [exl_true, Bool.not_true, Bool.false_or] at h3
    · refine ih (k + 1) (by omega) ?_
      rwa [List.range_succ, List.map_append, List.map_singleton]
    · intro j x hx
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
      rw [List.length_range] at hj
      simpa using h2 k (by omega) j hj

private theorem dfs_split (n k m0 : ℕ) (p : List ℕ)
    (h1 : ((cnd k).filter fun m => !(Nat.beq m m0)).all (fun m => !(exl k m p 0) || dfs n (k + 1) (p ++ [m])) = true)
    (h2 : dfs n (k + 1) (p ++ [m0]) = true) : dfs (n + 1) k p = true := by
  rw [dfs, List.all_eq_true]
  intro m hm
  by_cases h : m = m0
  · rw [h, h2, Bool.or_true]
  · exact List.all_eq_true.mp h1 m (List.mem_filter.mpr ⟨hm, by
      cases h4 : Nat.beq m m0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h4) h⟩)

/-! Faster forms of the search over the least sets. -/
private noncomputable def allF (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => cond (f x) r false) l
private theorem allF_eq (f : ℕ → Bool) (l : List ℕ) : allF f l = l.all f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : allF f (x :: l) = cond (f x) (allF f l) false := rfl
    rw [h, ih, List.all_cons]; cases f x <;> rfl
private noncomputable def snoc (m : ℕ) (p : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun c => c [m]) (fun x _ r c => r fun t => c (x :: t)) p
private theorem snoc_eq (m : ℕ) (p : List ℕ) (c : List ℕ → Bool) : snoc m p c = c (p ++ [m]) := by
  induction p generalizing c with
  | nil => rfl
  | cons x p ih => exact ih _
private noncomputable def cmpF (i k x m : ℕ) : Bool :=
  cond (Nat.beq x 255) (Nat.beq m 255) (cond (Nat.beq m 255) (tbt x k)
    (cond (Nat.ble (pop x) (pop m)) (cond (cond (tbt x k) true (Nat.beq (Nat.land m x) m))
      (cond (tbt m i) true (Nat.beq (Nat.land x m) x)) false) false))
private theorem cmpF_eq (i k x m : ℕ) : cmpF i k x m = cmp i k x m := by
  have e1 : Nat.land m x = m &&& x := rfl
  have e2 : Nat.land x m = x &&& m := rfl
  rw [cmpF, cmp, lv, lv, tbt_eq, tbt_eq, e1, e2]
  cases Nat.beq x 255 <;> cases Nat.beq m 255 <;> cases x.testBit k <;> cases m.testBit i <;>
    cases Nat.beq (m &&& x) m <;> cases Nat.beq (x &&& m) x <;> cases Nat.ble (pop x) (pop m) <;> rfl
private noncomputable def exlF (k m : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun x _ r i => cond (cmpF i k x m) (r (Nat.succ i)) false) l
private theorem exlF_eq (k m : ℕ) (l : List ℕ) (i : ℕ) : exlF k m l i = exl k m l i := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    have h : exlF k m (x :: l) i = cond (cmpF i k x m) (exlF k m l (Nat.succ i)) false := rfl
    rw [h, ih, exl, cmpF_eq]; cases cmp i k x m <;> rfl
/-- The number of live sets in `u` which contain the point `k`. -/
private noncomputable def cntF (k : ℕ) (u : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ r => cond (cond (Nat.beq x 255) true (tbt x k)) r (Nat.succ r)) u
private noncomputable def k6F (x k : ℕ) (u : List ℕ) : ℕ :=
  Nat.add (Nat.mul (cond (Nat.beq x 255) 9 (pop x)) 10) (cntF k u)
private noncomputable def ordF (a b c d e f : ℕ) (u : List ℕ) : Bool :=
  cond (Nat.ble (k6F a 0 u) (k6F b 1 u)) (cond (Nat.ble (k6F b 1 u) (k6F c 2 u)) (cond (Nat.ble (k6F c 2 u) (k6F d 3 u))
    (cond (Nat.ble (k6F d 3 u) (k6F e 4 u)) (Nat.ble (k6F e 4 u) (k6F f 5 u)) false) false) false) false
private theorem cntF_eq (a b c d e f k : ℕ) : cntF k [a, b, c, d, e, f] =
    ((List.range 6).filter fun j => !(Nat.beq (gd [a, b, c, d, e, f] j) 255) && (gd [a, b, c, d, e, f] j).testBit k).length := by
  have h (x : ℕ) (l : List ℕ) : cntF k (x :: l) = cond (!(Nat.beq x 255) && x.testBit k) (Nat.succ (cntF k l)) (cntF k l) := by
    have h1 : cntF k (x :: l) = cond (cond (Nat.beq x 255) true (tbt x k)) (cntF k l) (Nat.succ (cntF k l)) := rfl
    rw [h1, tbt_eq]; cases Nat.beq x 255 <;> cases x.testBit k <;> rfl
  have g (P : ℕ → Bool) (x : ℕ) (l : List ℕ) : ((x :: l).filter P).length =
      cond (P x) (Nat.succ (l.filter P).length) (l.filter P).length := by
    rw [List.filter_cons]; cases P x <;> rfl
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  rw [h, h, h, h, h, h, g, g, g, g, g, g]
  rfl
private theorem ordF_eq (a b c d e f : ℕ) : ordF a b c d e f [a, b, c, d, e, f] =
    (List.range 5).all fun k => Nat.ble (k6 [a, b, c, d, e, f] k) (k6 [a, b, c, d, e, f] (k + 1)) := by
  have h (x k : ℕ) (hx : gd [a, b, c, d, e, f] k = x) : k6F x k [a, b, c, d, e, f] = k6 [a, b, c, d, e, f] k := by
    rw [k6F, cntF_eq, k6, hx]; rfl
  rw [ordF, h a 0 rfl, h b 1 rfl, h c 2 rfl, h d 3 rfl, h e 4 rfl, h f 5 rfl,
    show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  generalize Nat.ble (k6 [a, b, c, d, e, f] 0) _ = x0
  generalize Nat.ble (k6 [a, b, c, d, e, f] 1) _ = x1
  generalize Nat.ble (k6 [a, b, c, d, e, f] 2) _ = x2
  generalize Nat.ble (k6 [a, b, c, d, e, f] 3) _ = x3
  generalize Nat.ble (k6 [a, b, c, d, e, f] 4) _ = x4
  revert x0 x1 x2 x3 x4; decide
private noncomputable def finF (u : List ℕ) : Bool :=
  match u with
  | [a, b, c, d, e, f] => cond (ordF a b c d e f [a, b, c, d, e, f])
      (cond (pats.contains [a, b, c, d, e, f]) true (locChk [a, b, c, d, e, f] (wA [a, b, c, d, e, f]))) true
  | _ => false
private theorem finF_imp (u : List ℕ) (h : finF u = true) : fin u = true := by
  unfold finF at h
  split at h
  · rename_i a b c d e f
    rw [ordF_eq] at h; rw [fin]; revert h
    generalize (List.range 5).all _ = x
    generalize pats.contains _ = y
    generalize locChk _ _ = z
    revert x y z; decide
  · cases h
private noncomputable def dfsF (ls : List (List ℕ)) : ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ p => finF p)
    (fun L _ r k p => allF (fun m => cond (exlF k m p 0) (snoc m p fun q => r (Nat.succ k) q) true) L) ls
private def cds : List (List ℕ) := [[255, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61], [255, 2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31, 34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62], [255, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47, 52, 53, 54, 55, 60, 61, 62], [255, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 56, 57, 58, 59, 60, 61, 62], [255, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62], [255, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]]
set_option maxRecDepth 100000 in
private theorem cds_eq : cds = (List.range 6).map cnd := by decide +kernel
private theorem dfsF_imp (n k : ℕ) (p : List ℕ) (h : dfsF ((List.range n).map fun i => cnd (k + i)) k p = true) :
    dfs n k p = true := by
  induction n generalizing k p with
  | zero => exact finF_imp p h
  | succ n ih =>
    have e : (List.range (n + 1)).map (fun i => cnd (k + i)) = cnd k :: (List.range n).map fun i => cnd (k + 1 + i) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]; congr 1; omega
    rw [e] at h
    have h1 : allF (fun m => cond (exlF k m p 0) (snoc m p fun q =>
      dfsF ((List.range n).map fun i => cnd (k + 1 + i)) (Nat.succ k) q) true) (cnd k) = true := h
    rw [allF_eq, List.all_eq_true] at h1
    rw [dfs, List.all_eq_true]
    intro m hm
    have h2 := h1 m hm
    rw [exlF_eq, snoc_eq] at h2
    cases h3 : exl k m p 0
    · rfl
    · rw [h3] at h2
      exact ih (k + 1) (p ++ [m]) h2
/-! Decoding along a permutation of the points. -/
private def d0 (s : ℕ) : Finset (Fin 8) := univ.filter fun i => s.testBit i = true
private def code (S : Finset (Fin 8)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)
set_option maxRecDepth 100000 in
private theorem d0_code : ∀ S : Finset (Fin 8), d0 (code S) = S := by decide +kernel
set_option maxRecDepth 100000 in
private theorem code_lt : ∀ S : Finset (Fin 8), code S < 256 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem code_d0 : ∀ s < 256, code (d0 s) = s := by decide +kernel
set_option maxRecDepth 100000 in
private theorem pop_d0 : ∀ s < 256, pop s = (d0 s).card := by decide +kernel
private def ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ℕ := code (S.map e.symm.toEmbedding)
private def ed (e : Equiv.Perm (Fin 8)) (s : ℕ) : Finset (Fin 8) := (d0 s).map e.toEmbedding
private theorem ed_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ed e (ec e S) = S := by
  ext x; simp [ed, ec, d0_code]
private theorem ec_ed (e : Equiv.Perm (Fin 8)) {s : ℕ} (hs : s < 256) : ec e (ed e s) = s := by
  have : (ed e s).map e.symm.toEmbedding = d0 s := by ext x; simp [ed]
  rw [ec, this, code_d0 s hs]
private theorem ec_lt (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ec e S < 256 := code_lt _
private theorem mem_ed (e : Equiv.Perm (Fin 8)) (s : ℕ) (i : Fin 8) : e i ∈ ed e s ↔ s.testBit i = true := by
  simp [ed, d0]
private theorem bit_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) (i : Fin 8) : (ec e S).testBit i = decide (e i ∈ S) := by
  rw [Bool.eq_iff_iff, ← mem_ed e, ed_ec, decide_eq_true_eq]
private theorem ed_and (e : Equiv.Perm (Fin 8)) (s t : ℕ) : ed e (s &&& t) = ed e s ∩ ed e t := by
  ext x; obtain ⟨i, rfl⟩ := e.surjective x
  simp only [mem_inter, mem_ed, Nat.testBit_and, Bool.and_eq_true]
private theorem and_lt {s t : ℕ} (hs : s < 256) : s &&& t < 256 := lt_of_le_of_lt Nat.and_le_left hs
private theorem ec_and (e : Equiv.Perm (Fin 8)) {S T : Finset (Fin 8)} (h : S ⊆ T) : ec e S &&& ec e T = ec e S := by
  rw [← ec_ed e (and_lt (ec_lt e S)), ed_and, ed_ec, ed_ec, inter_eq_left.mpr h]
private theorem pop_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : pop (ec e S) = S.card := by
  rw [pop_d0 _ (ec_lt e S), ec, d0_code, card_map]
private theorem ec_inj (e : Equiv.Perm (Fin 8)) {S T : Finset (Fin 8)} (h : ec e S = ec e T) : S = T := by
  rw [← ed_ec e S, h, ed_ec]

private def bf (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (s : ℕ) : Bool := decide (ed e s ∈ D)
private def Loc (D : Finset (Finset (Fin 8))) (ω : Fin 8 → ℕ) (Q : Finset (Fin 8)) : Prop :=
  ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

private theorem sum_code (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (x y : Fin 8) (f : ℕ → ℕ) :
    ∑ s ∈ range 256, (if bf D e s && qq x y s then f s else 0) =
      ∑ T ∈ D.filter (· ⊆ {e x, e y}ᶜ), f (ec e T) := by
  rw [← sum_filter]
  refine sum_nbij' (ed e) (ec e) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_range, Bool.and_eq_true, bf, qq, decide_eq_true_eq, Bool.not_eq_true'] at hs
    refine mem_filter.mpr ⟨hs.2.1, fun z hz => ?_⟩
    rw [mem_compl, mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · rw [mem_ed, hs.2.2.1] at hz; cases hz
    · rw [mem_ed, hs.2.2.2] at hz; cases hz
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    simp only [mem_filter, mem_range, Bool.and_eq_true, bf, qq, decide_eq_true_eq, Bool.not_eq_true', ed_ec, bit_ec,
      decide_eq_false_iff_not]
    refine ⟨ec_lt e T, h1, fun h => ?_, fun h => ?_⟩
    · simpa using h2 h
    · simpa using h2 h
  · intro s hs; exact ec_ed e (mem_range.mp (mem_filter.mp hs).1)
  · intro T _; exact ed_ec e T
  · intro s hs; rw [ec_ed e (mem_range.mp (mem_filter.mp hs).1)]

private theorem aw_ec (w : ℕ → ℕ) (e : Equiv.Perm (Fin 8)) (T : Finset (Fin 8)) :
    aw w 8 (ec e T) = 2 * ∑ k ∈ T, w (e.symm k) := by
  rw [aw, sum_range]
  simp only [bit_ec, decide_eq_true_eq]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [← sum_filter, mul_sum]
  congr 1
  ext; simp

private theorem back (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (w : ℕ → ℕ) (W : ℕ) (x y : Fin 8)
    (hI : Ine (bf D e) (qq x y) (aw w 8) W) (ω : Fin 8 → ℕ)
    (hω : ∀ T ∈ D, T ⊆ {e x, e y}ᶜ → ∀ k ∈ T, ω k = w (e.symm k))
    (hW : W ≤ ∑ k ∈ ({e x, e y}ᶜ : Finset (Fin 8)), ω k) : Loc D ω {e x, e y}ᶜ := by
  rw [Ine, sum_code, sum_code] at hI
  generalize hQ : ({e x, e y}ᶜ : Finset (Fin 8)) = Q at *
  have s1 : ∑ T ∈ D.filter (· ⊆ Q), aw w 8 (ec e T) = 2 * ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k := by
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    rw [aw_ec, sum_congr rfl (hω T h1 h2)]
  have s2 : ∑ T ∈ D.filter (· ⊆ Q), W ≤ ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ Q, ω k := sum_le_sum fun _ _ => hW
  have a1 : ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card = ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k := by
    have : ∀ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k = ∑ k ∈ Q, if k ∈ T then ω k else 0 := fun T hT => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp hT).2]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_comm]
  have a2 : ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card + ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card =
      ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ Q, ω k := by
    rw [sum_const, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not, mul_comm]
  unfold Loc
  rw [s1] at hI
  omega

private theorem of_goal (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (w : ℕ → ℕ) (h : Goal (bf D e) w) :
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 → Loc D ω Q := by
  refine ⟨fun k => w (e.symm k), fun k => h.1 _ (e.symm k).2, fun Q hQ => ?_⟩
  have hc : Qᶜ.card = 2 := by rw [card_compl, hQ, Fintype.card_fin]
  have main (x y : Fin 8) (hxy : x < y) : Loc D (fun k => w (e.symm k)) {e x, e y}ᶜ := by
    refine back D e w _ x y (h.2 x x.2 y y.2 hxy) _ (fun _ _ _ _ _ => rfl) ?_
    have t1 : ∑ k, w (e.symm k) = tot w := by
      rw [Equiv.sum_comp e.symm fun i : Fin 8 => w i, Fin.sum_univ_eight]; rfl
    have t2 := sum_compl_add_sum ({e x, e y} : Finset (Fin 8)) fun k => w (e.symm k)
    rw [sum_pair (by simpa using hxy.ne), t1] at t2
    simp only [Equiv.symm_apply_apply] at t2
    omega
  obtain ⟨p, q, hpq, h2⟩ := card_eq_two.mp hc
  have e1 : Q = {e (e.symm p), e (e.symm q)}ᶜ := by rw [e.apply_symm_apply, e.apply_symm_apply, ← h2, compl_compl]
  rcases lt_or_gt_of_ne (fun h => hpq (e.symm.injective h) : e.symm p ≠ e.symm q) with h3 | h3
  · rw [e1]; exact main _ _ h3
  · rw [e1, pair_comm]; exact main _ _ h3
private theorem flen' (P : ℕ → Bool) : ((List.range 6).filter P).length = ∑ i : Fin 8, if (i : ℕ) < 6 ∧ P i = true then 1 else 0 := by
  rw [Fin.sum_univ_eight, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.filter_cons, List.filter_nil]
  cases h0 : P 0 <;> cases h1 : P 1 <;> cases h2 : P 2 <;> cases h3 : P 3 <;> cases h4 : P 4 <;>
    cases h5 : P 5 <;> simp [h0, h1, h2, h3, h4, h5]
/-- The rank of the point `i`, by its least set and by the least sets which contain it. -/
private def rk (V : Fin 8 → Finset (Fin 8)) (i : Fin 8) : ℕ := 100 * (V i).card +
  10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card + ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0)
private theorem ky_eq (V : Fin 8 → Finset (Fin 8)) (v : List ℕ) (hv : ∀ i : Fin 8, gd v i = ec (Equiv.refl _) (V i)) (i : Fin 8) :
    ky v i = rk V i := by
  have h6 := hv 6
  have h7 := hv 7
  rw [show ((6 : Fin 8) : ℕ) = 6 from rfl] at h6
  rw [show ((7 : Fin 8) : ℕ) = 7 from rfl] at h7
  rw [ky, flen', rk, h6, h7, hv i, pop_ec, bit_ec, bit_ec, card_filter]
  have : (∑ j : Fin 8, if (j : ℕ) < 6 ∧ (gd v j).testBit i = true then 1 else 0) =
      ∑ j : Fin 8, if j < 6 ∧ i ∈ V j then 1 else 0 := by
    refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [hv j, bit_ec, decide_eq_true_eq]; exact Iff.rfl
  rw [this]
  by_cases a : i ∈ V 6 <;> by_cases b : i ∈ V 7 <;> simp [a, b] <;> ring
private def Stm (C : (Fin 8 → Finset (Fin 8)) → Prop) : Prop :=
  ∀ (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 5) →
    (∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) →
    (V 6).card ≤ (V 7).card →
    (∀ i j : Fin 8, i ≤ j → j < 6 →
      100 * (V i).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card +
          ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0) ≤
        100 * (V j).card + 10 * (univ.filter fun l : Fin 8 => l < 6 ∧ j ∈ V l).card +
          ((if j ∈ V 6 then 1 else 0) + if j ∈ V 7 then 2 else 0)) →
    C V →
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 →
      ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card
private theorem forth (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (w : ℕ → ℕ) (W : ℕ) (x y : Fin 8) (ω : Fin 8 → ℕ)
    (hω : ∀ k, ω k = w (e.symm k)) (hW : W = ∑ k ∈ ({e x, e y}ᶜ : Finset (Fin 8)), ω k)
    (hL : Loc D ω {e x, e y}ᶜ) : Ine (bf D e) (qq x y) (aw w 8) W := by
  rw [Ine, sum_code, sum_code]
  generalize hQ : ({e x, e y}ᶜ : Finset (Fin 8)) = Q at *
  have s1 : ∑ T ∈ D.filter (· ⊆ Q), aw w 8 (ec e T) = 2 * ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k := by
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [aw_ec, sum_congr rfl fun k _ => hω k]
  have a1 : ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card = ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k := by
    have : ∀ T ∈ D.filter (· ⊆ Q), ∑ k ∈ T, ω k = ∑ k ∈ Q, if k ∈ T then ω k else 0 := fun T hT => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp hT).2]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_comm]
  have a2 : ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card + ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card =
      ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ Q, ω k := by
    rw [sum_const, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not, mul_comm]
  unfold Loc at hL
  rw [s1, hW]
  omega
private theorem stm_use (C : (Fin 8 → Finset (Fin 8)) → Prop) (H : Stm C) (p0 p1 p2 p3 p4 p5 a c : ℕ)
    (hbit : p0.testBit 0 = true ∧ p1.testBit 1 = true ∧ p2.testBit 2 = true ∧ p3.testBit 3 = true ∧
      p4.testBit 4 = true ∧ p5.testBit 5 = true)
    (h1 : pre [p0, p1, p2, p3, p4, p5] a = true) (h2 : vl [p0, p1, p2, p3, p4, p5] a c = true)
    (hC : ∀ V : Fin 8 → Finset (Fin 8), V 0 = ed (Equiv.refl _) p0 → V 1 = ed (Equiv.refl _) p1 → V 2 = ed (Equiv.refl _) p2 →
      V 3 = ed (Equiv.refl _) p3 → V 4 = ed (Equiv.refl _) p4 → V 5 = ed (Equiv.refl _) p5 → V 6 = ed (Equiv.refl _) a →
      V 7 = ed (Equiv.refl _) c → C V)
    (b : ℕ → Bool) (hb : Hy b ([p0, p1, p2, p3, p4, p5] ++ [a, c])) : ∃ w, Goal b w := by
  classical
  set v : List ℕ := [p0, p1, p2, p3, p4, p5] ++ [a, c] with hv
  set e : Equiv.Perm (Fin 8) := Equiv.refl _ with he
  have get (k : Fin 8) : v[(k : ℕ)]? = some (gd v k) := by fin_cases k <;> rfl
  have mem (k : Fin 8) : gd v k < 256 ∧ b (gd v k) = true := hb.hv _ (List.mem_of_getElem? (get k))
  simp only [pre, vl, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at h1 h2
  obtain ⟨u1, _, _⟩ := h1
  obtain ⟨u2, _, _, _, u3, u4⟩ := h2
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hbit
  have ecv (k : Fin 8) : ec e (ed e (gd v k)) = gd v k := ec_ed e (mem k).1
  obtain ⟨V, hV⟩ : ∃ V : Fin 8 → Finset (Fin 8), ∀ k, V k = ed e (gd v k) := ⟨_, fun _ => rfl⟩
  have key (i : Fin 8) : ky v i = rk V i := ky_eq V v (fun k => by rw [hV]; exact (ecv k).symm) i
  have crd (k : Fin 8) : (V k).card = pop (gd v k) := by rw [hV, ← pop_ec e, ecv]
  obtain ⟨D, hD⟩ : ∃ D : Finset (Finset (Fin 8)), ∀ S, S ∈ D ↔ b (ec e S) = true :=
    ⟨univ.filter fun S => b (ec e S) = true, by simp⟩
  have mono : Monotone fun k => ky v (min k 5) := monotone_nat_of_le_succ fun n => by
    by_cases hn : n < 5
    · have := u4 n hn
      rw [min_eq_left (by omega), min_eq_left (by omega)]; exact this
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
  obtain ⟨ω, w1, w2⟩ := H D V
    (by rw [hD]; have : ec e ∅ = 0 := by simp [ec, code]
        rw [this]; exact hb.h0)
    (by
      intro S hS T hT
      rw [hD] at *
      have : ec e (S ∩ T) = ec e S &&& ec e T := by
        rw [← ec_ed e (and_lt (ec_lt e S)), ed_and, ed_ec, ed_ec]
      rw [this]; exact hb.hcl _ (ec_lt _ _) _ (ec_lt _ _) hS hT)
    (by intro T hT; rw [hD] at hT; rw [← pop_ec e]; exact hb.h5 _ (ec_lt _ _) hT)
    (by
      intro k
      refine ⟨by rw [hD, hV, ecv]; exact (mem k).2, ?_, ?_⟩
      · rw [hV]
        refine (mem_ed e _ k).mpr ?_
        fin_cases k
        exacts [q0, q1, q2, q3, q4, q5, u1, u2]
      · intro T hT hk
        rw [hD] at hT
        have h3 := hb.hm _ (ec_lt e T) hT k _ (get k) (by
          have := bit_ec e T k; rw [this]; simpa [he] using hk)
        rw [hV, ← ed_ec e T, ← h3, ed_and]
        exact inter_subset_right)
    (by rw [crd, crd]; exact u3)
    (by
      intro i j hij hj
      have h3 : (i : ℕ) ≤ j := hij
      have h4 : (j : ℕ) < 6 := hj
      have := mono h3
      dsimp only at this
      rw [min_eq_left (by omega), min_eq_left (by omega), key, key] at this
      exact this)
    (hC V (hV 0) (hV 1) (hV 2) (hV 3) (hV 4) (hV 5) (hV 6) (hV 7))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, ∀ k : Fin 8, w k = ω k :=
    ⟨fun k => if h : k < 8 then ω ⟨k, h⟩ else 0, fun k => by simp⟩
  have bb : ∀ s < 256, bf D e s = b s := fun s hs => by
    rw [Bool.eq_iff_iff, bf, decide_eq_true_eq, hD, ec_ed e hs]
  refine ⟨w, fun k hk => by rw [hw ⟨k, hk⟩]; exact w1 _, fun x hx y hy hxy => ?_⟩
  have hne : (⟨x, hx⟩ : Fin 8) ≠ ⟨y, hy⟩ := by simpa using hxy.ne
  have t := forth D e w (tot w - (w x + w y)) ⟨x, hx⟩ ⟨y, hy⟩ ω (fun k => (hw k).symm) (by
    have t1 : ∑ k, ω k = tot w := by
      simp only [← hw]; rw [Fin.sum_univ_eight]; rfl
    have t2 := sum_compl_add_sum ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Finset (Fin 8)) ω
    rw [sum_pair (by simpa [he] using hxy.ne), t1] at t2
    have t3 := hw ⟨x, hx⟩
    have t4 := hw ⟨y, hy⟩
    simp only [he, Equiv.refl_apply] at t2 ⊢
    dsimp only at t3 t4
    omega) (w2 _ (by
      rw [card_compl, card_pair (by simpa [he] using hxy.ne), Fintype.card_fin]))
  unfold Ine at t ⊢
  have cg (f : ℕ → ℕ) : ∑ s ∈ range 256, (if b s && qq x y s then f s else 0) =
      ∑ s ∈ range 256, if bf D e s && qq x y s then f s else 0 :=
    sum_congr rfl fun s hs => by rw [bb s (mem_range.mp hs)]
  rw [cg, cg fun _ => _]
  exact t
private theorem flen (P : ℕ → Bool) : ((List.range 6).filter P).length = ∑ i : Fin 8, if (i : ℕ) < 6 ∧ P i = true then 1 else 0 := by
  rw [Fin.sum_univ_eight, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.filter_cons, List.filter_nil]
  cases h0 : P 0 <;> cases h1 : P 1 <;> cases h2 : P 2 <;> cases h3 : P 3 <;> cases h4 : P 4 <;>
    cases h5 : P 5 <;> simp [h0, h1, h2, h3, h4, h5]
set_option maxRecDepth 100000 in
private theorem lt64 : ∀ s < 256, s.testBit 6 = false → s.testBit 7 = false → s < 64 := by decide +kernel

section
variable (V : Fin 8 → Finset (Fin 8))
private def cs (k : Fin 8) : ℕ := ∑ j, if V j = V k then 1 else 0
private def wb (k : Fin 8) : ℕ := tab ((V k).card - cs V k) * (if cs V k = 1 then 2 else 1)
private def lvl (Q : Finset (Fin 8)) (k : Fin 8) : ℕ := (if V k ⊆ Q then (V k).card else 9) * 10 +
  ∑ j, if V j ⊆ Q ∧ k ∈ V j then 1 else 0
private def ob (p q k : Fin 8) : ℕ := (if k ∈ V p then 1 else 0) + (if k ∈ V q then 2 else 0)
private def kap (Q : Finset (Fin 8)) (p q k : Fin 8) : ℕ := if k = q then 10001 else if k = p then 10000 else
  10 * lvl V Q k + ob V p q k
end

private theorem tab_pos (n : ℕ) (h : n < 5) : 0 < tab n := by interval_cases n <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem cert_main (tA : dfs 6 0 [] = true)
    (gl : ∀ p ∈ pats, ∀ a c, a < 256 → c < 256 → pre p a = true → vl p a c = true →
      ∀ b, Hy b (p ++ [a, c]) → ∃ w, Goal b w)
    (D : Finset (Finset (Fin 8))) (h0 : ∅ ∈ D) (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D)
    (h5 : ∀ T ∈ D, T.card ≤ 5) (V : Fin 8 → Finset (Fin 8)) (hVD : ∀ k, V k ∈ D) (hkV : ∀ k, k ∈ V k)
    (hmin : ∀ k, ∀ T ∈ D, k ∈ T → V k ⊆ T) :
    ∃ ω : Fin 8 → ℕ, (∀ k, 0 < ω k) ∧ ∀ Q : Finset (Fin 8), Q.card = 6 → Loc D ω Q := by
  classical
  have cs_pos (k : Fin 8) : 1 ≤ cs V k := by
    have := single_le_sum (f := fun j => if V j = V k then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ k)
    simpa [cs] using this
  have wb_pos (k : Fin 8) : 0 < wb V k := by
    refine Nat.mul_pos (tab_pos _ ?_) (by split_ifs <;> norm_num)
    have := h5 _ (hVD k); have := cs_pos k; omega
  by_cases hA : ∀ Q : Finset (Fin 8), Q.card = 6 → Loc D (wb V) Q
  · exact ⟨wb V, wb_pos, hA⟩
  push Not at hA
  obtain ⟨Q, hQ, hbad⟩ := hA
  obtain ⟨p, q, hpq, hQc, hle⟩ : ∃ p q, p ≠ q ∧ Qᶜ = {p, q} ∧ (V p).card ≤ (V q).card := by
    obtain ⟨p, q, h1, h2⟩ := card_eq_two.mp (show Qᶜ.card = 2 by rw [card_compl, hQ, Fintype.card_fin])
    rcases le_total (V p).card (V q).card with h | h
    · exact ⟨p, q, h1, h2, h⟩
    · exact ⟨q, p, h1.symm, by rw [h2, pair_comm], h⟩
  have memQ (k : Fin 8) : k ∈ Q ↔ k ≠ p ∧ k ≠ q := by
    rw [← notMem_compl, hQc]; simp
  have lvl_le (k : Fin 8) : lvl V Q k ≤ 98 := by
    have h1 : (∑ j, if V j ⊆ Q ∧ k ∈ V j then 1 else 0) ≤ ∑ j : Fin 8, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
    have h2 := h5 _ (hVD k)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    unfold lvl; split_ifs <;> omega
  have ob_le (k : Fin 8) : ob V p q k ≤ 3 := by unfold ob; split_ifs <;> omega
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 8), Monotone (kap V Q p q ∘ e) := ⟨_, Tuple.monotone_sort _⟩
  have kq : kap V Q p q q = 10001 := by simp [kap]
  have kp : kap V Q p q p = 10000 := by simp [kap, hpq]
  have ko (k : Fin 8) (h1 : k ≠ p) (h2 : k ≠ q) : kap V Q p q k = 10 * lvl V Q k + ob V p q k := by simp [kap, h1, h2]
  have e7 : e 7 = q := by
    by_contra h
    have h1 : kap V Q p q q ≤ kap V Q p q (e 7) := by
      have := he (show e.symm q ≤ 7 from Fin.le_last _); simpa using this
    rw [kq] at h1
    by_cases h2 : e 7 = p
    · rw [h2, kp] at h1; omega
    · rw [ko _ h2 h] at h1; have := lvl_le (e 7); have := ob_le (e 7); omega
  have e6 : e 6 = p := by
    by_contra h
    have h7 : e 6 ≠ q := by rw [← e7]; exact fun h => by simpa using e.injective h
    have h3 : e.symm p ≠ 7 := by intro h; rw [Equiv.symm_apply_eq, e7] at h; exact hpq h
    have h1 : kap V Q p q p ≤ kap V Q p q (e 6) := by
      have := he (show e.symm p ≤ 6 by omega); simpa using this
    rw [kp, ko _ h h7] at h1; have := lvl_le (e 6); have := ob_le (e 6); omega
  have hQe : Q = {e 6, e 7}ᶜ := by rw [e6, e7, ← hQc, compl_compl]
  have six (i : Fin 8) : e i ∈ Q ↔ (i : ℕ) < 6 := by
    rw [memQ, ← e6, ← e7, e.injective.ne_iff, e.injective.ne_iff]; omega
  have hmon (i j : Fin 8) (hij : i ≤ j) (hj : (j : ℕ) < 6) :
      10 * lvl V Q (e i) + ob V p q (e i) ≤ 10 * lvl V Q (e j) + ob V p q (e j) := by
    have h1 := (memQ _).mp ((six i).mpr (lt_of_le_of_lt hij hj))
    have h2 := (memQ _).mp ((six j).mpr hj)
    have := he hij
    simp only [Function.comp] at this
    rwa [ko _ h1.1 h1.2, ko _ h2.1 h2.2] at this
  -- the coded least sets
  obtain ⟨vn, hvn⟩ : ∃ vn : ℕ → ℕ, ∀ i : Fin 8, vn i = ec e (V (e i)) :=
    ⟨fun k => if h : k < 8 then ec e (V (e ⟨k, h⟩)) else 0, fun i => by simp⟩
  obtain ⟨un, hun⟩ : ∃ un : ℕ → ℕ, ∀ i : Fin 8, un i = if V (e i) ⊆ Q then ec e (V (e i)) else 255 :=
    ⟨fun k => if h : k < 8 then (if V (e ⟨k, h⟩) ⊆ Q then ec e (V (e ⟨k, h⟩)) else 255) else 0, fun i => by simp⟩
  have bD (s : ℕ) : bf D e s = true ↔ ed e s ∈ D := by simp [bf]
  have b0 : bf D e 0 = true := by
    rw [bD]; have : ed e 0 = ∅ := by simp [ed, d0]
    rwa [this]
  have bcl : ∀ s < 256, ∀ t < 256, bf D e s = true → bf D e t = true → bf D e (s &&& t) = true := by
    intro s _ t _ h1 h2; rw [bD] at h1 h2 ⊢; rw [ed_and]; exact hD _ h1 _ h2
  have b5 : ∀ s < 256, bf D e s = true → pop s ≤ 5 := by
    intro s hs h; rw [bD] at h; have := h5 _ h; rwa [← pop_ec e, ec_ed e hs] at this
  have bm (s : ℕ) (hs : s < 256) (h : bf D e s = true) (i : Fin 8) (hb : s.testBit i = true) :
      ec e (V (e i)) &&& s = ec e (V (e i)) := by
    rw [bD] at h
    have := ec_and e (hmin (e i) _ h ((mem_ed e s i).mpr hb)); rwa [ec_ed e hs] at this
  have n255 (S : Finset (Fin 8)) (hS : S ∈ D) : ec e S ≠ 255 := by
    intro h; have h1 := pop_ec e S; rw [h] at h1; have := h5 S hS
    have h2 : pop 255 = 8 := by decide
    omega
  have hy : Hy (bf D e) ((List.range 8).map vn) := by
    refine ⟨b0, bcl, b5, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [hvn ⟨k, List.mem_range.mp hk⟩]
      exact ⟨ec_lt _ _, by rw [bD, ed_ec]; exact hVD _⟩
    · intro s hs hb k x hx hbit
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
      rw [List.length_range] at hj
      rw [List.getElem_range, hvn ⟨k, hj⟩]
      exact bm s hs hb ⟨k, hj⟩ hbit
  have gu (k : ℕ) (hk : k < 6) : gd ((List.range 6).map un) k = un k := by
    interval_cases k <;> rfl
  have gv (k : ℕ) (hk : k < 8) : gd ((List.range 8).map vn) k = vn k := by
    interval_cases k <;> rfl
  have live (i : Fin 8) (h : V (e i) ⊆ Q) : (i : ℕ) < 6 := (six i).mp (h (hkV _))
  have ul (i : Fin 8) (h : V (e i) ⊆ Q) : un i = ec e (V (e i)) := by rw [hun, if_pos h]
  have ud (i : Fin 8) (h : ¬ V (e i) ⊆ Q) : un i = 255 := by rw [hun, if_neg h]
  have ub (i : Fin 8) : Nat.beq (un i) 255 = !decide (V (e i) ⊆ Q) := by
    by_cases h : V (e i) ⊆ Q
    · rw [ul i h, decide_eq_true h]
      cases h1 : Nat.beq (ec e (V (e i))) 255
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h1) (n255 _ (hVD _))
    · rw [ud i h, decide_eq_false h]; rfl
  have key6 (k : Fin 8) (hk : (k : ℕ) < 6) : k6 ((List.range 6).map un) k = lvl V Q (e k) := by
    rw [k6, lvl, flen, gu k hk, ub, ← Equiv.sum_comp e fun j => if V j ⊆ Q ∧ e k ∈ V j then 1 else 0]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : V (e k) ⊆ Q
      · simp [h, ul k h, pop_ec]
      · simp [h]
    · refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        rw [gu i h1, ub, Bool.not_not, Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [ul i h2.1, bit_ec, decide_eq_true_eq] at h2
        exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨live i h1, ?_⟩
        rw [gu i (live i h1), ub, Bool.not_not, Bool.and_eq_true, decide_eq_true_eq, ul i h1, bit_ec, decide_eq_true_eq]
        exact ⟨h1, h2⟩
  have cnt (k : Fin 8) (hk : V (e k) ⊆ Q) : ((List.range 6).map un).count (un k) = cs V (e k) := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter, flen, cs, ← Equiv.sum_comp e fun j => if V j = V (e k) then 1 else 0]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    simp only [Function.comp, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : V (e i) ⊆ Q
      · rw [ul i h, ul k hk] at h2; exact ec_inj e h2
      · rw [ud i h, ul k hk] at h2; exact absurd h2.symm (n255 _ (hVD _))
    · intro h
      have h3 : V (e i) ⊆ Q := h ▸ hk
      exact ⟨live i h3, by rw [ul i h3, ul k hk, h]⟩
  have gw (k : Fin 8) (hk : (k : ℕ) < 6) : gd (wA ((List.range 6).map un)) k =
      if V (e k) ⊆ Q then wb V (e k) else 1 := by
    have h1 : gd (wA ((List.range 6).map un)) k = bif Nat.beq (un k) 255 then 1 else
        tab (pop (un k) - ((List.range 6).map un).count (un k)) *
          (bif Nat.beq (((List.range 6).map un).count (un k)) 1 then 2 else 1) := by
      obtain ⟨k, hk8⟩ := k
      dsimp only at hk ⊢
      interval_cases k <;> rfl
    rw [h1, ub]
    by_cases h : V (e k) ⊆ Q
    · rw [cnt k h, ul k h, pop_ec, if_pos h, wb, decide_eq_true h]
      by_cases h2 : cs V (e k) = 1
      · simp [h2]
      · have : Nat.beq (cs V (e k)) 1 = false := by
          cases h3 : Nat.beq (cs V (e k)) 1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h3) h2
        simp [h2, this]
    · simp [h]
  have hfin : fin ((List.range 6).map un) = true := by
    refine dfs_sound un ?_ ?_ 6 0 (by norm_num) tA
    · intro k hk
      obtain ⟨i, rfl⟩ : ∃ i : Fin 8, (i : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
      by_cases h : V (e i) ⊆ Q
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩)
        · rw [ul i h]
          refine lt64 _ (ec_lt _ _) ?_ ?_
          · have := bit_ec e (V (e i)) 6
            rw [show ((6 : Fin 8) : ℕ) = 6 from rfl] at this
            rw [this, decide_eq_false_iff_not]; intro h1
            have := (six 6).mp (h h1); exact absurd this (by decide)
          · have := bit_ec e (V (e i)) 7
            rw [show ((7 : Fin 8) : ℕ) = 7 from rfl] at this
            rw [this, decide_eq_false_iff_not]; intro h1
            have := (six 7).mp (h h1); exact absurd this (by decide)
        · rw [ul i h, bit_ec, decide_eq_true (hkV _), Bool.true_and, Nat.ble_eq, pop_ec]; exact h5 _ (hVD _)
      · rw [ud i h]; exact List.mem_cons_self
    · intro k hk j hj
      obtain ⟨i, rfl⟩ : ∃ i : Fin 8, (i : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ i : Fin 8, (i : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
      have hl : lvl V Q (e j) ≤ lvl V Q (e i) := by
        have := hmon j i (le_of_lt hj) hk; have := ob_le (e i); have := ob_le (e j); omega
      have hs (x : Fin 8) : (∑ j, if V j ⊆ Q ∧ x ∈ V j then 1 else 0) ≤ 8 := by
        have h1 : (∑ j, if V j ⊆ Q ∧ x ∈ V j then 1 else 0) ≤ ∑ j : Fin 8, 1 :=
          sum_le_sum fun _ _ => by split_ifs <;> omega
        simpa using h1
      have hsi := hs (e i)
      have hsj := hs (e j)
      unfold lvl at hl
      have c1 := h5 _ (hVD (e i))
      have c2 := h5 _ (hVD (e j))
      have bt {x y : ℕ} (h : x = y) : Nat.beq x y = true := by subst h; exact Nat.beq_refl x
      simp only [cmp, lv, ub, Bool.not_not]
      by_cases hi' : V (e i) ⊆ Q <;> by_cases hj' : V (e j) ⊆ Q
      · rw [if_pos hi', if_pos hj'] at hl
        have a1 : e i ∈ V (e j) → Nat.beq (un i &&& un j) (un i) = true := fun h => by
          rw [ul i hi', ul j hj']; exact bt (ec_and e (hmin _ _ (hVD _) h))
        have a2 : e j ∈ V (e i) → Nat.beq (un j &&& un i) (un j) = true := fun h => by
          rw [ul i hi', ul j hj']; exact bt (ec_and e (hmin _ _ (hVD _) h))
        have a3 : Nat.ble (pop (un j)) (pop (un i)) = true := by
          rw [Nat.ble_eq, ul i hi', ul j hj', pop_ec, pop_ec]; omega
        rw [a3]
        have b1 : (un j).testBit i = decide (e i ∈ V (e j)) := by rw [ul j hj', bit_ec]
        have b2 : (un i).testBit j = decide (e j ∈ V (e i)) := by rw [ul i hi', bit_ec]
        rw [b1, b2]
        by_cases d1 : e i ∈ V (e j) <;> by_cases d2 : e j ∈ V (e i)
        · rw [a1 d1, a2 d2]; simp only [hi', hj', d1, d2, decide_true]; rfl
        · rw [a1 d1]; simp only [hi', hj', d1, d2, decide_true, decide_false]; rfl
        · rw [a2 d2]; simp only [hi', hj', d1, d2, decide_true, decide_false]; rfl
        · simp only [hi', hj', d1, d2, decide_true, decide_false]; rfl
      · rw [if_pos hi', if_neg hj'] at hl; omega
      · have b1 : (un j).testBit i = decide (e i ∈ V (e j)) := by rw [ul j hj', bit_ec]
        have d1 : e i ∉ V (e j) := fun h => hi' ((hmin _ _ (hVD _) h).trans hj')
        rw [b1]; simp only [hi', hj', d1, decide_true, decide_false]; rfl
      · simp only [hi', hj', decide_false]; rfl
  rw [fin, Bool.or_eq_true, Bool.or_eq_true] at hfin
  rcases hfin with hf | hf | hf
  · exfalso
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true] at hf
    refine hf fun k hk => ?_
    have hk := List.mem_range.mp hk
    rw [Nat.ble_eq]
    have h1 := key6 ⟨k, by omega⟩ (by dsimp only; omega)
    have h2 := key6 ⟨k + 1, by omega⟩ (by dsimp only; omega)
    dsimp only at h1 h2
    rw [h1, h2]
    have := hmon ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp [Fin.le_def]) (by dsimp only; omega)
    have := ob_le (e ⟨k, by omega⟩); have := ob_le (e ⟨k + 1, by omega⟩); omega
  · have hmem : (List.range 6).map un ∈ pats := by simpa using hf
    have no : ∀ p ∈ pats, 255 ∉ p := by decide
    have lv6 (i : Fin 8) (hi : (i : ℕ) < 6) : V (e i) ⊆ Q := by
      by_contra h
      exact no _ hmem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ud i h⟩)
    have uv (k : ℕ) (hk : k < 6) : un k = vn k := by
      rw [show k = ((⟨k, by omega⟩ : Fin 8) : ℕ) from rfl, ul _ (lv6 _ hk), hvn]
    have e8 : (List.range 8).map vn = (List.range 6).map un ++ [vn 6, vn 7] := by
      have : (List.range 6).map un = (List.range 6).map vn :=
        List.map_congr_left fun k hk => uv k (List.mem_range.mp hk)
      rw [this]; rfl
    have v6 : vn 6 = ec e (V (e 6)) := hvn 6
    have v7 : vn 7 = ec e (V (e 7)) := hvn 7
    have bb (i : Fin 8) : bf D e (ec e (V (e i))) = true := by rw [bD, ed_ec]; exact hVD _
    have is8 (i : Fin 8) : isd (ec e (V (e i))) ((List.range 6).map un ++ [vn 6, vn 7]) 0 = true := by
      rw [← e8]
      exact isd_sound _ _ 0 fun k x hx hb => hy.hm _ (ec_lt _ _) (bb i) k x hx (by simpa using hb)
    have bt (i j : Fin 8) : (vn i).testBit j = decide (e j ∈ V (e i)) := by rw [hvn, bit_ec]
    have kk (k : Fin 8) (hk : (k : ℕ) < 6) : ky ((List.range 6).map un ++ [vn 6, vn 7]) k =
        10 * lvl V Q (e k) + ob V p q (e k) := by
      rw [← e8, ky, lvl, ob, flen, gv k k.2, gv 6 (by norm_num), gv 7 (by norm_num), if_pos (lv6 k hk),
        ← Equiv.sum_comp e fun j => if V j ⊆ Q ∧ e k ∈ V j then 1 else 0]
      have s1 : (∑ i : Fin 8, if (i : ℕ) < 6 ∧ (gd ((List.range 8).map vn) i).testBit k = true then 1 else 0) =
          ∑ i, if V (e i) ⊆ Q ∧ e k ∈ V (e i) then 1 else 0 := by
        refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
        rw [gv i i.2, bt, decide_eq_true_eq]
        exact ⟨fun h => ⟨lv6 i h.1, h.2⟩, fun h => ⟨live i h.1, h.2⟩⟩
      have b6 := bt 6 k
      have b7 := bt 7 k
      rw [show ((6 : Fin 8) : ℕ) = 6 from rfl] at b6
      rw [show ((7 : Fin 8) : ℕ) = 7 from rfl] at b7
      rw [s1, b6, b7, hvn, pop_ec, e6, e7]
      by_cases h1 : e k ∈ V p <;> by_cases h2 : e k ∈ V q <;> simp [h1, h2] <;> ring
    refine of_goal D e _ (gl _ hmem (vn 6) (vn 7) (by rw [v6]; exact ec_lt _ _) (by rw [v7]; exact ec_lt _ _)
      ?_ ?_ (bf D e) (by rw [← e8]; exact hy)).choose_spec
    · rw [pre, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq]
      refine ⟨?_, ?_, ?_⟩
      · have := bt 6 6; rw [show ((6 : Fin 8) : ℕ) = 6 from rfl] at this
        rw [this, decide_eq_true_eq]; exact hkV _
      · rw [v6, pop_ec]; exact h5 _ (hVD _)
      · rw [v6]
        refine isd_sound _ _ 0 fun k x hx hb => hy.hm _ (ec_lt _ _) (bb 6) k x ?_ (by simpa using hb)
        rw [e8]
        have hk : k < ((List.range 6).map un).length := (List.getElem?_eq_some_iff.mp hx).1
        rw [List.getElem?_append_left hk]; exact hx
    · rw [vl]; simp only [Bool.and_eq_true, Nat.ble_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := bt 7 7; rw [show ((7 : Fin 8) : ℕ) = 7 from rfl] at this
        rw [this, decide_eq_true_eq]; exact hkV _
      · rw [v7, pop_ec]; exact h5 _ (hVD _)
      · have := is8 7; rwa [← v7] at this
      · have := is8 6; rwa [← v6] at this
      · rw [v6, v7, pop_ec, pop_ec, e6, e7]; exact hle
      · rw [List.all_eq_true]; intro k hk
        have hk := List.mem_range.mp hk
        rw [Nat.ble_eq]
        have h1 := kk ⟨k, by omega⟩ (by dsimp only; omega)
        have h2 := kk ⟨k + 1, by omega⟩ (by dsimp only; omega)
        dsimp only at h1 h2
        rw [h1, h2]
        exact hmon ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp [Fin.le_def]) (by dsimp only; omega)
  · exfalso
    have sQ (s : ℕ) (h : qq 6 7 s = true) : ed e s ⊆ Q := by
      intro z hz
      obtain ⟨i, rfl⟩ := e.surjective z
      rw [mem_ed] at hz
      rw [six]
      rw [qq, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
      have hi := i.2
      by_contra h1
      rcases (by omega : (i : ℕ) = 6 ∨ (i : ℕ) = 7) with h2 | h2 <;> rw [h2] at hz
      · rw [h.1] at hz; cases hz
      · rw [h.2] at hz; cases hz
    have qS (S : Finset (Fin 8)) (h : S ⊆ Q) : qq 6 7 (ec e S) = true := by
      have b6 := bit_ec e S 6
      have b7 := bit_ec e S 7
      rw [show ((6 : Fin 8) : ℕ) = 6 from rfl] at b6
      rw [show ((7 : Fin 8) : ℕ) = 7 from rfl] at b7
      rw [qq, b6, b7, decide_eq_false, decide_eq_false]
      · rfl
      · intro h1; exact absurd ((six 7).mp (h h1)) (by decide)
      · intro h1; exact absurd ((six 6).mp (h h1)) (by decide)
    have hI := locChk_sound (b := fun s => bf D e s && qq 6 7 s) (by rw [b0]; rfl)
      (fun s hs t ht h1 h2 => by
        rw [Bool.and_eq_true] at h1 h2 ⊢
        refine ⟨bcl s hs t ht h1.1 h2.1, ?_⟩
        have := h1.2
        simp only [qq, Nat.testBit_and, Bool.and_eq_true, Bool.not_eq_true'] at this ⊢
        simp [this.1, this.2])
      (fun s hs h => b5 s hs (Bool.and_eq_true _ _ ▸ h).1) ((List.range 6).map un) _ ?_
      (fun s _ h => (Bool.and_eq_true _ _ ▸ h).2) ?_ hf
    · have hI' : Ine (bf D e) (qq (6 : Fin 8) (7 : Fin 8)) (aw (gd (wA ((List.range 6).map un))) 8)
          (tot (gd (wA ((List.range 6).map un)))) := by
        have : ∀ s, (bf D e s && qq 6 7 s && qq 6 7 s) = (bf D e s && qq 6 7 s) := fun s => by
          rw [Bool.and_assoc, Bool.and_self]
        simp only [Ine, this] at hI
        exact hI
      refine hbad ?_
      rw [hQe]
      refine back D e _ _ 6 7 hI' (wb V) ?_ ?_
      · rw [← hQe]
        intro T hT hTQ k hk
        obtain ⟨i, rfl⟩ := e.surjective k
        have h1 : V (e i) ⊆ Q := (hmin _ T hT hk).trans hTQ
        rw [Equiv.symm_apply_apply, gw i (live i h1), if_pos h1]
      · rw [← hQe]
        have t1 : ∑ k ∈ Q, wb V k = ∑ i, if e i ∈ Q then wb V (e i) else 0 := by
          rw [Equiv.sum_comp e fun k => if k ∈ Q then wb V k else 0, sum_ite_mem, univ_inter]
        have t2 : tot (gd (wA ((List.range 6).map un))) = ∑ i : Fin 8, gd (wA ((List.range 6).map un)) i := by
          rw [Fin.sum_univ_eight]; rfl
        rw [t1, t2]
        refine sum_le_sum fun i _ => ?_
        by_cases h : (i : ℕ) < 6
        · rw [if_pos ((six i).mpr h), gw i h]
          split_ifs
          · exact le_rfl
          · exact wb_pos _
        · have hi := i.2
          refine le_of_eq_of_le ?_ (Nat.zero_le _)
          rcases (by omega : (i : ℕ) = 6 ∨ (i : ℕ) = 7) with h2 | h2 <;> rw [h2] <;> rfl
    · intro x hx hne
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hk := List.mem_range.mp hk
      obtain ⟨i, rfl⟩ : ∃ i : Fin 8, (i : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
      have h : V (e i) ⊆ Q := by by_contra h; exact hne (ud i h)
      rw [ul i h, Bool.and_eq_true, bD, ed_ec]
      exact ⟨ec_lt _ _, hVD _, qS _ h⟩
    · intro s hs h k x hx hb
      rw [Bool.and_eq_true] at h
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy', rfl⟩ := hx
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy'
      rw [List.length_range] at hj
      rw [List.getElem_range]
      obtain ⟨i, rfl⟩ : ∃ i : Fin 8, (i : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
      have h1 : V (e i) ⊆ Q := (hmin _ _ ((bD s).mp h.1) ((mem_ed e s i).mpr hb)).trans (sQ s h.2)
      rw [ul i h1]; exact bm s hs h.1 i hb

private theorem qimp (n k m0 : ℕ) (p L : List ℕ) (ls : List (List ℕ)) (hL : L = (cnd k).filter fun m => !(Nat.beq m m0))
    (hls : ls = (List.range n).map fun i => cnd (k + 1 + i))
    (h : allF (fun m => cond (exlF k m p 0) (dfsF ls (k + 1) (p ++ [m])) true) L = true)
    (h2 : dfs n (k + 1) (p ++ [m0]) = true) : dfs (n + 1) k p = true := by
  refine dfs_split n k m0 p ?_ h2
  rw [allF_eq, hL, hls, List.all_eq_true] at h
  rw [List.all_eq_true]
  intro m hm
  have h1 := h m hm
  rw [exlF_eq] at h1
  cases h3 : exl k m p 0
  · rfl
  · rw [h3] at h1; exact dfsF_imp n (k + 1) _ h1
set_option maxRecDepth 100000 in
private theorem q0 : allF (fun m => cond (exlF 0 m [] 0) (dfsF (cds.drop 1) 1 ([] ++ [m])) true) [255, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem q1 : allF (fun m => cond (exlF 1 m [1] 0) (dfsF (cds.drop 2) 2 ([1] ++ [m])) true) [255, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31, 34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem q2 : allF (fun m => cond (exlF 2 m [1, 2] 0) (dfsF (cds.drop 3) 3 ([1, 2] ++ [m])) true) [255, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47, 52, 53, 54, 55, 60, 61, 62] = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem q3 : dfsF (cds.drop 3) 3 [1, 2, 4] = true := by decide +kernel
private theorem dA : dfs 6 0 [] = true := by
  refine qimp 5 0 1 [] _ _ (by decide +kernel) (by decide +kernel) q0 ?_
  refine qimp 4 1 2 [1] _ _ (by decide +kernel) (by decide +kernel) q1 ?_
  refine qimp 3 2 4 [1, 2] _ _ (by decide +kernel) (by decide +kernel) q2 ?_
  refine dfsF_imp 3 3 [1, 2, 4] ?_
  rw [show ((List.range 3).map fun i => cnd (3 + i)) = cds.drop 3 by decide +kernel]
  exact q3
set_option maxRecDepth 100000 in
private theorem s1 : ed (Equiv.refl _) 1 = ({0} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s2 : ed (Equiv.refl _) 2 = ({1} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s3 : ed (Equiv.refl _) 3 = ({0, 1} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s4 : ed (Equiv.refl _) 4 = ({2} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s5 : ed (Equiv.refl _) 5 = ({0, 2} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s6 : ed (Equiv.refl _) 6 = ({1, 2} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s8 : ed (Equiv.refl _) 8 = ({3} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s9 : ed (Equiv.refl _) 9 = ({0, 3} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s10 : ed (Equiv.refl _) 10 = ({1, 3} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s12 : ed (Equiv.refl _) 12 = ({2, 3} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s16 : ed (Equiv.refl _) 16 = ({4} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s17 : ed (Equiv.refl _) 17 = ({0, 4} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s18 : ed (Equiv.refl _) 18 = ({1, 4} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s20 : ed (Equiv.refl _) 20 = ({2, 4} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s24 : ed (Equiv.refl _) 24 = ({3, 4} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s33 : ed (Equiv.refl _) 33 = ({0, 5} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s34 : ed (Equiv.refl _) 34 = ({1, 5} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s36 : ed (Equiv.refl _) 36 = ({2, 5} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s40 : ed (Equiv.refl _) 40 = ({3, 5} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s48 : ed (Equiv.refl _) 48 = ({4, 5} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s64 : ed (Equiv.refl _) 64 = ({6} : Finset (Fin 8)) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem s128 : ed (Equiv.refl _) 128 = ({7} : Finset (Fin 8)) := by decide +kernel
private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

private theorem average {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (hn : 0 < n)
    (h : ∀ B : Finset (Fin n), B.card = m →
      ∑ k ∈ Bᶜ, w k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card ≤
        ∑ k ∈ Bᶜ, w k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  have key : ∑ k, (w k : ℝ) * (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k, (w k : ℝ) * (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) := by
    simp only [sum_out, sum_in, mul_sum]
    rw [sum_comm, sum_comm (s := univ (α := Fin n))]
    refine sum_le_sum fun B hB => ?_
    have aux (g : Fin n → ℕ) : ∑ k, (w k : ℝ) * (if k ∈ Bᶜ then (g k : ℝ) * c B else 0) =
        ((∑ k ∈ Bᶜ, w k * g k : ℕ) : ℝ) * c B := by
      simp only [mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun k _ => by rw [Nat.cast_mul, mul_assoc]
    rw [aux, aux]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h B (mem_powersetCard.mp hB).2) (hc B)
  obtain ⟨k, _, hk⟩ := exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩ key
  exact ⟨k, le_of_mul_le_mul_left hk (by exact_mod_cast hw k)⟩

private theorem final (gl : ∀ p ∈ pats, ∀ a c, a < 256 → c < 256 → pre p a = true → vl p a c = true →
      ∀ b, Hy b (p ++ [a, c]) → ∃ w, Goal b w)
    (F : Finset (Finset (Fin 8))) (c : Finset (Fin 8) → ℝ) (hc : ∀ B, 0 ≤ c B) (hU : univ ∈ F)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hs : ∀ A ∈ F, 3 ≤ A.card) (hcov : ∀ k : Fin 8, ∃ A ∈ F, k ∉ A) :
    ∃ k : Fin 8, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard 2, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard 2, c B := by
  classical
  have hcc (A : Finset (Fin 8)) : Aᶜ.card + A.card = 8 := by
    have := card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have top (k : Fin 8) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA⟩ := hcov k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  choose V hVF hkV hVmax using top
  obtain ⟨ω, h1, h2⟩ := cert_main dA gl (F.image compl) (mem_image.mpr ⟨univ, hU, compl_univ⟩)
    (by
      intro S hS T hT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
      exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩)
    (by
      intro T hT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      have := hcc A; have := hs A hA; omega)
    (fun k => (V k)ᶜ) (fun k => mem_image_of_mem _ (hVF k)) (fun k => mem_compl.mpr (hkV k))
    (by
      intro k T hT hkT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      exact compl_subset_compl.mpr (hVmax k A hA (mem_compl.mp hkT)))
  exact average F c hc ω h1 (by norm_num) fun B hB => h2 Bᶜ (by have := hcc B; omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4
  have gl : ∀ p ∈ pats, ∀ a c, a < 256 → c < 256 → pre p a = true → vl p a c = true →
      ∀ b, Hy b (p ++ [a, c]) → ∃ w, Goal b w := by
    intro p hp a c ha hc h1 h2 b hb
    simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact stm_use _ k1 1 2 4 12 20 36 a c (by decide) h1 h2
        (fun V e0 e1 e2 e3 e4 e5 e6 e7 => Or.inl ⟨e0.trans s1, e1.trans s2, e2.trans s4, e3.trans s12, e4.trans s20, e5.trans s36⟩) b hb
    · by_cases h7 : a = 64 ∧ c = 128
      · obtain ⟨rfl, rfl⟩ := h7
        exact stm_use _ (fun D V a b c d _ _ hC => k4 D V a b c d hC) 1 2 4 8 16 48 64 128 (by decide) h1 h2
          (fun V e0 e1 e2 e3 e4 e5 e6 e7 => ⟨e0.trans s1, e1.trans s2, e2.trans s4, e3.trans s8, e4.trans s16, e5.trans s48, e6.trans s64, e7.trans s128⟩) b hb
      · refine stm_use _ k2 1 2 4 8 16 48 a c (by decide) h1 h2
          (fun V e0 e1 e2 e3 e4 e5 e6 e7 => ⟨⟨e0.trans s1, e1.trans s2, e2.trans s4, e3.trans s8, e4.trans s16, e5.trans s48⟩, fun h => h7 ⟨?_, ?_⟩⟩) b hb
        · rw [← ec_ed (Equiv.refl _) ha, ← e6, h.1, ← s64]; exact ec_ed _ (by norm_num)
        · rw [← ec_ed (Equiv.refl _) hc, ← e7, h.2, ← s128]; exact ec_ed _ (by norm_num)
    · exact stm_use _ k3 1 2 4 8 24 40 a c (by decide) h1 h2
        (fun V e0 e1 e2 e3 e4 e5 e6 e7 => Or.inl ⟨e0.trans s1, e1.trans s2, e2.trans s4, e3.trans s8, e4.trans s24, e5.trans s40⟩) b hb
    · exact stm_use _ k3 1 2 6 10 18 34 a c (by decide) h1 h2
        (fun V e0 e1 e2 e3 e4 e5 e6 e7 => Or.inr ⟨e0.trans s1, e1.trans s2, e2.trans s6, e3.trans s10, e4.trans s18, e5.trans s34⟩) b hb
    · exact stm_use _ k1 1 3 5 9 17 33 a c (by decide) h1 h2
        (fun V e0 e1 e2 e3 e4 e5 e6 e7 => Or.inr ⟨e0.trans s1, e1.trans s3, e2.trans s5, e3.trans s9, e4.trans s17, e5.trans s33⟩) b hb
  intro n m F x hm hn hU hF hs hx _ hl _ _ _ _ _
  subst hm hn
  exact final gl F _ (fun B => Finset.prod_nonneg fun i _ => (hx i).le) hU hF
    (fun A hA => (hs A hA).1) (fun k => (hl k).imp fun A h => ⟨h.1, h.2.1⟩)

end OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1
