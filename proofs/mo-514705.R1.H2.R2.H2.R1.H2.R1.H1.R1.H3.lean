import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Weights for the third and the fourth pattern of least sets

The weights are explicit. A family of subsets of eight points is one natural number, with a field of 32 bits for
each of the 256 subsets. For each pair of points outside `Q`, a branch and bound search over the heavy sets
shows that the weighted excess is nonnegative. The kernel does the search.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3

open Finset


def enc0 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc0 f n + f n * 2 ^ (32 * n)
theorem enc_ex : ∃ e : (ℕ → ℕ) → ℕ → ℕ, e = enc0 := ⟨_, rfl⟩
/-- `enc0` behind an existential, so that no tactic unfolds it. -/
noncomputable def enc : (ℕ → ℕ) → ℕ → ℕ := enc_ex.choose
theorem enc_eq : enc = enc0 := enc_ex.choose_spec
theorem enc_zero (f : ℕ → ℕ) : enc f 0 = 0 := by rw [enc_eq]; rfl
theorem enc_succ (f : ℕ → ℕ) (n : ℕ) : enc f (n + 1) = enc f n + f n * 2 ^ (32 * n) := by
  rw [enc_eq]; rfl

theorem enc_lt {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) (n : ℕ) : enc f n < 2 ^ (32 * n) := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih =>
    have h1 : f n * 2 ^ (32 * n) + 2 ^ (32 * n) ≤ 2 ^ 32 * 2 ^ (32 * n) := by
      have := Nat.mul_le_mul_right (2 ^ (32 * n)) (hf n)
      rwa [Nat.succ_mul] at this
    have h2 : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by rw [← pow_add]; congr 1; ring
    rw [enc_succ, h2]; omega

theorem enc_testBit {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) (n i : ℕ) :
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

def fu (g : ℕ → Bool) (s : ℕ) : ℕ := if g s then 2 ^ 32 - 1 else 0
theorem fu_lt (g : ℕ → Bool) (s : ℕ) : fu g s < 2 ^ 32 := by unfold fu; split_ifs <;> norm_num
theorem fl_ex : ∃ e : (ℕ → Bool) → ℕ, ∀ g, e g = enc (fu g) 256 := ⟨_, fun _ => rfl⟩
noncomputable def fl : (ℕ → Bool) → ℕ := fl_ex.choose
theorem fl_def (g : ℕ → Bool) : fl g = enc (fu g) 256 := fl_ex.choose_spec g

theorem fl_testBit (g : ℕ → Bool) (i : ℕ) : (fl g).testBit i = (decide (i < 8192) && g (i / 32)) := by
  rw [fl_def, enc_testBit (fu_lt g)]
  have : i % 32 < 32 := Nat.mod_lt _ (by norm_num)
  unfold fu
  split_ifs with h
  · rw [Nat.testBit_two_pow_sub_one]; simp [h, this]
  · simp [h]

theorem fl_or (g h : ℕ → Bool) : fl g ||| fl h = fl fun s => g s || h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, fl_testBit]; cases decide (i < 8192) <;> simp
theorem fl_and (g h : ℕ → Bool) : fl g &&& fl h = fl fun s => g s && h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, fl_testBit]; cases decide (i < 8192) <;> simp
theorem fl_xor (g h : ℕ → Bool) : fl g ^^^ fl h = fl fun s => g s ^^ h s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, fl_testBit]; cases decide (i < 8192) <;> simp
theorem fl_shift (g : ℕ → Bool) (k : ℕ) :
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
theorem fl_enc (g : ℕ → Bool) {f : ℕ → ℕ} (hf : ∀ s, f s < 2 ^ 32) :
    fl g &&& enc f 256 = enc (fun s => if g s then f s else 0) 256 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, fl_testBit, enc_testBit hf, enc_testBit (by intro s; split_ifs; exacts [hf s, by norm_num])]
  by_cases h : i < 8192 <;> by_cases h' : g (i / 32) <;> simp [h, h']
theorem fl_zero {g : ℕ → Bool} (h : ∀ s < 256, g s = false) : fl g = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [fl_testBit, Nat.zero_testBit]
  by_cases h1 : i < 8192
  · rw [h _ (by omega)]; simp
  · simp [h1]
/-- The field of one set. -/
def F (T : ℕ) : ℕ := 4294967295 <<< (32 * T)
theorem F_eq {T : ℕ} (hT : T < 256) : F T = fl fun s => s == T := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [fl_testBit, F, Nat.testBit_shiftLeft, show 4294967295 = 2 ^ 32 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem enc_mod (f : ℕ → ℕ) (n : ℕ) : enc f n % 4294967295 = (∑ s ∈ range n, f s) % 4294967295 := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih =>
    rw [enc_succ, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, pow_mul, Nat.pow_mod]
    simp [Nat.add_mod]

def on : ℕ → ℕ
  | 0 => 1
  | k + 1 => on k + (on k <<< (32 * 2 ^ k))
def aw (w : ℕ → ℕ) (k s : ℕ) : ℕ := ∑ i ∈ range k, if s.testBit i then 2 * w i else 0
def tb (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => tb w k + ((tb w k + 2 * w k * on k) <<< (32 * 2 ^ k))

theorem enc_add (f : ℕ → ℕ) (n m : ℕ) : enc f (n + m) = enc f n + enc (fun s => f (n + s)) m * 2 ^ (32 * n) := by
  induction m with
  | zero => simp [enc_zero]
  | succ m ih => rw [← add_assoc, enc_succ, ih, enc_succ, mul_add, pow_add]; ring
theorem enc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ s < n, f s = g s) : enc f n = enc g n := by
  induction n with
  | zero => rw [enc_zero, enc_zero]
  | succ n ih => rw [enc_succ, enc_succ, ih fun s hs => h s (by omega), h n (by omega)]
theorem enc_lin (f : ℕ → ℕ) (c n : ℕ) : enc (fun s => f s + c) n = enc f n + c * enc (fun _ => 1) n := by
  induction n with
  | zero => simp [enc_zero]
  | succ n ih => simp only [enc_succ, ih]; ring
theorem on_eq (k : ℕ) : on k = enc (fun _ => 1) (2 ^ k) := by
  induction k with
  | zero => rw [pow_zero, show (1:ℕ) = 0 + 1 from rfl, enc_succ, enc_zero]; simp [on]
  | succ k ih => rw [on, pow_succ, mul_two, enc_add, ih, Nat.shiftLeft_eq]
theorem tb_eq (w : ℕ → ℕ) (k : ℕ) : tb w k = enc (aw w k) (2 ^ k) := by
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
def fo (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem fo_eq (n : ℕ) (f : ℕ → Bool) : fo n f = f n := by cases n <;> rfl

/-- Closed form of the mask of the sets without `j`. -/
def nf (j : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 8192) 1) (Nat.succ (Nat.pow 2 (Nat.mul 32 (Nat.pow 2 j))))
set_option maxRecDepth 100000 in
theorem nf_eq0 : ∀ j < 8, nf j = enc0 (fu fun s => !s.testBit j) 256 := by decide +kernel
theorem nf_eq (j : ℕ) (hj : j < 8) : nf j = fl fun s => !s.testBit j := by rw [fl_def, enc_eq, nf_eq0 j hj]
def st (X : ℕ) (p : ℕ × ℕ) : ℕ := (X ||| X >>> p.1) &&& p.2
def sp (j : ℕ) : ℕ × ℕ := (32 * 2 ^ j, nf j)
def mt (l : List (ℕ × ℕ)) (X : ℕ) : ℕ := l.foldl st X

theorem bit_add : ∀ s < 256, ∀ j < 8, s.testBit j = false → ∀ i < 8,
    (s + 2 ^ j).testBit i = (s.testBit i || i == j) := by decide +kernel

theorem mt_sound (l : List ℕ) (hl : ∀ j ∈ l, j < 8) (g : ℕ → Bool) :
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

abbrev En := ℕ × List (ℕ × ℕ)
def mk (T : ℕ) : En := (T, ((List.range 8).filter fun j => !T.testBit j).map sp)

theorem mk_sound {T : ℕ} (hT : T < 256) (g : ℕ → Bool) :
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
def bd (A O1 W G : ℕ) : Bool :=
  Nat.ble ((G &&& A) % 4294967295) (W * ((G &&& O1) % 4294967295))

def bb (A O1 W : ℕ) : List En → ℕ → ℕ → ℕ → Bool
  | [], _, _, G => bd A O1 W G
  | e :: l, I, O, G =>
    bd A O1 W G ||
    bif Nat.beq ((I ||| O) &&& F e.1) 0 then
      (fo (I ||| (F e.1 ||| mt e.2 I)) fun I' =>
        (!(Nat.beq (I' &&& O) 0)) || fo (G ||| I') fun G' => bb A O1 W l I' O G') &&
      (fo (O ||| F e.1) fun O' => fo ((G ||| F e.1) ^^^ F e.1) fun G' => bb A O1 W l I O' G')
    else bb A O1 W l I O G

def Ine (b q : ℕ → Bool) (a : ℕ → ℕ) (W : ℕ) : Prop :=
  ∑ s ∈ range 256, (if b s && q s then a s else 0) ≤ ∑ s ∈ range 256, if b s && q s then W else 0

structure Inv (b q : ℕ → Bool) (a : ℕ → ℕ) (W : ℕ) (i o g : ℕ → Bool) : Prop where
  hi : ∀ s < 256, i s = true → b s = true ∧ q s = true
  ho : ∀ s < 256, o s = true → b s = false
  h1 : ∀ s < 256, b s = true → q s = true → W < a s → g s = true
  h2 : ∀ s < 256, g s = true → q s = true ∧ (b s = true ∨ W < a s)

theorem bd_sound {b q : ℕ → Bool} {a : ℕ → ℕ} {W : ℕ} {i o g : ℕ → Bool} (h : Inv b q a W i o g)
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

theorem bb_sound {b q : ℕ → Bool} {a : ℕ → ℕ} {W : ℕ}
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
def order : List ℕ := [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248, 15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240, 7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 1, 2, 4, 8, 16, 32, 64, 128]
def pop (s : ℕ) : ℕ := ((List.range 8).filter fun k => s.testBit k).length
set_option maxRecDepth 100000 in
theorem order_mem : ∀ s < 256, pop s ≤ 5 → s = 0 ∨ s ∈ order := by decide +kernel
set_option maxRecDepth 100000 in
theorem order_lt : ∀ s ∈ order, s < 256 := by decide +kernel

structure Hy (b : ℕ → Bool) (v : List ℕ) : Prop where
  h0 : b 0 = true
  hcl : ∀ s < 256, ∀ t < 256, b s = true → b t = true → b (s &&& t) = true
  h5 : ∀ s < 256, b s = true → pop s ≤ 5
  hv : ∀ x ∈ v, x < 256 ∧ b x = true
  hm : ∀ s < 256, b s = true → ∀ k x, v[k]? = some x → s.testBit k = true → x &&& s = x

def isd (s : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, k => (bif s.testBit k then Nat.beq (x &&& s) x else true) && isd s l (k + 1)
theorem isd_sound (s : ℕ) (l : List ℕ) (k : ℕ)
    (h : ∀ i x, l[i]? = some x → s.testBit (k + i) = true → x &&& s = x) : isd s l k = true := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    rw [isd, Bool.and_eq_true]
    refine ⟨?_, ih (k + 1) fun i y hi hs => h (i + 1) y (by simpa using hi) (by rwa [show k + (i + 1) = k + 1 + i by ring])⟩
    cases hs : s.testBit k
    · rfl
    · simpa using h 0 x (by simp) (by simpa using hs)

def sel (p : ℕ → Bool) : List ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], acc, k => k acc
  | T :: l, acc, k => bif p T then sel p l (T :: acc) k else sel p l acc k
theorem sel_eq (p : ℕ → Bool) (l acc : List ℕ) (k : List ℕ → Bool) :
    sel p l acc k = k ((l.filter p).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => simp [sel]
  | cons T l ih => rw [sel, ih, ih]; cases h : p T <;> simp [h]

def cl : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], I, k => fo I k
  | T :: l, I, k => fo (I ||| (F T ||| mt (mk T).2 I)) fun I' => cl l I' k
theorem cl_sound {b : ℕ → Bool}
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

def qq (x y s : ℕ) : Bool := !s.testBit x && !s.testBit y
def adH (H : List ℕ) (I : ℕ) : ℕ := H.foldl (fun h T => h ||| F T) I
theorem adH_eq (H : List ℕ) (hH : ∀ T ∈ H, T < 256) (i : ℕ → Bool) :
    ∃ g : ℕ → Bool, adH H (fl i) = fl g ∧ ∀ s, g s = true ↔ i s = true ∨ s ∈ H := by
  induction H generalizing i with
  | nil => exact ⟨i, by rw [adH, List.foldl_nil], by simp⟩
  | cons T H ih =>
    obtain ⟨g, h1, h2⟩ := ih (fun T hT => hH T (List.mem_cons_of_mem _ hT)) fun s => i s || s == T
    refine ⟨g, ?_, fun s => ?_⟩
    · rw [adH, List.foldl_cons, F_eq (hH T List.mem_cons_self), fl_or]; exact h1
    · rw [h2]; simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]; tauto

def okQ (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : Bool :=
  sel (fun T => qq x y T && Nat.blt W ((A >>> (32 * T)) % 4294967296)) Dl [] fun H =>
    fo (I &&& (nf x &&& nf y)) fun J => fo (adH H J) fun G => bb A O1 W (H.map mk) J O G

theorem fld (f : ℕ → ℕ) (hf : ∀ s, f s < 2 ^ 32) {T : ℕ} (hT : T < 256) :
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

theorem okQ_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) {a : ℕ → ℕ} {W : ℕ} (ha0 : a 0 = 0)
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

def tot (w : ℕ → ℕ) : ℕ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7
def prs : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
  (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
theorem prs_mem (x : ℕ) (hx : x < 8) (y : ℕ) (hy : y < 8) (h : x < y) : (x, y) ∈ prs := by
  interval_cases y <;> interval_cases x <;> simp_all [prs]
def Goal (b : ℕ → Bool) (w : ℕ → ℕ) : Prop := (∀ k < 8, 0 < w k) ∧
  ∀ x < 8, ∀ y < 8, x < y → Ine b (qq x y) (aw w 8) (tot w - (w x + w y))
def lf (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : Bool :=
  ((List.range 8).all fun k => Nat.blt 0 (w k)) && (Nat.blt (512 * tot w) 4294967295 &&
    fo (tb w 8) fun A => fo (on 8) fun O1 => fo (tot w) fun t =>
      prs.all fun p => okQ A O1 (t - (w p.1 + w p.2)) I O Dl p.1 p.2)
theorem aw_le (w : ℕ → ℕ) (s : ℕ) : aw w 8 s ≤ 2 * tot w := by
  have : aw w 8 s ≤ ∑ i ∈ range 8, 2 * w i := sum_le_sum fun i _ => by split_ifs <;> omega
  refine this.trans (le_of_eq ?_)
  rw [← mul_sum]; simp only [tot, sum_range_succ, sum_range_zero, zero_add]
theorem lf_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (w : ℕ → ℕ) (i o : ℕ → Bool)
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

inductive Cert
  | w (l : List ℕ)
  | s (T : ℕ) (a c : Cert)
def gd (l : List ℕ) (k : ℕ) : ℕ := l.getD k 0
def run (v : List ℕ) : Cert → ℕ → ℕ → Bool
  | .w l, I, O => sel (fun T => isd T v 0 && Nat.beq (O &&& F T) 0) order [] fun Dl => lf (gd l) I O Dl
  | .s T a c, I, O => Nat.blt T 256 && (cl [T] I (fun I' => run v a I' O) && fo (O ||| F T) fun O' => run v c I O')
theorem run_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (c : Cert) (i o : ℕ → Bool)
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
def chk (v : List ℕ) (c : Cert) : Bool := cl v (F 0) fun I => run v c I 0
theorem chk_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (c : Cert) (hc : chk v c = true) :
    ∃ w, Goal b w := by
  rw [chk, F_eq (by norm_num)] at hc
  obtain ⟨i, hi, hk⟩ := cl_sound h.hcl v h.hv _ (fun s hs hh => by
    rw [beq_iff_eq] at hh; rw [hh]; exact h.h0) _ hc
  refine run_sound h c i (fun _ => false) hi (by simp) ?_
  have e : fl (fun _ => false) = 0 := fl_zero fun _ _ => rfl
  rwa [e]

noncomputable def fog (m : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.shiftRight (Nat.succ k) 64)) m
theorem fog_eq (m : ℕ) (f : ℕ → Bool) : fog m f = f (m >>> 64) := by
  cases m with
  | zero => rw [Nat.zero_shiftRight]; rfl
  | succ m => rfl
theorem dig (n p q r : ℕ) (hp : 0 < p) (hr : r < p) (hq : q = p) : (n * q + r) / p = n := by
  subst hq; rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
/-- Force a number, with a digest in the low bits. The kernel hashes a literal by its low 64 bits. -/
noncomputable def fof (n : ℕ) (f : ℕ → Bool) : Bool :=
  fog (Nat.add (Nat.mul n 18446744073709551616) (Nat.mod n 2305843009213693951)) f
theorem fof_eq (n : ℕ) (f : ℕ → Bool) : fof n f = fo n f := by
  unfold fof
  rw [fog_eq, fo_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq, Nat.mul_eq, show Nat.mod n 2305843009213693951 = n % 2305843009213693951 from rfl,
    dig n _ _ _ (by norm_num) (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)) (by norm_num)]
noncomputable def Ff (T : ℕ) : ℕ := Nat.shiftLeft 4294967295 (Nat.mul 32 T)
noncomputable def selF (p : ℕ → Bool) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun acc k => k acc)
    (fun T _ r acc k => cond (p T) (r (T :: acc) k) (r acc k)) l
theorem selF_eq (p : ℕ → Bool) (l acc : List ℕ) (k : List ℕ → Bool) : selF p l acc k = sel p l acc k := by
  induction l generalizing acc with
  | nil => rfl
  | cons T l ih => rw [sel, ← ih, ← ih]; rfl
noncomputable def mtF (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun X => X)
    (fun p _ r X => r (Nat.land (Nat.lor X (Nat.shiftRight X p.1)) p.2)) l
theorem mtF_eq (l : List (ℕ × ℕ)) (X : ℕ) : mtF l X = mt l X := by
  induction l generalizing X with
  | nil => rfl
  | cons p l ih => rw [mt, List.foldl_cons]; exact ih _
noncomputable def bdF (A O1 W G : ℕ) : Bool :=
  Nat.ble (Nat.mod (Nat.land G A) 4294967295) (Nat.mul W (Nat.mod (Nat.land G O1) 4294967295))
noncomputable def bbF (A O1 W : ℕ) (l : List En) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ G => bdF A O1 W G)
    (fun e _ r I O G => cond (bdF A O1 W G) true
      (cond (Nat.beq (Nat.land (Nat.lor I O) (Ff e.1)) 0)
        (cond (fof (Nat.lor I (Nat.lor (Ff e.1) (mtF e.2 I))) fun I' =>
            cond (Nat.beq (Nat.land I' O) 0) (fof (Nat.lor G I') fun G' => r I' O G') true)
          (fof (Nat.lor O (Ff e.1)) fun O' => fof (Nat.xor (Nat.lor G (Ff e.1)) (Ff e.1)) fun G' => r I O' G')
          false)
        (r I O G))) l
theorem bbF_eq (A O1 W : ℕ) (l : List En) (I O G : ℕ) : bbF A O1 W l I O G = bb A O1 W l I O G := by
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
noncomputable def adHF (H : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun X => X) (fun T _ r X => r (Nat.lor X (Ff T))) H
theorem adHF_eq (H : List ℕ) (X : ℕ) : adHF H X = adH H X := by
  induction H generalizing X with
  | nil => rfl
  | cons T H ih => rw [adH, List.foldl_cons]; exact ih _
noncomputable def mapF (H : List ℕ) : List En := List.rec (motive := fun _ => List En) [] (fun T _ r => mk T :: r) H
theorem mapF_eq (H : List ℕ) : mapF H = H.map mk := by
  induction H with
  | nil => rfl
  | cons T H ih => rw [List.map_cons, ← ih]; rfl
noncomputable def tbt (T k : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight T k)) 0
theorem tbt_eq (T k : ℕ) : tbt T k = !T.testBit k := by
  rw [Nat.testBit]; change Nat.beq (1 &&& (T >>> k)) 0 = !(1 &&& (T >>> k) != 0)
  cases h : 1 &&& (T >>> k) <;> rfl
noncomputable def okF (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : Bool :=
  selF (fun T => cond (cond (tbt T x) (tbt T y) false)
      (Nat.ble (Nat.succ W) (Nat.mod (Nat.shiftRight A (Nat.mul 32 T)) 4294967296)) false) Dl [] fun H =>
    fof (Nat.land I (Nat.land (nf x) (nf y))) fun J => fof (adHF H J) fun G => bbF A O1 W (mapF H) J O G
theorem okF_eq (A O1 W I O : ℕ) (Dl : List ℕ) (x y : ℕ) : okF A O1 W I O Dl x y = okQ A O1 W I O Dl x y := by
  rw [okF, okQ, selF_eq]
  simp only [fof_eq, adHF_eq, bbF_eq, mapF_eq, tbt_eq]
  congr 1
  funext T
  rw [qq]
  cases T.testBit x <;> cases T.testBit y <;> rfl

noncomputable def isF (s : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ r k => cond (tbt s k) (r (Nat.succ k)) (cond (Nat.beq (Nat.land x s) x) (r (Nat.succ k)) false)) l
theorem isF_eq (s : ℕ) (l : List ℕ) (k : ℕ) : isF s l k = isd s l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    have h : isF s (x :: l) k = cond (tbt s k) (isF s l (Nat.succ k))
      (cond (Nat.beq (Nat.land x s) x) (isF s l (Nat.succ k)) false) := rfl
    rw [h, isd, ih, tbt_eq]
    change cond _ _ (cond (Nat.beq (x &&& s) x) _ _) = _
    cases s.testBit k <;> cases Nat.beq (x &&& s) x <;> simp
noncomputable def lfF (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : Bool :=
  ((List.range 8).all fun k => Nat.blt 0 (w k)) && (Nat.blt (512 * tot w) 4294967295 &&
    fof (tb w 8) fun A => fof (on 8) fun O1 => fof (tot w) fun t =>
      prs.all fun p => okF A O1 (t - (w p.1 + w p.2)) I O Dl p.1 p.2)
theorem lfF_eq (w : ℕ → ℕ) (I O : ℕ) (Dl : List ℕ) : lfF w I O Dl = lf w I O Dl := by
  simp only [lfF, lf, fof_eq, okF_eq]
noncomputable def clF : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], I, k => fof I k
  | T :: l, I, k => fof (I ||| (F T ||| mtF (mk T).2 I)) fun I' => clF l I' k
theorem clF_eq (l : List ℕ) (I : ℕ) (k : ℕ → Bool) : clF l I k = cl l I k := by
  induction l generalizing I with
  | nil => rw [clF, cl, fof_eq]
  | cons T l ih => rw [clF, cl, fof_eq, fo_eq, fo_eq, ih, mtF_eq]
noncomputable def runF (v : List ℕ) : Cert → ℕ → ℕ → Bool
  | .w l, I, O => selF (fun T => isF T v 0 && Nat.beq (O &&& F T) 0) order [] fun Dl => lfF (gd l) I O Dl
  | .s T a c, I, O => Nat.blt T 256 && (clF [T] I (fun I' => runF v a I' O) && fof (O ||| F T) fun O' => runF v c I O')
theorem runF_eq (v : List ℕ) (c : Cert) (I O : ℕ) : runF v c I O = run v c I O := by
  induction c generalizing I O with
  | w l => rw [runF, run]; simp only [lfF_eq, selF_eq, isF_eq]
  | s T a c iha ihc => rw [runF, run]; simp only [clF_eq, fof_eq, iha, ihc]
/-- One leaf, with sets known to be in the family and sets known to be out of it. -/
noncomputable def chkL (v ins outs : List ℕ) (c : Cert) : Bool :=
  clF (v ++ ins) (F 0) fun I => fof (adH outs 0) fun O => runF v c I O
theorem fl_false : fl (fun _ => false) = 0 := fl_zero fun _ _ => rfl
theorem chkL_sound {b : ℕ → Bool} {v : List ℕ} (h : Hy b v) (ins outs : List ℕ)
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
abbrev Ent := ℕ × ℕ × Cert
noncomputable def okT (p : List ℕ) (l : List Ent) : Bool := l.all fun e => chkL (p ++ [e.1, e.2.1]) [] [] e.2.2

def ky (v : List ℕ) (k : ℕ) : ℕ := pop (gd v k) * 100 + 10 * ((List.range 6).filter fun j => (gd v j).testBit k).length +
  ((bif (gd v 6).testBit k then 1 else 0) + (bif (gd v 7).testBit k then 2 else 0))
def pre (p : List ℕ) (a : ℕ) : Bool := a.testBit 6 && (Nat.ble (pop a) 5 && isd a p 0)
def vl (p : List ℕ) (a c : ℕ) : Bool := c.testBit 7 && (Nat.ble (pop c) 5 && (isd c (p ++ [a, c]) 0 &&
  (isd a (p ++ [a, c]) 0 && (Nat.ble (pop a) (pop c) &&
    (List.range 5).all fun k => Nat.ble (ky (p ++ [a, c]) k) (ky (p ++ [a, c]) (k + 1))))))
theorem okT_sound {p : List ℕ} {l : List Ent} (h : okT p l = true) {a c : ℕ} {C : Cert} (hm : (a, c, C) ∈ l)
    {b : ℕ → Bool} (hb : Hy b (p ++ [a, c])) : ∃ w, Goal b w :=
  chkL_sound hb [] [] (by simp) (by simp) C (List.all_eq_true.mp h _ hm)

/-! Decoding along a permutation of the points. -/
def d0 (s : ℕ) : Finset (Fin 8) := univ.filter fun i => s.testBit i = true
def code (S : Finset (Fin 8)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)
set_option maxRecDepth 100000 in
theorem d0_code : ∀ S : Finset (Fin 8), d0 (code S) = S := by decide +kernel
set_option maxRecDepth 100000 in
theorem code_lt : ∀ S : Finset (Fin 8), code S < 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem code_d0 : ∀ s < 256, code (d0 s) = s := by decide +kernel
set_option maxRecDepth 100000 in
theorem pop_d0 : ∀ s < 256, pop s = (d0 s).card := by decide +kernel
def ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ℕ := code (S.map e.symm.toEmbedding)
def ed (e : Equiv.Perm (Fin 8)) (s : ℕ) : Finset (Fin 8) := (d0 s).map e.toEmbedding
theorem ed_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ed e (ec e S) = S := by
  ext x; simp [ed, ec, d0_code]
theorem ec_ed (e : Equiv.Perm (Fin 8)) {s : ℕ} (hs : s < 256) : ec e (ed e s) = s := by
  have : (ed e s).map e.symm.toEmbedding = d0 s := by ext x; simp [ed]
  rw [ec, this, code_d0 s hs]
theorem ec_lt (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ec e S < 256 := code_lt _
theorem mem_ed (e : Equiv.Perm (Fin 8)) (s : ℕ) (i : Fin 8) : e i ∈ ed e s ↔ s.testBit i = true := by
  simp [ed, d0]
theorem bit_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) (i : Fin 8) : (ec e S).testBit i = decide (e i ∈ S) := by
  rw [Bool.eq_iff_iff, ← mem_ed e, ed_ec, decide_eq_true_eq]
theorem ed_and (e : Equiv.Perm (Fin 8)) (s t : ℕ) : ed e (s &&& t) = ed e s ∩ ed e t := by
  ext x; obtain ⟨i, rfl⟩ := e.surjective x
  simp only [mem_inter, mem_ed, Nat.testBit_and, Bool.and_eq_true]
theorem and_lt {s t : ℕ} (hs : s < 256) : s &&& t < 256 := lt_of_le_of_lt Nat.and_le_left hs
theorem ec_and (e : Equiv.Perm (Fin 8)) {S T : Finset (Fin 8)} (h : S ⊆ T) : ec e S &&& ec e T = ec e S := by
  rw [← ec_ed e (and_lt (ec_lt e S)), ed_and, ed_ec, ed_ec, inter_eq_left.mpr h]
theorem pop_ec (e : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : pop (ec e S) = S.card := by
  rw [pop_d0 _ (ec_lt e S), ec, d0_code, card_map]
theorem ec_inj (e : Equiv.Perm (Fin 8)) {S T : Finset (Fin 8)} (h : ec e S = ec e T) : S = T := by
  rw [← ed_ec e S, h, ed_ec]

def bf (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (s : ℕ) : Bool := decide (ed e s ∈ D)
def Loc (D : Finset (Finset (Fin 8))) (ω : Fin 8 → ℕ) (Q : Finset (Fin 8)) : Prop :=
  ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∈ T).card ≤ ∑ k ∈ Q, ω k * (D.filter fun T => T ⊆ Q ∧ k ∉ T).card

theorem sum_code (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (x y : Fin 8) (f : ℕ → ℕ) :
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

theorem aw_ec (w : ℕ → ℕ) (e : Equiv.Perm (Fin 8)) (T : Finset (Fin 8)) :
    aw w 8 (ec e T) = 2 * ∑ k ∈ T, w (e.symm k) := by
  rw [aw, sum_range]
  simp only [bit_ec, decide_eq_true_eq]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [← sum_filter, mul_sum]
  congr 1
  ext; simp

theorem back (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (w : ℕ → ℕ) (W : ℕ) (x y : Fin 8)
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

theorem of_goal (D : Finset (Finset (Fin 8))) (e : Equiv.Perm (Fin 8)) (w : ℕ → ℕ) (h : Goal (bf D e) w) :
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
theorem flen' (P : ℕ → Bool) : ((List.range 6).filter P).length = ∑ i : Fin 8, if (i : ℕ) < 6 ∧ P i = true then 1 else 0 := by
  rw [Fin.sum_univ_eight, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.filter_cons, List.filter_nil]
  cases h0 : P 0 <;> cases h1 : P 1 <;> cases h2 : P 2 <;> cases h3 : P 3 <;> cases h4 : P 4 <;>
    cases h5 : P 5 <;> simp [h0, h1, h2, h3, h4, h5]
/-- The rank of the point `i`, by its least set and by the least sets which contain it. -/
def rk (V : Fin 8 → Finset (Fin 8)) (i : Fin 8) : ℕ := 100 * (V i).card +
  10 * (univ.filter fun l : Fin 8 => l < 6 ∧ i ∈ V l).card + ((if i ∈ V 6 then 1 else 0) + if i ∈ V 7 then 2 else 0)
theorem ky_eq (V : Fin 8 → Finset (Fin 8)) (v : List ℕ) (hv : ∀ i : Fin 8, gd v i = ec (Equiv.refl _) (V i)) (i : Fin 8) :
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
def Stm (C : (Fin 8 → Finset (Fin 8)) → Prop) : Prop :=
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
/-! Faster forms of the search over the least sets. -/
noncomputable def allF (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => cond (f x) r false) l
theorem allF_eq (f : ℕ → Bool) (l : List ℕ) : allF f l = l.all f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : allF f (x :: l) = cond (f x) (allF f l) false := rfl
    rw [h, ih, List.all_cons]; cases f x <;> rfl
/-! Coverage of the tables, in a fast form, and the entry from the plain statement. -/
noncomputable def cntG (k : ℕ) (u : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ r => cond (tbt x k) r (Nat.succ r)) u
noncomputable def kyF (a c k x : ℕ) (u : List ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (pop x) 100) (Nat.mul 10 (cntG k u))) (Nat.add (cond (tbt a k) 0 1) (cond (tbt c k) 0 2))
theorem kyF_eq (p0 p1 p2 p3 p4 p5 a c k x : ℕ) (hx : gd [p0, p1, p2, p3, p4, p5, a, c] k = x) :
    kyF a c k x [p0, p1, p2, p3, p4, p5] = ky [p0, p1, p2, p3, p4, p5, a, c] k := by
  have h (x : ℕ) (l : List ℕ) : cntG k (x :: l) = cond (x.testBit k) (Nat.succ (cntG k l)) (cntG k l) := by
    have h1 : cntG k (x :: l) = cond (tbt x k) (cntG k l) (Nat.succ (cntG k l)) := rfl
    rw [h1, tbt_eq]; cases x.testBit k <;> rfl
  have g (P : ℕ → Bool) (x : ℕ) (l : List ℕ) : ((x :: l).filter P).length =
      cond (P x) (Nat.succ (l.filter P).length) (l.filter P).length := by
    rw [List.filter_cons]; cases P x <;> rfl
  have e : cntG k [p0, p1, p2, p3, p4, p5] =
      ((List.range 6).filter fun j => (gd [p0, p1, p2, p3, p4, p5, a, c] j).testBit k).length := by
    rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
    rw [h, h, h, h, h, h, g, g, g, g, g, g]
    rfl
  rw [kyF, ky, e, hx, tbt_eq, tbt_eq, show gd [p0, p1, p2, p3, p4, p5, a, c] 6 = a from rfl,
    show gd [p0, p1, p2, p3, p4, p5, a, c] 7 = c from rfl]
  cases a.testBit k <;> cases c.testBit k <;> rfl
noncomputable def hasF (a c : ℕ) (T : List Ent) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ r => cond (cond (Nat.beq e.1 a) (Nat.beq e.2.1 c) false) true r) T
theorem hasF_sound {a c : ℕ} {T : List Ent} (h : hasF a c T = true) : ∃ C, (a, c, C) ∈ T := by
  induction T with
  | nil => cases h
  | cons e T ih =>
    have h1 : hasF a c (e :: T) = cond (cond (Nat.beq e.1 a) (Nat.beq e.2.1 c) false) true (hasF a c T) := rfl
    rw [h1] at h
    cases h2 : Nat.beq e.1 a
    · rw [h2] at h; obtain ⟨C, hC⟩ := ih h; exact ⟨C, List.mem_cons_of_mem _ hC⟩
    · cases h3 : Nat.beq e.2.1 c
      · rw [h2, h3] at h; obtain ⟨C, hC⟩ := ih h; exact ⟨C, List.mem_cons_of_mem _ hC⟩
      · refine ⟨e.2.2, ?_⟩
        rw [← Nat.eq_of_beq_eq_true h2, ← Nat.eq_of_beq_eq_true h3]; exact List.mem_cons_self
noncomputable def hasL (a c : ℕ) (Ts : List (List Ent)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun T _ r => cond (hasF a c T) true r) Ts
theorem hasL_sound {a c : ℕ} {Ts : List (List Ent)} (h : hasL a c Ts = true) : ∃ T ∈ Ts, ∃ C, (a, c, C) ∈ T := by
  induction Ts with
  | nil => cases h
  | cons T Ts ih =>
    have h1 : hasL a c (T :: Ts) = cond (hasF a c T) true (hasL a c Ts) := rfl
    rw [h1] at h
    cases h2 : hasF a c T
    · rw [h2] at h; obtain ⟨T', h3, h4⟩ := ih h; exact ⟨T', List.mem_cons_of_mem _ h3, h4⟩
    · exact ⟨T, List.mem_cons_self, hasF_sound h2⟩
def six : List ℕ := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225, 226, 227, 228, 229, 230, 232, 233, 234, 236, 240, 241, 242, 244, 248]
def sev : List ℕ := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225, 226, 227, 228, 229, 230, 232, 233, 234, 236, 240, 241, 242, 244, 248]
set_option maxRecDepth 100000 in
theorem six_mem : ∀ a < 256, a.testBit 6 = true → pop a ≤ 5 → a ∈ six := by decide +kernel
set_option maxRecDepth 100000 in
theorem sev_mem : ∀ a < 256, a.testBit 7 = true → pop a ≤ 5 → a ∈ sev := by decide +kernel
noncomputable def covF (x a0 c0 p0 p1 p2 p3 p4 p5 : ℕ) (Ts : List (List Ent)) : Bool :=
  allF (fun a => cond (isF a [p0, p1, p2, p3, p4, p5] 0) (allF (fun c =>
    cond (Nat.ble (pop a) (pop c)) (cond (isF c [p0, p1, p2, p3, p4, p5, a, c] 0) (cond (isF a [p0, p1, p2, p3, p4, p5, a, c] 0)
      (cond (Nat.ble (kyF a c 0 p0 [p0, p1, p2, p3, p4, p5]) (kyF a c 1 p1 [p0, p1, p2, p3, p4, p5]))
      (cond (Nat.ble (kyF a c 1 p1 [p0, p1, p2, p3, p4, p5]) (kyF a c 2 p2 [p0, p1, p2, p3, p4, p5]))
      (cond (Nat.ble (kyF a c 2 p2 [p0, p1, p2, p3, p4, p5]) (kyF a c 3 p3 [p0, p1, p2, p3, p4, p5]))
      (cond (Nat.ble (kyF a c 3 p3 [p0, p1, p2, p3, p4, p5]) (kyF a c 4 p4 [p0, p1, p2, p3, p4, p5]))
      (cond (Nat.ble (kyF a c 4 p4 [p0, p1, p2, p3, p4, p5]) (kyF a c 5 p5 [p0, p1, p2, p3, p4, p5]))
        (cond (cond (Nat.beq x 1) (cond (Nat.beq a a0) (Nat.beq c c0) false) false) true (hasL a c Ts))
      true) true) true) true) true) true) true) true) sev) true) six
theorem covF_sound {x a0 c0 p0 p1 p2 p3 p4 p5 : ℕ} {Ts : List (List Ent)} (h : covF x a0 c0 p0 p1 p2 p3 p4 p5 Ts = true) {a c : ℕ}
    (ha : a < 256) (hc : c < 256) (h1 : pre [p0, p1, p2, p3, p4, p5] a = true) (h2 : vl [p0, p1, p2, p3, p4, p5] a c = true) :
    (x = 1 ∧ a = a0 ∧ c = c0) ∨ ∃ T ∈ Ts, ∃ C, (a, c, C) ∈ T := by
  rw [covF, allF_eq, List.all_eq_true] at h
  simp only [pre, vl, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, List.cons_append, List.nil_append] at h1 h2
  obtain ⟨u1, u2, u3⟩ := h1
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h2
  have h3 := h a (six_mem a ha u1 u2)
  rw [isF_eq, u3, cond_true, allF_eq, List.all_eq_true] at h3
  have h4 := h3 c (sev_mem c hc v1 v2)
  rw [isF_eq, v3, cond_true, isF_eq, v4, cond_true, Nat.ble_eq_true_of_le v5, cond_true] at h4
  rw [kyF_eq p0 p1 p2 p3 p4 p5 a c 0 p0 rfl, kyF_eq p0 p1 p2 p3 p4 p5 a c 1 p1 rfl, kyF_eq p0 p1 p2 p3 p4 p5 a c 2 p2 rfl,
    kyF_eq p0 p1 p2 p3 p4 p5 a c 3 p3 rfl, kyF_eq p0 p1 p2 p3 p4 p5 a c 4 p4 rfl, kyF_eq p0 p1 p2 p3 p4 p5 a c 5 p5 rfl,
    Nat.ble_eq_true_of_le (v6 0 (by norm_num)), cond_true, Nat.ble_eq_true_of_le (v6 1 (by norm_num)), cond_true,
    Nat.ble_eq_true_of_le (v6 2 (by norm_num)), cond_true, Nat.ble_eq_true_of_le (v6 3 (by norm_num)), cond_true,
    Nat.ble_eq_true_of_le (v6 4 (by norm_num)), cond_true] at h4
  cases i1 : Nat.beq x 1
  · rw [i1] at h4; exact Or.inr (hasL_sound h4)
  · cases i2 : Nat.beq a a0
    · rw [i1, i2] at h4; exact Or.inr (hasL_sound h4)
    · cases i3 : Nat.beq c c0
      · rw [i1, i2, i3] at h4; exact Or.inr (hasL_sound h4)
      · exact Or.inl ⟨Nat.eq_of_beq_eq_true i1, Nat.eq_of_beq_eq_true i2, Nat.eq_of_beq_eq_true i3⟩

/-- From the plain data to the coded family. -/
theorem hyD (D : Finset (Finset (Fin 8))) (V : Fin 8 → Finset (Fin 8)) (h0 : ∅ ∈ D) (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D)
    (h5 : ∀ T ∈ D, T.card ≤ 5) (hV : ∀ k, V k ∈ D ∧ k ∈ V k ∧ ∀ T ∈ D, k ∈ T → V k ⊆ T) (v : List ℕ) (hl : v.length = 8)
    (hv : ∀ i : Fin 8, gd v i = ec (Equiv.refl _) (V i)) : Hy (bf D (Equiv.refl _)) v := by
  set e : Equiv.Perm (Fin 8) := Equiv.refl _ with he
  have bD (s : ℕ) : bf D e s = true ↔ ed e s ∈ D := by simp [bf]
  have get (k : ℕ) (x : ℕ) (h : v[k]? = some x) : ∃ i : Fin 8, (i : ℕ) = k ∧ x = ec e (V i) := by
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨⟨k, by omega⟩, rfl, ?_⟩
    rw [← hv, gd, List.getD_eq_getElem?_getD, h]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bD]; have : ed e 0 = ∅ := by simp [ed, d0]
    rwa [this]
  · intro s _ t _ h1 h2; rw [bD] at *; rw [ed_and]; exact hD _ h1 _ h2
  · intro s hs h; rw [bD] at h; have := h5 _ h; rwa [← pop_ec e, ec_ed e hs] at this
  · intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨i, _, rfl⟩ := get k x hk
    exact ⟨ec_lt _ _, by rw [bD, ed_ec]; exact (hV i).1⟩
  · intro s hs h k x hx hb
    obtain ⟨i, rfl, rfl⟩ := get k x hx
    rw [bD] at h
    have := ec_and e ((hV i).2.2 _ h ((mem_ed e s i).mpr hb)); rwa [ec_ed e hs] at this

theorem entry (C : (Fin 8 → Finset (Fin 8)) → Prop) (x a0 c0 p0 p1 p2 p3 p4 p5 : ℕ) (Ts : List (List Ent))
    (hc : covF x a0 c0 p0 p1 p2 p3 p4 p5 Ts = true) (hT : ∀ T ∈ Ts, okT [p0, p1, p2, p3, p4, p5] T = true)
    (hC : ∀ V, C V → ec (Equiv.refl _) (V 0) = p0 ∧ ec (Equiv.refl _) (V 1) = p1 ∧ ec (Equiv.refl _) (V 2) = p2 ∧
      ec (Equiv.refl _) (V 3) = p3 ∧ ec (Equiv.refl _) (V 4) = p4 ∧ ec (Equiv.refl _) (V 5) = p5 ∧
      ¬(x = 1 ∧ ec (Equiv.refl _) (V 6) = a0 ∧ ec (Equiv.refl _) (V 7) = c0)) : Stm C := by
  intro D V h0 hD h5 hV h67 hm hCV
  obtain ⟨e0, e1, e2, e3, e4, e5, hx⟩ := hC V hCV
  set e : Equiv.Perm (Fin 8) := Equiv.refl _ with he
  obtain ⟨a, ha⟩ : ∃ a, a = ec e (V 6) := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = ec e (V 7) := ⟨_, rfl⟩
  have hv : ∀ i : Fin 8, gd [p0, p1, p2, p3, p4, p5, a, c] i = ec e (V i) := by
    intro i
    fin_cases i
    exacts [e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, ha, hc']
  have hy := hyD D V h0 hD h5 hV _ rfl hv
  have ky' := ky_eq V _ hv
  have is8 (i : Fin 8) (s : ℕ) (hs : s = ec e (V i)) : isd s [p0, p1, p2, p3, p4, p5, a, c] 0 = true := by
    refine isd_sound _ _ 0 fun k x hk hb => hy.hm s (hs ▸ ec_lt _ _) ?_ k x hk (by simpa using hb)
    rw [hs, bf, decide_eq_true_eq, ed_ec]; exact (hV i).1
  have h1 : pre [p0, p1, p2, p3, p4, p5] a = true := by
    simp only [pre, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨?_, ?_, ?_⟩
    · have := bit_ec e (V 6) 6; rw [← ha] at this
      exact this.trans (decide_eq_true (hV 6).2.1)
    · rw [ha, pop_ec]; exact h5 _ (hV 6).1
    · refine isd_sound _ _ 0 fun k x hk hb => hy.hm a (ha ▸ ec_lt _ _) ?_ k x ?_ (by simpa using hb)
      · rw [ha, bf, decide_eq_true_eq, ed_ec]; exact (hV 6).1
      · have hl : k < [p0, p1, p2, p3, p4, p5].length := (List.getElem?_eq_some_iff.mp hk).1
        have := List.getElem?_append_left (l₂ := [a, c]) hl
        rw [hk] at this; exact this
  have h2 : vl [p0, p1, p2, p3, p4, p5] a c = true := by
    simp only [vl, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range]
    refine ⟨?_, ?_, is8 7 c hc', is8 6 a ha, ?_, ?_⟩
    · have := bit_ec e (V 7) 7; rw [← hc'] at this
      exact this.trans (decide_eq_true (hV 7).2.1)
    · rw [hc', pop_ec]; exact h5 _ (hV 7).1
    · rw [ha, hc', pop_ec, pop_ec]; exact h67
    · intro k hk
      have k1 := ky' ⟨k, by omega⟩
      have k2 := ky' ⟨k + 1, by omega⟩
      have k3 := hm ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp [Fin.le_def]) (by simp only [Fin.lt_def]; change k + 1 < 6; omega)
      exact (k1.le.trans k3).trans k2.ge
  rcases covF_sound hc (ha ▸ ec_lt _ _) (hc' ▸ ec_lt _ _) h1 h2 with ⟨i1, i2, i3⟩ | ⟨T, h3, E, h4⟩
  · exact absurd ⟨i1, ha ▸ i2, hc' ▸ i3⟩ hx
  · obtain ⟨w, hw⟩ := okT_sound (hT T h3) h4 hy
    exact of_goal D e w hw
set_option maxRecDepth 100000 in
theorem r1 : ec (Equiv.refl _) ({0} : Finset (Fin 8)) = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r2 : ec (Equiv.refl _) ({1} : Finset (Fin 8)) = 2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r4 : ec (Equiv.refl _) ({2} : Finset (Fin 8)) = 4 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r6 : ec (Equiv.refl _) ({1, 2} : Finset (Fin 8)) = 6 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r8 : ec (Equiv.refl _) ({3} : Finset (Fin 8)) = 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r10 : ec (Equiv.refl _) ({1, 3} : Finset (Fin 8)) = 10 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r18 : ec (Equiv.refl _) ({1, 4} : Finset (Fin 8)) = 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r24 : ec (Equiv.refl _) ({3, 4} : Finset (Fin 8)) = 24 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r34 : ec (Equiv.refl _) ({1, 5} : Finset (Fin 8)) = 34 := by decide +kernel
set_option maxRecDepth 100000 in
theorem r40 : ec (Equiv.refl _) ({3, 5} : Finset (Fin 8)) = 40 := by decide +kernel
set_option maxRecDepth 100000 in
def T15 : List Ent := [(64, 128, .s 143 (.w [3, 3, 3, 1, 5, 5, 5, 3]) (.w [3, 3, 3, 2, 3, 3, 2, 3])), (64, 136, .w [8, 8, 8, 1, 8, 7, 8, 7]), (64, 132, .w [6, 6, 1, 1, 6, 6, 6, 6]), (64, 206, .w [9, 8, 7, 1, 7, 8, 8, 5]), (64, 192, .w [6, 6, 6, 1, 6, 6, 1, 6]), (64, 142, .w [56, 56, 56, 7, 56, 56, 56, 48]), (64, 204, .w [56, 56, 56, 7, 56, 56, 56, 48]), (64, 135, .w [7, 7, 7, 1, 7, 7, 7, 11]), (64, 140, .w [8, 8, 6, 1, 8, 8, 8, 5]), (64, 143, .w [12, 12, 12, 2, 12, 12, 12, 9]), (64, 168, .w [7, 7, 7, 1, 7, 7, 7, 11]), (64, 172, .w [6, 6, 6, 1, 6, 6, 6, 5]), (64, 174, .w [8, 8, 8, 1, 8, 8, 8, 4]), (64, 184, .w [6, 6, 6, 1, 6, 6, 6, 5])]
set_option maxRecDepth 100000 in
theorem t15 : okT [1, 2, 4, 8, 24, 40] T15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T16 : List Ent := [(64, 188, .w [8, 8, 8, 1, 8, 8, 8, 4]), (64, 198, .w [7, 7, 7, 1, 7, 7, 7, 11]), (64, 199, .w [12, 12, 12, 2, 12, 12, 12, 9]), (64, 232, .w [6, 6, 6, 1, 6, 6, 6, 5]), (64, 236, .w [8, 8, 8, 1, 8, 8, 8, 4]), (64, 248, .w [8, 8, 8, 1, 8, 8, 8, 4]), (64, 200, .w [8, 8, 8, 1, 8, 8, 6, 5]), (64, 134, .w [48, 48, 12, 6, 49, 49, 48, 60]), (72, 136, .w [7, 7, 7, 1, 8, 8, 8, 7]), (64, 196, .w [23, 25, 25, 3, 24, 24, 5, 31]), (72, 132, .w [7, 8, 7, 1, 8, 8, 8, 5]), (68, 136, .w [8, 9, 6, 1, 8, 7, 7, 7]), (72, 168, .w [7, 8, 8, 1, 7, 6, 6, 11]), (72, 200, .w [15, 15, 15, 2, 12, 13, 12, 22]), (192, 192, .w [6, 6, 6, 1, 15, 15, 5, 1]), (72, 134, .w [16, 18, 15, 2, 14, 14, 13, 16]), (72, 135, .w [11, 7, 7, 1, 7, 7, 7, 6]), (72, 140, .w [8, 8, 7, 1, 7, 7, 7, 7]), (72, 142, .w [8, 8, 8, 1, 7, 7, 7, 6]), (72, 172, .w [8, 8, 8, 1, 7, 7, 7, 7]), (72, 174, .w [6, 9, 9, 1, 8, 8, 7, 5]), (72, 184, .w [6, 8, 8, 1, 8, 8, 7, 7]), (72, 188, .w [1, 10, 10, 1, 9, 9, 9, 4]), (72, 204, .w [8, 8, 8, 1, 7, 7, 7, 8]), (72, 206, .w [6, 9, 9, 1, 8, 8, 7, 5]), (72, 232, .w [8, 8, 8, 1, 7, 7, 7, 8]), (72, 236, .w [6, 9, 9, 1, 8, 8, 8, 5]), (72, 248, .w [6, 9, 9, 1, 8, 8, 8, 5]), (72, 143, .w [1, 9, 9, 1, 10, 10, 10, 3]), (68, 184, .w [18, 18, 12, 2, 15, 15, 13, 14]), (66, 132, .w [9, 5, 5, 1, 7, 7, 10, 10]), (68, 132, .w [9, 9, 1, 1, 8, 8, 8, 8]), (76, 204, .w [12, 11, 3, 1, 10, 10, 1, 5]), (196, 196, .w [12, 12, 2, 1, 10, 10, 3, 3]), (104, 168, .w [5, 9, 9, 1, 8, 5, 12, 5]), (104, 232, .w [14, 14, 14, 2, 12, 11, 18, 21]), (66, 140, .w [20, 13, 11, 2, 17, 17, 19, 6]), (68, 134, .w [9, 4, 5, 1, 8, 8, 9, 9]), (68, 140, .w [8, 10, 5, 1, 8, 8, 10, 3]), (68, 168, .w [9, 9, 4, 1, 7, 7, 6, 11]), (68, 188, .w [22, 22, 2, 2, 19, 19, 13, 7]), (69, 134, .w [7, 7, 7, 1, 6, 6, 11, 8])]
set_option maxRecDepth 100000 in
theorem t16 : okT [1, 2, 4, 8, 24, 40] T16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T17 : List Ent := [(70, 134, .w [8, 8, 1, 1, 7, 7, 13, 8]), (71, 135, .w [7, 7, 7, 1, 6, 6, 13, 6]), (71, 184, .w [9, 9, 9, 1, 7, 7, 6, 7]), (78, 188, .w [9, 9, 9, 1, 7, 7, 7, 5]), (88, 168, .w [7, 7, 7, 1, 6, 6, 10, 10]), (88, 172, .w [15, 15, 15, 2, 12, 12, 22, 14]), (88, 174, .w [16, 16, 16, 2, 13, 13, 23, 9]), (104, 142, .w [16, 16, 16, 2, 13, 12, 20, 13]), (104, 172, .w [15, 15, 15, 2, 13, 12, 20, 15]), (104, 174, .w [8, 8, 8, 1, 7, 6, 10, 4]), (104, 184, .w [16, 16, 16, 2, 13, 12, 20, 13]), (104, 188, .w [18, 18, 18, 2, 15, 12, 18, 8]), (104, 236, .w [16, 16, 16, 2, 13, 12, 20, 13]), (104, 248, .w [16, 16, 16, 2, 13, 12, 20, 12]), (106, 188, .w [9, 9, 9, 1, 7, 7, 8, 5]), (108, 172, .w [15, 15, 15, 2, 12, 12, 21, 14]), (110, 174, .w [9, 9, 9, 1, 7, 7, 8, 5]), (120, 174, .w [9, 9, 9, 1, 7, 7, 7, 5]), (120, 184, .w [16, 15, 15, 2, 12, 12, 20, 13]), (122, 188, .w [9, 9, 9, 1, 7, 7, 6, 5]), (198, 198, .w [16, 16, 16, 2, 13, 13, 25, 6]), (65, 134, .w [5, 9, 5, 1, 7, 7, 10, 9]), (65, 142, .w [5, 9, 8, 1, 7, 7, 8, 9]), (65, 174, .w [5, 9, 10, 1, 8, 8, 6, 6]), (66, 172, .w [9, 5, 9, 1, 8, 8, 6, 8]), (66, 188, .w [10, 5, 10, 1, 8, 8, 6, 6]), (67, 140, .w [7, 7, 6, 1, 6, 6, 12, 8]), (67, 172, .w [8, 5, 11, 1, 9, 9, 4, 8]), (67, 188, .w [7, 7, 12, 1, 9, 9, 4, 4]), (68, 135, .w [8, 8, 3, 1, 7, 7, 13, 7]), (68, 142, .w [18, 18, 11, 2, 15, 15, 17, 11]), (68, 143, .w [9, 9, 5, 1, 8, 8, 10, 4]), (68, 172, .w [27, 27, 16, 3, 22, 22, 26, 19]), (68, 174, .w [19, 19, 11, 2, 16, 16, 13, 10]), (68, 196, .w [10, 10, 2, 1, 9, 9, 4, 8]), (68, 198, .w [8, 8, 5, 1, 7, 7, 6, 11]), (68, 199, .w [19, 19, 8, 2, 16, 16, 12, 13]), (68, 204, .w [11, 11, 3, 1, 9, 9, 6, 4]), (68, 206, .w [10, 10, 5, 1, 8, 8, 6, 6]), (68, 236, .w [11, 11, 3, 1, 9, 9, 6, 4]), (69, 142, .w [8, 8, 8, 1, 7, 7, 8, 7]), (69, 174, .w [8, 8, 8, 1, 7, 7, 9, 5]), (70, 135, .w [8, 6, 6, 1, 7, 7, 7, 11]), (70, 140, .w [18, 18, 12, 2, 15, 15, 16, 11]), (70, 142, .w [8, 8, 4, 1, 7, 7, 14, 4]), (70, 143, .w [8, 6, 8, 1, 7, 7, 11, 5]), (70, 168, .w [8, 8, 6, 1, 7, 7, 5, 11])]
set_option maxRecDepth 100000 in
theorem t17 : okT [1, 2, 4, 8, 24, 40] T17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T18 : List Ent := [(70, 172, .w [19, 19, 8, 2, 16, 16, 15, 12]), (70, 174, .w [60, 21, 60, 6, 50, 50, 39, 34]), (70, 184, .w [10, 5, 8, 1, 8, 8, 6, 7]), (70, 188, .w [11, 6, 8, 1, 7, 7, 7, 6]), (70, 198, .w [9, 5, 7, 1, 8, 8, 3, 12]), (70, 199, .w [9, 4, 9, 1, 8, 8, 7, 7]), (70, 206, .w [20, 8, 19, 2, 16, 16, 14, 13]), (71, 142, .w [7, 8, 8, 1, 7, 7, 6, 9]), (71, 143, .w [8, 8, 8, 1, 7, 7, 7, 8]), (71, 172, .w [8, 8, 8, 1, 7, 7, 8, 7]), (71, 174, .w [8, 8, 8, 1, 7, 7, 8, 5]), (71, 188, .w [8, 8, 8, 1, 7, 7, 8, 5]), (71, 199, .w [8, 8, 8, 1, 7, 7, 7, 9]), (73, 134, .w [8, 7, 7, 1, 7, 7, 9, 8]), (73, 142, .w [8, 10, 5, 1, 8, 8, 9, 5]), (73, 174, .w [30, 68, 63, 6, 51, 51, 18, 33]), (74, 140, .w [12, 6, 6, 1, 10, 10, 4, 4]), (74, 172, .w [10, 5, 10, 1, 8, 8, 3, 9]), (74, 188, .w [11, 5, 11, 1, 9, 9, 3, 6]), (75, 172, .w [8, 8, 7, 1, 7, 7, 9, 7]), (75, 188, .w [8, 8, 8, 1, 7, 7, 10, 5]), (76, 134, .w [18, 18, 12, 2, 15, 15, 11, 16]), (76, 135, .w [10, 9, 5, 1, 8, 8, 4, 9]), (76, 140, .w [19, 19, 9, 2, 16, 16, 22, 5]), (76, 142, .w [10, 10, 5, 1, 8, 8, 4, 7]), (76, 143, .w [9, 9, 7, 1, 7, 7, 8, 6]), (76, 168, .w [8, 8, 6, 1, 7, 6, 7, 10]), (76, 172, .w [18, 18, 13, 2, 15, 15, 13, 14]), (76, 174, .w [9, 9, 7, 1, 7, 7, 8, 5]), (76, 184, .w [10, 10, 5, 1, 8, 8, 3, 8]), (76, 188, .w [9, 9, 7, 1, 7, 7, 8, 4]), (76, 206, .w [9, 9, 7, 1, 7, 7, 8, 4]), (76, 236, .w [9, 9, 7, 1, 7, 7, 8, 4]), (77, 142, .w [11, 11, 4, 1, 9, 9, 5, 5]), (77, 174, .w [7, 9, 9, 1, 8, 8, 7, 5]), (78, 135, .w [7, 8, 8, 1, 7, 7, 9, 6]), (78, 142, .w [18, 9, 18, 2, 15, 15, 10, 20]), (78, 143, .w [8, 8, 8, 1, 7, 7, 9, 5]), (78, 172, .w [8, 8, 8, 1, 7, 7, 7, 7]), (78, 174, .w [8, 8, 8, 1, 7, 7, 9, 5]), (78, 184, .w [8, 8, 8, 1, 7, 7, 7, 7]), (78, 206, .w [11, 11, 3, 1, 9, 9, 4, 6]), (79, 143, .w [5, 10, 10, 1, 8, 8, 9, 3]), (79, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (79, 188, .w [5, 10, 10, 1, 8, 8, 3, 7]), (89, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (90, 172, .w [8, 8, 8, 1, 7, 7, 6, 8])]
set_option maxRecDepth 100000 in
theorem t18 : okT [1, 2, 4, 8, 24, 40] T18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T19 : List Ent := [(92, 172, .w [8, 8, 8, 1, 7, 7, 6, 8]), (92, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (93, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (94, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (104, 134, .w [9, 7, 6, 1, 8, 7, 11, 4]), (104, 135, .w [17, 10, 17, 2, 15, 14, 22, 10]), (104, 140, .w [9, 9, 5, 1, 8, 7, 11, 3]), (104, 143, .w [8, 8, 7, 1, 7, 6, 10, 5]), (105, 142, .w [7, 8, 8, 1, 7, 7, 7, 9]), (105, 174, .w [14, 18, 18, 2, 15, 15, 15, 9]), (106, 172, .w [8, 8, 8, 1, 7, 7, 7, 7]), (107, 188, .w [18, 18, 18, 2, 15, 15, 12, 10]), (108, 135, .w [8, 8, 8, 1, 7, 7, 7, 8]), (108, 142, .w [8, 8, 8, 1, 7, 7, 7, 7]), (108, 143, .w [9, 9, 7, 1, 7, 7, 10, 3]), (108, 174, .w [8, 8, 8, 1, 7, 7, 8, 6]), (108, 184, .w [8, 8, 8, 1, 7, 7, 8, 7]), (108, 188, .w [8, 8, 8, 1, 7, 7, 7, 7]), (108, 236, .w [8, 8, 8, 1, 7, 7, 7, 7]), (109, 174, .w [18, 18, 18, 2, 15, 15, 11, 11]), (110, 143, .w [18, 18, 18, 2, 15, 15, 11, 11]), (110, 188, .w [18, 18, 18, 2, 15, 15, 12, 10]), (120, 135, .w [8, 8, 8, 1, 7, 7, 7, 8]), (120, 142, .w [9, 9, 8, 1, 7, 7, 7, 6]), (120, 143, .w [10, 8, 8, 1, 7, 7, 8, 5]), (120, 172, .w [8, 8, 8, 1, 7, 7, 7, 7]), (120, 188, .w [8, 8, 8, 1, 7, 7, 10, 5]), (120, 248, .w [9, 8, 8, 1, 7, 7, 7, 7]), (121, 174, .w [18, 18, 18, 2, 15, 15, 10, 12]), (124, 143, .w [11, 8, 8, 1, 7, 7, 8, 4]), (124, 174, .w [18, 18, 18, 2, 15, 15, 10, 12]), (124, 188, .w [8, 8, 8, 1, 7, 7, 8, 5]), (199, 199, .w [8, 10, 9, 1, 8, 8, 4, 6]), (204, 204, .w [18, 19, 15, 2, 15, 15, 16, 7]), (206, 206, .w [10, 10, 10, 1, 8, 8, 4, 4]), (232, 232, .w [8, 8, 8, 1, 7, 7, 10, 3]), (236, 236, .w [18, 18, 18, 2, 15, 15, 14, 7]), (248, 248, .w [11, 8, 8, 1, 7, 7, 7, 4]), (200, 200, .w [12, 132, 120, 12, 122, 122, 93, 28])]
set_option maxRecDepth 100000 in
theorem t19 : okT [1, 2, 4, 8, 24, 40] T19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c2 : covF 0 64 128 1 2 4 8 24 40 [T15, T16, T17, T18, T19] = true := by decide +kernel
theorem stm2 : Stm fun V => V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {2} ∧ V 3 = {3} ∧ V 4 = {3, 4} ∧ V 5 = {3, 5} := by
  refine entry _ _ _ _ _ _ _ _ _ _ _ c2 ?_ ?_
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    exacts [t15, t16, t17, t18, t19]
  · rintro V ⟨e0, e1, e2, e3, e4, e5⟩
    rw [e0, e1, e2, e3, e4, e5]
    exact ⟨r1, r2, r4, r8, r24, r40, fun h => absurd h.1 (by decide)⟩
set_option maxRecDepth 100000 in
def T20 : List Ent := [(64, 128, .w [7, 1, 8, 8, 8, 7, 7, 7]), (64, 130, .w [8, 1, 8, 8, 8, 8, 4, 8]), (66, 130, .w [1, 1, 9, 9, 9, 9, 9, 9]), (64, 129, .w [7, 1, 8, 8, 8, 7, 8, 6]), (64, 131, .w [6, 1, 8, 8, 7, 8, 9, 6]), (64, 162, .w [8, 1, 8, 8, 7, 6, 8, 8]), (64, 163, .w [7, 1, 8, 8, 7, 8, 7, 7]), (64, 178, .w [8, 1, 8, 8, 7, 8, 8, 6]), (64, 179, .w [8, 1, 8, 8, 8, 8, 8, 4]), (64, 186, .w [8, 1, 8, 8, 8, 8, 8, 4]), (64, 192, .w [8, 1, 8, 8, 8, 7, 7, 6]), (64, 193, .w [8, 1, 9, 9, 8, 8, 8, 1]), (64, 194, .w [9, 1, 8, 8, 7, 8, 6, 6]), (64, 195, .w [6, 1, 6, 6, 6, 6, 6, 1]), (64, 226, .w [7, 1, 8, 8, 7, 8, 7, 7]), (64, 227, .w [8, 1, 8, 8, 8, 8, 8, 4]), (64, 242, .w [8, 1, 8, 8, 8, 8, 8, 4]), (65, 130, .w [5, 1, 9, 9, 9, 9, 3, 9]), (66, 129, .w [5, 1, 9, 9, 9, 9, 9, 3]), (66, 131, .w [4, 1, 10, 9, 10, 9, 9, 3]), (66, 162, .w [6, 1, 9, 9, 9, 6, 9, 6]), (66, 163, .w [4, 1, 9, 9, 9, 9, 9, 5]), (66, 178, .w [4, 1, 9, 9, 9, 9, 9, 5]), (66, 179, .w [4, 1, 9, 9, 9, 9, 9, 3]), (66, 186, .w [4, 1, 9, 9, 9, 9, 9, 4]), (66, 194, .w [6, 1, 9, 9, 9, 9, 6, 6]), (66, 195, .w [4, 1, 9, 9, 9, 9, 9, 5]), (66, 226, .w [4, 1, 9, 9, 9, 9, 9, 5]), (66, 227, .w [4, 1, 9, 9, 9, 9, 9, 4]), (66, 242, .w [4, 1, 9, 9, 9, 9, 9, 4]), (65, 129, .w [6, 1, 8, 8, 8, 8, 8, 5]), (65, 162, .w [8, 1, 8, 8, 8, 6, 7, 8]), (65, 163, .w [7, 1, 8, 8, 7, 7, 9, 6]), (65, 178, .w [7, 1, 7, 7, 8, 8, 7, 7]), (65, 179, .w [8, 1, 8, 8, 8, 8, 6, 5]), (65, 186, .w [8, 1, 8, 8, 8, 8, 7, 4]), (65, 193, .w [6, 1, 10, 9, 10, 10, 5, 3]), (65, 195, .w [6, 1, 10, 9, 9, 9, 5, 4]), (65, 227, .w [6, 1, 11, 7, 7, 7, 9, 5]), (67, 162, .w [8, 1, 7, 7, 10, 5, 8, 7]), (67, 163, .w [8, 1, 8, 7, 7, 7, 7, 7]), (67, 178, .w [7, 1, 8, 8, 8, 8, 7, 7]), (67, 179, .w [8, 1, 8, 8, 8, 8, 7, 4]), (67, 186, .w [8, 1, 8, 8, 8, 8, 7, 4])]
set_option maxRecDepth 100000 in
theorem t20 : okT [1, 2, 6, 10, 18, 34] T20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T21 : List Ent := [(70, 186, .w [8, 1, 5, 8, 8, 11, 7, 5]), (71, 186, .w [8, 1, 8, 8, 8, 8, 7, 5]), (74, 178, .w [8, 1, 8, 6, 8, 7, 8, 7]), (74, 179, .w [9, 1, 8, 5, 8, 11, 7, 5]), (75, 178, .w [10, 1, 8, 3, 10, 10, 3, 8]), (75, 179, .w [10, 1, 9, 6, 9, 10, 3, 4]), (78, 178, .w [8, 1, 8, 7, 8, 8, 6, 7]), (78, 179, .w [9, 1, 8, 7, 8, 9, 7, 5]), (79, 179, .w [9, 1, 8, 8, 9, 8, 5, 5]), (82, 162, .w [9, 1, 7, 7, 6, 6, 8, 8]), (82, 163, .w [8, 1, 8, 7, 6, 8, 8, 7]), (83, 163, .w [8, 1, 8, 8, 8, 8, 7, 7]), (90, 163, .w [10, 1, 8, 10, 10, 3, 8, 3]), (98, 131, .w [8, 1, 7, 7, 10, 5, 7, 8]), (98, 162, .w [11, 1, 10, 10, 10, 2, 5, 4]), (98, 163, .w [7, 1, 7, 7, 7, 7, 11, 6]), (98, 178, .w [9, 1, 8, 7, 7, 6, 8, 7]), (98, 179, .w [8, 1, 8, 8, 11, 5, 7, 6]), (98, 186, .w [9, 1, 8, 8, 9, 6, 8, 4]), (98, 226, .w [10, 1, 9, 9, 9, 4, 6, 5]), (98, 227, .w [10, 1, 8, 8, 8, 6, 8, 4]), (98, 242, .w [9, 1, 8, 8, 10, 5, 7, 5]), (99, 163, .w [7, 1, 7, 8, 7, 7, 13, 3]), (99, 178, .w [9, 1, 8, 9, 10, 6, 3, 7]), (99, 179, .w [9, 1, 8, 9, 6, 11, 5, 4]), (99, 186, .w [9, 1, 8, 9, 9, 9, 5, 3]), (99, 227, .w [9, 1, 8, 8, 8, 8, 4, 8]), (102, 186, .w [9, 1, 8, 8, 9, 8, 7, 5]), (103, 186, .w [9, 1, 8, 8, 8, 8, 5, 5]), (106, 178, .w [9, 1, 8, 8, 8, 7, 6, 6]), (106, 179, .w [9, 1, 8, 8, 8, 8, 7, 4]), (110, 179, .w [8, 1, 8, 8, 8, 10, 5, 5]), (114, 163, .w [9, 1, 8, 9, 10, 6, 7, 3]), (114, 178, .w [9, 1, 7, 7, 7, 6, 6, 10]), (114, 179, .w [11, 1, 8, 8, 6, 8, 6, 3]), (114, 186, .w [10, 1, 8, 9, 7, 8, 7, 4]), (114, 242, .w [9, 1, 8, 9, 8, 8, 7, 3]), (115, 179, .w [9, 1, 8, 8, 8, 8, 8, 4]), (115, 186, .w [9, 1, 8, 9, 9, 9, 5, 3]), (118, 186, .w [5, 1, 8, 11, 8, 11, 7, 4]), (122, 186, .w [8, 1, 8, 8, 8, 8, 9, 3]), (193, 193, .w [9, 1, 9, 9, 9, 9, 3, 3]), (194, 194, .w [1, 1, 8, 8, 8, 8, 17, 1]), (195, 195, .w [9, 1, 9, 9, 9, 9, 3, 3]), (226, 226, .w [12, 1, 9, 10, 9, 4, 4, 4]), (227, 227, .w [9, 1, 9, 9, 9, 9, 3, 3]), (242, 242, .w [9, 1, 9, 9, 9, 9, 3, 3])]
set_option maxRecDepth 100000 in
theorem t21 : okT [1, 2, 6, 10, 18, 34] T21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def T22 : List Ent := [(65, 131, .w [2, 2, 24, 24, 24, 24, 3, 4]), (67, 131, .w [1, 1, 11, 11, 11, 11, 3, 4]), (67, 195, .w [1, 1, 12, 12, 12, 12, 3, 1]), (67, 227, .w [1, 1, 12, 12, 12, 12, 3, 1]), (107, 179, .w [1, 1, 11, 11, 11, 11, 4, 3]), (122, 179, .w [1, 1, 11, 11, 11, 11, 5, 3]), (192, 192, .w [1, 1, 12, 12, 12, 12, 1, 1])]
set_option maxRecDepth 100000 in
theorem t22 : okT [1, 2, 6, 10, 18, 34] T22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3 : covF 0 64 128 1 2 6 10 18 34 [T20, T21, T22] = true := by decide +kernel
theorem stm3 : Stm fun V => V 0 = {0} ∧ V 1 = {1} ∧ V 2 = {1, 2} ∧ V 3 = {1, 3} ∧ V 4 = {1, 4} ∧ V 5 = {1, 5} := by
  refine entry _ _ _ _ _ _ _ _ _ _ _ c3 ?_ ?_
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    exacts [t20, t21, t22]
  · rintro V ⟨e0, e1, e2, e3, e4, e5⟩
    rw [e0, e1, e2, e3, e4, e5]
    exact ⟨r1, r2, r6, r10, r18, r34, fun h => absurd h.1 (by decide)⟩

end OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3 :=
  fun D V a b c d e f h => h.elim (OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3.stm2 D V a b c d e f) (OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3.stm3 D V a b c d e f)
