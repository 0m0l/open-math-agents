import OMAStatements.S_reversible_3_states_fewer_600

/-!
A 3-state, 576-symbol (hence 599-symbol) deterministic reversible Turing machine
with undecidable halting problem on valid finite configurations.

 mathematical overview:
1. Kenichi Morita (2015; Theory of Reversible Computing, Springer, 2017, Section 7.3.6,
   Table 7.6) constructed the 32-state, 3-symbol universal reversible Turing machine URTM(32,3)
   simulating any cyclic tag system with halting (CTSH).
2. Tetsuo Yokoyama (arXiv:2611.00153, 2026; formalized in yokoyama-lab/small-machine-zoo)
   converted dropHalt(URTM(32,3)) via mirroring, single-pass one-way-updating conversion
   (Conv1W), and pruned 3-state counter conversion (Conv3P / Conv3S) into a 3-state,
   600-symbol deterministic reversible Turing machine T3 with 1572 rules.
3. Alphabet pruning from 600 to 576 symbols:
   In the mirrored one-way-updating machine W = Conv1W.conv TR Sy.s0 ss qmR RlR GlR,
   the six marker symbols VSym.mk p s for p in {q3, q10, q18} (Morita's states case_y_3,
   copy_y_1, copy_n_1, which only read blank s0) and s in {s1, s2} (y, n) are neither read
   nor written by any non-sweep rule and never appear on any encoded initial tape E600 C w.
   Each of these 6 dead symbols contributes 1 + 3 = 4 symbols (CSym.pl x and CSym.ct x k for
   k = 1, 2, 3) to T3, forming a 24-symbol island closed under no incoming transitions from
   the remaining 576 symbols. Numbering the 576 active symbols as 0 .. 575 (with blank
   CSym.pl VSym.bl mapped to 0 and all initial configuration symbols in 0 .. 6) and filtering
   the numbered rule table to rules reading symbols < 576 produces a 3-state, 576-symbol
   deterministic reversible machine T_576 satisfying Size T_576 3 599 and identical halting
   behavior on all tapes over 0 .. 575.
4. Undecidability:
   Using Mathlib's Turing.ToPartrec and PartrecToTM2 -> TM2to1 -> TM1to0 translation, we fix a
   single universal deterministic quintuple machine tblU' whose halting on primitive-recursive
   inputs zidU x is equivalent to ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom, and push
   it through the verified simulation chain Spec -> L0 zipper -> 2-register machine (TRM) ->
   2-tag system -> CTSH -> T3 -> T_576, reducing ComputablePred.halting_problem 0 to halting of
   T_576 on Valid 3 599 inputs.

Portions adapted from yokoyama-lab/small-machine-zoo under the MIT License:

MIT License
Copyright (c) 2026 Tetsuo Yokoyama / yokoyama-lab

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace URTM

inductive Dir where
  | L
  | Z
  | R
  deriving DecidableEq, Inhabited

structure Quint where
  p : Nat
  s : Nat
  t : Nat
  d : Dir
  q : Nat
  deriving DecidableEq, Inhabited

end URTM

namespace URTM.KState

open URTM (Dir)

inductive Tgt (Q P : Type) where
  | go (q : Q)
  | halt (h : P)
  deriving DecidableEq

def Tgt.isGo {Q P : Type} : Tgt Q P → Bool
  | .go _ => true
  | .halt _ => false

structure Rule (Q P S : Type) where
  p : Q
  s : S
  t : S
  d : Dir
  q : Tgt Q P
  deriving DecidableEq

abbrev Machine (Q P S : Type) := List (Rule Q P S)

variable {Q P S : Type}

def Deterministic (T : Machine Q P S) : Prop :=
  ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → r₁.p = r₂.p → r₁.s ≠ r₂.s

def Reversible (T : Machine Q P S) : Prop :=
  ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → r₁.q = r₂.q → r₁.d = r₂.d ∧ r₁.t ≠ r₂.t

def ZeroShiftHalts (T : Machine Q P S) : Prop :=
  ∀ r ∈ T, r.d = .Z → r.q.isGo = false

instance [DecidableEq Q] [DecidableEq P] [DecidableEq S] (T : Machine Q P S) :
    Decidable (Deterministic T) := by unfold Deterministic; infer_instance
instance [DecidableEq Q] [DecidableEq P] [DecidableEq S] (T : Machine Q P S) :
    Decidable (Reversible T) := by unfold Reversible; infer_instance
instance (T : Machine Q P S) : Decidable (ZeroShiftHalts T) := by
  unfold ZeroShiftHalts; infer_instance

theorem go_dir_LR {T : Machine Q P S} (hW : ZeroShiftHalts T) {r : Rule Q P S} (hr : r ∈ T)
    (hq : r.q.isGo = true) : r.d = .L ∨ r.d = .R := by
  cases hd : r.d with
  | L => exact .inl rfl
  | R => exact .inr rfl
  | Z => have := hW r hr hd; rw [hq] at this; cases this

def mv : Dir → Int
  | .L => -1
  | .Z => 0
  | .R => 1

def opp : Dir → Dir
  | .L => .R
  | .R => .L
  | .Z => .Z

theorem opp_inj {d e : Dir} (h : opp d = opp e) : d = e := by
  cases d <;> cases e <;> first | rfl | cases h

structure Cfg (Q P S : Type) where
  st : Tgt Q P
  pos : Int
  tape : Int → S

def upd {α : Type} (f : Int → α) (i : Int) (v : α) : Int → α :=
  fun j => if j = i then v else f j

def fire (r : Rule Q P S) (c : Cfg Q P S) : Cfg Q P S :=
  { st := r.q, pos := c.pos + mv r.d, tape := upd c.tape c.pos r.t }

def Step (T : Machine Q P S) (c c' : Cfg Q P S) : Prop :=
  ∃ r ∈ T, c.st = .go r.p ∧ c.tape c.pos = r.s ∧ c' = fire r c

inductive StepN (T : Machine Q P S) : Nat → Cfg Q P S → Cfg Q P S → Prop
  | refl (c : Cfg Q P S) : StepN T 0 c c
  | cons {n : Nat} {c c' c'' : Cfg Q P S} : Step T c c' → StepN T n c' c'' → StepN T (n + 1) c c''

def Halted (T : Machine Q P S) (c : Cfg Q P S) : Prop :=
  ∀ c', ¬ Step T c c'

def HaltsIn (T : Machine Q P S) (n : Nat) (c e : Cfg Q P S) : Prop :=
  StepN T n c e ∧ Halted T e

theorem StepN.trans {T : Machine Q P S} {n m : Nat} {a b c : Cfg Q P S}
    (h₁ : StepN T n a b) (h₂ : StepN T m b c) : StepN T (n + m) a c := by
  induction h₁ with
  | refl => simpa using h₂
  | cons h _ ih =>
    have := StepN.cons h (ih h₂)
    rwa [show ∀ k l : Nat, k + 1 + l = k + l + 1 from fun k l => by omega]

theorem StepN.first {T : Machine Q P S} {k : Nat} {a b : Cfg Q P S} (h : StepN T k a b)
    (hk : 1 ≤ k) : ∃ x, Step T a x := by
  cases h with
  | refl => omega
  | cons h₁ _ => exact ⟨_, h₁⟩

theorem StepN.single {T : Machine Q P S} {a b : Cfg Q P S} (h : Step T a b) : StepN T 1 a b :=
  StepN.cons h (StepN.refl b)

theorem step_func {T : Machine Q P S} (hD : Deterministic T) {c c₁ c₂ : Cfg Q P S}
    (h₁ : Step T c c₁) (h₂ : Step T c c₂) : c₁ = c₂ := by
  obtain ⟨r₁, hr₁, hst₁, hs₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, hst₂, hs₂, rfl⟩ := h₂
  by_cases h : r₁ = r₂
  · subst h; rfl
  · rw [hst₁] at hst₂
    injection hst₂ with hp
    exact absurd (hs₁.symm.trans hs₂) (hD r₁ hr₁ r₂ hr₂ h hp)

theorem stepN_prefix {T : Machine Q P S} (hD : Deterministic T) :
    ∀ {k n : Nat} {a b e : Cfg Q P S}, StepN T n a b → Halted T b → StepN T k a e →
      k ≤ n ∧ StepN T (n - k) e b := by
  intro k
  induction k with
  | zero =>
    intro n a b e hab _ hae
    cases hae
    exact ⟨Nat.zero_le _, by simpa using hab⟩
  | succ k ih =>
    intro n a b e hab hb hae
    cases hae with
    | cons h₁ h₂ =>
      cases hab with
      | refl => exact absurd h₁ (hb _)
      | cons h₃ h₄ =>
        have := step_func hD h₁ h₃
        subst this
        obtain ⟨hk, hr⟩ := ih h₄ hb h₂
        refine ⟨by omega, ?_⟩
        rwa [show ∀ x y : Nat, x + 1 - (y + 1) = x - y from fun x y => by omega]

theorem stepN_from_halted {T : Machine Q P S} {n : Nat} {a e : Cfg Q P S}
    (ha : Halted T a) (h : StepN T n a e) : n = 0 ∧ e = a := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | cons h₁ _ => exact absurd h₁ (ha _)

theorem exists_step_of_not_halted {T : Machine Q P S} {c : Cfg Q P S} (h : ¬ Halted T c) :
    ∃ c', Step T c c' :=
  Classical.byContradiction fun h' => h fun c' hc => h' ⟨c', hc⟩

section Multi
variable {Q' P' S' : Type} {T : Machine Q P S} {T' : Machine Q' P' S'}
  (E : Cfg Q P S → Cfg Q' P' S') (cost : Cfg Q P S → Nat)

theorem haltsIn_of_sim (ok : Cfg Q P S → Prop) (hpos : ∀ c, 1 ≤ cost c)
    (hsim : ∀ {c c' n cf}, Step T c c' → HaltsIn T n c' cf → ok cf → StepN T' (cost c') (E c) (E c'))
    (hhalt : ∀ {c}, Halted T c → ok c → Halted T' (E c)) :
    ∀ {n c cf}, HaltsIn T n c cf → ok cf → ∃ N, n ≤ N ∧ HaltsIn T' N (E c) (E cf) := by
  intro n
  induction n with
  | zero => intro c cf ⟨h, hH⟩ hf; cases h; exact ⟨0, Nat.le_refl _, .refl _, hhalt hH hf⟩
  | succ n ih =>
    intro c cf ⟨h, hH⟩ hf
    cases h with
    | cons h₁ h₂ =>
      rename_i c₁
      obtain ⟨N, hN, hs, hH'⟩ := ih ⟨h₂, hH⟩ hf
      exact ⟨_, by have := hpos c₁; omega, (hsim h₁ ⟨h₂, hH⟩ hf).trans hs, hH'⟩

theorem haltsIn_rev_of_sim (Inv : Cfg Q P S → Prop) (hD' : Deterministic T') (hpos : ∀ c, 1 ≤ cost c)
    (hInv : ∀ {c c'}, Inv c → Step T c c' → Inv c')
    (hsim : ∀ {c c'}, Inv c → Step T c c' → StepN T' (cost c') (E c) (E c'))
    (hhalt : ∀ {c}, Inv c → Halted T c → Halted T' (E c)) :
    ∀ (N : Nat) {c e}, Inv c → HaltsIn T' N (E c) e → ∃ n cf, HaltsIn T n c cf ∧ e = E cf := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro c e hI ⟨hs, hH⟩
    by_cases hc : Halted T c
    · obtain ⟨rfl, rfl⟩ := stepN_from_halted (hhalt hI hc) hs
      exact ⟨0, c, ⟨.refl _, hc⟩, rfl⟩
    · obtain ⟨c₁, h₁⟩ := exists_step_of_not_halted hc
      obtain ⟨hk, hrest⟩ := stepN_prefix hD' hs hH (hsim hI h₁)
      have := hpos c₁
      obtain ⟨n, cf, ⟨hn, hcf⟩, rfl⟩ := ih (N - cost c₁) (by omega) (hInv hI h₁) ⟨hrest, hH⟩
      exact ⟨n + 1, cf, ⟨.cons h₁ hn, hcf⟩, rfl⟩

theorem diverges_iff_of {c : Cfg Q P S} {c' : Cfg Q' P' S'}
    (fwd : ∀ n cf, HaltsIn T n c cf → ∃ N e, HaltsIn T' N c' e)
    (bwd : ∀ N e, HaltsIn T' N c' e → ∃ n cf, HaltsIn T n c cf) :
    (∀ n cf, ¬ HaltsIn T n c cf) ↔ (∀ N e, ¬ HaltsIn T' N c' e) :=
  ⟨fun h N e he => let ⟨n, cf, hn⟩ := bwd N e he; h n cf hn,
   fun h n cf hn => let ⟨N, e, hN⟩ := fwd n cf hn; h N e hN⟩

end Multi

section Dir
variable [DecidableEq Q] [DecidableEq P]

def dir (T : Machine Q P S) (q : Q) : Dir :=
  if ∃ r ∈ T, r.q = .go q ∧ r.d = .L then .L else .R

theorem dir_cases (T : Machine Q P S) (q : Q) : dir T q = .L ∨ dir T q = .R := by
  unfold dir; split
  · exact .inl rfl
  · exact .inr rfl

theorem dir_eq {T : Machine Q P S} (hW : ZeroShiftHalts T) (hR : Reversible T)
    {r : Rule Q P S} (hr : r ∈ T) {q : Q} (hq : r.q = .go q) : dir T q = r.d := by
  unfold dir
  split
  · rename_i h
    obtain ⟨r', hr', hq', hd'⟩ := h
    by_cases e : r = r'
    · subst e; exact hd'.symm
    · rw [(hR r hr r' hr' e (hq.trans hq'.symm)).1, hd']
  · rename_i h
    cases hd : r.d with
    | L => exact absurd ⟨r, hr, hq, hd⟩ h
    | Z => have := hW r hr hd; simp [hq, Tgt.isGo] at this
    | R => rfl

end Dir

theorem mv_opp {d : Dir} : mv (opp d) = - mv d := by cases d <;> rfl
end URTM.KState

namespace URTM.CTSH

inductive Ch where
  | Y
  | N
  deriving DecidableEq

abbrev CTSH := List (List Ch)

def CTSH.k (C : CTSH) : Nat := C.length + 1

def prod (C : CTSH) (m : Nat) : List Ch :=
  match m with
  | 0 => []
  | m + 1 => C.getD m []

abbrev ID := List Ch × Nat

inductive CStep (C : CTSH) : ID → ID → Prop
  | y {v : List Ch} {m : Nat} : m ≠ 0 → m < C.k → CStep C (.Y :: v, m) (v ++ prod C m, (m + 1) % C.k)
  | n {v : List Ch} {m : Nat} : m < C.k → CStep C (.N :: v, m) (v, (m + 1) % C.k)

def Halting (C : CTSH) (s : ID) : Prop :=
  s.2 < C.k ∧ ((∃ v, s.1 = .Y :: v ∧ s.2 = 0) ∨ s.1 = [])

inductive CStepN (C : CTSH) : Nat → ID → ID → Prop
  | refl (s : ID) : CStepN C 0 s s
  | cons {n : Nat} {s s' s'' : ID} : CStep C s s' → CStepN C n s' s'' → CStepN C (n + 1) s s''

def CHaltsIn (C : CTSH) (n : Nat) (s f : ID) : Prop :=
  CStepN C n s f ∧ Halting C f

theorem CStep.phase_lt {C : CTSH} {s s' : ID} (h : CStep C s s') : s'.2 < C.k := by
  cases h <;> exact Nat.mod_lt _ (by simp [CTSH.k])

theorem halting_iff_noStep (C : CTSH) (v : List Ch) (m : Nat) (hm : m < C.k) :
    Halting C (v, m) ↔ ∀ s', ¬ CStep C (v, m) s' := by
  constructor
  · rintro ⟨_, ⟨v', hv, h0⟩ | hv⟩ s' hs
    · simp only at hv h0; subst hv; subst h0
      cases hs with
      | y h _ => exact h rfl
    · simp only at hv; subst hv; cases hs
  · intro h
    refine ⟨hm, ?_⟩
    match v with
    | [] => exact .inr rfl
    | .N :: v => exact absurd (CStep.n hm) (h _)
    | .Y :: v =>
      by_cases h0 : m = 0
      · exact .inl ⟨v, rfl, h0⟩
      · exact absurd (CStep.y h0 hm) (h _)

theorem cstep_func {C : CTSH} {s a b : ID} (ha : CStep C s a) (hb : CStep C s b) : a = b := by
  cases ha <;> cases hb <;> rfl

theorem CStepN.phase_lt {C : CTSH} {n : Nat} {s f : ID} (h : CStepN C n s f) (hs : s.2 < C.k) :
    f.2 < C.k := by
  induction h with
  | refl => exact hs
  | cons h₁ _ ih => exact ih h₁.phase_lt

theorem run_of_not_halts {C : CTSH} {s : ID} (hs : s.2 < C.k)
    (hn : ∀ n f, ¬ CHaltsIn C n s f) : ∀ n, ∃ f, CStepN C n s f := by
  intro n
  induction n generalizing s with
  | zero => exact ⟨s, .refl s⟩
  | succ n ih =>
    have hnh : ¬ Halting C s := fun h => hn 0 s ⟨.refl s, h⟩
    obtain ⟨v, m⟩ := s
    have : ∃ s', CStep C (v, m) s' := by
      rw [halting_iff_noStep C v m hs] at hnh
      exact Classical.byContradiction fun h' => hnh fun s' hs' => h' ⟨s', hs'⟩
    obtain ⟨s', hs'⟩ := this
    obtain ⟨f, hf⟩ := ih (s := s') hs'.phase_lt (fun k f h => hn (k + 1) f ⟨.cons hs' h.1, h.2⟩)
    exact ⟨f, .cons hs' hf⟩

def step? (C : CTSH) : ID → Option ID
  | (.Y :: v, m) => if m = 0 then none else some (v ++ prod C m, (m + 1) % C.k)
  | (.N :: v, m) => some (v, (m + 1) % C.k)
  | ([], _) => none

def run (C : CTSH) : Nat → ID → ID × Bool
  | 0, s => (s, false)
  | fuel + 1, s => match step? C s with
    | none => (s, true)
    | some s' => run C fuel s'

theorem step?_sound {C : CTSH} {s s' : ID} (hs : s.2 < C.k) (h : step? C s = some s') :
    CStep C s s' := by
  obtain ⟨v, m⟩ := s
  match v, h with
  | .Y :: v, h =>
    simp only [step?] at h
    split at h
    · cases h
    · cases h; exact CStep.y (by assumption) hs
  | .N :: v, h => simp only [step?, Option.some.injEq] at h; subst h; exact CStep.n hs

theorem step?_none {C : CTSH} {s : ID} (hs : s.2 < C.k) (h : step? C s = none) : Halting C s := by
  obtain ⟨v, m⟩ := s
  refine ⟨hs, ?_⟩
  match v, h with
  | [], _ => exact .inr rfl
  | .Y :: v, h =>
    simp only [step?] at h
    split at h
    · exact .inl ⟨v, rfl, by assumption⟩
    · cases h
  | .N :: v, h => simp [step?] at h

theorem run_sound {C : CTSH} : ∀ (fuel : Nat) {s f : ID}, s.2 < C.k →
    run C fuel s = (f, true) → ∃ n, CHaltsIn C n s f
  | 0, _, _, _, h => by simp [run] at h
  | fuel + 1, s, f, hs, h => by
    simp only [run] at h
    split at h
    · rename_i hn
      cases h
      exact ⟨0, .refl _, step?_none hs hn⟩
    · rename_i s' hs'
      have hst := step?_sound hs hs'
      obtain ⟨n, h₁, h₂⟩ := run_sound fuel hst.phase_lt h
      exact ⟨n + 1, .cons hst h₁, h₂⟩

end URTM.CTSH

namespace URTM.CTSH.Sim

open URTM URTM.KState URTM.CTSH

section Tape
variable {St Ps Sy : Type} (bk : Sy)

def tp (L : List Sy) : Int → Sy
  | .ofNat i => L.getD i bk
  | .negSucc _ => bk

def zc (q : Tgt St Ps) (l : List Sy) (h : Sy) (r : List Sy) : Cfg St Ps Sy :=
  { st := q, pos := l.length, tape := tp bk (l.reverse ++ h :: r) }

def zr (q : Tgt St Ps) (l : List Sy) : List Sy → Cfg St Ps Sy
  | h :: r => zc bk q l h r
  | [] => zc bk q l bk []

def zl (q : Tgt St Ps) : List Sy → List Sy → Cfg St Ps Sy
  | h :: l, r => zc bk q l h r
  | [], r => zc bk q [] bk r

end Tape

section Zip
variable {St Ps Sy : Type} {bk : Sy}

theorem tp_ofNat (L : List Sy) (i : Nat) : tp bk L (i : Int) = L.getD i bk := rfl

theorem tp_trail (L : List Sy) : tp bk (L ++ [bk]) = tp bk L := by
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    simp only [tp, List.getD_eq_getElem?_getD]
    by_cases h : j < L.length
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := L) (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, j - L.length = t := ⟨_, rfl⟩
      rw [ht]; cases t <;> rfl

theorem zc_trail (q : Tgt St Ps) (l : List Sy) (h : Sy) (r : List Sy) :
    zc bk q l h (r ++ [bk]) = zc bk q l h r := by
  simp only [zc]
  rw [show l.reverse ++ h :: (r ++ [bk]) = (l.reverse ++ h :: r) ++ [bk] by simp, tp_trail]

theorem zl_trail (q : Tgt St Ps) (L r : List Sy) : zl bk q L (r ++ [bk]) = zl bk q L r := by
  cases L <;> simp only [zl, zc_trail]

theorem zc_nil (q : Tgt St Ps) (l : List Sy) (h : Sy) : zc bk q l h [] = zc bk q l h [bk] :=
  (zc_trail q l h []).symm

theorem zr_eq (q : Tgt St Ps) (A V : List Sy) :
    zr bk q A.reverse V = { st := q, pos := A.length, tape := tp bk (A ++ V) } := by
  cases V with
  | nil => simp only [zr, zc, List.reverse_reverse, List.length_reverse, tp_trail, List.append_nil]
  | cons h r => simp only [zr, zc, List.reverse_reverse, List.length_reverse]

theorem tp_at (A r : List Sy) (h : Sy) : tp bk (A ++ h :: r) (A.length : Int) = h := by
  rw [tp_ofNat]; simp

theorem tp_upd (A B : List Sy) (x t : Sy) :
    upd (tp bk (A ++ x :: B)) (A.length : Int) t = tp bk (A ++ t :: B) := by
  funext i
  unfold upd
  cases i with
  | negSucc k => simp [tp]
  | ofNat j =>
    by_cases hn : j = A.length
    · subst hn; rw [if_pos (by simp)]; exact (tp_at A B t).symm
    · rw [if_neg (by intro e; simp only [Int.ofNat_eq_natCast] at e; omega)]
      simp only [tp, List.getD_eq_getElem?_getD]
      by_cases hl : j < A.length
      · rw [List.getElem?_append_left hl, List.getElem?_append_left hl]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨t', ht⟩ : ∃ t', j - A.length = t' + 1 := ⟨j - A.length - 1, by omega⟩
        rw [ht]; rfl

theorem zc_read (q : Tgt St Ps) (l : List Sy) (h : Sy) (r : List Sy) :
    (zc bk q l h r).tape (zc bk q l h r).pos = h := by
  simp only [zc]
  rw [show (l.length : Int) = (l.reverse.length : Int) by simp]
  exact tp_at _ _ _

variable {T : Machine St Ps Sy}

theorem stepR {p : St} {h t : Sy} {q : Tgt St Ps} (hr : ⟨p, h, t, .R, q⟩ ∈ T)
    (l : List Sy) (y : Sy) (r : List Sy) :
    Step T (zc bk (.go p) l h (y :: r)) (zc bk q (t :: l) y r) := by
  refine ⟨_, hr, rfl, zc_read _ _ _ _, ?_⟩
  simp only [fire, zc, mv]
  congr 1
  rw [show (l.length : Int) = (l.reverse.length : Int) by simp, tp_upd]; simp

theorem stepL {p : St} {h t : Sy} {q : Tgt St Ps} (hr : ⟨p, h, t, .L, q⟩ ∈ T)
    (y : Sy) (l : List Sy) (r : List Sy) :
    Step T (zc bk (.go p) (y :: l) h r) (zc bk q l y (t :: r)) := by
  refine ⟨_, hr, rfl, zc_read _ _ _ _, ?_⟩
  simp only [fire, zc, mv]
  congr 1
  · simp
  · rw [show ((y :: l).length : Int) = ((y :: l).reverse.length : Int) by simp, tp_upd]; simp

theorem stepZ {p : St} {h t : Sy} {q : Tgt St Ps} (hr : ⟨p, h, t, .Z, q⟩ ∈ T)
    (l : List Sy) (r : List Sy) :
    Step T (zc bk (.go p) l h r) (zc bk q l t r) := by
  refine ⟨_, hr, rfl, zc_read _ _ _ _, ?_⟩
  simp only [fire, zc, mv]
  congr 1
  rw [show (l.length : Int) = (l.reverse.length : Int) by simp, tp_upd]

theorem stepR' {p : St} {h t : Sy} {q : Tgt St Ps} (hr : ⟨p, h, t, .R, q⟩ ∈ T)
    (l : List Sy) (R : List Sy) :
    Step T (zc bk (.go p) l h R) (zr bk q (t :: l) R) := by
  cases R with
  | nil => rw [zc_nil]; exact stepR hr l bk []
  | cons y r => exact stepR hr l y r

theorem stepL' {p : St} {h t : Sy} {q : Tgt St Ps} (hr : ⟨p, h, t, .L, q⟩ ∈ T)
    {L : List Sy} (hL : L ≠ []) (r : List Sy) :
    Step T (zc bk (.go p) L h r) (zl bk q L (t :: r)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons y l => exact stepL hr y l r

variable (T) in

def Reach (a b : Cfg St Ps Sy) : Prop := ∃ n, StepN T n a b

variable (T) in

def Reach1 (a b : Cfg St Ps Sy) : Prop := ∃ n, StepN T (n + 1) a b

theorem Reach.refl (a : Cfg St Ps Sy) : Reach T a a := ⟨0, .refl a⟩

theorem Reach.trans {a b c : Cfg St Ps Sy} (h₁ : Reach T a b) (h₂ : Reach T b c) : Reach T a c :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨_, h₁.trans h₂⟩

theorem Reach.step {a b : Cfg St Ps Sy} (h : Step T a b) : Reach T a b := ⟨1, .single h⟩

theorem Reach.of_eq {a b : Cfg St Ps Sy} (h : a = b) : Reach T a b := h ▸ Reach.refl a

theorem Reach1.trans {a b c : Cfg St Ps Sy} (h₁ : Reach1 T a b) (h₂ : Reach T b c) :
    Reach1 T a c := by
  obtain ⟨n, h₁⟩ := h₁; obtain ⟨k, h₂⟩ := h₂
  exact ⟨n + k, by have := h₁.trans h₂; rwa [show n + 1 + k = n + k + 1 by omega] at this⟩

theorem Reach1.of_step {a b c : Cfg St Ps Sy} (h₁ : Step T a b) (h₂ : Reach T b c) :
    Reach1 T a c :=
  let ⟨k, h₂⟩ := h₂; ⟨k, by have := (StepN.single h₁).trans h₂; rwa [Nat.add_comm] at this⟩

theorem Reach1.reach {a b : Cfg St Ps Sy} (h : Reach1 T a b) : Reach T a b :=
  let ⟨n, h⟩ := h; ⟨n + 1, h⟩

theorem sweepRg {q : St} (g : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, g x, .R, .go q⟩ : Rule St Ps Sy) ∈ T) (l : List Sy) (z : Sy) (r : List Sy) :
    Reach T (zr bk (.go q) l (X ++ z :: r)) (zc bk (.go q) ((X.map g).reverse ++ l) z r) := by
  induction X generalizing l with
  | nil => exact Reach.refl _
  | cons x X ih =>
    have h1 := stepR' (bk := bk) (hX x (List.mem_cons_self ..)) l (X ++ z :: r)
    have h2 := ih (fun y hy => hX y (List.mem_cons_of_mem _ hy)) (g x :: l)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact (Reach.step h1).trans h2

theorem sweepLg {q : St} (g : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, g x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach T (zl bk (.go q) (X ++ z :: l) r) (zc bk (.go q) l z ((X.map g).reverse ++ r)) := by
  induction X generalizing r with
  | nil => exact Reach.refl _
  | cons x X ih =>
    have h1 := stepL' (bk := bk) (hX x (List.mem_cons_self ..)) (L := X ++ z :: l) (by simp) r
    have h2 := ih (fun y hy => hX y (List.mem_cons_of_mem _ hy)) (g x :: r)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact (Reach.step h1).trans h2

theorem sweepR {q : St} {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, x, .R, .go q⟩ : Rule St Ps Sy) ∈ T) (l : List Sy) (z : Sy) (r : List Sy) :
    Reach T (zr bk (.go q) l (X ++ z :: r)) (zc bk (.go q) (X.reverse ++ l) z r) := by
  simpa using sweepRg id hX l z r

theorem sweepL {q : St} {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach T (zl bk (.go q) (X ++ z :: l) r) (zc bk (.go q) l z (X.reverse ++ r)) := by
  simpa using sweepLg id hX z l r

theorem runRg {p q : St} {h t : Sy} (hr : ⟨p, h, t, .R, .go q⟩ ∈ T) (g : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, g x, .R, .go q⟩ : Rule St Ps Sy) ∈ T) (l : List Sy) (z : Sy) (r : List Sy) :
    Reach T (zc bk (.go p) l h (X ++ z :: r)) (zc bk (.go q) ((X.map g).reverse ++ t :: l) z r) :=
  (Reach.step (stepR' hr l _)).trans (sweepRg g hX _ z r)

theorem runL1g {p q : St} {h t : Sy} (hr : ⟨p, h, t, .L, .go q⟩ ∈ T) (g : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, g x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach1 T (zc bk (.go p) (X ++ z :: l) h r) (zc bk (.go q) l z ((X.map g).reverse ++ t :: r)) :=
  Reach1.of_step (stepL' hr (by simp) r) (sweepLg g hX z l _)

theorem runLg {p q : St} {h t : Sy} (hr : ⟨p, h, t, .L, .go q⟩ ∈ T) (g : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, g x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach T (zc bk (.go p) (X ++ z :: l) h r) (zc bk (.go q) l z ((X.map g).reverse ++ t :: r)) :=
  (Reach.step (stepL' hr (by simp) r)).trans (sweepLg g hX z l _)

theorem runR {p q : St} {h t : Sy} (hr : ⟨p, h, t, .R, .go q⟩ ∈ T) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, x, .R, .go q⟩ : Rule St Ps Sy) ∈ T) (l : List Sy) (z : Sy) (r : List Sy) :
    Reach T (zc bk (.go p) l h (X ++ z :: r)) (zc bk (.go q) (X.reverse ++ t :: l) z r) :=
  (Reach.step (stepR' hr l _)).trans (sweepR hX _ z r)

theorem runL1 {p q : St} {h t : Sy} (hr : ⟨p, h, t, .L, .go q⟩ ∈ T) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach1 T (zc bk (.go p) (X ++ z :: l) h r) (zc bk (.go q) l z (X.reverse ++ t :: r)) :=
  Reach1.of_step (stepL' hr (by simp) r) (sweepL hX z l _)

theorem runL {p q : St} {h t : Sy} (hr : ⟨p, h, t, .L, .go q⟩ ∈ T) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, x, .L, .go q⟩ : Rule St Ps Sy) ∈ T) (z : Sy) (l : List Sy) (r : List Sy) :
    Reach T (zc bk (.go p) (X ++ z :: l) h r) (zc bk (.go q) l z (X.reverse ++ t :: r)) :=
  (Reach.step (stepL' hr (by simp) r)).trans (sweepL hX z l _)

end Zip

section Mem
variable {Sy : Type}

theorem fa_app {P : Sy → Prop} {A B : List Sy} (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x) :
    ∀ x ∈ A ++ B, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact hA x h
  · exact hB x h

theorem fa_cons {P : Sy → Prop} {a : Sy} {A : List Sy} (ha : P a) (hA : ∀ x ∈ A, P x) :
    ∀ x ∈ a :: A, P x := by
  intro x hx; rcases List.mem_cons.mp hx with h | h
  · exact h ▸ ha
  · exact hA x h

theorem fa_rev {P : Sy → Prop} {A : List Sy} (hA : ∀ x ∈ A, P x) : ∀ x ∈ A.reverse, P x :=
  fun x hx => hA x (List.mem_reverse.mp hx)

theorem fa_nil {P : Sy → Prop} : ∀ x ∈ ([] : List Sy), P x := fun _ h => nomatch h

theorem fa_map {α : Type} {P : Sy → Prop} {f : α → Sy} (hf : ∀ a, P (f a)) (A : List α) :
    ∀ x ∈ A.map f, P x := by
  intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact hf a

theorem fa_flatten {P : Sy → Prop} {L : List (List Sy)} (h : ∀ A ∈ L, ∀ x ∈ A, P x) :
    ∀ x ∈ L.flatten, P x := by
  intro x hx
  obtain ⟨A, hA, hx⟩ := List.mem_flatten.mp hx
  exact h A hA x hx

theorem ofP {P R : Sy → Prop} (hp : ∀ x, P x → R x) {X : List Sy} (h : ∀ x ∈ X, P x) :
    ∀ x ∈ X, R x := fun x hx => hp x (h x hx)

end Mem

section Area
variable {Sy : Type} (lo : Ch → Sy) (st bm : Sy)

def Hi (C : CTSH) (m : Nat) : List Sy :=
  ((C.drop m).reverse.map (fun w => w.reverse.map lo ++ [st])).flatten

def LoCore (C : CTSH) (m : Nat) : List Sy :=
  ((C.take (m - 1)).reverse.map (fun w => w.reverse.map lo ++ [st])).flatten

def Lo (C : CTSH) (m : Nat) : List Sy :=
  if m = 0 then [] else LoCore lo st C m ++ [st]

def RA (C : CTSH) (m : Nat) : List Sy :=
  Hi lo st C m ++ (prod C m).reverse.map lo ++ bm :: Lo lo st C m

variable {lo st}

theorem prod_succ (C : CTSH) (m : Nat) (h : m < C.length) : prod C (m + 1) = C[m] := by
  simp [prod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem Hi_step (C : CTSH) (m : Nat) (h : m < C.length) :
    Hi lo st C m = Hi lo st C (m + 1) ++ (prod C (m + 1)).reverse.map lo ++ [st] := by
  rw [prod_succ C m h]
  unfold Hi
  rw [List.drop_eq_getElem_cons h]
  simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem Hi_len (C : CTSH) : Hi lo st C C.length = [] := by simp [Hi]

theorem Lo_step (C : CTSH) (m : Nat) (h : m ≤ C.length) :
    Lo lo st C (m + 1) = (prod C m).reverse.map lo ++ st :: Lo lo st C m := by
  cases m with
  | zero => simp [Lo, LoCore, prod]
  | succ m =>
    rw [prod_succ C m (by omega)]
    simp only [Lo, LoCore, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.flatten_cons, List.append_assoc,
      List.cons_append]

theorem Lo_ne (C : CTSH) (m : Nat) (h : m ≠ 0) : Lo lo st C m = LoCore lo st C m ++ [st] := by
  simp [Lo, h]

theorem LoCore_full (C : CTSH) : LoCore lo st C (C.length + 1) = Hi lo st C 0 := by
  simp [LoCore, Hi]

theorem RA_zero (C : CTSH) : RA lo st bm C 0 = Hi lo st C 0 ++ [bm] := by
  simp [RA, prod, Lo]

theorem blk_mem {P : Sy → Prop} (hl : ∀ c, P (lo c)) (hs : P st) (L : List (List Ch)) :
    ∀ x ∈ (L.map (fun w => w.reverse.map lo ++ [st])).flatten, P x := by
  refine fa_flatten ?_
  intro A hA
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hA
  exact fa_app (fa_map hl _) (fa_cons hs fa_nil)

theorem Hi_mem {P : Sy → Prop} (hl : ∀ c, P (lo c)) (hs : P st) (C : CTSH) (m : Nat) :
    ∀ x ∈ Hi lo st C m, P x := blk_mem hl hs _
theorem LoCore_mem {P : Sy → Prop} (hl : ∀ c, P (lo c)) (hs : P st) (C : CTSH) (m : Nat) :
    ∀ x ∈ LoCore lo st C m, P x := blk_mem hl hs _
theorem Lo_mem {P : Sy → Prop} (hl : ∀ c, P (lo c)) (hs : P st) (C : CTSH) (m : Nat) :
    ∀ x ∈ Lo lo st C m, P x := by
  unfold Lo; split
  · exact fa_nil
  · exact fa_app (LoCore_mem hl hs C m) (fa_cons hs fa_nil)

end Area

section Frame
variable {St Ps Sy : Type} {T : Machine St Ps Sy}

theorem halts_unique (hD : Deterministic T) {N N' : Nat} {a e e' : Cfg St Ps Sy}
    (h : HaltsIn T N a e) (h' : HaltsIn T N' a e') : e = e' := by
  obtain ⟨_, h₂⟩ := stepN_prefix hD h.1 h.2 h'.1
  exact (stepN_from_halted h'.2 h₂).2

variable (C : CTSH) (rep : Nat → List Ch → List Ch → Cfg St Ps Sy)
  (fin : List Ch → Nat → List Ch → Cfg St Ps Sy)

theorem sim_steps
    (hmac : ∀ s s', CStep C s s' → ∀ rm, ∃ c, Reach1 T (rep s.2 rm s.1) (rep s'.2 (rm ++ [c]) s'.1))
    {n : Nat} {s f : ID} (h : CStepN C n s f) (rm : List Ch) :
    ∃ rm' N, n ≤ N ∧ StepN T N (rep s.2 rm s.1) (rep f.2 rm' f.1) := by
  induction h generalizing rm with
  | refl s => exact ⟨rm, 0, Nat.le_refl _, .refl _⟩
  | cons h₁ _ ih =>
    obtain ⟨c, k, hk⟩ := hmac _ _ h₁ rm
    obtain ⟨rm', N, hN, hs⟩ := ih (rm ++ [c])
    exact ⟨rm', k + 1 + N, by omega, hk.trans hs⟩

theorem simulates_of (hD : Deterministic T)
    (hmac : ∀ s s', CStep C s s' → ∀ rm, ∃ c, Reach1 T (rep s.2 rm s.1) (rep s'.2 (rm ++ [c]) s'.1))
    (hhalt : ∀ vf mf, Halting C (vf, mf) → ∀ rm, Reach1 T (rep mf rm vf) (fin vf mf rm))
    (hfin : ∀ vf mf rm, Halted T (fin vf mf rm)) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (rep 0 [] w) (fin vf mf rm)) ∧
    (∀ N e, HaltsIn T N (rep 0 [] w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N (rep 0 [] w) e)) := by
  have forward : ∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (rep 0 [] w) (fin vf mf rm) := by
    intro n vf mf h
    obtain ⟨rm, N₁, hN₁, h₁⟩ := sim_steps C rep hmac h.1 []
    obtain ⟨k, h₂⟩ := hhalt vf mf h.2 rm
    exact ⟨N₁ + (k + 1), rm, by omega, h₁.trans h₂, hfin vf mf rm⟩
  have back : ∀ N e, HaltsIn T N (rep 0 [] w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm := by
    intro N e he
    by_cases hc : ∃ n f, CHaltsIn C n (w, 0) f
    · obtain ⟨n, ⟨vf, mf⟩, hf⟩ := hc
      obtain ⟨N', rm, _, hN'⟩ := forward n vf mf hf
      exact ⟨n, vf, mf, rm, hf, halts_unique hD he hN'⟩
    · have hn : ∀ n f, ¬ CHaltsIn C n (w, 0) f := fun n f h => hc ⟨n, f, h⟩
      obtain ⟨f, hf⟩ := run_of_not_halts (s := (w, 0)) (by simp [CTSH.k]) hn (N + 1)
      obtain ⟨rm', N', hN', hs⟩ := sim_steps C rep hmac hf []
      have := (stepN_prefix hD he.1 he.2 hs).1
      omega
  refine ⟨forward, back, ?_⟩
  constructor
  · intro hn N e he
    obtain ⟨n, vf, mf, _, hf, _⟩ := back N e he
    exact hn n _ hf
  · intro hu n f hf
    obtain ⟨vf, mf⟩ := f
    obtain ⟨N, rm, _, hN⟩ := forward n vf mf hf
    exact hu N _ hN

theorem simulates_of_steps (hD : Deterministic T)
    (hY : ∀ {m : Nat}, m ≠ 0 → m < C.k → ∀ rm v,
      Reach1 T (rep m rm (.Y :: v)) (rep ((m + 1) % C.k) (rm ++ [.Y]) (v ++ prod C m)))
    (hN : ∀ {m : Nat}, m < C.k → ∀ rm v,
      Reach1 T (rep m rm (.N :: v)) (rep ((m + 1) % C.k) (rm ++ [.N]) v))
    (hhY : ∀ rm v, Reach1 T (rep 0 rm (.Y :: v)) (fin (.Y :: v) 0 rm))
    (hhN : ∀ m rm, Reach1 T (rep m rm []) (fin [] m rm))
    (hfin : ∀ vf mf rm, Halted T (fin vf mf rm)) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (rep 0 [] w) (fin vf mf rm)) ∧
    (∀ N e, HaltsIn T N (rep 0 [] w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N (rep 0 [] w) e)) := by
  refine simulates_of C rep fin hD (fun s s' h rm => ?_) ?_ hfin w
  · cases h with
    | y h0 hk => exact ⟨_, hY h0 hk rm _⟩
    | n hk => exact ⟨_, hN hk rm _⟩
  · rintro vf mf ⟨-, ⟨v, rfl, rfl⟩ | rfl⟩ rm
    · exact hhY rm v
    · exact hhN mf rm

omit C rep fin in

theorem simulates_enc {St' Sy' : Type} {T' : Machine St' Ps Sy'} {E : Cfg St Ps Sy → Cfg St' Ps Sy'}
    (hF : ∀ (n : Nat) (c cf : Cfg St Ps Sy), HaltsIn T n c cf → ∃ N, n ≤ N ∧ HaltsIn T' N (E c) (E cf))
    (hB : ∀ (N : Nat) (c : Cfg St Ps Sy) (e : Cfg St' Ps Sy'),
      HaltsIn T' N (E c) e → ∃ n cf, HaltsIn T n c cf ∧ e = E cf)
    (hDiv : ∀ c, (∀ n cf, ¬ HaltsIn T n c cf) ↔ (∀ N e, ¬ HaltsIn T' N (E c) e))
    {C : CTSH} {w : List Ch} {a : Cfg St Ps Sy} {fin : List Ch → Nat → List Ch → Cfg St Ps Sy}
    (hu : (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
      ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N a e))) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T' N (E a) (E (fin vf mf rm))) ∧
    (∀ N e, HaltsIn T' N (E a) e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = E (fin vf mf rm)) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T' N (E a) e)) := by
  refine ⟨fun n vf mf h => ?_, fun N e he => ?_, hu.2.2.trans (hDiv a)⟩
  · obtain ⟨N, rm, hN, hh⟩ := hu.1 n vf mf h
    obtain ⟨N', hN', hh'⟩ := hF N _ _ hh
    exact ⟨N', rm, by omega, hh'⟩
  · obtain ⟨n, cf, hcf, rfl⟩ := hB N _ e he
    obtain ⟨k, vf, mf, rm, hk, rfl⟩ := hu.2.1 n cf hcf
    exact ⟨k, vf, mf, rm, hk, rfl⟩

end Frame

end URTM.CTSH.Sim

namespace URTM.CTSH.U32_3

open URTM URTM.KState URTM.CTSH URTM.CTSH.Sim

structure Names (St Ps Sy : Type) where
  b : Sy
  y : Sy
  n : Sy
  begin : St
  cy1 : St
  cy2 : St
  cy3 : St
  cy4 : St
  cy5 : St
  cy6 : St
  cy7 : St
  cs1 : St
  cs2 : St
  cpy1 : St
  cpy2 : St
  cpy3 : St
  cpy4 : St
  cnx1 : St
  cnx2 : St
  cnx3 : St
  cnx4 : St
  cpn1 : St
  cpn2 : St
  cpn3 : St
  cpn4 : St
  ce1 : St
  ce2 : St
  cyc : St
  cn1 : St
  cn2 : St
  cn3 : St
  cn4 : St
  cn5 : St
  cn6 : St
  cn7 : St
  halt : Ps
  null : Ps

section
variable {St Ps Sy : Type} (nm : Names St Ps Sy)

def rules : List (Rule St Ps Sy) :=
  let b := nm.b; let y := nm.y; let n := nm.n
  [ ⟨nm.begin, y, b, .L, .go nm.cy1⟩,
    ⟨nm.begin, n, b, .L, .go nm.cn1⟩,
    ⟨nm.begin, b, b, .Z, .halt nm.null⟩,
    ⟨nm.cy1, y, y, .L, .go nm.cy1⟩,
    ⟨nm.cy1, n, n, .L, .go nm.cy1⟩,
    ⟨nm.cy1, b, b, .L, .go nm.cy2⟩,
    ⟨nm.cy2, n, n, .R, .go nm.cy3⟩,
    ⟨nm.cy2, b, b, .Z, .halt nm.halt⟩,
    ⟨nm.cy3, b, b, .R, .go nm.cy4⟩,
    ⟨nm.cy4, y, y, .R, .go nm.cy4⟩,
    ⟨nm.cy4, n, n, .R, .go nm.cy4⟩,
    ⟨nm.cy4, b, b, .L, .go nm.cy5⟩,
    ⟨nm.cy5, y, y, .L, .go nm.cy5⟩,
    ⟨nm.cy5, n, n, .L, .go nm.cy5⟩,
    ⟨nm.cy5, b, b, .L, .go nm.cy6⟩,
    ⟨nm.cy6, y, y, .L, .go nm.cy6⟩,
    ⟨nm.cy6, n, n, .L, .go nm.cy6⟩,
    ⟨nm.cy6, b, n, .L, .go nm.cy7⟩,
    ⟨nm.cy7, y, y, .L, .go nm.cs1⟩,
    ⟨nm.cy7, n, n, .L, .go nm.cs1⟩,
    ⟨nm.cs1, y, b, .L, .go nm.cs2⟩,
    ⟨nm.cs1, n, b, .R, .go nm.ce1⟩,
    ⟨nm.cs1, b, b, .R, .go nm.cyc⟩,
    ⟨nm.cs2, y, y, .R, .go nm.cpy1⟩,
    ⟨nm.cs2, n, n, .R, .go nm.cpn1⟩,
    ⟨nm.cpy1, b, b, .R, .go nm.cpy2⟩,
    ⟨nm.cpy2, y, y, .R, .go nm.cpy2⟩,
    ⟨nm.cpy2, n, n, .R, .go nm.cpy2⟩,
    ⟨nm.cpy2, b, b, .R, .go nm.cpy3⟩,
    ⟨nm.cpy3, y, y, .R, .go nm.cpy3⟩,
    ⟨nm.cpy3, n, n, .R, .go nm.cpy3⟩,
    ⟨nm.cpy3, b, b, .R, .go nm.cpy4⟩,
    ⟨nm.cpy4, y, y, .R, .go nm.cpy4⟩,
    ⟨nm.cpy4, n, n, .R, .go nm.cpy4⟩,
    ⟨nm.cpy4, b, y, .R, .go nm.cnx1⟩,
    ⟨nm.cnx1, b, b, .L, .go nm.cnx2⟩,
    ⟨nm.cnx2, y, y, .L, .go nm.cnx2⟩,
    ⟨nm.cnx2, n, n, .L, .go nm.cnx2⟩,
    ⟨nm.cnx2, b, b, .L, .go nm.cnx3⟩,
    ⟨nm.cnx3, y, y, .L, .go nm.cnx3⟩,
    ⟨nm.cnx3, n, n, .L, .go nm.cnx3⟩,
    ⟨nm.cnx3, b, b, .L, .go nm.cnx4⟩,
    ⟨nm.cnx4, y, y, .L, .go nm.cnx4⟩,
    ⟨nm.cnx4, n, n, .L, .go nm.cnx4⟩,
    ⟨nm.cnx4, b, y, .L, .go nm.cy7⟩,
    ⟨nm.cpn1, b, b, .R, .go nm.cpn2⟩,
    ⟨nm.cpn2, y, y, .R, .go nm.cpn2⟩,
    ⟨nm.cpn2, n, n, .R, .go nm.cpn2⟩,
    ⟨nm.cpn2, b, b, .R, .go nm.cpn3⟩,
    ⟨nm.cpn3, y, y, .R, .go nm.cpn3⟩,
    ⟨nm.cpn3, n, n, .R, .go nm.cpn3⟩,
    ⟨nm.cpn3, b, b, .R, .go nm.cpn4⟩,
    ⟨nm.cpn4, y, y, .R, .go nm.cpn4⟩,
    ⟨nm.cpn4, n, n, .R, .go nm.cpn4⟩,
    ⟨nm.cpn4, b, n, .R, .go nm.cnx1⟩,
    ⟨nm.ce1, y, y, .R, .go nm.ce1⟩,
    ⟨nm.ce1, n, n, .R, .go nm.ce1⟩,
    ⟨nm.ce1, b, b, .R, .go nm.ce2⟩,
    ⟨nm.ce2, y, y, .R, .go nm.ce2⟩,
    ⟨nm.ce2, n, n, .R, .go nm.ce2⟩,
    ⟨nm.ce2, b, y, .R, .go nm.begin⟩,
    ⟨nm.cyc, y, y, .R, .go nm.cyc⟩,
    ⟨nm.cyc, n, n, .R, .go nm.cyc⟩,
    ⟨nm.cyc, b, b, .L, .go nm.cs1⟩,
    ⟨nm.cn1, y, y, .L, .go nm.cn1⟩,
    ⟨nm.cn1, n, n, .L, .go nm.cn1⟩,
    ⟨nm.cn1, b, b, .L, .go nm.cn2⟩,
    ⟨nm.cn2, y, y, .L, .go nm.cn2⟩,
    ⟨nm.cn2, n, n, .L, .go nm.cn2⟩,
    ⟨nm.cn2, b, n, .L, .go nm.cn4⟩,
    ⟨nm.cn3, y, y, .L, .go nm.cn4⟩,
    ⟨nm.cn3, n, b, .R, .go nm.cn5⟩,
    ⟨nm.cn3, b, b, .R, .go nm.cn7⟩,
    ⟨nm.cn4, y, y, .L, .go nm.cn3⟩,
    ⟨nm.cn4, n, n, .L, .go nm.cn3⟩,
    ⟨nm.cn5, y, y, .R, .go nm.cn5⟩,
    ⟨nm.cn5, n, n, .R, .go nm.cn5⟩,
    ⟨nm.cn5, b, b, .R, .go nm.cn6⟩,
    ⟨nm.cn6, y, y, .R, .go nm.cn6⟩,
    ⟨nm.cn6, n, n, .R, .go nm.cn6⟩,
    ⟨nm.cn6, b, n, .R, .go nm.begin⟩,
    ⟨nm.cn7, y, y, .R, .go nm.cn7⟩,
    ⟨nm.cn7, n, n, .R, .go nm.cn7⟩,
    ⟨nm.cn7, b, b, .L, .go nm.cn3⟩ ]

def lo : Ch → Sy
  | .Y => nm.y
  | .N => nm.n

def p2 : Ch → List Sy
  | .Y => [nm.y, nm.y]
  | .N => [nm.n, nm.y]

def xc : Ch → Sy
  | .Y => nm.y
  | .N => nm.n

def E (w : List Ch) : List Sy := (w.map (p2 nm)).flatten

def blk (w : List Ch) : List Sy := E nm w.reverse ++ [nm.n, nm.n]

def Hi (C : CTSH) (m : Nat) : List Sy := ((C.drop m).reverse.map (blk nm)).flatten

def LoCore (C : CTSH) (m : Nat) : List Sy := ((C.take (m - 1)).reverse.map (blk nm)).flatten

def Lo (C : CTSH) (m : Nat) : List Sy := if m = 0 then [] else LoCore nm C m ++ [nm.n, nm.n]

def RA (C : CTSH) (m : Nat) : List Sy := Hi nm C m ++ E nm (prod C m).reverse ++ nm.n :: nm.b :: Lo nm C m

def tapeList (C : CTSH) (m : Nat) (rm v : List Ch) : List Sy :=
  nm.b :: RA nm C m ++ nm.b :: rm.map (lo nm) ++ v.map (lo nm)

def rep (C : CTSH) (m : Nat) (rm v : List Ch) : Cfg St Ps Sy :=
  { st := .go nm.begin, pos := (RA nm C m).length + 2 + rm.length, tape := tp nm.b (tapeList nm C m rm v) }

def encC (C : CTSH) (w : List Ch) : Cfg St Ps Sy := rep nm C 0 [] w

def finList (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) : List Sy :=
  match vf with
  | [] => tapeList nm C mf rm []
  | _ :: v => nm.b :: RA nm C 0 ++ nm.b :: rm.map (lo nm) ++ nm.b :: v.map (lo nm)

def finCfg (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) : Cfg St Ps Sy :=
  match vf with
  | [] => { st := .halt nm.null, pos := (RA nm C mf).length + 2 + rm.length,
            tape := tp nm.b (finList nm C [] mf rm) }
  | c :: v => { st := .halt nm.halt, pos := (RA nm C 0).length,
                tape := tp nm.b (finList nm C (c :: v) 0 rm) }

def k1 : Ch → St
  | .Y => nm.cpy1
  | .N => nm.cpn1
def k2 : Ch → St
  | .Y => nm.cpy2
  | .N => nm.cpn2
def k3 : Ch → St
  | .Y => nm.cpy3
  | .N => nm.cpn3
def k4 : Ch → St
  | .Y => nm.cpy4
  | .N => nm.cpn4

end

section Rec
variable {St Ps Sy : Type} {nm : Names St Ps Sy}

def YN (nm : Names St Ps Sy) (x : Sy) : Prop := x = nm.y ∨ x = nm.n

theorem p2_eq (c : Ch) : p2 nm c = [xc nm c, nm.y] := by cases c <;> rfl

theorem E_nil : E nm [] = [] := rfl
theorem E_cons (c : Ch) (w : List Ch) : E nm (c :: w) = xc nm c :: nm.y :: E nm w := by
  simp [E, p2_eq]
theorem E_append (a b : List Ch) : E nm (a ++ b) = E nm a ++ E nm b := by simp [E]

theorem E_rev_rev (w : List Ch) :
    (E nm w.reverse).reverse = (w.map (fun c => [nm.y, xc nm c])).flatten := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [E_append, E_cons, E_nil, ih]

theorem lo_YN (c : Ch) : YN nm (lo nm c) := by cases c <;> simp [YN, lo]
theorem xc_YN (c : Ch) : YN nm (xc nm c) := by cases c <;> simp [YN, xc]
theorem y_YN : YN nm nm.y := .inl rfl
theorem n_YN : YN nm nm.n := .inr rfl

theorem E_YN (w : List Ch) : ∀ x ∈ E nm w, YN nm x := by
  induction w with
  | nil => exact fa_nil
  | cons c w ih => rw [E_cons]; exact fa_cons (xc_YN c) (fa_cons y_YN ih)

theorem blk_YN (L : List (List Ch)) : ∀ x ∈ (L.map (blk nm)).flatten, YN nm x := by
  refine fa_flatten ?_
  intro A hA
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hA
  exact fa_app (E_YN _) (fa_cons n_YN (fa_cons n_YN fa_nil))

theorem LoCore_YN (C : CTSH) (m : Nat) : ∀ x ∈ LoCore nm C m, YN nm x := blk_YN _
theorem Lo_YN (C : CTSH) (m : Nat) : ∀ x ∈ Lo nm C m, YN nm x := by
  unfold Lo; split
  · exact fa_nil
  · exact fa_app (LoCore_YN C m) (fa_cons n_YN (fa_cons n_YN fa_nil))
theorem lo_map_YN (w : List Ch) : ∀ x ∈ w.map (lo nm), YN nm x := fa_map lo_YN w

theorem Hi_step (C : CTSH) (m : Nat) (h : m < C.length) :
    Hi nm C m = Hi nm C (m + 1) ++ E nm (prod C (m + 1)).reverse ++ [nm.n, nm.n] := by
  rw [prod_succ C m h]
  unfold Hi
  rw [List.drop_eq_getElem_cons h]
  simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, blk]

theorem Hi_len (C : CTSH) : Hi nm C C.length = [] := by simp [Hi]

theorem Lo_step (C : CTSH) (m : Nat) (h : m ≤ C.length) :
    Lo nm C (m + 1) = E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m := by
  cases m with
  | zero => simp [Lo, LoCore, prod, E]
  | succ m =>
    rw [prod_succ C m (by omega)]
    simp only [Lo, LoCore, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append, blk]

theorem Lo_ne (C : CTSH) (m : Nat) (h : m ≠ 0) : Lo nm C m = LoCore nm C m ++ [nm.n, nm.n] := by
  simp [Lo, h]

theorem LoCore_full (C : CTSH) : LoCore nm C (C.length + 1) = Hi nm C 0 := by
  simp [LoCore, Hi]

theorem rep_eq (C : CTSH) (m : Nat) (rm v : List Ch) :
    rep nm C m rm v =
      zr nm.b (.go nm.begin) (nm.b :: RA nm C m ++ nm.b :: rm.map (lo nm)).reverse (v.map (lo nm)) := by
  rw [zr_eq]; simp only [rep, tapeList]; congr 1 <;> simp; omega

def Zq (nm : Names St Ps Sy) (C : CTSH) (m : Nat) : List Sy :=
  ((prod C m).map (fun c => [nm.y, xc nm c])).flatten ++ (nm.b :: Hi nm C m).reverse

theorem left_eq (C : CTSH) (m : Nat) (rm : List Ch) :
    (nm.b :: RA nm C m ++ nm.b :: rm.map (lo nm)).reverse =
      (rm.map (lo nm)).reverse ++ nm.b :: ((Lo nm C m).reverse ++ nm.b :: nm.n :: Zq nm C m) := by
  simp [RA, Zq, E_rev_rev]

theorem Zq_ne (C : CTSH) (m : Nat) : Zq nm C m ≠ [] := by simp [Zq]

end Rec

section Main
variable {St Ps Sy : Type} {nm : Names St Ps Sy} {T : Machine St Ps Sy}
  (hT : ∀ r ∈ rules nm, r ∈ T)
include hT

theorem pL {q : St} (hq : q = nm.cy1 ∨ q = nm.cy5 ∨ q = nm.cy6 ∨ q = nm.cnx2 ∨ q = nm.cnx3 ∨
    q = nm.cnx4 ∨ q = nm.cn1 ∨ q = nm.cn2) :
    ∀ x, YN nm x → (⟨q, x, x, .L, .go q⟩ : Rule St Ps Sy) ∈ T := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rintro x (rfl | rfl) <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

theorem pR {q : St} (hq : q = nm.cy4 ∨ q = nm.cpy2 ∨ q = nm.cpy3 ∨ q = nm.cpy4 ∨ q = nm.cpn2 ∨
    q = nm.cpn3 ∨ q = nm.cpn4 ∨ q = nm.ce1 ∨ q = nm.ce2 ∨ q = nm.cyc ∨ q = nm.cn5 ∨ q = nm.cn6 ∨
    q = nm.cn7) :
    ∀ x, YN nm x → (⟨q, x, x, .R, .go q⟩ : Rule St Ps Sy) ∈ T := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rintro x (rfl | rfl) <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

theorem p_k2 (c : Ch) : ∀ x, YN nm x → (⟨k2 nm c, x, x, .R, .go (k2 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (rintro x (rfl | rfl) <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
theorem p_k3 (c : Ch) : ∀ x, YN nm x → (⟨k3 nm c, x, x, .R, .go (k3 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (rintro x (rfl | rfl) <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
theorem p_k4 (c : Ch) : ∀ x, YN nm x → (⟨k4 nm c, x, x, .R, .go (k4 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (rintro x (rfl | rfl) <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
theorem r_cs2 (c : Ch) : (⟨nm.cs2, xc nm c, xc nm c, .R, .go (k1 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_k1 (c : Ch) : (⟨k1 nm c, nm.b, nm.b, .R, .go (k2 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_k2 (c : Ch) : (⟨k2 nm c, nm.b, nm.b, .R, .go (k3 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_k3 (c : Ch) : (⟨k3 nm c, nm.b, nm.b, .R, .go (k4 nm c)⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_k4 (c : Ch) : (⟨k4 nm c, nm.b, lo nm c, .R, .go nm.cnx1⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_cy7 (c : Ch) : (⟨nm.cy7, xc nm c, xc nm c, .L, .go nm.cs1⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
theorem r_cn4 (c : Ch) : (⟨nm.cn4, xc nm c, xc nm c, .L, .go nm.cn3⟩ : Rule St Ps Sy) ∈ T := by
  cases c <;> (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

theorem copy_one (c : Ch) {LL : List Sy} (hLL : LL ≠ []) {R₁ R₂ R₃ : List Sy}
    (h₁ : ∀ x ∈ R₁, YN nm x) (h₂ : ∀ x ∈ R₂, YN nm x) (h₃ : ∀ x ∈ R₃, YN nm x) :
    Reach T (zl nm.b (.go nm.cs1) (nm.y :: xc nm c :: LL) (R₁ ++ nm.b :: R₂ ++ nm.b :: R₃))
      (zl nm.b (.go nm.cs1) LL (xc nm c :: nm.y :: R₁ ++ nm.b :: R₂ ++ nm.b :: (R₃ ++ [lo nm c]))) := by
  rw [← zl_trail _ (nm.y :: xc nm c :: LL) (R₁ ++ nm.b :: R₂ ++ nm.b :: R₃), ← zl_trail _ LL]
  rw [show R₁ ++ nm.b :: R₂ ++ nm.b :: R₃ ++ [nm.b] = R₁ ++ nm.b :: (R₂ ++ nm.b :: (R₃ ++ [nm.b])) by simp]
  show Reach T (zc nm.b (.go nm.cs1) (xc nm c :: LL) nm.y (R₁ ++ nm.b :: (R₂ ++ nm.b :: (R₃ ++ [nm.b])))) _
  refine (Reach.step (stepL (p := nm.cs1) (h := nm.y) (t := nm.b) (q := .go nm.cs2) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (xc nm c) LL _)).trans ?_
  refine (Reach.step (stepR (r_cs2 hT c) LL nm.b _)).trans ?_
  refine (runR (r_k1 hT c) (ofP (p_k2 hT c) h₁) _ nm.b _).trans ?_
  refine (runR (r_k2 hT c) (ofP (p_k3 hT c) h₂) _ nm.b _).trans ?_
  refine (runR (r_k3 hT c) (ofP (p_k4 hT c) h₃) _ nm.b []).trans ?_
  rw [zc_nil]
  refine (Reach.step (stepR (r_k4 hT c) _ nm.b [])).trans ?_
  refine (Reach.step (stepL (p := nm.cnx1) (h := nm.b) (t := nm.b) (q := .go nm.cnx2) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (lo nm c) _ [])).trans ?_
  refine (sweepL (X := lo nm c :: R₃.reverse)
    (ofP (pL hT (by simp)) (fa_cons (lo_YN c) (fa_rev h₃))) nm.b _ [nm.b]).trans ?_
  refine (runL (p := nm.cnx2) (q := nm.cnx3) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))) (X := R₂.reverse)
    (ofP (pL hT (by simp)) (fa_rev h₂)) nm.b _ _).trans ?_
  refine (runL (p := nm.cnx3) (q := nm.cnx4) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))) (X := R₁.reverse)
    (ofP (pL hT (by simp)) (fa_rev h₁)) nm.b _ _).trans ?_
  refine (Reach.step (stepL (p := nm.cnx4) (h := nm.b) (t := nm.y) (q := .go nm.cy7) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (xc nm c) LL _)).trans ?_
  refine (Reach.step (stepL' (r_cy7 hT c) hLL _)).trans ?_
  exact Reach.of_eq (by simp)

theorem copy_loop (Z : List Sy) (hZ : Z ≠ []) :
    ∀ (Q P : List Ch) (R₁ R₂ R₃ : List Sy), (∀ x ∈ R₁, YN nm x) → (∀ x ∈ R₂, YN nm x) →
      (∀ x ∈ R₃, YN nm x) →
    Reach T (zl nm.b (.go nm.cs1) ((Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z)
        (E nm P.reverse ++ R₁ ++ nm.b :: R₂ ++ nm.b :: R₃))
      (zl nm.b (.go nm.cs1) Z
        (E nm (P ++ Q).reverse ++ R₁ ++ nm.b :: R₂ ++ nm.b :: (R₃ ++ Q.map (lo nm)))) := by
  intro Q
  induction Q with
  | nil => intro P R₁ R₂ R₃ _ _ _; exact Reach.of_eq (by simp)
  | cons c Q ih =>
    intro P R₁ R₂ R₃ h₁ h₂ h₃
    have h1 := copy_one hT c (LL := (Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z) (by simp [hZ])
      (R₁ := E nm P.reverse ++ R₁) (fa_app (E_YN _) h₁) h₂ h₃
    have h1' : Reach T
        (zl nm.b (.go nm.cs1) (((c :: Q).map (fun c => [nm.y, xc nm c])).flatten ++ Z)
          (E nm P.reverse ++ R₁ ++ nm.b :: R₂ ++ nm.b :: R₃))
        (zl nm.b (.go nm.cs1) ((Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z)
          (E nm (P ++ [c]).reverse ++ R₁ ++ nm.b :: R₂ ++ nm.b :: (R₃ ++ [lo nm c]))) := by
      refine Eq.mpr ?_ h1; simp [E_cons]
    have h2 := ih (P ++ [c]) R₁ R₂ (R₃ ++ [lo nm c]) h₁ h₂ (fa_app h₃ (fa_cons (lo_YN c) fa_nil))
    refine h1'.trans (Eq.mpr ?_ h2)
    simp

theorem skipN (Z : List Sy) (hZ : Z ≠ []) :
    ∀ (Q : List Ch) (S : List Sy),
    Reach T (zl nm.b (.go nm.cn3) ((Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z) S)
      (zl nm.b (.go nm.cn3) Z (E nm Q.reverse ++ S)) := by
  intro Q
  induction Q with
  | nil => intro S; exact Reach.of_eq (by simp [E])
  | cons c Q ih =>
    intro S
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rw [show zl nm.b (.go nm.cn3) (nm.y :: xc nm c :: ((Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z)) S =
      zc nm.b (.go nm.cn3) (xc nm c :: ((Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z)) nm.y S from rfl]
    refine (Reach.step (stepL (p := nm.cn3) (h := nm.y) (t := nm.y) (q := .go nm.cn4) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (xc nm c) _ S)).trans ?_
    refine (Reach.step (stepL' (r_cn4 hT c) (L := (Q.map (fun c => [nm.y, xc nm c])).flatten ++ Z)
      (by simp [hZ]) _)).trans ?_
    refine (ih _).trans (Reach.of_eq ?_)
    simp [E_append, E_cons, E_nil]

theorem frontY (C : CTSH) (m : Nat) (hm : m ≠ 0) (rm v : List Ch) :
    Reach1 T (rep nm C m rm (.Y :: v))
      (zl nm.b (.go nm.cs1) (Zq nm C m)
        (nm.n :: nm.n :: Lo nm C m ++ nm.b :: rm.map (lo nm) ++ nm.b :: v.map (lo nm))) := by
  rw [rep_eq, left_eq, Lo_ne C m hm]
  simp only [List.map_cons, zr, lo]
  rw [show (LoCore nm C m ++ [nm.n, nm.n]).reverse ++ nm.b :: nm.n :: Zq nm C m =
      nm.n :: (nm.n :: ((LoCore nm C m).reverse ++ nm.b :: nm.n :: Zq nm C m)) by simp]
  refine (runL1 (p := nm.begin) (q := nm.cy1) (h := nm.y) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_rev (lo_map_YN _))) nm.b _ _).trans ?_
  refine (Reach.step (stepL (p := nm.cy1) (h := nm.b) (t := nm.b) (q := .go nm.cy2) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    nm.n _ _)).trans ?_
  refine (Reach.step (stepR (p := nm.cy2) (h := nm.n) (t := nm.n) (q := .go nm.cy3) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    _ nm.b _)).trans ?_
  simp only [List.reverse_reverse]
  refine (runR (p := nm.cy3) (q := nm.cy4) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pR hT (by simp)) (lo_map_YN _)) _ nm.b _).trans ?_
  refine (runL (p := nm.cy4) (q := nm.cy5) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_rev (lo_map_YN _))) nm.b _ _).trans ?_
  rw [show nm.n :: nm.n :: ((LoCore nm C m).reverse ++ nm.b :: nm.n :: Zq nm C m) =
      (nm.n :: nm.n :: (LoCore nm C m).reverse) ++ nm.b :: nm.n :: Zq nm C m by simp]
  refine (runL (p := nm.cy5) (q := nm.cy6) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_cons n_YN (fa_cons n_YN (fa_rev (LoCore_YN C m))))) nm.b _ _).trans ?_
  refine (Reach.step (stepL (p := nm.cy6) (h := nm.b) (t := nm.n) (q := .go nm.cy7) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    nm.n _ _)).trans ?_
  refine (Reach.step (stepL' (p := nm.cy7) (h := nm.n) (t := nm.n) (q := .go nm.cs1) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (Zq_ne C m) _)).trans ?_
  exact Reach.of_eq (by simp)

theorem finishY (C : CTSH) (m : Nat) (hk : m ≤ C.length) (rm v : List Ch) :
    Reach T (zl nm.b (.go nm.cs1) (nm.b :: Hi nm C m).reverse
        (E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m ++ nm.b ::
          (rm.map (lo nm) ++ nm.b :: v.map (lo nm))))
      (rep nm C ((m + 1) % C.k) (rm ++ [.Y]) v) := by
  have hLs : ∀ x ∈ E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m, YN nm x :=
    fa_app (E_YN _) (fa_cons n_YN (fa_cons n_YN (Lo_YN C m)))
  rcases Nat.lt_or_ge m C.length with h | h
  · rw [Nat.mod_eq_of_lt (by simp [CTSH.k]; omega), rep_eq, Hi_step C m h]
    rw [show (nm.b :: (Hi nm C (m + 1) ++ E nm (prod C (m + 1)).reverse ++ [nm.n, nm.n])).reverse =
        nm.n :: nm.n :: (nm.b :: Hi nm C (m + 1) ++ E nm (prod C (m + 1)).reverse).reverse by simp]
    simp only [zl]
    refine (runR (p := nm.cs1) (q := nm.ce1) (h := nm.n) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) hLs) _ _ _).trans ?_
    refine (runR (p := nm.ce1) (q := nm.ce2) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) (lo_map_YN _)) _ _ _).trans ?_
    refine (Reach.step (stepR' (p := nm.ce2) (h := nm.b) (t := nm.y) (q := .go nm.begin) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _)).trans ?_
    apply Reach.of_eq
    congr 1
    simp [RA, Lo_step C m hk, lo]
  · have hmk : m = C.length := by omega
    subst hmk
    rw [show (C.length + 1) % C.k = 0 by simp [CTSH.k], rep_eq, Hi_len]
    simp only [zl, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [show E nm (prod C C.length).reverse ++ nm.n :: nm.n :: Lo nm C C.length ++ nm.b ::
          (rm.map (lo nm) ++ nm.b :: v.map (lo nm)) =
        Lo nm C (C.length + 1) ++ nm.b :: (rm.map (lo nm) ++ nm.b :: v.map (lo nm)) by
      simp [Lo_step C C.length (Nat.le_refl _)]]
    refine (runR (p := nm.cs1) (q := nm.cyc) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) (Lo_YN C _)) [] _ _).trans ?_
    rw [Lo_ne C (C.length + 1) (by omega)]
    rw [show (LoCore nm C (C.length + 1) ++ [nm.n, nm.n]).reverse ++ [nm.b] =
        nm.n :: (nm.n :: (LoCore nm C (C.length + 1)).reverse ++ [nm.b]) by simp]
    refine (Reach.step (stepL (p := nm.cyc) (h := nm.b) (t := nm.b) (q := .go nm.cs1) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _ _)).trans ?_
    refine (runR (p := nm.cs1) (q := nm.ce1) (h := nm.n) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))) (X := [])
      (fun _ h => nomatch h) _ _ _).trans ?_
    refine (runR (p := nm.ce1) (q := nm.ce2) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) (lo_map_YN _)) _ _ _).trans ?_
    refine (Reach.step (stepR' (p := nm.ce2) (h := nm.b) (t := nm.y) (q := .go nm.begin) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _)).trans ?_
    apply Reach.of_eq
    congr 1
    simp [RA, LoCore_full, lo, prod, Lo, E]

theorem stepCaseY (C : CTSH) {m : Nat} (h0 : m ≠ 0) (hk : m < C.k) (rm v : List Ch) :
    Reach1 T (rep nm C m rm (.Y :: v)) (rep nm C ((m + 1) % C.k) (rm ++ [.Y]) (v ++ prod C m)) := by
  have hmk : m ≤ C.length := by simp [CTSH.k] at hk; omega
  refine (frontY hT C m h0 rm v).trans ?_
  have hL := copy_loop hT _ (by simp : (nm.b :: Hi nm C m).reverse ≠ []) (prod C m) []
    (nm.n :: nm.n :: Lo nm C m) (rm.map (lo nm)) (v.map (lo nm))
    (fa_cons n_YN (fa_cons n_YN (Lo_YN C m))) (lo_map_YN _) (lo_map_YN _)
  have hL' : Reach T
      (zl nm.b (.go nm.cs1) (Zq nm C m)
        (nm.n :: nm.n :: Lo nm C m ++ nm.b :: rm.map (lo nm) ++ nm.b :: v.map (lo nm)))
      (zl nm.b (.go nm.cs1) (nm.b :: Hi nm C m).reverse
        (E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m ++ nm.b ::
          (rm.map (lo nm) ++ nm.b :: (v ++ prod C m).map (lo nm)))) := by
    refine Eq.mpr ?_ hL; simp [Zq, E]
  exact hL'.trans (finishY hT C m hmk rm (v ++ prod C m))

theorem frontN (C : CTSH) (m : Nat) (rm v : List Ch) :
    Reach1 T (rep nm C m rm (.N :: v))
      (zl nm.b (.go nm.cn3) (Zq nm C m)
        (nm.n :: nm.n :: Lo nm C m ++ nm.b :: (rm.map (lo nm) ++ nm.b :: v.map (lo nm)))) := by
  rw [rep_eq, left_eq]
  simp only [List.map_cons, zr, lo]
  refine (runL1 (p := nm.begin) (q := nm.cn1) (h := nm.n) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_rev (lo_map_YN _))) nm.b _ _).trans ?_
  refine (runL (p := nm.cn1) (q := nm.cn2) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_rev (Lo_YN C m))) nm.b _ _).trans ?_
  refine (Reach.step (stepL (p := nm.cn2) (h := nm.b) (t := nm.n) (q := .go nm.cn4) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    nm.n _ _)).trans ?_
  refine (Reach.step (stepL' (p := nm.cn4) (h := nm.n) (t := nm.n) (q := .go nm.cn3) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (Zq_ne C m) _)).trans ?_
  exact Reach.of_eq (by simp)

theorem finishN (C : CTSH) (m : Nat) (hk : m ≤ C.length) (rm v : List Ch) :
    Reach T (zl nm.b (.go nm.cn3) (Zq nm C m)
        (nm.n :: nm.n :: Lo nm C m ++ nm.b :: (rm.map (lo nm) ++ nm.b :: v.map (lo nm))))
      (rep nm C ((m + 1) % C.k) (rm ++ [.N]) v) := by
  refine (skipN hT _ (by simp) (prod C m) _).trans ?_
  have hLs : ∀ x ∈ E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m, YN nm x :=
    fa_app (E_YN _) (fa_cons n_YN (fa_cons n_YN (Lo_YN C m)))
  rw [show E nm (prod C m).reverse ++ (nm.n :: nm.n :: Lo nm C m ++ nm.b ::
        (rm.map (lo nm) ++ nm.b :: v.map (lo nm))) =
      (E nm (prod C m).reverse ++ nm.n :: nm.n :: Lo nm C m) ++ nm.b ::
        (rm.map (lo nm) ++ nm.b :: v.map (lo nm)) by simp]
  rcases Nat.lt_or_ge m C.length with h | h
  · rw [Nat.mod_eq_of_lt (by simp [CTSH.k]; omega), rep_eq, Hi_step C m h]
    rw [show (nm.b :: (Hi nm C (m + 1) ++ E nm (prod C (m + 1)).reverse ++ [nm.n, nm.n])).reverse =
        nm.n :: nm.n :: (nm.b :: Hi nm C (m + 1) ++ E nm (prod C (m + 1)).reverse).reverse by simp]
    simp only [zl]
    refine (runR (p := nm.cn3) (q := nm.cn5) (h := nm.n) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) hLs) _ _ _).trans ?_
    refine (runR (p := nm.cn5) (q := nm.cn6) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) (lo_map_YN _)) _ _ _).trans ?_
    refine (Reach.step (stepR' (p := nm.cn6) (h := nm.b) (t := nm.n) (q := .go nm.begin) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _)).trans ?_
    apply Reach.of_eq
    congr 1
    simp [RA, Lo_step C m hk, lo]
  · have hmk : m = C.length := by omega
    subst hmk
    rw [show (C.length + 1) % C.k = 0 by simp [CTSH.k], rep_eq, Hi_len]
    simp only [zl, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [← Lo_step C C.length (Nat.le_refl _)] at hLs ⊢
    refine (runR (p := nm.cn3) (q := nm.cn7) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) hLs) [] _ _).trans ?_
    rw [Lo_ne C (C.length + 1) (by omega)]
    rw [show (LoCore nm C (C.length + 1) ++ [nm.n, nm.n]).reverse ++ [nm.b] =
        nm.n :: (nm.n :: (LoCore nm C (C.length + 1)).reverse ++ [nm.b]) by simp]
    refine (Reach.step (stepL (p := nm.cn7) (h := nm.b) (t := nm.b) (q := .go nm.cn3) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _ _)).trans ?_
    refine (runR (p := nm.cn3) (q := nm.cn5) (h := nm.n) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))) (X := [])
      (fun _ h => nomatch h) _ _ _).trans ?_
    refine (runR (p := nm.cn5) (q := nm.cn6) (h := nm.b) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (ofP (pR hT (by simp)) (lo_map_YN _)) _ _ _).trans ?_
    refine (Reach.step (stepR' (p := nm.cn6) (h := nm.b) (t := nm.n) (q := .go nm.begin) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      _ _)).trans ?_
    apply Reach.of_eq
    congr 1
    simp [RA, LoCore_full, lo, prod, Lo, E]

theorem stepCaseN (C : CTSH) {m : Nat} (hk : m < C.k) (rm v : List Ch) :
    Reach1 T (rep nm C m rm (.N :: v)) (rep nm C ((m + 1) % C.k) (rm ++ [.N]) v) := by
  have hmk : m ≤ C.length := by simp [CTSH.k] at hk; omega
  exact (frontN hT C m rm v).trans (finishN hT C m hmk rm v)

theorem halt_null (C : CTSH) (m : Nat) (rm : List Ch) :
    Reach1 T (rep nm C m rm []) (finCfg nm C [] m rm) := by
  rw [rep_eq]
  simp only [List.map_nil, zr]
  refine Reach1.of_step (stepZ (p := nm.begin) (h := nm.b) (t := nm.b) (q := .halt nm.null) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    _ _) (Reach.of_eq ?_)
  simp only [zc, finCfg, finList, tapeList]
  congr 1
  · simp; omega
  · simpa using tp_trail (bk := nm.b) (nm.b :: (RA nm C m ++ nm.b :: List.map (lo nm) rm))

theorem halt_Y (C : CTSH) (rm v : List Ch) :
    Reach1 T (rep nm C 0 rm (.Y :: v)) (finCfg nm C (.Y :: v) 0 rm) := by
  rw [rep_eq]
  simp only [List.map_cons, zr, lo]
  rw [show (nm.b :: RA nm C 0 ++ nm.b :: rm.map (lo nm)).reverse =
      (rm.map (lo nm)).reverse ++ nm.b :: nm.b :: nm.n :: (nm.b :: Hi nm C 0).reverse by
    simp [RA, prod, Lo, E]]
  refine (runL1 (p := nm.begin) (q := nm.cy1) (h := nm.y) (t := nm.b) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (ofP (pL hT (by simp)) (fa_rev (lo_map_YN _))) nm.b _ _).trans ?_
  refine (Reach.step (stepL (p := nm.cy1) (h := nm.b) (t := nm.b) (q := .go nm.cy2) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    nm.b _ _)).trans ?_
  refine (Reach.step (stepZ (p := nm.cy2) (h := nm.b) (t := nm.b) (q := .halt nm.halt) (by (apply hT; simp only [rules]; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    _ _)).trans ?_
  apply Reach.of_eq
  simp only [zc, finCfg, finList]
  congr 1
  · simp [RA, prod, Lo, E]; omega
  · simp [RA, prod, Lo, E]

omit hT in
theorem finCfg_halted (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    Halted T (finCfg nm C vf mf rm) := by
  intro c' ⟨r, _, hst, _⟩
  cases vf <;> simp [finCfg] at hst

theorem simulates (hD : Deterministic T) (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (encC nm C w) (finCfg nm C vf mf rm)) ∧
    (∀ N e, HaltsIn T N (encC nm C w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = finCfg nm C vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N (encC nm C w) e)) :=
  simulates_of_steps C (rep nm C) (finCfg nm C) hD (stepCaseY hT C) (stepCaseN hT C) (halt_Y hT C)
    (halt_null hT C) (finCfg_halted C) w

end Main

end URTM.CTSH.U32_3

namespace URTM.Gen.K32_3

open URTM URTM.KState

inductive St where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29 | q30 | q31
  deriving DecidableEq

inductive Sy where
  | s0 | s1 | s2
  deriving DecidableEq

inductive Ps where
  | h0 | h1
  deriving DecidableEq

def qs : List St := [.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .q11, .q12, .q13, .q14, .q15, .q16, .q17, .q18, .q19, .q20, .q21, .q22, .q23, .q24, .q25, .q26, .q27, .q28, .q29, .q30, .q31]
def ss : List Sy := [.s0, .s1, .s2]

def T : Machine St Ps Sy := [
  ⟨.q0, .s1, .s0, .L, .go St.q1⟩,
  ⟨.q0, .s2, .s0, .L, .go St.q25⟩,
  ⟨.q0, .s0, .s0, .Z, .halt Ps.h0⟩,
  ⟨.q1, .s1, .s1, .L, .go St.q1⟩,
  ⟨.q1, .s2, .s2, .L, .go St.q1⟩,
  ⟨.q1, .s0, .s0, .L, .go St.q2⟩,
  ⟨.q2, .s2, .s2, .R, .go St.q3⟩,
  ⟨.q2, .s0, .s0, .Z, .halt Ps.h1⟩,
  ⟨.q3, .s0, .s0, .R, .go St.q4⟩,
  ⟨.q4, .s1, .s1, .R, .go St.q4⟩,
  ⟨.q4, .s2, .s2, .R, .go St.q4⟩,
  ⟨.q4, .s0, .s0, .L, .go St.q5⟩,
  ⟨.q5, .s1, .s1, .L, .go St.q5⟩,
  ⟨.q5, .s2, .s2, .L, .go St.q5⟩,
  ⟨.q5, .s0, .s0, .L, .go St.q6⟩,
  ⟨.q6, .s1, .s1, .L, .go St.q6⟩,
  ⟨.q6, .s2, .s2, .L, .go St.q6⟩,
  ⟨.q6, .s0, .s2, .L, .go St.q7⟩,
  ⟨.q7, .s1, .s1, .L, .go St.q8⟩,
  ⟨.q7, .s2, .s2, .L, .go St.q8⟩,
  ⟨.q8, .s1, .s0, .L, .go St.q9⟩,
  ⟨.q8, .s2, .s0, .R, .go St.q22⟩,
  ⟨.q8, .s0, .s0, .R, .go St.q24⟩,
  ⟨.q9, .s1, .s1, .R, .go St.q10⟩,
  ⟨.q9, .s2, .s2, .R, .go St.q18⟩,
  ⟨.q10, .s0, .s0, .R, .go St.q11⟩,
  ⟨.q11, .s1, .s1, .R, .go St.q11⟩,
  ⟨.q11, .s2, .s2, .R, .go St.q11⟩,
  ⟨.q11, .s0, .s0, .R, .go St.q12⟩,
  ⟨.q12, .s1, .s1, .R, .go St.q12⟩,
  ⟨.q12, .s2, .s2, .R, .go St.q12⟩,
  ⟨.q12, .s0, .s0, .R, .go St.q13⟩,
  ⟨.q13, .s1, .s1, .R, .go St.q13⟩,
  ⟨.q13, .s2, .s2, .R, .go St.q13⟩,
  ⟨.q13, .s0, .s1, .R, .go St.q14⟩,
  ⟨.q14, .s0, .s0, .L, .go St.q15⟩,
  ⟨.q15, .s1, .s1, .L, .go St.q15⟩,
  ⟨.q15, .s2, .s2, .L, .go St.q15⟩,
  ⟨.q15, .s0, .s0, .L, .go St.q16⟩,
  ⟨.q16, .s1, .s1, .L, .go St.q16⟩,
  ⟨.q16, .s2, .s2, .L, .go St.q16⟩,
  ⟨.q16, .s0, .s0, .L, .go St.q17⟩,
  ⟨.q17, .s1, .s1, .L, .go St.q17⟩,
  ⟨.q17, .s2, .s2, .L, .go St.q17⟩,
  ⟨.q17, .s0, .s1, .L, .go St.q7⟩,
  ⟨.q18, .s0, .s0, .R, .go St.q19⟩,
  ⟨.q19, .s1, .s1, .R, .go St.q19⟩,
  ⟨.q19, .s2, .s2, .R, .go St.q19⟩,
  ⟨.q19, .s0, .s0, .R, .go St.q20⟩,
  ⟨.q20, .s1, .s1, .R, .go St.q20⟩,
  ⟨.q20, .s2, .s2, .R, .go St.q20⟩,
  ⟨.q20, .s0, .s0, .R, .go St.q21⟩,
  ⟨.q21, .s1, .s1, .R, .go St.q21⟩,
  ⟨.q21, .s2, .s2, .R, .go St.q21⟩,
  ⟨.q21, .s0, .s2, .R, .go St.q14⟩,
  ⟨.q22, .s1, .s1, .R, .go St.q22⟩,
  ⟨.q22, .s2, .s2, .R, .go St.q22⟩,
  ⟨.q22, .s0, .s0, .R, .go St.q23⟩,
  ⟨.q23, .s1, .s1, .R, .go St.q23⟩,
  ⟨.q23, .s2, .s2, .R, .go St.q23⟩,
  ⟨.q23, .s0, .s1, .R, .go St.q0⟩,
  ⟨.q24, .s1, .s1, .R, .go St.q24⟩,
  ⟨.q24, .s2, .s2, .R, .go St.q24⟩,
  ⟨.q24, .s0, .s0, .L, .go St.q8⟩,
  ⟨.q25, .s1, .s1, .L, .go St.q25⟩,
  ⟨.q25, .s2, .s2, .L, .go St.q25⟩,
  ⟨.q25, .s0, .s0, .L, .go St.q26⟩,
  ⟨.q26, .s1, .s1, .L, .go St.q26⟩,
  ⟨.q26, .s2, .s2, .L, .go St.q26⟩,
  ⟨.q26, .s0, .s2, .L, .go St.q28⟩,
  ⟨.q27, .s1, .s1, .L, .go St.q28⟩,
  ⟨.q27, .s2, .s0, .R, .go St.q29⟩,
  ⟨.q27, .s0, .s0, .R, .go St.q31⟩,
  ⟨.q28, .s1, .s1, .L, .go St.q27⟩,
  ⟨.q28, .s2, .s2, .L, .go St.q27⟩,
  ⟨.q29, .s1, .s1, .R, .go St.q29⟩,
  ⟨.q29, .s2, .s2, .R, .go St.q29⟩,
  ⟨.q29, .s0, .s0, .R, .go St.q30⟩,
  ⟨.q30, .s1, .s1, .R, .go St.q30⟩,
  ⟨.q30, .s2, .s2, .R, .go St.q30⟩,
  ⟨.q30, .s0, .s2, .R, .go St.q0⟩,
  ⟨.q31, .s1, .s1, .R, .go St.q31⟩,
  ⟨.q31, .s2, .s2, .R, .go St.q31⟩,
  ⟨.q31, .s0, .s0, .L, .go St.q27⟩
]

theorem hW : ZeroShiftHalts T := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hD : Deterministic T := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hR : Reversible T := by decide
theorem hQ : ∀ q, q ∈ qs := by intro q; cases q <;> decide
theorem hS : ∀ s, s ∈ ss := by intro s; cases s <;> decide

end URTM.Gen.K32_3

namespace URTM.CTSH.U32_3

open URTM URTM.KState URTM.CTSH URTM.Gen.K32_3

def nm32 : Names St Ps Sy :=
  { b := .s0, y := .s1, n := .s2,
    begin := .q0, cy1 := .q1, cy2 := .q2, cy3 := .q3, cy4 := .q4, cy5 := .q5, cy6 := .q6, cy7 := .q7,
    cs1 := .q8, cs2 := .q9, cpy1 := .q10, cpy2 := .q11, cpy3 := .q12, cpy4 := .q13,
    cnx1 := .q14, cnx2 := .q15, cnx3 := .q16, cnx4 := .q17,
    cpn1 := .q18, cpn2 := .q19, cpn3 := .q20, cpn4 := .q21,
    ce1 := .q22, ce2 := .q23, cyc := .q24,
    cn1 := .q25, cn2 := .q26, cn3 := .q27, cn4 := .q28, cn5 := .q29, cn6 := .q30, cn7 := .q31,
    halt := .h1, null := .h0 }

theorem rules32_sub : ∀ r ∈ rules nm32, r ∈ T := by decide

theorem rules32_sup : ∀ r ∈ T, r ∈ rules nm32 := by decide
theorem rules32_len : (rules nm32).length = 84 ∧ T.length = 84 := by decide

def encC32 (C : CTSH) (w : List Ch) : Cfg St Ps Sy := encC nm32 C w

def finCfg32 (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) : Cfg St Ps Sy :=
  finCfg nm32 C vf mf rm

theorem urtm32_3_simulates_ctsh (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (encC32 C w) (finCfg32 C vf mf rm)) ∧
    (∀ N e, HaltsIn T N (encC32 C w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = finCfg32 C vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N (encC32 C w) e)) :=
  simulates rules32_sub hD C w

end URTM.CTSH.U32_3

namespace URTM.SimLemmas

open URTM URTM.KState URTM.CTSH

variable {Q P S : Type}

theorem Step.go {T : Machine Q P S} {c c' : Cfg Q P S} (h : Step T c c') : ∃ p, c.st = .go p :=
  let ⟨r, _, hst, _⟩ := h; ⟨r.p, hst⟩

theorem StepN.last {T : Machine Q P S} : ∀ {n : Nat} {a e : Cfg Q P S}, StepN T (n + 1) a e →
    ∃ e₀, StepN T n a e₀ ∧ Step T e₀ e := by
  intro n
  induction n with
  | zero =>
    intro a e h
    cases h with
    | cons h₁ h₂ => cases h₂; exact ⟨a, .refl a, h₁⟩
  | succ n ih =>
    intro a e h
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨e₀, h₃, h₄⟩ := ih h₂
      exact ⟨e₀, .cons h₁ h₃, h₄⟩

theorem run_forever {T : Machine Q P S} {a : Cfg Q P S} (hn : ∀ n e, ¬ HaltsIn T n a e) :
    ∀ k, ∃ b, StepN T k a b := by
  intro k
  induction k with
  | zero => exact ⟨a, .refl a⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases hh : Halted T b
    · exact absurd ⟨hb, hh⟩ (hn k b)
    · obtain ⟨c, hc⟩ := exists_step_of_not_halted hh
      exact ⟨c, hb.trans (StepN.single hc)⟩

theorem halts_unique {T : Machine Q P S} (hD : Deterministic T) {N N' : Nat} {a e e' : Cfg Q P S}
    (h : HaltsIn T N a e) (h' : HaltsIn T N' a e') : e = e' := by
  obtain ⟨_, h₂⟩ := stepN_prefix hD h.1 h.2 h'.1
  exact (stepN_from_halted h'.2 h₂).2

theorem halted_of_halt {M : Machine Q P S} {c : Cfg Q P S} {h : P} (hc : c.st = .halt h) : Halted M c :=
  fun _ ⟨_, _, hst, _⟩ => by rw [hc] at hst; cases hst

section Back
variable {Q' P' S' : Type} {T : Machine Q P S} {T' : Machine Q' P' S'}

theorem stepN_sim_of_step (E : Cfg Q P S → Cfg Q' P' S')
    (h : ∀ {c c'}, Step T c c' → ∃ N, 1 ≤ N ∧ StepN T' N (E c) (E c')) :
    ∀ {n a b}, StepN T n a b → ∃ N, n ≤ N ∧ StepN T' N (E a) (E b) := by
  intro n a b hs
  induction hs with
  | refl => exact ⟨0, Nat.le_refl _, .refl _⟩
  | cons h₁ _ ih =>
    obtain ⟨j, hj, h₁'⟩ := h h₁
    obtain ⟨N, hN, hs⟩ := ih
    exact ⟨j + N, by omega, h₁'.trans hs⟩

theorem back_of_fwd (hD : Deterministic T') {a : Cfg Q P S} {a' : Cfg Q' P' S'}
    (F : Nat → Cfg Q P S → Cfg Q' P' S')
    (fwd : ∀ N e, HaltsIn T N a e → ∃ M, HaltsIn T' M a' (F N e))
    (run : (∀ n e, ¬ HaltsIn T n a e) → ∀ N b, StepN T N a b → ∃ M, N ≤ M ∧ ∃ b', StepN T' M a' b') :
    ∀ M e', HaltsIn T' M a' e' → ∃ N e, HaltsIn T N a e ∧ e' = F N e := by
  intro M e' he'
  by_cases hT : ∃ n e₀, HaltsIn T n a e₀
  · obtain ⟨n, e₀, h₀⟩ := hT
    obtain ⟨_, h'⟩ := fwd n e₀ h₀
    exact ⟨n, e₀, h₀, halts_unique hD he' h'⟩
  · have hn : ∀ n e, ¬ HaltsIn T n a e := fun n e h => hT ⟨n, e, h⟩
    obtain ⟨b, hb⟩ := run_forever hn (M + 1)
    obtain ⟨M', hM', b', hs⟩ := run hn _ _ hb
    have := (stepN_prefix hD he'.1 he'.2 hs).1
    omega

theorem transfer3 (hD : Deterministic T') {a : Cfg Q P S} {a' : Cfg Q' P' S'} (G : Cfg Q P S → Cfg Q' P' S')
    (haltsT : ∀ N e, HaltsIn T N a e → ∃ N', N ≤ N' ∧ HaltsIn T' N' a' (G e))
    (run : (∀ n e, ¬ HaltsIn T n a e) → ∀ N b, StepN T N a b → ∃ M, N ≤ M ∧ ∃ b', StepN T' M a' b')
    (C : CTSH) (w : List Ch) (fin : List Ch → Nat → List Ch → Cfg Q P S)
    (hsim :
      (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N + 1 ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm)) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N + 1 ∧ HaltsIn T' N a' (G (fin vf mf rm))) ∧
    (∀ N e, HaltsIn T' N a' e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = G (fin vf mf rm)) ∧
    ((∀ n e, ¬ CHaltsIn C n (w, 0) e) ↔ (∀ N e, ¬ HaltsIn T' N a' e)) := by
  have fwd : ∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N + 1 ∧ HaltsIn T' N a' (G (fin vf mf rm)) := by
    intro n vf mf hc
    obtain ⟨N, rm, hN, hh⟩ := hsim.1 n vf mf hc
    obtain ⟨N', hN', hh'⟩ := haltsT _ _ hh
    exact ⟨N', rm, by omega, hh'⟩
  have bwd : ∀ N e, HaltsIn T' N a' e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = G (fin vf mf rm) := by
    intro N e he
    obtain ⟨M, e₀, h₀, rfl⟩ := back_of_fwd hD (fun _ e => G e)
      (fun N e h => let ⟨M, _, hM⟩ := haltsT N e h; ⟨M, hM⟩) run N e he
    obtain ⟨k, vf, mf, rm, hc, rfl⟩ := hsim.2 M e₀ h₀
    exact ⟨k, vf, mf, rm, hc, rfl⟩
  refine ⟨fwd, bwd, ⟨fun hn N e he => ?_, fun hu n ⟨vf, mf⟩ hc => ?_⟩⟩
  · obtain ⟨n, vf, mf, rm, hc, _⟩ := bwd N e he
    exact hn n _ hc
  · obtain ⟨N, rm, _, hN⟩ := fwd n vf mf hc
    exact hu N _ hN

end Back

def dropHalt (T : Machine Q P S) : Machine Q P S := T.filter (fun r => r.q.isGo)

def unhalt (f : P → Q) (c : Cfg Q P S) : Cfg Q P S :=
  match c.st with
  | .go _ => c
  | .halt h => { c with st := .go (f h) }

variable {T : Machine Q P S}

theorem mem_dropHalt {r : Rule Q P S} : r ∈ dropHalt T ↔ r ∈ T ∧ r.q.isGo = true := by
  simp [dropHalt]

theorem Step.of_drop {c c' : Cfg Q P S} (h : Step (dropHalt T) c c') : Step T c c' :=
  let ⟨r, hr, h₁, h₂, h₃⟩ := h; ⟨r, (mem_dropHalt.mp hr).1, h₁, h₂, h₃⟩

theorem StepN.of_drop {n : Nat} {a b : Cfg Q P S} (h : StepN (dropHalt T) n a b) : StepN T n a b := by
  induction h with
  | refl => exact .refl _
  | cons h₁ _ ih => exact .cons (Step.of_drop h₁) ih

theorem Step.to_drop {c c' : Cfg Q P S} (h : Step T c c') (h' : ∃ q, c'.st = .go q) :
    Step (dropHalt T) c c' := by
  obtain ⟨r, hr, h₁, h₂, rfl⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨r, mem_dropHalt.mpr ⟨hr, ?_⟩, h₁, h₂, rfl⟩
  simp only [fire] at hq
  rw [hq]; rfl

theorem StepN.to_drop {n : Nat} {a b : Cfg Q P S} (h : StepN T n a b) (hb : ∃ q, b.st = .go q) :
    StepN (dropHalt T) n a b := by
  induction h with
  | refl => exact .refl _
  | @cons k a₀ a₁ b h₁ h₂ ih =>
    have ha₁ : ∃ q, a₁.st = .go q := by
      cases h₂ with
      | refl => exact hb
      | cons h₃ _ => exact Step.go h₃
    exact .cons (Step.to_drop h₁ ha₁) (ih hb)

theorem StepN.drop_go {n : Nat} {a b : Cfg Q P S} (h : StepN (dropHalt T) n a b)
    (ha : ∃ q, a.st = .go q) : ∃ q, b.st = .go q := by
  cases n with
  | zero => cases h; exact ha
  | succ n =>
    obtain ⟨_, _, r, hr, _, _, rfl⟩ := StepN.last h
    have := (mem_dropHalt.mp hr).2
    simp only [fire]
    cases hq : r.q with
    | go q => exact ⟨q, rfl⟩
    | halt _ => rw [hq] at this; cases this

def unhaltTgt (f : P → Q) : Tgt Q P → Tgt Q P
  | .halt h => .go (f h)
  | .go q => .go q

def HaltRulesId (T : Machine Q P S) (f : P → Q) : Prop :=
  ∀ r ∈ T, r.q.isGo = false → r.d = .Z ∧ r.t = r.s ∧ (Tgt.go r.p : Tgt Q P) = unhaltTgt f r.q

theorem HaltRulesId.get {f : P → Q} (hH : HaltRulesId T f) {r : Rule Q P S} (hr : r ∈ T) {h : P}
    (hq : r.q = .halt h) : r.d = .Z ∧ r.t = r.s ∧ r.p = f h := by
  obtain ⟨hd, ht, hp⟩ := hH r hr (by rw [hq]; rfl)
  rw [hq] at hp
  exact ⟨hd, ht, by injection hp⟩

instance [DecidableEq Q] [DecidableEq P] [DecidableEq S] (T : Machine Q P S) (f : P → Q) :
    Decidable (HaltRulesId T f) := by unfold HaltRulesId; infer_instance

theorem Step.mono {A B : Machine Q P S} (hAB : ∀ r ∈ A, r ∈ B) {c c' : Cfg Q P S} (h : Step A c c') :
    Step B c c' :=
  let ⟨r, hr, h₁, h₂, h₃⟩ := h; ⟨r, hAB r hr, h₁, h₂, h₃⟩

theorem StepN.mono {A B : Machine Q P S} (hAB : ∀ r ∈ A, r ∈ B) {n : Nat} {a b : Cfg Q P S}
    (h : StepN A n a b) : StepN B n a b := by
  induction h with
  | refl => exact .refl _
  | cons h₁ _ ih => exact .cons (Step.mono hAB h₁) ih

theorem StepN.go_of_allGo (hG : ∀ r ∈ T, r.q.isGo = true) {n : Nat} {a b : Cfg Q P S}
    (h : StepN T n a b) (ha : ∃ q, a.st = .go q) : ∃ q, b.st = .go q :=
  StepN.drop_go (StepN.mono (fun r hr => mem_dropHalt.mpr ⟨hr, hG r hr⟩) h) ha

theorem HaltsIn.congr {A B : Machine Q P S} (h₁ : ∀ r ∈ A, r ∈ B) (h₂ : ∀ r ∈ B, r ∈ A)
    {n : Nat} {a e : Cfg Q P S} (h : HaltsIn A n a e) : HaltsIn B n a e :=
  ⟨StepN.mono h₁ h.1, fun c hc => h.2 c (Step.mono h₂ hc)⟩

theorem Reversible.mono {A B : Machine Q P S} (hAB : ∀ r ∈ A, r ∈ B) (hB : Reversible B) :
    Reversible A := fun r₁ h₁ r₂ h₂ => hB r₁ (hAB r₁ h₁) r₂ (hAB r₂ h₂)

theorem Deterministic.mono {A B : Machine Q P S} (hAB : ∀ r ∈ A, r ∈ B) (hB : Deterministic B) :
    Deterministic A := fun r₁ h₁ r₂ h₂ => hB r₁ (hAB r₁ h₁) r₂ (hAB r₂ h₂)

theorem Halted.mono {A B : Machine Q P S} (hAB : ∀ r ∈ A, r ∈ B) {c : Cfg Q P S} (hB : Halted B c) :
    Halted A c := fun c' h => hB c' (Step.mono hAB h)

theorem unhalt_fire {f : P → Q} (hH : HaltRulesId T f) {r : Rule Q P S} (hr : r ∈ T) {h : P}
    (hq : r.q = .halt h) {c : Cfg Q P S} (hst : c.st = .go r.p) (hs : c.tape c.pos = r.s) :
    unhalt f (fire r c) = c := by
  obtain ⟨hd, ht, hp⟩ := hH.get hr hq
  obtain ⟨st, pos, tape⟩ := c
  simp only at hst hs
  simp only [unhalt, fire, hq, hd, mv, Int.add_zero, hst, hp]
  congr 1
  funext i
  simp only [upd]
  split
  · subst i; rw [ht, hs]
  · rfl

theorem drop_simulates {f : P → Q} (hD : Deterministic T) (hH : HaltRulesId T f)
    (C : CTSH) (w : List Ch) (a : Cfg Q P S) (ha : ∃ q, a.st = .go q)
    (fin : List Ch → Nat → List Ch → Cfg Q P S) (hfin : ∀ vf mf rm, ∃ h, (fin vf mf rm).st = .halt h)
    (hsim :
      (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm)) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N + 1 ∧ HaltsIn (dropHalt T) N a (unhalt f (fin vf mf rm))) ∧
    (∀ N e, HaltsIn (dropHalt T) N a e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = unhalt f (fin vf mf rm)) ∧
    ((∀ n e, ¬ CHaltsIn C n (w, 0) e) ↔ (∀ N e, ¬ HaltsIn (dropHalt T) N a e)) := by
  have fwd : ∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N + 1 ∧ HaltsIn (dropHalt T) N a (unhalt f (fin vf mf rm)) := by
    intro n vf mf hc
    obtain ⟨N, rm, hN, hs, hh⟩ := hsim.1 n vf mf hc
    obtain ⟨h, hfh⟩ := hfin vf mf rm
    cases N with
    | zero => cases hs; obtain ⟨q, hq⟩ := ha; rw [hq] at hfh; cases hfh
    | succ N =>
      obtain ⟨e₀, h₁, r, hr, hst, hsr, he⟩ := StepN.last hs
      have hq : r.q = .halt h := by rw [← hfh, he]; rfl
      have hu : unhalt f (fin vf mf rm) = e₀ := by rw [he]; exact unhalt_fire hH hr hq hst hsr
      refine ⟨N, rm, by omega, ?_, ?_⟩
      · rw [hu]; exact StepN.to_drop h₁ ⟨r.p, hst⟩
      · rw [hu]
        intro c' ⟨r', hr', hst', hsr', _⟩
        have hr'T := (mem_dropHalt.mp hr').1
        have hne : r' ≠ r := by
          rintro rfl; have := (mem_dropHalt.mp hr').2; rw [hq] at this; cases this
        have hp : r'.p = r.p := by rw [hst] at hst'; injection hst' with h'; exact h'.symm
        exact hD r' hr'T r hr hne hp (hsr'.symm.trans hsr)
  have bwd : ∀ N e, HaltsIn (dropHalt T) N a e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = unhalt f (fin vf mf rm) := by
    intro N e ⟨hs, hh⟩
    have hsT := StepN.of_drop hs
    have heg := StepN.drop_go hs ha
    by_cases hT : Halted T e
    · obtain ⟨n, vf, mf, rm, hc, rfl⟩ := hsim.2 N e ⟨hsT, hT⟩
      obtain ⟨h, hfh⟩ := hfin vf mf rm
      obtain ⟨q, hq⟩ := heg; rw [hq] at hfh; cases hfh
    · obtain ⟨c', r, hr, hst, hsr, rfl⟩ := exists_step_of_not_halted hT
      cases hq : r.q with
      | go q =>
        exact absurd (Step.to_drop ⟨r, hr, hst, hsr, rfl⟩ ⟨q, by simp [fire, hq]⟩) (hh _)
      | halt h =>
        have hH' : Halted T (fire r e) := by
          intro c'' ⟨r'', _, hst'', _⟩
          simp only [fire, hq] at hst''; cases hst''
        obtain ⟨n, vf, mf, rm, hc, hfe⟩ := hsim.2 (N + 1) (fire r e)
          ⟨hsT.trans (StepN.single ⟨r, hr, hst, hsr, rfl⟩), hH'⟩
        refine ⟨n, vf, mf, rm, hc, ?_⟩
        rw [← hfe]; exact (unhalt_fire hH hr hq hst hsr).symm
  refine ⟨fwd, bwd, ?_⟩
  constructor
  · intro hn N e he
    obtain ⟨n, vf, mf, rm, hc, _⟩ := bwd N e he
    exact hn n _ hc
  · intro hu n ⟨vf, mf⟩ hc
    obtain ⟨N, rm, _, hN⟩ := fwd n vf mf hc
    exact hu N _ hN

theorem subset_of_nodup_length {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → ∀ x ∈ l₂, x ∈ l₁
  | [], l₂, _, _, hl, x, hx => by
    cases l₂ with
    | nil => cases hx
    | cons _ _ => simp at hl
  | a :: t, l₂, hn, hs, hl, x, hx => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have haL : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have hsub : ∀ y ∈ t, y ∈ l₂.erase a := fun y hy =>
      (List.mem_erase_of_ne (fun (e : y = a) => ha (by rw [← e]; exact hy))).mpr (hs y (List.mem_cons_of_mem _ hy))
    have hlen : (l₂.erase a).length ≤ t.length := by
      rw [List.length_erase_of_mem haL]; simp at hl; omega
    by_cases e : x = a
    · subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (subset_of_nodup_length t (l₂.erase a) ht hsub hlen x
        ((List.mem_erase_of_ne e).mpr hx))

def incr : List Nat → Bool
  | a :: b :: t => decide (a < b) && incr (b :: t)
  | _ => true

theorem incr_pairwise : ∀ (l : List Nat), incr l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: t, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := incr_pairwise (b :: t) h.2
    refine .cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem nodup_of_incr {α : Type} (key : α → Nat) (l : List α) (h : incr (l.map key) = true) : l.Nodup := by
  have := incr_pairwise _ h
  rw [List.pairwise_map] at this
  exact this.imp (fun hab e => by subst e; exact Nat.lt_irrefl _ hab)

def InRange (l : List Nat) (lo hi : Nat) : Prop := ∀ a ∈ l, lo ≤ a ∧ a ≤ hi

theorem glue {l₁ l₂ : List Nat} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (p₁ : l₁.Pairwise (· < ·)) (r₁ : InRange l₁ lo₁ hi₁) (p₂ : l₂.Pairwise (· < ·)) (r₂ : InRange l₂ lo₂ hi₂)
    (h : hi₁ < lo₂) (hlo : lo₁ ≤ lo₂) (hhi : hi₁ ≤ hi₂) :
    (l₁ ++ l₂).Pairwise (· < ·) ∧ InRange (l₁ ++ l₂) lo₁ hi₂ := by
  refine ⟨List.pairwise_append.mpr ⟨p₁, p₂, fun a ha b hb => ?_⟩, fun a ha => ?_⟩
  · have := r₁ a ha; have := r₂ b hb; omega
  · rcases List.mem_append.mp ha with ha | ha
    · have := r₁ a ha; omega
    · have := r₂ a ha; omega

theorem inRange_of_all {l : List Nat} {lo hi : Nat} (h : l.all (fun a => decide (lo ≤ a) && decide (a ≤ hi)) = true) :
    InRange l lo hi := by
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

end URTM.SimLemmas

namespace URTM.Conv3Base

open URTM URTM.KState URTM.SimLemmas

variable {Q P S : Type}

def flipR (r : Rule Q P S) : Rule Q P S := { p := r.p, s := r.s, t := r.t, d := opp r.d, q := r.q }

def mirror (T : Machine Q P S) : Machine Q P S := T.map flipR

def flipC (c : Cfg Q P S) : Cfg Q P S := { st := c.st, pos := -c.pos, tape := fun i => c.tape (-i) }

theorem opp_opp (d : Dir) : opp (opp d) = d := by cases d <;> rfl
theorem mv_opp (d : Dir) : mv (opp d) = - mv d := by cases d <;> rfl

theorem flipR_flipR (r : Rule Q P S) : flipR (flipR r) = r := by
  cases r; simp [flipR, opp_opp]

theorem flipR_inj {r r' : Rule Q P S} (h : flipR r = flipR r') : r = r' := by
  rw [← flipR_flipR r, h, flipR_flipR]

theorem mirror_mirror (T : Machine Q P S) : mirror (mirror T) = T := by
  simp [mirror, List.map_map, Function.comp_def, flipR_flipR]

theorem flipC_flipC (c : Cfg Q P S) : flipC (flipC c) = c := by
  cases c; simp [flipC]

theorem mem_mirror {T : Machine Q P S} {r : Rule Q P S} : r ∈ mirror T ↔ flipR r ∈ T := by
  constructor
  · intro h; obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h; rwa [flipR_flipR]
  · intro h; exact List.mem_map.mpr ⟨flipR r, h, flipR_flipR r⟩

theorem fire_flip (r : Rule Q P S) (c : Cfg Q P S) : flipC (fire r c) = fire (flipR r) (flipC c) := by
  simp only [flipC, fire, flipR, mv_opp]
  congr 1
  · omega
  · funext i; simp only [upd]
    by_cases h : i = -c.pos
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem step_mirror {T : Machine Q P S} {c c' : Cfg Q P S} (h : Step T c c') :
    Step (mirror T) (flipC c) (flipC c') := by
  obtain ⟨r, hr, hst, hs, rfl⟩ := h
  refine ⟨flipR r, mem_mirror.mpr (by rwa [flipR_flipR]), hst, ?_, fire_flip r c⟩
  simp only [flipC, Int.neg_neg]; exact hs

theorem stepN_mirror {T : Machine Q P S} {n : Nat} {a b : Cfg Q P S} (h : StepN T n a b) :
    StepN (mirror T) n (flipC a) (flipC b) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (step_mirror h) ih

theorem stepN_mirror_iff {T : Machine Q P S} {n : Nat} {a b : Cfg Q P S} :
    StepN (mirror T) n (flipC a) (flipC b) ↔ StepN T n a b := by
  refine ⟨fun h => ?_, stepN_mirror⟩
  have := stepN_mirror h
  rwa [mirror_mirror, flipC_flipC, flipC_flipC] at this

theorem halted_mirror {T : Machine Q P S} {c : Cfg Q P S} (h : Halted T c) : Halted (mirror T) (flipC c) := by
  intro c' hs
  have := step_mirror hs
  rw [mirror_mirror, flipC_flipC] at this
  exact h _ this

theorem halted_mirror_iff {T : Machine Q P S} {c : Cfg Q P S} : Halted (mirror T) (flipC c) ↔ Halted T c := by
  refine ⟨fun h => ?_, halted_mirror⟩
  have := halted_mirror h
  rwa [mirror_mirror, flipC_flipC] at this

theorem haltsIn_mirror_iff {T : Machine Q P S} {n : Nat} {a e : Cfg Q P S} :
    HaltsIn (mirror T) n (flipC a) (flipC e) ↔ HaltsIn T n a e := by
  simp only [HaltsIn, stepN_mirror_iff, halted_mirror_iff]

theorem haltsIn_mirror_of {T : Machine Q P S} {n : Nat} {a e : Cfg Q P S}
    (h : HaltsIn (mirror T) n (flipC a) e) : HaltsIn T n a (flipC e) := by
  rw [← haltsIn_mirror_iff, flipC_flipC]; exact h

theorem det_mirror {T : Machine Q P S} (hD : Deterministic T) : Deterministic (mirror T) := by
  intro r₁ h₁ r₂ h₂ hne hp hs
  exact hD _ (mem_mirror.mp h₁) _ (mem_mirror.mp h₂) (fun e => hne (flipR_inj e)) hp hs

theorem rev_mirror {T : Machine Q P S} (hR : Reversible T) : Reversible (mirror T) := by
  intro r₁ h₁ r₂ h₂ hne hq
  obtain ⟨hd, ht⟩ := hR _ (mem_mirror.mp h₁) _ (mem_mirror.mp h₂) (fun e => hne (flipR_inj e)) hq
  exact ⟨opp_inj hd, ht⟩

inductive GRun (T : Machine Q P S) (G : Cfg Q P S → Prop) : Nat → Cfg Q P S → Cfg Q P S → Prop
  | refl (c : Cfg Q P S) : GRun T G 0 c c
  | cons {n : Nat} {c c' c'' : Cfg Q P S} : Step T c c' → G c' → GRun T G n c' c'' → GRun T G (n + 1) c c''

theorem GRun.trans {T : Machine Q P S} {G : Cfg Q P S → Prop} {n m : Nat} {a b c : Cfg Q P S}
    (h₁ : GRun T G n a b) (h₂ : GRun T G m b c) : GRun T G (n + m) a c := by
  induction h₁ with
  | refl => simpa using h₂
  | cons h hg _ ih =>
    have := GRun.cons h hg (ih h₂)
    rwa [show ∀ k l : Nat, k + 1 + l = k + l + 1 from fun k l => by omega]

theorem GRun.single {T : Machine Q P S} {G : Cfg Q P S → Prop} {a b : Cfg Q P S} (h : Step T a b) (hg : G b) :
    GRun T G 1 a b := GRun.cons h hg (GRun.refl b)

end URTM.Conv3Base

namespace URTM.Conv55

open URTM URTM.KState URTM.CTSH URTM.SimLemmas

inductive FSt where
  | L0 | L1 | R0 | R1
  deriving DecidableEq

inductive FSym (S : Type) where
  | pl (s : S)
  | up (s : S) (i : Nat)
  | dn (s : S) (i : Nat)
  deriving DecidableEq

variable {Q P S : Type}

def X (side : Q → Bool) (p : Q) : FSt := if side p then .R0 else .L0

def convRule (idx : Q → Nat) (side : Q → Bool) (r : Rule Q P S) : Option (Rule FSt P (FSym S)) :=
  match r.q with
  | .go q => some ⟨X side r.p, .up r.s (idx r.p), .dn r.t (idx q), r.d,
                   .go (if r.d = .R then .R0 else .L0)⟩
  | .halt _ => none

def symRules (m : Nat) (u : S) : List (Rule FSt P (FSym S)) :=
  [⟨.R0, .pl u, .up u 0, .L, .go .L0⟩, ⟨.L0, .pl u, .up u 0, .R, .go .R0⟩,
   ⟨.L0, .dn u 0, .pl u, .R, .go .R0⟩, ⟨.R0, .dn u 0, .pl u, .L, .go .L0⟩] ++
  (List.range (m - 1)).flatMap (fun k =>
    [⟨.L0, .dn u (k + 1), .dn u k, .R, .go .R1⟩, ⟨.R0, .dn u (k + 1), .dn u k, .L, .go .L1⟩,
     ⟨.R1, .up u k, .up u (k + 1), .L, .go .L0⟩, ⟨.L1, .up u k, .up u (k + 1), .R, .go .R0⟩])

def conv (T : Machine Q P S) (idx : Q → Nat) (m : Nat) (side : Q → Bool) (ss : List S) :
    Machine FSt P (FSym S) :=
  T.filterMap (convRule idx side) ++ ss.flatMap (symRules m)

def enc (idx : Q → Nat) (side : Q → Bool) (c : Cfg Q P S) : Cfg FSt P (FSym S) :=
  match c.st with
  | .go p => { st := .go (X side p), pos := c.pos,
               tape := upd (fun i => .pl (c.tape i)) c.pos (.up (c.tape c.pos) (idx p)) }
  | .halt h => { st := .halt h, pos := c.pos, tape := fun i => .pl (c.tape i) }

theorem upd_eq {α : Type} (f : Int → α) (i : Int) (v : α) : upd f i v i = v := by simp [upd]
theorem upd_ne {α : Type} (f : Int → α) {i j : Int} (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]
theorem upd_upd {α : Type} (f : Int → α) (i : Int) (a b : α) : upd (upd f i a) i b = upd f i b := by
  funext j; simp only [upd]; split <;> rfl
theorem upd_comm {α : Type} (f : Int → α) {i j : Int} (a b : α) (h : i ≠ j) :
    upd (upd f i a) j b = upd (upd f j b) i a := by
  funext k; simp only [upd]; split <;> split <;> first | rfl | (subst_vars; exact absurd rfl h)
theorem upd3 {α : Type} (f : Int → α) {i j : Int} (h : i ≠ j) (a b c : α) :
    upd (upd (upd f i a) j b) i c = upd (upd f i c) j b := by
  rw [upd_comm _ _ _ h, upd_upd, upd_comm _ _ _ (Ne.symm h)]
theorem upd_self {α : Type} (f : Int → α) (i : Int) : upd f i (f i) = f := by
  funext j; simp only [upd]; split <;> subst_vars <;> rfl
theorem upd_comp {α β : Type} (f : α → β) (g : Int → α) (i : Int) (t : α) :
    (fun k => f (upd g i t k)) = upd (fun k => f (g k)) i (f t) := by
  funext k; simp only [upd]; split <;> rfl

section Sim
variable {T : Machine Q P S} {idx : Q → Nat} {m : Nat} {side : Q → Bool} {ss : List S}

theorem mem_sym {u : S} (hu : u ∈ ss) {ρ : Rule FSt P (FSym S)} (h : ρ ∈ symRules m u) :
    ρ ∈ conv T idx m side ss :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, h⟩)

theorem mem_cnt {u : S} (hu : u ∈ ss) {k : Nat} (hk : k + 1 < m) {ρ : Rule FSt P (FSym S)}
    (h : ρ ∈ [(⟨.L0, .dn u (k + 1), .dn u k, .R, .go .R1⟩ : Rule FSt P (FSym S)),
      ⟨.R0, .dn u (k + 1), .dn u k, .L, .go .L1⟩,
      ⟨.R1, .up u k, .up u (k + 1), .L, .go .L0⟩, ⟨.L1, .up u k, .up u (k + 1), .R, .go .R0⟩]) :
    ρ ∈ conv T idx m side ss :=
  mem_sym hu (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩))

def BR (g : Int → FSym S) (x : Int) (t u : S) (j k : Nat) : Cfg FSt P (FSym S) :=
  { st := .go .L0, pos := x, tape := upd (upd g x (.dn t (j - k))) (x + 1) (.up u k) }

def BL (g : Int → FSym S) (x : Int) (t u : S) (j k : Nat) : Cfg FSt P (FSym S) :=
  { st := .go .R0, pos := x, tape := upd (upd g x (.dn t (j - k))) (x - 1) (.up u k) }

theorem countR (hS : ∀ s, s ∈ ss) (g : Int → FSym S) (x : Int) (t u : S) (j : Nat) (hj : j < m) :
    ∀ k, k ≤ j → StepN (conv T idx m side ss) (2 * k) (BR g x t u j 0) (BR g x t u j k) := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hne : x + 1 ≠ x := by omega

    have s1 : Step (conv T idx m side ss) (BR g x t u j k)
        { st := .go .R1, pos := x + 1,
          tape := upd (upd g x (.dn t (j - (k + 1)))) (x + 1) (.up u k) } := by
      have hρ := mem_cnt (T := T) (idx := idx) (m := m) (side := side) (hS t) (k := j - (k + 1)) (by omega)
        (u := t) (List.mem_cons_self ..)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only [BR]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
      · simp only [BR, fire, mv]
        rw [upd3 _ (Ne.symm hne)]

    have s2 : Step (conv T idx m side ss)
        { st := .go .R1, pos := x + 1,
          tape := upd (upd g x (.dn t (j - (k + 1)))) (x + 1) (.up u k) }
        (BR g x t u j (k + 1)) := by
      have hρ := mem_cnt (T := T) (idx := idx) (m := m) (side := side) (hS u) (k := k) (by omega)
        (u := u) (ρ := ⟨.R1, .up u k, .up u (k + 1), .L, .go .L0⟩) (by simp)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [upd_eq]
      · simp only [BR, fire, mv]
        rw [upd_upd]; congr 1; omega
    have := h1.trans ((StepN.single s1).trans (StepN.single s2))
    rwa [show 2 * k + (1 + 1) = 2 * (k + 1) by omega] at this

theorem countL (hS : ∀ s, s ∈ ss) (g : Int → FSym S) (x : Int) (t u : S) (j : Nat) (hj : j < m) :
    ∀ k, k ≤ j → StepN (conv T idx m side ss) (2 * k) (BL g x t u j 0) (BL g x t u j k) := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hne : x - 1 ≠ x := by omega
    have s1 : Step (conv T idx m side ss) (BL g x t u j k)
        { st := .go .L1, pos := x - 1,
          tape := upd (upd g x (.dn t (j - (k + 1)))) (x - 1) (.up u k) } := by
      have hρ := mem_cnt (T := T) (idx := idx) (m := m) (side := side) (hS t) (k := j - (k + 1)) (by omega)
        (u := t) (ρ := ⟨.R0, .dn t (j - (k + 1) + 1), .dn t (j - (k + 1)), .L, .go .L1⟩) (by simp)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only [BL]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
      · simp only [BL, fire, mv]
        rw [upd3 _ (Ne.symm hne), Int.sub_eq_add_neg]
    have s2 : Step (conv T idx m side ss)
        { st := .go .L1, pos := x - 1,
          tape := upd (upd g x (.dn t (j - (k + 1)))) (x - 1) (.up u k) }
        (BL g x t u j (k + 1)) := by
      have hρ := mem_cnt (T := T) (idx := idx) (m := m) (side := side) (hS u) (k := k) (by omega)
        (u := u) (ρ := ⟨.L1, .up u k, .up u (k + 1), .R, .go .R0⟩) (by simp)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [upd_eq]
      · simp only [BL, fire, mv]
        rw [upd_upd]; congr 1; omega
    have := h1.trans ((StepN.single s1).trans (StepN.single s2))
    rwa [show 2 * k + (1 + 1) = 2 * (k + 1) by omega] at this

theorem step_sim (hS : ∀ s, s ∈ ss) (hidx : ∀ q, idx q < m)
    (hside : ∀ r ∈ T, match r.q with
      | .go q => (r.d = .R → side q = true) ∧ (r.d = .L → side q = false) ∧ r.d ≠ .Z
      | .halt _ => True)
    {c c' : Cfg Q P S} (h : Step T c c') (hg : ∃ q, c'.st = .go q) :
    ∃ N, StepN (conv T idx m side ss) (N + 1) (enc idx side c) (enc idx side c') := by
  obtain ⟨r, hr, hst, hsr, rfl⟩ := h
  obtain ⟨q, hq⟩ := hg
  simp only [fire] at hq
  have hsd := hside r hr
  rw [hq] at hsd
  obtain ⟨hR, hL, hZ⟩ := hsd
  have hρ : (⟨X side r.p, .up r.s (idx r.p), .dn r.t (idx q), r.d,
      .go (if r.d = .R then .R0 else .L0)⟩ : Rule FSt P (FSym S)) ∈ conv T idx m side ss :=
    List.mem_append_left _ (List.mem_filterMap.mpr ⟨r, hr, by simp [convRule, hq]⟩)
  obtain ⟨st, x, g⟩ := c
  simp only at hst hsr
  subst hst
  have hjm : idx q < m := hidx q
  cases hd : r.d with
  | Z => exact absurd hd hZ
  | R =>
    have hside' := hR hd
    have hne : x + 1 ≠ x := by omega
    rw [hd] at hρ
    have s1 : Step (conv T idx m side ss) (enc idx side ⟨.go r.p, x, g⟩)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) } := by
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp [enc, upd_eq, hsr]
      · simp only [enc, fire, mv, if_true]; rw [upd_upd]
    have s2 : Step (conv T idx m side ss)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) }
        (BR (fun i => .pl (g i)) x r.t (g (x + 1)) (idx q) 0) := by
      have hρ3 := mem_sym (T := T) (idx := idx) (m := m) (side := side) (hS (g (x + 1)))
        (ρ := ⟨.R0, .pl (g (x + 1)), .up (g (x + 1)) 0, .L, .go .L0⟩) (by simp [symRules])
      refine ⟨_, hρ3, rfl, ?_, ?_⟩
      · simp only; rw [upd_ne _ _ hne]
      · simp only [BR, fire, mv, Nat.sub_zero]; congr 1; omega
    have s3 := countR (T := T) (idx := idx) (side := side) hS (fun i => .pl (g i)) x r.t (g (x + 1))
      (idx q) hjm (idx q) (Nat.le_refl _)
    have s4 : Step (conv T idx m side ss) (BR (fun i => .pl (g i)) x r.t (g (x + 1)) (idx q) (idx q))
        (enc idx side { st := .go q, pos := x + 1, tape := upd g x r.t }) := by
      have hρ6 := mem_sym (T := T) (idx := idx) (m := m) (side := side) (hS r.t)
        (ρ := ⟨.L0, .dn r.t 0, .pl r.t, .R, .go .R0⟩) (by simp [symRules])
      refine ⟨_, hρ6, rfl, ?_, ?_⟩
      · simp only [BR, Nat.sub_self]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]
      · simp only [BR, enc, fire, mv, X, hside', if_true, Nat.sub_self]
        rw [upd_comm _ _ _ (Ne.symm hne), upd_upd, upd_comm _ _ _ hne, ← upd_comp FSym.pl]
        congr 2
        rw [upd_ne _ _ hne]
    refine ⟨1 + 2 * idx q + 1, ?_⟩
    have := ((StepN.single s1).trans (StepN.single s2)).trans (s3.trans (StepN.single s4))
    rw [show 1 + 1 + (2 * idx q + 1) = 1 + 2 * idx q + 1 + 1 by omega] at this
    simpa [fire, hq, hd, mv] using this
  | L =>
    have hside' := hL hd
    have hne : x - 1 ≠ x := by omega
    rw [hd] at hρ
    have s1 : Step (conv T idx m side ss) (enc idx side ⟨.go r.p, x, g⟩)
        { st := .go .L0, pos := x - 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) } := by
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp [enc, upd_eq, hsr]
      · simp only [enc, fire, mv, reduceCtorEq, if_false]; rw [upd_upd, Int.sub_eq_add_neg]
    have s2 : Step (conv T idx m side ss)
        { st := .go .L0, pos := x - 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) }
        (BL (fun i => .pl (g i)) x r.t (g (x - 1)) (idx q) 0) := by
      have hρ3 := mem_sym (T := T) (idx := idx) (m := m) (side := side) (hS (g (x - 1)))
        (ρ := ⟨.L0, .pl (g (x - 1)), .up (g (x - 1)) 0, .R, .go .R0⟩) (by simp [symRules])
      refine ⟨_, hρ3, rfl, ?_, ?_⟩
      · simp only; rw [upd_ne _ _ hne]
      · simp only [BL, fire, mv, Nat.sub_zero]; congr 1; omega
    have s3 := countL (T := T) (idx := idx) (side := side) hS (fun i => .pl (g i)) x r.t (g (x - 1))
      (idx q) hjm (idx q) (Nat.le_refl _)
    have s4 : Step (conv T idx m side ss) (BL (fun i => .pl (g i)) x r.t (g (x - 1)) (idx q) (idx q))
        (enc idx side { st := .go q, pos := x - 1, tape := upd g x r.t }) := by
      have hρ6 := mem_sym (T := T) (idx := idx) (m := m) (side := side) (hS r.t)
        (ρ := ⟨.R0, .dn r.t 0, .pl r.t, .L, .go .L0⟩) (by simp [symRules])
      refine ⟨_, hρ6, rfl, ?_, ?_⟩
      · simp only [BL, Nat.sub_self]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]
      · simp only [BL, enc, fire, mv, X, hside', Nat.sub_self, Bool.false_eq_true, if_false]
        rw [upd_comm _ _ _ (Ne.symm hne), upd_upd, upd_comm _ _ _ hne, ← upd_comp FSym.pl]
        congr 2
        rw [upd_ne _ _ hne]
    refine ⟨1 + 2 * idx q + 1, ?_⟩
    have := ((StepN.single s1).trans (StepN.single s2)).trans (s3.trans (StepN.single s4))
    rw [show 1 + 1 + (2 * idx q + 1) = 1 + 2 * idx q + 1 + 1 by omega] at this
    have e : x + -1 = x - 1 := by omega
    simpa [fire, hq, hd, mv, e] using this

end Sim

section Main
variable {T : Machine Q P S} {idx : Q → Nat} {m : Nat} {side : Q → Bool} {ss : List S}

theorem halted_sim (hinj : ∀ p q, idx p = idx q → p = q) {c : Cfg Q P S} {p : Q} (hc : c.st = .go p)
    (hh : Halted T c) : Halted (conv T idx m side ss) (enc idx side c) := by
  intro c' ⟨ρ, hρ, hst, hs, _⟩
  obtain ⟨st, x, g⟩ := c
  simp only at hc; subst hc
  simp only [enc, upd_eq] at hst hs
  rcases List.mem_append.mp hρ with h | h
  · obtain ⟨r, hr, hcr⟩ := List.mem_filterMap.mp h
    unfold convRule at hcr
    split at hcr
    · cases hcr
      simp only [FSym.up.injEq] at hs
      obtain ⟨hs1, hs2⟩ := hs
      have := hinj _ _ hs2
      subst this
      exact hh _ ⟨r, hr, rfl, hs1, rfl⟩
    · cases hcr
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
    simp only [symRules, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hu
    rcases hu with h1 | ⟨k, _, h2⟩
    · rcases h1 with rfl | rfl | rfl | rfl <;> simp at hs
    · rcases h2 with rfl | rfl | rfl | rfl
      · simp at hs
      · simp at hs
      · simp only [X] at hst; split at hst <;> cases hst
      · simp only [X] at hst; split at hst <;> cases hst

def sideOK (side : Q → Bool) (r : Rule Q P S) : Bool :=
  match r.q with
  | .go q => match r.d with
    | .R => side q
    | .L => !side q
    | .Z => false
  | .halt _ => true

theorem sideOK_spec {side : Q → Bool} {r : Rule Q P S} (h : sideOK side r = true) :
    match r.q with
    | .go q => (r.d = .R → side q = true) ∧ (r.d = .L → side q = false) ∧ r.d ≠ .Z
    | .halt _ => True := by
  unfold sideOK at h
  split at h
  · split at h <;> rename_i hd <;> simp_all
  · trivial

structure Hyp (T : Machine Q P S) (idx : Q → Nat) (m : Nat) (side : Q → Bool) (ss : List S) : Prop where
  hS : ∀ s, s ∈ ss
  hidx : ∀ q, idx q < m
  hinj : ∀ p q, idx p = idx q → p = q
  hG : ∀ r ∈ T, r.q.isGo = true
  hside : ∀ r ∈ T, sideOK side r = true

theorem stepN_sim (H : Hyp T idx m side ss) {n : Nat} {a b : Cfg Q P S} (h : StepN T n a b) :
    ∃ N, n ≤ N ∧ StepN (conv T idx m side ss) N (enc idx side a) (enc idx side b) :=
  stepN_sim_of_step _ (fun h₁ =>
    let ⟨j, hj⟩ := step_sim H.hS H.hidx (fun r hr => sideOK_spec (H.hside r hr)) h₁
      (StepN.go_of_allGo H.hG (.single h₁) (Step.go h₁))
    ⟨j + 1, by omega, hj⟩) h

theorem conv_simulates (H : Hyp T idx m side ss) (hD : Deterministic (conv T idx m side ss))
    (C : CTSH) (w : List Ch) (a : Cfg Q P S) (ha : ∃ q, a.st = .go q)
    (fin : List Ch → Nat → List Ch → Cfg Q P S)
    (hsim :
      (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N + 1 ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm)) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N + 1 ∧ HaltsIn (conv T idx m side ss) N (enc idx side a) (enc idx side (fin vf mf rm))) ∧
    (∀ N e, HaltsIn (conv T idx m side ss) N (enc idx side a) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = enc idx side (fin vf mf rm)) ∧
    ((∀ n e, ¬ CHaltsIn C n (w, 0) e) ↔
      (∀ N e, ¬ HaltsIn (conv T idx m side ss) N (enc idx side a) e)) := by
  refine transfer3 hD (enc idx side) (fun N e ⟨hs, hh⟩ => ?_)
    (fun _ _ _ hb => let ⟨N', hN', hs⟩ := stepN_sim H hb; ⟨N', hN', _, hs⟩) C w fin hsim
  obtain ⟨N', hN', hs'⟩ := stepN_sim H hs
  obtain ⟨q, hq⟩ := StepN.go_of_allGo H.hG hs ha
  exact ⟨N', hN', hs', halted_sim H.hinj hq hh⟩

end Main

section Pres
variable {T : Machine Q P S} {idx : Q → Nat} {m : Nat} {side : Q → Bool} {ss : List S}

theorem mem_conv {ρ : Rule FSt P (FSym S)} (h : ρ ∈ conv T idx m side ss) :
    (∃ r ∈ T, ∃ q, r.q = .go q ∧ ρ = ⟨X side r.p, .up r.s (idx r.p), .dn r.t (idx q), r.d,
      .go (if r.d = .R then .R0 else .L0)⟩) ∨
    (∃ u ∈ ss, ρ ∈ symRules m u) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp h
    unfold convRule at e
    split at e
    · rename_i q hq; cases e; exact .inl ⟨r, hr, q, hq, rfl⟩
    · cases e
  · obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
    exact .inr ⟨u, hu, h⟩

theorem mem_symRules {u : S} {ρ : Rule FSt P (FSym S)} (h : ρ ∈ symRules m u) :
    ρ = ⟨.R0, .pl u, .up u 0, .L, .go .L0⟩ ∨ ρ = ⟨.L0, .pl u, .up u 0, .R, .go .R0⟩ ∨
    ρ = ⟨.L0, .dn u 0, .pl u, .R, .go .R0⟩ ∨ ρ = ⟨.R0, .dn u 0, .pl u, .L, .go .L0⟩ ∨
    ∃ k, k + 1 < m ∧ (ρ = ⟨.L0, .dn u (k + 1), .dn u k, .R, .go .R1⟩ ∨
      ρ = ⟨.R0, .dn u (k + 1), .dn u k, .L, .go .L1⟩ ∨
      ρ = ⟨.R1, .up u k, .up u (k + 1), .L, .go .L0⟩ ∨ ρ = ⟨.L1, .up u k, .up u (k + 1), .R, .go .R0⟩) := by
  simp only [symRules, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at h
  rcases h with (h | h | h | h) | ⟨k, hk, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨k, by omega, h⟩)))

theorem X_ne_R1 (p : Q) : X side p ≠ .R1 := by unfold X; split <;> nofun
theorem X_ne_L1 (p : Q) : X side p ≠ .L1 := by unfold X; split <;> nofun
theorem R1_ne_X (p : Q) : FSt.R1 ≠ X side p := fun h => X_ne_R1 p h.symm
theorem L1_ne_X (p : Q) : FSt.L1 ≠ X side p := fun h => X_ne_L1 p h.symm

theorem conv_det (hT : Deterministic T) (hinj : ∀ p q, idx p = idx q → p = q) :
    Deterministic (conv T idx m side ss) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hp hs
  rcases mem_conv h₁ with ⟨r₁, hr₁, q₁, hq₁, rfl⟩ | ⟨u₁, _, h₁⟩ <;>
  rcases mem_conv h₂ with ⟨r₂, hr₂, q₂, hq₂, rfl⟩ | ⟨u₂, _, h₂⟩
  · simp only [FSym.up.injEq] at hs
    obtain ⟨hs, hi⟩ := hs
    have hpp := hinj _ _ hi
    by_cases e : r₁ = r₂
    · subst e; rw [hq₁] at hq₂; cases hq₂; exact hne rfl
    · exact hT r₁ hr₁ r₂ hr₂ e hpp hs
  · rcases mem_symRules h₂ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
      simp_all [X_ne_R1, X_ne_L1]
  · rcases mem_symRules h₁ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
      simp_all [R1_ne_X, L1_ne_X]
  · rcases mem_symRules h₁ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
    rcases mem_symRules h₂ with rfl | rfl | rfl | rfl | ⟨k', _, rfl | rfl | rfl | rfl⟩ <;>
      simp_all

theorem conv_rev (hR : Reversible T) (hinj : ∀ p q, idx p = idx q → p = q)
    (hside : ∀ r ∈ T, sideOK side r = true) :
    Reversible (conv T idx m side ss) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hq
  rcases mem_conv h₁ with ⟨r₁, hr₁, q₁, hq₁, rfl⟩ | ⟨u₁, _, h₁⟩ <;>
  rcases mem_conv h₂ with ⟨r₂, hr₂, q₂, hq₂, rfl⟩ | ⟨u₂, _, h₂⟩
  · have hs₁ := sideOK_spec (hside r₁ hr₁); rw [hq₁] at hs₁
    have hs₂ := sideOK_spec (hside r₂ hr₂); rw [hq₂] at hs₂
    have hd : r₁.d = r₂.d := by
      simp only [Tgt.go.injEq] at hq
      cases h₁d : r₁.d <;> cases h₂d : r₂.d <;> simp_all
    refine ⟨hd, ?_⟩
    simp only [ne_eq, FSym.dn.injEq, not_and]
    intro ht hi
    have e := hinj _ _ hi
    subst e
    by_cases e : r₁ = r₂
    · subst e; exact hne rfl
    · exact (hR r₁ hr₁ r₂ hr₂ e (hq₁.trans hq₂.symm)).2 ht
  · have hs₁ := sideOK_spec (hside r₁ hr₁); rw [hq₁] at hs₁
    rcases mem_symRules h₂ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
      cases h₁d : r₁.d <;> simp_all
  · have hs₂ := sideOK_spec (hside r₂ hr₂); rw [hq₂] at hs₂
    rcases mem_symRules h₁ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
      cases h₂d : r₂.d <;> simp_all
  · rcases mem_symRules h₁ with rfl | rfl | rfl | rfl | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
    rcases mem_symRules h₂ with rfl | rfl | rfl | rfl | ⟨k', _, rfl | rfl | rfl | rfl⟩ <;>
      simp_all <;> omega

end Pres

end URTM.Conv55

namespace URTM.Conv59

open URTM URTM.KState URTM.CTSH URTM.SimLemmas
open URTM.Conv55 (upd_eq upd_ne upd_upd upd_comm)

inductive WSt (Q S : Type) where
  | L
  | q (s : S)
  | lam
  | h (s : S)
  | qp (p : Q) (s : S)
  deriving DecidableEq

inductive WSym (Q S : Type) where
  | bl
  | pr (s t : S)
  | hp (p : Q) (s t : S)
  deriving DecidableEq

variable {Q P S : Type} [DecidableEq Q] [DecidableEq S]

def has (T : Machine Q P S) (p : Q) (s : S) : Bool := T.any (fun r => r.p == p && r.s == s)

def rule35 (T : Machine Q P S) (r : Rule Q P S) (p' : Q) (s u : S) : Rule (WSt Q S) P (WSym Q S) :=
  if r.d = .L then
    ⟨.q s, .hp r.p r.s u, .hp p' s r.t, .R, .go (if has T p' s then .q u else .h u)⟩
  else ⟨.q s, .hp r.p r.s u, .pr s r.t, .R, .go (.qp p' u)⟩

theorem rule35_p (T : Machine Q P S) (r : Rule Q P S) (p' : Q) (s u : S) :
    (rule35 T r p' s u).p = .q s := by unfold rule35; split <;> rfl
theorem rule35_s (T : Machine Q P S) (r : Rule Q P S) (p' : Q) (s u : S) :
    (rule35 T r p' s u).s = .hp r.p r.s u := by unfold rule35; split <;> rfl

def ruleRules (T : Machine Q P S) (ss : List S) (r : Rule Q P S) : List (Rule (WSt Q S) P (WSym Q S)) :=
  match r.q with
  | .go p' => ss.flatMap (fun s => ss.map (fun u => rule35 T r p' s u))
  | .halt _ => []

def conv (T : Machine Q P S) (s0 : S) (ss : List S) (qs qp : List Q) : Machine (WSt Q S) P (WSym Q S) :=
  [⟨.L, .bl, .bl, .R, .go (.q s0)⟩] ++
  ss.flatMap (fun s => ss.flatMap (fun t => ss.map (fun u => ⟨.q s, .pr t u, .pr s t, .R, .go (.q u)⟩))) ++
  T.flatMap (ruleRules T ss) ++
  qp.flatMap (fun p' => ss.flatMap (fun u => ss.flatMap (fun s => ss.map (fun t =>
    ⟨.qp p' u, .pr s t, .hp p' u s, .R, .go (if has T p' u then .q t else .h t)⟩)))) ++
  ss.map (fun s => ⟨.q s, .bl, .pr s s0, .R, .go .lam⟩) ++
  [⟨.lam, .bl, .bl, .L, .go .L⟩] ++
  ss.flatMap (fun s => ss.map (fun t => ⟨.L, .pr s t, .pr s t, .L, .go .L⟩)) ++
  qs.flatMap (fun p => ss.flatMap (fun s => ss.map (fun t => ⟨.L, .hp p s t, .hp p s t, .L, .go .L⟩))) ++
  ss.flatMap (fun s => ss.flatMap (fun t => ss.map (fun u => ⟨.h s, .pr t u, .pr s t, .R, .go (.h u)⟩)))

def pack (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) (i : Int) : WSym Q S :=
  if 1 ≤ i ∧ i ≤ n then
    if a + 2 * (i - 1) = x then .hp p (g x) (g (x + 1))
    else .pr (g (a + 2 * (i - 1))) (g (a + 2 * (i - 1) + 1))
  else .bl

def mix {α : Type} (cut : Int) (F G : Int → α) (i : Int) : α := if i < cut then F i else G i

def encW (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) : Cfg (WSt Q S) P (WSym Q S) :=
  { st := .go .L, pos := 0, tape := pack a n p x g }

omit [DecidableEq Q] [DecidableEq S] in
theorem pack_out {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int} (h : i < 1 ∨ n < i) :
    pack a n p x g i = .bl := by
  simp only [pack]; rw [if_neg (by omega)]

omit [DecidableEq Q] [DecidableEq S] in
theorem pack_pr {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (hx : a + 2 * (i - 1) ≠ x) :
    pack a n p x g i = .pr (g (a + 2 * (i - 1))) (g (a + 2 * (i - 1) + 1)) := by
  simp only [pack]; rw [if_pos ⟨h1, h2⟩, if_neg hx]

omit [DecidableEq Q] [DecidableEq S] in
theorem pack_hp {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (hx : a + 2 * (i - 1) = x) : pack a n p x g i = .hp p (g x) (g (x + 1)) := by
  simp only [pack]; rw [if_pos ⟨h1, h2⟩, if_pos hx]

omit [DecidableEq Q] [DecidableEq S] in
theorem mix_lt {α : Type} {cut i : Int} {F G : Int → α} (h : i < cut) : mix cut F G i = F i := by
  simp [mix, h]
omit [DecidableEq Q] [DecidableEq S] in
theorem mix_ge {α : Type} {cut i : Int} {F G : Int → α} (h : cut ≤ i) : mix cut F G i = G i := by
  simp [mix]; omega
omit [DecidableEq Q] [DecidableEq S] in
theorem mix_step {α : Type} (cut : Int) (F G : Int → α) :
    upd (mix cut F G) cut (F cut) = mix (cut + 1) F G := by
  funext i; simp only [upd, mix]
  by_cases h : i = cut
  · subst h; rw [if_pos rfl, if_pos (by omega)]
  · rw [if_neg h]; by_cases h' : i < cut
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

section Sweep
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

theorem mem_c1 : (⟨.L, .bl, .bl, .R, .go (.q s0)⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  simp [conv]
theorem mem_c2 (hS : ∀ s, s ∈ ss) (s t u : S) :
    (⟨.q s, .pr t u, .pr s t, .R, .go (.q u)⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left; left; left; left; right
  exact ⟨s, hS s, t, hS t, u, hS u, rfl⟩
theorem mem_c12 (hS : ∀ s, s ∈ ss) (s t u : S) :
    (⟨.h s, .pr t u, .pr s t, .R, .go (.h u)⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  right; exact ⟨s, hS s, t, hS t, u, hS u, rfl⟩
theorem mem_c35 (hS : ∀ s, s ∈ ss) {r : Rule Q P S} (hr : r ∈ T) {p' : Q} (hq : r.q = .go p') (s u : S) :
    rule35 T r p' s u ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left; left; left; right
  refine ⟨r, hr, ?_⟩
  simp only [ruleRules, hq, List.mem_flatMap, List.mem_map]
  exact ⟨s, hS s, u, hS u, rfl⟩
theorem mem_c67 (hS : ∀ s, s ∈ ss) {p' : Q} (hp : p' ∈ qp) (u s t : S) :
    (⟨.qp p' u, .pr s t, .hp p' u s, .R, .go (if has T p' u then .q t else .h t)⟩ :
      Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left; left; right
  exact ⟨p', hp, u, hS u, s, hS s, t, hS t, rfl⟩
theorem mem_c8 (hS : ∀ s, s ∈ ss) (s : S) :
    (⟨.q s, .bl, .pr s s0, .R, .go .lam⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left; right
  exact ⟨s, hS s, rfl⟩
theorem mem_c9 : (⟨.lam, .bl, .bl, .L, .go .L⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  left; left; left; right; trivial
theorem mem_c10 (hS : ∀ s, s ∈ ss) (s t : S) :
    (⟨.L, .pr s t, .pr s t, .L, .go .L⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; right
  exact ⟨s, hS s, t, hS t, rfl⟩
theorem mem_c11 (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs) (p : Q) (s t : S) :
    (⟨.L, .hp p s t, .hp p s t, .L, .go .L⟩ : Rule (WSt Q S) P (WSym Q S)) ∈ conv T s0 ss qs qp := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; right
  exact ⟨p, hQ p, s, hS s, t, hS t, rfl⟩

theorem sweepR (fq : S → WSt Q S)
    (hf : ∀ s t u : S, (⟨fq s, .pr t u, .pr s t, .R, .go (fq u)⟩ : Rule (WSt Q S) P (WSym Q S)) ∈
      conv T s0 ss qs qp)
    (G : Int → S) (a : Int) (F O : Int → WSym Q S) :
    ∀ (k : Nat) (i : Int), (∀ j, i ≤ j → j < i + k →
      O j = .pr (G (a + 2 * j - 2)) (G (a + 2 * j - 1)) ∧ F j = .pr (G (a + 2 * j - 3)) (G (a + 2 * j - 2))) →
    StepN (conv T s0 ss qs qp) k
      { st := .go (fq (G (a + 2 * i - 3))), pos := i, tape := mix i F O }
      { st := .go (fq (G (a + 2 * (i + k) - 3))), pos := i + k, tape := mix (i + k) F O } := by
  intro k
  induction k with
  | zero => intro i _; rw [show i + ((0 : Nat) : Int) = i by omega]; exact .refl _
  | succ k ih =>
    intro i hj
    obtain ⟨ho, hF⟩ := hj i (Int.le_refl _) (by omega)
    have s1 : Step (conv T s0 ss qs qp)
        { st := .go (fq (G (a + 2 * i - 3))), pos := i, tape := mix i F O }
        { st := .go (fq (G (a + 2 * (i + 1) - 3))), pos := i + 1, tape := mix (i + 1) F O } := by
      refine ⟨_, hf (G (a + 2 * i - 3)) (G (a + 2 * i - 2)) (G (a + 2 * i - 1)), rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), ho]
      · simp only [fire, mv]
        rw [show a + 2 * (i + 1) - 3 = a + 2 * i - 1 by omega, ← hF, mix_step]
    have := ih (i + 1) (fun j h1 h2 => hj j (by omega) (by omega))
    have := (StepN.single s1).trans this
    rw [show 1 + k = k + 1 by omega, show i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) by omega] at this
    exact this

theorem sweepL (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs) (F : Int → WSym Q S) :
    ∀ k : Nat, (∀ j : Int, 1 ≤ j → j ≤ k → F j ≠ .bl) →
    StepN (conv T s0 ss qs qp) k { st := .go .L, pos := k, tape := F } { st := .go .L, pos := 0, tape := F } := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hF
    have hne := hF (k + 1) (by omega) (Int.le_refl _)
    have s1 : Step (conv T s0 ss qs qp) { st := .go .L, pos := ((k + 1 : Nat) : Int), tape := F }
        { st := .go .L, pos := k, tape := F } := by
      cases hw : F (k + 1) with
      | bl => exact absurd hw hne
      | pr s t =>
        refine ⟨_, mem_c10 hS s t, rfl, by simp only; push_cast; exact hw, ?_⟩
        simp only [fire, mv]; congr 1
        · push_cast; omega
        · push_cast; rw [← hw, Conv55.upd_self]
      | hp p s t =>
        refine ⟨_, mem_c11 hS hQ p s t, rfl, by simp only; push_cast; exact hw, ?_⟩
        simp only [fire, mv]; congr 1
        · push_cast; omega
        · push_cast; rw [← hw, Conv55.upd_self]
    have := (StepN.single s1).trans (ih (fun j h1 h2 => hF j h1 (by omega)))
    rwa [show 1 + k = k + 1 by omega] at this

end Sweep

omit [DecidableEq Q] [DecidableEq S] in
theorem pack_pr' {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ n)
    (hx : a + 2 * i - 2 ≠ x) : pack a n p x g i = .pr (g (a + 2 * i - 2)) (g (a + 2 * i - 1)) := by
  rw [pack_pr h1 h2 (by omega)]; congr 2 <;> omega

structure Inv (s0 : S) (a : Int) (n : Nat) (x : Int) (g : Int → S) : Prop where
  even : (x - a) % 2 = 0
  lo : a ≤ x
  hi : x + 4 ≤ a + 2 * n
  out : ∀ j, (j < a ∨ a + 2 * n ≤ j) → g j = s0
  last : g (a + 2 * n - 1) = s0

def haltW (s0 : S) (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) : Cfg (WSt Q S) P (WSym Q S) :=
  { st := .go (.h s0), pos := n + 1, tape := pack a n p x g }

section Step
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

theorem prefix_sweep (hS : ∀ s, s ∈ ss) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S}
    (hI : Inv s0 a n x g) (F : Int → WSym Q S) (hF0 : ∀ j, j < 1 → F j = .bl)
    (hF : ∀ j, 1 ≤ j → j < (x - a) / 2 + 1 → F j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2))) :
    StepN (conv T s0 ss qs qp) (1 + ((x - a) / 2).toNat) (encW a n p x g)
      { st := .go (.q (g (x - 1))), pos := (x - a) / 2 + 1, tape := mix ((x - a) / 2 + 1) F (pack a n p x g) } := by
  have hlo := hI.lo
  have hhi := hI.hi
  have hev := hI.even
  have hx : a + 2 * ((x - a) / 2) = x := by omega
  have s1 : Step (conv T s0 ss qs qp) (encW a n p x g)
      { st := .go (.q (g (a + 2 * 1 - 3))), pos := 1, tape := mix 1 F (pack a n p x g) } := by
    refine ⟨_, mem_c1, rfl, ?_, ?_⟩
    · simp only [encW]; exact pack_out (by omega)
    · simp only [encW, fire, mv]
      congr 1
      · rw [hI.out (a + 2 * 1 - 3) (by omega)]
      · funext i; simp only [upd, mix]
        by_cases h : i = 0
        · subst h; simp [hF0 0 (by omega)]
        · rw [if_neg h]; by_cases h' : i < 1
          · rw [if_pos h', hF0 i h', pack_out (by omega)]
          · rw [if_neg h']
  have s2 := sweepR (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) WSt.q (mem_c2 hS) g a F
    (pack a n p x g) ((x - a) / 2).toNat 1 (by
      intro j h1 h2
      refine ⟨pack_pr' h1 (by omega) (by omega), hF j h1 (by omega)⟩)
  have := (StepN.single s1).trans s2
  rw [show (1 : Int) + (((x - a) / 2).toNat : Int) = (x - a) / 2 + 1 by omega,
    show a + 2 * ((x - a) / 2 + 1) - 3 = x - 1 by omega] at this
  exact this

theorem suffix_q (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs) {a : Int} {n : Nat} {g : Int → S}
    (O F : Int → WSym Q S) (i0 : Int) (_h0 : 1 ≤ i0) (h1 : i0 ≤ n + 1)
    (hmid : ∀ j, i0 ≤ j → j < n + 1 →
      O j = .pr (g (a + 2 * j - 2)) (g (a + 2 * j - 1)) ∧ F j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2)))
    (hlast : g (a + 2 * n - 1) = s0) (hFn : F (n + 1) = .pr s0 s0)
    (hOout : ∀ j : Int, (n : Int) + 1 ≤ j → O j = .bl) (hFout : ∀ j : Int, (n : Int) + 2 ≤ j → F j = .bl)
    (hFne : ∀ j : Int, 1 ≤ j → j ≤ (n + 1 : Nat) → F j ≠ .bl) (_hF0 : F 0 = .bl) :
    ∃ k, StepN (conv T s0 ss qs qp) (k + 1)
      { st := .go (.q (g (a + 2 * i0 - 3))), pos := i0, tape := mix i0 F O }
      { st := .go .L, pos := 0, tape := F } := by
  have s1 := sweepR (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) WSt.q (mem_c2 hS) g a F O
    (n + 1 - i0).toNat i0 (fun j h1 h2 => hmid j h1 (by omega))
  rw [show i0 + ((n + 1 - i0).toNat : Int) = n + 1 by omega, show a + 2 * ((n : Int) + 1) - 3 = a + 2 * n - 1 by omega,
    hlast] at s1
  have s2 : Step (conv T s0 ss qs qp) { st := .go (.q s0), pos := (n : Int) + 1, tape := mix (n + 1) F O }
      { st := .go .lam, pos := n + 2, tape := mix (n + 2) F O } := by
    refine ⟨_, mem_c8 hS s0, rfl, ?_, ?_⟩
    · simp only; rw [mix_ge (Int.le_refl _), hOout _ (Int.le_refl _)]
    · simp only [fire, mv]; rw [← hFn, mix_step, show (n : Int) + 1 + 1 = n + 2 by omega]
  have s3 : Step (conv T s0 ss qs qp) { st := .go .lam, pos := (n : Int) + 2, tape := mix (n + 2) F O }
      { st := .go .L, pos := ((n + 1 : Nat) : Int), tape := F } := by
    refine ⟨_, mem_c9, rfl, ?_, ?_⟩
    · simp only; rw [mix_ge (Int.le_refl _), hOout _ (by omega)]
    · simp only [fire, mv]; congr 1
      · push_cast; omega
      · funext i; simp only [upd, mix]
        by_cases h : i = n + 2
        · subst h; rw [if_pos rfl, hFout _ (Int.le_refl _)]
        · rw [if_neg h]; by_cases h' : i < n + 2
          · rw [if_pos h']
          · rw [if_neg h', hOout _ (by omega), hFout _ (by omega)]
  have s4 := sweepL (T := T) (s0 := s0) (qp := qp) hS hQ F (n + 1) hFne
  refine ⟨(n + 1 - i0).toNat + 1 + 1 + n, ?_⟩
  have := s1.trans ((StepN.single s2).trans ((StepN.single s3).trans s4))
  rwa [show (n + 1 - i0).toNat + (1 + (1 + (n + 1))) = (n + 1 - i0).toNat + 1 + 1 + n + 1 by omega] at this

theorem suffix_h (hS : ∀ s, s ∈ ss) {a : Int} {n : Nat} {g : Int → S}
    (O F : Int → WSym Q S) (i0 : Int) (h1 : i0 ≤ n + 1)
    (hmid : ∀ j, i0 ≤ j → j < n + 1 →
      O j = .pr (g (a + 2 * j - 2)) (g (a + 2 * j - 1)) ∧ F j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2)))
    (hlast : g (a + 2 * n - 1) = s0) :
    ∃ k, StepN (conv T s0 ss qs qp) k
      { st := .go (.h (g (a + 2 * i0 - 3))), pos := i0, tape := mix i0 F O }
      { st := .go (.h s0), pos := n + 1, tape := mix (n + 1) F O } := by
  have s1 := sweepR (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) WSt.h (mem_c12 hS) g a F O
    (n + 1 - i0).toNat i0 (fun j h1 h2 => hmid j h1 (by omega))
  rw [show i0 + ((n + 1 - i0).toNat : Int) = n + 1 by omega, show a + 2 * ((n : Int) + 1) - 3 = a + 2 * n - 1 by omega,
    hlast] at s1
  exact ⟨_, s1⟩

end Step

section Step2
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

omit [DecidableEq Q] [DecidableEq S] in
theorem inv_step {a : Int} {n : Nat} {x : Int} {g : Int → S} (hI : Inv s0 a n x g) (t : S) (x' : Int)
    (hx' : x' = x + 1 ∨ x' = x - 1) : Inv s0 (a - 1) (n + 1) x' (upd g x t) := by
  have hlo := hI.lo; have hhi := hI.hi; have hev := hI.even
  refine ⟨by omega, by omega, by push_cast; omega, fun j hj => ?_, ?_⟩
  · rw [upd_ne _ _ (by push_cast at hj; omega)]; exact hI.out j (by push_cast at hj; omega)
  · push_cast
    rw [upd_ne _ _ (by omega)]; exact hI.out _ (by omega)

omit [DecidableEq Q] [DecidableEq S] in

theorem mix_trunc {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} (O : Int → WSym Q S)
    (hO : ∀ j : Int, (n : Int) + 1 ≤ j → O j = .bl) :
    mix ((n : Int) + 1) (pack a (n + 1) p x g) O = pack a n p x g := by
  funext i; simp only [mix]
  by_cases h : i < (n : Int) + 1
  · rw [if_pos h]; unfold pack
    by_cases h1 : 1 ≤ i
    · have e1 : 1 ≤ i ∧ i ≤ ((n + 1 : Nat) : Int) := ⟨h1, by push_cast; omega⟩
      have e2 : 1 ≤ i ∧ i ≤ (n : Int) := ⟨h1, by omega⟩
      rw [if_pos e1, if_pos e2]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h, hO i (by omega), pack_out (by omega)]

theorem step_sim (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs)
    (hqp : ∀ r ∈ T, ∀ p', r.q = .go p' → r.d = .R → p' ∈ qp)
    {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} (hI : Inv s0 a n x g)
    {r : Rule Q P S} (hr : r ∈ T) (hp : r.p = p) (hs : g x = r.s) {p' : Q} (hq : r.q = .go p')
    (x' : Int) (hx' : (r.d = .R ∧ x' = x + 1) ∨ (r.d = .L ∧ x' = x - 1)) :
    (has T p' (upd g x r.t x') = true →
      ∃ k, StepN (conv T s0 ss qs qp) (k + 1) (encW a n p x g) (encW (a - 1) (n + 1) p' x' (upd g x r.t))) ∧
    (has T p' (upd g x r.t x') = false →
      ∃ k, StepN (conv T s0 ss qs qp) (k + 1) (encW a n p x g) (haltW s0 (a - 1) n p' x' (upd g x r.t))) := by
  have hlo := hI.lo; have hhi := hI.hi; have hev := hI.even
  have hx : a + 2 * ((x - a) / 2) = x := by omega
  have hxx : x' = x + 1 ∨ x' = x - 1 := by rcases hx' with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hOout : ∀ j : Int, (n : Int) + 1 ≤ j → pack a n p x g j = .bl := fun j h => pack_out (by omega)
  have hOpr : ∀ j : Int, 1 ≤ j → j ≤ n → j ≠ (x - a) / 2 + 1 →
      pack a n p x g j = .pr (g (a + 2 * j - 2)) (g (a + 2 * j - 1)) :=
    fun j h1 h2 h3 => pack_pr' h1 h2 (by omega)
  have hOhp : pack a n p x g ((x - a) / 2 + 1) = .hp p (g x) (g (x + 1)) :=
    pack_hp (by omega) (by omega) (by omega)
  have hFout : ∀ j : Int, (n : Int) + 2 ≤ j → pack (a - 1) (n + 1) p' x' (upd g x r.t) j = .bl :=
    fun j h => pack_out (by push_cast; omega)
  have hF0 : ∀ j : Int, j < 1 → pack (a - 1) (n + 1) p' x' (upd g x r.t) j = .bl :=
    fun j h => pack_out (by omega)
  have hFne : ∀ j : Int, 1 ≤ j → j ≤ ((n + 1 : Nat) : Int) → pack (a - 1) (n + 1) p' x' (upd g x r.t) j ≠ .bl := by
    intro j h1 h2; simp only [pack]; rw [if_pos ⟨h1, h2⟩]; split <;> nofun
  have hFpr : ∀ j : Int, 1 ≤ j → j ≤ (n : Int) + 1 → a + 2 * j - 3 ≠ x' → a + 2 * j - 3 ≠ x →
      a + 2 * j - 2 ≠ x →
      pack (a - 1) (n + 1) p' x' (upd g x r.t) j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2)) := by
    intro j h1 h2 h3 h4 h5
    rw [pack_pr' h1 (by push_cast; omega) (by omega), upd_ne _ _ (by omega), upd_ne _ _ (by omega)]
    congr 2 <;> omega
  have hFn : pack (a - 1) (n + 1) p' x' (upd g x r.t) ((n : Int) + 1) = .pr s0 s0 := by
    rw [hFpr _ (by omega) (Int.le_refl _) (by omega) (by omega) (by omega),
      show a + 2 * ((n : Int) + 1) - 3 = a + 2 * n - 1 by omega, hI.last,
      show a + 2 * ((n : Int) + 1) - 2 = a + 2 * n by omega, hI.out _ (by omega)]
  have hpre := prefix_sweep (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) hS (p := p) hI
    (pack (a - 1) (n + 1) p' x' (upd g x r.t)) hF0
    (fun j h1 h2 => hFpr j h1 (by omega) (by omega) (by omega) (by omega))
  have hlast := hI.last
  have fin : ∀ (i0 : Int), (x - a) / 2 + 2 ≤ i0 → i0 ≤ (n : Int) + 1 →
      (∀ j, i0 ≤ j → j < (n : Int) + 1 →
        pack (a - 1) (n + 1) p' x' (upd g x r.t) j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2))) →
      ∀ k₀, StepN (conv T s0 ss qs qp) (k₀ + 1) (encW a n p x g)
        { st := .go ((if has T p' (upd g x r.t x') then WSt.q else WSt.h) (g (a + 2 * i0 - 3))),
          pos := i0, tape := mix i0 (pack (a - 1) (n + 1) p' x' (upd g x r.t)) (pack a n p x g) } →
      (has T p' (upd g x r.t x') = true →
        ∃ k, StepN (conv T s0 ss qs qp) (k + 1) (encW a n p x g) (encW (a - 1) (n + 1) p' x' (upd g x r.t))) ∧
      (has T p' (upd g x r.t x') = false →
        ∃ k, StepN (conv T s0 ss qs qp) (k + 1) (encW a n p x g) (haltW s0 (a - 1) n p' x' (upd g x r.t))) := by
    intro i0 hi0 hi1 hF k₀ h₀
    have hmid : ∀ j, i0 ≤ j → j < (n : Int) + 1 →
        pack a n p x g j = .pr (g (a + 2 * j - 2)) (g (a + 2 * j - 1)) ∧
        pack (a - 1) (n + 1) p' x' (upd g x r.t) j = .pr (g (a + 2 * j - 3)) (g (a + 2 * j - 2)) :=
      fun j h1 h2 => ⟨hOpr j (by omega) (by omega) (by omega), hF j h1 h2⟩
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · rw [hh, if_pos rfl] at h₀
      obtain ⟨k, hk⟩ := suffix_q (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) hS hQ
        (pack a n p x g) _ i0 (by omega) hi1 hmid hlast hFn hOout hFout hFne (hF0 0 (by omega))
      exact ⟨k₀ + 1 + k, by have := h₀.trans hk; rwa [show k₀ + 1 + (k + 1) = k₀ + 1 + k + 1 by omega] at this⟩
    · rw [hh, if_neg (by simp)] at h₀
      obtain ⟨k, hk⟩ := suffix_h (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) hS
        (pack a n p x g) _ i0 hi1 hmid hlast
      refine ⟨k₀ + k, ?_⟩
      have := h₀.trans hk
      rw [show k₀ + 1 + k = k₀ + k + 1 by omega] at this
      rw [haltW, ← mix_trunc (pack a n p x g) hOout]; exact this
  rcases hx' with ⟨hdR, hR⟩ | ⟨hdL, hL⟩
  ·
    have s1 : Step (conv T s0 ss qs qp)
        { st := .go (.q (g (x - 1))), pos := (x - a) / 2 + 1,
          tape := mix ((x - a) / 2 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t)) (pack a n p x g) }
        { st := .go (.qp p' (g (x + 1))), pos := (x - a) / 2 + 1 + 1,
          tape := mix ((x - a) / 2 + 1 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t)) (pack a n p x g) } := by
      have hρ := mem_c35 (s0 := s0) (qs := qs) (qp := qp) hS hr hq (g (x - 1)) (g (x + 1))
      unfold rule35 at hρ
      rw [if_neg (by rw [hdR]; nofun)] at hρ
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), hOhp, hp, hs]
      · simp only [fire, mv]
        rw [← mix_step]; congr 2
        rw [pack_pr' (i := (x - a) / 2 + 1) (by omega) (by push_cast; omega) (by omega),
          show a - 1 + 2 * ((x - a) / 2 + 1) - 2 = x - 1 by omega,
          show a - 1 + 2 * ((x - a) / 2 + 1) - 1 = x by omega, upd_ne _ _ (by omega), upd_eq]
    have s2 : Step (conv T s0 ss qs qp)
        { st := .go (.qp p' (g (x + 1))), pos := (x - a) / 2 + 1 + 1,
          tape := mix ((x - a) / 2 + 1 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t)) (pack a n p x g) }
        { st := .go ((if has T p' (upd g x r.t x') then WSt.q else WSt.h)
            (g (a + 2 * ((x - a) / 2 + 1 + 1 + 1) - 3))),
          pos := (x - a) / 2 + 1 + 1 + 1,
          tape := mix ((x - a) / 2 + 1 + 1 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t))
            (pack a n p x g) } := by
      have hρ := mem_c67 (T := T) (s0 := s0) (qs := qs) hS (hqp r hr p' hq hdR) (g (x + 1)) (g (x + 2))
        (g (x + 3))
      have e1 : upd g x r.t x' = g (x + 1) := by rw [hR, upd_ne _ _ (by omega)]
      have e2 : a + 2 * ((x - a) / 2 + 1 + 1 + 1) - 3 = x + 3 := by omega
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), hOpr _ (by omega) (by omega) (by omega)]
        congr 1 <;> congr 1 <;> omega
      · simp only [fire, mv]
        rw [← mix_step, e1, e2]
        congr 1
        · split <;> rfl
        · congr 1
          rw [pack_hp (by omega) (by push_cast; omega) (by omega), hR, upd_ne _ _ (by omega),
            upd_ne _ _ (by omega), show x + 1 + 1 = x + 2 by omega]
    have := hpre.trans ((StepN.single s1).trans (StepN.single s2))
    refine fin ((x - a) / 2 + 1 + 1 + 1) (by omega) (by omega) (fun j h1 h2 =>
      hFpr j (by omega) (by omega) (by omega) (by omega) (by omega)) (((x - a) / 2).toNat + 2) ?_
    rwa [show 1 + ((x - a) / 2).toNat + (1 + 1) = ((x - a) / 2).toNat + 2 + 1 by omega] at this
  ·
    have e1 : upd g x r.t x' = g (x - 1) := by rw [hL, upd_ne _ _ (by omega)]
    have s1 : Step (conv T s0 ss qs qp)
        { st := .go (.q (g (x - 1))), pos := (x - a) / 2 + 1,
          tape := mix ((x - a) / 2 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t)) (pack a n p x g) }
        { st := .go ((if has T p' (upd g x r.t x') then WSt.q else WSt.h)
            (g (a + 2 * ((x - a) / 2 + 1 + 1) - 3))),
          pos := (x - a) / 2 + 1 + 1,
          tape := mix ((x - a) / 2 + 1 + 1) (pack (a - 1) (n + 1) p' x' (upd g x r.t))
            (pack a n p x g) } := by
      have hρ := mem_c35 (s0 := s0) (qs := qs) (qp := qp) hS hr hq (g (x - 1)) (g (x + 1))
      unfold rule35 at hρ
      rw [if_pos hdL] at hρ
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), hOhp, hp, hs]
      · simp only [fire, mv]
        rw [← mix_step, e1, show a + 2 * ((x - a) / 2 + 1 + 1) - 3 = x + 1 by omega]
        congr 1
        · split <;> rfl
        · congr 1
          rw [pack_hp (by omega) (by push_cast; omega) (by omega), hL, upd_ne _ _ (by omega),
            show x - 1 + 1 = x by omega, upd_eq]
    have := hpre.trans (StepN.single s1)
    refine fin ((x - a) / 2 + 1 + 1) (by omega) (by omega) (fun j h1 h2 =>
      hFpr j (by omega) (by omega) (by omega) (by omega) (by omega)) (((x - a) / 2).toNat + 1) ?_
    rwa [show 1 + ((x - a) / 2).toNat + 1 = ((x - a) / 2).toNat + 1 + 1 by omega] at this

end Step2

section Spec
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

theorem mem_conv {ρ : Rule (WSt Q S) P (WSym Q S)} (h : ρ ∈ conv T s0 ss qs qp) :
    ρ = ⟨.L, .bl, .bl, .R, .go (.q s0)⟩ ∨
    (∃ s t u, ρ = ⟨.q s, .pr t u, .pr s t, .R, .go (.q u)⟩) ∨
    (∃ r ∈ T, ∃ p', r.q = .go p' ∧ ∃ s u, ρ = rule35 T r p' s u) ∨
    (∃ p' u s t, ρ = ⟨.qp p' u, .pr s t, .hp p' u s, .R, .go (if has T p' u then .q t else .h t)⟩) ∨
    (∃ s, ρ = ⟨.q s, .bl, .pr s s0, .R, .go .lam⟩) ∨
    ρ = ⟨.lam, .bl, .bl, .L, .go .L⟩ ∨
    (∃ s t, ρ = ⟨.L, .pr s t, .pr s t, .L, .go .L⟩) ∨
    (∃ p s t, ρ = ⟨.L, .hp p s t, .hp p s t, .L, .go .L⟩) ∨
    (∃ s t u, ρ = ⟨.h s, .pr t u, .pr s t, .R, .go (.h u)⟩) := by
  unfold conv at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (((((((h | ⟨s, _, t, _, u, _, h⟩) | ⟨r, hr, h⟩) | ⟨p', _, u, _, s, _, t, _, h⟩) | ⟨s, _, h⟩) | h) |
    ⟨s, _, t, _, h⟩) | ⟨p, _, s, _, t, _, h⟩) | ⟨s, _, t, _, u, _, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨s, t, u, h.symm⟩)
  · simp only [ruleRules] at h
    split at h
    · rename_i p' hq
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨s, _, u, _, h⟩ := h
      exact .inr (.inr (.inl ⟨r, hr, p', hq, s, u, h.symm⟩))
    · simp at h
  · exact .inr (.inr (.inr (.inl ⟨p', u, s, t, h.symm⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨s, h.symm⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, h.symm⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨p, s, t, h.symm⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, t, u, h.symm⟩)))))))

theorem haltW_halted (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) :
    Halted (conv T s0 ss qs qp) (haltW s0 a n p x g) := by
  intro c' ⟨ρ, hρ, hst, hs, _⟩
  simp only [haltW] at hst hs
  rw [pack_out (by omega)] at hs
  rcases mem_conv hρ with rfl | ⟨_, _, _, rfl⟩ | ⟨r, _, p', _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl |
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · cases hst
  · cases hs
  · rw [rule35_s] at hs; cases hs
  · cases hs
  · cases hst
  · cases hst
  · cases hs
  · cases hs
  · cases hs

theorem has_iff (T : Machine Q P S) (p : Q) (s : S) : has T p s = true ↔ ∃ r ∈ T, r.p = p ∧ r.s = s := by
  simp [has, List.any_eq_true]

def immW (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) : Cfg (WSt Q S) P (WSym Q S) :=
  { st := .go (.q (g (x - 1))), pos := (x - a) / 2 + 1,
    tape := mix ((x - a) / 2 + 1) (pack (a - 1) n p x g) (pack a n p x g) }

theorem imm_sim (hS : ∀ s, s ∈ ss) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} (hI : Inv s0 a n x g)
    (hh : has T p (g x) = false) :
    ∃ k, StepN (conv T s0 ss qs qp) k (encW a n p x g) (immW a n p x g) ∧
      Halted (conv T s0 ss qs qp) (immW a n p x g) := by
  have hlo := hI.lo; have hhi := hI.hi; have hev := hI.even
  refine ⟨_, prefix_sweep (T := T) (s0 := s0) (ss := ss) (qs := qs) (qp := qp) hS (p := p) hI _
    (fun j h => pack_out (by omega)) (fun j h1 h2 => ?_), ?_⟩
  · rw [pack_pr' h1 (by omega) (by omega)]; congr 2 <;> omega
  · intro c' ⟨ρ, hρ, hst, hs, _⟩
    simp only [immW] at hst hs
    rw [mix_ge (Int.le_refl _), pack_hp (by omega) (by omega) (by omega)] at hs
    rcases mem_conv hρ with rfl | ⟨_, _, _, rfl⟩ | ⟨r, hr, p', _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl |
      ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · cases hst
    · cases hs
    · rw [rule35_s] at hs
      simp only [WSym.hp.injEq] at hs
      have : has T p (g x) = true := (has_iff T p (g x)).mpr ⟨r, hr, hs.1.symm, hs.2.1.symm⟩
      rw [hh] at this; cases this
    · cases hst
    · cases hs
    · cases hst
    · cases hst
    · cases hst
    · cases hst

theorem conv_det (hT : Deterministic T) : Deterministic (conv T s0 ss qs qp) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hp hs
  rcases mem_conv h₁ with rfl | ⟨a₁, b₁, c₁, rfl⟩ | ⟨r₁, hr₁, p₁, hq₁, s₁, u₁, rfl⟩ | ⟨a₁, b₁, c₁, d₁, rfl⟩ |
    ⟨a₁, rfl⟩ | rfl | ⟨a₁, b₁, rfl⟩ | ⟨a₁, b₁, c₁, rfl⟩ | ⟨a₁, b₁, c₁, rfl⟩ <;>
  rcases mem_conv h₂ with rfl | ⟨a₂, b₂, c₂, rfl⟩ | ⟨r₂, hr₂, p₂, hq₂, s₂, u₂, rfl⟩ | ⟨a₂, b₂, c₂, d₂, rfl⟩ |
    ⟨a₂, rfl⟩ | rfl | ⟨a₂, b₂, rfl⟩ | ⟨a₂, b₂, c₂, rfl⟩ | ⟨a₂, b₂, c₂, rfl⟩ <;>
  simp only [rule35_p, rule35_s] at hp hs <;>
  first
  | exact hne rfl
  | (cases hp; done)
  | (cases hs; done)
  | skip

  all_goals first
    | (simp only [WSt.q.injEq, WSt.h.injEq, WSt.qp.injEq, WSym.pr.injEq, WSym.hp.injEq] at hp hs
       first
       | (obtain ⟨rfl, rfl⟩ := hs; subst hp; exact hne rfl)
       | (obtain ⟨rfl, rfl⟩ := hp; obtain ⟨rfl, rfl⟩ := hs; exact hne rfl)
       | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact hne rfl)
       | (subst hp; obtain ⟨hp', hs', rfl⟩ := hs
          have e : r₁ = r₂ := Classical.byContradiction fun e => hT r₁ hr₁ r₂ hr₂ e hp' hs'
          subst e; rw [hq₁] at hq₂; cases hq₂; exact hne rfl))

end Spec

section Run
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

structure Hyp (T : Machine Q P S) (s0 : S) (ss : List S) (qs qp : List Q) : Prop where
  hS : ∀ s, s ∈ ss
  hQ : ∀ q, q ∈ qs

  hG : ∀ r ∈ T, r.q.isGo = true ∧ r.d ≠ .Z

  hqp : ∀ r ∈ T, ∀ p', r.q = .go p' → r.d = .R → p' ∈ qp

def W (a0 : Int) (n0 : Nat) (k : Nat) (c : Cfg Q P S) : Cfg (WSt Q S) P (WSym Q S) :=
  match c.st with
  | .go p => encW (a0 - k) (n0 + k) p c.pos c.tape
  | .halt h => { st := .halt h, pos := 0, tape := fun _ => .bl }

def E (s0 : S) (a0 : Int) (n0 : Nat) (N : Nat) (e : Cfg Q P S) : Cfg (WSt Q S) P (WSym Q S) :=
  match e.st with
  | .go p => if N = 0 then immW a0 n0 p e.pos e.tape else haltW s0 (a0 - N) (n0 + N - 1) p e.pos e.tape
  | .halt h => { st := .halt h, pos := 0, tape := fun _ => .bl }

theorem run_sim (H : Hyp T s0 ss qs qp) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q} (hc0 : c0.st = .go p0)
    (hI : Inv s0 a0 n0 c0.pos c0.tape) :
    ∀ N {c : Cfg Q P S}, StepN T N c0 c →
      (∃ p, c.st = .go p ∧ Inv s0 (a0 - N) (n0 + N) c.pos c.tape) ∧
      (∀ p, c.st = .go p → (N = 0 ∨ has T p (c.tape c.pos) = true) →
        ∃ M, N ≤ M ∧ StepN (conv T s0 ss qs qp) M (W a0 n0 0 c0) (W a0 n0 N c)) := by
  intro N
  induction N with
  | zero =>
    intro c h
    cases h
    refine ⟨⟨p0, hc0, by simpa using hI⟩, fun p hp _ => ⟨0, Nat.le_refl _, ?_⟩⟩
    exact .refl _
  | succ N ih =>
    intro c h
    obtain ⟨c₁, h₁, r, hr, hst, hs, rfl⟩ := StepN.last h
    obtain ⟨⟨p₁, hp₁, hI₁⟩, hrun⟩ := ih h₁
    have hgo := (H.hG r hr)
    obtain ⟨p', hq⟩ : ∃ p', r.q = .go p' := by
      cases hq : r.q with
      | go q => exact ⟨q, rfl⟩
      | halt _ => rw [hq] at hgo; cases hgo.1
    have hdir : (r.d = .R ∧ c₁.pos + mv r.d = c₁.pos + 1) ∨ (r.d = .L ∧ c₁.pos + mv r.d = c₁.pos - 1) := by
      cases hd : r.d with
      | L => right; simp [mv]; omega
      | Z => exact absurd hd hgo.2
      | R => left; simp [mv]
    have hI' : Inv s0 (a0 - ((N + 1 : Nat) : Int)) (n0 + (N + 1)) (c₁.pos + mv r.d) (upd c₁.tape c₁.pos r.t) := by
      have := inv_step hI₁ r.t (c₁.pos + mv r.d) (by rcases hdir with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
      push_cast; rwa [show a0 - (N : Int) - 1 = a0 - ((N : Int) + 1) by omega,
        show n0 + N + 1 = n0 + (N + 1) by omega] at this
    have hr' : r.p = p₁ := by rw [hp₁] at hst; injection hst with h; exact h.symm
    refine ⟨⟨p', by simp [fire, hq], by simpa [fire] using hI'⟩, fun p hp hh => ?_⟩
    have hp' : p = p' := by simp [fire, hq] at hp; exact hp.symm
    subst hp'
    have hh' : has T p (upd c₁.tape c₁.pos r.t (c₁.pos + mv r.d)) = true := by
      rcases hh with h0 | h0
      · omega
      · simpa [fire] using h0
    obtain ⟨M₁, hM₁, hs₁⟩ := hrun p₁ hp₁ (.inr ((has_iff T p₁ _).mpr ⟨r, hr, hr', hs.symm⟩))
    have hstep := (step_sim (s0 := s0) (ss := ss) (qs := qs) (qp := qp) H.hS H.hQ H.hqp hI₁ hr hr' hs hq
      (c₁.pos + mv r.d) hdir).1 hh'
    obtain ⟨k, hk⟩ := hstep
    refine ⟨M₁ + (k + 1), by omega, ?_⟩
    have hW : W a0 n0 N c₁ = encW (a0 - N) (n0 + N) p₁ c₁.pos c₁.tape := by simp [W, hp₁]
    rw [hW] at hs₁
    have := hs₁.trans hk
    have hW' : W a0 n0 (N + 1) (fire r c₁) =
        encW (a0 - N - 1) (n0 + N + 1) p (c₁.pos + mv r.d) (upd c₁.tape c₁.pos r.t) := by
      simp only [W, fire, hq]
      rw [show a0 - ((N + 1 : Nat) : Int) = a0 - (N : Int) - 1 by push_cast; omega,
        show n0 + (N + 1) = n0 + N + 1 by omega]
    rw [hW']; exact this

theorem halts_sim (H : Hyp T s0 ss qs qp) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q} (hc0 : c0.st = .go p0)
    (hI : Inv s0 a0 n0 c0.pos c0.tape) {N : Nat} {e : Cfg Q P S} (h : HaltsIn T N c0 e) :
    ∃ M, N ≤ M ∧ HaltsIn (conv T s0 ss qs qp) M (W a0 n0 0 c0) (E s0 a0 n0 N e) := by
  obtain ⟨hs, hh⟩ := h
  have hnot : ∀ p, e.st = .go p → has T p (e.tape e.pos) = false := by
    intro p hp
    cases h' : has T p (e.tape e.pos) with
    | false => rfl
    | true =>
      obtain ⟨r, hr, hrp, hrs⟩ := (has_iff T p _).mp h'
      exact absurd ⟨r, hr, by rw [hp, hrp], hrs.symm, rfl⟩ (hh (fire r e))
  cases N with
  | zero =>
    cases hs
    have hh0 := hnot p0 hc0
    obtain ⟨k, hk, hH⟩ := imm_sim (T := T) (s0 := s0) (qs := qs) (qp := qp) H.hS hI hh0
    have hW : W a0 n0 0 c0 = encW a0 n0 p0 c0.pos c0.tape := by simp [W, hc0]
    have hE : E s0 a0 n0 0 c0 = immW a0 n0 p0 c0.pos c0.tape := by simp [E, hc0]
    refine ⟨k, Nat.zero_le _, ?_, ?_⟩
    · rw [hW, hE]; exact hk
    · rw [hE]; exact hH
  | succ N =>
    obtain ⟨c₁, h₁, r, hr, hst, hsr, rfl⟩ := StepN.last hs
    obtain ⟨⟨p₁, hp₁, hI₁⟩, hrun⟩ := run_sim H hc0 hI N h₁
    have hgo := H.hG r hr
    obtain ⟨p', hq⟩ : ∃ p', r.q = .go p' := by
      cases hq : r.q with
      | go q => exact ⟨q, rfl⟩
      | halt _ => rw [hq] at hgo; cases hgo.1
    have hr' : r.p = p₁ := by rw [hp₁] at hst; injection hst with h; exact h.symm
    obtain ⟨M₁, hM₁, hs₁⟩ := hrun p₁ hp₁ (.inr ((has_iff T p₁ _).mpr ⟨r, hr, hr', hsr.symm⟩))
    have hne := hnot p' (by simp [fire, hq])
    simp only [fire] at hne
    have hdir : (r.d = .R ∧ c₁.pos + mv r.d = c₁.pos + 1) ∨ (r.d = .L ∧ c₁.pos + mv r.d = c₁.pos - 1) := by
      cases hd : r.d with
      | L => right; simp [mv]; omega
      | Z => exact absurd hd hgo.2
      | R => left; simp [mv]
    obtain ⟨k, hk⟩ := (step_sim (s0 := s0) (ss := ss) (qs := qs) (qp := qp) H.hS H.hQ H.hqp hI₁ hr hr'
      hsr hq (c₁.pos + mv r.d) hdir).2 hne
    refine ⟨M₁ + (k + 1), by omega, ?_, ?_⟩
    · have hW : W a0 n0 N c₁ = encW (a0 - N) (n0 + N) p₁ c₁.pos c₁.tape := by simp [W, hp₁]
      rw [hW] at hs₁
      have := hs₁.trans hk
      simp only [E, fire, hq, Nat.add_one_ne_zero, if_false]
      rw [show a0 - ((N + 1 : Nat) : Int) = a0 - (N : Int) - 1 by push_cast; omega,
        show n0 + (N + 1) - 1 = n0 + N by omega]
      exact this
    · simp only [E, fire, hq, Nat.add_one_ne_zero, if_false]
      exact haltW_halted _ _ _ _ _

theorem conv_simulates {α : Type} (H : Hyp T s0 ss qs qp) (hD : Deterministic (conv T s0 ss qs qp))
    {a0 : Int} {n0 : Nat} (Halts : α → Prop) (a : Cfg Q P S) {p0 : Q} (ha : a.st = .go p0)
    (hI : Inv s0 a0 n0 a.pos a.tape) (fin : α → Cfg Q P S)
    (hsim :
      (∀ x, Halts x → ∃ N, HaltsIn T N a (fin x)) ∧
      (∀ N e, HaltsIn T N a e → ∃ x, Halts x ∧ e = fin x)) :
    (∀ y : α × Nat, (Halts y.1 ∧ ∃ N', HaltsIn T y.2 a (fin y.1) ∧ N' = y.2) →
      ∃ M, HaltsIn (conv T s0 ss qs qp) M (W a0 n0 0 a) (E s0 a0 n0 y.2 (fin y.1))) ∧
    (∀ M e, HaltsIn (conv T s0 ss qs qp) M (W a0 n0 0 a) e →
      ∃ y : α × Nat, (Halts y.1 ∧ ∃ N', HaltsIn T y.2 a (fin y.1) ∧ N' = y.2) ∧
        e = E s0 a0 n0 y.2 (fin y.1)) := by
  have run : (∀ n e, ¬ HaltsIn T n a e) → ∀ N b, StepN T N a b →
      ∃ M, N ≤ M ∧ ∃ b', StepN (conv T s0 ss qs qp) M (W a0 n0 0 a) b' := by
    intro hn N b hb
    obtain ⟨⟨p, hp, _⟩, hrun⟩ := run_sim H ha hI N hb
    have hhas : has T p (b.tape b.pos) = true := by
      cases hc : has T p (b.tape b.pos) with
      | true => rfl
      | false =>
        refine absurd ⟨hb, fun c' ⟨r, hr, hst, hs, _⟩ => ?_⟩ (hn _ _)
        have := (has_iff T p _).mpr ⟨r, hr, by rw [hp] at hst; injection hst with h; exact h.symm, hs.symm⟩
        rw [hc] at this; cases this
    obtain ⟨M', hM', hs⟩ := hrun p hp (.inr hhas)
    exact ⟨M', hM', _, hs⟩
  refine ⟨fun ⟨x, N⟩ ⟨_, _, hN, _⟩ => ?_, fun M e he => ?_⟩
  · obtain ⟨M, _, hM⟩ := halts_sim H ha hI hN
    exact ⟨M, hM⟩
  · obtain ⟨n, e₀, h₀, rfl⟩ := back_of_fwd hD (E s0 a0 n0)
      (fun _ _ h => let ⟨M, _, hM⟩ := halts_sim H ha hI h; ⟨M, hM⟩) run M e he
    obtain ⟨x, hx, rfl⟩ := hsim.2 n e₀ h₀
    exact ⟨(x, n), ⟨hx, n, h₀, rfl⟩, rfl⟩

end Run

section Lookup
variable {T : Machine Q P S} {s0 : S} {ss : List S} {qs qp : List Q}

def hatLookup (T : Machine Q P S) (s0 : S) (qp : List Q) : WSt Q S → WSym Q S → Option (Rule (WSt Q S) P (WSym Q S))
  | .L, .bl => some ⟨.L, .bl, .bl, .R, .go (.q s0)⟩
  | .L, .pr s t => some ⟨.L, .pr s t, .pr s t, .L, .go .L⟩
  | .L, .hp p s t => some ⟨.L, .hp p s t, .hp p s t, .L, .go .L⟩
  | .q s, .pr t u => some ⟨.q s, .pr t u, .pr s t, .R, .go (.q u)⟩
  | .q s, .hp p t u =>
    match T.find? (fun r => r.p == p && r.s == t) with
    | some r => match r.q with
      | .go p' => some (rule35 T r p' s u)
      | .halt _ => none
    | none => none
  | .q s, .bl => some ⟨.q s, .bl, .pr s s0, .R, .go .lam⟩
  | .lam, .bl => some ⟨.lam, .bl, .bl, .L, .go .L⟩
  | .h s, .pr t u => some ⟨.h s, .pr t u, .pr s t, .R, .go (.h u)⟩
  | .qp p' u, .pr s t =>
    if p' ∈ qp then some ⟨.qp p' u, .pr s t, .hp p' u s, .R, .go (if has T p' u then .q t else .h t)⟩ else none
  | _, _ => none

theorem hatLookup_sound (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs) {p : WSt Q S} {w : WSym Q S}
    {ρ : Rule (WSt Q S) P (WSym Q S)} (h : hatLookup T s0 qp p w = some ρ) : ρ ∈ conv T s0 ss qs qp := by
  match p, w with
  | .L, .bl => simp only [hatLookup] at h; cases h; exact mem_c1
  | .L, .pr s t => simp only [hatLookup] at h; cases h; exact mem_c10 hS s t
  | .L, .hp p s t => simp only [hatLookup] at h; cases h; exact mem_c11 hS hQ p s t
  | .q s, .pr t u => simp only [hatLookup] at h; cases h; exact mem_c2 hS s t u
  | .q s, .hp p t u =>
    simp only [hatLookup] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i p' hq
        cases h
        exact mem_c35 hS (List.mem_of_find?_eq_some hr) hq s u
      · cases h
    · cases h
  | .q s, .bl => simp only [hatLookup] at h; cases h; exact mem_c8 hS s
  | .lam, .bl => simp only [hatLookup] at h; cases h; exact mem_c9
  | .h s, .pr t u => simp only [hatLookup] at h; cases h; exact mem_c12 hS s t u
  | .qp p' u, .pr s t =>
    simp only [hatLookup] at h
    split at h
    · cases h; rename_i hp; exact mem_c67 hS hp u s t
    · cases h
  | .lam, .pr _ _ => simp [hatLookup] at h
  | .lam, .hp _ _ _ => simp [hatLookup] at h
  | .h _, .bl => simp [hatLookup] at h
  | .h _, .hp _ _ _ => simp [hatLookup] at h
  | .qp _ _, .bl => simp [hatLookup] at h
  | .qp _ _, .hp _ _ _ => simp [hatLookup] at h

end Lookup

end URTM.Conv59

namespace URTM.Conv1W

open URTM URTM.KState URTM.SimLemmas URTM.Conv3Base
open URTM.Conv55 (upd_eq upd_ne upd_upd upd_comm)
open URTM.Conv59 (mix mix_lt mix_ge mix_step)

inductive VSt (Q S : Type) where
  | L
  | c (s : S)
  | e1
  | e2
  | r (p : Q) (v : S)
  | g (p : Q) (v : S)
  deriving DecidableEq

inductive VSym (Q S : Type) where
  | bl
  | pl (s : S)
  | mk (p : Q) (s : S)
  | mkp (p : Q) (v : S)
  deriving DecidableEq

variable {Q P S : Type} [DecidableEq Q] [DecidableEq S]

def entersR (r : Rule Q P S) (q : Q) : Bool :=
  (match r.q with
   | .go q' => q' == q
   | .halt _ => false) && r.d == .R

def isPlus (T : Machine Q P S) (q : Q) : Bool := T.any (fun r => entersR r q)

def look (T : Machine Q P S) (p : Q) (u : S) : Option (Rule Q P S) := T.find? (fun r => r.p == p && r.s == u)

def headC (s : S) (p : Q) (u : S) (r : Rule Q P S) : Option (Rule (VSt Q S) P (VSym Q S)) :=
  match r.q with
  | .go q => some (if r.d = .L then ⟨.c s, .mk p u, .mk q s, .R, .go (.c r.t)⟩
      else ⟨.c s, .mk p u, .pl s, .R, .go (.r q r.t)⟩)
  | .halt _ => none

def headG (p : Q) (v u : S) (r : Rule Q P S) : Option (Rule (VSt Q S) P (VSym Q S)) :=
  match r.q with
  | .go q => some (if r.d = .L then ⟨.g p v, .pl u, .mk q v, .R, .go (.c r.t)⟩
      else ⟨.g p v, .pl u, .pl v, .R, .go (.r q r.t)⟩)
  | .halt _ => none

def allSyms (ss : List S) (qm : List Q) (Gl : List (Q × S)) : List (VSym Q S) :=
  ss.map .pl ++ qm.flatMap (fun p => ss.map (.mk p)) ++ Gl.map (fun pv => .mkp pv.1 pv.2)

def partC (T : Machine Q P S) (ss : List S) (qm : List Q) (Gl : List (Q × S)) (s : S) :
    List (Rule (VSt Q S) P (VSym Q S)) :=
  ss.map (fun x => ⟨.c s, .pl x, .pl s, .R, .go (.c x)⟩) ++
  [⟨.c s, .bl, .pl s, .R, .go .e1⟩] ++
  qm.flatMap (fun p => ss.filterMap (fun u => (look T p u).bind (headC s p u))) ++
  Gl.map (fun pv => ⟨.c s, .mkp pv.1 pv.2, .pl s, .R, .go (.g pv.1 pv.2)⟩)

def conv (T : Machine Q P S) (b : S) (ss : List S) (qm : List Q) (Rl Gl : List (Q × S)) :
    Machine (VSt Q S) P (VSym Q S) :=
  [⟨.L, .bl, .bl, .R, .go (.c b)⟩] ++
  (allSyms ss qm Gl).map (fun x => ⟨.L, x, x, .L, .go .L⟩) ++
  ss.flatMap (partC T ss qm Gl) ++
  [⟨.e1, .bl, .pl b, .R, .go .e2⟩, ⟨.e2, .bl, .bl, .L, .go .L⟩] ++
  Rl.flatMap (fun pv => ss.map (fun x => ⟨.r pv.1 pv.2, .pl x, .mkp pv.1 pv.2, .R, .go (.c x)⟩)) ++
  Gl.flatMap (fun pv => ss.filterMap (fun u => (look T pv.1 u).bind (headG pv.1 pv.2 u)))

def mpos (T : Machine Q P S) (p : Q) (x : Int) : Int := if isPlus T p then x - 1 else x

def mark (T : Machine Q P S) (p : Q) (s : S) : VSym Q S := if isPlus T p then .mkp p s else .mk p s

def cell (T : Machine Q P S) (p : Q) (x : Int) (g : Int → S) (y : Int) : VSym Q S :=
  if y = mpos T p x then mark T p (g y) else .pl (g y)

def packV (T : Machine Q P S) (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) (i : Int) : VSym Q S :=
  if 1 ≤ i ∧ i ≤ n then cell T p x g (a + i - 1) else .bl

def encV (T : Machine Q P S) (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) : Cfg (VSt Q S) P (VSym Q S) :=
  { st := .go .L, pos := 0, tape := packV T a n p x g }

def haltV (T : Machine Q P S) (a : Int) (n : Nat) (p : Q) (x : Int) (g : Int → S) : Cfg (VSt Q S) P (VSym Q S) :=
  { st := .go (if isPlus T p then .g p (g (x - 1)) else .c (g (x - 1))), pos := x - a + 1,
    tape := mix (x - a + 1) (packV T (a - 1) n p x g) (packV T a n p x g) }

structure Inv (T : Machine Q P S) (b : S) (Gl : List (Q × S)) (a : Int) (n : Nat) (p : Q) (x : Int)
    (g : Int → S) : Prop where
  lo : a + 1 ≤ x
  hi : x + 2 ≤ a + n
  out : ∀ j, (j < a ∨ a + n ≤ j) → g j = b
  gl : isPlus T p = true → (p, g (x - 1)) ∈ Gl

def Good (good : VSt Q S → VSym Q S → Prop) (c : Cfg (VSt Q S) P (VSym Q S)) : Prop :=
  ∀ q, c.st = .go q → good q (c.tape c.pos)

structure Hyp (T : Machine Q P S) (b : S) (ss : List S) (qm : List Q) (Rl Gl : List (Q × S))
    (good : VSt Q S → VSym Q S → Prop) : Prop where
  hS : ∀ s, s ∈ ss

  hG : ∀ r ∈ T, r.q.isGo = true ∧ r.d ≠ .Z
  hD : Deterministic T

  hLm : ∀ r ∈ T, ∀ q, r.q = .go q → r.d = .L → isPlus T q = false
  hqm : ∀ q, isPlus T q = false → q ∈ qm
  hR : ∀ r ∈ T, ∀ q, r.q = .go q → r.d = .R → (q, r.t) ∈ Rl
  hRG : ∀ pv ∈ Rl, pv ∈ Gl
  good_c : ∀ s x, x ∈ (.bl :: allSyms ss qm Gl) → good (.c s) x
  good_r : ∀ pv ∈ Rl, ∀ x, good (.r pv.1 pv.2) (.pl x)
  good_g : ∀ pv ∈ Gl, ∀ u, good (.g pv.1 pv.2) (.pl u)
  good_e1 : good .e1 .bl
  good_e2 : good .e2 .bl
  good_L : ∀ x, good .L x

theorem isPlus_iff {T : Machine Q P S} {q : Q} : isPlus T q = true ↔ ∃ r ∈ T, r.q = .go q ∧ r.d = .R := by
  simp only [isPlus, List.any_eq_true, entersR, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    refine ⟨r, hr, ?_, h2⟩
    revert h1; cases r.q <;> simp_all
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by rw [h1]; simp, h2⟩

theorem isPlus_of {T : Machine Q P S} {r : Rule Q P S} (hr : r ∈ T) {q : Q} (hq : r.q = .go q) (hd : r.d = .R) :
    isPlus T q = true := isPlus_iff.mpr ⟨r, hr, hq, hd⟩

omit [DecidableEq Q] [DecidableEq S] in
theorem hLm_of_rev_aux {T : Machine Q P S} (hR : Reversible T) {r r' : Rule Q P S} (hr : r ∈ T) (hr' : r' ∈ T)
    (hq : r.q = r'.q) (hd : r.d = .L) (hd' : r'.d = .R) : False := by
  by_cases e : r = r'
  · subst e; rw [hd] at hd'; cases hd'
  · have := (hR r hr r' hr' e hq).1; rw [hd, hd'] at this; cases this

theorem hLm_of_rev {T : Machine Q P S} (hR : Reversible T) :
    ∀ r ∈ T, ∀ q, r.q = .go q → r.d = .L → isPlus T q = false := by
  intro r hr q hq hd
  cases h : isPlus T q with
  | false => rfl
  | true =>
    obtain ⟨r', hr', hq', hd'⟩ := isPlus_iff.mp h
    exact (hLm_of_rev_aux hR hr hr' (by rw [hq, hq']) hd hd').elim

theorem look_some {T : Machine Q P S} {p : Q} {u : S} {r : Rule Q P S} (h : look T p u = some r) :
    r ∈ T ∧ r.p = p ∧ r.s = u := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem look_of {T : Machine Q P S} (hD : Deterministic T) {r : Rule Q P S} (hr : r ∈ T) :
    look T r.p r.s = some r := by
  cases h : look T r.p r.s with
  | none =>
    have := List.find?_eq_none.mp h r hr
    simp at this
  | some r' =>
    obtain ⟨hr', hp, hs⟩ := look_some h
    by_cases e : r' = r
    · rw [e]
    · exact absurd hs (hD r' hr' r hr e hp)

section Mem
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}

theorem mem_L0 : (⟨.L, .bl, .bl, .R, .go (.c b)⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl := by
  simp [conv]

theorem mem_LL {x : VSym Q S} (hx : x ∈ allSyms ss qm Gl) :
    (⟨.L, x, x, .L, .go .L⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_map]
  left; left; left; left; right; exact ⟨x, hx, rfl⟩

theorem mem_partC {s : S} (hs : s ∈ ss) {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ partC T ss qm Gl s) :
    ρ ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap]
  left; left; left; right; exact ⟨s, hs, h⟩

theorem mem_shift (hS : ∀ s, s ∈ ss) (s x : S) :
    (⟨.c s, .pl x, .pl s, .R, .go (.c x)⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
  mem_partC (hS s) (by unfold partC; simp only [List.mem_append, List.mem_map]; left; left; left; exact ⟨x, hS x, rfl⟩)

theorem mem_ce1 (hS : ∀ s, s ∈ ss) (s : S) :
    (⟨.c s, .bl, .pl s, .R, .go .e1⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
  mem_partC (hS s) (by unfold partC; simp)

theorem mem_headC (hS : ∀ s, s ∈ ss) (s : S) {p : Q} (hp : p ∈ qm) (u : S) {ρ : Rule (VSt Q S) P (VSym Q S)}
    (h : (look T p u).bind (headC s p u) = some ρ) : ρ ∈ conv T b ss qm Rl Gl :=
  mem_partC (hS s) (by
    unfold partC; simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
    left; right; exact ⟨p, hp, u, hS u, h⟩)

theorem mem_cg (hS : ∀ s, s ∈ ss) (s : S) {pv : Q × S} (hpv : pv ∈ Gl) :
    (⟨.c s, .mkp pv.1 pv.2, .pl s, .R, .go (.g pv.1 pv.2)⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
  mem_partC (hS s) (by
    unfold partC; simp only [List.mem_append, List.mem_map]
    right; exact ⟨pv, hpv, rfl⟩)

theorem mem_e1 : (⟨.e1, .bl, .pl b, .R, .go .e2⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_cons]; left; left; right; simp

theorem mem_e2 : (⟨.e2, .bl, .bl, .L, .go .L⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_cons]; left; left; right; simp

theorem mem_r (hS : ∀ s, s ∈ ss) {pv : Q × S} (hpv : pv ∈ Rl) (x : S) :
    (⟨.r pv.1 pv.2, .pl x, .mkp pv.1 pv.2, .R, .go (.c x)⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; right; exact ⟨pv, hpv, x, hS x, rfl⟩

theorem mem_headG (hS : ∀ s, s ∈ ss) {pv : Q × S} (hpv : pv ∈ Gl) (u : S) {ρ : Rule (VSt Q S) P (VSym Q S)}
    (h : (look T pv.1 u).bind (headG pv.1 pv.2 u) = some ρ) : ρ ∈ conv T b ss qm Rl Gl := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
  right; exact ⟨pv, hpv, u, hS u, h⟩

end Mem

theorem packV_out {T : Machine Q P S} {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int}
    (h : i < 1 ∨ n < i) : packV T a n p x g i = .bl := by
  simp only [packV]; rw [if_neg (by omega)]

theorem packV_in {T : Machine Q P S} {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int}
    (h1 : 1 ≤ i) (h2 : i ≤ n) : packV T a n p x g i = cell T p x g (a + i - 1) := by
  simp only [packV]; rw [if_pos ⟨h1, h2⟩]

theorem packV_pl {T : Machine Q P S} {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int}
    (h1 : 1 ≤ i) (h2 : i ≤ n) (hm : a + i - 1 ≠ mpos T p x) : packV T a n p x g i = .pl (g (a + i - 1)) := by
  rw [packV_in h1 h2]; simp only [cell]; rw [if_neg hm]

theorem packV_mk {T : Machine Q P S} {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} {i : Int}
    (h1 : 1 ≤ i) (h2 : i ≤ n) (hm : a + i - 1 = mpos T p x) : packV T a n p x g i = mark T p (g (a + i - 1)) := by
  rw [packV_in h1 h2]; simp only [cell]; rw [if_pos hm]

theorem mpos_minus {T : Machine Q P S} {p : Q} (h : isPlus T p = false) (x : Int) : mpos T p x = x := by
  simp [mpos, h]
theorem mpos_plus {T : Machine Q P S} {p : Q} (h : isPlus T p = true) (x : Int) : mpos T p x = x - 1 := by
  simp [mpos, h]
theorem mark_minus {T : Machine Q P S} {p : Q} (h : isPlus T p = false) (s : S) : mark T p s = .mk p s := by
  simp [mark, h]
theorem mark_plus {T : Machine Q P S} {p : Q} (h : isPlus T p = true) (s : S) : mark T p s = .mkp p s := by
  simp [mark, h]

theorem packV_allSyms {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
    {good : VSt Q S → VSym Q S → Prop} (H : Hyp T b ss qm Rl Gl good)
    {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} (hI : Inv T b Gl a n p x g) {i : Int}
    (h1 : 1 ≤ i) (h2 : i ≤ n) : packV T a n p x g i ∈ allSyms ss qm Gl := by
  rw [packV_in h1 h2]; simp only [cell, allSyms, List.mem_append, List.mem_map, List.mem_flatMap]
  split
  · rename_i hm
    cases hp : isPlus T p with
    | false =>
      rw [mark_minus hp]; left; right; exact ⟨p, H.hqm p hp, _, H.hS _, rfl⟩
    | true =>
      rw [mark_plus hp]; right
      rw [mpos_plus hp] at hm
      exact ⟨_, hI.gl hp, by rw [hm]⟩
  · left; left; exact ⟨_, H.hS _, rfl⟩

theorem mv_R : mv Dir.R = 1 := rfl

theorem mpos_le (T : Machine Q P S) (p : Q) (x : Int) : x - 1 ≤ mpos T p x ∧ mpos T p x ≤ x := by
  unfold mpos; split <;> omega

theorem packV_mem {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
    {good : VSt Q S → VSym Q S → Prop} (H : Hyp T b ss qm Rl Gl good)
    {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S} (hI : Inv T b Gl a n p x g) (i : Int) :
    packV T a n p x g i ∈ (.bl :: allSyms ss qm Gl) := by
  by_cases h : 1 ≤ i ∧ i ≤ n
  · exact List.mem_cons_of_mem _ (packV_allSyms H hI h.1 h.2)
  · rw [packV_out (by omega)]; exact List.mem_cons_self ..

section Sweep
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
  {good : VSt Q S → VSym Q S → Prop}

theorem good_c' (H : Hyp T b ss qm Rl Gl good) (s : S) (i : Int) (F O : Int → VSym Q S)
    (hO : O i ∈ (.bl :: allSyms ss qm Gl)) :
    Good good ({ st := .go (.c s), pos := i, tape := mix i F O } : Cfg (VSt Q S) P (VSym Q S)) := by
  intro q hq; cases hq; simp only; rw [mix_ge (Int.le_refl _)]; exact H.good_c _ _ hO

theorem good_L' (H : Hyp T b ss qm Rl Gl good) (i : Int) (t : Int → VSym Q S) :
    Good good ({ st := .go .L, pos := i, tape := t } : Cfg (VSt Q S) P (VSym Q S)) := by
  intro q hq; cases hq; exact H.good_L _

theorem shift (H : Hyp T b ss qm Rl Gl good) (G' : Int → S) (a : Int) (F O : Int → VSym Q S)
    (hO : ∀ j, O j ∈ (.bl :: allSyms ss qm Gl)) :
    ∀ (k : Nat) (i : Int), (∀ j, i ≤ j → j < i + k →
      O j = .pl (G' (a + j - 1)) ∧ F j = .pl (G' (a + j - 2))) →
    GRun (conv T b ss qm Rl Gl) (Good good) k
      { st := .go (.c (G' (a + i - 2))), pos := i, tape := mix i F O }
      { st := .go (.c (G' (a + (i + k) - 2))), pos := i + k, tape := mix (i + k) F O } := by
  intro k
  induction k with
  | zero => intro i _; rw [show i + ((0 : Nat) : Int) = i by omega]; exact .refl _
  | succ k ih =>
    intro i hj
    obtain ⟨ho, hF⟩ := hj i (Int.le_refl _) (by omega)
    have s1 : Step (conv T b ss qm Rl Gl)
        { st := .go (.c (G' (a + i - 2))), pos := i, tape := mix i F O }
        { st := .go (.c (G' (a + (i + 1) - 2))), pos := i + 1, tape := mix (i + 1) F O } := by
      refine ⟨_, mem_shift H.hS (G' (a + i - 2)) (G' (a + i - 1)), rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), ho]
      · simp only [fire, mv]
        rw [show a + (i + 1) - 2 = a + i - 1 by omega, ← hF, mix_step]
    have := GRun.cons s1 (good_c' H _ _ _ _ (hO _)) (ih (i + 1) (fun j h1 h2 => hj j (by omega) (by omega)))
    rwa [show i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) by omega] at this

theorem sweepL (H : Hyp T b ss qm Rl Gl good) (F : Int → VSym Q S) :
    ∀ k : Nat, (∀ j : Int, 1 ≤ j → j ≤ k → F j ∈ allSyms ss qm Gl) →
    GRun (conv T b ss qm Rl Gl) (Good good) k { st := .go .L, pos := k, tape := F }
      { st := .go .L, pos := 0, tape := F } := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hF
    have hx := hF (k + 1) (by omega) (Int.le_refl _)
    have s1 : Step (conv T b ss qm Rl Gl) { st := .go .L, pos := ((k + 1 : Nat) : Int), tape := F }
        { st := .go .L, pos := k, tape := F } := by
      refine ⟨_, mem_LL (b := b) (Rl := Rl) (T := T) hx, rfl, rfl, ?_⟩
      simp only [fire, mv]; congr 1
      · push_cast; omega
      · push_cast; rw [Conv55.upd_self]
    exact GRun.cons s1 (good_L' H _ _) (ih (fun j h1 h2 => hF j h1 (by omega)))

theorem prefix_ (H : Hyp T b ss qm Rl Gl good) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S}
    (hI : Inv T b Gl a n p x g) (F : Int → VSym Q S) (hF0 : ∀ j, j < 1 → F j = .bl)
    (i : Int) (hi1 : 1 ≤ i) (hi : i ≤ mpos T p x - a + 1)
    (hF : ∀ j, 1 ≤ j → j < i → F j = .pl (g (a + j - 2))) :
    GRun (conv T b ss qm Rl Gl) (Good good) (1 + (i - 1).toNat) (encV T a n p x g)
      { st := .go (.c (g (a + i - 2))), pos := i, tape := mix i F (packV T a n p x g) } := by
  have hlo := hI.lo; have hhi := hI.hi
  have hm := mpos_le T p x
  have s1 : Step (conv T b ss qm Rl Gl) (encV T a n p x g)
      { st := .go (.c (g (a + 1 - 2))), pos := 1, tape := mix 1 F (packV T a n p x g) } := by
    refine ⟨_, mem_L0, rfl, ?_, ?_⟩
    · simp only [encV]; exact packV_out (by omega)
    · simp only [encV, fire, mv]
      congr 1
      · rw [hI.out (a + 1 - 2) (by omega)]
      · funext j; simp only [upd, mix]
        by_cases h : j = 0
        · subst h; simp [hF0 0 (by omega)]
        · rw [if_neg h]; by_cases h' : j < 1
          · rw [if_pos h', hF0 j h', packV_out (by omega)]
          · rw [if_neg h']
  have s2 := shift (T := T) (b := b) (ss := ss) (qm := qm) (Rl := Rl) (Gl := Gl) H g a F
    (packV T a n p x g) (packV_mem H hI) (i - 1).toNat 1 (by
      intro j h1 h2
      refine ⟨packV_pl h1 (by omega) (by omega), hF j h1 (by omega)⟩)
  have := GRun.cons s1 (good_c' H _ _ _ _ (packV_mem H hI _)) s2
  rw [show (1 : Int) + ((i - 1).toNat : Int) = i by omega, Nat.add_comm] at this
  exact this

theorem suffix (H : Hyp T b ss qm Rl Gl good) {a : Int} {n : Nat} (g' : Int → S) (O F : Int → VSym Q S)
    (hO : ∀ j, O j ∈ (.bl :: allSyms ss qm Gl))
    (i0 : Int) (_h0 : 1 ≤ i0) (h1 : i0 ≤ n + 1)
    (hmid : ∀ j, i0 ≤ j → j < n + 1 → O j = .pl (g' (a + j - 1)) ∧ F j = .pl (g' (a + j - 2)))
    (hOout : ∀ j : Int, (n : Int) + 1 ≤ j → O j = .bl)
    (hFn1 : F (n + 1) = .pl (g' (a + n - 1))) (hFn2 : F (n + 2) = .pl b)
    (hFout : ∀ j : Int, (n : Int) + 3 ≤ j → F j = .bl)
    (hFsym : ∀ j : Int, 1 ≤ j → j ≤ ((n + 2 : Nat) : Int) → F j ∈ allSyms ss qm Gl) :
    ∃ k, GRun (conv T b ss qm Rl Gl) (Good good) (k + 1)
      { st := .go (.c (g' (a + i0 - 2))), pos := i0, tape := mix i0 F O }
      { st := .go .L, pos := 0, tape := F } := by
  have s1 := shift (T := T) (b := b) (ss := ss) (qm := qm) (Rl := Rl) (Gl := Gl) H g' a F O hO
    (n + 1 - i0).toNat i0 (fun j h1 h2 => hmid j h1 (by omega))
  rw [show i0 + ((n + 1 - i0).toNat : Int) = n + 1 by omega,
    show a + ((n : Int) + 1) - 2 = a + n - 1 by omega] at s1
  have s2 : Step (conv T b ss qm Rl Gl)
      { st := .go (.c (g' (a + n - 1))), pos := (n : Int) + 1, tape := mix (n + 1) F O }
      { st := .go .e1, pos := n + 2, tape := mix (n + 2) F O } := by
    refine ⟨_, mem_ce1 H.hS _, rfl, ?_, ?_⟩
    · simp only; rw [mix_ge (Int.le_refl _), hOout _ (Int.le_refl _)]
    · simp only [fire, mv]; rw [← hFn1, mix_step, show (n : Int) + 1 + 1 = n + 2 by omega]
  have g2 : Good good ({ st := .go .e1, pos := n + 2, tape := mix (n + 2) F O } : Cfg (VSt Q S) P (VSym Q S)) := by
    intro q hq; cases hq; simp only; rw [mix_ge (Int.le_refl _), hOout _ (by omega)]; exact H.good_e1
  have s3 : Step (conv T b ss qm Rl Gl)
      { st := .go .e1, pos := (n : Int) + 2, tape := mix (n + 2) F O }
      { st := .go .e2, pos := n + 3, tape := mix (n + 3) F O } := by
    refine ⟨_, mem_e1, rfl, ?_, ?_⟩
    · simp only; rw [mix_ge (Int.le_refl _), hOout _ (by omega)]
    · simp only [fire, mv]; rw [← hFn2, mix_step, show (n : Int) + 2 + 1 = n + 3 by omega]
  have g3 : Good good ({ st := .go .e2, pos := n + 3, tape := mix (n + 3) F O } : Cfg (VSt Q S) P (VSym Q S)) := by
    intro q hq; cases hq; simp only; rw [mix_ge (Int.le_refl _), hOout _ (by omega)]; exact H.good_e2
  have s4 : Step (conv T b ss qm Rl Gl)
      { st := .go .e2, pos := (n : Int) + 3, tape := mix (n + 3) F O }
      { st := .go .L, pos := ((n + 2 : Nat) : Int), tape := F } := by
    refine ⟨_, mem_e2, rfl, ?_, ?_⟩
    · simp only; rw [mix_ge (Int.le_refl _), hOout _ (by omega)]
    · simp only [fire, mv]; congr 1
      · push_cast; omega
      · funext j; simp only [upd, mix]
        by_cases h : j = n + 3
        · subst h; rw [if_pos rfl, hFout _ (Int.le_refl _)]
        · rw [if_neg h]; by_cases h' : j < n + 3
          · rw [if_pos h']
          · rw [if_neg h', hOout _ (by omega), hFout _ (by omega)]
  have s5 := sweepL (T := T) (b := b) (Rl := Rl) H F (n + 2) hFsym
  refine ⟨(n + 1 - i0).toNat + 2 + (n + 2), ?_⟩
  have := s1.trans (GRun.cons s2 g2 (GRun.cons s3 g3 (GRun.cons s4 (good_L' H _ _) s5)))
  rwa [show (n + 1 - i0).toNat + (n + 2 + 1 + 1 + 1) = (n + 1 - i0).toNat + 2 + (n + 2) + 1 by omega] at this

end Sweep

section Step
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
  {good : VSt Q S → VSym Q S → Prop}

theorem mix_step_R {M : Machine (VSt Q S) P (VSym Q S)} {σ σ' : VSt Q S} (F O : Int → VSym Q S) {i : Int}
    {u w : VSym Q S} (hρ : (⟨σ, u, w, .R, .go σ'⟩ : Rule (VSt Q S) P (VSym Q S)) ∈ M) (hu : O i = u)
    (hw : F i = w) :
    Step M { st := .go σ, pos := i, tape := mix i F O } { st := .go σ', pos := i + 1, tape := mix (i + 1) F O } := by
  refine ⟨_, hρ, rfl, ?_, ?_⟩
  · simp only; rw [mix_ge (Int.le_refl _), hu]
  · simp only [fire, mv_R]; rw [← hw, mix_step]

theorem good_mix {σ : VSt Q S} {i : Int} (F O : Int → VSym Q S) (h : good σ (O i)) :
    Good good ({ st := .go σ, pos := i, tape := mix i F O } : Cfg (VSt Q S) P (VSym Q S)) := by
  intro q hq; cases hq; simp only; rw [mix_ge (Int.le_refl _)]; exact h

theorem mv_cases (H : Hyp T b ss qm Rl Gl good) {r : Rule Q P S} (hr : r ∈ T) :
    (r.d = .L ∧ mv r.d = -1) ∨ (r.d = .R ∧ mv r.d = 1) := by
  cases hd : r.d with
  | L => exact .inl ⟨rfl, rfl⟩
  | Z => exact absurd hd (H.hG r hr).2
  | R => exact .inr ⟨rfl, rfl⟩

theorem inv_step (H : Hyp T b ss qm Rl Gl good) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S}
    (hI : Inv T b Gl a n p x g) {r : Rule Q P S} (hr : r ∈ T) {q : Q} (hq : r.q = .go q) :
    Inv T b Gl (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) := by
  have hlo := hI.lo; have hhi := hI.hi
  have hmv := mv_cases H hr
  refine ⟨by omega, by push_cast; omega, fun j hj => ?_, fun hp => ?_⟩
  · push_cast at hj
    rw [upd_ne _ _ (by omega)]; exact hI.out j (by omega)
  · rcases hmv with ⟨hd, _⟩ | ⟨hd, hm⟩
    · rw [H.hLm r hr q hq hd] at hp; cases hp
    · rw [hm, show x + 1 - 1 = x by omega, upd_eq]; exact H.hRG _ (H.hR r hr q hq hd)

theorem mpos_new (H : Hyp T b ss qm Rl Gl good) {r : Rule Q P S} (hr : r ∈ T) {q : Q} (hq : r.q = .go q)
    (x : Int) : mpos T q (x + mv r.d) ≤ x ∧ x - 1 ≤ mpos T q (x + mv r.d) := by
  rcases mv_cases H hr with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · rw [hm, mpos_minus (H.hLm r hr q hq hd)]; omega
  · rw [hm, mpos_plus (isPlus_of hr hq hd)]; omega

theorem step_sim (H : Hyp T b ss qm Rl Gl good) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S}
    (hI : Inv T b Gl a n p x g) {r : Rule Q P S} (hr : r ∈ T) (hp : r.p = p) (hs : g x = r.s) {q : Q}
    (hq : r.q = .go q) :
    ∃ k, GRun (conv T b ss qm Rl Gl) (Good good) (k + 1) (encV T a n p x g)
      (encV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) := by
  have hlo := hI.lo; have hhi := hI.hi
  have hI' := inv_step H hI hr hq
  have hlook : look T p (g x) = some r := by rw [hs, ← hp]; exact look_of H.hD hr
  have hmq := mpos_new H hr hq x
  have hFsym : ∀ j : Int, 1 ≤ j → j ≤ ((n + 2 : Nat) : Int) →
      packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) j ∈ allSyms ss qm Gl :=
    fun j h1 h2 => packV_allSyms H hI' h1 h2
  have hFout : ∀ j : Int, (n : Int) + 3 ≤ j → packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) j = .bl :=
    fun j h => packV_out (by push_cast; omega)
  have hF0 : ∀ j : Int, j < 1 → packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) j = .bl :=
    fun j h => packV_out (by omega)
  have hOout : ∀ j : Int, (n : Int) + 1 ≤ j → packV T a n p x g j = .bl := fun j h => packV_out (by omega)
  have hFn1 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (n + 1) = .pl (upd g x r.t (a + n - 1)) := by
    rw [packV_pl (by omega) (by push_cast; omega) (by omega)]
    rw [show a - 1 + ((n : Int) + 1) - 1 = a + n - 1 by omega]
  have hFn2 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (n + 2) = .pl b := by
    rw [packV_pl (by omega) (by push_cast; omega) (by omega), upd_ne _ _ (by omega), hI.out _ (by omega)]

  have hFl : ∀ j : Int, 1 ≤ j → a + j - 2 < mpos T q (x + mv r.d) →
      packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) j = .pl (g (a + j - 2)) := by
    intro j h1 h2
    rw [packV_pl h1 (by push_cast; omega) (by omega), upd_ne _ _ (by omega),
      show a - 1 + j - 1 = a + j - 2 by omega]

  have hFr : ∀ j : Int, 1 ≤ j → j ≤ n + 2 → mpos T q (x + mv r.d) < a + j - 2 →
      packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) j = .pl (upd g x r.t (a + j - 2)) := by
    intro j h1 h2 h3
    rw [packV_pl h1 (by push_cast; omega) (by omega), show a - 1 + j - 1 = a + j - 2 by omega]

  have hOr : ∀ j : Int, 1 ≤ j → j ≤ n → x < a + j - 1 →
      packV T a n p x g j = .pl (upd g x r.t (a + j - 1)) := by
    intro j h1 h2 h3
    have := mpos_le T p x
    rw [packV_pl h1 h2 (by omega), upd_ne _ _ (by omega)]
  cases hP : isPlus T p with
  | false =>
    have hmp : mpos T p x = x := mpos_minus hP x
    have hpre := prefix_ (b := b) (Rl := Rl) H hI (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) hF0
      (x - a + 1) (by omega) (by omega) (fun j h1 h2 => hFl j h1 (by omega))
    rw [show a + (x - a + 1) - 2 = x - 1 by omega] at hpre
    have hO : packV T a n p x g (x - a + 1) = .mk p (g x) := by
      rw [packV_mk (by omega) (by omega) (by omega), mark_minus hP, show a + (x - a + 1) - 1 = x by omega]
    rcases mv_cases H hr with ⟨hd, hm⟩ | ⟨hd, hm⟩
    ·
      have hQ : isPlus T q = false := H.hLm r hr q hq hd
      have hρ : (⟨.c (g (x - 1)), .mk p (g x), .mk q (g (x - 1)), .R, .go (.c r.t)⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_headC H.hS (g (x - 1)) (H.hqm p hP) (g x) (by rw [hlook]; simp [headC, hq, hd])
      have hFi : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1) = .mk q (g (x - 1)) := by
        rw [packV_mk (by omega) (by push_cast; omega) (by rw [mpos_minus hQ, hm]; omega), mark_minus hQ,
          upd_ne _ _ (by omega), show a - 1 + (x - a + 1) - 1 = x - 1 by omega]
      have s1 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.c (g (x - 1))))
        (σ' := (.c (upd g x r.t (a + (x - a + 1 + 1) - 2))))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [show a + (x - a + 1 + 1) - 2 = x by omega, upd_eq]; exact hρ) hO hFi
      obtain ⟨k, hk⟩ := suffix (b := b) (Rl := Rl) H (upd g x r.t) (packV T a n p x g) _ (packV_mem H hI) (x - a + 1 + 1)
        (by omega) (by omega)
        (fun j h1 h2 => ⟨hOr j (by omega) (by omega) (by omega),
          hFr j (by omega) (by omega) (by rw [mpos_minus hQ, hm]; omega)⟩)
        hOout hFn1 hFn2 hFout hFsym
      have := hpre.trans (GRun.cons s1 (good_c' H _ _ _ _ (packV_mem H hI _)) hk)
      exact ⟨_, by rw [show 1 + (x - a + 1 - 1).toNat + (k + 1 + 1) =
        (1 + (x - a + 1 - 1).toNat + k + 1) + 1 by omega] at this; exact this⟩
    ·
      have hQ : isPlus T q = true := isPlus_of hr hq hd
      have hρ1 : (⟨.c (g (x - 1)), .mk p (g x), .pl (g (x - 1)), .R, .go (.r q r.t)⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_headC H.hS (g (x - 1)) (H.hqm p hP) (g x) (by rw [hlook]; simp [headC, hq, hd])
      have hρ2 : (⟨.r q r.t, .pl (g (x + 1)), .mkp q r.t, .R, .go (.c (g (x + 1)))⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_r (pv := (q, r.t)) H.hS (H.hR r hr q hq hd) (g (x + 1))
      have hFi : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1) = .pl (g (x - 1)) := by
        rw [hFl _ (by omega) (by rw [mpos_plus hQ, hm]; omega), show a + (x - a + 1) - 2 = x - 1 by omega]
      have hFi1 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1 + 1) = .mkp q r.t := by
        rw [packV_mk (by omega) (by push_cast; omega) (by rw [mpos_plus hQ, hm]; omega), mark_plus hQ,
          show a - 1 + (x - a + 1 + 1) - 1 = x by omega, upd_eq]
      have hOi1 : packV T a n p x g (x - a + 1 + 1) = .pl (g (x + 1)) := by
        rw [packV_pl (by omega) (by omega) (by omega), show a + (x - a + 1 + 1) - 1 = x + 1 by omega]
      have s1 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.c (g (x - 1))))
        (σ' := (.r q r.t))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        hρ1 hO hFi
      have g1 := good_mix (P := P) (σ := (.r q r.t)) (i := x - a + 1 + 1)
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [hOi1]; exact H.good_r (q, r.t) (H.hR r hr q hq hd) _)
      have s2 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.r q r.t))
        (σ' := (.c (upd g x r.t (a + (x - a + 1 + 1 + 1) - 2))))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [show a + (x - a + 1 + 1 + 1) - 2 = x + 1 by omega, upd_ne _ _ (by omega)]; exact hρ2) hOi1 hFi1
      obtain ⟨k, hk⟩ := suffix (b := b) (Rl := Rl) H (upd g x r.t) (packV T a n p x g) _ (packV_mem H hI) (x - a + 1 + 1 + 1)
        (by omega) (by omega)
        (fun j h1 h2 => ⟨hOr j (by omega) (by omega) (by omega),
          hFr j (by omega) (by omega) (by rw [mpos_plus hQ, hm]; omega)⟩)
        hOout hFn1 hFn2 hFout hFsym
      have := hpre.trans (GRun.cons s1 g1 (GRun.cons s2 (good_c' H _ _ _ _ (packV_mem H hI _)) hk))
      exact ⟨_, by rw [show 1 + (x - a + 1 - 1).toNat + (k + 1 + 1 + 1) =
        (1 + (x - a + 1 - 1).toNat + k + 2) + 1 by omega] at this; exact this⟩
  | true =>
    have hmp : mpos T p x = x - 1 := mpos_plus hP x
    have hpre := prefix_ (b := b) (Rl := Rl) H hI (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) hF0
      (x - a) (by omega) (by omega) (fun j h1 h2 => hFl j h1 (by omega))
    rw [show a + (x - a) - 2 = x - 2 by omega] at hpre
    have hO : packV T a n p x g (x - a) = .mkp p (g (x - 1)) := by
      rw [packV_mk (by omega) (by omega) (by omega), mark_plus hP, show a + (x - a) - 1 = x - 1 by omega]
    have hOi1 : packV T a n p x g (x - a + 1) = .pl (g x) := by
      rw [packV_pl (by omega) (by omega) (by omega), show a + (x - a + 1) - 1 = x by omega]
    have hρ0 : (⟨.c (g (x - 2)), .mkp p (g (x - 1)), .pl (g (x - 2)), .R, .go (.g p (g (x - 1)))⟩ :
        Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
      mem_cg (pv := (p, g (x - 1))) H.hS (g (x - 2)) (hI.gl hP)
    have hFi : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a) = .pl (g (x - 2)) := by
      rw [hFl _ (by omega) (by omega), show a + (x - a) - 2 = x - 2 by omega]
    have s0 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.c (g (x - 2))))
      (σ' := (.g p (g (x - 1))))
      (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
      hρ0 hO hFi
    have g0 := good_mix (P := P) (σ := (.g p (g (x - 1)))) (i := x - a + 1)
      (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
      (by rw [hOi1]; exact H.good_g (p, g (x - 1)) (hI.gl hP) _)
    rcases mv_cases H hr with ⟨hd, hm⟩ | ⟨hd, hm⟩
    ·
      have hQ : isPlus T q = false := H.hLm r hr q hq hd
      have hρ : (⟨.g p (g (x - 1)), .pl (g x), .mk q (g (x - 1)), .R, .go (.c r.t)⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_headG (pv := (p, g (x - 1))) H.hS (hI.gl hP) (g x) (by rw [hlook]; simp [headG, hq, hd])
      have hFi1 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1) = .mk q (g (x - 1)) := by
        rw [packV_mk (by omega) (by push_cast; omega) (by rw [mpos_minus hQ, hm]; omega), mark_minus hQ,
          upd_ne _ _ (by omega), show a - 1 + (x - a + 1) - 1 = x - 1 by omega]
      have s1 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.g p (g (x - 1))))
        (σ' := (.c (upd g x r.t (a + (x - a + 1 + 1) - 2))))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [show a + (x - a + 1 + 1) - 2 = x by omega, upd_eq]; exact hρ) hOi1 hFi1
      obtain ⟨k, hk⟩ := suffix (b := b) (Rl := Rl) H (upd g x r.t) (packV T a n p x g) _ (packV_mem H hI) (x - a + 1 + 1)
        (by omega) (by omega)
        (fun j h1 h2 => ⟨hOr j (by omega) (by omega) (by omega),
          hFr j (by omega) (by omega) (by rw [mpos_minus hQ, hm]; omega)⟩)
        hOout hFn1 hFn2 hFout hFsym
      have := hpre.trans (GRun.cons s0 g0 (GRun.cons s1 (good_c' H _ _ _ _ (packV_mem H hI _)) hk))
      exact ⟨_, by rw [show 1 + (x - a - 1).toNat + (k + 1 + 1 + 1) =
        (1 + (x - a - 1).toNat + k + 2) + 1 by omega] at this; exact this⟩
    ·
      have hQ : isPlus T q = true := isPlus_of hr hq hd
      have hρ1 : (⟨.g p (g (x - 1)), .pl (g x), .pl (g (x - 1)), .R, .go (.r q r.t)⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_headG (pv := (p, g (x - 1))) H.hS (hI.gl hP) (g x) (by rw [hlook]; simp [headG, hq, hd])
      have hρ2 : (⟨.r q r.t, .pl (g (x + 1)), .mkp q r.t, .R, .go (.c (g (x + 1)))⟩ :
          Rule (VSt Q S) P (VSym Q S)) ∈ conv T b ss qm Rl Gl :=
        mem_r (pv := (q, r.t)) H.hS (H.hR r hr q hq hd) (g (x + 1))
      have hFi1 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1) = .pl (g (x - 1)) := by
        rw [hFl _ (by omega) (by rw [mpos_plus hQ, hm]; omega), show a + (x - a + 1) - 2 = x - 1 by omega]
      have hFi2 : packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t) (x - a + 1 + 1) = .mkp q r.t := by
        rw [packV_mk (by omega) (by push_cast; omega) (by rw [mpos_plus hQ, hm]; omega), mark_plus hQ,
          show a - 1 + (x - a + 1 + 1) - 1 = x by omega, upd_eq]
      have hOi2 : packV T a n p x g (x - a + 1 + 1) = .pl (g (x + 1)) := by
        rw [packV_pl (by omega) (by omega) (by omega), show a + (x - a + 1 + 1) - 1 = x + 1 by omega]
      have s1 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.g p (g (x - 1))))
        (σ' := (.r q r.t))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        hρ1 hOi1 hFi1
      have g1 := good_mix (P := P) (σ := (.r q r.t)) (i := x - a + 1 + 1)
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [hOi2]; exact H.good_r (q, r.t) (H.hR r hr q hq hd) _)
      have s2 := mix_step_R (M := conv T b ss qm Rl Gl) (σ := (.r q r.t))
        (σ' := (.c (upd g x r.t (a + (x - a + 1 + 1 + 1) - 2))))
        (packV T (a - 1) (n + 2) q (x + mv r.d) (upd g x r.t)) (packV T a n p x g)
        (by rw [show a + (x - a + 1 + 1 + 1) - 2 = x + 1 by omega, upd_ne _ _ (by omega)]; exact hρ2) hOi2 hFi2
      obtain ⟨k, hk⟩ := suffix (b := b) (Rl := Rl) H (upd g x r.t) (packV T a n p x g) _ (packV_mem H hI) (x - a + 1 + 1 + 1)
        (by omega) (by omega)
        (fun j h1 h2 => ⟨hOr j (by omega) (by omega) (by omega),
          hFr j (by omega) (by omega) (by rw [mpos_plus hQ, hm]; omega)⟩)
        hOout hFn1 hFn2 hFout hFsym
      have := hpre.trans (GRun.cons s0 g0 (GRun.cons s1 g1 (GRun.cons s2 (good_c' H _ _ _ _ (packV_mem H hI _)) hk)))
      exact ⟨_, by rw [show 1 + (x - a - 1).toNat + (k + 1 + 1 + 1 + 1) =
        (1 + (x - a - 1).toNat + k + 3) + 1 by omega] at this; exact this⟩

end Step

section Spec
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}

theorem mem_conv {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ conv T b ss qm Rl Gl) :
    ρ = ⟨.L, .bl, .bl, .R, .go (.c b)⟩ ∨
    (∃ x ∈ allSyms ss qm Gl, ρ = ⟨.L, x, x, .L, .go .L⟩) ∨
    (∃ s x, ρ = ⟨.c s, .pl x, .pl s, .R, .go (.c x)⟩) ∨
    (∃ s, ρ = ⟨.c s, .bl, .pl s, .R, .go .e1⟩) ∨
    (∃ s p u, p ∈ qm ∧ (look T p u).bind (headC s p u) = some ρ) ∨
    (∃ s pv, pv ∈ Gl ∧ ρ = ⟨.c s, .mkp pv.1 pv.2, .pl s, .R, .go (.g pv.1 pv.2)⟩) ∨
    ρ = ⟨.e1, .bl, .pl b, .R, .go .e2⟩ ∨
    ρ = ⟨.e2, .bl, .bl, .L, .go .L⟩ ∨
    (∃ pv x, pv ∈ Rl ∧ ρ = ⟨.r pv.1 pv.2, .pl x, .mkp pv.1 pv.2, .R, .go (.c x)⟩) ∨
    (∃ pv u, pv ∈ Gl ∧ (look T pv.1 u).bind (headG pv.1 pv.2 u) = some ρ) := by
  unfold conv at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    List.mem_filterMap, or_false] at h
  rcases h with ((((h | ⟨x, hx, h⟩) | ⟨s, _, h⟩) | (h | h)) | ⟨pv, hpv, x, _, h⟩) | ⟨pv, hpv, u, _, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨x, hx, h.symm⟩)
  · unfold partC at h
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_filterMap] at h
    rcases h with ((⟨x, _, h⟩ | h) | ⟨p, hp, u, _, h⟩) | ⟨pv, hpv, h⟩
    · exact .inr (.inr (.inl ⟨s, x, h.symm⟩))
    · exact .inr (.inr (.inr (.inl ⟨s, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨s, p, u, hp, h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, pv, hpv, h.symm⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pv, x, hpv, h.symm⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨pv, u, hpv, h⟩))))))))

theorem headC_spec {s : S} {p : Q} {u : S} {ρ : Rule (VSt Q S) P (VSym Q S)}
    (h : (look T p u).bind (headC s p u) = some ρ) :
    ∃ r, look T p u = some r ∧ ∃ q, r.q = .go q ∧
      ((r.d = .L ∧ ρ = ⟨.c s, .mk p u, .mk q s, .R, .go (.c r.t)⟩) ∨
       (r.d ≠ .L ∧ ρ = ⟨.c s, .mk p u, .pl s, .R, .go (.r q r.t)⟩)) := by
  cases hl : look T p u with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl] at h
    simp only [Option.bind_some, headC] at h
    cases hq : r.q with
    | halt _ => rw [hq] at h; cases h
    | go q =>
      rw [hq] at h; dsimp only at h
      refine ⟨r, rfl, q, hq, ?_⟩
      by_cases hd : r.d = .L
      · rw [if_pos hd] at h; cases h; exact .inl ⟨hd, rfl⟩
      · rw [if_neg hd] at h; cases h; exact .inr ⟨hd, rfl⟩

theorem headG_spec {p : Q} {v u : S} {ρ : Rule (VSt Q S) P (VSym Q S)}
    (h : (look T p u).bind (headG p v u) = some ρ) :
    ∃ r, look T p u = some r ∧ ∃ q, r.q = .go q ∧
      ((r.d = .L ∧ ρ = ⟨.g p v, .pl u, .mk q v, .R, .go (.c r.t)⟩) ∨
       (r.d ≠ .L ∧ ρ = ⟨.g p v, .pl u, .pl v, .R, .go (.r q r.t)⟩)) := by
  cases hl : look T p u with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl] at h
    simp only [Option.bind_some, headG] at h
    cases hq : r.q with
    | halt _ => rw [hq] at h; cases h
    | go q =>
      rw [hq] at h; dsimp only at h
      refine ⟨r, rfl, q, hq, ?_⟩
      by_cases hd : r.d = .L
      · rw [if_pos hd] at h; cases h; exact .inl ⟨hd, rfl⟩
      · rw [if_neg hd] at h; cases h; exact .inr ⟨hd, rfl⟩

def wlook (T : Machine Q P S) (b : S) : VSt Q S → VSym Q S → Option (Rule (VSt Q S) P (VSym Q S))
  | .L, .bl => some ⟨.L, .bl, .bl, .R, .go (.c b)⟩
  | .L, x => some ⟨.L, x, x, .L, .go .L⟩
  | .c s, .pl x => some ⟨.c s, .pl x, .pl s, .R, .go (.c x)⟩
  | .c s, .bl => some ⟨.c s, .bl, .pl s, .R, .go .e1⟩
  | .c s, .mk p u => (look T p u).bind (headC s p u)
  | .c s, .mkp p v => some ⟨.c s, .mkp p v, .pl s, .R, .go (.g p v)⟩
  | .e1, .bl => some ⟨.e1, .bl, .pl b, .R, .go .e2⟩
  | .e2, .bl => some ⟨.e2, .bl, .bl, .L, .go .L⟩
  | .r p v, .pl x => some ⟨.r p v, .pl x, .mkp p v, .R, .go (.c x)⟩
  | .g p v, .pl u => (look T p u).bind (headG p v u)
  | _, _ => none

theorem allSyms_ne {x : VSym Q S} (h : x ∈ allSyms ss qm Gl) : x ≠ .bl := by
  simp only [allSyms, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> nofun

theorem wlook_mem {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ conv T b ss qm Rl Gl) :
    wlook T b ρ.p ρ.s = some ρ := by
  rcases mem_conv h with rfl | ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, p, u, _, e⟩ | ⟨_, _, _, rfl⟩ |
    rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨pv, u, _, e⟩
  · rfl
  · have := allSyms_ne hx
    cases x with
    | bl => exact absurd rfl this
    | pl _ => rfl
    | mk _ _ => rfl
    | mkp _ _ => rfl
  · rfl
  · rfl
  · obtain ⟨r, _, q, _, hc⟩ := headC_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact e
  · rfl
  · rfl
  · rfl
  · rfl
  · obtain ⟨r, _, q, _, hc⟩ := headG_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact e

theorem halted_of_wlook {q : VSt Q S} {i : Int} {t : Int → VSym Q S} (h : wlook T b q (t i) = none) :
    Halted (conv T b ss qm Rl Gl) ({ st := .go q, pos := i, tape := t } : Cfg (VSt Q S) P (VSym Q S)) := by
  intro c' ⟨ρ, hρ, hst, hs, _⟩
  injection hst with hst
  have := wlook_mem hρ
  rw [← hst, ← hs, h] at this
  cases this

end Spec

section Halt
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
  {good : VSt Q S → VSym Q S → Prop}

theorem good_at (H : Hyp T b ss qm Rl Gl good) {q : VSt Q S} {i : Int} {t : Int → VSym Q S}
    (h : good q (t i)) : Good good ({ st := .go q, pos := i, tape := t } : Cfg (VSt Q S) P (VSym Q S)) := by
  intro q' hq'; cases hq'; exact h

theorem halt_sim (H : Hyp T b ss qm Rl Gl good) {a : Int} {n : Nat} {p : Q} {x : Int} {g : Int → S}
    (hI : Inv T b Gl a n p x g) (hh : look T p (g x) = none) :
    ∃ k, GRun (conv T b ss qm Rl Gl) (Good good) k (encV T a n p x g) (haltV T a n p x g) ∧
      Halted (conv T b ss qm Rl Gl) (haltV T a n p x g) := by
  have hlo := hI.lo; have hhi := hI.hi
  have hF0 : ∀ j : Int, j < 1 → packV T (a - 1) n p x g j = .bl := fun j h => packV_out (by omega)
  cases hP : isPlus T p with
  | false =>
    have hmp : mpos T p x = x := mpos_minus hP x
    have hpre := prefix_ (b := b) (Rl := Rl) H hI (packV T (a - 1) n p x g) hF0 (x - a + 1) (by omega) (by omega)
      (fun j h1 h2 => by
        rw [packV_pl h1 (by omega) (by omega), show a - 1 + j - 1 = a + j - 2 by omega])
    rw [show a + (x - a + 1) - 2 = x - 1 by omega] at hpre
    have hE : haltV T a n p x g =
        { st := .go (.c (g (x - 1))), pos := x - a + 1,
          tape := mix (x - a + 1) (packV T (a - 1) n p x g) (packV T a n p x g) } := by
      simp [haltV, hP]
    refine ⟨_, hE ▸ hpre, hE ▸ halted_of_wlook ?_⟩
    rw [mix_ge (Int.le_refl _), packV_mk (by omega) (by omega) (by omega), mark_minus hP,
      show a + (x - a + 1) - 1 = x by omega]
    simp [wlook, hh]
  | true =>
    have hmp : mpos T p x = x - 1 := mpos_plus hP x
    have hpre := prefix_ (b := b) (Rl := Rl) H hI (packV T (a - 1) n p x g) hF0 (x - a) (by omega) (by omega)
      (fun j h1 h2 => by
        rw [packV_pl h1 (by omega) (by omega), show a - 1 + j - 1 = a + j - 2 by omega])
    rw [show a + (x - a) - 2 = x - 2 by omega] at hpre
    have hO : packV T a n p x g (x - a) = .mkp p (g (x - 1)) := by
      rw [packV_mk (by omega) (by omega) (by omega), mark_plus hP, show a + (x - a) - 1 = x - 1 by omega]
    have hOi1 : packV T a n p x g (x - a + 1) = .pl (g x) := by
      rw [packV_pl (by omega) (by omega) (by omega), show a + (x - a + 1) - 1 = x by omega]
    have hFi : packV T (a - 1) n p x g (x - a) = .pl (g (x - 2)) := by
      rw [packV_pl (by omega) (by omega) (by omega), show a - 1 + (x - a) - 1 = x - 2 by omega]
    have hE : haltV T a n p x g =
        { st := .go (.g p (g (x - 1))), pos := x - a + 1,
          tape := mix (x - a + 1) (packV T (a - 1) n p x g) (packV T a n p x g) } := by
      simp [haltV, hP]
    have s0 : Step (conv T b ss qm Rl Gl)
        { st := .go (.c (g (x - 2))), pos := x - a,
          tape := mix (x - a) (packV T (a - 1) n p x g) (packV T a n p x g) }
        { st := .go (.g p (g (x - 1))), pos := x - a + 1,
          tape := mix (x - a + 1) (packV T (a - 1) n p x g) (packV T a n p x g) } := by
      refine ⟨_, mem_cg (pv := (p, g (x - 1))) H.hS (g (x - 2)) (hI.gl hP), rfl, ?_, ?_⟩
      · simp only; rw [mix_ge (Int.le_refl _), hO]
      · simp only [fire, mv_R]; rw [← hFi, mix_step]
    refine ⟨_, hE ▸ hpre.trans (GRun.single s0 (good_at H (by
      rw [mix_ge (Int.le_refl _), hOi1]; exact H.good_g (p, g (x - 1)) (hI.gl hP) _))),
      hE ▸ halted_of_wlook ?_⟩
    rw [mix_ge (Int.le_refl _), hOi1]
    simp [wlook, hh]

end Halt

section Run
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
  {good : VSt Q S → VSym Q S → Prop}

def Wc (T : Machine Q P S) (a0 : Int) (n0 : Nat) (N : Nat) (c : Cfg Q P S) : Cfg (VSt Q S) P (VSym Q S) :=
  match c.st with
  | .go p => encV T (a0 - N) (n0 + 2 * N) p c.pos c.tape
  | .halt h => { st := .halt h, pos := 0, tape := fun _ => .bl }

def Ev (T : Machine Q P S) (a0 : Int) (n0 : Nat) (N : Nat) (e : Cfg Q P S) : Cfg (VSt Q S) P (VSym Q S) :=
  match e.st with
  | .go p => haltV T (a0 - N) (n0 + 2 * N) p e.pos e.tape
  | .halt h => { st := .halt h, pos := 0, tape := fun _ => .bl }

theorem run_sim (H : Hyp T b ss qm Rl Gl good) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q}
    (hc0 : c0.st = .go p0) (hI : Inv T b Gl a0 n0 p0 c0.pos c0.tape) :
    ∀ N {c : Cfg Q P S}, StepN T N c0 c →
      (∃ p, c.st = .go p ∧ Inv T b Gl (a0 - N) (n0 + 2 * N) p c.pos c.tape) ∧
      ∃ M, N ≤ M ∧ GRun (conv T b ss qm Rl Gl) (Good good) M (Wc T a0 n0 0 c0) (Wc T a0 n0 N c) := by
  intro N
  induction N with
  | zero =>
    intro c h
    cases h
    exact ⟨⟨p0, hc0, by simpa using hI⟩, 0, Nat.le_refl _, .refl _⟩
  | succ N ih =>
    intro c h
    obtain ⟨c₁, h₁, r, hr, hst, hs, rfl⟩ := StepN.last h
    obtain ⟨⟨p₁, hp₁, hI₁⟩, M₁, hM₁, hrun⟩ := ih h₁
    obtain ⟨q, hq⟩ : ∃ q, r.q = .go q := by
      have := (H.hG r hr).1
      cases hq : r.q with
      | go q => exact ⟨q, rfl⟩
      | halt _ => rw [hq] at this; cases this
    have hr' : r.p = p₁ := by rw [hp₁] at hst; injection hst with h; exact h.symm
    have hI' := inv_step H hI₁ hr hq
    obtain ⟨k, hk⟩ := step_sim H hI₁ hr hr' hs hq
    have hW : Wc T a0 n0 N c₁ = encV T (a0 - N) (n0 + 2 * N) p₁ c₁.pos c₁.tape := by simp [Wc, hp₁]
    have hW' : Wc T a0 n0 (N + 1) (fire r c₁) =
        encV T (a0 - N - 1) (n0 + 2 * N + 2) q (c₁.pos + mv r.d) (upd c₁.tape c₁.pos r.t) := by
      simp only [Wc, fire, hq]
      rw [show a0 - ((N + 1 : Nat) : Int) = a0 - (N : Int) - 1 by push_cast; omega,
        show n0 + 2 * (N + 1) = n0 + 2 * N + 2 by omega]
    refine ⟨⟨q, by simp [fire, hq], ?_⟩, M₁ + (k + 1), by omega, ?_⟩
    · simp only [fire]
      rw [show a0 - ((N + 1 : Nat) : Int) = a0 - (N : Int) - 1 by push_cast; omega,
        show n0 + 2 * (N + 1) = n0 + 2 * N + 2 by omega]
      exact hI'
    · rw [hW] at hrun; rw [hW']; exact hrun.trans hk

theorem look_none_of_halted (H : Hyp T b ss qm Rl Gl good) {e : Cfg Q P S} {p : Q} (hp : e.st = .go p)
    (hh : Halted T e) : look T p (e.tape e.pos) = none := by
  cases hl : look T p (e.tape e.pos) with
  | none => rfl
  | some r =>
    obtain ⟨hr, hrp, hrs⟩ := look_some hl
    exact (hh (fire r e) ⟨r, hr, by rw [hp, hrp], hrs.symm, rfl⟩).elim

theorem halts_sim (H : Hyp T b ss qm Rl Gl good) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q}
    (hc0 : c0.st = .go p0) (hI : Inv T b Gl a0 n0 p0 c0.pos c0.tape) {N : Nat} {e : Cfg Q P S}
    (h : HaltsIn T N c0 e) :
    ∃ M, N ≤ M ∧ GRun (conv T b ss qm Rl Gl) (Good good) M (Wc T a0 n0 0 c0) (Ev T a0 n0 N e) ∧
      Halted (conv T b ss qm Rl Gl) (Ev T a0 n0 N e) := by
  obtain ⟨⟨p, hp, hIe⟩, M, hM, hrun⟩ := run_sim H hc0 hI N h.1
  obtain ⟨k, hk, hH⟩ := halt_sim H hIe (look_none_of_halted H hp h.2)
  have hW : Wc T a0 n0 N e = encV T (a0 - N) (n0 + 2 * N) p e.pos e.tape := by simp [Wc, hp]
  have hE : Ev T a0 n0 N e = haltV T (a0 - N) (n0 + 2 * N) p e.pos e.tape := by simp [Ev, hp]
  rw [hW] at hrun
  exact ⟨M + k, by omega, hE ▸ hrun.trans hk, hE ▸ hH⟩

end Run

section DetRev
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}

theorem conv_det : Deterministic (conv T b ss qm Rl Gl) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hp hs
  have e₁ := wlook_mem h₁
  rw [hp, hs, wlook_mem h₂] at e₁
  exact hne (Option.some.inj e₁).symm

def lookB (T : Machine Q P S) (q : Q) (t : S) : Option (Rule Q P S) :=
  T.find? (fun r => (match r.q with
    | .go q' => q' == q
    | .halt _ => false) && r.t == t)

theorem lookB_of (hR : Reversible T) {r : Rule Q P S} (hr : r ∈ T) {q : Q} (hq : r.q = .go q) :
    lookB T q r.t = some r := by
  cases h : lookB T q r.t with
  | none =>
    have := List.find?_eq_none.mp h r hr
    simp [hq] at this
  | some r' =>
    have hr' := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hq', ht⟩ := hp
    have hq'' : r'.q = .go q := by
      revert hq'; cases r'.q <;> simp_all
    by_cases e : r' = r
    · rw [e]
    · exact absurd ht ((hR r' hr' r hr e (by rw [hq'', hq])).2)

def wback (T : Machine Q P S) (b : S) : Tgt (VSt Q S) P → VSym Q S → Option (Rule (VSt Q S) P (VSym Q S))
  | .go .L, .bl => some ⟨.e2, .bl, .bl, .L, .go .L⟩
  | .go .L, x => some ⟨.L, x, x, .L, .go .L⟩
  | .go (.c x), .bl => if x = b then some ⟨.L, .bl, .bl, .R, .go (.c b)⟩ else none
  | .go (.c x), .pl s => some ⟨.c s, .pl x, .pl s, .R, .go (.c x)⟩
  | .go (.c x), .mk q s => (lookB T q x).bind (fun r =>
      if isPlus T r.p then some ⟨.g r.p s, .pl r.s, .mk q s, .R, .go (.c x)⟩
      else some ⟨.c s, .mk r.p r.s, .mk q s, .R, .go (.c x)⟩)
  | .go (.c x), .mkp p v => some ⟨.r p v, .pl x, .mkp p v, .R, .go (.c x)⟩
  | .go .e1, .pl s => some ⟨.c s, .bl, .pl s, .R, .go .e1⟩
  | .go .e2, .pl t => if t = b then some ⟨.e1, .bl, .pl b, .R, .go .e2⟩ else none
  | .go (.r q t), .pl s => (lookB T q t).bind (fun r =>
      if isPlus T r.p then some ⟨.g r.p s, .pl r.s, .pl s, .R, .go (.r q t)⟩
      else some ⟨.c s, .mk r.p r.s, .pl s, .R, .go (.r q t)⟩)
  | .go (.g p v), .pl s => some ⟨.c s, .mkp p v, .pl s, .R, .go (.g p v)⟩
  | _, _ => none

structure RevHyp (T : Machine Q P S) (qm : List Q) (Gl : List (Q × S)) : Prop where
  hR : Reversible T
  hD : Deterministic T
  hqm : ∀ p ∈ qm, isPlus T p = false
  hGl : ∀ pv ∈ Gl, isPlus T pv.1 = true

theorem wback_mem (RH : RevHyp T qm Gl) {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ conv T b ss qm Rl Gl) :
    wback T b ρ.q ρ.t = some ρ := by
  rcases mem_conv h with rfl | ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, p, u, hp, e⟩ | ⟨_, _, _, rfl⟩ |
    rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨pv, u, hpv, e⟩
  · simp [wback]
  · have := allSyms_ne hx
    cases x with
    | bl => exact absurd rfl this
    | pl _ => rfl
    | mk _ _ => rfl
    | mkp _ _ => rfl
  · rfl
  · rfl
  · obtain ⟨r, hl, q, hq, hc⟩ := headC_spec e
    obtain ⟨hr, hrp, hrs⟩ := look_some hl
    have hb := lookB_of RH.hR hr hq
    have hm := RH.hqm p hp
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [wback, hb, Option.bind_some, hrp, hrs, hm]; rfl
    · simp only [wback, hb, Option.bind_some, hrp, hrs, hm]; rfl
  · rfl
  · simp [wback]
  · rfl
  · rfl
  · obtain ⟨r, hl, q, hq, hc⟩ := headG_spec e
    obtain ⟨hr, hrp, hrs⟩ := look_some hl
    have hb := lookB_of RH.hR hr hq
    have hm := RH.hGl pv hpv
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [wback, hb, Option.bind_some, hrp, hrs, hm, if_true]
    · simp only [wback, hb, Option.bind_some, hrp, hrs, hm, if_true]

def dirOf : Tgt (VSt Q S) P → Dir
  | .go .L => .L
  | _ => .R

theorem dir_mem {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ conv T b ss qm Rl Gl) :
    ρ.d = dirOf ρ.q := by
  rcases mem_conv h with rfl | ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, p, u, hp, e⟩ | ⟨_, _, _, rfl⟩ |
    rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨pv, u, hpv, e⟩ <;> try rfl
  · obtain ⟨r, _, q, _, hc⟩ := headC_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · obtain ⟨r, _, q, _, hc⟩ := headG_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem conv_rev (RH : RevHyp T qm Gl) : Reversible (conv T b ss qm Rl Gl) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hq
  refine ⟨by rw [dir_mem h₁, dir_mem h₂, hq], fun ht => hne ?_⟩
  have e₁ := wback_mem (b := b) RH h₁
  rw [hq, ht, wback_mem RH h₂] at e₁
  exact (Option.some.inj e₁).symm

end DetRev

end URTM.Conv1W

namespace URTM.Conv510

open URTM URTM.KState URTM.CTSH URTM.SimLemmas
open URTM.Conv55 (FSym upd_eq upd_ne upd_upd upd_comm upd3 upd_comp)

inductive TSt where
  | L | R0 | R1
  deriving DecidableEq

variable {Q P S : Type} [DecidableEq Q]

def convRule (qL : Q) (idx : Q → Nat) (r : Rule Q P S) : Option (Rule TSt P (FSym S)) :=
  match r.q with
  | .go q =>
    if r.p = qL then
      if r.d = .R then some ⟨.L, .pl r.s, .dn r.t (idx q), .R, .go .R0⟩ else none
    else if r.d = .R then some ⟨.R0, .up r.s (idx r.p), .dn r.t (idx q), .R, .go .R0⟩
    else some ⟨.R0, .up r.s (idx r.p), .pl r.t, .L, .go .L⟩
  | .halt _ => none

def symRules [DecidableEq S] (m : Nat) (s0 : S) (u : S) : List (Rule TSt P (FSym S)) :=
  [⟨.R0, .pl u, .up u 1, .L, .go .L⟩, ⟨.L, .dn u 1, .pl u, .R, .go .R0⟩] ++
  (if u = s0 then [] else [⟨.L, .pl u, .pl u, .L, .go .L⟩]) ++
  (List.range (m - 2)).flatMap (fun k =>
    [⟨.L, .dn u (k + 2), .dn u (k + 1), .R, .go .R1⟩, ⟨.R1, .up u (k + 1), .up u (k + 2), .L, .go .L⟩])

def conv [DecidableEq S] (T : Machine Q P S) (qL : Q) (s0 : S) (idx : Q → Nat) (m : Nat) (ss : List S) :
    Machine TSt P (FSym S) :=
  T.filterMap (convRule qL idx) ++ ss.flatMap (symRules m s0)

def enc (qL : Q) (idx : Q → Nat) (c : Cfg Q P S) : Cfg TSt P (FSym S) :=
  match c.st with
  | .go p =>
    if p = qL then { st := .go .L, pos := c.pos, tape := fun i => .pl (c.tape i) }
    else { st := .go .R0, pos := c.pos,
           tape := upd (fun i => .pl (c.tape i)) c.pos (.up (c.tape c.pos) (idx p)) }
  | .halt h => { st := .halt h, pos := c.pos, tape := fun i => .pl (c.tape i) }

def shapeOK [DecidableEq S] (qL : Q) (s0 : S) (r : Rule Q P S) : Bool :=
  match r.q with
  | .go q =>
    if r.p = qL then
      (r.d == .L && q == qL && r.s == r.t && r.s != s0) || (r.d == .R && r.s == s0 && r.t == s0 && q != qL)
    else
      (r.d == .R && r.t != s0 && q != qL) || (r.d == .L && r.s == s0 && r.t == s0 && q == qL)
  | .halt _ => false

def idxOK (qL : Q) (idx : Q → Nat) (m : Nat) (r : Rule Q P S) : Bool :=
  match r.q with
  | .go q => q == qL || (1 ≤ idx q && idx q < m)
  | .halt _ => true

theorem idxOK_spec {qL : Q} {idx : Q → Nat} {m : Nat} {r : Rule Q P S} (h : idxOK qL idx m r = true) {q : Q}
    (hq : r.q = .go q) (hqL : q ≠ qL) : 1 ≤ idx q ∧ idx q < m := by
  unfold idxOK at h; rw [hq] at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hqL
  · exact h

structure Hyp [DecidableEq S] (T : Machine Q P S) (qL : Q) (s0 : S) (idx : Q → Nat) (m : Nat) (ss : List S) :
    Prop where
  hS : ∀ s, s ∈ ss

  hidx : ∀ r ∈ T, idxOK qL idx m r = true
  hinj : ∀ p q, p ≠ qL → q ≠ qL → idx p = idx q → p = q
  hshape : ∀ r ∈ T, shapeOK qL s0 r = true

  hL : ∀ s ∈ ss, s ≠ s0 → (⟨qL, s, s, .L, .go qL⟩ : Rule Q P S) ∈ T

  hL0 : ∃ q, (⟨qL, s0, s0, .R, .go q⟩ : Rule Q P S) ∈ T

section Spec
variable [DecidableEq S] {qL : Q} {s0 : S}

theorem shape_spec {r : Rule Q P S} (h : shapeOK qL s0 r = true) :
    ∃ q, r.q = .go q ∧
      ((r.p = qL ∧ r.d = .L ∧ q = qL ∧ r.s = r.t ∧ r.s ≠ s0) ∨
       (r.p = qL ∧ r.d = .R ∧ r.s = s0 ∧ r.t = s0 ∧ q ≠ qL) ∨
       (r.p ≠ qL ∧ r.d = .R ∧ r.t ≠ s0 ∧ q ≠ qL) ∨
       (r.p ≠ qL ∧ r.d = .L ∧ r.s = s0 ∧ r.t = s0 ∧ q = qL)) := by
  unfold shapeOK at h
  split at h
  · rename_i q hq
    refine ⟨q, hq, ?_⟩
    split at h
    · rename_i hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨⟨hd, hq'⟩, hst⟩, hs0⟩ | ⟨⟨⟨hd, hs⟩, ht⟩, hq'⟩
      · exact .inl ⟨hp, hd, hq', hst, hs0⟩
      · exact .inr (.inl ⟨hp, hd, hs, ht, hq'⟩)
    · rename_i hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨hd, ht⟩, hq'⟩ | ⟨⟨⟨hd, hs⟩, ht⟩, hq'⟩
      · exact .inr (.inr (.inl ⟨hp, hd, ht, hq'⟩))
      · exact .inr (.inr (.inr ⟨hp, hd, hs, ht, hq'⟩))
  · cases h

theorem shape_R {r : Rule Q P S} (h : shapeOK qL s0 r = true) (hd : r.d = .R) {q : Q} (hq : r.q = .go q) :
    q ≠ qL := by
  obtain ⟨q', hq', hsh⟩ := shape_spec h
  rw [hq] at hq'; cases hq'
  rcases hsh with ⟨_, hd', _⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, hd', _⟩
  · rw [hd] at hd'; cases hd'
  · exact h'
  · exact h'
  · rw [hd] at hd'; cases hd'

theorem shape_L {r : Rule Q P S} (h : shapeOK qL s0 r = true) (hd : r.d ≠ .R) (hp : r.p ≠ qL) :
    r.t = s0 ∧ r.q = .go qL := by
  obtain ⟨q', hq', hsh⟩ := shape_spec h
  rcases hsh with ⟨hp', _⟩ | ⟨hp', _⟩ | ⟨_, hd', _⟩ | ⟨_, _, _, ht, hq''⟩
  · exact absurd hp' hp
  · exact absurd hp' hp
  · exact absurd hd' hd
  · exact ⟨ht, by rw [hq', hq'']⟩

end Spec

section Sim
variable [DecidableEq S] {T : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {m : Nat} {ss : List S}

theorem mem_sym {u : S} (hu : u ∈ ss) {ρ : Rule TSt P (FSym S)} (h : ρ ∈ symRules m s0 u) :
    ρ ∈ conv T qL s0 idx m ss :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, h⟩)

theorem mem_cnt {u : S} (hu : u ∈ ss) {k : Nat} (hk : k + 2 < m) {ρ : Rule TSt P (FSym S)}
    (h : ρ ∈ [(⟨.L, .dn u (k + 2), .dn u (k + 1), .R, .go .R1⟩ : Rule TSt P (FSym S)),
      ⟨.R1, .up u (k + 1), .up u (k + 2), .L, .go .L⟩]) :
    ρ ∈ conv T qL s0 idx m ss :=
  mem_sym hu (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩))

theorem mem_rule {r : Rule Q P S} (hr : r ∈ T) {ρ : Rule TSt P (FSym S)} (h : convRule qL idx r = some ρ) :
    ρ ∈ conv T qL s0 idx m ss :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨r, hr, h⟩)

def B (g : Int → FSym S) (x : Int) (t u : S) (j k : Nat) : Cfg TSt P (FSym S) :=
  { st := .go .L, pos := x, tape := upd (upd g x (.dn t (j - k))) (x + 1) (.up u (k + 1)) }

theorem count (hS : ∀ s, s ∈ ss) (g : Int → FSym S) (x : Int) (t u : S) (j : Nat) (hj : j < m) :
    ∀ k, k + 1 ≤ j → StepN (conv T qL s0 idx m ss) (2 * k) (B g x t u j 0) (B g x t u j k) := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hne : x + 1 ≠ x := by omega
    have s1 : Step (conv T qL s0 idx m ss) (B g x t u j k)
        { st := .go .R1, pos := x + 1, tape := upd (upd g x (.dn t (j - (k + 1)))) (x + 1) (.up u (k + 1)) } := by
      have hρ := mem_cnt (T := T) (qL := qL) (s0 := s0) (idx := idx) (m := m) (hS t) (k := j - k - 2)
        (by omega) (u := t) (List.mem_cons_self ..)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only [B]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
      · simp only [B, fire, mv]
        rw [upd3 _ (Ne.symm hne), show j - k - 2 + 1 = j - (k + 1) by omega]
    have s2 : Step (conv T qL s0 idx m ss)
        { st := .go .R1, pos := x + 1, tape := upd (upd g x (.dn t (j - (k + 1)))) (x + 1) (.up u (k + 1)) }
        (B g x t u j (k + 1)) := by
      have hρ := mem_cnt (T := T) (qL := qL) (s0 := s0) (idx := idx) (m := m) (hS u) (k := k) (by omega)
        (u := u) (ρ := ⟨.R1, .up u (k + 1), .up u (k + 2), .L, .go .L⟩) (by simp)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [upd_eq]
      · simp only [B, fire, mv]
        rw [upd_upd]; congr 1; omega
    have := h1.trans ((StepN.single s1).trans (StepN.single s2))
    rwa [show 2 * k + (1 + 1) = 2 * (k + 1) by omega] at this

theorem cont (H : Hyp T qL s0 idx m ss) (g : Int → S) (x : Int) (t : S) {q : Q} (hq : q ≠ qL)
    (hidx : 1 ≤ idx q ∧ idx q < m) :
    StepN (conv T qL s0 idx m ss) (2 * idx q)
      { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn t (idx q)) }
      (enc qL idx { st := .go q, pos := x + 1, tape := upd g x t }) := by
  obtain ⟨h1, hm⟩ := hidx
  have hne : x + 1 ≠ x := by omega
  have s1 : Step (conv T qL s0 idx m ss)
      { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn t (idx q)) }
      (B (fun i => .pl (g i)) x t (g (x + 1)) (idx q) 0) := by
    have hρ := mem_sym (T := T) (qL := qL) (idx := idx) (m := m) (H.hS (g (x + 1)))
      (ρ := ⟨.R0, .pl (g (x + 1)), .up (g (x + 1)) 1, .L, .go .L⟩) (s0 := s0) (by simp [symRules])
    refine ⟨_, hρ, rfl, ?_, ?_⟩
    · simp only; rw [upd_ne _ _ hne]
    · simp only [B, fire, mv, Nat.sub_zero]; congr 1; omega
  have s2 := count (T := T) (qL := qL) (s0 := s0) (idx := idx) H.hS (fun i => .pl (g i)) x t (g (x + 1))
    (idx q) hm (idx q - 1) (by omega)
  have s3 : Step (conv T qL s0 idx m ss) (B (fun i => .pl (g i)) x t (g (x + 1)) (idx q) (idx q - 1))
      (enc qL idx { st := .go q, pos := x + 1, tape := upd g x t }) := by
    have hρ := mem_sym (T := T) (qL := qL) (idx := idx) (m := m) (H.hS t)
      (ρ := ⟨.L, .dn t 1, .pl t, .R, .go .R0⟩) (s0 := s0) (by simp [symRules])
    refine ⟨_, hρ, rfl, ?_, ?_⟩
    · simp only [B]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
    · simp only [B, enc, fire, mv, hq, if_false]
      rw [upd_comm _ _ _ (Ne.symm hne), upd_upd, upd_comm _ _ _ hne, ← upd_comp FSym.pl]
      congr 2
      · rw [upd_ne _ _ hne]; congr 1; omega
  have := (StepN.single s1).trans (s2.trans (StepN.single s3))
  rwa [show 1 + (2 * (idx q - 1) + 1) = 2 * idx q by omega] at this

theorem step_sim (H : Hyp T qL s0 idx m ss) {c c' : Cfg Q P S} (h : Step T c c') :
    ∃ N, StepN (conv T qL s0 idx m ss) (N + 1) (enc qL idx c) (enc qL idx c') := by
  obtain ⟨r, hr, hst, hsr, rfl⟩ := h
  obtain ⟨st, x, g⟩ := c
  simp only at hst hsr
  subst hst
  obtain ⟨q, hq, hsh⟩ := shape_spec (H.hshape r hr)
  rcases hsh with ⟨hp, hd, hqL, hst, hs0⟩ | ⟨hp, hd, hs, ht, hqL⟩ | ⟨hp, hd, ht, hqL⟩ | ⟨hp, hd, hs, ht, hqL⟩
  ·
    subst hqL
    have hρ := mem_sym (T := T) (qL := q) (idx := idx) (m := m) (H.hS r.s)
      (ρ := ⟨.L, .pl r.s, .pl r.s, .L, .go .L⟩) (s0 := s0) (by simp [symRules, hs0])
    refine ⟨0, .single ⟨_, hρ, ?_, ?_, ?_⟩⟩
    · simp [enc, hp]
    · simp [enc, hp, hsr]
    · simp only [enc, fire, hq, hd, mv, hp, if_true]
      rw [← hst, upd_comp FSym.pl]
  ·
    have hρ : (⟨.L, .pl r.s, .dn r.t (idx q), .R, .go .R0⟩ : Rule TSt P (FSym S)) ∈ conv T qL s0 idx m ss :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    have s1 : Step (conv T qL s0 idx m ss) (enc qL idx ⟨.go r.p, x, g⟩)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) } := by
      refine ⟨_, hρ, ?_, ?_, ?_⟩
      · simp [enc, hp]
      · simp [enc, hp, hsr]
      · simp only [enc, fire, mv, hp, if_true]
    have s2 := cont H g x r.t hqL (idxOK_spec (H.hidx r hr) hq hqL)
    refine ⟨2 * idx q, ?_⟩
    have := (StepN.single s1).trans s2
    rw [show 1 + 2 * idx q = 2 * idx q + 1 by omega] at this
    simpa [fire, hq, hd, mv] using this
  ·
    have hρ : (⟨.R0, .up r.s (idx r.p), .dn r.t (idx q), .R, .go .R0⟩ : Rule TSt P (FSym S)) ∈
        conv T qL s0 idx m ss :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    have s1 : Step (conv T qL s0 idx m ss) (enc qL idx ⟨.go r.p, x, g⟩)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.dn r.t (idx q)) } := by
      refine ⟨_, hρ, ?_, ?_, ?_⟩
      · simp [enc, hp]
      · simp [enc, hp, hsr, upd_eq]
      · simp only [enc, fire, mv, hp, if_false]; rw [upd_upd]
    have s2 := cont H g x r.t hqL (idxOK_spec (H.hidx r hr) hq hqL)
    refine ⟨2 * idx q, ?_⟩
    have := (StepN.single s1).trans s2
    rw [show 1 + 2 * idx q = 2 * idx q + 1 by omega] at this
    simpa [fire, hq, hd, mv] using this
  ·
    subst hqL
    have hρ : (⟨.R0, .up r.s (idx r.p), .pl r.t, .L, .go .L⟩ : Rule TSt P (FSym S)) ∈ conv T q s0 idx m ss :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    refine ⟨0, .single ⟨_, hρ, ?_, ?_, ?_⟩⟩
    · simp [enc, hp]
    · simp [enc, hp, hsr, upd_eq]
    · simp only [enc, fire, hq, hd, mv, hp, if_false, if_true]
      rw [upd_upd, upd_comp FSym.pl]

theorem stepN_sim (H : Hyp T qL s0 idx m ss) {n : Nat} {a b : Cfg Q P S} (h : StepN T n a b) :
    ∃ N, n ≤ N ∧ StepN (conv T qL s0 idx m ss) N (enc qL idx a) (enc qL idx b) :=
  stepN_sim_of_step _ (fun h₁ => let ⟨j, hj⟩ := step_sim H h₁; ⟨j + 1, by omega, hj⟩) h

theorem halted_sim (H : Hyp T qL s0 idx m ss) {c : Cfg Q P S} {p : Q} (hc : c.st = .go p)
    (hh : Halted T c) : Halted (conv T qL s0 idx m ss) (enc qL idx c) := by
  obtain ⟨st, x, g⟩ := c
  simp only at hc; subst hc
  by_cases hp : p = qL
  · subst hp
    exfalso
    by_cases hs : g x = s0
    · obtain ⟨q, hq⟩ := H.hL0
      exact hh _ ⟨_, hq, rfl, hs, rfl⟩
    · exact hh _ ⟨_, H.hL (g x) (H.hS _) hs, rfl, rfl, rfl⟩
  · intro c' ⟨ρ, hρ, hst, hs, _⟩
    simp only [enc, hp, if_false, upd_eq] at hst hs
    rcases List.mem_append.mp hρ with h | h
    · obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp h
      unfold convRule at e
      split at e
      · split at e
        · split at e
          · cases e; cases hst
          · cases e
        · split at e
          · cases e
            simp only [FSym.up.injEq] at hs
            have := H.hinj _ _ hp (by assumption) hs.2
            subst this
            exact hh _ ⟨r, hr, rfl, hs.1, rfl⟩
          · cases e
            simp only [FSym.up.injEq] at hs
            have := H.hinj _ _ hp (by assumption) hs.2
            subst this
            exact hh _ ⟨r, hr, rfl, hs.1, rfl⟩
      · cases e
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
      simp only [symRules, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hu
      rcases hu with ((h1 | h1) | h1) | ⟨k, _, h2 | h2⟩
      · subst h1; cases hs
      · subst h1; cases hst
      · split at h1
        · cases h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1; cases hst
      · subst h2; cases hst
      · subst h2; cases hst

end Sim

section Main
variable [DecidableEq S] {T : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {m : Nat} {ss : List S}

theorem conv_simulates {α : Type} (H : Hyp T qL s0 idx m ss) (hD : Deterministic (conv T qL s0 idx m ss))
    (Halts : α → Prop) (a : Cfg Q P S) (ha : ∃ q, a.st = .go q)
    (fin : α → Cfg Q P S)
    (hsim :
      (∀ x, Halts x → ∃ N, HaltsIn T N a (fin x)) ∧
      (∀ N e, HaltsIn T N a e → ∃ x, Halts x ∧ e = fin x)) :
    (∀ x, Halts x → ∃ N, HaltsIn (conv T qL s0 idx m ss) N (enc qL idx a) (enc qL idx (fin x))) ∧
    (∀ N e, HaltsIn (conv T qL s0 idx m ss) N (enc qL idx a) e → ∃ x, Halts x ∧ e = enc qL idx (fin x)) := by
  have hG : ∀ r ∈ T, r.q.isGo = true := by
    intro r hr; obtain ⟨q, hq, _⟩ := shape_spec (H.hshape r hr); rw [hq]; rfl
  have haltsT : ∀ N e, HaltsIn T N a e →
      ∃ N', HaltsIn (conv T qL s0 idx m ss) N' (enc qL idx a) (enc qL idx e) := by
    intro N e ⟨hs, hh⟩
    obtain ⟨N', _, hs'⟩ := stepN_sim H hs
    obtain ⟨q, hq⟩ := StepN.go_of_allGo hG hs ha
    exact ⟨N', hs', halted_sim H hq hh⟩
  refine ⟨fun x hx => let ⟨N, hh⟩ := hsim.1 x hx; haltsT N _ hh, fun N e he => ?_⟩
  obtain ⟨M, e₀, h₀, rfl⟩ := back_of_fwd hD (fun _ e => enc qL idx e) haltsT
    (fun _ _ _ hb => let ⟨N', hN', hs⟩ := stepN_sim H hb; ⟨N', hN', _, hs⟩) N e he
  obtain ⟨x, hx, rfl⟩ := hsim.2 M e₀ h₀
  exact ⟨x, hx, rfl⟩

theorem mem_conv {ρ : Rule TSt P (FSym S)} (h : ρ ∈ conv T qL s0 idx m ss) :
    (∃ r ∈ T, convRule qL idx r = some ρ) ∨ (∃ u ∈ ss, ρ ∈ symRules m s0 u) := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_filterMap.mp h)
  · exact .inr (List.mem_flatMap.mp h)

omit [DecidableEq S] in
theorem convRule_spec {r : Rule Q P S} {ρ : Rule TSt P (FSym S)} (h : convRule qL idx r = some ρ) :
    ∃ q, r.q = .go q ∧
      ((r.p = qL ∧ r.d = .R ∧ ρ = ⟨.L, .pl r.s, .dn r.t (idx q), .R, .go .R0⟩) ∨
       (r.p ≠ qL ∧ r.d = .R ∧ ρ = ⟨.R0, .up r.s (idx r.p), .dn r.t (idx q), .R, .go .R0⟩) ∨
       (r.p ≠ qL ∧ r.d ≠ .R ∧ ρ = ⟨.R0, .up r.s (idx r.p), .pl r.t, .L, .go .L⟩)) := by
  unfold convRule at h
  cases hq : r.q with
  | halt _ => rw [hq] at h; cases h
  | go q =>
    rw [hq] at h
    refine ⟨q, rfl, ?_⟩
    by_cases hp : r.p = qL <;> by_cases hd : r.d = .R <;> simp only [hp, hd, if_true, if_false] at h
    · cases h; exact .inl ⟨hp, hd, rfl⟩
    · cases h
    · cases h; exact .inr (.inl ⟨hp, hd, rfl⟩)
    · cases h; exact .inr (.inr ⟨hp, hd, rfl⟩)

theorem sym_spec {u : S} {ρ : Rule TSt P (FSym S)} (h : ρ ∈ symRules m s0 u) :
    ρ = ⟨.R0, .pl u, .up u 1, .L, .go .L⟩ ∨ ρ = ⟨.L, .dn u 1, .pl u, .R, .go .R0⟩ ∨
    (u ≠ s0 ∧ ρ = ⟨.L, .pl u, .pl u, .L, .go .L⟩) ∨
    ∃ k, k + 2 < m ∧ (ρ = ⟨.L, .dn u (k + 2), .dn u (k + 1), .R, .go .R1⟩ ∨
      ρ = ⟨.R1, .up u (k + 1), .up u (k + 2), .L, .go .L⟩) := by
  simp only [symRules, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at h
  rcases h with ((h | h) | h) | ⟨k, hk, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · split at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rename_i hu
      exact .inr (.inr (.inl ⟨hu, h⟩))
  · exact .inr (.inr (.inr ⟨k, by omega, h⟩))

theorem conv_det (hT : Deterministic T) (hsh : ∀ r ∈ T, shapeOK qL s0 r = true)
    (hinj : ∀ p q, p ≠ qL → q ≠ qL → idx p = idx q → p = q) :
    Deterministic (conv T qL s0 idx m ss) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hp hs
  rcases mem_conv h₁ with ⟨r₁, hr₁, e₁⟩ | ⟨u₁, _, h₁⟩ <;> rcases mem_conv h₂ with ⟨r₂, hr₂, e₂⟩ | ⟨u₂, _, h₂⟩
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    have same : r₁.p = r₂.p → r₁.s = r₂.s → False := by
      intro hpp hss
      by_cases e : r₁ = r₂
      · subst e; rw [e₁] at e₂; cases e₂; exact hne rfl
      · exact hT r₁ hr₁ r₂ hr₂ e hpp hss
    rcases c₁ with ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
      rcases c₂ with ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ <;>
      simp only [FSym.pl.injEq, FSym.up.injEq, reduceCtorEq] at hp hs
    · exact same (p₁.trans p₂.symm) hs
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    obtain ⟨_, _, hsh₁⟩ := shape_spec (hsh r₁ hr₁)
    rcases c₁ with ⟨p₁, d₁, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
      rcases sym_spec h₂ with rfl | rfl | ⟨hu, rfl⟩ | ⟨k, _, rfl | rfl⟩ <;>
      simp only [FSym.pl.injEq, reduceCtorEq] at hp hs
    rcases hsh₁ with ⟨_, hd, _⟩ | ⟨_, _, hs0, _⟩ | ⟨hp', _⟩ | ⟨hp', _⟩
    · rw [d₁] at hd; cases hd
    · exact hu (hs ▸ hs0)
    · exact hp' p₁
    · exact hp' p₁
  · obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    obtain ⟨_, _, hsh₂⟩ := shape_spec (hsh r₂ hr₂)
    rcases c₂ with ⟨p₂, d₂, rfl⟩ | ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ <;>
      rcases sym_spec h₁ with rfl | rfl | ⟨hu, rfl⟩ | ⟨k, _, rfl | rfl⟩ <;>
      simp only [FSym.pl.injEq, reduceCtorEq] at hp hs
    rcases hsh₂ with ⟨_, hd, _⟩ | ⟨_, _, hs0, _⟩ | ⟨hp', _⟩ | ⟨hp', _⟩
    · rw [d₂] at hd; cases hd
    · exact hu (hs.symm ▸ hs0)
    · exact hp' p₂
    · exact hp' p₂
  · rcases sym_spec h₁ with rfl | rfl | ⟨_, rfl⟩ | ⟨k, _, rfl | rfl⟩ <;>
      rcases sym_spec h₂ with rfl | rfl | ⟨_, rfl⟩ | ⟨k', _, rfl | rfl⟩ <;>
      simp only [FSym.pl.injEq, FSym.up.injEq, FSym.dn.injEq, reduceCtorEq] at hp hs <;>
      (try subst hs) <;> (try (obtain ⟨rfl, _⟩ := hs)) <;> (try omega) <;>
      (first
        | exact hne rfl
        | (have : k = k' := by omega
           subst this; exact hne rfl))

end Main

section Lookup
variable [DecidableEq S] {T : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {m : Nat} {ss : List S}

def lookup (hat : Q → S → Option (Rule Q P S)) (qL : Q) (s0 : S) (idx : Q → Nat) (num : Nat → Q) (m : Nat) :
    TSt → FSym S → Option (Rule TSt P (FSym S))
  | .L, .pl s =>
    if s = s0 then (match hat qL s0 with
      | some r => if r.p = qL then convRule qL idx r else none
      | none => none)
    else some ⟨.L, .pl s, .pl s, .L, .go .L⟩
  | .L, .dn u k =>
    if k = 1 then some ⟨.L, .dn u 1, .pl u, .R, .go .R0⟩
    else if 2 ≤ k ∧ k < m then some ⟨.L, .dn u k, .dn u (k - 1), .R, .go .R1⟩ else none
  | .R0, .pl u => some ⟨.R0, .pl u, .up u 1, .L, .go .L⟩
  | .R0, .up s i =>
    match hat (num i) s with
    | some r => if r.p = qL then none else convRule qL idx r
    | none => none
  | .R1, .up u k => if 1 ≤ k ∧ k + 2 ≤ m then some ⟨.R1, .up u k, .up u (k + 1), .L, .go .L⟩ else none
  | _, _ => none

theorem lookup_sound (hS : ∀ s, s ∈ ss) {hat : Q → S → Option (Rule Q P S)}
    (hhat : ∀ p s r, hat p s = some r → r ∈ T) {num : Nat → Q} {p : TSt} {s : FSym S}
    {ρ : Rule TSt P (FSym S)} (h : lookup hat qL s0 idx num m p s = some ρ) :
    ρ ∈ conv T qL s0 idx m ss := by
  match p, s with
  | .L, .pl s =>
    simp only [lookup] at h
    split at h
    · split at h
      · rename_i r hr
        split at h
        · exact mem_rule (hhat _ _ _ hr) h
        · cases h
      · cases h
    · rename_i hs0; cases h
      exact mem_sym (hS s) (by simp [symRules, hs0])
  | .L, .dn u k =>
    simp only [lookup] at h
    split at h
    · cases h; subst_vars; exact mem_sym (hS u) (by simp [symRules])
    · split at h
      · cases h
        rename_i hk1 hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        exact mem_cnt (hS u) (k := k') (by omega) (by simp)
      · cases h
  | .R0, .pl u => simp only [lookup] at h; cases h; exact mem_sym (hS u) (by simp [symRules])
  | .R0, .up s i =>
    simp only [lookup] at h
    split at h
    · rename_i r hr
      split at h
      · cases h
      · exact mem_rule (hhat _ _ _ hr) h
    · cases h
  | .R1, .up u k =>
    simp only [lookup] at h
    split at h
    · cases h
      rename_i hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact mem_cnt (hS u) (k := k') (by omega) (ρ := ⟨.R1, .up u (k' + 1), .up u (k' + 2), .L, .go .L⟩) (by simp)
    · cases h
  | .L, .up _ _ => simp [lookup] at h
  | .R0, .dn _ _ => simp [lookup] at h
  | .R1, .pl _ => simp [lookup] at h
  | .R1, .dn _ _ => simp [lookup] at h

end Lookup

end URTM.Conv510

namespace URTM.Conv3P

open URTM URTM.KState URTM.SimLemmas URTM.Conv3Base
open URTM.Conv55 (upd_eq upd_ne upd_upd upd_comm upd3 upd_comp)
open URTM.Conv510 (TSt shapeOK shape_spec shape_R shape_L)

inductive CSym (S : Type) where
  | pl (s : S)
  | ct (s : S) (k : Nat)
  deriving DecidableEq

variable {Q P S : Type} [DecidableEq Q] [DecidableEq S]

def convRule (qL : Q) (idx : Q → Nat) (r : Rule Q P S) : Option (Rule TSt P (CSym S)) :=
  match r.q with
  | .go q =>
    if r.p = qL then
      if r.d = .R then some ⟨.L, .pl r.s, .ct r.t (idx q), .R, .go .R0⟩ else none
    else if r.d = .R then some ⟨.R0, .ct r.s (idx r.p), .ct r.t (idx q), .R, .go .R0⟩
    else some ⟨.R0, .ct r.s (idx r.p), .pl r.t, .L, .go .L⟩
  | .halt _ => none

def cntRules (need : S → Nat) (x : S) : List (Rule TSt P (CSym S)) :=
  (List.range (need x - 1)).map (fun k => ⟨.L, .ct x (k + 2), .ct x (k + 1), .R, .go .R1⟩) ++
  (List.range (need x - 1)).map (fun k => ⟨.R1, .ct x (k + 1), .ct x (k + 2), .L, .go .L⟩) ++
  (if 1 ≤ need x then [⟨.L, .ct x 1, .pl x, .R, .go .R0⟩] else [])

def conv (W : Machine Q P S) (qL : Q) (s0 : S) (idx : Q → Nat) (need : S → Nat) (syms : List S) :
    Machine TSt P (CSym S) :=
  W.filterMap (convRule qL idx) ++
  syms.filterMap (fun u => if 1 ≤ need u then some ⟨.R0, .pl u, .ct u 1, .L, .go .L⟩ else none) ++
  syms.flatMap (cntRules need) ++
  syms.filterMap (fun x => if x = s0 then none else some ⟨.L, .pl x, .pl x, .L, .go .L⟩)

def univ (need : S → Nat) (syms : List S) : List (CSym S) :=
  syms.map .pl ++ syms.flatMap (fun x => (List.range (need x)).map (fun k => .ct x (k + 1)))

def enc (qL : Q) (idx : Q → Nat) (c : Cfg Q P S) : Cfg TSt P (CSym S) :=
  match c.st with
  | .go p =>
    if p = qL then { st := .go .L, pos := c.pos, tape := fun i => .pl (c.tape i) }
    else { st := .go .R0, pos := c.pos,
           tape := upd (fun i => .pl (c.tape i)) c.pos (.ct (c.tape c.pos) (idx p)) }
  | .halt h => { st := .halt h, pos := c.pos, tape := fun i => .pl (c.tape i) }

def NeedOK (qL : Q) (idx : Q → Nat) (need : S → Nat) (syms : List S) (c : Cfg Q P S) : Prop :=
  ∀ q, c.st = .go q → q ≠ qL → idx q ≤ need (c.tape c.pos) ∧ c.tape c.pos ∈ syms

structure Hyp (W : Machine Q P S) (qL : Q) (s0 : S) (idx : Q → Nat) (need : S → Nat) (syms : List S) : Prop where

  hS : ∀ r ∈ W, r.s ∈ syms ∧ r.t ∈ syms
  hshape : ∀ r ∈ W, shapeOK qL s0 r = true

  hidx : ∀ r ∈ W, ∀ q, r.q = .go q → q ≠ qL → 1 ≤ idx q ∧ idx q ≤ need r.t
  hinj : ∀ p q, p ≠ qL → q ≠ qL → idx p = idx q → p = q

section Mem
variable {W : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {need : S → Nat} {syms : List S}

theorem mem_rule {r : Rule Q P S} (hr : r ∈ W) {ρ : Rule TSt P (CSym S)} (h : convRule qL idx r = some ρ) :
    ρ ∈ conv W qL s0 idx need syms := by
  unfold conv; simp only [List.mem_append, List.mem_filterMap]
  left; left; left; exact ⟨r, hr, h⟩

theorem mem_d3 {u : S} (hu : u ∈ syms) (h1 : 1 ≤ need u) :
    (⟨.R0, .pl u, .ct u 1, .L, .go .L⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms := by
  unfold conv; simp only [List.mem_append, List.mem_filterMap]
  left; left; right; exact ⟨u, hu, by simp [h1]⟩

theorem mem_cnt {x : S} (hx : x ∈ syms) {ρ : Rule TSt P (CSym S)} (h : ρ ∈ cntRules need x) :
    ρ ∈ conv W qL s0 idx need syms := by
  unfold conv; simp only [List.mem_append, List.mem_flatMap]
  left; right; exact ⟨x, hx, h⟩

theorem mem_d4 {x : S} (hx : x ∈ syms) {k : Nat} (hk : k + 2 ≤ need x) :
    (⟨.L, .ct x (k + 2), .ct x (k + 1), .R, .go .R1⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms :=
  mem_cnt hx (by unfold cntRules; simp only [List.mem_append, List.mem_map, List.mem_range]
                 left; left; exact ⟨k, by omega, rfl⟩)

theorem mem_d5 {x : S} (hx : x ∈ syms) {k : Nat} (hk : k + 2 ≤ need x) :
    (⟨.R1, .ct x (k + 1), .ct x (k + 2), .L, .go .L⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms :=
  mem_cnt hx (by unfold cntRules; simp only [List.mem_append, List.mem_map, List.mem_range]
                 left; right; exact ⟨k, by omega, rfl⟩)

theorem mem_d6 {x : S} (hx : x ∈ syms) (h1 : 1 ≤ need x) :
    (⟨.L, .ct x 1, .pl x, .R, .go .R0⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms :=
  mem_cnt hx (by unfold cntRules; simp [h1])

theorem mem_d8 {x : S} (hx : x ∈ syms) (h0 : x ≠ s0) :
    (⟨.L, .pl x, .pl x, .L, .go .L⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms := by
  unfold conv; simp only [List.mem_append, List.mem_filterMap]
  right; exact ⟨x, hx, by simp [h0]⟩

end Mem

section Sim
variable {W : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {need : S → Nat} {syms : List S}

def B (g : Int → CSym S) (x : Int) (t u : S) (j k : Nat) : Cfg TSt P (CSym S) :=
  { st := .go .L, pos := x, tape := upd (upd g x (.ct t (j - k))) (x + 1) (.ct u (k + 1)) }

theorem count (g : Int → CSym S) (x : Int) (t u : S) (j : Nat) (hts : t ∈ syms) (hus : u ∈ syms)
    (hjt : j ≤ need t) (hju : j ≤ need u) :
    ∀ k, k + 1 ≤ j → StepN (conv W qL s0 idx need syms) (2 * k) (B g x t u j 0) (B g x t u j k) := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hne : x + 1 ≠ x := by omega
    have s1 : Step (conv W qL s0 idx need syms) (B g x t u j k)
        { st := .go .R1, pos := x + 1, tape := upd (upd g x (.ct t (j - (k + 1)))) (x + 1) (.ct u (k + 1)) } := by
      have hρ := mem_d4 (W := W) (qL := qL) (s0 := s0) (idx := idx) (need := need) hts (k := j - k - 2) (by omega)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only [B]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
      · simp only [B, fire, mv]
        rw [upd3 _ (Ne.symm hne), show j - k - 2 + 1 = j - (k + 1) by omega]
    have s2 : Step (conv W qL s0 idx need syms)
        { st := .go .R1, pos := x + 1, tape := upd (upd g x (.ct t (j - (k + 1)))) (x + 1) (.ct u (k + 1)) }
        (B g x t u j (k + 1)) := by
      have hρ := mem_d5 (W := W) (qL := qL) (s0 := s0) (idx := idx) (need := need) hus (k := k) (by omega)
      refine ⟨_, hρ, rfl, ?_, ?_⟩
      · simp only; rw [upd_eq]
      · simp only [B, fire, mv]
        rw [upd_upd]; congr 1; omega
    have := h1.trans ((StepN.single s1).trans (StepN.single s2))
    rwa [show 2 * k + (1 + 1) = 2 * (k + 1) by omega] at this

theorem cont (g : Int → S) (x : Int) (t : S) {q : Q} (hq : q ≠ qL) (hts : t ∈ syms) (hus : g (x + 1) ∈ syms)
    (h1 : 1 ≤ idx q) (hjt : idx q ≤ need t) (hju : idx q ≤ need (g (x + 1))) :
    StepN (conv W qL s0 idx need syms) (2 * idx q)
      { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.ct t (idx q)) }
      (enc qL idx { st := .go q, pos := x + 1, tape := upd g x t }) := by
  have hne : x + 1 ≠ x := by omega
  have s1 : Step (conv W qL s0 idx need syms)
      { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.ct t (idx q)) }
      (B (fun i => .pl (g i)) x t (g (x + 1)) (idx q) 0) := by
    have hρ := mem_d3 (W := W) (qL := qL) (s0 := s0) (idx := idx) (need := need) hus (by omega)
    refine ⟨_, hρ, rfl, ?_, ?_⟩
    · simp only; rw [upd_ne _ _ hne]
    · simp only [B, fire, mv, Nat.sub_zero]; congr 1; omega
  have s2 := count (W := W) (qL := qL) (s0 := s0) (idx := idx) (fun i => .pl (g i)) x t (g (x + 1))
    (idx q) hts hus hjt hju (idx q - 1) (by omega)
  have s3 : Step (conv W qL s0 idx need syms) (B (fun i => .pl (g i)) x t (g (x + 1)) (idx q) (idx q - 1))
      (enc qL idx { st := .go q, pos := x + 1, tape := upd g x t }) := by
    have hρ := mem_d6 (W := W) (qL := qL) (s0 := s0) (idx := idx) (need := need) hts (by omega)
    refine ⟨_, hρ, rfl, ?_, ?_⟩
    · simp only [B]; rw [upd_ne _ _ (Ne.symm hne), upd_eq]; congr 1; omega
    · simp only [B, enc, fire, mv, hq, if_false]
      rw [upd_comm _ _ _ (Ne.symm hne), upd_upd, upd_comm _ _ _ hne, ← upd_comp CSym.pl]
      congr 2
      · rw [upd_ne _ _ hne]; congr 1; omega
  have := (StepN.single s1).trans (s2.trans (StepN.single s3))
  rwa [show 1 + (2 * (idx q - 1) + 1) = 2 * idx q by omega] at this

theorem step_sim (H : Hyp W qL s0 idx need syms) {c c' : Cfg Q P S} (h : Step W c c')
    (hN : NeedOK qL idx need syms c') :
    ∃ N, StepN (conv W qL s0 idx need syms) (N + 1) (enc qL idx c) (enc qL idx c') := by
  obtain ⟨r, hr, hst, hsr, rfl⟩ := h
  obtain ⟨st, x, g⟩ := c
  simp only at hst hsr
  subst hst
  obtain ⟨q, hq, hsh⟩ := shape_spec (H.hshape r hr)
  rcases hsh with ⟨hp, hd, hqL, hst, hs0⟩ | ⟨hp, hd, hs, ht, hqL⟩ | ⟨hp, hd, ht, hqL⟩ | ⟨hp, hd, hs, ht, hqL⟩
  ·
    subst hqL
    have hρ := mem_d8 (W := W) (qL := q) (idx := idx) (need := need) (H.hS r hr).1 hs0
    refine ⟨0, .single ⟨_, hρ, ?_, ?_, ?_⟩⟩
    · simp [enc, hp]
    · simp [enc, hp, hsr]
    · simp only [enc, fire, hq, hd, mv, hp, if_true]
      rw [← hst, upd_comp CSym.pl]
  ·
    have hρ : (⟨.L, .pl r.s, .ct r.t (idx q), .R, .go .R0⟩ : Rule TSt P (CSym S)) ∈ conv W qL s0 idx need syms :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    have s1 : Step (conv W qL s0 idx need syms) (enc qL idx ⟨.go r.p, x, g⟩)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.ct r.t (idx q)) } := by
      refine ⟨_, hρ, ?_, ?_, ?_⟩
      · simp [enc, hp]
      · simp [enc, hp, hsr]
      · simp only [enc, fire, mv, hp, if_true]
    have hN' := hN q (by simp [fire, hq]) hqL
    simp only [fire, hd, mv] at hN'
    rw [upd_ne _ _ (by omega)] at hN'
    obtain ⟨h1, h2⟩ := H.hidx r hr q hq hqL
    have s2 := cont (W := W) (s0 := s0) g x r.t hqL (H.hS r hr).2 hN'.2 h1 h2 hN'.1
    refine ⟨2 * idx q, ?_⟩
    have := (StepN.single s1).trans s2
    rw [show 1 + 2 * idx q = 2 * idx q + 1 by omega] at this
    simpa [fire, hq, hd, mv] using this
  ·
    have hρ : (⟨.R0, .ct r.s (idx r.p), .ct r.t (idx q), .R, .go .R0⟩ : Rule TSt P (CSym S)) ∈
        conv W qL s0 idx need syms :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    have s1 : Step (conv W qL s0 idx need syms) (enc qL idx ⟨.go r.p, x, g⟩)
        { st := .go .R0, pos := x + 1, tape := upd (fun i => .pl (g i)) x (.ct r.t (idx q)) } := by
      refine ⟨_, hρ, ?_, ?_, ?_⟩
      · simp [enc, hp]
      · simp [enc, hp, hsr, upd_eq]
      · simp only [enc, fire, mv, hp, if_false]; rw [upd_upd]
    have hN' := hN q (by simp [fire, hq]) hqL
    simp only [fire, hd, mv] at hN'
    rw [upd_ne _ _ (by omega)] at hN'
    obtain ⟨h1, h2⟩ := H.hidx r hr q hq hqL
    have s2 := cont (W := W) (s0 := s0) g x r.t hqL (H.hS r hr).2 hN'.2 h1 h2 hN'.1
    refine ⟨2 * idx q, ?_⟩
    have := (StepN.single s1).trans s2
    rw [show 1 + 2 * idx q = 2 * idx q + 1 by omega] at this
    simpa [fire, hq, hd, mv] using this
  ·
    subst hqL
    have hρ : (⟨.R0, .ct r.s (idx r.p), .pl r.t, .L, .go .L⟩ : Rule TSt P (CSym S)) ∈ conv W q s0 idx need syms :=
      mem_rule hr (by simp [convRule, hq, hp, hd])
    refine ⟨0, .single ⟨_, hρ, ?_, ?_, ?_⟩⟩
    · simp [enc, hp]
    · simp [enc, hp, hsr, upd_eq]
    · simp only [enc, fire, hq, hd, mv, hp, if_false, if_true]
      rw [upd_upd, upd_comp CSym.pl]

theorem grun_sim (H : Hyp W qL s0 idx need syms) {G : Cfg Q P S → Prop} (hG : ∀ c, G c → NeedOK qL idx need syms c)
    {n : Nat} {a b : Cfg Q P S} (h : GRun W G n a b) :
    ∃ N, n ≤ N ∧ StepN (conv W qL s0 idx need syms) N (enc qL idx a) (enc qL idx b) := by
  induction h with
  | refl => exact ⟨0, Nat.le_refl _, .refl _⟩
  | cons h₁ hg _ ih =>
    obtain ⟨j, hj⟩ := step_sim H h₁ (hG _ hg)
    obtain ⟨N, hN, hs⟩ := ih
    exact ⟨j + 1 + N, by omega, hj.trans hs⟩

theorem halted_sim (H : Hyp W qL s0 idx need syms) {c : Cfg Q P S} {p : Q} (hc : c.st = .go p) (hp : p ≠ qL)
    (hh : Halted W c) : Halted (conv W qL s0 idx need syms) (enc qL idx c) := by
  obtain ⟨st, x, g⟩ := c
  simp only at hc; subst hc
  intro c' ⟨ρ, hρ, hst, hs, _⟩
  simp only [enc, hp, if_false, upd_eq] at hst hs
  unfold conv at hρ
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hρ
  rcases hρ with ((⟨r, hr, e⟩ | ⟨u, _, e⟩) | ⟨u, _, e⟩) | ⟨u, _, e⟩
  · unfold convRule at e
    split at e
    · split at e
      · split at e
        · cases e; cases hst
        · cases e
      · split at e
        · cases e
          simp only [CSym.ct.injEq] at hs
          have := H.hinj _ _ hp (by assumption) hs.2
          subst this
          exact hh _ ⟨r, hr, rfl, hs.1, rfl⟩
        · cases e
          simp only [CSym.ct.injEq] at hs
          have := H.hinj _ _ hp (by assumption) hs.2
          subst this
          exact hh _ ⟨r, hr, rfl, hs.1, rfl⟩
    · cases e
  · split at e
    · cases e; cases hs
    · cases e
  · unfold cntRules at e
    simp only [List.mem_append, List.mem_map, List.mem_range] at e
    rcases e with (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | e
    · cases hst
    · cases hst
    · split at e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; subst e; cases hst
      · cases e
  · split at e
    · cases e
    · cases e; cases hst

end Sim

section DetRev
variable {W : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {need : S → Nat} {syms : List S}

theorem mem_conv {ρ : Rule TSt P (CSym S)} (h : ρ ∈ conv W qL s0 idx need syms) :
    (∃ r ∈ W, convRule qL idx r = some ρ) ∨
    (∃ u, 1 ≤ need u ∧ ρ = ⟨.R0, .pl u, .ct u 1, .L, .go .L⟩) ∨
    (∃ x k, k + 2 ≤ need x ∧ ρ = ⟨.L, .ct x (k + 2), .ct x (k + 1), .R, .go .R1⟩) ∨
    (∃ x k, k + 2 ≤ need x ∧ ρ = ⟨.R1, .ct x (k + 1), .ct x (k + 2), .L, .go .L⟩) ∨
    (∃ x, 1 ≤ need x ∧ ρ = ⟨.L, .ct x 1, .pl x, .R, .go .R0⟩) ∨
    (∃ x, x ≠ s0 ∧ ρ = ⟨.L, .pl x, .pl x, .L, .go .L⟩) := by
  unfold conv at h
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at h
  rcases h with ((⟨r, hr, e⟩ | ⟨u, _, e⟩) | ⟨x, _, e⟩) | ⟨x, _, e⟩
  · exact .inl ⟨r, hr, e⟩
  · split at e
    · rename_i h1; cases e; exact .inr (.inl ⟨u, h1, rfl⟩)
    · cases e
  · unfold cntRules at e
    simp only [List.mem_append, List.mem_map, List.mem_range] at e
    rcases e with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | e
    · exact .inr (.inr (.inl ⟨x, k, by omega, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨x, k, by omega, rfl⟩)))
    · split at e
      · rename_i h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        exact .inr (.inr (.inr (.inr (.inl ⟨x, h1, e⟩))))
      · cases e
  · split at e
    · cases e
    · rename_i h0; cases e; exact .inr (.inr (.inr (.inr (.inr ⟨x, h0, rfl⟩))))

omit [DecidableEq S] in
theorem convRule_spec {r : Rule Q P S} {ρ : Rule TSt P (CSym S)} (h : convRule qL idx r = some ρ) :
    ∃ q, r.q = .go q ∧
      ((r.p = qL ∧ r.d = .R ∧ ρ = ⟨.L, .pl r.s, .ct r.t (idx q), .R, .go .R0⟩) ∨
       (r.p ≠ qL ∧ r.d = .R ∧ ρ = ⟨.R0, .ct r.s (idx r.p), .ct r.t (idx q), .R, .go .R0⟩) ∨
       (r.p ≠ qL ∧ r.d ≠ .R ∧ ρ = ⟨.R0, .ct r.s (idx r.p), .pl r.t, .L, .go .L⟩)) := by
  unfold convRule at h
  cases hq : r.q with
  | halt _ => rw [hq] at h; cases h
  | go q =>
    rw [hq] at h
    refine ⟨q, rfl, ?_⟩
    by_cases hp : r.p = qL <;> by_cases hd : r.d = .R <;> simp only [hp, hd, if_true, if_false] at h
    · cases h; exact .inl ⟨hp, hd, rfl⟩
    · cases h
    · cases h; exact .inr (.inl ⟨hp, hd, rfl⟩)
    · cases h; exact .inr (.inr ⟨hp, hd, rfl⟩)

theorem conv_det (hT : Deterministic W) (hsh : ∀ r ∈ W, shapeOK qL s0 r = true)
    (hinj : ∀ p q, p ≠ qL → q ≠ qL → idx p = idx q → p = q) :
    Deterministic (conv W qL s0 idx need syms) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hp hs
  rcases mem_conv h₁ with ⟨r₁, hr₁, e₁⟩ | h₁' <;> rcases mem_conv h₂ with ⟨r₂, hr₂, e₂⟩ | h₂'
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    have same : r₁.p = r₂.p → r₁.s = r₂.s → False := by
      intro hpp hss
      by_cases e : r₁ = r₂
      · subst e; rw [e₁] at e₂; cases e₂; exact hne rfl
      · exact hT r₁ hr₁ r₂ hr₂ e hpp hss
    rcases c₁ with ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
      rcases c₂ with ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ <;>
      simp only [CSym.pl.injEq, CSym.ct.injEq, reduceCtorEq] at hp hs
    · exact same (p₁.trans p₂.symm) hs
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
    · exact same (hinj _ _ p₁ p₂ hs.2) hs.1
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    obtain ⟨_, _, hsh₁⟩ := shape_spec (hsh r₁ hr₁)
    rcases c₁ with ⟨p₁, d₁, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
      rcases h₂' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp only [CSym.pl.injEq, reduceCtorEq] at hp hs
    rcases hsh₁ with ⟨_, hd, _⟩ | ⟨_, _, hs0, _⟩ | ⟨hp', _⟩ | ⟨hp', _⟩
    · rw [d₁] at hd; cases hd
    · exact hx (hs ▸ hs0)
    · exact hp' p₁
    · exact hp' p₁
  · obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    obtain ⟨_, _, hsh₂⟩ := shape_spec (hsh r₂ hr₂)
    rcases c₂ with ⟨p₂, d₂, rfl⟩ | ⟨p₂, _, rfl⟩ | ⟨p₂, _, rfl⟩ <;>
      rcases h₁' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp only [CSym.pl.injEq, reduceCtorEq] at hp hs
    rcases hsh₂ with ⟨_, hd, _⟩ | ⟨_, _, hs0, _⟩ | ⟨hp', _⟩ | ⟨hp', _⟩
    · rw [d₂] at hd; cases hd
    · exact hx (hs.symm ▸ hs0)
    · exact hp' p₂
    · exact hp' p₂
  · rcases h₁' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;>
      rcases h₂' with ⟨u', _, rfl⟩ | ⟨x', k', _, rfl⟩ | ⟨x', k', _, rfl⟩ | ⟨x', _, rfl⟩ | ⟨x', _, rfl⟩ <;>
      simp only [CSym.pl.injEq, CSym.ct.injEq, reduceCtorEq] at hp hs <;>
      (try subst hs) <;> (try (obtain ⟨rfl, _⟩ := hs)) <;> (try omega) <;>
      (first
        | exact hne rfl
        | (have : k = k' := by omega
           subst this; exact hne rfl))

theorem conv_rev (hR : Reversible W) (hsh : ∀ r ∈ W, shapeOK qL s0 r = true)
    (hinj : ∀ p q, p ≠ qL → q ≠ qL → idx p = idx q → p = q) :
    Reversible (conv W qL s0 idx need syms) := by
  intro ρ₁ h₁ ρ₂ h₂ hne hq
  rcases mem_conv h₁ with ⟨r₁, hr₁, e₁⟩ | h₁' <;> rcases mem_conv h₂ with ⟨r₂, hr₂, e₂⟩ | h₂'
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    have same : r₁.q = r₂.q → r₁.t = r₂.t → False := by
      intro hqq htt
      by_cases e : r₁ = r₂
      · subst e; rw [e₁] at e₂; cases e₂; exact hne rfl
      · exact (hR r₁ hr₁ r₂ hr₂ e hqq).2 htt
    rcases c₁ with ⟨p₁, d₁, rfl⟩ | ⟨p₁, d₁, rfl⟩ | ⟨p₁, d₁, rfl⟩ <;>
      rcases c₂ with ⟨p₂, d₂, rfl⟩ | ⟨p₂, d₂, rfl⟩ | ⟨p₂, d₂, rfl⟩ <;>
      simp only [Tgt.go.injEq, reduceCtorEq] at hq <;>
      refine ⟨rfl, fun ht => ?_⟩ <;>
      simp only [CSym.ct.injEq, CSym.pl.injEq, reduceCtorEq] at ht
    all_goals first
      | (have e := hinj _ _ (shape_R (hsh r₁ hr₁) d₁ hq₁) (shape_R (hsh r₂ hr₂) d₂ hq₂) ht.2
         subst e; exact same (by rw [hq₁, hq₂]) ht.1)
      | (have h1 := shape_L (hsh r₁ hr₁) d₁ p₁
         have h2 := shape_L (hsh r₂ hr₂) d₂ p₂
         exact same (by rw [h1.2, h2.2]) ht)
  · obtain ⟨q₁, hq₁, c₁⟩ := convRule_spec e₁
    rcases c₁ with ⟨p₁, d₁, rfl⟩ | ⟨p₁, d₁, rfl⟩ | ⟨p₁, d₁, rfl⟩ <;>
      rcases h₂' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp only [Tgt.go.injEq, reduceCtorEq] at hq <;>
      refine ⟨rfl, fun ht => ?_⟩ <;>
      simp only [CSym.pl.injEq, reduceCtorEq] at ht
    exact hx (ht ▸ (shape_L (hsh r₁ hr₁) d₁ p₁).1)
  · obtain ⟨q₂, hq₂, c₂⟩ := convRule_spec e₂
    rcases c₂ with ⟨p₂, d₂, rfl⟩ | ⟨p₂, d₂, rfl⟩ | ⟨p₂, d₂, rfl⟩ <;>
      rcases h₁' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp only [Tgt.go.injEq, reduceCtorEq] at hq <;>
      refine ⟨rfl, fun ht => ?_⟩ <;>
      simp only [CSym.pl.injEq, reduceCtorEq] at ht
    exact hx (ht.symm ▸ (shape_L (hsh r₂ hr₂) d₂ p₂).1)
  · rcases h₁' with ⟨u, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, k, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;>
      rcases h₂' with ⟨u', _, rfl⟩ | ⟨x', k', _, rfl⟩ | ⟨x', k', _, rfl⟩ | ⟨x', _, rfl⟩ | ⟨x', _, rfl⟩ <;>
      simp only [Tgt.go.injEq, reduceCtorEq] at hq <;>
      refine ⟨rfl, fun ht => ?_⟩ <;>
      simp only [CSym.ct.injEq, CSym.pl.injEq, reduceCtorEq] at ht <;>
      (try subst ht) <;> (try (obtain ⟨rfl, _⟩ := ht)) <;> (try omega) <;>
      (first
        | exact hne rfl
        | (have : k = k' := by omega
           subst this; exact hne rfl))

end DetRev

section Syms
variable {W : Machine Q P S} {qL : Q} {s0 : S} {idx : Q → Nat} {need : S → Nat} {syms : List S}

theorem pl_univ {x : S} (hx : x ∈ syms) : (CSym.pl x) ∈ univ need syms :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem ct_univ {x : S} (hx : x ∈ syms) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ need x) : (CSym.ct x k) ∈ univ need syms :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega),
    by congr 1; omega⟩⟩)

theorem conv_syms (hS : ∀ r ∈ W, r.s ∈ syms ∧ r.t ∈ syms) (hsh : ∀ r ∈ W, shapeOK qL s0 r = true)
    (hidx : ∀ r ∈ W, ∀ q, r.q = .go q → q ≠ qL → 1 ≤ idx q ∧ idx q ≤ need r.t)
    (hsrc : ∀ r ∈ W, r.p ≠ qL → 1 ≤ idx r.p ∧ idx r.p ≤ need r.s) :
    ∀ ρ ∈ conv W qL s0 idx need syms, ρ.s ∈ univ need syms ∧ ρ.t ∈ univ need syms := by
  intro ρ h
  unfold conv at h
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at h
  rcases h with ((⟨r, hr, e⟩ | ⟨u, hu, e⟩) | ⟨x, hx, e⟩) | ⟨x, hx, e⟩
  · obtain ⟨q, hq, c⟩ := convRule_spec e
    rcases c with ⟨_, hd, rfl⟩ | ⟨hp, hd, rfl⟩ | ⟨hp, _, rfl⟩
    · have := hidx r hr q hq (shape_R (hsh r hr) hd hq)
      exact ⟨pl_univ (hS r hr).1, ct_univ (hS r hr).2 this.1 this.2⟩
    · have := hidx r hr q hq (shape_R (hsh r hr) hd hq)
      have h' := hsrc r hr hp
      exact ⟨ct_univ (hS r hr).1 h'.1 h'.2, ct_univ (hS r hr).2 this.1 this.2⟩
    · have h' := hsrc r hr hp
      exact ⟨ct_univ (hS r hr).1 h'.1 h'.2, pl_univ (hS r hr).2⟩
  · split at e
    · rename_i h1; cases e; exact ⟨pl_univ hu, ct_univ hu (Nat.le_refl _) h1⟩
    · cases e
  · unfold cntRules at e
    simp only [List.mem_append, List.mem_map, List.mem_range] at e
    rcases e with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | e
    · exact ⟨ct_univ hx (by omega) (by omega), ct_univ hx (by omega) (by omega)⟩
    · exact ⟨ct_univ hx (by omega) (by omega), ct_univ hx (by omega) (by omega)⟩
    · split at e
      · rename_i h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at e; subst e
        exact ⟨ct_univ hx (Nat.le_refl _) h1, pl_univ hx⟩
      · cases e
  · split at e
    · cases e
    · cases e; exact ⟨pl_univ hx, pl_univ hx⟩

end Syms

end URTM.Conv3P

namespace URTM.Conv3S

open URTM URTM.KState URTM.SimLemmas URTM.Conv3Base
open URTM.Conv1W (VSt VSym isPlus allSyms)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt shapeOK)

variable {Q P S : Type} [DecidableEq Q] [DecidableEq S]

def wsyms (ss : List S) (qm : List Q) (Gl : List (Q × S)) : List (VSym Q S) := .bl :: allSyms ss qm Gl

def conv (T : Machine Q P S) (b : S) (ss : List S) (qm : List Q) (Rl Gl : List (Q × S))
    (idx : VSt Q S → Nat) (need : VSym Q S → Nat) : Machine TSt P (CSym (VSym Q S)) :=
  Conv3P.conv (Conv1W.conv T b ss qm Rl Gl) .L .bl idx need (wsyms ss qm Gl)

def enc (T : Machine Q P S) (idx : VSt Q S → Nat) (a0 : Int) (n0 : Nat) (c : Cfg Q P S) :
    Cfg TSt P (CSym (VSym Q S)) :=
  Conv3P.enc .L idx (Conv1W.Wc T a0 n0 0 c)

def fin (T : Machine Q P S) (idx : VSt Q S → Nat) (a0 : Int) (n0 : Nat) (N : Nat) (e : Cfg Q P S) :
    Cfg TSt P (CSym (VSym Q S)) :=
  Conv3P.enc .L idx (Conv1W.Ev T a0 n0 N e)

structure Hyp (T : Machine Q P S) (b : S) (ss : List S) (qm : List Q) (Rl Gl : List (Q × S))
    (idx : VSt Q S → Nat) (need : VSym Q S → Nat) : Prop where
  hS : ∀ s, s ∈ ss

  hG : ∀ r ∈ T, r.q.isGo = true ∧ r.d ≠ .Z
  hD : Deterministic T
  hR : Reversible T

  hqm : ∀ q, isPlus T q = false → q ∈ qm
  hqm' : ∀ p ∈ qm, isPlus T p = false

  hRl : ∀ r ∈ T, ∀ q, r.q = .go q → r.d = .R → (q, r.t) ∈ Rl
  hRG : ∀ pv ∈ Rl, pv ∈ Gl
  hGl : ∀ pv ∈ Gl, isPlus T pv.1 = true

  hidx : ∀ r ∈ Conv1W.conv T b ss qm Rl Gl, ∀ q, r.q = .go q → q ≠ .L → 1 ≤ idx q ∧ idx q ≤ need r.t
  hinj : ∀ p q : VSt Q S, p ≠ .L → q ≠ .L → idx p = idx q → p = q

  need_c : ∀ s, ∀ x ∈ wsyms ss qm Gl, idx (.c s) ≤ need x
  need_r : ∀ pv ∈ Rl, ∀ x, idx (.r pv.1 pv.2) ≤ need (.pl x)
  need_g : ∀ pv ∈ Gl, ∀ u, idx (.g pv.1 pv.2) ≤ need (.pl u)
  need_e1 : idx .e1 ≤ need .bl
  need_e2 : idx .e2 ≤ need .bl

section Main
variable {T : Machine Q P S} {b : S} {ss : List S} {qm : List Q} {Rl Gl : List (Q × S)}
  {idx : VSt Q S → Nat} {need : VSym Q S → Nat}

theorem pl_mem (hS : ∀ s, s ∈ ss) (s : S) : (.pl s : VSym Q S) ∈ wsyms ss qm Gl := by
  simp only [wsyms, allSyms, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  right; left; left; exact ⟨s, hS s, rfl⟩

theorem mk_mem (hS : ∀ s, s ∈ ss) {p : Q} (hp : p ∈ qm) (s : S) : (.mk p s : VSym Q S) ∈ wsyms ss qm Gl := by
  simp only [wsyms, allSyms, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  right; left; right; exact ⟨p, hp, s, hS s, rfl⟩

theorem mkp_mem {pv : Q × S} (hpv : pv ∈ Gl) : (.mkp pv.1 pv.2 : VSym Q S) ∈ wsyms ss qm Gl := by
  simp only [wsyms, allSyms, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  right; right; exact ⟨pv, hpv, rfl⟩

theorem bl_mem : (.bl : VSym Q S) ∈ wsyms ss qm Gl := List.mem_cons_self ..

def good (idx : VSt Q S → Nat) (need : VSym Q S → Nat) (ws : List (VSym Q S)) (q : VSt Q S) (x : VSym Q S) :
    Prop :=
  q = .L ∨ (idx q ≤ need x ∧ x ∈ ws)

theorem hyp1W (H : Hyp T b ss qm Rl Gl idx need) :
    Conv1W.Hyp T b ss qm Rl Gl (good idx need (wsyms ss qm Gl)) where
  hS := H.hS
  hG := H.hG
  hD := H.hD
  hLm := Conv1W.hLm_of_rev H.hR
  hqm := H.hqm
  hR := H.hRl
  hRG := H.hRG
  good_c := fun s x hx => .inr ⟨H.need_c s x hx, hx⟩
  good_r := fun pv hpv x => .inr ⟨H.need_r pv hpv x, pl_mem H.hS x⟩
  good_g := fun pv hpv u => .inr ⟨H.need_g pv hpv u, pl_mem H.hS u⟩
  good_e1 := .inr ⟨H.need_e1, bl_mem⟩
  good_e2 := .inr ⟨H.need_e2, bl_mem⟩
  good_L := fun _ => .inl rfl

theorem w_syms (H : Hyp T b ss qm Rl Gl idx need) {ρ : Rule (VSt Q S) P (VSym Q S)}
    (h : ρ ∈ Conv1W.conv T b ss qm Rl Gl) : ρ.s ∈ wsyms ss qm Gl ∧ ρ.t ∈ wsyms ss qm Gl := by
  have hLm := Conv1W.hLm_of_rev H.hR
  rcases Conv1W.mem_conv h with rfl | ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, p, u, hp, e⟩ | ⟨_, pv, hpv, rfl⟩ |
    rfl | rfl | ⟨pv, x, hpv, rfl⟩ | ⟨pv, u, hpv, e⟩
  · exact ⟨bl_mem, bl_mem⟩
  · exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hx⟩
  · exact ⟨pl_mem H.hS _, pl_mem H.hS _⟩
  · exact ⟨bl_mem, pl_mem H.hS _⟩
  · obtain ⟨r, hl, q, hq, hc⟩ := Conv1W.headC_spec e
    obtain ⟨hr, _, _⟩ := Conv1W.look_some hl
    rcases hc with ⟨hd, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨mk_mem H.hS hp _, mk_mem H.hS (H.hqm _ (hLm r hr q hq hd)) _⟩
    · exact ⟨mk_mem H.hS hp _, pl_mem H.hS _⟩
  · exact ⟨mkp_mem hpv, pl_mem H.hS _⟩
  · exact ⟨bl_mem, pl_mem H.hS _⟩
  · exact ⟨bl_mem, bl_mem⟩
  · exact ⟨pl_mem H.hS _, mkp_mem (H.hRG pv hpv)⟩
  · obtain ⟨r, hl, q, hq, hc⟩ := Conv1W.headG_spec e
    obtain ⟨hr, _, _⟩ := Conv1W.look_some hl
    rcases hc with ⟨hd, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨pl_mem H.hS _, mk_mem H.hS (H.hqm _ (hLm r hr q hq hd)) _⟩
    · exact ⟨pl_mem H.hS _, pl_mem H.hS _⟩

theorem w_shape {ρ : Rule (VSt Q S) P (VSym Q S)} (h : ρ ∈ Conv1W.conv T b ss qm Rl Gl) :
    shapeOK .L .bl ρ = true := by
  rcases Conv1W.mem_conv h with rfl | ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, p, u, hp, e⟩ | ⟨_, pv, hpv, rfl⟩ |
    rfl | rfl | ⟨pv, x, hpv, rfl⟩ | ⟨pv, u, hpv, e⟩
  · simp [shapeOK]
  · have := Conv1W.allSyms_ne hx
    simp [shapeOK, this]
  · simp [shapeOK]
  · simp [shapeOK]
  · obtain ⟨r, hl, q, hq, hc⟩ := Conv1W.headC_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [shapeOK]
  · simp [shapeOK]
  · simp [shapeOK]
  · simp [shapeOK]
  · simp [shapeOK]
  · obtain ⟨r, hl, q, hq, hc⟩ := Conv1W.headG_spec e
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [shapeOK]

theorem hyp3P (H : Hyp T b ss qm Rl Gl idx need) :
    Conv3P.Hyp (Conv1W.conv T b ss qm Rl Gl) .L .bl idx need (wsyms ss qm Gl) where
  hS := fun _ h => w_syms H h
  hshape := fun _ h => w_shape h
  hidx := H.hidx
  hinj := H.hinj

theorem good_needOK (c : Cfg (VSt Q S) P (VSym Q S))
    (h : Conv1W.Good (good idx need (wsyms ss qm Gl)) c) : Conv3P.NeedOK .L idx need (wsyms ss qm Gl) c := by
  intro q hq hqL
  rcases h q hq with h | h
  · exact absurd h hqL
  · exact h

theorem conv_det (H : Hyp T b ss qm Rl Gl idx need) : Deterministic (conv T b ss qm Rl Gl idx need) :=
  Conv3P.conv_det Conv1W.conv_det (fun _ h => w_shape h) H.hinj

theorem conv_rev (H : Hyp T b ss qm Rl Gl idx need) : Reversible (conv T b ss qm Rl Gl idx need) :=
  Conv3P.conv_rev (Conv1W.conv_rev ⟨H.hR, H.hD, H.hqm', H.hGl⟩) (fun _ h => w_shape h) H.hinj

theorem halts_fwd (H : Hyp T b ss qm Rl Gl idx need) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q}
    (hc0 : c0.st = .go p0) (hI : Conv1W.Inv T b Gl a0 n0 p0 c0.pos c0.tape) {N : Nat} {e : Cfg Q P S}
    (h : HaltsIn T N c0 e) :
    ∃ M, N ≤ M ∧ HaltsIn (conv T b ss qm Rl Gl idx need) M (enc T idx a0 n0 c0) (fin T idx a0 n0 N e) := by
  obtain ⟨M, hM, hrun, hH⟩ := Conv1W.halts_sim (hyp1W H) hc0 hI h
  obtain ⟨M', hM', hs⟩ := Conv3P.grun_sim (hyp3P H) good_needOK hrun
  obtain ⟨⟨p, hp, _⟩, _⟩ := Conv1W.run_sim (hyp1W H) hc0 hI N h.1
  have hE : (Conv1W.Ev T a0 n0 N e).st = .go (if isPlus T p then .g p (e.tape (e.pos - 1)) else .c (e.tape (e.pos - 1))) := by
    simp [Conv1W.Ev, hp, Conv1W.haltV]
  refine ⟨M', by omega, hs, Conv3P.halted_sim (hyp3P H) hE ?_ hH⟩
  split <;> nofun

theorem conv_main (H : Hyp T b ss qm Rl Gl idx need) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q}
    (hc0 : c0.st = .go p0) (hI : Conv1W.Inv T b Gl a0 n0 p0 c0.pos c0.tape) :
    Deterministic (conv T b ss qm Rl Gl idx need) ∧ Reversible (conv T b ss qm Rl Gl idx need) ∧
    (∀ N e, HaltsIn T N c0 e →
      ∃ M, N ≤ M ∧ HaltsIn (conv T b ss qm Rl Gl idx need) M (enc T idx a0 n0 c0) (fin T idx a0 n0 N e)) ∧
    (∀ M e', HaltsIn (conv T b ss qm Rl Gl idx need) M (enc T idx a0 n0 c0) e' →
      ∃ N e, HaltsIn T N c0 e ∧ e' = fin T idx a0 n0 N e) := by
  have hD := conv_det H
  refine ⟨hD, conv_rev H, fun N e h => halts_fwd H hc0 hI h,
    back_of_fwd hD (fin T idx a0 n0) (fun N e h => let ⟨M, _, hM⟩ := halts_fwd H hc0 hI h; ⟨M, hM⟩)
      fun _ N _ hb => ?_⟩
  obtain ⟨_, M₁, hM₁, hrun⟩ := Conv1W.run_sim (hyp1W H) hc0 hI N hb
  obtain ⟨M₂, hM₂, hs⟩ := Conv3P.grun_sim (hyp3P H) good_needOK hrun
  exact ⟨M₂, by omega, _, hs⟩

def convM (T : Machine Q P S) (b : S) (ss : List S) (qm : List Q) (Rl Gl : List (Q × S))
    (idx : VSt Q S → Nat) (need : VSym Q S → Nat) : Machine TSt P (CSym (VSym Q S)) :=
  mirror (conv (mirror T) b ss qm Rl Gl idx need)

def encM (T : Machine Q P S) (idx : VSt Q S → Nat) (a0 : Int) (n0 : Nat) (c : Cfg Q P S) :
    Cfg TSt P (CSym (VSym Q S)) :=
  flipC (enc (mirror T) idx a0 n0 (flipC c))

def finM (T : Machine Q P S) (idx : VSt Q S → Nat) (a0 : Int) (n0 : Nat) (N : Nat) (e : Cfg Q P S) :
    Cfg TSt P (CSym (VSym Q S)) :=
  flipC (fin (mirror T) idx a0 n0 N (flipC e))

theorem convM_main (H : Hyp (mirror T) b ss qm Rl Gl idx need) {a0 : Int} {n0 : Nat} {c0 : Cfg Q P S} {p0 : Q}
    (hc0 : c0.st = .go p0) (hI : Conv1W.Inv (mirror T) b Gl a0 n0 p0 (-c0.pos) (fun i => c0.tape (-i))) :
    Deterministic (convM T b ss qm Rl Gl idx need) ∧ Reversible (convM T b ss qm Rl Gl idx need) ∧
    (∀ N e, HaltsIn T N c0 e →
      ∃ M, N ≤ M ∧ HaltsIn (convM T b ss qm Rl Gl idx need) M (encM T idx a0 n0 c0) (finM T idx a0 n0 N e)) ∧
    (∀ M e', HaltsIn (convM T b ss qm Rl Gl idx need) M (encM T idx a0 n0 c0) e' →
      ∃ N e, HaltsIn T N c0 e ∧ e' = finM T idx a0 n0 N e) := by
  obtain ⟨hD, hR, hf, hb⟩ := conv_main (c0 := flipC c0) H hc0 hI
  refine ⟨det_mirror hD, rev_mirror hR, fun N e h => ?_, fun M e' he' => ?_⟩
  · obtain ⟨M, hM, hh⟩ := hf N (flipC e) (haltsIn_mirror_iff.mpr h)
    exact ⟨M, hM, haltsIn_mirror_iff.mpr hh⟩
  · have := haltsIn_mirror_of (T := conv (mirror T) b ss qm Rl Gl idx need) he'
    obtain ⟨N, e, h, he⟩ := hb M _ this
    refine ⟨N, flipC e, ?_, ?_⟩
    · exact haltsIn_mirror_of h
    · rw [finM, flipC_flipC, ← he, flipC_flipC]

theorem convM_syms (H : Hyp (mirror T) b ss qm Rl Gl idx need)
    (hsrc : ∀ r ∈ Conv1W.conv (mirror T) b ss qm Rl Gl, r.p ≠ .L → 1 ≤ idx r.p ∧ idx r.p ≤ need r.s) :
    ∀ ρ ∈ convM T b ss qm Rl Gl idx need,
      ρ.s ∈ Conv3P.univ need (wsyms ss qm Gl) ∧ ρ.t ∈ Conv3P.univ need (wsyms ss qm Gl) := by
  intro ρ h
  have := Conv3P.conv_syms (fun _ h => w_syms H h) (fun _ h => w_shape h) H.hidx hsrc _ (mem_mirror.mp h)
  exact this

end Main

end URTM.Conv3S

namespace URTM.Gen.T3_600

open URTM URTM.KState URTM.SimLemmas URTM.Conv3Base URTM.Gen.K32_3
open URTM.Conv1W (VSt VSym isPlus)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt)

def T' : Machine St Ps Sy := dropHalt T

def TR : Machine St Ps Sy := mirror T'

def qmR : List St := [St.q0, St.q3, St.q4, St.q10, St.q11, St.q12, St.q13, St.q14, St.q18, St.q19, St.q20, St.q21, St.q22, St.q23, St.q24, St.q29, St.q30, St.q31]

def RlR : List (St × Sy) := [(St.q25, Sy.s0), (St.q25, Sy.s2), (St.q25, Sy.s1), (St.q26, Sy.s0), (St.q26, Sy.s2), (St.q26, Sy.s1), (St.q27, Sy.s0), (St.q27, Sy.s2), (St.q27, Sy.s1), (St.q28, Sy.s2), (St.q28, Sy.s1), (St.q1, Sy.s0), (St.q1, Sy.s2), (St.q1, Sy.s1), (St.q2, Sy.s0), (St.q5, Sy.s0), (St.q5, Sy.s2), (St.q5, Sy.s1), (St.q6, Sy.s0), (St.q6, Sy.s2), (St.q6, Sy.s1), (St.q7, Sy.s2), (St.q7, Sy.s1), (St.q15, Sy.s0), (St.q15, Sy.s2), (St.q15, Sy.s1), (St.q16, Sy.s0), (St.q16, Sy.s2), (St.q16, Sy.s1), (St.q17, Sy.s0), (St.q17, Sy.s2), (St.q17, Sy.s1), (St.q8, Sy.s0), (St.q8, Sy.s2), (St.q8, Sy.s1), (St.q9, Sy.s0)]

def GlR : List (St × Sy) := [(St.q25, Sy.s0), (St.q25, Sy.s2), (St.q25, Sy.s1), (St.q26, Sy.s0), (St.q26, Sy.s2), (St.q26, Sy.s1), (St.q27, Sy.s0), (St.q27, Sy.s2), (St.q27, Sy.s1), (St.q28, Sy.s2), (St.q28, Sy.s1), (St.q1, Sy.s0), (St.q1, Sy.s2), (St.q1, Sy.s1), (St.q2, Sy.s0), (St.q5, Sy.s0), (St.q5, Sy.s2), (St.q5, Sy.s1), (St.q6, Sy.s0), (St.q6, Sy.s2), (St.q6, Sy.s1), (St.q7, Sy.s2), (St.q7, Sy.s1), (St.q15, Sy.s0), (St.q15, Sy.s2), (St.q15, Sy.s1), (St.q16, Sy.s0), (St.q16, Sy.s2), (St.q16, Sy.s1), (St.q17, Sy.s0), (St.q17, Sy.s2), (St.q17, Sy.s1), (St.q8, Sy.s0), (St.q8, Sy.s2), (St.q8, Sy.s1), (St.q9, Sy.s0)]

def ordW : List (VSt St Sy) := [(VSt.c Sy.s0), (VSt.c Sy.s1), (VSt.c Sy.s2), VSt.e1, VSt.e2, (VSt.r St.q25 Sy.s0), (VSt.r St.q25 Sy.s2), (VSt.r St.q25 Sy.s1), (VSt.r St.q26 Sy.s0), (VSt.r St.q26 Sy.s2), (VSt.r St.q26 Sy.s1), (VSt.r St.q27 Sy.s0), (VSt.r St.q27 Sy.s2), (VSt.r St.q27 Sy.s1), (VSt.r St.q28 Sy.s2), (VSt.r St.q28 Sy.s1), (VSt.r St.q1 Sy.s0), (VSt.r St.q1 Sy.s2), (VSt.r St.q1 Sy.s1), (VSt.r St.q2 Sy.s0), (VSt.r St.q5 Sy.s0), (VSt.r St.q5 Sy.s2), (VSt.r St.q5 Sy.s1), (VSt.r St.q6 Sy.s0), (VSt.r St.q6 Sy.s2), (VSt.r St.q6 Sy.s1), (VSt.r St.q7 Sy.s2), (VSt.r St.q7 Sy.s1), (VSt.r St.q15 Sy.s0), (VSt.r St.q15 Sy.s2), (VSt.r St.q15 Sy.s1), (VSt.r St.q16 Sy.s0), (VSt.r St.q16 Sy.s2), (VSt.r St.q16 Sy.s1), (VSt.r St.q17 Sy.s0), (VSt.r St.q17 Sy.s2), (VSt.r St.q17 Sy.s1), (VSt.r St.q8 Sy.s0), (VSt.r St.q8 Sy.s2), (VSt.r St.q8 Sy.s1), (VSt.r St.q9 Sy.s0), (VSt.g St.q25 Sy.s0), (VSt.g St.q25 Sy.s2), (VSt.g St.q25 Sy.s1), (VSt.g St.q26 Sy.s0), (VSt.g St.q26 Sy.s2), (VSt.g St.q26 Sy.s1), (VSt.g St.q27 Sy.s0), (VSt.g St.q27 Sy.s2), (VSt.g St.q27 Sy.s1), (VSt.g St.q28 Sy.s2), (VSt.g St.q28 Sy.s1), (VSt.g St.q1 Sy.s0), (VSt.g St.q1 Sy.s2), (VSt.g St.q1 Sy.s1), (VSt.g St.q2 Sy.s0), (VSt.g St.q5 Sy.s0), (VSt.g St.q5 Sy.s2), (VSt.g St.q5 Sy.s1), (VSt.g St.q6 Sy.s0), (VSt.g St.q6 Sy.s2), (VSt.g St.q6 Sy.s1), (VSt.g St.q7 Sy.s2), (VSt.g St.q7 Sy.s1), (VSt.g St.q15 Sy.s0), (VSt.g St.q15 Sy.s2), (VSt.g St.q15 Sy.s1), (VSt.g St.q16 Sy.s0), (VSt.g St.q16 Sy.s2), (VSt.g St.q16 Sy.s1), (VSt.g St.q17 Sy.s0), (VSt.g St.q17 Sy.s2), (VSt.g St.q17 Sy.s1), (VSt.g St.q8 Sy.s0), (VSt.g St.q8 Sy.s2), (VSt.g St.q8 Sy.s1), (VSt.g St.q9 Sy.s0)]

def restW : List (VSt St Sy) := [VSt.L, (VSt.r St.q0 Sy.s0), (VSt.r St.q0 Sy.s1), (VSt.r St.q0 Sy.s2), (VSt.r St.q2 Sy.s1), (VSt.r St.q2 Sy.s2), (VSt.r St.q3 Sy.s0), (VSt.r St.q3 Sy.s1), (VSt.r St.q3 Sy.s2), (VSt.r St.q4 Sy.s0), (VSt.r St.q4 Sy.s1), (VSt.r St.q4 Sy.s2), (VSt.r St.q7 Sy.s0), (VSt.r St.q9 Sy.s1), (VSt.r St.q9 Sy.s2), (VSt.r St.q10 Sy.s0), (VSt.r St.q10 Sy.s1), (VSt.r St.q10 Sy.s2), (VSt.r St.q11 Sy.s0), (VSt.r St.q11 Sy.s1), (VSt.r St.q11 Sy.s2), (VSt.r St.q12 Sy.s0), (VSt.r St.q12 Sy.s1), (VSt.r St.q12 Sy.s2), (VSt.r St.q13 Sy.s0), (VSt.r St.q13 Sy.s1), (VSt.r St.q13 Sy.s2), (VSt.r St.q14 Sy.s0), (VSt.r St.q14 Sy.s1), (VSt.r St.q14 Sy.s2), (VSt.r St.q18 Sy.s0), (VSt.r St.q18 Sy.s1), (VSt.r St.q18 Sy.s2), (VSt.r St.q19 Sy.s0), (VSt.r St.q19 Sy.s1), (VSt.r St.q19 Sy.s2), (VSt.r St.q20 Sy.s0), (VSt.r St.q20 Sy.s1), (VSt.r St.q20 Sy.s2), (VSt.r St.q21 Sy.s0), (VSt.r St.q21 Sy.s1), (VSt.r St.q21 Sy.s2), (VSt.r St.q22 Sy.s0), (VSt.r St.q22 Sy.s1), (VSt.r St.q22 Sy.s2), (VSt.r St.q23 Sy.s0), (VSt.r St.q23 Sy.s1), (VSt.r St.q23 Sy.s2), (VSt.r St.q24 Sy.s0), (VSt.r St.q24 Sy.s1), (VSt.r St.q24 Sy.s2), (VSt.r St.q28 Sy.s0), (VSt.r St.q29 Sy.s0), (VSt.r St.q29 Sy.s1), (VSt.r St.q29 Sy.s2), (VSt.r St.q30 Sy.s0), (VSt.r St.q30 Sy.s1), (VSt.r St.q30 Sy.s2), (VSt.r St.q31 Sy.s0), (VSt.r St.q31 Sy.s1), (VSt.r St.q31 Sy.s2), (VSt.g St.q0 Sy.s0), (VSt.g St.q0 Sy.s1), (VSt.g St.q0 Sy.s2), (VSt.g St.q2 Sy.s1), (VSt.g St.q2 Sy.s2), (VSt.g St.q3 Sy.s0), (VSt.g St.q3 Sy.s1), (VSt.g St.q3 Sy.s2), (VSt.g St.q4 Sy.s0), (VSt.g St.q4 Sy.s1), (VSt.g St.q4 Sy.s2), (VSt.g St.q7 Sy.s0), (VSt.g St.q9 Sy.s1), (VSt.g St.q9 Sy.s2), (VSt.g St.q10 Sy.s0), (VSt.g St.q10 Sy.s1), (VSt.g St.q10 Sy.s2), (VSt.g St.q11 Sy.s0), (VSt.g St.q11 Sy.s1), (VSt.g St.q11 Sy.s2), (VSt.g St.q12 Sy.s0), (VSt.g St.q12 Sy.s1), (VSt.g St.q12 Sy.s2), (VSt.g St.q13 Sy.s0), (VSt.g St.q13 Sy.s1), (VSt.g St.q13 Sy.s2), (VSt.g St.q14 Sy.s0), (VSt.g St.q14 Sy.s1), (VSt.g St.q14 Sy.s2), (VSt.g St.q18 Sy.s0), (VSt.g St.q18 Sy.s1), (VSt.g St.q18 Sy.s2), (VSt.g St.q19 Sy.s0), (VSt.g St.q19 Sy.s1), (VSt.g St.q19 Sy.s2), (VSt.g St.q20 Sy.s0), (VSt.g St.q20 Sy.s1), (VSt.g St.q20 Sy.s2), (VSt.g St.q21 Sy.s0), (VSt.g St.q21 Sy.s1), (VSt.g St.q21 Sy.s2), (VSt.g St.q22 Sy.s0), (VSt.g St.q22 Sy.s1), (VSt.g St.q22 Sy.s2), (VSt.g St.q23 Sy.s0), (VSt.g St.q23 Sy.s1), (VSt.g St.q23 Sy.s2), (VSt.g St.q24 Sy.s0), (VSt.g St.q24 Sy.s1), (VSt.g St.q24 Sy.s2), (VSt.g St.q28 Sy.s0), (VSt.g St.q29 Sy.s0), (VSt.g St.q29 Sy.s1), (VSt.g St.q29 Sy.s2), (VSt.g St.q30 Sy.s0), (VSt.g St.q30 Sy.s1), (VSt.g St.q30 Sy.s2), (VSt.g St.q31 Sy.s0), (VSt.g St.q31 Sy.s1), (VSt.g St.q31 Sy.s2)]
def allVSt : List (VSt St Sy) := ordW ++ restW
def idx (q : VSt St Sy) : Nat := allVSt.idxOf q + 1
def numf (i : Nat) : VSt St Sy := allVSt.getD (i - 1) .L

def needL : List (VSym St Sy × Nat) := [(VSym.bl, 5), ((VSym.pl Sy.s0), 77), ((VSym.pl Sy.s1), 77), ((VSym.pl Sy.s2), 77), ((VSym.mk St.q0 Sy.s0), 3), ((VSym.mk St.q0 Sy.s1), 3), ((VSym.mk St.q0 Sy.s2), 3), ((VSym.mk St.q3 Sy.s0), 3), ((VSym.mk St.q3 Sy.s1), 3), ((VSym.mk St.q3 Sy.s2), 3), ((VSym.mk St.q4 Sy.s0), 3), ((VSym.mk St.q4 Sy.s1), 3), ((VSym.mk St.q4 Sy.s2), 3), ((VSym.mk St.q10 Sy.s0), 3), ((VSym.mk St.q10 Sy.s1), 3), ((VSym.mk St.q10 Sy.s2), 3), ((VSym.mk St.q11 Sy.s0), 3), ((VSym.mk St.q11 Sy.s1), 3), ((VSym.mk St.q11 Sy.s2), 3), ((VSym.mk St.q12 Sy.s0), 3), ((VSym.mk St.q12 Sy.s1), 3), ((VSym.mk St.q12 Sy.s2), 3), ((VSym.mk St.q13 Sy.s0), 3), ((VSym.mk St.q13 Sy.s1), 3), ((VSym.mk St.q13 Sy.s2), 3), ((VSym.mk St.q14 Sy.s0), 3), ((VSym.mk St.q14 Sy.s1), 3), ((VSym.mk St.q14 Sy.s2), 3), ((VSym.mk St.q18 Sy.s0), 3), ((VSym.mk St.q18 Sy.s1), 3), ((VSym.mk St.q18 Sy.s2), 3), ((VSym.mk St.q19 Sy.s0), 3), ((VSym.mk St.q19 Sy.s1), 3), ((VSym.mk St.q19 Sy.s2), 3), ((VSym.mk St.q20 Sy.s0), 3), ((VSym.mk St.q20 Sy.s1), 3), ((VSym.mk St.q20 Sy.s2), 3), ((VSym.mk St.q21 Sy.s0), 3), ((VSym.mk St.q21 Sy.s1), 3), ((VSym.mk St.q21 Sy.s2), 3), ((VSym.mk St.q22 Sy.s0), 3), ((VSym.mk St.q22 Sy.s1), 3), ((VSym.mk St.q22 Sy.s2), 3), ((VSym.mk St.q23 Sy.s0), 3), ((VSym.mk St.q23 Sy.s1), 3), ((VSym.mk St.q23 Sy.s2), 3), ((VSym.mk St.q24 Sy.s0), 3), ((VSym.mk St.q24 Sy.s1), 3), ((VSym.mk St.q24 Sy.s2), 3), ((VSym.mk St.q29 Sy.s0), 3), ((VSym.mk St.q29 Sy.s1), 3), ((VSym.mk St.q29 Sy.s2), 3), ((VSym.mk St.q30 Sy.s0), 3), ((VSym.mk St.q30 Sy.s1), 3), ((VSym.mk St.q30 Sy.s2), 3), ((VSym.mk St.q31 Sy.s0), 3), ((VSym.mk St.q31 Sy.s1), 3), ((VSym.mk St.q31 Sy.s2), 3), ((VSym.mkp St.q25 Sy.s0), 3), ((VSym.mkp St.q25 Sy.s2), 3), ((VSym.mkp St.q25 Sy.s1), 3), ((VSym.mkp St.q26 Sy.s0), 3), ((VSym.mkp St.q26 Sy.s2), 3), ((VSym.mkp St.q26 Sy.s1), 3), ((VSym.mkp St.q27 Sy.s0), 3), ((VSym.mkp St.q27 Sy.s2), 3), ((VSym.mkp St.q27 Sy.s1), 3), ((VSym.mkp St.q28 Sy.s2), 3), ((VSym.mkp St.q28 Sy.s1), 3), ((VSym.mkp St.q1 Sy.s0), 3), ((VSym.mkp St.q1 Sy.s2), 3), ((VSym.mkp St.q1 Sy.s1), 3), ((VSym.mkp St.q2 Sy.s0), 3), ((VSym.mkp St.q5 Sy.s0), 3), ((VSym.mkp St.q5 Sy.s2), 3), ((VSym.mkp St.q5 Sy.s1), 3), ((VSym.mkp St.q6 Sy.s0), 3), ((VSym.mkp St.q6 Sy.s2), 3), ((VSym.mkp St.q6 Sy.s1), 3), ((VSym.mkp St.q7 Sy.s2), 3), ((VSym.mkp St.q7 Sy.s1), 3), ((VSym.mkp St.q15 Sy.s0), 3), ((VSym.mkp St.q15 Sy.s2), 3), ((VSym.mkp St.q15 Sy.s1), 3), ((VSym.mkp St.q16 Sy.s0), 3), ((VSym.mkp St.q16 Sy.s2), 3), ((VSym.mkp St.q16 Sy.s1), 3), ((VSym.mkp St.q17 Sy.s0), 3), ((VSym.mkp St.q17 Sy.s2), 3), ((VSym.mkp St.q17 Sy.s1), 3), ((VSym.mkp St.q8 Sy.s0), 3), ((VSym.mkp St.q8 Sy.s2), 3), ((VSym.mkp St.q8 Sy.s1), 3), ((VSym.mkp St.q9 Sy.s0), 3)]
def need (x : VSym St Sy) : Nat := (needL.lookup x).getD 0

theorem subT' : ∀ r ∈ T', r ∈ T := fun _ hr => (mem_dropHalt.mp hr).1
theorem hDR : Deterministic TR := det_mirror (Deterministic.mono subT' hD)
theorem hRR : Reversible TR := rev_mirror (Reversible.mono subT' hR)

def WR : Machine (VSt St Sy) Ps (VSym St Sy) := Conv1W.conv TR Sy.s0 ss qmR RlR GlR
def rlOK (r : Rule St Ps Sy) : Bool :=
  match r.q with
  | .go q => r.d != .R || RlR.contains (q, r.t)
  | .halt _ => true
def idxOK (r : Rule (VSt St Sy) Ps (VSym St Sy)) : Bool :=
  match r.q with
  | .go q => q == .L || (decide (1 ≤ idx q) && decide (idx q ≤ need r.t))
  | .halt _ => true
def srcOK (r : Rule (VSt St Sy) Ps (VSym St Sy)) : Bool :=
  r.p == .L || (decide (1 ≤ idx r.p) && decide (idx r.p ≤ need r.s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hG' : ∀ r ∈ TR, r.q.isGo = true ∧ r.d ≠ .Z := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hRl' : ∀ r ∈ TR, rlOK r = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hqm' : ∀ p ∈ qmR, isPlus TR p = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hRG : ∀ pv ∈ RlR, pv ∈ GlR := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hGl : ∀ pv ∈ GlR, isPlus TR pv.1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hqm : ∀ q, isPlus TR q = false → q ∈ qmR := by intro q; cases q <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hidx' : ∀ r ∈ WR, idxOK r = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hsrc' : ∀ r ∈ WR, srcOK r = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem dec_idx : ∀ q ∈ allVSt, numf (idx q) = q := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem allVSt_all : ∀ q : VSt St Sy, q ∈ allVSt := by
  intro q
  cases q with
  | L => decide +kernel
  | c s => cases s <;> decide +kernel
  | e1 => decide +kernel
  | e2 => decide +kernel
  | r p v => cases p <;> cases v <;> decide +kernel
  | g p v => cases p <;> cases v <;> decide +kernel
theorem idx_inj (p q : VSt St Sy) (h : idx p = idx q) : p = q := by
  rw [← dec_idx p (allVSt_all p), ← dec_idx q (allVSt_all q), h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem need_c' : ∀ s ∈ ss, ∀ x ∈ Conv3S.wsyms ss qmR GlR, idx (.c s) ≤ need x := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem need_r' : ∀ pv ∈ RlR, ∀ x ∈ ss, idx (.r pv.1 pv.2) ≤ need (.pl x) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem need_g' : ∀ pv ∈ GlR, ∀ u ∈ ss, idx (.g pv.1 pv.2) ≤ need (.pl u) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hyp : Conv3S.Hyp TR Sy.s0 ss qmR RlR GlR idx need where
  hS := hS
  hG := hG'
  hD := hDR
  hR := hRR
  hqm := hqm
  hqm' := hqm'
  hRl := by
    intro r hr q hq hd
    have := hRl' r hr
    simp only [rlOK, hq, hd, bne_self_eq_false, Bool.false_or] at this
    exact List.mem_of_elem_eq_true this
  hRG := hRG
  hGl := hGl
  hidx := by
    intro r hr q hq hqL
    have := hidx' r hr
    unfold idxOK at this
    rw [hq] at this; dsimp only at this
    have hb : (q == VSt.L) = false := by simp [hqL]
    simp only [hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  hinj := fun p q _ _ h => idx_inj p q h
  need_c := fun s => need_c' s (hS s)
  need_r := fun pv hpv x => need_r' pv hpv x (hS x)
  need_g := fun pv hpv u => need_g' pv hpv u (hS u)
  need_e1 := by decide +kernel
  need_e2 := by decide +kernel

theorem hsrc : ∀ r ∈ Conv1W.conv TR Sy.s0 ss qmR RlR GlR, r.p ≠ .L → 1 ≤ idx r.p ∧ idx r.p ≤ need r.s := by
  intro r hr hp
  have := hsrc' r hr
  unfold srcOK at this
  have hb : (r.p == VSt.L) = false := by simp [hp]
  simp only [hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

end URTM.Gen.T3_600

namespace URTM.CTSH.U3_600

open URTM URTM.KState URTM.CTSH URTM.SimLemmas URTM.Conv3Base URTM.Gen.K32_3 URTM.Gen.T3_600
open URTM.Conv1W (VSt VSym isPlus)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt)
open URTM.CTSH.U32_3 (encC32 finCfg32 urtm32_3_simulates_ctsh nm32)

def f32 : Ps → St
  | .h0 => .q0
  | .h1 => .q2

theorem hH32 : HaltRulesId T f32 := by decide

def len32 (C : CTSH) (w : List Ch) : Nat := (URTM.CTSH.U32_3.tapeList nm32 C 0 [] w).length
def a0 (C : CTSH) (w : List Ch) : Int := -((len32 C w : Nat) : Int) - 1
def n0 (C : CTSH) (w : List Ch) : Nat := len32 C w + 3

def E600 (C : CTSH) (w : List Ch) : Cfg TSt Ps (CSym (VSym St Sy)) :=
  Conv3S.encM T' idx (a0 C w) (n0 C w) (encC32 C w)

def fin600 (C : CTSH) (w : List Ch) (vf : List Ch) (mf : Nat) (rm : List Ch) (N : Nat) :
    Cfg TSt Ps (CSym (VSym St Sy)) :=
  Conv3S.finM T' idx (a0 C w) (n0 C w) N (unhalt f32 (finCfg32 C vf mf rm))

theorem q0_minus : isPlus TR St.q0 = false := by decide

theorem len32_eq (C : CTSH) (w : List Ch) :
    len32 C w = (URTM.CTSH.U32_3.RA nm32 C 0).length + 2 + w.length := by
  simp [len32, URTM.CTSH.U32_3.tapeList]; omega

theorem inv0 (C : CTSH) (w : List Ch) :
    Conv1W.Inv TR Sy.s0 GlR (a0 C w) (n0 C w) St.q0 (-(encC32 C w).pos) (fun i => (encC32 C w).tape (-i)) := by
  have hl := len32_eq C w
  have hl_tape : (URTM.CTSH.U32_3.tapeList nm32 C 0 [] w).length =
      (URTM.CTSH.U32_3.RA nm32 C 0).length + 2 + w.length := hl
  simp only [encC32, URTM.CTSH.U32_3.encC, URTM.CTSH.U32_3.rep, List.length_nil, a0, n0]
  refine ⟨by omega, by omega, fun j hj => ?_, fun h => by rw [q0_minus] at h; cases h⟩
  rcases hj with hj | hj
  · obtain ⟨k, hk⟩ : ∃ k : Nat, -j = (k : Int) := ⟨(-j).toNat, by omega⟩
    rw [hk, URTM.CTSH.Sim.tp_ofNat, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k : Nat, -j = Int.negSucc k := ⟨(j - 1).toNat, by omega⟩
    rw [hk]; rfl

abbrev T3 : Machine TSt Ps (CSym (VSym St Sy)) :=
  Conv3S.convM T' Sy.s0 ss qmR RlR GlR idx need

abbrev U600 : List (CSym (VSym St Sy)) :=
  Conv3P.univ need (Conv3S.wsyms ss qmR GlR)

theorem T3_det_rev : Deterministic T3 ∧ Reversible T3 := by
  have hm := Conv3S.convM_main hyp (c0 := encC32 [] []) rfl (inv0 [] [])
  exact ⟨hm.1, hm.2.1⟩

theorem T3_syms : ∀ ρ ∈ T3, ρ.s ∈ U600 ∧ ρ.t ∈ U600 :=
  Conv3S.convM_syms hyp hsrc

theorem urtm3_600_halts_iff (C : CTSH) (w : List Ch) :
    (∃ n f, CHaltsIn C n (w, 0) f) ↔ (∃ M e, HaltsIn T3 M (E600 C w) e) := by
  have h32 := urtm32_3_simulates_ctsh C w
  have hfin : ∀ vf mf rm, ∃ h, (finCfg32 C vf mf rm).st = .halt h := by
    intro vf mf rm; cases vf <;> exact ⟨_, rfl⟩
  have hd := drop_simulates hD hH32 C w (encC32 C w) ⟨.q0, rfl⟩ (finCfg32 C) hfin ⟨h32.1, h32.2.1⟩
  obtain ⟨_, _, hf, hb⟩ := Conv3S.convM_main hyp (c0 := encC32 C w) rfl (inv0 C w)
  constructor
  · rintro ⟨n, ⟨vf, mf⟩, hc⟩
    obtain ⟨N, rm, _, hh⟩ := hd.1 n vf mf hc
    obtain ⟨M, _, hM⟩ := hf N _ hh
    exact ⟨M, _, hM⟩
  · rintro ⟨M, e, he⟩
    obtain ⟨N, e₀, h₀, rfl⟩ := hb M e he
    obtain ⟨n, vf, mf, rm, hc, _⟩ := hd.2.1 N e₀ h₀
    exact ⟨n, (vf, mf), hc⟩

end URTM.CTSH.U3_600

namespace URTM.Spec
open URTM

structure ID where
  st : ℕ
  pos : ℤ
  tape : ℤ → ℕ

def ID.Finite (c : ID) : Prop := {x : ℤ | c.tape x ≠ 0}.Finite

def shift : Dir → ℤ
  | .L => -1
  | .Z => 0
  | .R => 1

def Applicable (r : Quint) (c : ID) : Prop := r.p = c.st ∧ r.s = c.tape c.pos

def apply (r : Quint) (c : ID) : ID :=
  ⟨r.q, c.pos + shift r.d, Function.update c.tape c.pos r.t⟩

def Step (T : List Quint) (c c' : ID) : Prop := ∃ r ∈ T, Applicable r c ∧ c' = apply r c

def Halted (T : List Quint) (c : ID) : Prop := ∀ r ∈ T, ¬ Applicable r c

def HaltsAt (T : List Quint) (c c' : ID) : Prop := Relation.ReflTransGen (Step T) c c' ∧ Halted T c'

def Halts (T : List Quint) (c : ID) : Prop := ∃ c', HaltsAt T c c'

def Deterministic (T : List Quint) : Prop :=
  ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁.p = r₂.p → r₁.s = r₂.s → r₁ = r₂

def Reversible (T : List Quint) : Prop :=
  ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → r₁.q = r₂.q → r₁.d = r₂.d ∧ r₁.t ≠ r₂.t

structure TwoStateRTM (T : List Quint) (q₀ q₁ qf : ℕ) : Prop where
  det : Deterministic T
  rev : Reversible T
  ne : q₀ ≠ q₁
  f0 : qf ≠ q₀
  f1 : qf ≠ q₁
  src : ∀ r ∈ T, r.p = q₀ ∨ r.p = q₁
  dst : ∀ r ∈ T, r.q = q₀ ∨ r.q = q₁ ∨ r.q = qf

abbrev Code := ℕ × List ℕ × List ℕ

def toID (p : ℤ) (z : Code) : ID :=
  ⟨z.1, p, fun x => if p ≤ x then z.2.2.getD (x - p).toNat 0 else z.2.1.getD (p - 1 - x).toNat 0⟩

def states (T : List Quint) : List ℕ := T.flatMap fun r => [r.p, r.q]
def symbols (T : List Quint) : List ℕ := T.flatMap fun r => [r.s, r.t]

def IsIDOf (T : List Quint) (c : ID) : Prop :=
  c.Finite ∧ c.st ∈ states T ∧ ∀ x, c.tape x = 0 ∨ c.tape x ∈ symbols T

def quintOfNat (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Quint :=
  ⟨x.1, x.2.1, x.2.2.1, match x.2.2.2.1 with | 0 => .L | 1 => .Z | _ => .R, x.2.2.2.2⟩

open Classical in

noncomputable def tm (n : ℕ) : List Quint :=
  let T := (Denumerable.ofNat (List (ℕ × ℕ × ℕ × ℕ × ℕ)) n).map quintOfNat
  if Deterministic T then T else []

def Simulates (U T : List Quint) : Prop :=
  ∃ (c : Code → Code) (d : Code → Option Code), Computable c ∧ Computable d ∧
    ∀ a, IsIDOf T (toID 0 a) →
      (∀ β, HaltsAt T (toID 0 a) β →
        ∃ γ, HaltsAt U (toID 0 (c a)) γ ∧
          ∃ g b, toID γ.pos g = γ ∧ d g = some b ∧ toID β.pos b = β) ∧
      (¬ Halts T (toID 0 a) → ¬ Halts U (toID 0 (c a)))

def IsUTM (U : List Quint) : Prop :=
  ∃ (c : ℕ × Code → Code) (d : Code → Option Code), Computable c ∧ Computable d ∧
    ∀ n a, IsIDOf (tm n) (toID 0 a) →
      (∀ β, HaltsAt (tm n) (toID 0 a) β →
        ∃ γ, HaltsAt U (toID 0 (c (n, a))) γ ∧
          ∃ g b, toID γ.pos g = γ ∧ d g = some b ∧ toID β.pos b = β) ∧
      (¬ Halts (tm n) (toID 0 a) → ¬ Halts U (toID 0 (c (n, a))))

end URTM.Spec

namespace URTM.Univ
open Relation

variable {X Y Z : Type*}

def RHaltsAt (step : X → X → Prop) (halt : X → Prop) (a b : X) : Prop :=
  ReflTransGen step a b ∧ halt b

def RHalts (step : X → X → Prop) (halt : X → Prop) (a : X) : Prop :=
  ∃ b, RHaltsAt step halt a b

theorem haltsAt_eq (T : List URTM.Quint) :
    Spec.HaltsAt T = RHaltsAt (Spec.Step T) (Spec.Halted T) := rfl

theorem halts_eq (T : List URTM.Quint) :
    Spec.Halts T = RHalts (Spec.Step T) (Spec.Halted T) := rfl

def NRel (r : X → X → Prop) : ℕ → X → X → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, r a c ∧ NRel r n c b

theorem NRel.of_reflTransGen {r : X → X → Prop} {a b : X} (h : ReflTransGen r a b) :
    ∃ n, NRel r n a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hac _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hac, hn⟩

def Det (r : X → X → Prop) : Prop := ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂

theorem NRel.step_toward {r : X → X → Prop} (hdet : Det r) {z : X} (hz : ∀ z', ¬ r z z')
    {n : ℕ} {a a' : X} (hn : NRel r n a z) (ha : r a a') : ∃ m, n = m + 1 ∧ NRel r m a' z := by
  cases n with
  | zero =>
    simp only [NRel] at hn
    subst hn
    exact absurd ha (hz _)
  | succ m =>
    obtain ⟨c, hc, hm⟩ := hn
    exact ⟨m, rfl, hdet _ _ _ ha hc ▸ hm⟩

theorem NRel.transGen_toward {r : X → X → Prop} (hdet : Det r) {z : X} (hz : ∀ z', ¬ r z z')
    {a a' : X} (h : TransGen r a a') : ∀ {n}, NRel r n a z → ∃ m < n, NRel r m a' z := by
  induction h with
  | single hab =>
    intro n hn
    obtain ⟨m, rfl, hm⟩ := NRel.step_toward hdet hz hn hab
    exact ⟨m, Nat.lt_succ_self m, hm⟩
  | tail _ hbc ih =>
    intro n hn
    obtain ⟨m, hmn, hm⟩ := ih hn
    obtain ⟨k, rfl, hk⟩ := NRel.step_toward hdet hz hm hbc
    exact ⟨k, by omega, hk⟩

theorem reflTransGen_to_stuck {r : X → X → Prop} (hdet : Det r) {z : X}
    (hz : ∀ z', ¬ r z z') {a b : X} (haz : ReflTransGen r a z) (hab : ReflTransGen r a b) :
    ReflTransGen r b z := by
  induction hab with
  | refl => exact haz
  | tail _ hcd ih =>
    rcases ReflTransGen.cases_head ih with rfl | ⟨e, hce, hez⟩
    · exact absurd hcd (hz _)
    · exact hdet _ _ _ hcd hce ▸ hez

theorem haltsAt_unique {r : X → X → Prop} {halt : X → Prop} (hdet : Det r)
    (hstuck : ∀ y y', halt y → ¬ r y y') {a b₁ b₂ : X}
    (h₁ : RHaltsAt r halt a b₁) (h₂ : RHaltsAt r halt a b₂) : b₁ = b₂ := by
  have h := reflTransGen_to_stuck hdet (fun z' => hstuck _ z' h₂.2) h₂.1 h₁.1
  rcases ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h
  · exact absurd hc (hstuck _ _ h₁.2)

def RunSim (stepX : X → X → Prop) (haltX : X → Prop) (stepY : Y → Y → Prop)
    (haltY : Y → Prop) (R : X → Y → Prop) (x₀ : X) (y₀ : Y) : Prop :=
  (∀ x, RHaltsAt stepX haltX x₀ x → ∃ y, RHaltsAt stepY haltY y₀ y ∧ R x y) ∧
  (¬ RHalts stepX haltX x₀ → ¬ RHalts stepY haltY y₀)

theorem RunSim.mono {stepX : X → X → Prop} {haltX : X → Prop} {stepY : Y → Y → Prop}
    {haltY : Y → Prop} {R R' : X → Y → Prop} {x₀ : X} {y₀ : Y}
    (h : RunSim stepX haltX stepY haltY R x₀ y₀) (hR : ∀ x y, R x y → R' x y) :
    RunSim stepX haltX stepY haltY R' x₀ y₀ :=
  ⟨fun x hx => (h.1 x hx).imp fun _ hy => ⟨hy.1, hR _ _ hy.2⟩, h.2⟩

theorem RunSim.trans {stepX : X → X → Prop} {haltX : X → Prop} {stepY : Y → Y → Prop}
    {haltY : Y → Prop} {stepZ : Z → Z → Prop} {haltZ : Z → Prop}
    {R₁ : X → Y → Prop} {R₂ : Y → Z → Prop} {x₀ : X} {y₀ : Y} {z₀ : Z}
    (h₁ : RunSim stepX haltX stepY haltY R₁ x₀ y₀)
    (h₂ : RunSim stepY haltY stepZ haltZ R₂ y₀ z₀) :
    RunSim stepX haltX stepZ haltZ (fun x z => ∃ y, R₁ x y ∧ R₂ y z) x₀ z₀ := by
  refine ⟨fun x hx => ?_, fun hx => h₂.2 (h₁.2 hx)⟩
  obtain ⟨y, hy, hxy⟩ := h₁.1 x hx
  obtain ⟨z, hz, hyz⟩ := h₂.1 y hy
  exact ⟨z, hz, y, hxy, hyz⟩

structure ExactSim (Inv : X → Prop) (stepX : X → X → Prop) (haltX : X → Prop)
    (stepY : Y → Y → Prop) (haltY : Y → Prop) (enc : X → Y) (dec : Y → Option X) : Prop where
  inv_step : ∀ x x', Inv x → stepX x x' → Inv x'
  prog : ∀ x, Inv x → haltX x ∨ ∃ x', stepX x x'
  fwd : ∀ x x', Inv x → stepX x x' → TransGen stepY (enc x) (enc x')
  halt : ∀ x, Inv x → haltX x → ∃ y, ReflTransGen stepY (enc x) y ∧ haltY y ∧ dec y = some x
  detY : Det stepY
  stuckY : ∀ y y', haltY y → ¬ stepY y y'

namespace ExactSim

variable {Inv : X → Prop} {stepX : X → X → Prop} {haltX : X → Prop}
  {stepY : Y → Y → Prop} {haltY : Y → Prop} {enc : X → Y} {dec : Y → Option X}

theorem inv_reach (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x x' : X}
    (hx : Inv x) (h : ReflTransGen stepX x x') : Inv x' := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact S.inv_step _ _ ih h

theorem lift (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x x' : X}
    (hx : Inv x) (h : ReflTransGen stepX x x') : ReflTransGen stepY (enc x) (enc x') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hxb hbc ih => exact ih.trans (S.fwd _ _ (S.inv_reach hx hxb) hbc).to_reflTransGen

theorem not_halts (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x₀ : X}
    (hx₀ : Inv x₀) (hn : ¬ RHalts stepX haltX x₀) : ¬ RHalts stepY haltY (enc x₀) := by
  rintro ⟨y, hy, hhy⟩
  obtain ⟨n, hn'⟩ := NRel.of_reflTransGen hy
  have hz : ∀ z', ¬ stepY y z' := fun z' => S.stuckY _ z' hhy

  suffices ∀ n x, Inv x → ¬ RHalts stepX haltX x → NRel stepY n (enc x) y → False from
    this n x₀ hx₀ hn hn'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hnx hxn
    rcases S.prog x hx with hh | ⟨x', hxx'⟩
    · exact hnx ⟨x, ReflTransGen.refl, hh⟩
    · obtain ⟨m, hmn, hm⟩ := NRel.transGen_toward S.detY hz (S.fwd _ _ hx hxx') hxn
      refine ih m hmn x' (S.inv_step _ _ hx hxx') ?_ hm
      rintro ⟨b, hb, hhb⟩
      exact hnx ⟨b, ReflTransGen.head hxx' hb, hhb⟩

theorem haltsAt (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x₀ x : X}
    (hx₀ : Inv x₀) (h : RHaltsAt stepX haltX x₀ x) :
    ∃ y, RHaltsAt stepY haltY (enc x₀) y ∧ dec y = some x := by
  obtain ⟨y, hy, hhy, hd⟩ := S.halt x (S.inv_reach hx₀ h.1) h.2
  exact ⟨y, ⟨(S.lift hx₀ h.1).trans hy, hhy⟩, hd⟩

theorem haltsAt_of_target (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x₀ : X}
    {y : Y} (hx₀ : Inv x₀) (h : RHaltsAt stepY haltY (enc x₀) y) :
    ∃ x, RHaltsAt stepX haltX x₀ x ∧ dec y = some x := by
  by_contra hne
  by_cases hs : RHalts stepX haltX x₀
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨y', hy', hd⟩ := S.haltsAt hx₀ hx
    exact hne ⟨x, hx, haltsAt_unique S.detY S.stuckY h hy' ▸ hd⟩
  · exact S.not_halts hx₀ hs ⟨y, h⟩

theorem runSim (S : ExactSim Inv stepX haltX stepY haltY enc dec) {x₀ : X} (hx₀ : Inv x₀) :
    RunSim stepX haltX stepY haltY (fun x y => dec y = some x) x₀ (enc x₀) :=
  ⟨fun _ h => S.haltsAt hx₀ h, S.not_halts hx₀⟩

theorem trans {InvY : Y → Prop} {stepZ : Z → Z → Prop} {haltZ : Z → Prop}
    {enc₂ : Y → Z} {dec₂ : Z → Option Y}
    (S₁ : ExactSim Inv stepX haltX stepY haltY enc dec)
    (S₂ : ExactSim InvY stepY haltY stepZ haltZ enc₂ dec₂)
    (hinv : ∀ x, Inv x → InvY (enc x)) :
    ExactSim Inv stepX haltX stepZ haltZ (enc₂ ∘ enc) (fun z => (dec₂ z).bind dec) where
  inv_step := S₁.inv_step
  prog := S₁.prog
  fwd x x' hx h := by
    have hY := S₁.fwd x x' hx h
    have key : ∀ {b}, TransGen stepY (enc x) b → TransGen stepZ (enc₂ (enc x)) (enc₂ b) := by
      intro b hb
      induction hb with
      | single h => exact S₂.fwd _ _ (hinv x hx) h
      | tail hab hbc ih =>
        exact ih.trans (S₂.fwd _ _ (S₂.inv_reach (hinv x hx) hab.to_reflTransGen) hbc)
    exact key hY
  halt x hx hh := by
    obtain ⟨y, hy, hhy, hd⟩ := S₁.halt x hx hh
    obtain ⟨z, hz, hhz, hd₂⟩ := S₂.halt y (S₂.inv_reach (hinv x hx) hy) hhy
    exact ⟨z, (S₂.lift (hinv x hx) hy).trans hz, hhz, by simp [hd₂, hd]⟩
  detY := S₂.detY
  stuckY := S₂.stuckY

theorem restrict (S : ExactSim Inv stepX haltX stepY haltY enc dec) (Inv' : X → Prop)
    (hsub : ∀ x, Inv' x → Inv x) (hstep : ∀ x x', Inv' x → stepX x x' → Inv' x') :
    ExactSim Inv' stepX haltX stepY haltY enc dec where
  inv_step := hstep
  prog x hx := S.prog x (hsub x hx)
  fwd x x' hx h := S.fwd x x' (hsub x hx) h
  halt x hx hh := S.halt x (hsub x hx) hh
  detY := S.detY
  stuckY := S.stuckY

theorem trans_dec_computable {X Y Z : Type*} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {dec : Y → Option X} {dec₂ : Z → Option Y} (h : Computable dec) (h₂ : Computable dec₂) :
    Computable fun z => (dec₂ z).bind dec :=
  Computable.option_bind h₂ (h.comp Computable.snd).to₂

end ExactSim
end URTM.Univ

namespace URTM.Univ.L0
open URTM URTM.Spec Relation

def dnum : Dir → ℕ
  | .L => 0
  | .Z => 1
  | .R => 2

def rhs (r : Quint) : ℕ × ℕ × ℕ := (r.t, dnum r.d, r.q)

def look : List Quint → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | [], _, _ => none
  | r :: T, q, s => if r.p = q ∧ r.s = s then some (rhs r) else look T q s

theorem look_some {T : List Quint} {q s : ℕ} {o : ℕ × ℕ × ℕ} (h : look T q s = some o) :
    ∃ r ∈ T, r.p = q ∧ r.s = s ∧ rhs r = o := by
  induction T with
  | nil => simp [look] at h
  | cons r T ih =>
    unfold look at h
    split_ifs at h with hr
    · exact ⟨r, List.mem_cons_self .., hr.1, hr.2, Option.some.inj h⟩
    · obtain ⟨r', hr', h1, h2, h3⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2, h3⟩

theorem look_none {T : List Quint} {q s : ℕ} (h : look T q s = none) :
    ∀ r ∈ T, ¬ (r.p = q ∧ r.s = s) := by
  induction T with
  | nil => simp
  | cons r T ih =>
    unfold look at h
    split_ifs at h with hr
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hr
    · exact ih h r' hr'

def mv (o : ℕ × ℕ × ℕ) (z : Code) : Code :=
  if o.2.1 = 0 then (o.2.2, z.2.1.tail, z.2.1.headD 0 :: o.1 :: z.2.2.tail)
  else if o.2.1 = 1 then (o.2.2, z.2.1, o.1 :: z.2.2.tail)
  else (o.2.2, o.1 :: z.2.1, z.2.2.tail)

def zstep (T : List Quint) (z : Code) : Option Code :=
  (look T z.1 (z.2.2.headD 0)).map fun o => mv o z

def consT (s : ℕ) (l : List ℕ) : List ℕ := if s = 0 ∧ l = [] then [] else s :: l

def trim : List ℕ → List ℕ
  | [] => []
  | a :: l => consT a (trim l)

def norm (z : Code) : Code := (z.1, trim z.2.1, trim z.2.2)

def cstep (T : List Quint) (z : Code) : Option Code :=
  if norm z = z then (zstep T z).map norm else some (norm z)

def CStep (T : List Quint) (z z' : Code) : Prop := cstep T z = some z'

def CHalt (T : List Quint) (z : Code) : Prop := cstep T z = none

theorem getD_consT (s : ℕ) (l : List ℕ) (k : ℕ) : (consT s l).getD k 0 = (s :: l).getD k 0 := by
  unfold consT
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; cases k <;> simp
  · rfl

theorem getD_trim (l : List ℕ) (k : ℕ) : (trim l).getD k 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [trim, getD_consT]
    cases k with
    | zero => rfl
    | succ k => simp only [List.getD_cons_succ, ih]

theorem mem_consT {s x : ℕ} {l : List ℕ} (h : x ∈ consT s l) : x ∈ s :: l := by
  unfold consT at h; split_ifs at h
  · simp at h
  · exact h

theorem mem_trim {x : ℕ} {l : List ℕ} (h : x ∈ trim l) : x ∈ l := by
  induction l with
  | nil => simp [trim] at h
  | cons a l ih =>
    rcases List.mem_cons.mp (mem_consT h) with rfl | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h')

theorem trim_consT (s : ℕ) (l : List ℕ) (hl : trim l = l) : trim (consT s l) = consT s l := by
  unfold consT; split_ifs <;> simp [trim, consT, *]

theorem trim_trim (l : List ℕ) : trim (trim l) = trim l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact trim_consT a _ ih

theorem norm_norm (z : Code) : norm (norm z) = norm z := by
  simp [norm, trim_trim]

theorem trim_eq_consT (R : List ℕ) : trim R = consT (R.headD 0) (trim R.tail) := by
  cases R with
  | nil => simp [trim, consT]
  | cons a l => rfl

theorem headD_eq_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

theorem headD_trim (l : List ℕ) : (trim l).headD 0 = l.headD 0 := by
  rw [headD_eq_getD, headD_eq_getD, getD_trim]

theorem toID_norm (p : ℤ) (z : Code) : toID p (norm z) = toID p z := by
  simp only [toID, norm, getD_trim]

theorem getD_tail (l : List ℕ) (n : ℕ) : l.tail.getD n 0 = l.getD (n + 1) 0 := by
  cases l <;> simp

def tapeOf (p : ℤ) (L R : List ℕ) : ℤ → ℕ := fun x =>
  if p ≤ x then R.getD (x - p).toNat 0 else L.getD (p - 1 - x).toNat 0

theorem toID_tape (p : ℤ) (z : Code) : (toID p z).tape = tapeOf p z.2.1 z.2.2 := rfl

theorem tape_Z (p : ℤ) (L R : List ℕ) (t : ℕ) :
    Function.update (tapeOf p L R) p t = tapeOf p L (t :: R.tail) := by
  funext x
  rw [Function.update_apply]
  unfold tapeOf
  by_cases hx : x = p
  · subst hx; simp
  · rw [if_neg hx]
    by_cases hpx : p ≤ x
    · have hk : (x - p).toNat = (x - p - 1).toNat + 1 := by omega
      rw [if_pos hpx, if_pos hpx, hk, List.getD_cons_succ, getD_tail]
    · rw [if_neg hpx, if_neg hpx]

theorem tape_R (p : ℤ) (L R : List ℕ) (t : ℕ) :
    Function.update (tapeOf p L R) p t = tapeOf (p + 1) (t :: L) R.tail := by
  funext x
  rw [Function.update_apply]
  unfold tapeOf
  by_cases hx : x = p
  · subst hx
    rw [if_pos rfl, if_neg (by omega)]
    have : (x + 1 - 1 - x).toNat = 0 := by omega
    rw [this]; rfl
  · rw [if_neg hx]
    by_cases hpx : p ≤ x
    · have hpx' : p + 1 ≤ x := by omega
      have hk : (x - p).toNat = (x - (p + 1)).toNat + 1 := by omega
      rw [if_pos hpx, if_pos hpx', hk, getD_tail]
    · have hpx' : ¬ p + 1 ≤ x := by omega
      have hk : (p + 1 - 1 - x).toNat = (p - 1 - x).toNat + 1 := by omega
      rw [if_neg hpx, if_neg hpx', hk, List.getD_cons_succ]

theorem tape_L (p : ℤ) (L R : List ℕ) (t : ℕ) :
    Function.update (tapeOf p L R) p t = tapeOf (p - 1) L.tail (L.headD 0 :: t :: R.tail) := by
  funext x
  rw [Function.update_apply]
  unfold tapeOf
  by_cases hx : x = p
  · subst hx
    rw [if_pos rfl, if_pos (by omega)]
    have : (x - (x - 1)).toNat = 0 + 1 := by omega
    rw [this, List.getD_cons_succ]; rfl
  · rw [if_neg hx]
    by_cases hpx : p ≤ x
    · have hpx' : p - 1 ≤ x := by omega
      have hk : (x - (p - 1)).toNat = (x - p - 1).toNat + 1 + 1 := by omega
      have hk' : (x - p).toNat = (x - p - 1).toNat + 1 := by omega
      rw [if_pos hpx, if_pos hpx', hk, hk', List.getD_cons_succ, List.getD_cons_succ, getD_tail]
    · by_cases hx1 : x = p - 1
      · subst hx1
        rw [if_neg hpx, if_pos (by omega)]
        have h0 : (p - 1 - (p - 1)).toNat = 0 := by omega
        rw [h0, List.getD_cons_zero, headD_eq_getD]
      · have hpx' : ¬ p - 1 ≤ x := by omega
        have hk : (p - 1 - x).toNat = (p - 1 - 1 - x).toNat + 1 := by omega
        rw [if_neg hpx, if_neg hpx', hk, getD_tail]

theorem apply_toID (r : Quint) (p : ℤ) (z : Code) :
    apply r (toID p z) = toID (p + shift r.d) (mv (rhs r) z) := by
  obtain ⟨st, L, R⟩ := z
  have e : apply r (toID p (st, L, R)) =
      ⟨r.q, p + shift r.d, Function.update (tapeOf p L R) p r.t⟩ := rfl
  rw [e]
  cases hd : r.d with
  | L =>
    simp only [tape_L, shift, mv, rhs, dnum, hd, if_true]
    rw [show p + -1 = p - 1 by omega]; rfl
  | Z =>
    simp only [tape_Z, shift, mv, rhs, dnum, hd, add_zero]
    rfl
  | R =>
    simp only [tape_R, shift, mv, rhs, dnum, hd]
    rfl

theorem read_toID (p : ℤ) (z : Code) : (toID p z).tape (toID p z).pos = z.2.2.headD 0 := by
  simp only [toID, le_refl, if_true, sub_self, Int.toNat_zero]
  exact (headD_eq_getD _).symm

def dshift (k : ℕ) : ℤ := if k = 0 then -1 else if k = 1 then 0 else 1

theorem shift_eq (d : Dir) : shift d = dshift (dnum d) := by cases d <;> rfl

theorem step_of_look {T : List Quint} {z : Code} {o : ℕ × ℕ × ℕ}
    (h : look T z.1 (z.2.2.headD 0) = some o) (p : ℤ) :
    Step T (toID p z) (toID (p + dshift o.2.1) (mv o z)) := by
  obtain ⟨r, hr, hp, hs, rfl⟩ := look_some h
  refine ⟨r, hr, ⟨hp, by rw [read_toID]; exact hs⟩, ?_⟩
  rw [apply_toID, shift_eq]; rfl

theorem step_of_zstep {T : List Quint} {z z' : Code} (h : zstep T z = some z') (p : ℤ) :
    ∃ p', Step T (toID p z) (toID p' z') := by
  unfold zstep at h
  cases hl : look T z.1 (z.2.2.headD 0) with
  | none => rw [hl] at h; cases h
  | some o =>
    rw [hl] at h; cases h
    exact ⟨_, step_of_look hl p⟩

theorem halted_of_zstep {T : List Quint} {z : Code} (h : zstep T z = none) (p : ℤ) :
    Halted T (toID p z) := by
  unfold zstep at h
  cases hl : look T z.1 (z.2.2.headD 0) with
  | some o => rw [hl] at h; cases h
  | none =>
    intro r hr ⟨hp, hs⟩
    exact look_none hl r hr ⟨hp, by rw [hs, read_toID]⟩

theorem look_of_step {T : List Quint} (hdet : Deterministic T) {z : Code} {p : ℤ} {c : ID}
    (h : Step T (toID p z) c) :
    ∃ o, look T z.1 (z.2.2.headD 0) = some o ∧ c = toID (p + dshift o.2.1) (mv o z) := by
  obtain ⟨r, hr, ⟨hp, hs⟩, rfl⟩ := h
  rw [read_toID] at hs
  cases hl : look T z.1 (z.2.2.headD 0) with
  | none => exact absurd ⟨hp, hs⟩ (look_none hl r hr)
  | some o =>
    obtain ⟨r', hr', hp', hs', rfl⟩ := look_some hl
    obtain rfl : r' = r := hdet r' hr' r hr (hp'.trans hp.symm) (hs'.trans hs.symm)
    refine ⟨_, rfl, ?_⟩
    rw [apply_toID, shift_eq]; rfl

theorem zstep_of_step {T : List Quint} (hdet : Deterministic T) {z : Code} {p : ℤ} {c : ID}
    (h : Step T (toID p z) c) : ∃ z' p', zstep T z = some z' ∧ c = toID p' z' := by
  obtain ⟨o, hl, rfl⟩ := look_of_step hdet h
  exact ⟨_, _, by simp only [zstep, hl, Option.map_some], rfl⟩

theorem zstep_none_of_halted {T : List Quint} {z : Code} {p : ℤ} (h : Halted T (toID p z)) :
    zstep T z = none := by
  cases hz : zstep T z with
  | none => rfl
  | some z' =>
    obtain ⟨p', r, hr, ha, -⟩ := step_of_zstep hz p
    exact absurd ha (h r hr)

theorem cstep_normal {T : List Quint} {z : Code} (hz : norm z = z) :
    cstep T z = (zstep T z).map norm := by simp [cstep, hz]

theorem cstep_not_normal {T : List Quint} {z : Code} (hz : norm z ≠ z) :
    cstep T z = some (norm z) := by simp [cstep, hz]

theorem chalt_iff {T : List Quint} {z : Code} : CHalt T z ↔ norm z = z ∧ zstep T z = none := by
  unfold CHalt cstep
  split_ifs with h <;> simp [h]

def At (c : ID) (z : Code) : Prop := ∃ p, c = toID p z

theorem spec_of_cstep {T : List Quint} {z z' : Code} (h : CStep T z z') {c : ID} (hc : At c z) :
    ∃ c', ReflTransGen (Step T) c c' ∧ At c' z' := by
  obtain ⟨p, rfl⟩ := hc
  unfold CStep cstep at h
  split_ifs at h with hn
  · cases hz : zstep T z with
    | none => rw [hz] at h; cases h
    | some z'' =>
      rw [hz] at h; cases h
      obtain ⟨p', hs⟩ := step_of_zstep hz p
      exact ⟨_, ReflTransGen.single hs, p', (toID_norm p' z'').symm⟩
  · cases h
    exact ⟨_, ReflTransGen.refl, p, (toID_norm p z).symm⟩

theorem cstep_of_spec {T : List Quint} (hdet : Deterministic T) {c c' : ID} (h : Step T c c')
    {z : Code} (hc : At c z) : ∃ z', TransGen (CStep T) z z' ∧ At c' z' := by
  obtain ⟨p, rfl⟩ := hc
  have main : ∀ z, norm z = z → Step T (toID p z) c' → ∃ z', CStep T z z' ∧ At c' z' := by
    intro z hn hs
    obtain ⟨z'', p', hz, rfl⟩ := zstep_of_step hdet hs
    exact ⟨norm z'', by simp [CStep, cstep_normal hn, hz], p', (toID_norm p' z'').symm⟩
  by_cases hn : norm z = z
  · obtain ⟨z', h1, h2⟩ := main z hn h
    exact ⟨z', TransGen.single h1, h2⟩
  · rw [← toID_norm] at h
    obtain ⟨z', h1, h2⟩ := main (norm z) (norm_norm z) h
    exact ⟨z', TransGen.head (cstep_not_normal hn) (TransGen.single h1), h2⟩

theorem chalt_of_halted {T : List Quint} {c : ID} {z : Code} (hc : At c z) (h : Halted T c) :
    ∃ z', ReflTransGen (CStep T) z z' ∧ CHalt T z' ∧ At c z' := by
  obtain ⟨p, rfl⟩ := hc
  by_cases hn : norm z = z
  · exact ⟨z, ReflTransGen.refl, chalt_iff.mpr ⟨hn, zstep_none_of_halted h⟩, p, rfl⟩
  · rw [← toID_norm] at h
    exact ⟨norm z, ReflTransGen.single (cstep_not_normal hn),
      chalt_iff.mpr ⟨norm_norm z, zstep_none_of_halted h⟩, p, (toID_norm p z).symm⟩

theorem halted_of_chalt {T : List Quint} {c : ID} {z : Code} (hc : At c z) (h : CHalt T z) :
    Halted T c := by
  obtain ⟨p, rfl⟩ := hc
  exact halted_of_zstep (chalt_iff.mp h).2 p

theorem entry {T : List Quint} (hdet : Deterministic T) (a : Code) :
    RunSim (Step T) (Halted T) (CStep T) (CHalt T) (fun β z => toID β.pos z = β) (toID 0 a) a := by
  have fwd : ∀ c, ReflTransGen (Step T) (toID 0 a) c → ∃ z, ReflTransGen (CStep T) a z ∧ At c z := by
    intro c h
    induction h with
    | refl => exact ⟨a, ReflTransGen.refl, 0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨z, hz, hcz⟩ := ih
      obtain ⟨z', hz', hc'⟩ := cstep_of_spec hdet hs hcz
      exact ⟨z', hz.trans hz'.to_reflTransGen, hc'⟩
  have bwd : ∀ z, ReflTransGen (CStep T) a z → ∃ c, ReflTransGen (Step T) (toID 0 a) c ∧ At c z := by
    intro z h
    induction h with
    | refl => exact ⟨_, ReflTransGen.refl, 0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨c, hc, hcz⟩ := ih
      obtain ⟨c', hc', hcz'⟩ := spec_of_cstep hs hcz
      exact ⟨c', hc.trans hc', hcz'⟩
  refine ⟨fun β ⟨hβ, hh⟩ => ?_, fun hn ⟨z, hz, hh⟩ => ?_⟩
  · obtain ⟨z, hz, hβz⟩ := fwd β hβ
    obtain ⟨z', hz', hh', p, hp⟩ := chalt_of_halted hβz hh
    exact ⟨z', ⟨hz.trans hz', hh'⟩, by subst hp; rfl⟩
  · obtain ⟨c, hc, hcz⟩ := bwd z hz
    exact hn ⟨c, hc, halted_of_chalt hcz hh⟩

def pstep (T : List Quint) (pz : ℤ × Code) : Option (ℤ × Code) :=
  (look T pz.2.1 (pz.2.2.2.headD 0)).map fun o => (pz.1 + dshift o.2.1, mv o pz.2)

def PStep (T : List Quint) (a b : ℤ × Code) : Prop := pstep T a = some b

theorem pstep_snd {T : List Quint} {p : ℤ} {z : Code} :
    (pstep T (p, z)).map Prod.snd = zstep T z := by
  simp [pstep, zstep, Option.map_map, Function.comp_def]

theorem haltsAt_toID_iff {T : List Quint} (hdet : Deterministic T) (p : ℤ) (z : Code) (β : ID) :
    HaltsAt T (toID p z) β ↔
      ∃ p' z', ReflTransGen (PStep T) (p, z) (p', z') ∧ zstep T z' = none ∧ β = toID p' z' := by
  constructor
  · rintro ⟨h, hh⟩
    suffices ∀ c, ReflTransGen (Step T) (toID p z) c →
        ∃ p' z', ReflTransGen (PStep T) (p, z) (p', z') ∧ c = toID p' z' by
      obtain ⟨p', z', hz, rfl⟩ := this β h
      exact ⟨p', z', hz, zstep_none_of_halted hh, rfl⟩
    intro c h
    induction h with
    | refl => exact ⟨p, z, ReflTransGen.refl, rfl⟩
    | tail _ hs ih =>
      obtain ⟨p', z', hz, rfl⟩ := ih
      obtain ⟨o, hl, rfl⟩ := look_of_step hdet hs
      exact ⟨_, _, hz.tail (by simp only [PStep, pstep, hl, Option.map_some]), rfl⟩
  · rintro ⟨p', z', hz, hn, rfl⟩
    refine ⟨?_, halted_of_zstep hn p'⟩
    suffices ∀ b, ReflTransGen (PStep T) (p, z) b → ReflTransGen (Step T) (toID p z) (toID b.1 b.2)
      from this _ hz
    intro b hb
    induction hb with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih =>
      rename_i b c _
      unfold PStep pstep at hs
      cases hl : look T b.2.1 (b.2.2.2.headD 0) with
      | none => rw [hl] at hs; cases hs
      | some o =>
        rw [hl] at hs; cases hs
        exact ih.tail (step_of_look hl b.1)

def tbl (n : ℕ) : List Quint := (Denumerable.ofNat (List (ℕ × ℕ × ℕ × ℕ × ℕ)) n).map quintOfNat

theorem tm_eq_tbl {n : ℕ} (h : tm n ≠ []) : tm n = tbl n ∧ Deterministic (tbl n) := by
  unfold tm at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hd
  · exact ⟨rfl, hd⟩
  · exact absurd rfl h

theorem tm_ne_nil_of_isIDOf {n : ℕ} {c : ID} (h : IsIDOf (tm n) c) : tm n ≠ [] := by
  intro h0
  have := h.2.1
  rw [h0] at this
  simp [states] at this

theorem syms_of_isIDOf {T : List Quint} {a : Code} (h : IsIDOf T (toID 0 a)) :
    ∀ x ∈ a.2.1 ++ a.2.2, x = 0 ∨ x ∈ symbols T := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := h.2.2 (-1 - (k : ℤ))
    have e : (toID 0 a).tape (-1 - (k : ℤ)) = a.2.1[k] := by
      simp only [toID]
      rw [if_neg (by omega)]
      have : (0 - 1 - (-1 - (k : ℤ))).toNat = k := by omega
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rwa [e] at this
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := h.2.2 (k : ℤ)
    have e : (toID 0 a).tape (k : ℤ) = a.2.2[k] := by
      simp only [toID]
      rw [if_pos (by omega)]
      have : ((k : ℤ) - 0).toNat = k := by omega
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rwa [e] at this

theorem entry_tm (n : ℕ) (a : Code) (h : IsIDOf (tm n) (toID 0 a)) :
    (∀ x ∈ a.2.1 ++ a.2.2, x = 0 ∨ x ∈ symbols (tbl n)) ∧
    RunSim (Step (tm n)) (Halted (tm n)) (CStep (tbl n)) (CHalt (tbl n))
      (fun β z => toID β.pos z = β) (toID 0 a) a := by
  obtain ⟨he, hdet⟩ := tm_eq_tbl (tm_ne_nil_of_isIDOf h)
  rw [he] at h ⊢
  exact ⟨syms_of_isIDOf h, entry hdet a⟩

end URTM.Univ.L0

namespace URTM.Univ.TRM

inductive Op
  | dbl1 (b : Bool) (j : ℕ)
  | dbl2 (b : Bool) (j : ℕ)
  | half1 (j₀ j₁ : ℕ)
  | half2 (j₀ j₁ : ℕ)
  deriving DecidableEq

abbrev Cfg := ℕ × ℕ × ℕ

def Op.exec : Op → ℕ → ℕ → Cfg
  | .dbl1 b j, X, Y => (j, 2 * X + b.toNat, Y)
  | .dbl2 b j, X, Y => (j, X, 2 * Y + b.toNat)
  | .half1 j₀ j₁, X, Y => (if X % 2 = 0 then j₀ else j₁, X / 2, Y)
  | .half2 j₀ j₁, X, Y => (if Y % 2 = 0 then j₀ else j₁, X, Y / 2)

def step (prog : ℕ → Option Op) (c : Cfg) : Option Cfg :=
  (prog c.1).map fun op => op.exec c.2.1 c.2.2

def Step (prog : ℕ → Option Op) (c c' : Cfg) : Prop := step prog c = some c'

def Halt (prog : ℕ → Option Op) (c : Cfg) : Prop := prog c.1 = none

theorem halt_or_step (prog : ℕ → Option Op) (c : Cfg) : Halt prog c ∨ ∃ c', Step prog c c' := by
  unfold Halt Step step
  cases prog c.1 with
  | none => exact .inl rfl
  | some op => exact .inr ⟨_, rfl⟩

theorem step_det {prog : ℕ → Option Op} {c c₁ c₂ : Cfg} (h₁ : Step prog c c₁)
    (h₂ : Step prog c c₂) : c₁ = c₂ := by
  unfold Step at h₁ h₂; rw [h₁] at h₂; exact Option.some.inj h₂

theorem step_iff {prog : ℕ → Option Op} {i X Y : ℕ} {c' : Cfg} :
    Step prog (i, X, Y) c' ↔ ∃ op, prog i = some op ∧ op.exec X Y = c' := by
  simp [Step, step]

theorem det (prog : ℕ → Option Op) : Det (Step prog) :=
  fun _ _ _ h₁ h₂ => step_det h₁ h₂

theorem stuck (prog : ℕ → Option Op) : ∀ y y', Halt prog y → ¬ Step prog y y' := by
  intro y y' hy hs
  unfold Step step at hs
  unfold Halt at hy
  rw [hy] at hs
  cases hs

theorem step_of_prog {prog : ℕ → Option Op} {i : ℕ} {o : Op} (h : prog i = some o) (X Y : ℕ) :
    Step prog (i, X, Y) (o.exec X Y) := by
  simp [Step, step, h]

def run (prog : ℕ → Option Op) : ℕ → Cfg → Cfg × Bool
  | 0, c => (c, false)
  | fuel + 1, c => match step prog c with
    | none => (c, true)
    | some c' => run prog fuel c'

end URTM.Univ.TRM

namespace URTM.Univ.L1
open URTM URTM.Spec URTM.Univ.L0 URTM.Univ.TRM Relation

def num (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * num B l

def digs (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, X => if X = 0 then [] else X % B :: digs B f (X / B)

theorem num_trim (B : ℕ) (l : List ℕ) : num B (trim l) = num B l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [trim, consT]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      simp [num, ← ih, h]
    · simp [num, ih]

theorem trim_eq_nil_of_num {B : ℕ} (hB : 0 < B) {l : List ℕ} (h : num B l = 0) : trim l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [num] at h
    have ha : a = 0 := by omega
    have hn : num B l = 0 := by
      rcases Nat.eq_zero_or_pos (num B l) with h' | h'
      · exact h'
      · have : 0 < B * num B l := Nat.mul_pos hB h'
        omega
    simp [trim, ih hn, ha, consT]

theorem digs_zero (B f : ℕ) : digs B f 0 = [] := by cases f <;> simp [digs]

theorem digs_num {B : ℕ} (hB : 2 ≤ B) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < B) → ∀ f, num B l ≤ f → digs B f (num B l) = trim l := by
  intro l
  induction l with
  | nil => intro _ f _; simp [num, digs_zero, trim]
  | cons a l ih =>
    intro hl f hf
    have ha : a < B := hl a (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x < B := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hv : num B (a :: l) = 0
    · rw [hv, digs_zero, trim_eq_nil_of_num (by omega) hv]
    · simp only [num] at hv hf ⊢
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hB0 : 0 < B := by omega
      have hmod : (a + B * num B l) % B = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have hdiv : (a + B * num B l) / B = num B l := by
        rw [Nat.add_mul_div_left _ _ hB0, Nat.div_eq_of_lt ha, zero_add]
      have hle : num B l ≤ f' := by
        have : 2 * num B l ≤ B * num B l := Nat.mul_le_mul_right _ hB
        omega
      rw [digs, if_neg hv, hmod, hdiv, ih hl' f' hle]
      simp only [trim, consT]
      rw [if_neg]
      rintro ⟨rfl, h⟩
      apply hv
      rw [← num_trim, h]; simp [num]

theorem num_head {B : ℕ} (hB : 0 < B) {l : List ℕ} (hl : ∀ x ∈ l, x < B) :
    num B l % B = l.headD 0 ∧ num B l / B = num B l.tail := by
  cases l with
  | nil => simp [num]
  | cons a l =>
    have ha : a < B := hl a (List.mem_cons_self ..)
    simp only [num, List.headD_cons, List.tail_cons]
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
      by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]⟩

theorem headD_lt {B : ℕ} (hB : 0 < B) {l : List ℕ} (hl : ∀ x ∈ l, x < B) : l.headD 0 < B := by
  cases l with
  | nil => simpa using hB
  | cons a l => exact hl a (List.mem_cons_self ..)

def lmax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmax {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def width (T : List Quint) : ℕ := Nat.log2 (lmax (symbols T)) + 1

theorem lt_width {T : List Quint} {x : ℕ} (hx : x ∈ symbols T) : x < 2 ^ width T :=
  lt_of_le_of_lt (le_lmax hx) Nat.lt_log2_self

theorem two_le_B (T : List Quint) : 2 ≤ 2 ^ width T := by
  unfold width
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := Nat.log2 (lmax (symbols T)))
  omega

def lRd (m q j acc : ℕ) : ℕ := Nat.pair 0 (Nat.pair m (Nat.pair q (Nat.pair j acc)))

def lPush (r v k c : ℕ) : ℕ := Nat.pair 1 (Nat.pair r (Nat.pair v (Nat.pair k c)))

def lNrm (q : ℕ) : ℕ := Nat.pair 2 q
def lNrm' (q : ℕ) : ℕ := Nat.pair 3 q

def bit (v k : ℕ) : Bool := decide (v / 2 ^ k % 2 = 1)

theorem bit_toNat (v k : ℕ) : (bit v k).toNat = v / 2 ^ k % 2 := by
  unfold bit
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

def pushOp (r v k c : ℕ) : Op :=
  if r = 1 then .dbl1 (bit v (k - 1)) (if k ≤ 1 then c else lPush r v (k - 1) c)
  else .dbl2 (bit v (k - 1)) (if k ≤ 1 then c else lPush r v (k - 1) c)

def act (w : ℕ) (o : ℕ × ℕ × ℕ) : Op :=
  if o.2.1 = 0 then pushOp 2 o.1 w (lRd 1 o.2.2 0 0)
  else if o.2.1 = 1 then pushOp 2 o.1 w (lRd 0 o.2.2 0 0)
  else pushOp 1 o.1 w (lRd 0 o.2.2 0 0)

def progW (T : List Quint) (w : ℕ) (i : ℕ) : Option Op :=
  if i.unpair.1 = 0 then
    if i.unpair.2.unpair.2.unpair.2.unpair.1 < w then
      some (if i.unpair.2.unpair.1 = 0 then
          .half2 (lRd 0 i.unpair.2.unpair.2.unpair.1 (i.unpair.2.unpair.2.unpair.2.unpair.1 + 1)
              i.unpair.2.unpair.2.unpair.2.unpair.2)
            (lRd 0 i.unpair.2.unpair.2.unpair.1 (i.unpair.2.unpair.2.unpair.2.unpair.1 + 1)
              (i.unpair.2.unpair.2.unpair.2.unpair.2 + 2 ^ i.unpair.2.unpair.2.unpair.2.unpair.1))
        else
          .half1 (lRd 1 i.unpair.2.unpair.2.unpair.1 (i.unpair.2.unpair.2.unpair.2.unpair.1 + 1)
              i.unpair.2.unpair.2.unpair.2.unpair.2)
            (lRd 1 i.unpair.2.unpair.2.unpair.1 (i.unpair.2.unpair.2.unpair.2.unpair.1 + 1)
              (i.unpair.2.unpair.2.unpair.2.unpair.2 + 2 ^ i.unpair.2.unpair.2.unpair.2.unpair.1)))
    else if i.unpair.2.unpair.1 = 0 then
      (look T i.unpair.2.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.2.unpair.2).map (act w)
    else some (pushOp 2 i.unpair.2.unpair.2.unpair.2.unpair.2 w (lRd 0 i.unpair.2.unpair.2.unpair.1 0 0))
  else if i.unpair.1 = 1 then
    some (pushOp i.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.1
      i.unpair.2.unpair.2.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.2.unpair.2)
  else if i.unpair.1 = 2 then some (.dbl1 false (lNrm' i.unpair.2))
  else if i.unpair.1 = 3 then some (.half1 (lRd 0 i.unpair.2 0 0) (lRd 0 i.unpair.2 0 0))
  else none

def prog (T : List Quint) : ℕ → Option Op := progW T (width T)

theorem progW_rd0_lt {T : List Quint} {w q j acc : ℕ} (hj : j < w) :
    progW T w (lRd 0 q j acc) = some (.half2 (lRd 0 q (j + 1) acc) (lRd 0 q (j + 1) (acc + 2 ^ j))) := by
  simp [progW, lRd, hj]

theorem progW_rd1_lt {T : List Quint} {w q j acc : ℕ} (hj : j < w) :
    progW T w (lRd 1 q j acc) = some (.half1 (lRd 1 q (j + 1) acc) (lRd 1 q (j + 1) (acc + 2 ^ j))) := by
  simp [progW, lRd, hj]

theorem progW_rd0_w {T : List Quint} {w q acc : ℕ} :
    progW T w (lRd 0 q w acc) = (look T q acc).map (act w) := by
  simp [progW, lRd]

theorem progW_rd1_w {T : List Quint} {w q acc : ℕ} :
    progW T w (lRd 1 q w acc) = some (pushOp 2 acc w (lRd 0 q 0 0)) := by
  simp [progW, lRd]

theorem progW_push {T : List Quint} {w r v k c : ℕ} :
    progW T w (lPush r v k c) = some (pushOp r v k c) := by
  simp [progW, lPush]

theorem progW_nrm {T : List Quint} {w q : ℕ} : progW T w (lNrm q) = some (.dbl1 false (lNrm' q)) := by
  simp [progW, lNrm]

theorem progW_nrm' {T : List Quint} {w q : ℕ} :
    progW T w (lNrm' q) = some (.half1 (lRd 0 q 0 0) (lRd 0 q 0 0)) := by
  simp [progW, lNrm']

def enc (T : List Quint) (z : Code) : Cfg :=
  (if norm z = z then lRd 0 z.1 0 0 else lNrm z.1, num (2 ^ width T) z.2.1, num (2 ^ width T) z.2.2)

def dec (y : Cfg) : Option Code :=
  if y.1.unpair.1 = 0 ∧ y.1.unpair.2.unpair.1 = 0 then
    some (y.1.unpair.2.unpair.2.unpair.1,
      digs (2 ^ y.1.unpair.2.unpair.2.unpair.2.unpair.1) y.2.1 y.2.1,
      consT y.1.unpair.2.unpair.2.unpair.2.unpair.2
        (digs (2 ^ y.1.unpair.2.unpair.2.unpair.2.unpair.1) y.2.2 y.2.2))
  else none

theorem dec_rd (q w s X Y : ℕ) :
    dec (lRd 0 q w s, X, Y) = some (q, digs (2 ^ w) X X, consT s (digs (2 ^ w) Y Y)) := by
  simp [dec, lRd]

def Inv (T : List Quint) (z : Code) : Prop := ∀ x ∈ z.2.1 ++ z.2.2, x < 2 ^ width T

theorem enc_norm (T : List Quint) (z : Code) :
    enc T (norm z) = (lRd 0 z.1 0 0, num (2 ^ width T) z.2.1, num (2 ^ width T) z.2.2) := by
  unfold enc L0.norm; simp [trim_trim, num_trim]

section Phases
variable {T : List Quint} {w : ℕ}

theorem mod_pow_succ' (Y k : ℕ) : Y % 2 ^ (k + 1) = Y % 2 + 2 * (Y / 2 % 2 ^ k) := by
  rw [pow_succ', Nat.mod_mul]

theorem read0 (q X : ℕ) : ∀ k j acc Y, j + k ≤ w →
    ReflTransGen (Step (progW T w)) (lRd 0 q j acc, X, Y)
      (lRd 0 q (j + k) (acc + 2 ^ j * (Y % 2 ^ k)), X, Y / 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro j acc Y _
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.div_one]
    exact ReflTransGen.refl
  | succ k ih =>
    intro j acc Y hk
    have hs := step_of_prog (progW_rd0_lt (T := T) (q := q) (acc := acc) (show j < w by omega)) X Y
    have e : (Op.half2 (lRd 0 q (j + 1) acc) (lRd 0 q (j + 1) (acc + 2 ^ j))).exec X Y =
        (lRd 0 q (j + 1) (acc + 2 ^ j * (Y % 2)), X, Y / 2) := by
      rcases Nat.mod_two_eq_zero_or_one Y with h | h <;> simp [Op.exec, h]
    rw [e] at hs
    have := ih (j + 1) (acc + 2 ^ j * (Y % 2)) (Y / 2) (by omega)
    have e1 : j + 1 + k = j + (k + 1) := by omega
    have e2 : acc + 2 ^ j * (Y % 2) + 2 ^ (j + 1) * (Y / 2 % 2 ^ k) = acc + 2 ^ j * (Y % 2 ^ (k + 1)) := by
      rw [mod_pow_succ', pow_succ]; ring
    have e3 : Y / 2 / 2 ^ k = Y / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e1, e2, e3] at this
    exact ReflTransGen.head hs this

theorem read1 (q Y : ℕ) : ∀ k j acc X, j + k ≤ w →
    ReflTransGen (Step (progW T w)) (lRd 1 q j acc, X, Y)
      (lRd 1 q (j + k) (acc + 2 ^ j * (X % 2 ^ k)), X / 2 ^ k, Y) := by
  intro k
  induction k with
  | zero =>
    intro j acc X _
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.div_one]
    exact ReflTransGen.refl
  | succ k ih =>
    intro j acc X hk
    have hs := step_of_prog (progW_rd1_lt (T := T) (q := q) (acc := acc) (show j < w by omega)) X Y
    have e : (Op.half1 (lRd 1 q (j + 1) acc) (lRd 1 q (j + 1) (acc + 2 ^ j))).exec X Y =
        (lRd 1 q (j + 1) (acc + 2 ^ j * (X % 2)), X / 2, Y) := by
      rcases Nat.mod_two_eq_zero_or_one X with h | h <;> simp [Op.exec, h]
    rw [e] at hs
    have := ih (j + 1) (acc + 2 ^ j * (X % 2)) (X / 2) (by omega)
    have e1 : j + 1 + k = j + (k + 1) := by omega
    have e2 : acc + 2 ^ j * (X % 2) + 2 ^ (j + 1) * (X / 2 % 2 ^ k) = acc + 2 ^ j * (X % 2 ^ (k + 1)) := by
      rw [mod_pow_succ', pow_succ]; ring
    have e3 : X / 2 / 2 ^ k = X / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e1, e2, e3] at this
    exact ReflTransGen.head hs this

theorem mod_pow_succ_bit (v k : ℕ) : v % 2 ^ (k + 1) = v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2) := by
  rw [pow_succ, Nat.mod_mul]

theorem pushX (v c : ℕ) : ∀ k, 1 ≤ k → ∀ i X Y, progW T w i = some (pushOp 1 v k c) →
    TransGen (Step (progW T w)) (i, X, Y) (c, 2 ^ k * X + v % 2 ^ k, Y) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro i X Y hi
    have hs := step_of_prog hi X Y
    simp only [pushOp, if_true, le_refl, Op.exec, bit_toNat] at hs
    refine TransGen.single ?_
    convert hs using 3
    simp
  | succ k hk ih =>
    intro i X Y hi
    have hs := step_of_prog hi X Y
    simp only [pushOp, if_true, Op.exec, show ¬ k + 1 ≤ 1 by omega, if_false,
      Nat.add_sub_cancel] at hs
    have := ih _ (2 * X + (bit v k).toNat) Y progW_push
    refine TransGen.head hs ?_
    convert this using 3
    rw [bit_toNat, mod_pow_succ_bit, pow_succ]; ring

theorem pushY (v c : ℕ) : ∀ k, 1 ≤ k → ∀ i X Y, progW T w i = some (pushOp 2 v k c) →
    TransGen (Step (progW T w)) (i, X, Y) (c, X, 2 ^ k * Y + v % 2 ^ k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro i X Y hi
    have hs := step_of_prog hi X Y
    simp only [pushOp, show (2 : ℕ) ≠ 1 by omega, if_false, le_refl, if_true, Op.exec,
      bit_toNat] at hs
    refine TransGen.single ?_
    convert hs using 3
    simp
  | succ k hk ih =>
    intro i X Y hi
    have hs := step_of_prog hi X Y
    simp only [pushOp, show (2 : ℕ) ≠ 1 by omega, Op.exec, show ¬ k + 1 ≤ 1 by omega, if_false,
      Nat.add_sub_cancel] at hs
    have := ih _ X (2 * Y + (bit v k).toNat) progW_push
    refine TransGen.head hs ?_
    convert this using 3
    rw [bit_toNat, mod_pow_succ_bit, pow_succ]; ring

end Phases

theorem mem_symbols {T : List Quint} {r : Quint} (hr : r ∈ T) : r.t ∈ symbols T := by
  simp only [symbols, List.mem_flatMap]
  exact ⟨r, hr, by simp⟩

theorem look_t_lt {T : List Quint} {q s : ℕ} {o : ℕ × ℕ × ℕ} (h : look T q s = some o) :
    o.1 < 2 ^ width T := by
  obtain ⟨r, hr, -, -, rfl⟩ := look_some h
  exact lt_width (mem_symbols hr)

theorem read_phase (T : List Quint) (q : ℕ) (L R : List ℕ) (hR : ∀ x ∈ R, x < 2 ^ width T) :
    ReflTransGen (Step (prog T)) (lRd 0 q 0 0, num (2 ^ width T) L, num (2 ^ width T) R)
      (lRd 0 q (width T) (R.headD 0), num (2 ^ width T) L, num (2 ^ width T) R.tail) := by
  have h := read0 (T := T) (w := width T) q (num (2 ^ width T) L) (width T) 0 0
    (num (2 ^ width T) R) (by omega)
  obtain ⟨hm, hd⟩ := num_head (by have := two_le_B T; omega) hR
  unfold prog
  simpa [hm, hd] using h

theorem fwd_step {T : List Quint} {z : Code} {o : ℕ × ℕ × ℕ} (hz : norm z = z) (hinv : Inv T z)
    (hl : look T z.1 (z.2.2.headD 0) = some o) :
    TransGen (Step (prog T)) (enc T z) (enc T (norm (mv o z))) := by
  obtain ⟨q, L, R⟩ := z
  obtain ⟨t, d, q'⟩ := o
  set B := 2 ^ width T with hBdef
  have hB : 2 ≤ B := two_le_B T
  have hL : ∀ x ∈ L, x < B := fun x hx => hinv x (List.mem_append_left _ hx)
  have hR : ∀ x ∈ R, x < B := fun x hx => hinv x (List.mem_append_right _ hx)
  have ht : t < B := look_t_lt hl
  have henc : enc T (q, L, R) = (lRd 0 q 0 0, num B L, num B R) := by
    simp only [enc, hz, ite_true]; rfl
  rw [henc, enc_norm]
  have h1 := read_phase T q L R hR
  have hact : prog T (lRd 0 q (width T) (R.headD 0)) = some (act (width T) (t, d, q')) := by
    simp only [prog, progW_rd0_w]; rw [show look T q (R.headD 0) = _ from hl]; rfl
  have hw : 1 ≤ width T := by unfold width; omega
  by_cases hd0 : d = 0
  · subst hd0
    simp only [act, if_true] at hact
    have h2 := pushY (T := T) (w := width T) t (lRd 1 q' 0 0) (width T) hw _
      (num B L) (num B R.tail) hact
    have h3 := read1 (T := T) (w := width T) q' (2 ^ width T * num B R.tail + t % 2 ^ width T)
      (width T) 0 0 (num B L) (by omega)
    obtain ⟨hm, hdv⟩ := num_head (by omega) hL
    have hs' : L.headD 0 < B := headD_lt (by omega) hL
    have h4 := pushY (T := T) (w := width T) (L.headD 0) (lRd 0 q' 0 0) (width T) hw _
      (num B L.tail) (2 ^ width T * num B R.tail + t % 2 ^ width T) progW_rd1_w
    simp only [zero_add, pow_zero, one_mul] at h3
    rw [← hBdef, hm, hdv] at h3
    rw [← hBdef] at h2 h4
    have e : (lRd 0 q' 0 0, num B L.tail,
        B * (B * num B R.tail + t % B) + L.headD 0 % B) =
        (lRd 0 q' 0 0, num B (mv (t, 0, q') (q, L, R)).2.1, num B (mv (t, 0, q') (q, L, R)).2.2) := by
      simp only [mv, if_true, num, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs']; ring_nf
    rw [e] at h4
    exact (TransGen.trans_right h1 (h2.trans_left h3)).trans h4
  · by_cases hd1 : d = 1
    · subst hd1
      simp only [act, show (1 : ℕ) ≠ 0 by omega, if_false, if_true] at hact
      have h2 := pushY (T := T) (w := width T) t (lRd 0 q' 0 0) (width T) hw _
        (num B L) (num B R.tail) hact
      rw [← hBdef, Nat.mod_eq_of_lt ht] at h2
      have e : (lRd 0 q' 0 0, num B L, B * num B R.tail + t) =
          (lRd 0 q' 0 0, num B (mv (t, 1, q') (q, L, R)).2.1, num B (mv (t, 1, q') (q, L, R)).2.2) := by
        simp only [mv, show (1 : ℕ) ≠ 0 by omega, if_false, if_true, num]; ring_nf
      rw [e] at h2
      exact TransGen.trans_right h1 h2
    · simp only [act, hd0, hd1, if_false] at hact
      have h2 := pushX (T := T) (w := width T) t (lRd 0 q' 0 0) (width T) hw _
        (num B L) (num B R.tail) hact
      rw [← hBdef, Nat.mod_eq_of_lt ht] at h2
      have e : (lRd 0 q' 0 0, B * num B L + t, num B R.tail) =
          (lRd 0 (mv (t, d, q') (q, L, R)).1 0 0, num B (mv (t, d, q') (q, L, R)).2.1,
            num B (mv (t, d, q') (q, L, R)).2.2) := by
        simp only [mv, hd0, hd1, if_false, num]; ring_nf
      rw [e] at h2
      exact TransGen.trans_right h1 h2

theorem inv_norm {T : List Quint} {z : Code} (h : Inv T z) : Inv T (norm z) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x (List.mem_append_left _ (mem_trim hx))
  · exact h x (List.mem_append_right _ (mem_trim hx))

theorem inv_mv {T : List Quint} {z : Code} {o : ℕ × ℕ × ℕ} (h : Inv T z) (ht : o.1 < 2 ^ width T) :
    Inv T (mv o z) := by
  have hB : 0 < 2 ^ width T := by have := two_le_B T; omega
  have hL : ∀ x ∈ z.2.1, x < 2 ^ width T := fun x hx => h x (List.mem_append_left _ hx)
  have hR : ∀ x ∈ z.2.2, x < 2 ^ width T := fun x hx => h x (List.mem_append_right _ hx)
  have hs := headD_lt hB hL
  intro x hx
  unfold mv at hx
  split_ifs at hx <;> simp only [List.mem_append, List.mem_cons] at hx
  · rcases hx with hx | rfl | rfl | hx
    · exact hL x (List.mem_of_mem_tail hx)
    · exact hs
    · exact ht
    · exact hR x (List.mem_of_mem_tail hx)
  · rcases hx with hx | rfl | hx
    · exact hL x hx
    · exact ht
    · exact hR x (List.mem_of_mem_tail hx)
  · rcases hx with (rfl | hx) | hx
    · exact ht
    · exact hL x hx
    · exact hR x (List.mem_of_mem_tail hx)

theorem sim (T : List Quint) :
    ExactSim (Inv T) (CStep T) (CHalt T) (Step (prog T)) (Halt (prog T)) (enc T) dec where
  inv_step z z' hinv h := by
    unfold CStep cstep at h
    split_ifs at h with hn
    · cases hz : zstep T z with
      | none => rw [hz] at h; cases h
      | some z'' =>
        rw [hz] at h; cases h
        unfold zstep at hz
        cases hl : look T z.1 (z.2.2.headD 0) with
        | none => rw [hl] at hz; cases hz
        | some o =>
          rw [hl] at hz; cases hz
          exact inv_norm (inv_mv hinv (look_t_lt hl))
    · cases h; exact inv_norm hinv
  prog z _ := by
    cases h : cstep T z with
    | none => exact Or.inl h
    | some z' => exact Or.inr ⟨z', h⟩
  fwd z z' hinv h := by
    unfold CStep cstep at h
    split_ifs at h with hn
    · cases hz : zstep T z with
      | none => rw [hz] at h; cases h
      | some z'' =>
        rw [hz] at h; cases h
        unfold zstep at hz
        cases hl : look T z.1 (z.2.2.headD 0) with
        | none => rw [hl] at hz; cases hz
        | some o =>
          rw [hl] at hz; cases hz
          exact fwd_step hn hinv hl
    · cases h
      rw [enc_norm]
      have e : enc T z = (lNrm z.1, num (2 ^ width T) z.2.1, num (2 ^ width T) z.2.2) := by
        simp [enc, hn]
      rw [e]
      have s1 := step_of_prog (progW_nrm (T := T) (w := width T) (q := z.1))
        (num (2 ^ width T) z.2.1) (num (2 ^ width T) z.2.2)
      have s2 := step_of_prog (progW_nrm' (T := T) (w := width T) (q := z.1))
        (2 * num (2 ^ width T) z.2.1 + false.toNat) (num (2 ^ width T) z.2.2)
      simp only [Op.exec, Bool.toNat_false, add_zero, ite_self] at s1 s2
      rw [show 2 * num (2 ^ width T) z.2.1 / 2 = num (2 ^ width T) z.2.1 by omega] at s2
      exact TransGen.head s1 (TransGen.single s2)
  halt z hinv h := by
    obtain ⟨hn, hz⟩ := chalt_iff.mp h
    obtain ⟨q, L, R⟩ := z
    have hR : ∀ x ∈ R, x < 2 ^ width T := fun x hx => hinv x (List.mem_append_right _ hx)
    have hL : ∀ x ∈ L, x < 2 ^ width T := fun x hx => hinv x (List.mem_append_left _ hx)
    have hl : look T q (R.headD 0) = none := by
      unfold zstep at hz; simpa using hz
    refine ⟨(lRd 0 q (width T) (R.headD 0), num (2 ^ width T) L, num (2 ^ width T) R.tail),
      ?_, ?_, ?_⟩
    · rw [show enc T (q, L, R) = (lRd 0 q 0 0, num (2 ^ width T) L, num (2 ^ width T) R) by
        simp [enc, hn]]
      exact read_phase T q L R hR
    · show prog T (lRd 0 q (width T) (R.headD 0)) = none
      simp only [prog, progW_rd0_w, hl, Option.map_none]
    · rw [dec_rd]
      have hB := two_le_B T
      have hRt : ∀ x ∈ R.tail, x < 2 ^ width T := fun x hx => hR x (List.mem_of_mem_tail hx)
      rw [digs_num hB L hL _ le_rfl, digs_num hB R.tail hRt _ le_rfl, ← trim_eq_consT]
      unfold L0.norm at hn; simp only [Prod.mk.injEq] at hn
      rw [hn.2.1, hn.2.2]
  detY := det _
  stuckY := stuck _

theorem hin (n : ℕ) (a : Code) (h : IsIDOf (tm n) (toID 0 a)) :
    Inv (tbl n) a ∧ RunSim (Spec.Step (tm n)) (Halted (tm n)) (CStep (tbl n)) (CHalt (tbl n))
      (fun β z => toID β.pos z = β) (toID 0 a) a := by
  obtain ⟨hs, hr⟩ := entry_tm n a h
  refine ⟨fun x hx => ?_, hr⟩
  rcases hs x hx with rfl | hx
  · exact Nat.pos_of_ne_zero (by positivity)
  · exact lt_width hx

theorem hmid (n : ℕ) :
    ExactSim (Inv (tbl n)) (CStep (tbl n)) (CHalt (tbl n)) (Step (prog (tbl n)))
      (Halt (prog (tbl n))) (enc (tbl n)) dec :=
  sim (tbl n)

theorem tm_runSim_trm (n : ℕ) (a : Code) (h : IsIDOf (tm n) (toID 0 a)) :
    RunSim (Spec.Step (tm n)) (Halted (tm n)) (Step (prog (tbl n))) (Halt (prog (tbl n)))
      (fun β y => ∃ z, toID β.pos z = β ∧ dec y = some z) (toID 0 a) (enc (tbl n) a) := by
  obtain ⟨hi, he⟩ := hin n a h
  exact he.trans ((sim (tbl n)).runSim hi)


end URTM.Univ.L1

namespace URTM.Univ.Tag
open Relation

def ofTable (T : List (Option (List ℕ))) (a : ℕ) : Option (List ℕ) := T.getD a none

inductive Step (P : ℕ → Option (List ℕ)) : List ℕ → List ℕ → Prop
  | mk {a b : ℕ} {s w : List ℕ} : P a = some w → Step P (a :: b :: s) (s ++ w)

def Halt (P : ℕ → Option (List ℕ)) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: _ :: _ => P a = none

def Short (P : ℕ → Option (List ℕ)) (w : List ℕ) : Prop :=
  ∃ a v, w = [a] ∧ P a = some v

def NoShort (P : ℕ → Option (List ℕ)) (x : List ℕ) : Prop :=
  ∀ y, ReflTransGen (Step P) x y → ¬ Short P y

theorem NoShort.step {P : ℕ → Option (List ℕ)} {x x' : List ℕ} (h : NoShort P x)
    (hs : Step P x x') : NoShort P x' :=
  fun y hy => h y (ReflTransGen.head hs hy)

theorem NoShort.not_short {P : ℕ → Option (List ℕ)} {x : List ℕ} (h : NoShort P x) :
    ¬ Short P x :=
  h x ReflTransGen.refl

theorem step_det {P : ℕ → Option (List ℕ)} {x y₁ y₂ : List ℕ} (h₁ : Step P x y₁)
    (h₂ : Step P x y₂) : y₁ = y₂ := by
  cases h₁ with
  | mk ha =>
    cases h₂ with
    | mk ha' => rw [ha] at ha'; cases ha'; rfl

theorem halt_or_step (P : ℕ → Option (List ℕ)) (x : List ℕ) :
    Halt P x ∨ ∃ x', Step P x x' := by
  match x with
  | [] => exact .inl trivial
  | [_] => exact .inl trivial
  | a :: _ :: _ =>
    cases h : P a with
    | none => exact .inl h
    | some w => exact .inr ⟨_, .mk h⟩

theorem halt_iff_noStep (P : ℕ → Option (List ℕ)) (x : List ℕ) :
    Halt P x ↔ ∀ x', ¬ Step P x x' := by
  constructor
  · intro h x' hs
    cases hs with
    | mk ha => simp [Halt, ha] at h
  · intro h
    rcases halt_or_step P x with hh | ⟨x', hx'⟩
    · exact hh
    · exact absurd hx' (h _)

def step? (P : ℕ → Option (List ℕ)) : List ℕ → Option (List ℕ)
  | a :: _ :: s => (P a).map (s ++ ·)
  | _ => none

theorem step?_sound {P : ℕ → Option (List ℕ)} {x x' : List ℕ} (h : step? P x = some x') :
    Step P x x' := by
  match x, h with
  | a :: _ :: s, h =>
    simp only [step?, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact .mk hw

def run (P : ℕ → Option (List ℕ)) : ℕ → List ℕ → List ℕ × Bool
  | 0, x => (x, false)
  | fuel + 1, x => match step? P x with
    | none => (x, true)
    | some x' => run P fuel x'

end URTM.Univ.Tag

namespace URTM.Univ.Tag2
open Relation
open URTM.Univ.Tag (Step Halt)

theorem halt_not_step {P : ℕ → Option (List ℕ)} {x x' : List ℕ} (h : Halt P x) :
    ¬ Step P x x' :=
  (Tag.halt_iff_noStep P x).1 h x'

section EvOd
variable {α : Type*}

def evens : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

def odds (l : List α) : List α := evens l.tail

@[simp] theorem evens_nil : evens ([] : List α) = [] := rfl
@[simp] theorem odds_nil : odds ([] : List α) = [] := rfl
@[simp] theorem evens_cons (a : α) (l : List α) : evens (a :: l) = a :: odds l := by
  cases l <;> rfl
@[simp] theorem odds_cons (a : α) (l : List α) : odds (a :: l) = evens l := rfl

def rp (n : ℕ) (a b : α) : List α := match n with
  | 0 => []
  | n + 1 => a :: b :: rp n a b

@[simp] theorem rp_zero (a b : α) : rp 0 a b = [] := rfl
theorem rp_succ (n : ℕ) (a b : α) : rp (n + 1) a b = a :: b :: rp n a b := rfl

@[simp] theorem length_rp (n : ℕ) (a b : α) : (rp n a b).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rp_succ, ih]; omega

theorem rp_add (n m : ℕ) (a b : α) : rp (n + m) a b = rp n a b ++ rp m a b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_right_comm, rp_succ, rp_succ, ih]; rfl

@[simp] theorem evens_rp_append (n : ℕ) (a b : α) (l : List α) :
    evens (rp n a b ++ l) = List.replicate n a ++ evens l := by
  induction n with
  | zero => simp
  | succ n ih => simp [rp_succ, ih, List.replicate_succ]

@[simp] theorem odds_rp_append (n : ℕ) (a b : α) (l : List α) :
    odds (rp n a b ++ l) = List.replicate n b ++ odds l := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [rp_succ, ih, List.replicate_succ]

@[simp] theorem evens_rp (n : ℕ) (a b : α) : evens (rp n a b) = List.replicate n a := by
  simpa using evens_rp_append n a b []

@[simp] theorem odds_rp (n : ℕ) (a b : α) : odds (rp n a b) = List.replicate n b := by
  simpa using odds_rp_append n a b []

theorem evens_rep2_append (m : ℕ) (a : α) (l : List α) :
    evens (List.replicate (2 * m) a ++ l) = List.replicate m a ++ evens l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, evens_cons, odds_cons, ih]

theorem odds_rep2_append (m : ℕ) (a : α) (l : List α) :
    odds (List.replicate (2 * m) a ++ l) = List.replicate m a ++ odds l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp [List.replicate_succ, ih]

theorem evens_rep2_succ_append (m : ℕ) (a : α) (l : List α) :
    evens (List.replicate (2 * m + 1) a ++ l) = List.replicate (m + 1) a ++ odds l := by
  simp [List.replicate_succ, odds_rep2_append]

theorem odds_rep2_succ_append (m : ℕ) (a : α) (l : List α) :
    odds (List.replicate (2 * m + 1) a ++ l) = List.replicate m a ++ evens l := by
  rw [List.replicate_succ, List.cons_append, odds_cons, evens_rep2_append]

@[simp] theorem evens_rep2 (m : ℕ) (a : α) :
    evens (List.replicate (2 * m) a) = List.replicate m a := by
  simpa using evens_rep2_append m a []

@[simp] theorem odds_rep2 (m : ℕ) (a : α) :
    odds (List.replicate (2 * m) a) = List.replicate m a := by
  simpa using odds_rep2_append m a []

@[simp] theorem evens_rep2_succ (m : ℕ) (a : α) :
    evens (List.replicate (2 * m + 1) a) = List.replicate (m + 1) a := by
  simpa using evens_rep2_succ_append m a []

@[simp] theorem odds_rep2_succ (m : ℕ) (a : α) :
    odds (List.replicate (2 * m + 1) a) = List.replicate m a := by
  simpa using odds_rep2_succ_append m a []

@[simp] theorem flatten_replicate_single (n : ℕ) (c : α) :
    (List.replicate n [c]).flatten = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem flatten_replicate_pair (n : ℕ) (c d : α) :
    (List.replicate n [c, d]).flatten = rp n c d := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, rp_succ]

@[simp] theorem flatten_replicate_quad (n : ℕ) (c d : α) :
    (List.replicate n [c, d, c, d]).flatten = rp (2 * n) c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp [List.replicate_succ, ih, rp_succ]

theorem count_rp [DecidableEq α] (n : ℕ) (a b c : α) :
    (rp n a b).count c = n * [a, b].count c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rp_succ, show a :: b :: rp n a b = [a, b] ++ rp n a b from rfl, List.count_append, ih,
      Nat.succ_mul, Nat.add_comm]

end EvOd

def LStep (P : ℕ → Option (List ℕ)) (u v : List ℕ) : Prop := Step P u v ∧ 3 ≤ v.length

theorem LStep.step {P : ℕ → Option (List ℕ)} {u v : List ℕ} (h : LStep P u v) : Step P u v :=
  h.1

def out (P : ℕ → Option (List ℕ)) (e : List ℕ) : List ℕ := e.flatMap fun a => (P a).getD []

@[simp] theorem out_nil (P : ℕ → Option (List ℕ)) : out P [] = [] := rfl
@[simp] theorem out_cons (P : ℕ → Option (List ℕ)) (a : ℕ) (e : List ℕ) :
    out P (a :: e) = (P a).getD [] ++ out P e := rfl
@[simp] theorem out_append (P : ℕ → Option (List ℕ)) (e₁ e₂ : List ℕ) :
    out P (e₁ ++ e₂) = out P e₁ ++ out P e₂ := by simp [out]

@[simp] theorem out_replicate (P : ℕ → Option (List ℕ)) (n a : ℕ) :
    out P (List.replicate n a) = (List.replicate n ((P a).getD [])).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, out_cons, ih, List.replicate_succ, List.flatten_cons]

theorem out_replicate_pair (P : ℕ → Option (List ℕ)) (n a c d : ℕ) (h : P a = some [c, d]) :
    out P (List.replicate n a) = rp n c d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, out_cons, ih, h]; rfl

theorem out_replicate_quad (P : ℕ → Option (List ℕ)) (n a c d : ℕ)
    (h : P a = some [c, d, c, d]) : out P (List.replicate n a) = rp (2 * n) c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, out_cons, ih, h, show 2 * (n + 1) = 1 + 1 + 2 * n by omega,
      rp_add, rp_add]
    rfl

theorem pass (P : ℕ → Option (List ℕ)) :
    ∀ (n : ℕ) (u v : List ℕ), u.length = 2 * (n + 1) →
      (∀ a ∈ evens u, ∃ w, P a = some w ∧ w ≠ []) →
      3 ≤ (v ++ out P (evens u)).length →
      TransGen (LStep P) (u ++ v) (v ++ out P (evens u)) := by
  intro n
  induction n with
  | zero =>
    intro u v hu hP hlen
    match u, hu with
    | [a, b], _ =>
      obtain ⟨w, hw, -⟩ := hP a (by simp)
      simp only [evens_cons, odds_cons, evens_nil, out_cons, hw, Option.getD_some, out_nil,
        List.append_nil] at hlen ⊢
      exact TransGen.single ⟨by simpa using Step.mk (P := P) (b := b) (s := v) hw, hlen⟩
  | succ n ih =>
    intro u v hu hP hlen
    match u, hu with
    | a :: b :: s, hu =>
      have hs : s.length = 2 * (n + 1) := by simp at hu; omega
      obtain ⟨w, hw, hwne⟩ := hP a (by simp)
      have hP' : ∀ c ∈ evens s, ∃ w, P c = some w ∧ w ≠ [] := fun c hc => hP c (by simp [hc])
      have hev : evens (a :: b :: s) = a :: evens s := by simp
      rw [hev, out_cons, hw, Option.getD_some] at hlen ⊢
      have ih' := ih s (v ++ w) hs hP' (by simpa using hlen)
      simp only [List.append_assoc] at ih'
      refine TransGen.head ⟨?_, ?_⟩ ih'
      · simpa [List.append_assoc] using Step.mk (P := P) (b := b) (s := s ++ v) hw
      · have := List.length_pos_of_ne_nil hwne
        simp only [List.length_append]
        omega

theorem pass' {P : ℕ → Option (List ℕ)} {u v w₀ w₁ e : List ℕ} (n : ℕ)
    (h₀ : u ++ v = w₀) (hu : u.length = 2 * (n + 1)) (he : evens u = e)
    (hP : ∀ a ∈ e, ∃ w, P a = some w ∧ w ≠ []) (h₁ : v ++ out P e = w₁)
    (hlen : 3 ≤ w₁.length) : TransGen (LStep P) w₀ w₁ := by
  subst h₀ h₁ he
  exact pass P n u v hu hP hlen

theorem passAll {P : ℕ → Option (List ℕ)} {w₀ w₁ e : List ℕ} (n : ℕ)
    (hu : w₀.length = 2 * (n + 1)) (he : evens w₀ = e)
    (hP : ∀ a ∈ e, ∃ w, P a = some w ∧ w ≠ []) (h₁ : out P e = w₁)
    (hlen : 3 ≤ w₁.length) : TransGen (LStep P) w₀ w₁ :=
  pass' (u := w₀) (v := []) n (List.append_nil _) hu he hP (by simpa using h₁) hlen

end URTM.Univ.Tag2

namespace URTM.Univ.TRMToTag
open Relation TRM Tag2

def xS : ℕ := 0
def yS : ℕ := 1
def zS : ℕ := 2

def sym (i κ : ℕ) : ℕ := 3 + 18 * i + κ

def prodOf (i : ℕ) : Op → ℕ → Option (List ℕ)
  | .dbl1 b j, κ => match κ with
    | 0 => some ([sym j 0, xS] ++ rp b.toNat (sym j 1) xS)
    | 1 => some [sym j 1, xS, sym j 1, xS]
    | 2 => some [sym j 2, xS]
    | 3 => some [sym j 3, xS]
    | _ => none
  | .dbl2 b j, κ => match κ with
    | 0 => some [sym j 0, xS]
    | 1 => some [sym j 1, xS]
    | 2 => some ([sym j 2, xS] ++ rp b.toNat (sym j 3) xS)
    | 3 => some [sym j 3, xS, sym j 3, xS]
    | _ => none
  | .half1 j₀ j₁, κ => match κ with

    | 0 => some [sym i 4]
    | 1 => some [sym i 5]
    | 2 => some [sym i 6, sym i 7]
    | 3 => some [sym i 8, sym i 9]

    | 4 => some [sym i 10, sym i 11]
    | 5 => some [sym i 12, sym i 13]
    | 6 => some [sym i 14, yS]
    | 8 => some [sym i 15, yS]
    | 7 => some [yS, sym i 16, yS]
    | 9 => some [sym i 17, yS]

    | 10 => some [sym j₁ 0, xS]
    | 11 => some [sym j₀ 0, xS]
    | 12 => some [sym j₁ 1, xS]
    | 13 => some [sym j₀ 1, xS]
    | 14 => some [sym j₁ 2, xS]
    | 15 => some [sym j₁ 3, xS]
    | 16 => some [sym j₀ 2, xS]
    | 17 => some [sym j₀ 3, xS]
    | _ => none
  | .half2 j₀ j₁, κ => match κ with

    | 0 => some [sym i 4, yS]
    | 1 => some [sym i 5, yS]
    | 2 => some [sym i 6]
    | 3 => some [sym i 7]

    | 4 => some [sym i 8, sym i 9]
    | 5 => some [sym i 10, sym i 11]
    | 6 => some [sym i 12, sym i 13]
    | 7 => some [sym i 14, sym i 15]

    | 8 => some [sym j₁ 0, xS]
    | 10 => some [sym j₁ 1, xS]
    | 12 => some [sym j₁ 2, xS]
    | 14 => some [sym j₁ 3, xS]
    | 9 => some [zS, sym j₀ 0, xS]
    | 11 => some [sym j₀ 1, xS]
    | 13 => some [sym j₀ 2, xS]
    | 15 => some [sym j₀ 3, xS]
    | _ => none

def tagP (prog : ℕ → Option Op) (n : ℕ) : Option (List ℕ) :=
  if n < 3 then none
  else (prog ((n - 3) / 18)).bind fun op => prodOf ((n - 3) / 18) op ((n - 3) % 18)

theorem tagP_sym (prog : ℕ → Option Op) (i κ : ℕ) (hκ : κ < 18) :
    tagP prog (sym i κ) = (prog i).bind fun op => prodOf i op κ := by
  have h1 : (sym i κ - 3) / 18 = i := by unfold sym; omega
  have h2 : (sym i κ - 3) % 18 = κ := by unfold sym; omega
  have h3 : ¬ sym i κ < 3 := by unfold sym; omega
  simp only [tagP, h1, h2, h3, if_false]

def W (i X Y : ℕ) : List ℕ :=
  sym i 0 :: xS :: (rp X (sym i 1) xS ++ sym i 2 :: xS :: rp Y (sym i 3) xS)

@[simp] theorem length_W (i X Y : ℕ) : (W i X Y).length = 2 * (X + Y + 1 + 1) := by
  simp [W]; omega

def enc (c : Cfg) : List ℕ := W c.1 c.2.1 c.2.2

def dec : List ℕ → Option Cfg
  | [] => none
  | a :: w =>
    let i := (a - 3) / 18
    let X := (a :: w).count (sym i 1)
    let Y := (a :: w).count (sym i 3)
    if W i X Y = a :: w then some (i, X, Y) else none

theorem dec_W (i X Y : ℕ) : dec (W i X Y) = some (i, X, Y) := by
  have hi : (sym i 0 - 3) / 18 = i := by unfold sym; omega
  have hX : (W i X Y).count (sym i 1) = X := by
    simp only [W, List.count_cons, List.count_append, count_rp]
    simp [sym, xS]
  have hY : (W i X Y).count (sym i 3) = Y := by
    simp only [W, List.count_cons, List.count_append, count_rp]
    simp [sym, xS]
  unfold W at hX hY ⊢
  simp only [dec, hi, hX, hY]
  exact if_pos rfl

theorem dec_enc (c : Cfg) : dec (enc c) = some c := dec_W _ _ _

section Gadgets
variable {prog : ℕ → Option Op} {i : ℕ}

theorem gadget_half1_even {j₀ j₁ : ℕ} (hp : prog i = some (.half1 j₀ j₁)) (m Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i (2 * m) Y) (W j₀ m Y) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.half1 j₀ j₁) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl

  have s1 : TransGen (LStep (tagP prog)) (W i (2 * m) Y)
      (sym i 4 :: (List.replicate (2 * m) (sym i 5) ++
        sym i 6 :: sym i 7 :: rp Y (sym i 8) (sym i 9))) :=
    passAll (2 * m + Y + 1) (by simp)
      (e := sym i 0 :: (List.replicate (2 * m) (sym i 1) ++ sym i 2 ::
        List.replicate Y (sym i 3)))
      (by simp [W, xS])
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf]) (by simp; omega)

  have s2 : TransGen (LStep (tagP prog))
      (sym i 4 :: (List.replicate (2 * m) (sym i 5) ++
        sym i 6 :: sym i 7 :: rp Y (sym i 8) (sym i 9)))
      (sym i 7 :: (rp Y (sym i 8) (sym i 9) ++ sym i 10 :: sym i 11 ::
        rp m (sym i 12) (sym i 13))) :=
    pass' (u := sym i 4 :: (List.replicate (2 * m) (sym i 5) ++ [sym i 6]))
      (v := sym i 7 :: rp Y (sym i 8) (sym i 9)) m (by simp) (by simp; omega)
      (e := sym i 4 :: List.replicate m (sym i 5))
      (by simp [odds_rep2_append])
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s3 : TransGen (LStep (tagP prog))
      (sym i 7 :: (rp Y (sym i 8) (sym i 9) ++ sym i 10 :: sym i 11 ::
        rp m (sym i 12) (sym i 13)))
      (sym i 11 :: (rp m (sym i 12) (sym i 13) ++ yS :: sym i 16 :: yS ::
        rp Y (sym i 17) yS)) :=
    pass' (u := sym i 7 :: (rp Y (sym i 8) (sym i 9) ++ [sym i 10]))
      (v := sym i 11 :: rp m (sym i 12) (sym i 13)) Y (by simp) (by simp; omega)
      (e := sym i 7 :: List.replicate Y (sym i 9))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s4 : TransGen (LStep (tagP prog))
      (sym i 11 :: (rp m (sym i 12) (sym i 13) ++ yS :: sym i 16 :: yS ::
        rp Y (sym i 17) yS)) (W j₀ m Y) :=
    passAll (m + Y + 1) (by simp; omega)
      (e := sym i 11 :: (List.replicate m (sym i 13) ++ sym i 16 ::
        List.replicate Y (sym i 17)))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf, W]) (by simp; omega)
  exact ((s1.trans s2).trans s3).trans s4

theorem gadget_half1_odd {j₀ j₁ : ℕ} (hp : prog i = some (.half1 j₀ j₁)) (m Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i (2 * m + 1) Y) (W j₁ m Y) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.half1 j₀ j₁) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl

  have s1 : TransGen (LStep (tagP prog)) (W i (2 * m + 1) Y)
      (sym i 4 :: (List.replicate (2 * m + 1) (sym i 5) ++
        sym i 6 :: sym i 7 :: rp Y (sym i 8) (sym i 9))) :=
    passAll (2 * m + 1 + Y + 1) (by simp)
      (e := sym i 0 :: (List.replicate (2 * m + 1) (sym i 1) ++ sym i 2 ::
        List.replicate Y (sym i 3)))
      (by simp [W, xS])
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s2 : TransGen (LStep (tagP prog))
      (sym i 4 :: (List.replicate (2 * m + 1) (sym i 5) ++
        sym i 6 :: sym i 7 :: rp Y (sym i 8) (sym i 9)))
      (sym i 10 :: sym i 11 :: (rp m (sym i 12) (sym i 13) ++ sym i 14 :: yS ::
        rp Y (sym i 15) yS)) :=
    passAll (m + Y + 1) (by simp; omega)
      (e := sym i 4 :: (List.replicate m (sym i 5) ++ sym i 6 :: List.replicate Y (sym i 8)))
      (by simp [odds_rep2_succ_append])
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf]) (by simp; omega)

  have s3 : TransGen (LStep (tagP prog))
      (sym i 10 :: sym i 11 :: (rp m (sym i 12) (sym i 13) ++ sym i 14 :: yS ::
        rp Y (sym i 15) yS)) (W j₁ m Y) :=
    passAll (m + Y + 1) (by simp; omega)
      (e := sym i 10 :: (List.replicate m (sym i 12) ++ sym i 14 ::
        List.replicate Y (sym i 15)))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf, W]) (by simp; omega)
  exact (s1.trans s2).trans s3

theorem gadget_half2_even {j₀ j₁ : ℕ} (hp : prog i = some (.half2 j₀ j₁)) (X m : ℕ) :
    TransGen (LStep (tagP prog)) (W i X (2 * m)) (W j₀ X m) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.half2 j₀ j₁) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl

  have s1 : TransGen (LStep (tagP prog)) (W i X (2 * m))
      (sym i 4 :: yS :: (rp X (sym i 5) yS ++ sym i 6 :: List.replicate (2 * m) (sym i 7))) :=
    passAll (X + 2 * m + 1) (by simp)
      (e := sym i 0 :: (List.replicate X (sym i 1) ++ sym i 2 ::
        List.replicate (2 * m) (sym i 3)))
      (by simp [W, xS])
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf]) (by simp; omega)

  have s2 : TransGen (LStep (tagP prog))
      (sym i 4 :: yS :: (rp X (sym i 5) yS ++ sym i 6 :: List.replicate (2 * m) (sym i 7)))
      (sym i 6 :: (List.replicate (2 * m) (sym i 7) ++ sym i 8 :: sym i 9 ::
        rp X (sym i 10) (sym i 11))) :=
    pass' (u := sym i 4 :: yS :: rp X (sym i 5) yS)
      (v := sym i 6 :: List.replicate (2 * m) (sym i 7)) X (by simp) (by simp; omega)
      (e := sym i 4 :: List.replicate X (sym i 5))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s3 : TransGen (LStep (tagP prog))
      (sym i 6 :: (List.replicate (2 * m) (sym i 7) ++ sym i 8 :: sym i 9 ::
        rp X (sym i 10) (sym i 11)))
      (sym i 9 :: (rp X (sym i 10) (sym i 11) ++ sym i 12 :: sym i 13 ::
        rp m (sym i 14) (sym i 15))) :=
    pass' (u := sym i 6 :: (List.replicate (2 * m) (sym i 7) ++ [sym i 8]))
      (v := sym i 9 :: rp X (sym i 10) (sym i 11)) m (by simp) (by simp; omega)
      (e := sym i 6 :: List.replicate m (sym i 7))
      (by simp [odds_rep2_append])
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s4 : TransGen (LStep (tagP prog))
      (sym i 9 :: (rp X (sym i 10) (sym i 11) ++ sym i 12 :: sym i 13 ::
        rp m (sym i 14) (sym i 15)))
      (sym i 13 :: (rp m (sym i 14) (sym i 15) ++ zS :: sym j₀ 0 :: xS ::
        rp X (sym j₀ 1) xS)) :=
    pass' (u := sym i 9 :: (rp X (sym i 10) (sym i 11) ++ [sym i 12]))
      (v := sym i 13 :: rp m (sym i 14) (sym i 15)) X (by simp) (by simp; omega)
      (e := sym i 9 :: List.replicate X (sym i 11))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf]) (by simp; omega)

  have s5 : TransGen (LStep (tagP prog))
      (sym i 13 :: (rp m (sym i 14) (sym i 15) ++ zS :: sym j₀ 0 :: xS ::
        rp X (sym j₀ 1) xS)) (W j₀ X m) :=
    pass' (u := sym i 13 :: (rp m (sym i 14) (sym i 15) ++ [zS]))
      (v := sym j₀ 0 :: xS :: rp X (sym j₀ 1) xS) m (by simp) (by simp; omega)
      (e := sym i 13 :: List.replicate m (sym i 15))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate])
      (by simp [hP, prodOf, W]) (by simp; omega)
  exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem gadget_half2_odd {j₀ j₁ : ℕ} (hp : prog i = some (.half2 j₀ j₁)) (X m : ℕ) :
    TransGen (LStep (tagP prog)) (W i X (2 * m + 1)) (W j₁ X m) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.half2 j₀ j₁) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl

  have s1 : TransGen (LStep (tagP prog)) (W i X (2 * m + 1))
      (sym i 4 :: yS :: (rp X (sym i 5) yS ++ sym i 6 ::
        List.replicate (2 * m + 1) (sym i 7))) :=
    passAll (X + (2 * m + 1) + 1) (by simp)
      (e := sym i 0 :: (List.replicate X (sym i 1) ++ sym i 2 ::
        List.replicate (2 * m + 1) (sym i 3)))
      (by simp [W, xS])
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf]) (by simp; omega)

  have s2 : TransGen (LStep (tagP prog))
      (sym i 4 :: yS :: (rp X (sym i 5) yS ++ sym i 6 ::
        List.replicate (2 * m + 1) (sym i 7)))
      (sym i 8 :: sym i 9 :: (rp X (sym i 10) (sym i 11) ++ sym i 12 :: sym i 13 ::
        rp m (sym i 14) (sym i 15))) :=
    passAll (X + m + 1) (by simp; omega)
      (e := sym i 4 :: (List.replicate X (sym i 5) ++ sym i 6 :: List.replicate m (sym i 7)))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf]) (by simp; omega)

  have s3 : TransGen (LStep (tagP prog))
      (sym i 8 :: sym i 9 :: (rp X (sym i 10) (sym i 11) ++ sym i 12 :: sym i 13 ::
        rp m (sym i 14) (sym i 15))) (W j₁ X m) :=
    passAll (X + m + 1) (by simp; omega)
      (e := sym i 8 :: (List.replicate X (sym i 10) ++ sym i 12 ::
        List.replicate m (sym i 14)))
      (by simp)
      (by simp [hP, prodOf, List.mem_replicate]; aesop)
      (by simp [hP, prodOf, W]) (by simp; omega)
  exact (s1.trans s2).trans s3

theorem gadget_dbl1 {b : Bool} {j : ℕ} (hp : prog i = some (.dbl1 b j)) (X Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i X Y) (W j (2 * X + b.toNat) Y) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.dbl1 b j) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl
  refine passAll (X + Y + 1) (by simp)
    (e := sym i 0 :: (List.replicate X (sym i 1) ++ sym i 2 :: List.replicate Y (sym i 3)))
    (by simp [W, xS])
    (by simp [hP, prodOf, List.mem_replicate]; aesop) ?_ (by simp; omega)
  cases b <;> simp [hP, prodOf, W, rp_succ]

theorem gadget_dbl2 {b : Bool} {j : ℕ} (hp : prog i = some (.dbl2 b j)) (X Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i X Y) (W j X (2 * Y + b.toNat)) := by
  have hP : ∀ κ, κ < 18 → tagP prog (sym i κ) = prodOf i (.dbl2 b j) κ := by
    intro κ hκ; rw [tagP_sym prog i κ hκ, hp]; rfl
  refine passAll (X + Y + 1) (by simp)
    (e := sym i 0 :: (List.replicate X (sym i 1) ++ sym i 2 :: List.replicate Y (sym i 3)))
    (by simp [W, xS])
    (by simp [hP, prodOf, List.mem_replicate]; aesop) ?_ (by simp; omega)
  cases b <;> simp [hP, prodOf, W, rp_succ]

theorem gadget_half1 {j₀ j₁ : ℕ} (hp : prog i = some (.half1 j₀ j₁)) (X Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i X Y) (W (if X % 2 = 0 then j₀ else j₁) (X / 2) Y) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' X
  · have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [if_pos h1, h2]; exact gadget_half1_even hp m Y
  · have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg h1, h2]; exact gadget_half1_odd hp m Y

theorem gadget_half2 {j₀ j₁ : ℕ} (hp : prog i = some (.half2 j₀ j₁)) (X Y : ℕ) :
    TransGen (LStep (tagP prog)) (W i X Y) (W (if Y % 2 = 0 then j₀ else j₁) X (Y / 2)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' Y
  · have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [if_pos h1, h2]; exact gadget_half2_even hp X m
  · have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg h1, h2]; exact gadget_half2_odd hp X m

theorem fwd_L {c c' : Cfg} (h : TRM.Step prog c c') :
    TransGen (LStep (tagP prog)) (enc c) (enc c') := by
  obtain ⟨i, X, Y⟩ := c
  obtain ⟨op, hp, rfl⟩ := step_iff.mp h
  cases op with
  | dbl1 b j => exact gadget_dbl1 hp X Y
  | dbl2 b j => exact gadget_dbl2 hp X Y
  | half1 j₀ j₁ => exact gadget_half1 hp X Y
  | half2 j₀ j₁ => exact gadget_half2 hp X Y

end Gadgets

theorem halt_W {prog : ℕ → Option Op} {i : ℕ} (h : prog i = none) (X Y : ℕ) :
    Tag.Halt (tagP prog) (W i X Y) := by
  simp only [W, Tag.Halt, tagP_sym prog i 0 (by omega), h, Option.bind_none]

theorem exactSim (prog : ℕ → Option Op) :
    ExactSim (fun _ => True) (TRM.Step prog) (TRM.Halt prog)
      (Tag.Step (tagP prog)) (Tag.Halt (tagP prog)) enc dec where
  inv_step _ _ _ _ := trivial
  prog c _ := TRM.halt_or_step prog c
  fwd _ _ _ h := (by have t := fwd_L h; generalize enc _ = u at t ⊢; generalize enc _ = v at t ⊢; induction t with | single hs => exact .single hs.step | tail _ hs ih => exact ih.tail hs.step)
  halt c _ hh := ⟨enc c, ReflTransGen.refl, halt_W hh _ _, dec_enc c⟩
  detY _ _ _ h₁ h₂ := Tag.step_det h₁ h₂
  stuckY _ _ hh := halt_not_step hh

section Reach
variable {α β : Type*}

theorem nrel_along {r : β → β → Prop} (hdet : Det r) {G : β → Prop} {a b : β}
    (hab : TransGen (fun u v => r u v ∧ G v) a b) :
    ∀ {n y}, NRel r n a y → (n = 0 ∧ y = a) ∨ G y ∨ ∃ m < n, NRel r m b y := by
  induction hab using TransGen.head_induction_on with
  | single h =>
    intro n y hn
    cases n with
    | zero => exact .inl ⟨rfl, hn.symm⟩
    | succ k =>
      obtain ⟨c, hc, hk⟩ := hn
      exact .inr (.inr ⟨k, by omega, hdet _ _ _ hc h.1 ▸ hk⟩)
  | head h _ ih =>
    intro n y hn
    cases n with
    | zero => exact .inl ⟨rfl, hn.symm⟩
    | succ k =>
      obtain ⟨c, hc, hk⟩ := hn
      rcases ih (hdet _ _ _ hc h.1 ▸ hk) with ⟨rfl, rfl⟩ | hG | ⟨m, hm, hm'⟩
      · exact .inr (.inl h.2)
      · exact .inr (.inl hG)
      · exact .inr (.inr ⟨m, by omega, hm'⟩)

theorem reach_good {r : β → β → Prop} (hdet : Det r) (G : β → Prop) (enc' : α → β)
    (hG : ∀ x, G (enc' x))
    (hnext : ∀ x, (∀ y, ¬ r (enc' x) y) ∨
      ∃ x', TransGen (fun u v => r u v ∧ G v) (enc' x) (enc' x'))
    (x : α) (y : β) (h : ReflTransGen r (enc' x) y) : G y := by
  obtain ⟨n, hn⟩ := NRel.of_reflTransGen h
  clear h
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases hnext x with hst | ⟨x', hx'⟩
    · cases n with
      | zero => exact hn ▸ hG x
      | succ k => obtain ⟨c, hc, -⟩ := hn; exact absurd hc (hst c)
    · rcases nrel_along hdet hx' hn with ⟨-, rfl⟩ | hGy | ⟨m, hm, hm'⟩
      · exact hG x
      · exact hGy
      · exact ih m hm x' hm'

end Reach

theorem reach_length (prog : ℕ → Option Op) (c : Cfg) (w : List ℕ)
    (h : ReflTransGen (Tag.Step (tagP prog)) (enc c) w) : 3 ≤ w.length := by
  refine reach_good (r := Tag.Step (tagP prog)) (fun _ _ _ h₁ h₂ => Tag.step_det h₁ h₂) (fun w => 3 ≤ w.length) enc
    (fun c => by obtain ⟨i, X, Y⟩ := c; simp [enc]; omega) (fun c => ?_) c w h
  rcases TRM.halt_or_step prog c with hh | ⟨c', hc'⟩
  · exact .inl fun y => halt_not_step (halt_W hh _ _)
  · exact .inr ⟨c', fwd_L hc'⟩

theorem reach_not_short (prog : ℕ → Option Op) (c : Cfg) (w : List ℕ)
    (h : ReflTransGen (Tag.Step (tagP prog)) (enc c) w) : ∀ a, w ≠ [a] := by
  intro a ha; have := reach_length prog c w h; simp [ha] at this

end URTM.Univ.TRMToTag

namespace URTM.Univ.TagToCTSH
open Relation URTM.CTSH
open URTM.Univ.Tag (Step Halt Short NoShort)

def bin : ℕ → ℕ → List Ch
  | 0, _ => []
  | k + 1, x => bin k (x / 2) ++ [if x % 2 = 1 then .Y else .N]

def bitv : Ch → ℕ
  | .Y => 1
  | .N => 0

def binval (l : List Ch) : ℕ := l.foldl (fun acc c => 2 * acc + bitv c) 0

theorem binval_append_single (l : List Ch) (c : Ch) :
    binval (l ++ [c]) = 2 * binval l + bitv c := by
  simp [binval, List.foldl_append]

theorem bin_length (k x : ℕ) : (bin k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [bin, ih]

theorem binval_bin (k x : ℕ) : binval (bin k x) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bin, binval, Nat.mod_one]
  | succ k ih =>
    rw [bin, binval_append_single, ih]
    have hb : bitv (if x % 2 = 1 then .Y else .N) = x % 2 := by
      split <;> simp [bitv] <;> omega
    rw [hb, pow_succ]
    have h1 := Nat.div_add_mod x 2
    have h2 := Nat.div_add_mod (x / 2) (2 ^ k)
    have hM : 0 < 2 ^ k := Nat.two_pow_pos k
    have hlt := Nat.mod_lt (x / 2) hM
    have hr := Nat.mod_lt x (show 0 < 2 by decide)
    set M := 2 ^ k
    set t := x / 2 / M
    set u := x / 2 % M
    have hx : x = (2 * u + x % 2) + (M * 2) * t := by
      calc x = 2 * (x / 2) + x % 2 := h1.symm
        _ = 2 * (M * t + u) + x % 2 := by rw [h2]
        _ = (2 * u + x % 2) + (M * 2) * t := by ring
    have := congrArg (· % (M * 2)) hx
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a := 2 * u + x % 2) (b := M * 2) (by omega)]

def leadN : List Ch → ℕ
  | .N :: r => leadN r + 1
  | _ => 0

theorem leadN_rep (n : ℕ) (l : List Ch) : leadN (List.replicate n .N ++ .Y :: l) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leadN, ih]

variable (S : ℕ) (P : ℕ → Option (List ℕ))

def phi (x : ℕ) : List Ch :=
  match P x with
  | some _ => List.replicate (x + 1) .N ++ .Y :: List.replicate (S - x - 1) .N
  | none => .Y :: bin S x

def phiW (w : List ℕ) : List Ch := w.flatMap (phi S P)

def prodOf (j : ℕ) : List Ch :=
  if j < S then
    match P j with
    | some w => phiW S P w
    | none => []
  else []

def ctsh : CTSH := (List.range (2 * S + 1)).map (prodOf S P)

abbrev CID := CTSH × URTM.CTSH.ID

def stepC (p q : CID) : Prop := q.1 = p.1 ∧ CStep p.1 p.2 q.2

def haltC (p : CID) : Prop := Halting p.1 p.2

def enc (w : List ℕ) : CID := (ctsh S P, (phiW S P w, 0))

def decBlock : List Ch → ℕ
  | .Y :: r => binval r
  | r => leadN r - 1

def chunks {α : Type} (n : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, a :: l => (a :: l).take n :: chunks n f ((a :: l).drop n)

def decWord (k : ℕ) (v : List Ch) : List ℕ := (chunks (k + 1) v.length v).map decBlock

def dec (p : CID) : Option (List ℕ) := some (decWord ((p.1.length - 1) / 2) p.2.1)

variable {S P}

theorem phi_length {x : ℕ} (hx : x < S) : (phi S P x).length = S + 1 := by
  unfold phi
  split
  · simp; omega
  · simp [bin_length]

theorem decBlock_phi {x : ℕ} (hx : x < S) : decBlock (phi S P x) = x := by
  unfold phi
  split
  · rw [List.replicate_succ, List.cons_append]
    simp [decBlock, leadN, leadN_rep]
  · simp only [decBlock, binval_bin]
    exact Nat.mod_eq_of_lt (lt_trans hx (Nat.lt_two_pow_self))

def AllLt (S : ℕ) (w : List ℕ) : Prop := ∀ y ∈ w, y < S

theorem phiW_length {w : List ℕ} (hw : AllLt S w) : (phiW S P w).length = (S + 1) * w.length := by
  induction w with
  | nil => simp [phiW]
  | cons a w ih =>
    simp only [phiW, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [phi_length (hw a (by simp)), ih (fun y hy => hw y (by simp [hy]))]
    ring

theorem chunks_phiW {w : List ℕ} (hw : AllLt S w) :
    ∀ f, w.length ≤ f → chunks (S + 1) f (phiW S P w) = w.map (phi S P) := by
  induction w with
  | nil => intro f _; cases f <;> simp [phiW, chunks]
  | cons a w ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have ha := phi_length (P := P) (hw a (by simp))
    have hrest := ih (fun y hy => hw y (by simp [hy])) f (by simp at hf; omega)
    simp only [phiW, List.flatMap_cons] at hrest ⊢
    obtain ⟨c, l, hcl⟩ : ∃ c l, phi S P a = c :: l := by
      cases h : phi S P a with
      | nil => rw [h] at ha; simp at ha
      | cons c l => exact ⟨c, l, rfl⟩
    rw [hcl, List.cons_append, chunks, ← List.cons_append, ← hcl, List.take_left' ha,
      List.drop_left' ha, hrest, List.map_cons]

theorem decWord_phiW {w : List ℕ} (hw : AllLt S w) : decWord S (phiW S P w) = w := by
  unfold decWord
  rw [chunks_phiW hw _ (by rw [phiW_length hw]; exact Nat.le_mul_of_pos_left _ (by omega)),
    List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun x hx => ?_
  exact decBlock_phi (hw x hx)

theorem ctsh_length : (ctsh S P).length = 2 * S + 1 := by simp [ctsh]

theorem ctsh_k : (ctsh S P).k = 2 * S + 2 := by simp [CTSH.k, ctsh_length]

theorem prod_ctsh (j : ℕ) : prod (ctsh S P) (j + 1) = prodOf S P j := by
  simp only [prod, ctsh]
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < 2 * S + 1
  · simp [hj]
  · simp [hj, prodOf, show ¬ j < S by omega]

theorem steps_N (C : CTSH) (v : List Ch) :
    ∀ (j m : ℕ), m < C.k →
      ReflTransGen (CStep C) (List.replicate j .N ++ v, m) (v, (m + j) % C.k) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero, Nat.mod_eq_of_lt hm]
    exact ReflTransGen.refl
  | succ j ih =>
    intro m hm
    rw [List.replicate_succ, List.cons_append]
    refine ReflTransGen.head (CStep.n hm) ?_
    have hk : 0 < C.k := by simp [CTSH.k]
    have := ih ((m + 1) % C.k) (Nat.mod_lt _ hk)
    rwa [Nat.mod_add_mod, show m + 1 + j = m + (j + 1) by omega] at this

theorem steps_blank (v : List Ch) :
    ∀ (u : List Ch) (m : ℕ), S + 1 ≤ m → m < 2 * S + 2 → m + u.length ≤ 2 * S + 2 →
      ReflTransGen (CStep (ctsh S P)) (u ++ v, m) (v, (m + u.length) % (2 * S + 2)) := by
  intro u
  induction u with
  | nil =>
    intro m _ hm _
    simp only [List.nil_append, List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt hm]
    exact ReflTransGen.refl
  | cons c u ih =>
    intro m hm1 _ hm2
    simp only [List.length_cons] at hm2
    have hmk : m < (ctsh S P).k := by rw [ctsh_k]; omega
    have hstep : CStep (ctsh S P) (c :: (u ++ v), m) (u ++ v, (m + 1) % (2 * S + 2)) := by
      cases c with
      | Y =>
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h := CStep.y (C := ctsh S P) (v := u ++ v) (by omega) hmk
        rwa [prod_ctsh, prodOf, if_neg (by omega), List.append_nil, ctsh_k] at h
      | N =>
        have h := CStep.n (C := ctsh S P) (v := u ++ v) hmk
        rwa [ctsh_k] at h
    rw [List.cons_append]
    refine ReflTransGen.head hstep ?_
    by_cases hu : u = []
    · subst hu
      simpa using ReflTransGen.refl
    · have hlen : 0 < u.length := List.length_pos_iff.mpr hu
      rw [Nat.mod_eq_of_lt (show m + 1 < 2 * S + 2 by omega)]
      have := ih (m + 1) (by omega) (by omega) (by omega)
      rwa [show m + 1 + u.length = m + (u.length + 1) by omega] at this

theorem sim_step {a b : ℕ} {s w : List ℕ} (ha : a < S) (hb : b < S) (hP : P a = some w) :
    TransGen (CStep (ctsh S P)) (phiW S P (a :: b :: s), 0) (phiW S P (s ++ w), 0) := by
  have hK := ctsh_k (S := S) (P := P)
  have hphia : phi S P a = List.replicate (a + 1) .N ++ .Y :: List.replicate (S - a - 1) .N := by
    simp [phi, hP]
  simp only [phiW, List.flatMap_cons, List.flatMap_append]
  rw [hphia, List.append_assoc]

  have h1 := steps_N (ctsh S P)
    (.Y :: (List.replicate (S - a - 1) .N ++ (phi S P b ++ s.flatMap (phi S P)))) (a + 1) 0
    (by omega)
  rw [hK, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1

  have h2 := CStep.y (C := ctsh S P)
    (v := List.replicate (S - a - 1) .N ++ (phi S P b ++ s.flatMap (phi S P)))
    (m := a + 1) (by omega) (by omega)
  rw [prod_ctsh, prodOf, if_pos ha, hP, hK, Nat.mod_eq_of_lt (show a + 1 + 1 < 2 * S + 2 by omega),
    List.append_assoc, List.append_assoc] at h2

  have h3 := steps_N (ctsh S P)
    (phi S P b ++ (s.flatMap (phi S P) ++ phiW S P w)) (S - a - 1) (a + 1 + 1) (by omega)
  rw [hK, Nat.mod_eq_of_lt (show a + 1 + 1 + (S - a - 1) < 2 * S + 2 by omega)] at h3

  have h4 := steps_blank (S := S) (P := P) (s.flatMap (phi S P) ++ phiW S P w) (phi S P b)
    (a + 1 + 1 + (S - a - 1)) (by omega) (by omega) (by rw [phi_length hb]; omega)
  rw [phi_length hb, show a + 1 + 1 + (S - a - 1) + (S + 1) = 2 * S + 2 by omega,
    Nat.mod_self] at h4
  exact (TransGen.tail' h1 h2).trans_left (h3.trans h4)

theorem stepC_det : Det stepC := by
  rintro ⟨C, s⟩ ⟨C₁, s₁⟩ ⟨C₂, s₂⟩ ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩
  simp only at h₁ h₂ hs₁ hs₂
  subst h₁ h₂
  rw [cstep_func hs₁ hs₂]

theorem haltC_stuck : ∀ y y', haltC y → ¬ stepC y y' := by
  rintro ⟨C, v, m⟩ ⟨C', s'⟩ hh ⟨-, hs⟩
  exact (halting_iff_noStep C v m hh.1).1 hh s' hs

theorem dec_enc {w : List ℕ} (hw : AllLt S w) : dec (enc S P w) = some w := by
  simp only [dec, enc, ctsh_length, show (2 * S + 1 - 1) / 2 = S by omega, decWord_phiW hw]

theorem exactSim_mem (A : ℕ → Prop) (hA : ∀ y, A y → y < S)
    (hWF : ∀ a, A a → ∀ w, P a = some w → ∀ y ∈ w, A y)
    (J : List ℕ → Prop) (hJ : ∀ x x', J x → Step P x x' → J x')
    (hJs : ∀ x, J x → ¬ Short P x) :
    ExactSim (fun x => (∀ y ∈ x, A y) ∧ J x) (Step P) (Halt P) stepC haltC (enc S P) dec where
  inv_step := by
    rintro x x' ⟨hx, hJx⟩ hs
    refine ⟨?_, hJ _ _ hJx hs⟩
    cases hs with
    | @mk a b s w hP =>
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hx y (by simp [hy])
      · exact hWF a (hx a (by simp)) w hP y hy
  prog x _ := Tag.halt_or_step P x
  fwd := by
    rintro x x' ⟨hx, -⟩ hs
    cases hs with
    | @mk a b s w hP =>
      have hsim := sim_step (s := s) (hA a (hx a (by simp))) (hA b (hx b (by simp))) hP
      show TransGen stepC (ctsh S P, (phiW S P (a :: b :: s), 0)) (ctsh S P, (phiW S P (s ++ w), 0))
      generalize (phiW S P (a :: b :: s), 0) = u at hsim ⊢
      generalize (phiW S P (s ++ w), 0) = v at hsim ⊢
      induction hsim with
      | single h => exact .single ⟨rfl, h⟩
      | tail _ h ih => exact ih.tail ⟨rfl, h⟩
  halt := by
    rintro x ⟨hx, hJx⟩ hh
    refine ⟨enc S P x, ReflTransGen.refl, ?_, dec_enc fun y hy => hA y (hx y hy)⟩
    refine ⟨by simp [enc, ctsh_k], ?_⟩
    simp only [enc]
    match x, hh, hJs x hJx with
    | [], _, _ => exact .inr rfl
    | [a], _, hns =>
      cases hP : P a with
      | none => exact .inl ⟨bin S a ++ [], by simp [phiW, phi, hP], trivial⟩
      | some v => exact absurd ⟨a, v, rfl, hP⟩ hns
    | a :: b :: s, hh, _ =>
      exact .inl ⟨bin S a ++ phiW S P (b :: s), by simp [phiW, phi, show P a = none from hh], trivial⟩
  detY := stepC_det
  stuckY := haltC_stuck

theorem exactSim (hWF : ∀ a < S, ∀ w, P a = some w → AllLt S w)
    (J : List ℕ → Prop) (hJ : ∀ x x', J x → Step P x x' → J x')
    (hJs : ∀ x, J x → ¬ Short P x) :
    ExactSim (fun x => AllLt S x ∧ J x) (Step P) (Halt P) stepC haltC (enc S P) dec :=
  exactSim_mem (· < S) (fun _ h => h) hWF J hJ hJs

theorem exactSim_noShort (hWF : ∀ a < S, ∀ w, P a = some w → AllLt S w) :
    ExactSim (fun x => AllLt S x ∧ NoShort P x) (Step P) (Halt P) stepC haltC (enc S P) dec :=
  exactSim hWF (NoShort P) (fun _ _ h hs => h.step hs) (fun _ h => h.not_short)

end URTM.Univ.TagToCTSH

namespace URTM.Univ.Fin
open URTM URTM.Spec URTM.Univ.L0 URTM.Univ.L1 Relation
open URTM.Univ.TRM (Op Cfg)

def Qm (T : List Quint) : ℕ := lmax (states T)

def Inv1 (T : List Quint) (z : Code) : Prop := Inv T z ∧ z.1 ≤ Qm T

theorem q_le_Qm {T : List Quint} {r : Quint} (hr : r ∈ T) : r.q ≤ Qm T :=
  le_lmax (by simp only [states, List.mem_flatMap]; exact ⟨r, hr, by simp⟩)

theorem cstep_state {T : List Quint} {z z' : Code} (h : CStep T z z') (hz : z.1 ≤ Qm T) :
    z'.1 ≤ Qm T := by
  unfold CStep cstep at h
  split_ifs at h with hn
  · cases hs : zstep T z with
    | none => rw [hs] at h; cases h
    | some z'' =>
      rw [hs] at h; cases h
      unfold zstep at hs
      cases hl : look T z.1 (z.2.2.headD 0) with
      | none => rw [hl] at hs; cases hs
      | some o =>
        rw [hl] at hs; cases hs
        obtain ⟨r, hr, -, -, rfl⟩ := look_some hl
        have e : (mv (rhs r) z).1 = r.q := by unfold mv; split_ifs <;> rfl
        unfold L0.norm; simp only [e]
        exact q_le_Qm hr
  · cases h; exact hz

theorem sim1 (T : List Quint) :
    ExactSim (Inv1 T) (CStep T) (CHalt T) (TRM.Step (prog T)) (TRM.Halt (prog T)) (enc T) dec :=
  (sim T).restrict (Inv1 T) (fun _ h => h.1)
    (fun z z' h hs => ⟨(sim T).inv_step z z' h.1 hs, cstep_state hs h.2⟩)

theorem hin1 (n : ℕ) (a : Code) (h : IsIDOf (tm n) (toID 0 a)) :
    Inv1 (tbl n) a ∧ RunSim (Spec.Step (tm n)) (Halted (tm n)) (CStep (tbl n)) (CHalt (tbl n))
      (fun β z => toID β.pos z = β) (toID 0 a) a := by
  obtain ⟨hi, hr⟩ := hin n a h
  refine ⟨⟨hi, ?_⟩, hr⟩
  obtain ⟨he, -⟩ := tm_eq_tbl (tm_ne_nil_of_isIDOf h)
  have hs : a.1 ∈ states (tm n) := h.2.1
  rw [he] at hs
  exact le_lmax hs

def Good (T : List Quint) (i : ℕ) : Prop :=
  (∃ m q j acc, m ≤ 1 ∧ q ≤ Qm T ∧ j ≤ width T ∧ acc < 2 ^ j ∧ i = lRd m q j acc) ∨
  (∃ r v k m q, r ≤ 2 ∧ v < 2 ^ width T ∧ k ≤ width T ∧ m ≤ 1 ∧ q ≤ Qm T ∧
      i = lPush r v k (lRd m q 0 0)) ∨
  (∃ q, q ≤ Qm T ∧ (i = lNrm q ∨ i = lNrm' q))

def targets : Op → List ℕ
  | .dbl1 _ j => [j]
  | .dbl2 _ j => [j]
  | .half1 j₀ j₁ => [j₀, j₁]
  | .half2 j₀ j₁ => [j₀, j₁]

theorem exec_mem_targets (op : Op) (X Y : ℕ) : (op.exec X Y).1 ∈ targets op := by
  cases op <;> simp only [Op.exec, targets] <;> (try split_ifs) <;> simp

theorem good_rd0 {T : List Quint} {m q : ℕ} (hm : m ≤ 1) (hq : q ≤ Qm T) :
    Good T (lRd m q 0 0) :=
  .inl ⟨m, q, 0, 0, hm, hq, Nat.zero_le _, by simp, rfl⟩

theorem targets_pushOp (r v k c : ℕ) :
    targets (pushOp r v k c) = [if k ≤ 1 then c else lPush r v (k - 1) c] := by
  unfold pushOp; split_ifs <;> rfl

theorem good_pushOp {T : List Quint} {r v k m q : ℕ} (hr : r ≤ 2) (hv : v < 2 ^ width T)
    (hk : k ≤ width T) (hm : m ≤ 1) (hq : q ≤ Qm T) :
    ∀ j ∈ targets (pushOp r v k (lRd m q 0 0)), Good T j := by
  intro j hj
  rw [targets_pushOp, List.mem_singleton] at hj
  subst hj
  split_ifs
  · exact good_rd0 hm hq
  · exact .inr (.inl ⟨r, v, k - 1, m, q, hr, hv, by omega, hm, hq, rfl⟩)

theorem good_closed {T : List Quint} {i : ℕ} {op : Op} (hi : Good T i) (hp : prog T i = some op) :
    ∀ j ∈ targets op, Good T j := by
  unfold prog at hp
  rcases hi with ⟨m, q, j, acc, hm, hq, hj, hacc, rfl⟩ |
    ⟨r, v, k, m, q, hr, hv, hk, hm, hq, rfl⟩ | ⟨q, hq, rfl | rfl⟩
  · have hacc1 : acc < 2 ^ (j + 1) := by rw [pow_succ]; omega
    have hacc2 : acc + 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
    rcases Nat.lt_or_ge j (width T) with hjw | hjw
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [progW_rd0_lt hjw] at hp
        cases hp
        intro j' hj'
        simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl
        · exact .inl ⟨0, q, j + 1, acc, le_rfl.trans (Nat.zero_le _), hq, hjw, hacc1, rfl⟩
        · exact .inl ⟨0, q, j + 1, acc + 2 ^ j, Nat.zero_le _, hq, hjw, hacc2, rfl⟩
      · rw [progW_rd1_lt hjw] at hp
        cases hp
        intro j' hj'
        simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl
        · exact .inl ⟨1, q, j + 1, acc, le_rfl, hq, hjw, hacc1, rfl⟩
        · exact .inl ⟨1, q, j + 1, acc + 2 ^ j, le_rfl, hq, hjw, hacc2, rfl⟩
    · obtain rfl : j = width T := le_antisymm hj hjw
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [progW_rd0_w] at hp
        cases hl : look T q acc with
        | none => rw [hl] at hp; cases hp
        | some o =>
          rw [hl] at hp
          cases hp
          obtain ⟨r, hr, -, -, rfl⟩ := look_some hl
          have ht : r.t < 2 ^ width T := lt_width (mem_symbols hr)
          have hq' := q_le_Qm hr
          cases hd : r.d
          · simp [act, rhs, dnum, hd]
            exact good_pushOp (by norm_num) ht le_rfl le_rfl hq'
          · simp [act, rhs, dnum, hd]
            exact good_pushOp (by norm_num) ht le_rfl (Nat.zero_le _) hq'
          · simp [act, rhs, dnum, hd]
            exact good_pushOp (by norm_num) ht le_rfl (Nat.zero_le _) hq'
      · rw [progW_rd1_w] at hp
        cases hp
        exact good_pushOp (by norm_num) hacc le_rfl (Nat.zero_le _) hq
  · rw [progW_push] at hp
    cases hp
    exact good_pushOp hr hv hk hm hq
  · rw [progW_nrm] at hp
    cases hp
    intro j hj
    simp only [targets, List.mem_singleton] at hj
    subst hj
    exact .inr (.inr ⟨q, hq, .inr rfl⟩)
  · rw [progW_nrm'] at hp
    cases hp
    intro j hj
    simp only [targets, List.mem_cons, List.not_mem_nil, or_false, or_self] at hj
    subst hj
    exact good_rd0 (Nat.zero_le _) hq

theorem pair_le_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a' b := by
    rcases ha.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_left b h).le
    · exact le_rfl
  have h2 : Nat.pair a' b ≤ Nat.pair a' b' := by
    rcases hb.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_right a' h).le
    · exact le_rfl
  exact h1.trans h2

def Kb (T : List Quint) : ℕ := Qm T + 2 ^ width T + 3

def Rb (K : ℕ) : ℕ := Nat.pair K (Nat.pair K (Nat.pair K (Nat.pair K K)))

def Nb (T : List Quint) : ℕ :=
  Nat.pair (Kb T) (Nat.pair (Kb T) (Nat.pair (Kb T) (Nat.pair (Kb T) (Rb (Kb T))))) + 1

theorem rd_le {T : List Quint} {m q j acc : ℕ} (hm : m ≤ 1) (hq : q ≤ Qm T) (hj : j ≤ width T)
    (hacc : acc < 2 ^ j) : lRd m q j acc ≤ Rb (Kb T) := by
  have hw : width T < 2 ^ width T := Nat.lt_two_pow_self
  have hpj : 2 ^ j ≤ 2 ^ width T := Nat.pow_le_pow_right (by norm_num) hj
  unfold lRd Rb Kb
  exact pair_le_pair (Nat.zero_le _) (pair_le_pair (by omega)
    (pair_le_pair (by omega) (pair_le_pair (by omega) (by omega))))

theorem good_lt {T : List Quint} {i : ℕ} (hi : Good T i) : i < Nb T := by
  have hw : width T < 2 ^ width T := Nat.lt_two_pow_self
  have hKR : Kb T ≤ Rb (Kb T) := Nat.left_le_pair _ _
  have hbig : Rb (Kb T) ≤
      Nat.pair (Kb T) (Nat.pair (Kb T) (Nat.pair (Kb T) (Nat.pair (Kb T) (Rb (Kb T))))) :=
    pair_le_pair le_rfl (pair_le_pair le_rfl (pair_le_pair le_rfl (pair_le_pair le_rfl hKR)))
  unfold Nb
  apply Nat.lt_succ_of_le
  rcases hi with ⟨m, q, j, acc, hm, hq, hj, hacc, rfl⟩ |
    ⟨r, v, k, m, q, hr, hv, hk, hm, hq, rfl⟩ | ⟨q, hq, rfl | rfl⟩
  · exact (rd_le hm hq hj hacc).trans hbig
  · unfold lPush
    have hc := rd_le (T := T) (j := 0) (acc := 0) hm hq (Nat.zero_le _) (by simp)
    exact pair_le_pair (by unfold Kb; omega) (pair_le_pair (by unfold Kb; omega)
      (pair_le_pair (by unfold Kb; omega) (pair_le_pair (by unfold Kb; omega) hc)))
  · unfold lNrm
    exact pair_le_pair (by unfold Kb; omega)
      ((show q ≤ Kb T by unfold Kb; omega).trans (Nat.left_le_pair _ _))
  · unfold lNrm'
    exact pair_le_pair (by unfold Kb; omega)
      ((show q ≤ Kb T by unfold Kb; omega).trans (Nat.left_le_pair _ _))

theorem sim2 (T : List Quint) :
    ExactSim (fun c : Cfg => Good T c.1) (TRM.Step (prog T)) (TRM.Halt (prog T))
      (Tag.Step (TRMToTag.tagP (prog T))) (Tag.Halt (TRMToTag.tagP (prog T)))
      TRMToTag.enc TRMToTag.dec :=
  (TRMToTag.exactSim (prog T)).restrict _ (fun _ _ => trivial) (fun c c' hc hs => by
    obtain ⟨i, X, Y⟩ := c
    obtain ⟨op, hp, rfl⟩ := TRM.step_iff.mp hs
    exact good_closed hc hp _ (exec_mem_targets op X Y))

theorem enc1_good {T : List Quint} {z : Code} (h : Inv1 T z) : Good T (enc T z).1 := by
  unfold enc
  split_ifs
  · exact good_rd0 (Nat.zero_le _) h.2
  · exact .inr (.inr ⟨z.1, h.2, .inl rfl⟩)

def Alph (T : List Quint) (y : ℕ) : Prop := y < 3 ∨ Good T ((y - 3) / 18)

def Sb (T : List Quint) : ℕ := 3 + 18 * Nb T

theorem alph_lt {T : List Quint} {y : ℕ} (h : Alph T y) : y < Sb T := by
  unfold Sb
  rcases h with h | h
  · omega
  · have := good_lt h; omega

theorem mem_rp_iff {a b y n : ℕ} : y ∈ Tag2.rp n a b ↔ 0 < n ∧ (y = a ∨ y = b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Tag2.rp_succ]
    simp only [List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨-, h⟩)
      · exact ⟨by omega, .inl h⟩
      · exact ⟨by omega, .inr h⟩
      · exact ⟨by omega, h⟩
    · rintro ⟨-, h | h⟩
      · exact .inl h
      · exact .inr (.inl h)

theorem prodOf_mem {i : ℕ} {op : Op} {κ : ℕ} {w : List ℕ} (h : TRMToTag.prodOf i op κ = some w)
    {y : ℕ} (hy : y ∈ w) : y < 3 ∨ (y - 3) / 18 = i ∨ (y - 3) / 18 ∈ targets op := by
  cases op <;> simp only [TRMToTag.prodOf] at h <;> split at h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [targets, TRMToTag.sym, TRMToTag.xS, TRMToTag.yS, TRMToTag.zS, List.mem_cons,
      List.not_mem_nil, mem_rp_iff, or_false, List.cons_append,
      List.nil_append] at hy ⊢ <;>
    omega

theorem alph_closed {T : List Quint} {a : ℕ} {w : List ℕ} (ha : Alph T a)
    (hP : TRMToTag.tagP (prog T) a = some w) : ∀ y ∈ w, Alph T y := by
  intro y hy
  unfold TRMToTag.tagP at hP
  split_ifs at hP with h3
  have hG : Good T ((a - 3) / 18) := ha.resolve_left h3
  cases hp : prog T ((a - 3) / 18) with
  | none => rw [hp] at hP; cases hP
  | some op =>
    rw [hp, Option.bind_some] at hP
    rcases prodOf_mem hP hy with h | h | h
    · exact .inl h
    · exact .inr (h ▸ hG)
    · exact .inr (good_closed hG hp _ h)

theorem enc_alph {T : List Quint} {c : Cfg} (hc : Good T c.1) :
    ∀ y ∈ TRMToTag.enc c, Alph T y := by
  obtain ⟨i, X, Y⟩ := c
  intro y hy
  simp only [TRMToTag.enc, TRMToTag.W, TRMToTag.sym, TRMToTag.xS, List.mem_cons,
    List.mem_append, mem_rp_iff] at hy
  have : y < 3 ∨ (y - 3) / 18 = i := by omega
  rcases this with h | h
  · exact .inl h
  · exact .inr (h ▸ hc)

theorem sim3 (T : List Quint) :
    ExactSim (fun x => (∀ y ∈ x, Alph T y) ∧ Tag.NoShort (TRMToTag.tagP (prog T)) x)
      (Tag.Step (TRMToTag.tagP (prog T))) (Tag.Halt (TRMToTag.tagP (prog T)))
      TagToCTSH.stepC TagToCTSH.haltC (TagToCTSH.enc (Sb T) (TRMToTag.tagP (prog T)))
      TagToCTSH.dec :=
  TagToCTSH.exactSim_mem (Alph T) (fun _ h => alph_lt h) (fun _ ha _ hP => alph_closed ha hP)
    (Tag.NoShort _) (fun _ _ h hs => h.step hs) (fun _ h => h.not_short)

def encMid (T : List Quint) : Code → TagToCTSH.CID :=
  TagToCTSH.enc (Sb T) (TRMToTag.tagP (prog T)) ∘ (TRMToTag.enc ∘ enc T)

def decM (y : TagToCTSH.CID) : Option Code :=
  (TagToCTSH.dec y).bind fun x => (TRMToTag.dec x).bind dec

theorem mid (T : List Quint) :
    ExactSim (Inv1 T) (CStep T) (CHalt T) TagToCTSH.stepC TagToCTSH.haltC (encMid T) decM :=
  ((sim1 T).trans (sim2 T) (fun _ h => enc1_good h)).trans (sim3 T) (fun z h =>
    ⟨enc_alph (enc1_good h), fun y hy ⟨a, _, hya, _⟩ =>
      TRMToTag.reach_not_short (prog T) (enc T z) y hy a hya⟩)

end URTM.Univ.Fin

namespace URTM.Univ.KToSpec
open URTM URTM.KState Relation

variable {Q P S : Type}

structure Numbering (Q P S : Type) where
  st : Tgt Q P → ℕ
  sym : S → ℕ
  st_inj : Function.Injective st
  sym_inj : Function.Injective sym

variable (N : Numbering Q P S)

def numRule (r : Rule Q P S) : Quint :=
  ⟨N.st (.go r.p), N.sym r.s, N.sym r.t, r.d, N.st r.q⟩

def numT (T : Machine Q P S) : List Quint := T.map (numRule N)

def numCfg (δ : ℤ) (c : Cfg Q P S) : Spec.ID :=
  ⟨N.st c.st, c.pos - δ, fun x => N.sym (c.tape (x + δ))⟩

theorem shift_eq_mv (d : Dir) : Spec.shift d = mv d := by cases d <;> rfl

theorem apply_numRule (δ : ℤ) (r : Rule Q P S) (c : Cfg Q P S) :
    Spec.apply (numRule N r) (numCfg N δ c) = numCfg N δ (fire r c) := by
  simp only [Spec.apply, numRule, numCfg, fire, shift_eq_mv]
  congr 1
  · omega
  · funext x
    simp only [Function.update, upd, eq_rec_constant, dite_eq_ite]
    by_cases h : x = c.pos - δ
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

variable {N}

theorem step_numCfg (T : Machine Q P S) (δ : ℤ) (c : Cfg Q P S) (γ : Spec.ID) :
    Spec.Step (numT N T) (numCfg N δ c) γ ↔ ∃ c', Step T c c' ∧ γ = numCfg N δ c' := by
  constructor
  · rintro ⟨r', hr', ⟨hp, hs⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    simp only [numRule, numCfg, sub_add_cancel] at hp hs
    refine ⟨fire r c, ⟨r, hr, (N.st_inj hp).symm, (N.sym_inj hs).symm, rfl⟩, ?_⟩
    exact apply_numRule N δ r c
  · rintro ⟨c', ⟨r, hr, hst, hs, rfl⟩, rfl⟩
    refine ⟨numRule N r, List.mem_map.mpr ⟨r, hr, rfl⟩, ⟨?_, ?_⟩, (apply_numRule N δ r c).symm⟩
    · simp [numRule, numCfg, hst]
    · simp [numRule, numCfg, hs]

theorem spec_halted_iff (U : List Quint) (γ : Spec.ID) :
    Spec.Halted U γ ↔ ∀ γ', ¬ Spec.Step U γ γ' := by
  constructor
  · rintro h γ' ⟨r, hr, ha, -⟩
    exact h r hr ha
  · intro h r hr ha
    exact h _ ⟨r, hr, ha, rfl⟩

theorem halted_numCfg (T : Machine Q P S) (δ : ℤ) (c : Cfg Q P S) :
    Spec.Halted (numT N T) (numCfg N δ c) ↔ Halted T c := by
  rw [spec_halted_iff]
  constructor
  · intro h c' hc
    exact h _ ((step_numCfg T δ c _).mpr ⟨c', hc, rfl⟩)
  · intro h γ hγ
    obtain ⟨c', hc, -⟩ := (step_numCfg T δ c γ).mp hγ
    exact h c' hc

theorem reach_numCfg {T : Machine Q P S} {δ : ℤ} {c : Cfg Q P S} {γ : Spec.ID}
    (h : ReflTransGen (Spec.Step (numT N T)) (numCfg N δ c) γ) :
    ∃ n c', StepN T n c c' ∧ γ = numCfg N δ c' := by
  induction h with
  | refl => exact ⟨0, c, .refl c, rfl⟩
  | tail _ hst ih =>
    obtain ⟨n, c', hn, rfl⟩ := ih
    obtain ⟨c'', hc'', rfl⟩ := (step_numCfg T δ c' _).mp hst
    exact ⟨n + 1, c'', hn.trans (StepN.single hc''), rfl⟩

theorem numCfg_reach {T : Machine Q P S} {δ : ℤ} {n : ℕ} {c c' : Cfg Q P S}
    (h : StepN T n c c') : ReflTransGen (Spec.Step (numT N T)) (numCfg N δ c) (numCfg N δ c') := by
  induction h with
  | refl => exact .refl
  | cons hs _ ih => exact .head ((step_numCfg T δ _ _).mpr ⟨_, hs, rfl⟩) ih

theorem haltsAt_numCfg_iff (T : Machine Q P S) (δ : ℤ) (c : Cfg Q P S) (γ : Spec.ID) :
    Spec.HaltsAt (numT N T) (numCfg N δ c) γ ↔
      ∃ n c', HaltsIn T n c c' ∧ γ = numCfg N δ c' := by
  constructor
  · rintro ⟨hr, hh⟩
    obtain ⟨n, c', hn, rfl⟩ := reach_numCfg hr
    exact ⟨n, c', ⟨hn, (halted_numCfg T δ c').mp hh⟩, rfl⟩
  · rintro ⟨n, c', ⟨hn, hh⟩, rfl⟩
    exact ⟨numCfg_reach hn, (halted_numCfg T δ c').mpr hh⟩

theorem halts_numCfg_iff (T : Machine Q P S) (δ : ℤ) (c : Cfg Q P S) :
    Spec.Halts (numT N T) (numCfg N δ c) ↔ ∃ n c', HaltsIn T n c c' := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨n, c', h, -⟩ := (haltsAt_numCfg_iff T δ c γ).mp hγ
    exact ⟨n, c', h⟩
  · rintro ⟨n, c', h⟩
    exact ⟨_, (haltsAt_numCfg_iff T δ c _).mpr ⟨n, c', h, rfl⟩⟩

def window (s : ℕ) (L : List ℕ) (p : ℕ) : Spec.Code := (s, (L.take p).reverse, L.drop p)

theorem getD_map_zero {α : Type} (f : α → ℕ) (bk : α) (hbk : f bk = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i bk) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hbk]

theorem numCfg_tp (bk : S) (hbk : N.sym bk = 0) (δ : ℤ) (q : Tgt Q P) (L : List S) (p : ℕ)
    (hp : p ≤ L.length) :
    numCfg N δ ⟨q, p, CTSH.Sim.tp bk L⟩ = Spec.toID ((p : ℤ) - δ) (window (N.st q) (L.map N.sym) p) := by
  simp only [numCfg, Spec.toID, window]
  congr 1
  funext x
  split_ifs with h
  ·
    obtain ⟨j, hj⟩ : ∃ j : ℕ, x + δ = (j : ℤ) := ⟨(x + δ).toNat, by omega⟩
    rw [hj, CTSH.Sim.tp_ofNat, ← List.map_drop, getD_map_zero N.sym bk hbk]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega
  · rw [← List.map_take, ← List.map_reverse, getD_map_zero N.sym bk hbk]
    congr 1
    rcases lt_or_ge (x + δ) 0 with hneg | hnn
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, x + δ = Int.negSucc k := ⟨(-(x + δ) - 1).toNat, by omega⟩
      rw [hk]
      simp only [CTSH.Sim.tp, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, x + δ = (j : ℤ) := ⟨(x + δ).toNat, by omega⟩
      rw [hj, CTSH.Sim.tp_ofNat]
      have hjp : j < p := by omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left hp, List.getElem?_take]
      rw [if_pos (by omega)]
      congr 2
      omega

theorem toID_finite (p : ℤ) (z : Spec.Code) : (Spec.toID p z).Finite := by
  apply (Set.finite_Icc (p - z.2.1.length) (p + z.2.2.length)).subset
  intro x hx
  simp only [Set.mem_setOf_eq, Spec.toID] at hx
  simp only [Set.mem_Icc]
  split_ifs at hx with h
  · refine ⟨by omega, ?_⟩
    by_contra hc
    exact hx (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
  · refine ⟨?_, by omega⟩
    by_contra hc
    exact hx (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)

theorem isIDOf_toID (U : List Quint) (p : ℤ) (z : Spec.Code) (hst : z.1 ∈ Spec.states U)
    (hsym : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ Spec.symbols U) : Spec.IsIDOf U (Spec.toID p z) := by
  refine ⟨toID_finite p z, hst, fun x => ?_⟩
  simp only [Spec.toID]
  have key : ∀ (l : List ℕ) (i : ℕ), (∀ a ∈ l, a = 0 ∨ a ∈ Spec.symbols U) →
      l.getD i 0 = 0 ∨ l.getD i 0 ∈ Spec.symbols U := by
    intro l i hl
    rw [List.getD_eq_getElem?_getD]
    cases h : l[i]? with
    | none => exact .inl rfl
    | some a => exact hl a (List.mem_of_getElem? h)
  split_ifs
  · exact key _ _ fun a ha => hsym a (List.mem_append_right _ ha)
  · exact key _ _ fun a ha => hsym a (List.mem_append_left _ ha)

end URTM.Univ.KToSpec

namespace URTM.Univ.NumGen
open URTM URTM.Univ.KToSpec URTM.KState

section Num
variable {Q P S : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq S]

def stOf (qs : List Q) (ps : List P) : Tgt Q P → ℕ
  | .go q => qs.idxOf q
  | .halt h => qs.length + ps.idxOf h

theorem stOf_inj (qs : List Q) (ps : List P) (hq : ∀ q, q ∈ qs) (hp : ∀ p, p ∈ ps) :
    Function.Injective (stOf qs ps) := by
  intro a b h
  cases a with
  | go a =>
    cases b with
    | go b => simp only [stOf] at h; rw [(List.idxOf_inj (hq a)).mp h]
    | halt b =>
      simp only [stOf] at h
      have := List.idxOf_lt_length_iff.mpr (hq a)
      omega
  | halt a =>
    cases b with
    | go b =>
      simp only [stOf] at h
      have := List.idxOf_lt_length_iff.mpr (hq b)
      omega
    | halt b =>
      simp only [stOf] at h
      have h' : ps.idxOf a = ps.idxOf b := by omega
      rw [(List.idxOf_inj (hp a)).mp h']

def numOf (qs : List Q) (ps : List P) (ss : List S) (hq : ∀ q, q ∈ qs) (hp : ∀ p, p ∈ ps)
    (hs : ∀ s, s ∈ ss) : Numbering Q P S :=
  ⟨stOf qs ps, fun s => ss.idxOf s, stOf_inj qs ps hq hp,
    fun a _ h => (List.idxOf_inj (hs a)).mp h⟩

end Num
end URTM.Univ.NumGen

namespace URTM.Univ.U10_8
open URTM.CTSH Relation

def loN : Ch → ℕ
  | .Y => 1
  | .N => 2

theorem cstepN_of_rtg {C : CTSH} {s f : CTSH.ID} (h : ReflTransGen (CStep C) s f) :
    ∃ n, CStepN C n s f := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .cons h hn⟩

theorem rtg_of_cstepN {C : CTSH} {n : ℕ} {s f : CTSH.ID} (h : CStepN C n s f) :
    ReflTransGen (CStep C) s f := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact .head h ih

end URTM.Univ.U10_8

namespace URTM.Univ.ReadGen
open URTM

theorem getD_map_range (f : ℕ → ℕ) (n t : ℕ) :
    ((List.range n).map f).getD t 0 = if t < n then f t else 0 := by
  split
  · rename_i h
    simp [List.getD_eq_getElem?_getD, h]
  · rename_i h
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem ID_ext {a b : Spec.ID} (h1 : a.st = b.st) (h2 : a.pos = b.pos)
    (h3 : ∀ x, a.tape x = b.tape x) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3
  subst h1 h2
  rw [show _ = _ from funext h3]

end URTM.Univ.ReadGen

namespace URTM.Univ.U32_3
open URTM URTM.CTSH URTM.Gen.K32_3 URTM.Univ.KToSpec URTM.Univ.NumGen
open URTM.Univ.U10_8 (loN)
open URTM.CTSH.U32_3 (nm32 encC32 E blk Hi Lo RA tapeList p2 lo)

def num : Numbering St Ps Sy :=
  numOf qs [.h0, .h1] ss hQ (by intro p; cases p <;> decide) hS

def p2r : Ch → List ℕ
  | .Y => [1, 1]
  | .N => [1, 2]

def encList (C : CTSH) (w : List Ch) : Spec.Code :=
  (0, 0 :: 0 :: 2 :: C.flatMap (fun u => 2 :: 2 :: u.flatMap p2r) ++ [0], w.map loN)

theorem sym_lo (c : Ch) : num.sym (lo nm32 c) = loN c := by cases c <;> rfl

theorem map_lo (u : List Ch) : (u.map (lo nm32)).map num.sym = u.map loN := by
  rw [List.map_map]
  exact List.map_congr_left fun c _ => sym_lo c

theorem p2_rev (c : Ch) : ((p2 nm32 c).map num.sym).reverse = p2r c := by cases c <;> rfl

theorem E_append (a b : List Ch) : E nm32 (a ++ b) = E nm32 a ++ E nm32 b := by
  simp [E]

theorem E_rev (u : List Ch) : ((E nm32 u.reverse).map num.sym).reverse = u.flatMap p2r := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [List.reverse_cons, E_append, List.map_append, List.reverse_append, ih]
    have : E nm32 [c] = p2 nm32 c := by simp [E]
    rw [this, p2_rev]
    rfl

theorem Hi_zero_rev (C : CTSH) :
    ((Hi nm32 C 0).map num.sym).reverse = C.flatMap (fun u => 2 :: 2 :: u.flatMap p2r) := by
  induction C with
  | nil => rfl
  | cons u C ih =>
    have : Hi nm32 (u :: C) 0 = Hi nm32 C 0 ++ blk nm32 u := by simp [Hi]
    rw [this, List.map_append, List.reverse_append, ih]
    simp only [blk, List.map_append, List.reverse_append, E_rev, List.flatMap_cons]
    rfl

theorem RA_zero (C : CTSH) : RA nm32 C 0 = Hi nm32 C 0 ++ [Sy.s2, Sy.s0] := by
  simp [RA, prod, E, Lo, nm32]

def δ (C : CTSH) : ℤ := ((RA nm32 C 0).length + 2 : ℕ)

theorem encList_eq (C : CTSH) (w : List Ch) :
    Spec.toID 0 (encList C w) = numCfg num (δ C) (encC32 C w) := by
  have e : encC32 C w = ⟨.go .q0, (((RA nm32 C 0).length + 2 : ℕ) : ℤ),
      Sim.tp .s0 (Sy.s0 :: RA nm32 C 0 ++ Sy.s0 :: w.map (lo nm32))⟩ := by
    simp [encC32, URTM.CTSH.U32_3.encC, URTM.CTSH.U32_3.rep, tapeList, nm32]
  have hL : Sy.s0 :: RA nm32 C 0 ++ Sy.s0 :: w.map (lo nm32) =
      (Sy.s0 :: RA nm32 C 0 ++ [Sy.s0]) ++ w.map (lo nm32) := by simp
  have hp : (RA nm32 C 0).length + 2 =
      ((Sy.s0 :: RA nm32 C 0 ++ [Sy.s0]).map num.sym).length := by simp
  rw [e, numCfg_tp (N := num) Sy.s0 rfl _ _ _ _ (by simp), δ, sub_self]
  congr 1
  simp only [window]
  rw [hL, List.map_append, List.take_left' hp.symm, List.drop_left' hp.symm]
  simp only [encList, RA_zero, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, Hi_zero_rev, map_lo]
  rfl

end URTM.Univ.U32_3

namespace URTM.Univ.U3_600
open URTM URTM.CTSH URTM.Gen.K32_3 URTM.Gen.T3_600 URTM.Univ.KToSpec URTM.Univ.ReadGen
open URTM.KState (Tgt Cfg Machine)
open URTM.Conv3Base (flipC)
open URTM.Conv1W (VSt VSym)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt)
open URTM.CTSH.U3_600 (E600 a0 n0 len32 q0_minus len32_eq T3 T3_det_rev)
open URTM.CTSH.U32_3 (nm32 encC32)
open URTM.Univ.U10_8 (loN)

abbrev sN (s : Sy) : ℕ := U32_3.num.sym s
abbrev qN (q : St) : ℕ := U32_3.num.st (.go q)

theorem sN_lt (s : Sy) : sN s < 3 := by cases s <;> decide
theorem qN_lt (q : St) : qN q < 32 := by cases q <;> decide
theorem sN_inj {a b : Sy} (h : sN a = sN b) : a = b := U32_3.num.sym_inj h
theorem qN_inj {a b : St} (h : qN a = qN b) : a = b := Tgt.go.inj (U32_3.num.st_inj h)

def vN : VSym St Sy → ℕ
  | .bl => 0
  | .pl s => 1 + sN s
  | .mk p s => 4 + 3 * qN p + sN s
  | .mkp p v => 100 + 3 * qN p + sN v

theorem vN_lt (x : VSym St Sy) : vN x < 196 := by
  cases x with
  | bl => simp [vN]
  | pl s => have := sN_lt s; simp only [vN]; omega
  | mk p s => have := sN_lt s; have := qN_lt p; simp only [vN]; omega
  | mkp p v => have := sN_lt v; have := qN_lt p; simp only [vN]; omega

theorem vN_inj : Function.Injective vN := by
  intro a b h
  cases a with
  | bl =>
    cases b with
    | bl => rfl
    | pl s => simp only [vN] at h; omega
    | mk p s => simp only [vN] at h; omega
    | mkp p v => simp only [vN] at h; omega
  | pl s =>
    cases b with
    | bl => simp only [vN] at h; omega
    | pl s' => simp only [vN] at h; rw [sN_inj (a := s) (b := s') (by omega)]
    | mk p s' => have := sN_lt s; simp only [vN] at h; omega
    | mkp p v => have := sN_lt s; simp only [vN] at h; omega
  | mk p s =>
    cases b with
    | bl => simp only [vN] at h; omega
    | pl s' => have := sN_lt s'; simp only [vN] at h; omega
    | mk p' s' =>
      have := sN_lt s; have := sN_lt s'
      simp only [vN] at h
      rw [qN_inj (a := p) (b := p') (by omega), sN_inj (a := s) (b := s') (by omega)]
    | mkp p' v =>
      have := sN_lt s; have := qN_lt p
      simp only [vN] at h; omega
  | mkp p v =>
    cases b with
    | bl => simp only [vN] at h; omega
    | pl s' => have := sN_lt s'; simp only [vN] at h; omega
    | mk p' s' =>
      have := sN_lt s'; have := qN_lt p'
      simp only [vN] at h; omega
    | mkp p' v' =>
      have := sN_lt v; have := sN_lt v'
      simp only [vN] at h
      rw [qN_inj (a := p) (b := p') (by omega), sN_inj (a := v) (b := v') (by omega)]

def cN : CSym (VSym St Sy) → ℕ
  | .pl x => vN x
  | .ct x k => 196 * (k + 1) + vN x

theorem cN_inj : Function.Injective cN := by
  intro a b h
  cases a with
  | pl x =>
    cases b with
    | pl y => simp only [cN] at h; rw [vN_inj h]
    | ct y k => have := vN_lt x; simp only [cN, Nat.mul_succ] at h; omega
  | ct x k =>
    cases b with
    | pl y => have := vN_lt y; simp only [cN, Nat.mul_succ] at h; omega
    | ct y j =>
      have hx := vN_lt x; have hy := vN_lt y
      simp only [cN] at h
      have h1 := congrArg (· / 196) h
      simp only [Nat.mul_add_div (by decide : 0 < 196), Nat.div_eq_of_lt hx,
        Nat.div_eq_of_lt hy] at h1
      have hkj : k = j := by omega
      subst hkj
      rw [vN_inj (by omega : vN x = vN y)]

def stN : Tgt TSt Ps → ℕ
  | .go .L => 0
  | .go .R0 => 1
  | .go .R1 => 2
  | .halt .h0 => 3
  | .halt .h1 => 4

theorem stN_inj : Function.Injective stN := by
  intro a b h
  rcases a with (_ | _ | _) | (_ | _) <;> rcases b with (_ | _ | _) | (_ | _) <;>
    first | rfl | exact absurd h (by decide)

def num : Numbering TSt Ps (CSym (VSym St Sy)) := ⟨stN, cN, stN_inj, cN_inj⟩

theorem numT_det {Q P S : Type} (N : Numbering Q P S) (M : Machine Q P S)
    (h : KState.Deterministic M) : Spec.Deterministic (numT N M) := by
  intro r₁ h₁ r₂ h₂ hp hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h₂
  simp only [numRule] at hp hs
  have hp' : a.p = b.p := Tgt.go.inj (N.st_inj hp)
  have hs' : a.s = b.s := N.sym_inj hs
  by_cases hab : a = b
  · rw [hab]
  · exact absurd hs' (h a ha b hb hab hp')

theorem numT_rev {Q P S : Type} (N : Numbering Q P S) (M : Machine Q P S)
    (h : KState.Reversible M) : Spec.Reversible (numT N M) := by
  intro r₁ h₁ r₂ h₂ hne hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h₂
  have hab : a ≠ b := fun e => hne (by rw [e])
  simp only [numRule] at hq ⊢
  obtain ⟨hd, ht⟩ := h a ha b hb hab (N.st_inj hq)
  exact ⟨hd, fun e => ht (N.sym_inj e)⟩

def enc3 (z : Spec.Code) : Spec.Code :=
  (0, (List.range (z.2.1.length + z.2.2.length + 3)).map (fun t =>
        if t = z.2.2.length + 1 then 4 + z.2.2.getD 0 0
        else 1 + (if t ≤ z.2.2.length then z.2.2.getD (z.2.2.length + 1 - t) 0
                  else z.2.1.getD (t - z.2.2.length - 2) 0)), [])

def encList (C : CTSH) (w : List Ch) : Spec.Code := enc3 (U32_3.encList C w)

theorem qN_q0 : qN St.q0 = 0 := by decide

theorem E600_eq (C : CTSH) (w : List Ch) :
    E600 C w = ⟨.go .L, 0, fun i => .pl (Conv1W.packV TR (a0 C w) (n0 C w) St.q0
      (-(encC32 C w).pos) (fun j => (encC32 C w).tape (-j)) (-i))⟩ := by
  have hst : (encC32 C w).st = .go St.q0 := rfl
  simp only [E600, Conv3S.encM, Conv3S.enc, Conv1W.Wc, flipC, hst, Conv1W.encV, Conv3P.enc]
  simp
  rfl

theorem encList_left_length (C : CTSH) (w : List Ch) :
    (U32_3.encList C w).2.1.length = (URTM.CTSH.U32_3.RA nm32 C 0).length + 2 := by
  have h := congrArg List.length (U32_3.Hi_zero_rev C)
  simp only [List.length_reverse, List.length_map] at h
  simp [U32_3.encList, U32_3.RA_zero, ← h]

theorem encList_right_length (C : CTSH) (w : List Ch) :
    (U32_3.encList C w).2.2.length = w.length := by
  simp [U32_3.encList]

theorem enc32_tape (C : CTSH) (w : List Ch) (y : ℤ) :
    sN ((encC32 C w).tape (y + (encC32 C w).pos)) = (Spec.toID 0 (U32_3.encList C w)).tape y := by
  have h := congrFun (congrArg Spec.ID.tape (U32_3.encList_eq C w)) y
  have hp : (encC32 C w).pos = U32_3.δ C := by
    have := congrArg Spec.ID.pos (U32_3.encList_eq C w)
    simp only [Spec.toID, numCfg] at this
    omega
  rw [h, hp]
  rfl

theorem enc32_pos (C : CTSH) (w : List Ch) :
    (encC32 C w).pos = (((U32_3.encList C w).2.1.length : ℕ) : ℤ) := by
  have := congrArg Spec.ID.pos (U32_3.encList_eq C w)
  simp only [Spec.toID, numCfg, U32_3.δ] at this
  rw [encList_left_length]
  omega

theorem enc_tape (C : CTSH) (w : List Ch) (j : ℤ) :
    (Spec.toID 0 (encList C w)).tape j =
      vN (Conv1W.packV TR (a0 C w) (n0 C w) St.q0 (-(encC32 C w).pos)
        (fun i => (encC32 C w).tape (-i)) (-j)) := by
  have hp := enc32_pos C w
  have hT := enc32_tape C w
  have hn : n0 C w = (U32_3.encList C w).2.1.length + (U32_3.encList C w).2.2.length + 3 := by
    rw [n0, len32_eq, encList_left_length, encList_right_length]
  have ha : a0 C w = -((((U32_3.encList C w).2.1.length +
      (U32_3.encList C w).2.2.length : ℕ) : ℤ)) - 1 := by
    rw [a0, len32_eq, encList_left_length, encList_right_length]
  simp only [Spec.toID] at hT
  simp only [Spec.toID, encList, enc3]
  generalize (U32_3.encList C w).2.1 = l at *
  generalize (U32_3.encList C w).2.2 = r at *
  by_cases hj : 0 ≤ j
  · rw [if_pos hj, Conv1W.packV_out (.inl (by omega))]
    simp [vN]
  · rw [if_neg hj]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, -j = (t : ℤ) + 1 := ⟨(-j - 1).toNat, by omega⟩
    have ht' : (0 - 1 - j).toNat = t := by omega
    rw [ht', getD_map_range]
    by_cases htn : t < l.length + r.length + 3
    · rw [if_pos htn, Conv1W.packV_in (by omega) (by rw [hn]; omega)]
      have hy : a0 C w + -j - 1 = (t : ℤ) - ((l.length : ℤ) + r.length) - 1 := by
        rw [ha]; push_cast; omega
      by_cases hm : t = r.length + 1
      · have hc : Conv1W.cell TR St.q0 (-(encC32 C w).pos) (fun i => (encC32 C w).tape (-i))
            (a0 C w + -j - 1) = .mk St.q0 ((encC32 C w).tape (0 + (encC32 C w).pos)) := by
          simp only [Conv1W.cell, Conv1W.mpos_minus q0_minus]
          rw [if_pos (by rw [hy, hp]; omega), Conv1W.mark_minus q0_minus]
          congr 2
          rw [hy, hp]; omega
        rw [hc, if_pos hm]
        simp only [vN, qN_q0]
        rw [hT 0, if_pos (le_refl _)]
        simp
      · have hc : Conv1W.cell TR St.q0 (-(encC32 C w).pos) (fun i => (encC32 C w).tape (-i))
            (a0 C w + -j - 1) =
            .pl ((encC32 C w).tape (((r.length : ℤ) + 1 - t) + (encC32 C w).pos)) := by
          simp only [Conv1W.cell, Conv1W.mpos_minus q0_minus]
          rw [if_neg (by rw [hy, hp]; omega)]
          congr 2
          rw [hy, hp]; omega
        rw [hc, if_neg hm]
        simp only [vN]
        rw [hT]
        by_cases hle : t ≤ r.length
        · rw [if_pos hle, if_pos (by omega)]
          congr 2
          omega
        · rw [if_neg hle, if_neg (by omega)]
          congr 2
          omega
    · rw [if_neg htn, Conv1W.packV_out (.inr (by rw [hn]; omega))]
      simp [vN]

theorem encList_eq (C : CTSH) (w : List Ch) :
    Spec.toID 0 (encList C w) = numCfg num 0 (E600 C w) := by
  rw [E600_eq]
  refine ID_ext rfl (by simp [Spec.toID, numCfg]) fun x => ?_
  rw [enc_tape]
  simp [numCfg, num, cN]

theorem enc32_entries (C : CTSH) (w : List Ch) :
    (∀ a ∈ (U32_3.encList C w).2.1, a ≤ 2) ∧ (∀ a ∈ (U32_3.encList C w).2.2, a ≤ 2) := by
  have hlo : ∀ c : Ch, loN c ≤ 2 := by intro c; cases c <;> decide
  have hp : ∀ c : Ch, ∀ a ∈ U32_3.p2r c, a ≤ 2 := by intro c; cases c <;> decide
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [U32_3.encList, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl | ⟨u, -, rfl | rfl | ⟨c, -, hc⟩⟩) | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact hp c a hc
    · decide
  · simp only [U32_3.encList, List.mem_map] at ha
    obtain ⟨c, -, rfl⟩ := ha
    exact hlo c

theorem getD_le2 (l : List ℕ) (h : ∀ a ∈ l, a ≤ 2) (i : ℕ) : l.getD i 0 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some a => exact h a (List.mem_of_getElem? hi)

theorem encList_entries_le6 (C : CTSH) (w : List Ch) :
    (encList C w).1 = 0 ∧ (∀ a ∈ (encList C w).2.1, a ≤ 6) ∧ (encList C w).2.2 = [] := by
  obtain ⟨hl, hr⟩ := enc32_entries C w
  refine ⟨rfl, fun a ha => ?_, rfl⟩
  simp only [encList, enc3, List.mem_map, List.mem_range] at ha
  obtain ⟨t, -, rfl⟩ := ha
  have h0 := getD_le2 _ hr 0
  have h1 := getD_le2 _ hr ((U32_3.encList C w).2.2.length + 1 - t)
  have h2 := getD_le2 _ hl (t - (U32_3.encList C w).2.2.length - 2)
  split_ifs <;> omega

open Primrec in
theorem enc3_primrec : Primrec enc3 := by
  have l : Primrec fun p : Spec.Code × ℕ => p.1.2.1 := fst.comp (snd.comp fst)
  have r : Primrec fun p : Spec.Code × ℕ => p.1.2.2 := snd.comp (snd.comp fst)
  have t : Primrec fun p : Spec.Code × ℕ => p.2 := snd
  have rl : Primrec fun p : Spec.Code × ℕ => p.1.2.2.length := list_length.comp r
  have G := list_getD (0 : ℕ)
  have hf : Primrec₂ fun (z : Spec.Code) (t : ℕ) =>
      if t = z.2.2.length + 1 then 4 + z.2.2.getD 0 0
      else 1 + (if t ≤ z.2.2.length then z.2.2.getD (z.2.2.length + 1 - t) 0
                else z.2.1.getD (t - z.2.2.length - 2) 0) :=
    (Primrec.ite (Primrec.eq.comp t (succ.comp rl))
      (nat_add.comp (const 4) (G.comp r (const 0)))
      (nat_add.comp (const 1) (Primrec.ite (nat_le.comp t rl)
        (G.comp r (nat_sub.comp (succ.comp rl) t))
        (G.comp l (nat_sub.comp (nat_sub.comp t rl) (const 2)))))).to₂
  exact pair (const 0) (pair (list_map (list_range.comp (nat_add.comp (nat_add.comp
    (list_length.comp (fst.comp snd)) (list_length.comp (snd.comp snd))) (const 3))) hf)
    (const []))

end URTM.Univ.U3_600


namespace OMAPfURTM576

open URTM URTM.Spec URTM.Univ URTM.Univ.L0 URTM.Univ.L1 URTM.Univ.Fin
open URTM.Univ.KToSpec URTM.CTSH Relation Turing StateTransition
open Turing.PartrecToTM2 (Γ' K' Cont' trNormal codeSupp trList trNat trNum)

section TranslateTM0

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]

private theorem getD_zero (l : List ℕ) : l.getD 0 0 = l.headD 0 := (headD_eq_getD l).symm

theorem idxOf_le_len {α : Type} [BEq α] (a : α) : ∀ l : List α, l.idxOf a ≤ l.length
  | [] => Nat.zero_le _
  | b :: l => by
    simp only [List.idxOf_cons]
    cases b == a
    · simp only [cond_false]; exact Nat.succ_le_succ (idxOf_le_len a l)
    · simp only [cond_true]; exact Nat.zero_le _

noncomputable def symL (Γ : Type) [Fintype Γ] : List Γ := (Finset.univ : Finset Γ).toList

noncomputable def symN (a : Γ) : ℕ := if a = default then 0 else (symL Γ).idxOf a + 1

noncomputable def stN (S : Finset Λ) (q : Λ) : ℕ := S.toList.idxOf q

theorem symN_default : symN (default : Γ) = 0 := if_pos rfl

theorem symN_le (a : Γ) : symN a ≤ (symL Γ).length + 1 := by
  unfold symN
  split
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (idxOf_le_len a _)

omit [Inhabited Λ] in
theorem stN_le (S : Finset Λ) (q : Λ) : stN S q ≤ S.toList.length := idxOf_le_len q _

theorem symN_inj {a b : Γ} (h : symN a = symN b) : a = b := by
  unfold symN at h
  by_cases ha : a = default <;> by_cases hb : b = default
  · rw [ha, hb]
  · rw [if_pos ha, if_neg hb] at h; omega
  · rw [if_neg ha, if_pos hb] at h; omega
  · rw [if_neg ha, if_neg hb] at h
    exact (List.idxOf_inj (l := symL Γ) (Finset.mem_toList.mpr (Finset.mem_univ a))).mp (by omega)

omit [Inhabited Λ] in
theorem stN_inj {S : Finset Λ} {q q' : Λ} (hq : q ∈ S) (h : stN S q = stN S q') : q = q' :=
  (List.idxOf_inj (Finset.mem_toList.mpr hq)).mp h

noncomputable def mkQ (S : Finset Λ) (q : Λ) (a : Γ) (o : Λ × TM0.Stmt Γ) : Quint :=
  match o.2 with
  | .move .left => ⟨stN S q, symN a, symN a, .L, stN S o.1⟩
  | .move .right => ⟨stN S q, symN a, symN a, .R, stN S o.1⟩
  | .write b => ⟨stN S q, symN a, symN b, .Z, stN S o.1⟩

omit [Inhabited Λ] in
theorem mkQ_p (S : Finset Λ) (q : Λ) (a : Γ) (o : Λ × TM0.Stmt Γ) : (mkQ S q a o).p = stN S q := by
  obtain ⟨q', st⟩ := o; cases st with
  | move d => cases d <;> rfl
  | write b => rfl

omit [Inhabited Λ] in
theorem mkQ_s (S : Finset Λ) (q : Λ) (a : Γ) (o : Λ × TM0.Stmt Γ) : (mkQ S q a o).s = symN a := by
  obtain ⟨q', st⟩ := o; cases st with
  | move d => cases d <;> rfl
  | write b => rfl

omit [Inhabited Λ] in
theorem mkQ_q (S : Finset Λ) (q : Λ) (a : Γ) (o : Λ × TM0.Stmt Γ) : (mkQ S q a o).q = stN S o.1 := by
  obtain ⟨q', st⟩ := o; cases st with
  | move d => cases d <;> rfl
  | write b => rfl

noncomputable def tblOf (M : TM0.Machine Γ Λ) (S : Finset Λ) : List Quint :=
  S.toList.flatMap fun q => (symL Γ).filterMap fun a => (M q a).map (mkQ S q a)

theorem mem_tblOf {M : TM0.Machine Γ Λ} {S : Finset Λ} {r : Quint} :
    r ∈ tblOf M S ↔ ∃ q ∈ S, ∃ a o, M q a = some o ∧ mkQ S q a o = r := by
  unfold tblOf
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, Finset.mem_toList]
  constructor
  · rintro ⟨q, hq, a, _, o, ho, rfl⟩; exact ⟨q, hq, a, o, ho, rfl⟩
  · rintro ⟨q, hq, a, o, ho, rfl⟩; exact ⟨q, hq, a, by simp [symL], o, ho, rfl⟩

theorem tblOf_det (M : TM0.Machine Γ Λ) (S : Finset Λ) : Spec.Deterministic (tblOf M S) := by
  intro r₁ h₁ r₂ h₂ hp hs
  obtain ⟨q₁, hq₁, a₁, o₁, ho₁, rfl⟩ := mem_tblOf.mp h₁
  obtain ⟨q₂, hq₂, a₂, o₂, ho₂, rfl⟩ := mem_tblOf.mp h₂
  rw [mkQ_p, mkQ_p] at hp
  rw [mkQ_s, mkQ_s] at hs
  obtain rfl := stN_inj hq₁ hp
  obtain rfl := symN_inj hs
  rw [ho₁] at ho₂; cases ho₂; rfl

theorem look_none_of (tbl : List Quint) (P s : ℕ) (h : ∀ r ∈ tbl, ¬ (r.p = P ∧ r.s = s)) :
    L0.look tbl P s = none := by
  induction tbl with
  | nil => rfl
  | cons r tbl ih =>
    unfold L0.look
    rw [if_neg (h r (List.mem_cons_self ..))]
    exact ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

theorem look_unique (tbl : List Quint) (P s : ℕ) (r₀ : Quint) (h₀ : r₀ ∈ tbl)
    (hp : r₀.p = P) (hs : r₀.s = s)
    (h : ∀ r ∈ tbl, r.p = P → r.s = s → r = r₀) : L0.look tbl P s = some (L0.rhs r₀) := by
  induction tbl with
  | nil => simp at h₀
  | cons r tbl ih =>
    unfold L0.look
    by_cases hr : r.p = P ∧ r.s = s
    · rw [if_pos hr, h r (List.mem_cons_self ..) hr.1 hr.2]
    · rw [if_neg hr]
      rcases List.mem_cons.mp h₀ with e | e
      · subst e; exact absurd ⟨hp, hs⟩ hr
      · exact ih e fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

theorem look_tblOf (M : TM0.Machine Γ Λ) (S : Finset Λ) {q : Λ} (hq : q ∈ S) (a : Γ) :
    L0.look (tblOf M S) (stN S q) (symN a) = (M q a).map (fun o => L0.rhs (mkQ S q a o)) := by
  have key : ∀ r ∈ tblOf M S, r.p = stN S q → r.s = symN a →
      ∃ o, M q a = some o ∧ mkQ S q a o = r := by
    intro r hr hp hs
    obtain ⟨q', hq', a', o, ho, rfl⟩ := mem_tblOf.mp hr
    rw [mkQ_p] at hp; rw [mkQ_s] at hs
    obtain rfl := stN_inj hq' hp
    obtain rfl := symN_inj hs
    exact ⟨o, ho, rfl⟩
  cases hM : M q a with
  | none =>
    apply look_none_of
    rintro r hr ⟨hp, hs⟩
    obtain ⟨o, ho, _⟩ := key r hr hp hs
    rw [hM] at ho; exact absurd ho (by simp)
  | some o =>
    apply look_unique _ _ _ _ (mem_tblOf.mpr ⟨q, hq, a, o, hM, rfl⟩) (mkQ_p ..) (mkQ_s ..)
    intro r hr hp hs
    obtain ⟨o', ho', rfl⟩ := key r hr hp hs
    rw [hM] at ho'; cases ho'; rfl

def TRel (S : Finset Λ) (c : TM0.Cfg Γ Λ) (z : Spec.Code) : Prop :=
  c.q ∈ S ∧ z.1 = stN S c.q ∧ z.2.2.headD 0 = symN c.Tape.head ∧
    (∀ i, z.2.2.getD (i + 1) 0 = symN (c.Tape.right.nth i)) ∧
    (∀ i, z.2.1.getD i 0 = symN (c.Tape.left.nth i))

theorem tblOf_respects (M : TM0.Machine Γ Λ) (S : Finset Λ) (hS : TM0.Supports M ↑S) :
    Respects (TM0.step M) (L0.zstep (tblOf M S)) (TRel S) := by
  rintro ⟨q, ⟨a, LT, RT⟩⟩ ⟨st, L, R⟩ ⟨hq, hst, hh, hr, hl⟩
  simp only at hst hh hr hl
  have hz : L0.zstep (tblOf M S) (st, L, R) =
      (M q a).map (fun o => L0.mv (L0.rhs (mkQ S q a o)) (st, L, R)) := by
    unfold L0.zstep; simp only; rw [hst, hh, look_tblOf M S hq, Option.map_map]; rfl
  have hstep : TM0.step M ⟨q, ⟨a, LT, RT⟩⟩ = (M q a).map fun o => ⟨o.1, match o.2 with
      | TM0.Stmt.move d => (Tape.mk a LT RT).move d
      | TM0.Stmt.write b => (Tape.mk a LT RT).write b⟩ := by
    simp only [TM0.step]; congr 1
  cases hM : M q a with
  | none =>
    rw [hstep, hM]; simp only [Option.map_none]; rw [hz, hM]; rfl
  | some o =>
    rw [hstep, hM]; simp only [Option.map_some]
    refine ⟨L0.mv (L0.rhs (mkQ S q a o)) (st, L, R), ?_, Relation.TransGen.single (by rw [hz, hM]; rfl)⟩
    have hq' : o.1 ∈ S := hS.2 (show (o.1, o.2) ∈ M q a by rw [hM]; rfl) hq
    obtain ⟨q', stm⟩ := o
    cases stm with
    | move d =>
      cases d with
      | left =>
        refine ⟨hq', rfl, ?_, ?_, ?_⟩
        · show L.headD 0 = symN LT.head
          rw [← getD_zero, hl 0, ListBlank.nth_zero]
        · intro i
          show (L.headD 0 :: symN a :: R.tail).getD (i + 1) 0 = symN ((RT.cons a).nth i)
          cases i with
          | zero => simp [ListBlank.nth_zero]
          | succ j =>
            rw [List.getD_cons_succ, List.getD_cons_succ, L0.getD_tail, hr j, ListBlank.nth_succ,
              ListBlank.tail_cons]
        · intro i
          show L.tail.getD i 0 = symN (LT.tail.nth i)
          rw [L0.getD_tail, hl (i + 1), ListBlank.nth_succ]
      | right =>
        refine ⟨hq', rfl, ?_, ?_, ?_⟩
        · show R.tail.headD 0 = symN RT.head
          rw [← getD_zero, L0.getD_tail, hr 0, ListBlank.nth_zero]
        · intro i
          show R.tail.getD (i + 1) 0 = symN (RT.tail.nth i)
          rw [L0.getD_tail, hr (i + 1), ListBlank.nth_succ]
        · intro i
          show (symN a :: L).getD i 0 = symN ((LT.cons a).nth i)
          cases i with
          | zero => simp [ListBlank.nth_zero]
          | succ j => rw [List.getD_cons_succ, hl j, ListBlank.nth_succ, ListBlank.tail_cons]
    | write b =>
      refine ⟨hq', rfl, rfl, ?_, hl⟩
      intro i
      show R.tail.getD i 0 = symN (RT.nth i)
      rw [L0.getD_tail, hr i]

theorem getD_map_symN (l : List Γ) : ∀ n, (l.map symN).getD n 0 = symN (l.getI n) := by
  induction l with
  | nil => intro n; simp [symN_default]
  | cons a l ih =>
    intro n; cases n with
    | zero => rfl
    | succ n => simp only [List.map_cons, List.getD_cons_succ, List.getI_cons_succ]; exact ih n

theorem init_rel (S : Finset Λ) (hdef : (default : Λ) ∈ S) (l : List Γ) :
    TRel S (TM0.init l) (stN S default, [], l.map symN) := by
  refine ⟨hdef, rfl, ?_, ?_, ?_⟩
  · show (l.map symN).headD 0 = symN (ListBlank.mk l).head
    rw [← getD_zero, getD_map_symN, ListBlank.head_mk]; cases l <;> rfl
  · intro i
    show (l.map symN).getD (i + 1) 0 = symN ((ListBlank.mk l).tail.nth i)
    rw [getD_map_symN, ← ListBlank.nth_succ, ListBlank.nth_mk]
  · intro i
    show ([] : List ℕ).getD i 0 = symN ((ListBlank.mk ([] : List Γ)).nth i)
    rw [ListBlank.nth_mk]; simp [symN_default]

theorem tm0_eval_iff (M : TM0.Machine Γ Λ) (S : Finset Λ) (hS : TM0.Supports M ↑S) (l : List Γ) :
    (eval (TM0.step M) (TM0.init l)).Dom ↔
      (eval (L0.zstep (tblOf M S)) (stN S default, [], l.map symN)).Dom :=
  (tr_eval_dom (tblOf_respects M S hS) (init_rel S hS.1 l)).symm

end TranslateTM0

theorem exists_univ_code : ∃ U : ToPartrec.Code, ∀ x : ℕ,
    (U.eval [x]).Dom ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  have hp : Partrec fun x : ℕ => (Denumerable.ofNat Nat.Partrec.Code x).eval 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨U, hU⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hp)
  refine ⟨U, fun x => ?_⟩
  have h := hU ⟨[x], rfl⟩
  change U.eval [x] = _ at h
  rw [h]
  simp [List.Vector.head]

noncomputable def UC : ToPartrec.Code := Classical.choose exists_univ_code

theorem UC_spec (x : ℕ) :
    (UC.eval [x]).Dom ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom :=
  Classical.choose_spec exists_univ_code x

instance : Fintype K' :=
  ⟨{K'.main, K'.rev, K'.aux, K'.stack}, by intro x; cases x <;> simp⟩

def ΛU := PartrecToTM2.Λ'

noncomputable instance : Inhabited ΛU := ⟨trNormal UC Cont'.halt⟩

def M2 : ΛU → TM2.Stmt (fun _ : K' => Γ') ΛU (Option Γ') := PartrecToTM2.tr

theorem M2_supports : TM2.Supports M2 (codeSupp UC Cont'.halt) :=
  PartrecToTM2.tr_supports UC Cont'.halt

noncomputable def M1 := TM2to1.tr M2

abbrev Γ₁ := TM2to1.Γ' K' (fun _ : K' => Γ')

instance : DecidableEq Γ₁ := inferInstanceAs (DecidableEq (Bool × (K' → Option Γ')))

noncomputable def M0 := TM1to0.tr M1

abbrev Λ₀ := TM1to0.Λ' M1

noncomputable instance : DecidableEq Λ₀ := Classical.decEq _

noncomputable def S0 : Finset Λ₀ := TM1to0.trStmts M1 (TM2to1.trSupp M2 (codeSupp UC Cont'.halt))

theorem M0_supports : TM0.Supports M0 ↑S0 :=
  TM1to0.tr_supports M1 (TM2to1.tr_supports M2 M2_supports)

theorem init_eq (v : List ℕ) :
    (TM2.init K'.main (trList v) : TM2.Cfg (fun _ : K' => Γ') ΛU (Option Γ')) =
      PartrecToTM2.init UC v := by
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k; cases k <;> rfl

def tapeU (x : ℕ) : List Γ₁ := TM2to1.trInit K'.main (trList [x])

theorem M0_halts_iff (x : ℕ) :
    (eval (TM0.step M0) (TM0.init (tapeU x))).Dom ↔
      ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  have h0 : (eval (TM0.step M0) (TM0.init (tapeU x))).Dom ↔ (TM0.eval M0 (tapeU x)).Dom := by
    unfold TM0.eval; simp
  rw [h0, M0, TM1to0.tr_eval, M1, tapeU, TM2to1.tr_eval_dom]
  unfold TM2.eval
  simp only [Part.map_Dom]
  rw [init_eq]
  have := PartrecToTM2.tr_eval UC [x]
  change eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init UC [x]) = _ at this
  change (eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init UC [x])).Dom ↔ _
  rw [this, ← UC_spec]
  simp

noncomputable def tblU : List Quint := tblOf M0 S0
noncomputable def QBound : ℕ := S0.toList.length + 1
noncomputable def SBound : ℕ := (symL Γ₁).length + 2
noncomputable def dummyQ : Quint := ⟨QBound, SBound, SBound, .Z, QBound⟩
noncomputable def tblU' : List Quint := tblU ++ [dummyQ]

noncomputable def cMark : ℕ :=
  symN ((true, Function.update (fun _ => none) K'.main (some Γ'.cons)) : Γ₁)

noncomputable def cBit (a : Γ') : ℕ :=
  symN ((false, Function.update (fun _ => none) K'.main (some a)) : Γ₁)

noncomputable def binU (x : ℕ) : List ℕ := (trNat x).reverse.map cBit

noncomputable def zidU (x : ℕ) : Spec.Code := (stN S0 default, [], cMark :: binU x)

def mkHead : Γ₁ := (true, Function.update (fun _ => none) K'.main (some Γ'.cons))
def mkBit (a : Γ') : Γ₁ := (false, Function.update (fun _ => none) K'.main (some a))

theorem tapeU_map (x : ℕ) : (tapeU x).map symN = cMark :: binU x := by
  have hrev : (trList [x]).reverse = Γ'.cons :: (trNat x).reverse := by
    simp [trList]
  have htr : tapeU x = mkHead :: (trNat x).reverse.map mkBit := by
    unfold tapeU TM2to1.trInit
    rw [hrev]
    rfl
  rw [htr, List.map_cons, List.map_map]
  rfl

theorem tblU_eval_iff (x : ℕ) :
    (eval (L0.zstep tblU) (zidU x)).Dom ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  rw [← M0_halts_iff, tm0_eval_iff M0 S0 M0_supports, tapeU_map]
  rfl

theorem tblU_pq_lt {r : Quint} (hr : r ∈ tblU) : r.p < QBound ∧ r.q < QBound := by
  obtain ⟨q, _, a, o, _, rfl⟩ := mem_tblOf.mp hr
  rw [mkQ_p, mkQ_q]
  exact ⟨Nat.lt_succ_of_le (stN_le S0 q), Nat.lt_succ_of_le (stN_le S0 o.1)⟩

theorem tblU'_det : Spec.Deterministic tblU' := by
  intro r₁ h₁ r₂ h₂ hp hs
  rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
  · exact tblOf_det M0 S0 r₁ h₁ r₂ h₂ hp hs
  · simp only [List.mem_singleton] at h₂; subst h₂
    have := (tblU_pq_lt h₁).1; simp [dummyQ] at hp; omega
  · simp only [List.mem_singleton] at h₁; subst h₁
    have := (tblU_pq_lt h₂).1; simp [dummyQ] at hp; omega
  · simp only [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]

theorem look_append_dummy : ∀ (l : List Quint) {q s : ℕ}, q < QBound →
    L0.look (l ++ [dummyQ]) q s = L0.look l q s
  | [], q, s, hq => by
    simp only [List.nil_append]
    unfold L0.look
    rw [if_neg]
    · rfl
    · simp [dummyQ]; omega
  | r :: l, q, s, hq => by
    simp only [List.cons_append, L0.look]
    split_ifs
    · rfl
    · exact look_append_dummy l hq

theorem zstep_tblU'_eq {z : Spec.Code} (hz : z.1 < QBound) :
    L0.zstep tblU' z = L0.zstep tblU z := by
  simp only [L0.zstep, tblU', look_append_dummy tblU hz]

theorem zstep_tblU_lt {z z' : Spec.Code} (h : L0.zstep tblU z = some z') : z'.1 < QBound := by
  unfold L0.zstep at h
  cases hl : L0.look tblU z.1 (z.2.2.headD 0) with
  | none => rw [hl] at h; cases h
  | some o =>
    rw [hl, Option.map_some, Option.some.injEq] at h
    obtain ⟨r, hr, -, -, rfl⟩ := L0.look_some hl
    subst h
    have hmv : (L0.mv (L0.rhs r) z).1 = r.q := by unfold L0.mv; split_ifs <;> rfl
    rw [hmv]
    exact (tblU_pq_lt hr).2

theorem reaches_tblU_iff {z z' : Spec.Code} (hz : z.1 < QBound) :
    Reaches (L0.zstep tblU) z z' ∧ L0.zstep tblU z' = none ↔
      Reaches (L0.zstep tblU') z z' ∧ L0.zstep tblU' z' = none := by
  constructor
  · rintro ⟨hr, hn⟩
    have key : ∀ {a b}, Reaches (L0.zstep tblU) a b → a.1 < QBound →
        Reaches (L0.zstep tblU') a b ∧ b.1 < QBound := by
      intro a b h ha
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨.refl, ha⟩
      | head hab _ ih =>
        have hEq := zstep_tblU'_eq ha
        have hb := zstep_tblU_lt (Option.mem_def.mp hab)
        obtain ⟨hrest, hfin⟩ := ih hb
        exact ⟨.head (by rw [Option.mem_def, hEq]; exact Option.mem_def.mp hab) hrest, hfin⟩
    obtain ⟨hr', hz'⟩ := key hr hz
    exact ⟨hr', by rw [zstep_tblU'_eq hz', hn]⟩
  · rintro ⟨hr, hn⟩
    have key : ∀ {a b}, Reaches (L0.zstep tblU') a b → a.1 < QBound →
        Reaches (L0.zstep tblU) a b ∧ b.1 < QBound := by
      intro a b h ha
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨.refl, ha⟩
      | @head a b' hab _ ih =>
        have hEq := zstep_tblU'_eq ha
        have hab' : L0.zstep tblU a = some b' := by rw [← hEq]; exact Option.mem_def.mp hab
        have hb := zstep_tblU_lt hab'
        obtain ⟨hrest, hfin⟩ := ih hb
        exact ⟨.head (Option.mem_def.mpr hab') hrest, hfin⟩
    obtain ⟨hr', hz'⟩ := key hr hz
    exact ⟨hr', by rw [← zstep_tblU'_eq hz', hn]⟩

theorem zstep_eval_iff_spec_halts {T : List Quint} (hdet : Spec.Deterministic T) (z₀ : Spec.Code) :
    (eval (L0.zstep T) z₀).Dom ↔ Spec.Halts T (Spec.toID 0 z₀) := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval]
  constructor
  · rintro ⟨z', hr, hn⟩
    have key : ∀ {a b}, Reaches (L0.zstep T) a b → ∀ p : ℤ,
        ∃ p', ReflTransGen (Spec.Step T) (Spec.toID p a) (Spec.toID p' b) := by
      intro a b h
      induction h using ReflTransGen.head_induction_on with
      | refl => intro p; exact ⟨p, .refl⟩
      | head hab _ ih =>
        intro p
        obtain ⟨p₁, hs⟩ := L0.step_of_zstep (Option.mem_def.mp hab) p
        obtain ⟨p₂, hrest⟩ := ih p₁
        exact ⟨p₂, .head hs hrest⟩
    obtain ⟨p', hrun⟩ := key hr 0
    exact ⟨_, hrun, L0.halted_of_zstep hn p'⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨p', z', hps, hn, _⟩ := (L0.haltsAt_toID_iff hdet 0 z₀ β).mp hβ
    refine ⟨z', ?_, hn⟩
    have hlift : ∀ {a b}, ReflTransGen (L0.PStep T) a b → Reaches (L0.zstep T) a.2 b.2 := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        rename_i u v _
        have hsnd := L0.pstep_snd (T := T) (p := u.1) (z := u.2)
        rw [show L0.pstep T (u.1, u.2) = some v from hs] at hsnd
        exact ih.tail (Option.mem_def.mpr hsnd.symm)
    exact hlift hps

theorem zidU_st_lt (x : ℕ) : (zidU x).1 < QBound :=
  Nat.lt_succ_of_le (stN_le S0 default)

theorem tblU'_halts_iff (x : ℕ) :
    Spec.Halts tblU' (Spec.toID 0 (zidU x)) ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  rw [← zstep_eval_iff_spec_halts tblU'_det, ← tblU_eval_iff]
  rw [Part.dom_iff_mem, Part.dom_iff_mem]
  simp only [mem_eval]
  exact ⟨fun ⟨z', h⟩ => ⟨z', (reaches_tblU_iff (zidU_st_lt x)).mpr h⟩,
         fun ⟨z', h⟩ => ⟨z', (reaches_tblU_iff (zidU_st_lt x)).mp h⟩⟩

theorem inv1_zidU (x : ℕ) : Fin.Inv1 tblU' (zidU x) := by
  have hd_mem : dummyQ ∈ tblU' := List.mem_append_right _ (List.mem_singleton_self _)
  have hS_mem : SBound ∈ Spec.symbols tblU' := by
    simp only [Spec.symbols, List.mem_flatMap]
    exact ⟨dummyQ, hd_mem, by simp [dummyQ]⟩
  have hQ_mem : QBound ∈ Spec.states tblU' := by
    simp only [Spec.states, List.mem_flatMap]
    exact ⟨dummyQ, hd_mem, by simp [dummyQ]⟩
  have hSB : SBound < 2 ^ L1.width tblU' := L1.lt_width hS_mem
  have hQB : QBound ≤ Fin.Qm tblU' := L1.le_lmax hQ_mem
  refine ⟨fun s hs => ?_, le_trans (Nat.le_of_lt (zidU_st_lt x)) hQB⟩
  simp only [zidU, List.nil_append, List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact lt_trans (Nat.lt_succ_of_le (symN_le (Γ := Γ₁)
      ((true, Function.update (fun _ => none) K'.main (some Γ'.cons)) : Γ₁))) hSB
  · simp only [binU, List.mem_map] at hs
    obtain ⟨a, -, rfl⟩ := hs
    exact lt_trans (Nat.lt_succ_of_le (symN_le (Γ := Γ₁)
      ((false, Function.update (fun _ => none) K'.main (some a)) : Γ₁))) hSB

/-! ### Primitiveness of `zidU` -/

theorem trNum_bit1 (n : Num) : trNum (Num.bit1 n) = Γ'.bit1 :: trNum n := by
  cases n <;> rfl

theorem trNum_bit0 (n : Num) (h : n ≠ 0) : trNum (Num.bit0 n) = Γ'.bit0 :: trNum n := by
  cases n with
  | zero => exact absurd rfl h
  | pos p => rfl

theorem trNat_rec (m : ℕ) (hm : m ≠ 0) :
    trNat m = (if m % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: trNat (m / 2) := by
  have hb : m = Nat.bit (decide (m % 2 = 1)) (m / 2) := by
    rw [Nat.bit_val]; by_cases h : m % 2 = 1 <;> simp [h] <;> omega
  unfold trNat
  rw [← Num.ofNat'_eq, ← Num.ofNat'_eq, hb, Num.ofNat'_bit, Nat.bit_div_two, Nat.bit_mod_two]
  by_cases h : m % 2 = 1
  · simp only [h, decide_true, cond_true, Bool.toNat_true, one_ne_zero, if_false]
    exact trNum_bit1 _
  · have h0 : m % 2 = 0 := by omega
    simp only [h, decide_false, cond_false, Bool.toNat_false, if_true]
    apply trNum_bit0
    rw [Num.ofNat'_eq]
    intro e
    have := Num.to_of_nat (m / 2)
    rw [e] at this
    simp at this
    omega

noncomputable def bstep (p : ℕ × List ℕ) : ℕ × List ℕ :=
  if p.1 = 0 then p else (p.1 / 2, (if p.1 % 2 = 0 then cBit Γ'.bit0 else cBit Γ'.bit1) :: p.2)

theorem bstep_iter : ∀ k m (acc : List ℕ), m < 2 ^ k →
    bstep^[k] (m, acc) = (0, (trNat m).reverse.map cBit ++ acc)
  | 0, m, acc, h => by
    have : m = 0 := by simp at h; omega
    subst this; simp
  | k + 1, m, acc, h => by
    rw [Function.iterate_succ_apply]
    by_cases hm : m = 0
    · subst hm
      have hf : bstep (0, acc) = (0, acc) := by simp [bstep]
      rw [hf, Function.iterate_fixed hf]; simp
    · have hs : bstep (m, acc) =
          (m / 2, (if m % 2 = 0 then cBit Γ'.bit0 else cBit Γ'.bit1) :: acc) := by
        simp [bstep, hm]
      have hlt : m / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      rw [hs, bstep_iter k (m / 2) _ hlt, trNat_rec m hm]
      by_cases h2 : m % 2 = 0 <;> simp [h2]

theorem binU_eq (x : ℕ) : binU x = (bstep^[x] (x, [])).2 := by
  rw [bstep_iter x x [] (Nat.lt_two_pow_self)]; simp [binU]

theorem bstep_primrec : Primrec bstep := by
  have h := Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    (Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
      (Primrec.list_cons.comp
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
          (Primrec.const 0)) (Primrec.const (cBit Γ'.bit0)) (Primrec.const (cBit Γ'.bit1)))
        Primrec.snd))
  exact h.of_eq fun p => rfl

theorem zidU_primrec : Primrec zidU := by
  have hb : Primrec binU := by
    have := Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
      (bstep_primrec.comp Primrec.snd).to₂
    exact (Primrec.snd.comp this).of_eq fun x => (binU_eq x).symm
  exact (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const cMark) hb))).of_eq fun x => rfl

/-! ### Fixed universal CTSH `(C₀, w₀ x)` -/

theorem runSim_halts_iff {X Y : Type*} {sX : X → X → Prop} {hX : X → Prop}
    {sY : Y → Y → Prop} {hY : Y → Prop} {R : X → Y → Prop} {x₀ : X} {y₀ : Y}
    (h : RunSim sX hX sY hY R x₀ y₀) : RHalts sX hX x₀ ↔ RHalts sY hY y₀ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, -⟩ := h.1 x hx
    exact ⟨y, hy⟩
  · intro hy
    by_contra hnx
    exact h.2 hnx hy

theorem reach_stepC {C : CTSH} {s : CTSH.ID} {y : TagToCTSH.CID}
    (h : ReflTransGen TagToCTSH.stepC (C, s) y) : y.1 = C ∧ ReflTransGen (CStep C) s y.2 := by
  induction h with
  | refl => exact ⟨rfl, ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨e, hs⟩ := hst
    refine ⟨e.trans h1, h2.tail ?_⟩
    rw [← h1]; exact hs

theorem runSim_carry (C : CTSH) (s : CTSH.ID) :
    RunSim TagToCTSH.stepC TagToCTSH.haltC (CStep C) (Halting C) (fun y s' => y = (C, s'))
      (C, s) s := by
  refine ⟨fun y hy => ?_, fun hn hs => ?_⟩
  · obtain ⟨e, hr⟩ := reach_stepC hy.1
    obtain ⟨C', s'⟩ := y
    simp only at e hr
    subst e
    exact ⟨s', ⟨hr, hy.2⟩, rfl⟩
  · obtain ⟨f, hf, hh⟩ := hs
    exact hn ⟨(C, f), hf.lift (fun s => (C, s)) (fun _ _ h => ⟨rfl, h⟩), hh⟩

noncomputable def P₀ : ℕ → Option (List ℕ) := TRMToTag.tagP (L1.prog tblU')
noncomputable def S₀ : ℕ := Fin.Sb tblU'
noncomputable def C₀ : CTSH := TagToCTSH.ctsh S₀ P₀
noncomputable def w₀ (x : ℕ) : List Ch :=
  TagToCTSH.phiW S₀ P₀ (TRMToTag.enc (L1.enc tblU' (zidU x)))

theorem ctsh_halts_iff (x : ℕ) :
    (∃ n f, CHaltsIn C₀ n (w₀ x, 0) f) ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  rw [← tblU'_halts_iff x, halts_eq]
  have h1 := runSim_halts_iff (L0.entry tblU'_det (zidU x))
  have h2 := runSim_halts_iff ((Fin.mid tblU').runSim (inv1_zidU x))
  have h3 := runSim_halts_iff (runSim_carry C₀ (w₀ x, 0))
  have henc : Fin.encMid tblU' (zidU x) = (C₀, (w₀ x, 0)) := rfl
  rw [henc] at h2
  rw [h1, h2, h3]
  constructor
  · rintro ⟨n, f, hn, hh⟩
    exact ⟨f, U10_8.rtg_of_cstepN hn, hh⟩
  · rintro ⟨f, hrtg, hh⟩
    obtain ⟨n, hn⟩ := U10_8.cstepN_of_rtg hrtg
    exact ⟨n, f, hn, hh⟩

/-! ### Primitiveness of `(U3_600.encList C₀ (w₀ x))` -/

noncomputable def B₀ : ℕ := 2 ^ L1.width tblU'
noncomputable def L₀_const : List ℕ :=
  0 :: 0 :: 2 :: C₀.flatMap (fun u => 2 :: 2 :: u.flatMap U32_3.p2r) ++ [0]
noncomputable def phiNumTable : List (List ℕ) :=
  (List.range S₀).map (fun y => (TagToCTSH.phi S₀ P₀ y).map U10_8.loN)

theorem encList_C₀_eq (x : ℕ) :
    U32_3.encList C₀ (w₀ x) =
      (0, L₀_const, (TRMToTag.enc (L1.enc tblU' (zidU x))).flatMap (fun y => phiNumTable.getD y [])) := by
  simp only [U32_3.encList, L₀_const, w₀, TagToCTSH.phiW, List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro y hy
  have hlt : y < S₀ := Fin.alph_lt (Fin.enc_alph (Fin.enc1_good (inv1_zidU x)) y hy)
  simp [phiNumTable, List.getD_eq_getElem?_getD, hlt]

open Primrec in
theorem encList_w₀_primrec : Primrec (fun x : ℕ => U3_600.encList C₀ (w₀ x)) := by
  have hconsT : Primrec₂ L0.consT :=
    Primrec.ite (PrimrecPred.and (Primrec.eq.comp fst (const 0)) (Primrec.eq.comp snd (const [])))
      (const []) list_cons
  have htrim_eq : ∀ l : List ℕ, L0.trim l = l.foldr L0.consT [] := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [L0.trim, List.foldr_cons, ih]
  have htrim : Primrec L0.trim :=
    (list_foldr Primrec.id (const []) (hconsT.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
      fun l => (htrim_eq l).symm
  have hnorm : Primrec L0.norm :=
    pair fst (pair (htrim.comp (fst.comp snd)) (htrim.comp (snd.comp snd)))
  have hnum_eq : ∀ l : List ℕ, L1.num B₀ l = l.foldr (fun a s => a + B₀ * s) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [L1.num, List.foldr_cons, ih]
  have hnum : Primrec (L1.num B₀) :=
    (list_foldr Primrec.id (const 0)
      (nat_add.comp (fst.comp snd) (nat_mul.comp (const B₀) (snd.comp snd))).to₂).of_eq
      fun l => (hnum_eq l).symm
  have hlRd0 : Primrec (fun q : ℕ => L1.lRd 0 q 0 0) :=
    Primrec₂.natPair.comp (const 0) (Primrec₂.natPair.comp (const 0)
      (Primrec₂.natPair.comp Primrec.id (const (Nat.pair 0 0))))
  have hlNrm : Primrec L1.lNrm := Primrec₂.natPair.comp (const 2) Primrec.id
  have henc1 : Primrec (L1.enc tblU') :=
    (pair (Primrec.ite (Primrec.eq.comp hnorm Primrec.id) (hlRd0.comp fst) (hlNrm.comp fst))
      (pair (hnum.comp (fst.comp snd)) (hnum.comp (snd.comp snd)))).of_eq fun _ => rfl
  have hrp_eq : ∀ (n a b : ℕ), Tag2.rp n a b = (List.replicate n [a, b]).flatten := by
    intro n a b; induction n with
    | zero => rfl
    | succ n ih => rw [Tag2.rp_succ, List.replicate_succ, List.flatten_cons, ih]; rfl
  have hrep : Primrec₂ (fun (n : ℕ) (l : List ℕ) => List.replicate n l) :=
    (list_map (list_range.comp fst) (snd.comp fst).to₂).of_eq fun p => by
      dsimp only; rw [List.map_const', List.length_range]
  have hsym (κ : ℕ) : Primrec (fun i : ℕ => TRMToTag.sym i κ) :=
    nat_add.comp (nat_add.comp (const 3) (nat_mul.comp (const 18) Primrec.id)) (const κ)
  have hrp1 : Primrec (fun c : TRM.Cfg => Tag2.rp c.2.1 (TRMToTag.sym c.1 1) TRMToTag.xS) :=
    (list_flatten.comp (hrep.comp (fst.comp snd)
      (list_cons.comp ((hsym 1).comp fst) (const [TRMToTag.xS])))).of_eq fun _ => (hrp_eq _ _ _).symm
  have hrp3 : Primrec (fun c : TRM.Cfg => Tag2.rp c.2.2 (TRMToTag.sym c.1 3) TRMToTag.xS) :=
    (list_flatten.comp (hrep.comp (snd.comp snd)
      (list_cons.comp ((hsym 3).comp fst) (const [TRMToTag.xS])))).of_eq fun _ => (hrp_eq _ _ _).symm
  have henc2 : Primrec TRMToTag.enc :=
    (list_cons.comp ((hsym 0).comp fst)
      (list_cons.comp (const TRMToTag.xS)
        (list_append.comp hrp1
          (list_cons.comp ((hsym 2).comp fst)
            (list_cons.comp (const TRMToTag.xS) hrp3))))).of_eq fun _ => rfl
  have htag : Primrec (fun x : ℕ => TRMToTag.enc (L1.enc tblU' (zidU x))) :=
    henc2.comp (henc1.comp zidU_primrec)
  have hget : Primrec (fun y : ℕ => phiNumTable.getD y []) :=
    (list_getD ([] : List ℕ)).comp (const phiNumTable) Primrec.id
  have hword : Primrec (fun x : ℕ =>
      (TRMToTag.enc (L1.enc tblU' (zidU x))).flatMap (fun y => phiNumTable.getD y [])) :=
    list_flatMap htag (hget.comp snd).to₂
  have henc32 : Primrec (fun x : ℕ => U32_3.encList C₀ (w₀ x)) :=
    (pair (const 0) (pair (const L₀_const) hword)).of_eq fun x => (encList_C₀_eq x).symm
  exact U3_600.enc3_primrec.comp henc32

/-! ### Pruning URTM(3,600) to 576 symbols (`Size T_576 3 599`) -/

open URTM.Gen.K32_3 URTM.Gen.T3_600
open URTM.Conv1W (VSt VSym)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt)
open URTM.CTSH.U3_600 (T3 U600 T3_det_rev T3_syms E600 a0 n0 q0_minus urtm3_600_halts_iff)
open URTM.CTSH.U32_3 (encC32)

abbrev SRule := OMA.S_reversible_3_states_fewer_600.Rule
abbrev SCfg := OMA.S_reversible_3_states_fewer_600.Config

def deadVSym : VSym St Sy → Bool
  | .mk .q3 .s1 => true
  | .mk .q3 .s2 => true
  | .mk .q10 .s1 => true
  | .mk .q10 .s2 => true
  | .mk .q18 .s1 => true
  | .mk .q18 .s2 => true
  | _ => false

def deadCSym : CSym (VSym St Sy) → Bool
  | .pl x => deadVSym x
  | .ct x _ => deadVSym x

def activeSyms : List (CSym (VSym St Sy)) := U600.filter (fun z => !deadCSym z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem activeSyms_len : activeSyms.length = 576 := by decide

def cN576 (z : CSym (VSym St Sy)) : ℕ :=
  if z ∈ activeSyms then activeSyms.idxOf z else 576 + U3_600.cN z

theorem cN576_lt_iff (z : CSym (VSym St Sy)) : cN576 z < 576 ↔ z ∈ activeSyms := by
  unfold cN576
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => activeSyms_len ▸ List.idxOf_lt_length_iff.mpr h⟩
  · exact ⟨fun hlt => absurd hlt (by omega), fun hm => absurd hm h⟩

theorem cN576_inj : Function.Injective cN576 := by
  intro a b h
  unfold cN576 at h
  split_ifs at h with ha hb hb
  · exact (List.idxOf_inj ha).mp h
  · have := List.idxOf_lt_length_iff.mpr ha
    rw [activeSyms_len] at this; omega
  · have := List.idxOf_lt_length_iff.mpr hb
    rw [activeSyms_len] at this; omega
  · exact U3_600.cN_inj (by omega)

def num576 : Numbering TSt Ps (CSym (VSym St Sy)) :=
  ⟨U3_600.stN, cN576, U3_600.stN_inj, cN576_inj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cN576_init_bl : cN576 (.pl .bl) = U3_600.cN (.pl .bl) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cN576_init_pl (s : Sy) : cN576 (.pl (.pl s)) = U3_600.cN (.pl (.pl s)) := by
  cases s <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cN576_init_mk0 (s : Sy) : cN576 (.pl (.mk .q0 s)) = U3_600.cN (.pl (.mk .q0 s)) := by
  cases s <;> decide

theorem E600_num576_eq (C : CTSH) (w : List Ch) :
    numCfg num576 0 (E600 C w) = Spec.toID 0 (U3_600.encList C w) := by
  rw [U3_600.encList_eq]
  refine ReadGen.ID_ext rfl rfl fun x => ?_
  rw [U3_600.E600_eq]
  simp only [numCfg, num576, U3_600.num]
  unfold Conv1W.packV
  split_ifs
  · unfold Conv1W.cell
    split_ifs
    · rw [Conv1W.mark_minus q0_minus]
      exact cN576_init_mk0 _
    · exact cN576_init_pl _
  · exact cN576_init_bl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem T3_closed_bool :
    T3.all (fun r => r.q.isGo && (r.d != URTM.Dir.Z) && (deadCSym r.s || !deadCSym r.t)) = true := by
  decide

theorem T3_rule_props {r : KState.Rule TSt Ps (CSym (VSym St Sy))} (hr : r ∈ T3) :
    U3_600.stN (.go r.p) < 3 ∧ U3_600.stN r.q < 3 ∧
      (cN576 r.s < 576 → cN576 r.t < 576) ∧ r.d ≠ URTM.Dir.Z := by
  have hall := List.all_eq_true.mp T3_closed_bool r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hall
  obtain ⟨⟨hgo, hdz⟩, hclosed⟩ := hall
  have hp : U3_600.stN (.go r.p) < 3 := by cases r.p <;> decide
  have hq : U3_600.stN r.q < 3 := by
    cases h : r.q with
    | halt p => rw [h] at hgo; cases hgo
    | go q => cases q <;> decide
  have hst : cN576 r.s < 576 → cN576 r.t < 576 := by
    intro hs
    have hs_mem : r.s ∈ activeSyms := (cN576_lt_iff r.s).mp hs
    have hs_nd : deadCSym r.s = false := by
      have := (List.mem_filter.mp hs_mem).2
      simpa using this
    rcases hclosed with hdead | hnd
    · rw [hs_nd] at hdead; cases hdead
    · refine (cN576_lt_iff r.t).mpr ?_
      exact List.mem_filter.mpr ⟨(T3_syms r hr).2, by simp [hnd]⟩
  exact ⟨hp, hq, hst, hdz⟩

def toSRule (q : Quint) : SRule := ⟨q.p, q.s, q.t, Spec.shift q.d, q.q⟩
def toSCfg (c : Spec.ID) : SCfg := ⟨c.st, c.pos, c.tape⟩
def fromSCfg (c : SCfg) : Spec.ID := ⟨c.state, c.head, c.tape⟩

theorem shift_inj {a b : URTM.Dir} (h : Spec.shift a = Spec.shift b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Spec.shift] at h)

theorem toSRule_inj : Function.Injective toSRule := by
  intro a b h
  cases a; cases b
  simp only [toSRule, OMA.S_reversible_3_states_fewer_600.Rule.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hd, rfl⟩ := h
  rw [shift_inj hd]

def U_full : List Quint := numT num576 T3
def T_600 : List SRule := U_full.map toSRule
def T_576 : List SRule := T_600.filter (fun r => decide (r.s < 576))

theorem U_full_det : Spec.Deterministic U_full := U3_600.numT_det num576 T3 T3_det_rev.1
theorem U_full_rev : Spec.Reversible U_full := U3_600.numT_rev num576 T3 T3_det_rev.2

theorem T_600_det : OMA.S_reversible_3_states_fewer_600.Deterministic T_600 := by
  intro r₁ h₁ r₂ h₂ hp hs
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp h₂
  exact congrArg toSRule (U_full_det q₁ hq₁ q₂ hq₂ hp hs)

theorem T_600_rev : OMA.S_reversible_3_states_fewer_600.Reversible T_600 := by
  intro r₁ h₁ r₂ h₂ hne hq
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp h₂
  obtain ⟨hd, ht⟩ := U_full_rev q₁ hq₁ q₂ hq₂ (fun e => hne (congrArg toSRule e)) hq
  exact ⟨congrArg Spec.shift hd, ht⟩

theorem T_576_det : OMA.S_reversible_3_states_fewer_600.Deterministic T_576 :=
  fun r₁ h₁ r₂ h₂ => T_600_det r₁ (List.mem_of_mem_filter h₁) r₂ (List.mem_of_mem_filter h₂)

theorem T_576_rev : OMA.S_reversible_3_states_fewer_600.Reversible T_576 :=
  fun r₁ h₁ r₂ h₂ => T_600_rev r₁ (List.mem_of_mem_filter h₁) r₂ (List.mem_of_mem_filter h₂)

theorem T_600_active {r : SRule} (hr : r ∈ T_600) :
    r.p < 3 ∧ r.q < 3 ∧ (r.s < 576 → r.t < 576) ∧ (r.d = -1 ∨ r.d = 0 ∨ r.d = 1) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp, hq', hst, _⟩ := T3_rule_props hρ
  refine ⟨hp, hq', hst, ?_⟩
  cases hd : ρ.d <;> simp [toSRule, numRule, Spec.shift, hd]

theorem T_576_size : OMA.S_reversible_3_states_fewer_600.Size T_576 3 599 := by
  intro r hr
  obtain ⟨hr6, hs⟩ := List.mem_filter.mp hr
  simp only [decide_eq_true_eq] at hs
  obtain ⟨hp, hq, hst, hd⟩ := T_600_active hr6
  have ht := hst hs
  exact ⟨hp, hq, by omega, by omega, hd⟩

/-! ### Step and Halts equivalence: `Spec.Halts U_full` ↔ `Halts T_600` ↔ `Halts T_576` -/

theorem step_T600_iff (a b : Spec.ID) :
    Spec.Step U_full a b ↔ OMA.S_reversible_3_states_fewer_600.Step T_600 (toSCfg a) (toSCfg b) := by
  constructor
  · rintro ⟨q, hq, ⟨hp, hs⟩, rfl⟩
    exact ⟨toSRule q, List.mem_map.mpr ⟨q, hq, rfl⟩, hp, hs, rfl⟩
  · rintro ⟨r, hr, hp, hs, hb⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    refine ⟨q, hq, ⟨hp, hs⟩, ?_⟩
    cases b; cases hb; rfl

theorem halts_U_full_iff (a : Spec.ID) :
    Spec.Halts U_full a ↔ OMA.S_reversible_3_states_fewer_600.Halts T_600 (toSCfg a) := by
  constructor
  · rintro ⟨b, hrun, hhalt⟩
    have hrun' : ReflTransGen (OMA.S_reversible_3_states_fewer_600.Step T_600) (toSCfg a) (toSCfg b) := by
      clear hhalt
      induction hrun with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((step_T600_iff _ _).mp hs)
    refine ⟨toSCfg b, hrun', ?_⟩
    intro c hc
    have hc' : toSCfg (fromSCfg c) = c := by cases c; rfl
    rw [← hc'] at hc
    obtain ⟨q, hq, ha, _⟩ := (step_T600_iff b (fromSCfg c)).mpr hc
    exact hhalt q hq ha
  · rintro ⟨b, hrun, hhalt⟩
    have ha : a = fromSCfg (toSCfg a) := by cases a; rfl
    have hrun' : ReflTransGen (Spec.Step U_full) (fromSCfg (toSCfg a)) (fromSCfg b) := by
      clear hhalt ha
      generalize toSCfg a = a' at hrun
      induction hrun with
      | refl => exact .refl
      | tail _ hs ih =>
        rename_i u v _
        have hu : toSCfg (fromSCfg u) = u := by cases u; rfl
        have hv : toSCfg (fromSCfg v) = v := by cases v; rfl
        rw [← hu, ← hv] at hs
        exact ih.tail ((step_T600_iff _ _).mpr hs)
    rw [ha]
    refine ⟨fromSCfg b, hrun', ?_⟩
    intro q hq happ
    have hb : toSCfg (fromSCfg b) = b := by cases b; rfl
    have hs : Spec.Step U_full (fromSCfg b) (Spec.apply q (fromSCfg b)) := ⟨q, hq, happ, rfl⟩
    have hs' := (step_T600_iff _ _).mp hs
    rw [hb] at hs'
    exact hhalt _ hs'

def Safe (a : SCfg) : Prop := ∀ i : ℤ, a.tape i < 576

theorem step_T576_iff {a b : SCfg} (ha : Safe a) :
    OMA.S_reversible_3_states_fewer_600.Step T_576 a b ↔
      OMA.S_reversible_3_states_fewer_600.Step T_600 a b := by
  constructor
  · rintro ⟨r, hr, hp, hs, hb⟩
    exact ⟨r, List.mem_of_mem_filter hr, hp, hs, hb⟩
  · rintro ⟨r, hr, hp, hs, hb⟩
    have hrs : r.s < 576 := hs ▸ ha a.head
    exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hrs⟩, hp, hs, hb⟩

theorem safe_step {a b : SCfg} (ha : Safe a)
    (hs : OMA.S_reversible_3_states_fewer_600.Step T_600 a b) : Safe b := by
  obtain ⟨r, hr, _, hrs, rfl⟩ := hs
  have hrt : r.t < 576 := (T_600_active hr).2.2.1 (hrs ▸ ha a.head)
  intro i
  by_cases hi : i = a.head
  · subst hi; simp [hrt]
  · simp [Function.update_of_ne hi, ha i]

theorem halts_T576_iff {a : SCfg} (ha : Safe a) :
    OMA.S_reversible_3_states_fewer_600.Halts T_576 a ↔
      OMA.S_reversible_3_states_fewer_600.Halts T_600 a := by
  constructor
  · rintro ⟨b, hrun, hhalt⟩
    have key : ∀ {u v}, ReflTransGen (OMA.S_reversible_3_states_fewer_600.Step T_576) u v →
        Safe u → ReflTransGen (OMA.S_reversible_3_states_fewer_600.Step T_600) u v ∧ Safe v := by
      intro u v h hu
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨.refl, hu⟩
      | head hs _ ih =>
        have hs6 := (step_T576_iff hu).mp hs
        obtain ⟨hrest, hv⟩ := ih (safe_step hu hs6)
        exact ⟨.head hs6 hrest, hv⟩
    obtain ⟨hrun6, hb⟩ := key hrun ha
    exact ⟨b, hrun6, fun c hc => hhalt c ((step_T576_iff hb).mpr hc)⟩
  · rintro ⟨b, hrun, hhalt⟩
    have key : ∀ {u v}, ReflTransGen (OMA.S_reversible_3_states_fewer_600.Step T_600) u v →
        Safe u → ReflTransGen (OMA.S_reversible_3_states_fewer_600.Step T_576) u v ∧ Safe v := by
      intro u v h hu
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨.refl, hu⟩
      | head hs _ ih =>
        have hs5 := (step_T576_iff hu).mpr hs
        obtain ⟨hrest, hv⟩ := ih (safe_step hu hs)
        exact ⟨.head hs5 hrest, hv⟩
    obtain ⟨hrun5, hb⟩ := key hrun ha
    exact ⟨b, hrun5, fun c hc => hhalt c ((step_T576_iff hb).mp hc)⟩

/-! ### Final input family and undecidability of `T_576` -/

def swapCode (z : Spec.Code) : ℕ × List ℕ × List ℕ := (z.1, z.2.2, z.2.1)

theorem start_swapCode (z : Spec.Code) :
    OMA.S_reversible_3_states_fewer_600.start (swapCode z) = toSCfg (Spec.toID 0 z) := by
  simp only [OMA.S_reversible_3_states_fewer_600.start, swapCode, toSCfg, Spec.toID]
  congr 1
  funext i
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, if_pos hi, sub_zero]
  · rw [if_neg hi, if_neg hi]
    have : (-i - 1).toNat = (0 - 1 - i).toNat := by omega
    rw [this]

noncomputable def input576 (x : ℕ) : ℕ × List ℕ × List ℕ :=
  swapCode (U3_600.encList C₀ (w₀ x))

theorem input576_primrec : Primrec input576 := by
  have hswap : Primrec swapCode :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  exact hswap.comp encList_w₀_primrec

theorem input576_valid_and_safe (x : ℕ) :
    OMA.S_reversible_3_states_fewer_600.Valid 3 599 (input576 x) ∧
      Safe (OMA.S_reversible_3_states_fewer_600.start (input576 x)) := by
  obtain ⟨hst, hl, hr⟩ := U3_600.encList_entries_le6 C₀ (w₀ x)
  have hvalid : OMA.S_reversible_3_states_fewer_600.Valid 3 599 (input576 x) := by
    refine ⟨by simp [input576, swapCode, hst], ?_, ?_⟩
    · intro a ha; simp [input576, swapCode, hr] at ha
    · intro a ha; simp only [input576, swapCode] at ha
      have := hl a ha; omega
  refine ⟨hvalid, fun i => ?_⟩
  simp only [OMA.S_reversible_3_states_fewer_600.start, input576, swapCode]
  split_ifs
  · rw [hr]; simp
  · rw [List.getD_eq_getElem?_getD]
    cases h : (U3_600.encList C₀ (w₀ x)).2.1[(-i - 1).toNat]? with
    | none => simp
    | some a =>
      have := hl a (List.mem_of_getElem? h)
      dsimp; omega

theorem T_576_halts_iff (x : ℕ) :
    (OMA.S_reversible_3_states_fewer_600.Valid 3 599 (input576 x) ∧
      OMA.S_reversible_3_states_fewer_600.Halts T_576
        (OMA.S_reversible_3_states_fewer_600.start (input576 x))) ↔
      ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  obtain ⟨hval, hsafe⟩ := input576_valid_and_safe x
  rw [and_iff_right hval, halts_T576_iff hsafe]
  rw [input576, start_swapCode, ← halts_U_full_iff, ← E600_num576_eq]
  rw [U_full, halts_numCfg_iff, ← urtm3_600_halts_iff, ctsh_halts_iff]

theorem T_576_undecidable :
    ¬ ComputablePred (fun c : ℕ × List ℕ × List ℕ =>
        OMA.S_reversible_3_states_fewer_600.Valid 3 599 c ∧
          OMA.S_reversible_3_states_fewer_600.Halts T_576
            (OMA.S_reversible_3_states_fewer_600.start c)) := by
  intro h
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp h
  refine ComputablePred.computable_iff.mpr
    ⟨fun T : Nat.Partrec.Code => f (input576 (Encodable.encode T)),
      hf.comp (input576_primrec.to_comp.comp Computable.encode), ?_⟩
  funext T
  have hx := congrFun hfe (input576 (Encodable.encode T))
  dsimp only at hx ⊢
  rw [← hx]
  exact propext ((T_576_halts_iff (Encodable.encode T)).trans (by rw [Denumerable.ofNat_encode])).symm

end OMAPfURTM576

theorem OMA.solution : type_of% @OMA.S_reversible_3_states_fewer_600.main :=
  ⟨OMAPfURTM576.T_576, OMAPfURTM576.T_576_det, OMAPfURTM576.T_576_rev,
    OMAPfURTM576.T_576_size, OMAPfURTM576.T_576_undecidable⟩
