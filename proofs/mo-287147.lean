import OMAStatements.S_mo_287147
import Mathlib

namespace Mo287147Disproof

open OMA.S_mo_287147 Filter
open scoped ENNReal NNReal Topology

-- ============================================================
-- Step 1: Alphabet and Free Product of Involutions W
-- ============================================================

abbrev NonemptyBin := {w : List Bool // w ≠ []}
abbrev Alpha := Fin 3 ⊕ NonemptyBin

def IsReduced : List Alpha → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ IsReduced (b :: l)

def red : List Alpha → List Alpha
  | [] => []
  | a :: l =>
    match red l with
    | [] => [a]
    | b :: rest => if a = b then rest else a :: b :: rest

lemma isReduced_tail {a : Alpha} {l : List Alpha} (h : IsReduced (a :: l)) :
    IsReduced l := by
  cases l with
  | nil => trivial
  | cons b rest => exact h.2

lemma isReduced_red (l : List Alpha) : IsReduced (red l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [red]
    cases hr : red l with
    | nil => trivial
    | cons b rest =>
      rw [hr] at ih
      dsimp only
      split_ifs with hab
      · exact isReduced_tail ih
      · exact ⟨hab, ih⟩

lemma red_eq_self_of_isReduced {l : List Alpha} (h : IsReduced l) : red l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest =>
      have h1 : a ≠ b := h.1
      have h2 : red (b :: rest) = b :: rest := ih h.2
      rw [red, h2]
      simp [if_neg h1]

lemma red_red (l : List Alpha) : red (red l) = red l :=
  red_eq_self_of_isReduced (isReduced_red l)

lemma red_cons_red (a : Alpha) (l : List Alpha) : red (a :: red l) = red (a :: l) := by
  simp only [red, red_red]

lemma red_append_red_right (l₁ l₂ : List Alpha) : red (l₁ ++ red l₂) = red (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp [red_red]
  | cons a l₁ ih =>
    simp only [List.cons_append, red, ih]

lemma red_cons_cons_self (a : Alpha) (l : List Alpha) : red (a :: a :: l) = red l := by
  have hred := isReduced_red l
  simp only [red]
  cases hr : red l with
  | nil => simp
  | cons b rest =>
    rw [hr] at hred
    dsimp only
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      cases rest with
      | nil => simp
      | cons c rest' =>
        simp [if_neg hred.1]
    · simp [if_neg hab]

lemma red_append_red_left (l₁ l₂ : List Alpha) : red (red l₁ ++ l₂) = red (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp [red]
  | cons a l₁ ih =>
    simp only [red]
    cases hr : red l₁ with
    | nil =>
      rw [hr] at ih
      simp only [List.nil_append] at ih
      simp only [List.cons_append, List.nil_append, red, ih]
    | cons b rest =>
      rw [hr] at ih
      dsimp only
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        calc red (rest ++ l₂)
            = red (a :: a :: (rest ++ l₂)) := (red_cons_cons_self a (rest ++ l₂)).symm
          _ = red (a :: red (a :: rest ++ l₂)) := by rw [← red_cons_red]; rfl
          _ = red (a :: red (l₁ ++ l₂)) := by rw [ih]
          _ = red (a :: l₁ ++ l₂) := by rw [red_cons_red]; rfl
      · simp only [if_neg hab]
        calc red ((a :: b :: rest) ++ l₂)
            = red (a :: ((b :: rest) ++ l₂)) := rfl
          _ = red (a :: red ((b :: rest) ++ l₂)) := (red_cons_red a _).symm
          _ = red (a :: red (l₁ ++ l₂)) := by rw [ih]
          _ = red (a :: l₁ ++ l₂) := by rw [red_cons_red]; rfl

lemma isReduced_append_singleton {l : List Alpha} {a : Alpha}
    (hl : IsReduced l) (hlast : l.getLast? ≠ some a) :
    IsReduced (l ++ [a]) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
      exact ⟨hlast, trivial⟩
    | cons y ys =>
      refine ⟨hl.1, ih hl.2 ?_⟩
      simpa using hlast

lemma isReduced_reverse {l : List Alpha} (hl : IsReduced l) :
    IsReduced l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.reverse_cons]
    apply isReduced_append_singleton (ih (isReduced_tail hl))
    cases l with
    | nil => simp
    | cons b rest =>
      simp only [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, ne_eq, Option.some.injEq]
      exact Ne.symm hl.1

lemma red_append_reverse (l : List Alpha) : red (l ++ l.reverse) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.cons_append, ← List.append_assoc]
    calc red (a :: (l ++ l.reverse ++ [a]))
        = red (a :: red (l ++ l.reverse ++ [a])) := (red_cons_red a _).symm
      _ = red (a :: red (red (l ++ l.reverse) ++ [a])) := by rw [red_append_red_left]
      _ = red (a :: red [a]) := by rw [ih]; rfl
      _ = red [a, a] := by rw [red_cons_red]
      _ = [] := by simp [red]

abbrev W := {l : List Alpha // IsReduced l}

lemma W.ext {g h : W} (heq : g.1 = h.1) : g = h := Subtype.ext heq

instance : Group W where
  one := ⟨[], trivial⟩
  mul g h := ⟨red (g.1 ++ h.1), isReduced_red _⟩
  inv g := ⟨g.1.reverse, isReduced_reverse g.2⟩
  mul_assoc g h k := by
    apply W.ext
    change red (red (g.1 ++ h.1) ++ k.1) = red (g.1 ++ red (h.1 ++ k.1))
    rw [red_append_red_left, red_append_red_right, List.append_assoc]
  one_mul g := by
    apply W.ext
    change red ([] ++ g.1) = g.1
    exact red_eq_self_of_isReduced g.2
  mul_one g := by
    apply W.ext
    change red (g.1 ++ []) = g.1
    rw [List.append_nil]
    exact red_eq_self_of_isReduced g.2
  inv_mul_cancel g := by
    apply W.ext
    change red (g.1.reverse ++ g.1) = []
    have h := red_append_reverse g.1.reverse
    simpa [List.reverse_reverse] using h

def gen (a : Alpha) : W := ⟨[a], trivial⟩

lemma gen_mul_self (a : Alpha) : gen a * gen a = 1 := by
  apply W.ext
  change red ([a] ++ [a]) = []
  simp [red]

def endsWith (g : W) (a : Alpha) : Bool := decide (g.1.getLast? = some a)

lemma endsWith_eq_true (g : W) (a : Alpha) : endsWith g a = true ↔ g.1.getLast? = some a := by
  simp [endsWith]

lemma endsWith_eq_false (g : W) (a : Alpha) : endsWith g a = false ↔ g.1.getLast? ≠ some a :=
  decide_eq_false_iff_not

lemma isReduced_dropLast {l : List Alpha} (h : IsReduced l) :
    IsReduced l.dropLast := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      cases ys with
      | nil => trivial
      | cons z zs =>
        have ih' := ih h.2
        simp only [List.dropLast] at ih' ⊢
        exact ⟨h.1, ih'⟩

lemma mul_gen_val (g : W) (a : Alpha) :
    (g * gen a).1 = if endsWith g a then g.1.dropLast else g.1 ++ [a] := by
  change red (g.1 ++ [a]) = _
  by_cases he : endsWith g a = true
  · rw [if_pos he]
    have hget : g.1.getLast? = some a := (endsWith_eq_true g a).mp he
    have hne : g.1 ≠ [] := by intro h0; simp [h0] at hget
    have hlast : g.1.getLast hne = a := by
      rw [List.getLast?_eq_some_getLast hne] at hget
      exact Option.some.inj hget
    have hsplit : g.1 = g.1.dropLast ++ [a] := by
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    have hdl : IsReduced g.1.dropLast := isReduced_dropLast g.2
    conv_lhs => rw [hsplit, List.append_assoc]
    calc red (g.1.dropLast ++ ([a] ++ [a]))
        = red (g.1.dropLast ++ red ([a] ++ [a])) := (red_append_red_right _ _).symm
      _ = red g.1.dropLast := by simp [red]
      _ = g.1.dropLast := red_eq_self_of_isReduced hdl
  · have hne : endsWith g a = false := Bool.eq_false_iff.mpr he
    rw [if_neg he]
    exact red_eq_self_of_isReduced (isReduced_append_singleton g.2 ((endsWith_eq_false g a).mp hne))

lemma endsWith_mul_gen (g : W) (a : Alpha) : endsWith (g * gen a) a = !endsWith g a := by
  by_cases he : endsWith g a = true
  · rw [he, Bool.not_true, endsWith_eq_false, mul_gen_val, if_pos he]
    have hget : g.1.getLast? = some a := (endsWith_eq_true g a).mp he
    have hne : g.1 ≠ [] := by intro h0; simp [h0] at hget
    have hlast : g.1.getLast hne = a := by
      rw [List.getLast?_eq_some_getLast hne] at hget
      exact Option.some.inj hget
    have hsplit : g.1 = g.1.dropLast ++ [a] := by
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    cases hdl : g.1.dropLast using List.reverseRecOn with
    | nil => simp
    | append_singleton init b =>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, ne_eq, Option.some.injEq]
      have hg2 : IsReduced (init ++ [b] ++ [a]) := by rw [← hdl, ← hsplit]; exact g.2
      have hba : ∀ l : List Alpha, IsReduced (l ++ [b] ++ [a]) → b ≠ a := by
        intro l hl
        induction l with
        | nil => exact hl.1
        | cons x xs ih => exact ih (isReduced_tail hl)
      exact hba init hg2
  · have hne : endsWith g a = false := Bool.eq_false_iff.mpr he
    rw [hne, Bool.not_false, endsWith_eq_true, mul_gen_val, if_neg he]
    simp

def canonRep (g : W) (a : Alpha) : W :=
  if endsWith g a then g * gen a else g

lemma endsWith_canonRep (g : W) (a : Alpha) : endsWith (canonRep g a) a = false := by
  unfold canonRep
  split_ifs with h
  · rw [endsWith_mul_gen, h]; rfl
  · exact Bool.eq_false_iff.mpr h

lemma canonRep_mul_gen (g : W) (a : Alpha) : canonRep (g * gen a) a = canonRep g a := by
  unfold canonRep
  rw [endsWith_mul_gen]
  cases h : endsWith g a <;> simp [mul_assoc, gen_mul_self]

lemma canonRep_eq_self {g : W} {a : Alpha} (h : endsWith g a = false) :
    canonRep g a = g := by
  simp [canonRep, h]

lemma canonRep_mul_canonRep (h₁ h₂ g : W) (a : Alpha) :
    canonRep (h₁ * canonRep (h₂ * g) a) a = canonRep (h₁ * h₂ * g) a := by
  by_cases h : endsWith (h₂ * g) a = true
  · have hc : canonRep (h₂ * g) a = h₂ * g * gen a := by simp [canonRep, h]
    rw [hc, ← mul_assoc h₁ (h₂ * g) (gen a), ← mul_assoc h₁ h₂ g]
    exact canonRep_mul_gen (h₁ * h₂ * g) a
  · have hc : canonRep (h₂ * g) a = h₂ * g := by simp [canonRep, h]
    rw [hc, mul_assoc]

-- ============================================================
-- Step 2: Combinatorial Tree VComb and Metric Tree TreePt
-- ============================================================

def attachPt : Alpha → List Bool
  | Sum.inl _ => []
  | Sum.inr w => w.1

def stemLen : Alpha → ℝ
  | Sum.inl _ => 10
  | Sum.inr w => 1000 * ((w.1.length : ℝ) ^ 2)

lemma ten_le_stemLen (a : Alpha) : (10 : ℝ) ≤ stemLen a := by
  cases a with
  | inl i => simp [stemLen]
  | inr w =>
    have hpos : (1 : ℝ) ≤ (w.1.length : ℝ) := by
      exact_mod_cast List.length_pos_of_ne_nil w.2
    simp only [stemLen]
    nlinarith

lemma one_le_stemLen (a : Alpha) : (1 : ℝ) ≤ stemLen a := by
  linarith [ten_le_stemLen a]

def commonPrefixLen : List Bool → List Bool → ℕ
  | a :: as, b :: bs => if a = b then commonPrefixLen as bs + 1 else 0
  | _, _ => 0

lemma commonPrefixLen_comm (w u : List Bool) : commonPrefixLen w u = commonPrefixLen u w := by
  induction w generalizing u with
  | nil => cases u <;> rfl
  | cons a as ih =>
    cases u with
    | nil => rfl
    | cons b bs =>
      simp only [commonPrefixLen]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab, Ne.symm hab]

lemma commonPrefixLen_le_left (w u : List Bool) : commonPrefixLen w u ≤ w.length := by
  induction w generalizing u with
  | nil => simp [commonPrefixLen]
  | cons a as ih =>
    cases u with
    | nil => simp [commonPrefixLen]
    | cons b bs =>
      simp only [commonPrefixLen, List.length_cons]
      split_ifs
      · exact Nat.succ_le_succ (ih bs)
      · exact Nat.zero_le _

lemma commonPrefixLen_le_right (w u : List Bool) : commonPrefixLen w u ≤ u.length := by
  rw [commonPrefixLen_comm]; exact commonPrefixLen_le_left u w

lemma commonPrefixLen_self (w : List Bool) : commonPrefixLen w w = w.length := by
  induction w with
  | nil => rfl
  | cons a as ih => simp [commonPrefixLen, ih]

lemma eq_of_commonPrefixLen_eq {w u : List Bool}
    (h1 : commonPrefixLen w u = w.length) (h2 : commonPrefixLen w u = u.length) : w = u := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b bs => simp [commonPrefixLen] at h2
  | cons a as ih =>
    cases u with
    | nil => simp [commonPrefixLen] at h1
    | cons b bs =>
      simp only [commonPrefixLen, List.length_cons] at h1 h2
      split_ifs at h1 h2 with hab
      · subst hab; congr 1; exact ih (by omega) (by omega)

def binDist (w u : List Bool) : ℕ := w.length + u.length - 2 * commonPrefixLen w u

lemma binDist_comm (w u : List Bool) : binDist w u = binDist u w := by
  simp only [binDist, commonPrefixLen_comm w u, Nat.add_comm]

lemma binDist_self (w : List Bool) : binDist w w = 0 := by
  unfold binDist
  rw [commonPrefixLen_self]
  omega

lemma binDist_eq_zero_iff (w u : List Bool) : binDist w u = 0 ↔ w = u := by
  constructor
  · intro h
    have h1 := commonPrefixLen_le_left w u
    have h2 := commonPrefixLen_le_right w u
    simp only [binDist] at h
    exact eq_of_commonPrefixLen_eq (by omega) (by omega)
  · rintro rfl; exact binDist_self w

lemma binDist_nil_left (w : List Bool) : binDist [] w = w.length := by
  simp [binDist, commonPrefixLen]

def nextAfterPrefix : List Bool → List Bool → Option Bool
  | [], b :: _ => some b
  | a :: as, b :: bs => if a = b then nextAfterPrefix as bs else none
  | _, _ => none

lemma nextAfterPrefix_eq_some_iff (w u : List Bool) (b : Bool) :
    nextAfterPrefix w u = some b ↔ (w ++ [b]) <+: u := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => simp [nextAfterPrefix]
    | cons c cs => simp [nextAfterPrefix, eq_comm]
  | cons a as ih =>
    cases u with
    | nil => simp [nextAfterPrefix]
    | cons c cs =>
      simp only [nextAfterPrefix, List.cons_append, List.cons_prefix_cons]
      split_ifs with hac
      · subst hac; simp [ih]
      · simp [hac]

lemma commonPrefixLen_of_prefix {w u : List Bool} (h : w <+: u) :
    commonPrefixLen w u = w.length := by
  rcases h with ⟨rest, rfl⟩
  induction w with
  | nil => rfl
  | cons a as ih => simp [commonPrefixLen, ih]

lemma prefix_of_commonPrefixLen_eq_left {w u : List Bool}
    (h : commonPrefixLen w u = w.length) : w <+: u := by
  induction w generalizing u with
  | nil => exact List.nil_prefix
  | cons a as ih =>
    cases u with
    | nil => simp [commonPrefixLen] at h
    | cons b bs =>
      simp only [commonPrefixLen, List.length_cons] at h
      split_ifs at h with hab
      · subst hab
        exact List.cons_prefix_cons.mpr ⟨rfl, ih (by omega)⟩

lemma commonPrefixLen_dropLast {w u : List Bool} (h : ¬ (w <+: u)) :
    commonPrefixLen w.dropLast u = commonPrefixLen w u := by
  have hlt : commonPrefixLen w u < w.length :=
    lt_of_le_of_ne (commonPrefixLen_le_left w u) (fun heq => h (prefix_of_commonPrefixLen_eq_left heq))
  clear h
  induction w generalizing u with
  | nil => simp at hlt
  | cons a as ih =>
    cases as with
    | nil =>
      cases u with
      | nil => simp [commonPrefixLen]
      | cons b bs =>
        simp only [commonPrefixLen, List.length_singleton] at hlt
        split_ifs at hlt with hab
        · omega
        · simp [List.dropLast, commonPrefixLen, hab]
    | cons c cs =>
      cases u with
      | nil => simp [List.dropLast, commonPrefixLen]
      | cons b bs =>
        simp only [List.dropLast, commonPrefixLen, List.length_cons] at hlt ⊢
        split_ifs at hlt ⊢ with hab
        · congr 1
          exact ih (by simp only [List.length_cons]; omega)
        · rfl

def stepBin (w u : List Bool) : List Bool :=
  match nextAfterPrefix w u with
  | some b => w ++ [b]
  | none => w.dropLast

lemma binDist_stepBin {w u : List Bool} (hne : w ≠ u) :
    binDist (stepBin w u) u + 1 = binDist w u := by
  unfold stepBin
  cases hn : nextAfterPrefix w u with
  | some b =>
    have hpre : (w ++ [b]) <+: u := (nextAfterPrefix_eq_some_iff w u b).mp hn
    have hprew : w <+: u := (List.prefix_append w [b]).trans hpre
    have h1 := commonPrefixLen_of_prefix hpre
    have h2 := commonPrefixLen_of_prefix hprew
    have hle := List.IsPrefix.length_le hpre
    simp only [binDist, h1, h2, List.length_append, List.length_singleton] at hle ⊢
    omega
  | none =>
    have hnotpre : ¬ (w <+: u) := by
      rintro ⟨rest, rfl⟩
      cases rest with
      | nil => exact hne (by simp)
      | cons b bs =>
        have : (w ++ [b]) <+: w ++ b :: bs := ⟨bs, by simp⟩
        rw [(nextAfterPrefix_eq_some_iff w (w ++ b :: bs) b).mpr this] at hn
        cases hn
    have hne_nil : w ≠ [] := by intro h0; subst h0; exact hnotpre List.nil_prefix
    have hdl := commonPrefixLen_dropLast hnotpre
    have hlt : commonPrefixLen w u < w.length :=
      lt_of_le_of_ne (commonPrefixLen_le_left w u) (fun heq => hnotpre (prefix_of_commonPrefixLen_eq_left heq))
    have hr := commonPrefixLen_le_right w u
    simp only [binDist, hdl, List.length_dropLast]
    omega

inductive VComb : Type
  | bin (g : W) (w : List Bool)
  | portal (g : W) (a : Alpha) (h : endsWith g a = false)
  deriving DecidableEq

def oV : VComb := VComb.bin 1 []

def actV (h : W) : VComb → VComb
  | VComb.bin g w => VComb.bin (h * g) w
  | VComb.portal g a _ => VComb.portal (canonRep (h * g) a) a (endsWith_canonRep (h * g) a)

instance : MulAction W VComb where
  smul := actV
  one_smul v := by
    cases v with
    | bin g w =>
      change VComb.bin (1 * g) w = VComb.bin g w
      rw [one_mul]
    | portal g a hg =>
      change VComb.portal (canonRep (1 * g) a) a _ = VComb.portal g a hg
      simp only [one_mul, canonRep_eq_self hg]
  mul_smul h₁ h₂ v := by
    cases v with
    | bin g w =>
      change VComb.bin (h₁ * h₂ * g) w = VComb.bin (h₁ * (h₂ * g)) w
      rw [mul_assoc]
    | portal g a hg =>
      change VComb.portal (canonRep (h₁ * h₂ * g) a) a _ =
        VComb.portal (canonRep (h₁ * canonRep (h₂ * g) a) a) a _
      congr 1
      exact (canonRep_mul_canonRep h₁ h₂ g a).symm

def targetBin (g : W) : List Bool :=
  match g.1.getLast? with
  | none => []
  | some a => attachPt a

lemma targetBin_one : targetBin 1 = [] := rfl

lemma targetBin_of_ne_one {g : W} (h : g ≠ 1) :
    targetBin g = attachPt (g.1.getLast (fun h0 => h (W.ext h0))) := by
  unfold targetBin
  rw [List.getLast?_eq_some_getLast (fun h0 => h (W.ext h0))]

lemma endsWith_getLast {g : W} (hg : g ≠ 1) :
    endsWith g (g.1.getLast (fun h0 => hg (W.ext h0))) = true := by
  rw [endsWith_eq_true, List.getLast?_eq_some_getLast (fun h0 => hg (W.ext h0))]

def parent : VComb → VComb
  | VComb.bin g w =>
    if hg : g = 1 then
      VComb.bin 1 w.dropLast
    else
      let a := g.1.getLast (fun h0 => hg (W.ext h0))
      let u := attachPt a
      if w = u then
        VComb.portal (g * gen a) a (by rw [endsWith_mul_gen, endsWith_getLast hg]; rfl)
      else
        VComb.bin g (stepBin w u)
  | VComb.portal g a _ => VComb.bin g (attachPt a)

def pLen : VComb → ℝ
  | VComb.bin g w =>
    if hg : g = 1 then
      if w = [] then 0 else 1
    else
      let a := g.1.getLast (fun h0 => hg (W.ext h0))
      if w = attachPt a then stemLen a else 1
  | VComb.portal _ a _ => stemLen a

lemma one_le_pLen {v : VComb} (hv : v ≠ oV) : (1 : ℝ) ≤ pLen v := by
  cases v with
  | bin g w =>
    simp only [pLen]
    split_ifs with hg hw
    · subst hg hw; exact (hv rfl).elim
    · linarith
    · exact one_le_stemLen _
    · linarith
  | portal g a _ =>
    exact one_le_stemLen a

lemma pLen_pos {v : VComb} (hv : v ≠ oV) : (0 : ℝ) < pLen v := by
  linarith [one_le_pLen hv]

def vRank : VComb → ℕ × ℕ
  | VComb.bin g w => (2 * g.1.length, binDist w (targetBin g))
  | VComb.portal g _ _ => (2 * g.1.length + 1, 0)

def rankLt (v₁ v₂ : VComb) : Prop :=
  Prod.Lex (· < ·) (· < ·) (vRank v₁) (vRank v₂)

lemma wf_rankLt : WellFounded rankLt :=
  InvImage.wf vRank (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

lemma rankLt_trans {a b c : VComb} (h1 : rankLt a b) (h2 : rankLt b c) : rankLt a c := by
  unfold rankLt at *
  generalize vRank a = x, vRank b = y, vRank c = z at h1 h2 ⊢
  cases h1 with
  | left _ _ hlt1 =>
    cases h2 with
    | left _ _ hlt2 => exact Prod.Lex.left _ _ (lt_trans hlt1 hlt2)
    | right _ _ => exact Prod.Lex.left _ _ hlt1
  | right _ hlt1 =>
    cases h2 with
    | left _ _ hlt2 => exact Prod.Lex.left _ _ hlt2
    | right _ hlt2 => exact Prod.Lex.right _ (lt_trans hlt1 hlt2)

lemma rankLt_irrefl (v : VComb) : ¬ rankLt v v := by
  intro h
  exact (WellFounded.irrefl wf_rankLt).irrefl v h

lemma rankLt_parent {v : VComb} (hv : v ≠ oV) : rankLt (parent v) v := by
  cases v with
  | bin g w =>
    simp only [parent]
    by_cases hg : g = 1
    · rw [dif_pos hg]
      subst hg
      have hw : w ≠ [] := fun h0 => hv (by subst h0; rfl)
      simp only [rankLt, vRank, targetBin_one]
      apply Prod.Lex.right
      simp only [binDist_nil_left, binDist_comm w [], binDist_comm w.dropLast [], List.length_dropLast]
      have := List.length_pos_of_ne_nil hw
      omega
    · rw [dif_neg hg]
      set a := g.1.getLast (fun h0 => hg (W.ext h0))
      by_cases hw : w = attachPt a
      · rw [if_pos hw]
        simp only [rankLt, vRank]
        apply Prod.Lex.left
        have hend : endsWith g a = true := endsWith_getLast hg
        rw [mul_gen_val, if_pos hend, List.length_dropLast]
        have hlen : 0 < g.1.length := List.length_pos_of_ne_nil (fun h0 => hg (W.ext h0))
        omega
      · rw [if_neg hw]
        simp only [rankLt, vRank, targetBin_of_ne_one hg]
        apply Prod.Lex.right
        have hdec : binDist (stepBin w (attachPt a)) (attachPt a) + 1 = binDist w (attachPt a) :=
          binDist_stepBin hw
        change binDist (stepBin w (attachPt a)) (attachPt a) < binDist w (attachPt a)
        omega
  | portal g a h =>
    simp only [parent, rankLt, vRank]
    apply Prod.Lex.left
    omega

def Adj (u v : VComb) : Prop :=
  (u ≠ oV ∧ parent u = v) ∨ (v ≠ oV ∧ parent v = u)

lemma adj_symm {u v : VComb} (h : Adj u v) : Adj v u := h.symm

lemma adj_irrefl (v : VComb) : ¬ Adj v v := by
  rintro (⟨hv, hp⟩ | ⟨hv, hp⟩) <;>
  · have := rankLt_parent hv; rw [hp] at this; exact rankLt_irrefl v this

lemma parent_ne_of_parent_eq {u v : VComb} (hu : u ≠ oV) (hp : parent u = v) :
    ¬ (v ≠ oV ∧ parent v = u) := by
  rintro ⟨hv, hpu⟩
  have h1 := rankLt_parent hu; rw [hp] at h1
  have h2 := rankLt_parent hv; rw [hpu] at h2
  exact rankLt_irrefl u (rankLt_trans h2 h1)

def RawAdj : VComb → VComb → Prop
  | VComb.bin g₁ w₁, VComb.bin g₂ w₂ =>
    g₁ = g₂ ∧ ((∃ b : Bool, w₂ = w₁ ++ [b]) ∨ (∃ b : Bool, w₁ = w₂ ++ [b]))
  | VComb.bin g₁ w₁, VComb.portal g₂ a _ =>
    w₁ = attachPt a ∧ (g₁ = g₂ ∨ g₁ = g₂ * gen a)
  | VComb.portal g₁ a _, VComb.bin g₂ w₂ =>
    w₂ = attachPt a ∧ (g₂ = g₁ ∨ g₂ = g₁ * gen a)
  | VComb.portal _ _ _, VComb.portal _ _ _ => False

lemma rawAdj_symm {u v : VComb} (h : RawAdj u v) : RawAdj v u := by
  cases u <;> cases v <;> simp only [RawAdj] at h ⊢
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact h
  · exact h

lemma rawAdj_of_parent {u : VComb} (hu : u ≠ oV) : RawAdj u (parent u) := by
  cases u with
  | bin g w =>
    simp only [parent]
    by_cases hg : g = 1
    · rw [dif_pos hg]
      subst hg
      have hw : w ≠ [] := fun h0 => hu (by subst h0; rfl)
      simp only [RawAdj, true_and]
      right
      exact ⟨w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    · rw [dif_neg hg]
      set a := g.1.getLast (fun h0 => hg (W.ext h0))
      by_cases hw : w = attachPt a
      · rw [if_pos hw]
        simp only [RawAdj]
        refine ⟨hw, Or.inr ?_⟩
        rw [mul_assoc, gen_mul_self, mul_one]
      · rw [if_neg hw]
        simp only [RawAdj, true_and]
        unfold stepBin
        cases hn : nextAfterPrefix w (attachPt a) with
        | some b => exact Or.inl ⟨b, rfl⟩
        | none =>
          have hnotpre : ¬ (w <+: attachPt a) := by
            rintro ⟨rest, hrest⟩
            cases rest with
            | nil => exact hw (by simpa using hrest)
            | cons b bs =>
              have : (w ++ [b]) <+: attachPt a := ⟨bs, by rw [← hrest]; simp⟩
              rw [(nextAfterPrefix_eq_some_iff w (attachPt a) b).mpr this] at hn
              cases hn
          have hne_nil : w ≠ [] := fun h0 => hnotpre (by rw [h0]; exact List.nil_prefix)
          exact Or.inr ⟨w.getLast hne_nil, (List.dropLast_append_getLast hne_nil).symm⟩
  | portal g a h =>
    simp [parent, RawAdj]

lemma adj_of_rawAdj {u v : VComb} (h : RawAdj u v) : Adj u v := by
  cases u with
  | bin g₁ w₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases h with ⟨rfl, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
      · by_cases hg : g₁ = 1
        · subst hg
          right
          refine ⟨by simp [oV], ?_⟩
          simp [parent]
        · set a := g₁.1.getLast (fun h0 => hg (W.ext h0))
          by_cases hpre : (w₁ ++ [b]) <+: attachPt a
          · left
            have hwne : w₁ ≠ attachPt a := by
              intro heq; rw [heq] at hpre
              have hle := List.IsPrefix.length_le hpre
              simp at hle
            refine ⟨fun h0 => hg (by injection h0), ?_⟩
            simp [parent, hg, hwne, a, stepBin, (nextAfterPrefix_eq_some_iff w₁ (attachPt a) b).mpr hpre]
          · right
            have hwne : w₁ ++ [b] ≠ attachPt a := fun heq => hpre (by rw [heq])
            have hnone : nextAfterPrefix (w₁ ++ [b]) (attachPt a) = none := by
              cases hn : nextAfterPrefix (w₁ ++ [b]) (attachPt a) with
              | none => rfl
              | some c =>
                exact (hpre ((List.prefix_append (w₁ ++ [b]) [c]).trans
                  ((nextAfterPrefix_eq_some_iff _ _ _).mp hn))).elim
            refine ⟨fun h0 => hg (by injection h0), ?_⟩
            simp [parent, hg, hwne, a, stepBin, hnone]
      · by_cases hg : g₁ = 1
        · subst hg
          left
          refine ⟨by simp [oV], ?_⟩
          simp [parent]
        · set a := g₁.1.getLast (fun h0 => hg (W.ext h0))
          by_cases hpre : (w₂ ++ [b]) <+: attachPt a
          · right
            have hwne : w₂ ≠ attachPt a := by
              intro heq; rw [heq] at hpre
              have hle := List.IsPrefix.length_le hpre
              simp at hle
            refine ⟨fun h0 => hg (by injection h0), ?_⟩
            simp [parent, hg, hwne, a, stepBin, (nextAfterPrefix_eq_some_iff w₂ (attachPt a) b).mpr hpre]
          · left
            have hwne : w₂ ++ [b] ≠ attachPt a := fun heq => hpre (by rw [heq])
            have hnone : nextAfterPrefix (w₂ ++ [b]) (attachPt a) = none := by
              cases hn : nextAfterPrefix (w₂ ++ [b]) (attachPt a) with
              | none => rfl
              | some c =>
                exact (hpre ((List.prefix_append (w₂ ++ [b]) [c]).trans
                  ((nextAfterPrefix_eq_some_iff _ _ _).mp hn))).elim
            refine ⟨fun h0 => hg (by injection h0), ?_⟩
            simp [parent, hg, hwne, a, stepBin, hnone]
    | portal g₂ a hg₂ =>
      rcases h with ⟨rfl, rfl | rfl⟩
      · right
        exact ⟨(fun h0 => nomatch h0), rfl⟩
      · left
        have hne1 : g₂ * gen a ≠ 1 := by
          intro h1
          have hval := congrArg Subtype.val h1
          rw [mul_gen_val, if_neg (by simp [hg₂])] at hval
          have := congrArg List.length hval
          simp at this
        have hlast : (g₂ * gen a).1.getLast (fun h0 => hne1 (W.ext h0)) = a := by
          have hv : (g₂ * gen a).1 = g₂.1 ++ [a] := by
            rw [mul_gen_val, if_neg (by simp [hg₂])]
          simp [hv]
        refine ⟨fun h0 => hne1 (by injection h0), ?_⟩
        simp only [parent, dif_neg hne1, hlast, ite_true]
        congr 1
        rw [mul_assoc, gen_mul_self, mul_one]
  | portal g₁ a hg₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases h with ⟨rfl, rfl | rfl⟩
      · left; exact ⟨(fun h0 => nomatch h0), rfl⟩
      · right
        have hne1 : g₁ * gen a ≠ 1 := by
          intro h1
          have hval := congrArg Subtype.val h1
          rw [mul_gen_val, if_neg (by simp [hg₁])] at hval
          have := congrArg List.length hval
          simp at this
        have hlast : (g₁ * gen a).1.getLast (fun h0 => hne1 (W.ext h0)) = a := by
          have hv : (g₁ * gen a).1 = g₁.1 ++ [a] := by
            rw [mul_gen_val, if_neg (by simp [hg₁])]
          simp [hv]
        refine ⟨fun h0 => hne1 (by injection h0), ?_⟩
        simp only [parent, dif_neg hne1, hlast, ite_true]
        congr 1
        rw [mul_assoc, gen_mul_self, mul_one]
    | portal _ _ _ => cases h

lemma adj_iff_rawAdj (u v : VComb) : Adj u v ↔ RawAdj u v :=
  ⟨fun h => h.elim (fun ⟨hu, hp⟩ => hp ▸ rawAdj_of_parent hu)
                   (fun ⟨hv, hp⟩ => rawAdj_symm (hp ▸ rawAdj_of_parent hv)),
   adj_of_rawAdj⟩

lemma rawAdj_smul (h : W) {u v : VComb} (hadj : RawAdj u v) : RawAdj (h • u) (h • v) := by
  cases u with
  | bin g₁ w₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases hadj with ⟨rfl, hw⟩
      exact ⟨rfl, hw⟩
    | portal g₂ a hg₂ =>
      rcases hadj with ⟨rfl, hg | hg⟩
      · rw [hg]
        refine ⟨rfl, ?_⟩
        unfold canonRep
        split_ifs
        · right; rw [mul_assoc, gen_mul_self, mul_one]
        · left; rfl
      · rw [hg]
        refine ⟨rfl, ?_⟩
        unfold canonRep
        split_ifs
        · left; rw [mul_assoc]
        · right; rw [mul_assoc]
  | portal g₁ a hg₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases hadj with ⟨rfl, hg | hg⟩
      · rw [hg]
        refine ⟨rfl, ?_⟩
        unfold canonRep
        split_ifs
        · right; rw [mul_assoc, gen_mul_self, mul_one]
        · left; rfl
      · rw [hg]
        refine ⟨rfl, ?_⟩
        unfold canonRep
        split_ifs
        · left; rw [mul_assoc]
        · right; rw [mul_assoc]
    | portal _ _ _ => cases hadj

lemma adj_smul (h : W) {u v : VComb} (hadj : Adj u v) : Adj (h • u) (h • v) :=
  (adj_iff_rawAdj _ _).mpr (rawAdj_smul h ((adj_iff_rawAdj _ _).mp hadj))

-- Edge weight depends only on the unordered pair
def rawEdgeLen : VComb → VComb → ℝ
  | VComb.bin _ _, VComb.bin _ _ => 1
  | VComb.bin _ _, VComb.portal _ a _ => stemLen a
  | VComb.portal _ a _, VComb.bin _ _ => stemLen a
  | VComb.portal _ _ _, VComb.portal _ _ _ => 0

lemma rawEdgeLen_symm (u v : VComb) : rawEdgeLen u v = rawEdgeLen v u := by
  cases u <;> cases v <;> rfl

lemma rawEdgeLen_smul (h : W) (u v : VComb) : rawEdgeLen (h • u) (h • v) = rawEdgeLen u v := by
  cases u <;> cases v <;> rfl

lemma pLen_eq_rawEdgeLen {v : VComb} (hv : v ≠ oV) : pLen v = rawEdgeLen v (parent v) := by
  cases v with
  | bin g w =>
    by_cases hg : g = 1
    · subst hg
      have hw : w ≠ [] := fun h0 => hv (by subst h0; rfl)
      simp [pLen, parent, hw, rawEdgeLen]
    · set a := g.1.getLast (fun h0 => hg (W.ext h0))
      by_cases hw : w = attachPt a
      · simp [pLen, parent, hg, a, hw, rawEdgeLen]
      · simp [pLen, parent, hg, a, hw, rawEdgeLen]
  | portal g a hg =>
    simp [pLen, parent, rawEdgeLen]

-- Edge bijection induced by h : W on non-root vertices (edges {parent v, v})
abbrev EdgeV := {v : VComb // v ≠ oV}

def edgeMapFun (h : W) (v : EdgeV) : EdgeV :=
  let u₁ := h • v.1
  let u₂ := h • parent v.1
  if hu : u₁ ≠ oV ∧ parent u₁ = u₂ then ⟨u₁, hu.1⟩
  else
    have hadj : Adj u₁ u₂ := adj_smul h (Or.inl ⟨v.2, rfl⟩)
    ⟨u₂, (hadj.resolve_left hu).1⟩

lemma edgeMapFun_pair (h : W) (v : EdgeV) :
    ((edgeMapFun h v).1 = h • v.1 ∧ parent (edgeMapFun h v).1 = h • parent v.1) ∨
    ((edgeMapFun h v).1 = h • parent v.1 ∧ parent (edgeMapFun h v).1 = h • v.1) := by
  unfold edgeMapFun
  dsimp only
  split_ifs with hu
  · left; exact ⟨rfl, hu.2⟩
  · right
    have hadj : Adj (h • v.1) (h • parent v.1) := adj_smul h (Or.inl ⟨v.2, rfl⟩)
    exact ⟨rfl, (hadj.resolve_left hu).2⟩

lemma edgeMapFun_pLen (h : W) (v : EdgeV) : pLen (edgeMapFun h v).1 = pLen v.1 := by
  rw [pLen_eq_rawEdgeLen (edgeMapFun h v).2, pLen_eq_rawEdgeLen v.2]
  rcases edgeMapFun_pair h v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1, rawEdgeLen_smul]
  · rw [h2, h1, rawEdgeLen_symm, rawEdgeLen_smul]

lemma edgeMapFun_one (v : EdgeV) : edgeMapFun 1 v = v := by
  apply Subtype.ext
  rcases edgeMapFun_pair 1 v with ⟨h1, _⟩ | ⟨h1, h2⟩
  · simpa using h1
  · exfalso
    rw [one_smul] at h1 h2
    have := parent_ne_of_parent_eq v.2 rfl
    exact this ⟨by rw [← h1]; exact (edgeMapFun 1 v).2, by rw [← h1]; exact h2⟩

lemma edgeMapFun_mul (h₁ h₂ : W) (v : EdgeV) :
    edgeMapFun (h₁ * h₂) v = edgeMapFun h₁ (edgeMapFun h₂ v) := by
  apply Subtype.ext
  set e12 := edgeMapFun (h₁ * h₂) v
  set e2 := edgeMapFun h₂ v
  set e1 := edgeMapFun h₁ e2
  have hp12 := edgeMapFun_pair (h₁ * h₂) v
  have hp2 := edgeMapFun_pair h₂ v
  have hp1 := edgeMapFun_pair h₁ e2
  have hsame : (e12.1 = e1.1 ∧ parent e12.1 = parent e1.1) ∨
      (e12.1 = parent e1.1 ∧ parent e12.1 = e1.1) := by
    rcases hp12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases hp2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases hp1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
    · simp only [e2] at c1 c2
      try rw [b2] at c1
      try rw [b2] at c2
      try rw [b1] at c1
      try rw [b1] at c2
      rw [← mul_smul] at c1 c2
      first
      | exact Or.inl ⟨a1.trans c1.symm, a2.trans c2.symm⟩
      | exact Or.inr ⟨a1.trans c2.symm, a2.trans c1.symm⟩
  rcases hsame with ⟨heq, _⟩ | ⟨h1, h2⟩
  · exact heq
  · exfalso
    exact parent_ne_of_parent_eq e1.2 rfl ⟨by rw [← h1]; exact e12.2, by rw [← h1]; exact h2⟩

def edgeMap (h : W) : EdgeV ≃ EdgeV where
  toFun := edgeMapFun h
  invFun := edgeMapFun h⁻¹
  left_inv v := by rw [← edgeMapFun_mul, inv_mul_cancel, edgeMapFun_one]
  right_inv v := by rw [← edgeMapFun_mul, mul_inv_cancel, edgeMapFun_one]

-- Ancestor relation, combinatorial depth, and vertex L1 embeddings
def isAnc (e : VComb) : VComb → Bool :=
  wf_rankLt.fix fun x ih =>
    if x = e then true
    else if hx : x = oV then false
    else ih (parent x) (rankLt_parent hx)

lemma isAnc_eq (e x : VComb) :
    isAnc e x = if x = e then true else if x = oV then false else isAnc e (parent x) := by
  unfold isAnc
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

lemma isAnc_self (e : VComb) : isAnc e e = true := by
  rw [isAnc_eq, if_pos rfl]

lemma isAnc_oV_of_ne {e : VComb} (he : e ≠ oV) : isAnc e oV = false := by
  rw [isAnc_eq, if_neg (Ne.symm he), if_pos rfl]

lemma rankLt_or_eq_of_isAnc {e x : VComb} (h : isAnc e x = true) : e = x ∨ rankLt e x := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    rw [isAnc_eq] at h
    by_cases hxe : x = e
    · exact Or.inl hxe.symm
    · rw [if_neg hxe] at h
      by_cases hxo : x = oV
      · rw [if_pos hxo] at h; cases h
      · rw [if_neg hxo] at h
        right
        rcases ih (parent x) (rankLt_parent hxo) h with rfl | hlt
        · exact rankLt_parent hxo
        · exact rankLt_trans hlt (rankLt_parent hxo)

lemma isAnc_parent_self {e : VComb} (he : e ≠ oV) : isAnc e (parent e) = false := by
  cases h : isAnc e (parent e) with
  | false => rfl
  | true =>
    exfalso
    rcases rankLt_or_eq_of_isAnc h with heq | hlt
    · have := rankLt_parent he; rw [← heq] at this; exact rankLt_irrefl e this
    · exact rankLt_irrefl e (rankLt_trans hlt (rankLt_parent he))

lemma isAnc_of_adj_ne {e a b : VComb} (hadj : Adj a b)
    (hne : ¬ ((a = e ∧ b = parent e) ∨ (b = e ∧ a = parent e))) :
    isAnc e a = isAnc e b := by
  rcases hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · have hae : a ≠ e := fun h0 => hne (Or.inl ⟨h0, by rw [h0]⟩)
    rw [isAnc_eq e a, if_neg hae, if_neg ha]
  · have hbe : b ≠ e := fun h0 => hne (Or.inr ⟨h0, by rw [h0]⟩)
    rw [isAnc_eq e b, if_neg hbe, if_neg hb]

-- Key Side-of-Edge Lemma for any group element h : W
lemma isAnc_smul (h : W) (v : EdgeV) (x : VComb) :
    isAnc (edgeMap h v).1 (h • x) = xor (isAnc v.1 x) (isAnc (edgeMap h v).1 (h • oV)) := by
  set u := edgeMap h v
  have hupair : (u.1 = h • v.1 ∧ parent u.1 = h • parent v.1) ∨
      (u.1 = h • parent v.1 ∧ parent u.1 = h • v.1) := edgeMapFun_pair h v
  induction x using wf_rankLt.induction with
  | h x ih =>
    by_cases hxo : x = oV
    · subst hxo
      rw [isAnc_oV_of_ne v.2, Bool.false_xor]
    · have hadj : Adj (h • x) (h • parent x) := adj_smul h (Or.inl ⟨hxo, rfl⟩)
      by_cases hxv : x = v.1
      · subst hxv
        have hih := ih (parent v.1) (rankLt_parent v.2)
        rw [isAnc_self v.1, Bool.true_xor]
        rw [isAnc_parent_self v.2, Bool.false_xor] at hih
        rcases hupair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change isAnc u.1 (h • v.1) = !(isAnc u.1 (h • oV))
          rw [← h1, isAnc_self]
          rw [← h2, isAnc_parent_self u.2] at hih
          rw [← hih]; rfl
        · change isAnc u.1 (h • v.1) = !(isAnc u.1 (h • oV))
          rw [← h2, isAnc_parent_self u.2]
          rw [← h1, isAnc_self] at hih
          rw [← hih]; rfl
      · have hne_edge : ¬ ((h • x = u.1 ∧ h • parent x = parent u.1) ∨
            (h • parent x = u.1 ∧ h • x = parent u.1)) := by
          have hinj : Function.Injective (fun y : VComb => h • y) :=
            MulAction.injective h
          rcases hupair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
            · exact hxv (hinj (c1.trans h1))
            · have hpv : parent x = v.1 := hinj (c1.trans h1)
              have hxv' : x = parent v.1 := hinj (c2.trans h2)
              exact parent_ne_of_parent_eq v.2 hxv'.symm ⟨hxo, hpv⟩
          · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
            · have hxv' : x = parent v.1 := hinj (c1.trans h1)
              have hpv : parent x = v.1 := hinj (c2.trans h2)
              exact parent_ne_of_parent_eq v.2 hxv'.symm ⟨hxo, hpv⟩
            · exact hxv (hinj (c2.trans h2))
        have hsame := isAnc_of_adj_ne hadj hne_edge
        rw [hsame, ih (parent x) (rankLt_parent hxo)]
        rw [isAnc_eq v.1 x, if_neg hxv, if_neg hxo]

-- Combinatorial depth and ancestor finset
def combDepth : VComb → ℕ :=
  wf_rankLt.fix fun x ih =>
    if hx : x = oV then 0 else ih (parent x) (rankLt_parent hx) + 1

lemma combDepth_oV : combDepth oV = 0 := by
  unfold combDepth; rw [WellFounded.fix_eq]; simp

lemma combDepth_of_ne {x : VComb} (hx : x ≠ oV) : combDepth x = combDepth (parent x) + 1 := by
  unfold combDepth; rw [WellFounded.fix_eq]; simp [hx]

noncomputable def vertVec : VComb → (VComb →₀ ℝ) :=
  wf_rankLt.fix fun x ih =>
    if hx : x = oV then 0
    else ih (parent x) (rankLt_parent hx) + Finsupp.single x (pLen x)

lemma vertVec_oV : vertVec oV = 0 := by
  unfold vertVec; rw [WellFounded.fix_eq]; simp

lemma vertVec_of_ne {x : VComb} (hx : x ≠ oV) :
    vertVec x = vertVec (parent x) + Finsupp.single x (pLen x) := by
  unfold vertVec; rw [WellFounded.fix_eq]; simp [hx]

lemma vertVec_apply (x u : VComb) :
    vertVec x u = if u ≠ oV ∧ isAnc u x = true then pLen u else 0 := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    by_cases hxo : x = oV
    · subst hxo
      rw [vertVec_oV, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h
      · rw [isAnc_oV_of_ne h.1] at h; cases h.2
      · rfl
    · rw [vertVec_of_ne hxo, Finsupp.add_apply, ih (parent x) (rankLt_parent hxo),
        Finsupp.single_apply]
      by_cases hxu : x = u
      · subst hxu
        have hp : isAnc x (parent x) = false := isAnc_parent_self hxo
        simp [hxo, hp, isAnc_self]
      · rw [if_neg hxu, add_zero]
        have hu : isAnc u x = isAnc u (parent x) := by
          rw [isAnc_eq u x, if_neg hxu, if_neg hxo]
        rw [hu]

lemma vertVec_apply_oV (x : VComb) : vertVec x oV = 0 := by
  rw [vertVec_apply]; simp

lemma vertVec_nonneg (x u : VComb) : 0 ≤ vertVec x u := by
  rw [vertVec_apply]
  split_ifs with h
  · exact le_of_lt (pLen_pos h.1)
  · rfl

lemma vertVec_le_pLen (x u : VComb) : vertVec x u ≤ pLen u := by
  rw [vertVec_apply]
  split_ifs with h
  · exact le_rfl
  · by_cases hu : u = oV
    · subst hu; simp [pLen, oV]
    · exact le_of_lt (pLen_pos hu)

lemma vertVec_injective : Function.Injective vertVec := by
  intro x y hxy
  by_contra hne
  have h1 : ∀ u, u ≠ oV → (isAnc u x = true ↔ isAnc u y = true) := by
    intro u hu
    have hval := congrArg (fun f : VComb →₀ ℝ => f u) hxy
    rw [vertVec_apply, vertVec_apply] at hval
    have hp := pLen_pos hu
    by_cases hx : isAnc u x = true <;> by_cases hy : isAnc u y = true <;>
      simp [hu, hx, hy] at hval ⊢ <;> linarith
  by_cases hxo : x = oV
  · subst hxo
    have hyo : y ≠ oV := Ne.symm hne
    have := (h1 y hyo).mpr (isAnc_self y)
    rw [isAnc_oV_of_ne hyo] at this; cases this
  · by_cases hyo : y = oV
    · subst hyo
      have := (h1 x hxo).mp (isAnc_self x)
      rw [isAnc_oV_of_ne hxo] at this; cases this
    · have hxy_anc : isAnc x y = true := (h1 x hxo).mp (isAnc_self x)
      have hyx_anc : isAnc y x = true := (h1 y hyo).mpr (isAnc_self y)
      rcases rankLt_or_eq_of_isAnc hxy_anc with rfl | hlt1
      · exact hne rfl
      · rcases rankLt_or_eq_of_isAnc hyx_anc with rfl | hlt2
        · exact hne rfl
        · exact rankLt_irrefl x (rankLt_trans hlt1 hlt2)

-- L1 Metric on TreePt
def InTree (f : VComb →₀ ℝ) : Prop :=
  f = 0 ∨ ∃ (v : VComb), v ≠ oV ∧ ∃ t : ℝ, 0 < t ∧ t ≤ pLen v ∧
    f = vertVec (parent v) + Finsupp.single v t

lemma vertVec_inTree (v : VComb) : InTree (vertVec v) := by
  by_cases hv : v = oV
  · left; rw [hv, vertVec_oV]
  · right
    exact ⟨v, hv, pLen v, pLen_pos hv, le_rfl, vertVec_of_ne hv⟩

abbrev TreePt := {f : VComb →₀ ℝ // InTree f}

noncomputable def l1Dist (f g : VComb →₀ ℝ) : ℝ :=
  ∑ u ∈ f.support ∪ g.support, |f u - g u|

lemma l1Dist_eq_sum {f g : VComb →₀ ℝ} {S : Finset VComb}
    (hS : f.support ∪ g.support ⊆ S) :
    l1Dist f g = ∑ u ∈ S, |f u - g u| := by
  unfold l1Dist
  apply Finset.sum_subset hS
  intro u _ hu
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hu
  simp [hu.1, hu.2]

lemma l1Dist_self (f : VComb →₀ ℝ) : l1Dist f f = 0 := by
  simp [l1Dist]

lemma l1Dist_comm (f g : VComb →₀ ℝ) : l1Dist f g = l1Dist g f := by
  simp only [l1Dist, Finset.union_comm, abs_sub_comm]

lemma l1Dist_triangle (f g h : VComb →₀ ℝ) : l1Dist f h ≤ l1Dist f g + l1Dist g h := by
  set S := f.support ∪ g.support ∪ h.support
  rw [l1Dist_eq_sum (S := S) (by intro x hx; simp [S]; simp at hx; tauto)]
  rw [l1Dist_eq_sum (S := S) (by intro x hx; simp [S]; simp at hx; tauto)]
  rw [l1Dist_eq_sum (S := S) (by intro x hx; simp [S]; simp at hx; tauto)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  exact abs_sub_le (f u) (g u) (h u)

lemma eq_of_l1Dist_eq_zero {f g : VComb →₀ ℝ} (h : l1Dist f g = 0) : f = g := by
  ext u
  by_cases hu : u ∈ f.support ∪ g.support
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (f x - g x))).mp h u hu
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hu
    rw [hu.1, hu.2]

noncomputable instance : MetricSpace TreePt where
  dist x y := l1Dist x.1 y.1
  dist_self x := l1Dist_self x.1
  dist_comm x y := l1Dist_comm x.1 y.1
  dist_triangle x y z := l1Dist_triangle x.1 y.1 z.1
  eq_of_dist_eq_zero h := Subtype.ext (eq_of_l1Dist_eq_zero h)

noncomputable def oPt : TreePt := ⟨0, Or.inl rfl⟩

noncomputable def vertPt (v : VComb) : TreePt := ⟨vertVec v, vertVec_inTree v⟩

lemma treePt_apply_oV (x : TreePt) : x.1 oV = 0 := by
  rcases x.2 with h0 | ⟨v, hv, t, _, _, hf⟩
  · simp [h0]
  · rw [hf, Finsupp.add_apply, vertVec_apply_oV, Finsupp.single_eq_of_ne (Ne.symm hv), add_zero]

lemma treePt_nonneg (x : TreePt) (u : VComb) : 0 ≤ x.1 u := by
  rcases x.2 with h0 | ⟨v, hv, t, ht, _, hf⟩
  · simp [h0]
  · rw [hf, Finsupp.add_apply, Finsupp.single_apply]
    have := vertVec_nonneg (parent v) u
    split_ifs <;> linarith

lemma dist_oPt (x : TreePt) : dist oPt x = ∑ u ∈ x.1.support, x.1 u := by
  change l1Dist 0 x.1 = _
  simp only [l1Dist, Finsupp.support_zero, Finset.empty_union, Finsupp.coe_zero, Pi.zero_apply,
    zero_sub, abs_neg]
  apply Finset.sum_congr rfl
  intro u _
  exact abs_of_nonneg (treePt_nonneg x u)

-- W-action on VComb →₀ ℝ and TreePt as isometries
noncomputable def actVec (h : W) (f : VComb →₀ ℝ) : VComb →₀ ℝ :=
  Finsupp.onFinset
    ((vertVec (h • oV)).support ∪ f.support.image (fun v => if hv : v = oV then oV else (edgeMap h ⟨v, hv⟩).1))
    (fun u =>
      if hu : u = oV then 0
      else if isAnc u (h • oV) then pLen u - f ((edgeMap h).symm ⟨u, hu⟩).1
      else f ((edgeMap h).symm ⟨u, hu⟩).1)
    (by
      intro u hne
      simp only [Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff]
      by_cases hu : u = oV
      · simp [hu] at hne
      · by_cases hanc : isAnc u (h • oV) = true
        · left
          rw [vertVec_apply, if_pos ⟨hu, hanc⟩]
          exact ne_of_gt (pLen_pos hu)
        · right
          have hancf : isAnc u (h • oV) = false := Bool.eq_false_iff.mpr hanc
          simp only [dif_neg hu, hancf, Bool.false_eq_true, ↓reduceIte] at hne
          set v := (edgeMap h).symm ⟨u, hu⟩
          refine ⟨v.1, hne, ?_⟩
          simp [v.2, v])

lemma actVec_apply (h : W) (f : VComb →₀ ℝ) (u : VComb) :
    actVec h f u =
      if hu : u = oV then 0
      else if isAnc u (h • oV) then pLen u - f ((edgeMap h).symm ⟨u, hu⟩).1
      else f ((edgeMap h).symm ⟨u, hu⟩).1 := rfl

lemma actVec_vertVec (h : W) (w : VComb) : actVec h (vertVec w) = vertVec (h • w) := by
  ext u
  rw [actVec_apply, vertVec_apply]
  by_cases hu : u = oV
  · simp [hu]
  · simp only [dif_neg hu]
    set v := (edgeMap h).symm ⟨u, hu⟩
    have huv : edgeMap h v = ⟨u, hu⟩ := (edgeMap h).apply_symm_apply ⟨u, hu⟩
    have hanc := isAnc_smul h v w
    rw [huv] at hanc
    have hplen : pLen v.1 = pLen u := by
      have := edgeMapFun_pLen h v
      change pLen (edgeMap h v).1 = pLen v.1 at this
      rw [huv] at this
      exact this.symm
    rw [vertVec_apply]
    simp only [hu, v.2, ne_eq, not_false_eq_true, true_and]
    cases ha1 : isAnc u (h • oV) <;> cases ha2 : isAnc v.1 w <;>
      simp [ha1, ha2, hanc, hplen]

lemma actVec_inTree (h : W) {f : VComb →₀ ℝ} (hf : InTree f) : InTree (actVec h f) := by
  rcases hf with rfl | ⟨v, hv, t, ht0, htle, rfl⟩
  · rw [← vertVec_oV, actVec_vertVec]
    exact vertVec_inTree (h • oV)
  · set u := edgeMap h ⟨v, hv⟩
    have hupair : (u.1 = h • v ∧ parent u.1 = h • parent v) ∨
        (u.1 = h • parent v ∧ parent u.1 = h • v) := edgeMapFun_pair h ⟨v, hv⟩
    have hplen : pLen u.1 = pLen v := edgeMapFun_pLen h ⟨v, hv⟩
    have hsymm : (edgeMap h).symm u = ⟨v, hv⟩ := (edgeMap h).symm_apply_apply ⟨v, hv⟩
    by_cases hflip : isAnc u.1 (h • oV) = true
    · have hpair : h • parent v = u.1 ∧ h • v = parent u.1 := by
        rcases hupair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso
          have := isAnc_smul h ⟨v, hv⟩ (parent v)
          change isAnc u.1 (h • parent v) = _ at this
          rw [← h2, isAnc_parent_self u.2, isAnc_parent_self hv, Bool.false_xor] at this
          change false = isAnc u.1 (h • oV) at this
          rw [hflip] at this; cases this
        · exact ⟨h1.symm, h2.symm⟩
      have heq : actVec h (vertVec (parent v) + Finsupp.single v t) =
          vertVec (parent u.1) + Finsupp.single u.1 (pLen u.1 - t) := by
        ext z
        rw [actVec_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hzu : z = u.1
        · subst hzu
          rw [dif_neg u.2, if_pos hflip, hsymm, Finsupp.add_apply, Finsupp.single_eq_same,
            vertVec_apply, if_neg (by simp [isAnc_parent_self hv]), zero_add,
            vertVec_apply, if_neg (by simp [isAnc_parent_self u.2]), zero_add, if_pos rfl]
        · rw [if_neg (Ne.symm hzu), add_zero]
          have hveq : actVec h (vertVec (parent v) + Finsupp.single v t) z =
              actVec h (vertVec (parent v)) z := by
            rw [actVec_apply, actVec_apply]
            by_cases hzo : z = oV
            · simp [hzo]
            · simp only [dif_neg hzo]
              have hne : v ≠ ((edgeMap h).symm ⟨z, hzo⟩).1 := by
                intro heqv
                have hsub : (edgeMap h).symm ⟨z, hzo⟩ = ⟨v, hv⟩ := Subtype.ext heqv.symm
                have := congrArg (fun x => (edgeMap h x).1) hsub
                simp at this
                exact hzu this
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero]
          rw [← actVec_apply, hveq, actVec_vertVec, hpair.1, vertVec_of_ne u.2,
            Finsupp.add_apply, Finsupp.single_eq_of_ne hzu, add_zero]
      rw [heq]
      by_cases hlt : t < pLen v
      · right
        exact ⟨u.1, u.2, pLen u.1 - t, by linarith, by linarith, rfl⟩
      · have hteq : t = pLen v := le_antisymm htle (not_lt.mp hlt)
        rw [hteq, hplen, sub_self, Finsupp.single_zero, add_zero]
        exact vertVec_inTree (parent u.1)
    · have hflipf : isAnc u.1 (h • oV) = false := Bool.eq_false_iff.mpr hflip
      have hpair : h • v = u.1 ∧ h • parent v = parent u.1 := by
        rcases hupair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm, h2.symm⟩
        · exfalso
          have := isAnc_smul h ⟨v, hv⟩ (parent v)
          change isAnc u.1 (h • parent v) = _ at this
          rw [← h1, isAnc_self u.1, isAnc_parent_self hv, Bool.false_xor] at this
          change true = isAnc u.1 (h • oV) at this
          rw [hflipf] at this; cases this
      have heq : actVec h (vertVec (parent v) + Finsupp.single v t) =
          vertVec (parent u.1) + Finsupp.single u.1 t := by
        ext z
        rw [actVec_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hzu : z = u.1
        · subst hzu
          rw [dif_neg u.2, if_neg hflip, hsymm, Finsupp.add_apply, Finsupp.single_eq_same,
            vertVec_apply, if_neg (by simp [isAnc_parent_self hv]), zero_add,
            vertVec_apply, if_neg (by simp [isAnc_parent_self u.2]), zero_add, if_pos rfl]
        · rw [if_neg (Ne.symm hzu), add_zero]
          have hveq : actVec h (vertVec (parent v) + Finsupp.single v t) z =
              actVec h (vertVec (parent v)) z := by
            rw [actVec_apply, actVec_apply]
            by_cases hzo : z = oV
            · simp [hzo]
            · simp only [dif_neg hzo]
              have hne : v ≠ ((edgeMap h).symm ⟨z, hzo⟩).1 := by
                intro heqv
                have hsub : (edgeMap h).symm ⟨z, hzo⟩ = ⟨v, hv⟩ := Subtype.ext heqv.symm
                have := congrArg (fun x => (edgeMap h x).1) hsub
                simp at this
                exact hzu this
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero]
          rw [← actVec_apply, hveq, actVec_vertVec, hpair.2]
      rw [heq]
      right
      exact ⟨u.1, u.2, t, ht0, by linarith, rfl⟩

lemma l1Dist_actVec (h : W) (f g : VComb →₀ ℝ) (hf : f oV = 0) (hg : g oV = 0) :
    l1Dist (actVec h f) (actVec h g) = l1Dist f g := by
  let S₀ : Finset VComb := (f.support ∪ g.support).erase oV
  let T₀ : Finset VComb := ((actVec h f).support ∪ (actVec h g).support).erase oV
  let S : Finset VComb := S₀ ∪ T₀.image (fun u => if hu : u = oV then oV else ((edgeMap h).symm ⟨u, hu⟩).1)
  let T : Finset VComb := S.image (fun v => if hv : v = oV then oV else (edgeMap h ⟨v, hv⟩).1)
  have ho_not_S : oV ∉ S := by
    simp only [S, S₀, T₀, Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or]
    refine ⟨fun h1 => h1.1 rfl, ?_⟩
    rintro ⟨u, hu, heq⟩
    have huo : u ≠ oV := hu.1
    rw [dif_neg huo] at heq
    exact ((edgeMap h).symm ⟨u, huo⟩).2 heq
  have hfg_sub : f.support ∪ g.support ⊆ S := by
    intro v hv
    have hvo : v ≠ oV := by
      intro h0; subst h0
      simp [Finsupp.mem_support_iff, hf, hg] at hv
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvo, hv⟩)
  have hact_sub : (actVec h f).support ∪ (actVec h g).support ⊆ T := by
    intro u hu
    have huo : u ≠ oV := by
      intro h0; subst h0
      simp [Finsupp.mem_support_iff, actVec_apply] at hu
    have huT₀ : u ∈ T₀ := Finset.mem_erase.mpr ⟨huo, hu⟩
    set v := (edgeMap h).symm ⟨u, huo⟩
    have hvS : v.1 ∈ S := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u, huT₀, by simp [huo, v]⟩)
    exact Finset.mem_image.mpr ⟨v.1, hvS, by simp [v.2, v]⟩
  rw [l1Dist_eq_sum hact_sub, l1Dist_eq_sum hfg_sub]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro v hv
    have hvo : v ≠ oV := fun h0 => ho_not_S (h0 ▸ hv)
    rw [dif_neg hvo]
    set u := edgeMap h ⟨v, hvo⟩
    rw [actVec_apply, actVec_apply, dif_neg u.2, dif_neg u.2,
      (edgeMap h).symm_apply_apply ⟨v, hvo⟩]
    split_ifs
    · have : (pLen u.1 - f v) - (pLen u.1 - g v) = -(f v - g v) := by ring
      rw [this, abs_neg]
    · rfl
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 : v₁ ≠ oV := fun h0 => ho_not_S (h0 ▸ hv₁)
    have h2 : v₂ ≠ oV := fun h0 => ho_not_S (h0 ▸ hv₂)
    dsimp only at heq
    rw [dif_neg h1, dif_neg h2] at heq
    have hsub : edgeMap h ⟨v₁, h1⟩ = edgeMap h ⟨v₂, h2⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((edgeMap h).injective hsub)

lemma actVec_one (f : VComb →₀ ℝ) (hf : f oV = 0) : actVec 1 f = f := by
  ext u
  rw [actVec_apply]
  by_cases hu : u = oV
  · subst hu; simp [hf]
  · simp only [dif_neg hu, one_smul, isAnc_oV_of_ne hu, Bool.false_eq_true, ↓reduceIte]
    change f (edgeMapFun 1⁻¹ ⟨u, hu⟩).1 = f u
    rw [inv_one, edgeMapFun_one]

lemma actVec_mul (h₁ h₂ : W) (f : VComb →₀ ℝ) (_hf : f oV = 0) :
    actVec (h₁ * h₂) f = actVec h₁ (actVec h₂ f) := by
  ext u
  rw [actVec_apply, actVec_apply]
  by_cases hu : u = oV
  · simp [hu]
  · simp only [dif_neg hu]
    set v₂ := (edgeMap h₁).symm ⟨u, hu⟩
    set v₁ := (edgeMap h₂).symm v₂
    have hv1_eq : (edgeMap (h₁ * h₂)).symm ⟨u, hu⟩ = v₁ := by
      apply (edgeMap (h₁ * h₂)).injective
      rw [(edgeMap (h₁ * h₂)).apply_symm_apply]
      symm
      change edgeMapFun (h₁ * h₂) v₁ = ⟨u, hu⟩
      rw [edgeMapFun_mul]
      change edgeMap h₁ (edgeMap h₂ v₁) = ⟨u, hu⟩
      rw [(edgeMap h₂).apply_symm_apply, (edgeMap h₁).apply_symm_apply]
    have hp1 : pLen v₂.1 = pLen u := by
      have := edgeMapFun_pLen h₁ v₂
      change pLen (edgeMap h₁ v₂).1 = pLen v₂.1 at this
      rw [(edgeMap h₁).apply_symm_apply] at this
      exact this.symm
    have hflip : isAnc u ((h₁ * h₂) • oV) = xor (isAnc v₂.1 (h₂ • oV)) (isAnc u (h₁ • oV)) := by
      have := isAnc_smul h₁ v₂ (h₂ • oV)
      rw [← mul_smul] at this
      have huv : (edgeMap h₁ v₂).1 = u := congrArg Subtype.val ((edgeMap h₁).apply_symm_apply ⟨u, hu⟩)
      rw [huv] at this
      exact this
    rw [hv1_eq, actVec_apply, dif_neg v₂.2]
    cases h1 : isAnc u (h₁ • oV) <;> cases h2 : isAnc v₂.1 (h₂ • oV) <;>
      simp [h1, h2, hflip, hp1, v₁]

noncomputable def rho (h : W) : TreePt ≃ᵢ TreePt where
  toFun x := ⟨actVec h x.1, actVec_inTree h x.2⟩
  invFun x := ⟨actVec h⁻¹ x.1, actVec_inTree h⁻¹ x.2⟩
  left_inv x := Subtype.ext (by
    change actVec h⁻¹ (actVec h x.1) = x.1
    rw [← actVec_mul _ _ _ (treePt_apply_oV x), inv_mul_cancel, actVec_one _ (treePt_apply_oV x)])
  right_inv x := Subtype.ext (by
    change actVec h (actVec h⁻¹ x.1) = x.1
    rw [← actVec_mul _ _ _ (treePt_apply_oV x), mul_inv_cancel, actVec_one _ (treePt_apply_oV x)])
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y =>
    l1Dist_actVec h x.1 y.1 (treePt_apply_oV x) (treePt_apply_oV y)

noncomputable def rhoHom : W →* (TreePt ≃ᵢ TreePt) where
  toFun := rho
  map_one' := by
    ext x u
    exact congrArg (fun f : VComb →₀ ℝ => f u) (actVec_one x.1 (treePt_apply_oV x))
  map_mul' h₁ h₂ := by
    ext x u
    exact congrArg (fun f : VComb →₀ ℝ => f u) (actVec_mul h₁ h₂ x.1 (treePt_apply_oV x))

lemma rho_oPt (h : W) : rho h oPt = vertPt (VComb.bin h []) := by
  apply Subtype.ext
  change actVec h 0 = vertVec (VComb.bin h [])
  rw [← vertVec_oV, actVec_vertVec]
  change vertVec (VComb.bin (h * 1) []) = vertVec (VComb.bin h [])
  rw [mul_one]

lemma rhoHom_injective : Function.Injective rhoHom := by
  intro g₁ g₂ h
  have ho : rho g₁ oPt = rho g₂ oPt := by
    change (rhoHom g₁) oPt = (rhoHom g₂) oPt
    rw [h]
  rw [rho_oPt, rho_oPt] at ho
  have hv := vertVec_injective (congrArg Subtype.val ho)
  injection hv

noncomputable def Gamma : Subgroup (TreePt ≃ᵢ TreePt) := rhoHom.range

-- ============================================================
-- Step 3: ProperSpace TreePt and HasCATMinusOneComparison TreePt
-- ============================================================

lemma dist_oPt_vertPt_of_ne {v : VComb} (hv : v ≠ oV) :
    dist oPt (vertPt v) = dist oPt (vertPt (parent v)) + pLen v := by
  rw [dist_oPt, dist_oPt]
  have h1 : (vertPt v).1 = vertVec (parent v) + Finsupp.single v (pLen v) := vertVec_of_ne hv
  have h0 : vertVec (parent v) v = 0 := by
    rw [vertVec_apply, if_neg (by simp [isAnc_parent_self hv])]
  have hnotmem : v ∉ (vertVec (parent v)).support := by
    simp [Finsupp.mem_support_iff, h0]
  have hsupp : (vertVec (parent v) + Finsupp.single v (pLen v)).support =
      insert v (vertVec (parent v)).support := by
    ext u
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
    by_cases huv : v = u
    · subst huv
      simp [h0, ne_of_gt (pLen_pos hv)]
    · simp [huv, Ne.symm huv]
  rw [h1, hsupp, Finset.sum_insert hnotmem]
  have hsum : ∑ u ∈ (vertVec (parent v)).support,
      (vertVec (parent v) + Finsupp.single v (pLen v)) u =
      ∑ u ∈ (vertVec (parent v)).support, vertVec (parent v) u := by
    apply Finset.sum_congr rfl
    intro u hu
    have hvu : v ≠ u := fun heq => hnotmem (heq ▸ hu)
    simp [Finsupp.add_apply, hvu]
  rw [hsum, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same, add_comm]
  rfl

lemma combDepth_le_dist_oPt_vertPt (v : VComb) : (combDepth v : ℝ) ≤ dist oPt (vertPt v) := by
  induction v using wf_rankLt.induction with
  | h v ih =>
    by_cases hv : v = oV
    · subst hv
      rw [combDepth_oV, Nat.cast_zero]
      exact dist_nonneg
    · rw [combDepth_of_ne hv, Nat.cast_add, Nat.cast_one, dist_oPt_vertPt_of_ne hv]
      have h1 := ih (parent v) (rankLt_parent hv)
      have h2 := one_le_pLen hv
      linarith

lemma dist_oPt_edge {v : VComb} (hv : v ≠ oV) {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ pLen v)
    (x : TreePt) (hx : x.1 = vertVec (parent v) + Finsupp.single v t) :
    dist oPt x = dist oPt (vertPt (parent v)) + t := by
  rw [dist_oPt, dist_oPt]
  have h0 : vertVec (parent v) v = 0 := by
    rw [vertVec_apply, if_neg (by simp [isAnc_parent_self hv])]
  have hnotmem : v ∉ (vertVec (parent v)).support := by
    simp [Finsupp.mem_support_iff, h0]
  by_cases ht : t = 0
  · subst ht
    rw [hx, Finsupp.single_zero, add_zero, add_zero]
    rfl
  · have hsupp : (vertVec (parent v) + Finsupp.single v t).support =
        insert v (vertVec (parent v)).support := by
      ext u
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
      by_cases huv : v = u
      · subst huv; simp [h0, ht]
      · simp [huv, Ne.symm huv]
    rw [hx, hsupp, Finset.sum_insert hnotmem]
    have hsum : ∑ u ∈ (vertVec (parent v)).support,
        (vertVec (parent v) + Finsupp.single v t) u =
        ∑ u ∈ (vertVec (parent v)).support, vertVec (parent v) u := by
      apply Finset.sum_congr rfl
      intro u hu
      have hvu : v ≠ u := fun heq => hnotmem (heq ▸ hu)
      simp [Finsupp.add_apply, hvu]
    rw [hsum, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same, add_comm]
    rfl

def neighbors : VComb → Finset VComb
  | VComb.bin g w =>
    if hw : w = [] then
      {VComb.bin g [false], VComb.bin g [true],
       VComb.portal (canonRep g (Sum.inl 0)) (Sum.inl 0) (endsWith_canonRep _ _),
       VComb.portal (canonRep g (Sum.inl 1)) (Sum.inl 1) (endsWith_canonRep _ _),
       VComb.portal (canonRep g (Sum.inl 2)) (Sum.inl 2) (endsWith_canonRep _ _)}
    else
      {VComb.bin g w.dropLast, VComb.bin g (w ++ [false]), VComb.bin g (w ++ [true]),
       VComb.portal (canonRep g (Sum.inr ⟨w, hw⟩)) (Sum.inr ⟨w, hw⟩) (endsWith_canonRep _ _)}
  | VComb.portal g a _ =>
    {VComb.bin g (attachPt a), VComb.bin (g * gen a) (attachPt a)}

lemma mem_neighbors_of_rawAdj {u v : VComb} (h : RawAdj u v) : v ∈ neighbors u := by
  cases u with
  | bin g₁ w₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases h with ⟨rfl, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
      · by_cases hw : w₁ = []
        · subst hw; cases b <;> simp [neighbors]
        · cases b <;> simp [neighbors, hw]
      · have hwne : w₂ ++ [b] ≠ [] := by simp
        simp [neighbors, hwne]
    | portal g₂ a hg₂ =>
      rcases h with ⟨hw, hg | hg⟩
      · rw [hg]
        have hc : canonRep g₂ a = g₂ := canonRep_eq_self hg₂
        cases a with
        | inl i =>
          have hw0 : w₁ = [] := hw
          subst hw0
          fin_cases i <;>
            (dsimp only at hc; simp only [neighbors, ↓reduceDIte, Finset.mem_insert,
              Finset.mem_singleton]; simp; exact hc.symm)
        | inr w =>
          have hw0 : w₁ = w.1 := hw
          subst hw0
          simp only [neighbors, w.2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
          simp [hc]
      · rw [hg]
        have hc : canonRep (g₂ * gen a) a = g₂ := by
          rw [canonRep_mul_gen, canonRep_eq_self hg₂]
        cases a with
        | inl i =>
          have hw0 : w₁ = [] := hw
          subst hw0
          fin_cases i <;>
            (dsimp only at hc; simp only [neighbors, ↓reduceDIte, Finset.mem_insert,
              Finset.mem_singleton]; simp; exact hc.symm)
        | inr w =>
          have hw0 : w₁ = w.1 := hw
          subst hw0
          simp only [neighbors, w.2, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
          simp [hc]
  | portal g₁ a hg₁ =>
    cases v with
    | bin g₂ w₂ =>
      rcases h with ⟨rfl, rfl | rfl⟩ <;> simp [neighbors]
    | portal _ _ _ => cases h

lemma finite_combDepth_le (N : ℕ) : ({v : VComb | combDepth v ≤ N}).Finite := by
  induction N with
  | zero =>
    have hsub : {v : VComb | combDepth v ≤ 0} ⊆ {oV} := by
      intro v hv
      by_contra hne
      have := combDepth_of_ne hne
      change combDepth v ≤ 0 at hv
      omega
    exact (Set.finite_singleton oV).subset hsub
  | succ N ih =>
    have hsub : {v : VComb | combDepth v ≤ N + 1} ⊆
        {oV} ∪ ⋃ u ∈ {u : VComb | combDepth u ≤ N}, (neighbors u : Set VComb) := by
      intro v hv
      by_cases hvo : v = oV
      · left; exact hvo
      · right
        rw [Set.mem_iUnion₂]
        have hdp : combDepth (parent v) ≤ N := by
          have := combDepth_of_ne hvo
          change combDepth v ≤ N + 1 at hv
          omega
        refine ⟨parent v, hdp, ?_⟩
        exact mem_neighbors_of_rawAdj (rawAdj_symm (rawAdj_of_parent hvo))
    exact ((Set.finite_singleton oV).union
      (ih.biUnion fun u _ => (neighbors u).finite_toSet)).subset hsub

noncomputable def edgeMapPt (v : EdgeV) (t : Set.Icc (0 : ℝ) (pLen v.1)) : TreePt :=
  ⟨vertVec (parent v.1) + Finsupp.single v.1 t.1, by
    by_cases ht : t.1 = 0
    · rw [ht, Finsupp.single_zero, add_zero]; exact vertVec_inTree (parent v.1)
    · right
      exact ⟨v.1, v.2, t.1, lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2, rfl⟩⟩

lemma isometry_edgeMapPt (v : EdgeV) : Isometry (edgeMapPt v) := by
  rw [isometry_iff_dist_eq]
  intro t₁ t₂
  change l1Dist (vertVec (parent v.1) + Finsupp.single v.1 t₁.1)
    (vertVec (parent v.1) + Finsupp.single v.1 t₂.1) = |t₁.1 - t₂.1|
  have hsub : (vertVec (parent v.1) + Finsupp.single v.1 t₁.1).support ∪
      (vertVec (parent v.1) + Finsupp.single v.1 t₂.1).support ⊆
      insert v.1 (vertVec (parent v.1)).support := by
    intro u hu
    simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert] at hu ⊢
    by_cases huv : v.1 = u
    · left; exact huv.symm
    · right; rcases hu with h1 | h1 <;> simp [huv] at h1 ⊢ <;> exact h1
  rw [l1Dist_eq_sum hsub]
  have hnotmem : v.1 ∉ (vertVec (parent v.1)).support := by
    simp [Finsupp.mem_support_iff, vertVec_apply, isAnc_parent_self v.2]
  rw [Finset.sum_insert hnotmem]
  have hzero : ∑ u ∈ (vertVec (parent v.1)).support,
      |(vertVec (parent v.1) + Finsupp.single v.1 t₁.1) u -
       (vertVec (parent v.1) + Finsupp.single v.1 t₂.1) u| = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hvu : v.1 ≠ u := fun heq => hnotmem (heq ▸ hu)
    simp [Finsupp.add_apply, hvu]
  rw [hzero, add_zero, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_same]
  ring_nf

noncomputable instance : ProperSpace TreePt := by
  refine ProperSpace.mk fun x r => ?_
  set R : ℝ := max (dist oPt x + r) 0
  set N : ℕ := Nat.floor R + 1
  have hfin : ({v : VComb | combDepth v ≤ N}).Finite := finite_combDepth_le N
  let S : Set TreePt :=
    {oPt} ∪ ⋃ v ∈ {v : VComb | combDepth v ≤ N},
      if hv : v = oV then ∅ else Set.range (edgeMapPt ⟨v, hv⟩)
  have hcompS : IsCompact S := by
    apply isCompact_singleton.union
    apply hfin.isCompact_biUnion
    intro v _
    split_ifs with hv
    · exact isCompact_empty
    · have : CompactSpace (Set.Icc (0 : ℝ) (pLen v)) :=
        isCompact_iff_compactSpace.mp isCompact_Icc
      exact isCompact_range (isometry_edgeMapPt ⟨v, hv⟩).continuous
  have hsub : Metric.closedBall x r ⊆ S := by
    intro z hz
    have hdz : dist oPt z ≤ R := by
      have h1 : dist x z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      have h2 : dist oPt z ≤ dist oPt x + dist x z := dist_triangle oPt x z
      exact le_trans (by linarith) (le_max_left _ _)
    rcases z.2 with h0 | ⟨v, hv, t, ht0, htle, hzf⟩
    · left; exact Subtype.ext h0
    · right
      rw [Set.mem_iUnion₂]
      have hdp : combDepth (parent v) ≤ Nat.floor R := by
        have hd1 : dist oPt z = dist oPt (vertPt (parent v)) + t :=
          dist_oPt_edge hv (le_of_lt ht0) htle z hzf
        have hd2 : (combDepth (parent v) : ℝ) ≤ dist oPt (vertPt (parent v)) :=
          combDepth_le_dist_oPt_vertPt (parent v)
        exact Nat.le_floor (by linarith)
      have hdv : combDepth v ≤ N := by
        rw [combDepth_of_ne hv]; omega
      refine ⟨v, hdv, ?_⟩
      rw [dif_neg hv]
      exact ⟨⟨t, le_of_lt ht0, htle⟩, Subtype.ext hzf.symm⟩
  exact hcompS.of_isClosed_subset Metric.isClosed_closedBall hsub

-- Ancestor chain properties and tree order
lemma isAnc_trans {a b c : VComb} (h1 : isAnc a b = true) (h2 : isAnc b c = true) :
    isAnc a c = true := by
  induction c using wf_rankLt.induction with
  | h c ih =>
    by_cases hcb : c = b
    · subst hcb; exact h1
    · rw [isAnc_eq b c, if_neg hcb] at h2
      by_cases hco : c = oV
      · rw [if_pos hco] at h2; cases h2
      · rw [if_neg hco] at h2
        rw [isAnc_eq a c]
        by_cases hca : c = a
        · rw [if_pos hca]
        · rw [if_neg hca, if_neg hco]
          exact ih (parent c) (rankLt_parent hco) h2

lemma isAnc_total_of_isAnc {a b c : VComb} (h1 : isAnc a c = true) (h2 : isAnc b c = true) :
    isAnc a b = true ∨ isAnc b a = true := by
  induction c using wf_rankLt.induction with
  | h c ih =>
    by_cases hca : c = a
    · subst hca; right; exact h2
    · by_cases hcb : c = b
      · subst hcb; left; exact h1
      · rw [isAnc_eq a c, if_neg hca] at h1
        rw [isAnc_eq b c, if_neg hcb] at h2
        by_cases hco : c = oV
        · rw [if_pos hco] at h1; cases h1
        · rw [if_neg hco] at h1 h2
          exact ih (parent c) (rankLt_parent hco) h1 h2

lemma isAnc_antisymm {a b : VComb} (h1 : isAnc a b = true) (h2 : isAnc b a = true) : a = b := by
  rcases rankLt_or_eq_of_isAnc h1 with rfl | hlt1
  · rfl
  · rcases rankLt_or_eq_of_isAnc h2 with rfl | hlt2
    · rfl
    · exact absurd (rankLt_trans hlt1 hlt2) (rankLt_irrefl a)

lemma treePt_le_pLen (x : TreePt) (u : VComb) : x.1 u ≤ pLen u := by
  rcases x.2 with h0 | ⟨v, hv, t, _, htle, hf⟩
  · rw [h0, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hu : u = oV
    · subst hu; simp [pLen, oV]
    · exact le_of_lt (pLen_pos hu)
  · rw [hf, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hvu : v = u
    · subst hvu
      rw [if_pos rfl, vertVec_apply, if_neg (by simp [isAnc_parent_self hv]), zero_add]
      exact htle
    · rw [if_neg hvu, add_zero]
      exact vertVec_le_pLen (parent v) u

lemma isAnc_parent {v : VComb} (hv : v ≠ oV) : isAnc (parent v) v = true := by
  have hne : v ≠ parent v := by
    intro heq
    have := rankLt_parent hv
    conv_rhs at this => rw [heq]
    exact rankLt_irrefl (parent v) this
  rw [isAnc_eq (parent v) v, if_neg hne, if_neg hv, isAnc_self]

lemma inTree_support_chain (x : TreePt) {u₁ u₂ : VComb}
    (h1 : 0 < x.1 u₁) (h2 : 0 < x.1 u₂) :
    isAnc u₁ u₂ = true ∨ isAnc u₂ u₁ = true := by
  rcases x.2 with h0 | ⟨v, hv, t, _, _, hf⟩
  · simp [h0] at h1
  · have hanc : ∀ u, 0 < x.1 u → isAnc u v = true := by
      intro u hu
      rw [hf, Finsupp.add_apply, Finsupp.single_apply] at hu
      by_cases hvu : v = u
      · subst hvu; exact isAnc_self v
      · rw [if_neg hvu, add_zero, vertVec_apply] at hu
        split_ifs at hu with h
        · exact isAnc_trans h.2 (isAnc_parent hv)
        · linarith
    exact isAnc_total_of_isAnc (hanc u₁ h1) (hanc u₂ h2)

lemma inTree_strict_anc_eq_pLen (x : TreePt) {u₁ u₂ : VComb}
    (h2 : 0 < x.1 u₂) (hu1 : u₁ ≠ oV) (hanc : isAnc u₁ u₂ = true) (hne : u₁ ≠ u₂) :
    x.1 u₁ = pLen u₁ := by
  rcases x.2 with h0 | ⟨v, hv, t, _, _, hf⟩
  · simp [h0] at h2
  · have hu2v : isAnc u₂ v = true := by
      rw [hf, Finsupp.add_apply, Finsupp.single_apply] at h2
      by_cases hvu : v = u₂
      · subst hvu; exact isAnc_self v
      · rw [if_neg hvu, add_zero, vertVec_apply] at h2
        split_ifs at h2 with h
        · exact isAnc_trans h.2 (isAnc_parent hv)
        · linarith
    have hu1v : isAnc u₁ v = true := isAnc_trans hanc hu2v
    have hu1_ne_v : u₁ ≠ v := by
      intro heq; subst heq
      exact hne (isAnc_antisymm hanc hu2v)
    have hu1p : isAnc u₁ (parent v) = true := by
      rw [isAnc_eq u₁ v, if_neg (Ne.symm hu1_ne_v), if_neg hv] at hu1v
      exact hu1v
    rw [hf, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hu1_ne_v), add_zero,
      vertVec_apply, if_pos ⟨hu1, hu1p⟩]

def treeLe (x y : TreePt) : Prop := ∀ u : VComb, x.1 u ≤ y.1 u

lemma dist_of_treeLe {x y : TreePt} (h : treeLe x y) : dist x y = dist oPt y - dist oPt x := by
  set S := x.1.support ∪ y.1.support
  have h1 : dist x y = ∑ u ∈ S, (y.1 u - x.1 u) := by
    change l1Dist x.1 y.1 = _
    rw [l1Dist_eq_sum (S := S) (subset_refl _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h u))]
  have h2 : dist oPt x = ∑ u ∈ S, x.1 u := by
    rw [dist_oPt]
    exact Finset.sum_subset Finset.subset_union_left (fun u _ hu => by
      simp [Finsupp.mem_support_iff] at hu; exact hu)
  have h3 : dist oPt y = ∑ u ∈ S, y.1 u := by
    rw [dist_oPt]
    exact Finset.sum_subset Finset.subset_union_right (fun u _ hu => by
      simp [Finsupp.mem_support_iff] at hu; exact hu)
  rw [h1, h2, h3, Finset.sum_sub_distrib]

lemma treeLe_total_of_le {x z y : TreePt} (hx : treeLe x y) (hz : treeLe z y) :
    treeLe x z ∨ treeLe z x := by
  by_contra hnot
  unfold treeLe at hnot
  push Not at hnot
  rcases hnot with ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
  have hx1 : 0 < x.1 u₁ := lt_of_le_of_lt (treePt_nonneg z u₁) h1
  have hz2 : 0 < z.1 u₂ := lt_of_le_of_lt (treePt_nonneg x u₂) h2
  have hy1 : 0 < y.1 u₁ := lt_of_lt_of_le hx1 (hx u₁)
  have hy2 : 0 < y.1 u₂ := lt_of_lt_of_le hz2 (hz u₂)
  have hu1o : u₁ ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hx1; exact lt_irrefl 0 hx1
  have hu2o : u₂ ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hz2; exact lt_irrefl 0 hz2
  rcases inTree_support_chain y hy1 hy2 with h12 | h21
  · by_cases heq : u₁ = u₂
    · subst heq; linarith
    · have hzu1 := inTree_strict_anc_eq_pLen z hz2 hu1o h12 heq
      have := treePt_le_pLen x u₁
      linarith
  · by_cases heq : u₂ = u₁
    · subst heq; linarith
    · have hxu2 := inTree_strict_anc_eq_pLen x hx1 hu2o h21 heq
      have := treePt_le_pLen z u₂
      linarith

lemma eq_of_treeLe_of_dist_eq {x z y : TreePt} (hx : treeLe x y) (hz : treeLe z y)
    (hd : dist oPt x = dist oPt z) : x = z := by
  rcases treeLe_total_of_le hx hz with hxz | hzx
  · exact dist_eq_zero.mp (by rw [dist_of_treeLe hxz, hd, sub_self])
  · exact (dist_eq_zero.mp (by rw [dist_of_treeLe hzx, hd, sub_self])).symm

-- Truncation along the unique geodesic from oPt to x
noncomputable def mkEdgePt (v : VComb) (hv : v ≠ oV) (t : ℝ) (ht0 : 0 < t) (htle : t ≤ pLen v) :
    TreePt :=
  ⟨vertVec (parent v) + Finsupp.single v t, Or.inr ⟨v, hv, t, ht0, htle, rfl⟩⟩

noncomputable def truncVert : VComb → ℝ → TreePt :=
  wf_rankLt.fix fun v ih s =>
    if hv : v = oV then oPt
    else if hsp : s ≤ dist oPt (vertPt (parent v)) then
      ih (parent v) (rankLt_parent hv) s
    else
      mkEdgePt v hv (min (s - dist oPt (vertPt (parent v))) (pLen v))
        (lt_min (by linarith) (pLen_pos hv)) (min_le_right _ _)

lemma truncVert_spec (v : VComb) {s : ℝ} (hs0 : 0 ≤ s) (hsle : s ≤ dist oPt (vertPt v)) :
    treeLe (truncVert v s) (vertPt v) ∧ dist oPt (truncVert v s) = s := by
  induction v using wf_rankLt.induction generalizing s with
  | h v ih =>
    unfold truncVert
    rw [WellFounded.fix_eq]
    by_cases hv : v = oV
    · subst hv
      rw [dif_pos rfl]
      have hd0 : dist oPt (vertPt oV) = 0 := by
        change dist oPt ⟨vertVec oV, _⟩ = 0
        rw [show (⟨vertVec oV, vertVec_inTree oV⟩ : TreePt) = oPt from Subtype.ext vertVec_oV,
          dist_self]
      have hs0' : s = 0 := le_antisymm (hd0 ▸ hsle) hs0
      refine ⟨fun u => ?_, by rw [dist_self, hs0']⟩
      change (0 : VComb →₀ ℝ) u ≤ vertVec oV u
      rw [vertVec_oV]
    · rw [dif_neg hv]
      have hparent_le : treeLe (vertPt (parent v)) (vertPt v) := by
        intro u
        change vertVec (parent v) u ≤ vertVec v u
        rw [vertVec_of_ne hv, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs
        · linarith [pLen_pos hv]
        · linarith
      split_ifs with hsp
      · rcases ih (parent v) (rankLt_parent hv) hs0 hsp with ⟨hle, hd⟩
        exact ⟨fun u => le_trans (hle u) (hparent_le u), hd⟩
      · have hdv : dist oPt (vertPt v) = dist oPt (vertPt (parent v)) + pLen v :=
          dist_oPt_vertPt_of_ne hv
        have ht_eq : min (s - dist oPt (vertPt (parent v))) (pLen v) =
            s - dist oPt (vertPt (parent v)) := min_eq_left (by linarith)
        have ht0 : 0 ≤ s - dist oPt (vertPt (parent v)) := by linarith
        have htle : s - dist oPt (vertPt (parent v)) ≤ pLen v := by linarith
        set p := mkEdgePt v hv (min (s - dist oPt (vertPt (parent v))) (pLen v))
          (lt_min (by linarith) (pLen_pos hv)) (min_le_right _ _)
        have hp_val : p.1 = vertVec (parent v) + Finsupp.single v (s - dist oPt (vertPt (parent v))) := by
          change vertVec (parent v) + Finsupp.single v (min _ _) = _
          rw [ht_eq]
        refine ⟨fun u => ?_, ?_⟩
        · change p.1 u ≤ vertVec v u
          rw [hp_val, vertVec_of_ne hv, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> linarith
        · have hd := dist_oPt_edge hv ht0 htle p hp_val
          linarith

noncomputable def trunc (x : TreePt) (s : ℝ) : TreePt :=
  if h0 : x.1 = 0 then oPt
  else
    let hv_ex : ∃ (v : VComb), v ≠ oV ∧ ∃ t : ℝ, 0 < t ∧ t ≤ pLen v ∧
        x.1 = vertVec (parent v) + Finsupp.single v t := x.2.resolve_left h0
    let v := Classical.choose hv_ex
    let hv := (Classical.choose_spec hv_ex).1
    if hsp : s ≤ dist oPt (vertPt (parent v)) then
      truncVert (parent v) s
    else
      mkEdgePt v hv (min (s - dist oPt (vertPt (parent v))) (pLen v))
        (lt_min (by linarith) (pLen_pos hv)) (min_le_right _ _)

lemma trunc_spec (x : TreePt) {s : ℝ} (hs0 : 0 ≤ s) (hsle : s ≤ dist oPt x) :
    treeLe (trunc x s) x ∧ dist oPt (trunc x s) = s := by
  unfold trunc
  by_cases h0 : x.1 = 0
  · rw [dif_pos h0]
    have hx0 : x = oPt := Subtype.ext h0
    subst hx0
    rw [dist_self] at hsle
    have hs : s = 0 := le_antisymm hsle hs0
    exact ⟨fun _ => le_rfl, by rw [dist_self, hs]⟩
  · rw [dif_neg h0]
    dsimp only
    set hv_ex := x.2.resolve_left h0
    set v := Classical.choose hv_ex
    have hv : v ≠ oV := (Classical.choose_spec hv_ex).1
    rcases (Classical.choose_spec hv_ex).2 with ⟨t_x, htx0, htxle, hxf⟩
    have hdx : dist oPt x = dist oPt (vertPt (parent v)) + t_x :=
      dist_oPt_edge hv (le_of_lt htx0) htxle x hxf
    have hparent_le : treeLe (vertPt (parent v)) x := by
      intro u
      change vertVec (parent v) u ≤ x.1 u
      rw [hxf, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> linarith
    by_cases hsp : s ≤ dist oPt (vertPt (parent v))
    · rw [dif_pos hsp]
      rcases truncVert_spec (parent v) hs0 hsp with ⟨hle, hd⟩
      exact ⟨fun u => le_trans (hle u) (hparent_le u), hd⟩
    · rw [dif_neg hsp]
      have ht_eq : min (s - dist oPt (vertPt (parent v))) (pLen v) =
          s - dist oPt (vertPt (parent v)) := min_eq_left (by linarith)
      have ht0 : 0 ≤ s - dist oPt (vertPt (parent v)) := by linarith
      have htle : s - dist oPt (vertPt (parent v)) ≤ pLen v := by linarith
      set p := mkEdgePt v hv (min (s - dist oPt (vertPt (parent v))) (pLen v))
        (lt_min (by linarith) (pLen_pos hv)) (min_le_right _ _)
      have hp_val : p.1 = vertVec (parent v) + Finsupp.single v (s - dist oPt (vertPt (parent v))) := by
        change vertVec (parent v) + Finsupp.single v (min _ _) = _
        rw [ht_eq]
      refine ⟨fun u => ?_, ?_⟩
      · rw [hp_val, hxf, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> linarith
      · have hd := dist_oPt_edge hv ht0 htle p hp_val
        linarith

lemma eq_trunc_of_treeLe {z x : TreePt} (h : treeLe z x) : z = trunc x (dist oPt z) := by
  have hdle : dist oPt z ≤ dist oPt x := by
    have := dist_of_treeLe h
    have := dist_nonneg (x := z) (y := x)
    linarith
  rcases trunc_spec x dist_nonneg hdle with ⟨htle, htd⟩
  exact eq_of_treeLe_of_dist_eq h htle htd.symm

lemma trunc_zero (x : TreePt) : trunc x 0 = oPt := by
  have h := eq_trunc_of_treeLe (z := oPt) (x := x) (fun u => treePt_nonneg x u)
  rw [dist_self] at h
  exact h.symm

lemma trunc_self (x : TreePt) : trunc x (dist oPt x) = x :=
  (eq_trunc_of_treeLe (z := x) (x := x) (fun _ => le_rfl)).symm

lemma dist_trunc (x : TreePt) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ dist oPt x) :
    dist (trunc x s₁) (trunc x s₂) = s₂ - s₁ := by
  rcases trunc_spec x h1 (le_trans h12 h2) with ⟨hle1, hd1⟩
  rcases trunc_spec x (le_trans h1 h12) h2 with ⟨hle2, hd2⟩
  rcases treeLe_total_of_le hle1 hle2 with hlt | hgt
  · rw [dist_of_treeLe hlt, hd1, hd2]
  · have h0 := dist_of_treeLe hgt
    have hn : 0 ≤ dist (trunc x s₂) (trunc x s₁) := dist_nonneg
    have heq : s₁ = s₂ := by linarith
    subst heq; rw [dist_self, sub_self]

-- Coordinatewise meet in TreePt
noncomputable def meetVec (x y : TreePt) : VComb →₀ ℝ :=
  Finsupp.onFinset (x.1.support ∩ y.1.support) (fun u => min (x.1 u) (y.1 u)) (by
    intro u hu
    simp only [Finset.mem_inter, Finsupp.mem_support_iff]
    constructor <;> intro h0 <;> apply hu <;>
    · rw [h0]
      first | exact min_eq_left (treePt_nonneg y u) | exact min_eq_right (treePt_nonneg x u))

lemma meetVec_apply (x y : TreePt) (u : VComb) : meetVec x y u = min (x.1 u) (y.1 u) := rfl

lemma meetVec_inTree (x y : TreePt) : InTree (meetVec x y) := by
  set M := x.1.support ∩ y.1.support
  by_cases hM : M.Nonempty
  · obtain ⟨w, hwM, hwmax⟩ := Finset.exists_max_image M combDepth hM
    have hwx : 0 < x.1 w := lt_of_le_of_ne (treePt_nonneg x w)
      (Ne.symm (Finsupp.mem_support_iff.mp (Finset.mem_inter.mp hwM).1))
    have hwy : 0 < y.1 w := lt_of_le_of_ne (treePt_nonneg y w)
      (Ne.symm (Finsupp.mem_support_iff.mp (Finset.mem_inter.mp hwM).2))
    have hwo : w ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hwx; exact lt_irrefl 0 hwx
    have hanc_depth : ∀ a b : VComb, isAnc a b = true → a ≠ b → combDepth a < combDepth b := by
      intro a b hab hne
      induction b using wf_rankLt.induction with
      | h b ih =>
        rw [isAnc_eq a b, if_neg (Ne.symm hne)] at hab
        by_cases hbo : b = oV
        · rw [if_pos hbo] at hab; cases hab
        · rw [if_neg hbo] at hab
          rw [combDepth_of_ne hbo]
          by_cases hap : a = parent b
          · subst hap; omega
          · have := ih (parent b) (rankLt_parent hbo) hab hap; omega
    right
    refine ⟨w, hwo, min (x.1 w) (y.1 w), lt_min hwx hwy,
      le_trans (min_le_left _ _) (treePt_le_pLen x w), ?_⟩
    ext u
    rw [meetVec_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hwu : w = u
    · subst hwu
      rw [if_pos rfl, vertVec_apply, if_neg (by simp [isAnc_parent_self hwo]), zero_add]
    · rw [if_neg hwu, add_zero, vertVec_apply]
      by_cases hu : u ≠ oV ∧ isAnc u (parent w) = true
      · rw [if_pos hu]
        have huw : isAnc u w = true := isAnc_trans hu.2 (isAnc_parent hwo)
        have hxu := inTree_strict_anc_eq_pLen x hwx hu.1 huw (Ne.symm hwu)
        have hyu := inTree_strict_anc_eq_pLen y hwy hu.1 huw (Ne.symm hwu)
        rw [hxu, hyu, min_self]
      · rw [if_neg hu]
        by_contra hne0
        have hminpos : 0 < min (x.1 u) (y.1 u) := lt_of_le_of_ne
          (le_min (treePt_nonneg x u) (treePt_nonneg y u)) (Ne.symm hne0)
        have hux : 0 < x.1 u := lt_of_lt_of_le hminpos (min_le_left _ _)
        have huy : 0 < y.1 u := lt_of_lt_of_le hminpos (min_le_right _ _)
        have huo : u ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hux; exact lt_irrefl 0 hux
        have huM : u ∈ M := Finset.mem_inter.mpr
          ⟨Finsupp.mem_support_iff.mpr (ne_of_gt hux), Finsupp.mem_support_iff.mpr (ne_of_gt huy)⟩
        rcases inTree_support_chain x hux hwx with huw | hwu_anc
        · have hup : isAnc u (parent w) = true := by
            rw [isAnc_eq u w, if_neg hwu, if_neg hwo] at huw; exact huw
          exact hu ⟨huo, hup⟩
        · have hlt := hanc_depth w u hwu_anc hwu
          have hle := hwmax u huM
          omega
  · left
    ext u
    rw [meetVec_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hxu : x.1 u = 0
    · rw [hxu, min_eq_left (treePt_nonneg y u)]
    · by_cases hyu : y.1 u = 0
      · rw [hyu, min_eq_right (treePt_nonneg x u)]
      · exfalso
        exact hM ⟨u, Finset.mem_inter.mpr
          ⟨Finsupp.mem_support_iff.mpr hxu, Finsupp.mem_support_iff.mpr hyu⟩⟩

noncomputable def meet (x y : TreePt) : TreePt := ⟨meetVec x y, meetVec_inTree x y⟩

lemma meet_apply (x y : TreePt) (u : VComb) : (meet x y).1 u = min (x.1 u) (y.1 u) := rfl

lemma meet_le_left (x y : TreePt) : treeLe (meet x y) x := fun _ => min_le_left _ _

lemma meet_le_right (x y : TreePt) : treeLe (meet x y) y := fun _ => min_le_right _ _

lemma gromovProduct_oPt (x y : TreePt) : gromovProduct oPt x y = dist oPt (meet x y) := by
  set S := x.1.support ∪ y.1.support
  have hdxy : dist x y = ∑ u ∈ S, |x.1 u - y.1 u| := l1Dist_eq_sum (subset_refl S)
  have hdx : dist oPt x = ∑ u ∈ S, x.1 u := by
    rw [dist_oPt]
    exact Finset.sum_subset Finset.subset_union_left (fun u _ hu => by
      simp [Finsupp.mem_support_iff] at hu; exact hu)
  have hdy : dist oPt y = ∑ u ∈ S, y.1 u := by
    rw [dist_oPt]
    exact Finset.sum_subset Finset.subset_union_right (fun u _ hu => by
      simp [Finsupp.mem_support_iff] at hu; exact hu)
  have hdm : dist oPt (meet x y) = ∑ u ∈ S, min (x.1 u) (y.1 u) := by
    rw [dist_oPt]
    apply Finset.sum_subset
    · intro u hu
      simp only [Finsupp.mem_support_iff, meet_apply] at hu
      simp only [S, Finset.mem_union, Finsupp.mem_support_iff]
      by_contra hnot; push Not at hnot
      exact hu (by rw [hnot.1, hnot.2, min_self])
    · intro u _ hu
      simp only [Finsupp.mem_support_iff, not_not] at hu
      exact hu
  have hsum : dist oPt x + dist oPt y - dist x y = 2 * dist oPt (meet x y) := by
    rw [hdx, hdy, hdxy, hdm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rcases le_total (x.1 u) (y.1 u) with h | h
    · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold gromovProduct
  linarith

lemma dist_eq_add_meet (x y : TreePt) :
    dist x y = dist x (meet x y) + dist (meet x y) y := by
  have h1 : dist x (meet x y) = dist oPt x - dist oPt (meet x y) := by
    rw [dist_comm, dist_of_treeLe (meet_le_left x y)]
  have h2 : dist (meet x y) y = dist oPt y - dist oPt (meet x y) :=
    dist_of_treeLe (meet_le_right x y)
  have h3 := gromovProduct_oPt x y
  unfold gromovProduct at h3
  linarith

-- Canonical geodesic segments and uniqueness
noncomputable def seg (x y : TreePt) (s : ℝ) : TreePt :=
  if s ≤ dist x (meet x y) then
    trunc x (dist oPt x - s)
  else
    trunc y (dist oPt (meet x y) + (s - dist x (meet x y)))

lemma isGeodesicSegment_seg (x y : TreePt) : IsGeodesicSegment x y (seg x y) := by
  set m := meet x y
  have hdxm : dist x m = dist oPt x - dist oPt m := by
    rw [dist_comm, dist_of_treeLe (meet_le_left x y)]
  have hdmy : dist m y = dist oPt y - dist oPt m :=
    dist_of_treeLe (meet_le_right x y)
  have hdxy : dist x y = dist x m + dist m y := dist_eq_add_meet x y
  refine ⟨?_, ?_, ?_⟩
  · unfold seg
    rw [if_pos dist_nonneg, sub_zero, trunc_self]
  · unfold seg
    by_cases h : dist x y ≤ dist x m
    · rw [if_pos h]
      have hmy0 : dist m y = 0 := by linarith [dist_nonneg (x := m) (y := y)]
      have hmy : m = y := dist_eq_zero.mp hmy0
      have heq : dist oPt x - dist x y = dist oPt y := by linarith
      rw [heq, ← hmy]
      exact (eq_trunc_of_treeLe (meet_le_left x y)).symm
    · rw [if_neg h]
      have heq : dist oPt m + (dist x y - dist x m) = dist oPt y := by linarith
      rw [heq, trunc_self]
  · intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t ht s hs (le_of_not_ge hst)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    unfold seg
    by_cases ht_le : t ≤ dist x m
    · have hs_le : s ≤ dist x m := le_trans hst ht_le
      rw [if_pos hs_le, if_pos ht_le, dist_comm]
      have h1 : 0 ≤ dist oPt x - t := by linarith [dist_nonneg (x := oPt) (y := m)]
      have h12 : dist oPt x - t ≤ dist oPt x - s := by linarith
      have h2 : dist oPt x - s ≤ dist oPt x := by linarith [hs.1]
      rw [dist_trunc x h1 h12 h2]; ring
    · by_cases hs_le : s ≤ dist x m
      · rw [if_pos hs_le, if_neg ht_le]
        set p := trunc x (dist oPt x - s)
        set q := trunc y (dist oPt m + (t - dist x m))
        have hp_spec := trunc_spec x (s := dist oPt x - s) (by linarith [dist_nonneg (x := oPt) (y := m)]) (by linarith [hs.1])
        have hq_spec := trunc_spec y (s := dist oPt m + (t - dist x m)) (by linarith [dist_nonneg (x := oPt) (y := m)]) (by linarith [ht.2])
        -- Show meet p q = m
        have hm_le_p : treeLe m p := by
          rcases treeLe_total_of_le (meet_le_left x y) hp_spec.1 with hmp | hpm
          · exact hmp
          · have := dist_of_treeLe hpm
            have := dist_nonneg (x := p) (y := m)
            have heq : dist oPt p = dist oPt m := by linarith [hp_spec.2]
            have hpm_eq : p = m := eq_of_treeLe_of_dist_eq hp_spec.1 (meet_le_left x y) heq
            rw [hpm_eq]
            exact fun _ => le_rfl
        have hm_le_q : treeLe m q := by
          rcases treeLe_total_of_le (meet_le_right x y) hq_spec.1 with hmq | hqm
          · exact hmq
          · have := dist_of_treeLe hqm
            have := dist_nonneg (x := q) (y := m)
            linarith [hq_spec.2]
        have hmpq : meet p q = m := by
          apply Subtype.ext; ext u
          rw [meet_apply]
          exact le_antisymm
            (le_min (le_trans (min_le_left _ _) (hp_spec.1 u)) (le_trans (min_le_right _ _) (hq_spec.1 u)))
            (le_min (hm_le_p u) (hm_le_q u))
        have hdpq := dist_eq_add_meet p q
        rw [hmpq, dist_comm p m, dist_of_treeLe hm_le_p, dist_of_treeLe hm_le_q,
          hp_spec.2, hq_spec.2] at hdpq
        linarith
      · rw [if_neg hs_le, if_neg ht_le]
        have h1 : 0 ≤ dist oPt m + (s - dist x m) := by
          linarith [dist_nonneg (x := oPt) (y := m)]
        have h12 : dist oPt m + (s - dist x m) ≤ dist oPt m + (t - dist x m) := by linarith
        have h2 : dist oPt m + (t - dist x m) ≤ dist oPt y := by linarith [ht.2]
        rw [dist_trunc y h1 h12 h2]; ring

lemma coord_between_of_dist_add {x p y : TreePt} (h : dist x p + dist p y = dist x y) (u : VComb) :
    min (x.1 u) (y.1 u) ≤ p.1 u ∧ p.1 u ≤ max (x.1 u) (y.1 u) := by
  set S := x.1.support ∪ p.1.support ∪ y.1.support
  have h1 : dist x p = ∑ v ∈ S, |x.1 v - p.1 v| :=
    l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)
  have h2 : dist p y = ∑ v ∈ S, |p.1 v - y.1 v| :=
    l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)
  have h3 : dist x y = ∑ v ∈ S, |x.1 v - y.1 v| :=
    l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)
  have hsum0 : ∑ v ∈ S, (|x.1 v - p.1 v| + |p.1 v - y.1 v| - |x.1 v - y.1 v|) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3]; linarith
  have hnonneg : ∀ v ∈ S, 0 ≤ |x.1 v - p.1 v| + |p.1 v - y.1 v| - |x.1 v - y.1 v| := fun v _ =>
    sub_nonneg.mpr (abs_sub_le (x.1 v) (p.1 v) (y.1 v))
  have heq : |x.1 u - p.1 u| + |p.1 u - y.1 u| = |x.1 u - y.1 u| := by
    by_cases hu : u ∈ S
    · exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu)
    · simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hu
      rw [hu.1.1, hu.1.2, hu.2]; simp
  rcases le_total (x.1 u) (y.1 u) with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    rw [abs_sub_comm (x.1 u) (y.1 u), abs_of_nonneg (sub_nonneg.mpr hxy)] at heq
    constructor <;> by_contra hlt <;> push Not at hlt
    · have ha1 : |x.1 u - p.1 u| = x.1 u - p.1 u := abs_of_nonneg (by linarith)
      have ha2 : |p.1 u - y.1 u| = y.1 u - p.1 u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      linarith
    · have ha1 : |x.1 u - p.1 u| = p.1 u - x.1 u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have ha2 : |p.1 u - y.1 u| = p.1 u - y.1 u := abs_of_nonneg (by linarith)
      linarith
  · rw [min_eq_right hyx, max_eq_left hyx]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at heq
    constructor <;> by_contra hlt <;> push Not at hlt
    · have ha1 : |x.1 u - p.1 u| = x.1 u - p.1 u := abs_of_nonneg (by linarith)
      have ha2 : |p.1 u - y.1 u| = y.1 u - p.1 u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      linarith
    · have ha1 : |x.1 u - p.1 u| = p.1 u - x.1 u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have ha2 : |p.1 u - y.1 u| = p.1 u - y.1 u := abs_of_nonneg (by linarith)
      linarith

lemma treeLe_or_of_dist_add {x p y : TreePt} (h : dist x p + dist p y = dist x y) :
    treeLe p x ∨ treeLe p y := by
  by_contra hnot
  unfold treeLe at hnot
  push Not at hnot
  rcases hnot with ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
  have hb1 := coord_between_of_dist_add h u₁
  have hb2 := coord_between_of_dist_add h u₂
  have hp1 : 0 < p.1 u₁ := lt_of_le_of_lt (treePt_nonneg x u₁) h1
  have hp2 : 0 < p.1 u₂ := lt_of_le_of_lt (treePt_nonneg y u₂) h2
  have hu1o : u₁ ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hp1; exact lt_irrefl 0 hp1
  have hu2o : u₂ ≠ oV := fun h0 => by rw [h0, treePt_apply_oV] at hp2; exact lt_irrefl 0 hp2
  have hpy1 : p.1 u₁ ≤ y.1 u₁ := by
    rcases le_total (x.1 u₁) (y.1 u₁) with hxy | hyx
    · rw [max_eq_right hxy] at hb1; exact hb1.2
    · rw [max_eq_left hyx] at hb1; linarith
  have hpx2 : p.1 u₂ ≤ x.1 u₂ := by
    rcases le_total (x.1 u₂) (y.1 u₂) with hxy | hyx
    · rw [max_eq_right hxy] at hb2; linarith
    · rw [max_eq_left hyx] at hb2; exact hb2.2
  rcases inTree_support_chain p hp1 hp2 with h12 | h21
  · by_cases heq : u₁ = u₂
    · subst heq; linarith
    · have hxu1 := inTree_strict_anc_eq_pLen x (lt_of_lt_of_le hp2 hpx2) hu1o h12 heq
      have := treePt_le_pLen p u₁
      linarith
  · by_cases heq : u₂ = u₁
    · subst heq; linarith
    · have hyu2 := inTree_strict_anc_eq_pLen y (lt_of_lt_of_le hp1 hpy1) hu2o h21 heq
      have := treePt_le_pLen p u₂
      linarith

lemma geodesic_unique {x y : TreePt} {a : ℝ → TreePt} (ha : IsGeodesicSegment x y a)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (dist x y)) : a s = seg x y s := by
  set p := a s
  have hxp : dist x p = s := by
    rw [← ha.1, ha.2.2 0 ⟨le_rfl, dist_nonneg⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hpy : dist p y = dist x y - s := by
    conv_lhs => rw [← ha.2.1]
    rw [ha.2.2 s hs (dist x y) ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hadd : dist x p + dist p y = dist x y := by linarith
  have hm_le_p : treeLe (meet x y) p := fun u => (coord_between_of_dist_add hadd u).1
  set m := meet x y
  have hdxm : dist x m = dist oPt x - dist oPt m := by
    rw [dist_comm, dist_of_treeLe (meet_le_left x y)]
  rcases treeLe_or_of_dist_add hadd with hpx | hpy_le
  · have hd : dist x p = dist oPt x - dist oPt p := by rw [dist_comm, dist_of_treeLe hpx]
    have hdp_ge : dist oPt m ≤ dist oPt p := by
      have := dist_of_treeLe hm_le_p
      have := dist_nonneg (x := m) (y := p)
      linarith
    have hs_le : s ≤ dist x m := by linarith
    unfold seg
    rw [if_pos hs_le]
    have hdp : dist oPt p = dist oPt x - s := by linarith
    rw [← hdp]
    exact eq_trunc_of_treeLe hpx
  · have hmp : meet x p = m := by
      apply Subtype.ext; ext u
      rw [meet_apply]
      exact le_antisymm
        (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (hpy_le u)))
        (le_min (meet_le_left x y u) (hm_le_p u))
    have hdxp := dist_eq_add_meet x p
    rw [hmp, dist_of_treeLe hm_le_p] at hdxp
    have hdp_ge : dist oPt m ≤ dist oPt p := by
      have := dist_of_treeLe hm_le_p
      have := dist_nonneg (x := m) (y := p)
      linarith
    have hs_ge : dist x m ≤ s := by linarith
    by_cases hs_eq : s = dist x m
    · unfold seg
      rw [if_pos (le_of_eq hs_eq)]
      have hdp : dist oPt p = dist oPt m := by linarith
      have hpm : p = m := eq_of_treeLe_of_dist_eq hpy_le (meet_le_right x y) hdp
      have hxm_eq : dist oPt x - s = dist oPt m := by linarith
      rw [hpm, hxm_eq]
      exact eq_trunc_of_treeLe (meet_le_left x y)
    · unfold seg
      rw [if_neg (not_le.mpr (lt_of_le_of_ne hs_ge (Ne.symm hs_eq)))]
      have hdp : dist oPt p = dist oPt m + (s - dist x m) := by linarith
      rw [← hdp]
      exact eq_trunc_of_treeLe hpy_le

-- Median tripod point and tripod distance formula
lemma exists_median_treePt (x y z : TreePt) :
    ∃ c : TreePt,
      dist x c + dist c y = dist x y ∧
      dist x c + dist c z = dist x z ∧
      dist y c + dist c z = dist y z := by
  set m1 := meet x y
  set m2 := meet x z
  set m3 := meet y z
  have hex : ∃ c : TreePt, ∀ u,
      c.1 u = max (min (x.1 u) (y.1 u)) (max (min (x.1 u) (z.1 u)) (min (y.1 u) (z.1 u))) := by
    rcases treeLe_total_of_le (meet_le_left x y) (meet_le_left x z) with h12 | h21
    · have h13 : treeLe m1 m3 := fun u => le_min (meet_le_right x y u) (le_trans (h12 u) (meet_le_right x z u))
      rcases treeLe_total_of_le (meet_le_right x z) (meet_le_right y z) with h23 | h32
      · refine ⟨m3, fun u => ?_⟩
        change m3.1 u = max (m1.1 u) (max (m2.1 u) (m3.1 u))
        rw [max_eq_right (h23 u), max_eq_right (h13 u)]
      · refine ⟨m2, fun u => ?_⟩
        change m2.1 u = max (m1.1 u) (max (m2.1 u) (m3.1 u))
        rw [max_eq_left (h32 u), max_eq_right (h12 u)]
    · have h23 : treeLe m2 m3 := fun u => le_min (le_trans (h21 u) (meet_le_right x y u)) (meet_le_right x z u)
      rcases treeLe_total_of_le (meet_le_right x y) (meet_le_left y z) with h13 | h31
      · refine ⟨m3, fun u => ?_⟩
        change m3.1 u = max (m1.1 u) (max (m2.1 u) (m3.1 u))
        rw [max_eq_right (h23 u), max_eq_right (h13 u)]
      · refine ⟨m1, fun u => ?_⟩
        change m1.1 u = max (m1.1 u) (max (m2.1 u) (m3.1 u))
        rw [max_eq_right (h23 u), max_eq_left (h31 u)]
  rcases hex with ⟨c, hc⟩
  have hmed_add : ∀ a b d : ℝ,
      let med := max (min a b) (max (min a d) (min b d))
      |a - med| + |med - b| = |a - b| := by
    intro a b d
    dsimp only
    set med := max (min a b) (max (min a d) (min b d))
    have hlo : min a b ≤ med := le_max_left _ _
    have hhi : med ≤ max a b :=
      max_le (le_trans (min_le_left a b) (le_max_left a b))
        (max_le (le_trans (min_le_left a d) (le_max_left a b))
          (le_trans (min_le_left b d) (le_max_right a b)))
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hlo
      rw [max_eq_right hab] at hhi
      rw [abs_sub_comm a med, abs_of_nonneg (by linarith),
        abs_sub_comm med b, abs_of_nonneg (by linarith),
        abs_sub_comm a b, abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right hba] at hlo
      rw [max_eq_left hba] at hhi
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      ring
  have hdist_pair : ∀ p q r : TreePt,
      (∀ u, c.1 u = max (min (p.1 u) (q.1 u)) (max (min (p.1 u) (r.1 u)) (min (q.1 u) (r.1 u)))) →
      dist p c + dist c q = dist p q := by
    intro p q r hcr
    set S := p.1.support ∪ c.1.support ∪ q.1.support
    rw [show dist p c = ∑ u ∈ S, |p.1 u - c.1 u| from
      l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)]
    rw [show dist c q = ∑ u ∈ S, |c.1 u - q.1 u| from
      l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)]
    rw [show dist p q = ∑ u ∈ S, |p.1 u - q.1 u| from
      l1Dist_eq_sum (by intro v hv; simp [S]; simp at hv; tauto)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [hcr u]
    exact hmed_add (p.1 u) (q.1 u) (r.1 u)
  refine ⟨c, hdist_pair x y z hc, hdist_pair x z y (fun u => ?_), hdist_pair y z x (fun u => ?_)⟩
  · rw [hc u]
    rw [min_comm (z.1 u) (y.1 u), max_left_comm]
  · rw [hc u]
    rw [min_comm (y.1 u) (x.1 u), min_comm (z.1 u) (x.1 u), max_comm (min (y.1 u) (z.1 u)),
      max_assoc]

lemma tripod_dist_formula (x y z : TreePt) (a b : ℝ → TreePt)
    (ha : IsGeodesicSegment x y a) (hb : IsGeodesicSegment x z b)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (dist x y)) (ht : t ∈ Set.Icc 0 (dist x z)) :
    dist (a s) (b t) = s + t - 2 * min (gromovProduct x y z) (min s t) := by
  obtain ⟨c, hxy, hxz, hyz⟩ := exists_median_treePt x y z
  set m := gromovProduct x y z
  have hm : m = dist x c := by
    rw [dist_comm y c] at hyz
    unfold m gromovProduct; linarith
  have hm_nonneg : 0 ≤ m := by rw [hm]; exact dist_nonneg
  have hm_le_xy : m ≤ dist x y := by rw [hm]; linarith [dist_nonneg (x := c) (y := y)]
  have hm_le_xz : m ≤ dist x z := by rw [hm]; linarith [dist_nonneg (x := c) (y := z)]
  let a' : ℝ → TreePt := fun r => if r ≤ m then seg x c r else seg c y (r - m)
  have ha' : IsGeodesicSegment x y a' := by
    have hsc := isGeodesicSegment_seg x c
    have hcy := isGeodesicSegment_seg c y
    refine ⟨?_, ?_, ?_⟩
    · simp [a', hm_nonneg, hsc.1]
    · simp only [a']
      split_ifs with h
      · have hcy0 : dist c y = 0 := by linarith [dist_nonneg (x := c) (y := y)]
        have hcyeq : c = y := dist_eq_zero.mp hcy0
        rw [← hcyeq]; exact hsc.2.1
      · have : dist x y - m = dist c y := by linarith
        rw [this]; exact hcy.2.1
    · intro r₁ hr₁ r₂ hr₂
      wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
      · rw [dist_comm, abs_sub_comm]; exact this r₂ hr₂ r₁ hr₁ (le_of_not_ge h12)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      simp only [a']
      by_cases h2 : r₂ ≤ m
      · rw [if_pos (le_trans h12 h2), if_pos h2,
          hsc.2.2 r₁ ⟨hr₁.1, by linarith⟩ r₂ ⟨hr₂.1, by linarith⟩,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      · by_cases h1 : r₁ ≤ m
        · rw [if_pos h1, if_neg h2]
          set p := seg x c r₁
          set q := seg c y (r₂ - m)
          have hxp : dist x p = r₁ := by
            conv_lhs => rw [← hsc.1]
            rw [hsc.2.2 0 ⟨le_rfl, dist_nonneg⟩ r₁ ⟨hr₁.1, by linarith⟩,
              zero_sub, abs_neg, abs_of_nonneg hr₁.1]
          have hpc : dist p c = m - r₁ := by
            conv_lhs => rw [← hsc.2.1]
            rw [hsc.2.2 r₁ ⟨hr₁.1, by linarith⟩ (dist x c) ⟨dist_nonneg, le_rfl⟩,
              abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have hcq : dist c q = r₂ - m := by
            conv_lhs => rw [← hcy.1]
            rw [hcy.2.2 0 ⟨le_rfl, dist_nonneg⟩ (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩,
              zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          have hqy : dist q y = dist x y - r₂ := by
            conv_lhs => rw [← hcy.2.1]
            rw [hcy.2.2 (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩ (dist c y) ⟨dist_nonneg, le_rfl⟩,
              abs_sub_comm, abs_of_nonneg (by linarith [hr₂.2])]; linarith
          have htri1 : dist p q ≤ dist p c + dist c q := dist_triangle p c q
          have htri2 : dist x y ≤ dist x p + dist p q + dist q y :=
            le_trans (dist_triangle x q y) (by linarith [dist_triangle x p q])
          linarith
        · rw [if_neg h1, if_neg h2,
            hcy.2.2 (r₁ - m) ⟨by linarith, by linarith [hr₁.2]⟩ (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩,
            show (r₁ - m) - (r₂ - m) = -(r₂ - r₁) by ring, abs_neg, abs_of_nonneg (by linarith)]
  let b' : ℝ → TreePt := fun r => if r ≤ m then seg x c r else seg c z (r - m)
  have hb' : IsGeodesicSegment x z b' := by
    have hsc := isGeodesicSegment_seg x c
    have hcz := isGeodesicSegment_seg c z
    refine ⟨?_, ?_, ?_⟩
    · simp [b', hm_nonneg, hsc.1]
    · simp only [b']
      split_ifs with h
      · have hcz0 : dist c z = 0 := by linarith [dist_nonneg (x := c) (y := z)]
        have hczeq : c = z := dist_eq_zero.mp hcz0
        rw [← hczeq]; exact hsc.2.1
      · have : dist x z - m = dist c z := by linarith
        rw [this]; exact hcz.2.1
    · intro r₁ hr₁ r₂ hr₂
      wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
      · rw [dist_comm, abs_sub_comm]; exact this r₂ hr₂ r₁ hr₁ (le_of_not_ge h12)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      simp only [b']
      by_cases h2 : r₂ ≤ m
      · rw [if_pos (le_trans h12 h2), if_pos h2,
          hsc.2.2 r₁ ⟨hr₁.1, by linarith⟩ r₂ ⟨hr₂.1, by linarith⟩,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      · by_cases h1 : r₁ ≤ m
        · rw [if_pos h1, if_neg h2]
          set p := seg x c r₁
          set q := seg c z (r₂ - m)
          have hxp : dist x p = r₁ := by
            conv_lhs => rw [← hsc.1]
            rw [hsc.2.2 0 ⟨le_rfl, dist_nonneg⟩ r₁ ⟨hr₁.1, by linarith⟩,
              zero_sub, abs_neg, abs_of_nonneg hr₁.1]
          have hpc : dist p c = m - r₁ := by
            conv_lhs => rw [← hsc.2.1]
            rw [hsc.2.2 r₁ ⟨hr₁.1, by linarith⟩ (dist x c) ⟨dist_nonneg, le_rfl⟩,
              abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have hcq : dist c q = r₂ - m := by
            conv_lhs => rw [← hcz.1]
            rw [hcz.2.2 0 ⟨le_rfl, dist_nonneg⟩ (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩,
              zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          have hqz : dist q z = dist x z - r₂ := by
            conv_lhs => rw [← hcz.2.1]
            rw [hcz.2.2 (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩ (dist c z) ⟨dist_nonneg, le_rfl⟩,
              abs_sub_comm, abs_of_nonneg (by linarith [hr₂.2])]; linarith
          have htri1 : dist p q ≤ dist p c + dist c q := dist_triangle p c q
          have htri2 : dist x z ≤ dist x p + dist p q + dist q z :=
            le_trans (dist_triangle x q z) (by linarith [dist_triangle x p q])
          linarith
        · rw [if_neg h1, if_neg h2,
            hcz.2.2 (r₁ - m) ⟨by linarith, by linarith [hr₁.2]⟩ (r₂ - m) ⟨by linarith, by linarith [hr₂.2]⟩,
            show (r₁ - m) - (r₂ - m) = -(r₂ - r₁) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have has : a s = a' s := (geodesic_unique ha hs).trans (geodesic_unique ha' hs).symm
  have hbt : b t = b' t := (geodesic_unique hb ht).trans (geodesic_unique hb' ht).symm
  rw [has, hbt]
  by_cases hsm : s ≤ m
  · have h_as_eq : a' s = b' s := by simp [a', b', hsm]
    rw [h_as_eq, hb'.2.2 s ⟨hs.1, le_trans hsm hm_le_xz⟩ t ht]
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, min_eq_right hsm, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hts, min_eq_right (le_trans hts hsm), abs_of_nonneg (by linarith)]; ring
  · by_cases htm : t ≤ m
    · have h_bt_eq : b' t = a' t := by simp [a', b', htm]
      rw [h_bt_eq, ha'.2.2 s hs t ⟨ht.1, le_trans htm hm_le_xy⟩]
      have hts : t ≤ s := le_trans htm (le_of_not_ge hsm)
      rw [min_eq_right hts, min_eq_right htm, abs_of_nonneg (by linarith)]; ring
    · have hm_lt_s : m < s := lt_of_not_ge hsm
      have hm_lt_t : m < t := lt_of_not_ge htm
      have hmin : min m (min s t) = m := min_eq_left (le_min (le_of_lt hm_lt_s) (le_of_lt hm_lt_t))
      rw [hmin]
      simp only [a', b', if_neg hsm, if_neg htm]
      set p := seg c y (s - m)
      set q := seg c z (t - m)
      have hcy := isGeodesicSegment_seg c y
      have hcz := isGeodesicSegment_seg c z
      have hcp : dist c p = s - m := by
        conv_lhs => rw [← hcy.1]
        rw [hcy.2.2 0 ⟨le_rfl, dist_nonneg⟩ (s - m) ⟨by linarith, by linarith [hs.2]⟩,
          zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      have hpy : dist p y = dist c y - (s - m) := by
        conv_lhs => rw [← hcy.2.1]
        rw [hcy.2.2 (s - m) ⟨by linarith, by linarith [hs.2]⟩ (dist c y) ⟨dist_nonneg, le_rfl⟩,
          abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      have hcq : dist c q = t - m := by
        conv_lhs => rw [← hcz.1]
        rw [hcz.2.2 0 ⟨le_rfl, dist_nonneg⟩ (t - m) ⟨by linarith, by linarith [ht.2]⟩,
          zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      have hqz : dist q z = dist c z - (t - m) := by
        conv_lhs => rw [← hcz.2.1]
        rw [hcz.2.2 (t - m) ⟨by linarith, by linarith [ht.2]⟩ (dist c z) ⟨dist_nonneg, le_rfl⟩,
          abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      have htri1 : dist p q ≤ dist p c + dist c q := dist_triangle p c q
      have htri2 : dist y z ≤ dist y p + dist p q + dist q z :=
        le_trans (dist_triangle y q z) (by linarith [dist_triangle y p q])
      rw [dist_comm p c] at htri1
      rw [dist_comm y p] at htri2
      rw [dist_comm y c] at hyz
      linarith

-- Pure-algebra hyperbolic tripod comparison
lemma cosh_tripod_mono {s₁ s₂ t m : ℝ} (hs1 : 0 < s₁) (hs12 : s₁ ≤ s₂) (ht : 0 < t)
    (hm0 : 0 ≤ m) (hmt : m ≤ t) :
    (Real.cosh s₂ * Real.cosh t - Real.cosh (s₂ + t - 2 * m)) / (Real.sinh s₂ * Real.sinh t) ≤
    (Real.cosh s₁ * Real.cosh t - Real.cosh (s₁ + t - 2 * m)) / (Real.sinh s₁ * Real.sinh t) := by
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 hs12
  have hsh1 : 0 < Real.sinh s₁ := Real.sinh_pos_iff.mpr hs1
  have hsh2 : 0 < Real.sinh s₂ := Real.sinh_pos_iff.mpr hs2
  have hsht : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  rw [div_le_div_iff₀ (mul_pos hsh2 hsht) (mul_pos hsh1 hsht)]
  have hsplit : ∀ s : ℝ, Real.cosh s * Real.cosh t - Real.cosh (s + t - 2 * m) =
      Real.cosh s * (Real.cosh t - Real.cosh (t - 2 * m)) - Real.sinh s * Real.sinh (t - 2 * m) := by
    intro s
    rw [show s + t - 2 * m = s + (t - 2 * m) by ring, Real.cosh_add]
    ring
  rw [hsplit s₁, hsplit s₂]
  have hcosh_ge : 0 ≤ Real.cosh t - Real.cosh (t - 2 * m) := by
    have habs : |t - 2 * m| ≤ |t| := by
      rw [abs_of_pos ht, abs_le]; constructor <;> linarith
    have hle : Real.cosh (t - 2 * m) ≤ Real.cosh t := Real.cosh_le_cosh.mpr habs
    linarith
  have hsinh_diff : 0 ≤ Real.cosh s₁ * Real.sinh s₂ - Real.cosh s₂ * Real.sinh s₁ := by
    have hsub := Real.sinh_sub s₂ s₁
    have hnn : 0 ≤ Real.sinh (s₂ - s₁) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hs12)
    linarith
  have hfactor :
      (Real.cosh s₁ * (Real.cosh t - Real.cosh (t - 2 * m)) - Real.sinh s₁ * Real.sinh (t - 2 * m)) *
        (Real.sinh s₂ * Real.sinh t) -
      (Real.cosh s₂ * (Real.cosh t - Real.cosh (t - 2 * m)) - Real.sinh s₂ * Real.sinh (t - 2 * m)) *
        (Real.sinh s₁ * Real.sinh t) =
      (Real.cosh s₁ * Real.sinh s₂ - Real.cosh s₂ * Real.sinh s₁) *
        (Real.cosh t - Real.cosh (t - 2 * m)) * Real.sinh t := by ring
  nlinarith [mul_nonneg (mul_nonneg hsinh_diff hcosh_ge) (le_of_lt hsht)]

lemma hasCATMinusOneComparison_treePt : HasCATMinusOneComparison TreePt := by
  refine ⟨fun x y => ⟨seg x y, isGeodesicSegment_seg x y⟩, ?_⟩
  intro x y z a b ha hb
  set A := dist x y
  set B := dist x z
  set C := dist y z
  set m := gromovProduct x y z
  have hA0 : 0 ≤ A := dist_nonneg
  have hB0 : 0 ≤ B := dist_nonneg
  have hm0 : 0 ≤ m := by
    unfold m gromovProduct; linarith [dist_triangle y x z, dist_comm y x]
  have hC_eq : C = A + B - 2 * m := by unfold m gromovProduct; ring
  have hm_le_A : m ≤ A := by
    unfold m A gromovProduct; linarith [dist_triangle x y z]
  have hm_le_B : m ≤ B := by
    unfold m B gromovProduct; linarith [dist_triangle x z y, dist_comm z y]
  by_cases hAB : A = 0 ∨ B = 0
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · rcases hAB with hA | hB
      · have hxy : x = y := dist_eq_zero.mp hA
        subst hxy
        simp [A, B, C, comparisonCosh]
      · have hxz : x = z := dist_eq_zero.mp hB
        subst hxz
        simp [A, B, C, comparisonCosh, dist_comm]
    · intro s hs t ht
      rw [tripod_dist_formula x y z a b ha hb hs ht]
      rcases hAB with hA | hB
      · have hs0 : s = 0 := le_antisymm (hA ▸ hs.2) hs.1
        subst hs0
        rw [min_eq_left ht.1, min_eq_right hm0]
        simp [comparisonCosh]
      · have ht0 : t = 0 := le_antisymm (hB ▸ ht.2) ht.1
        subst ht0
        rw [min_eq_right hs.1, min_eq_right hm0]
        simp [comparisonCosh]
  · push Not at hAB
    have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAB.1)
    have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hAB.2)
    have hshA : 0 < Real.sinh A := Real.sinh_pos_iff.mpr hApos
    have hshB : 0 < Real.sinh B := Real.sinh_pos_iff.mpr hBpos
    have hden : 0 < Real.sinh A * Real.sinh B := mul_pos hshA hshB
    set ang := (Real.cosh A * Real.cosh B - Real.cosh C) / (Real.sinh A * Real.sinh B)
    have hang_mem : ang ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : Real.cosh (A - B) ≤ Real.cosh C := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg dist_nonneg, abs_le]
        constructor <;> linarith
      have h2 : Real.cosh C ≤ Real.cosh (A + B) := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)]
        linarith
      rw [Real.cosh_sub] at h1
      rw [Real.cosh_add] at h2
      constructor
      · rw [le_div_iff₀ hden]; linarith
      · rw [div_le_iff₀ hden]; linarith
    refine ⟨ang, hang_mem, ?_, ?_⟩
    · unfold comparisonCosh
      dsimp only [ang]
      field_simp [ne_of_gt hshA, ne_of_gt hshB]
      ring
    · intro s hs t ht
      rw [tripod_dist_formula x y z a b ha hb hs ht]
      by_cases hs0 : s = 0
      · subst hs0
        rw [min_eq_left ht.1, min_eq_right hm0]
        simp [comparisonCosh]
      · by_cases ht0 : t = 0
        · subst ht0
          rw [min_eq_right hs.1, min_eq_right hm0]
          simp [comparisonCosh]
        · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hshs : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hspos
          have hsht : 0 < Real.sinh t := Real.sinh_pos_iff.mpr htpos
          have hdenst : 0 < Real.sinh s * Real.sinh t := mul_pos hshs hsht
          unfold comparisonCosh
          by_cases hsm : s ≤ m
          · have hmin : min m (min s t) = min s t :=
              min_eq_right (le_trans (min_le_left s t) hsm)
            rw [hmin]
            have hdiff : Real.cosh (s + t - 2 * min s t) = Real.cosh (s - t) := by
              rcases le_total s t with hst | hts
              · rw [min_eq_left hst, show s + t - 2 * s = -(s - t) by ring, Real.cosh_neg]
              · rw [min_eq_right hts, show s + t - 2 * t = s - t by ring]
            rw [hdiff, Real.cosh_sub]
            nlinarith [hang_mem.2, hdenst]
          · by_cases htm : t ≤ m
            · have hmin : min m (min s t) = min s t :=
                min_eq_right (le_trans (min_le_right s t) htm)
              rw [hmin]
              have hdiff : Real.cosh (s + t - 2 * min s t) = Real.cosh (s - t) := by
                rcases le_total s t with hst | hts
                · rw [min_eq_left hst, show s + t - 2 * s = -(s - t) by ring, Real.cosh_neg]
                · rw [min_eq_right hts, show s + t - 2 * t = s - t by ring]
              rw [hdiff, Real.cosh_sub]
              nlinarith [hang_mem.2, hdenst]
            · have hms : m ≤ s := le_of_not_ge hsm
              have hmt : m ≤ t := le_of_not_ge htm
              have hmin : min m (min s t) = m := min_eq_left (le_min hms hmt)
              rw [hmin]
              have hstep1 := cosh_tripod_mono hspos hs.2 htpos hm0 hmt
              have hstep2 := cosh_tripod_mono htpos ht.2 hApos hm0 hm_le_A
              have hsym1 : (Real.cosh t * Real.cosh A - Real.cosh (t + A - 2 * m)) /
                  (Real.sinh t * Real.sinh A) =
                  (Real.cosh A * Real.cosh t - Real.cosh (A + t - 2 * m)) /
                  (Real.sinh A * Real.sinh t) := by ring_nf
              have hsym2 : (Real.cosh B * Real.cosh A - Real.cosh (B + A - 2 * m)) /
                  (Real.sinh B * Real.sinh A) = ang := by
                dsimp only [ang]; rw [hC_eq]; ring_nf
              have hcomb : ang ≤ (Real.cosh s * Real.cosh t - Real.cosh (s + t - 2 * m)) /
                  (Real.sinh s * Real.sinh t) := by
                linarith
              rw [le_div_iff₀ hdenst] at hcomb
              linarith

-- ============================================================
-- Step 4: Exact Distance Formula and IsDivergenceType Gamma oPt
-- ============================================================

def listDist (u : List Bool) : List Alpha → List Bool → ℝ
  | [], w => (binDist u w : ℝ)
  | a :: rest, w => (binDist u (attachPt a) : ℝ) + 2 * stemLen a + listDist (attachPt a) rest w

lemma listDist_append_singleton (u : List Bool) (l : List Alpha) (a : Alpha) (w : List Bool) :
    listDist u (l ++ [a]) w =
      listDist u l (attachPt a) + 2 * stemLen a + (binDist (attachPt a) w : ℝ) := by
  induction l generalizing u with
  | nil => simp [listDist]
  | cons b rest ih =>
    simp only [List.cons_append, listDist, ih (attachPt b)]
    ring

lemma dist_oPt_bin_one (w : List Bool) :
    dist oPt (vertPt (VComb.bin 1 w)) = (w.length : ℝ) := by
  induction hn : w.length generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero hn
    subst hw
    rw [Nat.cast_zero]
    change dist oPt ⟨vertVec oV, vertVec_inTree oV⟩ = 0
    rw [show (⟨vertVec oV, vertVec_inTree oV⟩ : TreePt) = oPt from Subtype.ext vertVec_oV,
      dist_self]
  | succ n ih =>
    have hw : w ≠ [] := by intro h0; simp [h0] at hn
    have hne : VComb.bin 1 w ≠ oV := fun h0 => hw (by injection h0)
    rw [dist_oPt_vertPt_of_ne hne]
    have hp : parent (VComb.bin 1 w) = VComb.bin 1 w.dropLast := by simp [parent]
    have hpl : pLen (VComb.bin 1 w) = 1 := by simp [pLen, hw]
    rw [hp, hpl, ih w.dropLast (by simp [List.length_dropLast, hn])]
    push_cast; ring

lemma dist_oPt_bin_ne_one_step {g : W} (hg : g ≠ 1) (w : List Bool) :
    let a := g.1.getLast (fun h0 => hg (W.ext h0))
    dist oPt (vertPt (VComb.bin g w)) =
      dist oPt (vertPt (VComb.bin g (attachPt a))) + (binDist w (attachPt a) : ℝ) := by
  intro a
  induction hd : binDist w (attachPt a) generalizing w with
  | zero =>
    have hw : w = attachPt a := (binDist_eq_zero_iff w (attachPt a)).mp hd
    subst hw; simp
  | succ n ih =>
    have hw : w ≠ attachPt a := by intro h0; rw [h0, binDist_self] at hd; omega
    have hne : VComb.bin g w ≠ oV := fun h0 => hg (by injection h0)
    rw [dist_oPt_vertPt_of_ne hne]
    have hp : parent (VComb.bin g w) = VComb.bin g (stepBin w (attachPt a)) := by
      simp [parent, hg, a, hw]
    have hpl : pLen (VComb.bin g w) = 1 := by simp [pLen, hg, a, hw]
    have hdec : binDist (stepBin w (attachPt a)) (attachPt a) = n := by
      have := binDist_stepBin hw; omega
    rw [hp, hpl, ih (stepBin w (attachPt a)) hdec]
    push_cast; ring

lemma dist_oPt_bin_eq (g : W) (w : List Bool) :
    dist oPt (vertPt (VComb.bin g w)) = listDist [] g.1 w := by
  induction hn : g.1.length generalizing g w with
  | zero =>
    have hg : g = 1 := W.ext (List.eq_nil_of_length_eq_zero hn)
    subst hg
    rw [dist_oPt_bin_one]
    change (w.length : ℝ) = listDist [] [] w
    simp [listDist, binDist_nil_left]
  | succ n ih =>
    have hg : g ≠ 1 := fun h0 => by rw [h0] at hn; simp at hn
    set a := g.1.getLast (fun h0 => hg (W.ext h0))
    set g' := g * gen a
    have hend : endsWith g a = true := endsWith_getLast hg
    have hg'val : g'.1 = g.1.dropLast := by rw [mul_gen_val, if_pos hend]
    have hg'len : g'.1.length = n := by rw [hg'val, List.length_dropLast, hn]; omega
    have hg_split : g.1 = g'.1 ++ [a] := by
      rw [hg'val]
      exact (List.dropLast_append_getLast (fun h0 => hg (W.ext h0))).symm
    rw [dist_oPt_bin_ne_one_step hg w]
    have hne1 : VComb.bin g (attachPt a) ≠ oV := fun h0 => hg (by injection h0)
    rw [dist_oPt_vertPt_of_ne hne1]
    have hp1 : parent (VComb.bin g (attachPt a)) =
        VComb.portal g' a (by rw [endsWith_mul_gen, hend]; rfl) := by
      simp [parent, hg, a, g']
    have hpl1 : pLen (VComb.bin g (attachPt a)) = stemLen a := by
      simp [pLen, hg, a]
    have hne_portal : VComb.portal g' a (by rw [endsWith_mul_gen, hend]; rfl) ≠ oV :=
      fun h0 => nomatch h0
    rw [hp1, hpl1, dist_oPt_vertPt_of_ne hne_portal]
    have hp2 : parent (VComb.portal g' a (by rw [endsWith_mul_gen, hend]; rfl)) =
        VComb.bin g' (attachPt a) := rfl
    have hpl2 : pLen (VComb.portal g' a (by rw [endsWith_mul_gen, hend]; rfl)) = stemLen a := rfl
    rw [hp2, hpl2, ih g' (attachPt a) hg'len]
    conv_rhs => rw [hg_split]
    rw [listDist_append_singleton, binDist_comm w (attachPt a)]
    ring

noncomputable def wDist (g : W) : ℝ := dist oPt (rho g oPt)

lemma wDist_eq (g : W) : wDist g = listDist [] g.1 [] := by
  unfold wDist
  rw [rho_oPt, dist_oPt_bin_eq]

lemma listDist_append_of_inl_start (u : List Bool) (l₁ : List Alpha) (i : Fin 3)
    (l₂ : List Alpha) (w : List Bool) :
    listDist u (l₁ ++ Sum.inl i :: l₂) w =
      listDist u l₁ [] + listDist [] (Sum.inl i :: l₂) w := by
  induction l₁ generalizing u with
  | nil =>
    simp only [List.nil_append, listDist, attachPt, binDist_self, Nat.cast_zero, zero_add]
    ring
  | cons a rest ih =>
    simp only [List.cons_append, listDist, ih (attachPt a)]
    ring

lemma listDist_append_of_inl_end (u : List Bool) (l₁ : List Alpha) (i : Fin 3)
    (l₂ : List Alpha) (w : List Bool) :
    listDist u (l₁ ++ [Sum.inl i] ++ l₂) w =
      listDist u (l₁ ++ [Sum.inl i]) [] + listDist [] l₂ w := by
  induction l₁ generalizing u with
  | nil =>
    simp only [List.nil_append, List.cons_append, listDist, attachPt, binDist_self, Nat.cast_zero,
      add_zero]
  | cons a rest ih =>
    simp only [List.cons_append, listDist, ih (attachPt a)]
    ring

abbrev HPos := {h : W // h ≠ 1 ∧ ∀ a ∈ h.1, a.isLeft = true}
abbrev BPos := {b : W // b ≠ 1 ∧ ∀ a ∈ b.1, a.isRight = true}

lemma listDist_hPos (l : List Alpha) (hl : ∀ a ∈ l, a.isLeft = true) :
    listDist [] l [] = 20 * (l.length : ℝ) := by
  induction l with
  | nil => simp [listDist, binDist_self]
  | cons a rest ih =>
    have ha : a.isLeft = true := hl a (by simp)
    cases a with
    | inl i =>
      simp only [listDist, attachPt, binDist_self, Nat.cast_zero, zero_add, stemLen,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih (fun x hx => hl x (by simp [hx]))]
      ring
    | inr w => simp at ha

lemma wDist_hPos (h : HPos) : wDist h.1 = 20 * (h.1.1.length : ℝ) := by
  rw [wDist_eq, listDist_hPos h.1.1 h.2.2]

lemma listDist_ge_sum_stemLen (u : List Bool) (l : List Alpha) (w : List Bool) :
    (l.map (fun a => 2 * stemLen a)).sum ≤ listDist u l w := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil, List.sum_nil, listDist]
    exact Nat.cast_nonneg _
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, listDist]
    have hnn : (0 : ℝ) ≤ (binDist u (attachPt a) : ℝ) := Nat.cast_nonneg _
    have := ih (attachPt a)
    linarith

lemma wDist_ge_sum_stemLen (g : W) : (g.1.map (fun a => 2 * stemLen a)).sum ≤ wDist g := by
  rw [wDist_eq]; exact listDist_ge_sum_stemLen [] g.1 []

lemma wDist_pos_of_ne_one {g : W} (hg : g ≠ 1) : 0 < wDist g := by
  have hne : g.1 ≠ [] := fun h0 => hg (W.ext h0)
  cases hl : g.1 with
  | nil => exact (hne hl).elim
  | cons a rest =>
    have h1 := wDist_ge_sum_stemLen g
    rw [hl, List.map_cons, List.sum_cons] at h1
    have h2 : 0 ≤ (rest.map (fun x => 2 * stemLen x)).sum :=
      List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a', _, rfl⟩; linarith [ten_le_stemLen a'])
    linarith [ten_le_stemLen a]

-- Explicit bijection (Sigma n, Fin 3 x (Fin n -> Bool)) ≃ HPos
def stepFin3 (prev : Fin 3) (b : Bool) : Fin 3 :=
  prev + if b then 1 else 2

lemma stepFin3_ne (prev : Fin 3) (b : Bool) : prev ≠ stepFin3 prev b := by
  fin_cases prev <;> cases b <;> decide

def buildHList : ∀ (n : ℕ), Fin 3 → (Fin n → Bool) → List Alpha
  | 0, prev, _ => [Sum.inl prev]
  | n + 1, prev, f => Sum.inl prev :: buildHList n (stepFin3 prev (f 0)) (fun i => f i.succ)

lemma buildHList_length (n : ℕ) (prev : Fin 3) (f : Fin n → Bool) :
    (buildHList n prev f).length = n + 1 := by
  induction n generalizing prev with
  | zero => rfl
  | succ n ih => simp [buildHList, ih]

lemma buildHList_head (n : ℕ) (prev : Fin 3) (f : Fin n → Bool) :
    (buildHList n prev f).head? = some (Sum.inl prev) := by
  cases n <;> rfl

lemma buildHList_isReduced (n : ℕ) (prev : Fin 3) (f : Fin n → Bool) :
    IsReduced (buildHList n prev f) := by
  induction n generalizing prev with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨fun h => stepFin3_ne prev (f 0) (Sum.inl.inj h), trivial⟩
    | succ m =>
      have htail := ih (stepFin3 prev (f 0)) (fun i => f i.succ)
      change IsReduced (Sum.inl prev :: Sum.inl (stepFin3 prev (f 0)) :: _)
      exact ⟨fun h => stepFin3_ne prev (f 0) (Sum.inl.inj h), htail⟩

lemma buildHList_isLeft (n : ℕ) (prev : Fin 3) (f : Fin n → Bool) :
    ∀ a ∈ buildHList n prev f, a.isLeft = true := by
  induction n generalizing prev with
  | zero => intro a ha; simp [buildHList] at ha; subst ha; rfl
  | succ n ih =>
    intro a ha
    simp only [buildHList, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · rfl
    · exact ih _ _ a hrest

def hWordFun (p : Σ n : ℕ, Fin 3 × (Fin n → Bool)) : HPos :=
  ⟨⟨buildHList p.1 p.2.1 p.2.2, buildHList_isReduced p.1 p.2.1 p.2.2⟩,
   fun h0 => by
     have hlen := congrArg (fun x : W => x.1.length) h0
     simp [buildHList_length] at hlen,
   buildHList_isLeft p.1 p.2.1 p.2.2⟩

lemma hWordFun_bijective : Function.Bijective hWordFun := by
  constructor
  · rintro ⟨n₁, i₁, f₁⟩ ⟨n₂, i₂, f₂⟩ heq
    have hval : buildHList n₁ i₁ f₁ = buildHList n₂ i₂ f₂ :=
      congrArg (fun x : HPos => x.1.1) heq
    have hn : n₁ = n₂ := by
      have := congrArg List.length hval
      simp only [buildHList_length] at this; omega
    subst hn
    suffices ∀ (n : ℕ) (a b : Fin 3) (f g : Fin n → Bool),
        buildHList n a f = buildHList n b g → a = b ∧ f = g by
      rcases this n₁ i₁ i₂ f₁ f₂ hval with ⟨rfl, rfl⟩; rfl
    intro n
    induction n with
    | zero =>
      intro a b f g h
      simp only [buildHList, List.cons.injEq, Sum.inl.injEq, and_true] at h
      exact ⟨h, funext fun x => Fin.elim0 x⟩
    | succ n ih =>
      intro a b f g h
      simp only [buildHList, List.cons.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih _ _ _ _ htail with ⟨hstep, hf_tail⟩
      have h0 : f 0 = g 0 := by
        fin_cases a <;> cases hfa : f 0 <;> cases hga : g 0 <;>
          simp [stepFin3, hfa, hga] at hstep ⊢
      refine ⟨rfl, funext fun j => ?_⟩
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun hf_tail j
  · intro h
    have hne : h.1.1 ≠ [] := fun h0 => h.2.1 (W.ext h0)
    suffices ∀ (l : List Alpha), l ≠ [] → IsReduced l → (∀ a ∈ l, a.isLeft = true) →
        ∃ (n : ℕ) (i : Fin 3) (f : Fin n → Bool), buildHList n i f = l by
      rcases this h.1.1 hne h.1.2 h.2.2 with ⟨n, i, f, heq⟩
      exact ⟨⟨n, i, f⟩, Subtype.ext (W.ext heq)⟩
    intro l
    induction l with
    | nil => intro h0; exact (h0 rfl).elim
    | cons a rest ih =>
      intro _ hred hleft
      have ha : a.isLeft = true := hleft a (by simp)
      cases a with
      | inr w => simp at ha
      | inl i =>
        cases rest with
        | nil => exact ⟨0, i, Fin.elim0, rfl⟩
        | cons b rest' =>
          have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
          rcases ih hne' (isReduced_tail hred) (fun x hx => hleft x (by simp [hx])) with
            ⟨n, j, f, hbuild⟩
          have hb_eq : b = Sum.inl j := by
            have := congrArg List.head? hbuild
            rw [buildHList_head] at this
            exact (Option.some.inj this).symm
          have hij : i ≠ j := fun heq => hred.1 (by rw [heq, hb_eq])
          have hex_bit : ∃ bit : Bool, stepFin3 i bit = j := by
            fin_cases i <;> fin_cases j <;> simp at hij
            all_goals first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
          rcases hex_bit with ⟨bit, hbit⟩
          refine ⟨n + 1, i, Fin.cons bit f, ?_⟩
          simp only [buildHList, Fin.cons_zero, Fin.cons_succ, hbit, hbuild]

noncomputable def hWordEquiv : (Σ n : ℕ, Fin 3 × (Fin n → Bool)) ≃ HPos :=
  Equiv.ofBijective hWordFun hWordFun_bijective

noncomputable def SH (s : ℝ) : ℝ := ∑' h : HPos, Real.exp (-s * wDist h.1)

lemma summable_SH {s : ℝ} (hs : Real.log 2 / 20 < s) :
    Summable (fun h : HPos => Real.exp (-s * wDist h.1)) := by
  rw [← hWordEquiv.summable_iff]
  set q := Real.exp (-20 * s)
  have hqpos : 0 < q := Real.exp_pos _
  have h2q : 2 * q < 1 := by
    have hlt : -20 * s < -Real.log 2 := by linarith
    have hexp : q < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    linarith
  have hterm : ∀ p : (Σ n : ℕ, Fin 3 × (Fin n → Bool)),
      Real.exp (-s * wDist (hWordEquiv p).1) = q ^ (p.1 + 1) := by
    rintro ⟨n, i, f⟩
    change Real.exp (-s * wDist (hWordFun ⟨n, i, f⟩).1) = q ^ (n + 1)
    rw [wDist_hPos]
    change Real.exp (-s * (20 * ((buildHList n i f).length : ℝ))) = q ^ (n + 1)
    rw [buildHList_length, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  change Summable (fun p : (Σ n : ℕ, Fin 3 × (Fin n → Bool)) => Real.exp (-s * wDist (hWordEquiv p).1))
  simp_rw [hterm]
  rw [summable_sigma_of_nonneg (fun _ => pow_nonneg (le_of_lt hqpos) _)]
  refine ⟨fun n => Summable.of_finite, ?_⟩
  have hsum_n : ∀ n : ℕ, ∑' (_ : Fin 3 × (Fin n → Bool)), q ^ (n + 1) = 3 * q * (2 * q) ^ n := by
    intro n
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hsum_n]
  exact (summable_geometric_of_lt_one (by positivity) h2q).mul_left (3 * q)

lemma SH_eq {s : ℝ} (hs : Real.log 2 / 20 < s) :
    SH s = 3 * Real.exp (-20 * s) / (1 - 2 * Real.exp (-20 * s)) := by
  unfold SH
  rw [← hWordEquiv.tsum_eq]
  set q := Real.exp (-20 * s)
  have hqpos : 0 < q := Real.exp_pos _
  have h2q : 2 * q < 1 := by
    have hlt : -20 * s < -Real.log 2 := by linarith
    have hexp : q < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    linarith
  have hterm : ∀ p : (Σ n : ℕ, Fin 3 × (Fin n → Bool)),
      Real.exp (-s * wDist (hWordEquiv p).1) = q ^ (p.1 + 1) := by
    rintro ⟨n, i, f⟩
    change Real.exp (-s * wDist (hWordFun ⟨n, i, f⟩).1) = q ^ (n + 1)
    rw [wDist_hPos]
    change Real.exp (-s * (20 * ((buildHList n i f).length : ℝ))) = q ^ (n + 1)
    rw [buildHList_length, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hsumm : Summable (fun p : (Σ n : ℕ, Fin 3 × (Fin n → Bool)) => q ^ (p.1 + 1)) := by
    have h1 := hWordEquiv.summable_iff.mpr (summable_SH hs)
    exact h1.congr fun p => hterm p
  simp_rw [hterm]
  rw [hsumm.tsum_sigma]
  have hsum_n : ∀ n : ℕ, ∑' (_ : Fin 3 × (Fin n → Bool)), q ^ (n + 1) = 3 * q * (2 * q) ^ n := by
    intro n
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hsum_n]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2q]
  ring

-- Bounds and continuity for SB on [log 2 / 40, infty)
noncomputable def s0 : ℝ := Real.log 2 / 40
noncomputable def sHi : ℝ := Real.log 2 / 10

lemma s0_pos : 0 < s0 := div_pos (Real.log_pos one_lt_two) (by norm_num)

lemma sHi_pos : 0 < sHi := div_pos (Real.log_pos one_lt_two) (by norm_num)

noncomputable def aTerm (w : NonemptyBin) : ℝ :=
  Real.exp (-2000 * s0 * ((w.1.length : ℝ) ^ 2))

noncomputable def binWordEquiv : (Σ k : ℕ, (Fin (k + 1) → Bool)) ≃ NonemptyBin :=
  Equiv.ofBijective
    (fun p => ⟨List.ofFn p.2, by intro h0; have := congrArg List.length h0; simp at this⟩)
    ⟨by
      rintro ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ h
      have hval : List.ofFn f₁ = List.ofFn f₂ := congrArg Subtype.val h
      have hk : k₁ = k₂ := by
        have := congrArg List.length hval; simp at this; exact this
      subst hk
      exact Sigma.ext rfl (heq_of_eq (List.ofFn_injective hval)),
     by
      intro w
      have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2
      refine ⟨⟨w.1.length - 1, fun i => w.1[i.1]'(by omega)⟩, Subtype.ext ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        dsimp only
        rw [List.getElem_ofFn]⟩

lemma summable_aTerm_and_le :
    Summable aTerm ∧ ∑' w : NonemptyBin, aTerm w ≤ (1 / 500 : ℝ) := by
  have hterm : ∀ p : (Σ k : ℕ, (Fin (k + 1) → Bool)),
      aTerm (binWordEquiv p) = Real.exp (-50 * Real.log 2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2)) := by
    rintro ⟨k, f⟩
    change Real.exp (-2000 * (Real.log 2 / 40) * ((List.ofFn f).length : ℝ) ^ 2) = _
    rw [List.length_ofFn]
    congr 1; ring
  have hdom : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) * Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      (1 / 1000 : ℝ) ^ (k + 1) := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp1 : Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        Real.exp (-50 * Real.log 2 * ((k + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-50 * Real.log 2 * ((k + 1 : ℕ) : ℝ)) =
        ((2 : ℝ) ^ (-(50 : ℤ))) ^ (k + 1) := by
      rw [show -50 * Real.log 2 * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (-(50 : ℝ) * Real.log 2) by ring,
        Real.exp_nat_mul]
      congr 1
      rw [show -(50 : ℝ) * Real.log 2 = -((50 : ℕ) * Real.log 2) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have h1 : (2 : ℝ) ^ (k + 1) * Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-(50 : ℤ))) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (hexp1.trans_eq hexp2) (by positivity)
    rw [← mul_pow] at h1
    have hbase : (2 : ℝ) * (2 : ℝ) ^ (-(50 : ℤ)) ≤ (1 / 1000 : ℝ) := by norm_num
    exact h1.trans (pow_le_pow_left₀ (by positivity) hbase (k + 1))
  have hsum_k : ∀ k : ℕ,
      ∑' (_ : Fin (k + 1) → Bool), Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2)) =
      (2 : ℝ) ^ (k + 1) * Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hgeom : Summable (fun k : ℕ => (1 / 1000 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 1000 : ℝ) < 1)).mul_right (1 / 1000 : ℝ)
  have hsum_outer : Summable (fun k : ℕ =>
      ∑' (_ : Fin (k + 1) → Bool), Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2))) := by
    simp_rw [hsum_k]
    exact Summable.of_nonneg_of_le (fun k => by positivity) hdom hgeom
  have hsumm_exp : Summable (fun p : (Σ k : ℕ, Fin (k + 1) → Bool) =>
      Real.exp (-50 * Real.log 2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2))) := by
    rw [summable_sigma_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))]
    exact ⟨fun _ => Summable.of_finite, hsum_outer⟩
  have hsumm_sigma : Summable (fun p : (Σ k : ℕ, Fin (k + 1) → Bool) => aTerm (binWordEquiv p)) :=
    hsumm_exp.congr fun p => (hterm p).symm
  refine ⟨binWordEquiv.summable_iff.mp hsumm_sigma, ?_⟩
  rw [← binWordEquiv.tsum_eq]
  simp_rw [hterm]
  rw [hsumm_exp.tsum_sigma]
  simp_rw [hsum_k]
  calc ∑' k : ℕ, (2 : ℝ) ^ (k + 1) * Real.exp (-50 * Real.log 2 * (((k + 1 : ℕ) : ℝ) ^ 2))
      ≤ ∑' k : ℕ, (1 / 1000 : ℝ) ^ (k + 1) :=
        Summable.tsum_le_tsum hdom (by simpa only [hsum_k] using hsum_outer) hgeom
    _ = (1 / 1000 : ℝ) * ∑' k : ℕ, (1 / 1000 : ℝ) ^ k := by
        simp_rw [pow_succ']; rw [tsum_mul_left]
    _ = (1 / 1000 : ℝ) * (1 - 1 / 1000 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 1 / 500 := by norm_num

-- Inject BPos into Sigma r, Fin (r + 1) -> NonemptyBin
def extractRight (a : Alpha) (h : a.isRight = true) : NonemptyBin :=
  match a, h with
  | Sum.inr w, _ => w

def bPosToSeq (b : BPos) : Σ r : ℕ, (Fin (r + 1) → NonemptyBin) :=
  let hne : b.1.1 ≠ [] := fun h0 => b.2.1 (W.ext h0)
  have hpos : 0 < b.1.1.length := List.length_pos_of_ne_nil hne
  ⟨b.1.1.length - 1, fun i =>
    let a := b.1.1.get ⟨i.1, by omega⟩
    extractRight a (b.2.2 a (List.get_mem _ _))⟩

lemma bPosToSeq_injective : Function.Injective bPosToSeq := by
  intro b₁ b₂ heq
  apply Subtype.ext; apply W.ext
  have hlen : b₁.1.1.length = b₂.1.1.length := by
    have h1 := congrArg Sigma.fst heq
    dsimp only [bPosToSeq] at h1
    have hp1 : 0 < b₁.1.1.length := List.length_pos_of_ne_nil (fun h0 => b₁.2.1 (W.ext h0))
    have hp2 : 0 < b₂.1.1.length := List.length_pos_of_ne_nil (fun h0 => b₂.2.1 (W.ext h0))
    omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hfn : ∀ (x y : Σ r : ℕ, Fin (r + 1) → NonemptyBin), x = y →
      ∀ (k : ℕ) (hk1 : k < x.1 + 1) (hk2 : k < y.1 + 1), x.2 ⟨k, hk1⟩ = y.2 ⟨k, hk2⟩ := by
    rintro x _ rfl k hk1 hk2; rfl
  have hp1 : 0 < b₁.1.1.length := List.length_pos_of_ne_nil (fun h0 => b₁.2.1 (W.ext h0))
  have hp2 : 0 < b₂.1.1.length := List.length_pos_of_ne_nil (fun h0 => b₂.2.1 (W.ext h0))
  have hwi := hfn _ _ heq i (by dsimp [bPosToSeq]; omega) (by dsimp [bPosToSeq]; omega)
  dsimp only [bPosToSeq] at hwi
  have ha1 := b₁.2.2 (b₁.1.1[i]'hi1) (List.getElem_mem hi1)
  have ha2 := b₂.2.2 (b₂.1.1[i]'hi2) (List.getElem_mem hi2)
  have heq_a : ∀ (a : Alpha) (ha : a.isRight = true), a = Sum.inr (extractRight a ha) := by
    intro a ha; cases a with | inl _ => simp at ha | inr w => rfl
  simp only [List.get_eq_getElem] at hwi
  rw [heq_a _ ha1, heq_a _ ha2, hwi]

lemma bPos_term_le_prod (b : BPos) :
    Real.exp (-s0 * wDist b.1) ≤ ∏ i : Fin ((bPosToSeq b).1 + 1), aTerm ((bPosToSeq b).2 i) := by
  have hge := wDist_ge_sum_stemLen b.1
  have hne : b.1.1 ≠ [] := fun h0 => b.2.1 (W.ext h0)
  have hpos : 0 < b.1.1.length := List.length_pos_of_ne_nil hne
  have hprod : ∏ i : Fin ((bPosToSeq b).1 + 1), aTerm ((bPosToSeq b).2 i) =
      Real.exp (-s0 * (b.1.1.map (fun a => 2 * stemLen a)).sum) := by
    simp only [aTerm]
    rw [← Real.exp_sum]
    congr 1
    have hlen_eq : (bPosToSeq b).1 + 1 = b.1.1.length := by dsimp [bPosToSeq]; omega
    have hmap_sum : (b.1.1.map (fun a => 2 * stemLen a)).sum =
        ∑ i : Fin b.1.1.length, 2 * stemLen (b.1.1.get i) := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp [List.get_eq_getElem]
    rw [hmap_sum, Finset.mul_sum]
    refine Finset.sum_equiv (finCongr hlen_eq) (fun _ => by simp) (fun i _ => ?_)
    have hget : b.1.1.get (finCongr hlen_eq i) = b.1.1.get ⟨i.1, by omega⟩ := by
      congr 1
    rw [hget]
    dsimp only [bPosToSeq]
    have ha := b.2.2 (b.1.1.get ⟨i.1, by omega⟩) (List.get_mem _ _)
    have heq_a : ∀ (a : Alpha) (ha : a.isRight = true),
        2 * stemLen a = 2000 * (((extractRight a ha).1.length : ℝ) ^ 2) := by
      intro a ha; cases a with | inl _ => simp at ha | inr w => simp [extractRight, stemLen]; ring
    rw [heq_a _ ha]
    ring
  rw [hprod]
  exact Real.exp_le_exp.mpr (by nlinarith [s0_pos])

noncomputable def SB (s : ℝ) : ℝ := ∑' b : BPos, Real.exp (-s * wDist b.1)

lemma ennreal_tsum_fin_prod_aux {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, ∑' g : Fin n → α, ∏ i : Fin n, f (g i) = (∑' x : α, f x) ^ n
  | 0 => by simp
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => funext fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hprod_eq : ∀ g : Fin (n + 1) → α,
        ∏ i : Fin (n + 1), f (g i) = f (e g).1 * ∏ i : Fin n, f ((e g).2 i) := fun g =>
      Fin.prod_univ_succ (fun i => f (g i))
    simp_rw [hprod_eq]
    rw [e.tsum_eq (fun p => f p.1 * ∏ i : Fin n, f (p.2 i))]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennreal_tsum_fin_prod_aux f n, pow_succ']

lemma summable_fin_prod {α : Type*} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f) (n : ℕ) :
    Summable (fun g : Fin n → α => ∏ i : Fin n, f (g i)) ∧
      ∑' g : Fin n → α, ∏ i : Fin n, f (g i) = (∑' x : α, f x) ^ n := by
  have htsum_e : ∑' g : Fin n → α, ENNReal.ofReal (∏ i : Fin n, f (g i)) =
      ENNReal.ofReal ((∑' x : α, f x) ^ n) := by
    have h1 : ∀ g : Fin n → α, ENNReal.ofReal (∏ i : Fin n, f (g i)) =
        ∏ i : Fin n, ENNReal.ofReal (f (g i)) := fun g =>
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hf0 (g i))
    simp_rw [h1]
    rw [ennreal_tsum_fin_prod_aux (f := fun x => ENNReal.ofReal (f x)) n,
      ← ENNReal.ofReal_tsum_of_nonneg hf0 hfs,
      ENNReal.ofReal_pow (tsum_nonneg hf0)]
  have hne_top : ∑' g : Fin n → α, ENNReal.ofReal (∏ i : Fin n, f (g i)) ≠ ⊤ := by
    rw [htsum_e]; exact ENNReal.ofReal_ne_top
  have hs_nn : Summable (fun g : Fin n → α => (ENNReal.ofReal (∏ i : Fin n, f (g i))).toReal) :=
    ENNReal.summable_toReal hne_top
  have hcongr : ∀ g : Fin n → α, (ENNReal.ofReal (∏ i : Fin n, f (g i))).toReal =
      ∏ i : Fin n, f (g i) := fun g =>
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hf0 (g i)))
  have hsumm : Summable (fun g : Fin n → α => ∏ i : Fin n, f (g i)) :=
    hs_nn.congr hcongr
  refine ⟨hsumm, ?_⟩
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun g => Finset.prod_nonneg (fun i _ => hf0 (g i))) hsumm
  rw [← h2] at htsum_e
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun g => Finset.prod_nonneg (fun i _ => hf0 (g i))))
    (pow_nonneg (tsum_nonneg hf0) n)).mp htsum_e

lemma real_tsum_comp_le_tsum_of_inj {α β : Type*} {e : α → β} (he : Function.Injective e)
    {g : β → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgs : Summable g) :
    ∑' x : α, g (e x) ≤ ∑' y : β, g y := by
  have hcomp : Summable (fun x : α => g (e x)) := hgs.comp_injective he
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hg0)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => hg0 (e x)) hcomp,
    ENNReal.ofReal_tsum_of_nonneg hg0 hgs]
  exact ENNReal.tsum_comp_le_tsum_of_injective he (fun y => ENNReal.ofReal (g y))

lemma summable_SB_s0_and_lt :
    Summable (fun b : BPos => Real.exp (-s0 * wDist b.1)) ∧ SB s0 < (1 / 100 : ℝ) := by
  rcases summable_aTerm_and_le with ⟨ha_summ, ha_le⟩
  set A := ∑' w : NonemptyBin, aTerm w
  have hA0 : 0 ≤ A := tsum_nonneg (fun _ => le_of_lt (Real.exp_pos _))
  have hAlt1 : A < 1 := by linarith
  have hfin : ∀ r : ℕ, Summable (fun f : Fin (r + 1) → NonemptyBin => ∏ i, aTerm (f i)) ∧
      ∑' f : Fin (r + 1) → NonemptyBin, ∏ i, aTerm (f i) = A ^ (r + 1) :=
    fun r => summable_fin_prod (fun _ => le_of_lt (Real.exp_pos _)) ha_summ (r + 1)
  have hsumm_sigma : Summable (fun p : (Σ r : ℕ, Fin (r + 1) → NonemptyBin) =>
      ∏ i : Fin (p.1 + 1), aTerm (p.2 i)) := by
    refine (summable_sigma_of_nonneg (f := fun p : (Σ r : ℕ, Fin (r + 1) → NonemptyBin) =>
      ∏ i : Fin (p.1 + 1), aTerm (p.2 i))
      (fun p => Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))).mpr ?_
    refine ⟨fun r => (hfin r).1, ?_⟩
    simp_rw [fun r => (hfin r).2]
    simpa [pow_succ'] using (summable_geometric_of_lt_one hA0 hAlt1).mul_left A
  have hsumm_comp : Summable (fun b : BPos => ∏ i : Fin ((bPosToSeq b).1 + 1), aTerm ((bPosToSeq b).2 i)) :=
    hsumm_sigma.comp_injective bPosToSeq_injective
  have hsumm_b : Summable (fun b : BPos => Real.exp (-s0 * wDist b.1)) :=
    Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) bPos_term_le_prod hsumm_comp
  refine ⟨hsumm_b, ?_⟩
  unfold SB
  calc ∑' b : BPos, Real.exp (-s0 * wDist b.1)
      ≤ ∑' b : BPos, ∏ i : Fin ((bPosToSeq b).1 + 1), aTerm ((bPosToSeq b).2 i) :=
        Summable.tsum_le_tsum bPos_term_le_prod hsumm_b hsumm_comp
    _ ≤ ∑' p : (Σ r : ℕ, Fin (r + 1) → NonemptyBin), ∏ i : Fin (p.1 + 1), aTerm (p.2 i) :=
        real_tsum_comp_le_tsum_of_inj bPosToSeq_injective
          (fun _ => Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))) hsumm_sigma
    _ = ∑' r : ℕ, A ^ (r + 1) := by
        rw [hsumm_sigma.tsum_sigma]
        simp_rw [fun r => (hfin r).2]
    _ = A * (1 - A)⁻¹ := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one hA0 hAlt1]
    _ ≤ (1 / 500 : ℝ) * (1 - 1 / 500 : ℝ)⁻¹ := by
        apply mul_le_mul ha_le ?_ (by positivity) (by norm_num)
        rw [inv_le_inv₀ (by linarith) (by norm_num)]
        linarith
    _ < 1 / 100 := by norm_num

lemma summable_SB {s : ℝ} (hs : s0 ≤ s) :
    Summable (fun b : BPos => Real.exp (-s * wDist b.1)) :=
  Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _))
    (fun b => Real.exp_le_exp.mpr (by nlinarith [wDist_pos_of_ne_one b.2.1]))
    summable_SB_s0_and_lt.1

lemma SB_continuousOn : ContinuousOn SB (Set.Ici s0) := by
  unfold SB
  refine continuousOn_tsum (u := fun b : BPos => Real.exp (-s0 * wDist b.1)) ?_
    summable_SB_s0_and_lt.1 ?_
  · intro b
    exact (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn
  · intro b s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [wDist_pos_of_ne_one b.2.1, Set.mem_Ici.mp hs])

def sampleB : BPos :=
  ⟨gen (Sum.inr ⟨[false], by simp⟩),
   fun h0 => by have := congrArg (fun x : W => x.1.length) h0; simp [gen] at this,
   fun a ha => by simp [gen] at ha; subst ha; rfl⟩

lemma wDist_sampleB : wDist sampleB.1 = 2002 := by
  rw [wDist_eq]
  change listDist [] [Sum.inr ⟨[false], _⟩] [] = 2002
  simp [listDist, attachPt, stemLen, binDist, commonPrefixLen]
  norm_num

lemma SB_strictAntiOn : StrictAntiOn SB (Set.Ici s0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  unfold SB
  have hle : ∀ b : BPos, Real.exp (-s₂ * wDist b.1) ≤ Real.exp (-s₁ * wDist b.1) := fun b =>
    Real.exp_le_exp.mpr (by nlinarith [wDist_pos_of_ne_one b.2.1])
  have hlt0 : Real.exp (-s₂ * wDist sampleB.1) < Real.exp (-s₁ * wDist sampleB.1) :=
    Real.exp_lt_exp.mpr (by nlinarith [wDist_pos_of_ne_one sampleB.2.1])
  exact Summable.tsum_lt_tsum (i := sampleB) hle hlt0 (summable_SB hs₂) (summable_SB hs₁)

lemma SB_ge_sample {s : ℝ} (hs : s0 ≤ s) : Real.exp (-2002 * s) ≤ SB s := by
  unfold SB
  have := Summable.le_tsum (summable_SB hs) sampleB (fun _ _ => le_of_lt (Real.exp_pos _))
  rw [wDist_sampleB] at this
  simpa [mul_comm] using this

lemma SB_lt_hundredth {s : ℝ} (hs : s0 ≤ s) : SB s < (1 / 100 : ℝ) := by
  by_cases heq : s = s0
  · subst heq; exact summable_SB_s0_and_lt.2
  · exact lt_trans (SB_strictAntiOn (le_refl s0) hs (lt_of_le_of_ne hs (Ne.symm heq)))
      summable_SB_s0_and_lt.2

lemma SH_strictAntiOn : StrictAntiOn SH (Set.Ioi (Real.log 2 / 20)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [SH_eq hs₁, SH_eq hs₂]
  set q₁ := Real.exp (-20 * s₁)
  set q₂ := Real.exp (-20 * s₂)
  have hq21 : q₂ < q₁ := Real.exp_lt_exp.mpr (by linarith)
  have h1 : 0 < 1 - 2 * q₁ := by
    have : q₁ < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hs₁])
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this; linarith
  have h2 : 0 < 1 - 2 * q₂ := by linarith
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

lemma SH_continuousOn : ContinuousOn SH (Set.Ioi (Real.log 2 / 20)) := by
  have hcont : ContinuousOn (fun s => 3 * Real.exp (-20 * s) / (1 - 2 * Real.exp (-20 * s)))
      (Set.Ioi (Real.log 2 / 20)) := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · exact (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · intro s hs
      have : Real.exp (-20 * s) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hs])
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
      linarith
  exact hcont.congr fun s hs => SH_eq hs

noncomputable def Phi (s : ℝ) : ℝ := SH s * SB s

lemma exists_critical_root :
    ∃ crit : ℝ, Real.log 2 / 20 < crit ∧ crit < sHi ∧ Phi crit = 1 ∧
      ∀ s : ℝ, crit < s → Phi s < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set cB := Real.exp (-2002 * sHi)
  have hcB_pos : 0 < cB := Real.exp_pos _
  set delta := min (1 / 4 : ℝ) (cB / 2)
  have hdelta_pos : 0 < delta := lt_min (by norm_num) (by linarith)
  have hdelta_le1 : delta ≤ 1 / 4 := min_le_left _ _
  have hdelta_le2 : delta ≤ cB / 2 := min_le_right _ _
  set qLo := (1 - delta) / 2
  have hqLo_gt : (1 / 4 : ℝ) < qLo := by dsimp [qLo]; linarith
  have hqLo_lt : qLo < (1 / 2 : ℝ) := by dsimp [qLo]; linarith
  set sLo := -Real.log qLo / 20
  have hsLo_gt : Real.log 2 / 20 < sLo := by
    have : Real.log qLo < Real.log (1 / 2) := Real.log_lt_log (by linarith) hqLo_lt
    rw [one_div, Real.log_inv] at this
    dsimp [sLo]; linarith
  have hsLo_lt : sLo < sHi := by
    have : Real.log (1 / 4) < Real.log qLo := Real.log_lt_log (by norm_num) hqLo_gt
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hlog4] at this
    dsimp [sLo, sHi]; linarith
  have hs0_le_sLo : s0 ≤ sLo := by dsimp [s0]; linarith
  have hqLo_exp : Real.exp (-20 * sLo) = qLo := by
    rw [show -20 * sLo = Real.log qLo by dsimp [sLo]; ring, Real.exp_log (by linarith)]
  have hSH_sLo : SH sLo = 3 * qLo / delta := by
    rw [SH_eq hsLo_gt, hqLo_exp]
    have : 1 - 2 * qLo = delta := by dsimp [qLo]; ring
    rw [this]
  have hSB_sLo : cB ≤ SB sLo := by
    have h1 := SB_ge_sample hs0_le_sLo
    have h2 : cB ≤ Real.exp (-2002 * sLo) := Real.exp_le_exp.mpr (by linarith)
    exact h2.trans h1
  have hPhi_sLo : 1 < Phi sLo := by
    unfold Phi
    rw [hSH_sLo]
    have h1 : 3 * qLo / delta * cB ≤ 3 * qLo / delta * SB sLo :=
      mul_le_mul_of_nonneg_left hSB_sLo (by positivity)
    have h2 : 1 < 3 * qLo / delta * cB := by
      rw [div_mul_eq_mul_div, one_lt_div hdelta_pos]
      nlinarith
    linarith
  have hSH_sHi : SH sHi = 3 / 2 := by
    rw [SH_eq (by dsimp [sHi]; linarith)]
    have hexp : Real.exp (-20 * sHi) = 1 / 4 := by
      rw [show -20 * sHi = -((2 : ℕ) * Real.log 2) by dsimp [sHi]; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hexp]; norm_num
  have hPhi_sHi : Phi sHi < 1 := by
    unfold Phi
    rw [hSH_sHi]
    have := SB_lt_hundredth (s := sHi) (by dsimp [s0, sHi]; linarith)
    linarith
  have hcont : ContinuousOn Phi (Set.Icc sLo sHi) := by
    apply ContinuousOn.mul
    · exact SH_continuousOn.mono (fun s hs => lt_of_lt_of_le hsLo_gt hs.1)
    · exact SB_continuousOn.mono (fun s hs => le_trans hs0_le_sLo hs.1)
  have hmem : (1 : ℝ) ∈ Set.Icc (Phi sHi) (Phi sLo) := ⟨le_of_lt hPhi_sHi, le_of_lt hPhi_sLo⟩
  rcases intermediate_value_Icc' (le_of_lt hsLo_lt) hcont hmem with ⟨crit, hcrit_mem, hPhi_crit⟩
  have hcrit_gt : Real.log 2 / 20 < crit := lt_of_lt_of_le hsLo_gt hcrit_mem.1
  have hcrit_lt : crit < sHi := lt_of_le_of_ne hcrit_mem.2 (fun heq => by rw [heq] at hPhi_crit; linarith)
  refine ⟨crit, hcrit_gt, hcrit_lt, hPhi_crit, ?_⟩
  intro s hs
  have hs_gt : Real.log 2 / 20 < s := lt_trans hcrit_gt hs
  have hs0_crit : s0 ≤ crit := by dsimp [s0]; linarith
  have hs0_s : s0 ≤ s := le_trans hs0_crit (le_of_lt hs)
  have hSH_lt : SH s < SH crit := SH_strictAntiOn hcrit_gt hs_gt hs
  have hSB_lt : SB s < SB crit := SB_strictAntiOn hs0_crit hs0_s hs
  have hSH_pos : 0 < SH s := by
    rw [SH_eq hs_gt]
    have hq : Real.exp (-20 * s) < 1 / 2 := by
      have : Real.exp (-20 * s) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by linarith)
  have hSB_pos : 0 < SB crit := lt_of_lt_of_le (Real.exp_pos _) (SB_ge_sample hs0_crit)
  unfold Phi at hPhi_crit ⊢
  nlinarith

-- Alternating block embeddings for lower bound (at crit) and upper bound (for s > crit)
lemma isReduced_append_of_last_ne_head {l₁ l₂ : List Alpha}
    (h1 : IsReduced l₁) (h2 : IsReduced l₂)
    (hne : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → a ≠ b) : IsReduced (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b rest₂ => exact ⟨hne a b rfl rfl, h2⟩
    | cons c rest' =>
      refine ⟨h1.1, ih h1.2 fun x y hx hy => hne x y ?_ hy⟩
      simpa using hx

def concatHB : ∀ (m : ℕ), (Fin m → HPos × BPos) → List Alpha
  | 0, _ => []
  | m + 1, f => (f 0).1.1.1 ++ (f 0).2.1.1 ++ concatHB m (fun i => f i.succ)

lemma concatHB_head_isLeft {m : ℕ} (f : Fin m → HPos × BPos) {a : Alpha}
    (ha : (concatHB m f).head? = some a) : a.isLeft = true := by
  cases m with
  | zero => simp [concatHB] at ha
  | succ m =>
    simp only [concatHB, List.append_assoc] at ha
    have hne : (f 0).1.1.1 ≠ [] := fun h0 => (f 0).1.2.1 (W.ext h0)
    cases hl : (f 0).1.1.1 with
    | nil => exact (hne hl).elim
    | cons x xs =>
      rw [hl, List.cons_append, List.head?_cons] at ha
      have hxa : x = a := Option.some.inj ha
      subst hxa
      exact (f 0).1.2.2 x (by rw [hl]; simp)

lemma concatHB_isReduced (m : ℕ) (f : Fin m → HPos × BPos) : IsReduced (concatHB m f) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    simp only [concatHB, List.append_assoc]
    apply isReduced_append_of_last_ne_head (f 0).1.1.2
    · apply isReduced_append_of_last_ne_head (f 0).2.1.2 (ih _)
      intro a b ha hb
      have hR : a.isRight = true := (f 0).2.2.2 a (List.mem_of_getLast? ha)
      have hL : b.isLeft = true := concatHB_head_isLeft _ hb
      intro heq; subst heq; cases a <;> simp at hR hL
    · intro a b ha hb
      have hL : a.isLeft = true := (f 0).1.2.2 a (List.mem_of_getLast? ha)
      have hne : (f 0).2.1.1 ≠ [] := fun h0 => (f 0).2.2.1 (W.ext h0)
      cases hl : (f 0).2.1.1 with
      | nil => exact (hne hl).elim
      | cons x xs =>
        rw [hl, List.cons_append, List.head?_cons] at hb
        have hxb : x = b := Option.some.inj hb
        subst hxb
        have hR : x.isRight = true := (f 0).2.2.2 x (by rw [hl]; simp)
        intro heq; subst heq; cases a <;> simp at hL hR

lemma listDist_append_hPos (l₁ : List Alpha) (h : HPos) (l₂ : List Alpha) :
    listDist [] (l₁ ++ h.1.1 ++ l₂) [] =
      listDist [] l₁ [] + wDist h.1 + listDist [] l₂ [] := by
  have hne : h.1.1 ≠ [] := fun h0 => h.2.1 (W.ext h0)
  cases hhead : h.1.1 with
  | nil => exact (hne hhead).elim
  | cons a rest =>
    have ha : a.isLeft = true := h.2.2 a (by rw [hhead]; simp)
    cases a with
    | inr w => simp at ha
    | inl i =>
      have h1 : listDist [] (l₁ ++ h.1.1 ++ l₂) [] =
          listDist [] l₁ [] + listDist [] (h.1.1 ++ l₂) [] := by
        rw [List.append_assoc, hhead]
        exact listDist_append_of_inl_start [] l₁ i (rest ++ l₂) []
      have hlast : h.1.1.getLast hne ∈ h.1.1 := List.getLast_mem hne
      have hlastL : (h.1.1.getLast hne).isLeft = true := h.2.2 _ hlast
      cases hlg : h.1.1.getLast hne with
      | inr w => rw [hlg] at hlastL; simp at hlastL
      | inl j =>
        have hsplit : h.1.1 = h.1.1.dropLast ++ [Sum.inl j] := by
          rw [← hlg]; exact (List.dropLast_append_getLast hne).symm
        have h2 : listDist [] (h.1.1 ++ l₂) [] =
            listDist [] h.1.1 [] + listDist [] l₂ [] := by
          conv_lhs => rw [hsplit]
          rw [listDist_append_of_inl_end [] h.1.1.dropLast j l₂ [], ← hsplit]
        rw [← hhead, h1, h2, wDist_eq]
        ring

lemma listDist_concatHB (m : ℕ) (f : Fin m → HPos × BPos) :
    listDist [] (concatHB m f) [] = ∑ i : Fin m, (wDist (f i).1.1 + wDist (f i).2.1) := by
  induction m with
  | zero => simp [concatHB, listDist, binDist_self]
  | succ m ih =>
    simp only [concatHB, Fin.sum_univ_succ]
    have h1 := listDist_append_hPos [] (f 0).1 ((f 0).2.1.1 ++ concatHB m (fun i => f i.succ))
    simp only [List.nil_append] at h1
    have h0 : listDist [] ([] : List Alpha) [] = 0 := by simp [listDist, binDist_self]
    rw [List.append_assoc, h1, h0, zero_add]
    cases m with
    | zero =>
      simp only [concatHB, List.append_nil, Fin.sum_univ_zero, add_zero, wDist_eq]
    | succ m' =>
      set g : Fin (m' + 1) → HPos × BPos := fun i => f i.succ
      have h2 := listDist_append_hPos (f 0).2.1.1 (g 0).1
        ((g 0).2.1.1 ++ concatHB m' (fun i => g i.succ))
      have hcat : (f 0).2.1.1 ++ concatHB (m' + 1) g =
          (f 0).2.1.1 ++ (g 0).1.1.1 ++ ((g 0).2.1.1 ++ concatHB m' (fun i => g i.succ)) := by
        simp [concatHB, List.append_assoc]
      have htail : wDist (g 0).1.1 +
          listDist [] ((g 0).2.1.1 ++ concatHB m' (fun i => g i.succ)) [] =
          listDist [] (concatHB (m' + 1) g) [] := by
        have h3 := listDist_append_hPos [] (g 0).1 ((g 0).2.1.1 ++ concatHB m' (fun i => g i.succ))
        simp only [List.nil_append, h0, zero_add] at h3
        simp only [concatHB, List.append_assoc, h3]
      change wDist (f 0).1.1 + listDist [] ((f 0).2.1.1 ++ concatHB (m' + 1) g) [] =
        wDist (f 0).1.1 + wDist (f 0).2.1 + ∑ i : Fin (m' + 1), (wDist (g i).1.1 + wDist (g i).2.1)
      rw [hcat, h2, add_assoc (listDist [] (f 0).2.1.1 []), htail, ih g, ← wDist_eq (f 0).2.1]
      ring

lemma list_eq_of_prefix_pred {p : Alpha → Bool} {l₁ l₂ r₁ r₂ : List Alpha}
    (hl1 : ∀ a ∈ l₁, p a = true) (hl2 : ∀ a ∈ l₂, p a = true)
    (hr1 : ∀ a, r₁.head? = some a → p a = false) (hr2 : ∀ a, r₂.head? = some a → p a = false)
    (heq : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, heq⟩
    | cons b bs =>
      exfalso
      simp only [List.nil_append, List.cons_append] at heq
      have h1 : p b = false := hr1 b (by rw [heq]; rfl)
      have h2 : p b = true := hl2 b (by simp)
      rw [h1] at h2; cases h2
  | cons a as ih =>
    cases l₂ with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at heq
      have h1 : p a = false := hr2 a (by rw [← heq]; rfl)
      have h2 : p a = true := hl1 a (by simp)
      rw [h1] at h2; cases h2
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rcases ih (fun x hx => hl1 x (by simp [hx])) (fun x hx => hl2 x (by simp [hx])) htail with
        ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

lemma concatHB_injective : Function.Injective (fun p : (Σ m : ℕ, Fin m → HPos × BPos) => concatHB p.1 p.2) := by
  rintro ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ heq
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero =>
      refine Sigma.ext rfl (heq_of_eq (funext fun x => Fin.elim0 x))
    | succ m₂ =>
      exfalso
      simp only [concatHB] at heq
      have hne : (f₂ 0).1.1.1 ≠ [] := fun h0 => (f₂ 0).1.2.1 (W.ext h0)
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  | succ m₁ ih =>
    cases m₂ with
    | zero =>
      exfalso
      simp only [concatHB] at heq
      have hne : (f₁ 0).1.1.1 ≠ [] := fun h0 => (f₁ 0).1.2.1 (W.ext h0)
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    | succ m₂ =>
      simp only [concatHB, List.append_assoc] at heq
      have hsplit1 := list_eq_of_prefix_pred (p := Sum.isLeft) (f₁ 0).1.2.2 (f₂ 0).1.2.2
        (fun a ha => by
          have hne : (f₁ 0).2.1.1 ≠ [] := fun h0 => (f₁ 0).2.2.1 (W.ext h0)
          cases hl : (f₁ 0).2.1.1 with
          | nil => exact (hne hl).elim
          | cons x xs =>
            rw [hl, List.cons_append, List.head?_cons] at ha
            have hxa := Option.some.inj ha; subst hxa
            have hR := (f₁ 0).2.2.2 x (by rw [hl]; simp)
            cases x <;> simp at hR ⊢)
        (fun a ha => by
          have hne : (f₂ 0).2.1.1 ≠ [] := fun h0 => (f₂ 0).2.2.1 (W.ext h0)
          cases hl : (f₂ 0).2.1.1 with
          | nil => exact (hne hl).elim
          | cons x xs =>
            rw [hl, List.cons_append, List.head?_cons] at ha
            have hxa := Option.some.inj ha; subst hxa
            have hR := (f₂ 0).2.2.2 x (by rw [hl]; simp)
            cases x <;> simp at hR ⊢)
        heq
      have hsplit2 := list_eq_of_prefix_pred (p := Sum.isRight) (f₁ 0).2.2.2 (f₂ 0).2.2.2
        (fun a ha => by
          have hL := concatHB_head_isLeft _ ha
          cases a <;> simp at hL ⊢)
        (fun a ha => by
          have hL := concatHB_head_isLeft _ ha
          cases a <;> simp at hL ⊢)
        hsplit1.2
      have htail := ih (f₁ := fun i : Fin m₁ => f₁ i.succ) (m₂ := m₂)
        (f₂ := fun i : Fin m₂ => f₂ i.succ) hsplit2.2
      have hm : m₁ = m₂ := congrArg Sigma.fst htail
      subst hm
      have htail_fn : (fun i : Fin m₁ => f₁ i.succ) = (fun i : Fin m₁ => f₂ i.succ) :=
        eq_of_heq (Sigma.ext_iff.mp htail).2
      refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
      cases i using Fin.cases with
      | zero => exact Prod.ext (Subtype.ext (W.ext hsplit1.1)) (Subtype.ext (W.ext hsplit2.1))
      | succ j => exact congrFun htail_fn j

def hbEmbed (p : Σ m : ℕ, Fin (m + 1) → HPos × BPos) : W :=
  ⟨concatHB (p.1 + 1) p.2, concatHB_isReduced (p.1 + 1) p.2⟩

lemma hbEmbed_injective : Function.Injective hbEmbed := by
  rintro ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ h
  have hval : concatHB (m₁ + 1) f₁ = concatHB (m₂ + 1) f₂ := congrArg Subtype.val h
  have hsig := concatHB_injective (a₁ := ⟨m₁ + 1, f₁⟩) (a₂ := ⟨m₂ + 1, f₂⟩) hval
  have hm : m₁ = m₂ := Nat.succ.inj (congrArg Sigma.fst hsig)
  subst hm
  exact Sigma.ext rfl (Sigma.ext_iff.mp hsig).2

-- Block decomposition for upper bound on W
abbrev BlockDecomp := Option BPos × (Σ m : ℕ, Fin m → HPos × BPos) × Option HPos

def optBList : Option BPos → List Alpha
  | none => []
  | some b => b.1.1

def optHList : Option HPos → List Alpha
  | none => []
  | some h => h.1.1

noncomputable def optBDist : Option BPos → ℝ
  | none => 0
  | some b => wDist b.1

noncomputable def optHDist : Option HPos → ℝ
  | none => 0
  | some h => wDist h.1

def reconstructList (d : BlockDecomp) : List Alpha :=
  optBList d.1 ++ concatHB d.2.1.1 d.2.1.2 ++ optHList d.2.2

noncomputable def blockDist (d : BlockDecomp) : ℝ :=
  optBDist d.1 +
    (∑ i : Fin d.2.1.1, (wDist (d.2.1.2 i).1.1 + wDist (d.2.1.2 i).2.1)) +
    optHDist d.2.2

lemma listDist_reconstructList (d : BlockDecomp) :
    listDist [] (reconstructList d) [] = blockDist d := by
  rcases d with ⟨ob, ⟨m, f⟩, oh⟩
  unfold reconstructList blockDist
  dsimp only
  have h0 : listDist [] ([] : List Alpha) [] = 0 := by simp [listDist, binDist_self]
  cases m with
  | zero =>
    simp only [concatHB, List.append_nil, Fin.sum_univ_zero, add_zero]
    cases ob with
    | none =>
      cases oh with
      | none => simp [optBList, optHList, optBDist, optHDist, h0]
      | some h => simp [optBList, optHList, optBDist, optHDist, wDist_eq]
    | some b =>
      cases oh with
      | none => simp [optBList, optHList, optBDist, optHDist, wDist_eq]
      | some h =>
        have := listDist_append_hPos b.1.1 h []
        simp only [List.append_nil, h0, add_zero, wDist_eq] at this
        simpa [optBList, optHList, optBDist, optHDist, wDist_eq] using this
  | succ m' =>
    have hsplit_left : ∀ l₁ : List Alpha,
        listDist [] (l₁ ++ concatHB (m' + 1) f ++ optHList oh) [] =
        listDist [] l₁ [] + listDist [] (concatHB (m' + 1) f ++ optHList oh) [] := by
      intro l₁
      have h1 := listDist_append_hPos l₁ (f 0).1
        ((f 0).2.1.1 ++ concatHB m' (fun i => f i.succ) ++ optHList oh)
      have h2 := listDist_append_hPos [] (f 0).1
        ((f 0).2.1.1 ++ concatHB m' (fun i => f i.succ) ++ optHList oh)
      simp only [List.nil_append, h0, zero_add] at h2
      have hcat1 : l₁ ++ concatHB (m' + 1) f ++ optHList oh =
          l₁ ++ (f 0).1.1.1 ++ ((f 0).2.1.1 ++ concatHB m' (fun i => f i.succ) ++ optHList oh) := by
        simp [concatHB, List.append_assoc]
      have hcat2 : concatHB (m' + 1) f ++ optHList oh =
          (f 0).1.1.1 ++ ((f 0).2.1.1 ++ concatHB m' (fun i => f i.succ) ++ optHList oh) := by
        simp [concatHB, List.append_assoc]
      rw [hcat1, hcat2, h1, h2]
      ring
    have hsplit_right :
        listDist [] (concatHB (m' + 1) f ++ optHList oh) [] =
        listDist [] (concatHB (m' + 1) f) [] + optHDist oh := by
      cases oh with
      | none => simp [optHList, optHDist]
      | some h =>
        have := listDist_append_hPos (concatHB (m' + 1) f) h []
        simp only [List.append_nil, h0, add_zero] at this
        exact this
    rw [hsplit_left, hsplit_right, listDist_concatHB]
    cases ob with
    | none => simp [optBList, optBDist, h0]
    | some b => simp [optBList, optBDist, wDist_eq]; ring

def splitPrefix (p : Alpha → Bool) : List Alpha → List Alpha × List Alpha
  | [] => ([], [])
  | a :: l =>
    if p a then
      let res := splitPrefix p l
      (a :: res.1, res.2)
    else ([], a :: l)

lemma splitPrefix_append (p : Alpha → Bool) (l : List Alpha) :
    (splitPrefix p l).1 ++ (splitPrefix p l).2 = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold splitPrefix
    split_ifs
    · simp only [List.cons_append, ih]
    · rfl

lemma splitPrefix_fst_mem (p : Alpha → Bool) (l : List Alpha) :
    ∀ x ∈ (splitPrefix p l).1, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    unfold splitPrefix
    split_ifs with ha
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact ih x hx'
    · intro x hx; cases hx

lemma splitPrefix_snd_head (p : Alpha → Bool) (l : List Alpha) :
    ∀ x, (splitPrefix p l).2.head? = some x → p x = false := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    unfold splitPrefix
    split_ifs with ha
    · exact ih
    · intro x hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      exact Bool.eq_false_iff.mpr ha

lemma splitPrefix_fst_ne_nil (p : Alpha → Bool) {a : Alpha} {l : List Alpha} (ha : p a = true) :
    (splitPrefix p (a :: l)).1 ≠ [] := by
  simp [splitPrefix, ha]

lemma isReduced_append_left {l₁ l₂ : List Alpha} (h : IsReduced (l₁ ++ l₂)) : IsReduced l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' => exact ⟨h.1, ih h.2⟩

lemma isReduced_append_right {l₁ l₂ : List Alpha} (h : IsReduced (l₁ ++ l₂)) : IsReduced l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a rest ih => exact ih (isReduced_tail h)

lemma exists_reconstructList_of_start_left :
    ∀ (n : ℕ) (l : List Alpha), l.length ≤ n → IsReduced l →
      (∀ a, l.head? = some a → a.isLeft = true) →
      ∃ (p : Σ m : ℕ, Fin m → HPos × BPos) (oh : Option HPos),
        concatHB p.1 p.2 ++ optHList oh = l := by
  intro n
  induction n with
  | zero =>
    intro l hlen _ _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    exact ⟨⟨0, Fin.elim0⟩, none, rfl⟩
  | succ n ih =>
    intro l hlen hred hhead
    cases l with
    | nil => exact ⟨⟨0, Fin.elim0⟩, none, rfl⟩
    | cons a rest =>
      have haL : a.isLeft = true := hhead a rfl
      set p1 := splitPrefix Sum.isLeft (a :: rest)
      have hspan1 : p1.1 ++ p1.2 = a :: rest := splitPrefix_append Sum.isLeft (a :: rest)
      have hp1_ne : p1.1 ≠ [] := splitPrefix_fst_ne_nil Sum.isLeft haL
      have hp1_L : ∀ x ∈ p1.1, x.isLeft = true := splitPrefix_fst_mem Sum.isLeft (a :: rest)
      have hp1_red : IsReduced p1.1 := isReduced_append_left (hspan1.symm ▸ hred)
      have hp2_red : IsReduced p1.2 := isReduced_append_right (hspan1.symm ▸ hred)
      let h1 : HPos := ⟨⟨p1.1, hp1_red⟩, fun h0 => hp1_ne (congrArg Subtype.val h0), hp1_L⟩
      cases hr : p1.2 with
      | nil =>
        refine ⟨⟨0, Fin.elim0⟩, some h1, ?_⟩
        simp only [concatHB, List.nil_append, optHList]
        simpa [hr] using hspan1
      | cons b rest2 =>
        have hbR : b.isRight = true := by
          have hb_notL : b.isLeft = false := splitPrefix_snd_head Sum.isLeft (a :: rest) b (by rw [hr]; rfl)
          cases b <;> simp at hb_notL ⊢
        set p2 := splitPrefix Sum.isRight (b :: rest2)
        have hspan2 : p2.1 ++ p2.2 = b :: rest2 := splitPrefix_append Sum.isRight (b :: rest2)
        have hp21_ne : p2.1 ≠ [] := splitPrefix_fst_ne_nil Sum.isRight hbR
        have hp21_R : ∀ x ∈ p2.1, x.isRight = true := splitPrefix_fst_mem Sum.isRight (b :: rest2)
        have hp2_red' : IsReduced (p2.1 ++ p2.2) := by rw [hspan2, ← hr]; exact hp2_red
        have hp21_red : IsReduced p2.1 := isReduced_append_left hp2_red'
        have hp22_red : IsReduced p2.2 := isReduced_append_right hp2_red'
        let b1 : BPos := ⟨⟨p2.1, hp21_red⟩, fun h0 => hp21_ne (congrArg Subtype.val h0), hp21_R⟩
        have hlen_tail : p2.2.length ≤ n := by
          have h1len : p1.1.length + (b :: rest2).length = (a :: rest).length := by
            rw [← hr, ← List.length_append, hspan1]
          have h2len : p2.1.length + p2.2.length = (b :: rest2).length := by
            rw [← List.length_append, hspan2]
          have hp1_pos := List.length_pos_of_ne_nil hp1_ne
          have hp21_pos := List.length_pos_of_ne_nil hp21_ne
          omega
        have hhead_tail : ∀ c, p2.2.head? = some c → c.isLeft = true := by
          intro c hc
          have hnotR : c.isRight = false := splitPrefix_snd_head Sum.isRight (b :: rest2) c hc
          cases c <;> simp at hnotR ⊢
        rcases ih p2.2 hlen_tail hp22_red hhead_tail with ⟨⟨m, f⟩, oh, hrec⟩
        refine ⟨⟨m + 1, Fin.cons (h1, b1) f⟩, oh, ?_⟩
        change p1.1 ++ p2.1 ++ concatHB m f ++ optHList oh = a :: rest
        rw [List.append_assoc (p1.1 ++ p2.1), hrec, List.append_assoc, hspan2, ← hr, hspan1]

lemma exists_reconstructList (g : W) : ∃ d : BlockDecomp, reconstructList d = g.1 := by
  cases hl : g.1 with
  | nil => exact ⟨(none, ⟨0, Fin.elim0⟩, none), rfl⟩
  | cons a rest =>
    cases ha : a.isLeft with
    | true =>
      have hhead : ∀ c, g.1.head? = some c → c.isLeft = true := by
        intro c hc; rw [hl, List.head?_cons] at hc
        rw [← Option.some.inj hc]; exact ha
      rcases exists_reconstructList_of_start_left g.1.length g.1 le_rfl g.2 hhead with ⟨p, oh, hrec⟩
      refine ⟨(none, p, oh), ?_⟩
      change [] ++ concatHB p.1 p.2 ++ optHList oh = a :: rest
      rw [List.nil_append, hrec, hl]
    | false =>
      have haR : a.isRight = true := by cases a <;> simp at ha ⊢
      set p := splitPrefix Sum.isRight g.1
      have hspan : p.1 ++ p.2 = g.1 := splitPrefix_append Sum.isRight g.1
      have hp1_ne : p.1 ≠ [] := by rw [show p = splitPrefix Sum.isRight (a :: rest) by simp [p, hl]]; exact splitPrefix_fst_ne_nil Sum.isRight haR
      have hp1_R : ∀ x ∈ p.1, x.isRight = true := splitPrefix_fst_mem Sum.isRight g.1
      have hp_red : IsReduced (p.1 ++ p.2) := by rw [hspan]; exact g.2
      let b0 : BPos := ⟨⟨p.1, isReduced_append_left hp_red⟩,
        fun h0 => hp1_ne (congrArg Subtype.val h0), hp1_R⟩
      have hhead2 : ∀ c, p.2.head? = some c → c.isLeft = true := by
        intro c hc
        have hnotR : c.isRight = false := splitPrefix_snd_head Sum.isRight g.1 c hc
        cases c <;> simp at hnotR ⊢
      rcases exists_reconstructList_of_start_left p.2.length p.2 le_rfl
        (isReduced_append_right hp_red) hhead2 with ⟨q, oh, hrec⟩
      refine ⟨(some b0, q, oh), ?_⟩
      change p.1 ++ concatHB q.1 q.2 ++ optHList oh = a :: rest
      rw [List.append_assoc, hrec, hspan, hl]

-- ENNReal tsum helpers for finite products, Option, and Poincaré series
lemma ennreal_tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  let e : α ≃ {x : Option α // x ≠ none} :=
    { toFun := fun a => ⟨some a, by simp⟩
      invFun := fun x => match h : x.1 with
        | none => (x.2 h).elim
        | some a => a
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x with | none => exact (hx rfl).elim | some a => rfl }
  have h1 : ∑' x : Option α, (if x = none then (0 : ℝ≥0∞) else f x) =
      ∑' x : {x : Option α // x ≠ none}, f x.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := {x : Option α | x ≠ none}) (fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx
      intro h0; rw [h0, if_pos rfl] at hx; exact hx rfl)]
    exact tsum_congr fun ⟨x, hx⟩ => if_neg hx
  exact (tsum_congr fun x => by by_cases hx : x = none <;> simp [hx]).trans
    (h1.trans (e.tsum_eq (fun x => f x.1)).symm)

lemma ennreal_tsum_fin_prod {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, ∑' g : Fin n → α, ∏ i : Fin n, f (g i) = (∑' x : α, f x) ^ n
  | 0 => by simp
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => funext fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hprod_eq : ∀ g : Fin (n + 1) → α,
        ∏ i : Fin (n + 1), f (g i) = f (e g).1 * ∏ i : Fin n, f ((e g).2 i) := fun g =>
      Fin.prod_univ_succ (fun i => f (g i))
    simp_rw [hprod_eq]
    rw [e.tsum_eq (fun p => f p.1 * ∏ i : Fin n, f (p.2 i))]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennreal_tsum_fin_prod f n, pow_succ']

lemma poincareSeries_Gamma_eq (s : ℝ≥0) :
    poincareSeries Gamma oPt s = ∑' g : W, ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist g)) := by
  unfold poincareSeries
  let e : W ≃ Gamma := Equiv.ofBijective (fun g => ⟨rhoHom g, g, rfl⟩)
    ⟨fun g₁ g₂ h => rhoHom_injective (congrArg Subtype.val h),
     fun ⟨x, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  rw [← e.tsum_eq]
  rfl

lemma isDivergenceType_Gamma :
    ∃ crit : ℝ≥0, (crit : ℝ) < sHi ∧
      poincareSeries Gamma oPt crit = ∞ ∧
      ∀ s : ℝ≥0, crit < s → poincareSeries Gamma oPt s < ∞ := by
  obtain ⟨critR, hcrit_gt, hcrit_lt, hPhi_crit, hPhi_lt⟩ := exists_critical_root
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcrit_pos : 0 < critR := lt_trans (div_pos hlog2 (by norm_num)) hcrit_gt
  let crit : ℝ≥0 := ⟨critR, le_of_lt hcrit_pos⟩
  have hcrit_val : (crit : ℝ) = critR := rfl
  refine ⟨crit, hcrit_lt, ?_, ?_⟩
  · -- Divergence at crit
    rw [poincareSeries_Gamma_eq, hcrit_val]
    have hle := ENNReal.tsum_comp_le_tsum_of_injective hbEmbed_injective
      (fun g : W => ENNReal.ofReal (Real.exp (-critR * wDist g)))
    have hterm : ∀ p : (Σ m : ℕ, Fin (m + 1) → HPos × BPos),
        ENNReal.ofReal (Real.exp (-critR * wDist (hbEmbed p))) =
        ∏ i : Fin (p.1 + 1),
          (ENNReal.ofReal (Real.exp (-critR * wDist (p.2 i).1.1)) *
           ENNReal.ofReal (Real.exp (-critR * wDist (p.2 i).2.1))) := by
      rintro ⟨m, f⟩
      rw [wDist_eq]
      change ENNReal.ofReal (Real.exp (-critR * listDist [] (concatHB (m + 1) f) [])) = _
      rw [listDist_concatHB, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))]
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    have hsum_pair : ∑' p : HPos × BPos,
        ENNReal.ofReal (Real.exp (-critR * wDist p.1.1)) *
        ENNReal.ofReal (Real.exp (-critR * wDist p.2.1)) = 1 := by
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      have hH : ∑' h : HPos, ENNReal.ofReal (Real.exp (-critR * wDist h.1)) =
          ENNReal.ofReal (SH critR) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
          (summable_SH hcrit_gt)]
        rfl
      have hB : ∑' b : BPos, ENNReal.ofReal (Real.exp (-critR * wDist b.1)) =
          ENNReal.ofReal (SB critR) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
          (summable_SB (by dsimp [s0]; linarith))]
        rfl
      have hSH_nn : 0 ≤ SH critR := tsum_nonneg (fun _ => le_of_lt (Real.exp_pos _))
      rw [hH, hB, ← ENNReal.ofReal_mul hSH_nn]
      change ENNReal.ofReal (Phi critR) = 1
      rw [hPhi_crit, ENNReal.ofReal_one]
    have htop : ∑' p : (Σ m : ℕ, Fin (m + 1) → HPos × BPos),
        ENNReal.ofReal (Real.exp (-critR * wDist (hbEmbed p))) = ⊤ := by
      simp_rw [hterm]
      rw [ENNReal.tsum_sigma']
      have hinner : ∀ m : ℕ, ∑' f : Fin (m + 1) → HPos × BPos,
          ∏ i : Fin (m + 1),
            (ENNReal.ofReal (Real.exp (-critR * wDist (f i).1.1)) *
             ENNReal.ofReal (Real.exp (-critR * wDist (f i).2.1))) = 1 := by
        intro m
        rw [ennreal_tsum_fin_prod (fun p : HPos × BPos =>
          ENNReal.ofReal (Real.exp (-critR * wDist p.1.1)) *
          ENNReal.ofReal (Real.exp (-critR * wDist p.2.1))) (m + 1), hsum_pair, one_pow]
      simp_rw [hinner]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    exact top_le_iff.mp (htop ▸ hle)
  · -- Convergence for s > crit
    intro s hs
    have hs_gt : critR < (s : ℝ) := hs
    have hs_gt20 : Real.log 2 / 20 < (s : ℝ) := lt_trans hcrit_gt hs_gt
    have hs_ge0 : s0 ≤ (s : ℝ) := by dsimp [s0]; linarith
    have hPhi_s : Phi (s : ℝ) < 1 := hPhi_lt (s : ℝ) hs_gt
    rw [poincareSeries_Gamma_eq]
    let decomp : W → BlockDecomp := fun g => Classical.choose (exists_reconstructList g)
    have hdecomp_spec : ∀ g : W, reconstructList (decomp g) = g.1 := fun g =>
      Classical.choose_spec (exists_reconstructList g)
    have hdecomp_inj : Function.Injective decomp := by
      intro g₁ g₂ heq
      apply W.ext
      rw [← hdecomp_spec g₁, ← hdecomp_spec g₂, heq]
    have hdist_eq : ∀ g : W, wDist g = blockDist (decomp g) := by
      intro g
      rw [wDist_eq, ← hdecomp_spec g, listDist_reconstructList]
    have hle : ∑' g : W, ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist g)) ≤
        ∑' d : BlockDecomp, ENNReal.ofReal (Real.exp (-(s : ℝ) * blockDist d)) := by
      simp_rw [hdist_eq]
      exact ENNReal.tsum_comp_le_tsum_of_injective hdecomp_inj
        (fun d => ENNReal.ofReal (Real.exp (-(s : ℝ) * blockDist d)))
    have hterm : ∀ d : BlockDecomp,
        ENNReal.ofReal (Real.exp (-(s : ℝ) * blockDist d)) =
        ENNReal.ofReal (Real.exp (-(s : ℝ) * optBDist d.1)) *
        ((∏ i : Fin d.2.1.1,
          (ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (d.2.1.2 i).1.1)) *
           ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (d.2.1.2 i).2.1)))) *
         ENNReal.ofReal (Real.exp (-(s : ℝ) * optHDist d.2.2))) := by
      rintro ⟨ob, ⟨m, f⟩, oh⟩
      unfold blockDist
      dsimp only
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add,
        ENNReal.ofReal_mul (le_of_lt (mul_pos (Real.exp_pos _) (Real.exp_pos _))),
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
        mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    have hH : ∑' h : HPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist h.1)) =
        ENNReal.ofReal (SH (s : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
        (summable_SH hs_gt20)]
      rfl
    have hB : ∑' b : BPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist b.1)) =
        ENNReal.ofReal (SB (s : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
        (summable_SB hs_ge0)]
      rfl
    have hOptB : ∑' ob : Option BPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * optBDist ob)) =
        1 + ENNReal.ofReal (SB (s : ℝ)) := by
      rw [ennreal_tsum_option]
      simp only [optBDist, mul_zero, Real.exp_zero, ENNReal.ofReal_one, hB]
    have hOptH : ∑' oh : Option HPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * optHDist oh)) =
        1 + ENNReal.ofReal (SH (s : ℝ)) := by
      rw [ennreal_tsum_option]
      simp only [optHDist, mul_zero, Real.exp_zero, ENNReal.ofReal_one, hH]
    have hPair : ∑' p : HPos × BPos,
        ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist p.1.1)) *
        ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist p.2.1)) =
        ENNReal.ofReal (Phi (s : ℝ)) := by
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      have hSH_nn : 0 ≤ SH (s : ℝ) := tsum_nonneg (fun _ => le_of_lt (Real.exp_pos _))
      rw [ENNReal.tsum_mul_right, hH, hB, ← ENNReal.ofReal_mul hSH_nn]
      rfl
    have hMid : ∑' q : (Σ m : ℕ, Fin m → HPos × BPos),
        ∏ i : Fin q.1,
          (ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (q.2 i).1.1)) *
           ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (q.2 i).2.1))) < ⊤ := by
      rw [ENNReal.tsum_sigma']
      have hinner : ∀ m : ℕ, ∑' f : Fin m → HPos × BPos,
          ∏ i : Fin m,
            (ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (f i).1.1)) *
             ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (f i).2.1))) =
          (ENNReal.ofReal (Phi (s : ℝ))) ^ m := by
        intro m
        rw [ennreal_tsum_fin_prod (fun p : HPos × BPos =>
          ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist p.1.1)) *
          ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist p.2.1))) m, hPair]
      simp_rw [hinner]
      rw [ENNReal.tsum_geometric]
      apply ENNReal.inv_lt_top.mpr
      rw [tsub_pos_iff_lt, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hPhi_s
    have hfull : ∑' d : BlockDecomp, ENNReal.ofReal (Real.exp (-(s : ℝ) * blockDist d)) < ⊤ := by
      simp_rw [hterm]
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      set C : ℝ≥0∞ := ∑' p : (Σ m : ℕ, Fin m → HPos × BPos) × Option HPos,
          (∏ i : Fin p.1.1,
            (ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (p.1.2 i).1.1)) *
             ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (p.1.2 i).2.1)))) *
          ENNReal.ofReal (Real.exp (-(s : ℝ) * optHDist p.2))
      have hC_eq : C =
          (∑' q : (Σ m : ℕ, Fin m → HPos × BPos),
            ∏ i : Fin q.1,
              (ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (q.2 i).1.1)) *
               ENNReal.ofReal (Real.exp (-(s : ℝ) * wDist (q.2 i).2.1)))) *
          (∑' oh : Option HPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * optHDist oh))) := by
        rw [← ENNReal.tsum_mul_right]
        simp_rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_prod'
      have hC_lt : C < ⊤ := by
        rw [hC_eq, hOptH]
        exact ENNReal.mul_lt_top hMid
          (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
      change ∑' ob : Option BPos, ENNReal.ofReal (Real.exp (-(s : ℝ) * optBDist ob)) * C < ⊤
      rw [ENNReal.tsum_mul_right, hOptB]
      exact ENNReal.mul_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩) hC_lt
    exact lt_of_le_of_lt hle hfull

-- ============================================================
-- Step 5: Hausdorff Dimension Gap and Disproof
-- ============================================================

-- Monotonicity of geodesic rays in TreePt
lemma dist_oPt_boundary (ξ : Boundary oPt) (t : ℝ≥0) : dist oPt (ξ.1 t) = (t : ℝ) := by
  calc dist oPt (ξ.1 t)
      = dist (ξ.1 0) (ξ.1 t) := by rw [ξ.2.1]
    _ = dist (0 : ℝ≥0) t := ξ.2.2.dist_eq 0 t
    _ = (t : ℝ) := by simp [NNReal.dist_eq]

lemma ray_treeLe_of_le (ξ : Boundary oPt) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    treeLe (ξ.1 t₁) (ξ.1 t₂) := by
  let a : ℝ → TreePt := fun r => ξ.1 ⟨max r 0, le_max_right _ _⟩
  have hd2 : dist oPt (ξ.1 t₂) = (t₂ : ℝ) := dist_oPt_boundary ξ t₂
  have ha : IsGeodesicSegment oPt (ξ.1 t₂) a := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [a]
      have h0 : (⟨max (0 : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = 0 := by ext; exact max_self 0
      rw [h0]; exact ξ.2.1
    · dsimp only [a]
      have ht : (⟨max (dist oPt (ξ.1 t₂)) 0, le_max_right _ _⟩ : ℝ≥0) = t₂ := by
        ext; change max (dist oPt (ξ.1 t₂)) 0 = (t₂ : ℝ)
        rw [hd2, max_eq_left (NNReal.coe_nonneg t₂)]
      rw [ht]
    · intro r₁ hr₁ r₂ hr₂
      dsimp only [a]
      have hiso : dist (ξ.1 ⟨max r₁ 0, le_max_right _ _⟩) (ξ.1 ⟨max r₂ 0, le_max_right _ _⟩) =
          dist (⟨max r₁ 0, le_max_right _ _⟩ : ℝ≥0) (⟨max r₂ 0, le_max_right _ _⟩ : ℝ≥0) :=
        ξ.2.2.dist_eq _ _
      rw [hiso]
      exact (NNReal.dist_eq _ _).trans (by simp [max_eq_left hr₁.1, max_eq_left hr₂.1]; rfl)
  have heq : ξ.1 t₁ = seg oPt (ξ.1 t₂) (t₁ : ℝ) := by
    have h1 : a (t₁ : ℝ) = ξ.1 t₁ := by
      dsimp only [a]
      have ht1 : (⟨max (t₁ : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = t₁ := by
        ext; exact max_eq_left (NNReal.coe_nonneg t₁)
      exact congrArg ξ.1 ht1
    rw [← h1]
    exact geodesic_unique ha ⟨NNReal.coe_nonneg t₁, by rw [hd2]; exact hle⟩
  have hm0 : meet oPt (ξ.1 t₂) = oPt := by
    apply Subtype.ext; ext u
    rw [meet_apply]
    exact min_eq_left (treePt_nonneg (ξ.1 t₂) u)
  rw [heq]
  unfold seg
  rw [hm0, dist_self, zero_add, sub_zero]
  by_cases ht1 : (t₁ : ℝ) ≤ 0
  · rw [if_pos ht1]
    have ht10 : (t₁ : ℝ) = 0 := le_antisymm ht1 t₁.2
    rw [ht10, sub_zero, trunc_zero]
    exact fun u => treePt_nonneg (ξ.1 t₂) u
  · rw [if_neg ht1]
    exact (trunc_spec (ξ.1 t₂) t₁.2 (by rw [hd2]; exact hle)).1

lemma gromovProduct_ray_mono (ξ η : Boundary oPt) {t₁ t₂ t : ℝ≥0}
    (h1 : t₁ ≤ t) (h2 : t₂ ≤ t) :
    gromovProduct oPt (ξ.1 t₁) (η.1 t₂) ≤ gromovProduct oPt (ξ.1 t) (η.1 t) := by
  rw [gromovProduct_oPt, gromovProduct_oPt]
  have hle : treeLe (meet (ξ.1 t₁) (η.1 t₂)) (meet (ξ.1 t) (η.1 t)) := fun u =>
    le_min (le_trans (min_le_left _ _) (ray_treeLe_of_le ξ h1 u))
      (le_trans (min_le_right _ _) (ray_treeLe_of_le η h2 u))
  have hd := dist_of_treeLe hle
  have hnn : 0 ≤ dist (meet (ξ.1 t₁) (η.1 t₂)) (meet (ξ.1 t) (η.1 t)) := dist_nonneg
  linarith

-- Countability of W and Gamma
lemma countable_W : Countable W := by
  have : Countable NonemptyBin := Subtype.countable
  have : Countable Alpha := instCountableSum
  have : Countable (List Alpha) := inferInstance
  exact Subtype.countable

lemma countable_Gamma : Countable Gamma := by
  let e : W ≃ Gamma := Equiv.ofBijective (fun g => ⟨rhoHom g, g, rfl⟩)
    ⟨fun g₁ g₂ h => rhoHom_injective (congrArg Subtype.val h),
     fun ⟨x, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  have : Countable W := countable_W
  exact Function.Injective.countable e.symm.injective

-- Upper bound: dimH (radialLimitSet Gamma oPt) <= ENNReal.ofReal sHi
lemma dimH_radialLimitSet_le (m : MetricSpace (Boundary oPt)) (hm : IsBourdonMetric oPt m) :
    letI : MetricSpace (Boundary oPt) := m
    dimH (radialLimitSet Gamma oPt) ≤ ENNReal.ofReal sHi := by
  classical
  let _ : MetricSpace (Boundary oPt) := m
  let _ : MeasurableSpace (Boundary oPt) := borel (Boundary oPt)
  have : BorelSpace (Boundary oPt) := ⟨rfl⟩
  obtain ⟨crit, hcrit_lt, _, hconv⟩ := isDivergenceType_Gamma
  let sHiNN : ℝ≥0 := ⟨sHi, le_of_lt sHi_pos⟩
  have hpoinc_lt : poincareSeries Gamma oPt sHiNN < ⊤ := hconv sHiNN hcrit_lt
  let Rad : ℕ → Set (Boundary oPt) := fun K =>
    {ξ | ∀ T : ℝ≥0, ∃ (t : ℝ≥0) (g : Gamma), T < t ∧
      dist (ξ.1 t) ((g : TreePt ≃ᵢ TreePt) oPt) ≤ (K : ℝ)}
  have hrad_sub : radialLimitSet Gamma oPt ⊆ ⋃ K : ℕ, Rad K := by
    intro ξ hξ
    rcases hξ.2 with ⟨R, hR⟩
    refine Set.mem_iUnion.mpr ⟨Nat.ceil (R : ℝ), fun T => ?_⟩
    rcases hR T with ⟨t, g, hTt, hdist⟩
    exact ⟨t, g, hTt, hdist.trans (Nat.le_ceil (R : ℝ))⟩
  have hsHi_eq : ENNReal.ofReal sHi = (sHiNN : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt sHi_pos)]; rfl
  rw [hsHi_eq]
  refine (dimH_mono hrad_sub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun K => ?_
  apply dimH_le_of_hausdorffMeasure_ne_top (d := sHiNN)
  suffices hzero : (MeasureTheory.Measure.hausdorffMeasure (sHiNN : ℝ)) (Rad K) = 0 by
    rw [hzero]; exact ENNReal.zero_ne_top
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun r hr => ?_
  -- Shadow diameter bound
  let Shadow : Gamma → Set (Boundary oPt) := fun g =>
    {ξ | ∃ t : ℝ≥0, dist (ξ.1 t) ((g : TreePt ≃ᵢ TreePt) oPt) ≤ (K : ℝ)}
  have hdiam : ∀ g : Gamma,
      Metric.ediam (Shadow g) ≤ ENNReal.ofReal (Real.exp (2 * (K : ℝ) - dist oPt ((g : TreePt ≃ᵢ TreePt) oPt))) := by
    intro g
    rw [Metric.ediam_le_iff]
    intro ξ hξ η hη
    rw [edist_dist]
    by_cases hxy : ξ = η
    · subst hxy; simp
    · rcases hm ξ η hxy with ⟨L, hL_tend, hdist_eq⟩
      rcases hξ with ⟨t₁, ht1⟩
      rcases hη with ⟨t₂, ht2⟩
      have hgp_ge : dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) - 2 * (K : ℝ) ≤
          gromovProduct oPt (ξ.1 t₁) (η.1 t₂) := by
        have h1 : dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) ≤ dist oPt (ξ.1 t₁) + dist (ξ.1 t₁) ((g : TreePt ≃ᵢ TreePt) oPt) :=
          dist_triangle _ _ _
        have h2 : dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) ≤ dist oPt (η.1 t₂) + dist (η.1 t₂) ((g : TreePt ≃ᵢ TreePt) oPt) :=
          dist_triangle _ _ _
        have h3 : dist (ξ.1 t₁) (η.1 t₂) ≤
            dist (ξ.1 t₁) ((g : TreePt ≃ᵢ TreePt) oPt) + dist ((g : TreePt ≃ᵢ TreePt) oPt) (η.1 t₂) :=
          dist_triangle _ _ _
        rw [dist_comm ((g : TreePt ≃ᵢ TreePt) oPt) (η.1 t₂)] at h3
        unfold gromovProduct
        linarith
      have hL_ge : dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) - 2 * (K : ℝ) ≤ L := by
        apply ge_of_tendsto hL_tend
        filter_upwards [Filter.eventually_ge_atTop (max t₁ t₂)] with t ht
        exact hgp_ge.trans (gromovProduct_ray_mono ξ η (le_trans (le_max_left _ _) ht) (le_trans (le_max_right _ _) ht))
      rw [show dist ξ η = Real.exp (-L) from hdist_eq]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (by linarith)
  -- Enumerate Gamma injectively into ℕ
  have : Countable Gamma := countable_Gamma
  obtain ⟨ι, hι_inj⟩ := Countable.exists_injective_nat Gamma
  let a : ℕ → ℝ≥0∞ := fun n =>
    if h : ∃ g : Gamma, ι g = n then
      ENNReal.ofReal (Real.exp (-sHi * dist oPt (((Classical.choose h : Gamma) : TreePt ≃ᵢ TreePt) oPt)))
    else 0
  have ha_tsum : ∑' n : ℕ, a n < ⊤ := by
    have heq : ∑' n : ℕ, a n = poincareSeries Gamma oPt sHiNN := by
      unfold poincareSeries
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range ι) (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn
        by_contra hnot
        have : a n = 0 := dif_neg hnot
        exact hn this)]
      let e : Gamma ≃ Set.range ι := Equiv.ofInjective ι hι_inj
      rw [← e.tsum_eq]
      apply tsum_congr
      intro g
      dsimp only [a, e]
      rw [Equiv.ofInjective_apply]
      dsimp only
      have hex : ∃ g' : Gamma, ι g' = ι g := ⟨g, rfl⟩
      rw [dif_pos hex]
      have hg_eq : Classical.choose hex = g := hι_inj (Classical.choose_spec hex)
      rw [hg_eq]; rfl
    rw [heq]; exact hpoinc_lt
  have ha_ne_top : ∀ n, a n ≠ ⊤ := fun n => by
    dsimp only [a]; split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have hsumm_real : Summable (fun n : ℕ => (a n).toReal) :=
    ENNReal.summable_toReal (ne_of_lt ha_tsum)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  set C : ℝ := Real.exp (2 * (K : ℝ) * sHi)
  have hCpos : 0 < C := Real.exp_pos _
  set r0 : ℝ := min ((min r 1).toReal) 1
  have hr0_pos : 0 < r0 := by
    apply lt_min _ zero_lt_one
    have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
    have hmin_lt_top : min r 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    exact ENNReal.toReal_pos (ne_of_gt hmin_pos) (ne_of_lt hmin_lt_top)
  set thresh : ℝ := min ((ε : ℝ) / (2 * C)) ((r0 ^ sHi) / (2 * C))
  have hthresh_pos : 0 < thresh := lt_min
    (div_pos (NNReal.coe_pos.mpr hε) (by linarith))
    (div_pos (Real.rpow_pos_of_pos hr0_pos _) (by linarith))
  have htend_tail : Tendsto (fun N : ℕ => ∑' n : ℕ, if N ≤ n then (a n).toReal else 0) atTop (𝓝 0) := by
    have ht := hsumm_real.hasSum.tendsto_sum_nat
    have htsum_eq : ∀ N : ℕ,
        (∑' n : ℕ, if N ≤ n then (a n).toReal else 0) =
        (∑' n : ℕ, (a n).toReal) - ∑ n ∈ Finset.range N, (a n).toReal := by
      intro N
      have h1 := hsumm_real.sum_add_tsum_nat_add N
      have h2 : ∑' n : ℕ, (if N ≤ n then (a n).toReal else 0) = ∑' k : ℕ, (a (k + N)).toReal := by
        rw [← tsum_subtype_eq_of_support_subset (s := Set.Ici N) (fun n hn => by
          simp only [Function.mem_support, ne_eq] at hn
          by_contra hlt; exact hn (if_neg hlt))]
        let e : ℕ ≃ Set.Ici N :=
          { toFun := fun k => ⟨k + N, Nat.le_add_left N k⟩
            invFun := fun x => x.1 - N
            left_inv := fun k => Nat.add_sub_cancel k N
            right_inv := fun ⟨x, hx⟩ => Subtype.ext (Nat.sub_add_cancel hx) }
        rw [← e.tsum_eq]
        exact tsum_congr fun k => if_pos (Nat.le_add_left N k)
      rw [h2]; linarith
    simp_rw [htsum_eq]
    have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, (a n).toReal)).sub ht
    simpa [sub_self] using hsub
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend_tail).2 thresh hthresh_pos |>.exists
  let t : ℕ → Set (Boundary oPt) := fun n =>
    if h : N ≤ n ∧ ∃ g : Gamma, ι g = n then Shadow (Classical.choose h.2) else ∅
  have hcover : Rad K ⊆ ⋃ n : ℕ, t n := by
    intro ξ hξ
    let F : Finset ℕ := Finset.range N
    let D : ℝ := ∑ n ∈ F, if h : ∃ g : Gamma, ι g = n then
      dist oPt (((Classical.choose h : Gamma) : TreePt ≃ᵢ TreePt) oPt) else 0
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun n _ => by split_ifs; exact dist_nonneg; rfl
    let T : ℝ≥0 := ⟨D + (K : ℝ) + 1, by positivity⟩
    rcases hξ T with ⟨t0, g, hTt0, hdist⟩
    have hdg : D < dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) := by
      have hd_t0 : dist oPt (ξ.1 t0) = (t0 : ℝ) := dist_oPt_boundary ξ t0
      have htri : dist oPt (ξ.1 t0) ≤
          dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) + dist ((g : TreePt ≃ᵢ TreePt) oPt) (ξ.1 t0) :=
        dist_triangle _ _ _
      rw [dist_comm ((g : TreePt ≃ᵢ TreePt) oPt) (ξ.1 t0)] at htri
      have ht_gt : D + (K : ℝ) + 1 < (t0 : ℝ) := hTt0
      linarith
    have hNle : N ≤ ι g := by
      by_contra hlt
      push Not at hlt
      have hmem : ι g ∈ F := Finset.mem_range.mpr hlt
      have hle_D : dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) ≤ D := by
        have hterm_eq : (if h : ∃ g' : Gamma, ι g' = ι g then
            dist oPt (((Classical.choose h : Gamma) : TreePt ≃ᵢ TreePt) oPt) else 0) =
            dist oPt ((g : TreePt ≃ᵢ TreePt) oPt) := by
          have hex : ∃ g' : Gamma, ι g' = ι g := ⟨g, rfl⟩
          rw [dif_pos hex, hι_inj (Classical.choose_spec hex)]
        rw [← hterm_eq]
        dsimp only [D]
        exact Finset.single_le_sum
          (f := fun n => if h : ∃ g : Gamma, ι g = n then
            dist oPt (((Classical.choose h : Gamma) : TreePt ≃ᵢ TreePt) oPt) else 0)
          (fun n _ => by split_ifs; exact dist_nonneg; rfl) hmem
      linarith
    refine Set.mem_iUnion.mpr ⟨ι g, ?_⟩
    dsimp only [t]
    have hcond : N ≤ ι g ∧ ∃ g' : Gamma, ι g' = ι g := ⟨hNle, g, rfl⟩
    rw [dif_pos hcond, hι_inj (Classical.choose_spec hcond.2)]
    exact ⟨t0, hdist⟩
  have hdiam_bound : ∀ n : ℕ, Metric.ediam (t n) ^ sHi ≤
      ENNReal.ofReal C * (if N ≤ n then a n else 0) := by
    intro n
    dsimp only [t]
    by_cases h : N ≤ n ∧ ∃ g : Gamma, ι g = n
    · rw [dif_pos h, if_pos h.1]
      rcases h with ⟨_, hex⟩
      set g := Classical.choose hex
      have h1 : Metric.ediam (Shadow g) ≤
          ENNReal.ofReal (Real.exp (2 * (K : ℝ) - dist oPt ((g : TreePt ≃ᵢ TreePt) oPt))) := hdiam g
      have h2 : Metric.ediam (Shadow g) ^ sHi ≤
          (ENNReal.ofReal (Real.exp (2 * (K : ℝ) - dist oPt ((g : TreePt ≃ᵢ TreePt) oPt)))) ^ sHi :=
        ENNReal.rpow_le_rpow h1 (le_of_lt sHi_pos)
      have h3 : (ENNReal.ofReal (Real.exp (2 * (K : ℝ) - dist oPt ((g : TreePt ≃ᵢ TreePt) oPt)))) ^ sHi =
          ENNReal.ofReal C * a n := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        dsimp only [a, C]
        rw [dif_pos hex, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
        congr 2; ring
      exact h2.trans_eq h3
    · rw [dif_neg h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos sHi_pos]
      exact bot_le
  have hediam_le_r : ∀ n : ℕ, Metric.ediam (t n) ≤ r := by
    intro n
    have htail_le : (if N ≤ n then (a n).toReal else 0) ≤
        ∑' k : ℕ, (if N ≤ k then (a k).toReal else 0) := by
      have hs_tail : Summable (fun k : ℕ => if N ≤ k then (a k).toReal else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs; exact ENNReal.toReal_nonneg; rfl)
          (fun k => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg) hsumm_real
      exact hs_tail.le_tsum n (fun k _ => by split_ifs; exact ENNReal.toReal_nonneg; rfl)
    have hpow : Metric.ediam (t n) ^ sHi ≤ ENNReal.ofReal (r0 ^ sHi) := by
      calc Metric.ediam (t n) ^ sHi
          ≤ ENNReal.ofReal C * (if N ≤ n then a n else 0) := hdiam_bound n
        _ = ENNReal.ofReal (C * (if N ≤ n then (a n).toReal else 0)) := by
            rw [ENNReal.ofReal_mul (le_of_lt hCpos)]
            congr 1
            split_ifs
            · exact (ENNReal.ofReal_toReal (ha_ne_top n)).symm
            · simp
        _ ≤ ENNReal.ofReal (r0 ^ sHi) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : (if N ≤ n then (a n).toReal else 0) ≤ thresh := le_of_lt (lt_of_le_of_lt htail_le hN)
            have h2 : thresh ≤ (r0 ^ sHi) / (2 * C) := min_le_right _ _
            have h3 : C * ((r0 ^ sHi) / (2 * C)) = (r0 ^ sHi) / 2 := by
              field_simp [ne_of_gt hCpos]
            have h4 : C * (if N ≤ n then (a n).toReal else 0) ≤ C * ((r0 ^ sHi) / (2 * C)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt hCpos)
            linarith [Real.rpow_pos_of_pos hr0_pos sHi]
    have hr0_pow : (ENNReal.ofReal r0) ^ sHi = ENNReal.ofReal (r0 ^ sHi) :=
      ENNReal.ofReal_rpow_of_pos hr0_pos
    rw [← hr0_pow] at hpow
    have hle_r0 : Metric.ediam (t n) ≤ ENNReal.ofReal r0 := by
      have hinv := ENNReal.rpow_le_rpow hpow (le_of_lt (inv_pos.mpr sHi_pos))
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ (ne_of_gt sHi_pos),
        ENNReal.rpow_one, ENNReal.rpow_one] at hinv
      exact hinv
    have hr0_le_r : ENNReal.ofReal r0 ≤ r := by
      have hmin_lt_top : min r 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
      calc ENNReal.ofReal r0
          ≤ ENNReal.ofReal (min r 1).toReal := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = min r 1 := ENNReal.ofReal_toReal (ne_of_lt hmin_lt_top)
        _ ≤ r := min_le_left _ _
    exact hle_r0.trans hr0_le_r
  -- Plug our cover t into the iInf
  refine (iInf_le _ t).trans ((iInf_le _ hcover).trans ((iInf_le _ hediam_le_r).trans ?_))
  calc ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (sHiNN : ℝ)
      ≤ ∑' n : ℕ, ENNReal.ofReal C * (if N ≤ n then a n else 0) := by
        apply ENNReal.tsum_le_tsum
        intro n
        exact iSup_le fun _ => hdiam_bound n
    _ = ENNReal.ofReal C * ∑' n : ℕ, (if N ≤ n then a n else 0) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (C * ∑' n : ℕ, (if N ≤ n then (a n).toReal else 0)) := by
        have hs_tail : Summable (fun k : ℕ => if N ≤ k then (a k).toReal else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs; exact ENNReal.toReal_nonneg; rfl)
            (fun k => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg) hsumm_real
        rw [ENNReal.ofReal_mul (le_of_lt hCpos),
          ENNReal.ofReal_tsum_of_nonneg (fun k => by split_ifs; exact ENNReal.toReal_nonneg; rfl) hs_tail]
        congr 1
        apply tsum_congr
        intro k
        split_ifs
        · exact (ENNReal.ofReal_toReal (ha_ne_top k)).symm
        · simp
    _ ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have h2 : thresh ≤ (ε : ℝ) / (2 * C) := min_le_left _ _
        have h3 : C * ((ε : ℝ) / (2 * C)) = (ε : ℝ) / 2 := by field_simp [ne_of_gt hCpos]
        have h4 : C * ∑' n : ℕ, (if N ≤ n then (a n).toReal else 0) ≤ C * ((ε : ℝ) / (2 * C)) :=
          mul_le_mul_of_nonneg_left (le_trans (le_of_lt hN) h2) (le_of_lt hCpos)
        linarith [NNReal.coe_nonneg ε]

-- Lower bound: binary rays in limitSet Gamma oPt and Kraft inequality
def binPref (f : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => f i)

lemma binPref_length (f : ℕ → Bool) (n : ℕ) : (binPref f n).length = n := List.length_ofFn

lemma binPref_succ (f : ℕ → Bool) (n : ℕ) :
    binPref f (n + 1) = binPref f n ++ [f n] := by
  apply List.ext_getElem
  · simp [binPref]
  · intro i h1 h2
    simp only [binPref, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · simp
    · have hi : i = n := by simp [binPref] at h1; omega
      subst hi; simp

lemma dropLast_append_one {α : Type*} (l : List α) (a : α) : (l ++ [a]).dropLast = l := by
  simp

lemma isAnc_bin_one_iff (w u : List Bool) :
    isAnc (VComb.bin 1 w) (VComb.bin 1 u) = true ↔ w <+: u := by
  induction hn : u.length generalizing u with
  | zero =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero hn
    subst hu
    by_cases hw : w = []
    · subst hw; simp [isAnc_self]
    · have hne : VComb.bin 1 w ≠ oV := fun h => hw (by injection h)
      change isAnc (VComb.bin 1 w) oV = true ↔ w <+: []
      rw [isAnc_oV_of_ne hne]
      simp [hw]
  | succ n ih =>
    have hu : u ≠ [] := fun h0 => by rw [h0] at hn; simp at hn
    have hne_o : VComb.bin 1 u ≠ oV := fun h0 => hu (by injection h0)
    rw [isAnc_eq]
    by_cases hwu : u = w
    · subst hwu; simp
    · have hne_v : VComb.bin 1 u ≠ VComb.bin 1 w := fun h => hwu (by injection h)
      rw [if_neg hne_v, if_neg hne_o]
      have hp : parent (VComb.bin 1 u) = VComb.bin 1 u.dropLast := by simp [parent]
      rw [hp, ih u.dropLast (by simp [List.length_dropLast, hn])]
      constructor
      · intro hpre
        exact hpre.trans ⟨[u.getLast hu], List.dropLast_append_getLast hu⟩
      · intro hpre
        rcases hpre with ⟨rest, hrest⟩
        cases rest using List.reverseRecOn with
        | nil => exact (hwu (by simpa using hrest.symm)).elim
        | append_singleton init b =>
          refine ⟨init, ?_⟩
          have h1 : u.dropLast = (w ++ init ++ [b]).dropLast := by
            rw [← hrest, List.append_assoc]
          rw [h1, dropLast_append_one]

lemma isAnc_of_bin_one {u : VComb} {w : List Bool} (hu : u ≠ oV)
    (h : isAnc u (VComb.bin 1 w) = true) :
    ∃ v : List Bool, v ≠ [] ∧ v <+: w ∧ u = VComb.bin 1 v := by
  suffices ∀ (n : ℕ) (w : List Bool), w.length = n → isAnc u (VComb.bin 1 w) = true →
      ∃ v : List Bool, v ≠ [] ∧ v <+: w ∧ u = VComb.bin 1 v from
    this w.length w rfl h
  intro n
  induction n with
  | zero =>
    intro w hn h
    have hw : w = [] := List.eq_nil_of_length_eq_zero hn
    subst hw
    change isAnc u oV = true at h
    rw [isAnc_oV_of_ne hu] at h; cases h
  | succ n ih =>
    intro w hn h
    have hw : w ≠ [] := fun h0 => by rw [h0] at hn; simp at hn
    have hne_o : VComb.bin 1 w ≠ oV := fun h0 => hw (by injection h0)
    rw [isAnc_eq] at h
    by_cases hwu : VComb.bin 1 w = u
    · exact ⟨w, hw, List.prefix_refl w, hwu.symm⟩
    · rw [if_neg hwu, if_neg hne_o] at h
      have hp : parent (VComb.bin 1 w) = VComb.bin 1 w.dropLast := by simp [parent]
      rw [hp] at h
      rcases ih w.dropLast (by simp [List.length_dropLast, hn]) h with ⟨v, hv_ne, hv_pre, rfl⟩
      exact ⟨v, hv_ne, hv_pre.trans ⟨[w.getLast hw], List.dropLast_append_getLast hw⟩, rfl⟩

noncomputable def rayFun (f : ℕ → Bool) (t : ℝ≥0) : TreePt :=
  let n := Nat.floor (t : ℝ)
  let frac := (t : ℝ) - (n : ℝ)
  let v := VComb.bin 1 (binPref f (n + 1))
  have hv : v ≠ oV := fun h0 => by
    have : binPref f (n + 1) = [] := by injection h0
    have := congrArg List.length this; simp [binPref_length] at this
  have hp : parent v = VComb.bin 1 (binPref f n) := by
    simp only [v, parent, ↓reduceDIte, binPref_succ, dropLast_append_one]
  have hpl : pLen v = 1 := by
    have hne : binPref f (n + 1) ≠ [] := fun h0 => hv (by simp [v, h0, oV])
    simp [v, pLen, hne]
  ⟨vertVec (parent v) + Finsupp.single v frac, by
    by_cases hf0 : frac = 0
    · rw [hf0, Finsupp.single_zero, add_zero]; exact vertVec_inTree (parent v)
    · have hnn : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le t.2)
      have hlt : frac < 1 := by linarith [Nat.lt_floor_add_one (t : ℝ)]
      right; exact ⟨v, hv, frac, lt_of_le_of_ne hnn (Ne.symm hf0), by rw [hpl]; exact le_of_lt hlt, rfl⟩⟩

lemma rayFun_zero (f : ℕ → Bool) : rayFun f 0 = oPt := by
  apply Subtype.ext
  unfold rayFun
  simp only [NNReal.coe_zero, Nat.floor_zero, Nat.cast_zero, sub_self, Finsupp.single_zero,
    add_zero, parent, ↓reduceDIte, binPref, List.ofFn_succ, List.ofFn_zero, List.dropLast_singleton]
  exact vertVec_oV

open scoped Classical in
lemma rayFun_apply (f : ℕ → Bool) (t : ℝ≥0) (u : VComb) :
    (rayFun f t).1 u =
      if ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (t : ℝ) ∧ u = VComb.bin 1 (binPref f k) then 1
      else if u = VComb.bin 1 (binPref f (Nat.floor (t : ℝ) + 1)) then (t : ℝ) - (Nat.floor (t : ℝ) : ℝ)
      else 0 := by
  set n := Nat.floor (t : ℝ)
  set v := VComb.bin 1 (binPref f (n + 1))
  have hp : parent v = VComb.bin 1 (binPref f n) := by
    simp only [v, parent, ↓reduceDIte, binPref_succ, dropLast_append_one]
  change (vertVec (parent v) + Finsupp.single v ((t : ℝ) - (n : ℝ))) u = _
  rw [hp, Finsupp.add_apply, vertVec_apply, Finsupp.single_apply]
  have hpref_iff : (u ≠ oV ∧ isAnc u (VComb.bin 1 (binPref f n)) = true) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ u = VComb.bin 1 (binPref f k) := by
    constructor
    · rintro ⟨huo, hanc⟩
      rcases isAnc_of_bin_one huo hanc with ⟨w, hw_ne, hw_pre, rfl⟩
      refine ⟨w.length, List.length_pos_of_ne_nil hw_ne, ?_, ?_⟩
      · have := hw_pre.length_le; rw [binPref_length] at this; exact this
      · congr 1
        apply List.ext_getElem (by simp [binPref_length])
        intro i h1 h2
        rcases hw_pre with ⟨rest, hrest⟩
        have hget : w[i]'h1 = (binPref f n)[i]'(by rw [← hrest]; simp; omega) := by
          simp [← hrest, h1]
        rw [hget]
        simp [binPref]
    · rintro ⟨k, hk1, hkn, rfl⟩
      have hne : binPref f k ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
      refine ⟨fun h0 => hne (by injection h0), (isAnc_bin_one_iff _ _).mpr ?_⟩
      refine ⟨List.ofFn (fun i : Fin (n - k) => f (k + i.1)), ?_⟩
      apply List.ext_getElem
      · simp [binPref]; omega
      · intro i h1 h2
        simp only [binPref, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs with hlt
        · rfl
        · congr 1; omega
  by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ u = VComb.bin 1 (binPref f k)
  · rw [if_pos h1, if_pos (hpref_iff.mpr h1)]
    rcases h1 with ⟨k, hk1, hkn, rfl⟩
    have hvu : v ≠ VComb.bin 1 (binPref f k) := by
      intro heq
      have := congrArg List.length (by injection heq : binPref f (n + 1) = binPref f k)
      rw [binPref_length, binPref_length] at this; omega
    have hne : binPref f k ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
    rw [if_neg hvu, add_zero]
    simp [pLen, hne]
  · rw [if_neg h1, if_neg (fun h => h1 (hpref_iff.mp h)), zero_add]
    by_cases h2 : u = v
    · rw [if_pos h2, if_pos h2.symm]
    · rw [if_neg h2, if_neg (Ne.symm h2)]

lemma dist_oPt_rayFun (f : ℕ → Bool) (t : ℝ≥0) : dist oPt (rayFun f t) = (t : ℝ) := by
  set n := Nat.floor (t : ℝ)
  set v := VComb.bin 1 (binPref f (n + 1))
  have hv : v ≠ oV := fun h0 => by
    have : binPref f (n + 1) = [] := by injection h0
    have := congrArg List.length this; simp [binPref_length] at this
  have hp : parent v = VComb.bin 1 (binPref f n) := by
    simp only [v, parent, ↓reduceDIte, binPref_succ, dropLast_append_one]
  have hpl : pLen v = 1 := by
    have hne : binPref f (n + 1) ≠ [] := fun h0 => hv (by simp [v, h0, oV])
    simp [v, pLen, hne]
  have hlt1 : (t : ℝ) - (n : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one (t : ℝ)
    dsimp only [n]; linarith
  have hd := dist_oPt_edge hv (sub_nonneg.mpr (Nat.floor_le (NNReal.coe_nonneg t)))
    (by rw [hpl]; exact hlt1) (rayFun f t) rfl
  rw [hp, dist_oPt_bin_one, binPref_length] at hd
  rw [hd]
  ring

lemma isometry_rayFun (f : ℕ → Bool) : Isometry (rayFun f) := by
  rw [isometry_iff_dist_eq]
  intro t₁ t₂
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
  have htle : treeLe (rayFun f t₁) (rayFun f t₂) := by
    intro u
    rw [rayFun_apply, rayFun_apply]
    have hfl : Nat.floor (t₁ : ℝ) ≤ Nat.floor (t₂ : ℝ) := Nat.floor_mono hle
    have hfrac2 : 0 ≤ (t₂ : ℝ) - (Nat.floor (t₂ : ℝ) : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (NNReal.coe_nonneg t₂))
    have hfrac1_lt : (t₁ : ℝ) - (Nat.floor (t₁ : ℝ) : ℝ) < 1 := by
      linarith [Nat.lt_floor_add_one (t₁ : ℝ)]
    by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (t₁ : ℝ) ∧ u = VComb.bin 1 (binPref f k)
    · rcases h1 with ⟨k, hk1, hkn, rfl⟩
      have h1' : ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Nat.floor (t₁ : ℝ) ∧
          VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f k') := ⟨k, hk1, hkn, rfl⟩
      have h2' : ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Nat.floor (t₂ : ℝ) ∧
          VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f k') := ⟨k, hk1, le_trans hkn hfl, rfl⟩
      rw [if_pos h1', if_pos h2']
    · rw [if_neg h1]
      by_cases h2 : u = VComb.bin 1 (binPref f (Nat.floor (t₁ : ℝ) + 1))
      · rw [if_pos h2]
        by_cases h3 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (t₂ : ℝ) ∧ u = VComb.bin 1 (binPref f k)
        · rw [if_pos h3]; exact le_of_lt hfrac1_lt
        · rw [if_neg h3]
          have hfl_eq : Nat.floor (t₁ : ℝ) = Nat.floor (t₂ : ℝ) := by
            by_contra hne_fl
            exact h3 ⟨Nat.floor (t₁ : ℝ) + 1, by omega, by omega, h2⟩
          rw [hfl_eq] at h2
          rw [if_pos h2, hfl_eq]
          have : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
          linarith
      · rw [if_neg h2]
        split_ifs
        · norm_num
        · exact hfrac2
        · exact le_rfl
  rw [dist_of_treeLe htle, dist_oPt_rayFun, dist_oPt_rayFun, NNReal.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (show (t₁ : ℝ) ≤ (t₂ : ℝ) from hle))]

noncomputable def binRay (f : ℕ → Bool) : Boundary oPt :=
  ⟨rayFun f, rayFun_zero f, isometry_rayFun f⟩

-- Every binRay f lies in limitSet Gamma oPt
lemma binRay_mem_limitSet (f : ℕ → Bool) : binRay f ∈ limitSet Gamma oPt := by
  intro R
  let k : ℕ := max 1 (Nat.floor (max R 0) + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkR : R < (k : ℝ) := by
    have h1 : max R 0 < (Nat.floor (max R 0) + 1 : ℝ) := Nat.lt_floor_add_one (max R 0)
    have h2 : (Nat.floor (max R 0) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith [le_max_left R 0]
  have hne_w : binPref f k ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
  let w : NonemptyBin := ⟨binPref f k, hne_w⟩
  let gW : W := gen (Sum.inr w)
  let g : Gamma := ⟨rhoHom gW, gW, rfl⟩
  let t : ℝ≥0 := ⟨(k : ℝ), Nat.cast_nonneg k⟩
  refine ⟨g, t, ?_⟩
  have hanc_portal : isAnc (VComb.bin 1 w.1) (VComb.bin gW w.1) = true := by
    have hne_gW : gW ≠ 1 := fun h0 => by
      have := congrArg (fun x : W => x.1.length) h0; simp [gW, gen] at this
    have hlast : gW.1.getLast (fun h0 => hne_gW (W.ext h0)) = Sum.inr w := rfl
    have hne_bin : VComb.bin gW w.1 ≠ oV := fun h0 => hne_gW (by injection h0)
    have hend_gW : endsWith gW (Sum.inr w) = true := by
      rw [endsWith_eq_true]; rfl
    have hp1 : parent (VComb.bin gW w.1) = VComb.portal (gW * gen (Sum.inr w)) (Sum.inr w)
        (by rw [endsWith_mul_gen, hend_gW]; rfl) := by
      simp [parent, hne_gW, hlast, attachPt]
    have hgW2 : gW * gen (Sum.inr w) = 1 := gen_mul_self (Sum.inr w)
    have hp2 : parent (parent (VComb.bin gW w.1)) = VComb.bin 1 w.1 := by
      rw [hp1]; simp [parent, hgW2, attachPt]
    have hne_p1 : parent (VComb.bin gW w.1) ≠ oV := by rw [hp1]; intro h0; cases h0
    have ha1 := isAnc_parent hne_bin
    have ha2 := isAnc_parent hne_p1
    rw [hp2] at ha2
    exact isAnc_trans ha2 ha1
  have hanc_bin : isAnc (VComb.bin gW w.1) (VComb.bin gW []) = true := by
    have hne_gW : gW ≠ 1 := fun h0 => by
      have := congrArg (fun x : W => x.1.length) h0; simp [gW, gen] at this
    have hlast : gW.1.getLast (fun h0 => hne_gW (W.ext h0)) = Sum.inr w := rfl
    suffices ∀ (d : ℕ) (u : List Bool), binDist u w.1 = d →
        isAnc (VComb.bin gW w.1) (VComb.bin gW u) = true from
      this (binDist [] w.1) [] rfl
    intro d
    induction d with
    | zero =>
      intro u hu
      have huw : u = w.1 := (binDist_eq_zero_iff u w.1).mp hu
      subst huw; exact isAnc_self _
    | succ d ih =>
      intro u hu
      have huw : u ≠ w.1 := fun h0 => by rw [h0, binDist_self] at hu; omega
      have hne_u : VComb.bin gW u ≠ oV := fun h0 => hne_gW (by injection h0)
      have hp : parent (VComb.bin gW u) = VComb.bin gW (stepBin u w.1) := by
        simp [parent, hne_gW, hlast, attachPt, huw]
      have hdec : binDist (stepBin u w.1) w.1 = d := by
        have := binDist_stepBin huw; omega
      exact isAnc_trans (ih (stepBin u w.1) hdec) (hp ▸ isAnc_parent hne_u)
  have hanc_full : isAnc (VComb.bin 1 w.1) (VComb.bin gW []) = true :=
    isAnc_trans hanc_portal hanc_bin
  have hray_eq : (binRay f).1 t = vertPt (VComb.bin 1 w.1) := by
    apply Subtype.ext; ext u
    change (rayFun f t).1 u = vertVec (VComb.bin 1 (binPref f k)) u
    rw [rayFun_apply, vertVec_apply]
    have hfl : Nat.floor (t : ℝ) = k := Nat.floor_natCast k
    rw [hfl, show (t : ℝ) - (k : ℝ) = 0 from sub_self _]
    have hiff : (u ≠ oV ∧ isAnc u (VComb.bin 1 (binPref f k)) = true) ↔
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ u = VComb.bin 1 (binPref f j) := by
      constructor
      · rintro ⟨huo, hanc⟩
        rcases isAnc_of_bin_one huo hanc with ⟨v, hv_ne, hv_pre, rfl⟩
        refine ⟨v.length, List.length_pos_of_ne_nil hv_ne, ?_, ?_⟩
        · have := hv_pre.length_le; rw [binPref_length] at this; exact this
        · congr 1
          apply List.ext_getElem (by simp [binPref_length])
          intro i h1 h2
          rcases hv_pre with ⟨rest, hrest⟩
          have hget : v[i]'h1 = (binPref f k)[i]'(by rw [← hrest]; simp; omega) := by
            simp [← hrest, h1]
          rw [hget]; simp [binPref]
      · rintro ⟨j, hj1, hjk, rfl⟩
        have hnej : binPref f j ≠ [] := by
          intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
        refine ⟨fun h0 => hnej (by injection h0), (isAnc_bin_one_iff _ _).mpr ?_⟩
        refine ⟨List.ofFn (fun i : Fin (k - j) => f (j + i.1)), ?_⟩
        apply List.ext_getElem
        · simp [binPref]; omega
        · intro i h1 h2
          simp only [binPref, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
          split_ifs with hlt
          · rfl
          · congr 1; omega
    by_cases h1 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ u = VComb.bin 1 (binPref f j)
    · rw [if_pos h1, if_pos (hiff.mpr h1)]
      rcases h1 with ⟨j, hj1, _, rfl⟩
      have hnej : binPref f j ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
      simp [pLen, hnej]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h))]
      split_ifs <;> rfl
  have hle_g : treeLe ((binRay f).1 t) ((g : TreePt ≃ᵢ TreePt) oPt) := by
    rw [hray_eq]
    change treeLe (vertPt (VComb.bin 1 w.1)) (rho gW oPt)
    rw [rho_oPt]
    intro u
    change vertVec (VComb.bin 1 w.1) u ≤ vertVec (VComb.bin gW []) u
    rw [vertVec_apply, vertVec_apply]
    by_cases h1 : u ≠ oV ∧ isAnc u (VComb.bin 1 w.1) = true
    · rw [if_pos h1, if_pos ⟨h1.1, isAnc_trans h1.2 hanc_full⟩]
    · rw [if_neg h1]
      split_ifs with h2
      · exact le_of_lt (pLen_pos h2.1)
      · exact le_rfl
  rw [gromovProduct_oPt]
  have hmeet : meet ((g : TreePt ≃ᵢ TreePt) oPt) ((binRay f).1 t) = (binRay f).1 t := by
    apply Subtype.ext; ext u
    rw [meet_apply, min_eq_right (hle_g u)]
  rw [hmeet]
  change R < dist oPt (rayFun f t)
  rw [dist_oPt_rayFun]
  exact hkR

-- Exact Bourdon distance between distinct binary rays
lemma binRay_dist_eq (m : MetricSpace (Boundary oPt)) (hm : IsBourdonMetric oPt m)
    {f f' : ℕ → Bool} (hne : f ≠ f') :
    letI : MetricSpace (Boundary oPt) := m
    let d := Nat.find (Function.ne_iff.mp hne)
    dist (binRay f) (binRay f') = Real.exp (-(d : ℝ)) := by
  classical
  let _ : MetricSpace (Boundary oPt) := m
  set d := Nat.find (Function.ne_iff.mp hne)
  have hd_ne : f d ≠ f' d := Nat.find_spec (Function.ne_iff.mp hne)
  have hd_eq : ∀ i < d, f i = f' i := fun i hi => by
    by_contra hne_i; exact Nat.find_min (Function.ne_iff.mp hne) hi hne_i
  have hray_ne : binRay f ≠ binRay f' := by
    intro heq
    let t_d : ℝ≥0 := ((d + 1 : ℕ) : ℝ≥0)
    have hval := congrArg (fun ξ : Boundary oPt => (ξ.1 t_d).1 (VComb.bin 1 (binPref f (d + 1)))) heq
    change (rayFun f t_d).1 (VComb.bin 1 (binPref f (d + 1))) =
      (rayFun f' t_d).1 (VComb.bin 1 (binPref f (d + 1))) at hval
    rw [rayFun_apply, rayFun_apply] at hval
    have hfl : Nat.floor (t_d : ℝ) = d + 1 := by
      change Nat.floor ((d + 1 : ℕ) : ℝ) = d + 1
      exact Nat.floor_natCast (d + 1)
    rw [hfl] at hval
    have hL : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d + 1 ∧
        VComb.bin 1 (binPref f (d + 1)) = VComb.bin 1 (binPref f k) :=
      ⟨d + 1, by omega, le_rfl, rfl⟩
    have hnotR1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ d + 1 ∧
        VComb.bin 1 (binPref f (d + 1)) = VComb.bin 1 (binPref f' k) := by
      rintro ⟨k, _, _, heq_b⟩
      have hw : binPref f (d + 1) = binPref f' k := by injection heq_b
      have hk : d + 1 = k := by
        have := congrArg List.length hw; rw [binPref_length, binPref_length] at this; exact this
      subst hk
      have hget : (binPref f (d + 1))[d]'(by simp [binPref_length]) =
          (binPref f' (d + 1))[d]'(by simp [binPref_length]) := by simp [hw]
      simp only [binPref, List.getElem_ofFn] at hget
      exact hd_ne hget
    have hnotR2 : VComb.bin 1 (binPref f (d + 1)) ≠ VComb.bin 1 (binPref f' (d + 1 + 1)) := by
      intro heq_b
      have hw : binPref f (d + 1) = binPref f' (d + 1 + 1) := by injection heq_b
      have := congrArg List.length hw; rw [binPref_length, binPref_length] at this; omega
    rw [if_pos hL, if_neg hnotR1, if_neg hnotR2] at hval
    norm_num at hval
  rcases hm (binRay f) (binRay f') hray_ne with ⟨L, hL_tend, hdist_eq⟩
  have hconst : ∀ t : ℝ≥0, (d : ℝ) ≤ (t : ℝ) →
      gromovProduct oPt ((binRay f).1 t) ((binRay f').1 t) = (d : ℝ) := by
    intro t ht
    rw [gromovProduct_oPt]
    have hfl : d ≤ Nat.floor (t : ℝ) := Nat.le_floor ht
    have hmeet : meet ((binRay f).1 t) ((binRay f').1 t) = vertPt (VComb.bin 1 (binPref f d)) := by
      apply Subtype.ext; ext u
      rw [meet_apply]
      change min ((rayFun f t).1 u) ((rayFun f' t).1 u) = vertVec (VComb.bin 1 (binPref f d)) u
      rw [rayFun_apply, rayFun_apply, vertVec_apply]
      have hiff_d : (u ≠ oV ∧ isAnc u (VComb.bin 1 (binPref f d)) = true) ↔
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ u = VComb.bin 1 (binPref f k) := by
        constructor
        · rintro ⟨huo, hanc⟩
          rcases isAnc_of_bin_one huo hanc with ⟨v, hv_ne, hv_pre, rfl⟩
          refine ⟨v.length, List.length_pos_of_ne_nil hv_ne, ?_, ?_⟩
          · have := hv_pre.length_le; rw [binPref_length] at this; exact this
          · congr 1
            apply List.ext_getElem (by simp [binPref_length])
            intro i h1 h2
            rcases hv_pre with ⟨rest, hrest⟩
            have hget : v[i]'h1 = (binPref f d)[i]'(by rw [← hrest]; simp; omega) := by
              simp [← hrest, h1]
            rw [hget]; simp [binPref]
        · rintro ⟨k, hk1, hkd, rfl⟩
          have hnek : binPref f k ≠ [] := by
            intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
          refine ⟨fun h0 => hnek (by injection h0), (isAnc_bin_one_iff _ _).mpr ?_⟩
          refine ⟨List.ofFn (fun i : Fin (d - k) => f (k + i.1)), ?_⟩
          apply List.ext_getElem
          · simp [binPref]; omega
          · intro i h1 h2
            simp only [binPref, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
            split_ifs with hlt
            · rfl
            · congr 1; omega
      have hpref_eq : ∀ k ≤ d, binPref f k = binPref f' k := fun k hkd => by
        apply List.ext_getElem (by simp [binPref_length])
        intro i h1 h2
        simp only [binPref, List.getElem_ofFn]
        exact hd_eq i (by simp [binPref_length] at h1; omega)
      have hpref_ne : ∀ k j : ℕ, d < k → binPref f k ≠ binPref f' j := by
        intro k j hdk heq
        have hkj : k = j := by
          have := congrArg List.length heq; rw [binPref_length, binPref_length] at this; exact this
        subst hkj
        have hget := congrArg (fun l : List Bool => l[d]?) heq
        simp [binPref, hdk] at hget
        exact hd_ne hget
      by_cases hu : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ u = VComb.bin 1 (binPref f k)
      · rw [if_pos (hiff_d.mpr hu)]
        rcases hu with ⟨k, hk1, hkd, rfl⟩
        have hL : ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Nat.floor (t : ℝ) ∧
            VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f k') := ⟨k, hk1, le_trans hkd hfl, rfl⟩
        have hR : ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Nat.floor (t : ℝ) ∧
            VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f' k') :=
          ⟨k, hk1, le_trans hkd hfl, by rw [hpref_eq k hkd]⟩
        have hnek : binPref f k ≠ [] := by
          intro h0; have := congrArg List.length h0; simp [binPref_length] at this; omega
        rw [if_pos hL, if_pos hR, min_self]
        simp [pLen, hnek]
      · rw [if_neg (fun h => hu (hiff_d.mp h))]
        by_cases hL1 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (t : ℝ) ∧ u = VComb.bin 1 (binPref f k)
        · rcases hL1 with ⟨k, hk1, hkn, rfl⟩
          have hdk : d < k := by
            by_contra hle_d; exact hu ⟨k, hk1, not_lt.mp hle_d, rfl⟩
          have hR1 : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.floor (t : ℝ) ∧
              VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f' j) := by
            rintro ⟨j, _, _, heq_b⟩; exact hpref_ne k j hdk (by injection heq_b)
          have hR2 : VComb.bin 1 (binPref f k) ≠ VComb.bin 1 (binPref f' (Nat.floor (t : ℝ) + 1)) := by
            intro heq_b; exact hpref_ne k _ hdk (by injection heq_b)
          have hL1' : ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Nat.floor (t : ℝ) ∧
              VComb.bin 1 (binPref f k) = VComb.bin 1 (binPref f k') := ⟨k, hk1, hkn, rfl⟩
          rw [if_pos hL1', if_neg hR1, if_neg hR2, min_eq_right (by norm_num)]
        · by_cases hL2 : u = VComb.bin 1 (binPref f (Nat.floor (t : ℝ) + 1))
          · subst hL2
            have hdk : d < Nat.floor (t : ℝ) + 1 := by omega
            have hR1 : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.floor (t : ℝ) ∧
                VComb.bin 1 (binPref f (Nat.floor (t : ℝ) + 1)) = VComb.bin 1 (binPref f' j) := by
              rintro ⟨j, _, _, heq_b⟩; exact hpref_ne _ j hdk (by injection heq_b)
            have hR2 : VComb.bin 1 (binPref f (Nat.floor (t : ℝ) + 1)) ≠
                VComb.bin 1 (binPref f' (Nat.floor (t : ℝ) + 1)) := by
              intro heq_b; exact hpref_ne _ _ hdk (by injection heq_b)
            rw [if_neg hL1, if_pos rfl, if_neg hR1, if_neg hR2]
            exact min_eq_right (sub_nonneg.mpr (Nat.floor_le (NNReal.coe_nonneg t)))
          · rw [if_neg hL1, if_neg hL2]
            exact min_eq_left (by
              split_ifs
              · norm_num
              · exact sub_nonneg.mpr (Nat.floor_le (NNReal.coe_nonneg t))
              · rfl)
    rw [hmeet, dist_oPt_bin_one, binPref_length]
  have htend_d : Tendsto (fun t : ℝ≥0 => gromovProduct oPt ((binRay f).1 t) ((binRay f').1 t))
      atTop (𝓝 (d : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (⟨(d : ℝ), Nat.cast_nonneg d⟩ : ℝ≥0)] with t ht
    exact (hconst t ht).symm
  have hLd : L = (d : ℝ) := tendsto_nhds_unique hL_tend htend_d
  rw [show dist (binRay f) (binRay f') = Real.exp (-L) from hdist_eq, hLd]

-- Kraft inequality lower bound: ENNReal.ofReal (Real.log 2) <= dimH (limitSet Gamma oPt)
lemma le_dimH_limitSet (m : MetricSpace (Boundary oPt)) (hm : IsBourdonMetric oPt m) :
    letI : MetricSpace (Boundary oPt) := m
    ENNReal.ofReal (Real.log 2) ≤ dimH (limitSet Gamma oPt) := by
  classical
  let _ : MetricSpace (Boundary oPt) := m
  let _ : MeasurableSpace (Boundary oPt) := borel (Boundary oPt)
  have : BorelSpace (Boundary oPt) := ⟨rfl⟩
  let log2NN : ℝ≥0 := ⟨Real.log 2, le_of_lt (Real.log_pos one_lt_two)⟩
  have hlog2_eq : ENNReal.ofReal (Real.log 2) = (log2NN : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt (Real.log_pos one_lt_two))]; rfl
  rw [hlog2_eq]
  refine le_trans ?_ (dimH_mono (show Set.range binRay ⊆ limitSet Gamma oPt from by
    rintro _ ⟨f, rfl⟩; exact binRay_mem_limitSet f))
  apply le_dimH_of_hausdorffMeasure_ne_zero (d := log2NN)
  suffices hge1 : (1 : ℝ≥0∞) ≤ (MeasureTheory.Measure.hausdorffMeasure (log2NN : ℝ)) (Set.range binRay) by
    intro h0; rw [h0] at hge1; exact absurd hge1 (by norm_num)
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (le_iSup₂ (1 : ℝ≥0∞) zero_lt_one)
  refine le_iInf fun E => le_iInf fun hE_cov => le_iInf fun _ => ?_
  -- Show 1 <= ∑' n, ⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ Real.log 2
  by_cases htop : (∑' n : ℕ, ⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)) = ⊤
  · rw [htop]; exact le_top
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm_ne_top : ∀ n : ℕ, (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)) ≠ ⊤ :=
    fun n => ENNReal.ne_top_of_tsum_ne_top htop n
  have hsumm_E : Summable (fun n : ℕ => (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal) :=
    ENNReal.summable_toReal htop
  -- Show 1 <= (∑' n, term_n).toReal + eps for every eps > 0
  have hreal_ge : (1 : ℝ) ≤ (∑' n : ℕ, ⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    -- Pick M so (1/2)^M <= eps
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 / 2 : ℝ) ^ M ≤ ε := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨M, hM⟩ := (tendsto_order.mp ht).2 ε hε |>.exists
      exact ⟨M, le_of_lt hM⟩
    -- Cylinders in (ℕ → Bool)
    let Cyl : (ℕ → Bool) → ℕ → Set (ℕ → Bool) := fun f k => {f' | ∀ i < k, f' i = f i}
    have hCyl_open : ∀ f k, IsOpen (Cyl f k) := by
      intro f k
      have heq : Cyl f k = ⋂ i : Fin k, (fun f' : ℕ → Bool => f' i.1) ⁻¹' {f i.1} := by
        ext f'
        simp only [Cyl, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_discrete {f i.1}).preimage (continuous_apply i.1)
    -- For each n, define U n, k n, and f0 n
    let active : ℕ → Prop := fun n => (binRay ⁻¹' E n).Nonempty
    let f0 : ℕ → (ℕ → Bool) := fun n =>
      if h : active n then Classical.choose h else fun _ => false
    let D : ℕ → ℝ := fun n => (Metric.ediam (E n)).toReal
    let k : ℕ → ℕ := fun n =>
      if D n ≥ 1 then 0
      else if D n > 0 then Nat.ceil (-Real.log (D n))
      else M + n + 1
    let U : ℕ → Set (ℕ → Bool) := fun n =>
      if active n then Cyl (f0 n) (k n) else ∅
    have hU_open : ∀ n, IsOpen (U n) := fun n => by
      dsimp only [U]; split_ifs; exact hCyl_open _ _; exact isOpen_empty
    have hU_cov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ n : ℕ, U n := by
      intro f _
      have hmem : binRay f ∈ ⋃ n, E n := hE_cov ⟨f, rfl⟩
      rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hact : active n := ⟨f, hn⟩
      dsimp only [U]
      rw [if_pos hact]
      have hf0_mem : binRay (f0 n) ∈ E n := by
        dsimp only [f0]; rw [dif_pos hact]; exact Classical.choose_spec hact
      have hEn_ne : (E n).Nonempty := ⟨binRay f, hn⟩
      have hediam_ne_top : Metric.ediam (E n) ≠ ⊤ := by
        intro hinf
        have h1 := hterm_ne_top n
        rw [ciSup_pos hEn_ne, hinf, ENNReal.top_rpow_of_pos (show (0 : ℝ) < (log2NN : ℝ) from hlog2_pos)] at h1
        exact h1 rfl
      have hdist_le : dist (binRay (f0 n)) (binRay f) ≤ D n := by
        have h1 : edist (binRay (f0 n)) (binRay f) ≤ Metric.ediam (E n) :=
          Metric.edist_le_ediam_of_mem hf0_mem hn
        rw [edist_dist] at h1
        have h2 := ENNReal.toReal_mono hediam_ne_top h1
        rwa [ENNReal.toReal_ofReal dist_nonneg] at h2
      dsimp only [k]
      by_cases hD1 : D n ≥ 1
      · rw [if_pos hD1]; intro i hi; omega
      · rw [if_neg hD1]
        by_cases hD0 : D n > 0
        · rw [if_pos hD0]
          by_cases hfeq : f0 n = f
          · intro i _; rw [hfeq]
          · have hbd := binRay_dist_eq m hm hfeq
            set d := Nat.find (Function.ne_iff.mp hfeq)
            rw [hbd] at hdist_le
            have hlog_le : -(d : ℝ) ≤ Real.log (D n) := by
              have := Real.log_le_log (Real.exp_pos _) hdist_le
              rwa [Real.log_exp] at this
            have hceil_le : Nat.ceil (-Real.log (D n)) ≤ d :=
              Nat.ceil_le.mpr (by linarith)
            intro i hi
            by_contra hne_i
            exact Nat.find_min (Function.ne_iff.mp hfeq) (lt_of_lt_of_le hi hceil_le) (Ne.symm hne_i)
        · rw [if_neg hD0]
          have hD_eq0 : D n = 0 := le_antisymm (not_lt.mp hD0) ENNReal.toReal_nonneg
          rw [hD_eq0] at hdist_le
          have hray_eq : binRay (f0 n) = binRay f :=
            dist_eq_zero.mp (le_antisymm hdist_le dist_nonneg)
          have hfeq : f0 n = f := by
            by_contra hne
            have hbd := binRay_dist_eq m hm hne
            rw [hray_eq, dist_self] at hbd
            linarith [Real.exp_pos (-(Nat.find (Function.ne_iff.mp hne) : ℝ))]
          intro i _; rw [hfeq]
    -- Compactness of ℕ → Bool gives finite subcover J
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
    -- Weight bound for each active n
    have hwt : ∀ n : ℕ, active n →
        (1 / 2 : ℝ) ^ (k n) ≤
        (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal + ε * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n hact
      rcases hact with ⟨f_w, hf_w⟩
      have hEn_ne : (E n).Nonempty := ⟨binRay f_w, hf_w⟩
      have hediam_ne_top : Metric.ediam (E n) ≠ ⊤ := by
        intro hinf
        have h1 := hterm_ne_top n
        rw [ciSup_pos hEn_ne, hinf, ENNReal.top_rpow_of_pos (show (0 : ℝ) < (log2NN : ℝ) from hlog2_pos)] at h1
        exact h1 rfl
      have hterm_eq : (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal =
          (D n) ^ (Real.log 2) := by
        rw [ciSup_pos hEn_ne, ENNReal.toReal_rpow]; rfl
      rw [hterm_eq]
      dsimp only [k]
      by_cases hD1 : D n ≥ 1
      · rw [if_pos hD1, pow_zero]
        have h1 : (1 : ℝ) ≤ (D n) ^ (Real.log 2) := Real.one_le_rpow hD1 (le_of_lt hlog2_pos)
        have h2 : 0 ≤ ε * (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      · rw [if_neg hD1]
        by_cases hD0 : D n > 0
        · rw [if_pos hD0]
          have hpow_exp : (1 / 2 : ℝ) ^ (Nat.ceil (-Real.log (D n))) =
              Real.exp (-(Nat.ceil (-Real.log (D n)) : ℝ) * Real.log 2) := by
            rw [show -(Nat.ceil (-Real.log (D n)) : ℝ) * Real.log 2 =
                (Nat.ceil (-Real.log (D n)) : ℕ) * (-Real.log 2) by ring,
              Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
          have hle_exp : Real.exp (-(Nat.ceil (-Real.log (D n)) : ℝ) * Real.log 2) ≤
              (D n) ^ (Real.log 2) := by
            rw [Real.rpow_def_of_pos hD0]
            apply Real.exp_le_exp.mpr
            have hc : -Real.log (D n) ≤ (Nat.ceil (-Real.log (D n)) : ℝ) := Nat.le_ceil _
            nlinarith
          have h2 : 0 ≤ ε * (1 / 2 : ℝ) ^ (n + 1) := by positivity
          linarith
        · rw [if_neg hD0]
          have h1 : (1 / 2 : ℝ) ^ (M + n + 1) = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [add_assoc, pow_add]
          have h2 : (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (n + 1) ≤ ε * (1 / 2 : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hM (by positivity)
          have h3 : 0 ≤ (D n) ^ (Real.log 2) := Real.rpow_nonneg ENNReal.toReal_nonneg _
          linarith
    -- Finite counting at depth Kmax := J.sup k
    let J' := J.filter active
    set Kmax := J'.sup k
    have hcov_fin : (Finset.univ : Finset (Fin Kmax → Bool)) ⊆
        J'.biUnion (fun n => Finset.univ.filter (fun v : Fin Kmax → Bool =>
          ∀ i : Fin Kmax, i.1 < k n → v i = f0 n i.1)) := by
      intro v _
      let fv : ℕ → Bool := fun i => if h : i < Kmax then v ⟨i, h⟩ else false
      have hmem : fv ∈ ⋃ n ∈ J, U n := hJ (Set.mem_univ fv)
      rcases Set.mem_iUnion₂.mp hmem with ⟨n, hnJ, hnfv⟩
      have hact : active n := by
        by_contra hnot; dsimp only [U] at hnfv; rw [if_neg hnot] at hnfv; exact hnfv
      rw [Finset.mem_biUnion]
      refine ⟨n, Finset.mem_filter.mpr ⟨hnJ, hact⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
      dsimp only [U] at hnfv
      rw [if_pos hact] at hnfv
      intro i hi
      have := hnfv i.1 hi
      simpa [fv, i.2] using this
    have hcard_cyl : ∀ n ∈ J',
        (Finset.univ.filter (fun v : Fin Kmax → Bool =>
          ∀ i : Fin Kmax, i.1 < k n → v i = f0 n i.1)).card = 2 ^ (Kmax - k n) := by
      intro n hn
      have hkle : k n ≤ Kmax := Finset.le_sup (f := k) hn
      let e : (Fin (Kmax - k n) → Bool) ≃
          {v : Fin Kmax → Bool // ∀ i : Fin Kmax, i.1 < k n → v i = f0 n i.1} :=
        { toFun := fun g =>
            ⟨fun i => if h : i.1 < k n then f0 n i.1 else g ⟨i.1 - k n, by omega⟩,
             fun i hi => by simp [hi]⟩
          invFun := fun v j => v.1 ⟨k n + j.1, by omega⟩
          left_inv := fun g => funext fun j => by
            dsimp only
            rw [dif_neg (by omega)]
            congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun v => Subtype.ext (funext fun i => by
            dsimp only
            split_ifs with hi
            · exact (v.2 i hi).symm
            · exact congrArg v.1 (Fin.ext (by dsimp; omega))) }
      rw [← Fintype.card_coe]
      refine (Fintype.card_congr (e.trans (Equiv.subtypeEquivRight fun v => by simp))).symm.trans ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcard_le : 2 ^ Kmax ≤ ∑ n ∈ J', 2 ^ (Kmax - k n) := by
      have h1 := Finset.card_le_card hcov_fin
      have h2 := Finset.card_biUnion_le (s := J')
        (t := fun n => Finset.univ.filter (fun v : Fin Kmax → Bool =>
          ∀ i : Fin Kmax, i.1 < k n → v i = f0 n i.1))
      have h3 : (Finset.univ : Finset (Fin Kmax → Bool)).card = 2 ^ Kmax := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [h3] at h1
      refine h1.trans (h2.trans (le_of_eq (Finset.sum_congr rfl fun n hn => hcard_cyl n hn)))
    have hkraft : (1 : ℝ) ≤ ∑ n ∈ J', (1 / 2 : ℝ) ^ (k n) := by
      have hcast : ((2 : ℝ) ^ Kmax) ≤ ∑ n ∈ J', (2 : ℝ) ^ (Kmax - k n) := by
        exact_mod_cast hcard_le
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Kmax := by positivity
      calc (1 : ℝ)
          = (2 : ℝ) ^ Kmax / (2 : ℝ) ^ Kmax := (div_self (ne_of_gt hpos2)).symm
        _ ≤ (∑ n ∈ J', (2 : ℝ) ^ (Kmax - k n)) / (2 : ℝ) ^ Kmax :=
            div_le_div_of_nonneg_right hcast (le_of_lt hpos2)
        _ = ∑ n ∈ J', ((2 : ℝ) ^ (Kmax - k n) / (2 : ℝ) ^ Kmax) := Finset.sum_div _ _ _
        _ = ∑ n ∈ J', (1 / 2 : ℝ) ^ (k n) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hkle : k n ≤ Kmax := Finset.le_sup (f := k) hn
            have hpow_eq : (2 : ℝ) ^ Kmax = (2 : ℝ) ^ (Kmax - k n) * (2 : ℝ) ^ (k n) := by
              rw [← pow_add, Nat.sub_add_cancel hkle]
            rw [hpow_eq, div_mul_eq_div_div, div_self (by positivity), one_div, one_div, inv_pow]
    have hsum_eps : ∑ n ∈ J', ε * (1 / 2 : ℝ) ^ (n + 1) ≤ ε := by
      have hsumm_half : Summable (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 1)) := by
        have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa [pow_succ'] using (hg.mul_left (1 / 2 : ℝ)).mul_left ε
      calc ∑ n ∈ J', ε * (1 / 2 : ℝ) ^ (n + 1)
          ≤ ∑' n : ℕ, ε * (1 / 2 : ℝ) ^ (n + 1) :=
            hsumm_half.sum_le_tsum J' (fun _ _ => by positivity)
        _ = ε * ((1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
            simp_rw [pow_succ', ← mul_assoc, tsum_mul_left]
        _ = ε := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum_E : ∑ n ∈ J', (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal ≤
        (∑' n : ℕ, ⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal := by
      rw [ENNReal.tsum_toReal_eq hterm_ne_top]
      exact hsumm_E.sum_le_tsum J' (fun _ _ => ENNReal.toReal_nonneg)
    calc (1 : ℝ)
        ≤ ∑ n ∈ J', (1 / 2 : ℝ) ^ (k n) := hkraft
      _ ≤ ∑ n ∈ J', ((⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal +
            ε * (1 / 2 : ℝ) ^ (n + 1)) :=
          Finset.sum_le_sum fun n hn => hwt n (Finset.mem_filter.mp hn).2
      _ = (∑ n ∈ J', (⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal) +
            ∑ n ∈ J', ε * (1 / 2 : ℝ) ^ (n + 1) := Finset.sum_add_distrib
      _ ≤ (∑' n : ℕ, ⨆ (_ : (E n).Nonempty), Metric.ediam (E n) ^ (log2NN : ℝ)).toReal + ε :=
          add_le_add hsum_E hsum_eps
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hreal_ge

-- Contradiction on TreePt (in Type 0)
lemma no_equal_dimH_on_treePt :
    ¬ (∃ m : MetricSpace (Boundary oPt), IsBourdonMetric oPt m ∧
        (letI : MetricSpace (Boundary oPt) := m
         dimH (radialLimitSet Gamma oPt) = dimH (limitSet Gamma oPt))) := by
  rintro ⟨m, hm, hdim⟩
  have h1 := dimH_radialLimitSet_le m hm
  have h2 := le_dimH_limitSet m hm
  let _ : MetricSpace (Boundary oPt) := m
  have hle : ENNReal.ofReal (Real.log 2) ≤ ENNReal.ofReal sHi :=
    h2.trans (hdim.symm.le.trans h1)
  have hleR : Real.log 2 ≤ sHi :=
    (ENNReal.ofReal_le_ofReal_iff (le_of_lt sHi_pos)).mp hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold sHi at hleR
  linarith

-- Universe transfer via ULift.{u} TreePt ≃ᵢ TreePt
section UniverseLift

universe u

noncomputable instance : ProperSpace (ULift.{u} TreePt) :=
  ProperSpace.mk fun x r => by
    have hcomp : IsCompact (Metric.closedBall x.down r) := isCompact_closedBall x.down r
    have hcont : Continuous (ULift.up : TreePt → ULift.{u} TreePt) :=
      Isometry.continuous (f := (ULift.up : TreePt → ULift.{u} TreePt))
        (isometry_iff_dist_eq.mpr fun _ _ => rfl)
    have himg : ULift.up '' Metric.closedBall x.down r = Metric.closedBall x r := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨y.down, hy, rfl⟩
    rw [← himg]
    exact hcomp.image hcont

lemma hasCATMinusOneComparison_ulift : HasCATMinusOneComparison (ULift.{u} TreePt) := by
  rcases hasCATMinusOneComparison_treePt with ⟨hseg, hcat⟩
  refine ⟨fun x y => ?_, fun x y z a b ha hb => ?_⟩
  · rcases hseg x.down y.down with ⟨c, hc0, hc1, hcd⟩
    refine ⟨fun s => ULift.up (c s), ?_, ?_, ?_⟩
    · exact congrArg ULift.up hc0
    · exact congrArg ULift.up hc1
    · exact hcd
  · have ha' : IsGeodesicSegment x.down y.down (fun s => (a s).down) :=
      ⟨congrArg ULift.down ha.1, congrArg ULift.down ha.2.1, ha.2.2⟩
    have hb' : IsGeodesicSegment x.down z.down (fun s => (b s).down) :=
      ⟨congrArg ULift.down hb.1, congrArg ULift.down hb.2.1, hb.2.2⟩
    exact hcat x.down y.down z.down _ _ ha' hb'

noncomputable def liftIsoEquiv (f : TreePt ≃ᵢ TreePt) : ULift.{u} TreePt ≃ᵢ ULift.{u} TreePt where
  toFun x := ULift.up (f x.down)
  invFun x := ULift.up (f.symm x.down)
  left_inv x := congrArg ULift.up (f.left_inv x.down)
  right_inv x := congrArg ULift.up (f.right_inv x.down)
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y => f.dist_eq x.down y.down

noncomputable def liftIsoHom : (TreePt ≃ᵢ TreePt) →* (ULift.{u} TreePt ≃ᵢ ULift.{u} TreePt) where
  toFun := liftIsoEquiv
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl

lemma liftIsoHom_injective : Function.Injective (liftIsoHom.{u}) := by
  intro f g h
  apply IsometryEquiv.ext
  intro x
  have hx := congrArg (fun e : ULift.{u} TreePt ≃ᵢ ULift.{u} TreePt => (e (ULift.up x)).down) h
  exact hx

noncomputable def GammaLift : Subgroup (ULift.{u} TreePt ≃ᵢ ULift.{u} TreePt) :=
  Gamma.map liftIsoHom.{u}

lemma isDivergenceType_GammaLift : IsDivergenceType GammaLift.{u} (ULift.up oPt) := by
  obtain ⟨crit, _, hdiv, hconv⟩ := isDivergenceType_Gamma
  have hpoinc_eq : ∀ s : ℝ≥0, poincareSeries GammaLift.{u} (ULift.up oPt) s =
      poincareSeries Gamma oPt s := by
    intro s
    unfold poincareSeries
    let e : Gamma ≃ GammaLift.{u} := Equiv.ofBijective
      (fun g => ⟨liftIsoHom g.1, g.1, g.2, rfl⟩)
      ⟨fun g₁ g₂ h => Subtype.ext (liftIsoHom_injective (congrArg Subtype.val h)),
       fun ⟨_, g, hg, hEq⟩ => ⟨⟨g, hg⟩, Subtype.ext hEq⟩⟩
    rw [← e.tsum_eq]
    rfl
  exact ⟨crit, by rw [hpoinc_eq]; exact hdiv, fun s hs => by rw [hpoinc_eq]; exact hconv s hs⟩

theorem disproof_aux :
    ¬ (∀ (X : Type u) [MetricSpace X] [ProperSpace X],
        HasCATMinusOneComparison X →
        ∀ (o : X) (Γ : Subgroup (X ≃ᵢ X)), IsDivergenceType Γ o →
          ∃ m : MetricSpace (Boundary o), IsBourdonMetric o m ∧
            (letI : MetricSpace (Boundary o) := m
             dimH (radialLimitSet Γ o) = dimH (limitSet Γ o))) := by
  intro hmain
  obtain ⟨mL, hmL, hdimL⟩ :=
    hmain (ULift.{u} TreePt) hasCATMinusOneComparison_ulift.{u} (ULift.up oPt)
      GammaLift.{u} isDivergenceType_GammaLift.{u}
  let _ : MetricSpace (Boundary (ULift.up.{u} oPt)) := mL
  -- Bijection between Boundary oPt and Boundary (ULift.up oPt)
  let bEquiv : Boundary oPt ≃ Boundary (ULift.up.{u} oPt) :=
    { toFun := fun ξ => ⟨fun t => ULift.up (ξ.1 t), congrArg ULift.up ξ.2.1,
        isometry_iff_dist_eq.mpr fun t₁ t₂ => ξ.2.2.dist_eq t₁ t₂⟩
      invFun := fun ξ => ⟨fun t => (ξ.1 t).down, congrArg ULift.down ξ.2.1,
        isometry_iff_dist_eq.mpr fun t₁ t₂ => ξ.2.2.dist_eq t₁ t₂⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m0 : MetricSpace (Boundary oPt) := MetricSpace.induced bEquiv bEquiv.injective mL
  have hm0 : IsBourdonMetric oPt m0 := by
    intro ξ η hne
    have hneL : bEquiv ξ ≠ bEquiv η := fun h => hne (bEquiv.injective h)
    rcases hmL (bEquiv ξ) (bEquiv η) hneL with ⟨L, hLt, hdist⟩
    exact ⟨L, hLt, hdist⟩
  have hbIso : @Isometry (Boundary oPt) (Boundary (ULift.up.{u} oPt))
      m0.toPseudoEMetricSpace mL.toPseudoEMetricSpace bEquiv := by
    let _ : MetricSpace (Boundary oPt) := m0
    exact isometry_iff_dist_eq.mpr fun _ _ => rfl
  have hlim_img : bEquiv '' limitSet Gamma oPt = limitSet GammaLift.{u} (ULift.up oPt) := by
    ext ξL
    constructor
    · rintro ⟨ξ, hξ, rfl⟩ R
      rcases hξ R with ⟨⟨g, hg⟩, t, hR⟩
      exact ⟨⟨liftIsoHom g, g, hg, rfl⟩, t, hR⟩
    · intro hξL
      refine ⟨bEquiv.symm ξL, ?_, bEquiv.apply_symm_apply ξL⟩
      intro R
      rcases hξL R with ⟨⟨gL, g, hg, rfl⟩, t, hR⟩
      exact ⟨⟨g, hg⟩, t, hR⟩
  have hrad_img : bEquiv '' radialLimitSet Gamma oPt = radialLimitSet GammaLift.{u} (ULift.up oPt) := by
    ext ξL
    constructor
    · rintro ⟨ξ, ⟨hξlim, R, hR⟩, rfl⟩
      refine ⟨hlim_img ▸ ⟨ξ, hξlim, rfl⟩, R, fun T => ?_⟩
      rcases hR T with ⟨t, ⟨g, hg⟩, hTt, hd⟩
      exact ⟨t, ⟨liftIsoHom g, g, hg, rfl⟩, hTt, hd⟩
    · rintro ⟨hξLlim, R, hR⟩
      refine ⟨bEquiv.symm ξL, ⟨?_, R, fun T => ?_⟩, bEquiv.apply_symm_apply ξL⟩
      · rcases hlim_img.symm ▸ hξLlim with ⟨ξ, hξ, hEq⟩
        simpa [← hEq] using hξ
      · rcases hR T with ⟨t, ⟨gL, g, hg, rfl⟩, hTt, hd⟩
        exact ⟨t, ⟨g, hg⟩, hTt, hd⟩
  have hdim0 : (letI : MetricSpace (Boundary oPt) := m0
      dimH (radialLimitSet Gamma oPt) = dimH (limitSet Gamma oPt)) := by
    let _ : MetricSpace (Boundary oPt) := m0
    calc dimH (radialLimitSet Gamma oPt)
        = dimH (bEquiv '' radialLimitSet Gamma oPt) := (hbIso.dimH_image _).symm
      _ = dimH (radialLimitSet GammaLift.{u} (ULift.up oPt)) := by rw [hrad_img]
      _ = dimH (limitSet GammaLift.{u} (ULift.up oPt)) := hdimL
      _ = dimH (bEquiv '' limitSet Gamma oPt) := by rw [hlim_img]
      _ = dimH (limitSet Gamma oPt) := hbIso.dimH_image _
  exact no_equal_dimH_on_treePt ⟨m0, hm0, hdim0⟩

end UniverseLift

end Mo287147Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287147.main) :=
  Mo287147Disproof.disproof_aux
